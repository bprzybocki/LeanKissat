import LeanKissat.Proofs.ElimGates
import LeanKissat.Proofs.KittenDefCore

/-!
# `kissat_find_definition` (definition.c)

The kitten of `kissat_find_definition` keeps `DK`, and its original clauses are the exported
clauses of the watches (`KC` with `defEx`: identifier `a` is the watch `a` of `lit`, or the watch
`a - size0` of `NOT lit`). The core of the last round is unsatisfiable (`CoreU`), so every
assignment falsifies the remainder (without the pivot) of a core clause: the gate condition
`GateOK.dfn`, and for a core with clauses of one side only, the unit.
-/

namespace LeanKissat
namespace Solver

/-! ### The exported clauses -/

/-- The clause exported with identifier `a` by `kissat_find_definition`: the watch `a` of `lit`,
  or the watch `a - size0` of `NOT lit`. -/
def defEx (s : Solver) (lit : Lit) (a : Nat) : Array UInt32 × UInt32 :=
  if a < (s.watchesOf lit).size then
    (s.defLits (s.watchesOf lit).data[a]!, defExcept lit (s.watchesOf lit).data[a]!)
  else
    (s.defLits (s.watchesOf (NOT lit)).data[a - (s.watchesOf lit).size]!,
      defExcept (NOT lit) (s.watchesOf (NOT lit)).data[a - (s.watchesOf lit).size]!)

/-- The loop exporting the watches `ws` from position `p` with identifiers `off + p, …`: the
  original clauses of the kitten are the first `off + ws.size` exported clauses. -/
theorem exportLoop_kc (s : Solver) (except : Lit) (ws : WVec)
    (hc : ∀ w ∈ ws.data.toList, ExpOK (s.defLits w) (defExcept except w)) (off : Nat)
    (ex : Nat → Array UInt32 × UInt32)
    (hex : ∀ p, p < ws.size → ex (off + p) = (s.defLits ws.data[p]!, defExcept except ws.data[p]!))
    (hb : off + ws.size < 2 ^ 32) :
    ∀ m p (exported : UInt32) (k : Kitten) (hk : Kitten.DK k ∧ k.status = 0), ws.size - p = m →
      exported.toNat = off + p → p ≤ ws.size → Kitten.KC (off + p) ex k →
      Kitten.KC (off + ws.size) ex (exportLoop s except ws hc p exported k hk).1.1 ∧
        (exportLoop s except ws hc p exported k hk).2.toNat = off + ws.size := by
  intro m
  induction m with
  | zero =>
    intro p exported k hk hm he hp hq
    have e : p = ws.size := by omega
    rw [exportLoop, dite_eq_right (by omega)]
    subst e
    exact ⟨hq, he⟩
  | succ m ih =>
    intro p exported k hk hm he hp hq
    have hp' : p < ws.size := by omega
    rw [exportLoop, dite_eq_left hp']
    have hw : ExpOK (s.defLits ws.data[p]) (defExcept except ws.data[p]) := hc _ (Array.getElem_mem_toList hp')
    have hN := Kitten.kittenClauseWithIdAndException_new hk.1.inv hk.2 exported _ _ hw.1 hw.2.1
    have hg : ws.data[p]! = ws.data[p] := getElem!_pos ws.data p hp'
    have hq' := Kitten.OrigQ.corr_new hN he (by rw [hex p hp', hg]) hq
    refine ih (p + 1) (exported + 1) _ _ (by omega) ?_ (by omega) (by rw [← Nat.add_assoc]; exact hq')
    rw [UInt32.toNat_add, he]
    simp only [UInt32.toNat_one]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-! ### The core rounds -/

/-- The original core clauses of `k` are unsatisfiable. -/
def CoreU (k : Kitten) : Prop := ∀ M, (∀ c ∈ Kitten.coreRefs k, Kitten.SatC M k.klauses c) → False

/-- The core rounds keep the exported clauses, and the core of the last round is
  unsatisfiable. -/
theorem defCores_inr (limit : UInt64) (cores : Nat) (n : Nat) (ex : Nat → Array UInt32 × UInt32) :
    ∀ m i (k : Kitten) (h : Kitten.DK k ∧ k.status = 21 ∧ k.inconsistent ≠ Kitten.INVALID),
      cores + 1 - i = m → Kitten.KC n ex k → CoreU k →
      ∀ k', defCores limit cores i k h = .inr k' → Kitten.KC n ex k'.1 ∧ CoreU k'.1 := by
  intro m
  induction m with
  | zero =>
    intro i k h hm hq hu k' he
    rw [defCores, ite_eq_right (by omega)] at he
    cases he
    exact ⟨hq, hu⟩
  | succ m ih =>
    intro i k h hm hq hu k' he
    rw [defCores, ite_eq_left (by omega)] at he
    dsimp only at he
    split at he
    · cases he
    · rename_i hr
      have hp := h.1.shrinkPre h.2.1 h.2.2
      have h1 := h.1.shrink hp
      have h2 := h1.1.shuffle h1.2
      have h3 := h2.1.setTicks (10 * limit)
      have h20 := h.1.round20 hp h1.2 (10 * limit) h3.1.inv hr
      have h4 := h3.1.solve (h3.2.trans h2.2) h20
      have q1 := (((hq.shrink h.1 hp).shuffle h1.2).setTicks (10 * limit)).solve h3.1 (h3.2.trans h2.2) h20
      exact ih (i + 1) _ _ (by omega) (q1.core h4.1 h4.2) (h4.1.core_unsat h4.2) k' he

/-! ### The traversal of the core identifiers -/

theorem traverse_mono (ws0 ws1 : WVec) :
    ∀ (L : List UInt32) (g : Gates),
      (∀ x ∈ g.g0.toList, x ∈ (L.foldl (traverseDefinitionCore ws0 ws1) g).g0.toList) ∧
      (∀ x ∈ g.g1.toList, x ∈ (L.foldl (traverseDefinitionCore ws0 ws1) g).g1.toList) := by
  intro L
  induction L with
  | nil => intro g; exact ⟨fun _ h => h, fun _ h => h⟩
  | cons a L ih =>
    intro g
    obtain ⟨i1, i2⟩ := ih (traverseDefinitionCore ws0 ws1 g a)
    simp only [List.foldl_cons]
    refine ⟨fun x hx => i1 x ?_, fun x hx => i2 x ?_⟩
    · unfold traverseDefinitionCore Gates.push
      split
      · simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push, List.mem_append]; exact Or.inl hx
      · simp only [↓reduceIte]; exact hx
    · unfold traverseDefinitionCore Gates.push
      split
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hx
      · simp only [↓reduceIte, Array.toList_push, List.mem_append]; exact Or.inl hx

/-- The gates after `traverse_definition_core` on the identifiers `L`: the new gate watches are
  the watches of identifiers of `L`, and every identifier of `L` has its watch in the gates. -/
theorem traverse_gates (ws0 ws1 : WVec) :
    ∀ (L : List UInt32) (g : Gates),
      (∀ x ∈ (L.foldl (traverseDefinitionCore ws0 ws1) g).g0.toList, x ∈ g.g0.toList ∨
        ∃ id ∈ L, id.toNat < ws0.size ∧ x = ws0.data[id.toNat]!) ∧
      (∀ x ∈ (L.foldl (traverseDefinitionCore ws0 ws1) g).g1.toList, x ∈ g.g1.toList ∨
        ∃ id ∈ L, ¬ id.toNat < ws0.size ∧ x = ws1.data[id.toNat - ws0.size]!) ∧
      (∀ id ∈ L, id.toNat < ws0.size → ws0.data[id.toNat]! ∈ (L.foldl (traverseDefinitionCore ws0 ws1) g).g0.toList) ∧
      (∀ id ∈ L, ¬ id.toNat < ws0.size →
        ws1.data[id.toNat - ws0.size]! ∈ (L.foldl (traverseDefinitionCore ws0 ws1) g).g1.toList) := by
  intro L
  induction L with
  | nil =>
    intro g
    simp only [List.foldl_nil, List.not_mem_nil, false_and, exists_false, or_false, imp_self, implies_true,
      false_implies, and_self]
  | cons a L ih =>
    intro g
    obtain ⟨i1, i2, i3, i4⟩ := ih (traverseDefinitionCore ws0 ws1 g a)
    simp only [List.foldl_cons]
    have k0 : ∀ x ∈ (traverseDefinitionCore ws0 ws1 g a).g0.toList, x ∈ g.g0.toList ∨
        (a.toNat < ws0.size ∧ x = ws0.data[a.toNat]!) := by
      intro x hx
      unfold traverseDefinitionCore Gates.push at hx
      split at hx
      · simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · exact Or.inl hx
        · rename_i ha; exact Or.inr ⟨ha, hx⟩
      · simp only [↓reduceIte] at hx; exact Or.inl hx
    have k1 : ∀ x ∈ (traverseDefinitionCore ws0 ws1 g a).g1.toList, x ∈ g.g1.toList ∨
        (¬ a.toNat < ws0.size ∧ x = ws1.data[a.toNat - ws0.size]!) := by
      intro x hx
      unfold traverseDefinitionCore Gates.push at hx
      split at hx
      · simp only [Bool.false_eq_true, ↓reduceIte] at hx; exact Or.inl hx
      · simp only [↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · exact Or.inl hx
        · rename_i ha; exact Or.inr ⟨ha, hx⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun id hid hlt => ?_, fun id hid hlt => ?_⟩
    · rcases i1 x hx with h | ⟨id, hid, h⟩
      · rcases k0 x h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨a, List.mem_cons_self, h⟩
      · exact Or.inr ⟨id, List.mem_cons_of_mem _ hid, h⟩
    · rcases i2 x hx with h | ⟨id, hid, h⟩
      · rcases k1 x h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨a, List.mem_cons_self, h⟩
      · exact Or.inr ⟨id, List.mem_cons_of_mem _ hid, h⟩
    · rcases List.mem_cons.mp hid with rfl | hid
      · apply (traverse_mono ws0 ws1 L _).1
        unfold traverseDefinitionCore Gates.push
        rw [ite_eq_left hlt]
        simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton, or_true]
      · exact i3 id hid hlt
    · rcases List.mem_cons.mp hid with rfl | hid
      · apply (traverse_mono ws0 ws1 L _).2
        unfold traverseDefinitionCore Gates.push
        rw [ite_eq_right hlt]
        simp only [↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton, or_true]
      · exact i4 id hid hlt

/-! ### The identifiers of the core -/

theorem KC.coreIds_lt {n : Nat} {ex : Nat → Array UInt32 × UInt32} {k : Kitten} (hq : Kitten.KC n ex k) :
    ∀ id ∈ Kitten.coreIds k, id.toNat < n := by
  intro id hid
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hid
  unfold Kitten.coreRefs at hc
  obtain ⟨hc1, hc2⟩ := List.mem_filter.mp hc
  have hl : Kitten.LBit k.klauses c = false := by
    cases e : Kitten.LBit k.klauses c
    · rfl
    · rw [e] at hc2; simp at hc2
  exact (hq c hc1 hl).1

/-- An assignment of the solver literals as an assignment of kitten's external variables. -/
theorem litT_tau (τ : Lit → Bool) (hτ : ∀ x, τ (NOT x) = !τ x) (l : Lit) :
    Kitten.LitT (fun v => τ (UInt32.ofNat (2 * v))) l.toNat ↔ τ l = true := by
  unfold Kitten.LitT
  dsimp only
  have hl := l.toNat_lt
  have hs : UInt32.size = 2 ^ 32 := rfl
  rcases Nat.mod_two_eq_zero_or_one l.toNat with h | h
  · have e : UInt32.ofNat (2 * (l.toNat / 2)) = l := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_ofNat_of_lt' (by omega)]; omega
    rw [e, h]; rfl
  · have e : UInt32.ofNat (2 * (l.toNat / 2)) = NOT l := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_ofNat_of_lt' (by omega), NOT_toNat_of, ite_eq_right (by omega)]; omega
    rw [e, h, hτ]
    cases τ l <;> decide

/-! ### The end of `kissat_find_definition` -/

theorem u32vec_clear_of_size (a : U32Vec) (h : a.size = 0) : a.clear = a := by
  obtain ⟨d, n, hn⟩ := a
  simp only at h
  subst h
  unfold U32Vec.clear U32Vec.shrink
  simp

/-- With the analyzed stack empty, `CLEAR_STACK (solver->analyzed)` keeps it. -/
theorem endDefinition_eq (t : Solver) (k : {k : Kitten // Kitten.KInv k}) (h : t.analyzed.size = 0) :
    t.endDefinition k = { t with
      stats := ((t.stats.set Counters.idx_kitten_ticks k.1.kissat.kitten_ticks).set
        Counters.idx_kitten_propagations k.1.kissat.kitten_propagations).set Counters.idx_kitten_solved
        k.1.kissat.kitten_solved
      kitten := k } := by
  unfold endDefinition; rw [u32vec_clear_of_size _ h]

/-! ### The kitten taken out of the solver

`kissat_find_definition` runs on the solver without its kitten (`findDefinition`): neither the
exports nor the solving read the kitten of the solver, and `endDefinition` replaces it. -/

theorem deactivate_kit (s : Solver) (idx : UInt32) (E : {k : Kitten // Kitten.KInv k}) :
    ({ s with kitten := E } : Solver).deactivateVariable idx = { s.deactivateVariable idx with kitten := E } := by
  unfold deactivateVariable
  dsimp only
  split <;> rename_i h1 <;> split <;> rename_i h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1

theorem markFixed_kit (s : Solver) (x : Lit) (E : {k : Kitten // Kitten.KInv k}) :
    ({ s with kitten := E } : Solver).markFixedLiteral x = { s.markFixedLiteral x with kitten := E } := by
  unfold markFixedLiteral
  dsimp only
  have := deactivate_kit (s.setVarFlag (IDX x) VarFlags.fixed true) (IDX x) E
  rw [show (({ s with kitten := E } : Solver).setVarFlag (IDX x) VarFlags.fixed true) =
    { s.setVarFlag (IDX x) VarFlags.fixed true with kitten := E } from rfl, this]
  rfl

theorem learnedUnit_kit (s : Solver) (x : Lit) (E : {k : Kitten // Kitten.KInv k}) :
    ({ s with kitten := E } : Solver).learnedUnit x = { s.learnedUnit x with kitten := E } := by
  unfold learnedUnit assignUnit assign
  dsimp only
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [markFixed_kit s x E]

theorem exportLoop_kit_aux (s : Solver) (E : {k : Kitten // Kitten.KInv k}) (except : Lit) (ws : WVec)
    (hc : ∀ w ∈ ws.data.toList, ExpOK (s.defLits w) (defExcept except w)) :
    ∀ n p exported k hk, ws.size - p = n →
      exportLoop ({ s with kitten := E } : Solver) except ws hc p exported k hk =
        exportLoop s except ws hc p exported k hk := by
  intro n
  induction n with
  | zero =>
    intro p exported k hk hn
    rw [exportLoop.eq_1 ({ s with kitten := E } : Solver) except ws hc, exportLoop.eq_1 s except ws hc,
      dite_eq_right (by omega), dite_eq_right (by omega)]
  | succ n ih =>
    intro p exported k hk hn
    rw [exportLoop.eq_1 ({ s with kitten := E } : Solver) except ws hc, exportLoop.eq_1 s except ws hc,
      dite_eq_left (by omega), dite_eq_left (by omega)]
    exact ih (p + 1) _ _ _ (by omega)

theorem exportLoop_kit (s : Solver) (E : {k : Kitten // Kitten.KInv k}) (except : Lit) (ws : WVec)
    (hc : ∀ w ∈ ws.data.toList, ExpOK (s.defLits w) (defExcept except w)) (p : Nat) (exported : UInt32)
    (k : Kitten) (hk : Kitten.DK k ∧ k.status = 0) :
    exportLoop ({ s with kitten := E } : Solver) except ws hc p exported k hk =
      exportLoop s except ws hc p exported k hk :=
  exportLoop_kit_aux s E except ws hc _ p exported k hk rfl

theorem watchesOf_kit (s : Solver) (E : {k : Kitten // Kitten.KInv k}) (l : Lit) :
    ({ s with kitten := E } : Solver).watchesOf l = s.watchesOf l := rfl

theorem endDefinition_kit (s : Solver) (E k : {k : Kitten // Kitten.KInv k}) :
    ({ s with kitten := E } : Solver).endDefinition k = s.endDefinition k := rfl

theorem defExtract_kit (s : Solver) (E : {k : Kitten // Kitten.KInv k}) (lit : Lit) (g : Gates)
    (k : {k : Kitten // Kitten.DK k ∧ k.status = 21 ∧ k.inconsistent ≠ Kitten.INVALID}) :
    ({ s with kitten := E } : Solver).defExtract lit g k = s.defExtract lit g k := by
  have ite_kit : ∀ (c : Prop) [Decidable c] (A B : Solver),
      (if c then ({ A with kitten := E } : Solver) else { B with kitten := E }) =
        { (if c then A else B) with kitten := E } := fun c _ A B => by split <;> rfl
  unfold defExtract
  simp only [watchesOf_kit, learnedUnit_kit, ite_kit, endDefinition_kit]
  rfl

theorem defSolve_kit (s : Solver) (E : {k : Kitten // Kitten.KInv k}) (lit : Lit) (g : Gates)
    (k1 : {k : Kitten // Kitten.DK k ∧ k.status = 0}) :
    ({ s with kitten := E } : Solver).defSolve lit g k1 = s.defSolve lit g k1 := by
  unfold defSolve
  simp only [defExtract_kit, endDefinition_kit]

section Spec
variable {Φ : (Nat → Bool) → Prop}

/-- The statistics and the kitten are not part of the invariant. -/
theorem DI.statsKitten {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} {sb : Bool} (h : DI Φ S P conn t sb)
    (st : Counters) (k : {k : Kitten // Kitten.KInv k}) : DI Φ S P conn { t with stats := st, kitten := k } sb := by
  have hf : SFr ({ dsh t with stats := st, kitten := k } : Solver) (dsh t) := by sf_rfl
  refine ⟨hf.searchInv h.shd, h.lay, h.level, h.incons, h.dense, h.p0, h.pconn, h.occ, h.hiw, h.live, h.db, h.act,
    h.ract, h.conn, h.good, h.red, h.cov.trans (TRel.of_tau (fun _ hτ => ⟨hτ.neg, fun d hd => hτ.irr d hd,
      fun y hy => hτ.roots y hy⟩) rfl rfl rfl), h.li, h.fr, h.taut, h.btaut, h.rclr⟩

theorem DI.endDef {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t)
    (k : {k : Kitten // Kitten.KInv k}) : DI Φ S P conn (t.endDefinition k) := by
  rw [endDefinition_eq t k h.shd.anaEmpty]
  exact h.statsKitten _ _

theorem GFr.endDef {s0 s : Solver} (h : GFr s0 s) (k : {k : Kitten // Kitten.KInv k}) :
    GFr s0 (s.endDefinition k) :=
  ⟨h.marks, h.watches, h.refs, h.cls, h.red, h.live, h.vars, h.prop, h.tru, h.nv, h.gsat, h.oor, h.opts⟩

/-- The watches of a valid literal meet `WOf`. -/
theorem DI.wof {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (D : DI Φ S P conn t) {l : Lit}
    (hl : t.ValidLit l) {w : UInt32} (hw : w ∈ (t.watchesOf l).data.toList) : WOf t l w :=
  ⟨fun hb => ⟨w, hw, hb, rfl⟩, fun hb => D.occ l (validLit_lt hl) w hw hb⟩

theorem wof_congr {t t' : Solver} (hw : t'.watches = t.watches) (ha : t'.arena = t.arena) (l : Lit) (w : UInt32) :
    WOf t' l w ↔ WOf t l w := by
  unfold WOf DBin watchesOf refsL clauseL; rw [hw, ha]

theorem wcl_arena {t t' : Solver} (ha : t'.arena = t.arena) (l : Lit) (w : UInt32) : wcl t' l w = wcl t l w := by
  unfold wcl clauseL; rw [ha]

/-- The literals of a watch clause other than the watched literal are exported literals other
  than the exception. -/
theorem DI.wcl_rem {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (D : DI Φ S P conn t) {l : Lit}
    {w : UInt32} (hw : w ∈ (t.watchesOf l).data.toList) :
    ∀ x ∈ wcl t l w, x ≠ l → ∃ j, j < (t.defLits w).size ∧ (t.defLits w)[j]! = x ∧
      (t.defLits w)[j]! ≠ defExcept l w := by
  intro x hx hne
  unfold wcl at hx
  unfold defLits defExcept
  by_cases hb : watchIsBinary w = true
  · rw [ite_eq_left hb] at hx
    rw [ite_eq_left hb, ite_eq_left hb]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact absurd rfl hne
    · obtain ⟨-, -, hv, -⟩ := D.dbin ⟨w, hw, hb, rfl⟩
      have h1 := validLit_lt hv
      have h2 : t.vars.toNat < 2 ^ 30 := D.shd.inv.ws.varsBound
      refine ⟨0, by simp, by simp, ?_⟩
      simp only [List.getElem!_toArray, List.getElem!_cons_zero]
      intro e
      rw [e] at h1
      simp [INVALID_LIT] at h1
      omega
  · rw [ite_eq_right hb] at hx
    rw [ite_eq_right hb, ite_eq_right hb]
    have e : (t.arena.lits (watchRef w)).toList = t.clauseL (watchRef w) := by
      rw [lits_toList, clauseL_eq_litsL]
    rw [← e] at hx
    obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hx
    have hj' : j < (t.arena.lits (watchRef w)).size := by simpa using hj
    have hg : (t.arena.lits (watchRef w))[j]! = x := by
      rw [getElem!_pos _ j hj']; simpa using hjx
    exact ⟨j, hj', hg, by rw [hg]; exact hne⟩

/-- A clause implied by the formula whose literals other than `l` are false has `l` true. -/
theorem implied_rem {t : Solver} {l : Lit} {w : UInt32} {β : Nat → Bool}
    (hI : Implied Φ (wcl t l w)) (hβ : Φ β) (hr : ∀ x ∈ wcl t l w, x ≠ l → litVal β x = false) :
    litVal β l = true := by
  obtain ⟨x, hx, hv⟩ := hI β hβ
  by_cases e : x = l
  · rw [← e]; exact hv
  · rw [hr x hx e] at hv; exact absurd hv (by simp)

theorem wvec_getElem!_mem (ws : WVec) {i : Nat} (h : i < ws.size) : ws.data[i]! ∈ ws.data.toList := by
  rw [getElem!_pos ws.data i h]; exact Array.getElem_mem_toList h

/-- The exported clause of an identifier whose remainder is false: the remainder of its watch
  clause is false. -/
theorem DI.defEx_rem {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (D : DI Φ S P conn t) {lit : Lit}
    (τ : Lit → Bool) (a : Nat)
    (hf : ∀ j, j < (defEx t lit a).1.size → (defEx t lit a).1[j]! ≠ (defEx t lit a).2 →
      τ (defEx t lit a).1[j]! = false) :
    (a < (t.watchesOf lit).size → ∀ x ∈ wcl t lit (t.watchesOf lit).data[a]!, x ≠ lit → τ x = false) ∧
    (¬ a < (t.watchesOf lit).size → a - (t.watchesOf lit).size < (t.watchesOf (NOT lit)).size →
      ∀ x ∈ wcl t (NOT lit) (t.watchesOf (NOT lit)).data[a - (t.watchesOf lit).size]!, x ≠ NOT lit →
        τ x = false) := by
  refine ⟨fun ha x hx hne => ?_, fun ha hb x hx hne => ?_⟩
  · unfold defEx at hf; rw [ite_eq_left ha] at hf
    obtain ⟨j, hj, hjx, hje⟩ := D.wcl_rem (wvec_getElem!_mem _ ha) x hx hne
    rw [← hjx]; exact hf j hj hje
  · unfold defEx at hf; rw [ite_eq_right ha] at hf
    obtain ⟨j, hj, hjx, hje⟩ := D.wcl_rem (wvec_getElem!_mem _ hb) x hx hne
    rw [← hjx]; exact hf j hj hje

end Spec

/-! ### The outcome -/

section Out
variable {Φ : (Nat → Bool) → Prop}

/-- The hypotheses of the specification of `kissat_find_definition` at `t`. -/
structure DefH (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat) (conn : Bool) (t : Solver) (lit : Lit) :
    Prop where
  di : DI Φ S P conn t
  valid : t.ValidLit lit
  un : ¬ t.IsTrue lit ∧ ¬ t.IsFalse lit
  nv : nvF t.flags t.asg (IDX lit).toNat = false
  imp0 : ∀ w ∈ (t.watchesOf lit).data.toList, Implied Φ (wcl t lit w)
  imp1 : ∀ w ∈ (t.watchesOf (NOT lit)).data.toList, Implied Φ (wcl t (NOT lit) w)

theorem DefH.validN {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} {lit : Lit}
    (H : DefH Φ S P conn t lit) : t.ValidLit (NOT lit) := by
  have := H.valid; unfold ValidLit at this ⊢; rw [IDX_NOT]; exact this

theorem DefH.unN {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} {lit : Lit}
    (H : DefH Φ S P conn t lit) : ¬ t.IsTrue (NOT lit) ∧ ¬ t.IsFalse (NOT lit) := by
  have hc := H.di.core
  refine ⟨fun h => H.un.2 ?_, fun h => H.un.1 ?_⟩
  · have := (hc.valCons (NOT lit)).1.mp h; rwa [NOT_NOT] at this
  · exact (hc.valCons lit).1.mpr h

theorem DefH.nvN {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} {lit : Lit}
    (H : DefH Φ S P conn t lit) : nvF t.flags t.asg (IDX (NOT lit)).toNat = false := by
  rw [IDX_NOT]; exact H.nv

/-- The final state of a successful extraction: a state after the optional unit, whose kitten and
  statistics are set. -/
theorem defExtract_out {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} {lit : Lit}
    (H : DefH Φ S P conn t lit) (G : Gates) (ids : List UInt32)
    (hG0 : ∀ x ∈ G.g0.toList, x ∈ (t.watchesOf lit).data.toList)
    (hG1 : ∀ x ∈ G.g1.toList, x ∈ (t.watchesOf (NOT lit)).data.toList)
    (key : ∀ τ : Lit → Bool, (∀ x, τ (NOT x) = !τ x) → ∃ id ∈ ids,
      (id.toNat < (t.watchesOf lit).size → (t.watchesOf lit).data[id.toNat]! ∈ G.g0.toList ∧
        ∀ x ∈ wcl t lit (t.watchesOf lit).data[id.toNat]!, x ≠ lit → τ x = false) ∧
      (¬ id.toNat < (t.watchesOf lit).size →
        (t.watchesOf (NOT lit)).data[id.toNat - (t.watchesOf lit).size]! ∈ G.g1.toList ∧
        ∀ x ∈ wcl t (NOT lit) (t.watchesOf (NOT lit)).data[id.toNat - (t.watchesOf lit).size]!, x ≠ NOT lit →
          τ x = false))
    (t1 : Solver) (hD1 : DI Φ S P conn t1) (hF1 : GFr t t1) (hw1 : t1.watches = t.watches) (ha1 : t1.arena = t.arena)
    (k : {k : Kitten // Kitten.KInv k}) :
    FGOut Φ S P conn t lit (true, { G with resolveGate := true }, t1.endDefinition k) := by
  have hw2 : (t1.endDefinition k).watches = t.watches := hw1
  have ha2 : (t1.endDefinition k).arena = t.arena := ha1
  have hwo : ∀ l, (t1.endDefinition k).watchesOf l = t.watchesOf l := fun l => by unfold watchesOf; rw [hw2]
  refine ⟨hD1.endDef k, hF1.endDef k, fun _ => ⟨fun i hi => ?_, fun i hi => ?_, fun τ hτ _ => ?_, fun h => ?_⟩,
    fun h => absurd h (by simp)⟩
  · have hm : G.g0[i]! ∈ G.g0.toList := by rw [getElem!_pos G.g0 i hi]; exact Array.getElem_mem_toList hi
    have hw := hG0 _ hm
    refine ⟨(wof_congr hw2 ha2 _ _).mpr (H.di.wof H.valid hw), by rw [hwo]; exact hw⟩
  · have hm : G.g1[i]! ∈ G.g1.toList := by rw [getElem!_pos G.g1 i hi]; exact Array.getElem_mem_toList hi
    have hw := hG1 _ hm
    refine ⟨(wof_congr hw2 ha2 _ _).mpr (H.di.wof H.validN hw), by rw [hwo]; exact hw⟩
  · obtain ⟨id, -, k1, k2⟩ := key τ hτ
    by_cases hl : id.toNat < (t.watchesOf lit).size
    · obtain ⟨hm, hf⟩ := k1 hl
      obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hm
      have hi' : i < G.g0.size := by simpa using hi
      have e : G.g0[i]! = (t.watchesOf lit).data[id.toNat]! := by rw [getElem!_pos G.g0 i hi']; simpa using hie
      refine Or.inl ⟨i, hi', fun x hx hne => ?_⟩
      rw [wcl_arena ha2] at hx
      show τ x = false
      rw [show ({ G with resolveGate := true } : Gates).g0 = G.g0 from rfl, e] at hx
      exact hf x hx hne
    · obtain ⟨hm, hf⟩ := k2 hl
      obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hm
      have hi' : i < G.g1.size := by simpa using hi
      have e : G.g1[i]! = (t.watchesOf (NOT lit)).data[id.toNat - (t.watchesOf lit).size]! := by
        rw [getElem!_pos G.g1 i hi']; simpa using hie
      refine Or.inr ⟨i, hi', fun x hx hne => ?_⟩
      rw [wcl_arena ha2] at hx
      rw [show ({ G with resolveGate := true } : Gates).g1 = G.g1 from rfl, e] at hx
      exact hf x hx hne
  · exact absurd h (by simp)

theorem defExtract_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} {lit : Lit}
    (H : DefH Φ S P conn t lit) (g : Gates) (hg : g.g0 = #[] ∧ g.g1 = #[])
    (k : {k : Kitten // Kitten.DK k ∧ k.status = 21 ∧ k.inconsistent ≠ Kitten.INVALID})
    (hq : Kitten.KC ((t.watchesOf lit).size + (t.watchesOf (NOT lit)).size) (defEx t lit) k.1) (hu : CoreU k.1) :
    FGOut Φ S P conn t lit (t.defExtract lit g k) := by
  have hlt := KC.coreIds_lt hq
  unfold defExtract
  dsimp only
  rw [Kitten.kittenTraverseCoreIds_coreIds k.1 k.2.1.inv k.2.1.sem g _ k.2.2.1]
  obtain ⟨T1, T2, T3, T4⟩ := traverse_gates (t.watchesOf lit) (t.watchesOf (NOT lit)) (Kitten.coreIds k.1) g
  generalize (Kitten.coreIds k.1).foldl (traverseDefinitionCore (t.watchesOf lit) (t.watchesOf (NOT lit))) g = G
    at T1 T2 T3 T4 ⊢
  have hG0 : ∀ x ∈ G.g0.toList, x ∈ (t.watchesOf lit).data.toList := fun x hx => by
    rcases T1 x hx with h | ⟨id, -, h1, rfl⟩
    · rw [hg.1] at h; simp at h
    · exact wvec_getElem!_mem _ h1
  have hG1 : ∀ x ∈ G.g1.toList, x ∈ (t.watchesOf (NOT lit)).data.toList := fun x hx => by
    rcases T2 x hx with h | ⟨id, hid, h1, rfl⟩
    · rw [hg.2] at h; simp at h
    · have := hlt id hid; exact wvec_getElem!_mem _ (by omega)
  have key : ∀ τ : Lit → Bool, (∀ x, τ (NOT x) = !τ x) → ∃ id ∈ Kitten.coreIds k.1,
      (id.toNat < (t.watchesOf lit).size → (t.watchesOf lit).data[id.toNat]! ∈ G.g0.toList ∧
        ∀ x ∈ wcl t lit (t.watchesOf lit).data[id.toNat]!, x ≠ lit → τ x = false) ∧
      (¬ id.toNat < (t.watchesOf lit).size →
        (t.watchesOf (NOT lit)).data[id.toNat - (t.watchesOf lit).size]! ∈ G.g1.toList ∧
        ∀ x ∈ wcl t (NOT lit) (t.watchesOf (NOT lit)).data[id.toNat - (t.watchesOf lit).size]!, x ≠ NOT lit →
          τ x = false) := by
    intro τ hτ
    obtain ⟨id, hid, hn, hf⟩ := Kitten.defCore_falsified hu hq (fun v => τ (UInt32.ofNat (2 * v)))
    have hf' : ∀ j, j < (defEx t lit id.toNat).1.size → (defEx t lit id.toNat).1[j]! ≠ (defEx t lit id.toNat).2 →
        τ (defEx t lit id.toNat).1[j]! = false := fun j hj hne => by
      have := hf j hj hne
      rw [litT_tau τ hτ] at this
      simpa using this
    obtain ⟨a1, a2⟩ := H.di.defEx_rem τ id.toNat hf'
    exact ⟨id, hid, fun h => ⟨T3 id hid h, a1 h⟩, fun h => ⟨T4 id hid h, a2 h (by omega)⟩⟩
  -- the one-sided cores
  have u0 : G.g0.size = 0 → Implied Φ [NOT lit] := fun h0 β hβ => by
    obtain ⟨id, -, k1, k2⟩ := key (litVal β) (litVal_NOT β)
    by_cases hl : id.toNat < (t.watchesOf lit).size
    · have hm := (k1 hl).1
      have e : G.g0.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
      rw [e] at hm; simp at hm
    · obtain ⟨hm, hf⟩ := k2 hl
      exact ⟨NOT lit, List.mem_singleton_self _, implied_rem (H.imp1 _ (hG1 _ hm)) hβ hf⟩
  have u1 : G.g1.size = 0 → Implied Φ [lit] := fun h1 β hβ => by
    obtain ⟨id, -, k1, k2⟩ := key (litVal β) (litVal_NOT β)
    by_cases hl : id.toNat < (t.watchesOf lit).size
    · obtain ⟨hm, hf⟩ := k1 hl
      exact ⟨lit, List.mem_singleton_self _, implied_rem (H.imp0 _ (hG0 _ hm)) hβ hf⟩
    · have hm := (k2 hl).1
      have e : G.g1.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h1)
      rw [e] at hm; simp at hm
  have hv30 : t.vars.toNat < 2 ^ 30 := H.di.shd.inv.ws.varsBound
  have hni : ∀ l, t.ValidLit l → (l != INVALID_LIT) = true := fun l hl => by
    have := validLit_lt hl
    simp only [bne_iff_ne, ne_eq]
    intro e; rw [e] at this; simp [INVALID_LIT] at this; omega
  by_cases h0 : G.g0.size = 0
  · simp only [show (G.g0.size == 0) = true from by simp [h0], ↓reduceIte, hni _ H.validN]
    obtain ⟨f1, f2, -, -⟩ := learnedUnit_fields t (NOT lit)
    exact defExtract_out H G _ hG0 hG1 key _ (H.di.unit H.validN H.unN H.nvN (u0 h0))
      (GFr.unit H.di H.validN H.unN H.nvN) f2 f1 _
  · by_cases h1 : G.g1.size = 0
    · simp only [show (G.g0.size == 0) = false from by simp [h0], show (G.g1.size == 0) = true from by simp [h1],
        Bool.false_eq_true, ↓reduceIte, hni _ H.valid]
      obtain ⟨f1, f2, -, -⟩ := learnedUnit_fields t lit
      exact defExtract_out H G _ hG0 hG1 key _ (H.di.unit H.valid H.un H.nv (u1 h1))
        (GFr.unit H.di H.valid H.un H.nv) f2 f1 _
    · simp only [show (G.g0.size == 0) = false from by simp [h0], show (G.g1.size == 0) = false from by simp [h1],
        Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
      exact defExtract_out H G _ hG0 hG1 key _ H.di (GFr.refl t) rfl rfl _

theorem defSolve_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} {lit : Lit}
    (H : DefH Φ S P conn t lit) (g : Gates) (hg : g.g0 = #[] ∧ g.g1 = #[])
    (k1 : {k : Kitten // Kitten.DK k ∧ k.status = 0})
    (hq : Kitten.KC ((t.watchesOf lit).size + (t.watchesOf (NOT lit)).size) (defEx t lit) k1.1) :
    FGOut Φ S P conn t lit (t.defSolve lit g k1) := by
  unfold defSolve
  dsimp only
  split
  · rename_i hr
    split
    · exact ⟨H.di.endDef _, (GFr.refl t).endDef _, fun h => absurd h (by simp), fun _ => hg⟩
    · rename_i kk heq
      have h2 := k1.2.1.setTicks (UInt64.ofNat t.options.definitionticks)
      have h3 := h2.1.solve (h2.2.trans k1.2.2) hr
      have q := (hq.setTicks (UInt64.ofNat t.options.definitionticks)).solve h2.1 (h2.2.trans k1.2.2) hr
      obtain ⟨Q1, Q2⟩ := defCores_inr _ _ _ _ _ 2 _ (h3.1.core h3.2) rfl (q.core h3.1 h3.2) (h3.1.core_unsat h3.2)
        kk heq
      exact defExtract_spec H g hg kk Q1 Q2
  · exact ⟨H.di.endDef _, (GFr.refl t).endDef _, fun h => absurd h (by simp), fun _ => hg⟩

/-- The first export loop (identifiers from 0). -/
theorem exportLoop0 (t : Solver) (lit : Lit) (hc : DefPre t lit) (k : Kitten) (hk : Kitten.DK k ∧ k.status = 0)
    (he : k.klauses = #[]) :
    Kitten.KC (t.watchesOf lit).size (defEx t lit) (exportLoop t lit (t.watchesOf lit) hc.1 0 0 k hk).1.1 ∧
      (exportLoop t lit (t.watchesOf lit) hc.1 0 0 k hk).2.toNat = (t.watchesOf lit).size := by
  have E := exportLoop_kc t lit (t.watchesOf lit) hc.1 0 (defEx t lit)
    (fun p hp => by unfold defEx; rw [ite_eq_left (by omega), Nat.zero_add]) (by have := hc.2.2; omega)
    _ 0 0 k hk rfl rfl (Nat.zero_le _) (Kitten.OrigQ.empty _ he)
  rw [Nat.zero_add] at E
  exact E

/-- The second export loop (identifiers from the size of the first list). -/
theorem exportLoop1 (t : Solver) (lit : Lit) (hc : DefPre t lit) (k : Kitten) (hk : Kitten.DK k ∧ k.status = 0)
    (x0 : UInt32) (hx : x0.toNat = (t.watchesOf lit).size)
    (hq : Kitten.KC (t.watchesOf lit).size (defEx t lit) k) :
    Kitten.KC ((t.watchesOf lit).size + (t.watchesOf (NOT lit)).size) (defEx t lit)
      (exportLoop t (NOT lit) (t.watchesOf (NOT lit)) hc.2.1 0 x0 k hk).1.1 :=
  (exportLoop_kc t (NOT lit) (t.watchesOf (NOT lit)) hc.2.1 (t.watchesOf lit).size (defEx t lit)
    (fun p hp => by unfold defEx; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]) hc.2.2
    _ 0 x0 k hk rfl hx (Nat.zero_le _) hq).1

theorem kittenTrack_klauses (k : Kitten) (h : k.kittenClear.status = 0 ∧ k.kittenClear.learned = false) :
    (k.kittenClear.kittenTrackAntecedents h).klauses = #[] := (Kitten.kittenClear_facts k).1

theorem findDefinition_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} {lit : Lit}
    (H : DefH Φ S P conn t lit) (g : Gates) (hg : g.g0 = #[] ∧ g.g1 = #[]) (hc : DefPre t lit) :
    FGOut Φ S P conn t lit (t.findDefinition lit g hc) := by
  unfold findDefinition
  split
  · exact ⟨H.di, GFr.refl t, fun h => absurd h (by simp), fun _ => hg⟩
  dsimp only
  rw [defSolve_kit t default]
  erw [exportLoop_kit t default, exportLoop_kit t default]
  apply defSolve_spec H g hg
  apply exportLoop1 t lit hc
  · exact (exportLoop0 t lit hc _ _ (by exact kittenTrack_klauses _ _)).2
  · exact (exportLoop0 t lit hc _ _ (by exact kittenTrack_klauses _ _)).1

end Out

theorem defSolve_shape (t : Solver) (lit : Lit) (g : Gates) (k1 : {k : Kitten // Kitten.DK k ∧ k.status = 0}) :
    ∃ (b : Bool) (u : Lit) (k : {k : Kitten // Kitten.KInv k}),
      (t.defSolve lit g k1).2.2 = (if b then t.learnedUnit u else t).endDefinition k := by
  unfold defSolve
  dsimp only
  split
  · split
    · exact ⟨false, lit, _, rfl⟩
    · unfold defExtract
      dsimp only
      exact ⟨_, _, _, rfl⟩
  · exact ⟨false, lit, _, rfl⟩

/-- The solver after `kissat_find_definition`: the kitten and its counters are set, after a unit
  maybe. -/
theorem findDefinition_shape (t : Solver) (lit : Lit) (g : Gates) (hc : DefPre t lit) :
    (t.findDefinition lit g hc).2.2 = t ∨ ∃ (b : Bool) (u : Lit) (k : {k : Kitten // Kitten.KInv k}),
      (t.findDefinition lit g hc).2.2 = (if b then t.learnedUnit u else t).endDefinition k := by
  unfold findDefinition
  split
  · exact Or.inl rfl
  · dsimp only
    rw [defSolve_kit t default]
    exact Or.inr (defSolve_shape t lit g _)

/-! ### `kissat_find_gates` -/

section Gates
variable {Φ : (Nat → Bool) → Prop}

/-- `kissat_find_gates` (gates.c, the model `findGatesG`) meets `FGOut` when the large clauses of
  the watches of `lit` and `NOT lit` are live. -/
theorem findGates_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} (D : DI Φ S P conn s) {lit : Lit}
    (hv : s.ValidLit lit) (hun : ¬ s.IsTrue lit ∧ ¬ s.IsFalse lit) (h0 : ∀ j, s.marks.get! j = 0)
    (hnv : nvF s.flags s.asg (IDX lit).toNat = false)
    (hl0 : ∀ w ∈ (s.watchesOf lit).data.toList, watchIsBinary w = false → s.LiveRef (watchRef w))
    (hl1 : ∀ w ∈ (s.watchesOf (NOT lit)).data.toList, watchIsBinary w = false → s.LiveRef (watchRef w)) :
    FGOut Φ S P conn s lit (s.findGatesG lit) := by
  have hvn : s.ValidLit (NOT lit) := by unfold ValidLit at hv ⊢; rw [IDX_NOT]; exact hv
  -- the watch clauses are implied
  have himp : ∀ l, s.ValidLit l → (∀ w ∈ (s.watchesOf l).data.toList, watchIsBinary w = false →
      s.LiveRef (watchRef w)) → ∀ w ∈ (s.watchesOf l).data.toList, Implied Φ (wcl s l w) := by
    intro l hl hlv w hw
    unfold wcl
    by_cases hb : watchIsBinary w = true
    · rw [ite_eq_left hb]; exact (D.dbin ⟨w, hw, hb, rfl⟩).2.2.2.2.1
    · rw [ite_eq_right hb]; exact D.db _ (hlv w hw (by simpa using hb))
  have himpT : ∀ (t : Solver), GFr s t → ∀ l, s.ValidLit l → (∀ w ∈ (s.watchesOf l).data.toList,
      watchIsBinary w = false → s.LiveRef (watchRef w)) →
      ∀ w ∈ (t.watchesOf l).data.toList, Implied Φ (wcl t l w) := by
    intro t F l hl hlv w hw
    have hwo : t.watchesOf l = s.watchesOf l := by unfold watchesOf; rw [F.watches]
    rw [hwo] at hw
    have := himp l hl hlv w hw
    unfold wcl at this ⊢
    by_cases hb : watchIsBinary w = true
    · rw [ite_eq_left hb] at this ⊢; exact this
    · rw [ite_eq_right hb] at this ⊢
      rw [F.cls _ (hlv w hw (by simpa using hb)).1]; exact this
  unfold findGatesG
  dsimp only
  split
  · exact ⟨D, GFr.refl s, fun h => absurd h (by simp), fun _ => ⟨rfl, rfl⟩⟩
  split
  · exact ⟨D, GFr.refl s, fun h => absurd h (by simp), fun _ => ⟨rfl, rfl⟩⟩
  obtain ⟨C, Ca⟩ := findGatesChain_spec D hv hun h0
  split
  · rename_i g t heq; rw [heq] at C; exact C
  · rename_i g t heq
    rw [heq] at C Ca
    obtain ⟨C1, C2, -, C4⟩ := C
    have hg := C4 rfl
    dsimp only at C1 C2 Ca hg
    split
    · rename_i hc
      have H : DefH Φ S P conn t lit :=
        ⟨C1, by unfold ValidLit at hv ⊢; rw [C2.vars]; exact hv,
          ⟨fun h => hun.1 (by unfold IsTrue at h ⊢; rw [Ca] at h; exact h),
            fun h => hun.2 (by unfold IsFalse at h ⊢; rw [Ca] at h; exact h)⟩,
          by rw [C2.nv lit hv]; exact hnv, himpT t C2 lit hv hl0, himpT t C2 (NOT lit) hvn hl1⟩
      have F := findDefinition_spec H g hg hc
      exact ⟨F.di, C2.trans F.fr, F.gate, F.empty⟩
    · exact ⟨C1, C2, fun h => absurd h (by simp), fun _ => hg⟩

end Gates

end Solver
end LeanKissat
