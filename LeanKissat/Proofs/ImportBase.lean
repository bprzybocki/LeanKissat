import LeanKissat.Proofs.ImportCap
import LeanKissat.Proofs.ImportPKey

/-!
# The add-phase invariants

`ImpBase Φ s` is the invariant between two clauses for a model set `Φ`; `ImpStruct N s` collects
the structural facts that do not depend on `Φ` (array capacities for the `N` declared variables,
a well-formed import map, `vars` = number of imported variables). Importing a new external
variable (`tumble ≠ 0`) keeps both (`newVar_base`, `newVar_struct`). The import map only grows
(`MapExt`).
-/

namespace LeanKissat
namespace Solver
open Std.Sat

/-- `Imported` as a Boolean. -/
def impB (s : Solver) (e : Nat) : Bool :=
  (s.importBits.get! e &&& ImportBits.imported) != 0 && (s.importBits.get! e &&& ImportBits.eliminated) == 0

theorem impB_iff (s : Solver) (e : Nat) : s.impB e = true ↔ s.Imported e := by
  unfold impB Imported; simp

/-- The number of imported external variables among `0 … N`. -/
def nImp (s : Solver) (N : Nat) : Nat := (List.range (N + 1)).countP s.impB

/-- Structural facts of the add phase for `N` declared variables. -/
structure ImpStruct (N : Nat) (s : Solver) : Prop where
  cap : CapOK N s
  imp : ImportOKS s
  bsize : s.importBits.size = s.importLit.size
  range : ∀ e, s.Imported e → 1 ≤ e ∧ e ≤ N
  bits : ∀ e, ¬ s.Imported e → s.importBits.get! e = 0
  count : s.vars.toNat = s.nImp N
  tumble : s.options.tumble = 0 → ∀ e, 1 ≤ e → e ≤ N → s.Imported e

theorem countP_zero_pos (N : Nat) : 1 ≤ (List.range (N + 1)).countP (fun w => w == 0) :=
  List.countP_pos_iff.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩

theorem ImpStruct.vars_le {N : Nat} {s : Solver} (h : ImpStruct N s) : s.vars.toNat ≤ N := by
  have := countP_disj_le s.impB (fun w => w == 0) (fun w ⟨h1, h2⟩ => by
    simp at h2; subst h2; have := (h.range 0 ((impB_iff s 0).mp h1)).1; omega) (N + 1)
  have := countP_zero_pos N
  rw [h.count]; unfold nImp; omega

theorem ImpStruct.small {N : Nat} {s : Solver} (h : ImpStruct N s) : s.vars.toNat < 2 ^ 30 := by
  have := h.vars_le; have := h.cap.small; omega

theorem ImpStruct.marksSize {N : Nat} {s : Solver} (h : ImpStruct N s) : 2 * s.vars.toNat ≤ s.marks.size := by
  have := h.vars_le; have := h.cap.marks; omega

/-- A new external variable in range leaves room for one more internal variable. -/
theorem ImpStruct.room {N : Nat} {s : Solver} (h : ImpStruct N s) {e : Nat} (he1 : 1 ≤ e) (he2 : e ≤ N)
    (hni : ¬ s.Imported e) : s.vars.toNat + 1 ≤ N := by
  have := countP_disj_lt s.impB (fun w => w == 0) (fun w ⟨h1, h2⟩ => by
    simp at h2; subst h2; have := (h.range 0 ((impB_iff s 0).mp h1)).1; omega) e
    (by cases e' : s.impB e
        · rfl
        · exact absurd ((impB_iff s e).mp e') hni) (by simp; omega) (N + 1) (by omega)
  have := countP_zero_pos N
  rw [h.count]; unfold nImp; omega

/-! ### The import map only grows -/

/-- Imported external variables stay imported with the same internal literal. -/
def MapExt (s t : Solver) : Prop := ∀ e, s.Imported e → t.Imported e ∧ t.importLit.get! e = s.importLit.get! e

theorem MapExt.refl (s : Solver) : MapExt s s := fun _ h => ⟨h, rfl⟩

theorem MapExt.trans {a b c : Solver} (h1 : MapExt a b) (h2 : MapExt b c) : MapExt a c := fun e he =>
  ⟨(h2 e (h1 e he).1).1, (h2 e (h1 e he).1).2.trans (h1 e he).2⟩

theorem MapExt.of_eq {s t : Solver} (h1 : t.importLit = s.importLit) (h2 : t.importBits = s.importBits) :
    MapExt s t := fun e he => ⟨by unfold Imported at *; rw [h2]; exact he, by rw [h1]⟩

theorem Agree.of_ext {ι : Nat → Nat} {s t : Solver} (h : MapExt s t) (ha : Agree ι t) : Agree ι s :=
  fun v hv => by rw [← (h _ hv).2]; exact ha v (h _ hv).1

theorem cnfLit_ext {s t : Solver} (h : MapExt s t) {l : Literal Nat} (hi : s.Imported (l.1 + 1)) :
    t.cnfLit l = s.cnfLit l := by
  unfold cnfLit; rw [(h _ hi).2]

/-! ### Literals under the solver's own map -/

theorem IDX_cnfLit (s : Solver) (l : Literal Nat) : IDX (s.cnfLit l) = IDX (s.importLit.get! (l.1 + 1)) := by
  unfold cnfLit; split
  · rfl
  · exact IDX_NOT _

theorem cnfLit_valid {s : Solver} (hok : ImportOK s) {l : Literal Nat} (hi : s.Imported (l.1 + 1)) :
    s.ValidLit (s.cnfLit l) := by
  unfold ValidLit; rw [IDX_cnfLit]; exact (hok.1 _ hi).2.1

theorem cnfLit_validS {s : Solver} (hok : ImportOKS s) {l : Literal Nat} (hi : s.Imported (l.1 + 1)) :
    s.ValidLit (s.cnfLit l) := by
  unfold ValidLit; rw [IDX_cnfLit]; exact (hok.1 _ hi).2.1

theorem NOT_cnfLit (s : Solver) (l : Literal Nat) : NOT (s.cnfLit l) = s.cnfLit (l.1, !l.2) := by
  unfold cnfLit; cases l.2 <;> simp [NOT_NOT]

theorem cnfLit_inj {s : Solver} (hok : ImportOKS s) {l l' : Literal Nat} (h1 : s.Imported (l.1 + 1))
    (h2 : s.Imported (l'.1 + 1)) (h : s.cnfLit l = s.cnfLit l') : l = l' := by
  have e1 := (hok.1 _ h1).2.2.1
  have e2 := (hok.1 _ h2).2.2.1
  have hI : IDX (s.importLit.get! (l.1 + 1)) = IDX (s.importLit.get! (l'.1 + 1)) := by
    rw [← IDX_cnfLit, ← IDX_cnfLit, h]
  have hL : s.importLit.get! (l.1 + 1) = s.importLit.get! (l'.1 + 1) := by rw [e1, e2, hI]
  have hv : l.1 = l'.1 := by have := hok.2 _ _ h1 h2 hL; omega
  have hs : ∀ m : Literal Nat, s.Imported (m.1 + 1) → (s.cnfLit m &&& 1 != 0) = !m.2 := by
    intro m hm
    have em := (hok.1 _ hm).2.2.1
    unfold cnfLit; cases m.2
    · simp only [Bool.false_eq_true, ite_false, Bool.not_false]; rw [sign_NOT, em, sign_LIT]; rfl
    · simp only [ite_true, Bool.not_true]; rw [em]; exact sign_LIT _
  have hb : l.2 = l'.2 := by
    have := hs l h1; rw [h, hs l' h2] at this; exact (Bool.not_inj this).symm
  obtain ⟨a, b⟩ := l; obtain ⟨a', b'⟩ := l'; simp only at hv hb; rw [hv, hb]

/-! ### An injective extension of the import map -/

/-- The import map of `s`, extended injectively to the variables that are not imported. -/
def extMap (s : Solver) (v : Nat) : Nat := if s.impB (v + 1) then s.mapOf v else 2 ^ 30 + v

theorem agree_extMap {s : Solver} (h : ImportOKS s) : Agree s.extMap s := by
  intro v hv
  unfold extMap; rw [ite_eq_left ((impB_iff s _).mpr hv)]
  exact agree_mapOf h v hv

theorem mapOf_lt {s : Solver} (h : ImportOKS s) {v : Nat} (hv : s.Imported (v + 1)) : s.mapOf v < s.vars.toNat :=
  (h.1 _ hv).2.1

theorem extMap_lt {s : Solver} (h : ImportOKS s) (hs : s.vars.toNat ≤ 2 ^ 30) {v : Nat} (hv : v < 2 ^ 30) :
    s.extMap v < 2 ^ 31 := by
  unfold extMap; split
  · rename_i hi; have := mapOf_lt h ((impB_iff s _).mp hi); omega
  · omega

theorem extMap_inj {s : Solver} (h : ImportOKS s) (hs : s.vars.toNat ≤ 2 ^ 30) {v v' : Nat}
    (heq : s.extMap v = s.extMap v') : v = v' := by
  unfold extMap at heq
  split at heq <;> split at heq
  · rename_i h1 h2
    have i1 := (impB_iff s _).mp h1
    have i2 := (impB_iff s _).mp h2
    have e1 := (h.1 _ i1).2.2.1
    have e2 := (h.1 _ i2).2.2.1
    unfold mapOf at heq
    have hI : IDX (s.importLit.get! (v + 1)) = IDX (s.importLit.get! (v' + 1)) := UInt32.toNat_inj.mp heq
    have hL : s.importLit.get! (v + 1) = s.importLit.get! (v' + 1) := by rw [e1, e2, hI]
    have := h.2 _ _ i1 i2 hL; omega
  · rename_i h1 _; have := mapOf_lt h ((impB_iff s _).mp h1); omega
  · rename_i _ h2; have := mapOf_lt h ((impB_iff s _).mp h2); omega
  · omega

/-- A refutation through the extended import map refutes the input. -/
theorem unsat_ext {F : CNF Nat} {s : Solver} (h : ImportOKS s) (hs : s.vars.toNat ≤ 2 ^ 30)
    (hF : ∀ c ∈ F.clauses.toList, ∀ l ∈ c.literals, l.1 < 2 ^ 30) (hu : ¬ ∃ β, PhiF s.extMap F β) : F.Unsat :=
  unsat_of_phiF (fun c hc l hl => extMap_lt h hs (hF c hc l hl))
    (fun _ _ _ _ _ _ _ _ heq => extMap_inj h hs heq) hu

/-! ### The invariant between two clauses -/

/-- The import invariant between two clauses (consistent, not flagged). -/
structure ImpBase (Φ : (Nat → Bool) → Prop) (s : Solver) : Prop where
  search : SearchInv Φ s
  level : s.level = 0
  prop : s.propagate = s.trailL.length
  marks : ∀ j, s.marks.get! j = 0
  cs : s.clauseSatisfied = false
  ct : s.clauseTrivial = false
  csh : s.clauseShrink = false
  incons : s.inconsistent = false
  flags : ¬ Flagged s
  llInv : ∀ i, i < s.lastLearned.size → s.lastLearned[i]! = INVALID_REF
  /-- only irredundant clauses are added -/
  fr : s.firstReducible = INVALID_REF

/-! ### Importing a new external variable -/

section NewVar
variable {N : Nat} {base : Solver} {e : Nat} (ST : Counters) (EM : U32Vec)

theorem newVar_mapExt (hs : ImpStruct N base) (hni : ¬ base.Imported e) :
    MapExt base (newVar base (newIL base e) (newIB base e) ST EM) := by
  intro j hj
  have hne : j ≠ e := fun h => hni (h ▸ hj)
  exact ⟨(newVar_imported base e ST EM j).mpr (Or.inr hj), newIL_get base e j hne (hs.imp.1 j hj).1⟩

theorem ImpStruct.noElim {N : Nat} {s : Solver} (hs : ImpStruct N s) (e : Nat) : ¬ s.ElimImp e := by
  intro h
  have := hs.bits e (fun hi => h.2 hi.2)
  have h1 := h.1
  rw [this] at h1; exact h1 rfl

theorem newVar_noElim {N : Nat} {base : Solver} (hs : ImpStruct N base) (e : Nat) (ST : Counters) (EM : U32Vec)
    (j : Nat) : ¬ (newVar base (newIL base e) (newIB base e) ST EM).ElimImp j := by
  intro h
  unfold ElimImp at h
  have hb : (newVar base (newIL base e) (newIB base e) ST EM).importBits.get! j = (newIB base e).get! j := rfl
  rw [hb, newIB_get] at h
  by_cases hj : j = e
  · rw [ite_eq_left hj] at h; exact h.2 (by decide)
  · rw [ite_eq_right hj] at h
    split at h
    · exact hs.noElim j h
    · exact h.1 (by decide)

theorem newVar_extS {N : Nat} {base : Solver} (hs : ImpStruct N base) (hx : ExtS base) (e : Nat) (ST : Counters)
    (EM : U32Vec) (hni : ¬ base.Imported e) (hsm : base.vars.toNat + 1 < 2 ^ 31)
    (hEI : ∀ v < (newVar base (newIL base e) (newIB base e) ST EM).vars.toNat,
      ∀ w < (newVar base (newIL base e) (newIB base e) ST EM).vars.toNat, EM.get! v = EM.get! w → v = w) :
    ExtS (newVar base (newIL base e) (newIB base e) ST EM) := by
  have hne := newVar_noElim hs e ST EM
  have hok := importOKS_newVar e ST EM hs.imp hs.bsize hni hsm
  have himpb : ∀ j, base.ImpBit j → j ≠ e ∧ (newVar base (newIL base e) (newIB base e) ST EM).ImpBit j := by
    intro j hj
    have hI : base.Imported j := ⟨hj, Classical.byContradiction fun hc => hs.noElim j ⟨hj, hc⟩⟩
    have hje : j ≠ e := fun h => hni (h ▸ hI)
    refine ⟨hje, ?_⟩
    unfold ImpBit at *
    have hb : (newVar base (newIL base e) (newIB base e) ST EM).importBits.get! j = (newIB base e).get! j := rfl
    rw [hb, newIB_get, ite_eq_right hje]
    split
    · exact hj
    · rename_i hsz; rw [ByteArray.get!_oob _ _ (by omega)] at hj; exact absurd rfl hj
  refine ⟨fun j hj => ?_, fun x hx' => ?_, fun x hx' hb => absurd (hx.wit x hx' hb) (hs.noElim _), fun j hj => absurd hj (hne j),
    fun j _ hj _ _ => absurd hj (hne j), fun i hi => ?_, fun j hj => absurd hj (hne j), hEI,
    by show (newIB base e).size = (newIL base e).size; unfold newIB newIL; simp [growU32_size, growBytes_size, hs.bsize]⟩
  rotate_right
  · obtain ⟨j, hj, -⟩ := hx.surj i hi; exact absurd hj (hs.noElim j)
  · have hI : (newVar base (newIL base e) (newIB base e) ST EM).Imported j :=
      ⟨hj, Classical.byContradiction fun hc => hne j ⟨hj, hc⟩⟩
    exact (hok.1 j hI).1
  · obtain ⟨a, b⟩ := hx.lits x hx'
    exact ⟨a, (himpb _ b).2⟩

theorem newVar_extAct {N : Nat} {base : Solver} (hs : ImpStruct N base) (hx : ExtS base) (ha : ExtAct base)
    (e : Nat) (ST : Counters) (EM : U32Vec) (hni : ¬ base.Imported e) :
    ExtAct (newVar base (newIL base e) (newIB base e) ST EM) := by
  intro x hx' hi hlt
  have hb := (hx.lits x hx').2
  have hI : base.Imported x.lit.natAbs := ⟨hb, Classical.byContradiction fun hc => hs.noElim _ ⟨hb, hc⟩⟩
  have hne : x.lit.natAbs ≠ e := fun h => hni (h ▸ hI)
  have hsz : x.lit.natAbs < base.importLit.size := (hs.imp.1 _ hI).1
  have hIL : (newIL base e).get! x.lit.natAbs = base.importLit.get! x.lit.natAbs := newIL_get base e _ hne hsz
  have hlt' : (IDX (base.importLit.get! x.lit.natAbs)).toNat < base.vars.toNat := (hs.imp.1 _ hI).2.1
  show nvF base.flags base.asg (IDX ((newIL base e).get! x.lit.natAbs)).toNat = false
  rw [hIL]
  exact ha x hx' hI hlt'

theorem newVar_base {Φ : (Nat → Bool) → Prop} (hs : ImpStruct N base) (he1 : 1 ≤ e) (he2 : e ≤ N)
    (hni : ¬ base.Imported e) (hb : ImpBase Φ base) :
    ImpBase Φ (newVar base (newIL base e) (newIB base e) ST (newEM base e)) := by
  have hv1 := hs.room he1 he2 hni
  have hr : Room base := hs.cap.room hv1
  have hsm : base.vars.toNat + 1 < 2 ^ 31 := by have := hs.cap.small; omega
  have hN := hs.cap.small
  exact ⟨⟨sinv_newVar _ _ _ _ hb.search.inv hr, hb.search.invS, hb.search.clean, hb.search.clauseEmpty,
    hb.search.incons, hb.search.watching,
    (importOKS_newVar e ST _ hs.imp hs.bsize hni hsm).weak
      (exportOK_newVar e ST hs.imp hb.search.imp.2.1 hni (by omega) (by omega) hsm hs.noElim)
      (newVar_extS hs hb.search.imp.2.2.1 e ST _ hni hsm
        (einj_of_live (exportOK_newVar e ST hs.imp hb.search.imp.2.1 hni (by omega) (by omega) hsm hs.noElim)
          (fun _ _ => newVar_noElim hs e ST _ _) (by rw [newVar_vars _ _ _ _ _ (by omega)]; omega)))
      hb.search.imp.2.2.2.1 hb.search.imp.2.2.2.2,
    ⟨hb.search.marks.1, by rw [newVar_vars _ _ _ _ _ (by omega)]; have := hs.cap.marks; show _ ≤ base.marks.size; omega⟩,
    hb.search.ll, actInv_newVar _ _ _ _ hb.search.inv hr hb.search.act
      (unitsOK_newVar e ST hs.imp hb.search.act.units hni (by omega) (by omega) hsm
        (hb.search.act.core.hi _ (Nat.le_refl _)).1 (hb.search.act.core.hi _ (Nat.le_refl _)).2 hs.noElim)
      (newVar_extAct hs hb.search.imp.2.2.1 hb.search.act.ext e ST _ hni),
    hb.search.x.congr (s := base) rfl rfl rfl, hb.search.levelsEmpty, hb.search.shrinkEmpty, hb.search.anaEmpty,
    hb.search.cap.newVar _ _ _ _ (by have := hs.cap.size; omega) (by omega)⟩,
    hb.level, hb.prop, hb.marks, hb.cs, hb.ct, hb.csh, hb.incons, hb.flags, hb.llInv, hb.fr⟩

theorem newVar_struct (hs : ImpStruct N base) (he1 : 1 ≤ e) (he2 : e ≤ N) (hni : ¬ base.Imported e) :
    ImpStruct N (newVar base (newIL base e) (newIB base e) ST EM) := by
  have hv1 := hs.room he1 he2 hni
  have hsm : base.vars.toNat + 1 < 2 ^ 31 := by have := hs.cap.small; omega
  have hI := newVar_imported base e ST EM
  have hB : ∀ w, w ≠ e → (newVar base (newIL base e) (newIB base e) ST EM).impB w = base.impB w := by
    intro w hw
    apply Bool.eq_iff_iff.mpr
    rw [impB_iff, impB_iff, hI]
    exact ⟨fun h => h.resolve_left hw, Or.inr⟩
  refine ⟨hs.cap.mono (by sz_rfl), importOKS_newVar e ST EM hs.imp hs.bsize hni hsm, ?_, fun j hj => ?_, fun j hj => ?_, ?_, ?_⟩
  · show (newIB base e).size = (newIL base e).size
    unfold newIB newIL; simp [growU32_size, growBytes_size, hs.bsize]
  · rcases (hI j).mp hj with rfl | hj
    · exact ⟨he1, he2⟩
    · exact hs.range j hj
  · have hne : j ≠ e := fun h => hj ((hI j).mpr (Or.inl h))
    have hj' : ¬ base.Imported j := fun h => hj ((hI j).mpr (Or.inr h))
    show (newIB base e).get! j = 0
    rw [newIB_get, ite_eq_right hne]; split
    · exact hs.bits j hj'
    · rfl
  · rw [newVar_vars _ _ _ _ _ (by omega), hs.count]
    unfold nImp
    rw [countP_range_update (fun w => base.impB w) (fun w => (newVar base (newIL base e) (newIB base e) ST EM).impB w) e
      ((impB_iff _ _).mpr ((hI e).mpr (Or.inl rfl)))
      (by cases e' : base.impB e
          · rfl
          · exact absurd ((impB_iff base e).mp e') hni) hB (N + 1) (by omega)]
  · intro ht j h1 h2; exact (hI j).mpr (Or.inr (hs.tumble ht j h1 h2))

end NewVar

/-! ### Adding the literals of a clause -/

/-- The state while the literals `P` of a clause are added (literals under the map of `base`). -/
structure LitPhase (base s : Solver) (P : List (Literal Nat)) : Prop where
  cfr : s = { base with marks := s.marks, clause := s.clause, clauseSatisfied := s.clauseSatisfied, clauseTrivial := s.clauseTrivial, clauseShrink := s.clauseShrink }
  imp : ∀ l ∈ P, base.Imported (l.1 + 1)
  buf : ∀ x ∈ s.clause.view, ∃ l ∈ P, x = base.cnfLit l
  nodup : s.clause.view.Nodup
  unas : ∀ x ∈ s.clause.view, ¬ base.IsTrue x ∧ ¬ base.IsFalse x
  m1 : ∀ x ∈ s.clause.view, s.marks.get! x.toNat = 1 ∧ s.marks.get! (NOT x).toNat = 0xFF
  m2 : ∀ j, s.marks.get! j ≠ 0 → ∃ x ∈ s.clause.view, j = x.toNat ∨ j = (NOT x).toNat
  msize : s.marks.size = base.marks.size
  sat : s.clauseSatisfied = true → ∃ l ∈ P, base.RootTrue (base.cnfLit l)
  triv : s.clauseTrivial = true → ∃ v, (v, true) ∈ P ∧ (v, false) ∈ P
  cover : ∀ l ∈ P, base.cnfLit l ∈ s.clause.view ∨ base.RootFalse (base.cnfLit l) ∨ s.clauseSatisfied = true ∨
    s.clauseTrivial = true

theorem LitPhase.init {Φ : (Nat → Bool) → Prop} {base : Solver} (h : ImpBase Φ base) : LitPhase base base [] := by
  have hc : base.clause.view = [] := by
    apply List.eq_nil_of_length_eq_zero; simp [h.search.clauseEmpty]
  refine ⟨rfl, by simp, by rw [hc]; simp, by rw [hc]; simp, by rw [hc]; simp, by rw [hc]; simp,
    fun j hj => absurd (h.marks j) hj, rfl, fun e => by rw [h.cs] at e; simp at e,
    fun e => by rw [h.ct] at e; simp at e, fun l hl => by simp at hl⟩

theorem LitPhase.eqs {base s : Solver} {P : List (Literal Nat)} (h : LitPhase base s P) :
    s.asg = base.asg ∧ s.vars = base.vars ∧ s.importLit = base.importLit ∧ s.importBits = base.importBits ∧
    s.options = base.options ∧ s.level = base.level := by
  have e := h.cfr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [e])

/-- The literal phase keeps the array capacities of the base. -/
theorem LitPhase.cap {Φ : (Nat → Bool) → Prop} {base s : Solver} {P : List (Literal Nat)} (hb : ImpBase Φ base)
    (h : LitPhase base s P) : CapS s :=
  hb.search.cap.mono (SzMono.of_eq (by rw [h.cfr]) (by rw [h.cfr]) (by rw [h.cfr]) (by rw [h.cfr]) (by rw [h.cfr])
    (by rw [h.cfr]) h.msize (by rw [h.cfr]) (by rw [h.cfr]) (by rw [h.cfr]) (by rw [h.cfr]) (by rw [h.cfr]))
    h.eqs.2.1

/-- Moving the base along an import. -/
theorem LitPhase.rebase {base base1 s s1 : Solver} {P : List (Literal Nat)} (h : LitPhase base s P)
    (hm : MapExt base base1) (hv : base1.asg.values = base.asg.values) (hl : base1.asg.aLevel = base.asg.aLevel)
    (hms : base1.marks.size = base.marks.size)
    (hs1 : s1 = { base1 with marks := s.marks, clause := s.clause, clauseSatisfied := s.clauseSatisfied, clauseTrivial := s.clauseTrivial, clauseShrink := s.clauseShrink }) :
    LitPhase base1 s1 P := by
  have eT : base1.IsTrue = base.IsTrue := by funext x; unfold IsTrue; rw [hv]
  have eF : base1.IsFalse = base.IsFalse := by funext x; unfold IsFalse; rw [hv]
  have eRT : base1.RootTrue = base.RootTrue := by funext x; unfold RootTrue IsTrue lvl; rw [hv, hl]
  have eRF : base1.RootFalse = base.RootFalse := by funext x; unfold RootFalse IsFalse lvl; rw [hv, hl]
  have ec : ∀ l ∈ P, base1.cnfLit l = base.cnfLit l := fun l hl => cnfLit_ext hm (h.imp l hl)
  subst hs1
  refine ⟨rfl, fun l hl => (hm _ (h.imp l hl)).1, fun x hx => ?_, h.nodup, fun x hx => ?_, h.m1, h.m2, ?_,
    fun e => ?_, h.triv, fun l hl => ?_⟩
  · obtain ⟨l, hl, e⟩ := h.buf x hx; exact ⟨l, hl, by rw [ec l hl]; exact e⟩
  · rw [eT, eF]; exact h.unas x hx
  · show s.marks.size = base1.marks.size; rw [hms]; exact h.msize
  · obtain ⟨l, hl, r⟩ := h.sat e; exact ⟨l, hl, by rw [eRT, ec l hl]; exact r⟩
  · rw [ec l hl, eRF]; exact h.cover l hl

theorem extLit_neg (l : Literal Nat) : Decidable.decide (extLit l < 0) = !l.2 := by
  unfold extLit; cases l.2 <;> (simp; try omega)

theorem natAbs_extLit (l : Literal Nat) : (extLit l).natAbs = l.1 + 1 := by
  unfold extLit; split <;> omega

/-- Importing the literal `l` (`kissat_import_literal`). -/
theorem import_step {N : Nat} {base s : Solver} {P : List (Literal Nat)}
    (hs : ImpStruct N base) (h : LitPhase base s P) (l : Literal Nat) (hl : l.1 + 1 ≤ N) :
    ∃ base1 : Solver, (s.importLiteral (extLit l)).1 = base1.cnfLit l ∧
      (s.importLiteral (extLit l)).2 = { base1 with marks := s.marks, clause := s.clause, clauseSatisfied := s.clauseSatisfied, clauseTrivial := s.clauseTrivial, clauseShrink := s.clauseShrink } ∧
      base1.Imported (l.1 + 1) ∧ (∀ Ψ : (Nat → Bool) → Prop, ImpBase Ψ base → ImpBase Ψ base1) ∧ ImpStruct N base1 ∧
      MapExt base base1 ∧ base1.asg = base.asg ∧ base1.arena = base.arena ∧ base1.watches = base.watches ∧
      base1.marks = base.marks := by
  obtain ⟨M, C, a, b, c, rfl⟩ : ∃ M C a b c, s = { base with marks := M, clause := C, clauseSatisfied := a, clauseTrivial := b, clauseShrink := c } :=
    ⟨_, _, _, _, _, h.cfr⟩
  have hn := natAbs_extLit l
  have hsgn : ∀ y : Lit, (if extLit l < 0 then NOT y else y) = if l.2 then y else NOT y := by
    intro y; have := extLit_neg l
    cases e : l.2
    · rw [e] at this; simp at this; simp [this]
    · rw [e] at this; simp at this; rw [ite_eq_right (by omega)]; rfl
  by_cases hi : base.Imported (l.1 + 1)
  · have hok : ImportOKS ({ base with marks := M, clause := C, clauseSatisfied := a, clauseTrivial := b, clauseShrink := c } : Solver) :=
      hs.imp.congr rfl rfl rfl
    have hi' : ({ base with marks := M, clause := C, clauseSatisfied := a, clauseTrivial := b, clauseShrink := c } : Solver).Imported (extLit l).natAbs := by
      rw [hn]; exact hi
    rw [importLiteral_old _ _ hok hi']
    refine ⟨base, ?_, rfl, hi, fun _ h => h, hs, MapExt.refl _, rfl, rfl, rfl, rfl⟩
    show (if extLit l < 0 then NOT (base.importLit.get! (extLit l).natAbs) else base.importLit.get! (extLit l).natAbs) = _
    rw [hn, hsgn]; rfl
  · have ht : base.options.tumble ≠ 0 := fun h0 => hi (hs.tumble h0 _ (by omega) hl)
    have hz : base.importBits.get! (l.1 + 1) = 0 := hs.bits _ hi
    have hv1 := hs.room (by omega) hl hi
    have hsz := hs.cap.size
    unfold importLiteral
    rw [ite_eq_left (by simpa using ht)]
    obtain ⟨ST, eq⟩ := importLiteralAux_new ({ base with marks := M, clause := C, clauseSatisfied := a, clauseTrivial := b, clauseShrink := c } : Solver)
      (extLit l) hs.bsize (by rw [hn]; exact hz) (by show base.vars.toNat + 1 ≤ base.size.toNat; omega)
      (by show base.vars.toNat + 1 < 2 ^ 32; have := hs.cap.small; omega)
    rw [eq]
    refine ⟨newVar base (newIL base (l.1 + 1)) (newIB base (l.1 + 1)) ST (newEM base (l.1 + 1)), ?_, ?_,
      (newVar_imported _ _ _ _ _).mpr (Or.inl rfl),
      fun Ψ hb' => newVar_base ST hs (by omega) hl hi hb', newVar_struct ST _ hs (by omega) hl hi,
      newVar_mapExt ST _ hs hi, rfl, rfl, rfl, rfl⟩
    · show (if extLit l < 0 then NOT (2 * base.vars) else 2 * base.vars) =
        (if l.2 then (newIL base (l.1 + 1)).get! (l.1 + 1) else NOT ((newIL base (l.1 + 1)).get! (l.1 + 1)))
      rw [newIL_get_self, hsgn]
    · simp only [hn]; rfl

/-- The part of `kissat_add` after importing the literal. -/
def addMark (s : Solver) (ilit : Lit) : Solver :=
  let mark := s.mark ilit
  if mark == 0 then
    let value := s.fixedValue ilit
    if vTrue value then { s with clauseSatisfied := true }
    else if vFalse value then { s with clauseShrink := true }
    else
      { s with
        marks := (s.marks.set! ilit.toNat 1).set! (NOT ilit).toNat 0xFF
        clause := s.clause.push ilit }
  else if vFalse mark then { s with clauseTrivial := true }
  else { s with clauseShrink := true }

theorem extLit_ne (l : Literal Nat) : extLit l ≠ 0 := by unfold extLit; split <;> omega

theorem add_eq (s : Solver) (elit : Int) (hs : s.nSearches = 0) (h : elit ≠ 0)
    (hv : elit.natAbs ≤ EXTERNAL_MAX_VAR) :
    s.addP elit = (s.importLiteral elit).2.addMark (s.importLiteral elit).1 := by
  unfold addP
  rw [ite_eq_right (by simp [hs]), ite_eq_right (by simpa using h), ite_eq_right (by omega)]; rfl

/-- Marking an imported literal of the clause. -/
theorem LitPhase.markStep {Φ : (Nat → Bool) → Prop} {N : Nat} {base s : Solver} {P : List (Literal Nat)}
    (hb : ImpBase Φ base) (hs : ImpStruct N base) (h : LitPhase base s P) (l : Literal Nat)
    (hi : base.Imported (l.1 + 1)) : LitPhase base (s.addMark (base.cnfLit l)) (l :: P) := by
  obtain ⟨ea, ev, eil, eib, eo, el⟩ := h.eqs
  have himpP : ∀ l' ∈ l :: P, base.Imported (l'.1 + 1) := by
    intro l' hl'; rcases List.mem_cons.mp hl' with rfl | hl'
    · exact hi
    · exact h.imp l' hl'
  unfold addMark
  generalize hx : base.cnfLit l = x
  have hxv : base.ValidLit x := by rw [← hx]; exact cnfLit_validS hs.imp hi
  have hxlt := validLit_lt hxv
  have hnxlt := validLit_lt (validLit_not hxv)
  have hcore := hb.search.inv.core
  have hmsz : 2 * base.vars.toNat ≤ s.marks.size := by rw [h.msize]; exact hs.marksSize
  have hxx : x ≠ NOT x := by intro e; have := congrArg (· &&& 1) e; simp [NOT] at this; bv_k
  have toN : ∀ a b : Lit, a.toNat = b.toNat → a = b := fun a b e => UInt32.toNat_inj.mp e
  -- the value of `x` and its level
  have hval : s.value x = base.asg.values.get! x.toNat := by unfold value; rw [ea]
  have hlvl0 : (base.asg.values.get! x.toNat ≠ 0) → base.lvl x = 0 := by
    intro hv
    rcases hcore.domain x.toNat with e | e | e
    · exact absurd e hv
    · have := hb.search.inv.levelOK.trueLe x e; rw [hb.level] at this; simp at this; exact this
    · have ht : base.IsTrue (NOT x) := by
        have := (hcore.valCons (NOT x)).1; rw [NOT_NOT] at this; exact this.mpr e
      have := hb.search.inv.levelOK.trueLe _ ht; rw [hb.level, hcore.lvlVar] at this; simp at this; exact this
  have hfix : s.fixedValue x = base.asg.values.get! x.toNat := by
    unfold fixedValue; dsimp only; rw [hval]
    by_cases hv : base.asg.values.get! x.toNat = 0
    · simp [hv]
    · rw [ite_eq_right (by simpa using hv)]
      have h0 := hlvl0 hv
      have : s.level' x = 0 := by unfold level'; rw [ea]; unfold lvl at h0; exact UInt32.toNat_inj.mp (by simpa using h0)
      simp [this]
  have hcfr := h.cfr
  -- flags-only updates
  have upd : ∀ (cs ct csh : Bool), (s.clauseSatisfied = true → cs = true) → (s.clauseTrivial = true → ct = true) →
      (cs = true → ∃ l' ∈ l :: P, base.RootTrue (base.cnfLit l')) → (ct = true → ∃ v, (v, true) ∈ l :: P ∧ (v, false) ∈ l :: P) →
      (base.cnfLit l ∈ s.clause.view ∨ base.RootFalse (base.cnfLit l) ∨ cs = true ∨ ct = true) →
      LitPhase base { s with clauseSatisfied := cs, clauseTrivial := ct, clauseShrink := csh } (l :: P) := by
    intro cs ct csh hcs hct hsat htriv hcov
    refine ⟨by rw [hcfr], himpP, fun y hy => ?_, h.nodup, h.unas, h.m1, h.m2, h.msize, hsat, htriv, fun l' hl' => ?_⟩
    · obtain ⟨l'', hl'', e⟩ := h.buf y hy; exact ⟨l'', List.mem_cons_of_mem _ hl'', e⟩
    · rcases List.mem_cons.mp hl' with rfl | hl'
      · exact hcov
      · rcases h.cover l' hl' with e | e | e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr (Or.inl (hcs e)))
        · exact Or.inr (Or.inr (Or.inr (hct e)))
  by_cases hm0 : (s.mark x == 0) = true
  · rw [ite_eq_left hm0]
    have hm0' : s.marks.get! x.toNat = 0 := by simpa [mark] using hm0
    have hxL : x ∉ s.clause.view := fun hm => by have := (h.m1 x hm).1; rw [hm0'] at this; simp at this
    have hnxL : NOT x ∉ s.clause.view := fun hm => by
      have := (h.m1 _ hm).2; rw [NOT_NOT, hm0'] at this; simp at this
    try dsimp only
    rw [hfix]
    rcases hcore.domain x.toNat with hv | hv | hv
    · -- unassigned: push the literal
      rw [hv]
      simp only [show vTrue 0 = false by rfl, show vFalse 0 = false by rfl, Bool.false_eq_true, ite_false]
      have hT : ¬ base.IsTrue x := by unfold IsTrue; rw [hv]; decide
      have hF : ¬ base.IsFalse x := by unfold IsFalse; rw [hv]; decide
      have hview : (s.clause.push x).view = s.clause.view ++ [x] := U32Vec.view_push _ _
      have hmk : ∀ j, ((s.marks.set! x.toNat 1).set! (NOT x).toNat 0xFF).get! j =
          if j = (NOT x).toNat then 0xFF else if j = x.toNat then 1 else s.marks.get! j := by
        intro j
        rw [ByteArray.get!_set!, ByteArray.get!_set!]
        by_cases e1 : j = (NOT x).toNat
        · simp [e1, show (NOT x).toNat < s.marks.size by omega]
        · simp only [e1, ite_false]
          by_cases e2 : j = x.toNat
          · subst e2; simp [show x.toNat < s.marks.size by omega]; intro e; exact absurd e.symm e1
          · simp [e2, show ¬ (NOT x).toNat = j by omega, show ¬ x.toNat = j by omega]
      refine ⟨by rw [hcfr], himpP, fun y hy => ?_, ?_, fun y hy => ?_, fun y hy => ?_, fun j hj => ?_, by simp [h.msize],
        fun e => ?_, fun e => ?_, fun l' hl' => ?_⟩
      · rw [hview] at hy; rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨l'', hl'', e⟩ := h.buf y hy; exact ⟨l'', List.mem_cons_of_mem _ hl'', e⟩
        · simp at hy; exact ⟨l, List.mem_cons_self .., by rw [hy, hx]⟩
      · rw [hview]; exact List.nodup_append.mpr ⟨h.nodup, by simp, fun a ha b hb e => by
          simp at hb; subst hb; subst e; exact hxL ha⟩
      · rw [hview] at hy; rcases List.mem_append.mp hy with hy | hy
        · exact h.unas y hy
        · simp at hy; rw [hy]; exact ⟨hT, hF⟩
      · rw [hview] at hy; rw [hmk, hmk]
        rcases List.mem_append.mp hy with hy | hy
        · have hyx : y ≠ x := fun e => hxL (e ▸ hy)
          have hynx : y ≠ NOT x := fun e => hnxL (e ▸ hy)
          have hnyx : NOT y ≠ x := fun e => hnxL (by rw [← e, NOT_NOT]; exact hy)
          have hnynx : NOT y ≠ NOT x := fun e => hyx (by rw [← NOT_NOT y, e, NOT_NOT])
          rw [ite_eq_right (fun e => hynx (toN _ _ e)), ite_eq_right (fun e => hyx (toN _ _ e)),
            ite_eq_right (fun e => hnynx (toN _ _ e)), ite_eq_right (fun e => hnyx (toN _ _ e))]
          exact h.m1 y hy
        · simp at hy; subst hy
          rw [ite_eq_right (fun e => hxx (toN _ _ e)), ite_eq_left rfl, ite_eq_left rfl]; exact ⟨rfl, rfl⟩
      · rw [hmk] at hj
        rw [hview]
        by_cases e1 : j = (NOT x).toNat
        · exact ⟨x, by simp, Or.inr e1⟩
        · by_cases e2 : j = x.toNat
          · exact ⟨x, by simp, Or.inl e2⟩
          · rw [ite_eq_right e1, ite_eq_right e2] at hj
            obtain ⟨y, hy, hj'⟩ := h.m2 j hj
            exact ⟨y, List.mem_append_left _ hy, hj'⟩
      · obtain ⟨l', hl', hr⟩ := h.sat e; exact ⟨l', List.mem_cons_of_mem _ hl', hr⟩
      · obtain ⟨v, h1, h2⟩ := h.triv e; exact ⟨v, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
      · rw [hview]
        rcases List.mem_cons.mp hl' with rfl | hl'
        · left; rw [hx]; simp
        · rcases h.cover l' hl' with e | e | e | e
          · exact Or.inl (List.mem_append_left _ e)
          · exact Or.inr (Or.inl e)
          · exact Or.inr (Or.inr (Or.inl e))
          · exact Or.inr (Or.inr (Or.inr e))
    · -- root-true: satisfied
      rw [hv]
      simp only [show vTrue VAL_TRUE = true by rfl, ite_true]
      have hr : base.RootTrue x := ⟨hv, hlvl0 (by rw [hv]; decide)⟩
      exact upd true s.clauseTrivial s.clauseShrink (fun _ => rfl) id (fun _ => ⟨l, List.mem_cons_self .., by rw [hx]; exact hr⟩)
        (fun e => by obtain ⟨v, h1, h2⟩ := h.triv e; exact ⟨v, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩)
        (Or.inr (Or.inr (Or.inl rfl)))
    · -- root-false: dropped
      rw [hv]
      simp only [show vTrue VAL_FALSE = false by rfl, show vFalse VAL_FALSE = true by rfl, Bool.false_eq_true, ite_false,
        ite_true]
      have hr : base.RootFalse x := ⟨hv, hlvl0 (by rw [hv]; decide)⟩
      exact upd s.clauseSatisfied s.clauseTrivial true id id
        (fun e => by obtain ⟨l', hl', hr'⟩ := h.sat e; exact ⟨l', List.mem_cons_of_mem _ hl', hr'⟩)
        (fun e => by obtain ⟨v, h1, h2⟩ := h.triv e; exact ⟨v, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩)
        (Or.inr (Or.inl (by rw [hx]; exact hr)))
  · rw [ite_eq_right hm0]
    have hm0' : s.marks.get! x.toNat ≠ 0 := by simpa [mark] using hm0
    obtain ⟨y, hy, hj⟩ := h.m2 _ hm0'
    by_cases hmf : vFalse (s.mark x) = true
    · rw [ite_eq_left hmf]
      have hmf' : s.marks.get! x.toNat = 0xFF := by simpa [mark, vFalse] using hmf
      -- `x = NOT y` for a literal `y` of the clause
      have hxy : x = NOT y := by
        rcases hj with e | e
        · have := (h.m1 y hy).1; rw [← toN _ _ e, hmf'] at this; simp at this
        · exact toN _ _ e
      obtain ⟨l', hl', hy'⟩ := h.buf y hy
      have hll : l' = (l.1, !l.2) := by
        apply cnfLit_inj hs.imp (h.imp l' hl') (l' := (l.1, !l.2)) hi
        rw [← hy', ← NOT_cnfLit, hx, hxy, NOT_NOT]
      exact upd s.clauseSatisfied true s.clauseShrink id (fun _ => rfl)
        (fun e => by obtain ⟨l'', hl'', hr'⟩ := h.sat e; exact ⟨l'', List.mem_cons_of_mem _ hl'', hr'⟩)
        (fun _ => ⟨l.1, by
          cases hb2 : l.2
          · exact List.mem_cons_of_mem _ (by rw [hll, hb2] at hl'; exact hl')
          · exact List.mem_cons.mpr (Or.inl (by rw [← hb2]))
          , by
          cases hb2 : l.2
          · exact List.mem_cons.mpr (Or.inl (by rw [← hb2]))
          · exact List.mem_cons_of_mem _ (by rw [hll, hb2] at hl'; exact hl')⟩)
        (Or.inr (Or.inr (Or.inr rfl)))
    · rw [ite_eq_right hmf]
      have hxy : x = y := by
        rcases hj with e | e
        · exact toN _ _ e
        · exfalso; apply hmf
          have := (h.m1 y hy).2; rw [← toN _ _ e] at this; simp [mark, vFalse, this]
      exact upd s.clauseSatisfied s.clauseTrivial true id id
        (fun e => by obtain ⟨l'', hl'', hr'⟩ := h.sat e; exact ⟨l'', List.mem_cons_of_mem _ hl'', hr'⟩)
        (fun e => by obtain ⟨v, h1, h2⟩ := h.triv e; exact ⟨v, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩)
        (Or.inl (by rw [hx, hxy]; exact hy))

theorem LitPhase.step {Φ : (Nat → Bool) → Prop} {N : Nat} {base s : Solver} {P : List (Literal Nat)}
    (hb : ImpBase Φ base) (hs : ImpStruct N base) (h : LitPhase base s P) (l : Literal Nat) (hl : l.1 + 1 ≤ N)
    (hs0 : s.nSearches = 0) :
    ∃ base1, LitPhase base1 (s.addP (extLit l)) (l :: P) ∧ (∀ Ψ : (Nat → Bool) → Prop, ImpBase Ψ base → ImpBase Ψ base1) ∧
      ImpStruct N base1 ∧ MapExt base base1 ∧ base1.asg = base.asg ∧ base1.arena = base.arena ∧
      base1.watches = base.watches := by
  obtain ⟨base1, e1, e2, hi, hB, hS, hM, ea, ear, ew, em⟩ := import_step hs h l hl
  have h1 : LitPhase base1 (s.importLiteral (extLit l)).2 P := h.rebase hM (by rw [ea]) (by rw [ea]) (by rw [em]) e2
  have hN := hs.cap.small
  rw [add_eq s _ hs0 (extLit_ne l) (by rw [natAbs_extLit, EXTERNAL_MAX_VAR_eq]; omega), e1]
  exact ⟨base1, LitPhase.markStep (hB Φ hb) hS h1 l hi, hB, hS, hM, ea, ear, ew⟩

theorem LitPhase.fold {Φ : (Nat → Bool) → Prop} {N : Nat} :
    ∀ (L : List (Literal Nat)) (base s : Solver) (P : List (Literal Nat)), ImpBase Φ base → ImpStruct N base →
      LitPhase base s P → (∀ l ∈ L, l.1 + 1 ≤ N) → s.nSearches = 0 →
      ∃ base', LitPhase base' (L.foldl (fun s l => s.addP (extLit l)) s) (L.reverse ++ P) ∧
        (∀ Ψ : (Nat → Bool) → Prop, ImpBase Ψ base → ImpBase Ψ base') ∧ ImpStruct N base' ∧ MapExt base base' ∧
        base'.asg = base.asg ∧ base'.arena = base.arena ∧ base'.watches = base.watches := by
  intro L
  induction L with
  | nil => intro base s P hb hs h _ _; exact ⟨base, by simpa using h, fun _ h => h, hs, MapExt.refl _, rfl, rfl, rfl⟩
  | cons l L ih =>
    intro base s P hb hs h hL hs0
    obtain ⟨b1, h1, hB1, hS1, hM1, a1, r1, w1⟩ := h.step hb hs l (hL l (List.mem_cons_self ..)) hs0
    obtain ⟨b2, h2, hB2, hS2, hM2, a2, r2, w2⟩ := ih b1 _ (l :: P) (hB1 Φ hb) hS1 h1
      (fun l' hl' => hL l' (List.mem_cons_of_mem _ hl')) (by rw [(PKey.searches (add_pk s _)), hs0])
    exact ⟨b2, by simpa using h2, fun Ψ h => hB2 Ψ (hB1 Ψ h), hS2, hM1.trans hM2, a2.trans a1, r2.trans r1, w2.trans w1⟩

end Solver
end LeanKissat
