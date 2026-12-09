import LeanKissat.Proofs.ElimUnit

/-!
# Dense propagation (`propdense.c`)

`kissat_dense_propagate` propagates the trail over the binary watches and the occurrences of the
connected clauses: it keeps the invariant of dense mode (`densePropagate_spec`), or finds an
implied clause with only root-false literals.
-/

namespace LeanKissat
namespace Solver

/-! ### Scanning a clause -/

/-- The outcome of the scan of a large clause in `non_watching_propagate_literal`. -/
def ScanOK (s : Solver) (c : Ref) (notLit : Lit) : DScan → Prop
  | .sat => ∃ y ∈ s.clauseL c, s.IsTrue y
  | .cnt 0 _ => ∀ y ∈ s.clauseL c, y ≠ notLit → s.IsFalse y
  | .cnt 1 u => u ∈ s.clauseL c ∧ ¬ s.IsTrue u ∧ ¬ s.IsFalse u ∧ ∀ y ∈ s.clauseL c, y ≠ notLit → y ≠ u → s.IsFalse y
  | .cnt _ _ => ∃ y ∈ s.clauseL c, ¬ s.IsTrue y ∧ ¬ s.IsFalse y

theorem mem_clauseL_iff {s : Solver} {c : Ref} {y : Lit} :
    y ∈ s.clauseL c ↔ ∃ k, k < (s.arena.size c).toNat ∧ s.arena.lit c k = y := by
  unfold clauseL; simp [List.mem_map, List.mem_range]

theorem denseScan_spec {s : Solver} (hc : s.Core) (c : Ref) (notLit : Lit) :
    ∀ m i nonFalse unit, (s.arena.size c).toNat - i = m →
      (nonFalse = 0 → ∀ k < i, s.arena.lit c k ≠ notLit → s.IsFalse (s.arena.lit c k)) →
      (nonFalse = 1 → unit ∈ s.clauseL c ∧ ¬ s.IsTrue unit ∧ ¬ s.IsFalse unit ∧
        ∀ k < i, s.arena.lit c k ≠ notLit → s.arena.lit c k ≠ unit → s.IsFalse (s.arena.lit c k)) →
      nonFalse ≤ 1 →
      ScanOK s c notLit (s.denseScan c notLit i nonFalse unit) := by
  intro m
  induction m with
  | zero =>
    intro i nonFalse unit hm h0 h1 hle
    rw [denseScan, ite_eq_right (by omega)]
    rcases (show nonFalse = 0 ∨ nonFalse = 1 by omega) with e | e
    · subst e
      intro y hy hne
      obtain ⟨k, hk, rfl⟩ := mem_clauseL_iff.mp hy
      exact h0 rfl k (by omega) hne
    · subst e
      obtain ⟨a1, a2, a3, a4⟩ := h1 rfl
      refine ⟨a1, a2, a3, fun y hy hne hnu => ?_⟩
      obtain ⟨k, hk, rfl⟩ := mem_clauseL_iff.mp hy
      exact a4 k (by omega) hne hnu
  | succ m ih =>
    intro i nonFalse unit hm h0 h1 hle
    have hi : i < (s.arena.size c).toNat := by omega
    rw [denseScan, ite_eq_left hi]
    dsimp only
    have hmem : s.arena.lit c i ∈ s.clauseL c := mem_clauseL_iff.mpr ⟨i, hi, rfl⟩
    have step : ∀ nf u, (nf = 0 → ∀ k < i + 1, s.arena.lit c k ≠ notLit → s.IsFalse (s.arena.lit c k)) →
        (nf = 1 → u ∈ s.clauseL c ∧ ¬ s.IsTrue u ∧ ¬ s.IsFalse u ∧
          ∀ k < i + 1, s.arena.lit c k ≠ notLit → s.arena.lit c k ≠ u → s.IsFalse (s.arena.lit c k)) →
        nf ≤ 1 → ScanOK s c notLit (s.denseScan c notLit (i + 1) nf u) :=
      fun nf u a b d => ih (i + 1) nf u (by omega) a b d
    by_cases e1 : (s.arena.lit c i == notLit) = true
    · rw [ite_eq_left e1]
      have e1' : s.arena.lit c i = notLit := by simpa using e1
      refine step nonFalse unit (fun e k hk hne => ?_) (fun e => ?_) hle
      · by_cases hki : k = i
        · subst hki; exact absurd e1' hne
        · exact h0 e k (by omega) hne
      · obtain ⟨a1, a2, a3, a4⟩ := h1 e
        refine ⟨a1, a2, a3, fun k hk hne hnu => ?_⟩
        by_cases hki : k = i
        · subst hki; exact absurd e1' hne
        · exact a4 k (by omega) hne hnu
    rw [ite_eq_right e1]
    have e1' : s.arena.lit c i ≠ notLit := by simpa using e1
    by_cases e2 : vNeg (s.value (s.arena.lit c i)) = true
    · rw [ite_eq_left e2]
      have hf : s.IsFalse (s.arena.lit c i) := (vneg_val hc _).mp e2
      refine step nonFalse unit (fun e k hk hne => ?_) (fun e => ?_) hle
      · by_cases hki : k = i
        · subst hki; exact hf
        · exact h0 e k (by omega) hne
      · obtain ⟨a1, a2, a3, a4⟩ := h1 e
        refine ⟨a1, a2, a3, fun k hk hne hnu => ?_⟩
        by_cases hki : k = i
        · subst hki; exact hf
        · exact a4 k (by omega) hne hnu
    rw [ite_eq_right e2]
    have hnf : ¬ s.IsFalse (s.arena.lit c i) := fun h => e2 ((vneg_val hc _).mpr h)
    by_cases e3 : vPos (s.value (s.arena.lit c i)) = true
    · rw [ite_eq_left e3]
      exact ⟨_, hmem, (vpos_val hc _).mp e3⟩
    rw [ite_eq_right e3]
    have hnt : ¬ s.IsTrue (s.arena.lit c i) := fun h => e3 ((vpos_val hc _).mpr h)
    by_cases e4 : (nonFalse == 0) = true
    · rw [ite_eq_left e4]
      have e4' : nonFalse = 0 := by simpa using e4
      refine step 1 (s.arena.lit c i) (fun e => absurd e (by simp)) (fun _ => ⟨hmem, hnt, hnf, fun k hk hne hnu => ?_⟩)
        (by omega)
      by_cases hki : k = i
      · subst hki; exact absurd rfl hnu
      · exact h0 e4' k (by omega) hne
    · rw [ite_eq_right e4]
      exact ⟨_, hmem, hnt, hnf⟩


/-! ### The propagation position is not read by the dense propagation -/

theorem learnedUnit_prop (s : Solver) (x : Lit) (q : Nat) :
    ({ s with propagate := q } : Solver).learnedUnit x = { s.learnedUnit x with propagate := q } := by
  obtain ⟨f1, f2, f3, -⟩ := learnedUnit_fields s x
  calc ({ s with propagate := q } : Solver).learnedUnit x
      = ({ s with arena := s.arena, watches := s.watches, watching := s.watching, propagate := q, marks := s.marks } : Solver).learnedUnit x := rfl
    _ = { s.learnedUnit x with arena := s.arena, watches := s.watches, watching := s.watching, propagate := q, marks := s.marks } :=
        learnedUnit_aww s x _ _ _ _ _
    _ = { s.learnedUnit x with propagate := q } := by rw [← f1, ← f2, ← f3, ← learnedUnit_marksEq s x]

theorem markRemovedLiteral_prop (s : Solver) (l : Lit) (q : Nat) :
    ({ s with propagate := q } : Solver).markRemovedLiteral l = { s.markRemovedLiteral l with propagate := q } := by
  unfold markRemovedLiteral
  dsimp only [varFlags]
  by_cases h1 : (s.flags.get! (IDX l).toNat &&& VarFlags.fixed != 0) = true
  · simp only [h1, ite_true]
  · simp only [h1, Bool.false_eq_true, ite_false]
    by_cases h2 : (s.flags.get! (IDX l).toNat &&& VarFlags.eliminate == 0) = true
    · simp only [h2, ite_true]; rfl
    · simp only [h2, Bool.false_eq_true, ite_false]

theorem foldl_markRemoved_prop (q : Nat) : ∀ (L : List Lit) (s : Solver),
    L.foldl markRemovedLiteral ({ s with propagate := q } : Solver) = { L.foldl markRemovedLiteral s with propagate := q } := by
  intro L
  induction L with
  | nil => intro s; rfl
  | cons x L ih => intro s; simp only [List.foldl_cons]; rw [markRemovedLiteral_prop, ih]

theorem markClauseAsGarbage_prop (s : Solver) (r : Ref) (q : Nat) :
    ({ s with propagate := q } : Solver).markClauseAsGarbage r = { s.markClauseAsGarbage r with propagate := q } := by
  unfold markClauseAsGarbage
  dsimp only
  cases hred : s.arena.redundant r
  · simp only [Bool.not_false, ite_true]
    unfold markRemovedLiterals
    rw [← Array.foldl_toList, ← Array.foldl_toList, foldl_markRemoved_prop]
    generalize (s.arena.lits r).toList.foldl markRemovedLiteral s = u
    unfold decClause; split <;> rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    unfold decClause; split <;> rfl

/-! ### Root facts of dense mode -/

section Root
variable {Φ : (Nat → Bool) → Prop} {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver}

theorem DI.core (h : DI Φ S P conn t) : t.Core := core_congr (t := t) (v := dsh t) rfl rfl h.shd.inv.core

theorem DI.lvl0 (h : DI Φ S P conn t) {y : Lit} (hy : t.IsTrue y) : t.lvl y = 0 := by
  have h' := h.shd.inv.levelOK.trueLe y hy
  rw [show (dsh t).level = 0 from h.level] at h'
  show (dsh t).lvl y = 0
  simpa using h'

theorem DI.lvl0F (h : DI Φ S P conn t) {y : Lit} (hy : t.IsFalse y) : t.lvl y = 0 := by
  have hT : t.IsTrue (NOT y) := (h.core.valCons (NOT y)).1.mpr (by rw [NOT_NOT]; exact hy)
  have := h.lvl0 hT
  unfold lvl at this ⊢; rw [IDX_NOT] at this; exact this

/-- The negation of a false literal is implied. -/
theorem DI.notImplied (h : DI Φ S P conn t) {y : Lit} (hy : t.IsFalse y) : Implied Φ [NOT y] := by
  have hT : t.IsTrue (NOT y) := (h.core.valCons (NOT y)).1.mpr (by rw [NOT_NOT]; exact hy)
  exact h.shd.inv.roots _ hT (h.lvl0 hT)

/-- An implied clause whose literals other than `u` are false implies `u`. -/
theorem DI.unit_of (h : DI Φ S P conn t) {c : List Lit} {u : Lit} (hi : Implied Φ c)
    (hf : ∀ y ∈ c, y ≠ u → t.IsFalse y) : Implied Φ [u] := by
  intro β hβ
  obtain ⟨x, hx, hv⟩ := hi β hβ
  by_cases e : x = u
  · exact ⟨u, by simp, e ▸ hv⟩
  · exfalso
    obtain ⟨z, hz, hv'⟩ := h.notImplied (hf x hx e) β hβ
    simp at hz; subst hz; rw [litVal_NOT, hv] at hv'; simp at hv'

/-- An implied clause with only false literals: the formula is unsatisfiable. -/
theorem DI.unsat_of (h : DI Φ S P conn t) {c : List Lit} (hi : Implied Φ c)
    (hf : ∀ y ∈ c, t.IsFalse y) : ¬ ∃ β, Φ β := by
  rintro ⟨β, hβ⟩
  obtain ⟨x, hx, hv⟩ := hi β hβ
  obtain ⟨z, hz, hv'⟩ := h.notImplied (hf x hx) β hβ
  simp at hz; subst hz; rw [litVal_NOT, hv] at hv'; simp at hv'

/-- The binary clauses of the dense watch lists are implied, active and symmetric. -/
theorem DI.dbin (h : DI Φ S P conn t) {a b : Lit} (hab : DBin t a b) :
    DBin t b a ∧ t.ValidLit a ∧ t.ValidLit b ∧ a ≠ b ∧ Implied Φ [a, b] ∧
    nvF t.flags t.asg (IDX a).toNat = false ∧ nvF t.flags t.asg (IDX b).toNat = false := by
  have hab' : (dsh t).BinWatched a b := (dsh_bin t a b).mpr hab
  obtain ⟨k1, k2, k3, k4⟩ := h.shd.inv.ws.bin a b hab'
  have hdb : (dsh t).InDB [a, b] := Or.inr ⟨a, b, hab', rfl⟩
  have hd := h.shd.act.db [a, b] hdb
  exact ⟨(dsh_bin t b a).mp k1, k2, k3, k4, h.shd.inv.db [a, b] hdb, hd a (by simp) k2, hd b (by simp) k3⟩

end Root

/-! ### Advancing the propagation position -/

section Advance
variable {Φ : (Nat → Bool) → Prop}

theorem SearchInv.setProp {s : Solver} (hS : SearchInv Φ s) {q : Nat} (h1 : s.propagate ≤ q)
    (h2 : q ≤ s.trailL.length) (hinv : ∀ c, s.InDB c → s.InvSAt q c) : SearchInv Φ { s with propagate := q } :=
  ⟨hS.inv.setProp h1 h2, fun c hc => hinv c hc, hS.clean, hS.clauseEmpty, hS.incons, hS.watching, hS.imp, hS.marks,
    hS.ll, ActInv.of_key (s := s) (actKey_eq rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) rfl rfl) hS.act,
    XInv.congr (s := s) rfl rfl rfl hS.x, hS.levelsEmpty, hS.shrinkEmpty⟩

theorem propFalseAt_succ {s : Solver} {P : Nat} {x n : Lit} (hn : s.trailL[P]? = some (NOT n)) {k : Nat}
    (h : s.PropFalseAt (P + 1) x k) : s.PropFalseAt P x k ∨ x = n := by
  obtain ⟨hf, ⟨p, hp, hlt, hk⟩ | h2⟩ := h
  · by_cases e : p = P
    · rw [e, hn] at hp
      right
      have e2 := congrArg NOT (Option.some.inj hp)
      rw [NOT_NOT, NOT_NOT] at e2; exact e2.symm
    · left; exact ⟨hf, Or.inl ⟨p, hp, by omega, hk⟩⟩
  · left; exact ⟨hf, Or.inr h2⟩

/-- The watch invariant of a binary clause after propagating the negation of `n`, if the other
  literal of every occurrence of `n` is true. -/
theorem invSAt_bin_succ {s : Solver} {P : Nat} {n a b : Lit} (hc : s.Core) (hn : s.trailL[P]? = some (NOT n))
    (hl0 : ∀ y, s.IsTrue y → s.lvl y = 0)
    (ha : b = n → s.IsTrue a) (hb : a = n → s.IsTrue b) (h : s.InvSAt P [a, b]) : s.InvSAt (P + 1) [a, b] := by
  refine ⟨fun w0 w1 rest he k0 k1 h0 h1 => ?_, fun a' b' he k hb' hl => ?_⟩
  · simp only [List.cons.injEq] at he
    obtain ⟨e0, e1, e2⟩ := he
    rw [← e0] at h0; rw [← e1] at h1
    rcases propFalseAt_succ hn h0 with g0 | g0
    · rcases propFalseAt_succ hn h1 with g1 | g1
      · exact h.1 _ _ _ rfl k0 k1 g0 g1
      · exact absurd ⟨ha g1, g0.1⟩ (hc.valCons a).2
    · exact absurd ⟨hb g0, h1.1⟩ (hc.valCons b).2
  · simp only [List.cons.injEq] at he
    obtain ⟨-, e1, -⟩ := he
    rw [← e1] at hb' hl
    rcases propFalseAt_succ hn hb' with g | g
    · exact h.2 _ _ rfl k g hl
    · exact ⟨a, by simp, ha g, by rw [hl0 a (ha g)]; exact Nat.zero_le _⟩

/-- The shadow after propagating a trail literal whose negation `n` only has true binary
  neighbours. -/
theorem shadow_advance {t : Solver} (hY : SearchInv Φ (dsh t)) (hlay : t.arena.Layout) (hl : t.level = 0)
    (hi : t.propagate < t.trailL.length) {n : Lit} (hn : t.trailL[t.propagate]? = some (NOT n))
    (hb : ∀ a, DBin t n a → t.IsTrue a) : SearchInv Φ (dsh { t with propagate := t.propagate + 1 }) := by
  have hl0 : ∀ y, (dsh t).IsTrue y → (dsh t).lvl y = 0 := fun y hy => by
    have h' := hY.inv.levelOK.trueLe y hy
    rw [show (dsh t).level = 0 from hl] at h'
    simpa using h'
  show SearchInv Φ { dsh t with propagate := t.propagate + 1 }
  refine hY.setProp (Nat.le_succ _) hi (fun c hc' => ?_)
  rcases hc' with ⟨r, hr, -⟩ | ⟨a, b, hab, rfl⟩
  · exact absurd hr (sh_noLive (s := t) hlay r)
  · have hab' := (dsh_bin t a b).mp hab
    have hba := (dsh_bin t b a).mp (hY.inv.ws.bin a b hab).1
    exact invSAt_bin_succ (s := dsh t) hY.inv.core hn hl0 (fun e => hb a (e ▸ hba)) (fun e => hb b (e ▸ hab'))
      (hY.invS _ (Or.inr ⟨a, b, hab, rfl⟩))

theorem DI.setProp {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) {q P' : Nat}
    (hshd : SearchInv Φ (dsh { t with propagate := q })) (hP' : P' ≤ q) (hpc : conn = true → P' = q)
    (hgood : ∀ r, t.LiveRef r → t.arena.redundant r = false → DGood t P' r) :
    DI Φ S P' conn { t with propagate := q } :=
  ⟨hshd, h.lay, h.level, h.incons, h.dense, hP', hpc, h.occ, h.hiw, h.live, h.db, h.act, h.ract, h.conn, hgood, h.red,
    h.cov.trans (TRel.of_tau (fun _ hτ => ⟨hτ.neg, fun d hd => hτ.irr d hd, fun y hy => hτ.roots y hy⟩) rfl rfl rfl),
    h.li, h.fr, h.taut, h.btaut⟩

end Advance

/-! ### Facts preserved by the watch loop -/

section Watch
variable {Φ : (Nat → Bool) → Prop}

theorem DGood.congr {t u : Solver} {P : Nat} {r : Ref} (ha : u.asg = t.asg) (hc : u.clauseL r = t.clauseL r)
    (h : DGood t P r) : DGood u P r := by
  have eT : ∀ y, u.IsTrue y ↔ t.IsTrue y := fun y => by simp only [IsTrue, ha]
  have eF : ∀ y, u.IsFalse y ↔ t.IsFalse y := fun y => by simp only [IsFalse, ha]
  have eL : u.trailL = t.trailL := by simp only [trailL, ha]
  rcases h with ⟨y, hy, hyt⟩ | ⟨y, hy, hy'⟩
  · exact Or.inl ⟨y, by rw [hc]; exact hy, (eT y).mpr hyt⟩
  · refine Or.inr ⟨y, by rw [hc]; exact hy, ?_⟩
    rw [eF, eL]; exact hy'

theorem isTrue_learnedUnit {t : Solver} (hc : t.Core) {x : Lit} (hx : t.ValidLit x) (hun : ¬ t.IsFalse x)
    {y : Lit} (hy : t.IsTrue y) : (t.learnedUnit x).IsTrue y :=
  (learnedUnit_isTrue hc hx y).mpr (Or.inr ⟨fun e => by
    rw [e] at hy; exact hun ((hc.valCons (NOT x)).1.mp hy |> fun h' => by rw [NOT_NOT] at h'; exact h'), hy⟩)

theorem dgood_learnedUnit {t : Solver} {P : Nat} {r : Ref} (hc : t.Core) {x : Lit} (hx : t.ValidLit x)
    (hun : ¬ t.IsTrue x ∧ ¬ t.IsFalse x) (hP : P ≤ t.trailL.length) (h : DGood t P r) :
    DGood (t.learnedUnit x) P r := by
  obtain ⟨f1, -, -, -⟩ := learnedUnit_fields t x
  have hF := learnedUnit_isFalse hc hx
  have hTr := learnedUnit_trailL t x
  have hcl : (t.learnedUnit x).clauseL r = t.clauseL r := by unfold clauseL; rw [f1]
  rcases h with ⟨y, hy, hyt⟩ | ⟨y, hy, hy'⟩
  · exact Or.inl ⟨y, by rw [hcl]; exact hy, isTrue_learnedUnit hc hx hun.2 hyt⟩
  · refine Or.inr ⟨y, by rw [hcl]; exact hy, ?_⟩
    rcases hy' with hnf | ⟨p, hp, hpe⟩
    · by_cases hf' : (t.learnedUnit x).IsFalse y
      · right
        rcases (hF y).mp hf' with e | ⟨_, hf⟩
        · refine ⟨t.trailL.length, hP, ?_⟩
          rw [hTr, e, NOT_NOT]; simp
        · exact absurd hf hnf
      · exact Or.inl hf'
    · right
      refine ⟨p, hp, ?_⟩
      rw [hTr]
      have hpl' : p < t.trailL.length := (List.getElem?_eq_some_iff.mp hpe).1
      rw [List.getElem?_append_left hpl']; exact hpe

/-- The live clauses after marking a clause as garbage. -/
theorem mcg_live {t : Solver} (hlay : t.arena.Layout) {r : Ref} (hr : r ∈ t.refsL) {r' : Ref}
    (h : (t.markClauseAsGarbage r).LiveRef r') :
    r' ≠ r ∧ t.LiveRef r' ∧ (t.markClauseAsGarbage r).clauseL r' = t.clauseL r' ∧
      (t.markClauseAsGarbage r).arena.redundant r' = t.arena.redundant r' := by
  obtain ⟨-, m2, -, -⟩ := markClauseAsGarbage_lf t r
  obtain ⟨G, hg, hother⟩ := setGarbage_gset hlay hr
  obtain ⟨h1, h2⟩ := h
  have h1' : r' ∈ t.refsL := by
    have := h1; unfold refsL at this ⊢; rw [m2, G.chain hlay] at this; exact this
  have hne : r' ≠ r := by
    intro e; rw [e, m2, hg] at h2; simp at h2
  refine ⟨hne, ⟨h1', ?_⟩, ?_, ?_⟩
  · rw [m2, garbage_of_word0 (hother r' h1' hne)] at h2; exact h2
  · rw [clauseL_eq_litsL, clauseL_eq_litsL, m2, (G.size hlay h1').2.2]
  · rw [m2, (G.flags h1').1]

theorem mcg_asg (t : Solver) (r : Ref) : (t.markClauseAsGarbage r).asg = t.asg := by
  rw [markClauseAsGarbage_shape]

theorem mcg_prop' (t : Solver) (r : Ref) : (t.markClauseAsGarbage r).propagate = t.propagate := by
  rw [markClauseAsGarbage_shape]

theorem mcg_vars (t : Solver) (r : Ref) : (t.markClauseAsGarbage r).vars = t.vars := by
  rw [markClauseAsGarbage_shape]

/-- The watches of `ws` before position `j` are processed for the propagation of trail position
  `i`: the other literals of the binary watches are true, the live clauses of the occurrences are
  good from position `i + 1`. -/
def WDone (s : Solver) (i : Nat) (ws : WVec) (j : Nat) : Prop :=
  ∀ k (hk : k < ws.size), k < j →
    (watchIsBinary ws[k] = true → s.IsTrue (watchLit ws[k])) ∧
    (watchIsBinary ws[k] = false → s.LiveRef (watchRef ws[k]) → s.arena.redundant (watchRef ws[k]) = false →
      DGood s (i + 1) (watchRef ws[k]))

theorem WDone.unit {s : Solver} {i : Nat} {ws : WVec} {j : Nat} (h : WDone s i ws j) (hc : s.Core) {x : Lit}
    (hx : s.ValidLit x) (hun : ¬ s.IsTrue x ∧ ¬ s.IsFalse x) (hP : i + 1 ≤ s.trailL.length) :
    WDone (s.learnedUnit x) i ws j := by
  obtain ⟨f1, -, -, -⟩ := learnedUnit_fields s x
  intro k hk hkj
  obtain ⟨a1, a2⟩ := h k hk hkj
  refine ⟨fun hb => isTrue_learnedUnit hc hx hun.2 (a1 hb), fun hb hl hred => ?_⟩
  have hl' : s.LiveRef (watchRef ws[k]) := by unfold LiveRef refsL at hl ⊢; rw [f1] at hl; exact hl
  rw [f1] at hred
  exact dgood_learnedUnit hc hx hun hP (a2 hb hl' hred)

theorem WDone.mcg {s : Solver} {i : Nat} {ws : WVec} {j : Nat} (h : WDone s i ws j) (hlay : s.arena.Layout)
    {r : Ref} (hr : r ∈ s.refsL) : WDone (s.markClauseAsGarbage r) i ws j := by
  have ha := mcg_asg s r
  intro k hk hkj
  obtain ⟨a1, a2⟩ := h k hk hkj
  refine ⟨fun hb => ?_, fun hb hl hred => ?_⟩
  · have := a1 hb; unfold IsTrue at this ⊢; rw [ha]; exact this
  · obtain ⟨-, l2, l3, l4⟩ := mcg_live hlay hr hl
    rw [l4] at hred
    exact (a2 hb l2 hred).congr ha l3

theorem WDone.mono {s : Solver} {i : Nat} {ws : WVec} {j j' : Nat} (h : WDone s i ws j) (hj : j' ≤ j) :
    WDone s i ws j' := fun k hk hkj => h k hk (by omega)

theorem WDone.step {s : Solver} {i : Nat} {ws : WVec} {j : Nat} (h : WDone s i ws j) (hj : j < ws.size)
    (h1 : watchIsBinary ws[j] = true → s.IsTrue (watchLit ws[j]))
    (h2 : watchIsBinary ws[j] = false → s.LiveRef (watchRef ws[j]) → s.arena.redundant (watchRef ws[j]) = false →
      DGood s (i + 1) (watchRef ws[j])) : WDone s i ws (j + 1) := by
  intro k hk hkj
  by_cases e : k = j
  · subst e; exact ⟨h1, h2⟩
  · exact h k hk (by omega)

/-- The outcome of the watch loop for trail position `i`. -/
structure WOut (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat) (conn : Bool) (i : Nat) (ws : WVec) (s : Solver)
    (r : Bool × Solver) : Prop where
  prop : r.2.propagate = s.propagate
  watches : r.2.watches = s.watches
  vars : r.2.vars = s.vars
  trail : ∃ L, r.2.trailL = s.trailL ++ L
  ok : r.1 = true → DI Φ S P conn { r.2 with propagate := i } ∧ WDone r.2 i ws ws.size
  bad : r.1 = false → ¬ ∃ β, Φ β

theorem WOut.pre {S : Solver → Prop} {P : Nat} {conn : Bool} {i : Nat} {ws : WVec} {s s1 : Solver} {r : Bool × Solver}
    (h : WOut Φ S P conn i ws s1 r) (hp : s1.propagate = s.propagate) (hw : s1.watches = s.watches)
    (hv : s1.vars = s.vars) (ht : ∃ L, s1.trailL = s.trailL ++ L) : WOut Φ S P conn i ws s r := by
  obtain ⟨L1, e1⟩ := ht
  obtain ⟨L2, e2⟩ := h.trail
  exact ⟨h.prop.trans hp, h.watches.trans hw, h.vars.trans hv, ⟨L1 ++ L2, by rw [e2, e1, List.append_assoc]⟩,
    h.ok, h.bad⟩

end Watch

section WLoop
variable {Φ : (Nat → Bool) → Prop}

theorem denseWatchLoop_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {i : Nat} {n : Lit} {ws : WVec} :
    ∀ m j (s : Solver), ws.size - j = m → DI Φ S P conn { s with propagate := i } →
      s.watchesOf n = ws → i < s.trailL.length → s.trailL[i]? = some (NOT n) → WDone s i ws j →
      WOut Φ S P conn i ws s (denseWatchLoop n ws j s) := by
  intro m
  induction m with
  | zero =>
    intro j s hm D hws hi hn hW
    rw [denseWatchLoop, dite_eq_right (by omega)]
    exact ⟨rfl, rfl, rfl, ⟨[], by simp⟩, fun _ => ⟨D, hW.mono (by omega)⟩, fun h => absurd h (by simp)⟩
  | succ m ih =>
  intro j s hm D hws hi hn hW
  have hj : j < ws.size := by omega
  have hc : s.Core := core_congr (t := s) (v := dsh { s with propagate := i }) rfl rfl D.shd.inv.core
  have next : ∀ s1, DI Φ S P conn { s1 with propagate := i } → s1.watchesOf n = ws → s1.propagate = s.propagate →
      s1.watches = s.watches → s1.vars = s.vars → (∃ L, s1.trailL = s.trailL ++ L) → WDone s1 i ws (j + 1) →
      WOut Φ S P conn i ws s (denseWatchLoop n ws (j + 1) s1) := by
    intro s1 D1 hws1 hp1 hw1 hv1 ht1 hW1
    obtain ⟨L, hL⟩ := ht1
    have hi1 : i < s1.trailL.length := by rw [hL, List.length_append]; omega
    have hn1 : s1.trailL[i]? = some (NOT n) := by rw [hL, List.getElem?_append_left hi]; exact hn
    exact (ih (j + 1) s1 (by omega) D1 hws1 hi1 hn1 hW1).pre hp1 hw1 hv1 ⟨L, hL⟩
  have hmem : ws[j] ∈ (s.watchesOf n).data.toList := by
    rw [hws, Array.mem_toList_iff]; exact Array.getElem_mem (xs := ws.data) hj
  have hnb : n.toNat < 2 * s.vars.toNat := by
    rcases Nat.lt_or_ge n.toNat (2 * s.vars.toNat) with hcon | hcon
    · exact hcon
    exfalso
    have h0 := D.hiw n hcon
    have hm' : ws[j] ∈ (({ s with propagate := i } : Solver).watchesOf n).data.toList := hmem
    rw [h0] at hm'; simp at hm'
  have hnT : s.IsTrue (NOT n) := hc.trailTrue _ (List.mem_of_getElem? hn)
  have hnF : s.IsFalse n := by have := (hc.valCons (NOT n)).1.mp hnT; rwa [NOT_NOT] at this
  rw [denseWatchLoop, dite_eq_left hj]
  dsimp only
  split
  · rename_i hb
    have hD : DBin s n (watchLit ws[j]) := ⟨ws[j], hmem, hb, rfl⟩
    obtain ⟨-, -, hvo, -, himp, -, hnvo⟩ := D.dbin hD
    split
    · rename_i hv
      apply next s D hws rfl rfl rfl ⟨[], by simp⟩
      exact hW.step hj (fun _ => (vpos_val hc _).mp hv) (fun hb' => absurd hb (by rw [hb']; simp))
    split
    · rename_i hv0 hv
      refine ⟨rfl, rfl, rfl, ⟨[], by simp⟩, fun h => absurd h (by simp), fun _ => D.unsat_of himp (fun y hy => ?_)⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with e | e
      · rw [e]; exact hnF
      · rw [e]; exact (vneg_val hc _).mp hv
    split
    · rename_i hv1 hv2 he
      exfalso
      have hnv' : nvF s.flags s.asg (IDX (watchLit ws[j])).toNat = false := hnvo
      obtain ⟨e1, -, e3⟩ := D.shd.act.core.elim _ hvo he
      have e1' : actF s.flags (IDX (watchLit ws[j])).toNat = false := e1
      have e3' : asgF s.asg (IDX (watchLit ws[j])).toNat = false := e3
      unfold nvF at hnv'; rw [e1', e3'] at hnv'; simp at hnv'
    · rename_i hv1 hv2 he
      have hvars := D.shd.inv.ws.varsBound
      have hv30 : s.vars.toNat < 2 ^ 30 := hvars
      rw [fastBinaryAssign_root s n _ (by omega)]
      have hun : ¬ s.IsTrue (watchLit ws[j]) ∧ ¬ s.IsFalse (watchLit ws[j]) :=
        ⟨fun h => hv1 ((vpos_val hc _).mpr h), fun h => hv2 ((vneg_val hc _).mpr h)⟩
      have hio : Implied Φ [watchLit ws[j]] := D.unit_of himp (fun y hy hne => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with e | e
        · rw [e]; exact hnF
        · exact absurd e hne)
      have D1 := D.unit hvo hun hnvo hio
      rw [learnedUnit_prop] at D1
      obtain ⟨-, f2, -, f4⟩ := learnedUnit_fields s (watchLit ws[j])
      apply next _ D1 (by unfold watchesOf; rw [f2]; exact hws) f4 f2 (learnedUnit_frame (s := s) _).2.1
        ⟨[_], learnedUnit_trailL s _⟩
      exact (hW.unit hc hvo hun (by omega)).step hj (fun _ => (learnedUnit_isTrue hc hvo _).mpr (Or.inl rfl))
        (fun hb' => absurd hb (by rw [hb']; simp))
  · rename_i hb
    have hb' : watchIsBinary ws[j] = false := by simpa using hb
    obtain ⟨o1, o2, o3⟩ := D.occ n hnb ws[j] hmem hb'
    split
    · rename_i hg
      apply next s D hws rfl rfl rfl ⟨[], by simp⟩
      exact hW.step hj (fun h => absurd h (by rw [hb']; simp)) (fun _ hl _ => absurd hl.2 (by rw [hg]; simp))
    have hg' : s.arena.garbage (watchRef ws[j]) = false := by simpa using (by assumption : ¬ s.arena.garbage (watchRef ws[j]) = true)
    have hr : s.LiveRef (watchRef ws[j]) := ⟨o1, hg'⟩
    have hnm := o3 hg'
    have hlive := D.live _ hr
    have hscan := denseScan_spec hc (watchRef ws[j]) n _ 0 0 INVALID_LIT rfl
      (fun _ k hk => absurd hk (by omega)) (fun h => absurd h (by simp)) (by omega)
    split
    · rename_i heq
      rw [heq] at hscan
      have D1 := D.garbageSat hr.1 hscan
      rw [markClauseAsGarbage_prop] at D1
      have hw1 := (markClauseAsGarbage_lf s (watchRef ws[j])).2.2.1
      apply next _ D1 (by unfold watchesOf; rw [hw1]; exact hws) (mcg_prop' s _) hw1 (mcg_vars s _)
        ⟨[], by simp only [trailL, mcg_asg, List.append_nil]⟩
      refine (hW.mcg D.lay o1).step hj (fun h => absurd h (by rw [hb']; simp)) (fun _ hl _ => ?_)
      exact absurd rfl (mcg_live (t := s) D.lay o1 hl).1
    · rename_i u heq
      rw [heq] at hscan
      refine ⟨rfl, rfl, rfl, ⟨[], by simp⟩, fun h => absurd h (by simp), fun _ => D.unsat_of (D.db _ hr) (fun y hy => ?_)⟩
      by_cases e : y = n
      · rw [e]; exact hnF
      · exact hscan y hy e
    · rename_i u heq
      rw [heq] at hscan
      obtain ⟨u1, u2, u3, u4⟩ := hscan
      have hfo : ∀ y ∈ s.clauseL (watchRef ws[j]), y ≠ u → s.IsFalse y := fun y hy hne => by
        by_cases e : y = n
        · rw [e]; exact hnF
        · exact u4 y hy e hne
      have hlvl : s.assignmentLevel u (watchRef ws[j]) = 0 := by
        have h' := asgAssignmentLevel_le s.arena s.asg.aLevel u (watchRef ws[j]) 0 (s.arena.size (watchRef ws[j])).toNat
          0 0 (UInt32.le_refl _) (fun k _ hk hne => by
            have hy : s.arena.lit (watchRef ws[j]) k ∈ s.clauseL (watchRef ws[j]) := mem_clauseL_iff.mpr ⟨k, hk, rfl⟩
            have := D.lvl0F (hfo _ hy hne)
            unfold lvl at this
            rw [UInt32.le_iff_toNat_le]; simp only [UInt32.toNat_zero]; exact Nat.le_of_eq this)
        unfold assignmentLevel
        rw [UInt32.le_iff_toNat_le] at h'
        exact UInt32.toNat_inj.mp (by simp only [UInt32.toNat_zero] at h' ⊢; omega)
      have hne : watchRef ws[j] ≠ UNIT_REASON := by
        intro e
        have := ref_lt_of_mem D.lay o1
        rw [e] at this
        exact absurd this (by decide)
      rw [assignReference_root s u _ hlvl hne]
      have hvu := hlive.2.2 u u1
      have hun : ¬ s.IsTrue u ∧ ¬ s.IsFalse u := ⟨u2, u3⟩
      have hnvu := D.act _ hr o2 u u1
      have D1 := D.unit hvu hun hnvu (D.unit_of (D.db _ hr) hfo)
      rw [learnedUnit_prop] at D1
      obtain ⟨f1, f2, -, f4⟩ := learnedUnit_fields s u
      apply next _ D1 (by unfold watchesOf; rw [f2]; exact hws) f4 f2 (learnedUnit_frame (s := s) u).2.1
        ⟨[u], learnedUnit_trailL s u⟩
      refine (hW.unit hc hvu hun (by omega)).step hj (fun h => absurd h (by rw [hb']; simp)) (fun _ _ _ => ?_)
      exact Or.inl ⟨u, by unfold clauseL; rw [f1]; exact u1, (learnedUnit_isTrue hc hvu _).mpr (Or.inl rfl)⟩
    · rename_i k u h0 h1 heq
      rw [heq] at hscan
      apply next s D hws rfl rfl rfl ⟨[], by simp⟩
      refine hW.step hj (fun h => absurd h (by rw [hb']; simp)) (fun _ _ _ => ?_)
      rcases k with _ | _ | k
      · exact (h0 rfl).elim
      · exact (h1 rfl).elim
      · obtain ⟨y, hy, -, hyf⟩ := hscan
        exact Or.inr ⟨y, hy, Or.inl hyf⟩

end WLoop

/-! ### Propagating the trail -/

section Loop
variable {Φ : (Nat → Bool) → Prop}

theorem trail_get!_some (s : Solver) {i : Nat} (hi : i < s.asg.trail.size) :
    s.trailL[i]? = some (s.asg.trail.get! i) := by
  unfold trailL
  rw [U32Vec.get!_eq_view, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi),
    Option.getD_some]

theorem trailL_length (s : Solver) : s.trailL.length = s.asg.trail.size := by
  unfold trailL; exact U32Vec.length_view _

/-- Propagating trail position `i` after the watch loop. -/
theorem DI.advance {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} {i : Nat} {n : Lit} {ws : WVec}
    (D : DI Φ S P conn { s with propagate := i }) (hws : s.watchesOf n = ws)
    (hi : i < s.trailL.length) (hn : s.trailL[i]? = some (NOT n)) (hW : WDone s i ws ws.size) :
    DI Φ S (if conn then i + 1 else P) conn { s with propagate := i + 1 } := by
  have hidx : ∀ w ∈ (s.watchesOf n).data.toList, ∃ k, ∃ hk : k < ws.size, ws[k] = w := by
    intro w hw
    rw [hws] at hw
    obtain ⟨k, hk, e⟩ := List.getElem_of_mem hw
    have hk' : k < ws.data.size := by simpa using hk
    refine ⟨k, hk', ?_⟩
    rw [← e]
    show ws.data[k] = _
    simp
  have hshd := shadow_advance (t := { s with propagate := i }) D.shd D.lay D.level hi hn (fun a ⟨w, hw, hb, he⟩ => by
      obtain ⟨k, hk, rfl⟩ := hidx w hw
      rw [← he]; exact (hW k hk hk).1 hb)
  have hp0 : P ≤ i := D.p0
  refine D.setProp (q := i + 1) hshd ?_ ?_ ?_
  · split
    · exact Nat.le_refl _
    · omega
  · intro hc; rw [hc]; rfl
  · intro r hr hred
    cases hconn : conn
    · simp only [Bool.false_eq_true, ite_false]; exact D.good r hr hred
    · simp only [ite_true]
      have hPi : P = i := D.pconn hconn
      rcases D.good r hr hred with h1 | ⟨x, hx, hx'⟩
      · exact Or.inl h1
      rcases hx' with hnf | ⟨p, hp, hpe⟩
      · exact Or.inr ⟨x, hx, Or.inl hnf⟩
      by_cases e : p = i
      · rw [e] at hpe
        have hxn : x = n := by
          have e2 : some (NOT x) = some (NOT n) := hpe.symm.trans hn
          have e3 := congrArg NOT (Option.some.inj e2)
          rw [NOT_NOT, NOT_NOT] at e3; exact e3
        have hw := D.conn hconn r hr hred x hx
        rw [hxn] at hw
        obtain ⟨k, hk, ek⟩ := hidx _ hw
        have hlt := ref_lt_of_mem D.lay hr.1
        have hwr : watchRef ws[k] = r := by rw [ek]; exact watchRef_largeWatch r hlt
        have := (hW k hk hk).2 (by rw [ek]; exact largeWatch_not_binary r) (by rw [hwr]; exact hr)
          (by rw [hwr]; exact hred)
        rw [hwr] at this; exact this
      · exact Or.inr ⟨x, hx, Or.inr ⟨p, by omega, hpe⟩⟩

/-- The outcome of the propagation loop from trail position `i`. -/
structure DPOut (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat) (conn : Bool) (bound i : Nat) (s : Solver)
    (r : Bool × Solver × Nat) : Prop where
  prop : r.2.1.propagate = s.propagate
  vars : r.2.1.vars = s.vars
  le : i ≤ r.2.2
  trail : ∃ L, r.2.1.trailL = s.trailL ++ L
  ok : r.1 = true → (∃ P', DI Φ S P' conn { r.2.1 with propagate := r.2.2 } ∧ (conn = false → P' = P)) ∧
    (r.2.2 = r.2.1.trailL.length ∨ bound ≤ r.2.2)
  bad : r.1 = false → ¬ ∃ β, Φ β

theorem densePropagateLoop_spec {S : Solver → Prop} {conn : Bool} (bound : Nat) :
    ∀ m i P (s : Solver), bound - i = m → DI Φ S P conn { s with propagate := i } → i ≤ s.trailL.length →
      DPOut Φ S P conn bound i s (densePropagateLoop bound s i) := by
  intro m
  induction m with
  | zero =>
    intro i P s hm D hi
    rw [densePropagateLoop, dite_eq_right (by omega)]
    exact ⟨rfl, rfl, Nat.le_refl _, ⟨[], by simp⟩, fun _ => ⟨⟨P, D, fun _ => rfl⟩, Or.inr (by show bound ≤ i; omega)⟩,
      fun h => absurd h (by simp)⟩
  | succ m ih =>
    intro i P s hm D hi
    by_cases hc : i < s.asg.trail.size ∧ i < bound
    · rw [densePropagateLoop, dite_eq_left hc]
      dsimp only
      have hn := trail_get!_some s hc.1
      have hi' : i < s.trailL.length := by rw [trailL_length]; exact hc.1
      have W : WOut Φ S P conn i (s.watchesOf (NOT (s.asg.trail.get! i))) s
          (s.densePropagateLiteral (s.asg.trail.get! i)) :=
        denseWatchLoop_spec _ 0 s rfl D rfl hi' (by rw [NOT_NOT]; exact hn) (fun k _ hk => absurd hk (by omega))
      generalize s.densePropagateLiteral (s.asg.trail.get! i) = r at W ⊢
      obtain ⟨res, s1⟩ := r
      cases res <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      · exact ⟨W.prop, W.vars, by show i ≤ i + 1; omega, W.trail, fun h => absurd h (by simp), fun _ => W.bad rfl⟩
      · obtain ⟨D1, hW1⟩ := W.ok rfl
        obtain ⟨L, hL⟩ := W.trail
        have hws1 : s1.watchesOf (NOT (s.asg.trail.get! i)) = s.watchesOf (NOT (s.asg.trail.get! i)) := by
          unfold watchesOf; rw [W.watches]
        have hi1 : i < s1.trailL.length := by
          show i < (s1 : Solver).trailL.length
          rw [hL, List.length_append]; omega
        have hn1 : s1.trailL[i]? = some (NOT (NOT (s.asg.trail.get! i))) := by
          show (s1 : Solver).trailL[i]? = _
          rw [hL, List.getElem?_append_left hi', NOT_NOT]; exact hn
        have D2 := D1.advance hws1 hi1 hn1 hW1
        have R := ih (i + 1) _ s1 (by omega) D2 (by omega)
        obtain ⟨L2, hL2⟩ := R.trail
        refine ⟨R.prop.trans W.prop, R.vars.trans W.vars, by have := R.le; omega, ⟨L ++ L2, by rw [hL2, hL, List.append_assoc]⟩,
          fun h => ?_, fun h => R.bad h⟩
        obtain ⟨⟨P', D3, hP'⟩, hend⟩ := R.ok h
        refine ⟨⟨P', D3, fun hc => by rw [hP' hc, hc]; rfl⟩, hend⟩
    · rw [densePropagateLoop, dite_eq_right hc]
      refine ⟨rfl, rfl, Nat.le_refl _, ⟨[], by simp⟩, fun _ => ⟨⟨P, D, fun _ => rfl⟩, ?_⟩, fun h => absurd h (by simp)⟩
      show i = s.trailL.length ∨ bound ≤ i
      rw [trailL_length] at hi ⊢
      rcases Nat.lt_or_ge i s.asg.trail.size with h1 | h1
      · exact Or.inr (Nat.le_of_not_lt (fun h2 => hc ⟨h1, h2⟩))
      · exact Or.inl (by omega)

end Loop

/-! ### `kissat_dense_propagate` -/

section DP
variable {Φ : (Nat → Bool) → Prop}

/-- The statistics are not part of the invariant. -/
theorem DI.stats {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) (st : Counters) :
    DI Φ S P conn { t with stats := st } := by
  have hf : SFr ({ dsh t with stats := st } : Solver) (dsh t) := by sf_rfl
  refine ⟨hf.searchInv h.shd, h.lay, h.level, h.incons, h.dense, h.p0, h.pconn, h.occ, h.hiw, h.live, h.db, h.act,
    h.ract, h.conn, h.good, h.red, h.cov.trans (TRel.of_tau (fun _ hτ => ⟨hτ.neg, fun d hd => hτ.irr d hd,
      fun y hy => hτ.roots y hy⟩) rfl rfl rfl), h.li, h.fr, h.taut, h.btaut⟩

/-- The outcome of `kissat_dense_propagate`: the invariant with every unit propagated, or an
  unsatisfiable formula. -/
theorem densePropagate_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} (D : DI Φ S P conn s) :
    (s.densePropagate.1 = true → (∃ P', DI Φ S P' conn s.densePropagate.2 ∧ (conn = false → P' = P)) ∧
      s.densePropagate.2.propagate = s.densePropagate.2.trailL.length ∧
      ∃ L, s.densePropagate.2.trailL = s.trailL ++ L) ∧
    (s.densePropagate.1 = false → (¬ ∃ β, Φ β) ∧ s.densePropagate.2.inconsistent = true) := by
  have hpl : s.propagate ≤ s.trailL.length := D.shd.inv.levelOK.propLe
  have R := densePropagateLoop_spec (Φ := Φ) (S := S) (conn := conn) s.vars.toNat _ s.propagate P s rfl D hpl
  unfold densePropagate
  dsimp only
  generalize densePropagateLoop s.vars.toNat s s.propagate = r at R ⊢
  obtain ⟨res, s1, i⟩ := r
  cases res <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
  · exact ⟨fun h => absurd h (by simp), fun _ => ⟨R.bad rfl, trivial⟩⟩
  · obtain ⟨⟨P', D1, hP'⟩, hend⟩ := R.ok rfl
    refine ⟨fun _ => ⟨⟨P', D1.stats _, hP'⟩, ?_, R.trail⟩, fun h => absurd h (by simp)⟩
    have h1 : i ≤ s1.trailL.length := D1.shd.inv.levelOK.propLe
    have h2 : s1.trailL.length ≤ s1.vars.toNat := D1.shd.inv.trail_le
    have h3 : s1.vars = s.vars := R.vars
    show i = s1.trailL.length
    rw [h3] at h2
    rcases hend with e | e
    · exact e
    · have e' : s.vars.toNat ≤ i := e
      omega

end DP

end Solver
end LeanKissat
