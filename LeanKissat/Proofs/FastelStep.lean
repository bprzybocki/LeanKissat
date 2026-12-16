import LeanKissat.Proofs.FastelNew

/-!
# The steps of adding the resolvents of fast elimination

The resolvents on the pivot `x` are added by units (`learnedUnit`), new irredundant clauses
(`newIrredundantClause`) and the removal of satisfied clauses (`markClauseAsGarbage`). Each step keeps
the invariant `FA` and the frame `XRF`: the watch lists of the literals of `x`, the `eliminated` flags
and the variables are kept, true literals stay true, live clauses were live before with the same
literals, and a resolvent contained in the database (or satisfied) stays so (`Sub`).
-/

namespace LeanKissat
namespace Solver

section FastelStep
variable {Φ : (Nat → Bool) → Prop}

/-! ### Field commutations -/

theorem markRemovedLiteral_cl (s : Solver) (l : Lit) (C : U32Vec) :
    ({ s with clause := C } : Solver).markRemovedLiteral l = { s.markRemovedLiteral l with clause := C } := by
  unfold markRemovedLiteral
  dsimp only [varFlags]
  by_cases h1 : (s.flags.get! (IDX l).toNat &&& VarFlags.fixed != 0) = true
  · simp only [h1, ite_true]
  · simp only [h1, Bool.false_eq_true, ite_false]
    by_cases h2 : (s.flags.get! (IDX l).toNat &&& VarFlags.eliminate == 0) = true
    · simp only [h2, ite_true]; rfl
    · simp only [h2, Bool.false_eq_true, ite_false]

theorem foldl_markRemoved_cl (C : U32Vec) : ∀ (L : List Lit) (s : Solver),
    L.foldl markRemovedLiteral ({ s with clause := C } : Solver) =
      { L.foldl markRemovedLiteral s with clause := C } := by
  intro L
  induction L with
  | nil => intro s; rfl
  | cons x L ih => intro s; simp only [List.foldl_cons]; rw [markRemovedLiteral_cl, ih]

theorem decClause_cl (s : Solver) (r b : Bool) (C : U32Vec) :
    ({ s with clause := C } : Solver).decClause r b = { s.decClause r b with clause := C } := by
  unfold decClause; split
  · rfl
  · split <;> rfl

theorem mcg_cl (s : Solver) (r : Ref) (C : U32Vec) :
    ({ s with clause := C } : Solver).markClauseAsGarbage r = { s.markClauseAsGarbage r with clause := C } := by
  have e : ∀ t : Solver, t.markClauseAsGarbage r =
      let t1 := if !t.arena.redundant r then t.markRemovedLiterals (t.arena.lits r) else t
      let t2 := t1.decClause (t.arena.redundant r) false
      { t2 with arena := t2.arena.setGarbage r true } := fun t => rfl
  rw [e, e]
  show (let t1 := if !s.arena.redundant r then ({ s with clause := C } : Solver).markRemovedLiterals (s.arena.lits r)
        else { s with clause := C }
      let t2 := t1.decClause (s.arena.redundant r) false
      ({ t2 with arena := t2.arena.setGarbage r true } : Solver)) = _
  dsimp only
  have hm : ({ s with clause := C } : Solver).markRemovedLiterals (s.arena.lits r) =
      { s.markRemovedLiterals (s.arena.lits r) with clause := C } := by
    unfold markRemovedLiterals; rw [← Array.foldl_toList, ← Array.foldl_toList, foldl_markRemoved_cl]
  split
  · rw [hm, decClause_cl]
  · rw [decClause_cl]

theorem markRemovedLiteral_mk (s : Solver) (l : Lit) (m : ByteArray) :
    ({ s with marks := m } : Solver).markRemovedLiteral l = { s.markRemovedLiteral l with marks := m } := by
  unfold markRemovedLiteral
  dsimp only [varFlags]
  by_cases h1 : (s.flags.get! (IDX l).toNat &&& VarFlags.fixed != 0) = true
  · simp only [h1, ite_true]
  · simp only [h1, Bool.false_eq_true, ite_false]
    by_cases h2 : (s.flags.get! (IDX l).toNat &&& VarFlags.eliminate == 0) = true
    · simp only [h2, ite_true]; rfl
    · simp only [h2, Bool.false_eq_true, ite_false]

theorem foldl_markRemoved_mk (m : ByteArray) : ∀ (L : List Lit) (s : Solver),
    L.foldl markRemovedLiteral ({ s with marks := m } : Solver) =
      { L.foldl markRemovedLiteral s with marks := m } := by
  intro L
  induction L with
  | nil => intro s; rfl
  | cons x L ih => intro s; simp only [List.foldl_cons]; rw [markRemovedLiteral_mk, ih]

theorem decClause_mk (s : Solver) (r b : Bool) (m : ByteArray) :
    ({ s with marks := m } : Solver).decClause r b = { s.decClause r b with marks := m } := by
  unfold decClause; split
  · rfl
  · split <;> rfl

theorem mcg_mk (s : Solver) (r : Ref) (m : ByteArray) :
    ({ s with marks := m } : Solver).markClauseAsGarbage r = { s.markClauseAsGarbage r with marks := m } := by
  have e : ∀ t : Solver, t.markClauseAsGarbage r =
      let t1 := if !t.arena.redundant r then t.markRemovedLiterals (t.arena.lits r) else t
      let t2 := t1.decClause (t.arena.redundant r) false
      { t2 with arena := t2.arena.setGarbage r true } := fun t => rfl
  rw [e, e]
  show (let t1 := if !s.arena.redundant r then ({ s with marks := m } : Solver).markRemovedLiterals (s.arena.lits r)
        else { s with marks := m }
      let t2 := t1.decClause (s.arena.redundant r) false
      ({ t2 with arena := t2.arena.setGarbage r true } : Solver)) = _
  dsimp only
  have hm : ({ s with marks := m } : Solver).markRemovedLiterals (s.arena.lits r) =
      { s.markRemovedLiterals (s.arena.lits r) with marks := m } := by
    unfold markRemovedLiterals; rw [← Array.foldl_toList, ← Array.foldl_toList, foldl_markRemoved_mk]
  split
  · rw [hm, decClause_mk]
  · rw [decClause_mk]

theorem mcg_marks (s : Solver) (r : Ref) : (s.markClauseAsGarbage r).marks = s.marks := by
  rw [markClauseAsGarbage_shape]

theorem mcg_oor (s : Solver) (r : Ref) : (s.markClauseAsGarbage r).outOfResources = s.outOfResources := by
  rw [markClauseAsGarbage_shape]

theorem mcg_clause (s : Solver) (r : Ref) : (s.markClauseAsGarbage r).clause = s.clause := by
  rw [markClauseAsGarbage_shape]

theorem mcg_refsL {t : Solver} (hlay : t.arena.Layout) {r : Ref} (hr : r ∈ t.refsL) :
    (t.markClauseAsGarbage r).refsL = t.refsL := by
  obtain ⟨-, m2, -, -⟩ := markClauseAsGarbage_lf t r
  obtain ⟨G, -, -⟩ := setGarbage_gset hlay hr
  unfold refsL; rw [m2, G.chain hlay]

/-- The live clauses other than `r` stay live after marking `r` as garbage. -/
theorem mcg_live_fwd {t : Solver} (hlay : t.arena.Layout) {r : Ref} (hr : r ∈ t.refsL) {r' : Ref}
    (h : t.LiveRef r') (hne : r' ≠ r) :
    (t.markClauseAsGarbage r).LiveRef r' ∧ (t.markClauseAsGarbage r).clauseL r' = t.clauseL r' ∧
      (t.markClauseAsGarbage r).arena.redundant r' = t.arena.redundant r' := by
  obtain ⟨-, m2, -, -⟩ := markClauseAsGarbage_lf t r
  obtain ⟨G, -, hother⟩ := setGarbage_gset hlay hr
  refine ⟨⟨by rw [mcg_refsL hlay hr]; exact h.1, ?_⟩, ?_, ?_⟩
  · rw [m2, garbage_of_word0 (hother r' h.1 hne)]; exact h.2
  · rw [clauseL_eq_litsL, clauseL_eq_litsL, m2, (G.size hlay h.1).2.2]
  · rw [m2, (G.flags h.1).1]

/-! ### Literals -/

theorem elimF_of_nvF {f : U32Vec} {a : Asg} {n : Nat} (hA : ActF f a n) {v : Nat} (h : nvF f a v = false) :
    elimF f v = false := by
  by_cases hv : v < n
  · cases e : elimF f v
    · rfl
    · obtain ⟨h1, -, h3⟩ := hA.elim v hv e
      unfold nvF at h; rw [h1, h3] at h; simp at h
  · exact (hA.hi v (by omega)).2

theorem idx_ne_of {y L : Lit} (h1 : y ≠ L) (h2 : y ≠ NOT L) : IDX y ≠ IDX L := by
  intro e
  rcases (IDX_eq_iff y L).mp e with e | e
  · exact h1 e
  · exact h2 e

theorem lit_lt31 {t : Solver} (hv : t.vars.toNat < 2 ^ 30) {y : Lit} (h : t.ValidLit y) : y.toNat < 2 ^ 31 := by
  have := validLit_lt h; omega

/-! ### Coverage of a pair -/

theorem cov2_res {t : Solver} (hc : t.Core) {Rs : List (List Lit)} {L : Lit} {C D R : List Lit} (hR : R ∈ Rs)
    (hsub : ∀ z ∈ R, (z ∈ C ∧ z ≠ L) ∨ (z ∈ D ∧ z ≠ NOT L) ∨ t.IsFalse z) : Cov2 t Rs L C D := by
  intro τ hn ht hr
  obtain ⟨z, hz, hτ⟩ := hr R hR
  rcases hsub z hz with ⟨a, b⟩ | ⟨a, b⟩ | hf
  · exact Or.inl ⟨z, a, b, hτ⟩
  · exact Or.inr ⟨z, a, b, hτ⟩
  · exfalso
    have hT : t.IsTrue (NOT z) := (hc.valCons (NOT z)).1.mpr (by rw [NOT_NOT]; exact hf)
    have := ht _ hT
    rw [hn, hτ] at this; simp at this

theorem cov2_taut {t : Solver} {Rs : List (List Lit)} {L : Lit} {C D : List Lit} {z : Lit} (h1 : z ∈ C) (h2 : z ≠ L)
    (h3 : NOT z ∈ D) (h4 : NOT z ≠ NOT L) : Cov2 t Rs L C D := by
  intro τ hn _ _
  cases e : τ z
  · exact Or.inr ⟨NOT z, h3, h4, by rw [hn, e]; rfl⟩
  · exact Or.inl ⟨z, h1, h2, e⟩

theorem cov2_symm {t : Solver} {Rs : List (List Lit)} {L : Lit} {C D : List Lit} (h : Cov2 t Rs (NOT L) D C) :
    Cov2 t Rs L C D := by
  intro τ hn ht hr
  rcases h τ hn ht hr with ⟨x, hx, hne, hv⟩ | ⟨y, hy, hne, hv⟩
  · exact Or.inr ⟨x, hx, hne, hv⟩
  · exact Or.inl ⟨y, hy, by rw [NOT_NOT] at hne; exact hne, hv⟩

/-! ### The frame of a step -/

/-- The frame of a step of adding resolvents on `x` from `t` to `t'`. -/
structure XRF (x : UInt32) (t t' : Solver) : Prop where
  wx : ∀ l, IDX l = x → t'.watchesOf l = t.watchesOf l
  elim : ∀ v, elimF t'.flags v = elimF t.flags v
  act : actF t'.flags x.toNat = actF t.flags x.toNat
  vars : t'.vars = t.vars
  tru : ∀ y, t.IsTrue y → t'.IsTrue y
  liveb : ∀ r ∈ t.refsL, t'.LiveRef r → t.LiveRef r ∧ t'.clauseL r = t.clauseL r
  refs : ∀ r ∈ t.refsL, r ∈ t'.refsL
  sub : ∀ R, Sub (fv t) R → Sub (fv t') R
  oor : t'.outOfResources = false → t.outOfResources = false

theorem XRF.refl (x : UInt32) (t : Solver) : XRF x t t :=
  ⟨fun _ _ => rfl, fun _ => rfl, rfl, rfl, fun _ h => h, fun _ _ h => ⟨h, rfl⟩, fun _ h => h, fun _ h => h, id⟩

theorem XRF.trans {x : UInt32} {a b c : Solver} (h1 : XRF x a b) (h2 : XRF x b c) : XRF x a c := by
  refine ⟨fun l hl => (h2.wx l hl).trans (h1.wx l hl), fun v => (h2.elim v).trans (h1.elim v), h2.act.trans h1.act,
    h2.vars.trans h1.vars, fun y h => h2.tru y (h1.tru y h), fun r hr hl => ?_, fun r hr => h2.refs r (h1.refs r hr),
    fun R h => h2.sub R (h1.sub R h), fun h => h1.oor (h2.oor h)⟩
  obtain ⟨k1, k2⟩ := h2.liveb r (h1.refs r hr) hl
  obtain ⟨m1, m2⟩ := h1.liveb r hr k1
  exact ⟨m1, k2.trans m2⟩

theorem XRF.setClause {x : UInt32} {t t' : Solver} (h : XRF x t t') (C : U32Vec) : XRF x t { t' with clause := C } :=
  ⟨h.wx, h.elim, h.act, h.vars, h.tru, h.liveb, h.refs, fun R hs => h.sub R hs, h.oor⟩

theorem XRF.setMarks {x : UInt32} {t t' : Solver} (h : XRF x t t') (m : ByteArray) : XRF x t { t' with marks := m } :=
  ⟨h.wx, h.elim, h.act, h.vars, h.tru, h.liveb, h.refs, fun R hs => h.sub R hs, h.oor⟩

theorem XRF.of_xfr {x : UInt32} {t t' : Solver} (X : XFr x (fv t) (fv t'))
    (hw : ∀ l, IDX l = x → t'.watchesOf l = t.watchesOf l) (he : ∀ v, elimF t'.flags v = elimF t.flags v) :
    XRF x t t' := by
  refine ⟨hw, he, X.actx, X.vars, X.tru, fun r hr hl => ?_, X.refs, fun R hs => Sub.mono hs X, fun h => ?_⟩
  · have h1 := X.liveb r hr hl
    exact ⟨h1, (X.live r h1).2.1⟩
  · cases e : t.outOfResources
    · rfl
    · have := X.oor e; exact absurd this (by rw [fv_oor, h]; simp)

/-! ### The invariant after a step -/

theorem FA.step2 {E t t' : Solver} {T0 : List Lit} (h : FA Φ E T0 t)
    (f : ∀ S : Solver → Prop, DI Φ S t.propagate true (fv t) → DI Φ S t.propagate true (fv t'))
    (ho : t'.outOfResources = false → t.outOfResources = false) (hm : ∀ j, t'.marks.get! j = 0)
    (hp : t'.propagate = t.propagate) (htr : ∃ L, t'.trailL = T0 ++ L)
    (hns : ∀ r, t'.LiveRef r → t'.arena.redundant r = false → ∀ x ∈ t'.clauseL r, t'.IsTrue x →
      x ∈ t'.trailL.drop T0.length) :
    FA Φ E T0 t' := by
  let S' : Solver → Prop := fun v => t.outOfResources = false → CovRel E v
  have D1 : DI Φ S' t.propagate true (fv t) := h.di.recov (CovP.of h.cov)
  have D2 := f S' D1
  rw [← hp] at D2
  refine ⟨D2.recov (CovP.of trivial), fun ho' => ?_, hm, by rw [hp]; exact h.prop, htr, hns⟩
  obtain ⟨w, hw, h1⟩ := D2.cov
  exact (hw (ho ho')).trans h1.covRel

theorem FA.core {E t : Solver} {T0 : List Lit} (h : FA Φ E T0 t) : t.Core :=
  core_congr (t := t) (v := fv t) rfl rfl h.di.core

theorem FA.clause0 {E t : Solver} {T0 : List Lit} (h : FA Φ E T0 t) : t.clause.size = 0 := h.di.shd.clauseEmpty

theorem FA.setClause {E t : Solver} {T0 : List Lit} (h : FA Φ E T0 t) (C : U32Vec) (hC : C.size = 0) :
    FA Φ E T0 { t with clause := C } :=
  FA.step2 h (fun _ D => D.setClause C hC) id h.marks rfl h.trail h.ns

theorem FA.setMarks {E t : Solver} {T0 : List Lit} (h : FA Φ E T0 t) (m : ByteArray) (hm : m.size = t.marks.size)
    (hm0 : ∀ j, m.get! j = 0) : FA Φ E T0 { t with marks := m } :=
  FA.step2 h (fun _ D => by rw [fv_marks]; exact D.marks m hm) id hm0 rfl h.trail h.ns

theorem FA.unit {E t : Solver} {T0 : List Lit} (h : FA Φ E T0 t) {x : UInt32} {y : Lit} (hx : IDX y ≠ x)
    (hv : t.ValidLit y) (hun : ¬ t.IsTrue y ∧ ¬ t.IsFalse y) (hnv : nvF t.flags t.asg (IDX y).toNat = false)
    (hi : Implied Φ [y]) :
    FA Φ E T0 (t.learnedUnit y) ∧ XRF x t (t.learnedUnit y) ∧ (t.learnedUnit y).IsTrue y := by
  have hc := h.core
  obtain ⟨-, X, hT⟩ := cr_unit h.di (x := x) hx hv hun hnv hi
  rw [← fv_learnedUnit] at X hT
  obtain ⟨f1, f2, -, f4⟩ := learnedUnit_fields t y
  obtain ⟨-, -, -, -, -, -, -, -⟩ := learnedUnit_side t y
  have hTr := learnedUnit_trailL t y
  refine ⟨FA.step2 h (fun S D => by rw [fv_learnedUnit]; exact (cr_unit D (x := x) hx hv hun hnv hi).1)
    (fun e => by rw [← (learnedUnit_side t y).2.1]; exact e)
    (fun j => by rw [learnedUnit_marksEq]; exact h.marks j) f4 ?_ ?_,
    XRF.of_xfr X (fun l _ => by unfold watchesOf; rw [f2]) (elimF_learnedUnit t y), hT⟩
  · obtain ⟨L, hL⟩ := h.trail
    exact ⟨L ++ [y], by rw [hTr, hL, List.append_assoc]⟩
  · intro r hr hred z hz hzt
    have hr' : t.LiveRef r := by unfold LiveRef refsL at hr ⊢; rw [f1] at hr; exact hr
    have hred' : t.arena.redundant r = false := by rw [← f1]; exact hred
    have hz' : z ∈ t.clauseL r := by unfold clauseL at hz ⊢; rw [f1] at hz; exact hz
    obtain ⟨L, hL⟩ := h.trail
    rw [hTr, hL, List.append_assoc, List.drop_left]
    rcases (learnedUnit_isTrue hc hv z).mp hzt with rfl | ⟨-, hzt'⟩
    · exact List.mem_append_right _ (List.mem_singleton_self _)
    · have := h.ns r hr' hred' z hz' hzt'
      rw [hL, List.drop_left] at this
      exact List.mem_append_left _ this

theorem sub_mcg {V : Solver} (hlay : V.arena.Layout) {c : Ref} (hc : c ∈ V.refsL)
    (hsat : ∃ z ∈ V.clauseL c, V.IsTrue z) {R : List Lit} (h : Sub V R) : Sub (V.markClauseAsGarbage c) R := by
  have ha : (V.markClauseAsGarbage c).asg = V.asg := mcg_asg V c
  have hT : ∀ y, V.IsTrue y → (V.markClauseAsGarbage c).IsTrue y := fun y hy => by unfold IsTrue; rw [ha]; exact hy
  rcases h with ⟨y, hy, ht⟩ | ⟨d, hd, hsub⟩
  · exact Or.inl ⟨y, hy, hT y ht⟩
  · have hw : (V.markClauseAsGarbage c).watches = V.watches := (markClauseAsGarbage_lf V c).2.2.1
    rcases hd with ⟨r, hr, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
    · have hr' : V.LiveRef r := hr
      have hred' : V.arena.redundant r = false := hred
      have hsub' : ∀ y ∈ V.clauseL r, y ∈ R := hsub
      by_cases e : r = c
      · subst e
        obtain ⟨z, hz, hzt⟩ := hsat
        exact Or.inl ⟨z, hsub' z hz, hT z hzt⟩
      · obtain ⟨k1, k2, k3⟩ := mcg_live_fwd hlay hc hr' e
        generalize V.markClauseAsGarbage c = M at k1 k2 k3 hT hw ⊢
        refine Or.inr ⟨M.clauseL r, Or.inl ⟨r, k1, k3.trans hred', rfl⟩, ?_⟩
        show ∀ y ∈ M.clauseL r, y ∈ R
        rw [k2]; exact hsub'
    · have hab' : DBin V a b := (bv_bin V a b).mp hab
      generalize V.markClauseAsGarbage c = M at hT hw ⊢
      refine Or.inr ⟨[a, b], Or.inr ⟨a, b, (bv_bin M a b).mpr ?_, rfl⟩, hsub⟩
      unfold DBin watchesOf at hab' ⊢; rw [hw]; exact hab'

theorem FA.garbageSat {E t : Solver} {T0 : List Lit} (h : FA Φ E T0 t) (x : UInt32) {c : Ref} (hc : c ∈ t.refsL)
    (hsat : ∃ z ∈ t.clauseL c, t.IsTrue z) :
    FA Φ E T0 (t.markClauseAsGarbage c) ∧ XRF x t (t.markClauseAsGarbage c) := by
  have hlay : t.arena.Layout := h.di.lay
  obtain ⟨-, -, m3, m4⟩ := markClauseAsGarbage_lf t c
  have ha := mcg_asg t c
  have htr : (t.markClauseAsGarbage c).trailL = t.trailL := by unfold trailL; rw [ha]
  refine ⟨FA.step2 h (fun S D => by rw [fv_mcg]; exact D.garbageSat hc hsat) (fun e => by rw [← mcg_oor t c]; exact e)
    (fun j => by rw [mcg_marks]; exact h.marks j) (mcg_prop' t c) (by rw [htr]; exact h.trail) ?_, ?_⟩
  · intro r hr hred z hz hzt
    obtain ⟨-, k2, k3, k4⟩ := mcg_live hlay hc hr
    rw [htr]
    rw [k3] at hz
    exact h.ns r k2 (by rw [← k4]; exact hred) z hz (by unfold IsTrue at hzt ⊢; rw [← ha]; exact hzt)
  · refine ⟨fun l _ => by unfold watchesOf; rw [m3], elimF_mcg t c, by rw [m4], mcg_vars t c,
      fun y hy => by unfold IsTrue at hy ⊢; rw [ha]; exact hy, fun r _ hl => ?_, fun r hr => by rw [mcg_refsL hlay hc]; exact hr,
      fun R hs => by rw [fv_mcg]; exact sub_mcg (V := fv t) hlay hc hsat hs, fun e => by rw [← mcg_oor t c]; exact e⟩
    obtain ⟨-, k2, k3, -⟩ := mcg_live hlay hc hl
    exact ⟨k2, k3⟩


/-- Adding the filtered resolvent `C` of `R` (at least two literals, none true) as an irredundant
  clause, then resetting the clause stack. -/
theorem FA.newClause {E t : Solver} {T0 : List Lit} (h : FA Φ E T0 t) {x : UInt32} {L : Lit} (hL : IDX L = x)
    {R : List Lit} (hRV : ResV Φ (fv t) L R) (hnt : ∀ y ∈ R, ¬ t.IsTrue y)
    {C : U32Vec} (hC : C.view = rfilt (fv t) R) (h2 : 2 ≤ C.size) (C2 : U32Vec) (hC2 : C2.size = 0) :
    FA Φ E T0 { (({ t with clause := C } : Solver).newIrredundantClause).2 with clause := C2 } ∧
    XRF x t { (({ t with clause := C } : Solver).newIrredundantClause).2 with clause := C2 } ∧
    (({ (({ t with clause := C } : Solver).newIrredundantClause).2 with clause := C2 } : Solver).outOfResources = false →
      Sub (fv { (({ t with clause := C } : Solver).newIrredundantClause).2 with clause := C2 }) R) ∧
    (∀ r, t.LiveRef r → ({ (({ t with clause := C } : Solver).newIrredundantClause).2 with clause := C2 } : Solver).LiveRef r ∧
      ({ (({ t with clause := C } : Solver).newIrredundantClause).2 with clause := C2 } : Solver).clauseL r = t.clauseL r) := by
  have hc := h.core
  have hw : t.watching = false := h.di.dense
  have hlay : t.arena.Layout := h.di.lay
  have hv30 : t.vars.toNat < 2 ^ 30 := h.di.shd.inv.ws.varsBound
  have hA : ActF t.flags t.asg t.vars.toNat := h.di.shd.act.core
  have hmem : ∀ y ∈ C.view, y ∈ R ∧ ¬ t.IsFalse y := fun y hy => by
    rw [hC] at hy; exact (mem_rfilt (s := fv t) h.di.core).mp hy
  have hb2 : C.size = 2 → (C.get! 0).toNat < 2 ^ 31 ∧ (C.get! 1).toNat < 2 ^ 31 ∧
      elimF t.flags (IDX (C.get! 0)).toNat = false ∧ elimF t.flags (IDX (C.get! 1)).toNat = false := fun e => by
    have m0 := hmem _ (U32Vec.get!_mem_view C 0 (by omega))
    have m1 := hmem _ (U32Vec.get!_mem_view C 1 (by omega))
    exact ⟨lit_lt31 hv30 (hRV.valid _ m0.1), lit_lt31 hv30 (hRV.valid _ m1.1), elimF_of_nvF hA (hRV.act _ m0.1),
      elimF_of_nvF hA (hRV.act _ m1.1)⟩
  have hF := (fv_newClause ({ t with clause := C } : Solver) C hw hb2).2
  have hnd : C.view.Nodup := by rw [hC]; exact hRV.nodup.filter _
  have hn32 : C.size < 2 ^ 32 := by
    have := nodup_valid_length (s := dsh (fv t)) h.di.shd.inv.ws C.view hnd (fun y hy => hRV.valid y (hmem y hy).1)
    rw [U32Vec.length_view] at this; exact this
  have hNR := newClause_newref ({ t with clause := C } : Solver) C hlay hw hn32
  have hWO := newClause_watchesOf_other ({ t with clause := C } : Solver) C hlay hw
  have hFl := newClause_flags ({ t with clause := C } : Solver) C hw
  have hAsg := newClause_asg ({ t with clause := C } : Solver) C hw
  have eN : ({ t with clause := C } : Solver).newIrredundantClause =
      ({ t with clause := C } : Solver).newClause false false 0 C := rfl
  rw [eN]
  generalize hX : (({ t with clause := C } : Solver).newClause false false 0 C).2 = X at hF hNR hWO hFl hAsg
  have key : ∀ (S : Solver → Prop), DI Φ S t.propagate true (fv t) →
      ∃ T : Solver, fv { X with clause := C2 } = { T with clause := C2 } ∧ DI Φ S t.propagate true T ∧
        XFr x (fv t) T ∧ (T.outOfResources = false → Sub T R) := by
    intro S D
    obtain ⟨rr, T, eT, DT, XT, ST⟩ := cr_clause hL hRV D (XFr.refl x _) hC h2
    have e2 : ((({ fv t with clause := C } : Solver).newClause false false 0 C).2) = { T with clause := C } :=
      congrArg Prod.snd eT
    have hfX : fv X = { T with clause := C } := by rw [hF]; exact e2
    refine ⟨T, ?_, DT, XT, ST⟩
    show { fv X with clause := C2 } = _
    rw [hfX]
  obtain ⟨T, hfY, DT, XT, ST⟩ := key (fun _ => True) h.di
  have eA : X.arena = T.arena := by have e := congrArg Solver.arena hfY; exact e
  have eAsg : X.asg = t.asg := hAsg
  have eTr : ({ X with clause := C2 } : Solver).trailL = t.trailL := by unfold trailL; rw [show ({ X with clause := C2 } : Solver).asg = X.asg from rfl, eAsg]
  have eO : X.outOfResources = T.outOfResources := by have e := congrArg Solver.outOfResources hfY; exact e
  have eM : X.marks = T.marks := by have e := congrArg Solver.marks hfY; exact e
  have eP : X.propagate = T.propagate := by have e := congrArg Solver.propagate hfY; exact e
  have hXT : XFr x (fv t) (fv { X with clause := C2 }) := by rw [hfY]; exact XT.setClause C2
  refine ⟨FA.step2 h (fun S D => ?_) (fun e => ?_) (fun j => ?_) ?_ (by rw [eTr]; exact h.trail) ?_,
    XRF.of_xfr hXT (fun l hl => ?_) (fun v => elimF_of_fxS hFl.2 v), fun e => ?_, fun r hr => ?_⟩
  · obtain ⟨T', e', D', -, -⟩ := key S D
    rw [e']; exact D'.setClause C2 hC2
  · have : (fv t).outOfResources = false := by
      cases e' : (fv t).outOfResources
      · rfl
      · have := XT.oor e'; rw [← eO] at this; rw [show ({ X with clause := C2 } : Solver).outOfResources = X.outOfResources from rfl] at e
        rw [this] at e; simp at e
    exact this
  · show X.marks.get! j = 0; rw [eM, XT.marks]; exact h.marks j
  · show X.propagate = t.propagate; rw [eP]; exact (DT.pconn rfl).symm
  · intro r hr hred z hz hzt
    rw [eTr]
    have hzt' : t.IsTrue z := by unfold IsTrue at hzt ⊢; rw [← eAsg]; exact hzt
    by_cases hrt : r ∈ t.refsL
    · have hrT : T.LiveRef r := by unfold LiveRef refsL at hr ⊢; rw [← eA]; exact hr
      have k1 := XT.liveb r hrt hrT
      obtain ⟨-, k2, k3⟩ := XT.live r k1
      have hz' : z ∈ t.clauseL r := by
        have : z ∈ T.clauseL r := by unfold clauseL at hz ⊢; rw [← eA]; exact hz
        rw [k2] at this; exact this
      exact h.ns r k1 (by have : T.arena.redundant r = false := by rw [← eA]; exact hred
                          rw [k3] at this; exact this) z hz' hzt'
    · have := hNR r hr.1 hrt
      rw [show ({ X with clause := C2 } : Solver).clauseL r = X.clauseL r from rfl, this] at hz
      exact absurd hzt' (hnt z (hmem z hz).1)
  · show X.watchesOf l = t.watchesOf l
    rw [hWO l (fun y hy e => hRV.var y (hmem y hy).1 (by rw [e, hl, hL]))]
    rfl
  · rw [hfY]; exact ST (by rw [← eO]; exact e)
  · obtain ⟨k1, k2, -⟩ := XT.live r hr
    refine ⟨?_, ?_⟩
    · have k1' : T.LiveRef r := k1
      unfold LiveRef refsL at k1' ⊢
      rw [show ({ X with clause := C2 } : Solver).arena = X.arena from rfl, eA]; exact k1'
    · show X.clauseL r = t.clauseL r
      have k2' : T.clauseL r = t.clauseL r := k2
      unfold clauseL at k2' ⊢; rw [eA]; exact k2'

end FastelStep

end Solver
end LeanKissat
