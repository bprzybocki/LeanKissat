import LeanKissat.Proofs.FastelStep

/-!
# The resolvents of two clauses of the pivot (`do_fast_resolve`)

`SOut`: after `do_fast_resolve` on the watches of a clause of `LIT x` and of a clause of `NOT (LIT x)`,
either the formula is unsatisfiable (inconsistency at level 0), or `FA` and the frame `XRF` hold, and
the resolvents `Rn` added (without `x`) cover the pair: every assignment satisfying the true literals
and `Rn` satisfies one of the clauses without the pivot (`Cov2`).
-/

namespace LeanKissat
namespace Solver

section FastelDfr
variable {Φ : (Nat → Bool) → Prop}

/-- The outcome of a resolution step from `t` to `t'`, with the coverage `K` of the pair. -/
def SOut (Φ : (Nat → Bool) → Prop) (E : Solver) (T0 : List Lit) (x : UInt32) (t t' : Solver)
    (K : Solver → List (List Lit) → Prop) : Prop :=
  (t'.inconsistent = true → (¬ ∃ β, Φ β) ∧ t'.level = 0) ∧
  (t'.inconsistent = false → FA Φ E T0 t' ∧ XRF x t t' ∧ ∃ Rn : List (List Lit), (∀ R ∈ Rn, ∀ y ∈ R, IDX y ≠ x) ∧
    (t'.outOfResources = false → ∀ R ∈ Rn, Sub (fv t') R) ∧ (t'.outOfResources = false → K t' Rn))

theorem SOut.of {E t t' : Solver} {T0 : List Lit} {x : UInt32} {K : Solver → List (List Lit) → Prop}
    (h' : FA Φ E T0 t') (hr : XRF x t t') (Rn : List (List Lit)) (hv : ∀ R ∈ Rn, ∀ y ∈ R, IDX y ≠ x)
    (hs : t'.outOfResources = false → ∀ R ∈ Rn, Sub (fv t') R) (hK : t'.outOfResources = false → K t' Rn) :
    SOut Φ E T0 x t t' K :=
  ⟨fun e => absurd e (by rw [h'.incons]; simp), fun _ => ⟨h', hr, Rn, hv, hs, hK⟩⟩

theorem SOut.keep {E t : Solver} {T0 : List Lit} {x : UInt32} {K : Solver → List (List Lit) → Prop}
    (h : FA Φ E T0 t) (hK : t.outOfResources = false → K t []) : SOut Φ E T0 x t t K :=
  SOut.of h (XRF.refl x t) [] (by simp) (by simp) hK

theorem SOut.inc {E t : Solver} {T0 : List Lit} {x : UInt32} {K : Solver → List (List Lit) → Prop}
    (h : FA Φ E T0 t) (hu : ¬ ∃ β, Φ β) : SOut Φ E T0 x t { t with inconsistent := true } K :=
  ⟨fun _ => ⟨hu, h.di.level⟩, fun e => by simp at e⟩

theorem SOut.pre {E t t1 t' : Solver} {T0 : List Lit} {x : UInt32} {K : Solver → List (List Lit) → Prop}
    (h1 : XRF x t t1) (h : SOut Φ E T0 x t1 t' K) : SOut Φ E T0 x t t' K := by
  refine ⟨h.1, fun e => ?_⟩
  obtain ⟨F, X, Rn, hv, hs, hK⟩ := h.2 e
  exact ⟨F, h1.trans X, Rn, hv, hs, hK⟩

theorem SOut.unit {E t : Solver} {T0 : List Lit} {x : UInt32} {K : Solver → List (List Lit) → Prop}
    (h : FA Φ E T0 t) {u : Lit} (hx : IDX u ≠ x) (hv : t.ValidLit u) (hun : ¬ t.IsTrue u ∧ ¬ t.IsFalse u)
    (hnv : nvF t.flags t.asg (IDX u).toNat = false) (hi : Implied Φ [u]) {R : List Lit} (hR : u ∈ R)
    (hRx : ∀ y ∈ R, IDX y ≠ x)
    (hK : XRF x t (t.learnedUnit u) → (fv (t.learnedUnit u)).Core → K (t.learnedUnit u) [R]) :
    SOut Φ E T0 x t (t.learnedUnit u) K := by
  obtain ⟨F, X, T⟩ := FA.unit h hx hv hun hnv hi
  refine SOut.of F X [R] (by simpa using hRx) (fun _ R' hR' => ?_) (fun _ => hK X F.di.core)
  rw [List.mem_singleton] at hR'; subst hR'
  exact Or.inl ⟨u, hR, T⟩

theorem clear_size' (C : U32Vec) : C.clear.size = 0 := by
  unfold U32Vec.clear; rw [U32Vec.size_shrink]; simp

theorem view_nil {C : U32Vec} (h : C.size = 0) : C.view = [] :=
  List.eq_nil_of_length_eq_zero (by rw [U32Vec.length_view]; exact h)

/-! ### Two binary clauses -/

theorem dfrBB_spec {E t : Solver} {T0 : List Lit} (h : FA Φ E T0 t) {x : UInt32} {L clit dlit : Lit}
    (hL : IDX L = x) (hcb : DBin (fv t) L clit) (hdb : DBin (fv t) (NOT L) dlit) :
    SOut Φ E T0 x t (t.doFastResolveBinaryBinary clit dlit)
      (fun t' Rn => Cov2 (fv t') Rn L [L, clit] [NOT L, dlit]) := by
  have hc := h.core
  obtain ⟨-, -, hvc, hLc, hIc, -, hnc⟩ := h.di.dbin hcb
  obtain ⟨-, -, hvd, hNd, hId, -, hnd⟩ := h.di.dbin hdb
  have htc : clit ≠ NOT L := h.di.btaut _ _ hcb
  have htd : dlit ≠ NOT (NOT L) := h.di.btaut _ _ hdb
  rw [NOT_NOT] at htd
  have hxc : IDX clit ≠ x := by rw [← hL]; exact idx_ne_of (Ne.symm hLc) htc
  have hxd : IDX dlit ≠ x := by
    rw [← hL, ← IDX_NOT L]; exact idx_ne_of (Ne.symm hNd) (by rw [NOT_NOT]; exact htd)
  have hR : Implied Φ [clit, dlit] := by
    have := implied_resolve (lit := L) hIc hId
    have e : ([L, clit].filter (· ≠ L) ++ [NOT L, dlit].filter (· ≠ NOT L)) = [clit, dlit] := by
      simp [Ne.symm hLc, Ne.symm hNd]
    rw [e] at this; exact this
  have hcm : clit ∈ [L, clit] ∧ clit ≠ L := ⟨by simp, Ne.symm hLc⟩
  have hdm : dlit ∈ [NOT L, dlit] ∧ dlit ≠ NOT L := ⟨by simp, Ne.symm hNd⟩
  have hRx : ∀ y ∈ [clit, dlit], IDX y ≠ x := by simp [hxc, hxd]
  have hcov : ∀ t' : Solver, (fv t').Core → Cov2 (fv t') [[clit, dlit]] L [L, clit] [NOT L, dlit] :=
    fun t' hc' => cov2_res hc' (List.mem_singleton_self _) (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Or.inl hcm
      · exact Or.inr (Or.inl hdm))
  generalize ht' : t.doFastResolveBinaryBinary clit dlit = t'
  unfold doFastResolveBinaryBinary at ht'
  split at ht'
  · rename_i e1
    subst ht'
    have e1' : clit = NOT dlit := by simpa using e1
    refine SOut.keep h (fun _ => cov2_taut (z := clit) hcm.1 hcm.2 (by rw [e1', NOT_NOT]; simp) ?_)
    rw [e1', NOT_NOT]; exact hdm.2
  dsimp only at ht'
  split at ht'
  · rename_i p1
    subst ht'
    exact SOut.keep h (fun _ => cov2_left hcm.1 hcm.2 ((vPos_value hc clit).mp p1))
  split at ht'
  · rename_i p2
    subst ht'
    exact SOut.keep h (fun _ => cov2_right hdm.1 hdm.2 ((vPos_value hc dlit).mp p2))
  rename_i p1 p2
  have nc : ¬ t.IsTrue clit := fun e => p1 ((vPos_value hc clit).mpr e)
  have nd : ¬ t.IsTrue dlit := fun e => p2 ((vPos_value hc dlit).mpr e)
  split at ht'
  · rename_i p3
    subst ht'
    simp only [Bool.and_eq_true] at p3
    refine SOut.inc h (h.di.unsat_of hR (fun y hy => ?_))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact (vNeg_value hc _).mp p3.1
    · exact (vNeg_value hc _).mp p3.2
  rename_i p3
  split at ht'
  · rename_i p4
    subst ht'
    have fc : t.IsFalse clit := (vNeg_value hc _).mp p4
    have fd : ¬ t.IsFalse dlit := fun e => p3 (by rw [p4, (vNeg_value hc _).mpr e]; rfl)
    exact SOut.unit h hxd hvd ⟨nd, fd⟩ hnd (h.di.unit_of hR (fun y hy hne => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact fc
        · exact absurd rfl hne)) (List.mem_singleton_self _) (by simpa using hxd)
      (fun _ hc' => cov2_res hc' (List.mem_singleton_self _) (fun z hz => by
        rw [List.mem_singleton] at hz; subst hz; exact Or.inr (Or.inl hdm)))
  rename_i p4
  have fc : ¬ t.IsFalse clit := fun e => p4 ((vNeg_value hc _).mpr e)
  split at ht'
  · rename_i p5
    subst ht'
    have fd : t.IsFalse dlit := (vNeg_value hc _).mp p5
    exact SOut.unit h hxc hvc ⟨nc, fc⟩ hnc (h.di.unit_of hR (fun y hy hne => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact absurd rfl hne
        · exact fd)) (List.mem_singleton_self _) (by simpa using hxc)
      (fun _ hc' => cov2_res hc' (List.mem_singleton_self _) (fun z hz => by
        rw [List.mem_singleton] at hz; subst hz; exact Or.inl hcm))
  rename_i p5
  have fd : ¬ t.IsFalse dlit := fun e => p5 ((vNeg_value hc _).mpr e)
  split at ht'
  · rename_i p6
    subst ht'
    have e6 : clit = dlit := by simpa using p6
    exact SOut.unit h hxc hvc ⟨nc, fc⟩ hnc (h.di.unit_of hR (fun y hy hne => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact absurd rfl hne
        · exact absurd e6.symm hne)) (List.mem_singleton_self _) (by simpa using hxc)
      (fun _ hc' => cov2_res hc' (List.mem_singleton_self _) (fun z hz => by
        rw [List.mem_singleton] at hz; subst hz; exact Or.inl hcm))
  rename_i p6
  -- the binary resolvent
  have hne : clit ≠ dlit := by simpa using p6
  rename_i e1
  have hnt : clit ≠ NOT dlit := by simpa using e1
  generalize hp : ({ t with clause := (t.clause.push clit).push dlit } : Solver).newIrredundantClause = p at ht'
  obtain ⟨r1, X⟩ := p
  dsimp only at ht'
  have hX : X = (({ t with clause := (t.clause.push clit).push dlit } : Solver).newIrredundantClause).2 := by rw [hp]
  subst hX ht'
  have hRV : ResV Φ (fv t) L [clit, dlit] := by
    refine ⟨hR, by simp [hne], fun y hy hn => ?_, by simp [hvc, hvd], ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy hn
      rcases hy with rfl | rfl
      · rcases hn with e | e
        · exact NOT_ne _ e
        · exact hnt (by rw [← e, NOT_NOT])
      · rcases hn with e | e
        · exact hnt e.symm
        · exact NOT_ne _ e
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hnc
      · exact hnd
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · rw [hL]; exact hxc
      · rw [hL]; exact hxd
  have hv0 := view_nil h.clause0
  have hC : ((t.clause.push clit).push dlit).view = rfilt (fv t) [clit, dlit] := by
    rw [U32Vec.view_push, U32Vec.view_push, hv0]
    have a1 : vNeg ((fv t).value clit) = false := by
      cases e : vNeg ((fv t).value clit)
      · rfl
      · exact absurd ((vNeg_value hc _).mp e) fc
    have a2 : vNeg ((fv t).value dlit) = false := by
      cases e : vNeg ((fv t).value dlit)
      · rfl
      · exact absurd ((vNeg_value hc _).mp e) fd
    simp [rfilt, a1, a2]
  have h2 : 2 ≤ ((t.clause.push clit).push dlit).size := by
    rw [← U32Vec.length_view, U32Vec.view_push, U32Vec.view_push, hv0]; simp
  obtain ⟨F, X, S, -⟩ := FA.newClause h hL hRV (by simp [nc, nd]) hC h2 _ (clear_size' _)
  exact SOut.of F X [[clit, dlit]] (by simpa using hRx) (fun e R hR' => by
      rw [List.mem_singleton] at hR'; subst hR'; exact S e) (fun _ => hcov _ F.di.core)


/-! ### A binary and a large clause -/

theorem mcg_garbage_self {t : Solver} (hlay : t.arena.Layout) {c : Ref} (hc : c ∈ t.refsL) :
    (t.markClauseAsGarbage c).arena.garbage c = true := by
  rw [(markClauseAsGarbage_lf t c).2.1]; exact (setGarbage_gset hlay hc).2.1

theorem isFalse_not_true {s : Solver} {l : Lit} (hf : s.IsFalse l) : ¬ s.IsTrue l := by
  unfold IsTrue IsFalse at *; rw [hf]; decide

/-- The literals pushed by `dfrBinLargeLoop`. -/
def dblP (s0 : Solver) (pivot : UInt32) (lit : Lit) (o : Lit) : Bool :=
  !(IDX o == pivot) && !(o == lit) && !vNeg (s0.value o)

/-- The outcome of `dfrBinLargeLoop` over the literals `Q`: the pushed literals and no tautology or
  true literal, a tautology, or a true literal (then `c` is garbage). -/
def DBLO (s0 : Solver) (pivot : UInt32) (lit : Lit) (c : Ref) (Q : List Lit) (C : U32Vec) (res : Bool × Solver) :
    Prop :=
  (res.1 = true ∧ (∀ o ∈ Q, IDX o ≠ pivot → o ≠ lit → o ≠ NOT lit ∧ ¬ s0.IsTrue o) ∧
     ∃ C', res.2 = { s0 with clause := C' } ∧ C'.view = C.view ++ Q.filter (dblP s0 pivot lit)) ∨
  (res.1 = false ∧ NOT lit ∈ Q ∧ ∃ C', res.2 = { s0 with clause := C' }) ∨
  (res.1 = false ∧ (∃ o ∈ Q, IDX o ≠ pivot ∧ s0.IsTrue o) ∧
     ∃ C', res.2 = ({ s0 with clause := C' } : Solver).markClauseAsGarbage c)

theorem DBLO.skip {s0 : Solver} (hc : s0.Core) {pivot : UInt32} {lit : Lit} {c : Ref} {Q : List Lit} {C : U32Vec}
    {res : Bool × Solver} {o : Lit} (hs : IDX o = pivot ∨ o = lit ∨ (o ≠ NOT lit ∧ s0.IsFalse o))
    (h : DBLO s0 pivot lit c Q C res) : DBLO s0 pivot lit c (o :: Q) C res := by
  have hp : dblP s0 pivot lit o = false := by
    unfold dblP
    rcases hs with e | e | ⟨-, e⟩
    · simp [e]
    · simp [e]
    · simp [(vNeg_value hc o).mpr e]
  rcases h with ⟨e1, hall, C', e2, hv⟩ | ⟨e1, hn, C', e2⟩ | ⟨e1, ⟨o', ho, h1, h2⟩, C', e2⟩
  · refine Or.inl ⟨e1, fun o' ho' h1 h2 => ?_, C', e2, by rw [hv, List.filter_cons_of_neg (by simp [hp])]⟩
    rcases List.mem_cons.mp ho' with rfl | ho'
    · rcases hs with e | e | ⟨e, hf⟩
      · exact absurd e h1
      · exact absurd e h2
      · exact ⟨e, isFalse_not_true hf⟩
    · exact hall o' ho' h1 h2
  · exact Or.inr (Or.inl ⟨e1, List.mem_cons_of_mem _ hn, C', e2⟩)
  · exact Or.inr (Or.inr ⟨e1, ⟨o', List.mem_cons_of_mem _ ho, h1, h2⟩, C', e2⟩)

theorem DBLO.push {s0 : Solver} (hc : s0.Core) {pivot : UInt32} {lit : Lit} {c : Ref} {Q : List Lit} {C : U32Vec}
    {res : Bool × Solver} {o : Lit} (h1 : IDX o ≠ pivot) (h2 : o ≠ lit) (h3 : o ≠ NOT lit) (h4 : ¬ s0.IsTrue o)
    (h5 : ¬ s0.IsFalse o) (h : DBLO s0 pivot lit c Q (C.push o) res) : DBLO s0 pivot lit c (o :: Q) C res := by
  have hp : dblP s0 pivot lit o = true := by
    unfold dblP
    have : vNeg (s0.value o) = false := by
      cases e : vNeg (s0.value o)
      · rfl
      · exact absurd ((vNeg_value hc o).mp e) h5
    simp [h1, h2, this]
  rcases h with ⟨e1, hall, C', e2, hv⟩ | ⟨e1, hn, C', e2⟩ | ⟨e1, ⟨o', ho, k1, k2⟩, C', e2⟩
  · refine Or.inl ⟨e1, fun o' ho' k1 k2 => ?_, C', e2, ?_⟩
    · rcases List.mem_cons.mp ho' with rfl | ho'
      · exact ⟨h3, h4⟩
      · exact hall o' ho' k1 k2
    · rw [hv, U32Vec.view_push, List.filter_cons_of_pos hp]; simp
  · exact Or.inr (Or.inl ⟨e1, List.mem_cons_of_mem _ hn, C', e2⟩)
  · exact Or.inr (Or.inr ⟨e1, ⟨o', List.mem_cons_of_mem _ ho, k1, k2⟩, C', e2⟩)

theorem dfrBL_loop (s0 : Solver) (hc : s0.Core) (pivot : UInt32) (lit : Lit) (c : Ref) :
    ∀ k i (C : U32Vec), (s0.arena.size c).toNat - i = k →
      DBLO s0 pivot lit c ((s0.clauseL c).drop i) C
        (dfrBinLargeLoop pivot lit c (s0.arena.size c).toNat i { s0 with clause := C }) := by
  intro k
  induction k with
  | zero =>
    intro i C hk
    rw [dfrBinLargeLoop, ite_eq_right (by omega)]
    have hQ : (s0.clauseL c).drop i = [] := List.drop_eq_nil_of_le (by rw [clauseL_length]; omega)
    rw [hQ]
    exact Or.inl ⟨rfl, by simp, C, rfl, by simp⟩
  | succ k ih =>
    intro i C hk
    have hi : i < (s0.arena.size c).toNat := by omega
    have hQ : (s0.clauseL c).drop i = s0.arena.lit c i :: (s0.clauseL c).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [clauseL_length]; exact hi), clauseL_getElem]
    have IH := fun C => ih (i + 1) C (by omega)
    rw [hQ, dfrBinLargeLoop, ite_eq_left hi]
    have ev : ∀ o, ({ s0 with clause := C } : Solver).value o = s0.value o := fun _ => rfl
    simp only [ev]
    split
    · rename_i e; exact DBLO.skip hc (Or.inl (by simpa using e)) (IH C)
    split
    · rename_i e; exact DBLO.skip hc (Or.inr (Or.inl (by simpa using e))) (IH C)
    rename_i e1 e2
    split
    · rename_i e3
      have e3' : s0.arena.lit c i = NOT lit := by simpa using e3
      rw [e3']
      exact Or.inr (Or.inl ⟨rfl, List.mem_cons_self .., C, rfl⟩)
    rename_i e3
    have e3' : s0.arena.lit c i ≠ NOT lit := by simpa using e3
    split
    · rename_i e4
      exact DBLO.skip hc (Or.inr (Or.inr ⟨e3', (vNeg_value hc _).mp e4⟩)) (IH C)
    rename_i e4
    split
    · rename_i e5
      exact Or.inr (Or.inr ⟨rfl, ⟨_, List.mem_cons_self .., by simpa using e1, (vPos_value hc _).mp e5⟩, C, rfl⟩)
    rename_i e5
    exact DBLO.push hc (by simpa using e1) (by simpa using e2) e3' (fun h' => e5 ((vPos_value hc _).mpr h'))
      (fun h' => e4 ((vNeg_value hc _).mpr h')) (IH (C.push (s0.arena.lit c i)))


theorem SOut.garbage {E t : Solver} {T0 : List Lit} {x : UInt32} {K : Solver → List (List Lit) → Prop}
    (h : FA Φ E T0 t) {c : Ref} (hc : c ∈ t.refsL) (hsat : ∃ z ∈ t.clauseL c, t.IsTrue z) (C1 C2 : U32Vec)
    (hC2 : C2.size = 0) (hK : ∀ t' : Solver, t'.arena.garbage c = true → t'.outOfResources = false → K t' []) :
    SOut Φ E T0 x t { ({ t.markClauseAsGarbage c with clause := C1 } : Solver) with clause := C2 } K := by
  obtain ⟨F1, X1⟩ := FA.garbageSat h x hc hsat
  have hgM := mcg_garbage_self (t := t) h.di.lay hc
  generalize t.markClauseAsGarbage c = M at F1 X1 hgM ⊢
  exact SOut.of (F1.setClause C2 hC2) (X1.setClause C2) [] (fun _ h => absurd h List.not_mem_nil)
    (fun _ _ h => absurd h List.not_mem_nil) (hK { M with clause := C2 } hgM)

theorem covBL_of {x : UInt32} {t t' : Solver} (X : XRF x t t') (hc' : (fv t').Core) {c : Ref} (hcr : c ∈ t.refsL)
    {P lit : Lit} {R : List Lit} (hRsub : ∀ z ∈ R, (z ∈ [P, lit] ∧ z ≠ P) ∨ (z ∈ t.clauseL c ∧ z ≠ NOT P)) :
    (fv t').LiveRef c → Cov2 (fv t') [R] P [P, lit] ((fv t').clauseL c) := fun hl => by
  have e : (fv t').clauseL c = t.clauseL c := (X.liveb c hcr hl).2
  rw [e]
  exact cov2_res hc' (List.mem_singleton_self _) (fun z hz => by
    rcases hRsub z hz with a | a
    · exact Or.inl a
    · exact Or.inr (Or.inl a))

theorem NOT_inj' {a b : Lit} (h : NOT a = NOT b) : a = b := by
  have := congrArg NOT h; rwa [NOT_NOT, NOT_NOT] at this

/-- `do_fast_resolve_binary_large` on the binary clause `(P ∨ lit)` and the large clause `c` of
  `NOT P`. -/
theorem dfrBL_spec {E t : Solver} {T0 : List Lit} (h : FA Φ E T0 t) {x : UInt32} {P lit : Lit} (hP : IDX P = x)
    (hb : DBin (fv t) P lit) {c : Ref} (hcr : c ∈ t.refsL) (hred : t.arena.redundant c = false)
    (hcP : t.arena.garbage c = false → NOT P ∈ t.clauseL c) :
    SOut Φ E T0 x t (t.doFastResolveBinaryLarge x lit c)
      (fun t' Rn => (fv t').LiveRef c → Cov2 (fv t') Rn P [P, lit] ((fv t').clauseL c)) := by
  have hc := h.core
  obtain ⟨-, -, hvl, hPl, hIb, -, hnl⟩ := h.di.dbin hb
  have htl : lit ≠ NOT P := h.di.btaut _ _ hb
  have hxl : IDX lit ≠ x := by rw [← hP]; exact idx_ne_of (Ne.symm hPl) htl
  have hlm : lit ∈ [P, lit] ∧ lit ≠ P := ⟨by simp, Ne.symm hPl⟩
  generalize ht' : t.doFastResolveBinaryLarge x lit c = t'
  unfold doFastResolveBinaryLarge at ht'
  split at ht'
  · rename_i hg
    subst ht'
    exact SOut.keep h (fun _ hl => by have := hl.2; exact absurd (this.symm.trans hg) (by simp))
  rename_i hg
  have hg' : t.arena.garbage c = false := by simpa using hg
  have hlive : t.LiveRef c := ⟨hcr, hg'⟩
  have hNP := hcP hg'
  obtain ⟨-, hcnd, hcv⟩ := h.di.live c hlive
  have hcI : Implied Φ (t.clauseL c) := h.di.db c hlive
  have hcA := h.di.act c hlive hred
  have hcT : NoTaut (t.clauseL c) := h.di.taut c hlive
  have hPc : P ∉ t.clauseL c := fun e => hcT (NOT P) hNP (by rw [NOT_NOT]; exact e)
  dsimp only at ht'
  split at ht'
  · rename_i p1
    subst ht'
    exact SOut.keep h (fun _ _ => cov2_left hlm.1 hlm.2 ((vPos_value hc lit).mp p1))
  rename_i p1
  have nl : ¬ t.IsTrue lit := fun e => p1 ((vPos_value hc lit).mpr e)
  have e0 : (if (t.value lit == 0) = true then ({ t with clause := t.clause.push lit } : Solver) else t) =
      { t with clause := if (t.value lit == 0) = true then t.clause.push lit else t.clause } := by
    split <;> rfl
  rw [e0] at ht'
  generalize hC0 : (if (t.value lit == 0) = true then t.clause.push lit else t.clause) = C0 at ht'
  have hv0 := view_nil h.clause0
  have hz : (t.value lit == 0) = !vNeg (t.value lit) := by
    cases e : (t.value lit == 0)
    · have : t.value lit ≠ 0 := by simpa using e
      have hf : t.IsFalse lit := by
        apply Classical.byContradiction; intro hf; exact this ((value_zero hc lit).mpr ⟨nl, hf⟩)
      rw [(vNeg_value hc lit).mpr hf]; rfl
    · have : t.value lit = 0 := by simpa using e
      have hf := ((value_zero hc lit).mp this).2
      cases e' : vNeg (t.value lit)
      · rfl
      · exact absurd ((vNeg_value hc lit).mp e') hf
  have hC0v : C0.view = (if (!vNeg (t.value lit)) = true then [lit] else []) := by
    rw [← hC0, ← hz]; split
    · rw [U32Vec.view_push, hv0]; rfl
    · exact hv0
  have hL := dfrBL_loop t hc x lit c _ 0 C0 rfl
  rw [List.drop_zero] at hL
  obtain ⟨R, hRdef⟩ : ∃ R, R = lit :: (t.clauseL c).filter (fun o => !(IDX o == x) && !(o == lit)) := ⟨_, rfl⟩
  have hmemR : ∀ y, y ∈ R ↔ y = lit ∨ (y ∈ t.clauseL c ∧ IDX y ≠ x ∧ y ≠ lit) := by
    intro y; rw [hRdef]; simp [List.mem_filter]
  have hRx : ∀ y ∈ R, IDX y ≠ x := fun y hy => by
    rcases (hmemR y).mp hy with rfl | ⟨-, a, -⟩
    · exact hxl
    · exact a
  have hRsub : ∀ z ∈ R, (z ∈ [P, lit] ∧ z ≠ P) ∨ (z ∈ t.clauseL c ∧ z ≠ NOT P) := fun z hz => by
    rcases (hmemR z).mp hz with rfl | ⟨a, b, -⟩
    · exact Or.inl hlm
    · exact Or.inr ⟨a, fun e => b (by rw [e, IDX_NOT, hP])⟩
  rcases hL with ⟨e1, hall, C', e2, hv⟩ | ⟨e1, hn, C', e2⟩ | ⟨e1, ⟨o, ho, hox, hot⟩, C', e2⟩
  · have hpair : dfrBinLargeLoop x lit c (t.arena.size c).toNat 0 { t with clause := C0 } =
        (true, { t with clause := C' }) := Prod.ext e1 e2
    rw [hpair] at ht'
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at ht'
    have hnt : ∀ y ∈ R, ¬ t.IsTrue y := fun y hy => by
      rcases (hmemR y).mp hy with rfl | ⟨a, b, d⟩
      · exact nl
      · exact (hall y a b d).2
    have hRV : ResV Φ (fv t) P R := by
      refine ⟨Implied.perm (implied_resolve (lit := P) hIb hcI) (fun y hy => ?_), ?_, fun y hy hn => ?_,
        fun y hy => ?_, fun y hy => ?_, fun y hy => by rw [hP]; exact hRx y hy⟩
      · rw [hmemR]
        rcases List.mem_append.mp hy with hy | hy
        · rw [List.mem_filter] at hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy.1 with rfl | rfl
          · exact absurd hy.2 (by simp)
          · exact Or.inl rfl
        · rw [List.mem_filter] at hy
          have hne : y ≠ NOT P := by simpa using hy.2
          by_cases el : y = lit
          · exact Or.inl el
          · refine Or.inr ⟨hy.1, fun e => ?_, el⟩
            rcases (IDX_eq_iff y P).mp (by rw [e, hP]) with e' | e'
            · exact hPc (e' ▸ hy.1)
            · exact hne e'
      · rw [hRdef, List.nodup_cons]
        exact ⟨by simp [List.mem_filter], hcnd.filter _⟩
      · rcases (hmemR y).mp hy with rfl | ⟨a, b, d⟩
        · rcases (hmemR _).mp hn with e | ⟨a', b', d'⟩
          · exact NOT_ne _ e
          · exact (hall _ a' b' d').1 rfl
        · rcases (hmemR _).mp hn with e | ⟨a', -, -⟩
          · exact (hall y a b d).1 (by rw [← e, NOT_NOT])
          · exact hcT y a a'
      · rcases (hmemR y).mp hy with rfl | ⟨a, -, -⟩
        · exact hvl
        · exact hcv y a
      · rcases (hmemR y).mp hy with rfl | ⟨a, -, -⟩
        · exact hnl
        · exact hcA y a
    have hCR : C'.view = rfilt (fv t) R := by
      rw [hv, hC0v, hRdef]
      unfold rfilt
      rw [List.filter_cons, List.filter_filter]
      have hq : (t.clauseL c).filter (dblP t x lit) =
          (t.clauseL c).filter (fun a => !vNeg ((fv t).value a) && (!(IDX a == x) && !(a == lit))) :=
        List.filter_congr (fun a _ => by
          unfold dblP
          show (!(IDX a == x) && !(a == lit) && !vNeg (t.value a)) = (!vNeg (t.value a) && (!(IDX a == x) && !(a == lit)))
          cases (IDX a == x) <;> cases (a == lit) <;> cases vNeg (t.value a) <;> rfl)
      rw [hq]
      show _ = if (!vNeg (t.value lit)) = true then _ else _
      split <;> simp
    have hfR : ∀ y ∈ R, y ∉ C'.view → (fv t).IsFalse y := fun y hy hn => by
      rcases rfilt_or h.di.core R y hy with a | a
      · rw [← hCR] at a; exact absurd a hn
      · exact a
    split at ht'
    · rename_i e3
      subst ht'
      have e3' : C'.size = 0 := by simpa using e3
      refine SOut.pre ((XRF.refl x t).setClause C') (SOut.inc (FA.setClause h C' e3')
        (h.di.unsat_of hRV.imp (fun y hy => hfR y hy (by rw [view_nil e3']; simp))))
    rename_i e3
    split at ht'
    · rename_i e4
      subst ht'
      have e4' : C'.size = 1 := by simpa using e4
      have hv1 := view_one C' e4'
      have hu : C'.get! 0 ∈ C'.view := by rw [hv1]; simp
      have huR : C'.get! 0 ∈ R ∧ ¬ (fv t).IsFalse (C'.get! 0) := by
        rw [hCR] at hu; exact (mem_rfilt h.di.core).mp hu
      have hi : Implied Φ [C'.get! 0] := h.di.unit_of hRV.imp (fun y hy hne => hfR y hy (by
        rw [hv1]; simpa using hne))
      have F1 := FA.setClause h C'.clear (clear_size' _)
      refine SOut.pre ((XRF.refl x t).setClause C'.clear) (SOut.unit F1 (hRx _ huR.1) (hRV.valid _ huR.1)
        ⟨hnt _ huR.1, huR.2⟩ (hRV.act _ huR.1) hi huR.1 hRx (fun X1 hc' => ?_))
      exact covBL_of (((XRF.refl x t).setClause C'.clear).trans X1) hc' hcr hRsub
    rename_i e4
    have h2 : 2 ≤ C'.size := by
      have a : C'.size ≠ 0 := by simpa using e3
      have b : C'.size ≠ 1 := by simpa using e4
      omega
    generalize hp : ({ t with clause := C' } : Solver).newIrredundantClause = p at ht'
    obtain ⟨r1, X⟩ := p
    dsimp only at ht'
    have hX : X = (({ t with clause := C' } : Solver).newIrredundantClause).2 := by rw [hp]
    subst hX ht'
    obtain ⟨F, X, S, -⟩ := FA.newClause h hP hRV hnt hCR h2 _ (clear_size' _)
    exact SOut.of F X [R] (by simpa using hRx) (fun e R' hR' => by
      rw [List.mem_singleton] at hR'; subst hR'; exact S e) (fun _ => covBL_of X F.di.core hcr hRsub)
  · have hpair : dfrBinLargeLoop x lit c (t.arena.size c).toNat 0 { t with clause := C0 } =
        (false, { t with clause := C' }) := Prod.ext e1 e2
    rw [hpair] at ht'
    simp only [Bool.not_false, ite_true] at ht'
    subst ht'
    refine SOut.of (FA.setClause h _ (clear_size' C')) ((XRF.refl x t).setClause _) [] (by simp) (by simp)
      (fun _ _ => cov2_taut (z := lit) hlm.1 hlm.2 hn (fun e => hPl (NOT_inj' e).symm))
  · have hpair : dfrBinLargeLoop x lit c (t.arena.size c).toNat 0 { t with clause := C0 } =
        (false, ({ t with clause := C' } : Solver).markClauseAsGarbage c) := Prod.ext e1 e2
    rw [hpair] at ht'
    simp only [Bool.not_false, ite_true] at ht'
    rw [mcg_cl] at ht'
    subst ht'
    exact SOut.garbage h hcr ⟨o, ho, hot⟩ _ _ (clear_size' _) (fun t' hg _ hl => by
      have := hl.2; rw [show (fv t').arena = t'.arena from rfl, hg] at this; exact absurd this (by decide))


/-! ### Two large clauses -/

/-- Marking a literal. -/
def set1 (m : ByteArray) (y : Lit) : ByteArray := m.set! y.toNat 1

theorem foldl_set1 : ∀ (P : List Lit) (m : ByteArray), (P.foldl set1 m).size = m.size ∧
    ∀ j, ((P.foldl set1 m).get! j ≠ 0 ↔ m.get! j ≠ 0 ∨ ∃ y ∈ P, y.toNat = j ∧ j < m.size)
  | [], m => ⟨rfl, fun j => by simp⟩
  | y :: P, m => by
    obtain ⟨h1, h2⟩ := foldl_set1 P (set1 m y)
    have hs : (set1 m y).size = m.size := ByteArray.size_set!' _ _ _
    refine ⟨by rw [List.foldl_cons, h1, hs], fun j => ?_⟩
    rw [List.foldl_cons, h2, hs]
    unfold set1; rw [ByteArray.get!_set!]
    constructor
    · rintro (h | ⟨z, hz, e, hj⟩)
      · split at h
        · rename_i hh; exact Or.inr ⟨y, List.mem_cons_self .., hh.1, hh.1 ▸ hh.2⟩
        · exact Or.inl h
      · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, e, hj⟩
    · rintro (h | ⟨z, hz, e, hj⟩)
      · split
        · exact Or.inl (by decide)
        · exact Or.inl h
      · rcases List.mem_cons.mp hz with rfl | hz
        · rw [ite_eq_left ⟨e, e ▸ hj⟩]; exact Or.inl (by decide)
        · exact Or.inr ⟨z, hz, e, hj⟩

theorem unmarkStack_size (clause : U32Vec) (n : Nat) (i : Nat) (m : ByteArray) :
    (unmarkStack clause n i m).size = m.size := by
  rw [unmarkStack]
  split
  · rw [unmarkStack_size]; exact ByteArray.size_set!' _ _ _
  · rfl
termination_by n - i

theorem unmarkStack_zero (clause : U32Vec) (n : Nat) (i : Nat) (m : ByteArray)
    (h : ∀ j, m.get! j ≠ 0 → ∃ k, i ≤ k ∧ k < n ∧ (clause.get! k).toNat = j) :
    ∀ j, (unmarkStack clause n i m).get! j = 0 := by
  rw [unmarkStack]
  split
  · rename_i hi
    apply unmarkStack_zero clause n (i + 1)
    intro j hj
    rw [ByteArray.get!_set!] at hj
    split at hj
    · exact absurd rfl hj
    · rename_i hne
      obtain ⟨k, hk1, hk2, hk3⟩ := h j hj
      by_cases e : k = i
      · subst e
        exfalso
        apply hj
        apply ByteArray.get!_oob
        intro hlt; exact hne ⟨hk3, by rw [hk3]; exact hlt⟩
      · exact ⟨k, by omega, hk2, hk3⟩
  · intro j
    apply Classical.byContradiction; intro hj
    obtain ⟨k, hk1, hk2, -⟩ := h j hj
    omega
termination_by n - i

theorem prefix_get {C : U32Vec} {P Q : List Lit} (h : C.view = P ++ Q) {y : Lit} (hy : y ∈ P) :
    ∃ k, k < P.length ∧ C.get! k = y := by
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp hy
  refine ⟨k, hk, ?_⟩
  rw [U32Vec.get!_eq_view, h, List.getD_eq_getElem?_getD, List.getElem?_append_left hk,
    List.getElem?_eq_getElem hk, Option.getD_some, e]

/-- The literals pushed and marked by `dfrLargeFirstLoop`. -/
def dlfP (s0 : Solver) (pivot : UInt32) (o : Lit) : Bool := !(IDX o == pivot) && !vNeg (s0.value o)

/-- The outcome of `dfrLargeFirstLoop` over the literals `Q`. -/
def DLFO (s0 : Solver) (pivot : UInt32) (Q : List Lit) (clause : U32Vec) (marks : ByteArray)
    (r : Bool × U32Vec × ByteArray) : Prop :=
  (r.1 = true ∧ (∀ o ∈ Q, IDX o ≠ pivot → ¬ s0.IsTrue o) ∧ r.2.1.view = clause.view ++ Q.filter (dlfP s0 pivot) ∧
    r.2.2 = (Q.filter (dlfP s0 pivot)).foldl set1 marks) ∨
  (r.1 = false ∧ (∃ o ∈ Q, IDX o ≠ pivot ∧ s0.IsTrue o) ∧
    ∃ Pu : List Lit, r.2.1.view = clause.view ++ Pu ∧ r.2.2 = Pu.foldl set1 marks)

theorem dfrLF_loop (s0 : Solver) (hc : s0.Core) (pivot : UInt32) (c : Ref) :
    ∀ k i (clause : U32Vec) (marks : ByteArray), (s0.arena.size c).toNat - i = k →
      DLFO s0 pivot ((s0.clauseL c).drop i) clause marks
        (s0.dfrLargeFirstLoop pivot c (s0.arena.size c).toNat i clause marks) := by
  intro k
  induction k with
  | zero =>
    intro i clause marks hk
    rw [dfrLargeFirstLoop, ite_eq_right (by omega)]
    have hQ : (s0.clauseL c).drop i = [] := List.drop_eq_nil_of_le (by rw [clauseL_length]; omega)
    rw [hQ]
    exact Or.inl ⟨rfl, by simp, by simp, rfl⟩
  | succ k ih =>
    intro i clause marks hk
    have hi : i < (s0.arena.size c).toNat := by omega
    have hQ : (s0.clauseL c).drop i = s0.arena.lit c i :: (s0.clauseL c).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [clauseL_length]; exact hi), clauseL_getElem]
    have IH := fun cl m => ih (i + 1) cl m (by omega)
    rw [hQ, dfrLargeFirstLoop, ite_eq_left hi]
    generalize s0.arena.lit c i = o
    generalize (s0.clauseL c).drop (i + 1) = Q at IH
    dsimp only
    split
    · rename_i e
      have e' : IDX o = pivot := by simpa using e
      have hp : dlfP s0 pivot o = false := by unfold dlfP; simp [e']
      rcases IH clause marks with ⟨e1, hall, hv, hm⟩ | ⟨e1, ho, Pu, hv, hm⟩
      · refine Or.inl ⟨e1, fun o' ho' hx => ?_, by rw [hv, List.filter_cons_of_neg (by simp [hp])],
          by rw [hm, List.filter_cons_of_neg (by simp [hp])]⟩
        rcases List.mem_cons.mp ho' with rfl | ho'
        · exact absurd e' hx
        · exact hall o' ho' hx
      · obtain ⟨o', ho', h1, h2⟩ := ho
        exact Or.inr ⟨e1, ⟨o', List.mem_cons_of_mem _ ho', h1, h2⟩, Pu, hv, hm⟩
    rename_i e
    have e' : IDX o ≠ pivot := by simpa using e
    split
    · rename_i e2
      have hp : dlfP s0 pivot o = false := by unfold dlfP; simp [e2]
      have hf : s0.IsFalse o := (vNeg_value hc o).mp e2
      rcases IH clause marks with ⟨e1, hall, hv, hm⟩ | ⟨e1, ho, Pu, hv, hm⟩
      · refine Or.inl ⟨e1, fun o' ho' hx => ?_, by rw [hv, List.filter_cons_of_neg (by simp [hp])],
          by rw [hm, List.filter_cons_of_neg (by simp [hp])]⟩
        rcases List.mem_cons.mp ho' with rfl | ho'
        · exact isFalse_not_true hf
        · exact hall o' ho' hx
      · obtain ⟨o', ho', h1, h2⟩ := ho
        exact Or.inr ⟨e1, ⟨o', List.mem_cons_of_mem _ ho', h1, h2⟩, Pu, hv, hm⟩
    rename_i e2
    split
    · rename_i e3
      exact Or.inr ⟨rfl, ⟨o, List.mem_cons_self .., e', (vPos_value hc o).mp e3⟩, [], by simp, rfl⟩
    rename_i e3
    have hp : dlfP s0 pivot o = true := by
      unfold dlfP; simp [e']; simpa using e2
    rcases IH (clause.push o) (marks.set! o.toNat 1) with ⟨e1, hall, hv, hm⟩ | ⟨e1, ho, Pu, hv, hm⟩
    · refine Or.inl ⟨e1, fun o' ho' hx => ?_, by rw [hv, List.filter_cons_of_pos hp, U32Vec.view_push]; simp,
        by rw [hm, List.filter_cons_of_pos hp, List.foldl_cons]; rfl⟩
      rcases List.mem_cons.mp ho' with rfl | ho'
      · exact fun h' => e3 ((vPos_value hc _).mpr h')
      · exact hall o' ho' hx
    · obtain ⟨o', ho', h1, h2⟩ := ho
      exact Or.inr ⟨e1, ⟨o', List.mem_cons_of_mem _ ho', h1, h2⟩, o :: Pu,
        by rw [hv, U32Vec.view_push]; simp, by rw [hm, List.foldl_cons]; rfl⟩

/-- The literals pushed by `dfrLargeSecondLoop`. -/
def dlsP (s0 : Solver) (pivot : UInt32) (m : ByteArray) (o : Lit) : Bool :=
  !(IDX o == pivot) && !vNeg (s0.value o) && (m.get! o.toNat == 0)

/-- The outcome of `dfrLargeSecondLoop` over the literals `Q`. -/
def DLSO (s0 : Solver) (pivot : UInt32) (m : ByteArray) (Q : List Lit) (clause : U32Vec) (r : Bool × U32Vec) :
    Prop :=
  (r.1 = true ∧ (∀ o ∈ Q, IDX o ≠ pivot → ¬ s0.IsTrue o ∧
      (¬ s0.IsFalse o → m.get! o.toNat ≠ 0 ∨ m.get! (NOT o).toNat = 0)) ∧
    r.2.view = clause.view ++ Q.filter (dlsP s0 pivot m)) ∨
  (r.1 = false ∧ (∃ o ∈ Q, IDX o ≠ pivot ∧ (s0.IsTrue o ∨ (¬ s0.IsFalse o ∧ m.get! (NOT o).toNat ≠ 0))) ∧
    ∃ Pu : List Lit, r.2.view = clause.view ++ Pu)

theorem dfrLS_loop (s0 : Solver) (hc : s0.Core) (pivot : UInt32) (d : Ref) (m : ByteArray) :
    ∀ k i (clause : U32Vec), (s0.arena.size d).toNat - i = k →
      DLSO s0 pivot m ((s0.clauseL d).drop i) clause
        (s0.dfrLargeSecondLoop pivot d (s0.arena.size d).toNat i clause m) := by
  intro k
  induction k with
  | zero =>
    intro i clause hk
    rw [dfrLargeSecondLoop, ite_eq_right (by omega)]
    have hQ : (s0.clauseL d).drop i = [] := List.drop_eq_nil_of_le (by rw [clauseL_length]; omega)
    rw [hQ]
    exact Or.inl ⟨rfl, by simp, by simp⟩
  | succ k ih =>
    intro i clause hk
    have hi : i < (s0.arena.size d).toNat := by omega
    have hQ : (s0.clauseL d).drop i = s0.arena.lit d i :: (s0.clauseL d).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [clauseL_length]; exact hi), clauseL_getElem]
    have IH := fun cl => ih (i + 1) cl (by omega)
    rw [hQ, dfrLargeSecondLoop, ite_eq_left hi]
    generalize s0.arena.lit d i = o
    generalize (s0.clauseL d).drop (i + 1) = Q at IH
    dsimp only
    -- the cases that go on without pushing
    have skip : ∀ (hp : dlsP s0 pivot m o = false)
        (ho : IDX o ≠ pivot → ¬ s0.IsTrue o ∧ (¬ s0.IsFalse o → m.get! o.toNat ≠ 0 ∨ m.get! (NOT o).toNat = 0)),
        DLSO s0 pivot m (o :: Q) clause (s0.dfrLargeSecondLoop pivot d (s0.arena.size d).toNat (i + 1) clause m) := by
      intro hp ho
      rcases IH clause with ⟨e1, hall, hv⟩ | ⟨e1, hx, Pu, hv⟩
      · refine Or.inl ⟨e1, fun o' ho' hx => ?_, by rw [hv, List.filter_cons_of_neg (by simp [hp])]⟩
        rcases List.mem_cons.mp ho' with rfl | ho'
        · exact ho hx
        · exact hall o' ho' hx
      · obtain ⟨o', ho', h1, h2⟩ := hx
        exact Or.inr ⟨e1, ⟨o', List.mem_cons_of_mem _ ho', h1, h2⟩, Pu, hv⟩
    split
    · rename_i e
      have e' : IDX o = pivot := by simpa using e
      exact skip (by unfold dlsP; simp [e']) (fun hx => absurd e' hx)
    rename_i e
    have e' : IDX o ≠ pivot := by simpa using e
    split
    · rename_i e2
      have hf : s0.IsFalse o := (vNeg_value hc o).mp e2
      exact skip (by unfold dlsP; simp [e2]) (fun _ => ⟨isFalse_not_true hf, fun h' => absurd hf h'⟩)
    rename_i e2
    have hnf : ¬ s0.IsFalse o := fun h' => e2 ((vNeg_value hc o).mpr h')
    split
    · rename_i e3
      exact Or.inr ⟨rfl, ⟨o, List.mem_cons_self .., e', Or.inl ((vPos_value hc o).mp e3)⟩, [], by simp⟩
    rename_i e3
    have hnt : ¬ s0.IsTrue o := fun h' => e3 ((vPos_value hc o).mpr h')
    split
    · rename_i e4
      have e4' : m.get! o.toNat ≠ 0 := by simpa using e4
      exact skip (by unfold dlsP; simp [e4']) (fun _ => ⟨hnt, fun _ => Or.inl e4'⟩)
    rename_i e4
    have e4' : m.get! o.toNat = 0 := by simpa using e4
    split
    · rename_i e5
      have e5' : m.get! (NOT o).toNat ≠ 0 := by simpa using e5
      exact Or.inr ⟨rfl, ⟨o, List.mem_cons_self .., e', Or.inr ⟨hnf, e5'⟩⟩, [], by simp⟩
    rename_i e5
    have e5' : m.get! (NOT o).toNat = 0 := by simpa using e5
    have hp : dlsP s0 pivot m o = true := by
      unfold dlsP; simp [e', e4']; simpa using e2
    rcases IH (clause.push o) with ⟨e1, hall, hv⟩ | ⟨e1, hx, Pu, hv⟩
    · refine Or.inl ⟨e1, fun o' ho' hx => ?_, by rw [hv, List.filter_cons_of_pos hp, U32Vec.view_push]; simp⟩
      rcases List.mem_cons.mp ho' with rfl | ho'
      · exact ⟨hnt, fun _ => Or.inr e5'⟩
      · exact hall o' ho' hx
    · obtain ⟨o', ho', h1, h2⟩ := hx
      exact Or.inr ⟨e1, ⟨o', List.mem_cons_of_mem _ ho', h1, h2⟩, o :: Pu, by rw [hv, U32Vec.view_push]; simp⟩

end FastelDfr

end Solver
end LeanKissat
