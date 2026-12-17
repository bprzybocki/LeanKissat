import LeanKissat.Proofs.FastelCount

/-!
# Counting the resolvents of two large clauses (`can_fast_resolve_large_large`)

The first loop marks and pushes the literals of the first clause, the second loop pushes the
literals of the second clause not marked; the step finds the pair satisfied (an antecedent is
garbage) or tautological, or the resolvent is a unit, empty, or strengthens (subsumes) an antecedent.
-/

namespace LeanKissat
namespace Solver
section FastelCountLL
variable {Φ : (Nat → Bool) → Prop}

/-- The marks set by `dfrLargeFirstLoop` from position `i` are literals of `c` at positions `i` on. -/
theorem dfrLF_mk (s0 : Solver) (pivot : UInt32) (c : Ref) (n : Nat) :
    ∀ k i (C : U32Vec) (M : ByteArray), n - i = k → ∀ j,
      (s0.dfrLargeFirstLoop pivot c n i C M).2.2.get! j ≠ 0 →
        M.get! j ≠ 0 ∨ ∃ k', i ≤ k' ∧ k' < n ∧ (s0.arena.lit c k').toNat = j := by
  intro k
  induction k with
  | zero =>
    intro i C M hk j hj
    rw [dfrLargeFirstLoop, ite_eq_right (by omega)] at hj
    exact Or.inl hj
  | succ k ih =>
    intro i C M hk j hj
    have hi : i < n := by omega
    have IH := fun C M j hj => ih (i + 1) C M (by omega) j hj
    rw [dfrLargeFirstLoop, ite_eq_left hi] at hj
    dsimp only at hj
    have lift : ∀ M' : ByteArray, (M'.get! j ≠ 0 → M.get! j ≠ 0 ∨ ∃ k', i ≤ k' ∧ k' < n ∧ (s0.arena.lit c k').toNat = j) →
        (M'.get! j ≠ 0 ∨ ∃ k', i + 1 ≤ k' ∧ k' < n ∧ (s0.arena.lit c k').toNat = j) →
        M.get! j ≠ 0 ∨ ∃ k', i ≤ k' ∧ k' < n ∧ (s0.arena.lit c k').toNat = j := by
      intro M' hM' h'
      rcases h' with a | ⟨k', a1, a2, a3⟩
      · exact hM' a
      · exact Or.inr ⟨k', by omega, a2, a3⟩
    split at hj
    · exact lift M Or.inl (IH C M j hj)
    split at hj
    · exact lift M Or.inl (IH C M j hj)
    split at hj
    · exact Or.inl hj
    refine lift _ (fun a => ?_) (IH _ _ j hj)
    rw [ByteArray.get!_set!] at a
    split at a
    · rename_i e; exact Or.inr ⟨i, Nat.le_refl _, hi, e.1⟩
    · exact Or.inl a

/-- The result of `cfrLargeFirstLoop` from the result `r` of `dfrLargeFirstLoop`. -/
def lfRes (s : Solver) (r : Bool × U32Vec × ByteArray) (c : Ref) : Bool × Solver :=
  if r.1 then (true, { s with clause := r.2.1, marks := r.2.2 })
  else (false, ({ s with clause := r.2.1, marks := r.2.2 } : Solver).markClauseAsGarbage c)

/-- `cfrLargeFirstLoop` is `dfrLargeFirstLoop` on the clause and the marks of the solver, and marks
  `c` as garbage when it finds a true literal. -/
theorem cfrLF_eq (s0 : Solver) (pivot : UInt32) (c : Ref) (n : Nat) :
    ∀ k i (s : Solver), n - i = k → s.arena = s0.arena → s.asg = s0.asg →
      cfrLargeFirstLoop pivot c n i s = lfRes s (s0.dfrLargeFirstLoop pivot c n i s.clause s.marks) c := by
  intro k
  induction k with
  | zero =>
    intro i s hk _ _
    rw [cfrLargeFirstLoop, ite_eq_right (by omega), dfrLargeFirstLoop, ite_eq_right (by omega)]
    rfl
  | succ k ih =>
    intro i s hk ha hasg
    have hi : i < n := by omega
    have hl : s.arena.lit c i = s0.arena.lit c i := by rw [ha]
    have hv : ∀ l, s.value l = s0.value l := fun l => by unfold value; rw [hasg]
    rw [cfrLargeFirstLoop, ite_eq_left hi, dfrLargeFirstLoop, ite_eq_left hi]
    dsimp only
    rw [hl, hv]
    generalize s0.arena.lit c i = o
    by_cases e1 : (IDX o == pivot) = true
    · rw [ite_eq_left e1, ite_eq_left e1]; exact ih (i + 1) s (by omega) ha hasg
    rw [ite_eq_right e1, ite_eq_right e1]
    by_cases e2 : vNeg (s0.value o) = true
    · rw [ite_eq_left e2, ite_eq_left e2]; exact ih (i + 1) s (by omega) ha hasg
    rw [ite_eq_right e2, ite_eq_right e2]
    by_cases e3 : vPos (s0.value o) = true
    · rw [ite_eq_left e3, ite_eq_left e3]; rfl
    rw [ite_eq_right e3, ite_eq_right e3]
    exact ih (i + 1) _ (by omega) ha hasg

/-- The outcome of `cfrLargeSecondLoop` over the literals `Q` from the solver `s` (with the marks
  `m`): done with the literals pushed, satisfied (`d` garbage), or tautological. -/
def CLSO (s0 : Solver) (pivot : UInt32) (m : ByteArray) (d : Ref) (Q : List Lit) (s : Solver)
    (r : CfrScan × Solver) : Prop :=
  (r.1 = .done ∧ (∀ o ∈ Q, IDX o ≠ pivot → ¬ s0.IsTrue o ∧ (¬ s0.IsFalse o → m.get! (NOT o).toNat = 0)) ∧
    ∃ C' : U32Vec, C'.view = s.clause.view ++ Q.filter (dlsP s0 pivot m) ∧ r.2 = { s with clause := C' }) ∨
  (r.1 = .satisfied ∧ (∃ o ∈ Q, IDX o ≠ pivot ∧ s0.IsTrue o) ∧
    ∃ C' : U32Vec, r.2 = ({ s with clause := C' } : Solver).markClauseAsGarbage d) ∨
  (r.1 = .tautological ∧ (∃ o ∈ Q, IDX o ≠ pivot ∧ ¬ s0.IsFalse o ∧ m.get! (NOT o).toNat ≠ 0) ∧
    ∃ C' : U32Vec, r.2 = { s with clause := C' })

theorem cfrLS_loop (s0 : Solver) (hc : s0.Core) (pivot : UInt32) (d : Ref) (m : ByteArray) :
    ∀ k i (s : Solver), (s0.arena.size d).toNat - i = k → s.arena = s0.arena → s.asg = s0.asg → s.marks = m →
      CLSO s0 pivot m d ((s0.clauseL d).drop i) s (cfrLargeSecondLoop pivot d (s0.arena.size d).toNat i s) := by
  intro k
  induction k with
  | zero =>
    intro i s hk _ _ _
    rw [cfrLargeSecondLoop, ite_eq_right (by omega)]
    have hQ : (s0.clauseL d).drop i = [] := List.drop_eq_nil_of_le (by rw [clauseL_length]; omega)
    rw [hQ]
    exact Or.inl ⟨rfl, by simp, s.clause, by simp, rfl⟩
  | succ k ih =>
    intro i s hk ha hasg hm
    have hi : i < (s0.arena.size d).toNat := by omega
    have hQ : (s0.clauseL d).drop i = s0.arena.lit d i :: (s0.clauseL d).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [clauseL_length]; exact hi), clauseL_getElem]
    have hl : s.arena.lit d i = s0.arena.lit d i := by rw [ha]
    have hv : ∀ l, s.value l = s0.value l := fun l => by unfold value; rw [hasg]
    have IH := fun s' => ih (i + 1) s' (by omega)
    rw [hQ, cfrLargeSecondLoop, ite_eq_left hi]
    dsimp only
    rw [hl, hv]
    generalize s0.arena.lit d i = o
    generalize (s0.clauseL d).drop (i + 1) = Q at IH
    have skip : ∀ (hp : dlsP s0 pivot m o = false)
        (ho : IDX o ≠ pivot → ¬ s0.IsTrue o ∧ (¬ s0.IsFalse o → m.get! (NOT o).toNat = 0)),
        CLSO s0 pivot m d (o :: Q) s (cfrLargeSecondLoop pivot d (s0.arena.size d).toNat (i + 1) s) := by
      intro hp ho
      rcases IH s ha hasg hm with ⟨e1, hall, C', hv', e2⟩ | ⟨e1, ⟨o', ho', h1, h2⟩, C', e2⟩ |
          ⟨e1, ⟨o', ho', h1, h2⟩, C', e2⟩
      · refine Or.inl ⟨e1, fun o' ho' hx => ?_, C', by rw [hv', List.filter_cons_of_neg (by simp [hp])], e2⟩
        rcases List.mem_cons.mp ho' with rfl | ho'
        · exact ho hx
        · exact hall o' ho' hx
      · exact Or.inr (Or.inl ⟨e1, ⟨o', List.mem_cons_of_mem _ ho', h1, h2⟩, C', e2⟩)
      · exact Or.inr (Or.inr ⟨e1, ⟨o', List.mem_cons_of_mem _ ho', h1, h2⟩, C', e2⟩)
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
      exact Or.inr (Or.inl ⟨rfl, ⟨o, List.mem_cons_self .., e', (vPos_value hc o).mp e3⟩, s.clause, rfl⟩)
    rename_i e3
    have hnt : ¬ s0.IsTrue o := fun h' => e3 ((vPos_value hc o).mpr h')
    split
    · rename_i e5
      have e5' : m.get! (NOT o).toNat ≠ 0 := by rw [← hm]; simpa using e5
      exact Or.inr (Or.inr ⟨rfl, ⟨o, List.mem_cons_self .., e', hnf, e5'⟩, s.clause, rfl⟩)
    rename_i e5
    have e5' : m.get! (NOT o).toNat = 0 := by rw [← hm]; simpa using e5
    split
    · rename_i e4
      have e4' : m.get! o.toNat ≠ 0 := by rw [← hm]; simpa using e4
      exact skip (by unfold dlsP; simp [e4']) (fun _ => ⟨hnt, fun _ => e5'⟩)
    rename_i e4
    have e4' : m.get! o.toNat = 0 := by rw [← hm]; simpa using e4
    have hp : dlsP s0 pivot m o = true := by
      unfold dlsP; simp [e', e4']; simpa using e2
    rcases IH { s with clause := s.clause.push o } ha hasg hm with ⟨e1, hall, C', hv', e6⟩ |
        ⟨e1, ⟨o', ho', h1, h2⟩, C', e6⟩ | ⟨e1, ⟨o', ho', h1, h2⟩, C', e6⟩
    · refine Or.inl ⟨e1, fun o' ho' hx => ?_, C', ?_, e6⟩
      · rcases List.mem_cons.mp ho' with rfl | ho'
        · exact ⟨hnt, fun _ => e5'⟩
        · exact hall o' ho' hx
      · rw [hv', List.filter_cons_of_pos hp]
        show (s.clause.push o).view ++ _ = _
        rw [U32Vec.view_push]; simp
    · exact Or.inr (Or.inl ⟨e1, ⟨o', List.mem_cons_of_mem _ ho', h1, h2⟩, C', e6⟩)
    · exact Or.inr (Or.inr ⟨e1, ⟨o', List.mem_cons_of_mem _ ho', h1, h2⟩, C', e6⟩)

theorem mcg_clauseL_any {t : Solver} (hlay : t.arena.Layout) {r : Ref} (hr : r ∈ t.refsL) {x : Ref}
    (hx : x ∈ t.refsL) : (t.markClauseAsGarbage r).clauseL x = t.clauseL x := by
  obtain ⟨-, m2, -, -⟩ := markClauseAsGarbage_lf t r
  obtain ⟨G, -, -⟩ := setGarbage_gset hlay hr
  rw [clauseL_eq_litsL, clauseL_eq_litsL, m2, (G.size hlay hx).2.2]

/-- `unmarkLits` over the literals of `c` clears marks set only on literals of `c`. -/
theorem unmark_zero_of {s t : Solver} {c : Ref} (hcl : s.clauseL c = t.clauseL c) {m : ByteArray}
    (hm : ∀ j, m.get! j ≠ 0 → ∃ k, k < (t.arena.size c).toNat ∧ (t.arena.lit c k).toNat = j) :
    ∀ j, (s.unmarkLits c (s.arena.size c).toNat 0 m).get! j = 0 := by
  have hn : (s.arena.size c).toNat = (t.arena.size c).toNat := by
    rw [← clauseL_length, ← clauseL_length, hcl]
  apply unmarkLits_zero
  intro j hj
  obtain ⟨k, hk, e⟩ := hm j hj
  refine ⟨k, Nat.zero_le _, by rw [hn]; exact hk, ?_⟩
  have h1 : k < (s.clauseL c).length := by rw [clauseL_length, hn]; exact hk
  have h2 : k < (t.clauseL c).length := by rw [clauseL_length]; exact hk
  rw [← clauseL_getElem s c h1, ← e, ← clauseL_getElem t c h2]
  simp only [hcl]

theorem markStack_eq (C : U32Vec) : ∀ k i (m : ByteArray), C.size - i = k →
    markStack C i m = (C.view.drop i).foldl set1 m := by
  intro k
  induction k with
  | zero =>
    intro i m hk
    rw [markStack, ite_eq_right (by omega), List.drop_eq_nil_of_le (by rw [U32Vec.length_view]; omega)]
    rfl
  | succ k ih =>
    intro i m hk
    have hi : i < C.size := by omega
    rw [markStack, ite_eq_left hi, ih (i + 1) _ (by omega),
      List.drop_eq_getElem_cons (i := i) (by rw [U32Vec.length_view]; exact hi), List.foldl_cons]
    congr 2
    rw [U32Vec.get!_eq_view, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [U32Vec.length_view]; exact hi)]
    rfl

theorem countMarked_eq (s : Solver) (m : ByteArray) (c : Ref) : ∀ k i cnt, (s.arena.size c).toNat - i = k →
    s.countMarked m c (s.arena.size c).toNat i cnt =
      cnt + ((s.clauseL c).drop i).countP (fun y => m.get! y.toNat != 0) := by
  intro k
  induction k with
  | zero =>
    intro i cnt hk
    rw [countMarked, ite_eq_right (by omega), List.drop_eq_nil_of_le (by rw [clauseL_length]; omega)]
    simp
  | succ k ih =>
    intro i cnt hk
    have hi : i < (s.arena.size c).toNat := by omega
    rw [countMarked, ite_eq_left hi, ih (i + 1) _ (by omega),
      List.drop_eq_getElem_cons (i := i) (by rw [clauseL_length]; exact hi), clauseL_getElem, List.countP_cons]
    split <;> simp_all; omega

theorem nodup_len_le : ∀ {l m : List Lit}, l.Nodup → (∀ y ∈ l, y ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, hn, hs => by
    have ha : a ∈ m := hs a (List.mem_cons_self ..)
    rw [List.nodup_cons] at hn
    have h1 := nodup_len_le hn.2 (fun y hy =>
      (List.mem_erase_of_ne (fun e => hn.1 (by subst e; exact hy))).mpr (hs y (List.mem_cons_of_mem _ hy)))
    rw [List.length_erase_of_mem ha] at h1
    have : 0 < m.length := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

theorem sub_of_count {C D : List Lit} (_hC : C.Nodup) (hD : D.Nodup)
    (hcnt : C.length ≤ (D.filter (fun z => Decidable.decide (z ∈ C))).length) : ∀ y ∈ C, y ∈ D := by
  intro y hy
  apply Classical.byContradiction
  intro hyD
  have h1 := nodup_len_le (l := D.filter (fun z => Decidable.decide (z ∈ C))) (m := C.erase y) (hD.filter _)
    (fun z hz => by
      rw [List.mem_filter] at hz
      have hzC : z ∈ C := by simpa using hz.2
      exact (List.mem_erase_of_ne (fun e => hyD (by subst e; exact hz.1))).mpr hzC)
  rw [List.length_erase_of_mem hy] at h1
  have : 0 < C.length := List.length_pos_of_mem hy
  omega

theorem count_marked_eq {C : List Lit} {m0 : ByteArray} (hm0 : ∀ j, m0.get! j = 0) {D : List Lit}
    (hDv : ∀ y ∈ D, y.toNat < m0.size) :
    D.countP (fun y => (C.foldl set1 m0).get! y.toNat != 0) =
      (D.filter (fun z => Decidable.decide (z ∈ C))).length := by
  rw [List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro y hy
  have hk := (foldl_set1 C m0).2 y.toNat
  by_cases hyC : y ∈ C
  · have : (C.foldl set1 m0).get! y.toNat ≠ 0 := hk.mpr (Or.inr ⟨y, hyC, rfl, hDv y hy⟩)
    simp [this, hyC]
  · have : (C.foldl set1 m0).get! y.toNat = 0 := Classical.byContradiction fun h' => by
      rcases hk.mp h' with a | ⟨z, hz, e, -⟩
      · exact a (hm0 _)
      · exact hyC (by rw [← UInt32.toNat_inj.mp e]; exact hz)
    simp [this, hyC]

/-- The self-subsumption test `cfrSubsumed`: the marks are cleared again, and a subsumed
  antecedent contains all the literals of the resolvent. -/
theorem cfrSub_spec (s : Solver) (c d : Ref) (m0 : ByteArray) (hm0 : ∀ j, m0.get! j = 0)
    (_hCv : ∀ y ∈ s.clause.view, y.toNat < m0.size) (hcv : ∀ y ∈ s.clauseL c, y.toNat < m0.size)
    (hdv : ∀ y ∈ s.clauseL d, y.toNat < m0.size)
    (hnd : s.clause.view.Nodup) (hcnd : (s.clauseL c).Nodup) (hdnd : (s.clauseL d).Nodup) :
    (s.cfrSubsumed c d m0).2.2.size = m0.size ∧ (∀ j, (s.cfrSubsumed c d m0).2.2.get! j = 0) ∧
    ((s.cfrSubsumed c d m0).1 = true → ∀ y ∈ s.clause.view, y ∈ s.clauseL c) ∧
    ((s.cfrSubsumed c d m0).2.1 = true → ∀ y ∈ s.clause.view, y ∈ s.clauseL d) := by
  unfold cfrSubsumed
  dsimp only
  by_cases hmk : (Decidable.decide (s.clause.size < (s.arena.size c).toNat) ||
      Decidable.decide (s.clause.size < (s.arena.size d).toNat)) = true
  · rw [ite_eq_left hmk, ite_eq_left hmk, markStack_eq s.clause _ 0 m0 rfl, List.drop_zero,
      countMarked_eq s _ c _ 0 0 rfl, countMarked_eq s _ d _ 0 0 rfl, List.drop_zero, List.drop_zero,
      count_marked_eq hm0 hcv, count_marked_eq hm0 hdv]
    refine ⟨um_size _ _ _ _, um_zero (fun y hy => ?_) _ hm0, fun e => ?_, fun e => ?_⟩
    · obtain ⟨k, hk, e⟩ := prefix_get (Q := []) (by rw [List.append_nil]) hy
      exact ⟨k, by rw [← U32Vec.length_view]; exact hk, e⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.zero_add] at e
      exact sub_of_count hnd hcnd (by rw [U32Vec.length_view]; exact e.2)
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.zero_add] at e
      exact sub_of_count hnd hdnd (by rw [U32Vec.length_view]; exact e.2)
  · rw [ite_eq_right hmk, ite_eq_right hmk]
    refine ⟨rfl, hm0, fun e => ?_, fun e => ?_⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at e
      exact absurd (by simp [e.1]) hmk
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at e
      exact absurd (by simp [e.1]) hmk

/-! ### The tail of `canFastResolveLargeLarge` -/

/-- The end of `canFastResolveLargeLarge` for a resolvent `s.clause` of at least two literals and the
  results of the subsumption test. -/
def llSub (s : Solver) (cS dS : Bool) (c d : Ref) : Bool × Solver :=
  if cS || dS then
    let s := INC! s strengthened
    let s := INC! s fast_strengthened
    let (_, s) := s.newIrredundantClause
    let s := if cS then s.markClauseAsGarbage c else s
    let s := if dS then s.markClauseAsGarbage d else s
    let s := if cS && dS then INC! s fast_subsumed else s
    (false, { s with clause := s.clause.clear })
  else (true, { s with clause := s.clause.clear })

/-- The end of `canFastResolveLargeLarge` when the resolvent `s.clause` is done (marks cleared). -/
def llDone (s : Solver) (c d : Ref) : Bool × Solver :=
  let size := s.clause.size
  if size == 0 then (false, { s with clause := s.clause.clear, inconsistent := true })
  else if size == 1 then
    let s := s.learnedUnit (s.clause.get! 0)
    (false, { s with clause := s.clause.clear })
  else
    let marks := s.marks
    let s := { s with marks := .empty }
    let (cSubsumed, dSubsumed, marks) := s.cfrSubsumed c d marks
    let s := { s with marks := marks }
    llSub s cSubsumed dSubsumed c d

/-- The end of `canFastResolveLargeLarge` after the two literal loops. -/
def llAfter (r : CfrScan) (s : Solver) (c d : Ref) : Bool × Solver :=
  let s := { s with marks := s.unmarkLits c (s.arena.size c).toNat 0 s.marks }
  match r with
  | .satisfied => (false, { s with clause := s.clause.clear })
  | .tautological => (false, { s with clause := s.clause.clear })
  | .done => llDone s c d

theorem cfrLL_eq (t : Solver) (pivot : UInt32) (c d : Ref) (hg : t.arena.garbage c = false)
    (hg2 : t.arena.garbage d = false) :
    t.canFastResolveLargeLarge pivot c d =
      llAfter (if (cfrLargeFirstLoop pivot c (t.arena.size c).toNat 0 t).1 then
          cfrLargeSecondLoop pivot d ((cfrLargeFirstLoop pivot c (t.arena.size c).toNat 0 t).2.arena.size d).toNat 0
            (cfrLargeFirstLoop pivot c (t.arena.size c).toNat 0 t).2
        else (.satisfied, (cfrLargeFirstLoop pivot c (t.arena.size c).toNat 0 t).2)).1
        (if (cfrLargeFirstLoop pivot c (t.arena.size c).toNat 0 t).1 then
          cfrLargeSecondLoop pivot d ((cfrLargeFirstLoop pivot c (t.arena.size c).toNat 0 t).2.arena.size d).toNat 0
            (cfrLargeFirstLoop pivot c (t.arena.size c).toNat 0 t).2
        else (.satisfied, (cfrLargeFirstLoop pivot c (t.arena.size c).toNat 0 t).2)).2 c d := by
  unfold canFastResolveLargeLarge
  rw [ite_eq_right (by simp [hg]), ite_eq_right (by simp [hg2])]
  generalize cfrLargeFirstLoop pivot c (t.arena.size c).toNat 0 t = p
  obtain ⟨ok, s⟩ := p
  have key : ∀ q : CfrScan × Solver, (match q with
      | (r, s) =>
        let s := { s with marks := s.unmarkLits c (s.arena.size c).toNat 0 s.marks }
        match r with
        | .satisfied => (false, { s with clause := s.clause.clear })
        | .tautological => (false, { s with clause := s.clause.clear })
        | .done =>
          let size := s.clause.size
          if size == 0 then (false, { s with clause := s.clause.clear, inconsistent := true })
          else if size == 1 then
            let s := s.learnedUnit (s.clause.get! 0)
            (false, { s with clause := s.clause.clear })
          else
            let marks := s.marks
            let s := { s with marks := .empty }
            let (cSubsumed, dSubsumed, marks) := s.cfrSubsumed c d marks
            let s := { s with marks := marks }
            if cSubsumed || dSubsumed then
              let s := INC! s strengthened
              let s := INC! s fast_strengthened
              let (_, s) := s.newIrredundantClause
              let s := if cSubsumed then s.markClauseAsGarbage c else s
              let s := if dSubsumed then s.markClauseAsGarbage d else s
              let s := if cSubsumed && dSubsumed then INC! s fast_subsumed else s
              (false, { s with clause := s.clause.clear })
            else (true, { s with clause := s.clause.clear }) : Bool × Solver) = llAfter q.1 q.2 c d := by
    intro q
    obtain ⟨r, s'⟩ := q
    unfold llAfter llDone
    cases r
    · rfl
    · rfl
    · unfold llSub
      rfl
  exact key _

theorem cfrLL_gc {t : Solver} {pivot : UInt32} {c d : Ref} (hg : t.arena.garbage c = true) :
    (t.canFastResolveLargeLarge pivot c d).2 = t := by
  unfold canFastResolveLargeLarge; rw [ite_eq_left hg]

theorem cfrLL_gd {t : Solver} {pivot : UInt32} {c d : Ref} (hg : t.arena.garbage c = false)
    (hg2 : t.arena.garbage d = true) : (t.canFastResolveLargeLarge pivot c d).2 = t := by
  unfold canFastResolveLargeLarge; rw [ite_eq_right (by simp [hg]), ite_eq_left hg2]

theorem lfRes_false (s : Solver) (C : U32Vec) (m : ByteArray) (c : Ref) :
    lfRes s (false, C, m) c = (false, ({ s with clause := C, marks := m } : Solver).markClauseAsGarbage c) := rfl

theorem lfRes_true (s : Solver) (C : U32Vec) (m : ByteArray) (c : Ref) :
    lfRes s (true, C, m) c = (true, { s with clause := C, marks := m }) := rfl

theorem llq_false (pivot : UInt32) (d : Ref) (X : Solver) :
    (if (false, X).1 = true then cfrLargeSecondLoop pivot d ((false, X).2.arena.size d).toNat 0 (false, X).2
      else (CfrScan.satisfied, (false, X).2)) = (CfrScan.satisfied, X) := rfl

theorem llq_true (pivot : UInt32) (d : Ref) (X : Solver) :
    (if (true, X).1 = true then cfrLargeSecondLoop pivot d ((true, X).2.arena.size d).toNat 0 (true, X).2
      else (CfrScan.satisfied, (true, X).2)) = cfrLargeSecondLoop pivot d (X.arena.size d).toNat 0 X := rfl

theorem llAfter_sat (s : Solver) (c d : Ref) :
    (llAfter .satisfied s c d).2 = { s with marks := s.unmarkLits c (s.arena.size c).toNat 0 s.marks, clause := s.clause.clear } :=
  rfl

theorem llAfter_taut (s : Solver) (c d : Ref) :
    (llAfter .tautological s c d).2 = { s with marks := s.unmarkLits c (s.arena.size c).toNat 0 s.marks, clause := s.clause.clear } :=
  rfl

theorem llAfter_done (s : Solver) (c d : Ref) :
    llAfter .done s c d = llDone { s with marks := s.unmarkLits c (s.arena.size c).toNat 0 s.marks } c d := rfl

theorem mcg_cm (s : Solver) (r : Ref) (C : U32Vec) (m : ByteArray) :
    ({ s with clause := C, marks := m } : Solver).markClauseAsGarbage r =
      { s.markClauseAsGarbage r with clause := C, marks := m } := by
  have := mcg_mk ({ s with clause := C } : Solver) r m
  rw [mcg_cl] at this
  exact this

theorem unmarkLits_congr {s s' : Solver} (h : s.arena = s'.arena) (c : Ref) (n : Nat) :
    ∀ k i (m : ByteArray), n - i = k → s.unmarkLits c n i m = s'.unmarkLits c n i m := by
  intro k
  induction k with
  | zero =>
    intro i m hk
    rw [unmarkLits, ite_eq_right (by omega), unmarkLits, ite_eq_right (by omega)]
  | succ k ih =>
    intro i m hk
    have hi : i < n := by omega
    have e1 : s.unmarkLits c n i m = s.unmarkLits c n (i + 1) (m.set! (s.arena.lit c i).toNat 0) := by
      rw [unmarkLits, ite_eq_left hi]
    have e2 : s'.unmarkLits c n i m = s'.unmarkLits c n (i + 1) (m.set! (s'.arena.lit c i).toNat 0) := by
      rw [unmarkLits, ite_eq_left hi]
    rw [e1, e2, h]
    exact ih (i + 1) _ (by omega)

theorem llAfter_sat' (t : Solver) (C : U32Vec) (m : ByteArray) (c d : Ref) :
    (llAfter .satisfied ({ t with clause := C, marks := m } : Solver) c d).2 =
      { t with clause := C.clear, marks := t.unmarkLits c (t.arena.size c).toNat 0 m } := by
  rw [llAfter_sat, unmarkLits_congr (s := ({ t with clause := C, marks := m } : Solver)) (s' := t) rfl c _ _ 0 _ rfl]

theorem llAfter_taut' (t : Solver) (C : U32Vec) (m : ByteArray) (c d : Ref) :
    (llAfter .tautological ({ t with clause := C, marks := m } : Solver) c d).2 =
      { t with clause := C.clear, marks := t.unmarkLits c (t.arena.size c).toNat 0 m } := by
  rw [llAfter_taut, unmarkLits_congr (s := ({ t with clause := C, marks := m } : Solver)) (s' := t) rfl c _ _ 0 _ rfl]

theorem llAfter_done' (t : Solver) (C : U32Vec) (m : ByteArray) (c d : Ref) :
    llAfter .done ({ t with clause := C, marks := m } : Solver) c d =
      llDone { t with clause := C, marks := t.unmarkLits c (t.arena.size c).toNat 0 m } c d := by
  rw [llAfter_done, unmarkLits_congr (s := ({ t with clause := C, marks := m } : Solver)) (s' := t) rfl c _ _ 0 _ rfl]

theorem llDone_0' (t : Solver) (C : U32Vec) (M : ByteArray) (c d : Ref) (h : C.size = 0) :
    (llDone ({ t with clause := C, marks := M } : Solver) c d).2 =
      { t with clause := C.clear, marks := M, inconsistent := true } := by
  unfold llDone; rw [ite_eq_left (by simp [h])]

theorem lu_cm (t : Solver) (C : U32Vec) (M : ByteArray) (u : Lit) :
    ({ t with clause := C, marks := M } : Solver).learnedUnit u =
      { ({ t with marks := M } : Solver).learnedUnit u with clause := C } :=
  learnedUnit_cl ({ t with marks := M } : Solver) u C

theorem llDone_1' (t : Solver) (C : U32Vec) (M : ByteArray) (c d : Ref) (h : C.size = 1) :
    (llDone ({ t with clause := C, marks := M } : Solver) c d).2 =
      { ({ t with marks := M } : Solver).learnedUnit (C.get! 0) with clause := C.clear } := by
  unfold llDone; rw [ite_eq_right (by simp [h]), ite_eq_left (by simp [h])]
  dsimp only
  rw [lu_cm]

theorem llDone_2' (t : Solver) (C : U32Vec) (M : ByteArray) (c d : Ref) (h0 : C.size ≠ 0) (h1 : C.size ≠ 1) :
    llDone ({ t with clause := C, marks := M } : Solver) c d =
      llSub { t with clause := C, marks := (({ t with clause := C, marks := ByteArray.empty } : Solver).cfrSubsumed c d M).2.2 }
        (({ t with clause := C, marks := ByteArray.empty } : Solver).cfrSubsumed c d M).1
        (({ t with clause := C, marks := ByteArray.empty } : Solver).cfrSubsumed c d M).2.1 c d := by
  unfold llDone; rw [ite_eq_right (by simp [h0]), ite_eq_right (by simp [h1])]

theorem llSub_ff (t : Solver) (C : U32Vec) (M : ByteArray) (cS dS : Bool) (c d : Ref) (h : (cS || dS) = false) :
    (llSub ({ t with clause := C, marks := M } : Solver) cS dS c d).2 = { t with clause := C.clear, marks := M } := by
  unfold llSub; rw [ite_eq_right (by simp [h])]

theorem llSub_tt (t : Solver) (C : U32Vec) (M : ByteArray) (cS dS : Bool) (c d : Ref) (h : (cS || dS) = true) :
    ∃ st, (llSub ({ t with clause := C, marks := M } : Solver) cS dS c d).2 =
      (let s := (({ t with clause := C, marks := M, stats := st } : Solver).newIrredundantClause).2
       let s := if cS then s.markClauseAsGarbage c else s
       let s := if dS then s.markClauseAsGarbage d else s
       let s := if cS && dS then INC! s fast_subsumed else s
       ({ s with clause := s.clause.clear } : Solver)) := by
  unfold llSub; rw [ite_eq_left h]
  exact ⟨_, rfl⟩

theorem llSub_tf (t : Solver) (C : U32Vec) (M : ByteArray) (c d : Ref) :
    ∃ st, (llSub ({ t with clause := C, marks := M } : Solver) true false c d).2 =
      (let s := (({ t with clause := C, marks := M, stats := st } : Solver).newIrredundantClause).2
       let s := s.markClauseAsGarbage c
       ({ s with clause := s.clause.clear } : Solver)) := by
  unfold llSub; exact ⟨_, rfl⟩

theorem llSub_ft (t : Solver) (C : U32Vec) (M : ByteArray) (c d : Ref) :
    ∃ st, (llSub ({ t with clause := C, marks := M } : Solver) false true c d).2 =
      (let s := (({ t with clause := C, marks := M, stats := st } : Solver).newIrredundantClause).2
       let s := s.markClauseAsGarbage d
       ({ s with clause := s.clause.clear } : Solver)) := by
  unfold llSub; exact ⟨_, rfl⟩

theorem llSub_tt' (t : Solver) (C : U32Vec) (M : ByteArray) (c d : Ref) :
    ∃ st, (llSub ({ t with clause := C, marks := M } : Solver) true true c d).2 =
      (let s := (({ t with clause := C, marks := M, stats := st } : Solver).newIrredundantClause).2
       let s := (s.markClauseAsGarbage c).markClauseAsGarbage d
       let s := INC! s fast_subsumed
       ({ s with clause := s.clause.clear } : Solver)) := by
  unfold llSub; exact ⟨_, rfl⟩

theorem CRF.setCM {x : UInt32} {t t' : Solver} (h : CRF x t t') (C : U32Vec) (m : ByteArray) :
    CRF x t { t' with clause := C, marks := m } :=
  ⟨h.wx, h.elim, h.act, h.vars, h.refs⟩

theorem FA.setCM {E t : Solver} {T0 : List Lit} (h : FA Φ E T0 t) (C : U32Vec) (hC : C.size = 0) (m : ByteArray)
    (hm : m.size = t.marks.size) (hm0 : ∀ j, m.get! j = 0) : FA Φ E T0 { t with clause := C, marks := m } :=
  (h.setClause C hC).setMarks m hm hm0

theorem isFalse_mcg (s : Solver) (r : Ref) (y : Lit) : (s.markClauseAsGarbage r).IsFalse y ↔ s.IsFalse y := by
  unfold IsFalse; rw [mcg_asg]

/-- Adding the resolvent `C` (of at least two literals) with the marks `mo` and the statistics `st`. -/
theorem llNew {E t : Solver} {T0 : List Lit} (h : FA Φ E T0 t) {x : UInt32} {L : Lit} (hL : IDX L = x)
    {R : List Lit} (hRV : ResV Φ (fv t) L R) (hnt : ∀ y ∈ R, ¬ t.IsTrue y) {C : U32Vec}
    (hCR : C.view = rfilt (fv t) R) (h2 : 2 ≤ C.size) (mo : ByteArray) (hmos : mo.size = t.marks.size)
    (hmo0 : ∀ j, mo.get! j = 0) (st : Counters) (Z : Solver)
    (hZ : Z = (({ t with clause := C, marks := mo, stats := st } : Solver).newIrredundantClause).2) :
    FA Φ E T0 { Z with clause := Z.clause.clear } ∧
    CRF x t { Z with clause := Z.clause.clear } ∧
    (({ Z with clause := Z.clause.clear } :
        Solver).outOfResources = false →
      Sub (fv { Z with clause := Z.clause.clear }) R) ∧
    (∀ r, t.LiveRef r →
      ({ Z with clause := Z.clause.clear } :
          Solver).clauseL r = t.clauseL r) ∧
    (∀ y, t.IsFalse y →
      ({ Z with clause := Z.clause.clear } :
          Solver).IsFalse y) := by
  subst hZ
  have F1 := (h.setMarks mo hmos hmo0).setStats st
  have NC := FA.newClause F1 hL (hRV.congr rfl (fun _ _ => rfl)) hnt hCR h2
    ((({ t with clause := C, marks := mo, stats := st } : Solver).newIrredundantClause).2.clause.clear) (clear_size' _)
  have eq : ({ ({ ({ t with marks := mo } : Solver) with stats := st } : Solver) with clause := C } : Solver) =
      { t with clause := C, marks := mo, stats := st } := rfl
  rw [eq] at NC
  obtain ⟨F2, X2, S2, L2⟩ := NC
  have hc2 := F2.core
  refine ⟨F2, (((CRF.refl x t).setMarks mo).setStats st).trans X2.crf, S2, fun r hr => (L2 r hr).2, fun y hy => ?_⟩
  have a := (hc2.valCons (NOT y)).1.mp (X2.tru (NOT y) ((h.core.valCons (NOT y)).1.mpr (by rw [NOT_NOT]; exact hy)))
  rw [NOT_NOT] at a; exact a

/-- `can_fast_resolve_large_large` on the large clause `c` of `L` and the large clause `d` of
  `NOT L`. -/
theorem cfrLL_spec {E t : Solver} {T0 : List Lit} (h : FA Φ E T0 t) {x : UInt32} {L : Lit} (hL : IDX L = x)
    {c d : Ref} (hcr : c ∈ t.refsL) (hdr : d ∈ t.refsL) (hredc : t.arena.redundant c = false)
    (hredd : t.arena.redundant d = false) (hcL : t.arena.garbage c = false → L ∈ t.clauseL c)
    (hdL : t.arena.garbage d = false → NOT L ∈ t.clauseL d) :
    CntOut Φ E T0 x t (t.canFastResolveLargeLarge x c d).2 := by
  have hc := h.core
  by_cases hg : t.arena.garbage c = true
  · rw [cfrLL_gc hg]; exact CntOut.keep h
  have hgc : t.arena.garbage c = false := by simpa using hg
  by_cases hg2 : t.arena.garbage d = true
  · rw [cfrLL_gd hgc hg2]; exact CntOut.keep h
  have hgd : t.arena.garbage d = false := by simpa using hg2
  have hlay : t.arena.Layout := h.di.lay
  have hlc : t.LiveRef c := ⟨hcr, hgc⟩
  have hld : t.LiveRef d := ⟨hdr, hgd⟩
  have hLc := hcL hgc
  have hNd := hdL hgd
  obtain ⟨-, hcnd, hcv⟩ := h.di.live c hlc
  obtain ⟨-, hdnd, hdv⟩ := h.di.live d hld
  have hcI : Implied Φ (t.clauseL c) := h.di.db c hlc
  have hdI : Implied Φ (t.clauseL d) := h.di.db d hld
  have hcA := h.di.act c hlc hredc
  have hdA := h.di.act d hld hredd
  have hcT : NoTaut (t.clauseL c) := h.di.taut c hlc
  have hdT : NoTaut (t.clauseL d) := h.di.taut d hld
  have hNc : NOT L ∉ t.clauseL c := hcT L hLc
  have hLd : L ∉ t.clauseL d := fun e => hdT L e hNd
  have hpiv : ∀ o, IDX o = x → o = L ∨ o = NOT L := fun o e => (IDX_eq_iff o L).mp (by rw [e, hL])
  have hneL : ∀ o, IDX o ≠ x → o ≠ L := fun o hx e => hx (by rw [e, hL])
  have hneN : ∀ o, IDX o ≠ x → o ≠ NOT L := fun o hx e => hx (by rw [e, IDX_NOT, hL])
  have hms : 2 * t.vars.toNat ≤ t.marks.size := by
    have := h.di.shd.marks.2; rw [show (dsh (fv t)).marks = zm (fv t).marks from rfl, zm_size] at this; exact this
  have hm0 : ∀ j, t.marks.get! j = 0 := h.marks
  have hv0 := view_nil h.clause0
  rw [cfrLL_eq t x c d hgc hgd, cfrLF_eq t x c _ _ 0 t rfl rfl rfl]
  have hLF := dfrLF_loop t hc x c _ 0 t.clause t.marks rfl
  have hMK := dfrLF_mk t x c (t.arena.size c).toNat _ 0 t.clause t.marks rfl
  generalize t.dfrLargeFirstLoop x c (t.arena.size c).toNat 0 t.clause t.marks = q at hLF hMK ⊢
  obtain ⟨ok1, C1, m1⟩ := q
  rw [List.drop_zero] at hLF
  have hMK' : ∀ j, m1.get! j ≠ 0 → ∃ k, k < (t.arena.size c).toNat ∧ (t.arena.lit c k).toNat = j := by
    intro j hj
    rcases hMK j hj with a | ⟨k, -, a2, a3⟩
    · exact absurd (hm0 j) a
    · exact ⟨k, a2, a3⟩
  rcases hLF with ⟨e1, hall1, hv1, hm1⟩ | ⟨e1, ⟨o, ho, hox, hot⟩, Pu, hv1, hm1⟩
  rotate_left
  · -- a true literal in `c`
    dsimp only at e1 hv1 hm1
    subst e1
    rw [lfRes_false, llq_false, llAfter_sat, mcg_cm]
    obtain ⟨F, X⟩ := FA.garbageSat h x hcr ⟨o, ho, hot⟩
    have hGc : (t.markClauseAsGarbage c).clauseL c = t.clauseL c := mcg_clauseL_any hlay hcr hcr
    have hGm : (t.markClauseAsGarbage c).marks = t.marks := mcg_marks t c
    generalize t.markClauseAsGarbage c = G at F X hGc hGm ⊢
    dsimp only
    refine CntOut.of (FA.setCM F C1.clear (clear_size' _) _ ?_ ?_) (X.crf.setCM _ _)
    · rw [unmarkLits_size, hGm, hm1]; exact (foldl_set1 _ _).1
    · refine unmark_zero_of ?_ hMK'
      exact hGc
  dsimp only at e1 hv1 hm1
  subst e1
  rw [hv0, List.nil_append] at hv1
  generalize hP1 : (t.clauseL c).filter (dlfP t x) = P1 at hv1 hm1
  have hP1m : ∀ y, y ∈ P1 ↔ y ∈ t.clauseL c ∧ IDX y ≠ x ∧ ¬ t.IsFalse y := fun y => by
    rw [← hP1, List.mem_filter, dlfP_iff _ hc]
  have hmk1 : ∀ y, m1.get! y.toNat ≠ 0 → y ∈ P1 := fun y hy => by
    rw [hm1] at hy
    rcases ((foldl_set1 P1 t.marks).2 _).mp hy with h' | ⟨z, hz, e, -⟩
    · exact absurd (hm0 _) h'
    · rwa [UInt32.toNat_inj.mp e] at hz
  have hmk2 : ∀ y, t.ValidLit y → y ∈ P1 → m1.get! y.toNat ≠ 0 := fun y hv hy => by
    rw [hm1]
    exact ((foldl_set1 P1 t.marks).2 _).mpr (Or.inr ⟨y, hy, rfl, by have := validLit_lt hv; omega⟩)
  have hm1s : m1.size = t.marks.size := by rw [hm1]; exact (foldl_set1 P1 t.marks).1
  rw [lfRes_true, llq_true]
  have hLS : CLSO t x m1 d (t.clauseL d) ({ t with clause := C1, marks := m1 } : Solver)
      (cfrLargeSecondLoop x d (({ t with clause := C1, marks := m1 } : Solver).arena.size d).toNat 0
        ({ t with clause := C1, marks := m1 } : Solver)) := by
    have := cfrLS_loop t hc x d m1 _ 0 ({ t with clause := C1, marks := m1 } : Solver) rfl rfl rfl rfl
    rw [List.drop_zero] at this; exact this
  generalize cfrLargeSecondLoop x d (({ t with clause := C1, marks := m1 } : Solver).arena.size d).toNat 0
    ({ t with clause := C1, marks := m1 } : Solver) = r2 at hLS ⊢
  obtain ⟨sc, s2⟩ := r2
  rcases hLS with ⟨e2, hall2, C, hv2, e3⟩ | ⟨e2, ⟨o, ho, hox, hot⟩, C, e3⟩ | ⟨e2, ⟨o, ho, hox, hnf, hm⟩, C, e3⟩
  rotate_left
  · -- a true literal in `d`
    dsimp only at e2
    subst e2
    have e3' : s2 = ({ t with clause := C, marks := m1 } : Solver).markClauseAsGarbage d := e3
    subst e3'
    rw [llAfter_sat, mcg_cm]
    obtain ⟨F, X⟩ := FA.garbageSat h x hdr ⟨o, ho, hot⟩
    have hGc : (t.markClauseAsGarbage d).clauseL c = t.clauseL c := mcg_clauseL_any hlay hdr hcr
    have hGm : (t.markClauseAsGarbage d).marks = t.marks := mcg_marks t d
    generalize t.markClauseAsGarbage d = G at F X hGc hGm ⊢
    dsimp only
    refine CntOut.of (FA.setCM F C.clear (clear_size' _) _ ?_ ?_) (X.crf.setCM _ _)
    · rw [unmarkLits_size, hGm, hm1s]
    · refine unmark_zero_of ?_ hMK'
      exact hGc
  · -- tautological
    dsimp only at e2
    subst e2
    have e3' : s2 = ({ t with clause := C, marks := m1 } : Solver) := e3
    subst e3'
    rw [llAfter_taut']
    refine CntOut.of (FA.setCM h C.clear (clear_size' _) _ ?_ ?_) ((CRF.refl x t).setCM _ _)
    · rw [unmarkLits_size, hm1s]
    · exact unmark_zero_of rfl hMK'
  dsimp only at e2
  subst e2
  have e3' : s2 = ({ t with clause := C, marks := m1 } : Solver) := e3
  subst e3'
  rw [llAfter_done']
  have hv2' : C.view = P1 ++ (t.clauseL d).filter (dlsP t x m1) := by rw [hv2, ← hv1]
  have hM0 : ∀ j, (t.unmarkLits c (t.arena.size c).toNat 0 m1).get! j = 0 := unmark_zero_of rfl hMK'
  have hMs : (t.unmarkLits c (t.arena.size c).toNat 0 m1).size = t.marks.size := by rw [unmarkLits_size, hm1s]
  generalize t.unmarkLits c (t.arena.size c).toNat 0 m1 = M at hM0 hMs ⊢
  -- the resolvent
  obtain ⟨R, hRdef⟩ : ∃ R, R = (t.clauseL c).filter (fun o => !(IDX o == x)) ++
      (t.clauseL d).filter (fun o => !(IDX o == x) && !Decidable.decide (o ∈ t.clauseL c)) := ⟨_, rfl⟩
  have hmemR : ∀ y, y ∈ R ↔ (y ∈ t.clauseL c ∧ IDX y ≠ x) ∨ (y ∈ t.clauseL d ∧ IDX y ≠ x ∧ y ∉ t.clauseL c) := by
    intro y; rw [hRdef]; simp [List.mem_filter]
  have hRx : ∀ y ∈ R, IDX y ≠ x := fun y hy => by
    rcases (hmemR y).mp hy with ⟨-, a⟩ | ⟨-, a, -⟩ <;> exact a
  have hnt : ∀ y ∈ R, ¬ t.IsTrue y := fun y hy => by
    rcases (hmemR y).mp hy with ⟨a, b⟩ | ⟨a, b, -⟩
    · exact hall1 y a b
    · exact (hall2 y a b).1
  have hx12 : ∀ y, y ∈ t.clauseL c → IDX y ≠ x → NOT y ∈ t.clauseL d → NOT y ∉ t.clauseL c → False := by
    intro y hyc hyx hNyd hNyc
    have hNyx : IDX (NOT y) ≠ x := by rw [IDX_NOT]; exact hyx
    obtain ⟨hnt2, hm2⟩ := hall2 (NOT y) hNyd hNyx
    have hnty : ¬ t.IsTrue y := hall1 y hyc hyx
    have hnfN : ¬ t.IsFalse (NOT y) := fun e => hnty ((hc.valCons y).1.mpr e)
    have e := hm2 hnfN
    rw [NOT_NOT] at e
    have hyP : y ∉ P1 := fun hy => hmk2 y (hcv y hyc) hy e
    have hfy : t.IsFalse y := Classical.byContradiction fun hf => hyP ((hP1m y).mpr ⟨hyc, hyx, hf⟩)
    exact hnt2 ((hc.valCons (NOT y)).1.mpr (by rw [NOT_NOT]; exact hfy))
  have hRV : ResV Φ (fv t) L R := by
    refine ⟨Implied.perm (implied_resolve (lit := L) hcI hdI) (fun y hy => ?_), ?_, fun y hy hn => ?_,
      fun y hy => ?_, fun y hy => ?_, fun y hy => by rw [hL]; exact hRx y hy⟩
    · rw [hmemR]
      rcases List.mem_append.mp hy with hy | hy
      · rw [List.mem_filter] at hy
        have hne : y ≠ L := by simpa using hy.2
        refine Or.inl ⟨hy.1, fun e => ?_⟩
        rcases hpiv y e with e' | e'
        · exact hne e'
        · exact hNc (e' ▸ hy.1)
      · rw [List.mem_filter] at hy
        have hne : y ≠ NOT L := by simpa using hy.2
        have hyx : IDX y ≠ x := fun e => by
          rcases hpiv y e with e' | e'
          · exact hLd (e' ▸ hy.1)
          · exact hne e'
        by_cases hyc : y ∈ t.clauseL c
        · exact Or.inl ⟨hyc, hyx⟩
        · exact Or.inr ⟨hy.1, hyx, hyc⟩
    · rw [hRdef, List.nodup_append]
      refine ⟨hcnd.filter _, hdnd.filter _, fun a ha b hb e => ?_⟩
      rw [List.mem_filter] at ha hb
      subst e
      have : ¬ IDX a = x ∧ a ∉ t.clauseL c := by simpa using hb.2
      exact this.2 ha.1
    · rcases (hmemR y).mp hy with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;>
        rcases (hmemR _).mp hn with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩
      · exact hcT y a1 b1
      · exact hx12 y a1 a2 b1 b3
      · exact hx12 (NOT y) b1 b2 (by rw [NOT_NOT]; exact a1) (by rw [NOT_NOT]; exact a3)
      · exact hdT y a1 b1
    · rcases (hmemR y).mp hy with ⟨a, -⟩ | ⟨a, -, -⟩
      · exact hcv y a
      · exact hdv y a
    · rcases (hmemR y).mp hy with ⟨a, -⟩ | ⟨a, -, -⟩
      · exact hcA y a
      · exact hdA y a
  have hCR : C.view = rfilt (fv t) R := by
    rw [hv2', hRdef, ← hP1]
    unfold rfilt
    rw [List.filter_append, List.filter_filter, List.filter_filter]
    congr 1
    · exact List.filter_congr (fun a _ => by
        unfold dlfP
        show (!(IDX a == x) && !vNeg (t.value a)) = (!vNeg (t.value a) && !(IDX a == x))
        cases (IDX a == x) <;> cases vNeg (t.value a) <;> rfl)
    · refine List.filter_congr (fun a ha => ?_)
      unfold dlsP
      show (!(IDX a == x) && !vNeg (t.value a) && (m1.get! a.toNat == 0)) =
        (!vNeg (t.value a) && (!(IDX a == x) && !Decidable.decide (a ∈ t.clauseL c)))
      by_cases hx : IDX a = x
      · have : (IDX a == x) = true := by simp [hx]
        rw [this]; cases vNeg (t.value a) <;> rfl
      by_cases hf : t.IsFalse a
      · rw [(vNeg_value hc a).mpr hf]; cases (IDX a == x) <;> rfl
      have e1 : (IDX a == x) = false := by simp [hx]
      have e2 : vNeg (t.value a) = false := by
        cases e : vNeg (t.value a)
        · rfl
        · exact absurd ((vNeg_value hc a).mp e) hf
      have hP1a : a ∈ P1 ↔ a ∈ t.clauseL c := ⟨fun h' => ((hP1m a).mp h').1, fun h' => (hP1m a).mpr ⟨h', hx, hf⟩⟩
      have key : (m1.get! a.toNat == 0) = !Decidable.decide (a ∈ t.clauseL c) := by
        by_cases hm : a ∈ t.clauseL c
        · have : m1.get! a.toNat ≠ 0 := hmk2 a (hdv a ha) (hP1a.mpr hm)
          simp [this, hm]
        · have : m1.get! a.toNat = 0 := Classical.byContradiction fun h' => hm (hP1a.mp (hmk1 a h'))
          simp [this, hm]
      rw [e1, e2, key]
      cases Decidable.decide (a ∈ t.clauseL c) <;> rfl
  have hfR : ∀ y ∈ R, y ∉ C.view → (fv t).IsFalse y := fun y hy hn => by
    rcases rfilt_or h.di.core R y hy with a | a
    · rw [← hCR] at a; exact absurd a hn
    · exact a
  by_cases e0 : C.size = 0
  · rw [llDone_0' t C M c d e0]
    exact CntOut.inc h (h.di.unsat_of hRV.imp (fun y hy => hfR y hy (by rw [view_nil e0]; simp))) _ rfl rfl
  by_cases e1' : C.size = 1
  · rw [llDone_1' t C M c d e1']
    have hv1' := view_one C e1'
    have hu : C.get! 0 ∈ C.view := by rw [hv1']; simp
    have huR : C.get! 0 ∈ R ∧ ¬ (fv t).IsFalse (C.get! 0) := by
      rw [hCR] at hu; exact (mem_rfilt h.di.core).mp hu
    have hi : Implied Φ [C.get! 0] :=
      h.di.unit_of hRV.imp (fun y hy hne => hfR y hy (by rw [hv1']; simpa using hne))
    have F1 := h.setMarks M hMs hM0
    obtain ⟨F2, X2, -⟩ := FA.unit F1 (x := x) (hRx _ huR.1) (hRV.valid _ huR.1) ⟨hnt _ huR.1, huR.2⟩
      (hRV.act _ huR.1) hi
    exact CntOut.of (F2.setClause C.clear (clear_size' _)) ((((CRF.refl x t).setMarks M).trans X2.crf).setClause _)
  have h2 : 2 ≤ C.size := by omega
  rw [llDone_2' t C M c d e0 e1']
  have hCvl : ∀ y ∈ C.view, y.toNat < M.size := fun y hy => by
    rw [hCR] at hy
    have := validLit_lt (hRV.valid y ((mem_rfilt h.di.core).mp hy).1)
    rw [hMs]; exact Nat.lt_of_lt_of_le this hms
  have hnd : C.view.Nodup := by rw [hCR]; unfold rfilt; exact hRV.nodup.filter _
  have hSub := cfrSub_spec ({ t with clause := C, marks := ByteArray.empty } : Solver) c d M hM0 hCvl
    (fun y hy => by rw [hMs]; exact Nat.lt_of_lt_of_le (validLit_lt (hcv y hy)) hms)
    (fun y hy => by rw [hMs]; exact Nat.lt_of_lt_of_le (validLit_lt (hdv y hy)) hms) hnd hcnd hdnd
  generalize (({ t with clause := C, marks := ByteArray.empty } : Solver).cfrSubsumed c d M) = w at hSub ⊢
  obtain ⟨cS, dS, mo⟩ := w
  obtain ⟨hmos, hmo0, hcS, hdS⟩ := hSub
  dsimp only at hmos hmo0 hcS hdS ⊢
  have hmos' : mo.size = t.marks.size := by rw [hmos, hMs]
  have hRc : ∀ r, (∀ y ∈ C.view, y ∈ t.clauseL r) → ∀ y ∈ R, y ∈ t.clauseL r ∨ t.IsFalse y := by
    intro r hr y hy
    by_cases hyC : y ∈ C.view
    · exact Or.inl (hr y hyC)
    · exact Or.inr (hfR y hy hyC)
  have hLR : L ∉ R := fun e => hRx L e hL
  have hNLR : NOT L ∉ R := fun e => hRx _ e (by rw [IDX_NOT, hL])
  cases cS <;> cases dS
  · rw [llSub_ff t C mo false false c d rfl]
    exact CntOut.of (FA.setCM h C.clear (clear_size' _) mo hmos' hmo0) ((CRF.refl x t).setCM _ _)
  · obtain ⟨st, est⟩ := llSub_ft t C mo c d
    rw [est]
    generalize hZ : (({ t with clause := C, marks := mo, stats := st } : Solver).newIrredundantClause).2 = Z
    obtain ⟨F2, X2, S2, L2, I2⟩ := llNew h hL hRV hnt hCR h2 mo hmos' hmo0 st Z hZ.symm
    have hRd := hRc d (hdS rfl)
    obtain ⟨F3, X3, -⟩ := FA.dropSub F2 x (X2.refs d hdr) S2
      (fun y hy => by rw [L2 d hld]; rcases hRd y hy with a | a; exact Or.inl a; exact Or.inr (I2 y a))
      (by rw [L2 d hld]; exact hNd) hNLR
    dsimp only
    rw [mcg_clause]
    rw [mcg_cl] at F3 X3
    exact CntOut.of F3 (X2.trans X3)
  · obtain ⟨st, est⟩ := llSub_tf t C mo c d
    rw [est]
    generalize hZ : (({ t with clause := C, marks := mo, stats := st } : Solver).newIrredundantClause).2 = Z
    obtain ⟨F2, X2, S2, L2, I2⟩ := llNew h hL hRV hnt hCR h2 mo hmos' hmo0 st Z hZ.symm
    have hRc' := hRc c (hcS rfl)
    obtain ⟨F3, X3, -⟩ := FA.dropSub F2 x (X2.refs c hcr) S2
      (fun y hy => by rw [L2 c hlc]; rcases hRc' y hy with a | a; exact Or.inl a; exact Or.inr (I2 y a))
      (by rw [L2 c hlc]; exact hLc) hLR
    dsimp only
    rw [mcg_clause]
    rw [mcg_cl] at F3 X3
    exact CntOut.of F3 (X2.trans X3)
  · obtain ⟨st, est⟩ := llSub_tt' t C mo c d
    rw [est]
    generalize hZ : (({ t with clause := C, marks := mo, stats := st } : Solver).newIrredundantClause).2 = Z
    obtain ⟨F2, X2, S2, L2, I2⟩ := llNew h hL hRV hnt hCR h2 mo hmos' hmo0 st Z hZ.symm
    have hRc' := hRc c (hcS rfl)
    have hRd := hRc d (hdS rfl)
    obtain ⟨F3, X3, S3⟩ := FA.dropSub F2 x (X2.refs c hcr) S2
      (fun y hy => by rw [L2 c hlc]; rcases hRc' y hy with a | a; exact Or.inl a; exact Or.inr (I2 y a))
      (by rw [L2 c hlc]; exact hLc) hLR
    have hl2 := F2.di.lay
    have hdc := mcg_clauseL_any (t := ({ Z with clause := Z.clause.clear } : Solver)) hl2 (X2.refs c hcr) (X2.refs d hdr)
    obtain ⟨F4, X4, -⟩ := FA.dropSub F3 x (X3.refs d (X2.refs d hdr)) S3
      (fun y hy => by
        rw [hdc, L2 d hld, isFalse_mcg]
        rcases hRd y hy with a | a; exact Or.inl a; exact Or.inr (I2 y a))
      (by rw [hdc, L2 d hld]; exact hNd) hNLR
    dsimp only
    rw [mcg_clause, mcg_clause]
    have eV := mcg_cl Z c Z.clause.clear
    have eW := mcg_cl (Z.markClauseAsGarbage c) d Z.clause.clear
    rw [eV] at F4 X4 X3
    rw [eW] at F4 X4
    have X5 := X2.trans (X3.trans X4)
    generalize (Z.markClauseAsGarbage c).markClauseAsGarbage d = W at F4 X5 ⊢
    exact CntOut.of (F4.setStats (W.stats.add Counters.idx_fast_subsumed 1))
      (X5.setStats (W.stats.add Counters.idx_fast_subsumed 1))

end FastelCountLL
end Solver
end LeanKissat
