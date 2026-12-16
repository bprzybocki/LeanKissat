import LeanKissat.Proofs.FastelInv

/-!
# Flushing the units after an attempt

`flush_FA`: flushing the units after an attempt to eliminate a variable gives a refuted state or a
state with the invariant `FH` at the head of the candidate loop. The connected clauses of a unit
assigned during the attempt or the flush are garbage after the flush (`flush_facts`), so no live
irredundant large clause has a true literal.
-/

namespace LeanKissat
namespace Solver

section Loop
variable {Φ : (Nat → Bool) → Prop}

/-! ### New true literals are on the new part of the trail -/

/-- The trail of `t` extends the trail of `s`, and a literal true in `t` is true in `s` or on the
  new part of the trail. -/
def TNew (s t : Solver) : Prop :=
  (∃ L, t.trailL = s.trailL ++ L) ∧ ∀ y, t.IsTrue y → s.IsTrue y ∨ y ∈ t.trailL.drop s.trailL.length

theorem TNew.refl (s : Solver) : TNew s s :=
  ⟨⟨[], by simp⟩, fun _ h => Or.inl h⟩

theorem TNew.of_asg {s t : Solver} (h : t.asg = s.asg) : TNew s t := by
  have e : t.trailL = s.trailL := by unfold trailL; rw [h]
  refine ⟨⟨[], by rw [e]; simp⟩, fun y hy => Or.inl ?_⟩
  unfold IsTrue at hy ⊢; rw [h] at hy; exact hy

theorem TNew.congr {s t t' : Solver} (h : TNew s t) (ha : t'.asg = t.asg) : TNew s t' := by
  have e : t'.trailL = t.trailL := by unfold trailL; rw [ha]
  obtain ⟨⟨L, eL⟩, f⟩ := h
  refine ⟨⟨L, by rw [e, eL]⟩, fun y hy => ?_⟩
  have hy' : t.IsTrue y := by unfold IsTrue at hy ⊢; rw [ha] at hy; exact hy
  rw [e]; exact f y hy'

theorem TNew.trans {a b c : Solver} (h1 : TNew a b) (h2 : TNew b c) : TNew a c := by
  obtain ⟨⟨L1, e1⟩, f1⟩ := h1
  obtain ⟨⟨L2, e2⟩, f2⟩ := h2
  refine ⟨⟨L1 ++ L2, by rw [e2, e1, List.append_assoc]⟩, fun y hy => ?_⟩
  rcases f2 y hy with h | h
  · rcases f1 y h with h' | h'
    · exact Or.inl h'
    · right
      rw [e1, List.drop_left] at h'
      rw [e2, e1, List.append_assoc, List.drop_left]
      exact List.mem_append_left _ h'
  · right
    rw [e2, e1, List.drop_left] at h
    rw [e2, e1, List.append_assoc, List.drop_left]
    exact List.mem_append_right _ h

theorem assign_tnew (s : Solver) (p : Bool) (k : UInt32) (b : Bool) (lit : Lit) (r : UInt32) :
    TNew s (s.assign p k b lit r) := by
  have ha := assign_asg s p k b lit r
  have ht : (s.assign p k b lit r).trailL = s.trailL ++ [lit] := by
    unfold trailL; rw [ha]; exact Asg.assign_trail_view _ _ _ _ _ _
  refine ⟨⟨[lit], ht⟩, fun y hy => ?_⟩
  unfold IsTrue at hy ⊢
  rw [ha] at hy
  simp only [Asg.assign] at hy
  rw [ByteArray.get!_set!, ByteArray.get!_set!] at hy
  split at hy
  · simp [VAL_TRUE, VAL_FALSE] at hy
  · split at hy
    · rename_i _ h
      right
      rw [ht, List.drop_left]
      have : y = lit := UInt32.toNat_inj.mp h.1.symm
      simp [this]
    · left; exact hy

theorem fastBinaryAssign_tl (s : Solver) (p : Bool) (k : UInt32) (u o : Lit) :
    TNew s (s.fastBinaryAssign p k u o) ∧ (s.fastBinaryAssign p k u o).level = s.level := by
  unfold fastBinaryAssign; split <;> exact ⟨assign_tnew _ _ _ _ _ _, assign_level _ _ _ _ _ _⟩

theorem assignReference_tl (s : Solver) (u : Lit) (r : Ref) :
    TNew s (s.assignReference u r) ∧ (s.assignReference u r).level = s.level := by
  unfold assignReference; exact ⟨assign_tnew _ _ _ _ _ _, assign_level _ _ _ _ _ _⟩

theorem mcg_level (s : Solver) (r : Ref) : (s.markClauseAsGarbage r).level = s.level := by
  rw [markClauseAsGarbage_shape]

theorem dwlL_tl (n : Lit) : ∀ (L : List UInt32) (s : Solver),
    TNew s (dwlL n L s).2 ∧ (dwlL n L s).2.level = s.level := by
  intro L
  induction L with
  | nil => intro s; exact ⟨TNew.refl s, rfl⟩
  | cons w L ih =>
    intro s
    have k : ∀ t : Solver, TNew s t → t.level = s.level →
        TNew s (dwlL n L t).2 ∧ (dwlL n L t).2.level = s.level :=
      fun t h1 h2 => ⟨h1.trans (ih t).1, (ih t).2.trans h2⟩
    unfold dwlL
    split
    · dsimp only
      split
      · exact ih s
      split
      · exact ⟨TNew.refl s, rfl⟩
      split
      · exact ih s
      · exact k _ (fastBinaryAssign_tl _ _ _ _ _).1 (fastBinaryAssign_tl _ _ _ _ _).2
    · dsimp only
      split
      · exact ih s
      split
      · exact k _ (TNew.of_asg (mcg_asg _ _)) (mcg_level _ _)
      · exact ⟨TNew.refl s, rfl⟩
      · exact k _ (assignReference_tl _ _ _).1 (assignReference_tl _ _ _).2
      · exact ih s

theorem densePropagateLiteral_tl (s : Solver) (lit : Lit) :
    TNew s (s.densePropagateLiteral lit).2 ∧ (s.densePropagateLiteral lit).2.level = s.level := by
  unfold densePropagateLiteral; rw [dwl_eq]; exact dwlL_tl _ _ _

theorem dplG_tl (bound : Nat) (s : Solver) (i : Nat) :
    TNew s (densePropagateLoopG bound s i).2.1 ∧ (densePropagateLoopG bound s i).2.1.level = s.level := by
  rw [densePropagateLoopG]
  split
  · dsimp only
    obtain ⟨f1, f2⟩ := densePropagateLiteral_tl s (s.asg.trail.get! i)
    generalize s.densePropagateLiteral (s.asg.trail.get! i) = r at f1 f2
    obtain ⟨res, X⟩ := r
    cases res
    · exact ⟨f1, f2⟩
    · obtain ⟨g1, g2⟩ := dplG_tl bound X (i + 1)
      exact ⟨f1.trans g1, g2.trans f2⟩
  · exact ⟨TNew.refl s, rfl⟩
termination_by bound - i

theorem densePropagateG_tl (s : Solver) :
    TNew s s.densePropagateG.2 ∧ s.densePropagateG.2.level = s.level ∧
      (s.densePropagateG.1 = false → s.densePropagateG.2.inconsistent = true) := by
  unfold densePropagateG
  dsimp only
  have := dplG_tl s.vars.toNat s s.propagate
  generalize densePropagateLoopG s.vars.toNat s s.propagate = r at this
  obtain ⟨res, X, i⟩ := r
  cases res
  · exact ⟨this.1.congr rfl, this.2, fun _ => rfl⟩
  · exact ⟨this.1.congr rfl, this.2, fun e => absurd e (by simp)⟩

/-! ### The arena of dense propagation on the view -/

theorem dwlL_nxa {S : Solver → Prop} {P : Nat} {conn : Bool} {B : Solver} (D : DI Φ S P conn B) (n : Lit) :
    ∀ (L : List UInt32) (t : Solver), (∀ w ∈ L, w ∈ (B.watchesOf n).data.toList) → NXA B t →
      NXA B (dwlL n L t).2 := by
  intro L
  induction L with
  | nil => intro t _ h; exact h
  | cons w L ih =>
    intro t hL hN
    have hw : w ∈ (B.watchesOf n).data.toList := hL w (by simp)
    have hL' : ∀ w ∈ L, w ∈ (B.watchesOf n).data.toList := fun w' h' => hL w' (List.mem_cons_of_mem _ h')
    unfold dwlL
    by_cases hb : watchIsBinary w = true
    · simp only [hb, ite_true]
      have hD : DBin B n (watchLit w) := ⟨w, hw, hb, rfl⟩
      by_cases c1 : vPos (t.value (watchLit w)) = true
      · simp only [c1, ite_true]; exact ih t hL' hN
      simp only [c1, Bool.false_eq_true, ite_false]
      by_cases c2 : vNeg (t.value (watchLit w)) = true
      · simp only [c2, ite_true]; exact hN
      simp only [c2, Bool.false_eq_true, ite_false]
      by_cases c3 : (t.varFlags (IDX (watchLit w)) &&& VarFlags.eliminated != 0) = true
      · simp only [c3, ite_true]; exact ih t hL' hN
      simp only [c3, Bool.false_eq_true, ite_false]
      exact ih _ hL' (nxa_fba D hD hN)
    · simp only [hb, Bool.false_eq_true, ite_false]
      have hb' : watchIsBinary w = false := by simpa using hb
      have hn : n.toNat < 2 * B.vars.toNat := by
        apply Classical.byContradiction; intro h
        have := D.hiw n (by omega); rw [this] at hw; simp at hw
      have ho := D.occ n hn w hw hb'
      by_cases hg : t.arena.garbage (watchRef w) = true
      · simp only [hg, ite_true]; exact ih t hL' hN
      simp only [hg, Bool.false_eq_true, ite_false]
      have hg' : t.arena.garbage (watchRef w) = false := by simpa using hg
      cases hsc : t.denseScan (watchRef w) n 0 0 INVALID_LIT with
      | sat => exact ih _ hL' (nxa_mcg D ho.1 hN)
      | cnt k u =>
        rcases k with _ | _ | k
        · exact hN
        · exact ih _ hL' (nxa_ar D ⟨ho.1, ho.2.1⟩ hN hg' hsc)
        · exact ih t hL' hN

theorem dplG_nxa {S : Solver → Prop} {P : Nat} {conn : Bool} {B : Solver} (D : DI Φ S P conn B) (bound : Nat)
    (s : Solver) (i : Nat) (hN : NXA B s) : NXA B (densePropagateLoopG bound s i).2.1 := by
  rw [densePropagateLoopG]
  split
  · dsimp only
    have h1 : NXA B (s.densePropagateLiteral (s.asg.trail.get! i)).2 := by
      unfold densePropagateLiteral; rw [dwl_eq]
      have e : ∀ x, B.watchesOf x = s.watchesOf x := fun x => by unfold watchesOf; rw [hN.1]
      refine dwlL_nxa D _ _ s (fun w hw => ?_) hN
      rw [e]; simpa using hw
    generalize s.densePropagateLiteral (s.asg.trail.get! i) = r at h1
    obtain ⟨res, X⟩ := r
    cases res
    · exact h1
    · exact dplG_nxa D bound X (i + 1) h1
  · exact hN
termination_by bound - i

theorem densePropagateG_gs {S : Solver → Prop} {P : Nat} {conn : Bool} {B : Solver} (D : DI Φ S P conn B) :
    GSet B.arena B.densePropagateG.2.arena := by
  unfold densePropagateG
  dsimp only
  have := (dplG_nxa D B.vars.toNat B B.propagate (NXA.refl B)).2.1
  generalize densePropagateLoopG B.vars.toNat B B.propagate = r at this
  obtain ⟨res, X, i⟩ := r
  cases res <;> exact this

/-! ### The unit loop of the flush -/

theorem uarv_al (s : Solver) (x : UInt32) :
    (s.updateAfterRemovingVariable x).asg = s.asg ∧ (s.updateAfterRemovingVariable x).level = s.level ∧
      (s.updateAfterRemovingVariable x).arena = s.arena ∧ (s.updateAfterRemovingVariable x).watches = s.watches := by
  obtain ⟨hp, e⟩ := updateAfterRemovingVariable_sched s x; rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem eliminateClause_al (s : Solver) (c : Ref) (l : Lit) :
    (s.eliminateClause c l).asg = s.asg ∧ (s.eliminateClause c l).level = s.level ∧
      (s.eliminateClause c l).arena = s.arena.setGarbage c true ∧ (s.eliminateClause c l).watches = s.watches := by
  have h1 := updateAfterRemovingClause_sched (s.markClauseAsGarbage c) c l
  have e : s.eliminateClause c l = (s.markClauseAsGarbage c).updateAfterRemovingClause c l := rfl
  obtain ⟨-, m2, m3, -⟩ := markClauseAsGarbage_lf s c
  rw [e, h1.asg, h1.arena, h1.watches, m2, m3, mcg_asg]
  obtain ⟨hp, e2⟩ := h1
  rw [e2]
  exact ⟨rfl, mcg_level s c, rfl, rfl⟩

theorem fuwL_al (unit : Lit) : ∀ (L : List UInt32) (out : Array UInt32) (s : Solver),
    (fuwL unit L out s).2.asg = s.asg ∧ (fuwL unit L out s).2.level = s.level := by
  intro L
  induction L with
  | nil => intro out s; exact ⟨rfl, rfl⟩
  | cons w L ih =>
    intro out s
    unfold fuwL
    split
    · dsimp only
      refine ⟨(ih _ _).1.trans ?_, (ih _ _).2.trans ?_⟩ <;> split
      all_goals first | rfl | exact (uarv_al _ _).1 | exact (uarv_al _ _).2.1
    · dsimp only
      refine ⟨(ih _ _).1.trans ?_, (ih _ _).2.trans ?_⟩ <;> split
      all_goals first | rfl | exact (eliminateClause_al _ _ _).1 | exact (eliminateClause_al _ _ _).2.1

theorem ful_al (e : Nat) (i : Nat) (s : Solver) :
    (flushUnitsLoop e i s).asg = s.asg ∧ (flushUnitsLoop e i s).level = s.level := by
  rw [flushUnitsLoop]
  split
  · dsimp only
    split
    · exact ful_al e (i + 1) s
    · rw [fuw_eq]
      have a := fuwL_al (s.asg.trail.get! i) ((s.watchesOf (s.asg.trail.get! i)).data.toList.drop 0) #[] s
      generalize fuwL (s.asg.trail.get! i) ((s.watchesOf (s.asg.trail.get! i)).data.toList.drop 0) #[] s = r at a
      obtain ⟨out, X⟩ := r
      dsimp only at a ⊢
      split
      · obtain ⟨b1, b2⟩ := ful_al e (i + 1) X; exact ⟨b1.trans a.1, b2.trans a.2⟩
      · obtain ⟨b1, b2⟩ := ful_al e (i + 1) (X.modifyWatches (s.asg.trail.get! i) (fun _ => ⟨out⟩))
        exact ⟨b1.trans a.1, b2.trans a.2⟩
  · exact ⟨rfl, rfl⟩
termination_by e - i

/-- The watch list of `l` has only binary watches. -/
def BinL (s : Solver) (l : Lit) : Prop := ∀ w ∈ (s.watchesOf l).data.toList, watchIsBinary w = true

theorem watchesOf_bound {s : Solver} {l : Lit} (h : ¬ ((s.watchesOf l).size == 0) = true) :
    l.toNat < s.watches.size := by
  apply Classical.byContradiction; intro hl
  apply h
  unfold watchesOf; rw [getElem!_neg s.watches l.toNat hl]; rfl

/-- After the unit loop the watch lists of the units have only binary watches. -/
theorem ful_bin (e i0 : Nat) (i : Nat) (s : Solver) (hi0 : i0 ≤ i)
    (h : ∀ j, i0 ≤ j → j < i → BinL s (s.asg.trail.get! j)) :
    ∀ j, i0 ≤ j → j < e → BinL (flushUnitsLoop e i s) (s.asg.trail.get! j) := by
  rw [flushUnitsLoop]
  split
  · rename_i hie
    dsimp only
    split
    · rename_i hz
      apply ful_bin e i0 (i + 1) s (by omega)
      intro j hj1 hj2
      by_cases hj : j = i
      · subst hj; intro w hw
        have hz' : (s.watchesOf (s.asg.trail.get! j)).size = 0 := by simpa using hz
        have : (s.watchesOf (s.asg.trail.get! j)).data.toList = [] :=
          List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact hz')
        rw [this] at hw; simp at hw
      · exact h j hj1 (by omega)
    · rename_i hz
      rw [fuw_eq]
      have hb := watchesOf_bound hz
      have f1 := (fuwL_frame (s.asg.trail.get! i) ((s.watchesOf (s.asg.trail.get! i)).data.toList.drop 0) #[] s).1
      have a1 := (fuwL_al (s.asg.trail.get! i) ((s.watchesOf (s.asg.trail.get! i)).data.toList.drop 0) #[] s).1
      have ho := fuwL_out (s.asg.trail.get! i) ((s.watchesOf (s.asg.trail.get! i)).data.toList.drop 0) #[] s
      generalize fuwL (s.asg.trail.get! i) ((s.watchesOf (s.asg.trail.get! i)).data.toList.drop 0) #[] s = r
        at f1 a1 ho
      obtain ⟨out, X⟩ := r
      simp only [List.drop_zero, List.nil_append] at f1 a1 ho ⊢
      have hX : ∀ l, X.watchesOf l = s.watchesOf l := fun l => by unfold watchesOf; rw [f1]
      have hbin : ∀ w ∈ out.toList, watchIsBinary w = true := fun w hw => by
        rw [ho] at hw; exact (List.mem_filter.mp hw).2
      split
      · rename_i hs
        have hall : ∀ w ∈ (s.watchesOf (s.asg.trail.get! i)).data.toList, watchIsBinary w = true := by
          apply List.length_filter_eq_length_iff.mp
          rw [← ho]
          have : out.size = (s.watchesOf (s.asg.trail.get! i)).size := by simpa using hs
          simp only [Array.length_toList]; rw [this]; rfl
        have r := ful_bin e i0 (i + 1) X (by omega) (fun j hj1 hj2 => by
          rw [a1]
          intro w hw
          rw [hX] at hw
          by_cases hj : j = i
          · subst hj; exact hall w hw
          · exact h j hj1 (by omega) w hw)
        intro j hj1 hj2
        have := r j hj1 hj2; rw [a1] at this; exact this
      · have hb' : (s.asg.trail.get! i).toNat < X.watches.size := by rw [f1]; exact hb
        have r := ful_bin e i0 (i + 1) (X.modifyWatches (s.asg.trail.get! i) (fun _ => ⟨out⟩)) (by omega)
          (fun j hj1 hj2 => by
            show BinL _ (X.asg.trail.get! j)
            rw [a1]
            intro w hw
            unfold BinL at h
            rw [modifyWatches_watchesOf X _ _ hb'] at hw
            split at hw
            · exact hbin w hw
            · rename_i hne
              rw [hX] at hw
              by_cases hj : j = i
              · subst hj; exact absurd rfl hne
              · exact h j hj1 (by omega) w hw)
        intro j hj1 hj2
        have := r j hj1 hj2
        rw [show (X.modifyWatches (s.asg.trail.get! i) (fun _ => ⟨out⟩)).asg = X.asg from rfl, a1] at this
        exact this
  · intro j hj1 hj2; exact h j hj1 (by omega)
termination_by e - i

/-- The large watches of the watch lists are clauses of the arena `A`, of which the arena is a
  garbage update. -/
def LRefs (A : Arena) (s : Solver) : Prop :=
  GSet A s.arena ∧ ∀ (l : Lit), ∀ w ∈ (s.watchesOf l).data.toList, watchIsBinary w = false →
    watchRef w ∈ A.chain 0 A.sizeWards

theorem LRefs.garbage {A : Arena} (hA : A.Layout) {s : Solver} (h : LRefs A s) {r : Ref}
    (hr : r ∈ A.chain 0 A.sizeWards) : GSet A (s.arena.setGarbage r true) := by
  have hl := h.1.layout hA
  have hr' : r ∈ s.arena.chain 0 s.arena.sizeWards := by rw [h.1.chain hA]; exact hr
  exact h.1.trans' (setGarbage_gset hl hr').1 hA

theorem fuwL_lr {A : Arena} (hA : A.Layout) (unit : Lit) : ∀ (L : List UInt32) (out : Array UInt32) (s : Solver),
    (∀ w ∈ L, watchIsBinary w = false → watchRef w ∈ A.chain 0 A.sizeWards) → LRefs A s →
      LRefs A (fuwL unit L out s).2 := by
  intro L
  induction L with
  | nil => intro out s _ h; exact h
  | cons w L ih =>
    intro out s hL h
    have hL' : ∀ w ∈ L, watchIsBinary w = false → watchRef w ∈ A.chain 0 A.sizeWards :=
      fun w' h' => hL w' (List.mem_cons_of_mem _ h')
    unfold fuwL
    split
    · dsimp only
      apply ih _ _ hL'
      split
      · obtain ⟨-, -, a3, a4⟩ := uarv_al s (IDX (watchLit w))
        refine ⟨by rw [a3]; exact h.1, fun l => ?_⟩
        unfold watchesOf; rw [a4]; exact h.2 l
      · exact h
    · rename_i hb
      dsimp only
      apply ih _ _ hL'
      split
      · obtain ⟨-, -, a3, a4⟩ := eliminateClause_al s (watchRef w) unit
        refine ⟨by rw [a3]; exact h.garbage hA (hL w (by simp) (by simpa using hb)), fun l => ?_⟩
        unfold watchesOf; rw [a4]; exact h.2 l
      · exact h

theorem ful_lr {A : Arena} (hA : A.Layout) (e : Nat) (i : Nat) (s : Solver) (h : LRefs A s) :
    LRefs A (flushUnitsLoop e i s) := by
  rw [flushUnitsLoop]
  split
  · dsimp only
    split
    · exact ful_lr hA e (i + 1) s h
    · rename_i hz
      rw [fuw_eq]
      have hb := watchesOf_bound hz
      have f1 := (fuwL_frame (s.asg.trail.get! i) ((s.watchesOf (s.asg.trail.get! i)).data.toList.drop 0) #[] s).1
      have ho := fuwL_out (s.asg.trail.get! i) ((s.watchesOf (s.asg.trail.get! i)).data.toList.drop 0) #[] s
      have hL := fuwL_lr hA (s.asg.trail.get! i) ((s.watchesOf (s.asg.trail.get! i)).data.toList.drop 0) #[] s
        (fun w hw hb => h.2 _ w (by simpa using hw) hb) h
      generalize fuwL (s.asg.trail.get! i) ((s.watchesOf (s.asg.trail.get! i)).data.toList.drop 0) #[] s = r
        at f1 ho hL
      obtain ⟨out, X⟩ := r
      simp only [List.drop_zero, List.nil_append] at f1 ho hL ⊢
      split
      · exact ful_lr hA e (i + 1) X hL
      · apply ful_lr hA e (i + 1)
        have hb' : (s.asg.trail.get! i).toNat < X.watches.size := by rw [f1]; exact hb
        refine ⟨hL.1, fun l w hw hwb => ?_⟩
        rw [modifyWatches_watchesOf X _ _ hb'] at hw
        split at hw
        · rw [show (⟨out⟩ : WVec).data.toList = out.toList from rfl, ho] at hw
          rw [(List.mem_filter.mp hw).2] at hwb; exact absurd hwb (by simp)
        · exact hL.2 l w hw hwb
  · exact h
termination_by e - i

/-- The large watches of a state whose view has the invariant are clauses of its arena. -/
theorem large_in_chain {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (D : DI Φ S P conn (fv t)) :
    ∀ (l : Lit), ∀ w ∈ (t.watchesOf l).data.toList, watchIsBinary w = false →
      watchRef w ∈ t.arena.chain 0 t.arena.sizeWards := by
  intro l w hw hb
  by_cases hl : l.toNat < 2 * t.vars.toNat
  · have : w ∈ ((fv t).watchesOf l).data.toList := by
      rw [fv_watchesOf_lo t hl, fvL_data]
      exact List.mem_filter.mpr ⟨hw, by unfold keepW; simp [hb]⟩
    exact (D.occ l hl w this hb).1
  · have := D.hiw l (by show 2 * t.vars.toNat ≤ l.toNat; omega)
    rw [fv_watchesOf_hi t (by omega)] at this
    rw [this] at hw; simp at hw

/-- The facts of the flush on a state whose view has the invariant. -/
theorem flush_facts {S : Solver → Prop} {P : Nat} {conn : Bool} (t : Solver) (D : DI Φ S P conn (fv t)) :
    t.flushUnitsWhileConnectedG.level = t.level ∧ TNew t t.flushUnitsWhileConnectedG ∧
    GSet t.arena t.flushUnitsWhileConnectedG.arena ∧
    (t.flushUnitsWhileConnectedG.inconsistent = false → ∀ j, t.propagate ≤ j →
      j < t.flushUnitsWhileConnectedG.asg.trail.size →
      BinL t.flushUnitsWhileConnectedG (t.flushUnitsWhileConnectedG.asg.trail.get! j)) := by
  have hA : t.arena.Layout := D.lay
  unfold flushUnitsWhileConnectedG
  dsimp only
  split
  · rename_i hz
    refine ⟨rfl, TNew.refl t, GSet.refl' _, fun _ j hj1 hj2 => ?_⟩
    exfalso; have : t.asg.trail.size - t.propagate = 0 := by simpa using hz
    omega
  · have hT := densePropagateG_tl t
    have hT' := densePropagateG_tl (fv t)
    rw [densePropagateG_fv t (kd_of D)]
    rw [densePropagateG_fv t (kd_of D)] at hT
    have hG : GSet t.arena (fv t).densePropagateG.2.arena := densePropagateG_gs D
    generalize (fv t).densePropagateG = r at hG hT hT'
    obtain ⟨res, X⟩ := r
    dsimp only at hG hT hT' ⊢
    cases res
    · refine ⟨hT.2.1, hT.1, hG, fun hc => ?_⟩
      have : X.inconsistent = true := hT'.2.2 rfl
      exact absurd (hc.symm.trans this) (by simp)
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      have hL : LRefs t.arena (setW X t.watches) := ⟨hG, large_in_chain D⟩
      obtain ⟨a1, a2⟩ := ful_al (setW X t.watches).asg.trail.size t.propagate (setW X t.watches)
      refine ⟨a2.trans hT.2.1, hT.1.trans (TNew.of_asg a1), (ful_lr hA _ _ _ hL).1, fun _ j hj1 hj2 => ?_⟩
      rw [a1] at hj2 ⊢
      exact ful_bin _ t.propagate t.propagate (setW X t.watches) (Nat.le_refl _)
        (fun j h1 h2 => absurd h2 (by omega)) j hj1 hj2

/-! ### The flush after an attempt -/

/-- A state at the head of the candidate loop or refuted. -/
structure FeOut (Φ : (Nat → Bool) → Prop) (E t : Solver) : Prop where
  level : t.level = 0
  unsat : t.inconsistent = true → ¬ ∃ β, Φ β
  inv : t.inconsistent = false → FH Φ E t

theorem fv_sub {u : Solver} {x : Lit} {w : UInt32} (hw : w ∈ ((fv u).watchesOf x).data.toList) :
    w ∈ (u.watchesOf x).data.toList := by
  rw [fv_watchesOf] at hw
  split at hw
  · rw [fvL_data] at hw; exact (List.mem_filter.mp hw).1
  · exact hw

/-- Flushing the units after an attempt to eliminate a variable. -/
theorem flush_FA {E t : Solver} {T0 : List Lit} (h : FA Φ E T0 t) : FeOut Φ E t.flushUnitsWhileConnectedG := by
  have D := h.di
  have hlay : t.arena.Layout := D.lay
  let S' : Solver → Prop := fun v => t.outOfResources = false → CovRel E v
  have D' : DI Φ S' t.propagate true (fv t) := D.recov (CovP.of h.cov)
  have U := flushUnits_spec D'
  have hS := flush_fv t (kd_of D)
  obtain ⟨fl, ft, fg, fb⟩ := flush_facts t D
  have hk := flush_fkey t
  generalize t.flushUnitsWhileConnectedG = u at fl ft fg fb hS hk
  generalize (fv t).flushUnitsWhileConnectedG = V' at U hS
  obtain ⟨hp, eV⟩ := hS.symm
  subst eV
  simp only [FKey, Prod.mk.injEq] at hk
  obtain ⟨-, -, -, -, hmk, hoor, -, -, -⟩ := hk
  refine ⟨fl.trans D.level, fun hi => U.2 hi, fun hc => ?_⟩
  obtain ⟨⟨P', D2, -⟩, hp2, -⟩ := U.1 hc
  have D3 : DI Φ S' P' true (fv u) := D2.sched hS
  have hP : P' = u.propagate := D3.pconn rfl
  rw [hP] at D3
  have D4 : DI Φ (fun _ => True) u.propagate true (fv u) := D3.recov (CovP.of trivial)
  refine ⟨D4, fun ho => ?_, fun j => by rw [hmk]; exact h.marks j, hp2, ⟨[], by simp⟩, ?_⟩
  · obtain ⟨w, hw, h1⟩ := D3.cov
    exact (hw (by rw [← hoor]; exact ho)).trans h1.covRel
  intro r hr hred x hx htr
  exfalso
  have hrt : r ∈ t.arena.chain 0 t.arena.sizeWards := by rw [← fg.chain hlay]; exact hr.1
  have hg : t.arena.garbage r = false := garbage_back fg hrt hr.2
  have hred' : t.arena.redundant r = false := by rw [← (fg.flags hrt).1]; exact hred
  have hcl : u.clauseL r = t.clauseL r := by
    rw [clauseL_eq_litsL, clauseL_eq_litsL]; exact (fg.size hlay hrt).2.2
  have hpos : x ∈ u.trailL.drop t.propagate := by
    obtain ⟨⟨L', eL⟩, fT⟩ := ft
    obtain ⟨L0, e0⟩ := h.trail
    have hle : T0.length ≤ t.trailL.length := by rw [e0]; simp
    rw [h.prop]
    rcases fT x htr with h1 | h1
    · have := h.ns r ⟨hrt, hg⟩ hred' x (by rw [← hcl]; exact hx) h1
      rw [eL, List.drop_append_of_le_length hle]
      exact List.mem_append_left _ this
    · exact List.drop_subset_drop_left u.trailL hle h1
  obtain ⟨m, hm, e⟩ := List.mem_iff_getElem.mp hpos
  rw [List.getElem_drop] at e
  have hj : t.propagate + m < u.asg.trail.size := by
    rw [← trailL_length]; simp only [List.length_drop] at hm; omega
  have hsome := trail_get!_some u hj
  rw [List.getElem?_eq_getElem (by rw [trailL_length]; exact hj), e] at hsome
  have hx' : u.asg.trail.get! (t.propagate + m) = x := (Option.some.inj hsome).symm
  have hB := fb hc (t.propagate + m) (by omega) hj
  rw [hx'] at hB
  have hw := D4.conn rfl r hr hred x hx
  have := hB _ (fv_sub hw)
  rw [large_mask] at this
  exact absurd this (by simp)

end Loop

end Solver
end LeanKissat
