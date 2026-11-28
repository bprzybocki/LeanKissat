import LeanKissat.Util.Sort
import LeanKissat.Proofs.Vec

/-!
# Sorting a slice keeps the rest

`sortU32Range_seg`: sorting the slice `[lo, hi)` of a `U32Vec` (as done for the literals of a
clause inside the arena) only swaps elements inside the slice, so the slice is permuted and the
other elements are unchanged.
-/

namespace LeanKissat
namespace Sorting

/-- `b'` agrees with `b` (and has its size) outside the slice `[lo, hi)`. -/
def SFrame (lo hi : Nat) (b b' : U32Vec) : Prop :=
  b'.size = b.size ∧ ∀ k, (k < lo ∨ hi ≤ k) → b'.get! k = b.get! k

theorem SFrame.refl (lo hi : Nat) (b : U32Vec) : SFrame lo hi b b := ⟨rfl, fun _ _ => rfl⟩

theorem SFrame.trans {lo hi : Nat} {a b c : U32Vec} (h1 : SFrame lo hi a b) (h2 : SFrame lo hi b c) :
    SFrame lo hi a c := ⟨h2.1.trans h1.1, fun k hk => (h2.2 k hk).trans (h1.2 k hk)⟩

theorem SFrame.mono {lo hi lo' hi' : Nat} {a b : U32Vec} (h : SFrame lo hi a b) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    SFrame lo' hi' a b := ⟨h.1, fun k hk => h.2 k (by omega)⟩

theorem get!_set' (a : U32Vec) (i : Nat) (v : UInt32) (h : i < a.size) (k : Nat) :
    (a.set i v h).get! k = if i = k then v else a.get! k := by
  rw [U32Vec.get!_eq, U32Vec.get!_eq]
  split
  · rename_i hk
    rw [U32Vec.getElem_set]
    split
    · rfl
    · rw [dite_eq_left (by simpa using hk)]
  · rename_i hk
    have : ¬ i = k := fun e => hk (by subst e; simpa using h)
    rw [ite_eq_right this, dite_eq_right (by simpa using hk)]

theorem u32Swap_frame (v : U32Vec) {lo hi i j : Nat} (hi1 : lo ≤ i) (hi2 : i < hi) (hj1 : lo ≤ j) (hj2 : j < hi) :
    SFrame lo hi v (u32Swap v i j) := by
  unfold u32Swap
  split
  · rename_i h1
    split
    · rename_i h2
      refine ⟨by simp, fun k hk => ?_⟩
      dsimp only
      rw [get!_set', ite_eq_right (by omega), get!_set', ite_eq_right (by omega)]
    · exact SFrame.refl _ _ _
  · exact SFrame.refl _ _ _

variable (less : UInt32 → UInt32 → Bool)

theorem greaterSwap_frame (b : U32Vec) {lo hi p q : Nat} (hp1 : lo ≤ p) (hp2 : p < hi) (hq1 : lo ≤ q) (hq2 : q < hi) :
    SFrame lo hi b (greaterSwap (β := U32Vec) less b p q) := by
  unfold greaterSwap; split
  · exact u32Swap_frame b hp1 hp2 hq1 hq2
  · exact SFrame.refl _ _ _

theorem scanUp_le (b : U32Vec) (pivot : UInt32) (bound k : Nat) (hk : k ≤ bound) :
    (scanUp (β := U32Vec) less b pivot bound k).1 ≤ bound := by
  fun_induction scanUp (β := U32Vec) less b pivot bound k with
  | case1 k h hl k' hk' hr ih => have := ih (by omega); rw [hr] at this; exact this
  | case2 => exact hk
  | case3 => exact hk

theorem partitionLoop_frame {lo hi : Nat} (pivot : UInt32) (lp bound : Nat) (b : U32Vec) (i j : Nat)
    (hlo : lo ≤ i + 1) (hj : j ≤ hi) (hib : i + 1 ≤ bound) (hjb : j ≤ bound + 1) :
    SFrame lo hi b (partitionLoop (β := U32Vec) less pivot lp bound b i j).1 ∧
      i + 1 ≤ (partitionLoop (β := U32Vec) less pivot lp bound b i j).2 ∧
      (partitionLoop (β := U32Vec) less pivot lp bound b i j).2 ≤ bound := by
  rw [partitionLoop]
  have h1 := (scanUp (β := U32Vec) less b pivot bound (i + 1)).2
  have h2 := (scanDown (β := U32Vec) less b pivot lp (j - 1)).2
  have h3 := scanUp_le less b pivot bound (i + 1) hib
  split
  · exact ⟨SFrame.refl _ _ _, h1, h3⟩
  · rename_i h
    obtain ⟨f, g1, g2⟩ := partitionLoop_frame (lo := lo) (hi := hi) pivot lp bound
      (SwapBuf.swap b (scanUp (β := U32Vec) less b pivot bound (i + 1)).1 (scanDown (β := U32Vec) less b pivot lp (j - 1)).1)
      (scanUp (β := U32Vec) less b pivot bound (i + 1)).1 (scanDown (β := U32Vec) less b pivot lp (j - 1)).1
      (by omega) (by omega) (by omega) (by omega)
    exact ⟨(u32Swap_frame b (by omega) (by omega) (by omega) (by omega)).trans f, by omega, g2⟩
termination_by j - i
decreasing_by
  have := (scanUp (β := U32Vec) less b pivot bound (i + 1)).2
  have := (scanDown (β := U32Vec) less b pivot lp (j - 1)).2
  omega

theorem swap_frame (b : U32Vec) {lo hi i j : Nat} (hi1 : lo ≤ i) (hi2 : i < hi) (hj1 : lo ≤ j) (hj2 : j < hi) :
    SFrame lo hi b (SwapBuf.swap b i j) := u32Swap_frame b hi1 hi2 hj1 hj2

theorem quickSortStep_frame (b : U32Vec) (l r : Nat) (hlr : l + 1 < r) :
    SFrame l (r + 1) b (quickSortStep (β := U32Vec) less b l r).1 ∧
      l + 1 ≤ (quickSortStep (β := U32Vec) less b l r).2 ∧ (quickSortStep (β := U32Vec) less b l r).2 ≤ r := by
  unfold quickSortStep
  dsimp only
  have k1 := swap_frame b (lo := l) (hi := r + 1) (i := l + (r - l) / 2) (j := r - 1) (by omega) (by omega)
    (by omega) (by omega)
  generalize SwapBuf.swap b (l + (r - l) / 2) (r - 1) = b1 at k1
  have k2 := greaterSwap_frame less b1 (lo := l) (hi := r + 1) (p := l) (q := r - 1) (by omega) (by omega)
    (by omega) (by omega)
  generalize greaterSwap less b1 l (r - 1) = b2 at k2
  have k3 := greaterSwap_frame less b2 (lo := l) (hi := r + 1) (p := l) (q := r) (by omega) (by omega)
    (by omega) (by omega)
  generalize greaterSwap less b2 l r = b3 at k3
  have k4 := greaterSwap_frame less b3 (lo := l) (hi := r + 1) (p := r - 1) (q := r) (by omega) (by omega)
    (by omega) (by omega)
  generalize greaterSwap less b3 (r - 1) r = b4 at k4
  obtain ⟨k5, k6, k7⟩ := partitionLoop_frame less (lo := l) (hi := r + 1) (SwapBuf.get b4 (r - 1)) (l + 1) r b4 l
    (r - 1) (by omega) (by omega) (by omega) (by omega)
  generalize partitionLoop less (SwapBuf.get b4 (r - 1)) (l + 1) r b4 l (r - 1) = p at k5 k6 k7
  exact ⟨k1.trans (k2.trans (k3.trans (k4.trans (k5.trans (swap_frame _ (by omega) (by omega) (by omega)
    (by omega)))))), k6, k7⟩

theorem quickSort_frame (b : U32Vec) (l r : Nat) : SFrame l (r + 1) b (quickSort (β := U32Vec) less b l r) := by
  rw [quickSort]
  split
  · exact SFrame.refl _ _ _
  · rename_i hlr
    split
    rename_i b' i hstep
    have hs : SFrame l (r + 1) b b' ∧ l + 1 ≤ i ∧ i ≤ r := by
      have := quickSortStep_frame less b l r (by unfold QUICK_SORT_LIMIT at hlr; omega); rw [hstep] at this
      exact this
    split
    · rename_i h
      split
      · exact hs.1.trans ((quickSort_frame _ _ _).mono (by omega) (by omega) |>.trans
          ((quickSort_frame _ _ _).mono (by omega) (by omega)))
      · exact hs.1.trans ((quickSort_frame _ _ _).mono (by omega) (by omega) |>.trans
          ((quickSort_frame _ _ _).mono (by omega) (by omega)))
    · exact hs.1
termination_by r - l
decreasing_by all_goals omega

theorem insertionSortBubble_frame (lo hi : Nat) (b : U32Vec) (i : Nat) (hi' : i < hi) :
    SFrame lo hi b (insertionSortBubble (β := U32Vec) less lo b i) := by
  induction i generalizing b with
  | zero => exact SFrame.refl _ _ _
  | succ i ih =>
    simp only [insertionSortBubble]
    split
    · exact (greaterSwap_frame less b (by omega) (by omega) (by omega) (by omega)).trans (ih _ (by omega))
    · exact SFrame.refl _ _ _

theorem insertionSortSink_frame (lo hi : Nat) (b : U32Vec) (j : Nat) (hj : j < hi) :
    SFrame lo hi b (insertionSortSink (β := U32Vec) less lo b j) := by
  induction j generalizing b with
  | zero => exact SFrame.refl _ _ _
  | succ j ih =>
    simp only [insertionSortSink]
    split
    · split
      · exact (swap_frame b (by omega) (by omega) (by omega) (by omega)).trans (ih _ (by omega))
      · exact SFrame.refl _ _ _
    · exact SFrame.refl _ _ _

theorem insertionSortLoop_frame (lo hi : Nat) (b : U32Vec) (i : Nat) :
    SFrame lo hi b (insertionSortLoop (β := U32Vec) less lo hi b i) := by
  rw [insertionSortLoop]
  split
  · rename_i h
    exact (insertionSortSink_frame less lo hi b i h).trans (insertionSortLoop_frame lo hi _ _)
  · exact SFrame.refl _ _ _
termination_by hi - i

theorem sortRange_frame (b : U32Vec) (lo hi : Nat) : SFrame lo hi b (sortRange (β := U32Vec) less b lo hi) := by
  unfold sortRange
  split
  · exact SFrame.refl _ _ _
  · rename_i h
    unfold insertionSort
    exact ((quickSort_frame less b lo (hi - 1)).mono (Nat.le_refl _) (by omega)).trans
      ((insertionSortBubble_frame less lo hi _ (hi - 1) (by omega)).trans (insertionSortLoop_frame less lo hi _ _))

theorem toList_eq_map (v : U32Vec) : v.toList = (List.range v.size).map v.get! := by
  apply List.ext_getElem
  · simp [U32Vec.toList, U32Vec.toArray]
  · intro k h1 h2
    have hk : k < v.size := by simpa using h2
    simp [U32Vec.toList, U32Vec.toArray, U32Vec.get!_eq, hk]

/-- Sorting a slice permutes the slice and keeps the rest. -/
theorem sortU32Range_seg (v : U32Vec) (lo hi : Nat) (hh : hi ≤ v.size) (hlh : lo ≤ hi) :
    SFrame lo hi v (sortU32Range less v lo hi) ∧
    ((List.range' lo (hi - lo)).map (sortU32Range less v lo hi).get!).Perm ((List.range' lo (hi - lo)).map v.get!) := by
  have hf : SFrame lo hi v (sortU32Range less v lo hi) := sortRange_frame less v lo hi
  have hp := sortU32Range_perm less v lo hi
  refine ⟨hf, ?_⟩
  generalize hw : sortU32Range less v lo hi = w at hf hp
  have hsz : w.size = v.size := by rw [← hw] at hf ⊢; exact hf.1
  rw [toList_eq_map, toList_eq_map, hsz] at hp
  have hsplit : List.range v.size = List.range' 0 lo ++ (List.range' lo (hi - lo) ++ List.range' hi (v.size - hi)) := by
    have a1 := @List.range'_append lo (hi - lo) (v.size - hi) 1
    have a2 := @List.range'_append 0 lo (hi - lo + (v.size - hi)) 1
    simp only [Nat.one_mul, Nat.zero_add] at a1 a2
    rw [show lo + (hi - lo) = hi by omega] at a1
    rw [a1, a2, List.range_eq_range']; congr 1; omega
  rw [hsplit, List.map_append, List.map_append, List.map_append, List.map_append] at hp
  have e1 : (List.range' 0 lo).map w.get! = (List.range' 0 lo).map v.get! := by
    apply List.map_congr_left; intro k hk; simp at hk
    rw [← hw] at hf ⊢; exact hf.2 k (Or.inl (by omega))
  have e2 : (List.range' hi (v.size - hi)).map w.get! = (List.range' hi (v.size - hi)).map v.get! := by
    apply List.map_congr_left; intro k hk; simp at hk
    rw [← hw] at hf ⊢; exact hf.2 k (Or.inr (by omega))
  rw [e1, e2] at hp
  exact (List.perm_append_right_iff _).mp ((List.perm_append_left_iff _).mp hp)

end Sorting
end LeanKissat
