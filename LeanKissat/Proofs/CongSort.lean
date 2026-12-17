import LeanKissat.Proofs.RadixNodup
import LeanKissat.Util.Sort

/-!
# Sorting slices of arrays

The sorts of `extract_binaries` (congruence.c) work on slices `[lo, hi)` of an array: `SORT` with a
comparison of keys (quick sort followed by insertion sort, `Sorting.sortArrayRange`) and `RADIX_SORT`
(`Radix.radixSortCore`). Both keep the array outside the slice, permute the slice and sort it by
the key.
-/

namespace LeanKissat

namespace Sorting

/-! ### Comparison sort

Every swap of the quick sort on `[l, r]` and of the insertion sort on `[lo, hi)` stays inside the range
(`sortRange_pres`), which gives the size and the frame; the slice permutation follows from the whole-array
permutation `sortRange_perm` (`extract_perm_of_frame`). Sortedness comes from the insertion sort alone: the
first loop moves a minimum to `lo` (`bubble_min`), then every inner loop inserts the next element into the
sorted prefix (`sink_sorted`, `loop_sorted`). -/

namespace SliceProof
open SwapBuf

section Generic
variable {β α : Type} [SwapBuf β α] (less : α → α → Bool)

/-- `Q` is preserved by every swap of two positions in `[L, R]`. -/
def SwapClosed (Q : β → Prop) (L R : Nat) : Prop :=
  ∀ b i j, L ≤ i → i ≤ R → L ≤ j → j ≤ R → Q b → Q (swap b i j)

variable {Q : β → Prop} {L R : Nat}

theorem greaterSwap_pres (hQ : SwapClosed Q L R) {b : β} {p q : Nat} (hp : L ≤ p) (hp' : p ≤ R)
    (hq : L ≤ q) (hq' : q ≤ R) (hb : Q b) : Q (greaterSwap less b p q) := by
  unfold greaterSwap; split
  · exact hQ _ _ _ hp hp' hq hq' hb
  · exact hb

theorem partitionLoop_pres (hQ : SwapClosed Q L R) (pivot : α) (lp bound : Nat) (b : β) (i j : Nat)
    (h : lp ≤ i + 1 ∧ lp < j) (hi : L ≤ i + 1) (hj : j ≤ R + 1) (hb : Q b) :
    Q (partitionLoop less pivot lp bound b i j h).1 := by
  rw [partitionLoop]; dsimp only
  have h1 := (scanUp less b pivot bound (i + 1)).2
  have h2 := (scanDown less b pivot lp (j - 1) (by omega)).2
  split
  · exact hb
  · rename_i hr
    exact partitionLoop_pres hQ pivot lp bound _ _ _ _ (by omega) (by omega)
      (hQ _ _ _ (by omega) (by omega) (by omega) (by omega) hb)
termination_by j - i
decreasing_by
  have := (scanUp less b pivot bound (i + 1)).2
  have := (scanDown less b pivot lp (j - 1) (by omega)).2
  omega

theorem quickSortStep_pres (hQ : SwapClosed Q L R) (b : β) (l r : Nat) (h : l + 2 < r) (hl : L ≤ l)
    (hr : r ≤ R) (hb : Q b) : Q (quickSortStep less b l r h).1 := by
  unfold quickSortStep
  have hrng := partitionLoop_range less (get (greaterSwap less (greaterSwap less (greaterSwap less
    (swap b (l + (r - l) / 2) (r - 1)) l (r - 1)) l r) (r - 1) r) (r - 1)) (l + 1) r
    (greaterSwap less (greaterSwap less (greaterSwap less
    (swap b (l + (r - l) / 2) (r - 1)) l (r - 1)) l r) (r - 1) r) l (r - 1) (by omega) (by omega) (by omega)
  refine hQ _ _ _ (by omega) (by omega) (by omega) (by omega) ?_
  refine partitionLoop_pres less hQ _ _ _ _ _ _ _ (by omega) (by omega) ?_
  refine greaterSwap_pres less hQ (by omega) (by omega) (by omega) (by omega) ?_
  refine greaterSwap_pres less hQ (by omega) (by omega) (by omega) (by omega) ?_
  refine greaterSwap_pres less hQ (by omega) (by omega) (by omega) (by omega) ?_
  exact hQ _ _ _ (by omega) (by omega) (by omega) (by omega) hb

theorem quickSort_pres (hQ : SwapClosed Q L R) (b : β) (l r : Nat) (hl : L ≤ l) (hr : r ≤ R) (hb : Q b) :
    Q (quickSort less b l r) := by
  rw [quickSort]
  split
  · exact hb
  · rename_i hlr
    dsimp only
    have h2 : l + 2 < r := by unfold QUICK_SORT_LIMIT at hlr; omega
    have hs := quickSortStep_pres less hQ b l r h2 hl hr hb
    have hi := quickSortStep_range less b l r h2
    generalize quickSortStep less b l r _ = q at hs hi ⊢
    split
    · exact quickSort_pres hQ _ _ _ (by omega) hr (quickSort_pres hQ _ _ _ hl (by omega) hs)
    · exact quickSort_pres hQ _ _ _ hl (by omega) (quickSort_pres hQ _ _ _ (by omega) hr hs)
termination_by r - l
decreasing_by all_goals omega

theorem insertionSortBubble_pres (hQ : SwapClosed Q L R) (lo : Nat) (hlo : L ≤ lo) :
    ∀ (i : Nat) (b : β), i ≤ R → Q b → Q (insertionSortBubble less lo b i) := by
  intro i
  induction i with
  | zero => intro b _ hb; simpa [insertionSortBubble] using hb
  | succ i ih =>
    intro b hi hb
    simp only [insertionSortBubble]
    split
    · exact ih _ (by omega) (greaterSwap_pres less hQ (by omega) (by omega) (by omega) (by omega) hb)
    · exact hb

theorem insertionSortSink_pres (hQ : SwapClosed Q L R) (lo : Nat) (hlo : L ≤ lo) :
    ∀ (j : Nat) (b : β), j ≤ R → Q b → Q (insertionSortSink less lo b j) := by
  intro j
  induction j with
  | zero => intro b _ hb; simpa [insertionSortSink] using hb
  | succ j ih =>
    intro b hj hb
    simp only [insertionSortSink]
    split
    · split
      · exact ih _ (by omega) (hQ _ _ _ (by omega) (by omega) (by omega) (by omega) hb)
      · exact hb
    · exact hb

theorem insertionSortLoop_pres (hQ : SwapClosed Q L R) (lo hi : Nat) (hlo : L ≤ lo) (hhi : hi ≤ R + 1)
    (b : β) (i : Nat) (hb : Q b) : Q (insertionSortLoop less lo hi b i) := by
  rw [insertionSortLoop]
  split
  · exact insertionSortLoop_pres hQ lo hi hlo hhi _ _
      (insertionSortSink_pres less hQ lo hlo _ _ (by omega) hb)
  · exact hb
termination_by hi - i

theorem sortRange_pres (hQ : SwapClosed Q L R) (lo hi : Nat) (hlo : L ≤ lo) (hhi : hi ≤ R + 1)
    (b : β) (hb : Q b) : Q (sortRange less b lo hi) := by
  unfold sortRange
  split
  · exact hb
  · unfold insertionSort
    exact insertionSortLoop_pres less hQ lo hi hlo hhi _ _
      (insertionSortBubble_pres less hQ lo hlo _ _ (by omega) (quickSort_pres less hQ _ _ _ hlo (by omega) hb))

end Generic

section ArrayFacts
variable {α : Type} [Inhabited α]

theorem arraySwap_get (b : Array α) {i j : Nat} (hi : i < b.size) (hj : j < b.size) (k : Nat) :
    (arraySwap b i j)[k]! = if k = i then b[j]! else if k = j then b[i]! else b[k]! := by
  unfold arraySwap
  simp only [Array.swapIfInBounds_def, hi, hj, ↓reduceDIte]
  by_cases hk : k < b.size
  · rw [getElem!_pos _ k (by simpa using hk), Array.getElem_swap, getElem!_pos b j hj, getElem!_pos b i hi,
      getElem!_pos b k hk]
  · have e1 : k ≠ i := by omega
    have e2 : k ≠ j := by omega
    rw [getElem!_neg _ k (by simpa using hk), getElem!_neg b k hk]
    simp [e1, e2]

theorem arraySwap_get_ne (b : Array α) (i j k : Nat) (hi : k ≠ i) (hj : k ≠ j) :
    (arraySwap b i j)[k]! = b[k]! := by
  by_cases h1 : i < b.size
  · by_cases h2 : j < b.size
    · rw [arraySwap_get b h1 h2]; simp [hi, hj]
    · unfold arraySwap; simp only [Array.swapIfInBounds_def, h1, h2, ↓reduceDIte]
  · unfold arraySwap; simp only [Array.swapIfInBounds_def, h1, ↓reduceDIte]

theorem size_closed (a : Array α) (L R : Nat) : SwapClosed (β := Array α) (fun b => b.size = a.size) L R := by
  intro b i j _ _ _ _ hb
  show (arraySwap b i j).size = a.size
  unfold arraySwap; rw [Array.size_swapIfInBounds]; exact hb

theorem frame_closed (a : Array α) (lo hi : Nat) (hlh : lo < hi) :
    SwapClosed (β := Array α) (fun b => b.size = a.size ∧ ∀ j, (j < lo ∨ hi ≤ j) → b[j]! = a[j]!) lo (hi - 1) := by
  intro b i j h1 h2 h3 h4 hb
  refine ⟨?_, fun k hk => ?_⟩
  · show (arraySwap b i j).size = a.size
    unfold arraySwap; rw [Array.size_swapIfInBounds]; exact hb.1
  · show (arraySwap b i j)[k]! = a[k]!
    rw [arraySwap_get_ne b i j k (by omega) (by omega)]; exact hb.2 k hk

theorem take_eq_of_frame (a b : Array α) (n : Nat) (hs : b.size = a.size)
    (hf : ∀ j, j < n → b[j]! = a[j]!) : b.toList.take n = a.toList.take n := by
  apply List.ext_getElem
  · simp [hs]
  · intro k h1 h2
    simp only [List.getElem_take, Array.getElem_toList]
    simp only [List.length_take, Array.length_toList] at h1
    have := hf k (by omega)
    rwa [getElem!_pos b k (by omega), getElem!_pos a k (by omega)] at this

theorem drop_eq_of_frame (a b : Array α) (n : Nat) (hs : b.size = a.size)
    (hf : ∀ j, n ≤ j → b[j]! = a[j]!) : b.toList.drop n = a.toList.drop n := by
  apply List.ext_getElem
  · simp [hs]
  · intro k h1 h2
    simp only [List.getElem_drop, Array.getElem_toList]
    simp only [List.length_drop, Array.length_toList] at h1
    have := hf (n + k) (by omega)
    rwa [getElem!_pos b (n + k) (by omega), getElem!_pos a (n + k) (by omega)] at this

omit [Inhabited α] in
theorem list_split3 (l : List α) {lo hi : Nat} (h : lo ≤ hi) :
    l = l.take lo ++ ((l.drop lo).take (hi - lo) ++ l.drop hi) := by
  conv => lhs; rw [← List.take_append_drop lo l]
  congr 1
  conv => lhs; rw [← List.take_append_drop (hi - lo) (l.drop lo)]
  congr 1
  rw [List.drop_drop]; congr 1; omega

/-- Two arrays that agree outside `[lo, hi)` and are permutations of each other have permuted slices. -/
theorem extract_perm_of_frame (a b : Array α) (lo hi : Nat) (hs : b.size = a.size)
    (hf : ∀ j, (j < lo ∨ hi ≤ j) → b[j]! = a[j]!) (hp : b.toList.Perm a.toList) :
    (b.extract lo hi).toList.Perm (a.extract lo hi).toList := by
  by_cases hlh : lo ≤ hi
  · rw [Array.toList_extract, Array.toList_extract, List.extract_eq_take_drop, List.extract_eq_take_drop]
    rw [list_split3 b.toList hlh, list_split3 a.toList hlh, take_eq_of_frame a b lo hs (fun j h => hf j (Or.inl h)),
      drop_eq_of_frame a b hi hs (fun j h => hf j (Or.inr h))] at hp
    exact (List.perm_append_right_iff _).1 ((List.perm_append_left_iff _).1 hp)
  · rw [Array.extract_eq_empty_of_le (by omega), Array.extract_eq_empty_of_le (by omega)]

end ArrayFacts

section Sorted
variable {α : Type} [Inhabited α] (less : α → α → Bool) (key : α → Nat)
  (hk : ∀ x y, less x y = decide (key x < key y))

omit [Inhabited α] in
theorem get_eq [Inhabited α] (b : Array α) (k : Nat) : SwapBuf.get b k = b[k]! := rfl
omit [Inhabited α] in
theorem swap_eq [Inhabited α] (b : Array α) (i j : Nat) : SwapBuf.swap b i j = arraySwap b i j := rfl
omit [Inhabited α] in
theorem size_arraySwap (b : Array α) (i j : Nat) : (arraySwap b i j).size = b.size := by
  unfold arraySwap; exact Array.size_swapIfInBounds

/-- `b` is sorted by `key` on `[lo, k)`. -/
def SortedOn (b : Array α) (lo k : Nat) : Prop :=
  ∀ p q, lo ≤ p → p ≤ q → q < k → key b[p]! ≤ key b[q]!

include hk in
theorem greaterSwap_facts (b : Array α) {p q : Nat} (hpq : p ≠ q) (hp : p < b.size) (hq : q < b.size) :
    (greaterSwap less b p q).size = b.size ∧
    key (greaterSwap less b p q)[p]! ≤ key (greaterSwap less b p q)[q]! ∧
    key (greaterSwap less b p q)[p]! ≤ key b[q]! ∧
    ∀ k, k ≠ p → k ≠ q → (greaterSwap less b p q)[k]! = b[k]! := by
  have e : greaterSwap less b p q = (if key b[q]! < key b[p]! then arraySwap b p q else b) := by
    unfold greaterSwap; rw [hk]; simp only [decide_eq_true_eq]; rfl
  rw [e]
  by_cases h : key b[q]! < key b[p]!
  · rw [ite_eq_left h]
    refine ⟨by unfold arraySwap; exact Array.size_swapIfInBounds, ?_, ?_, ?_⟩
    · rw [arraySwap_get b hp hq, arraySwap_get b hp hq]; simp [Ne.symm hpq]; omega
    · rw [arraySwap_get b hp hq]; simp
    · intro k h1 h2; exact arraySwap_get_ne b p q k h1 h2
  · rw [ite_eq_right h]
    exact ⟨rfl, by omega, by omega, fun _ _ _ => rfl⟩

include hk in
/-- The first loop of the insertion sort moves a minimum of `[lo, top]` to `lo`. -/
theorem bubble_min (lo top : Nat) : ∀ (i : Nat) (b : Array α), lo ≤ i → i ≤ top → top < b.size →
    (∀ k, i ≤ k → k ≤ top → key b[i]! ≤ key b[k]!) →
    ∀ k, lo ≤ k → k ≤ top → key (insertionSortBubble less lo b i)[lo]! ≤ key (insertionSortBubble less lo b i)[k]! := by
  intro i
  induction i with
  | zero =>
    intro b h1 h2 h3 hm k hk1 hk2
    simp only [insertionSortBubble]
    have : lo = 0 := by omega
    subst this
    exact hm k hk1 hk2
  | succ i ih =>
    intro b h1 h2 h3 hm k hk1 hk2
    simp only [insertionSortBubble]
    split
    · obtain ⟨g1, g2, g3, g4⟩ := greaterSwap_facts less key hk b (p := i) (q := i + 1) (by omega) (by omega) (by omega)
      apply ih _ (by omega) (by omega) (by rw [g1]; omega) _ k hk1 hk2
      intro k' hk1' hk2'
      by_cases e : k' = i
      · subst e; exact Nat.le_refl _
      by_cases e' : k' = i + 1
      · subst e'; exact g2
      · rw [g4 k' e e']; exact Nat.le_trans g3 (hm k' (by omega) hk2')
    · have : lo = i + 1 := by omega
      subst this
      exact hm k hk1 hk2

include hk in
/-- The inner loop of the insertion sort inserts the element at `c` into the sorted rest of `[lo, i]`. -/
theorem sink_sorted (lo i : Nat) : ∀ (c : Nat) (b : Array α), lo ≤ c → c ≤ i → i < b.size →
    (∀ p q, lo ≤ p → p ≤ q → q ≤ i → p ≠ c → q ≠ c → key b[p]! ≤ key b[q]!) →
    (∀ q, c < q → q ≤ i → key b[c]! ≤ key b[q]!) →
    SortedOn key (insertionSortSink less lo b c) lo (i + 1) := by
  intro c
  induction c with
  | zero =>
    intro b h1 h2 h3 hA hB
    simp only [insertionSortSink]
    intro p q hp hpq hq
    by_cases e : p = 0
    · subst e
      by_cases e' : q = 0
      · subst e'; exact Nat.le_refl _
      · exact hB q (by omega) (by omega)
    · exact hA p q hp hpq (by omega) e (by omega)
  | succ j ih =>
    intro b h1 h2 h3 hA hB
    simp only [insertionSortSink, get_eq, swap_eq]
    split
    · split
      · rename_i hlt
        rw [hk] at hlt
        have hlt' : key b[j + 1]! < key b[j]! := by simpa using hlt
        have hg := arraySwap_get b (i := j) (j := j + 1) (by omega) (by omega)
        apply ih _ (by omega) (by omega) (by rw [size_arraySwap]; exact h3)
        · intro p q hp hpq hq e1 e2
          rw [hg p, hg q]
          simp only [e1, e2, ite_false]
          by_cases f1 : p = j + 1
          · subst f1
            by_cases f2 : q = j + 1
            · subst f2; simp
            · simp only [f2, ite_false, ite_true]; exact hA j q (by omega) (by omega) hq (by omega) f2
          · simp only [f1, ite_false]
            by_cases f2 : q = j + 1
            · subst f2; simp only [ite_true]; exact hA p j hp (by omega) (by omega) f1 (by omega)
            · simp only [f2, ite_false]; exact hA p q hp hpq hq f1 f2
        · intro q hq1 hq2
          rw [hg j, hg q]
          simp only [ite_true]
          by_cases f2 : q = j + 1
          · subst f2; simp; omega
          · simp only [show q ≠ j by omega, f2, ite_false]; exact hB q (by omega) hq2
      · rename_i hge
        rw [hk] at hge
        have hge' : key b[j]! ≤ key b[j + 1]! := by simp at hge; omega
        intro p q hp hpq hq
        by_cases e : p = j + 1
        · subst e
          by_cases e' : q = j + 1
          · subst e'; exact Nat.le_refl _
          · exact hB q (by omega) (by omega)
        · by_cases e' : q = j + 1
          · subst e'
            by_cases f : p = j
            · subst f; exact hge'
            · exact Nat.le_trans (hA p j hp (by omega) (by omega) e (by omega)) hge'
          · exact hA p q hp hpq (by omega) e e'
    · intro p q hp hpq hq
      by_cases e : p = j + 1
      · subst e
        by_cases e' : q = j + 1
        · subst e'; exact Nat.le_refl _
        · exact hB q (by omega) (by omega)
      · exact hA p q hp hpq (by omega) e (by omega)

include hk in
theorem loop_sorted (lo hi : Nat) (b : Array α) (i : Nat) (h1 : lo + 1 ≤ i) (h2 : i ≤ hi) (h3 : hi ≤ b.size)
    (hs : SortedOn key b lo i) : SortedOn key (insertionSortLoop less lo hi b i) lo hi := by
  rw [insertionSortLoop]
  split
  · rename_i hih
    have hsz : (insertionSortSink less lo b i).size = b.size :=
      insertionSortSink_pres (β := Array α) less (size_closed b lo i) lo (Nat.le_refl _) i b (Nat.le_refl _) rfl
    apply loop_sorted lo hi _ (i + 1) (by omega) (by omega) (by omega)
    apply sink_sorted less key hk lo i i b (by omega) (Nat.le_refl _) (by omega)
    · intro p q hp hpq hq e1 e2; exact hs p q hp hpq (by omega)
    · intro q hq1 hq2; omega
  · have : i = hi := by omega
    subst this; exact hs
termination_by hi - i

end Sorted

end SliceProof
open SliceProof

variable {α : Type} [Inhabited α]

/-- Sorting a slice keeps the size. -/
theorem sortArrayRange_size (less : α → α → Bool) (a : Array α) (lo hi : Nat) :
    (sortArrayRange less a lo hi).size = a.size := by
  by_cases h : hi ≤ lo
  · unfold sortArrayRange sortRange; simp [h]
  · exact sortRange_pres (β := Array α) less (size_closed a lo (hi - 1)) lo hi (Nat.le_refl _) (by omega) a rfl

/-- Sorting a slice keeps the array outside the slice. -/
theorem sortArrayRange_frame (less : α → α → Bool) (a : Array α) (lo hi : Nat) (hhi : hi ≤ a.size)
    (j : Nat) (hj : j < lo ∨ hi ≤ j) : (sortArrayRange less a lo hi)[j]! = a[j]! := by
  -- the bound is not needed: no swap touches a position outside the slice
  have _ := hhi
  by_cases h : hi ≤ lo
  · unfold sortArrayRange sortRange; simp [h]
  · exact (sortRange_pres (β := Array α) less (frame_closed a lo hi (by omega)) lo hi (Nat.le_refl _) (by omega) a
      ⟨rfl, fun _ _ => rfl⟩).2 j hj

/-- Sorting a slice permutes the slice. -/
theorem sortArrayRange_slice_perm (less : α → α → Bool) (a : Array α) (lo hi : Nat) (hhi : hi ≤ a.size) :
    ((sortArrayRange less a lo hi).extract lo hi).toList.Perm (a.extract lo hi).toList :=
  extract_perm_of_frame a _ lo hi (sortArrayRange_size less a lo hi)
    (fun j hj => sortArrayRange_frame less a lo hi hhi j hj) (sortArrayRange_perm less a lo hi)

/-- Sorting a slice with a comparison of keys sorts it by the key. -/
theorem sortArrayRange_sorted (less : α → α → Bool) (key : α → Nat)
    (hk : ∀ x y, less x y = decide (key x < key y)) (a : Array α) (lo hi : Nat) (hhi : hi ≤ a.size)
    (i j : Nat) (hi1 : lo ≤ i) (hij : i ≤ j) (hj : j < hi) :
    key (sortArrayRange less a lo hi)[i]! ≤ key (sortArrayRange less a lo hi)[j]! := by
  have hlh : ¬ hi ≤ lo := by omega
  unfold sortArrayRange sortRange insertionSort
  simp only [hlh, ite_false]
  have hs0 : (quickSort less a lo (hi - 1)).size = a.size :=
    quickSort_pres (β := Array α) less (size_closed a lo (hi - 1)) a lo (hi - 1) (Nat.le_refl _) (Nat.le_refl _) rfl
  generalize quickSort less a lo (hi - 1) = b0 at hs0
  have hs1 : (insertionSortBubble less lo b0 (hi - 1)).size = a.size :=
    insertionSortBubble_pres (β := Array α) less (size_closed a lo (hi - 1)) lo (Nat.le_refl _) _ b0
      (Nat.le_refl _) hs0
  have hmin := bubble_min less key hk lo (hi - 1) (hi - 1) b0 (by omega) (Nat.le_refl _) (by omega)
    (fun k h1 h2 => by have : k = hi - 1 := by omega
                       subst this; exact Nat.le_refl _)
  generalize insertionSortBubble less lo b0 (hi - 1) = b1 at hs1 hmin
  by_cases h2 : lo + 2 ≤ hi
  · exact loop_sorted less key hk lo hi b1 (lo + 2) (by omega) h2 (by omega)
      (fun p q hp hpq hq => by
        by_cases e : p = q
        · subst e; exact Nat.le_refl _
        · have : p = lo := by omega
          subst this; exact hmin q (by omega) (by omega)) i j hi1 hij hj
  · have : i = j := by omega
    subst this; exact Nat.le_refl _

end Sorting

namespace Radix

/-! ### Radix sort

The whole-array invariant `InvS` of `RadixNodup` is used on the extracted slice (`InvR.base`): reading the
slice at offset `lo` is reading the extracted slice (`countLoop_off`, `scatterLoop_off`), and the scatter back
into the slice writes only inside it (`scatterLoop_shift`, which uses that every destination slot is below
`n`). On top of it `InvR` records that the array is unchanged outside the slice and that after `p` passes the
current data is sorted by the low `p` bytes of the rank (`SortedK`): a scattered pass is a stable counting
sort by byte `p` (`sortedK_scatter`), and a skipped pass either has the same byte for all elements
(`sortedK_const`) or has non-decreasing bytes already (`sortedK_mono`). -/

namespace SliceProof
open NodupProof

/-! ### Digits and low bits of ranks -/

/-- The low `8 p` bits of a rank (the part of the rank sorted by the first `p` passes). -/
def low (p : Nat) (r : UInt64) : Nat := r.toNat % 2 ^ (8 * p)

theorem toNat_pass {p : Nat} (hp : p < 8) : (8 * p.toUInt64).toNat = 8 * p := by
  simp [UInt64.toNat_mul]; omega

theorem dig_pass {p : Nat} (hp : p < 8) (r : UInt64) :
    dig (8 * p.toUInt64) r = r.toNat / 2 ^ (8 * p) % 256 := by
  unfold dig
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, toNat_pass hp, Nat.mod_eq_of_lt (by omega : 8 * p < 64),
    Nat.shiftRight_eq_div_pow]
  have : (255 : UInt64).toNat = 2 ^ 8 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

theorem low_succ {p : Nat} (hp : p < 8) (r : UInt64) :
    low (p + 1) r = low p r + 2 ^ (8 * p) * dig (8 * p.toUInt64) r := by
  rw [dig_pass hp]; unfold low
  rw [show 8 * (p + 1) = 8 * p + 8 by omega, Nat.pow_add, Nat.mod_mul]

theorem low_lt (p : Nat) (r : UInt64) : low p r < 2 ^ (8 * p) := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem low_zero (r : UInt64) : low 0 r = 0 := by simp [low, Nat.mod_one]

theorem lex_lt {p : Nat} (hp : p < 8) {x y : UInt64} (h : dig (8 * p.toUInt64) x < dig (8 * p.toUInt64) y) :
    low (p + 1) x < low (p + 1) y := by
  rw [low_succ hp, low_succ hp]
  have h1 := low_lt p x
  have h2 : 2 ^ (8 * p) * dig (8 * p.toUInt64) x + 2 ^ (8 * p) ≤ 2 ^ (8 * p) * dig (8 * p.toUInt64) y := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
  omega

theorem lex_le {p : Nat} (hp : p < 8) {x y : UInt64} (h : dig (8 * p.toUInt64) x = dig (8 * p.toUInt64) y)
    (hl : low p x ≤ low p y) : low (p + 1) x ≤ low (p + 1) y := by
  rw [low_succ hp, low_succ hp, h]; omega

/-- Masking the byte at `i` and shifting it down gives the digit. -/
theorem mask_dig (i r : UInt64) (hi : i.toNat ≤ 56) : ((r &&& (255 <<< i)) >>> i).toNat = dig i r := by
  unfold dig
  apply Nat.eq_of_testBit_eq
  intro j
  have h255 : (255 : UInt64).toNat = 2 ^ 8 - 1 := rfl
  simp only [UInt64.toNat_shiftRight, UInt64.toNat_and, UInt64.toNat_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, h255, Nat.testBit_two_pow_sub_one,
    Nat.mod_eq_of_lt (show i.toNat < 64 by omega)]
  by_cases hj : j < 8
  · have e : i.toNat + j - i.toNat = j := by omega
    simp [e, hj, show i.toNat + j < 64 by omega]
  · simp [hj]

/-- If `lower` and `upper` agree on the byte at `i`, every rank bitwise between them has that byte. -/
theorem dig_const {lower upper r i : UInt64} (hi : i.toNat ≤ 56) (h1 : BSub lower r) (h2 : BSub r upper)
    (he : (lower &&& (255 <<< i)) = (upper &&& (255 <<< i))) : dig i r = dig i lower := by
  have e : dig i lower = dig i upper := by
    rw [← mask_dig i lower hi, ← mask_dig i upper hi, he]
  have := h1.dig_le i
  have := h2.dig_le i
  omega

section
variable {α : Type} [Inhabited α]

/-- `c` is sorted by the low `8 p` bits of the rank. -/
def SortedK (rank : α → UInt64) (p : Nat) (c : Array α) : Prop :=
  ∀ j1 j2, j1 ≤ j2 → j2 < c.size → low p (rank c[j1]!) ≤ low p (rank c[j2]!)

theorem sortedK_zero (rank : α → UInt64) (c : Array α) : SortedK rank 0 c := by
  intro j1 j2 _ _; simp [low_zero]

theorem sortedK_const (rank : α → UInt64) {p : Nat} (hp : p < 8) (c : Array α) (d : Nat)
    (hd : ∀ x ∈ c.toList, dig (8 * p.toUInt64) (rank x) = d) (hs : SortedK rank p c) : SortedK rank (p + 1) c := by
  intro j1 j2 h12 h2
  apply lex_le hp _ (hs j1 j2 h12 h2)
  rw [hd _ (getElem!_mem_toList c (by omega)), hd _ (getElem!_mem_toList c h2)]

theorem sortedK_mono (rank : α → UInt64) {p : Nat} (hp : p < 8) (c : Array α)
    (hd : ∀ j1 j2, j1 ≤ j2 → j2 < c.size → dig (8 * p.toUInt64) (rank c[j1]!) ≤ dig (8 * p.toUInt64) (rank c[j2]!))
    (hs : SortedK rank p c) : SortedK rank (p + 1) c := by
  intro j1 j2 h12 h2
  rcases Nat.lt_or_eq_of_le (hd j1 j2 h12 h2) with h | h
  · exact Nat.le_of_lt (lex_lt hp h)
  · exact lex_le hp h (hs j1 j2 h12 h2)

omit [Inhabited α] in
theorem pos_surj (n : Nat) (pos : Nat → Nat) (hb : ∀ j, j < n → pos j < n)
    (hinj : ∀ j1 j2, j1 < n → j2 < n → pos j1 = pos j2 → j1 = j2) :
    ∀ q, q < n → ∃ j, j < n ∧ pos j = q := by
  intro q hq
  apply Classical.byContradiction
  intro hn
  have hnd : ((List.range n).map pos).Nodup := by
    apply List.pairwise_map.2
    exact List.nodup_range.imp_of_mem (fun ha hb' hne heq =>
      hne (hinj _ _ (List.mem_range.1 ha) (List.mem_range.1 hb') heq))
  have hsub : (List.range n).map pos ⊆ (List.range n).erase q := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have hj' := List.mem_range.1 hj
    have hxq : pos j ≠ q := fun e => hn ⟨j, hj', e⟩
    exact (List.mem_erase_of_ne hxq).2 (List.mem_range.2 (hb j hj'))
  have := hnd.length_le_of_subset hsub
  rw [List.length_erase_of_mem (List.mem_range.2 hq)] at this
  simp at this; omega

/-- A stable counting-sort pass by the digit at `8 p` extends the order by `p` bytes to `p + 1` bytes. -/
theorem sortedK_scatter (rank : α → UInt64) {p : Nat} (hp : p < 8) (src dst : Array α)
    (hd : dst.size = src.size)
    (hpl : ∀ j, j < src.size → dst[posOf src (fun x => dig (8 * p.toUInt64) (rank x)) j]! = src[j]!)
    (hs : SortedK rank p src) : SortedK rank (p + 1) dst := by
  intro q1 q2 h12 h2
  have hsurj := pos_surj src.size (posOf src (fun x => dig (8 * p.toUInt64) (rank x)))
    (fun j hj => posOf_lt src _ hj) (fun j1 j2 h1 h2 h => posOf_inj src _ h1 h2 h)
  obtain ⟨j1, hj1, e1⟩ := hsurj q1 (by omega)
  obtain ⟨j2, hj2, e2⟩ := hsurj q2 (by omega)
  rw [← e1, ← e2, hpl j1 hj1, hpl j2 hj2]
  rcases Nat.lt_trichotomy (dig (8 * p.toUInt64) (rank src[j1]!)) (dig (8 * p.toUInt64) (rank src[j2]!))
    with h | h | h
  · exact Nat.le_of_lt (lex_lt hp h)
  · rcases Nat.lt_trichotomy j1 j2 with h' | h' | h'
    · exact lex_le hp h (hs j1 j2 (Nat.le_of_lt h') hj2)
    · subst h'; exact Nat.le_refl _
    · have := posOf_strict src (fun x => dig (8 * p.toUInt64) (rank x)) hj2 (Or.inr ⟨h.symm, h'⟩)
      omega
  · have := posOf_strict src (fun x => dig (8 * p.toUInt64) (rank x)) hj2 (Or.inl h)
    omega

end

/-! ### The loops on a slice -/

section
variable {α : Type} [Inhabited α]

theorem get_extract (a : Array α) {lo n k : Nat} (h : lo + n ≤ a.size) (hk : k < n) :
    (a.extract lo (lo + n))[k]! = a[lo + k]! := by
  rw [getElem!_pos _ k (by simp; omega), Array.getElem_extract, getElem!_pos a (lo + k) (by omega)]

theorem countLoop_off (rank : α → UInt64) (a : Array α) (lo n : Nat) (h : lo + n ≤ a.size) (i : UInt64)
    (b : Bool) : ∀ k count sorted last lower upper,
    countLoop rank a lo n i b k count sorted last lower upper =
      countLoop rank (a.extract lo (lo + n)) 0 n i b k count sorted last lower upper := by
  intro k count sorted last lower upper
  fun_induction countLoop rank a lo n i b k count sorted last lower upper with
  | case1 k count sorted last lower upper hk r lower' upper' m unsorted last' count' ih =>
    rw [ih]
    conv => rhs; rw [countLoop]
    have hg : RadixBuf.get (a.extract lo (lo + n)) (0 + k) = RadixBuf.get a (lo + k) := by
      show (a.extract lo (lo + n))[0 + k]! = a[lo + k]!
      rw [Nat.zero_add]; exact get_extract a h hk
    simp only [hk, ↓reduceIte, hg]
    rfl
  | case2 k count sorted last lower upper hk =>
    rw [countLoop]; simp [hk]

/-- If the counting loop reports `sorted`, the digits of the data are non-decreasing. -/
theorem countLoop_sorted (rank : α → UInt64) (src : Array α) (n : Nat) (i : UInt64) (b : Bool) :
    ∀ k count sorted last lower upper,
    (countLoop rank src 0 n i b k count sorted last lower upper).sorted = true →
    sorted = true ∧ (∀ j, k ≤ j → j < n → last.toNat ≤ dig i (rank src[j]!)) ∧
    ∀ j1 j2, k ≤ j1 → j1 ≤ j2 → j2 < n → dig i (rank src[j1]!) ≤ dig i (rank src[j2]!) := by
  intro k count sorted last lower upper
  fun_induction countLoop rank src 0 n i b k count sorted last lower upper with
  | case1 k count sorted last lower upper hk r lower' upper' m unsorted last' count' ih =>
    intro hres
    obtain ⟨h1, h2, h3⟩ := ih hres
    have hr : r = rank src[k]! := by simp [r, RadixBuf.get]
    have hm : m.toNat = dig i (rank src[k]!) := by simp [m, hr, dig]
    have hs : sorted = true := by simp at h1; exact h1.1
    have hu : unsorted = false := by simp at h1; simp [h1.2]
    have hlm : last.toNat ≤ m.toNat := by
      simp only [unsorted, hs, Bool.true_and, decide_eq_false_iff_not] at hu
      exact Nat.le_of_not_lt (fun h => hu (UInt64.lt_iff_toNat_lt.2 h))
    have hl' : last' = m := by simp [last', hu]
    rw [hl'] at h2
    refine ⟨hs, fun j hj1 hj2 => ?_, fun j1 j2 hj1 hj12 hj2 => ?_⟩
    · by_cases e : j = k
      · subst e; omega
      · have := h2 j (by omega) hj2; omega
    · by_cases e : j1 = k
      · subst e
        by_cases e' : j2 = j1
        · subst e'; exact Nat.le_refl _
        · have := h2 j2 (by omega) hj2; omega
      · exact h3 j1 j2 (by omega) hj12 hj2
  | case2 k count sorted last lower upper hk =>
    intro hres
    exact ⟨hres, fun j h1 h2 => by omega, fun j1 j2 h1 _ h2 => by omega⟩

theorem scatterLoop_off (rank : α → UInt64) (a : Array α) (lo n : Nat) (h : lo + n ≤ a.size) (doff : Nat)
    (i : UInt64) : ∀ (dst : Array α) k count,
    scatterLoop rank a lo dst doff n i k count = scatterLoop rank (a.extract lo (lo + n)) 0 dst doff n i k count := by
  intro dst k count
  fun_induction scatterLoop rank a lo dst doff n i k count with
  | case1 dst k count hk x m p count' ih =>
    rw [ih]
    conv => rhs; rw [scatterLoop]
    have hg : RadixBuf.get (a.extract lo (lo + n)) (0 + k) = RadixBuf.get a (lo + k) := by
      show (a.extract lo (lo + n))[0 + k]! = a[lo + k]!
      rw [Nat.zero_add]; exact get_extract a h hk
    simp only [hk, ↓reduceIte, hg]
    rfl
  | case2 dst k count hk =>
    rw [scatterLoop]; simp [hk]

theorem extract_set! (D : Array α) {lo n p : Nat} (h : lo + n ≤ D.size) (hp : p < n) (x : α) :
    (D.set! (lo + p) x).extract lo (lo + n) = (D.extract lo (lo + n)).set! p x := by
  apply Array.ext
  · simp only [Array.size_extract, Array.size_set!]
  · intro k h1 h2
    have hk : k < n := by simp only [Array.size_extract, Array.size_set!] at h1; omega
    rw [← getElem!_pos _ k h1, ← getElem!_pos _ k h2, get_extract _ (by simp; omega) hk, getElem!_set!_eq,
      getElem!_set!_eq, get_extract _ h hk]
    simp only [Array.size_extract]
    by_cases e : p = k
    · subst e
      rw [ite_eq_left ⟨rfl, by omega⟩, ite_eq_left ⟨rfl, by omega⟩]
    · have e' : ¬ (lo + p = lo + k) := by omega
      simp only [e, e', false_and, ite_false]

/-- The scatter into the slice `[lo, lo + n)` of `D` is the scatter into the extracted slice. -/
theorem scatterLoop_shift (rank : α → UInt64) (src : Array α) (n : Nat) (hn : n = src.size) (i : UInt64)
    (lo : Nat) : ∀ (D : Array α) k count, count.size = 256 → ScatInv rank i src k count → lo + n ≤ D.size →
    (scatterLoop rank src 0 D lo n i k count).2 = (scatterLoop rank src 0 (D.extract lo (lo + n)) 0 n i k count).2 ∧
    (scatterLoop rank src 0 D lo n i k count).1.extract lo (lo + n) =
      (scatterLoop rank src 0 (D.extract lo (lo + n)) 0 n i k count).1 ∧
    (scatterLoop rank src 0 D lo n i k count).1.size = D.size ∧
    ∀ q, (q < lo ∨ lo + n ≤ q) → (scatterLoop rank src 0 D lo n i k count).1[q]! = D[q]! := by
  intro D k count
  fun_induction scatterLoop rank src 0 D lo n i k count with
  | case1 dst k count hk x m p count' ih =>
    intro hc hinv hD
    have hx : x = src[k]! := by simp [x, RadixBuf.get]
    have hp : p = posOf src (fun x => dig i (rank x)) k := by
      show count[dig i (rank x)]! = _; rw [hx]; exact hinv.pos (by omega)
    have hpn : p < n := by rw [hp, hn]; exact posOf_lt src _ (by omega)
    have hc' : count'.size = 256 := by simp [count', hc]
    have hinv' : ScatInv rank i src (k + 1) count' := by
      show ScatInv rank i src (k + 1) (count.set! (dig i (rank x)) (count[dig i (rank x)]! + 1))
      rw [hx]; exact hinv.step (by omega) hc
    have hD1 : lo + n ≤ (RadixBuf.set dst (lo + p) x).size := by
      show lo + n ≤ (dst.set! (lo + p) x).size; simp only [Array.size_set!]; omega
    obtain ⟨i1, i2, i3, i4⟩ := ih hc' hinv' hD1
    have he : RadixBuf.set (dst.extract lo (lo + n)) (0 + p) x = (RadixBuf.set dst (lo + p) x).extract lo (lo + n) := by
      show (dst.extract lo (lo + n)).set! (0 + p) x = (dst.set! (lo + p) x).extract lo (lo + n)
      rw [Nat.zero_add, extract_set! dst (by omega) hpn]
    have hR : scatterLoop rank src 0 (dst.extract lo (lo + n)) 0 n i k count =
        scatterLoop rank src 0 ((RadixBuf.set dst (lo + p) x).extract lo (lo + n)) 0 n i (k + 1) count' := by
      rw [scatterLoop]; simp only [hk, ↓reduceIte]; rw [← he]
    rw [hR]
    refine ⟨i1, i2, ?_, ?_⟩
    · rw [i3]; show (dst.set! (lo + p) x).size = dst.size; simp only [Array.size_set!]
    · intro q hq
      rw [i4 q hq]
      show (dst.set! (lo + p) x)[q]! = dst[q]!
      exact Array.getElem!_set!_ne _ _ _ _ (by omega)
  | case2 dst k count hk =>
    intro _ _ _
    rw [scatterLoop]; simp [hk]

omit [Inhabited α] in
/-- The prefix sums of the counts of `src` give the scatter invariant. -/
theorem scat_init (rank : α → UInt64) (i : UInt64) (src : Array α) (c : Array Nat) (hc : c.size = 256)
    (ml mu : Nat) (hml : ml < 256) (hmu : mu < 256)
    (hrange : ∀ x ∈ src.toList, ml ≤ dig i (rank x) ∧ dig i (rank x) ≤ mu)
    (hcnt : ∀ d : Nat, c[d]! = src.toList.countP (fun x => decide (dig i (rank x) = d))) :
    (prefixF ml (mu + 1) c 0).1.size = 256 ∧ ScatInv rank i src 0 (prefixF ml (mu + 1) c 0).1 := by
  have h0 : (0 : Nat) = src.toList.countP (fun x => decide (dig i (rank x) < ml)) := by
    symm; apply List.countP_eq_zero.2
    intro x hx; have := (hrange x hx).1; simp; omega
  obtain ⟨hp1, hp2⟩ := prefixF_spec (fun d => src.toList.countP (fun x => decide (dig i (rank x) < d)))
    (fun d => src.toList.countP (fun x => decide (dig i (rank x) = d)))
    (fun d => countP_lt_succ _ _ d) ml (mu + 1) c (fun d _ => hcnt d) (by omega) (by omega)
  rw [← h0] at hp1 hp2
  refine ⟨by rw [hp1, hc], ?_⟩
  intro x hx
  rw [hp2, ite_eq_left (by have := hrange x hx; omega)]
  simp

theorem copyLoop_shift (src : Array α) (lo n : Nat) : ∀ (dst : Array α) k, lo + n ≤ dst.size →
    (copyLoop src 0 dst lo n k).size = dst.size ∧
    (∀ q, (∀ j, k ≤ j → j < n → q ≠ lo + j) → (copyLoop src 0 dst lo n k)[q]! = dst[q]!) ∧
    ∀ j, k ≤ j → j < n → (copyLoop src 0 dst lo n k)[lo + j]! = src[j]! := by
  intro dst k
  fun_induction copyLoop src 0 dst lo n k with
  | case1 dst k hk ih =>
    intro hD
    have hD1 : lo + n ≤ (RadixBuf.set dst (lo + k) (RadixBuf.get src (0 + k))).size := by
      show lo + n ≤ (dst.set! (lo + k) _).size; simp only [Array.size_set!]; omega
    obtain ⟨i1, i2, i3⟩ := ih hD1
    refine ⟨?_, fun q hq => ?_, fun j hj1 hj2 => ?_⟩
    · rw [i1]; show (dst.set! (lo + k) _).size = dst.size; simp only [Array.size_set!]
    · rw [i2 q (fun j h1 h2 => hq j (by omega) h2)]
      show (dst.set! (lo + k) _)[q]! = dst[q]!
      exact Array.getElem!_set!_ne _ _ _ _ (fun e => hq k (Nat.le_refl _) hk e.symm)
    · by_cases e : j = k
      · subst e
        rw [i2 (lo + j) (fun j' h1 _ => by omega)]
        show (dst.set! (lo + j) (src[0 + j]!))[lo + j]! = src[j]!
        rw [Nat.zero_add, Array.getElem!_set!_self _ _ _ (by omega)]
      · exact i3 j (by omega) hj2
  | case2 dst k hk =>
    intro _
    exact ⟨rfl, fun _ _ => rfl, fun j h1 h2 => by omega⟩

end

/-! ### Loop invariant on the slice -/

section
variable {α : Type} [Inhabited α]

/-- Loop invariant of the passes of `radixSortCore` on the slice `[lo, lo + n)` of `a0` after `p` passes:
the whole-array invariant `InvS` holds for the slice, the array is unchanged outside the slice and the current
data is sorted by the low `p` bytes. -/
structure InvR (rank : α → UInt64) (a0 : Array α) (lo n p : Nat) (a t : Array α) (allocated inA : Bool)
    (count : Array Nat) (mlower mupper : UInt64) (bounded : Bool) (upper lower : UInt64) : Prop where
  base : InvS rank (a0.extract lo (lo + n)) (a.extract lo (lo + n)) t allocated inA count mlower mupper bounded
    upper lower
  sa : a.size = a0.size
  fr : ∀ q, (q < lo ∨ lo + n ≤ q) → a[q]! = a0[q]!
  srt : p ≤ 8 → SortedK rank p (if inA = true then a.extract lo (lo + n) else t)

variable {rank : α → UInt64} {a0 a t : Array α} {lo n p : Nat} {allocated inA : Bool} {count : Array Nat}
  {mlower mupper : UInt64} {bounded : Bool} {upper lower : UInt64}

omit [Inhabited α] in
theorem size_extract_n (b : Array α) (hhi : lo + n ≤ b.size) : (b.extract lo (lo + n)).size = n := by
  simp; omega

theorem pass_toNat {p : Nat} (hp : p < 8) : (8 * p.toUInt64).toNat ≤ 56 := by
  rw [toNat_pass hp]; omega

/-- A pass skipped because its byte is the same in `lower` and `upper`. -/
theorem invR_skip (h : InvR rank a0 lo n p a t allocated inA count mlower mupper bounded upper lower)
    (hb : bounded = true)
    (he : (lower &&& (255 <<< (8 * p.toUInt64))) = (upper &&& (255 <<< (8 * p.toUInt64)))) :
    InvR rank a0 lo n (p + 1) a t allocated inA count mlower mupper bounded upper lower where
  base := h.base
  sa := h.sa
  fr := h.fr
  srt := fun hp8 => by
    have hp : p < 8 := by omega
    refine sortedK_const rank hp _ (dig (8 * p.toUInt64) lower) (fun x hx => ?_) (h.srt (by omega))
    have hb' := h.base.bnd hb x (h.base.perm.mem_iff.1 hx)
    exact dig_const (pass_toNat hp) hb'.1 hb'.2 he

/-- A counted pass that does not scatter. -/
theorem invR_noscatter (h : InvR rank a0 lo n p a t allocated inA count mlower mupper bounded upper lower)
    {cur : Array α} {res : CountResult} (pc : CountOK rank (a0.extract lo (lo + n)) (8 * p.toUInt64) cur res)
    (hcur : (if inA = true then a.extract lo (lo + n) else t) = cur)
    (hs : p < 8 → SortedK rank p cur → SortedK rank (p + 1) cur) (b' : Bool) :
    InvR rank a0 lo n (p + 1) a t allocated inA res.count (res.lower >>> (8 * p.toUInt64) &&& 255)
      (res.upper >>> (8 * p.toUInt64) &&& 255) b' res.upper res.lower where
  base := inv_noscatter h.base pc
  sa := h.sa
  fr := h.fr
  srt := fun hp8 => by
    rw [hcur]; exact hs (by omega) (hcur ▸ h.srt (by omega))

/-- The first counted pass is skipped if its byte is the same in the new `lower` and `upper`. -/
theorem sorted_of_const {cur : Array α} {res : CountResult}
    (pc : CountOK rank (a0.extract lo (lo + n)) (8 * p.toUInt64) cur res)
    (he : (res.lower &&& (255 <<< (8 * p.toUInt64))) = (res.upper &&& (255 <<< (8 * p.toUInt64)))) :
    p < 8 → SortedK rank p cur → SortedK rank (p + 1) cur := by
  intro hp hs
  refine sortedK_const rank hp _ (dig (8 * p.toUInt64) res.lower) (fun x hx => ?_) hs
  have hb' := pc.bnd x (pc.perm.mem_iff.1 hx)
  exact dig_const (pass_toNat hp) hb'.1 hb'.2 he

/-- A pass is skipped after counting if the digits are already non-decreasing. -/
theorem sorted_of_flag {cur : Array α} {b : Bool} {c : Array Nat} {l u : UInt64} (hsz : cur.size = n)
    (hsorted : (countLoop rank cur 0 n (8 * p.toUInt64) b 0 c true 0 l u).sorted = true) :
    p < 8 → SortedK rank p cur → SortedK rank (p + 1) cur := by
  intro hp hs
  obtain ⟨-, -, h3⟩ := countLoop_sorted rank cur n (8 * p.toUInt64) b 0 c true 0 l u hsorted
  exact sortedK_mono rank hp cur (fun j1 j2 h12 h2 => h3 j1 j2 (Nat.zero_le _) h12 (by omega)) hs

/-- Placement of a counted and scattered pass from `src` into a buffer of the same size. -/
theorem scatter_sorted {src dst : Array α} {res : CountResult}
    (pc : CountOK rank (a0.extract lo (lo + n)) (8 * p.toUInt64) src res) (hn : n = src.size)
    (hd : dst.size = src.size) :
    p < 8 → SortedK rank p src → SortedK rank (p + 1)
      (scatterLoop rank src 0 dst 0 n (8 * p.toUInt64) 0
        (prefixF (res.lower >>> (8 * p.toUInt64) &&& 255).toNat
          ((res.upper >>> (8 * p.toUInt64) &&& 255).toNat + 1) res.count 0).1).1 := by
  intro hp hs
  obtain ⟨c1, c2⟩ := scat_init rank (8 * p.toUInt64) src res.count pc.csize _ _ (dig_lt _ _) (dig_lt _ _)
    pc.range pc.cnt
  refine sortedK_scatter rank hp src _ (by rw [scatterLoop_size]; exact hd) (fun j hj => ?_) hs
  exact scatterLoop_place rank src n hn _ dst 0 _ c1 c2 hd j (Nat.zero_le _) (by omega)

/-- A scattered pass from the slice of `a` into the temporary `ts`. -/
theorem invR_scatA (h : InvR rank a0 lo n p a t allocated inA count mlower mupper bounded upper lower)
    (hhi : lo + n ≤ a0.size) {cur : Array α} {res : CountResult}
    (pc : CountOK rank (a0.extract lo (lo + n)) (8 * p.toUInt64) cur res)
    (hcur : (if inA = true then a.extract lo (lo + n) else t) = cur) (hinA : inA = true)
    (ts : Array α) (hts : ts.size = n) (alloc' : Bool) (ha' : alloc' = true) (b' : Bool) :
    InvR rank a0 lo n (p + 1) a
      (scatterLoop rank a lo ts 0 n (8 * p.toUInt64) 0
        (prefixF (res.lower >>> (8 * p.toUInt64) &&& 255).toNat
          ((res.upper >>> (8 * p.toUInt64) &&& 255).toNat + 1) res.count 0).1).1
      alloc' (!inA)
      (scatterLoop rank a lo ts 0 n (8 * p.toUInt64) 0
        (prefixF (res.lower >>> (8 * p.toUInt64) &&& 255).toNat
          ((res.upper >>> (8 * p.toUInt64) &&& 255).toNat + 1) res.count 0).1).2
      (res.lower >>> (8 * p.toUInt64) &&& 255) (res.upper >>> (8 * p.toUInt64) &&& 255) b' res.upper res.lower := by
  have hsa : lo + n ≤ a.size := by rw [h.sa]; exact hhi
  have hn0 := size_extract_n a0 hhi
  rw [scatterLoop_off rank a lo n hsa]
  have hc2 : a.extract lo (lo + n) = cur := by simpa [hinA] using hcur
  exact {
    base := inv_scatterA h.base pc hcur hinA ts (by rw [hts, hn0]) alloc' ha' n hn0.symm
    sa := h.sa
    fr := h.fr
    srt := fun hp8 => by
      simp only [hinA, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [hc2]
      have hs := h.srt (by omega)
      simp only [hinA, ite_true, hc2] at hs
      exact scatter_sorted pc (by rw [← hc2, size_extract_n a hsa]) (by rw [hts, ← hc2, size_extract_n a hsa])
        (by omega) hs }

/-- A scattered pass from the temporary `t` back into the slice of `a`. -/
theorem invR_scatB (h : InvR rank a0 lo n p a t allocated inA count mlower mupper bounded upper lower)
    (hhi : lo + n ≤ a0.size) {cur : Array α} {res : CountResult}
    (pc : CountOK rank (a0.extract lo (lo + n)) (8 * p.toUInt64) cur res)
    (hcur : (if inA = true then a.extract lo (lo + n) else t) = cur) (hinA : inA = false) (b' : Bool) :
    InvR rank a0 lo n (p + 1)
      (scatterLoop rank t 0 a lo n (8 * p.toUInt64) 0
        (prefixF (res.lower >>> (8 * p.toUInt64) &&& 255).toNat
          ((res.upper >>> (8 * p.toUInt64) &&& 255).toNat + 1) res.count 0).1).1
      t allocated (!inA)
      (scatterLoop rank t 0 a lo n (8 * p.toUInt64) 0
        (prefixF (res.lower >>> (8 * p.toUInt64) &&& 255).toNat
          ((res.upper >>> (8 * p.toUInt64) &&& 255).toNat + 1) res.count 0).1).2
      (res.lower >>> (8 * p.toUInt64) &&& 255) (res.upper >>> (8 * p.toUInt64) &&& 255) b' res.upper res.lower := by
  have hsa : lo + n ≤ a.size := by rw [h.sa]; exact hhi
  have hn0 := size_extract_n a0 hhi
  have hc2 : t = cur := by simpa [hinA] using hcur
  have hts : t.size = n := by rw [h.base.st (h.base.al hinA), hn0]
  obtain ⟨c1, c2⟩ := scat_init rank (8 * p.toUInt64) t res.count pc.csize
    (res.lower >>> (8 * p.toUInt64) &&& 255).toNat (res.upper >>> (8 * p.toUInt64) &&& 255).toNat
    (dig_lt _ _) (dig_lt _ _) (hc2 ▸ pc.range) (hc2 ▸ pc.cnt)
  obtain ⟨e1, e2, e3, e4⟩ := scatterLoop_shift rank t n hts.symm (8 * p.toUInt64) lo a 0 _ c1 c2 hsa
  have hb := inv_scatterB (b' := b') h.base pc hcur hinA n hn0.symm
  rw [← e1, ← e2] at hb
  exact {
    base := hb
    sa := by rw [e3, h.sa]
    fr := fun q hq => by rw [e4 q hq, h.fr q hq]
    srt := fun hp8 => by
      simp only [hinA, Bool.not_false, ite_true]
      rw [e2]
      have hs := h.srt (by omega)
      simp only [hinA, Bool.false_eq_true, ite_false] at hs
      exact scatter_sorted (hc2 ▸ pc) hts.symm (by rw [size_extract_n a hsa, hts]) (by omega) hs }

end

/-! ### The pass loop -/

theorem forIn_list_idx {σ : Type} (s k : Nat) (init : σ) (f : Nat → σ → Id (ForInStep σ)) (I : Nat → σ → Prop)
    (h0 : I s init)
    (hf : ∀ p st, s ≤ p → p < s + k → I p st → ∃ st', f p st = ForInStep.yield st' ∧ I (p + 1) st') :
    I (s + k) (forIn (List.range' s k) init f) := by
  induction k generalizing s init with
  | zero => exact h0
  | succ k ih =>
    rw [List.range'_succ, List.forIn_cons]
    obtain ⟨st', e, h1⟩ := hf s init (Nat.le_refl _) (by omega) h0
    rw [e]
    have := ih (s + 1) st' h1 (fun p st h1 h2 h3 => hf p st (by omega) (by omega) h3)
    rw [show s + (k + 1) = s + 1 + k by omega]
    exact this

theorem forIn_range_idx {σ : Type} (m : Nat) (init : σ) (f : Nat → σ → Id (ForInStep σ)) (I : Nat → σ → Prop)
    (h0 : I 0 init) (hf : ∀ p st, p < m → I p st → ∃ st', f p st = ForInStep.yield st' ∧ I (p + 1) st') :
    I m (forIn (m := Id) [:m] init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have := forIn_list_idx 0 m init f I h0 (fun p st _ h2 h3 => hf p st (by omega) h3)
  simpa [Std.Legacy.Range.size] using this

section
variable {α : Type} [Inhabited α]

/-- State of the pass loop of `radixSortCore`. -/
abbrev St (α : Type) := Array α × Array α × Bool × Bool × Array Nat × UInt64 × UInt64 × Bool × UInt64 × UInt64

/-- `InvR` on the state tuple of the pass loop. -/
def InvRT (rank : α → UInt64) (a0 : Array α) (lo n p : Nat) (st : St α) : Prop :=
  InvR rank a0 lo n p st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.1
    st.2.2.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.2.2

/-- Specification of `radixSortCore` on a slice (kept opaque while unfolding `radixSortCore`). -/
def RSpec (rank : α → UInt64) (a0 : Array α) (lo hi P : Nat) (r : Array α) : Prop :=
  r.size = a0.size ∧ (∀ q, (q < lo ∨ hi ≤ q) → r[q]! = a0[q]!) ∧
    (r.extract lo hi).toList.Perm (a0.extract lo hi).toList ∧ (P ≤ 8 → SortedK rank P (r.extract lo hi))

theorem extract_eq_of_get (r t : Array α) (lo n : Nat) (hr : lo + n ≤ r.size) (ht : t.size = n)
    (h : ∀ j, j < n → r[lo + j]! = t[j]!) : r.extract lo (lo + n) = t := by
  apply Array.ext
  · simp; omega
  · intro j h1 h2
    rw [← getElem!_pos _ j h1, ← getElem!_pos t j h2, get_extract r hr (by omega), h j (by omega)]

theorem countLoop_ite' (rank : α → UInt64) (c : Bool) (a t : Array α) (lo n : Nat) (h : lo + n ≤ a.size)
    (i : UInt64) (b : Bool) (cnt : Array Nat) (l u : UInt64) :
    (if c = true then countLoop rank a lo n i b 0 cnt true 0 l u else countLoop rank t 0 n i b 0 cnt true 0 l u) =
      countLoop rank (if c = true then a.extract lo (lo + n) else t) 0 n i b 0 cnt true 0 l u := by
  cases c
  · rfl
  · exact countLoop_off rank a lo n h i b 0 cnt true 0 l u

theorem copyLoop_size_any (src : Array α) (soff doff n : Nat) :
    ∀ (dst : Array α) k, (copyLoop src soff dst doff n k).size = dst.size := by
  intro dst k
  fun_induction copyLoop src soff dst doff n k with
  | case1 dst k hk ih => rw [ih]; exact Array.size_set! _ _ _
  | case2 => rfl

/-- `r` has the size of `a0` (kept opaque while unfolding `radixSortCore`). -/
def SizeIs (a0 r : Array α) : Prop := r.size = a0.size

/-- `radixSortCore` keeps the size, without any assumption on the slice. -/
theorem radixSortCore_sizeIs (bits : Nat) (rank : α → UInt64) (a0 : Array α) (lo hi : Nat) :
    SizeIs a0 (radixSortCore bits rank a0 lo hi) := by
  unfold radixSortCore
  simp only [Id.run]
  split
  · rfl
  · refine bind_inv' _ _ (fun s : St α => s.1.size = a0.size) _ ?_ ?_
    · refine forIn_range_inv' (σ := St α) (I := fun s : St α => s.1.size = a0.size) _ _ _ rfl ?_
      intro pass ⟨a, t, allocated, inA, count, mlower, mupper, bounded, upper, lower⟩ hst
      dsimp only at hst
      simp only [idbind', idpure', forIn_reset, forIn_prefix]
      repeat' split
      all_goals first
        | exact hst
        | exact (scatterLoop_size rank _ _ _ _ _ _ _ _).trans hst
    · intro ⟨a, t, allocated, inA, count, mlower, mupper, bounded, upper, lower⟩ hy
      dsimp only at hy
      split
      · exact (copyLoop_size_any _ _ _ _ _ _).trans hy
      · exact hy

theorem radixSortCore_spec (bits : Nat) (rank : α → UInt64) (a0 : Array α) (lo hi : Nat) (hhi : hi ≤ a0.size) :
    RSpec rank a0 lo hi (bits / 8) (radixSortCore bits rank a0 lo hi) := by
  unfold radixSortCore
  simp only [Id.run]
  split
  · rename_i hn
    refine ⟨rfl, fun _ _ => rfl, List.Perm.refl _, fun _ => ?_⟩
    intro j1 j2 h12 h2
    have : j1 = j2 := by simp at h2; omega
    subst this; exact Nat.le_refl _
  · rename_i hn
    obtain ⟨n, rfl⟩ : ∃ n, hi = lo + n := ⟨hi - lo, by omega⟩
    simp only [Nat.add_sub_cancel_left]
    refine bind_inv' _ _ (InvRT rank a0 lo n (bits / 8)) _ ?_ ?_
    · refine forIn_range_idx (σ := St α) (bits / 8) _ _ (InvRT rank a0 lo n) ?_ ?_
      · exact { base := inv_init rank (a0.extract lo (lo + n)) _, sa := rfl, fr := fun _ _ => rfl,
                srt := fun _ => sortedK_zero rank _ }
      · intro pass ⟨a, t, allocated, inA, count, mlower, mupper, bounded, upper, lower⟩ hpass hst
        dsimp only [InvRT] at hst
        simp only [idbind', idpure', forIn_reset, forIn_prefix]
        have hsa : lo + n ≤ a.size := by rw [hst.sa]; exact hhi
        rw [countLoop_ite' rank inA a t lo n hsa]
        have pc := post_count hst.base (8 * pass.toUInt64)
        rw [size_extract_n a0 hhi, Nat.sub_zero] at pc
        have hcs : (if inA = true then a.extract lo (lo + n) else t).size = n := by
          rw [pc.size, size_extract_n a0 hhi]
        generalize hcur : (if inA = true then a.extract lo (lo + n) else t) = cur at pc hcs ⊢
        generalize hres : countLoop rank cur 0 n (8 * pass.toUInt64) bounded 0
          (resetF mlower.toNat (mupper.toNat + 1) count) true 0 lower upper = res at pc ⊢
        have hext : (RadixBuf.copySlice a lo (lo + n)).size = n := size_extract_n a hsa
        split
        · rename_i hsk
          simp only [Bool.and_eq_true, beq_iff_eq] at hsk
          exact ⟨_, rfl, invR_skip hst hsk.1 hsk.2⟩
        split
        · split
          · rename_i he
            simp only [beq_iff_eq] at he
            exact ⟨_, rfl, invR_noscatter hst pc hcur (sorted_of_const pc he) true⟩
          split
          · rename_i hso
            exact ⟨_, rfl, invR_noscatter hst pc hcur (sorted_of_flag hcs (hres ▸ hso)) true⟩
          split
          · rename_i hal
            split
            · rename_i hinA
              exact ⟨_, rfl, invR_scatA hst hhi pc hcur hinA _ hext true rfl true⟩
            · rename_i hinA
              exact absurd (hst.base.al (by simpa using hinA)) (by simpa using hal)
          · rename_i hal
            have hal' : allocated = true := by simpa using hal
            split
            · rename_i hinA
              exact ⟨_, rfl, invR_scatA hst hhi pc hcur hinA t (by rw [hst.base.st hal', size_extract_n a0 hhi])
                allocated hal' true⟩
            · rename_i hinA
              exact ⟨_, rfl, invR_scatB hst hhi pc hcur (by simpa using hinA) true⟩
        · split
          · rename_i hso
            exact ⟨_, rfl, invR_noscatter hst pc hcur (sorted_of_flag hcs (hres ▸ hso)) bounded⟩
          split
          · rename_i hal
            split
            · rename_i hinA
              exact ⟨_, rfl, invR_scatA hst hhi pc hcur hinA _ hext true rfl bounded⟩
            · rename_i hinA
              exact absurd (hst.base.al (by simpa using hinA)) (by simpa using hal)
          · rename_i hal
            have hal' : allocated = true := by simpa using hal
            split
            · rename_i hinA
              exact ⟨_, rfl, invR_scatA hst hhi pc hcur hinA t (by rw [hst.base.st hal', size_extract_n a0 hhi])
                allocated hal' bounded⟩
            · rename_i hinA
              exact ⟨_, rfl, invR_scatB hst hhi pc hcur (by simpa using hinA) bounded⟩
    · intro ⟨a, t, allocated, inA, count, mlower, mupper, bounded, upper, lower⟩ hy
      dsimp only [InvRT] at hy
      have hsa : lo + n ≤ a.size := by rw [hy.sa]; exact hhi
      have hp := hy.base.perm
      have hs := hy.srt
      split
      · rename_i hinA
        have hinA' : inA = false := by simpa using hinA
        simp only [hinA', Bool.false_eq_true, ite_false] at hp hs
        have hts : t.size = n := by rw [hy.base.st (hy.base.al hinA'), size_extract_n a0 hhi]
        obtain ⟨c1, c2, c3⟩ := copyLoop_shift t lo n a 0 hsa
        have he : (copyLoop t 0 a lo n 0).extract lo (lo + n) = t :=
          extract_eq_of_get _ t lo n (by rw [c1]; exact hsa) hts (fun j hj => c3 j (Nat.zero_le _) hj)
        show RSpec rank a0 lo (lo + n) (bits / 8) (copyLoop t 0 a lo n 0)
        refine ⟨c1.trans hy.sa, fun q hq => ?_, ?_, ?_⟩
        · rw [c2 q (fun j _ h2 => by omega), hy.fr q hq]
        · rw [he]; exact hp
        · rw [he]; exact hs
      · rename_i hinA
        have hinA' : inA = true := by simpa using hinA
        simp only [hinA', ite_true] at hp hs
        show RSpec rank a0 lo (lo + n) (bits / 8) a
        exact ⟨hy.sa, hy.fr, hp, hs⟩

end

end SliceProof

open SliceProof

variable {α : Type} [Inhabited α]

/-- Radix sorting a slice keeps the size. -/
theorem radixSortCore_size (bits : Nat) (rank : α → UInt64) (a : Array α) (lo hi : Nat) :
    (radixSortCore bits rank a lo hi).size = a.size :=
  radixSortCore_sizeIs bits rank a lo hi

/-- Radix sorting a slice keeps the array outside the slice. -/
theorem radixSortCore_frame (bits : Nat) (rank : α → UInt64) (a : Array α) (lo hi : Nat) (hhi : hi ≤ a.size)
    (j : Nat) (hj : j < lo ∨ hi ≤ j) : (radixSortCore bits rank a lo hi)[j]! = a[j]! :=
  (radixSortCore_spec bits rank a lo hi hhi).2.1 j hj

/-- Radix sorting a slice permutes the slice. -/
theorem radixSortCore_slice_perm (bits : Nat) (rank : α → UInt64) (a : Array α) (lo hi : Nat)
    (hhi : hi ≤ a.size) :
    ((radixSortCore bits rank a lo hi).extract lo hi).toList.Perm (a.extract lo hi).toList :=
  (radixSortCore_spec bits rank a lo hi hhi).2.2.1

/-- Radix sorting a slice sorts it by the rank (32-bit ranks below `2 ^ 32`). -/
theorem radixSortCore_sorted (bits : Nat) (hb : bits = 32 ∨ bits = 64) (rank : α → UInt64)
    (hr : bits = 32 → ∀ x, (rank x).toNat < 2 ^ 32) (a : Array α) (lo hi : Nat) (hhi : hi ≤ a.size)
    (i j : Nat) (hi1 : lo ≤ i) (hij : i ≤ j) (hj : j < hi) :
    (rank (radixSortCore bits rank a lo hi)[i]!).toNat ≤ (rank (radixSortCore bits rank a lo hi)[j]!).toNat := by
  obtain ⟨h1, -, -, h4⟩ := radixSortCore_spec bits rank a lo hi hhi
  have hs := h4 (by rcases hb with rfl | rfl <;> decide)
  generalize radixSortCore bits rank a lo hi = r at h1 hs
  obtain ⟨n, rfl⟩ : ∃ n, hi = lo + n := ⟨hi - lo, by omega⟩
  have hrs : lo + n ≤ r.size := by omega
  have e := hs (i - lo) (j - lo) (by omega) (by rw [size_extract_n r hrs]; omega)
  rw [get_extract r hrs (by omega), get_extract r hrs (by omega), Nat.add_sub_cancel' hi1,
    Nat.add_sub_cancel' (by omega : lo ≤ j)] at e
  have hlow : ∀ x : α, low (bits / 8) (rank x) = (rank x).toNat := by
    intro x
    unfold low
    apply Nat.mod_eq_of_lt
    rcases hb with rfl | rfl
    · exact hr rfl x
    · exact UInt64.toNat_lt _
  rw [hlow, hlow] at e
  exact e

end Radix
end LeanKissat
