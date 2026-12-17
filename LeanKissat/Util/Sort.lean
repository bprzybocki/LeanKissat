import LeanKissat.Util.U32Vec

/-
Port of Kissat's generic sorting macros (`sort.h`): `SORT`, `SORT_STACK`,
`QUICK_SORT`, `PARTITION`, `INSERTION_SORT`, `GREATER_SWAP`.

The algorithm is written once over an abstract swappable buffer (`SwapBuf`) and
instantiated for `Array α` and `U32Vec`. Every function sorts the half-open slice
`[lo, hi)` of the buffer (C: `SORT (TYPE, hi - lo, A + lo, LESS)`), which covers
both `SORT_STACK` (whole stack) and `SORT` on sub-ranges such as clause literals
stored inside the arena.

Faithfulness: the same comparisons are performed in the same order as C and the
resulting permutation (including the placement of equal elements) is identical.
Values of `less` on a pair not compared by C are never requested. The quick sort takes
the irreflexivity of `less` (`Irrefl`, erased), which all Kissat comparators have.

C's explicit `SORTER` stack is replaced by recursion (`quickSort` calls itself on the
smaller part first, then on the larger part); this is exactly the order in which the
C loop processes the parts (LIFO stack ⇒ depth-first, smaller part first), and the
parts are disjoint anyway, so the result is identical. Termination is by the size of
the range (`r - l`).

The upward scan of `PARTITION` has no bound, as in C: the pivot stays at `A[R]` during
the partition and stops the scan (`scanUp` takes this sentinel as an erased argument).
The only place where the Lean code adds a guard that C does not have is the scan of
`INSERTION_SORT`, which in C relies on the minimum moved to the front as a sentinel.
For irreflexive comparators the sentinel stops the scan before the guard is reached,
so the guard never changes behaviour.
-/
namespace LeanKissat
namespace Sorting

/-- Abstract mutable buffer supporting reads (with a default when out of bounds) and
  swaps; `toList` is the abstract content, used to state the permutation theorem. -/
class SwapBuf (β : Type) (α : outParam Type) where
  get : β → Nat → α
  swap : β → Nat → Nat → β
  toList : β → List α
  swap_perm : ∀ b i j, (toList (swap b i j)).Perm (toList b)
  get_swap_ne : ∀ b i j k, k ≠ i → k ≠ j → get (swap b i j) k = get b k

/-- Swap two elements of an array (no-op if out of bounds). -/
@[inline] def arraySwap {α : Type} (a : Array α) (i j : Nat) : Array α := a.swapIfInBounds i j

theorem arraySwap_perm {α : Type} (a : Array α) (i j : Nat) : (arraySwap a i j).toList.Perm a.toList := by
  unfold arraySwap
  rw [Array.swapIfInBounds_def]
  split
  · split
    · exact Array.perm_iff_toList_perm.mp (Array.swap_perm ..)
    · exact .refl _
  · exact .refl _

theorem arraySwap_get {α : Type} [Inhabited α] (b : Array α) {i j : Nat} (hi : i < b.size)
    (hj : j < b.size) (k : Nat) :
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

theorem arraySwap_get_ne {α : Type} [Inhabited α] (b : Array α) (i j k : Nat) (hi : k ≠ i) (hj : k ≠ j) :
    (arraySwap b i j)[k]! = b[k]! := by
  by_cases h1 : i < b.size
  · by_cases h2 : j < b.size
    · rw [arraySwap_get b h1 h2]; simp [hi, hj]
    · unfold arraySwap; simp only [Array.swapIfInBounds_def, h1, h2, ↓reduceDIte]
  · unfold arraySwap; simp only [Array.swapIfInBounds_def, h1, ↓reduceDIte]

instance {α : Type} [Inhabited α] : SwapBuf (Array α) α where
  get a i := a[i]!
  swap := arraySwap
  toList a := a.toList
  swap_perm := arraySwap_perm
  get_swap_ne := arraySwap_get_ne

/-- Swap two elements of a `U32Vec` (no-op if out of bounds). -/
@[inline] def u32Swap (v : U32Vec) (i j : Nat) : U32Vec :=
  if hi : i < v.size then
    if hj : j < v.size then
      let x := v[i]
      let y := v[j]
      (v.set i y hi).set j x (by simpa using hj)
    else v
  else v

theorem U32Vec.toArray_spec (a : U32Vec) : a.toArray.size = a.size ∧
    ∀ i (h : i < a.size) (h' : i < a.toArray.size), a.toArray[i] = a[i] := by
  unfold U32Vec.toArray
  simp

@[simp] theorem U32Vec.getElem_toArray (a : U32Vec) (i : Nat) (h : i < a.toArray.size) :
    a.toArray[i] = a[i]'(by rw [(U32Vec.toArray_spec a).1] at h; exact h) :=
  (U32Vec.toArray_spec a).2 i _ h

theorem U32Vec.toArray_swap (v : U32Vec) (i j : Nat) (hi : i < v.size) (hj : j < v.size) :
    (u32Swap v i j).toArray =
      v.toArray.swap i j (by rw [(U32Vec.toArray_spec v).1]; exact hi)
        (by rw [(U32Vec.toArray_spec v).1]; exact hj) := by
  have hs := (U32Vec.toArray_spec v)
  have hs' := (U32Vec.toArray_spec (u32Swap v i j))
  have hsz : (u32Swap v i j).size = v.size := by simp [u32Swap, hi, hj]
  apply Array.ext
  · simp [hs.1, hs'.1, hsz]
  · intro k h1 h2
    have hk : k < v.size := by rw [hs'.1, hsz] at h1; exact h1
    rw [hs'.2 k (by rw [hsz]; exact hk) h1, Array.getElem_swap]
    have heq : u32Swap v i j = (v.set i v[j] hi).set j v[i] (by simpa using hj) := by
      simp [u32Swap, hi, hj]
    simp only [heq, U32Vec.getElem_set, U32Vec.getElem_toArray]
    by_cases e1 : k = i <;> by_cases e2 : k = j
    · subst e1; subst e2; simp
    · subst e1
      have e2' : ¬ j = k := fun h => e2 h.symm
      simp only [e2', ite_false, ite_true]; exact (U32Vec.getElem_set _ _ _ _ _ _).trans (ite_eq_left rfl)
    · subst e2; simp [e1]
    · have e1' : ¬ i = k := fun h => e1 h.symm
      have e2' : ¬ j = k := fun h => e2 h.symm
      simp only [e1, e2, e2', ite_false]; exact (U32Vec.getElem_set _ _ _ _ _ _).trans (ite_eq_right e1')

theorem u32Swap_perm (v : U32Vec) (i j : Nat) : (u32Swap v i j).toList.Perm v.toList := by
  by_cases hi : i < v.size
  · by_cases hj : j < v.size
    · simp only [U32Vec.toList]
      rw [U32Vec.toArray_swap v i j hi hj]
      exact Array.perm_iff_toList_perm.mp (Array.swap_perm ..)
    · simp [u32Swap, hi, hj]
  · simp [u32Swap, hi]

theorem u32Swap_get_ne (v : U32Vec) (i j k : Nat) (hi : k ≠ i) (hj : k ≠ j) :
    (u32Swap v i j).get! k = v.get! k := by
  unfold u32Swap
  split
  · split
    · dsimp only
      unfold U32Vec.get!
      by_cases hk : k < v.size
      · rw [dite_eq_left (by simpa using hk), dite_eq_left hk]
        rw [U32Vec.getElem_set, ite_eq_right (fun e => hj e.symm)]
        exact (U32Vec.getElem_set _ _ _ _ _ _).trans (ite_eq_right (fun e => hi e.symm))
      · rw [dite_eq_right (by simpa using hk), dite_eq_right hk]
    · rfl
  · rfl

instance : SwapBuf U32Vec UInt32 where
  get v i := v.get! i
  swap := u32Swap
  toList v := v.toList
  swap_perm := u32Swap_perm
  get_swap_ne := u32Swap_get_ne

/-- `QUICK_SORT_LIMIT` (sort.h). -/
def QUICK_SORT_LIMIT : Nat := 10

variable {β α : Type} [SwapBuf β α]
open SwapBuf

/-- Port of `GREATER_SWAP` (sort.h): swap `A[p]` and `A[q]` if `LESS (A[q], A[p])`. -/
@[specialize] def greaterSwap (less : α → α → Bool) (b : β) (p q : Nat) : β :=
  if less (get b q) (get b p) then swap b p q else b

/-- `less` is irreflexive (erased argument of the quick sort). -/
abbrev Irrefl (less : α → α → Bool) : Prop := ∀ x, less x x = false

/-- Upward scan of `PARTITION` (sort.h): `while (LESS (A[++I], PIVOT));`, called with
  the already incremented `k`. Returns the first `k' ≥ k` with `!LESS (A[k'], PIVOT)`.
  The position `bound ≥ k` is a sentinel (erased: `!LESS (A[bound], PIVOT)`; in `PARTITION`
  it holds the pivot), so the scan stops at the latest there. -/
@[specialize] def scanUp (less : α → α → Bool) (b : β) (pivot : α) (bound k : Nat)
    (h : k ≤ bound ∧ less (get b bound) pivot = false) : {k' : Nat // k ≤ k'} :=
  if hl : less (get b k) pivot then
    have hk : k < bound := by
      have : k ≠ bound := fun e => by rw [e, h.2] at hl; exact Bool.false_ne_true hl
      omega
    let ⟨k', hk'⟩ := scanUp less b pivot bound (k + 1) ⟨hk, h.2⟩
    ⟨k', by omega⟩
  else ⟨k, Nat.le_refl _⟩
termination_by bound - k

/-- Downward scan of `PARTITION` (sort.h):
  `while (LESS (PIVOT, A[--J])) if (J == L) break;`, called with the already
  decremented `j`, which stays at least `L` (`lp ≤ j`, erased). -/
@[specialize] def scanDown (less : α → α → Bool) (b : β) (pivot : α) (lp j : Nat) (h : lp ≤ j) :
    {k : Nat // lp ≤ k ∧ k ≤ j} :=
  if less pivot (get b j) then
    if hj : j = lp then ⟨j, h, Nat.le_refl _⟩
    else
      let ⟨k, hk⟩ := scanDown less b pivot lp (j - 1) (by omega)
      ⟨k, hk.1, by omega⟩
  else ⟨j, h, Nat.le_refl _⟩
termination_by j - lp

/-- `scanUp` stops at its sentinel at the latest. -/
theorem scanUp_le (less : α → α → Bool) (b : β) (pivot : α) (bound k : Nat)
    (h : k ≤ bound ∧ less (get b bound) pivot = false) : (scanUp less b pivot bound k h).1 ≤ bound := by
  fun_induction scanUp less b pivot bound k h with
  | case1 k h hl hk k' hk' hr ih => rw [hr] at ih; exact ih
  | case2 k h => exact h.1

/-- The `for (;;)` loop of `PARTITION` (sort.h). `i`, `j` are the values of
  `I_QUICK_SORT` and `J_PARTITION` before `++`/`--`; `lp` is `L_PARTITION`, with
  `lp ≤ i + 1` and `lp < j` (erased; `J_PARTITION` stays above `L_PARTITION`). The position
  `bound ≥ j > i` (`R` of `PARTITION`) holds the pivot and is never swapped, so it stops every
  upward scan (`hs`, erased). Returns the final buffer and `I_QUICK_SORT`. -/
@[specialize] def partitionLoop (less : α → α → Bool) (pivot : α) (lp bound : Nat) (b : β)
    (i j : Nat) (h : lp ≤ i + 1 ∧ lp < j) (hs : i < j ∧ j ≤ bound ∧ less (get b bound) pivot = false) :
    β × Nat :=
  let r1 := scanUp less b pivot bound (i + 1) ⟨by omega, hs.2.2⟩
  let r2 := scanDown less b pivot lp (j - 1) (by omega)
  if hr : r1.1 ≥ r2.1 then (b, r1.1)
  else partitionLoop less pivot lp bound (swap b r1.1 r2.1) r1.1 r2.1
    (by have := r1.2; omega)
    ⟨by omega, by have := r2.2; omega,
      by rw [get_swap_ne b _ _ _ (by have := r2.2; omega) (by have := r2.2; omega)]; exact hs.2.2⟩
termination_by j - i
decreasing_by have := r1.2; have := r2.2; simp only [r1, r2] at *; omega

/-- The result of `partitionLoop` lies in `[i + 1, bound]`. -/
theorem partitionLoop_range (less : α → α → Bool) (pivot : α) (lp bound : Nat) (b : β) (i j : Nat)
    (h : lp ≤ i + 1 ∧ lp < j) (hs : i < j ∧ j ≤ bound ∧ less (get b bound) pivot = false) :
    i + 1 ≤ (partitionLoop less pivot lp bound b i j h hs).2 ∧
      (partitionLoop less pivot lp bound b i j h hs).2 ≤ bound := by
  rw [partitionLoop]; dsimp only
  have h1 := (scanUp less b pivot bound (i + 1) ⟨by omega, hs.2.2⟩).2
  have h2 := (scanDown less b pivot lp (j - 1) (by omega)).2
  have h3 := scanUp_le less b pivot bound (i + 1) ⟨by omega, hs.2.2⟩
  split
  · exact ⟨h1, h3⟩
  · rename_i hr
    have := partitionLoop_range less pivot lp bound
      (swap b (scanUp less b pivot bound (i + 1) ⟨by omega, hs.2.2⟩).1
        (scanDown less b pivot lp (j - 1) (by omega)).1)
      (scanUp less b pivot bound (i + 1) ⟨by omega, hs.2.2⟩).1 (scanDown less b pivot lp (j - 1) (by omega)).1
      (by omega) ⟨by omega, by omega, by rw [get_swap_ne b _ _ _ (by omega) (by omega)]; exact hs.2.2⟩
    omega
termination_by j - i
decreasing_by
  have := (scanUp less b pivot bound (i + 1) ⟨by omega, hs.2.2⟩).2
  have := (scanDown less b pivot lp (j - 1) (by omega)).2
  omega

/-- One iteration of the `for (;;)` loop of `QUICK_SORT` (sort.h) on `[l, r]`
  (`r - l > QUICK_SORT_LIMIT`): median-of-three, `PARTITION (TYPE, L + 1, R - 1, A,
  LESS)` and the final pivot swap. Returns the buffer and `I_QUICK_SORT`. -/
@[specialize] def quickSortStep (less : α → α → Bool) (hirr : Irrefl less) (b : β) (l r : Nat)
    (h : l + 2 < r) : β × Nat :=
  let m := l + (r - l) / 2
  let b := swap b m (r - 1)
  let b := greaterSwap less b l (r - 1)
  let b := greaterSwap less b l r
  let b := greaterSwap less b (r - 1) r
  let pivot := get b (r - 1)
  let p := partitionLoop less pivot (l + 1) (r - 1) b l (r - 1) (by omega)
    ⟨by omega, Nat.le_refl _, hirr pivot⟩
  (swap p.1 p.2 (r - 1), p.2)

/-- `L < I <= R` after an iteration of `QUICK_SORT` (C asserts it). -/
theorem quickSortStep_range (less : α → α → Bool) (hirr : Irrefl less) (b : β) (l r : Nat)
    (h : l + 2 < r) :
    l + 1 ≤ (quickSortStep less hirr b l r h).2 ∧ (quickSortStep less hirr b l r h).2 ≤ r := by
  unfold quickSortStep; dsimp only
  exact ⟨(partitionLoop_range less _ (l + 1) (r - 1) _ l (r - 1) _ _).1,
    Nat.le_trans (partitionLoop_range less _ (l + 1) (r - 1) _ l (r - 1) _ _).2 (Nat.sub_le r 1)⟩

/-- Port of `QUICK_SORT` (sort.h) on the inclusive range `[l, r]`; ranges of at most
  `QUICK_SORT_LIMIT + 1` elements are left for insertion sort. -/
@[specialize] def quickSort (less : α → α → Bool) (hirr : Irrefl less) (b : β) (l r : Nat) : β :=
  if hlr : r - l ≤ QUICK_SORT_LIMIT then b
  else
    have h2 : l + 2 < r := by unfold QUICK_SORT_LIMIT at hlr; omega
    match hs : quickSortStep less hirr b l r h2 with
    | (b', i) =>
      -- `L < I <= R` (`quickSortStep_range`)
      have hi : l < i ∧ i ≤ r := by
        have := quickSortStep_range less hirr b l r h2; rw [hs] at this; exact ⟨by omega, this.2⟩
      if i - l < r - i then
        let b' := quickSort less hirr b' l (i - 1)
        quickSort less hirr b' (i + 1) r
      else
        let b' := quickSort less hirr b' (i + 1) r
        quickSort less hirr b' l (i - 1)
termination_by r - l
decreasing_by all_goals omega

/-- First loop of `INSERTION_SORT` (sort.h): for `I = R` down to `L + 1`,
  `GREATER_SWAP (A[I - 1], A[I])` (moves a minimum to the front as sentinel). -/
@[specialize] def insertionSortBubble (less : α → α → Bool) (lo : Nat) (b : β) : Nat → β
  | i + 1 =>
    if lo < i + 1 then insertionSortBubble less lo (greaterSwap less b i (i + 1)) i
    else b
  | 0 => b

/-- Inner `while` loop of `INSERTION_SORT` (sort.h). The C code moves the pivot
  down by shifting; here the pivot is swapped down, which performs the same
  comparisons (`LESS (PIVOT, A[J - 1])`, the pivot being at `A[J]`) and yields the
  same array. The guard `lo < j` is never reached thanks to the sentinel. -/
@[specialize] def insertionSortSink (less : α → α → Bool) (lo : Nat) (b : β) : Nat → β
  | j + 1 =>
    if lo < j + 1 then
      if less (get b (j + 1)) (get b j) then insertionSortSink less lo (swap b j (j + 1)) j
      else b
    else b
  | 0 => b

/-- Second loop of `INSERTION_SORT` (sort.h): `for (I = L + 2; I <= R; I++)`. -/
@[specialize] def insertionSortLoop (less : α → α → Bool) (lo hi : Nat) (b : β) (i : Nat) : β :=
  if i < hi then insertionSortLoop less lo hi (insertionSortSink less lo b i) (i + 1)
  else b
termination_by hi - i

/-- Port of `INSERTION_SORT` (sort.h) on the slice `[lo, hi)` (`hi > lo`). -/
@[inline] def insertionSort (less : α → α → Bool) (b : β) (lo hi : Nat) : β :=
  let b := insertionSortBubble less lo b (hi - 1)
  insertionSortLoop less lo hi b (lo + 2)

/-- Port of `SORT (TYPE, hi - lo, A + lo, LESS)` (sort.h) on the slice `[lo, hi)`.
  `SORT_STACK` is `sortRange less b 0 size` (it skips sizes `≤ 1`, as does `SORT`
  in effect). -/
@[specialize] def sortRange (less : α → α → Bool) (hirr : Irrefl less) (b : β) (lo hi : Nat) : β :=
  if hi ≤ lo then b
  else
    let b := quickSort less hirr b lo (hi - 1)
    insertionSort less b lo hi

/-! ### Entry points -/

/-- `SORT_STACK (TYPE, S, LESS)` for an `Array`. -/
@[inline] def sortArray [Inhabited α] (less : α → α → Bool) (hirr : Irrefl less) (a : Array α) :
    Array α :=
  if a.size ≤ 1 then a else sortRange less hirr a 0 a.size

/-- `SORT (TYPE, hi - lo, A + lo, LESS)` for a slice of an `Array`. -/
@[inline] def sortArrayRange [Inhabited α] (less : α → α → Bool) (hirr : Irrefl less) (a : Array α)
    (lo hi : Nat) : Array α :=
  sortRange less hirr a lo hi

/-- `SORT_STACK (unsigned, S, LESS)` for a `U32Vec`. -/
@[inline] def sortU32 (less : UInt32 → UInt32 → Bool) (hirr : Irrefl less) (v : U32Vec) : U32Vec :=
  if v.size ≤ 1 then v else sortRange less hirr v 0 v.size

/-- `SORT (unsigned, hi - lo, A + lo, LESS)` for a slice of a `U32Vec` (e.g. clause
  literals inside the arena). -/
@[inline] def sortU32Range (less : UInt32 → UInt32 → Bool) (hirr : Irrefl less) (v : U32Vec)
    (lo hi : Nat) : U32Vec :=
  sortRange less hirr v lo hi

/-- `INSERTION_SORT (TYPE, N, A, LESS)` alone (used by `profile.c`) for an `Array`. -/
@[inline] def insertionSortArray [Inhabited α] (less : α → α → Bool) (a : Array α) : Array α :=
  if a.size = 0 then a else insertionSort less a 0 a.size

/-! ### Permutation proofs -/

section Perm
variable (less : α → α → Bool)

local notation "L" => (SwapBuf.toList : β → List α)

theorem greaterSwap_perm (b : β) (p q : Nat) : (L (greaterSwap less b p q)).Perm (L b) := by
  unfold greaterSwap; split
  · exact swap_perm ..
  · exact .refl _

theorem partitionLoop_perm (pivot : α) (lp bound : Nat) (b : β) (i j : Nat) (h : lp ≤ i + 1 ∧ lp < j)
    (hs : i < j ∧ j ≤ bound ∧ less (get b bound) pivot = false) :
    (L (partitionLoop less pivot lp bound b i j h hs).1).Perm (L b) := by
  rw [partitionLoop]; dsimp only
  split
  · exact .refl _
  · rename_i hr
    exact (partitionLoop_perm pivot lp bound _ _ _ _ _).trans (swap_perm ..)
termination_by j - i
decreasing_by
  have := (scanUp less b pivot bound (i + 1) ⟨by omega, hs.2.2⟩).2
  have := (scanDown less b pivot lp (j - 1) (by omega)).2
  omega

variable (hirr : Irrefl less)

theorem quickSortStep_perm (b : β) (l r : Nat) (h : l + 2 < r) :
    (L (quickSortStep less hirr b l r h).1).Perm (L b) := by
  unfold quickSortStep
  exact (swap_perm ..).trans <| (partitionLoop_perm ..).trans <| (greaterSwap_perm ..).trans <|
    (greaterSwap_perm ..).trans <| (greaterSwap_perm ..).trans (swap_perm ..)

theorem quickSort_perm (b : β) (l r : Nat) : (L (quickSort less hirr b l r)).Perm (L b) := by
  rw [quickSort]
  split
  · exact .refl _
  · rename_i hlr
    dsimp only
    have h2 : l + 2 < r := by unfold QUICK_SORT_LIMIT at hlr; omega
    have hs := quickSortStep_perm less hirr b l r h2
    have hi := quickSortStep_range less hirr b l r h2
    generalize quickSortStep less hirr b l r _ = q at hs hi ⊢
    split
    · exact (quickSort_perm _ _ _).trans ((quickSort_perm _ _ _).trans hs)
    · exact (quickSort_perm _ _ _).trans ((quickSort_perm _ _ _).trans hs)
termination_by r - l
decreasing_by all_goals omega

theorem insertionSortBubble_perm (lo : Nat) (b : β) (i : Nat) :
    (L (insertionSortBubble less lo b i)).Perm (L b) := by
  induction i generalizing b with
  | zero => simp [insertionSortBubble]
  | succ i ih =>
    simp only [insertionSortBubble]
    split
    · exact (ih _).trans (greaterSwap_perm ..)
    · exact .refl _

theorem insertionSortSink_perm (lo : Nat) (b : β) (j : Nat) :
    (L (insertionSortSink less lo b j)).Perm (L b) := by
  induction j generalizing b with
  | zero => simp [insertionSortSink]
  | succ j ih =>
    simp only [insertionSortSink]
    split
    · split
      · exact (ih _).trans (swap_perm ..)
      · exact .refl _
    · exact .refl _

theorem insertionSortLoop_perm (lo hi : Nat) (b : β) (i : Nat) :
    (L (insertionSortLoop less lo hi b i)).Perm (L b) := by
  rw [insertionSortLoop]
  split
  · exact (insertionSortLoop_perm lo hi _ _).trans (insertionSortSink_perm ..)
  · exact .refl _
termination_by hi - i

theorem insertionSort_perm (b : β) (lo hi : Nat) :
    (L (insertionSort less b lo hi)).Perm (L b) :=
  (insertionSortLoop_perm ..).trans (insertionSortBubble_perm ..)

theorem sortRange_perm (b : β) (lo hi : Nat) : (L (sortRange less hirr b lo hi)).Perm (L b) := by
  unfold sortRange
  split
  · exact .refl _
  · exact (insertionSort_perm ..).trans (quickSort_perm ..)

end Perm

/-- `sortArray` returns a permutation of its input. -/
theorem sortArray_perm [Inhabited α] (less : α → α → Bool) (hirr : Irrefl less) (a : Array α) :
    (sortArray less hirr a).toList.Perm a.toList := by
  unfold sortArray; split
  · exact .refl _
  · exact sortRange_perm (β := Array α) less hirr a 0 a.size

theorem sortArrayRange_perm [Inhabited α] (less : α → α → Bool) (hirr : Irrefl less) (a : Array α)
    (lo hi : Nat) : (sortArrayRange less hirr a lo hi).toList.Perm a.toList :=
  sortRange_perm (β := Array α) less hirr a lo hi

theorem insertionSortArray_perm [Inhabited α] (less : α → α → Bool) (a : Array α) :
    (insertionSortArray less a).toList.Perm a.toList := by
  unfold insertionSortArray; split
  · exact .refl _
  · exact insertionSort_perm (β := Array α) less a 0 a.size

/-- `sortU32` returns a permutation of its input. -/
theorem sortU32_perm (less : UInt32 → UInt32 → Bool) (hirr : Irrefl less) (v : U32Vec) :
    (sortU32 less hirr v).toList.Perm v.toList := by
  unfold sortU32; split
  · exact .refl _
  · exact sortRange_perm (β := U32Vec) less hirr v 0 v.size

theorem sortU32Range_perm (less : UInt32 → UInt32 → Bool) (hirr : Irrefl less) (v : U32Vec)
    (lo hi : Nat) : (sortU32Range less hirr v lo hi).toList.Perm v.toList :=
  sortRange_perm (β := U32Vec) less hirr v lo hi


end Sorting
end LeanKissat
