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
Values of `less` on a pair not compared by C are never requested.

C's explicit `SORTER` stack is replaced by recursion (`quickSort` calls itself on the
smaller part first, then on the larger part); this is exactly the order in which the
C loop processes the parts (LIFO stack ⇒ depth-first, smaller part first), and the
parts are disjoint anyway, so the result is identical. Termination is by the size of
the range (`r - l`).

No scan has a bound that C does not have. The upward scan of `PARTITION` is stopped by the
pivot, which stays at `A[R]` during the partition (`scanUp` takes this sentinel as an erased
argument; the quick sort takes the irreflexivity of `less`, `Irrefl`). The inner loop of
`INSERTION_SORT` has no test of the start of the range either: after its first loop every
position has a smaller-or-equal element below it in the range (`Wit`), which stops the inner
loop. The step `GREATER_SWAP (A[I - 1], A[I])` leaves at `I - 1` an element that `A[I]` is not
less than (if it swaps, because `less` is asymmetric), and the later steps of both loops only
permute the elements below the positions still to be inserted. So the sort takes, erased, that
`less` is asymmetric on the sorted values (`AsymmOn`; transitivity is not needed) and that the
range is in bounds (`hi ≤ size`). The proofs about the callers use models that also test the
start of the range and take no certificates; `Proofs/SortModel.lean` shows that the code
computes them (`sortRange_eqG`).
-/
namespace LeanKissat
namespace Sorting

/-- Abstract mutable buffer supporting reads (with a default when out of bounds) and
  swaps; `toList` is the abstract content, used to state the permutation theorem; `size`
  bounds the positions where a swap exchanges the elements. -/
class SwapBuf (β : Type) (α : outParam Type) where
  get : β → Nat → α
  swap : β → Nat → Nat → β
  toList : β → List α
  size : β → Nat
  swap_perm : ∀ b i j, (toList (swap b i j)).Perm (toList b)
  get_swap_ne : ∀ b i j k, k ≠ i → k ≠ j → get (swap b i j) k = get b k
  size_swap : ∀ b i j, size (swap b i j) = size b
  get_swap_left : ∀ b i j, i < size b → j < size b → get (swap b i j) i = get b j
  get_swap_right : ∀ b i j, i < size b → j < size b → get (swap b i j) j = get b i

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

theorem size_arraySwap {α : Type} (b : Array α) (i j : Nat) : (arraySwap b i j).size = b.size := by
  unfold arraySwap; exact Array.size_swapIfInBounds

instance {α : Type} [Inhabited α] : SwapBuf (Array α) α where
  get a i := a[i]!
  swap := arraySwap
  toList a := a.toList
  size a := a.size
  swap_perm := arraySwap_perm
  get_swap_ne := arraySwap_get_ne
  size_swap := size_arraySwap
  get_swap_left b i j hi hj := by
    show (arraySwap b i j)[i]! = b[j]!
    rw [arraySwap_get b hi hj]; simp
  get_swap_right b i j hi hj := by
    show (arraySwap b i j)[j]! = b[i]!
    rw [arraySwap_get b hi hj]
    by_cases e : j = i
    · rw [e]; simp
    · simp [e]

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

theorem size_u32Swap (v : U32Vec) (i j : Nat) : (u32Swap v i j).size = v.size := by
  unfold u32Swap
  split
  · split
    · simp
    · rfl
  · rfl

/-- Reading a `U32Vec` after a write. -/
theorem get!_set' (a : U32Vec) (i : Nat) (v : UInt32) (h : i < a.size) (k : Nat) :
    (a.set i v h).get! k = if i = k then v else a.get! k := by
  unfold U32Vec.get!
  split
  · rename_i hk
    rw [U32Vec.getElem_set]
    split
    · rfl
    · rw [dite_eq_left (by simpa using hk)]
  · rename_i hk
    have : ¬ i = k := fun e => hk (by subst e; simpa using h)
    rw [ite_eq_right this, dite_eq_right (by simpa using hk)]

theorem u32Swap_eq (v : U32Vec) {i j : Nat} (hi : i < v.size) (hj : j < v.size) :
    u32Swap v i j = (v.set i v[j] hi).set j v[i] (by simpa using hj) := by
  simp [u32Swap, hi, hj]

instance : SwapBuf U32Vec UInt32 where
  get v i := v.get! i
  swap := u32Swap
  toList v := v.toList
  size v := v.size
  swap_perm := u32Swap_perm
  get_swap_ne := u32Swap_get_ne
  size_swap := size_u32Swap
  get_swap_left b i j hi hj := by
    show (u32Swap b i j).get! i = b.get! j
    rw [u32Swap_eq b hi hj, get!_set', get!_set']
    by_cases e : j = i
    · rw [ite_eq_left e, U32Vec.get!, dite_eq_left hj]; subst e; rfl
    · rw [ite_eq_right e, ite_eq_left rfl, U32Vec.get!, dite_eq_left hj]
  get_swap_right b i j hi hj := by
    show (u32Swap b i j).get! j = b.get! i
    rw [u32Swap_eq b hi hj, get!_set', ite_eq_left rfl, U32Vec.get!, dite_eq_left hi]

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

/-! ### Swaps inside a range -/

/-- `Q` is preserved by every swap of two positions in `[L, R]`. -/
def SwapClosed (Q : β → Prop) (L R : Nat) : Prop :=
  ∀ b i j, L ≤ i → i ≤ R → L ≤ j → j ≤ R → Q b → Q (swap b i j)

section Pres
variable (less : α → α → Bool) {Q : β → Prop} {L R : Nat}

theorem greaterSwap_pres (hQ : SwapClosed Q L R) {b : β} {p q : Nat} (hp : L ≤ p) (hp' : p ≤ R)
    (hq : L ≤ q) (hq' : q ≤ R) (hb : Q b) : Q (greaterSwap less b p q) := by
  unfold greaterSwap; split
  · exact hQ _ _ _ hp hp' hq hq' hb
  · exact hb

theorem partitionLoop_pres (hQ : SwapClosed Q L R) (pivot : α) (lp bound : Nat) (b : β) (i j : Nat)
    (h : lp ≤ i + 1 ∧ lp < j) (hs : i < j ∧ j ≤ bound ∧ less (get b bound) pivot = false)
    (hi : L ≤ i + 1) (hj : j ≤ R + 1) (hb : Q b) :
    Q (partitionLoop less pivot lp bound b i j h hs).1 := by
  rw [partitionLoop]; dsimp only
  have h1 := (scanUp less b pivot bound (i + 1) ⟨by omega, hs.2.2⟩).2
  have h2 := (scanDown less b pivot lp (j - 1) (by omega)).2
  split
  · exact hb
  · rename_i hr
    exact partitionLoop_pres hQ pivot lp bound _ _ _ _ _ (by omega) (by omega)
      (hQ _ _ _ (by omega) (by omega) (by omega) (by omega) hb)
termination_by j - i
decreasing_by
  have := (scanUp less b pivot bound (i + 1) ⟨by omega, hs.2.2⟩).2
  have := (scanDown less b pivot lp (j - 1) (by omega)).2
  omega

variable (hirr : Irrefl less)

theorem quickSortStep_pres (hQ : SwapClosed Q L R) (b : β) (l r : Nat) (h : l + 2 < r) (hl : L ≤ l)
    (hr : r ≤ R) (hb : Q b) : Q (quickSortStep less hirr b l r h).1 := by
  unfold quickSortStep
  have hrng := partitionLoop_range less (get (greaterSwap less (greaterSwap less (greaterSwap less
    (swap b (l + (r - l) / 2) (r - 1)) l (r - 1)) l r) (r - 1) r) (r - 1)) (l + 1) (r - 1)
    (greaterSwap less (greaterSwap less (greaterSwap less
    (swap b (l + (r - l) / 2) (r - 1)) l (r - 1)) l r) (r - 1) r) l (r - 1) (by omega)
    ⟨by omega, Nat.le_refl _, hirr _⟩
  refine hQ _ _ _ (by omega) (by omega) (by omega) (by omega) ?_
  refine partitionLoop_pres less hQ _ _ _ _ _ _ _ _ (by omega) (by omega) ?_
  refine greaterSwap_pres less hQ (by omega) (by omega) (by omega) (by omega) ?_
  refine greaterSwap_pres less hQ (by omega) (by omega) (by omega) (by omega) ?_
  refine greaterSwap_pres less hQ (by omega) (by omega) (by omega) (by omega) ?_
  exact hQ _ _ _ (by omega) (by omega) (by omega) (by omega) hb

theorem quickSort_pres (hQ : SwapClosed Q L R) (b : β) (l r : Nat) (hl : L ≤ l) (hr : r ≤ R) (hb : Q b) :
    Q (quickSort less hirr b l r) := by
  rw [quickSort]
  split
  · exact hb
  · rename_i hlr
    dsimp only
    have h2 : l + 2 < r := by unfold QUICK_SORT_LIMIT at hlr; omega
    have hs := quickSortStep_pres less hirr hQ b l r h2 hl hr hb
    have hi := quickSortStep_range less hirr b l r h2
    generalize quickSortStep less hirr b l r _ = q at hs hi ⊢
    split
    · exact quickSort_pres hQ _ _ _ (by omega) hr (quickSort_pres hQ _ _ _ hl (by omega) hs)
    · exact quickSort_pres hQ _ _ _ hl (by omega) (quickSort_pres hQ _ _ _ (by omega) hr hs)
termination_by r - l
decreasing_by all_goals omega

end Pres

/-! ### The sentinels of the insertion sort -/

/-- `less` is asymmetric on the values satisfying `P` (erased argument of the sort). -/
def AsymmOn (less : α → α → Bool) (P : α → Prop) : Prop :=
  ∀ x y, P x → P y → less x y = true → less y x = false

/-- `less` is asymmetric. -/
def Asymm (less : α → α → Bool) : Prop := ∀ x y, less x y = true → less y x = false

theorem Asymm.on {less : α → α → Bool} (h : Asymm less) (P : α → Prop) : AsymmOn less P :=
  fun x y _ _ => h x y

theorem Asymm.irrefl {less : α → α → Bool} (h : Asymm less) : Irrefl less := by
  intro x
  cases hx : less x x
  · rfl
  · have := h x x hx; rw [hx] at this; exact this

/-- The values of `[lo, hi)` satisfy `P`. -/
def AllOn (P : α → Prop) (b : β) (lo hi : Nat) : Prop := ∀ k, lo ≤ k → k < hi → P (get b k)

/-- The sentinel of position `p`: a position of `[lo, p)` holding an element that the element at
  `p` is not less than. -/
def Wit (less : α → α → Bool) (b : β) (lo p : Nat) : Prop :=
  ∃ w, lo ≤ w ∧ w < p ∧ less (get b p) (get b w) = false

/-- A swap below `p` keeps the sentinel of `p` (it moves at most). -/
theorem wit_swap (less : α → α → Bool) {b : β} {lo p i j : Nat} (hi : lo ≤ i) (hi' : i < p) (hj : lo ≤ j)
    (hj' : j < p) (hp : p < size b) (h : Wit less b lo p) : Wit less (swap b i j) lo p := by
  obtain ⟨w, h1, h2, h3⟩ := h
  have hbi : i < size b := by omega
  have hbj : j < size b := by omega
  have ep : get (swap b i j) p = get b p := get_swap_ne b i j p (by omega) (by omega)
  by_cases e1 : w = i
  · rw [e1] at h3
    exact ⟨j, hj, hj', by rw [ep, get_swap_right b i j hbi hbj]; exact h3⟩
  · by_cases e2 : w = j
    · rw [e2] at h3
      exact ⟨i, hi, hi', by rw [ep, get_swap_left b i j hbi hbj]; exact h3⟩
    · exact ⟨w, h1, h2, by rw [ep, get_swap_ne b i j w e1 e2]; exact h3⟩

theorem allOn_swap (P : α → Prop) {b : β} {lo hi i j : Nat} (hi1 : lo ≤ i) (hi2 : i < hi) (hj1 : lo ≤ j)
    (hj2 : j < hi) (hs : hi ≤ size b) (h : AllOn P b lo hi) : AllOn P (swap b i j) lo hi := by
  intro k hk1 hk2
  by_cases e1 : k = i
  · rw [e1, get_swap_left b i j (by omega) (by omega)]; exact h j hj1 hj2
  · by_cases e2 : k = j
    · rw [e2, get_swap_right b i j (by omega) (by omega)]; exact h i hi1 hi2
    · rw [get_swap_ne b i j k e1 e2]; exact h k hk1 hk2

/-- First loop of `INSERTION_SORT` (sort.h): for `I = R` down to `L + 1`,
  `GREATER_SWAP (A[I - 1], A[I])` (leaves a sentinel below every position, `bubble_wit`). -/
@[specialize] def insertionSortBubble (less : α → α → Bool) (lo : Nat) (b : β) : Nat → β
  | i + 1 =>
    if lo < i + 1 then insertionSortBubble less lo (greaterSwap less b i (i + 1)) i
    else b
  | 0 => b

/-- After the first loop of `INSERTION_SORT` every position of `(lo, hi)` has a sentinel: the step
  `GREATER_SWAP (A[i], A[i + 1])` gives one at `i` for `i + 1` (by asymmetry if it swaps), and the
  later steps only swap positions below. The size and the values of the range are kept. -/
theorem bubble_wit (less : α → α → Bool) {P : α → Prop} (hasym : AsymmOn less P) (lo hi : Nat) :
    ∀ (i : Nat) (b : β), i < hi → hi ≤ size b → AllOn P b lo hi → (∀ p, i < p → p < hi → Wit less b lo p) →
    size (insertionSortBubble less lo b i) = size b ∧ AllOn P (insertionSortBubble less lo b i) lo hi ∧
      ∀ p, lo < p → p < hi → Wit less (insertionSortBubble less lo b i) lo p := by
  intro i
  induction i with
  | zero =>
    intro b _ _ hA hW
    exact ⟨rfl, hA, fun p _ hp => hW p (by omega) hp⟩
  | succ i ih =>
    intro b hi1 hs hA hW
    simp only [insertionSortBubble]
    split
    · rename_i hlo
      have hbi : i < size b := by omega
      have hbi1 : i + 1 < size b := by omega
      have key : size (greaterSwap less b i (i + 1)) = size b ∧ AllOn P (greaterSwap less b i (i + 1)) lo hi ∧
          ∀ p, i < p → p < hi → Wit less (greaterSwap less b i (i + 1)) lo p := by
        unfold greaterSwap
        split
        · rename_i hl
          refine ⟨size_swap b i (i + 1), allOn_swap P (by omega) (by omega) (by omega) hi1 hs hA,
            fun p hp1 hp2 => ?_⟩
          by_cases e : p = i + 1
          · rw [e]
            refine ⟨i, by omega, by omega, ?_⟩
            rw [get_swap_right b i (i + 1) hbi hbi1, get_swap_left b i (i + 1) hbi hbi1]
            exact hasym _ _ (hA (i + 1) (by omega) hi1) (hA i (by omega) (by omega)) hl
          · exact wit_swap less (by omega) (by omega) (by omega) (by omega) (by omega) (hW p (by omega) hp2)
        · rename_i hl
          refine ⟨rfl, hA, fun p hp1 hp2 => ?_⟩
          by_cases e : p = i + 1
          · rw [e]; exact ⟨i, by omega, by omega, by simpa using hl⟩
          · exact hW p (by omega) hp2
      obtain ⟨k1, k2, k3⟩ := key
      obtain ⟨r1, r2, r3⟩ := ih _ (by omega) (by rw [k1]; exact hs) k2 k3
      exact ⟨r1.trans k1, r2, r3⟩
    · exact ⟨rfl, hA, fun p hp1 hp2 => hW p (by omega) hp2⟩

/-- The certificate of the inner loop of `INSERTION_SORT` with the pivot at `j`: `j` is above `lo`,
  in bounds and has a sentinel. -/
def SinkPre (less : α → α → Bool) (lo : Nat) (b : β) (j : Nat) : Prop :=
  lo < j ∧ j < size b ∧ Wit less b lo j

/-- The sentinel is not the position compared with, so it lies further down: the next step keeps
  the certificate. -/
theorem sinkPre_next (less : α → α → Bool) {lo : Nat} {b : β} {j : Nat} (h : SinkPre less lo b j)
    (hl : less (get b j) (get b (j - 1)) = true) : SinkPre less lo (swap b (j - 1) j) (j - 1) := by
  obtain ⟨h1, h2, w, hw1, hw2, hw3⟩ := h
  have hne : w ≠ j - 1 := by
    intro e; rw [e, hl] at hw3; exact Bool.noConfusion hw3
  have hb1 : j - 1 < size b := by omega
  refine ⟨by omega, by rw [size_swap]; omega, w, hw1, by omega, ?_⟩
  rw [get_swap_left b (j - 1) j hb1 h2, get_swap_ne b (j - 1) j w hne (by omega)]
  exact hw3

/-- Inner `while` loop of `INSERTION_SORT` (sort.h): `while (LESS (PIVOT, A[J - 1]))`, without a
  test of the start of the range, as in C: the sentinel of `j` (`h`, erased) stops it. The C code
  moves the pivot down by shifting; here the pivot is swapped down, which performs the same
  comparisons (`LESS (PIVOT, A[J - 1])`, the pivot being at `A[J]`) and yields the same array. -/
@[specialize] def insertionSortSink (less : α → α → Bool) (lo : Nat) (b : β) (j : Nat)
    (h : SinkPre less lo b j) : β :=
  if hl : less (get b j) (get b (j - 1)) then
    insertionSortSink less lo (swap b (j - 1) j) (j - 1) (sinkPre_next less h hl)
  else b
termination_by j
decreasing_by have := h.1; omega

/-- The inner loop keeps the size, the values of a range containing `[lo, j]` and the sentinels
  above `j`. -/
theorem insertionSortSink_facts (less : α → α → Bool) (lo : Nat) (b : β) (j : Nat) (h : SinkPre less lo b j) :
    size (insertionSortSink less lo b j h) = size b ∧
    (∀ (P : α → Prop) hi, j < hi → hi ≤ size b → AllOn P b lo hi → AllOn P (insertionSortSink less lo b j h) lo hi) ∧
    ∀ p, j < p → p < size b → Wit less b lo p → Wit less (insertionSortSink less lo b j h) lo p := by
  rw [insertionSortSink]
  split
  · rename_i hl
    have h1 := h.1
    have h2 := h.2.1
    obtain ⟨r1, r2, r3⟩ := insertionSortSink_facts less lo (swap b (j - 1) j) (j - 1) (sinkPre_next less h hl)
    have hs := size_swap b (j - 1) j
    refine ⟨r1.trans hs, fun P hi hj hs' hA => r2 P hi (by omega) (by rw [hs]; exact hs')
      (allOn_swap P (by omega) (by omega) (by omega) hj hs' hA), fun p hp1 hp2 hW => r3 p (by omega)
      (by rw [hs]; exact hp2) (wit_swap less (by omega) (by omega) (by omega) (by omega) hp2 hW)⟩
  · exact ⟨rfl, fun _ _ _ _ hA => hA, fun _ _ _ hW => hW⟩
termination_by j
decreasing_by have := h.1; omega

/-- The certificate of the second loop of `INSERTION_SORT` at the pivot `i`: every position from `i`
  on has a sentinel. -/
def LoopPre (less : α → α → Bool) (lo hi : Nat) (b : β) (i : Nat) : Prop :=
  lo < i ∧ hi ≤ size b ∧ ∀ p, i ≤ p → p < hi → Wit less b lo p

theorem loopPre_sink (less : α → α → Bool) {lo hi : Nat} {b : β} {i : Nat} (h : LoopPre less lo hi b i)
    (hi' : i < hi) : SinkPre less lo b i :=
  ⟨h.1, by have := h.2.1; omega, h.2.2 i (Nat.le_refl _) hi'⟩

theorem loopPre_next (less : α → α → Bool) {lo hi : Nat} {b : β} {i : Nat} (h : LoopPre less lo hi b i)
    (hi' : i < hi) : LoopPre less lo hi (insertionSortSink less lo b i (loopPre_sink less h hi')) (i + 1) := by
  obtain ⟨f1, -, f3⟩ := insertionSortSink_facts less lo b i (loopPre_sink less h hi')
  have := h.2.1
  exact ⟨by have := h.1; omega, by rw [f1]; exact h.2.1,
    fun p hp1 hp2 => f3 p (by omega) (by omega) (h.2.2 p (by omega) hp2)⟩

/-- Second loop of `INSERTION_SORT` (sort.h): `for (I = L + 2; I <= R; I++)`. -/
@[specialize] def insertionSortLoop (less : α → α → Bool) (lo hi : Nat) (b : β) (i : Nat)
    (h : LoopPre less lo hi b i) : β :=
  if hi' : i < hi then
    insertionSortLoop less lo hi (insertionSortSink less lo b i (loopPre_sink less h hi')) (i + 1)
      (loopPre_next less h hi')
  else b
termination_by hi - i

theorem insertionSortLoop_size (less : α → α → Bool) (lo hi : Nat) (b : β) (i : Nat)
    (h : LoopPre less lo hi b i) : size (insertionSortLoop less lo hi b i h) = size b := by
  rw [insertionSortLoop]
  split
  · rw [insertionSortLoop_size less lo hi _ _ _]; exact (insertionSortSink_facts ..).1
  · rfl
termination_by hi - i

/-- The certificate of `INSERTION_SORT` on `[lo, hi)` (erased): `less` is asymmetric on the values of
  the range, which is not empty and in bounds. -/
def InsPre (less : α → α → Bool) (P : α → Prop) (b : β) (lo hi : Nat) : Prop :=
  AsymmOn less P ∧ lo < hi ∧ hi ≤ size b ∧ AllOn P b lo hi

theorem insPre_loop (less : α → α → Bool) {P : α → Prop} {b : β} {lo hi : Nat} (h : InsPre less P b lo hi) :
    LoopPre less lo hi (insertionSortBubble less lo b (hi - 1)) (lo + 2) := by
  obtain ⟨hasym, h1, h2, h3⟩ := h
  obtain ⟨k1, -, k3⟩ := bubble_wit less hasym lo hi (hi - 1) b (by omega) h2 h3
    (fun p hp1 hp2 => absurd hp2 (by omega))
  exact ⟨by omega, by rw [k1]; exact h2, fun p hp1 hp2 => k3 p (by omega) hp2⟩

/-- Port of `INSERTION_SORT` (sort.h) on the slice `[lo, hi)`. -/
@[inline] def insertionSort (less : α → α → Bool) {P : α → Prop} (b : β) (lo hi : Nat)
    (h : InsPre less P b lo hi) : β :=
  let b' := insertionSortBubble less lo b (hi - 1)
  insertionSortLoop less lo hi b' (lo + 2) (insPre_loop less h)

theorem insertionSort_size (less : α → α → Bool) {P : α → Prop} (b : β) (lo hi : Nat)
    (h : InsPre less P b lo hi) : size (insertionSort less b lo hi h) = size b := by
  unfold insertionSort
  dsimp only
  rw [insertionSortLoop_size]
  exact (bubble_wit less h.1 lo hi (hi - 1) b (by have := h.2.1; omega) h.2.2.1 h.2.2.2
    (fun p hp1 hp2 => absurd hp2 (by omega))).1

/-- The quick sort keeps the size and the values of the range (every swap is inside it). -/
theorem quickSort_facts (less : α → α → Bool) (hirr : Irrefl less) (P : α → Prop) (b : β) (lo hi : Nat)
    (hlh : lo < hi) (hs : hi ≤ size b) (hA : AllOn P b lo hi) :
    size (quickSort less hirr b lo (hi - 1)) = size b ∧ AllOn P (quickSort less hirr b lo (hi - 1)) lo hi := by
  have hQ : SwapClosed (β := β) (fun c => size c = size b ∧ AllOn P c lo hi) lo (hi - 1) := by
    intro c i j h1 h2 h3 h4 hc
    exact ⟨(size_swap c i j).trans hc.1, allOn_swap P h1 (by omega) h3 (by omega) (by rw [hc.1]; exact hs) hc.2⟩
  exact quickSort_pres less hirr hQ b lo (hi - 1) (Nat.le_refl _) (Nat.le_refl _) ⟨rfl, hA⟩

theorem sortRange_insPre (less : α → α → Bool) (hirr : Irrefl less) {P : α → Prop} (hasym : AsymmOn less P)
    (b : β) (lo hi : Nat) (h : hi ≤ size b ∧ AllOn P b lo hi) (hlh : ¬ hi ≤ lo) :
    InsPre less P (quickSort less hirr b lo (hi - 1)) lo hi :=
  have hq := quickSort_facts less hirr P b lo hi (by omega) h.1 h.2
  ⟨hasym, by omega, by rw [hq.1]; exact h.1, hq.2⟩

/-- Port of `SORT (TYPE, hi - lo, A + lo, LESS)` (sort.h) on the slice `[lo, hi)` (in bounds, `h.1`),
  for `less` irreflexive and asymmetric on the values of the slice (`h.2`). `SORT_STACK` is
  `sortRange less hirr hasym b 0 size` (it skips sizes `≤ 1`, as does `SORT` in effect). -/
@[specialize] def sortRange (less : α → α → Bool) (hirr : Irrefl less) {P : α → Prop} (hasym : AsymmOn less P)
    (b : β) (lo hi : Nat) (h : hi ≤ size b ∧ AllOn P b lo hi) : β :=
  if hlh : hi ≤ lo then b
  else
    let b' := quickSort less hirr b lo (hi - 1)
    insertionSort less b' lo hi (sortRange_insPre less hirr hasym b lo hi h hlh)

/-! ### Entry points -/

theorem allOn_true (b : β) (lo hi : Nat) : AllOn (fun _ => True) b lo hi := fun _ _ _ => trivial

theorem allOn_of_mem {α : Type} [Inhabited α] {P : α → Prop} (a : Array α) (h : ∀ x ∈ a, P x) :
    AllOn (β := Array α) P a 0 a.size := by
  intro k _ hk
  show P a[k]!
  rw [getElem!_pos a k hk]; exact h _ (Array.getElem_mem hk)

/-- `SORT_STACK (TYPE, S, LESS)` for an `Array`. -/
@[inline] def sortArray [Inhabited α] (less : α → α → Bool) (hasym : Asymm less) (a : Array α) :
    Array α :=
  if a.size ≤ 1 then a else sortRange less hasym.irrefl (hasym.on _) a 0 a.size ⟨Nat.le_refl _, allOn_true _ _ _⟩

/-- `SORT_STACK (TYPE, S, LESS)` for an `Array` whose elements satisfy `P`, on which `less` is
  asymmetric. -/
@[inline] def sortArrayOn [Inhabited α] (less : α → α → Bool) (hirr : Irrefl less) {P : α → Prop}
    (hasym : AsymmOn less P) (a : Array α) (h : ∀ x ∈ a, P x) : Array α :=
  if a.size ≤ 1 then a else sortRange less hirr hasym a 0 a.size ⟨Nat.le_refl _, allOn_of_mem a h⟩

/-- `SORT (TYPE, hi - lo, A + lo, LESS)` for a slice of an `Array`. -/
@[inline] def sortArrayRange [Inhabited α] (less : α → α → Bool) (hasym : Asymm less) (a : Array α)
    (lo hi : Nat) (h : hi ≤ a.size) : Array α :=
  sortRange less hasym.irrefl (hasym.on _) a lo hi ⟨h, allOn_true _ _ _⟩

/-- `SORT_STACK (unsigned, S, LESS)` for a `U32Vec`. -/
@[inline] def sortU32 (less : UInt32 → UInt32 → Bool) (hasym : Asymm less) (v : U32Vec) : U32Vec :=
  if v.size ≤ 1 then v else sortRange less hasym.irrefl (hasym.on _) v 0 v.size ⟨Nat.le_refl _, allOn_true _ _ _⟩

/-- `SORT (unsigned, hi - lo, A + lo, LESS)` for a slice of a `U32Vec` (e.g. clause literals inside
  the arena) whose values satisfy `P`, on which `less` is asymmetric. -/
@[inline] def sortU32Range (less : UInt32 → UInt32 → Bool) (hirr : Irrefl less) {P : UInt32 → Prop}
    (hasym : AsymmOn less P) (v : U32Vec) (lo hi : Nat) (h : hi ≤ v.size ∧ AllOn P v lo hi) : U32Vec :=
  sortRange less hirr hasym v lo hi h

/-- `INSERTION_SORT (TYPE, N, A, LESS)` alone (used by `profile.c`) for an `Array`. -/
@[inline] def insertionSortArray [Inhabited α] (less : α → α → Bool) (hasym : Asymm less) (a : Array α) :
    Array α :=
  if h : a.size = 0 then a
  else insertionSort less a 0 a.size ⟨hasym.on (fun _ => True), by omega, Nat.le_refl _, allOn_true _ _ _⟩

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

theorem quickSortStep_perm (hirr : Irrefl less) (b : β) (l r : Nat) (h : l + 2 < r) :
    (L (quickSortStep less hirr b l r h).1).Perm (L b) := by
  unfold quickSortStep
  exact (swap_perm ..).trans <| (partitionLoop_perm ..).trans <| (greaterSwap_perm ..).trans <|
    (greaterSwap_perm ..).trans <| (greaterSwap_perm ..).trans (swap_perm ..)

theorem quickSort_perm (hirr : Irrefl less) (b : β) (l r : Nat) : (L (quickSort less hirr b l r)).Perm (L b) := by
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
    · exact (quickSort_perm hirr _ _ _).trans ((quickSort_perm hirr _ _ _).trans hs)
    · exact (quickSort_perm hirr _ _ _).trans ((quickSort_perm hirr _ _ _).trans hs)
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

theorem insertionSortSink_perm (lo : Nat) (b : β) (j : Nat) (h : SinkPre less lo b j) :
    (L (insertionSortSink less lo b j h)).Perm (L b) := by
  rw [insertionSortSink]
  split
  · exact (insertionSortSink_perm lo _ _ _).trans (swap_perm ..)
  · exact .refl _
termination_by j
decreasing_by have := h.1; omega

theorem insertionSortLoop_perm (lo hi : Nat) (b : β) (i : Nat) (h : LoopPre less lo hi b i) :
    (L (insertionSortLoop less lo hi b i h)).Perm (L b) := by
  rw [insertionSortLoop]
  split
  · exact (insertionSortLoop_perm lo hi _ _ _).trans (insertionSortSink_perm ..)
  · exact .refl _
termination_by hi - i

theorem insertionSort_perm {P : α → Prop} (b : β) (lo hi : Nat) (h : InsPre less P b lo hi) :
    (L (insertionSort less b lo hi h)).Perm (L b) :=
  (insertionSortLoop_perm ..).trans (insertionSortBubble_perm ..)

theorem sortRange_perm (hirr : Irrefl less) {P : α → Prop} (hasym : AsymmOn less P) (b : β) (lo hi : Nat)
    (h : hi ≤ size b ∧ AllOn P b lo hi) : (L (sortRange less hirr hasym b lo hi h)).Perm (L b) := by
  unfold sortRange
  split
  · exact .refl _
  · exact (insertionSort_perm ..).trans (quickSort_perm ..)

end Perm

/-- `sortArray` returns a permutation of its input. -/
theorem sortArray_perm [Inhabited α] (less : α → α → Bool) (hasym : Asymm less) (a : Array α) :
    (sortArray less hasym a).toList.Perm a.toList := by
  unfold sortArray; split
  · exact .refl _
  · exact sortRange_perm (β := Array α) less _ _ a 0 a.size _

theorem sortArrayOn_perm [Inhabited α] (less : α → α → Bool) (hirr : Irrefl less) {P : α → Prop}
    (hasym : AsymmOn less P) (a : Array α) (h : ∀ x ∈ a, P x) :
    (sortArrayOn less hirr hasym a h).toList.Perm a.toList := by
  unfold sortArrayOn; split
  · exact .refl _
  · exact sortRange_perm (β := Array α) less _ _ a 0 a.size _

theorem sortArrayRange_perm [Inhabited α] (less : α → α → Bool) (hasym : Asymm less) (a : Array α)
    (lo hi : Nat) (h : hi ≤ a.size) : (sortArrayRange less hasym a lo hi h).toList.Perm a.toList :=
  sortRange_perm (β := Array α) less _ _ a lo hi _

theorem insertionSortArray_perm [Inhabited α] (less : α → α → Bool) (hasym : Asymm less) (a : Array α) :
    (insertionSortArray less hasym a).toList.Perm a.toList := by
  unfold insertionSortArray; split
  · exact .refl _
  · exact insertionSort_perm (β := Array α) less a 0 a.size _

/-- `sortU32` returns a permutation of its input. -/
theorem sortU32_perm (less : UInt32 → UInt32 → Bool) (hasym : Asymm less) (v : U32Vec) :
    (sortU32 less hasym v).toList.Perm v.toList := by
  unfold sortU32; split
  · exact .refl _
  · exact sortRange_perm (β := U32Vec) less _ _ v 0 v.size _

theorem sortU32Range_perm (less : UInt32 → UInt32 → Bool) (hirr : Irrefl less) {P : UInt32 → Prop}
    (hasym : AsymmOn less P) (v : U32Vec) (lo hi : Nat) (h : hi ≤ v.size ∧ AllOn P v lo hi) :
    (sortU32Range less hirr hasym v lo hi h).toList.Perm v.toList :=
  sortRange_perm (β := U32Vec) less _ _ v lo hi _

/-- Sorting keeps the size. -/
theorem sortRange_size (less : α → α → Bool) (hirr : Irrefl less) {P : α → Prop} (hasym : AsymmOn less P)
    (b : β) (lo hi : Nat) (h : hi ≤ size b ∧ AllOn P b lo hi) :
    size (sortRange less hirr hasym b lo hi h) = size b := by
  unfold sortRange
  split
  · rfl
  · rename_i hlh
    dsimp only
    rw [insertionSort_size]
    exact (quickSort_facts less hirr P b lo hi (by omega) h.1 h.2).1

theorem sortArrayRange_size [Inhabited α] (less : α → α → Bool) (hasym : Asymm less) (a : Array α)
    (lo hi : Nat) (h : hi ≤ a.size) : (sortArrayRange less hasym a lo hi h).size = a.size :=
  sortRange_size (β := Array α) less _ _ a lo hi _

end Sorting
end LeanKissat
