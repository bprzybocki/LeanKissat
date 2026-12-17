import LeanKissat.Util.Sort

/-!
# The insertion sort with a test of the start of the range

Models of `INSERTION_SORT` (sort.h) whose inner loop also stops at the start of the range
(`insertionSortSinkG`). They take no certificates, which is convenient in the proofs. The code
(`Util/Sort.lean`) computes the same (`sortRange_eqG`): there the comparator is asymmetric on the
sorted values and the range is in bounds, so the sentinel of every position stops the inner loop
before the start of the range is reached.
-/

namespace LeanKissat
namespace Sorting
open SwapBuf

variable {β α : Type} [SwapBuf β α]

/-- Model of the inner loop of `INSERTION_SORT` that also stops at the start of the range. -/
def insertionSortSinkG (less : α → α → Bool) (lo : Nat) (b : β) : Nat → β
  | j + 1 =>
    if lo < j + 1 then
      if less (get b (j + 1)) (get b j) then insertionSortSinkG less lo (swap b j (j + 1)) j
      else b
    else b
  | 0 => b

/-- Model of the second loop of `INSERTION_SORT`. -/
def insertionSortLoopG (less : α → α → Bool) (lo hi : Nat) (b : β) (i : Nat) : β :=
  if i < hi then insertionSortLoopG less lo hi (insertionSortSinkG less lo b i) (i + 1)
  else b
termination_by hi - i

/-- Model of `INSERTION_SORT` on `[lo, hi)`. -/
def insertionSortG (less : α → α → Bool) (b : β) (lo hi : Nat) : β :=
  insertionSortLoopG less lo hi (insertionSortBubble less lo b (hi - 1)) (lo + 2)

/-- Model of `SORT` on `[lo, hi)`. -/
def sortRangeG (less : α → α → Bool) (hirr : Irrefl less) (b : β) (lo hi : Nat) : β :=
  if hi ≤ lo then b else insertionSortG less (quickSort less hirr b lo (hi - 1)) lo hi

/-- Model of `SORT_STACK` for an `Array`. -/
def sortArrayG [Inhabited α] (less : α → α → Bool) (hirr : Irrefl less) (a : Array α) : Array α :=
  if a.size ≤ 1 then a else sortRangeG less hirr a 0 a.size

/-! ### The code computes the models -/

theorem insertionSortSinkG_pos (less : α → α → Bool) (lo : Nat) (b : β) (j : Nat) (h : lo < j) :
    insertionSortSinkG less lo b j =
      if less (get b j) (get b (j - 1)) then insertionSortSinkG less lo (swap b (j - 1) j) (j - 1) else b := by
  cases j with
  | zero => omega
  | succ j => simp only [insertionSortSinkG, h, ↓reduceIte, Nat.add_sub_cancel]

theorem insertionSortSink_eqG (less : α → α → Bool) (lo : Nat) (b : β) (j : Nat) (h : SinkPre less lo b j) :
    insertionSortSink less lo b j h = insertionSortSinkG less lo b j := by
  rw [insertionSortSink, insertionSortSinkG_pos less lo b j h.1]
  split
  · exact insertionSortSink_eqG less lo _ _ _
  · rfl
termination_by j
decreasing_by have := h.1; omega

theorem insertionSortLoop_eqG (less : α → α → Bool) (lo hi : Nat) (b : β) (i : Nat) (h : LoopPre less lo hi b i) :
    insertionSortLoop less lo hi b i h = insertionSortLoopG less lo hi b i := by
  rw [insertionSortLoop, insertionSortLoopG]
  split
  · rw [insertionSortLoop_eqG less lo hi _ _ _, insertionSortSink_eqG]
  · rfl
termination_by hi - i

theorem insertionSort_eqG (less : α → α → Bool) {P : α → Prop} (b : β) (lo hi : Nat) (h : InsPre less P b lo hi) :
    insertionSort less b lo hi h = insertionSortG less b lo hi := by
  unfold insertionSort insertionSortG
  exact insertionSortLoop_eqG ..

/-- Same comparisons, same result: the sort computes its model. -/
theorem sortRange_eqG (less : α → α → Bool) (hirr : Irrefl less) {P : α → Prop} (hasym : AsymmOn less P)
    (b : β) (lo hi : Nat) (h : hi ≤ size b ∧ AllOn P b lo hi) :
    sortRange less hirr hasym b lo hi h = sortRangeG less hirr b lo hi := by
  unfold sortRange sortRangeG
  split
  · rfl
  · exact insertionSort_eqG ..

theorem sortArray_eqG [Inhabited α] (less : α → α → Bool) (hasym : Asymm less) (a : Array α) :
    sortArray less hasym a = sortArrayG less hasym.irrefl a := by
  unfold sortArray sortArrayG
  split
  · rfl
  · exact sortRange_eqG (β := Array α) ..

theorem sortArrayOn_eqG [Inhabited α] (less : α → α → Bool) (hirr : Irrefl less) {P : α → Prop}
    (hasym : AsymmOn less P) (a : Array α) (h : ∀ x ∈ a, P x) :
    sortArrayOn less hirr hasym a h = sortArrayG less hirr a := by
  unfold sortArrayOn sortArrayG
  split
  · rfl
  · exact sortRange_eqG (β := Array α) ..

theorem sortArrayRange_eqG [Inhabited α] (less : α → α → Bool) (hasym : Asymm less) (a : Array α)
    (lo hi : Nat) (h : hi ≤ a.size) : sortArrayRange less hasym a lo hi h = sortRangeG less hasym.irrefl a lo hi :=
  sortRange_eqG (β := Array α) ..

theorem sortU32Range_eqG (less : UInt32 → UInt32 → Bool) (hirr : Irrefl less) {P : UInt32 → Prop}
    (hasym : AsymmOn less P) (v : U32Vec) (lo hi : Nat) (h : hi ≤ v.size ∧ AllOn P v lo hi) :
    sortU32Range less hirr hasym v lo hi h = sortRangeG less hirr v lo hi :=
  sortRange_eqG (β := U32Vec) ..

/-! ### Permutation -/

section Perm
variable (less : α → α → Bool)

local notation "L" => (SwapBuf.toList : β → List α)

theorem insertionSortSinkG_perm (lo : Nat) (b : β) (j : Nat) :
    (L (insertionSortSinkG less lo b j)).Perm (L b) := by
  induction j generalizing b with
  | zero => simp [insertionSortSinkG]
  | succ j ih =>
    simp only [insertionSortSinkG]
    split
    · split
      · exact (ih _).trans (swap_perm ..)
      · exact .refl _
    · exact .refl _

theorem insertionSortLoopG_perm (lo hi : Nat) (b : β) (i : Nat) :
    (L (insertionSortLoopG less lo hi b i)).Perm (L b) := by
  rw [insertionSortLoopG]
  split
  · exact (insertionSortLoopG_perm lo hi _ _).trans (insertionSortSinkG_perm ..)
  · exact .refl _
termination_by hi - i

theorem sortRangeG_perm (hirr : Irrefl less) (b : β) (lo hi : Nat) : (L (sortRangeG less hirr b lo hi)).Perm (L b) := by
  unfold sortRangeG
  split
  · exact .refl _
  · exact (insertionSortLoopG_perm ..).trans ((insertionSortBubble_perm ..).trans (quickSort_perm ..))

end Perm

theorem sortArrayG_perm [Inhabited α] (less : α → α → Bool) (hirr : Irrefl less) (a : Array α) :
    (sortArrayG less hirr a).toList.Perm a.toList := by
  unfold sortArrayG; split
  · exact .refl _
  · exact sortRangeG_perm (β := Array α) less hirr a 0 a.size

end Sorting
end LeanKissat
