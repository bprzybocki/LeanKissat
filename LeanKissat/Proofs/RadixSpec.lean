import LeanKissat.Util.Radix

/-!
# The radix sort only moves elements

`radixSortArray32_forall`: a property of all elements of an array holds for all elements of the
array sorted by `radixSortArray32` (every read of the sort is in bounds, so no default element is
introduced).
-/

namespace LeanKissat
namespace Radix
open Std.Do

variable {α : Type} [Inhabited α]

/-- All elements of `b` satisfy `P`. -/
def Good (P : α → Prop) (b : Array α) : Prop := ∀ i, i < b.size → P b[i]!

theorem Good.set! {P : α → Prop} {b : Array α} (h : Good P b) (i : Nat) {x : α} (hx : P x) : Good P (b.set! i x) := by
  intro j hj
  simp only [Array.size_set!] at hj
  by_cases e : i = j
  · subst e; rw [Array.getElem!_set!_self _ _ _ hj]; exact hx
  · rw [Array.getElem!_set!_ne _ _ _ _ e]; exact h j hj

theorem Good.get {P : α → Prop} {b : Array α} (h : Good P b) {i : Nat} (hi : i < b.size) : P b[i]! := h i hi

theorem Good.extract {P : α → Prop} {b : Array α} (h : Good P b) (lo hi : Nat) : Good P (b.extract lo hi) := by
  intro j hj
  simp only [Array.size_extract] at hj
  rw [getElem!_pos _ _ (by simp; omega), Array.getElem_extract]
  have := h (lo + j) (by omega)
  rwa [getElem!_pos _ _ (by omega)] at this

theorem scatterLoop_size (rank : α → UInt64) (src : Array α) (soff : Nat) (doff n : Nat) (i : UInt64) :
    ∀ (dst : Array α) (k : Nat) (count : Array Nat),
    (scatterLoop rank src soff dst doff n i k count).1.size = dst.size := by
  intro dst k count
  fun_induction scatterLoop rank src soff dst doff n i k count with
  | case1 dst k count hk x m p count' ih => rw [ih]; exact Array.size_set! _ _ _
  | case2 => rfl

theorem scatterLoop_good {P : α → Prop} (rank : α → UInt64) (src : Array α) (soff : Nat) (doff n : Nat) (i : UInt64)
    (hs : Good P src) (hsz : soff + n ≤ src.size) :
    ∀ (dst : Array α) (k : Nat) (count : Array Nat), Good P dst →
    Good P (scatterLoop rank src soff dst doff n i k count).1 := by
  intro dst k count
  fun_induction scatterLoop rank src soff dst doff n i k count with
  | case1 dst k count hk x m p count' ih => intro hd; exact ih (hd.set! _ (hs.get (by omega)))
  | case2 => intro hd; exact hd

theorem copyLoop_good {P : α → Prop} (src : Array α) (soff : Nat) (doff n : Nat)
    (hs : Good P src) (hsz : soff + n ≤ src.size) :
    ∀ (dst : Array α) (k : Nat), Good P dst → Good P (copyLoop src soff dst doff n k) := by
  intro dst k
  fun_induction copyLoop src soff dst doff n k with
  | case1 dst k hk ih => intro hd; exact ih (hd.set! _ (hs.get (by omega)))
  | case2 => intro hd; exact hd

end Radix
end LeanKissat

namespace LeanKissat
namespace Radix
open Std.Do
variable {α : Type} [Inhabited α]

set_option linter.deprecated.syntax false in
theorem radixSortCore_good {P : α → Prop} (bits : Nat) (rank : α → UInt64) (a : Array α) (ha : Good P a) :
    Good P (radixSortCore bits rank a 0 a.size) := by
  generalize h : radixSortCore bits rank a 0 a.size = r
  apply Id.of_wp_run_eq h
  mvcgen invariants
  · ⇓⟨xs, st⟩ => ⌜Good P st.1 ∧ st.1.size = a.size ∧ (st.2.2.1 = true → Good P st.2.1 ∧ st.2.1.size = a.size - 0) ∧
      (st.2.2.2.1 = false → st.2.2.1 = true)⌝
  · ⇓⟨xs, c⟩ => ⌜True⌝
  · ⇓⟨xs, c⟩ => ⌜True⌝
  · ⇓⟨xs, c⟩ => ⌜True⌝
  all_goals (try trivial)
  rotate_left 8
  · exact ⟨ha, trivial, fun h => absurd h (by simp), fun h => absurd h (by simp)⟩
  · obtain ⟨g1, g2, g3, g4⟩ := ‹Good P _ ∧ _ = a.size ∧ _ ∧ _›
    have := g4 (by simpa using ‹(!_) = true›)
    exact copyLoop_good _ _ _ _ (g3 this).1 (by rw [(g3 this).2]; omega) _ _ g1
  · exact (‹Good P _ ∧ _ = a.size ∧ _ ∧ _›).1
  all_goals (obtain ⟨g1, g2, g3, g4⟩ := ‹Good P _ ∧ _ = a.size ∧ _ ∧ _›)
  all_goals have hb : ∀ x : Array α, x.size = a.size → 0 + (a.size - 0) ≤ x.size := fun x h => by omega
  all_goals have hx : ∀ x : Array α, x.size = a.size → (RadixBuf.copySlice x 0 a.size).size = a.size - 0 :=
    fun x h => by simp [RadixBuf.copySlice]; omega
  all_goals have hx' : ∀ x : Array α, x.size = a.size → 0 + (a.size - 0) ≤ (x.extract 0 a.size).size :=
    fun x h => by simp; omega
  all_goals first
    | exact ⟨g1, g2, ⟨scatterLoop_good rank _ 0 0 _ _ g1 (hb _ g2) _ 0 _ (g1.extract 0 a.size),
        by rw [scatterLoop_size]; exact hx _ g2⟩, fun _ => trivial⟩
    | exact ⟨scatterLoop_good rank _ 0 0 _ _ (g1.extract 0 a.size) (hx' _ g2) _ 0 _ g1,
        by rw [scatterLoop_size]; exact g2, ⟨g1.extract 0 a.size, hx _ g2⟩, fun _ => trivial⟩
    | exact ⟨g1, g2, fun hal => ⟨scatterLoop_good rank _ 0 0 _ _ g1 (hb _ g2) _ 0 _ (g3 hal).1,
        by rw [scatterLoop_size]; exact (g3 hal).2⟩, fun _ => by simpa using ‹¬ (!_) = true›⟩
    | (have hal := g4 (by simpa using ‹¬ _ = true›)
       exact ⟨scatterLoop_good rank _ 0 0 _ _ (g3 hal).1 (by rw [(g3 hal).2]; omega) _ 0 _ g1,
        by rw [scatterLoop_size]; exact g2, fun _ => g3 hal, fun _ => hal⟩)

theorem good_iff {P : α → Prop} (b : Array α) : Good P b ↔ ∀ x ∈ b.toList, P x := by
  constructor
  · intro h x hx
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hx
    have := h i (by simpa using hi)
    rw [getElem!_pos b i (by simpa using hi)] at this
    simp only [Array.getElem_toList] at e
    rwa [← e]
  · intro h i hi
    rw [getElem!_pos b i hi]
    exact h _ (Array.mem_toList_iff.mpr (Array.getElem_mem _))

/-- The radix sort only moves elements. -/
theorem radixSortArray32_forall (rank : α → UInt32) (a : Array α) {P : α → Prop} (h : ∀ x ∈ a.toList, P x) :
    ∀ x ∈ (radixSortArray32 rank a).toList, P x :=
  (good_iff _).mp (radixSortCore_good 32 _ a ((good_iff a).mpr h))

end Radix
end LeanKissat
