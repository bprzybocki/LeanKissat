/-
Facts about Lean's model of `Float` (IEEE binary64, `Float.Model`).

Only core is imported. The comparisons are irreflexive and asymmetric (also with NaN).
-/
namespace LeanKissat

open Float.Model Float.Model.UnpackedFloat

namespace FloatFacts

/-! ### Comparisons -/

theorem compare_swap (a b : UnpackedFloat) :
    UnpackedFloat.compare b a = (UnpackedFloat.compare a b).map Ordering.swap := by
  cases a with
  | notANumber => cases b <;> rfl
  | infinity s =>
    cases b with
    | notANumber => rfl
    | infinity t => cases s <;> cases t <;> rfl
    | zero t => cases s <;> rfl
    | finite t m e h => cases s <;> cases t <;> rfl
  | zero s =>
    cases b with
    | notANumber => rfl
    | infinity t => cases t <;> rfl
    | zero t => rfl
    | finite t m e h => cases t <;> rfl
  | finite s m e h =>
    cases b with
    | notANumber => rfl
    | infinity t => cases t <;> cases s <;> rfl
    | zero t => cases s <;> rfl
    | finite t m' e' h' =>
      cases s <;> cases t <;>
        simp [UnpackedFloat.compare, Ordering.swap_then, Nat.compare_swap, Int.compare_swap]

theorem compare_self_ne_lt (a : UnpackedFloat) : UnpackedFloat.compare a a ≠ some .lt := by
  cases a with
  | notANumber => simp [UnpackedFloat.compare]
  | infinity s => cases s <;> decide
  | zero s => simp [UnpackedFloat.compare]
  | finite s m e h =>
    cases s <;> simp [UnpackedFloat.compare, Ordering.then]

end FloatFacts

open FloatFacts

theorem Float.lt_iff (a b : Float) :
    a < b ↔ UnpackedFloat.compare a.toModel.unpack b.toModel.unpack = some .lt := by
  show a.lt b = true ↔ _
  simp [Float.lt, LT.lt, Float.Model.lt, UnpackedFloat.lt]

theorem Float.lt_irrefl (a : Float) : ¬ a < a := by
  rw [Float.lt_iff]; exact compare_self_ne_lt _

theorem Float.lt_asymm {a b : Float} (h : a < b) : ¬ b < a := by
  rw [Float.lt_iff] at h ⊢
  rw [compare_swap, h]; decide

@[simp] theorem Float.decide_lt_self (a : Float) : decide (a < a) = false := by
  simp [Float.lt_irrefl]

end LeanKissat
