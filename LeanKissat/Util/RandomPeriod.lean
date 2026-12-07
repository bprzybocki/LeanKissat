import LeanKissat.Core.Random

/-!
Full period of the random generator (`random.h`).

`Generator.nextRandom64` is the linear congruential generator
`x ↦ x * a + c` on `UInt64` with Knuth's MMIX constants
`a = 6364136223846793005` (`a ≡ 1 mod 4`) and `c = 1442695040888963407` (odd).
By Hull–Dobell it has full period `2^64`: from any state, every state is reached
within `2^64` steps (`lcg_full_period`). Consequently every value `i < n` of the
32-bit draw reduced modulo `n` occurs within `2^64` draws (`lcg_hits_every_draw`,
`nextRandom32_hits_every_draw`), which is what termination arguments over random
choices need.

Iteration is `Nat.repeat` (core; there is no `f^[n]` without Mathlib):
`Nat.repeat f k x` applies `f` to `x` exactly `k` times.

Proof route (all in `Nat`, then transferred to `UInt64` through `toNat`):
* `G z = z * a + c` (unreduced). `G` iterated `2^m` times is the affine map
  `z ↦ z * A m + C m` with `A 0 = a`, `C 0 = c`, `A (m+1) = A m * A m`,
  `C (m+1) = C m * A m + C m`.
* By induction: `A m = 2^(m+2) * t + 1` and `C m = 2^(m+1) * u + 2^m`, hence
  `G` iterated `2^m` times maps `z` to `z + 2^m` modulo `2^(m+1)`.
* By induction on the bit count `m`: every residue mod `2^m` is reached within
  `2^m` steps. To lift to `m + 1`, either the step count `k` from `m` already works
  or `k + 2^m` does (it flips bit `m` and keeps the lower bits). No pigeonhole is needed.
-/

namespace LeanKissat

/-- One step of the generator (`kissat_next_random64` without the result pair). -/
def lcgStep (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407

theorem nextRandom64_fst_eq_lcgStep (g : Generator) :
    (Generator.nextRandom64 g).1 = lcgStep g := rfl

theorem nextRandom64_snd_eq_lcgStep (g : Generator) :
    (Generator.nextRandom64 g).2 = lcgStep g := rfl

/-- The 32-bit draw is the upper half of the next state. -/
theorem nextRandom32_fst_eq (g : Generator) :
    (Generator.nextRandom32 g).1 = (lcgStep g >>> 32).toUInt32 := rfl

theorem nextRandom32_snd_eq_lcgStep (g : Generator) :
    (Generator.nextRandom32 g).2 = lcgStep g := rfl

namespace LcgPeriod

/-! ### `Nat.repeat` -/

theorem repeat_add {α : Type} (f : α → α) (m n : Nat) (x : α) :
    Nat.repeat f (m + n) x = Nat.repeat f m (Nat.repeat f n x) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add]
    exact congrArg f ih

theorem repeat_succ' {α : Type} (f : α → α) (n : Nat) (x : α) :
    Nat.repeat f (n + 1) x = Nat.repeat f n (f x) :=
  repeat_add f n 1 x

/-! ### The unreduced step on `Nat` -/

/-- The step without the reduction modulo `2^64`. -/
def G (z : Nat) : Nat := z * 6364136223846793005 + 1442695040888963407

/-- Multiplier of `G` iterated `2^m` times. -/
def A : Nat → Nat
  | 0 => 6364136223846793005
  | m + 1 => A m * A m

/-- Increment of `G` iterated `2^m` times. -/
def C : Nat → Nat
  | 0 => 1442695040888963407
  | m + 1 => C m * A m + C m

theorem repeat_G_two_pow (m z : Nat) : Nat.repeat G (2 ^ m) z = z * A m + C m := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [Nat.pow_succ, Nat.mul_two, repeat_add, ih, ih]
    simp only [A, C]
    grind

theorem A_eq (m : Nat) : ∃ t, A m = 2 ^ (m + 2) * t + 1 := by
  induction m with
  | zero => exact ⟨1591034055961698251, rfl⟩
  | succ m ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨2 ^ (m + 1) * t * t + t, ?_⟩
    simp only [A, ht]
    grind

theorem C_eq (m : Nat) : ∃ u, C m = 2 ^ (m + 1) * u + 2 ^ m := by
  induction m with
  | zero => exact ⟨721347520444481703, rfl⟩
  | succ m ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨t, ht⟩ := A_eq m
    refine ⟨2 ^ (m + 1) * t * u + 2 ^ m * t + u, ?_⟩
    simp only [C, hu, ht]
    grind

/-- `G` iterated `2^m` times adds `2^m` modulo `2^(m+1)`. -/
theorem repeat_G_two_pow_eq (m z : Nat) :
    ∃ v, Nat.repeat G (2 ^ m) z = z + 2 ^ m + 2 ^ (m + 1) * v := by
  obtain ⟨t, ht⟩ := A_eq m
  obtain ⟨u, hu⟩ := C_eq m
  refine ⟨2 * z * t + u, ?_⟩
  rw [repeat_G_two_pow, ht, hu]
  grind

/-- Every residue modulo `2^m` is reached from every start within `2^m` steps. -/
theorem reach_mod (m : Nat) :
    ∀ x y, ∃ k, k < 2 ^ m ∧ Nat.repeat G k x % 2 ^ m = y % 2 ^ m := by
  induction m with
  | zero => intro x y; exact ⟨0, by decide, by rw [Nat.pow_zero, Nat.mod_one, Nat.mod_one]⟩
  | succ m ih =>
    intro x y
    obtain ⟨k, hk, h⟩ := ih x y
    have hP : 0 < 2 ^ m := Nat.two_pow_pos m
    have hy := @Nat.mod_mul (2 ^ m) 2 y
    rw [Nat.pow_succ]
    by_cases hb : Nat.repeat G k x / 2 ^ m % 2 = y / 2 ^ m % 2
    · refine ⟨k, by omega, ?_⟩
      rw [Nat.mod_mul, hy, h, hb]
    · obtain ⟨v, hv⟩ := repeat_G_two_pow_eq m (Nat.repeat G k x)
      refine ⟨2 ^ m + k, by omega, ?_⟩
      rw [repeat_add, hv, Nat.pow_succ, Nat.add_mul_mod_self_left, Nat.mod_mul, hy,
        Nat.add_mod_right, Nat.add_div_right _ hP, h]
      have hb' : (Nat.repeat G k x / 2 ^ m + 1) % 2 = y / 2 ^ m % 2 := by omega
      rw [hb']

end LcgPeriod

open LcgPeriod in
theorem toNat_repeat_lcgStep (k : Nat) (x : UInt64) :
    (Nat.repeat lcgStep k x).toNat = Nat.repeat G k x.toNat % 2 ^ 64 := by
  induction k with
  | zero => exact (Nat.mod_eq_of_lt x.toNat_lt).symm
  | succ k ih =>
    show (lcgStep (Nat.repeat lcgStep k x)).toNat = G (Nat.repeat G k x.toNat) % 2 ^ 64
    have ha : (6364136223846793005 : UInt64).toNat = 6364136223846793005 := rfl
    have hc : (1442695040888963407 : UInt64).toNat = 1442695040888963407 := rfl
    rw [lcgStep, UInt64.toNat_add, UInt64.toNat_mul, ih, ha, hc, Nat.mod_mul_mod,
      Nat.mod_add_mod]
    rfl

/-- Full period: every state is reached from every state within `2^64` steps. -/
theorem lcg_full_period (x y : UInt64) : ∃ k, k < 2 ^ 64 ∧ Nat.repeat lcgStep k x = y := by
  obtain ⟨k, hk, h⟩ := LcgPeriod.reach_mod 64 x.toNat y.toNat
  refine ⟨k, hk, UInt64.toNat_inj.mp ?_⟩
  rw [toNat_repeat_lcgStep, h, Nat.mod_eq_of_lt y.toNat_lt]

/-- The 32-bit draw of a state whose upper half is `i` is `i`. -/
theorem shiftLeft_32_draw (i : UInt32) : ((i.toUInt64 <<< 32) >>> 32).toUInt32 = i := by
  apply UInt32.toNat_inj.mp
  have hi := i.toNat_lt
  have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft,
    UInt32.toNat_toUInt64, h32, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  simp only [Nat.reducePow] at hi ⊢
  omega

/-- Every value `i < n` of the reduced 32-bit draw `(state >>> 32).toUInt32 % n` occurs
  after `k + 1` steps for some `k < 2^64`. (`0 < n` follows from `i < n`.) -/
theorem lcg_hits_every_draw (n i : UInt32) (hi : i < n) (x : UInt64) :
    ∃ k, k < 2 ^ 64 ∧ ((Nat.repeat lcgStep (k + 1) x) >>> 32).toUInt32 % n = i := by
  obtain ⟨k, hk, h⟩ := lcg_full_period (lcgStep x) (i.toUInt64 <<< 32)
  refine ⟨k, hk, ?_⟩
  rw [LcgPeriod.repeat_succ', h, shiftLeft_32_draw]
  exact UInt32.mod_eq_of_lt hi

/-- The same statement for `Generator.nextRandom32`: drawing from the state reached after
  `k` steps (the state after `k` draws, by `nextRandom32_snd_eq_lcgStep`) yields `i`
  modulo `n` for some `k < 2^64`. -/
theorem nextRandom32_hits_every_draw (n i : UInt32) (hi : i < n) (x : Generator) :
    ∃ k, k < 2 ^ 64 ∧ (Generator.nextRandom32 (Nat.repeat lcgStep k x)).1 % n = i :=
  lcg_hits_every_draw n i hi x

end LeanKissat
