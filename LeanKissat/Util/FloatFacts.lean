/-
Facts about Lean's model of `Float` (IEEE binary64, `Float.Model`).

Only core is imported. The model in core ships no lemmas about its operations; this file proves
the ones the port needs:

* The comparisons are irreflexive and asymmetric (also with NaN).
* The encoding: every bit pattern unpacks to NaN, an infinity, a zero or a canonical finite float
  (`unpack_cases`, `Canon`), and packing and unpacking a canonical float gives it back (`rt_finite`).
* Rounding: `roundWithAccuracy` returns a zero or a canonical finite float whose value is the
  mantissa rounded to nearest-even at the target exponent (`rwa_spec`), with the value bounds
  `rwa_lo`, `rwa_up` and `rwa_half` against any canonical float (values in `Rat`, `fval`).
  Through them: `+` of positive floats (`add_ge`), `/` (`div_le`), `*` (`mul_lt`), and
  `UInt64.toFloat` (`zeroPos_ofNat`); signs are kept by `+ - * /` on nonnegative floats
  (`nonNeg_add`, `nonNeg_sub`, `nonNeg_mul`, `nonNeg_div`).
* The score table of the walker (`init_score_table`): `1 / cb` is at most `1/2` for `cb ≥ 2`
  (`smallBase_inv`), and multiplying by it makes a positive float smaller or zero
  (`score_step`, measured by `nv`, the value in units of the smallest subnormal).
* Conversions: `UInt64.toFloat` is exact below `2 ^ 53` (`ofNat_exact`) and at least `1` for
  positive numbers (`ofNat_atLeast_one`), `toUInt64` of a float at least `n` is at least `n`
  (`toUInt64_ge`), and `sqrt` of a float at least `1` is at least `1` (`sqrt_atLeast_one`).
  Together: the delta `int * scale` of `UPDATE_CONFLICT_LIMIT` is at least `int` when the count is
  positive (`delta_linear_ge`, `delta_sqrt_ge`).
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

/-- A comparison of floats by `<` with a tie-break is asymmetric if the tie-break is (with NaN
  too: incomparable floats go to the tie-break both ways). -/
theorem Float.lex_asymm {u v : Float} {t t' : Bool} (ht : t = true → t' = false)
    (h : (if u < v then true else if u > v then false else t) = true) :
    (if v < u then true else if v > u then false else t') = false := by
  simp only [gt_iff_lt] at h ⊢
  by_cases h1 : u < v
  · rw [ite_eq_right (Float.lt_asymm h1), ite_eq_left h1]
  · by_cases h2 : v < u
    · rw [ite_eq_right h1, ite_eq_left h2] at h; exact absurd h (by decide)
    · rw [ite_eq_right h1, ite_eq_right h2] at h; rw [ite_eq_right h2, ite_eq_right h1]; exact ht h

namespace FloatFacts


/-! ### The binary64 encoding -/

/-- A finite binary64 float in canonical form: a mantissa of at most 53 bits, at least the minimal
  exponent, and a full mantissa above it (normal) or the minimal exponent (subnormal). The exponent
  may exceed the range (`pack` then overflows to infinity). -/
def Canon (m : Nat) (e : Int) : Prop := m < 2 ^ 53 ∧ -1074 ≤ e ∧ (e = -1074 ∨ 2 ^ 52 ≤ m)

theorem targetExponent_eq (t : Int) : Format.binary64.targetExponent t = max (t - 53) (-1074) := rfl

theorem unpackSign_packComponents {spec : Format} {sign exponent mantissa} :
    unpackSign (packComponents spec sign exponent mantissa) = sign.toBitVec := by
  ext i hi
  simp only [unpackSign, packComponents, BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), BitVec.getLsbD_eq_getElem (by omega)]
  congr 1; omega

@[simp] theorem ofBitVec_toBitVec (s : Sign) : Sign.ofBitVec s.toBitVec = s := by cases s <;> rfl

theorem finite_congr {s : Sign} {m m' : Nat} {e e' : Int} {h : 0 < m} {h' : 0 < m'} (hm : m = m')
    (he : e = e') : UnpackedFloat.finite s m e h = .finite s m' e' h' := by
  subst hm; subst he; rfl

/-- Packing and unpacking (the result of every operation on `Float`). -/
def rt (u : UnpackedFloat) : UnpackedFloat :=
  UnpackedFloat.unpack Format.binary64 (UnpackedFloat.pack Format.binary64 u)

theorem rt_zero (s : Sign) : rt (.zero s) = .zero s := by
  unfold rt UnpackedFloat.pack packedZero UnpackedFloat.unpack
  simp [unpackSign_packComponents]

theorem rt_inf (s : Sign) : rt (.infinity s) = .infinity s := by
  unfold rt UnpackedFloat.pack packedInfinity UnpackedFloat.unpack
  simp [unpackSign_packComponents]

theorem rt_nan : rt .notANumber = .notANumber := by
  unfold rt UnpackedFloat.pack packedNaN UnpackedFloat.unpack
  simp only [unpackExponent_packComponents, unpackMantissa_packComponents]
  have : ¬ (1#52 <<< (52 - 1) = 0#52) := by decide
  simp only [↓reduceIte, this]

theorem rt_finite_big (s : Sign) (m : Nat) (e : Int) (h : 0 < m) (hr : 972 ≤ e) :
    rt (.finite s m e h) = .infinity s := by
  unfold rt UnpackedFloat.pack
  rw [ite_eq_left (by simp [Format.exponentBias]; omega)]
  exact rt_inf s

theorem rt_finite (s : Sign) (m : Nat) (e : Int) (h : 0 < m) (hc : Canon m e) (hr : e ≤ 971) :
    rt (.finite s m e h) = .finite s m e h := by
  obtain ⟨h1, h2, h3⟩ := hc
  unfold rt UnpackedFloat.pack
  dsimp only
  rw [ite_eq_right (by simp [Format.exponentBias]; omega)]
  by_cases hn : m.log2 + 1 = Format.binary64.mantissaBits
  · rw [ite_eq_left hn]
    have hm : 2 ^ 52 ≤ m := by
      have := (Nat.le_log2 (n := m) (k := 52) (by omega)).1
      simp [Format.mantissaBits] at hn; omega
    unfold UnpackedFloat.unpack
    simp only [unpackExponent_packComponents, unpackMantissa_packComponents, unpackSign_packComponents,
      ofBitVec_toBitVec]
    have hb : (e + ↑Format.binary64.exponentBias + ↑Format.binary64.mantissaBitsWithoutImplicit).toNat
        = (e + 1075).toNat := by simp [Format.exponentBias]; omega
    rw [hb]
    have e1 : ¬ BitVec.ofNat Format.binary64.exponentBits (e + 1075).toNat = -1#_ := by
      rw [BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]
      simp; omega
    have e2 : ¬ BitVec.ofNat Format.binary64.exponentBits (e + 1075).toNat = 0#_ := by
      rw [BitVec.toNat_eq, BitVec.toNat_ofNat]; simp; omega
    rw [ite_eq_right e1, ite_eq_right e2]
    apply finite_congr
    · rw [BitVec.toNat_append_eq_mul_add, BitVec.toNat_ofNat]; simp; omega
    · rw [BitVec.toNat_ofNat]; simp [Format.exponentBias]; omega
  · rw [ite_eq_right hn]
    have hm : m < 2 ^ 52 := by
      have := (Nat.log2_lt (n := m) (k := 52) (by omega)).2
      have := (Nat.log2_lt (n := m) (k := 53) (by omega)).2 h1
      simp [Format.mantissaBits] at hn
      exact (Nat.log2_lt (n := m) (k := 52) (by omega)).1 (by omega)
    have he : e = -1074 := by omega
    unfold UnpackedFloat.unpack
    simp only [unpackExponent_packComponents, unpackMantissa_packComponents, unpackSign_packComponents,
      ofBitVec_toBitVec]
    have e1 : ¬ (0#Format.binary64.exponentBits) = -1#_ := by decide
    have e3 : ¬ BitVec.ofNat 52 m = 0#52 := by
      rw [BitVec.toNat_eq, BitVec.toNat_ofNat]; simp; omega
    rw [ite_eq_right e1]
    simp only [↓reduceIte, e3, ↓reduceDIte]
    apply finite_congr
    · rw [BitVec.toNat_ofNat]; simp; omega
    · simp [Format.exponentBias]; omega

/-- Every bit pattern unpacks to NaN, an infinity, a zero, or a canonical finite float with an
  exponent in range. -/
theorem unpack_cases (b : BitVec Format.binary64.numBits) :
    UnpackedFloat.unpack Format.binary64 b = .notANumber ∨
    (∃ s, UnpackedFloat.unpack Format.binary64 b = .infinity s) ∨
    (∃ s, UnpackedFloat.unpack Format.binary64 b = .zero s) ∨
    ∃ s m e h, UnpackedFloat.unpack Format.binary64 b = .finite s m e h ∧ Canon m e ∧ e ≤ 971 := by
  unfold UnpackedFloat.unpack
  dsimp only
  split
  · split
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inl rfl
  · rename_i hne
    split
    · rename_i h0
      split
      · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
      · rename_i hm0
        refine Or.inr (Or.inr (Or.inr ⟨_, _, _, ?_, rfl, ?_, ?_⟩))
        · exact Nat.pos_of_ne_zero (fun e => hm0 (BitVec.eq_of_toNat_eq (by rw [e]; rfl)))
        · have h1 := (unpackMantissa b).isLt
          have h2 : (unpackExponent b).toNat = 0 := by rw [h0]; rfl
          simp only [Format.exponentBias] at h1 h2 ⊢
          refine ⟨by omega, by omega, Or.inl (by omega)⟩
        · have h2 : (unpackExponent b).toNat = 0 := by rw [h0]; rfl
          simp only [Format.exponentBias] at h2 ⊢
          omega
    · rename_i h0
      refine Or.inr (Or.inr (Or.inr ⟨_, _, _, ?_, rfl, ?_, ?_⟩))
      · rw [BitVec.toNat_append_eq_mul_add]; have : (1#1).toNat = 1 := rfl; rw [this]; omega
      · have h1 := (unpackMantissa b).isLt
        have h3 : (unpackExponent b).toNat ≠ 0 := by
          intro e; apply h0; exact BitVec.eq_of_toNat_eq (by rw [e]; rfl)
        rw [BitVec.toNat_append_eq_mul_add]
        simp only [Format.exponentBias] at h1 ⊢
        have : (1#1).toNat = 1 := rfl
        rw [this]
        refine ⟨by omega, by omega, Or.inr (by omega)⟩
      · have h1 := (unpackExponent b).isLt
        have h3 : (unpackExponent b).toNat ≠ 2047 := by
          intro e; apply hne
          apply BitVec.eq_of_toNat_eq
          rw [e, BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]; rfl
        simp only [Format.exponentBias] at h1 h3 ⊢
        omega

/-- Packing a finite float of sign `s` and unpacking yields an infinity, a zero or a finite float,
  all of sign `s` (whether or not the input was canonical). -/
theorem ex_finite (s : Sign) (m : Nat) (e : Int) (h : 0 < m) :
    ∃ m' e' h', UnpackedFloat.finite s m e h = .finite s m' e' h' := ⟨m, e, h, rfl⟩

theorem rt_finite_sign (s : Sign) (m : Nat) (e : Int) (h : 0 < m) :
    rt (.finite s m e h) = .infinity s ∨ rt (.finite s m e h) = .zero s ∨
    ∃ m' e' h', rt (.finite s m e h) = .finite s m' e' h' := by
  unfold rt UnpackedFloat.pack
  dsimp only
  split
  · exact Or.inl (rt_inf s)
  next hb =>
    have hx : ∀ x : Nat, x + 1 < 2 ^ 11 → ¬ BitVec.ofNat 11 x = -1#11 := by
      intro x hx e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes] at this
      omega
    split
    · unfold UnpackedFloat.unpack
      simp only [unpackExponent_packComponents, unpackMantissa_packComponents, unpackSign_packComponents,
        ofBitVec_toBitVec]
      rw [ite_eq_right (hx _ (by omega))]
      split
      · split
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (ex_finite _ _ _ _))
      · exact Or.inr (Or.inr (ex_finite _ _ _ _))
    · unfold UnpackedFloat.unpack
      simp only [unpackExponent_packComponents, unpackMantissa_packComponents, unpackSign_packComponents,
        ofBitVec_toBitVec]
      rw [ite_eq_right (by decide)]
      split
      · split
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (ex_finite _ _ _ _))
      · exact Or.inr (Or.inr (ex_finite _ _ _ _))

/-! ### Rounding the mantissa -/

/-- The exact value `a / b` (scaled to the exponent of `em`) lies in the interval described by the
  mantissa and the residual bits of `em`. -/
def EA (a b : Nat) (em : ExtendedMantissa) : Prop :=
  match em.roundBit, em.stickyBit with
  | false, false => a = em.mantissa * b
  | false, true => em.mantissa * b < a ∧ 2 * a < 2 * (em.mantissa * b) + b
  | true, false => 2 * a = 2 * (em.mantissa * b) + b
  | true, true => 2 * (em.mantissa * b) + b < 2 * a ∧ a < em.mantissa * b + b

theorem EA.bounds {a b : Nat} {em : ExtendedMantissa} (h : EA a b em) (hb : 0 < b) :
    em.mantissa * b ≤ a ∧ a < em.mantissa * b + b := by
  unfold EA at h
  split at h <;> omega

theorem EA.shiftRightOne {a b : Nat} {em : ExtendedMantissa} (h : EA a b em) (hb : 0 < b) :
    EA a (2 * b) em.shiftRightOne := by
  obtain ⟨M, r, st⟩ := em
  have hM : M * b = 2 * ((M / 2) * b) + (M % 2) * b := by
    conv => lhs; rw [← Nat.div_add_mod M 2]
    rw [Nat.add_mul, Nat.mul_assoc]
  have hq : M / 2 * (2 * b) = 2 * ((M / 2) * b) := by
    rw [Nat.mul_left_comm]
  unfold EA at h ⊢
  simp only [ExtendedMantissa.shiftRightOne] at h ⊢
  rw [hq]
  rcases Nat.mod_two_eq_zero_or_one M with h2 | h2
  · rw [h2, Nat.zero_mul, Nat.add_zero] at hM
    have : (M % 2 != 0) = false := by simp [h2]
    rw [this]
    cases r <;> cases st <;> simp only [Bool.or_false, Bool.or_true] at h ⊢ <;> omega
  · rw [h2, Nat.one_mul] at hM
    have : (M % 2 != 0) = true := by simp [h2]
    rw [this]
    cases r <;> cases st <;> simp only [Bool.or_false, Bool.or_true] at h ⊢ <;> omega

theorem shiftRight_succ (em : ExtendedMantissa) (n : Nat) :
    em >>> (n + 1) = (em >>> n).shiftRightOne := rfl

theorem EA.shiftRight {a b : Nat} {em : ExtendedMantissa} (h : EA a b em) (hb : 0 < b) (n : Nat) :
    EA a (b * 2 ^ n) (em >>> n) := by
  induction n with
  | zero => simp only [Nat.pow_zero, Nat.mul_one]; exact h
  | succ n ih =>
    rw [shiftRight_succ, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    exact ih.shiftRightOne (Nat.mul_pos hb (Nat.two_pow_pos n))

theorem mantissa_shiftRight (em : ExtendedMantissa) (n : Nat) :
    (em >>> n).mantissa = em.mantissa / 2 ^ n := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [shiftRight_succ]
    simp only [ExtendedMantissa.shiftRightOne, ih, Nat.pow_succ, Nat.div_div_eq_div_mul]

/-- Round to nearest, ties to even. -/
theorem roundedMantissa_eq (em : ExtendedMantissa) :
    em.roundedMantissa = match em.roundBit, em.stickyBit with
      | false, _ => em.mantissa
      | true, false => em.mantissa + em.mantissa % 2
      | true, true => em.mantissa + 1 := by
  obtain ⟨M, r, st⟩ := em
  cases r <;> cases st <;> rfl

theorem rounded_range (em : ExtendedMantissa) :
    em.mantissa ≤ em.roundedMantissa ∧ em.roundedMantissa ≤ em.mantissa + 1 := by
  rw [roundedMantissa_eq]
  split <;> omega

/-- Rounding does not go below a grid point below the exact value. -/
theorem EA.le_rounded {a b : Nat} {em : ExtendedMantissa} (h : EA a b em) (hb : 0 < b)
    (k : Nat) (hk : k * b ≤ a) : k ≤ em.roundedMantissa := by
  have h1 := h.bounds hb
  have h2 := rounded_range em
  have : k < em.mantissa + 1 := by
    apply Nat.lt_of_not_le; intro hle
    have := Nat.mul_le_mul_right b hle
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  omega

/-- Rounding does not go above a grid point above the exact value. -/
theorem EA.rounded_le {a b : Nat} {em : ExtendedMantissa} (h : EA a b em) (hb : 0 < b)
    (k : Nat) (hk : a ≤ k * b) : em.roundedMantissa ≤ k := by
  have h1 := h.bounds hb
  obtain ⟨M, r, st⟩ := em
  simp only at h1
  have hMk : M ≤ k := by
    apply Nat.le_of_not_lt; intro hlt
    have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    omega
  unfold EA at h
  rw [roundedMantissa_eq]
  rcases Nat.lt_or_eq_of_le hMk with hlt | heq
  · cases r <;> cases st <;> simp only at h ⊢ <;> omega
  · subst heq
    cases r <;> cases st <;> simp only at h ⊢ <;> omega

/-- Rounding a value of at most half of a positive grid point stays below it. -/
theorem EA.rounded_lt_of_half {a b : Nat} {em : ExtendedMantissa} (h : EA a b em) (hb : 0 < b)
    (K : Nat) (hK : 1 ≤ K) (hk : 2 * a ≤ K * b) : em.roundedMantissa < K := by
  have h1 := h.bounds hb
  obtain ⟨M, r, st⟩ := em
  simp only at h1
  have hM : 2 * M ≤ K := by
    apply Nat.le_of_not_lt; intro hlt
    have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul, Nat.mul_assoc] at this
    omega
  unfold EA at h
  rw [roundedMantissa_eq]
  cases r <;> cases st <;> simp only at h ⊢
  · omega
  · omega
  · -- tie: `2a = 2Mb + b ≤ Kb`, so `2M + 1 ≤ K`
    have : 2 * M + 1 ≤ K := by
      apply Nat.le_of_not_lt; intro hlt
      have := Nat.mul_le_mul_right b (Nat.le_of_lt_succ hlt)
      rw [Nat.mul_assoc] at this
      omega
    have := Nat.mod_two_eq_zero_or_one M
    omega
  · have : 2 * M + 1 < K := by
      apply Nat.lt_of_not_le; intro hle
      have := Nat.mul_le_mul_right b hle
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at this
      omega
    omega


/-! ### The rounding function `roundWithAccuracy` -/

theorem mantissa_ofMantissaAndAccuracy (m : Nat) (acc : Accuracy) :
    (ExtendedMantissa.ofMantissaAndAccuracy m acc).mantissa = m := by
  unfold ExtendedMantissa.ofMantissaAndAccuracy
  split <;> rfl

theorem div_two_pow_lt {m k j : Nat} (h : m < 2 ^ (k + j)) : m / 2 ^ k < 2 ^ j := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add, Nat.add_comm]; exact h

theorem le_div_two_pow {m k j : Nat} (h : 2 ^ (k + j) ≤ m) : 2 ^ j ≤ m / 2 ^ k := by
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos k), ← Nat.pow_add, Nat.add_comm]; exact h

theorem two_pow_le_two_pow {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h

/-- The exponent `roundWithAccuracy` shifts a mantissa to. -/
theorem target_eq (m : Nat) (E : Int) :
    Format.binary64.targetExponent (totalExponent m E) = max (m.log2 + 1 + E - 53) (-1074) := rfl

/-- The first shift of `roundWithAccuracy`: when the exponent is not too large, the target
  exponent is at least the exponent and the shifted mantissa has at most 53 bits, and exactly 53
  bits above the minimal exponent. -/
theorem first_shift (m : Nat) (E : Int) (hP : E ≤ -1074 ∨ 2 ^ 52 ≤ m) :
    let T := max (m.log2 + 1 + E - 53) (-1074)
    E ≤ T ∧ m / 2 ^ (T - E).toNat < 2 ^ 53 ∧ (-1074 < T → 2 ^ 52 ≤ m / 2 ^ (T - E).toNat) := by
  intro T
  have h1 := @Nat.lt_log2_self m
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    have : T = -1074 := by simp only [T, Nat.log2_zero]; omega
    refine ⟨by omega, by simp, fun h => by omega⟩
  have h2 := Nat.log2_self_le (Nat.ne_of_gt h0)
  have hL : 52 ≤ m.log2 ∨ E ≤ -1074 := by
    rcases hP with hP | hP
    · exact Or.inr hP
    · exact Or.inl ((Nat.le_log2 (Nat.ne_of_gt h0)).2 hP)
  refine ⟨by omega, ?_, ?_⟩
  · apply div_two_pow_lt
    exact Nat.lt_of_lt_of_le h1 (two_pow_le_two_pow (by omega))
  · intro hT
    apply le_div_two_pow
    exact Nat.le_trans (two_pow_le_two_pow (by omega)) h2

/-- The second shift of `roundWithAccuracy` (after rounding): nothing to do unless the rounding
  carried into a 54th bit. -/
theorem second_shift (R : Nat) (T : Int) (hT : -1074 ≤ T) :
    (R < 2 ^ 53 → (max (R.log2 + 1 + T - 53) (-1074) - T).toNat = 0) ∧
    (R = 2 ^ 53 → (max (R.log2 + 1 + T - 53) (-1074) - T).toNat = 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases Nat.eq_zero_or_pos R with h0 | h0
    · subst h0; simp only [Nat.log2_zero]; omega
    · have := (Nat.log2_lt (Nat.ne_of_gt h0)).2 h
      omega
  · subst h; rw [Nat.log2_two_pow]; omega

theorem shiftRight_zero (em : ExtendedMantissa) : em >>> 0 = em := rfl

theorem shiftRight_one (em : ExtendedMantissa) : em >>> 1 = em.shiftRightOne := rfl

/-- The specification of `roundWithAccuracy` in binary64 when the exponent is not too large
  (`hP`): the result is a zero (the rounded mantissa is `0`) or a canonical finite float whose value
  is the rounded mantissa at the target exponent `T`. -/
theorem rwa_spec (s : Sign) (m : Nat) (E : Int) (acc : Accuracy) (hP : E ≤ -1074 ∨ 2 ^ 52 ≤ m) :
    let T := max (m.log2 + 1 + E - 53) (-1074)
    let em := ExtendedMantissa.ofMantissaAndAccuracy m acc >>> (T - E).toNat
    E ≤ T ∧ em.mantissa < 2 ^ 53 ∧ (-1074 < T → 2 ^ 52 ≤ em.mantissa) ∧
    ((em.roundedMantissa = 0 ∧ roundWithAccuracy Format.binary64 s m E acc = .zero s) ∨
     (∃ m' e' h, roundWithAccuracy Format.binary64 s m E acc = .finite s m' e' h ∧ Canon m' e' ∧
        T ≤ e' ∧ m' * 2 ^ (e' - T).toNat = em.roundedMantissa)) := by
  intro T em
  obtain ⟨hET, hlt, hge⟩ := first_shift m E hP
  have hem : em.mantissa = m / 2 ^ (T - E).toNat := by
    simp only [em, mantissa_shiftRight, mantissa_ofMantissaAndAccuracy]
  rw [← hem] at hlt hge
  refine ⟨hET, hlt, hge, ?_⟩
  have hR := rounded_range em
  have hTT : E + ((T - E).toNat : Int) = T := by omega
  have hT1 : -1074 ≤ T := by omega
  unfold roundWithAccuracy shiftToTargetExponent shiftToExponent
  dsimp only
  rw [target_eq m E, show max (m.log2 + 1 + E - 53) (-1074) = T from rfl,
    show ExtendedMantissa.ofMantissaAndAccuracy m acc >>> (T - E).toNat = em from rfl]
  simp only [hTT, target_eq]
  rw [show ExtendedMantissa.ofMantissaAndAccuracy em.roundedMantissa Accuracy.exact =
    ⟨em.roundedMantissa, false, false⟩ from rfl]
  have hs := second_shift em.roundedMantissa T hT1
  rcases Nat.lt_or_ge em.roundedMantissa (2 ^ 53) with h53 | h53
  · simp only [hs.1 h53, shiftRight_zero]
    split
    · rename_i h0; exact Or.inl ⟨h0, rfl⟩
    · rename_i h0
      refine Or.inr ⟨_, _, ?_, rfl, ⟨h53, by omega, ?_⟩, by omega, by simp⟩
      · exact Nat.pos_of_ne_zero h0
      by_cases hT : T = -1074
      · exact Or.inl (by omega)
      · exact Or.inr (by have := hge (by omega); omega)
  · have he : em.roundedMantissa = 2 ^ 53 := by omega
    simp only [hs.2 he, shiftRight_one]
    simp only [ExtendedMantissa.shiftRightOne, he]
    refine Or.inr ⟨_, _, ?_, rfl, ⟨by decide, by omega, Or.inr (by decide)⟩, by omega, ?_⟩
    · decide
    have : (T + ((1 : Nat) : Int) - T).toNat = 1 := by omega
    rw [this]


/-! ### Values -/

/-- `2 ^ e` as a rational number. -/
def p2 (e : Int) : Rat := (2 : Rat) ^ e

theorem p2_pos (e : Int) : 0 < p2 e := Rat.zpow_pos (by decide)

theorem p2_add (e f : Int) : p2 (e + f) = p2 e * p2 f := Rat.zpow_add (by decide) e f

theorem p2_nat (n : Nat) : p2 n = ((2 ^ n : Nat) : Rat) := by
  unfold p2; rw [Rat.zpow_natCast]; push_cast; rfl

/-- The value `m * 2 ^ e` of a positive finite float with mantissa `m` and exponent `e`. -/
def fval (m : Nat) (e : Int) : Rat := m * p2 e

theorem fval_nonneg (m : Nat) (e : Int) : 0 ≤ fval m e :=
  Rat.mul_nonneg (by exact_mod_cast Nat.zero_le m) (Rat.le_of_lt (p2_pos e))

theorem fval_pos {m : Nat} (h : 0 < m) (e : Int) : 0 < fval m e :=
  Rat.mul_pos (by exact_mod_cast h) (p2_pos e)

/-- Rescaling a value to a smaller exponent. -/
theorem fval_shift (m : Nat) {e w : Int} (h : w ≤ e) : fval m e = fval (m * 2 ^ (e - w).toNat) w := by
  unfold fval
  have : e = ((e - w).toNat : Nat) + w := by omega
  conv => lhs; rw [this]
  rw [p2_add, p2_nat]; push_cast; rw [Rat.mul_assoc]

theorem cast_mul_p2_le_iff (x y : Nat) (e : Int) : (x : Rat) * p2 e ≤ y * p2 e ↔ x ≤ y :=
  ⟨fun h => Rat.natCast_le_natCast.1 (Rat.le_of_mul_le_mul_right h (p2_pos e)),
   fun h => Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h) (Rat.le_of_lt (p2_pos e))⟩

theorem cast_mul_p2_lt_iff (x y : Nat) (e : Int) : (x : Rat) * p2 e < y * p2 e ↔ x < y := by
  rw [Rat.mul_lt_mul_right (p2_pos e)]; exact Rat.natCast_lt_natCast

theorem fval_le_iff (x y : Nat) (e : Int) : fval x e ≤ fval y e ↔ x ≤ y := cast_mul_p2_le_iff x y e

theorem fval_lt_iff (x y : Nat) (e : Int) : fval x e < fval y e ↔ x < y := cast_mul_p2_lt_iff x y e

/-- The magnitude of an unpacked float (`0` for zeros, infinities and NaN). -/
def mag : UnpackedFloat → Rat
  | .finite _ m e _ => fval m e
  | _ => 0

/-! ### Rounding with values -/

/-- The value of the result of `roundWithAccuracy` is the rounded mantissa at the target exponent. -/
theorem rwa_mag (s : Sign) (m : Nat) (E : Int) (acc : Accuracy) (hP : E ≤ -1074 ∨ 2 ^ 52 ≤ m) :
    mag (roundWithAccuracy Format.binary64 s m E acc) =
      fval (ExtendedMantissa.ofMantissaAndAccuracy m acc >>>
        (max (m.log2 + 1 + E - 53) (-1074) - E).toNat).roundedMantissa (max (m.log2 + 1 + E - 53) (-1074)) := by
  obtain ⟨_, _, _, h⟩ := rwa_spec s m E acc hP
  rcases h with ⟨h0, h1⟩ | ⟨m', e', _, h1, _, h3, h4⟩
  · rw [h1, h0]; simp [mag, fval]
  · rw [h1, mag, ← h4, fval_shift m' h3]

theorem rwa_shape (s : Sign) (m : Nat) (E : Int) (acc : Accuracy) (hP : E ≤ -1074 ∨ 2 ^ 52 ≤ m) :
    roundWithAccuracy Format.binary64 s m E acc = .zero s ∨
    ∃ m' e' h', roundWithAccuracy Format.binary64 s m E acc = .finite s m' e' h' ∧ Canon m' e' := by
  obtain ⟨_, _, _, h⟩ := rwa_spec s m E acc hP
  rcases h with ⟨_, h1⟩ | ⟨m', e', h', h1, h2, _⟩
  · exact Or.inl h1
  · exact Or.inr ⟨m', e', h', h1, h2⟩

/-- Cancelling an exact value `y / x * 2 ^ E` against a grid point `K * 2 ^ T` with `T = E + k`. -/
theorem grid_le_iff (K k : Nat) (E T : Int) (hT : T = E + k) (x y : Nat) :
    (K : Rat) * p2 T * x ≤ y * p2 E ↔ K * 2 ^ k * x ≤ y := by
  have e1 : (K : Rat) * p2 T * x = ((K * 2 ^ k * x : Nat) : Rat) * p2 E := by
    rw [hT, p2_add, p2_nat]; push_cast; grind
  rw [e1]; exact cast_mul_p2_le_iff _ _ E

theorem le_grid_iff (K k : Nat) (E T : Int) (hT : T = E + k) (x y : Nat) :
    (y : Rat) * p2 E ≤ K * p2 T * x ↔ y ≤ K * 2 ^ k * x := by
  have e1 : (K : Rat) * p2 T * x = ((K * 2 ^ k * x : Nat) : Rat) * p2 E := by
    rw [hT, p2_add, p2_nat]; push_cast; grind
  rw [e1]; exact cast_mul_p2_le_iff _ _ E

/-- A grid point below the lowest normal float at the target exponent is below the result. -/
theorem below_grid (mc : Nat) (ec : Int) {T : Int} {R : Nat} (hc : Canon mc ec) (hce : ec < T) (hR : 2 ^ 52 ≤ R) :
    fval mc ec < fval R T := by
  rw [fval_shift R (show ec ≤ T by omega), fval_lt_iff]
  have h1 : 2 ^ 53 ≤ 2 ^ 52 * 2 ^ (T - ec).toNat := by
    rw [← Nat.pow_add]; exact two_pow_le_two_pow (by omega)
  have := Nat.mul_le_mul_right (2 ^ (T - ec).toNat) hR
  have := hc.1
  omega

/-- The exact value is at least the lowest normal float at the target exponent. -/
theorem exact_ge (E : Int) (a b : Nat) (hb : 0 < b) {T : Int} {k : Nat} {em : ExtendedMantissa} (hT : T = E + k)
    (hEA' : EA a (b * 2 ^ k) em) (h52 : 2 ^ 52 ≤ em.mantissa) :
    fval (2 ^ 52) T * b ≤ a * p2 E := by
  have h1 := (hEA'.bounds (Nat.mul_pos hb (Nat.two_pow_pos k))).1
  unfold fval
  apply (grid_le_iff _ k E T hT b a).2
  have := Nat.mul_le_mul_right (b * 2 ^ k) h52
  rw [Nat.mul_assoc, Nat.mul_comm (2 ^ k)]; omega

section RoundValue
variable (s : Sign) (m : Nat) (E : Int) (acc : Accuracy) (a b : Nat) (hb : 0 < b)
  (hEA : EA a b (ExtendedMantissa.ofMantissaAndAccuracy m acc)) (hP : E ≤ -1074 ∨ 2 ^ 52 ≤ m)
include hb hEA hP

/-- The common setting of the value lemmas: the exact value `a / b * 2 ^ E` in terms of the
  shifted extended mantissa at the target exponent `T`. -/
theorem rwa_setting :
    let T := max (m.log2 + 1 + E - 53) (-1074)
    let k := (T - E).toNat
    let em := ExtendedMantissa.ofMantissaAndAccuracy m acc >>> k
    EA a (b * 2 ^ k) em ∧ T = E + k ∧ em.mantissa < 2 ^ 53 ∧ (-1074 < T → 2 ^ 52 ≤ em.mantissa) := by
  intro T k em
  obtain ⟨h1, h2, h3, _⟩ := rwa_spec .positive m E acc hP
  exact ⟨hEA.shiftRight hb k, by omega, h2, h3⟩


variable (mc : Nat) (ec : Int)

/-- Rounding never goes below a float below the exact value. -/
theorem rwa_lo (hc : Canon mc ec) (hle : fval mc ec * b ≤ a * p2 E) :
    fval mc ec ≤ mag (roundWithAccuracy Format.binary64 s m E acc) := by
  rw [rwa_mag s m E acc hP]
  obtain ⟨hEA', hT, _, hge⟩ := rwa_setting m E acc a b hb hEA hP
  generalize max (m.log2 + 1 + E - 53) (-1074) = T at *
  generalize (T - E).toNat = k at *
  generalize ExtendedMantissa.ofMantissaAndAccuracy m acc >>> k = em at *
  by_cases hce : T ≤ ec
  · rw [fval_shift mc hce, fval_le_iff]
    apply hEA'.le_rounded (Nat.mul_pos hb (Nat.two_pow_pos k))
    rw [fval_shift mc hce] at hle
    have := (grid_le_iff _ k E T hT b a).1 hle
    rw [Nat.mul_comm b, ← Nat.mul_assoc]; exact this
  · exact Rat.le_of_lt (below_grid mc ec hc (by omega)
      (Nat.le_trans (hge (by have := hc.2.1; omega)) (rounded_range em).1))

/-- Rounding never goes above a float above the exact value. -/
theorem rwa_up (hc : Canon mc ec) (hle : a * p2 E ≤ fval mc ec * b) :
    mag (roundWithAccuracy Format.binary64 s m E acc) ≤ fval mc ec := by
  rw [rwa_mag s m E acc hP]
  obtain ⟨hEA', hT, _, hge⟩ := rwa_setting m E acc a b hb hEA hP
  generalize max (m.log2 + 1 + E - 53) (-1074) = T at *
  generalize (T - E).toNat = k at *
  generalize ExtendedMantissa.ofMantissaAndAccuracy m acc >>> k = em at *
  by_cases hce : T ≤ ec
  · rw [fval_shift mc hce, fval_le_iff]
    apply hEA'.rounded_le (Nat.mul_pos hb (Nat.two_pow_pos k))
    rw [fval_shift mc hce] at hle
    have := (le_grid_iff _ k E T hT b a).1 hle
    rw [Nat.mul_comm b, ← Nat.mul_assoc]; exact this
  · exfalso
    have hc2 : -1074 ≤ ec := hc.2.1
    have h52 := hge (by omega)
    have h1 := exact_ge E a b hb hT hEA' h52
    have h2 := below_grid mc ec (T := T) hc (by omega) (Nat.le_refl (2 ^ 52))
    have h3 := (Rat.mul_lt_mul_right (c := (b : Rat)) (by exact_mod_cast hb)).2 h2
    grind

/-- Rounding a value of at most half of a positive float stays below it. -/
theorem rwa_half (hc : Canon mc ec) (hmc : 0 < mc) (hle : 2 * (a * p2 E) ≤ fval mc ec * b) :
    mag (roundWithAccuracy Format.binary64 s m E acc) < fval mc ec := by
  rw [rwa_mag s m E acc hP]
  obtain ⟨hEA', hT, _, hge⟩ := rwa_setting m E acc a b hb hEA hP
  generalize max (m.log2 + 1 + E - 53) (-1074) = T at *
  generalize (T - E).toNat = k at *
  generalize ExtendedMantissa.ofMantissaAndAccuracy m acc >>> k = em at *
  by_cases hce : T ≤ ec
  · rw [fval_shift mc hce, fval_lt_iff]
    apply hEA'.rounded_lt_of_half (Nat.mul_pos hb (Nat.two_pow_pos k)) _
      (Nat.mul_pos hmc (Nat.two_pow_pos _))
    rw [fval_shift mc hce] at hle
    have e2 : (2 : Rat) * (a * p2 E) = ((2 * a : Nat) : Rat) * p2 E := by push_cast; grind
    rw [e2] at hle
    have := (le_grid_iff _ k E T hT b (2 * a)).1 hle
    rw [Nat.mul_comm b, ← Nat.mul_assoc]; exact this
  · exfalso
    have hc2 : -1074 ≤ ec := hc.2.1
    have h52 := hge (by omega)
    have h1 := exact_ge E a b hb hT hEA' h52
    have h2 := below_grid mc ec (T := T) hc (by omega) (Nat.le_refl (2 ^ 52))
    have h3 := (Rat.mul_lt_mul_right (c := (b : Rat)) (by exact_mod_cast hb)).2 h2
    have h4 : 0 ≤ (a : Rat) * p2 E := Rat.mul_nonneg (by exact_mod_cast Nat.zero_le a) (Rat.le_of_lt (p2_pos E))
    have : (a : Rat) * p2 E ≤ fval mc ec * b := by grind
    grind

end RoundValue


/-! ### Operations on positive finite floats -/

theorem normalize_pos (n : Nat) (w : Int) (z : Sign) (h : 0 < n) :
    normalize Format.binary64 (n : Int) w z = round Format.binary64 .positive n w := by
  unfold normalize
  have : compare (n : Int) 0 = .gt := by rw [Int.compare_eq_gt]; omega
  rw [this]; rfl

/-- `round` shifts the mantissa left to the target exponent first, so that `roundWithAccuracy`
  applies without a size condition. -/
theorem round_spec (s : Sign) (M : Nat) (hM : 0 < M) (w : Int) :
    ∃ M' E', round Format.binary64 s M w = roundWithAccuracy Format.binary64 s M' E' .exact ∧
      (E' ≤ -1074 ∨ 2 ^ 52 ≤ M') ∧ fval M' E' = fval M w := by
  let T := max (M.log2 + 1 + w - 53) (-1074)
  refine ⟨M <<< (w - T).toNat, w - ((w - T).toNat : Nat), rfl, ?_, ?_⟩
  · have h1 := Nat.log2_self_le (Nat.ne_of_gt hM)
    by_cases hw : w ≤ T
    · have : (w - T).toNat = 0 := by omega
      rw [this, Nat.shiftLeft_zero]
      by_cases hT : T = -1074
      · exact Or.inl (by omega)
      · refine Or.inr (Nat.le_trans (two_pow_le_two_pow ?_) h1)
        simp only [T] at hT hw; omega
    · by_cases hT : T = -1074
      · exact Or.inl (by omega)
      · refine Or.inr ?_
        rw [Nat.shiftLeft_eq]
        refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ h1)
        rw [← Nat.pow_add]; apply two_pow_le_two_pow
        simp only [T] at hT hw ⊢; omega
  · rw [fval_shift M (show w - ((w - T).toNat : Nat) ≤ w by omega), Nat.shiftLeft_eq]
    congr 3; omega

/-- The exact accuracy of a quotient. -/
theorem EA_div (a b : Nat) (hb : 0 < b) :
    EA a b (ExtendedMantissa.ofMantissaAndAccuracy (a / b) (accuracyOfFraction (a % b) b)) := by
  have h1 := Nat.div_add_mod a b
  have h2 := Nat.mod_lt a hb
  rw [Nat.mul_comm] at h1
  unfold accuracyOfFraction
  split
  · rename_i h0
    show a = a / b * b
    omega
  · rename_i h0
    cases hc : compare (2 * (a % b)) b
    · have := Nat.compare_eq_lt.1 hc
      show a / b * b < a ∧ 2 * a < 2 * (a / b * b) + b
      omega
    · have := Nat.compare_eq_eq.1 hc
      show 2 * a = 2 * (a / b * b) + b
      omega
    · have := Nat.compare_eq_gt.1 hc
      show 2 * (a / b * b) + b < 2 * a ∧ a < a / b * b + b
      omega

theorem EA_exact (M : Nat) : EA M 1 (ExtendedMantissa.ofMantissaAndAccuracy M .exact) := by
  show M = M * 1; omega

/-- The quotient computed by `divCore` for a numerator of at most 53 bits: its exact value and the
  size condition of `roundWithAccuracy`. -/
theorem divCore_spec (m1 m2 : Nat) (e1 e2 : Int) (hm1 : m1 < 2 ^ 53) (hm1' : 0 < m1) (hm2 : 0 < m2) :
    let r := divCore Format.binary64 m1 e1 m2 e2
    ∃ a, EA a m2 (ExtendedMantissa.ofMantissaAndAccuracy r.1 r.2.2) ∧ (r.2.1 ≤ -1074 ∨ 2 ^ 52 ≤ r.1) ∧
      (a : Rat) * p2 r.2.1 * p2 e2 = fval m1 e1 := by
  intro r
  let T := min (e1 - e2) (max (m1.log2 + 1 + e1 - (m2.log2 + 1 + e2) - 53) (-1074))
  have hT : r.2.1 = T := rfl
  let sh := (e1 - e2 - T).toNat
  have hr1 : r.1 = (m1 <<< sh) / m2 := rfl
  refine ⟨m1 <<< sh, EA_div _ _ hm2, ?_, ?_⟩
  · rw [hT, hr1]
    have hL1 := (Nat.log2_lt (Nat.ne_of_gt hm1')).2 hm1
    have hm1l := Nat.log2_self_le (Nat.ne_of_gt hm1')
    have hm2l := @Nat.lt_log2_self m2
    by_cases hT1 : T ≤ -1074
    · exact Or.inl hT1
    · refine Or.inr ?_
      rw [Nat.le_div_iff_mul_le hm2, Nat.shiftLeft_eq]
      -- `T = L1 - L2 + e1 - e2 - 53`, so `sh = 53 + L2 - L1`
      have hsh : sh = 53 + m2.log2 - m1.log2 := by simp only [sh, T] at hT1 ⊢; omega
      rw [hsh]
      have : 2 ^ 52 * m2 ≤ 2 ^ 52 * 2 ^ (m2.log2 + 1) := Nat.mul_le_mul_left _ (Nat.le_of_lt hm2l)
      refine Nat.le_trans this (Nat.le_trans ?_ (Nat.mul_le_mul_right _ hm1l))
      rw [← Nat.pow_add, ← Nat.pow_add]; apply two_pow_le_two_pow; omega
  · rw [hT, Nat.shiftLeft_eq]
    unfold fval
    push_cast
    have : e1 = (sh : Int) + (T + e2) := by simp only [sh, T]; omega
    rw [this, p2_add, p2_add, p2_nat]
    push_cast; grind

theorem mulP {m1 m2 : Nat} {e1 e2 : Int} (hc1 : Canon m1 e1) (hc2 : Canon m2 e2) (h1 : 0 < m1)
    (h2 : 0 < m2) : e1 + e2 ≤ -1074 ∨ 2 ^ 52 ≤ m1 * m2 := by
  rcases hc1.2.2 with he1 | hm1
  · rcases hc2.2.2 with he2 | hm2
    · exact Or.inl (by omega)
    · exact Or.inr (Nat.le_trans hm2 (Nat.le_mul_of_pos_left _ h1))
  · exact Or.inr (Nat.le_trans hm1 (Nat.le_mul_of_pos_right _ h2))

theorem fval_mul (m1 m2 : Nat) (e1 e2 : Int) : fval m1 e1 * fval m2 e2 = ((m1 * m2 : Nat) : Rat) * p2 (e1 + e2) := by
  unfold fval; rw [p2_add]; push_cast; grind

theorem fval_add (m1 m2 : Nat) (e1 e2 : Int) :
    fval m1 e1 + fval m2 e2 =
      fval (m1 * 2 ^ (e1 - min e1 e2).toNat + m2 * 2 ^ (e2 - min e1 e2).toNat) (min e1 e2) := by
  rw [fval_shift m1 (Int.min_le_left e1 e2), fval_shift m2 (Int.min_le_right e1 e2)]
  unfold fval; push_cast; grind


/-! ### Comparing canonical floats -/

/-- The aligned mantissa of a canonical float with a smaller exponent is smaller. -/
theorem aligned_lt {m1 m2 : Nat} {e1 e2 : Int} (hc1 : Canon m1 e1) (hc2 : Canon m2 e2) (he : e1 < e2) :
    m1 < m2 * 2 ^ (e2 - e1).toNat := by
  have hm2 : 2 ^ 52 ≤ m2 := by
    rcases hc2.2.2 with h | h
    · have := hc1.2.1; omega
    · exact h
  have h1 : 2 ^ 53 ≤ 2 ^ 52 * 2 ^ (e2 - e1).toNat := by
    rw [← Nat.pow_add]; exact two_pow_le_two_pow (by omega)
  have := Nat.mul_le_mul_right (2 ^ (e2 - e1).toNat) hm2
  have := hc1.1
  omega

/-- A canonical float with a smaller exponent is smaller. -/
theorem fval_lt_of_exp_lt {m1 m2 : Nat} {e1 e2 : Int} (hc1 : Canon m1 e1) (hc2 : Canon m2 e2)
    (he : e1 < e2) : fval m1 e1 < fval m2 e2 := by
  rw [fval_shift m2 (Int.le_of_lt he), fval_lt_iff]; exact aligned_lt hc1 hc2 he

theorem exp_le_of_fval_le {m1 m2 : Nat} {e1 e2 : Int} (hc1 : Canon m1 e1) (hc2 : Canon m2 e2)
    (h : fval m1 e1 ≤ fval m2 e2) : e1 ≤ e2 :=
  Int.not_lt.1 fun he => absurd h (Rat.not_le.2 (fval_lt_of_exp_lt hc2 hc1 he))

/-- `compare` on positive canonical floats is the comparison of the mantissas aligned to the smaller
  exponent. -/
theorem compare_finite_pos {m1 m2 : Nat} {e1 e2 : Int} (h1 : 0 < m1) (h2 : 0 < m2) (hc1 : Canon m1 e1)
    (hc2 : Canon m2 e2) :
    UnpackedFloat.compare (.finite .positive m1 e1 h1) (.finite .positive m2 e2 h2) =
      some (compare (m1 * 2 ^ (e1 - min e1 e2).toNat) (m2 * 2 ^ (e2 - min e1 e2).toNat)) := by
  simp only [UnpackedFloat.compare]
  congr 1
  rcases Int.lt_trichotomy e1 e2 with he | he | he
  · have h := aligned_lt hc1 hc2 he
    rw [Int.compare_eq_lt.2 he, show min e1 e2 = e1 by omega, Int.sub_self]
    simp only [Ordering.lt_then, Int.toNat_zero, Nat.pow_zero, Nat.mul_one]
    exact (Nat.compare_eq_lt.2 h).symm
  · subst he
    rw [Int.compare_eq_eq.2 rfl, Int.min_self, Int.sub_self]
    simp [Ordering.eq_then]
  · have h := aligned_lt hc2 hc1 he
    rw [Int.compare_eq_gt.2 he, show min e1 e2 = e2 by omega, Int.sub_self]
    simp only [Ordering.gt_then, Int.toNat_zero, Nat.pow_zero, Nat.mul_one]
    exact (Nat.compare_eq_gt.2 h).symm

/-- `fval` on canonical floats as a natural number: the value in units of the smallest subnormal. -/
def nv : UnpackedFloat → Nat
  | .finite _ m e _ => m * 2 ^ (e + 1074).toNat
  | _ => 0

theorem fval_eq_nv {m : Nat} {e : Int} (hc : Canon m e) (s : Sign) (h : 0 < m) :
    fval m e = fval (nv (.finite s m e h)) (-1074) := by
  rw [fval_shift m hc.2.1]; simp only [nv]; congr 3

theorem nv_lt_of_fval_lt {m1 m2 : Nat} {e1 e2 : Int} {s1 s2 : Sign} {h1 : 0 < m1} {h2 : 0 < m2}
    (hc1 : Canon m1 e1) (hc2 : Canon m2 e2) (h : fval m1 e1 < fval m2 e2) :
    nv (.finite s1 m1 e1 h1) < nv (.finite s2 m2 e2 h2) := by
  rw [fval_eq_nv hc1 s1 h1, fval_eq_nv hc2 s2 h2, fval_lt_iff] at h; exact h

theorem nv_pos {s : Sign} {m : Nat} {e : Int} {h : 0 < m} : 0 < nv (.finite s m e h) :=
  Nat.mul_pos h (Nat.two_pow_pos _)

/-! ### Sign classes -/

/-- `+∞`, a zero, or a positive finite float. -/
def NonNeg : UnpackedFloat → Prop
  | .infinity .positive => True
  | .zero _ => True
  | .finite .positive .. => True
  | _ => False

/-- A positive finite float. -/
def PosFin : UnpackedFloat → Prop
  | .finite .positive .. => True
  | _ => False

/-- A zero or a positive finite float. -/
def ZeroPos : UnpackedFloat → Prop
  | .zero _ => True
  | .finite .positive .. => True
  | _ => False

theorem rwa_sign (s : Sign) (m : Nat) (E : Int) (acc : Accuracy) :
    roundWithAccuracy Format.binary64 s m E acc = .zero s ∨
    ∃ m' e' h', roundWithAccuracy Format.binary64 s m E acc = .finite s m' e' h' := by
  unfold roundWithAccuracy
  dsimp only
  split
  · exact Or.inl rfl
  · exact Or.inr (ex_finite _ _ _ _)

theorem nonNeg_rt_rwa (m : Nat) (E : Int) (acc : Accuracy) :
    NonNeg (rt (roundWithAccuracy Format.binary64 .positive m E acc)) := by
  rcases rwa_sign .positive m E acc with h | ⟨m', e', h', h⟩ <;> rw [h]
  · rw [rt_zero]; trivial
  · rcases rt_finite_sign .positive m' e' h' with h | h | ⟨_, _, _, h⟩ <;> rw [h] <;> trivial

theorem nonNeg_rt_round (M : Nat) (w : Int) : NonNeg (rt (round Format.binary64 .positive M w)) :=
  nonNeg_rt_rwa _ _ _

theorem nonNeg_rt_normalize_nat (n : Nat) (w : Int) :
    NonNeg (rt (normalize Format.binary64 (n : Int) w .positive)) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have : normalize Format.binary64 ((0 : Nat) : Int) w .positive = .zero .positive := by
      unfold normalize; rw [show compare ((0 : Nat) : Int) 0 = .eq from Int.compare_eq_eq.2 rfl]
    rw [this, rt_zero]; trivial
  · rw [normalize_pos n w _ h]; exact nonNeg_rt_round n w


theorem nonNeg_rt_finite_pos (m : Nat) (e : Int) (h : 0 < m) : NonNeg (rt (.finite .positive m e h)) := by
  rcases rt_finite_sign .positive m e h with h | h | ⟨_, _, _, h⟩ <;> rw [h] <;> trivial

theorem nonNeg_rt_inf : NonNeg (rt (.infinity .positive)) := by rw [rt_inf]; trivial

theorem nonNeg_rt_zero (s : Sign) : NonNeg (rt (.zero s)) := by rw [rt_zero]; trivial

/-- Floats as unpacked from bits: finite ones are canonical with an exponent in range. -/
def Wf : UnpackedFloat → Prop
  | .finite _ m e _ => Canon m e ∧ e ≤ 971
  | _ => True

theorem rt_wf {u : UnpackedFloat} (h : Wf u) : rt u = u := by
  cases u with
  | infinity s => exact rt_inf s
  | notANumber => exact rt_nan
  | zero s => exact rt_zero s
  | finite s m e hm => exact rt_finite s m e hm h.1 h.2

theorem wf_unpack (b : BitVec Format.binary64.numBits) : Wf (UnpackedFloat.unpack Format.binary64 b) := by
  rcases unpack_cases b with h | ⟨s, h⟩ | ⟨s, h⟩ | ⟨s, m, e, hm, h, hc, he⟩ <;> rw [h]
  all_goals trivial

theorem wf_rt (u : UnpackedFloat) : Wf (rt u) := wf_unpack _

theorem nonNeg_add {a b : UnpackedFloat} (ha : NonNeg a) (hb : NonNeg b) :
    NonNeg (rt (UnpackedFloat.add Format.binary64 a b)) := by
  cases a with
  | notANumber => exact ha.elim
  | infinity sa =>
    cases sa with
    | negative => exact ha.elim
    | positive =>
      cases b with
      | notANumber => exact hb.elim
      | infinity sb =>
        cases sb with
        | negative => exact hb.elim
        | positive => exact nonNeg_rt_inf
      | zero sb => exact nonNeg_rt_inf
      | finite sb mb eb hmb => exact nonNeg_rt_inf
  | zero sa =>
    cases b with
    | notANumber => exact hb.elim
    | infinity sb =>
      cases sb with
      | negative => exact hb.elim
      | positive => exact nonNeg_rt_inf
    | zero sb =>
      simp only [UnpackedFloat.add]; split <;> exact nonNeg_rt_zero _
    | finite sb mb eb hmb =>
      cases sb with
      | negative => exact hb.elim
      | positive => exact nonNeg_rt_finite_pos _ _ _
  | finite sa ma ea hma =>
    cases sa with
    | negative => exact ha.elim
    | positive =>
      cases b with
      | notANumber => exact hb.elim
      | infinity sb =>
        cases sb with
        | negative => exact hb.elim
        | positive => exact nonNeg_rt_inf
      | zero sb => exact nonNeg_rt_finite_pos _ _ _
      | finite sb mb eb hmb =>
        cases sb with
        | negative => exact hb.elim
        | positive =>
          simp only [UnpackedFloat.add, decreaseExponent, Sign.apply]
          rw [← Int.natCast_add]
          exact nonNeg_rt_normalize_nat _ _

theorem nonNeg_mul {a b : UnpackedFloat} (ha : NonNeg a) (hb : PosFin b) :
    NonNeg (rt (UnpackedFloat.mul Format.binary64 a b)) := by
  cases b with
  | finite sb mb eb hmb =>
    cases sb with
    | negative => exact hb.elim
    | positive =>
      cases a with
      | notANumber => exact ha.elim
      | infinity sa =>
        cases sa with
        | negative => exact ha.elim
        | positive => exact nonNeg_rt_inf
      | zero sa => exact nonNeg_rt_zero _
      | finite sa ma ea hma =>
        cases sa with
        | negative => exact ha.elim
        | positive => exact nonNeg_rt_rwa _ _ _
  | _ => exact hb.elim

theorem nonNeg_mul' {a b : UnpackedFloat} (ha : PosFin a) (hb : NonNeg b) :
    NonNeg (rt (UnpackedFloat.mul Format.binary64 a b)) := by
  cases a with
  | finite sa ma ea hma =>
    cases sa with
    | negative => exact ha.elim
    | positive =>
      cases b with
      | notANumber => exact hb.elim
      | infinity sb =>
        cases sb with
        | negative => exact hb.elim
        | positive => exact nonNeg_rt_inf
      | zero sb => exact nonNeg_rt_zero _
      | finite sb mb eb hmb =>
        cases sb with
        | negative => exact hb.elim
        | positive => exact nonNeg_rt_rwa _ _ _
  | _ => exact ha.elim

theorem nonNeg_div {a b : UnpackedFloat} (ha : NonNeg a) (hb : PosFin b) :
    NonNeg (rt (UnpackedFloat.div Format.binary64 a b)) := by
  cases b with
  | finite sb mb eb hmb =>
    cases sb with
    | negative => exact hb.elim
    | positive =>
      cases a with
      | notANumber => exact ha.elim
      | infinity sa =>
        cases sa with
        | negative => exact ha.elim
        | positive => exact nonNeg_rt_inf
      | zero sa => exact nonNeg_rt_zero _
      | finite sa ma ea hma =>
        cases sa with
        | negative => exact ha.elim
        | positive => exact nonNeg_rt_rwa _ _ _
  | _ => exact hb.elim

theorem nonNeg_ofNat (n : Nat) : NonNeg (rt (UnpackedFloat.ofNat Format.binary64 n)) :=
  nonNeg_rt_normalize_nat n 0

/-- `a - b` for `a ≥ b ≥ 0` (`b` not infinite). -/
theorem nonNeg_sub {a b : UnpackedFloat} (ha : NonNeg a) (hwa : Wf a) (hb : ZeroPos b) (hwb : Wf b)
    (hlt : UnpackedFloat.compare a b ≠ some .lt) :
    NonNeg (rt (UnpackedFloat.sub Format.binary64 a b)) := by
  cases a with
  | notANumber => exact ha.elim
  | infinity sa =>
    cases sa with
    | negative => exact ha.elim
    | positive =>
      cases b with
      | zero sb => exact nonNeg_rt_inf
      | finite sb mb eb hmb => exact nonNeg_rt_inf
      | _ => exact hb.elim
  | zero sa =>
    cases b with
    | zero sb => simp only [UnpackedFloat.sub]; split <;> exact nonNeg_rt_zero _
    | finite sb mb eb hmb =>
      cases sb with
      | negative => exact hb.elim
      | positive => exact absurd rfl hlt
    | _ => exact hb.elim
  | finite sa ma ea hma =>
    cases sa with
    | negative => exact ha.elim
    | positive =>
      cases b with
      | zero sb => exact nonNeg_rt_finite_pos _ _ _
      | finite sb mb eb hmb =>
        cases sb with
        | negative => exact hb.elim
        | positive =>
          rw [compare_finite_pos hma hmb hwa.1 hwb.1] at hlt
          have hle : mb * 2 ^ (eb - min ea eb).toNat ≤ ma * 2 ^ (ea - min ea eb).toNat := by
            apply Nat.le_of_not_lt; intro h
            exact hlt (congrArg some (Nat.compare_eq_lt.2 h))
          simp only [UnpackedFloat.sub, decreaseExponent, Sign.apply, Nat.shiftLeft_eq]
          rw [← Int.ofNat_sub hle]
          exact nonNeg_rt_normalize_nat _ _
      | _ => exact hb.elim


/-! ### Value bounds for operations on positive finite floats -/

/-- After packing, a canonical positive finite result stays itself or overflows to `+∞`. -/
theorem rt_canon_pos {m : Nat} {e : Int} {h : 0 < m} (hc : Canon m e) :
    rt (.finite .positive m e h) = .finite .positive m e h ∨ rt (.finite .positive m e h) = .infinity .positive := by
  by_cases he : e ≤ 971
  · exact Or.inl (rt_finite _ _ _ _ hc he)
  · exact Or.inr (rt_finite_big _ _ _ _ (by omega))

/-- A sum with a positive finite float is at least that float (or `+∞`). -/
theorem add_ge {t : UnpackedFloat} {my : Nat} {ey : Int} {hy : 0 < my} (ht : NonNeg t) (hwt : Wf t)
    (hwy : Wf (.finite .positive my ey hy)) :
    rt (UnpackedFloat.add Format.binary64 t (.finite .positive my ey hy)) = .infinity .positive ∨
    ∃ m e h, rt (UnpackedFloat.add Format.binary64 t (.finite .positive my ey hy)) = .finite .positive m e h ∧
      fval my ey ≤ fval m e := by
  cases t with
  | notANumber => exact ht.elim
  | infinity st =>
    cases st with
    | negative => exact ht.elim
    | positive => exact Or.inl (rt_inf _)
  | zero st =>
    refine Or.inr ⟨my, ey, hy, ?_, Rat.le_refl⟩
    exact rt_wf hwy
  | finite st mt et hmt =>
    cases st with
    | negative => exact ht.elim
    | positive =>
      simp only [UnpackedFloat.add, decreaseExponent, Sign.apply, Nat.shiftLeft_eq]
      rw [← Int.natCast_add, normalize_pos _ _ _ (Nat.add_pos_left (Nat.mul_pos hmt (Nat.two_pow_pos _)) _)]
      obtain ⟨M', E', hr, hP, hv⟩ := round_spec .positive _
        (Nat.add_pos_left (Nat.mul_pos hmt (Nat.two_pow_pos _)) _) (min et ey)
      rw [hr]
      have hlo := rwa_lo .positive M' E' .exact M' 1 (by decide) (EA_exact M') hP my ey hwy.1 (by
        push_cast
        have := fval_add mt my et ey
        have h0 := fval_nonneg mt et
        have : fval M' E' = (M' : Rat) * p2 E' := rfl
        grind)
      rcases rwa_shape .positive M' E' .exact hP with h0 | ⟨m', e', h', h1, hc⟩
      · exfalso; rw [h0] at hlo; simp only [mag] at hlo
        exact absurd hlo (Rat.not_le.2 (fval_pos hy ey))
      · rw [h1] at hlo ⊢; simp only [mag] at hlo
        rcases rt_canon_pos (h := h') hc with h2 | h2 <;> rw [h2]
        · exact Or.inr ⟨m', e', h', rfl, hlo⟩
        · exact Or.inl rfl

/-- An upper bound on a quotient of positive finite floats. -/
theorem div_le {ma mb mc : Nat} {ea eb ec : Int} {ha : 0 < ma} {hb : 0 < mb}
    (hwa : Wf (.finite .positive ma ea ha))
    (hc : Canon mc ec) (hec : ec ≤ 971) (hle : fval ma ea ≤ fval mc ec * fval mb eb) :
    rt (UnpackedFloat.div Format.binary64 (.finite .positive ma ea ha) (.finite .positive mb eb hb)) =
      .zero .positive ∨
    ∃ m e h, rt (UnpackedFloat.div Format.binary64 (.finite .positive ma ea ha) (.finite .positive mb eb hb)) =
      .finite .positive m e h ∧ fval m e ≤ fval mc ec := by
  obtain ⟨a, hEA, hP, hv⟩ := divCore_spec ma mb ea eb hwa.1.1 ha hb
  have hdiv : UnpackedFloat.div Format.binary64 (.finite .positive ma ea ha) (.finite .positive mb eb hb) =
      roundWithAccuracy Format.binary64 .positive (divCore Format.binary64 ma ea mb eb).1
        (divCore Format.binary64 ma ea mb eb).2.1 (divCore Format.binary64 ma ea mb eb).2.2 := rfl
  rw [hdiv]
  have hup := rwa_up .positive _ _ _ a mb hb hEA hP mc ec hc (by
    apply Rat.le_of_mul_le_mul_right _ (p2_pos eb)
    have e1 : fval mc ec * (mb : Rat) * p2 eb = fval mc ec * fval mb eb := by unfold fval; grind
    rw [hv, e1]; exact hle)
  rcases rwa_shape .positive _ _ _ hP with h0 | ⟨m', e', h', h1, hc'⟩
  · rw [h0, rt_zero]; exact Or.inl rfl
  · rw [h1] at hup ⊢; simp only [mag] at hup
    have he' := exp_le_of_fval_le hc' hc hup
    rw [rt_finite _ _ _ _ hc' (by omega)]
    exact Or.inr ⟨m', e', h', rfl, hup⟩

/-- `1/2` in canonical form. -/
abbrev half : Rat := fval (2 ^ 52) (-53)

theorem two_mul_half : 2 * half = 1 := by
  unfold half fval
  rw [← p2_nat 52, show (2 : Rat) = p2 1 by unfold p2; rfl, ← p2_add, ← p2_add]
  rfl

/-- A product with a float of at most `1/2` is a zero or smaller. -/
theorem mul_lt {mx mb : Nat} {ex eb : Int} {hx : 0 < mx} {hb : 0 < mb}
    (hwx : Wf (.finite .positive mx ex hx)) (hwb : Wf (.finite .positive mb eb hb)) (hle : fval mb eb ≤ half) :
    rt (UnpackedFloat.mul Format.binary64 (.finite .positive mx ex hx) (.finite .positive mb eb hb)) =
      .zero .positive ∨
    ∃ m e h, rt (UnpackedFloat.mul Format.binary64 (.finite .positive mx ex hx) (.finite .positive mb eb hb)) =
      .finite .positive m e h ∧ fval m e < fval mx ex := by
  have hP := mulP hwx.1 hwb.1 hx hb
  have hmul : UnpackedFloat.mul Format.binary64 (.finite .positive mx ex hx) (.finite .positive mb eb hb) =
      roundWithAccuracy Format.binary64 .positive (mx * mb) (ex + eb) .exact := rfl
  rw [hmul]
  have hhalf := rwa_half .positive (mx * mb) (ex + eb) .exact (mx * mb) 1 (by decide) (EA_exact _) hP mx ex
    hwx.1 hx (by
      have h0 := fval_mul mx mb ex eb
      push_cast at h0 ⊢
      rw [← h0]
      have h1 := Rat.mul_le_mul_of_nonneg_left hle (fval_nonneg mx ex)
      have h2 := two_mul_half
      have : fval mx ex * half * 2 = fval mx ex := by rw [Rat.mul_assoc, Rat.mul_comm half, h2, Rat.mul_one]
      grind)
  rcases rwa_shape .positive _ _ _ hP with h0 | ⟨m', e', h', h1, hc'⟩
  · rw [h0, rt_zero]; exact Or.inl rfl
  · rw [h1] at hhalf ⊢; simp only [mag] at hhalf
    have he' := exp_le_of_fval_le hc' hwx.1 (Rat.le_of_lt hhalf)
    rw [rt_finite _ _ _ _ hc' (by have := hwx.2; omega)]
    exact Or.inr ⟨m', e', h', rfl, hhalf⟩


/-! ### Floats -/

/-- The unpacked form of a float. -/
abbrev up (x : Float) : UnpackedFloat := x.toModel.unpack

theorem up_add (x y : Float) : up (x + y) = rt (UnpackedFloat.add Format.binary64 (up x) (up y)) := rfl
theorem up_sub (x y : Float) : up (x - y) = rt (UnpackedFloat.sub Format.binary64 (up x) (up y)) := rfl
theorem up_mul (x y : Float) : up (x * y) = rt (UnpackedFloat.mul Format.binary64 (up x) (up y)) := rfl
theorem up_div (x y : Float) : up (x / y) = rt (UnpackedFloat.div Format.binary64 (up x) (up y)) := rfl
theorem up_sqrt (x : Float) : up x.sqrt = rt (UnpackedFloat.sqrt Format.binary64 (up x)) := rfl
theorem up_uint64 (n : UInt64) : up n.toFloat = rt (UnpackedFloat.ofNat Format.binary64 n.toNat) := rfl
theorem up_uint32 (n : UInt32) : up n.toFloat = rt (UnpackedFloat.ofNat Format.binary64 n.toNat) := rfl
theorem up_zero : up 0 = .zero .positive := rfl
theorem up_one : up 1 = .finite .positive (2 ^ 52) (-52) (by decide) := rfl
theorem up_two : up 2.0 = .finite .positive (2 ^ 52) (-51) (by decide) := rfl

theorem beq_eq (x y : Float) : (x == y) = (UnpackedFloat.compare (up x) (up y) == some .eq) := rfl

theorem wf_up (x : Float) : Wf (up x) := wf_unpack _

theorem beq_zero_of_zero {x : Float} {s : Sign} (h : up x = .zero s) : (x == 0) = true := by
  rw [beq_eq, h, up_zero]; rfl

theorem beq_zero_of_posFin {x : Float} (h : PosFin (up x)) : (x == 0) = false := by
  rw [beq_eq, up_zero]
  revert h
  cases up x with
  | finite s m e hm => cases s <;> intro h <;> first | exact h.elim | rfl
  | _ => intro h; exact h.elim

/-- A nonnegative float is not below `0`. -/
theorem not_lt_zero {x : Float} (h : NonNeg (up x)) : ¬ x < 0 := by
  rw [Float.lt_iff]
  show ¬ UnpackedFloat.compare (up x) (up 0) = _
  rw [up_zero]
  revert h
  cases up x with
  | infinity s => cases s <;> intro h <;> first | exact h.elim | simp [UnpackedFloat.compare]
  | notANumber => intro h; exact h.elim
  | zero s => intro _; simp [UnpackedFloat.compare]
  | finite s m e hm => cases s <;> intro h <;> first | exact h.elim | simp [UnpackedFloat.compare]

/-- `n.toFloat` for `n < 2 ^ 64` is a zero or a positive finite float, never `+∞`. -/
theorem zeroPos_ofNat (n : Nat) (hn : n ≤ 2 ^ 64) : ZeroPos (rt (UnpackedFloat.ofNat Format.binary64 n)) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have : UnpackedFloat.ofNat Format.binary64 0 = .zero .positive := by
      show normalize Format.binary64 ((0 : Nat) : Int) 0 .positive = _
      unfold normalize; rw [show compare ((0 : Nat) : Int) 0 = .eq from Int.compare_eq_eq.2 rfl]
    rw [this, rt_zero]; trivial
  · show ZeroPos (rt (normalize _ (n : Int) 0 .positive))
    rw [normalize_pos n 0 _ h]
    obtain ⟨M', E', hr, hP, hv⟩ := round_spec .positive n h 0
    rw [hr]
    have hc : Canon (2 ^ 52) 12 := ⟨by decide, by decide, Or.inr (by decide)⟩
    have hup := rwa_up .positive M' E' .exact M' 1 (by decide) (EA_exact M') hP (2 ^ 52) 12 hc (by
      have e1 : (M' : Rat) * p2 E' = fval n 0 := hv
      rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.mul_one, e1,
        fval_shift (2 ^ 52) (show (0 : Int) ≤ 12 by decide), fval_le_iff]
      exact hn)
    rcases rwa_shape .positive _ _ _ hP with h0 | ⟨m', e', h', h1, hc'⟩
    · rw [h0, rt_zero]; trivial
    · rw [h1] at hup ⊢; simp only [mag] at hup
      have he' := exp_le_of_fval_le hc' hc hup
      rw [rt_finite _ _ _ _ hc' (by omega)]; trivial

theorem zeroPos_uint64 (n : UInt64) : ZeroPos (up n.toFloat) := by
  rw [up_uint64]; exact zeroPos_ofNat _ (Nat.le_of_lt n.toNat_lt)

theorem zeroPos_uint32 (n : UInt32) : ZeroPos (up n.toFloat) := by
  rw [up_uint32]; exact zeroPos_ofNat _ (Nat.le_trans (Nat.le_of_lt n.toNat_lt) (by decide))

theorem ZeroPos.nonNeg {u : UnpackedFloat} (h : ZeroPos u) : NonNeg u := by
  cases u with
  | zero s => trivial
  | finite s m e hm => cases s <;> first | exact h.elim | trivial
  | _ => exact h.elim

theorem PosFin.zeroPos {u : UnpackedFloat} (h : PosFin u) : ZeroPos u := by
  cases u with
  | finite s m e hm => cases s <;> first | exact h.elim | trivial
  | _ => exact h.elim

theorem posFin_of_ne_zero {x : Float} (h : ZeroPos (up x)) (hne : (x == 0) = false) : PosFin (up x) := by
  revert h hne
  rw [beq_eq, up_zero]
  cases up x with
  | zero s => intro _ h; exact absurd h (by simp [UnpackedFloat.compare])
  | finite s m e hm => cases s <;> intro h _ <;> first | exact h.elim | trivial
  | _ => intro h; exact h.elim

/-! ### Bounds on constants (checked by evaluation) -/

/-- Decides `PosFin`. -/
def posFinB : UnpackedFloat → Bool
  | .finite .positive .. => true
  | _ => false

theorem posFin_of_posFinB {u : UnpackedFloat} (h : posFinB u = true) : PosFin u := by
  cases u with
  | finite s m e hm =>
    cases s with
    | negative => simp [posFinB] at h
    | positive => trivial
  | _ => simp [posFinB] at h

/-- Decides `ZeroPos`. -/
def zeroPosB : UnpackedFloat → Bool
  | .zero _ => true
  | .finite .positive .. => true
  | _ => false

theorem zeroPos_of_zeroPosB {u : UnpackedFloat} (h : zeroPosB u = true) : ZeroPos u := by
  cases u with
  | zero s => trivial
  | finite s m e hm =>
    cases s with
    | negative => simp [zeroPosB] at h
    | positive => trivial
  | _ => simp [zeroPosB] at h

/-- Decides that `u` is a positive finite float of value at least `mc * 2 ^ ec`. -/
def geB (mc : Nat) (ec : Int) : UnpackedFloat → Bool
  | .finite .positive m e _ => decide (mc * 2 ^ (ec - min ec e).toNat ≤ m * 2 ^ (e - min ec e).toNat)
  | _ => false

theorem ge_of_geB {mc : Nat} {ec : Int} {u : UnpackedFloat} (h : geB mc ec u = true) :
    ∃ m e h, u = .finite .positive m e h ∧ fval mc ec ≤ fval m e := by
  cases u with
  | finite s m e hm =>
    cases s with
    | negative => exact absurd h (by simp [geB])
    | positive =>
      refine ⟨m, e, hm, rfl, ?_⟩
      rw [fval_shift mc (Int.min_le_left ec e), fval_shift m (Int.min_le_right ec e), fval_le_iff]
      simpa [geB] using h
  | _ => exact absurd h (by simp [geB])

/-! ### The score table of the walker (`init_score_table`) -/

/-- `2` in canonical form. -/
abbrev two : Rat := fval (2 ^ 52) (-51)

/-- At least `2` or `+∞`. -/
def AtLeastTwo (u : UnpackedFloat) : Prop :=
  u = .infinity .positive ∨ ∃ m e h, u = .finite .positive m e h ∧ two ≤ fval m e

/-- A zero or a positive finite float of at most `1/2`. -/
def SmallBase (u : UnpackedFloat) : Prop :=
  (∃ s, u = .zero s) ∨ ∃ m e h, u = .finite .positive m e h ∧ fval m e ≤ half

theorem half_mul_two : half * two = fval (2 ^ 52) (-52) := by
  unfold half two fval
  rw [← p2_nat 52]
  have h1 : p2 ((52 : Nat) : Int) * p2 (-53) = p2 (-1) := by rw [← p2_add]; rfl
  have h2 : p2 ((52 : Nat) : Int) * p2 (-51) = p2 1 := by rw [← p2_add]; rfl
  have h3 : p2 ((52 : Nat) : Int) * p2 (-52) = p2 (-1) * p2 1 := by rw [← p2_add, ← p2_add]; rfl
  rw [h1, h2, h3]

theorem atLeastTwo_two : AtLeastTwo (up 2.0) := Or.inr ⟨_, _, _, up_two, Rat.le_refl⟩

/-- `1 / cb` for `cb ≥ 2` is at most `1/2`. -/
theorem smallBase_inv {cb : Float} (h : AtLeastTwo (up cb)) : SmallBase (up (1 / cb)) := by
  rw [up_div, up_one]
  rcases h with h | ⟨m, e, hm, h, h2⟩ <;> rw [h]
  · rw [show UnpackedFloat.div Format.binary64 (.finite .positive (2 ^ 52) (-52) (by decide)) (.infinity .positive)
      = .zero .positive from rfl, rt_zero]
    exact Or.inl ⟨_, rfl⟩
  · have hw : Wf (up cb) := wf_up cb
    rw [h] at hw
    have hle : fval (2 ^ 52) (-52) ≤ half * fval m e := by
      rw [← half_mul_two]
      exact Rat.mul_le_mul_of_nonneg_left h2 (fval_nonneg _ _)
    rcases div_le (ma := 2 ^ 52) (ea := -52) (ha := by decide) (mc := 2 ^ 52) (ec := -53)
      ⟨⟨by decide, by decide, Or.inr (by decide)⟩, by decide⟩ ⟨by decide, by decide, Or.inr (by decide)⟩
      (by decide) (by rw [Rat.mul_comm] at hle ⊢; exact hle) with h0 | ⟨m', e', h', h1, h2⟩
    · rw [h0]; exact Or.inl ⟨_, rfl⟩
    · rw [h1]; exact Or.inr ⟨m', e', h', rfl, h2⟩

/-- One step of the score table loop: `next * base` is a zero or smaller than `next`. -/
theorem score_step {next base : Float} (hn : PosFin (up next)) (hb : SmallBase (up base)) :
    ZeroPos (up (next * base)) ∧ nv (up (next * base)) < nv (up next) := by
  have hw := wf_up next
  have hwb := wf_up base
  rw [up_mul]
  revert hn hw
  cases up next with
  | finite s mx ex hx =>
    cases s with
    | negative => intro hn; exact hn.elim
    | positive =>
      intro _ hw
      rcases hb with ⟨sb, hb⟩ | ⟨mb, eb, hmb, hb, hle⟩
      · rw [hb]
        rw [show UnpackedFloat.mul Format.binary64 (.finite .positive mx ex hx) (.zero sb) = .zero (.positive * sb)
          from rfl, rt_zero]
        exact ⟨trivial, nv_pos⟩
      · rw [hb] at hwb ⊢
        rcases mul_lt hw hwb hle with h0 | ⟨m', e', h', h1, h2⟩
        · rw [h0]; exact ⟨trivial, nv_pos⟩
        · rw [h1]
          have hw' := wf_rt (UnpackedFloat.mul Format.binary64 (.finite .positive mx ex hx) (.finite .positive mb eb hmb))
          rw [h1] at hw'
          exact ⟨trivial, nv_lt_of_fval_lt hw'.1 hw.1 h2⟩
  | _ => intro hn; exact hn.elim


/-! ### Conversions and the scheduling deltas (`UPDATE_CONFLICT_LIMIT`) -/

/-- At least `c` or `+∞`. -/
def AtLeast (c : Rat) (u : UnpackedFloat) : Prop :=
  u = .infinity .positive ∨ ∃ m e h, u = .finite .positive m e h ∧ c ≤ fval m e

theorem fval_one : fval 1 0 = 1 := by
  unfold fval p2; rw [Rat.zpow_zero, Rat.mul_one]; rfl

/-- `1` in canonical form. -/
theorem fval_one_canon : fval (2 ^ 52) (-52) = 1 := by
  have := fval_shift 1 (show (-52 : Int) ≤ 0 by decide)
  rw [show 1 * 2 ^ ((0 : Int) - -52).toNat = 2 ^ 52 from rfl] at this
  rw [← this, fval_one]

theorem canon_of_nat (n : Nat) (h0 : 0 < n) (h : n < 2 ^ 53) :
    Canon (n * 2 ^ (52 - n.log2)) ((n.log2 : Int) - 52) ∧ fval (n * 2 ^ (52 - n.log2)) ((n.log2 : Int) - 52) = n := by
  have h1 := Nat.log2_self_le (Nat.ne_of_gt h0)
  have h2 := @Nat.lt_log2_self n
  have hL := (Nat.log2_lt (Nat.ne_of_gt h0)).2 h
  refine ⟨⟨?_, by omega, Or.inr ?_⟩, ?_⟩
  · have := Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos (52 - n.log2))
    rw [← Nat.pow_add] at this
    exact Nat.lt_of_lt_of_le this (two_pow_le_two_pow (by omega))
  · have := Nat.mul_le_mul_right (2 ^ (52 - n.log2)) h1
    rw [← Nat.pow_add] at this
    exact Nat.le_trans (two_pow_le_two_pow (by omega)) this
  · have e1 := fval_shift n (show (n.log2 : Int) - 52 ≤ 0 by omega)
    rw [show ((0 : Int) - ((n.log2 : Int) - 52)).toNat = 52 - n.log2 by omega] at e1
    rw [← e1]; unfold fval p2; rw [Rat.zpow_zero, Rat.mul_one]

/-- `UInt64.toFloat` is exact below `2 ^ 53`. -/
theorem ofNat_exact (n : Nat) (h0 : 0 < n) (h : n < 2 ^ 53) :
    ∃ m e hm, rt (UnpackedFloat.ofNat Format.binary64 n) = .finite .positive m e hm ∧ fval m e = n := by
  show ∃ m e hm, rt (normalize Format.binary64 (n : Int) 0 .positive) = _ ∧ _
  rw [normalize_pos n 0 _ h0]
  obtain ⟨M', E', hr, hP, hv⟩ := round_spec .positive n h0 0
  rw [hr]
  obtain ⟨hc, hcv⟩ := canon_of_nat n h0 h
  have hL := (Nat.log2_lt (Nat.ne_of_gt h0)).2 h
  have hv' : (M' : Rat) * p2 E' = n := by
    have : fval n 0 = (n : Rat) := by unfold fval p2; rw [Rat.zpow_zero, Rat.mul_one]
    rw [← this, ← hv]; rfl
  have hlo := rwa_lo .positive M' E' .exact M' 1 (by decide) (EA_exact M') hP _ _ hc (by
    rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.mul_one, hv', hcv]; exact Rat.le_refl)
  have hup := rwa_up .positive M' E' .exact M' 1 (by decide) (EA_exact M') hP _ _ hc (by
    rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.mul_one, hv', hcv]; exact Rat.le_refl)
  rw [hcv] at hlo hup
  rcases rwa_shape .positive _ _ _ hP with h0' | ⟨m', e', h', h1, hc'⟩
  · rw [h0'] at hlo; simp only [mag] at hlo
    exact absurd hlo (Rat.not_le.2 (by exact_mod_cast h0))
  · rw [h1] at hlo hup ⊢; simp only [mag] at hlo hup
    have he := exp_le_of_fval_le hc' hc (by rw [hcv]; exact hup)
    rw [rt_finite _ _ _ _ hc' (by omega)]
    exact ⟨m', e', h', rfl, Rat.le_antisymm hup hlo⟩

/-- `UInt64.toFloat` of a positive number is at least `1`. -/
theorem ofNat_atLeast_one (n : Nat) (h0 : 0 < n) :
    AtLeast 1 (rt (UnpackedFloat.ofNat Format.binary64 n)) := by
  show AtLeast 1 (rt (normalize Format.binary64 (n : Int) 0 .positive))
  rw [normalize_pos n 0 _ h0]
  obtain ⟨M', E', hr, hP, hv⟩ := round_spec .positive n h0 0
  rw [hr]
  have hc : Canon (2 ^ 52) (-52) := ⟨by decide, by decide, Or.inr (by decide)⟩
  have hlo := rwa_lo .positive M' E' .exact M' 1 (by decide) (EA_exact M') hP _ _ hc (by
    have e1 : (M' : Rat) * p2 E' = fval n 0 := hv
    rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.mul_one, e1, fval_one_canon, ← fval_one, fval_le_iff]
    exact h0)
  rw [fval_one_canon] at hlo
  rcases rwa_shape .positive _ _ _ hP with h0' | ⟨m', e', h', h1, hc'⟩
  · rw [h0'] at hlo; simp only [mag] at hlo; exact absurd hlo (by decide)
  · rw [h1] at hlo ⊢; simp only [mag] at hlo
    rcases rt_canon_pos (h := h') hc' with h2 | h2 <;> rw [h2]
    · exact Or.inr ⟨m', e', h', rfl, hlo⟩
    · exact Or.inl rfl

/-- A product with a factor at least `1` is at least the other factor. -/
theorem mul_atLeast {mx mc : Nat} {ex ec : Int} {hx : 0 < mx} {y : UnpackedFloat}
    (hwx : Wf (.finite .positive mx ex hx)) (hwy : Wf y) (hc : Canon mc ec) (hmc : 0 < mc)
    (hcx : fval mc ec ≤ fval mx ex) (hy : AtLeast 1 y) :
    AtLeast (fval mc ec) (rt (UnpackedFloat.mul Format.binary64 (.finite .positive mx ex hx) y)) := by
  rcases hy with h | ⟨my, ey, hmy, h, h1⟩ <;> subst h
  · rw [show UnpackedFloat.mul Format.binary64 (.finite .positive mx ex hx) (.infinity .positive) =
      .infinity .positive from rfl, rt_inf]; exact Or.inl rfl
  · have hP := mulP hwx.1 hwy.1 hx hmy
    rw [show UnpackedFloat.mul Format.binary64 (.finite .positive mx ex hx) (.finite .positive my ey hmy) =
      roundWithAccuracy Format.binary64 .positive (mx * my) (ex + ey) .exact from rfl]
    have hlo := rwa_lo .positive (mx * my) (ex + ey) .exact (mx * my) 1 (by decide) (EA_exact _) hP mc ec hc (by
      have h0 := fval_mul mx my ex ey
      rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.mul_one, ← h0]
      have := Rat.mul_le_mul_of_nonneg_left h1 (fval_nonneg mx ex)
      rw [Rat.mul_one] at this
      exact Rat.le_trans hcx this)
    rcases rwa_shape .positive _ _ _ hP with h0 | ⟨m', e', h', h2, hc'⟩
    · rw [h0] at hlo; simp only [mag] at hlo
      exact absurd hlo (Rat.not_le.2 (fval_pos hmc ec))
    · rw [h2] at hlo ⊢; simp only [mag] at hlo
      rcases rt_canon_pos (h := h') hc' with h3 | h3 <;> rw [h3]
      · exact Or.inr ⟨m', e', h', rfl, hlo⟩
      · exact Or.inl rfl


theorem le_sqrt' {k n : Nat} (h : k * k ≤ n) : k ≤ Nat.sqrt n := by
  apply Nat.le_of_not_lt; intro hlt
  have h1 := Nat.lt_succ_sqrt n
  have : (Nat.sqrt n).succ * (Nat.sqrt n).succ ≤ k * k := Nat.mul_le_mul hlt hlt
  omega

/-- Residual bits only increase the rounded mantissa. -/
theorem rounded_mono_acc (M : Nat) (acc : Accuracy) (k : Nat) :
    (ExtendedMantissa.ofMantissaAndAccuracy M .exact >>> k).roundedMantissa ≤
      (ExtendedMantissa.ofMantissaAndAccuracy M acc >>> k).roundedMantissa := by
  have key : ∀ k : Nat, ExtendedMantissa.mantissa (ExtendedMantissa.ofMantissaAndAccuracy M .exact >>> k) =
        ExtendedMantissa.mantissa (ExtendedMantissa.ofMantissaAndAccuracy M acc >>> k) ∧
      (ExtendedMantissa.roundBit (ExtendedMantissa.ofMantissaAndAccuracy M .exact >>> k) = true →
        ExtendedMantissa.roundBit (ExtendedMantissa.ofMantissaAndAccuracy M acc >>> k) = true) ∧
      (ExtendedMantissa.stickyBit (ExtendedMantissa.ofMantissaAndAccuracy M .exact >>> k) = true →
        ExtendedMantissa.stickyBit (ExtendedMantissa.ofMantissaAndAccuracy M acc >>> k) = true) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp only [shiftRight_zero, mantissa_ofMantissaAndAccuracy], ?_, ?_⟩ <;>
        simp [shiftRight_zero, ExtendedMantissa.ofMantissaAndAccuracy]
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      simp only [shiftRight_succ, ExtendedMantissa.shiftRightOne, h1, Bool.or_eq_true]
      refine ⟨trivial, fun h => h, fun h => ?_⟩
      rcases h with h | h
      · exact Or.inl (h2 h)
      · exact Or.inr (h3 h)
  obtain ⟨h1, h2, h3⟩ := key k
  generalize ExtendedMantissa.ofMantissaAndAccuracy M .exact >>> k = a at h1 h2 h3
  generalize ExtendedMantissa.ofMantissaAndAccuracy M acc >>> k = b at h1 h2 h3
  obtain ⟨ma, ra, sa⟩ := a
  obtain ⟨mb, rb, sb⟩ := b
  simp only at h1 h2 h3
  subst h1
  rw [roundedMantissa_eq, roundedMantissa_eq]
  cases ra <;> cases sa <;> cases rb <;> cases sb <;> simp at h2 h3 ⊢
  all_goals omega

/-- The quotient computed by `sqrtCore` for a canonical float of value at least `1`: the size
  condition of `roundWithAccuracy`, and the truncated root is at least `1`. -/
theorem sqrtCore_spec (m : Nat) (e : Int) (hc : Canon m e) (hm : 0 < m) (h1 : 1 ≤ fval m e) :
    let r := sqrtCore Format.binary64 m e
    (r.2.1 ≤ -1074 ∨ 2 ^ 52 ≤ r.1) ∧ 1 ≤ (r.1 : Rat) * p2 r.2.1 := by
  intro r
  have hL := (Nat.log2_lt (Nat.ne_of_gt hm)).2 hc.1
  have hml := Nat.log2_self_le (Nat.ne_of_gt hm)
  have hTv : r.2.1 = min (e / 2) (max (((m.log2 : Int) + 1 + e + 1) / 2 - 53) (-1074)) := rfl
  have hr1 : r.1 = Nat.sqrt (m * 2 ^ (e - 2 * r.2.1).toNat) := by
    show Nat.sqrt (m <<< _) = _; rw [Nat.shiftLeft_eq]; rfl
  have h2T : 2 * r.2.1 ≤ e := by rw [hTv]; omega
  have hsh : ¬ r.2.1 ≤ -1074 → 104 - m.log2 ≤ (e - 2 * r.2.1).toNat := by rw [hTv]; intro h; omega
  rw [hr1]
  generalize r.2.1 = T at h2T hsh ⊢
  -- `1 ≤ m * 2 ^ e` in natural numbers
  have hv : 2 ^ (-e).toNat ≤ m * 2 ^ e.toNat := by
    rw [← fval_one, fval_shift 1 (Int.min_le_left 0 e), fval_shift m (Int.min_le_right 0 e), fval_le_iff] at h1
    rw [show ((0 : Int) - min 0 e).toNat = (-e).toNat by omega, show (e - min 0 e).toNat = e.toNat by omega,
      Nat.one_mul] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · by_cases hT1 : T ≤ -1074
    · exact Or.inl hT1
    · refine Or.inr (le_sqrt' ?_)
      rw [← Nat.pow_add]
      have := Nat.mul_le_mul hml (two_pow_le_two_pow (hsh hT1))
      rw [← Nat.pow_add] at this
      exact Nat.le_trans (two_pow_le_two_pow (by omega)) this
  · by_cases hT0 : 0 ≤ T
    · have hr : 1 ≤ Nat.sqrt (m * 2 ^ (e - 2 * T).toNat) :=
        le_sqrt' (by have := Nat.mul_le_mul hm (Nat.two_pow_pos (e - 2 * T).toNat); omega)
      have e1 : p2 T = ((2 ^ T.toNat : Nat) : Rat) := by
        rw [← p2_nat]; congr 1; omega
      rw [e1, show (1 : Rat) = ((1 * 1 : Nat) : Rat) from rfl]
      have := Nat.mul_le_mul hr (Nat.two_pow_pos T.toNat)
      push_cast at this ⊢
      exact_mod_cast this
    · obtain ⟨k, hk⟩ : ∃ k, k = (-T).toNat := ⟨_, rfl⟩
      have hN : 2 ^ k * 2 ^ k ≤ m * 2 ^ (e - 2 * T).toNat := by
        rw [← Nat.pow_add]
        by_cases he : 0 ≤ e
        · have := Nat.mul_le_mul hm (Nat.le_refl (2 ^ (e - 2 * T).toNat))
          exact Nat.le_trans (two_pow_le_two_pow (b := (e - 2 * T).toNat) (by omega)) (by omega)
        · have h3 : 2 ^ (-e).toNat ≤ m := by
            rw [show e.toNat = 0 by omega, Nat.pow_zero, Nat.mul_one] at hv; exact hv
          have := Nat.mul_le_mul_right (2 ^ (e - 2 * T).toNat) h3
          rw [← Nat.pow_add] at this
          exact Nat.le_trans (two_pow_le_two_pow (b := (-e).toNat + (e - 2 * T).toNat) (by omega)) this
      have hr := le_sqrt' hN
      have e1 : ((2 ^ k : Nat) : Rat) * p2 T = 1 := by
        rw [← p2_nat, ← p2_add, show ((k : Nat) : Int) + T = 0 by omega]
        unfold p2; rw [Rat.zpow_zero]
      rw [← e1]
      exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hr) (Rat.le_of_lt (p2_pos T))

/-- The square root of a float at least `1` is at least `1`. -/
theorem sqrt_atLeast_one {u : UnpackedFloat} (hw : Wf u) (h : AtLeast 1 u) :
    AtLeast 1 (rt (UnpackedFloat.sqrt Format.binary64 u)) := by
  rcases h with h | ⟨m, e, hm, h, h1⟩ <;> subst h
  · rw [show UnpackedFloat.sqrt Format.binary64 (.infinity .positive) = .infinity .positive from rfl, rt_inf]
    exact Or.inl rfl
  · rw [show UnpackedFloat.sqrt Format.binary64 (.finite .positive m e hm) =
      roundWithAccuracy Format.binary64 .positive (sqrtCore Format.binary64 m e).1
        (sqrtCore Format.binary64 m e).2.1 (sqrtCore Format.binary64 m e).2.2 from rfl]
    obtain ⟨hP, hr⟩ := sqrtCore_spec m e hw.1 hm h1
    generalize sqrtCore Format.binary64 m e = r at hP hr
    obtain ⟨R, T, acc⟩ := r
    simp only at hP hr ⊢
    have hc : Canon (2 ^ 52) (-52) := ⟨by decide, by decide, Or.inr (by decide)⟩
    have hlo := rwa_lo .positive R T .exact R 1 (by decide) (EA_exact R) hP _ _ hc (by
      rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.mul_one, fval_one_canon]; exact hr)
    rw [fval_one_canon, rwa_mag .positive R T .exact hP] at hlo
    have hmono : mag (roundWithAccuracy Format.binary64 .positive R T .exact) ≤
        mag (roundWithAccuracy Format.binary64 .positive R T acc) := by
      rw [rwa_mag .positive R T .exact hP, rwa_mag .positive R T acc hP, fval_le_iff]
      exact rounded_mono_acc _ _ _
    rw [rwa_mag .positive R T .exact hP] at hmono
    have h2 := Rat.le_trans hlo hmono
    rcases rwa_shape .positive R T acc hP with h0 | ⟨m', e', h', h3, hc'⟩
    · rw [h0] at h2; simp only [mag] at h2; exact absurd h2 (by decide)
    · rw [h3] at h2 ⊢; simp only [mag] at h2
      rcases rt_canon_pos (h := h') hc' with h4 | h4 <;> rw [h4]
      · exact Or.inr ⟨m', e', h', rfl, h2⟩
      · exact Or.inl rfl

theorem roundToInt_pos (m : Nat) (e : Int) :
    roundToInt .positive m e = ((m * 2 ^ e.toNat / 2 ^ (-e).toNat : Nat) : Int) := by
  unfold roundToInt decreaseExponent shiftToExponent
  simp only [Sign.apply, mantissa_shiftRight, mantissa_ofMantissaAndAccuracy, Nat.shiftLeft_eq, Int.sub_zero]
  rw [show ((0 : Int) - (e - (e.toNat : Int))).toNat = (-e).toNat by omega]

theorem toNat_ofNatClamp_ge {n k : Nat} (hn : n < 2 ^ 64) (h : n ≤ k) : n ≤ (UInt64.ofNatClamp k).toNat := by
  by_cases hk : k < 2 ^ 64
  · rw [UInt64.toNat_ofNatClamp_of_lt hk]; exact h
  · have : UInt64.ofNatClamp k = ⟨BitVec.allOnes 64⟩ := by
      unfold UInt64.ofNatClamp; rw [BitVec.ofNatClamp_eq_allOnes_of_le (by omega)]
    rw [this]; show n ≤ (BitVec.allOnes 64).toNat; rw [BitVec.toNat_allOnes]; omega

/-- `toUInt64` of a float at least `n` is at least `n`. -/
theorem toUInt64_ge {u : UnpackedFloat} {n : Nat} (hn : n < 2 ^ 64) (h : AtLeast n u) :
    n ≤ u.toUInt64.toNat := by
  unfold UnpackedFloat.toUInt64
  rcases h with h | ⟨m, e, hm, h, h1⟩ <;> subst h
  · exact toNat_ofNatClamp_ge hn (by show n ≤ (((UInt64.size - 1 : Nat) : Int)).toNat; simp [UInt64.size]; omega)
  · apply toNat_ofNatClamp_ge hn
    show n ≤ (roundToInt .positive m e).toNat
    rw [roundToInt_pos, Int.toNat_natCast, Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
    have h0 : fval n 0 = (n : Rat) := by unfold fval p2; rw [Rat.zpow_zero, Rat.mul_one]
    rw [← h0, fval_shift n (Int.min_le_left 0 e), fval_shift m (Int.min_le_right 0 e), fval_le_iff] at h1
    rw [show ((0 : Int) - min 0 e).toNat = (-e).toNat by omega, show (e - min 0 e).toNat = e.toNat by omega] at h1
    exact h1

/-- The scheduling delta `int * scale` of `UPDATE_CONFLICT_LIMIT` is at least `int` when the
  scale factor is at least `1`. -/
theorem delta_ge (int : Nat) (h1 : 1 ≤ int) (h2 : int < 2 ^ 53) (y : Float) (hy : AtLeast 1 (up y)) :
    int ≤ ((UInt64.ofNat int).toFloat * y).toUInt64.toNat := by
  show int ≤ (up ((UInt64.ofNat int).toFloat * y)).toUInt64.toNat
  have hint : (UInt64.ofNat int).toNat = int := by
    exact UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  obtain ⟨m, e, hm, hx, hxv⟩ := ofNat_exact int h1 h2
  obtain ⟨hc, hcv⟩ := canon_of_nat int h1 h2
  have hux : up (UInt64.ofNat int).toFloat = .finite .positive m e hm := by rw [up_uint64, hint, hx]
  have hwx := wf_up (UInt64.ofNat int).toFloat
  rw [hux] at hwx
  rw [up_mul, hux]
  have := mul_atLeast hwx (wf_up y) hc (Nat.mul_pos h1 (Nat.two_pow_pos _)) (by rw [hcv, hxv]; exact Rat.le_refl) hy
  rw [hcv] at this
  exact toUInt64_ge (by omega) this

/-- `delta_ge` for `kissat_linear`: `count` as the scale factor. -/
theorem delta_linear_ge (int : Nat) (h1 : 1 ≤ int) (h2 : int < 2 ^ 53) (count : UInt64)
    (hc : 1 ≤ count.toNat) : int ≤ ((UInt64.ofNat int).toFloat * count.toFloat).toUInt64.toNat :=
  delta_ge int h1 h2 _ (by rw [up_uint64]; exact ofNat_atLeast_one _ hc)

/-- `delta_ge` for `kissat_sqrt`: `sqrt count` as the scale factor. -/
theorem delta_sqrt_ge (int : Nat) (h1 : 1 ≤ int) (h2 : int < 2 ^ 53) (count : UInt64)
    (hc : 1 ≤ count.toNat) : int ≤ ((UInt64.ofNat int).toFloat * count.toFloat.sqrt).toUInt64.toNat :=
  delta_ge int h1 h2 _ (by
    rw [up_sqrt]
    exact sqrt_atLeast_one (wf_up _) (by rw [up_uint64]; exact ofNat_atLeast_one _ hc))

end FloatFacts
end LeanKissat
