import LeanKissat.Proofs.KittenArena

/-!
# Kitten proofs: appending clauses and the number of unassigned literals
-/

namespace LeanKissat
namespace Kitten

/-! ### `zeros` under writes -/

theorem zerosFrom_set (a : Array Int8) (i : Nat) (v : Int8) (hi : i < a.size) :
    ∀ j, zerosFrom (a.set! i v) j + (if j ≤ i ∧ a[i]! = 0 then 1 else 0) =
      zerosFrom a j + (if j ≤ i ∧ v = 0 then 1 else 0) := by
  intro j
  induction hn : a.size - j generalizing j with
  | zero =>
    rw [zerosFrom_end a (by omega), zerosFrom_end _ (by simp; omega)]
    simp only [show ¬ j ≤ i by omega, false_and, ↓reduceIte]
  | succ n ih =>
    have hs : (a.set! i v).size = a.size := by simp
    rw [zerosFrom_succ a (by omega), zerosFrom_succ _ (by omega)]
    have e := ih (j + 1) (by omega)
    rw [gs a i j v]
    by_cases hij : i = j
    · subst hij
      simp only [hi, and_self, ↓reduceIte, Nat.le_refl, true_and]
      simp only [show ¬ i + 1 ≤ i by omega, false_and, ↓reduceIte] at e
      split <;> split <;> omega
    · simp only [hij, false_and, ↓reduceIte]
      by_cases hj : j + 1 ≤ i
      · simp only [hj, true_and] at e
        simp only [show j ≤ i by omega, true_and]
        omega
      · simp only [hj, false_and, ↓reduceIte] at e
        simp only [show ¬ j ≤ i by omega, false_and, ↓reduceIte]
        omega

theorem zeros_set (a : Array Int8) (i : Nat) (v : Int8) (hi : i < a.size) :
    zeros (a.set! i v) + (if a[i]! = 0 then 1 else 0) = zeros a + (if v = 0 then 1 else 0) := by
  have := zerosFrom_set a i v hi 0
  simp only [Nat.zero_le, true_and] at this
  exact this

/-- Assigning a literal and its negation that were unassigned. -/
theorem zeros_assign (a : Array Int8) (x : Nat) (hx : x < a.size) (hx1 : x ^^^ 1 < a.size)
    (h0 : a[x]! = 0) (h1 : a[x ^^^ 1]! = 0) :
    zeros ((a.set! x 1).set! (x ^^^ 1) (-1)) + 2 = zeros a := by
  have e1 := zeros_set a x 1 hx
  have e2 := zeros_set (a.set! x 1) (x ^^^ 1) (-1) (by simp; omega)
  rw [gs_ne a 1 (xor_one_ne x).symm, h1] at e2
  rw [h0] at e1
  rw [ite_eq_left rfl, ite_eq_right (by decide)] at e1 e2
  omega

/-! ### Extending the arena -/

theorem Parse.extend {ant : Bool} {A A' : Array UInt32} {c : Nat} {L : List Nat}
    (h : Parse ant A c L) (hs : A.size < A'.size) (hpre : ∀ i, i < A.size → A'[i]! = A[i]!)
    (hn : nextK ant A' A.size = A'.size) : Parse ant A' c (L ++ [A.size]) := by
  induction h with
  | nil =>
    refine .cons hs ?_
    rw [hn]; exact .nil
  | cons hc hp ih =>
    rename_i c' L'
    have hle := hp.le
    have hg := nextK_ge ant A c'
    have e : nextK ant A' c' = nextK ant A c' :=
      nextK_congr (hpre _ (by omega)) (hpre _ (by omega)) (hpre _ (by omega))
    refine .cons (by omega) ?_
    rw [e]
    exact ih

/-- The arena with a clause appended: header `x, y, z`, literals `K` and antecedents `R`. -/
def app3 (A : Array UInt32) (x y z : UInt32) (K : Array UInt32) : Array UInt32 :=
  ((A.push x).push y).push z ++ K

section App3
variable (A : Array UInt32) (x y z : UInt32) (K : Array UInt32)

theorem app3_size : (app3 A x y z K).size = A.size + 3 + K.size := by
  simp [app3]

theorem app3_lt {i : Nat} (h : i < A.size) : (app3 A x y z K)[i]! = A[i]! := by
  unfold app3
  rw [gappend_lt _ _ (by simp; omega), gpush_lt _ _ (by simp; omega), gpush_lt _ _ (by simp; omega),
    gpush_lt _ _ h]

theorem app3_x : (app3 A x y z K)[A.size]! = x := by
  unfold app3
  rw [gappend_lt _ _ (by simp; omega), gpush_lt _ _ (by simp; omega), gpush_lt _ _ (by simp),
    gpush_eq]

theorem app3_y : (app3 A x y z K)[A.size + 1]! = y := by
  unfold app3
  rw [gappend_lt _ _ (by simp), gpush_lt _ _ (by simp)]
  have := gpush_eq (A.push x) y
  simp only [Array.size_push] at this
  exact this

theorem app3_z : (app3 A x y z K)[A.size + 2]! = z := by
  unfold app3
  rw [gappend_lt _ _ (by simp)]
  have := gpush_eq ((A.push x).push y) z
  simp only [Array.size_push] at this
  exact this

theorem app3_K {i : Nat} (_h : i < K.size) : (app3 A x y z K)[A.size + 3 + i]! = K[i]! := by
  unfold app3
  rw [gappend_ge _ _ (by simp)]
  simp only [Array.size_push]
  congr 1; omega

end App3

/-! ### Learned clauses -/

/-- The arena after `new_learned_klause` with the literals `K` and the antecedents `R`. -/
def lArena (ant : Bool) (A K R : Array UInt32) : Array UInt32 :=
  let aux := if ant then R.size else 0
  let B := app3 A (UInt32.ofNat aux) (UInt32.ofNat K.size) LEARNED_FLAG K
  if aux != 0 then B ++ R else B

/-- The number of antecedents stored with a learned clause. -/
def lAux (ant : Bool) (R : Array UInt32) : Nat := if ant then R.size else 0

section LArena
variable (ant : Bool) (A K R : Array UInt32)

theorem lArena_size : (lArena ant A K R).size = A.size + 3 + K.size + lAux ant R := by
  unfold lArena lAux
  by_cases ha : ant = true
  · simp only [ha, ↓reduceIte]
    by_cases hr : R.size = 0
    · simp only [hr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, app3_size]; omega
    · simp only [bne_iff_ne, ne_eq, hr, not_false_eq_true, ↓reduceIte, Array.size_append, app3_size]
  · simp only [ha, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, app3_size]; omega

theorem lArena_app3 {i : Nat} (h : i < A.size + 3 + K.size) :
    (lArena ant A K R)[i]! = (app3 A (UInt32.ofNat (lAux ant R)) (UInt32.ofNat K.size) LEARNED_FLAG K)[i]! := by
  unfold lArena lAux
  dsimp only
  generalize (if ant = true then R.size else 0) = aux
  split
  · exact gappend_lt _ _ (by rw [app3_size]; omega)
  · rfl

theorem lArena_lt {i : Nat} (h : i < A.size) : (lArena ant A K R)[i]! = A[i]! := by
  rw [lArena_app3 ant A K R (by omega), app3_lt _ _ _ _ _ h]

theorem lArena_aux : (lArena ant A K R)[A.size]! = UInt32.ofNat (lAux ant R) := by
  rw [lArena_app3 ant A K R (by omega), app3_x]

theorem lArena_size_word : (lArena ant A K R)[A.size + 1]! = UInt32.ofNat K.size := by
  rw [lArena_app3 ant A K R (by omega), app3_y]

theorem lArena_flags : (lArena ant A K R)[A.size + 2]! = LEARNED_FLAG := by
  rw [lArena_app3 ant A K R (by omega), app3_z]

theorem lArena_K {i : Nat} (h : i < K.size) : (lArena ant A K R)[A.size + 3 + i]! = K[i]! := by
  rw [lArena_app3 ant A K R (by omega), app3_K _ _ _ _ _ h]

theorem lArena_R {j : Nat} (h : j < lAux ant R) :
    (lArena ant A K R)[A.size + 3 + K.size + j]! = R[j]! := by
  unfold lArena
  have hl : lAux ant R = R.size := by unfold lAux at h ⊢; split <;> simp_all
  have ha : ant = true := by unfold lAux at h; split at h <;> simp_all
  simp only [ha, ↓reduceIte]
  rw [ite_eq_left (by simp only [bne_iff_ne, ne_eq]; omega)]
  rw [gappend_ge _ _ (by rw [app3_size]; omega), app3_size]
  congr 1; omega

theorem nextK_lArena (hK : K.size < 2 ^ 32) (hR : lAux ant R < 2 ^ 32) :
    nextK ant (lArena ant A K R) A.size = (lArena ant A K R).size := by
  unfold nextK
  rw [lArena_size_word, lArena_flags, lArena_aux, lArena_size]
  have h1 : (UInt32.ofNat K.size).toNat = K.size := by simp; omega
  have h2 : (UInt32.ofNat (lAux ant R)).toNat = lAux ant R := by simp; omega
  simp only [h1, h2]
  cases ant
  · simp [lAux]
  · simp [LEARNED_FLAG]

theorem parse_lArena (hp : Parse ant A 0 (starts ant A 0)) (hK : K.size < 2 ^ 32)
    (hR : lAux ant R < 2 ^ 32) :
    Parse ant (lArena ant A K R) 0 (starts ant A 0 ++ [A.size]) :=
  hp.extend (by rw [lArena_size]; omega) (fun i hi => lArena_lt ant A K R hi)
    (nextK_lArena ant A K R hK hR)

theorem starts_lArena (hp : Parse ant A 0 (starts ant A 0)) (hK : K.size < 2 ^ 32)
    (hR : lAux ant R < 2 ^ 32) :
    starts ant (lArena ant A K R) 0 = starts ant A 0 ++ [A.size] :=
  (parse_lArena ant A K R hp hK hR).eq_starts.symm

theorem isCl_lArena (hp : Parse ant A 0 (starts ant A 0)) (hK : K.size < 2 ^ 32)
    (hR : lAux ant R < 2 ^ 32) (c : Nat) :
    IsCl ant (lArena ant A K R) c ↔ IsCl ant A c ∨ c = A.size := by
  unfold IsCl; rw [starts_lArena ant A K R hp hK hR]; simp

theorem csize_lArena_old (hp : Parse ant A 0 (starts ant A 0)) {c : Nat} (hc : IsCl ant A c) :
    csize (lArena ant A K R) c = csize A c := by
  have := IsCl.bounds hp hc
  unfold csize at this ⊢; rw [lArena_lt ant A K R (by omega)]

theorem clit_lArena_old (hp : Parse ant A 0 (starts ant A 0)) {c i : Nat} (hc : IsCl ant A c)
    (hi : i < csize A c) : clit (lArena ant A K R) c i = clit A c i := by
  have := IsCl.bounds hp hc
  unfold clit; rw [lArena_lt ant A K R (by omega)]

theorem header_lArena_old (hp : Parse ant A 0 (starts ant A 0)) {c : Nat} (hc : IsCl ant A c)
    {j : Nat} (hj : j < 3) : (lArena ant A K R)[c + j]! = A[c + j]! := by
  have := IsCl.bounds hp hc
  rw [lArena_lt ant A K R (by omega)]

theorem csize_lArena_new (hK : K.size < 2 ^ 32) : csize (lArena ant A K R) A.size = K.size := by
  unfold csize; rw [lArena_size_word]; simp; omega

theorem clit_lArena_new {i : Nat} (hi : i < K.size) :
    clit (lArena ant A K R) A.size i = K[i]!.toNat := by
  unfold clit; rw [lArena_K ant A K R hi]

end LArena

end Kitten
end LeanKissat
