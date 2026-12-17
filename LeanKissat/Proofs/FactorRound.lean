import LeanKissat.Proofs.FactorInv

/-!
# The formula after a round of factorization

A round that applies the quotient `q` replaces the matrix by the dividers `(x ∨ f_p)` and the
quotients `(¬x ∨ R_k)` for the fresh variable `x`. The formula after the round (`facF`) is the
formula before it on the other variables, with `x` true if and only if every quotient clause
`R_k` holds. Refuting it refutes the formula before (`facF_unsat`), and it implies the new clauses
(`facF_div`, `facF_quo`).
-/

namespace LeanKissat
namespace Solver

/-- The formula after a round with the fresh variable `X` and the quotient literals `R k` (`k < n`):
  `Φ` on the other variables, and `X` true if and only if every quotient clause holds. -/
def facF (Φ : (Nat → Bool) → Prop) (X n : Nat) (R : Nat → List Lit) (β : Nat → Bool) : Prop :=
  (∃ γ, Φ γ ∧ ∀ v, v ≠ X → γ v = β v) ∧ (β X = true ↔ ∀ k < n, ∃ y ∈ R k, litVal β y = true)

theorem litVal_congr {β γ : Nat → Bool} {y : Lit} (h : γ (IDX y).toNat = β (IDX y).toNat) :
    litVal γ y = litVal β y := by
  unfold litVal; rw [h]

/-- Refuting the formula after the round refutes the formula before it. -/
theorem facF_unsat {Φ : (Nat → Bool) → Prop} {X n : Nat} {R : Nat → List Lit}
    (hR : ∀ k < n, ∀ y ∈ R k, (IDX y).toNat ≠ X) (h : ¬ ∃ β, facF Φ X n R β) : ¬ ∃ β, Φ β := by
  classical
  rintro ⟨γ, hγ⟩
  apply h
  let P : Prop := ∀ k < n, ∃ y ∈ R k, litVal γ y = true
  let β : Nat → Bool := fun v => if v = X then Decidable.decide P else γ v
  have hb : ∀ v, v ≠ X → γ v = β v := fun v hv => by
    show γ v = (if v = X then _ else γ v); rw [ite_eq_right hv]
  have hbX : β X = Decidable.decide P := by show (if X = X then _ else _) = _; rw [ite_eq_left rfl]
  have e : ∀ k < n, ∀ y ∈ R k, litVal β y = litVal γ y :=
    fun k hk y hy => (litVal_congr (hb _ (hR k hk y hy))).symm
  refine ⟨β, ⟨γ, hγ, hb⟩, ?_⟩
  rw [hbX, decide_eq_true_iff]
  constructor
  · intro hP k hk; obtain ⟨y, hy, hv⟩ := hP k hk; exact ⟨y, hy, by rw [e k hk y hy]; exact hv⟩
  · intro hall k hk; obtain ⟨y, hy, hv⟩ := hall k hk; exact ⟨y, hy, by rw [← e k hk y hy]; exact hv⟩

/-- The formula after the round agrees with the formula before it below `X`. -/
theorem facF_proj {Φ : (Nat → Bool) → Prop} {X n : Nat} {R : Nat → List Lit} {β : Nat → Bool}
    (h : facF Φ X n R β) : ∃ γ, Φ γ ∧ ∀ v < X, γ v = β v := by
  obtain ⟨γ, hγ, he⟩ := h.1
  exact ⟨γ, hγ, fun v hv => he v (by omega)⟩

/-- The dividers are implied: every clause `D` of the matrix of the factor `f` is implied by `Φ`
  and consists of `f` and quotient literals. -/
theorem facF_div {Φ : (Nat → Bool) → Prop} {X n : Nat} {R : Nat → List Lit} {fresh f : Lit}
    (hlv : ∀ β, litVal β fresh = β X)
    (hD : ∀ k < n, ∃ D : List Lit, Implied Φ D ∧ (∀ y ∈ D, (IDX y).toNat ≠ X) ∧ ∀ y ∈ D, y = f ∨ y ∈ R k)
    (_hR : ∀ k < n, ∀ y ∈ R k, (IDX y).toNat ≠ X) :
    Implied (facF Φ X n R) [fresh, f] := by
  intro β hβ
  cases hX : β X
  · have hn : ¬ ∀ k < n, ∃ y ∈ R k, litVal β y = true := fun hall => by
      rw [hβ.2.mpr hall] at hX; exact absurd hX (by decide)
    obtain ⟨k, hk, hf⟩ : ∃ k < n, ∀ y ∈ R k, litVal β y = false := by
      apply Classical.byContradiction; intro hc; apply hn; intro k hk
      apply Classical.byContradiction; intro hc'
      exact hc ⟨k, hk, fun y hy => by
        cases hv : litVal β y
        · rfl
        · exact absurd ⟨y, hy, hv⟩ hc'⟩
    obtain ⟨D, hi, hv, hm⟩ := hD k hk
    obtain ⟨γ, hγ, he⟩ := hβ.1
    obtain ⟨y, hy, hyt⟩ := hi γ hγ
    have hyb : litVal β y = true := by rw [← litVal_congr (he _ (hv y hy))]; exact hyt
    rcases hm y hy with rfl | hr
    · exact ⟨y, by simp, hyb⟩
    · rw [hf y hr] at hyb; exact absurd hyb (by decide)
  · exact ⟨fresh, by simp, by rw [hlv, hX]⟩

/-- The quotient clauses are implied. -/
theorem facF_quo {Φ : (Nat → Bool) → Prop} {X n : Nat} {R : Nat → List Lit} {fresh : Lit}
    (hlv : ∀ β, litVal β fresh = β X) {k : Nat} (hk : k < n) :
    Implied (facF Φ X n R) (NOT fresh :: R k) := by
  intro β hβ
  cases hX : β X
  · exact ⟨NOT fresh, by simp, by rw [litVal_NOT, hlv, hX]; rfl⟩
  · obtain ⟨y, hy, hv⟩ := hβ.2.mp hX k hk
    exact ⟨y, List.mem_cons_of_mem _ hy, hv⟩

/-! ### The facts of a round -/

theorem get!_mem_toList {α : Type} [Inhabited α] (a : Array α) {k : Nat} (hk : k < a.size) : a[k]! ∈ a.toList := by
  rw [getElem!_pos a k hk]; exact Array.getElem_mem_toList hk

theorem litVal_LIT (β : Nat → Bool) (v : UInt32) (hv : v.toNat < 2 ^ 31) : litVal β (LIT v) = β v.toNat := by
  unfold litVal
  rw [IDX_LIT_toNat v hv]
  have : (LIT v) &&& 1 = 0 := by unfold LIT; bv_k
  rw [this]; simp

section Facts
variable {Φ0 : (Nat → Bool) → Prop} {E : Solver} {Φ : (Nat → Bool) → Prop}

/-- The clause of a watch in the list of `l` in the dense state of factorization: implied, of valid
  literals, containing `l`. -/
theorem fi_qcl {u : Solver} (hI : FI Φ0 E Φ u) {l : Lit} {w : UInt32} (hw : w ∈ (u.watchesOf l).data.toList) :
    Implied Φ (qcl u l w) ∧ (∀ y ∈ qcl u l w, u.ValidLit y) ∧ l ∈ qcl u l w := by
  unfold qcl
  cases hb : watchIsBinary w
  · obtain ⟨hL, hr, hl, -⟩ := hI.wl.occ l w hw hb
    simp only [Bool.false_eq_true, ite_false]
    exact ⟨hI.di.db _ hL, (hI.di.live _ hL).2.2, hl⟩
  · simp only [ite_true]
    obtain ⟨-, k2, k3, -, k5, -⟩ := hI.di.dbin (a := l) (b := watchLit w) ⟨w, hw, hb, rfl⟩
    refine ⟨k5, fun y hy => ?_, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact k2
    · exact k3

/-- The static facts of a round from the invariant of the state after the quotients. -/
theorem rc_of {u u1 : Solver} {qs : Array Quotient} {q : Nat} {fresh : Lit} (hI : FI Φ0 E Φ u) (hM : Mx u qs q)
    (hl : fresh = LIT u.vars) (hv : u1.vars.toNat = u.vars.toNat + 1) : RC u u1 qs q fresh := by
  have hm : ∀ p ≤ q, ∀ k < (qs[q]!).clauses.size,
      (qs[p]!).clauses[k]! ∈ (u.watchesOf (qs[p]!).factor).data.toList := fun p hp k hk =>
    hM.mem p hp _ (get!_mem_toList _ (by rw [hM.size p hp]; exact hk))
  exact ⟨hM, hl, hv, fun p hp k hk y hy => (fi_qcl hI (hm p hp k hk)).2.1 y hy,
    fun p hp k hk => (fi_qcl hI (hm p hp k hk)).2.2⟩

/-- The quotient literals of a position of the matrix. -/
abbrev qR (u : Solver) (qs : Array Quotient) (q : Nat) (k : Nat) : List Lit :=
  qrest u (qs[q]!).factor (qs[q]!).clauses[k]!

/-- The formula after the round that applies the quotient `q`. -/
abbrev roundF (Φ : (Nat → Bool) → Prop) (u : Solver) (qs : Array Quotient) (q : Nat) : (Nat → Bool) → Prop :=
  facF Φ u.vars.toNat (qs[q]!).clauses.size (qR u qs q)

theorem rc_qR {u u1 : Solver} {qs : Array Quotient} {q : Nat} {fresh : Lit} (hR : RC u u1 qs q fresh) :
    ∀ k < (qs[q]!).clauses.size, ∀ y ∈ qR u qs q k, (IDX y).toNat ≠ u.vars.toNat := by
  intro k hk y hy
  have := hR.valid q (Nat.le_refl _) k hk y (mem_qrest.mp hy).1
  omega

theorem round_lv {u : Solver} (hI : FI Φ0 E Φ u) {fresh : Lit} (hl : fresh = LIT u.vars) :
    ∀ β, litVal β fresh = β u.vars.toNat := by
  have := hI.di.shd.inv.ws.varsBound
  intro β; rw [hl]; exact litVal_LIT β u.vars (by simp only [dsh] at this; omega)

/-- The dividers are implied by the formula after the round. -/
theorem round_div {u u1 : Solver} {qs : Array Quotient} {q : Nat} {fresh : Lit} (hI : FI Φ0 E Φ u)
    (hR : RC u u1 qs q fresh) : ∀ p ≤ q, Implied (roundF Φ u qs q) [fresh, (qs[p]!).factor] := by
  intro p hp
  have hm : ∀ k < (qs[q]!).clauses.size,
      (qs[p]!).clauses[k]! ∈ (u.watchesOf (qs[p]!).factor).data.toList := fun k hk =>
    hR.mx.mem p hp _ (get!_mem_toList _ (by rw [hR.mx.size p hp]; exact hk))
  refine facF_div (round_lv hI hR.lit) (fun k hk => ⟨_, (fi_qcl hI (hm k hk)).1, fun y hy => ?_, fun y hy => ?_⟩)
    (rc_qR hR)
  · have := hR.valid p hp k hk y hy; omega
  · rcases (mem_qcl (hR.fac p hp k hk)).mp hy with e | e
    · exact Or.inl e
    · exact Or.inr ((hR.mx.rest hp hk y).mp e)

/-- The quotient clauses are implied by the formula after the round. -/
theorem round_quo {u u1 : Solver} {qs : Array Quotient} {q : Nat} {fresh : Lit} (hI : FI Φ0 E Φ u)
    (hR : RC u u1 qs q fresh) :
    ∀ k < (qs[q]!).clauses.size, Implied (roundF Φ u qs q) (NOT fresh :: qrest u (qs[q]!).factor (qs[q]!).clauses[k]!) :=
  fun _ hk => facF_quo (round_lv hI hR.lit) hk

end Facts

end Solver
end LeanKissat
