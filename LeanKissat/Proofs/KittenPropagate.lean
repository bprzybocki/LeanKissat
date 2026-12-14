import LeanKissat.Proofs.KittenProp

/-!
# Kitten proofs: `propagate` ends and keeps the structural invariant
-/

namespace LeanKissat
namespace Kitten

/-! ### Loops -/

/-- An invariant of a `kwhile` loop holds at the end, where the condition is false. -/
theorem kwhile_inv {α : Type} (cont : α → Bool) (body : (s : α) → cont s = true → α) (I : α → Prop)
    (pres : ∀ s hc, I s → I (body s hc)) :
    ∀ s (h : Acc (WhileR cont body) s), I s →
      I (kwhile cont body s h) ∧ cont (kwhile cont body s h) = false := by
  intro s h
  induction h with
  | intro s _ ih =>
    intro hs
    rw [kwhile]
    split
    · rename_i hc
      exact ih (body s hc) ⟨hc, rfl⟩ (pres s hc hs)
    · rename_i hc
      exact ⟨hs, by simpa using hc⟩

/-- An invariant of a `kwhileI` loop holds at the end, where the condition is false. -/
theorem kwhileI_inv {α : Type} (cont : α → Bool) (P : α → Prop)
    (body : (s : α) → cont s = true → P s → α) (pres : ∀ s hc hp, P (body s hc hp)) (I : α → Prop)
    (presI : ∀ s hc hp, I s → I (body s hc hp)) :
    ∀ s (hp : P s) (h : Acc (WhileRI cont P body) s), I s →
      I (kwhileI cont P body pres s hp h) ∧ cont (kwhileI cont P body pres s hp h) = false := by
  intro s hp h
  induction h with
  | intro s _ ih =>
    intro hs
    rw [kwhileI]
    split
    · rename_i hc
      exact ih (body s hc hp) ⟨hc, hp, rfl⟩ (pres s hc hp) (presI s hc hp hs)
    · rename_i hc
      exact ⟨hs, by simpa using hc⟩

/-! ### The trail is at most half the literals -/

theorem zerosFrom_ge (a : Array Int8) (L : Nat) (h : ∀ x, L ≤ x → a[x]! = 0) :
    ∀ i, a.size - max i L ≤ zerosFrom a i := by
  intro i
  induction hn : a.size - i generalizing i with
  | zero => omega
  | succ n ih =>
    rw [zerosFrom_succ a (by omega)]
    have := ih (i + 1) (by omega)
    by_cases hi : L ≤ i
    · rw [ite_eq_left (h i hi)]; omega
    · split <;> omega

theorem KSb.trail_half {k : Kitten} {wl : Nat → List Katch} (h : KSb k wl) :
    2 * k.trail.size ≤ k.lits := by
  have h1 := h.trail_bound
  have h2 := zerosFrom_ge k.values k.lits h.vals.inactive 0
  have := h.values_size
  have := h.lits_le
  unfold zeros at h1
  omega

theorem KSb.trail_lt_pow {k : Kitten} {wl : Nat → List Katch} (h : KSb k wl) :
    k.trail.size ≤ 2 ^ 31 := by
  have := h.trail_half; have := h.lits_le_pow; omega

theorem QFrame.setP (k : Kitten) (p : UInt32) : QFrame k { k with propagated := p } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _,
    Nat.le_refl _, rfl, fun _ _ => rfl, id, fun _ _ => rfl, fun _ _ => rfl, fun h => h, fun _ => rfl, fun h1 h2 => absurd h2 (by rw [h1]; decide), rfl, rfl⟩

theorem QFrame.setK (k : Kitten) (e : Embedding) : QFrame k { k with kissat := e } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _,
    Nat.le_refl _, rfl, fun _ _ => rfl, id, fun _ _ => rfl, fun _ _ => rfl, fun h => h, fun _ => rfl, fun h1 h2 => absurd h2 (by rw [h1]; decide), rfl, rfl⟩

/-! ### `propagate` -/

/-- The measure of the loop of `propagate`: the unassigned literals and the literals to
  propagate. -/
def propMeasure (s : Kitten × UInt32 × UInt32) : Nat :=
  zeros s.1.values + (s.1.trail.size - s.1.propagated.toNat)

theorem KS.prop_step {s : Kitten × UInt32 × UInt32} (hc : propCont s = true) (h : KS s.1)
    (hs : s.1.status = 0) :
    KS (propBody s hc).1 ∧ QFrame s.1 (propBody s hc).1 ∧
      propMeasure (propBody s hc) < propMeasure s ∧
      ((propBody s hc).2.1 = INVALID ∨ IsClK (propBody s hc).1 (propBody s hc).2.1.toNat) ∧
      (propBody s hc).1.propagated.toNat = s.1.propagated.toNat + 1 := by
  obtain ⟨k, conflict, n⟩ := s
  simp only [propCont, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  dsimp only at h hs ⊢
  have hl := h.trail_lt k.propagated.toNat hc.2
  obtain ⟨h1, h2, h3⟩ := h.propagateLiteral hs hl
  have hpow := h.trail_lt_pow
  unfold Kitten.propBody
  dsimp only
  generalize k.propagateLiteral k.trail[k.propagated.toNat]! = r at h1 h2 h3
  obtain ⟨c, k'⟩ := r
  dsimp only at h1 h2 h3 ⊢
  have hp' : (k'.propagated + 1).toNat = k'.propagated.toNat + 1 := by
    rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat]; rw [h2.propagated]; omega
  have ht := h2.trail_le
  have hm := h2.measure
  refine ⟨{ h1 with propagated := ?_ }, h2.toQFrame.trans (QFrame.setP k' _), ?_, h3, ?_⟩
  · show (k'.propagated + 1).toNat ≤ k'.trail.size
    rw [hp', h2.propagated]; omega
  · unfold propMeasure
    show zeros k'.values + (k'.trail.size - (k'.propagated + 1).toNat) <
      zeros k.values + (k.trail.size - k.propagated.toNat)
    rw [hp', h2.propagated]; omega
  · show (k'.propagated + 1).toNat = k.propagated.toNat + 1
    rw [hp', h2.propagated]

/-- `propagate` ends from a state with the structural invariant and status 0. -/
theorem KS.accProp' (s : Kitten × UInt32 × UInt32) (h : KS s.1) (hs : s.1.status = 0) :
    Acc (WhileR propCont propBody) s :=
  acc_of_measure _ (fun s => KS s.1 ∧ s.1.status = 0) propMeasure
    (fun s t hi ht => by
      obtain ⟨hc, e⟩ := ht
      subst e
      obtain ⟨h1, h2, h3, _⟩ := KS.prop_step hc hi.1 hi.2
      exact ⟨⟨h1, h2.status.trans hi.2⟩, h3⟩) s ⟨h, hs⟩

theorem KS.accProp {k : Kitten} (h : KS k) (hs : k.status = 0) :
    Acc (WhileR propCont propBody) (k, INVALID, 0) := KS.accProp' _ h hs

/-- `propagate` keeps the structural invariant; it ends with a conflict (a clause of the
  arena) or with all literals propagated. -/
theorem KS.propagate {k : Kitten} (h : KS k) (hs : k.status = 0)
    (hp : Acc (WhileR propCont propBody) (k, INVALID, 0)) :
    KS (k.propagate hp).2 ∧ QFrame k (k.propagate hp).2 ∧
      ((k.propagate hp).1 = INVALID ∨ IsClK (k.propagate hp).2 (k.propagate hp).1.toNat) ∧
      k.propagated.toNat ≤ (k.propagate hp).2.propagated.toNat ∧
      ((k.propagate hp).1 = INVALID →
        (k.propagate hp).2.propagated.toNat = (k.propagate hp).2.trail.size) := by
  have := kwhile_inv propCont propBody
    (fun s => KS s.1 ∧ s.1.status = 0 ∧ QFrame k s.1 ∧
      (s.2.1 = INVALID ∨ IsClK s.1 s.2.1.toNat) ∧ k.propagated.toNat ≤ s.1.propagated.toNat)
    (fun s hc hi => by
      obtain ⟨h1, h2, _, h4, h5⟩ := KS.prop_step hc hi.1 hi.2.1
      exact ⟨h1, h2.status.trans hi.2.1, hi.2.2.1.trans h2, h4, by omega⟩)
    (k, INVALID, 0) hp ⟨h, hs, QFrame.refl k, Or.inl rfl, Nat.le_refl _⟩
  unfold Kitten.propagate
  generalize kwhile propCont propBody (k, INVALID, 0) hp = s at this
  obtain ⟨k', c, n⟩ := s
  obtain ⟨⟨h1, _, h3, h4, h5⟩, hc⟩ := this
  dsimp only at h1 h3 h4 h5 hc ⊢
  refine ⟨{ h1 with }, h3.trans (QFrame.setK k' _), h4, h5, ?_⟩
  intro hi
  subst hi
  simp only [propCont, beq_self_eq_true, Bool.true_and, decide_eq_false_iff_not, Nat.not_lt] at hc
  have := h1.propagated
  show k'.propagated.toNat = k'.trail.size
  omega

end Kitten
end LeanKissat
