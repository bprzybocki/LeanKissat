/-!
# Generic lemmas about `for` loops in `Id` code
-/

namespace LeanKissat

theorem forIn_list_inv {α β : Type} (P : β → Prop) (f : α → β → Id (ForInStep β))
    (hf : ∀ a b, P b → P (f a b).value) : ∀ (L : List α) (b : β), P b → P (forIn L b f) := by
  intro L
  induction L with
  | nil => intro b hb; exact hb
  | cons x xs ih =>
    intro b hb
    rw [List.forIn_cons]
    have := hf x b hb
    generalize f x b = r at this ⊢
    cases r with
    | done c => exact this
    | yield c => exact ih c this

/-- `forIn_list_inv` with the membership of the elements. -/
theorem forIn_list_inv_mem {α β : Type} (P : β → Prop) (f : α → β → Id (ForInStep β)) :
    ∀ (L : List α), (∀ a ∈ L, ∀ b, P b → P (f a b).value) → ∀ (b : β), P b → P (forIn L b f) := by
  intro L
  induction L with
  | nil => intro _ b hb; exact hb
  | cons x xs ih =>
    intro hf b hb
    rw [List.forIn_cons]
    have := hf x (List.mem_cons_self ..) b hb
    generalize f x b = r at this ⊢
    cases r with
    | done c => exact this
    | yield c => exact ih (fun a ha => hf a (List.mem_cons_of_mem _ ha)) c this

theorem forIn_range_inv {β : Type} (P : β → Prop) (n : Nat) (f : Nat → β → Id (ForInStep β))
    (hf : ∀ a b, P b → P (f a b).value) (b : β) (hb : P b) : P (forIn [:n] b f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact forIn_list_inv P f hf _ b hb

theorem id_bind_inv {α β : Type} {Q : α → Prop} {P : β → Prop} {x : Id α} {f : α → Id β} (hx : Q x)
    (hf : ∀ a, Q a → P (f a)) : P (x >>= f) := hf x hx

theorem forIn_list_inc_le (c : UInt32 → Prop) [DecidablePred c] :
    ∀ (L : List Nat) (r : UInt32), r.toNat + L.length < 2 ^ 32 →
    (forIn (m := Id) L r (fun _ r => if c r then pure (ForInStep.done r) else pure (ForInStep.yield (r + 1)))).toNat
      ≤ r.toNat + L.length := by
  intro L
  induction L with
  | nil => intro r _; exact Nat.le_add_right _ _
  | cons x xs ih =>
    intro r hr
    rw [List.forIn_cons]
    by_cases h : c r
    · simp only [h, ↓reduceIte]; show r.toNat ≤ _; omega
    · simp only [h, ↓reduceIte]
      have hr1 : (r + 1).toNat = r.toNat + 1 := by simp at hr ⊢; omega
      have := ih (r + 1) (by simp at hr; omega)
      simp only [List.length_cons] at hr ⊢
      show (forIn (m := Id) xs (r + 1) _).toNat ≤ _
      omega

theorem forIn_range_inc_le (c : UInt32 → Prop) [DecidablePred c] (n : Nat) (hn : n < 2 ^ 32) :
    (forIn (m := Id) [:n] (0 : UInt32) (fun _ r => if c r then pure (ForInStep.done r)
      else pure (ForInStep.yield (r + 1)))).toNat ≤ n := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have := forIn_list_inc_le c (List.range' 0 [:n].size [:n].step) 0 (by simp [Std.Legacy.Range.size]; omega)
  simpa [Std.Legacy.Range.size] using this

/-- Loop invariant with the loop index: `P j b` holds before processing index `j`. -/
theorem forIn_range'_idx {β : Type} (P : Nat → β → Prop) (f : Nat → β → Id (ForInStep β)) (n : Nat)
    (hf : ∀ j b, j < n → P j b → P (j + 1) (f j b).value) :
    ∀ (m a : Nat) (b : β), a + m = n → P a b → ∃ k, k ≤ n ∧ P k (forIn (List.range' a m) b f) := by
  intro m
  induction m with
  | zero => intro a b h hb; exact ⟨a, by omega, hb⟩
  | succ m ih =>
    intro a b h hb
    rw [List.range'_succ, List.forIn_cons]
    have := hf a b (by omega) hb
    generalize f a b = r at this ⊢
    cases r with
    | done c => exact ⟨a + 1, by omega, this⟩
    | yield c => exact ih (a + 1) c (by omega) this

theorem forIn_range_idx {β : Type} (P : Nat → β → Prop) (n : Nat) (f : Nat → β → Id (ForInStep β))
    (hf : ∀ j b, j < n → P j b → P (j + 1) (f j b).value) (b : β) (hb : P 0 b) :
    ∃ k, k ≤ n ∧ P k (forIn [:n] b f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have := forIn_range'_idx P f n hf n 0 b (by simp) hb
  simpa [Std.Legacy.Range.size] using this

/-- Loop invariant knowing that the loop index is in range. -/
theorem forIn_range_inv' {β : Type} (P : β → Prop) (n : Nat) (f : Nat → β → Id (ForInStep β))
    (hf : ∀ a b, a < n → P b → P (f a b).value) (b : β) (hb : P b) : P (forIn [:n] b f) := by
  obtain ⟨_, _, h⟩ := forIn_range_idx (fun _ b => P b) n f (fun j b hj h => hf j b hj h) b hb
  exact h

theorem forIn_range'_all {β : Type} (P : Nat → β → Prop) (f : Nat → β → Id (ForInStep β)) (n : Nat)
    (hf : ∀ j b, j < n → P j b → ∃ c, f j b = ForInStep.yield c ∧ P (j + 1) c) :
    ∀ (m a : Nat) (b : β), a + m = n → P a b → P n (forIn (List.range' a m) b f) := by
  intro m
  induction m with
  | zero => intro a b h hb; simp at h; subst h; exact hb
  | succ m ih =>
    intro a b h hb
    rw [List.range'_succ, List.forIn_cons]
    obtain ⟨c, hc, hP⟩ := hf a b (by omega) hb
    rw [hc]
    exact ih (a + 1) c (by omega) hP

/-- A loop that never breaks establishes its invariant for all indices. -/
theorem forIn_range_all {β : Type} (P : Nat → β → Prop) (n : Nat) (f : Nat → β → Id (ForInStep β))
    (hf : ∀ j b, j < n → P j b → ∃ c, f j b = ForInStep.yield c ∧ P (j + 1) c) (b : β) (hb : P 0 b) :
    P n (forIn [:n] b f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have := forIn_range'_all P f n hf n 0 b (by simp) hb
  simpa [Std.Legacy.Range.size] using this

end LeanKissat
