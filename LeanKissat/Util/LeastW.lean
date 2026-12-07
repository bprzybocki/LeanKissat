/-!
# The least witness of a decidable existence

`leastW h` is the least `k` with `P k`, given `h : ∃ k, P k`. It is noncomputable and only used
as a termination measure: a loop that looks for the first step where `P` holds recurses on it.
-/

namespace LeanKissat

theorem exists_least {P : Nat → Prop} [DecidablePred P] : ∀ (n : Nat), P n → ∃ k, P k ∧ ∀ j < k, ¬ P j := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases hm : ∃ j < n, P j
    · obtain ⟨j, hj, hp⟩ := hm; exact ih j hj hp
    · exact ⟨n, hn, fun j hj hp => hm ⟨j, hj, hp⟩⟩

/-- The least witness of a decidable existence (only used as a termination measure). -/
noncomputable def leastW {P : Nat → Prop} [DecidablePred P] (h : ∃ k, P k) : Nat :=
  Classical.choose (exists_least h.choose h.choose_spec)

theorem leastW_spec {P : Nat → Prop} [DecidablePred P] (h : ∃ k, P k) :
    P (leastW h) ∧ ∀ j < leastW h, ¬ P j := Classical.choose_spec (exists_least h.choose h.choose_spec)

theorem leastW_unique {P : Nat → Prop} [DecidablePred P] (h : ∃ k, P k) (k : Nat) (hk : P k)
    (hl : ∀ j < k, ¬ P j) : leastW h = k := by
  have ⟨a, b⟩ := leastW_spec h
  rcases Nat.lt_trichotomy (leastW h) k with e | e | e
  · exact absurd a (hl _ e)
  · exact e
  · exact absurd hk (b _ e)

theorem leastW_congr {P Q : Nat → Prop} [DecidablePred P] [DecidablePred Q] (hP : ∃ k, P k) (hQ : ∃ k, Q k)
    (hPQ : ∀ k, P k ↔ Q k) : leastW hP = leastW hQ := by
  have ⟨a, b⟩ := leastW_spec hQ
  exact leastW_unique hP _ ((hPQ _).mpr a) (fun j hj hp => b j hj ((hPQ j).mp hp))

theorem leastW_le {P : Nat → Prop} [DecidablePred P] (h : ∃ k, P k) {k : Nat} (hk : P k) : leastW h ≤ k :=
  Nat.le_of_not_lt fun hl => (leastW_spec h).2 k hl hk

/-- Shifting the search by one step. -/
theorem leastW_succ {P : Nat → Prop} [DecidablePred P] (h : ∃ k, P k) (h0 : ¬ P 0)
    (h' : ∃ k, P (k + 1)) : leastW h' + 1 = leastW h := by
  have ⟨a, b⟩ := leastW_spec h'
  symm
  apply leastW_unique h _ a
  intro j hj hp
  cases j with
  | zero => exact h0 hp
  | succ j => exact b j (by omega) hp

/-- The existence shifted by one step (when `P 0` fails). -/
theorem exists_succ_of {P : Nat → Prop} (h : ∃ k, P k) (h0 : ¬ P 0) : ∃ k, P (k + 1) := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => exact absurd hk h0
  | succ k => exact ⟨k, hk⟩

/-- `f` repeated `n + 1` times, unfolded at the start. -/
theorem repeat_succ_start {α : Type} (f : α → α) (n : Nat) (x : α) :
    Nat.repeat f (n + 1) x = Nat.repeat f n (f x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => show f (Nat.repeat f (n + 1) x) = f (Nat.repeat f n (f x)); rw [ih]

/-- `f` repeated `a + b` times. -/
theorem repeat_add_start {α : Type} (f : α → α) (a b : Nat) (x : α) :
    Nat.repeat f (a + b) x = Nat.repeat f a (Nat.repeat f b x) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; show f (Nat.repeat f (a + b) x) = f (Nat.repeat f a (Nat.repeat f b x)); rw [ih]

/-- The measure decreases when the search moves one step: the least witness for the state after
  one step of `f` is one less. -/
theorem leastW_step {α : Type} (f : α → α) (P : α → Prop) [DecidablePred P] (x : α)
    (h : ∃ k, P (Nat.repeat f k x)) (h0 : ¬ P x) (h' : ∃ k, P (Nat.repeat f k (f x))) :
    leastW h' < leastW h := by
  have hs : ∃ k, P (Nat.repeat f (k + 1) x) := exists_succ_of h h0
  have e := leastW_succ h h0 hs
  rw [leastW_congr h' hs (fun k => by rw [repeat_succ_start])]
  omega

end LeanKissat
