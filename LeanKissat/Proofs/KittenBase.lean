import LeanKissat.Search.Kitten

/-!
# Kitten proofs: basic lemmas

Array access lemmas, the number of unassigned literals, well-foundedness from a measure, and the
layout of the clause arena (`Parse`).
-/

namespace LeanKissat
namespace Kitten

/-! ### Arrays -/

section Arrays
variable {α : Type} [Inhabited α]

theorem gs_self (a : Array α) (i : Nat) (v : α) (h : i < a.size) : (a.set! i v)[i]! = v :=
  Array.getElem!_set!_self a i v h

theorem gs_ne (a : Array α) {i j : Nat} (v : α) (h : i ≠ j) : (a.set! i v)[j]! = a[j]! :=
  Array.getElem!_set!_ne a i j v h

theorem gs (a : Array α) (i j : Nat) (v : α) :
    (a.set! i v)[j]! = if i = j ∧ i < a.size then v else a[j]! := by
  split
  · rename_i h; rw [h.1]; exact gs_self a j v (h.1 ▸ h.2)
  · rename_i h
    by_cases hij : i = j
    · subst hij
      rw [getElem!_neg (a.set! i v) i (by simp; omega), getElem!_neg a i (by omega)]
    · exact gs_ne a v hij

theorem gpush_lt (a : Array α) (v : α) {i : Nat} (h : i < a.size) : (a.push v)[i]! = a[i]! := by
  rw [getElem!_pos (a.push v) i (by simp; omega), getElem!_pos a i h, Array.getElem_push_lt]

theorem gpush_eq (a : Array α) (v : α) : (a.push v)[a.size]! = v := by
  rw [getElem!_pos (a.push v) a.size (by simp)]; simp

theorem gpush (a : Array α) (v : α) (i : Nat) :
    (a.push v)[i]! = if i < a.size then a[i]! else if i = a.size then v else default := by
  split
  · exact gpush_lt a v (by assumption)
  · split
    · subst_vars; exact gpush_eq a v
    · rw [getElem!_neg (a.push v) i (by simp; omega)]

theorem gappend_lt (a b : Array α) {i : Nat} (h : i < a.size) : (a ++ b)[i]! = a[i]! := by
  rw [getElem!_pos (a ++ b) i (by simp; omega), getElem!_pos a i h, Array.getElem_append_left h]

theorem gappend_ge (a b : Array α) {i : Nat} (h : a.size ≤ i) : (a ++ b)[i]! = b[i - a.size]! := by
  by_cases h2 : i < a.size + b.size
  · rw [getElem!_pos (a ++ b) i (by simp; omega), getElem!_pos b (i - a.size) (by omega),
      Array.getElem_append_right h]
  · rw [getElem!_neg (a ++ b) i (by simp; omega), getElem!_neg b (i - a.size) (by omega)]

theorem gpop (a : Array α) {i : Nat} (h : i < a.size - 1) : a.pop[i]! = a[i]! := by
  rw [getElem!_pos a.pop i (by simp; omega), getElem!_pos a i (by omega), Array.getElem_pop]

theorem gshrink (a : Array α) {n i : Nat} (h : i < n) : (a.shrink n)[i]! = a[i]! := by
  by_cases h2 : i < a.size
  · rw [getElem!_pos (a.shrink n) i (by simp; omega), getElem!_pos a i h2,
      Array.getElem_shrink]
  · rw [getElem!_neg (a.shrink n) i (by simp; omega), getElem!_neg a i h2]

theorem gmodify (a : Array α) (i j : Nat) (f : α → α) :
    (a.modify i f)[j]! = if i = j ∧ i < a.size then f a[i]! else a[j]! := by
  split
  · rename_i h; obtain ⟨rfl, hi⟩ := h
    rw [getElem!_pos (a.modify i f) i (by simp; omega), getElem!_pos a i hi, Array.getElem_modify]
    simp
  · rename_i h
    by_cases hj : j < a.size
    · rw [getElem!_pos (a.modify i f) j (by simp; omega), getElem!_pos a j hj]
      simp only [Array.getElem_modify]
      split
      · omega
      · rfl
    · rw [getElem!_neg (a.modify i f) j (by simp; omega), getElem!_neg a j hj]

theorem gresized (a : Array α) (keep n : Nat) (z : α) (i : Nat) :
    (resized a keep n z)[i]! = if i < n then (if i < keep then a[i]! else z) else default := by
  unfold resized
  split
  · rw [getElem!_pos (Array.ofFn _) i (by simp; omega)]; simp
  · rw [getElem!_neg (Array.ofFn _) i (by simp; omega)]

theorem size_resized (a : Array α) (keep n : Nat) (z : α) : (resized a keep n z).size = n := by
  simp [resized]

end Arrays

/-! ### The number of unassigned literals -/

/-- The number of positions `j ≥ i` with value 0. -/
def zerosFrom (a : Array Int8) (i : Nat) : Nat :=
  if i < a.size then (if a[i]! = 0 then 1 else 0) + zerosFrom a (i + 1) else 0
termination_by a.size - i

/-- The number of unassigned literals. -/
def zeros (a : Array Int8) : Nat := zerosFrom a 0

theorem zerosFrom_succ (a : Array Int8) {i : Nat} (h : i < a.size) :
    zerosFrom a i = (if a[i]! = 0 then 1 else 0) + zerosFrom a (i + 1) := by
  rw [zerosFrom]; simp [h]

theorem zerosFrom_end (a : Array Int8) {i : Nat} (h : a.size ≤ i) : zerosFrom a i = 0 := by
  rw [zerosFrom]; simp; omega

theorem zerosFrom_mono (a b : Array Int8) (hs : b.size = a.size)
    (h : ∀ j, j < a.size → b[j]! = 0 → a[j]! = 0) :
    ∀ i, zerosFrom b i ≤ zerosFrom a i := by
  intro i
  induction hn : a.size - i generalizing i with
  | zero => rw [zerosFrom_end a (by omega), zerosFrom_end b (by omega)]; exact Nat.le_refl _
  | succ n ih =>
    rw [zerosFrom_succ a (by omega), zerosFrom_succ b (by omega)]
    have h1 := ih (i + 1) (by omega)
    have h2 := h i (by omega)
    by_cases hb : b[i]! = 0
    · simp only [hb, h2 hb, ↓reduceIte]; omega
    · simp only [hb, ↓reduceIte]; split <;> omega

theorem zerosFrom_lt (a b : Array Int8) (hs : b.size = a.size)
    (h : ∀ j, j < a.size → b[j]! = 0 → a[j]! = 0) {x : Nat} (hx : x < a.size)
    (hax : a[x]! = 0) (hbx : b[x]! ≠ 0) : ∀ i, i ≤ x → zerosFrom b i < zerosFrom a i := by
  intro i
  induction hn : x - i generalizing i with
  | zero =>
    intro hi
    have : i = x := by omega
    subst this
    rw [zerosFrom_succ a hx, zerosFrom_succ b (by omega)]
    simp only [hax, hbx, ↓reduceIte]
    have := zerosFrom_mono a b hs h (i + 1)
    omega
  | succ n ih =>
    intro hi
    rw [zerosFrom_succ a (by omega), zerosFrom_succ b (by omega)]
    have h1 := ih (i + 1) (by omega) (by omega)
    have h2 := h i (by omega)
    by_cases hb : b[i]! = 0
    · simp only [hb, h2 hb, ↓reduceIte]; omega
    · simp only [hb, ↓reduceIte]; split <;> omega

theorem zeros_mono (a b : Array Int8) (hs : b.size = a.size)
    (h : ∀ j, j < a.size → b[j]! = 0 → a[j]! = 0) : zeros b ≤ zeros a :=
  zerosFrom_mono a b hs h 0

theorem zeros_lt (a b : Array Int8) (hs : b.size = a.size)
    (h : ∀ j, j < a.size → b[j]! = 0 → a[j]! = 0) {x : Nat} (hx : x < a.size)
    (hax : a[x]! = 0) (hbx : b[x]! ≠ 0) : zeros b < zeros a :=
  zerosFrom_lt a b hs h hx hax hbx 0 (Nat.zero_le _)

/-! ### Accessibility from a measure -/

theorem acc_of_measure {α : Type} (R : α → α → Prop) (I : α → Prop) (μ : α → Nat)
    (h : ∀ s t, I s → R t s → I t ∧ μ t < μ s) : ∀ s, I s → Acc R s := by
  intro s hs
  induction hn : μ s using Nat.strongRecOn generalizing s with
  | ind n ih =>
    subst hn
    exact ⟨_, fun t ht => (ih (μ t) (h s t hs ht).2 t (h s t hs ht).1 rfl)⟩

/-- A step to a state without successors keeps accessibility. -/
theorem acc_of_measure' {α : Type} (R : α → α → Prop) (I : α → Prop) (μ : α → Nat)
    (h : ∀ s t, I s → R t s → (I t ∧ μ t < μ s) ∨ (∀ u, ¬ R u t)) : ∀ s, I s → Acc R s := by
  intro s hs
  induction hn : μ s using Nat.strongRecOn generalizing s with
  | ind n ih =>
    subst hn
    refine ⟨_, fun t ht => ?_⟩
    rcases h s t hs ht with h1 | h1
    · exact ih (μ t) h1.2 t h1.1 rfl
    · exact ⟨_, fun u hu => absurd hu (h1 u)⟩

/-! ### The clause arena -/

/-- `next_klause` (kitten.c) on the arena `A` (with antecedents tracked if `ant`). -/
def nextK (ant : Bool) (A : Array UInt32) (c : Nat) : Nat :=
  let res := c + 3 + A[c + 1]!.toNat
  if ant && (A[c + 2]! &&& LEARNED_FLAG != 0) then res + A[c]!.toNat else res

theorem nextKlause_eq (k : Kitten) (c : Nat) : k.nextKlause c = nextK k.antecedents k.klauses c :=
  rfl

theorem nextK_ge (ant : Bool) (A : Array UInt32) (c : Nat) :
    c + 3 + A[c + 1]!.toNat ≤ nextK ant A c := by
  unfold nextK; dsimp only; split <;> omega

/-- `Parse ant A c L`: the arena `A` from position `c` consists of the clauses starting at the
  positions in `L` and ends exactly at the end of `A`. -/
inductive Parse (ant : Bool) (A : Array UInt32) : Nat → List Nat → Prop
  | nil : Parse ant A A.size []
  | cons {c : Nat} {L : List Nat} : c < A.size → Parse ant A (nextK ant A c) L →
      Parse ant A c (c :: L)

theorem Parse.le {ant : Bool} {A : Array UInt32} {c : Nat} {L : List Nat}
    (h : Parse ant A c L) : c ≤ A.size := by
  cases h with
  | nil => exact Nat.le_refl _
  | cons hc _ => omega

theorem Parse.mem {ant : Bool} {A : Array UInt32} {c : Nat} {L : List Nat}
    (h : Parse ant A c L) : ∀ d ∈ L, c ≤ d ∧ nextK ant A d ≤ A.size := by
  induction h with
  | nil => intro d hd; simp at hd
  | cons hc hp ih =>
    rename_i c' L'
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨Nat.le_refl _, hp.le⟩
    · have h1 := ih d hd
      have h2 := nextK_ge ant A c'
      exact ⟨by omega, h1.2⟩

theorem Parse.sep {ant : Bool} {A : Array UInt32} {c : Nat} {L : List Nat}
    (h : Parse ant A c L) : ∀ d ∈ L, ∀ e ∈ L, d < e → nextK ant A d ≤ e := by
  induction h with
  | nil => intro d hd; simp at hd
  | cons hc hp ih =>
    rename_i c' L'
    intro d hd e he hde
    have hm := hp.mem
    have hg := nextK_ge ant A c'
    rcases List.mem_cons.mp hd with h1 | h1
    · subst h1
      rcases List.mem_cons.mp he with h2 | h2
      · omega
      · exact (hm e h2).1
    · rcases List.mem_cons.mp he with h2 | h2
      · subst h2; have := (hm d h1).1; have := nextK_ge ant A d; omega
      · exact ih d h1 e h2 hde

theorem Parse.unique {ant : Bool} {A : Array UInt32} {c : Nat} {L L' : List Nat}
    (h : Parse ant A c L) (h' : Parse ant A c L') : L = L' := by
  induction h generalizing L' with
  | nil => cases h' with
    | nil => rfl
    | cons hc _ => omega
  | cons hc hp ih =>
    cases h' with
    | nil => omega
    | cons _ hp' => rw [ih hp']

/-- If `nextK` agrees on the clauses, the parse carries over. -/
theorem Parse.frame {ant : Bool} {A A' : Array UInt32} {c : Nat} {L : List Nat}
    (h : Parse ant A c L) (hs : A'.size = A.size)
    (hn : ∀ d ∈ L, nextK ant A' d = nextK ant A d) : Parse ant A' c L := by
  induction h with
  | nil => rw [← hs]; exact .nil
  | cons hc hp ih =>
    rename_i c' L'
    have e := hn c' (List.mem_cons_self ..)
    refine .cons (by omega) ?_
    rw [e]
    exact ih fun d hd => hn d (List.mem_cons_of_mem _ hd)

/-- `nextK` only reads the header of a clause. -/
theorem nextK_congr {ant : Bool} {A A' : Array UInt32} {d : Nat} (h0 : A'[d]! = A[d]!)
    (h1 : A'[d + 1]! = A[d + 1]!) (h2 : A'[d + 2]! = A[d + 2]!) :
    nextK ant A' d = nextK ant A d := by
  unfold nextK; rw [h0, h1, h2]

/-- Appending a clause to the arena. -/
theorem Parse.append {ant : Bool} {A : Array UInt32} {c : Nat} {L : List Nat}
    (h : Parse ant A c L) (B : Array UInt32) (hB : 0 < B.size)
    (hn : nextK ant (A ++ B) A.size = A.size + B.size) :
    Parse ant (A ++ B) c (L ++ [A.size]) := by
  induction h with
  | nil =>
    refine .cons (by simp; omega) ?_
    rw [hn]
    have : (A ++ B).size = A.size + B.size := Array.size_append ..
    rw [← this]
    exact .nil
  | cons hc hp ih =>
    rename_i c' L'
    have hle := hp.le
    have hg := nextK_ge ant A c'
    have e : nextK ant (A ++ B) c' = nextK ant A c' :=
      nextK_congr (gappend_lt A B (by omega)) (gappend_lt A B (by omega))
        (gappend_lt A B (by omega))
    refine .cons (by simp; omega) ?_
    rw [e]
    exact ih

theorem Parse.empty (ant : Bool) : Parse ant (#[] : Array UInt32) 0 [] := .nil

end Kitten
end LeanKissat
