import LeanKissat.Proofs.KittenInc

/-!
# Kitten proofs: conflict analysis finds the first UIP
-/

namespace LeanKissat
namespace Kitten

/-! ### Marks and analyzed variables -/

/-- Every mark is of an analyzed variable; the analyzed variables are distinct marked variables
  with property `P`. -/
structure MarkP (m : Nat) (P : Nat → Prop) (M : Array Bool) (A : Array UInt32) : Prop where
  size : M.size = m
  mem : ∀ v : Nat, M[v]! = true → ∃ i, i < A.size ∧ A[i]!.toNat = v
  prop : ∀ i, i < A.size → P A[i]!.toNat ∧ M[A[i]!.toNat]! = true
  nodup : ∀ i j, i < A.size → j < A.size → i ≠ j → A[i]! ≠ A[j]!

theorem MarkP.mark {m : Nat} {P : Nat → Prop} {M : Array Bool} {A : Array UInt32}
    (h : MarkP m P M A) {x : Nat} (hx : x < m) (hx32 : x < 2 ^ 32) (hM : M[x]! = false)
    (hP : P x) : MarkP m P (M.set! x true) (A.push (UInt32.ofNat x)) := by
  have hxx : (UInt32.ofNat x).toNat = x := toNat_ofNat_lt hx32
  have hxM : x < M.size := by rw [h.size]; exact hx
  refine ⟨by simp [h.size], fun v hv => ?_, fun i hi => ?_, fun i j hi hj hij => ?_⟩
  · rw [gs] at hv
    split at hv
    · rename_i e
      exact ⟨A.size, by simp, by rw [gpush_eq, hxx]; exact e.1⟩
    · obtain ⟨i, hi, e⟩ := h.mem v hv
      exact ⟨i, by simp; omega, by rw [gpush_lt _ _ hi]; exact e⟩
  · simp only [Array.size_push] at hi
    by_cases e : i = A.size
    · subst e
      rw [gpush_eq, hxx, gs_self _ _ _ hxM]
      exact ⟨hP, rfl⟩
    · rw [gpush_lt _ _ (by omega)]
      obtain ⟨r1, r2⟩ := h.prop i (by omega)
      refine ⟨r1, ?_⟩
      rw [gs]; split
      · rfl
      · exact r2
  · simp only [Array.size_push] at hi hj
    have key : ∀ j, j < A.size → A[j]! ≠ UInt32.ofNat x := fun j hj e => by
      have := (h.prop j hj).2
      rw [e, hxx, hM] at this
      exact absurd this (by decide)
    by_cases ei : i = A.size
    · subst ei
      rw [gpush_eq, gpush_lt _ _ (by omega)]
      exact fun e => key j (by omega) e.symm
    · by_cases ej : j = A.size
      · subst ej
        rw [gpush_eq, gpush_lt _ _ (by omega)]
        exact key i (by omega)
      · rw [gpush_lt _ _ (by omega), gpush_lt _ _ (by omega)]
        exact h.nodup i j (by omega) (by omega) hij

theorem MarkP.size_le {m : Nat} {P : Nat → Prop} {M : Array Bool} {A : Array UInt32}
    (h : MarkP m P M A) (n : Nat) (hP : ∀ v, P v → v < n) : A.size ≤ n :=
  nodup_size_le A n (fun i hi => hP _ (h.prop i hi).1) h.nodup

/-! ### Marked trail positions on a level -/

/-- The number of marked trail positions below `p` on level `L`. -/
def cntL (T lev : Array UInt32) (L : UInt32) (M : Array Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => cntL T lev L M i +
      if M[T[i]!.toNat / 2]! = true ∧ lev[T[i]!.toNat / 2]! = L then 1 else 0

theorem cntL_le (T lev : Array UInt32) (L : UInt32) (M : Array Bool) (p : Nat) :
    cntL T lev L M p ≤ p := by
  induction p with
  | zero => simp [cntL]
  | succ p ih => simp only [cntL]; split <;> omega

theorem cntL_set (T lev : Array UInt32) (L : UInt32) (M : Array Bool) {x : Nat}
    (hM : M[x]! = false) (hx : x < M.size) :
    ∀ p, (∀ i j, i < p → j < p → T[i]!.toNat / 2 = x → T[j]!.toNat / 2 = x → i = j) →
      cntL T lev L (M.set! x true) p =
        cntL T lev L M p + if lev[x]! = L ∧ ∃ i, i < p ∧ T[i]!.toNat / 2 = x then 1 else 0 := by
  intro p
  induction p with
  | zero => intro _; simp [cntL]
  | succ p ih =>
    intro hnd
    have ih' := ih (fun i j hi hj => hnd i j (by omega) (by omega))
    simp only [cntL]
    rw [ih']
    by_cases e : T[p]!.toNat / 2 = x
    · have hno : ¬ ∃ i, i < p ∧ T[i]!.toNat / 2 = x := fun ⟨i, hi, ei⟩ => by
        have := hnd i p (by omega) (by omega) ei e; omega
      rw [e, gs_self _ _ _ hx, hM]
      simp only [hno, and_false, ↓reduceIte, Nat.add_zero, true_and, Bool.false_eq_true, false_and]
      by_cases hl : lev[x]! = L
      · simp only [hl, ↓reduceIte, true_and]
        rw [ite_eq_left ⟨p, by omega, e⟩]
      · simp only [hl, ↓reduceIte, false_and]
    · rw [gs_ne _ _ (Ne.symm e)]
      have hiff : (∃ i, i < p + 1 ∧ T[i]!.toNat / 2 = x) ↔ (∃ i, i < p ∧ T[i]!.toNat / 2 = x) :=
        ⟨fun ⟨i, hi, ei⟩ => ⟨i, by
          by_cases hip : i = p
          · subst hip; exact absurd ei e
          · omega, ei⟩, fun ⟨i, hi, ei⟩ => ⟨i, by omega, ei⟩⟩
      simp only [hiff]
      omega

theorem cntL_pos (T lev : Array UInt32) (L : UInt32) (M : Array Bool) :
    ∀ p, 1 ≤ cntL T lev L M p →
      ∃ i, i < p ∧ M[T[i]!.toNat / 2]! = true ∧ lev[T[i]!.toNat / 2]! = L := by
  intro p
  induction p with
  | zero => simp [cntL]
  | succ p ih =>
    intro h
    simp only [cntL] at h
    split at h
    · rename_i e; exact ⟨p, by omega, e.1, e.2⟩
    · obtain ⟨i, hi, e⟩ := ih (by omega); exact ⟨i, by omega, e⟩

theorem cntL_pos_of (T lev : Array UInt32) (L : UInt32) (M : Array Bool) :
    ∀ p, (∃ i, i < p ∧ M[T[i]!.toNat / 2]! = true ∧ lev[T[i]!.toNat / 2]! = L) →
      1 ≤ cntL T lev L M p := by
  intro p
  induction p with
  | zero => intro ⟨i, hi, _⟩; omega
  | succ p ih =>
    intro ⟨i, hi, e⟩
    simp only [cntL]
    by_cases hip : i = p
    · subst hip; rw [ite_eq_left e]; omega
    · have := ih ⟨i, by omega, e⟩; omega

theorem cntL_gap (T lev : Array UInt32) (L : UInt32) (M : Array Bool) (q : Nat) :
    ∀ p, q < p → (∀ i, q < i → i < p → M[T[i]!.toNat / 2]! = false) →
      cntL T lev L M p = cntL T lev L M (q + 1) := by
  intro p
  induction p with
  | zero => intro h; omega
  | succ p ih =>
    intro hq hg
    by_cases e : q = p
    · subst e; rfl
    · simp only [cntL]
      rw [ite_eq_right (fun h => by rw [hg p (by omega) (by omega)] at h; exact absurd h.1 (by decide))]
      have := ih (by omega) (fun i h1 h2 => hg i h1 (by omega))
      simp only [cntL] at this ⊢
      omega

/-! ### The marked variable down the trail -/

theorem findMarked_spec (k : Kitten) :
    ∀ p, (∃ i, i < p ∧ k.marks[k.trail[i]!.toNat / 2]! = true) →
      ∃ q, q < p ∧ k.findMarked p = (k.trail[q]!, q) ∧ k.marks[k.trail[q]!.toNat / 2]! = true ∧
        ∀ i, q < i → i < p → k.marks[k.trail[i]!.toNat / 2]! = false := by
  intro p
  induction p with
  | zero => intro ⟨i, hi, _⟩; omega
  | succ p ih =>
    intro ⟨i, hi, e⟩
    rw [findMarked]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    split
    · rename_i hm
      rw [toNat_div_two] at hm
      exact ⟨p, by omega, rfl, hm, fun j h1 h2 => by omega⟩
    · rename_i hm
      rw [toNat_div_two] at hm
      have hm' : k.marks[k.trail[p]!.toNat / 2]! = false := by simpa using hm
      have hip : i ≠ p := fun e' => by subst e'; rw [hm'] at e; exact absurd e (by decide)
      obtain ⟨q, hq, e1, e2, e3⟩ := ih ⟨i, by omega, e⟩
      refine ⟨q, by omega, e1, e2, fun j h1 h2 => ?_⟩
      by_cases hj : j = p
      · subst hj; exact hm'
      · exact e3 j h1 (by omega)

/-! ### The literal loop of the analysis -/

/-- A state of the analysis: marks, analyzed variables, resolved clauses and the clause being
  learned. -/
def anSt (k : Kitten) (M : Array Bool) (A R K : Array UInt32) : Kitten :=
  { k with marks := M, analyzed := A, resolved := R, klause := K }

/-- The clause being learned: a placeholder at position 0 and false literals of distinct marked
  variables below the conflict level, the one of the highest level `jump` at position 1. -/
structure KlP (k0 : Kitten) (M : Array Bool) (K : Array UInt32) (jump size : UInt32) : Prop where
  size : K.size = size.toNat
  pos : 1 ≤ K.size
  lit : ∀ i, 1 ≤ i → i < K.size → K[i]!.toNat < k0.lits ∧ k0.values[K[i]!.toNat]! = -1 ∧
    k0.levels[K[i]!.toNat / 2]! < k0.level ∧ M[K[i]!.toNat / 2]! = true ∧
    k0.levels[K[i]!.toNat / 2]! ≤ jump
  distinct : ∀ i j, 1 ≤ i → 1 ≤ j → i < K.size → j < K.size → i ≠ j →
    K[i]!.toNat / 2 ≠ K[j]!.toNat / 2
  jump0 : K.size = 1 → jump = 0
  jump1 : 1 < K.size → k0.levels[K[1]!.toNat / 2]! = jump

theorem KlP.mono {k0 : Kitten} {M M' : Array Bool} {K : Array UInt32} {jump size : UInt32}
    (h : KlP k0 M K jump size) (hm : ∀ v : Nat, M[v]! = true → M'[v]! = true) :
    KlP k0 M' K jump size :=
  ⟨h.size, h.pos, fun i h1 h2 => by
    obtain ⟨a, b, c, d, e⟩ := h.lit i h1 h2; exact ⟨a, b, c, hm _ d, e⟩, h.distinct, h.jump0, h.jump1⟩

theorem gset_push_lt (K : Array UInt32) (x y : UInt32) {i : Nat} (hi : i < K.size) (hi1 : i ≠ 1) :
    ((K.set! 1 x).push y)[i]! = K[i]! := by
  rw [gpush_lt _ _ (by simp; omega), gs_ne _ _ (Ne.symm hi1)]

theorem KlP.push {k0 : Kitten} {M : Array Bool} {K : Array UInt32} {jump size : UInt32}
    (h : KlP k0 M K jump size) {x : UInt32} (hx : x.toNat < k0.lits)
    (hv : k0.values[x.toNat]! = -1) (hl : k0.levels[x.toNat / 2]! < k0.level)
    (hM : M[x.toNat / 2]! = false) (hMs : x.toNat / 2 < M.size) (hsz : size.toNat + 1 < 2 ^ 32)
    (K' : Array UInt32) (j' : UInt32)
    (hK : (jump < k0.levels[x.toNat / 2]! ∧ 1 < size ∧ K' = (K.set! 1 x).push K[1]! ∧
            j' = k0.levels[x.toNat / 2]!) ∨
          (jump < k0.levels[x.toNat / 2]! ∧ ¬ 1 < size ∧ K' = K.push x ∧ j' = k0.levels[x.toNat / 2]!) ∨
          (¬ jump < k0.levels[x.toNat / 2]! ∧ K' = K.push x ∧ j' = jump)) :
    KlP k0 (M.set! (x.toNat / 2) true) K' j' (size + 1) := by
  have hs1 : (size + 1).toNat = size.toNat + 1 := by
    rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat]; omega
  have hm : ∀ v : Nat, M[v]! = true → (M.set! (x.toNat / 2) true)[v]! = true := fun v hv => by
    rw [gs]; split
    · rfl
    · exact hv
  have hMx : (M.set! (x.toNat / 2) true)[x.toNat / 2]! = true := gs_self _ _ _ hMs
  have hne : ∀ i, 1 ≤ i → i < K.size → K[i]!.toNat / 2 ≠ x.toNat / 2 := fun i h1 h2 e => by
    have := (h.lit i h1 h2).2.2.2.1; rw [e, hM] at this; exact absurd this (by decide)
  have hK1 := h.size
  have hpos := h.pos
  rcases hK with ⟨hj, h1s, rfl, rfl⟩ | ⟨hj, h1s, rfl, rfl⟩ | ⟨hj, rfl, hje⟩
  · -- the new literal goes to position 1, the old one to the end
    have h1K : 1 < K.size := by
      have : 1 < size.toNat := by simpa [UInt32.lt_iff_toNat_lt] using h1s
      omega
    have hsz' : ((K.set! 1 x).push K[1]!).size = K.size + 1 := by simp
    have g1 : ((K.set! 1 x).push K[1]!)[1]! = x := by
      rw [gpush_lt _ _ (by simp; omega), gs_self _ _ _ h1K]
    have gl : ((K.set! 1 x).push K[1]!)[K.size]! = K[1]! := by
      have := gpush_eq (K.set! 1 x) K[1]!; simpa using this
    have hold := h.lit 1 (Nat.le_refl _) h1K
    have hj1 := h.jump1 h1K
    have hlit : ∀ i, 1 ≤ i → i < K.size + 1 →
        (((K.set! 1 x).push K[1]!)[i]! = x ∧ i = 1) ∨
        (((K.set! 1 x).push K[1]!)[i]! = K[1]! ∧ i = K.size) ∨
        (((K.set! 1 x).push K[1]!)[i]! = K[i]! ∧ 1 < i ∧ i < K.size) := by
      intro i h1 h2
      by_cases e1 : i = 1
      · subst e1; exact Or.inl ⟨g1, rfl⟩
      · by_cases e2 : i = K.size
        · subst e2; exact Or.inr (Or.inl ⟨gl, rfl⟩)
        · exact Or.inr (Or.inr ⟨gset_push_lt K x _ (by omega) e1, by omega, by omega⟩)
    refine ⟨by rw [hsz', hs1, hK1], by rw [hsz']; omega, fun i h1 h2 => ?_, fun i j h1 h2 h3 h4 hij => ?_,
      fun e => by rw [hsz'] at e; omega, fun _ => by rw [g1]⟩
    · rw [hsz'] at h2
      rcases hlit i h1 h2 with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, hi1, hi2⟩ <;> rw [e]
      · exact ⟨hx, hv, hl, hMx, UInt32.le_refl _⟩
      · obtain ⟨a, b, c, d, _⟩ := hold
        exact ⟨a, b, c, hm _ d, by rw [hj1]; exact UInt32.le_of_lt hj⟩
      · obtain ⟨a, b, c, d, e'⟩ := h.lit i (by omega) hi2
        exact ⟨a, b, c, hm _ d, UInt32.le_trans e' (UInt32.le_of_lt hj)⟩
    · rw [hsz'] at h3 h4
      rcases hlit i h1 h3 with ⟨ei, ii⟩ | ⟨ei, ii⟩ | ⟨ei, ii1, ii2⟩ <;>
        rcases hlit j h2 h4 with ⟨ej, jj⟩ | ⟨ej, jj⟩ | ⟨ej, jj1, jj2⟩ <;> rw [ei, ej]
      · omega
      · exact Ne.symm (hne 1 (Nat.le_refl _) h1K)
      · exact Ne.symm (hne j (by omega) jj2)
      · exact hne 1 (Nat.le_refl _) h1K
      · omega
      · exact h.distinct 1 j (Nat.le_refl _) (by omega) h1K jj2 (by omega)
      · exact hne i (by omega) ii2
      · exact h.distinct i 1 (by omega) (Nat.le_refl _) ii2 h1K (by omega)
      · exact h.distinct i j (by omega) (by omega) ii2 jj2 hij
  · -- the clause had only the placeholder
    have h1K : K.size = 1 := by
      have : ¬ 1 < size.toNat := by simpa [UInt32.lt_iff_toNat_lt] using h1s
      omega
    have hsz' : (K.push x).size = 2 := by simp; omega
    have g1 : (K.push x)[1]! = x := by
      have := gpush_eq K x; rw [h1K] at this; exact this
    refine ⟨by rw [hsz', hs1, ← hK1, h1K], by rw [hsz']; omega, fun i h1 h2 => ?_,
      fun i j h1 h2 h3 h4 hij => by rw [hsz'] at h3 h4; omega, fun e => by rw [hsz'] at e; omega,
      fun _ => by rw [g1]⟩
    rw [hsz'] at h2
    have : i = 1 := by omega
    subst this
    rw [g1]
    exact ⟨hx, hv, hl, hMx, UInt32.le_refl _⟩
  · -- the new literal goes to the end
    rw [hje]
    have hsz' : (K.push x).size = K.size + 1 := by simp
    have gl : (K.push x)[K.size]! = x := gpush_eq K x
    have hj' : k0.levels[x.toNat / 2]! ≤ jump := by
      simpa [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] using hj
    refine ⟨by rw [hsz', hs1, hK1], by rw [hsz']; omega, fun i h1 h2 => ?_,
      fun i j h1 h2 h3 h4 hij => ?_, fun e => by rw [hsz'] at e; omega, fun h2 => ?_⟩
    · rw [hsz'] at h2
      by_cases e : i = K.size
      · subst e; rw [gl]; exact ⟨hx, hv, hl, hMx, hj'⟩
      · rw [gpush_lt _ _ (by omega)]
        obtain ⟨a, b, c, d, e'⟩ := h.lit i h1 (by omega)
        exact ⟨a, b, c, hm _ d, e'⟩
    · rw [hsz'] at h3 h4
      by_cases ei : i = K.size
      · subst ei
        rw [gl, gpush_lt _ _ (by omega)]
        exact Ne.symm (hne j h2 (by omega))
      · by_cases ej : j = K.size
        · subst ej
          rw [gl, gpush_lt _ _ (by omega)]
          exact hne i h1 (by omega)
        · rw [gpush_lt _ _ (by omega), gpush_lt _ _ (by omega)]
          exact h.distinct i j h1 h2 (by omega) (by omega) hij
    · by_cases e : 1 < K.size
      · rw [gpush_lt _ _ e]; exact h.jump1 e
      · have e1 : K.size = 1 := by omega
        have := gpush_eq K x; rw [e1] at this; rw [this]
        have hj0 := h.jump0 e1
        rw [hj0] at hj' ⊢
        exact UInt32.le_antisymm hj' UInt32.zero_le

/-- A literal of a clause being analyzed: false, below the conflict level or on it and on the
  trail below `p`. -/
def ACond (k0 : Kitten) (p : Nat) (l : Nat) : Prop :=
  l < k0.lits ∧ k0.values[l]! = -1 ∧
  (k0.levels[l / 2]! < k0.level ∨
    (k0.levels[l / 2]! = k0.level ∧ ∃ i, i < p ∧ k0.trail[i]!.toNat / 2 = l / 2))

/-- An assigned variable. -/
def AVar (k0 : Kitten) (v : Nat) : Prop := v < k0.lits / 2 ∧ k0.values[2 * v]! ≠ 0

theorem KlP.size_le {k0 : Kitten} {M : Array Bool} {K : Array UInt32} {jump size : UInt32}
    (h : KlP k0 M K jump size) (hev : k0.lits % 2 = 0) : K.size ≤ k0.lits / 2 + 1 := by
  have hnd := nodup_map_range (n := K.size - 1) (f := fun i => K[i + 1]!.toNat / 2) (by
    intro i j hi hj e
    exact Classical.byContradiction fun hij =>
      h.distinct (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega) e)
  have := nodup_length_le hnd (n := k0.lits / 2) (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have := (h.lit (i + 1) (by omega) (by have := List.mem_range.mp hi; omega)).1
    omega)
  simp at this
  omega

theorem klit_toNat (k : Kitten) (c i : Nat) : (k.klit c i).toNat = clit k.klauses c i := rfl

theorem klit_var (k : Kitten) (c i : Nat) : (k.klit c i / 2).toNat = clit k.klauses c i / 2 := by
  rw [toNat_div_two]; rfl

theorem anaLits_spec (k0 : Kitten) (h : KS k0) (hkt : KT k0) (R : Array UInt32) (c p n : Nat)
    (hp : p ≤ k0.trail.size) :
    ∀ i (M : Array Bool) (A K : Array UInt32) (op jump size : UInt32), i ≤ n →
      MarkP k0.marks.size (AVar k0) M A → KlP k0 M K jump size →
      op.toNat = cntL k0.trail k0.levels k0.level M p →
      (∀ t, i ≤ t → t < n → M[clit k0.klauses c t / 2]! = true ∨ ACond k0 p (clit k0.klauses c t)) →
      ∃ (M' : Array Bool) (A' K' : Array UInt32) (op' jump' size' : UInt32),
        (anSt k0 M A R K).anaLits c k0.level i n op jump size = (anSt k0 M' A' R K', op', jump', size') ∧
        MarkP k0.marks.size (AVar k0) M' A' ∧ KlP k0 M' K' jump' size' ∧
        op'.toNat = cntL k0.trail k0.levels k0.level M' p ∧
        (∀ v : Nat, M[v]! = true → M'[v]! = true) ∧
        (∀ t, i ≤ t → t < n → M'[clit k0.klauses c t / 2]! = true) := by
  intro i
  induction hn : n - i generalizing i with
  | zero =>
    intro M A K op jump size hi hM hK hop _
    refine ⟨M, A, K, op, jump, size, ?_, hM, hK, hop, fun _ h => h, fun t h1 h2 => by omega⟩
    rw [anaLits, ite_eq_right (by omega)]
  | succ d ih =>
    intro M A K op jump size hi hM hK hop hc
    have hi' : i < n := by omega
    have hlp := h.lits_le_pow
    have hlm : k0.lits / 2 ≤ k0.marks.size := by rw [h.marks_size]; have := h.lits_le; omega
    have htp := h.trail_lt_pow
    have hev : k0.lits % 2 = 0 := by rw [h.lits_eq]; omega
    have hnd : ∀ a b, a < p → b < p → k0.trail[a]!.toNat / 2 = clit k0.klauses c i / 2 →
        k0.trail[b]!.toNat / 2 = clit k0.klauses c i / 2 → a = b := fun a b ha hb ea eb =>
      Classical.byContradiction fun hab =>
        hkt.trail_nodup a b (by omega) (by omega) hab (by rw [ea, eb])
    rw [anaLits, ite_eq_left hi']
    dsimp only
    have em : (anSt k0 M A R K).marks = M := rfl
    have el : (anSt k0 M A R K).levels = k0.levels := rfl
    have ek : (anSt k0 M A R K).klause = K := rfl
    rw [em, klit_var, el]
    split
    · rename_i hm
      obtain ⟨M', A', K', op', jump', size', e, h1, h2, h3, h4, h5⟩ :=
        ih (i + 1) (by omega) M A K op jump size (by omega) hM hK hop
          (fun t h1 h2 => hc t (by omega) h2)
      refine ⟨M', A', K', op', jump', size', e, h1, h2, h3, h4, fun t h1' h2' => ?_⟩
      by_cases ht : t = i
      · subst ht; exact h4 _ hm
      · exact h5 t (by omega) h2'
    · rename_i hm
      have hm' : M[clit k0.klauses c i / 2]! = false := Bool.eq_false_iff.mpr hm
      have hac : ACond k0 p (clit k0.klauses c i) := by
        rcases hc i (Nat.le_refl _) hi' with e | e
        · rw [hm'] at e; exact absurd e (by decide)
        · exact e
      obtain ⟨hx, hv, hlev⟩ := hac
      have hxs : clit k0.klauses c i / 2 < k0.marks.size := by omega
      have hx32 : clit k0.klauses c i / 2 < 2 ^ 32 := by omega
      have hM' := hM.mark hxs hx32 hm' ⟨by omega, (h.vals.var (by rw [h.lits_eq]; omega)
        (by rw [hv]; decide)).2⟩
      have hMs : clit k0.klauses c i / 2 < M.size := by rw [hM.size]; exact hxs
      have hmono : ∀ v : Nat, M[v]! = true → (M.set! (clit k0.klauses c i / 2) true)[v]! = true :=
        fun v hv' => by rw [gs]; split
                        · rfl
                        · exact hv'
      have hMx : (M.set! (clit k0.klauses c i / 2) true)[clit k0.klauses c i / 2]! = true :=
        gs_self _ _ _ hMs
      have hcnt := cntL_set k0.trail k0.levels k0.level M hm' hMs p hnd
      have hc' : ∀ t, i + 1 ≤ t → t < n →
          (M.set! (clit k0.klauses c i / 2) true)[clit k0.klauses c t / 2]! = true ∨
            ACond k0 p (clit k0.klauses c t) := fun t h1 h2 => by
        rcases hc t (by omega) h2 with e | e
        · exact Or.inl (hmono _ e)
        · exact Or.inr e
      have fin : ∀ (M' : Array Bool), (∀ v : Nat, (M.set! (clit k0.klauses c i / 2) true)[v]! = true → M'[v]! = true) →
          (∀ t, i + 1 ≤ t → t < n → M'[clit k0.klauses c t / 2]! = true) →
          (∀ v : Nat, M[v]! = true → M'[v]! = true) ∧
          (∀ t, i ≤ t → t < n → M'[clit k0.klauses c t / 2]! = true) := fun M' a b =>
        ⟨fun v hv' => a v (hmono v hv'), fun t h1 h2 => by
          by_cases ht : t = i
          · subst ht; exact a _ hMx
          · exact b t (by omega) h2⟩
      split
      · -- below the conflict level: the literal goes to the learned clause
        rename_i hlt0
        have hlt : k0.levels[clit k0.klauses c i / 2]! < k0.level := hlt0
        have hsz : size.toNat + 1 < 2 ^ 32 := by have := hK.size_le hev; have := hK.size; omega
        have hop' : op.toNat = cntL k0.trail k0.levels k0.level (M.set! (clit k0.klauses c i / 2) true) p := by
          rw [hcnt, ite_eq_right (fun e => by rw [e.1] at hlt; exact absurd hlt (UInt32.lt_irrefl _))]
          omega
        have hx' : (k0.klit c i).toNat < k0.lits := hx
        have hv' : k0.values[(k0.klit c i).toNat]! = -1 := hv
        have hl' : k0.levels[(k0.klit c i).toNat / 2]! < k0.level := hlt
        have hM0 : M[(k0.klit c i).toNat / 2]! = false := hm'
        have hMs' : (k0.klit c i).toNat / 2 < M.size := hMs
        split
        · rename_i hgt
          split
          · rename_i h1s
            have hK' := hK.push hx' hv' hl' hM0 hMs' hsz _ _ (Or.inl ⟨hgt, h1s, rfl, rfl⟩)
            obtain ⟨M', A', K', op', jump', size', e, h1, h2, h3, h4, h5⟩ :=
              ih (i + 1) (by omega) _ _ _ op _ (size + 1) (by omega) hM' hK' hop' hc'
            exact ⟨M', A', K', op', jump', size', e, h1, h2, h3, fin M' h4 h5⟩
          · rename_i h1s
            have hK' := hK.push hx' hv' hl' hM0 hMs' hsz _ _ (Or.inr (Or.inl ⟨hgt, h1s, rfl, rfl⟩))
            obtain ⟨M', A', K', op', jump', size', e, h1, h2, h3, h4, h5⟩ :=
              ih (i + 1) (by omega) _ _ _ op _ (size + 1) (by omega) hM' hK' hop' hc'
            exact ⟨M', A', K', op', jump', size', e, h1, h2, h3, fin M' h4 h5⟩
        · rename_i hgt
          have hK' := hK.push hx' hv' hl' hM0 hMs' hsz _ _ (Or.inr (Or.inr ⟨hgt, rfl, rfl⟩))
          obtain ⟨M', A', K', op', jump', size', e, h1, h2, h3, h4, h5⟩ :=
            ih (i + 1) (by omega) _ _ _ op _ (size + 1) (by omega) hM' hK' hop' hc'
          exact ⟨M', A', K', op', jump', size', e, h1, h2, h3, fin M' h4 h5⟩
      · -- on the conflict level: one more open variable
        rename_i hlt0
        have hlt : ¬ k0.levels[clit k0.klauses c i / 2]! < k0.level := hlt0
        have heq : k0.levels[clit k0.klauses c i / 2]! = k0.level := by
          rcases hlev with e | e
          · exact absurd e hlt
          · exact e.1
        have hex : ∃ j, j < p ∧ k0.trail[j]!.toNat / 2 = clit k0.klauses c i / 2 := by
          rcases hlev with e | e
          · exact absurd e hlt
          · exact e.2
        have hop1 : (op + 1).toNat = op.toNat + 1 := by
          rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat]
          have := cntL_le k0.trail k0.levels k0.level M p; omega
        have hop' : (op + 1).toNat =
            cntL k0.trail k0.levels k0.level (M.set! (clit k0.klauses c i / 2) true) p := by
          rw [hcnt, ite_eq_left ⟨heq, hex⟩, hop1, hop]
        obtain ⟨M', A', K', op', jump', size', e, h1, h2, h3, h4, h5⟩ :=
          ih (i + 1) (by omega) _ _ K (op + 1) jump size (by omega) hM' (hK.mono hmono) hop' hc'
        exact ⟨M', A', K', op', jump', size', e, h1, h2, h3, fin M' h4 h5⟩

theorem cntL_mono (T lev : Array UInt32) (L : UInt32) (M M' : Array Bool)
    (hm : ∀ v : Nat, M[v]! = true → M'[v]! = true) :
    ∀ p, cntL T lev L M p ≤ cntL T lev L M' p := by
  intro p
  induction p with
  | zero => simp [cntL]
  | succ p ih =>
    simp only [cntL]
    by_cases e : M[T[p]!.toNat / 2]! = true ∧ lev[T[p]!.toNat / 2]! = L
    · rw [ite_eq_left e, ite_eq_left ⟨hm _ e.1, e.2⟩]; omega
    · rw [ite_eq_right e]; omega

theorem anaLoop_unfold (k0 : Kitten) (M : Array Bool) (A R K : Array UInt32) (reason op jump size : UInt32)
    (p : Nat) (M1 : Array Bool) (A1 K1 : Array UInt32) (op1 jump1 size1 : UInt32)
    (e : (anSt k0 M A (R.push reason) K).anaLits reason.toNat k0.level 0 (csize k0.klauses reason.toNat)
      op jump size = (anSt k0 M1 A1 (R.push reason) K1, op1, jump1, size1)) (hp : p ≠ 0) :
    (anSt k0 M A R K).anaLoop k0.level reason p op jump size =
      if op1 - 1 == 0 then (anSt k0 M1 A1 (R.push reason) K1,
        ((anSt k0 M1 A1 (R.push reason) K1).findMarked p).1, jump1)
      else (anSt k0 M1 A1 (R.push reason) K1).anaLoop k0.level
        k0.reasons[(((anSt k0 M1 A1 (R.push reason) K1).findMarked p).1 / 2).toNat]!
        ((anSt k0 M1 A1 (R.push reason) K1).findMarked p).2 (op1 - 1) jump1 size1 := by
  rw [anaLoop]
  have e' : ({ anSt k0 M A R K with resolved := (anSt k0 M A R K).resolved.push reason } : Kitten) =
      anSt k0 M A (R.push reason) K := rfl
  simp only [e']
  have e2 : ((anSt k0 M A (R.push reason) K).ksize reason.toNat).toNat = csize k0.klauses reason.toNat :=
    rfl
  simp only [e2, e]
  rw [dite_eq_right hp]
  rfl

/-- The result of the main loop of the analysis: the first UIP `T[q]` on the conflict level and
  the learned clause. -/
theorem anaLoop_spec (k0 : Kitten) (h : KS k0) (hkt : KT k0) (hL : k0.level ≠ 0) :
    ∀ p (M : Array Bool) (A R K : Array UInt32) (reason op jump size : UInt32),
      MarkP k0.marks.size (AVar k0) M A → KlP k0 M K jump size →
      op.toNat = cntL k0.trail k0.levels k0.level M p → p ≤ k0.trail.size →
      IsClK k0 reason.toNat →
      (∀ t, t < csize k0.klauses reason.toNat → M[clit k0.klauses reason.toNat t / 2]! = true ∨
        ACond k0 p (clit k0.klauses reason.toNat t)) →
      (1 ≤ op.toNat ∨ ∃ t, t < csize k0.klauses reason.toNat ∧ ∃ i, i < p ∧
        k0.trail[i]!.toNat / 2 = clit k0.klauses reason.toNat t / 2 ∧
        k0.levels[clit k0.klauses reason.toNat t / 2]! = k0.level) →
      (∀ y ∈ R, IsClK k0 y.toNat) → R.size + p ≤ k0.trail.size →
      ∃ (M' : Array Bool) (A' R' K' : Array UInt32) (jump' size' : UInt32) (q : Nat),
        (anSt k0 M A R K).anaLoop k0.level reason p op jump size =
          (anSt k0 M' A' R' K', k0.trail[q]!, jump') ∧
        MarkP k0.marks.size (AVar k0) M' A' ∧ KlP k0 M' K' jump' size' ∧
        (∀ y ∈ R', IsClK k0 y.toNat) ∧ R'.size ≤ k0.trail.size + 1 ∧
        q < k0.trail.size ∧ k0.levels[k0.trail[q]!.toNat / 2]! = k0.level ∧
        M'[k0.trail[q]!.toNat / 2]! = true := by
  intro p
  induction p using Nat.strongRecOn with
  | _ p ih =>
  intro M A R K reason op jump size hM hK hop hp hr hc h6 hR hRs
  obtain ⟨M1, A1, K1, op1, jump1, size1, e, hM1, hK1, hop1, hmono, hall⟩ :=
    anaLits_spec k0 h hkt (R.push reason) reason.toNat p (csize k0.klauses reason.toNat) hp 0 M A K
      op jump size (Nat.zero_le _) hM hK hop (fun t _ ht => hc t ht)
  -- some marked variable on the conflict level below `p`
  have hpos : 1 ≤ cntL k0.trail k0.levels k0.level M1 p := by
    rcases h6 with h6 | ⟨t, ht, i, hi, ei, el⟩
    · have := cntL_mono k0.trail k0.levels k0.level M M1 hmono p; omega
    · exact cntL_pos_of _ _ _ _ p ⟨i, hi, by rw [ei]; exact hall t (Nat.zero_le _) ht, by rw [ei]; exact el⟩
  obtain ⟨i0, hi0, hm0, hl0⟩ := cntL_pos _ _ _ _ p hpos
  have hp0 : p ≠ 0 := by omega
  rw [anaLoop_unfold k0 M A R K reason op jump size p M1 A1 K1 op1 jump1 size1 e hp0]
  obtain ⟨q, hq, eq, hmq, hgap⟩ := findMarked_spec (anSt k0 M1 A1 (R.push reason) K1) p ⟨i0, hi0, hm0⟩
  have hmq' : M1[k0.trail[q]!.toNat / 2]! = true := hmq
  have hgap' : ∀ i, q < i → i < p → M1[k0.trail[i]!.toNat / 2]! = false := hgap
  have eq' : (anSt k0 M1 A1 (R.push reason) K1).findMarked p = (k0.trail[q]!, q) := eq
  rw [eq']
  dsimp only
  have hiq : i0 ≤ q := Classical.byContradiction fun hn => by
    have := hgap' i0 (by omega) hi0; rw [hm0] at this; exact absurd this (by decide)
  have hqT : q < k0.trail.size := by omega
  have hlq : k0.levels[k0.trail[q]!.toNat / 2]! = k0.level :=
    UInt32.le_antisymm (hkt.level_le q hqT) (by rw [← hl0]; exact hkt.sorted i0 q hiq hqT)
  have hcq : cntL k0.trail k0.levels k0.level M1 p = cntL k0.trail k0.levels k0.level M1 q + 1 := by
    rw [cntL_gap _ _ _ _ q p hq hgap']
    simp only [cntL]
    rw [ite_eq_left ⟨hmq', hlq⟩]
  have hop1' : (op1 - 1).toNat = cntL k0.trail k0.levels k0.level M1 q := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp only [UInt32.reduceToNat]; omega)]
    simp only [UInt32.reduceToNat]; omega
  have hR1 : ∀ y ∈ R.push reason, IsClK k0 y.toNat := fun y hy => by
    rcases Array.mem_push.mp hy with hy | hy
    · exact hR y hy
    · subst hy; exact hr
  split
  · -- the first UIP
    refine ⟨M1, A1, R.push reason, K1, jump1, size1, q, rfl, hM1, hK1, hR1,
      by simp; omega, hqT, hlq, hmq'⟩
  · rename_i hne
    have hne' : 1 ≤ (op1 - 1).toNat := by
      have h1 : op1 - 1 ≠ 0 := by simpa using hne
      have h2 : (op1 - 1).toNat ≠ 0 := fun e' => h1 (UInt32.toNat_inj.mp (by rw [e']; rfl))
      omega
    -- the reason of the UIP
    have hlq0 : k0.levels[k0.trail[q]!.toNat / 2]! ≠ 0 := by rw [hlq]; exact hL
    have hro : ReasonOK k0 q := by
      rcases hkt.reason q hqT hlq0 with hinv | hro
      · exfalso
        obtain ⟨j, hj, hmj, hlj⟩ := cntL_pos _ _ _ _ q (by rw [← hop1']; exact hne')
        have := hkt.decision q hqT hlq0 hinv j hj
        rw [hlj, hlq] at this
        exact UInt32.lt_irrefl _ this
      · exact hro
    obtain ⟨r1, _, r3⟩ := hro
    obtain ⟨M', A', R', K', jump', size', q', e', h1, h2, h3, h4, h5, h6', h7⟩ :=
      ih q hq M1 A1 (R.push reason) K1 k0.reasons[(k0.trail[q]! / 2).toNat]! (op1 - 1) jump1 size1
        hM1 hK1 hop1' (by omega) (by rw [toNat_div_two]; exact r1)
        (fun t ht => by
          rw [toNat_div_two] at ht ⊢
          by_cases et : clit k0.klauses k0.reasons[k0.trail[q]!.toNat / 2]!.toNat t = k0.trail[q]!.toNat
          · left; rw [et]; exact hmq'
          · right
            obtain ⟨d1, d2⟩ := r3 t ht et
            refine ⟨h.arena.lit_lt _ r1 t ht, d1, ?_⟩
            rcases d2 with d2 | ⟨i', hi', hi'1, hi'2⟩
            · left; rw [← hlq]; exact d2
            · have hle := hkt.level_le i' hi'1
              rw [hi'2] at hle
              rcases UInt32.lt_or_eq_of_le hle with hlt | heq
              · exact Or.inl hlt
              · exact Or.inr ⟨heq, i', hi', hi'2⟩)
        (Or.inl hne') hR1 (by simp; omega)
    exact ⟨M', A', R', K', jump', size', q', e', h1, h2, h3, h4, h5, h6', h7⟩

end Kitten
end LeanKissat
