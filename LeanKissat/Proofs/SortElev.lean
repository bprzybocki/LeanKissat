import LeanKissat.Proofs.SortAllFalse

/-!
# `kissat_sort_literals`: the extended elevation step

The port `sortLiterals` of `kissat_sort_literals` (sort.c) is the extended elevation step `elevate`
after the two `move_smallest_literal_to_front` calls `sortTwo` (`sortLiterals_eq`). The step reads the
values `u` and `v` returned by the two calls from the first two literals, which is the same.

The lemmas on `sortTwo` (`RedSort.lean`, `SortAllFalse.lean`) carry over to `sortLiterals`.
`sortLiterals_elev` states what the step adds: when the first literal is true and the second one is
false, every literal from position 1 on is false (the assertion in the loop of C), and the first
literal has a level at most the level of the second one, or the second one has the largest
`assigned[].trail` among the literals from position 1 on.
-/

namespace LeanKissat
open Solver

theorem vNeg_vPos_false : ∀ (v : UInt8), vNeg v = true → vPos v = false := by decide

/-- The extended elevation step of `kissat_sort_literals` (sort.c), with `u` and `v` read from the
  first two literals. -/
def elevate (values : ByteArray) (level trail : UInt32 → UInt32) (lits : U32Vec) (off size : Nat) :
    U32Vec :=
  if size > 2 then
    if vPos (values.get! (lits.get! off).toNat) && vNeg (values.get! (lits.get! (off + 1)).toNat) then
      let lit1 := lits.get! (off + 1)
      let level0 := level (IDX (lits.get! off))
      let level1 := level (IDX lit1)
      if level0 > level1 then
        let pos := maxTrailLoop trail lits off size (trail (IDX lit1)) 1 2
        if pos > 1 then
          let lit := lits.get! (off + pos)
          (lits.set! (off + pos) lit1).set! (off + 1) lit
        else lits
      else lits
    else lits
  else lits

theorem sortLiterals_eq (values : ByteArray) (level trail : UInt32 → UInt32) (lits : U32Vec)
    (off size : Nat) (h2 : 2 ≤ size) (hsz : off + size ≤ lits.size) :
    sortLiterals values level trail lits off size =
      elevate values level trail (sortTwo values level lits off size) off size := by
  unfold sortLiterals sortTwo
  obtain ⟨e1, _⟩ := moveSmallest_extra values level false lits off 0 size (by omega) hsz
  have a1 := (moveSmallest_spec values level false lits off 0 size (by omega) hsz).1
  generalize moveSmallestLiteralToFront values level false lits off 0 size = R at e1 a1 ⊢
  obtain ⟨u, l1⟩ := R
  dsimp only at e1 a1 ⊢
  by_cases h3 : size > 2
  · rw [ite_eq_left h3, ite_eq_left h3]
    obtain ⟨f1, _⟩ := moveSmallest_extra values level (!vNeg u) l1 off 1 size (by omega) (by omega)
    have b2 := (moveSmallest_spec values level (!vNeg u) l1 off 1 size (by omega) (by omega)).2.1 off
      (by omega)
    generalize moveSmallestLiteralToFront values level (!vNeg u) l1 off 1 size = R2 at f1 b2 ⊢
    obtain ⟨v, l2⟩ := R2
    dsimp only at f1 b2 ⊢
    rw [Nat.add_zero, ← b2] at e1
    subst e1
    subst f1
    unfold elevate
    rw [ite_eq_left h3]
  · rw [ite_eq_right h3, ite_eq_right h3]
    unfold elevate
    rw [ite_eq_right h3]

/-- The scan loop of the extended elevation step finds a position in `[1, size)` with the largest
  trail position of the literals in `[1, size)`. -/
theorem maxTrailLoop_spec (trail : UInt32 → UInt32) (lits : U32Vec) (off size : Nat) :
    ∀ (m : UInt32) (pos i : Nat), 1 ≤ pos → 1 ≤ i → pos < size → m = trail (IDX (lits.get! (off + pos))) →
    (∀ j, 1 ≤ j → j < i → j < size → trail (IDX (lits.get! (off + j))) ≤ m) →
    1 ≤ maxTrailLoop trail lits off size m pos i ∧ maxTrailLoop trail lits off size m pos i < size ∧
    ∀ j, 1 ≤ j → j < size → trail (IDX (lits.get! (off + j))) ≤
      trail (IDX (lits.get! (off + maxTrailLoop trail lits off size m pos i))) := by
  intro m pos i
  induction m, pos, i using maxTrailLoop.induct trail lits off size with
  | case1 m pos i hi t ht ih =>
    intro h1 hi1 h2 hm hle
    rw [maxTrailLoop, ite_eq_left hi]
    dsimp only
    rw [ite_eq_left ht]
    apply ih hi1 (by omega) hi rfl
    intro j hj1 hj2 hj3
    by_cases e : j = i
    · subst e; exact UInt32.le_refl _
    · exact UInt32.le_trans (hle j hj1 (by omega) hj3) (UInt32.le_of_lt ht)
  | case2 m pos i hi t ht ih =>
    intro h1 hi1 h2 hm hle
    rw [maxTrailLoop, ite_eq_left hi]
    dsimp only
    rw [ite_eq_right ht]
    apply ih h1 (by omega) h2 hm
    intro j hj1 hj2 hj3
    by_cases e : j = i
    · subst e; exact UInt32.not_lt.mp ht
    · exact hle j hj1 (by omega) hj3
  | case3 m pos i hi =>
    intro h1 _ h2 hm hle
    rw [maxTrailLoop, ite_eq_right hi]
    exact ⟨h1, h2, fun j hj1 hj2 => hm ▸ hle j hj1 (by omega) hj2⟩

theorem elevate_id (values : ByteArray) (level trail : UInt32 → UInt32) (lits : U32Vec) (off size : Nat)
    (h : ¬ (size > 2 ∧ vPos (values.get! (lits.get! off).toNat) = true ∧
      vNeg (values.get! (lits.get! (off + 1)).toNat) = true ∧
      level (IDX (lits.get! (off + 1))) < level (IDX (lits.get! off)))) :
    elevate values level trail lits off size = lits := by
  unfold elevate
  by_cases h3 : size > 2
  · rw [ite_eq_left h3]
    by_cases hv : (vPos (values.get! (lits.get! off).toNat) && vNeg (values.get! (lits.get! (off + 1)).toNat))
        = true
    · rw [ite_eq_left hv]
      dsimp only
      simp only [Bool.and_eq_true] at hv
      rw [ite_eq_right (fun hl => h ⟨h3, hv.1, hv.2, hl⟩)]
    · rw [ite_eq_right hv]
  · rw [ite_eq_right h3]

/-- The positions of the extended elevation step: the scanned position and the swap. -/
theorem elevate_fire (values : ByteArray) (level trail : UInt32 → UInt32) (lits : U32Vec) (off size : Nat)
    (h : size > 2 ∧ vPos (values.get! (lits.get! off).toNat) = true ∧
      vNeg (values.get! (lits.get! (off + 1)).toNat) = true ∧
      level (IDX (lits.get! (off + 1))) < level (IDX (lits.get! off))) :
    ∃ pos, 1 ≤ pos ∧ pos < size ∧
      (∀ j, 1 ≤ j → j < size → trail (IDX (lits.get! (off + j))) ≤ trail (IDX (lits.get! (off + pos)))) ∧
      (elevate values level trail lits off size =
        (lits.set! (off + pos) (lits.get! (off + 1))).set! (off + 1) (lits.get! (off + pos)) ∨
       pos = 1 ∧ elevate values level trail lits off size = lits) := by
  obtain ⟨h3, hv0, hv1, hl⟩ := h
  obtain ⟨p1, p2, p3⟩ := maxTrailLoop_spec trail lits off size (trail (IDX (lits.get! (off + 1)))) 1 2
    (Nat.le_refl _) (by omega) (by omega) rfl (fun j hj1 hj2 _ => by rw [show j = 1 by omega]; exact UInt32.le_refl _)
  refine ⟨_, p1, p2, p3, ?_⟩
  unfold elevate
  rw [ite_eq_left h3, ite_eq_left (by simp [hv0, hv1])]
  dsimp only
  rw [ite_eq_left hl]
  by_cases hp : maxTrailLoop trail lits off size (trail (IDX (lits.get! (off + 1)))) 1 2 > 1
  · rw [ite_eq_left hp]; exact Or.inl rfl
  · rw [ite_eq_right hp]; exact Or.inr ⟨by omega, rfl⟩

theorem elevate_spec (values : ByteArray) (level trail : UInt32 → UInt32) (lits : U32Vec) (off size : Nat)
    (hsz : off + size ≤ lits.size) :
    (elevate values level trail lits off size).size = lits.size ∧
    (∀ j, (j < off + 1 ∨ off + size ≤ j) → (elevate values level trail lits off size).get! j = lits.get! j) ∧
    (seg (elevate values level trail lits off size) off size).Perm (seg lits off size) := by
  by_cases h : size > 2 ∧ vPos (values.get! (lits.get! off).toNat) = true ∧
      vNeg (values.get! (lits.get! (off + 1)).toNat) = true ∧
      level (IDX (lits.get! (off + 1))) < level (IDX (lits.get! off))
  · obtain ⟨pos, p1, p2, _, e | ⟨_, e⟩⟩ := elevate_fire values level trail lits off size h
    · rw [e]
      refine ⟨by simp, fun j hj => ?_, seg_swap lits off size pos 1 p2 (by omega) hsz⟩
      rw [U32Vec.get!_set!_ne _ _ _ _ (by omega), U32Vec.get!_set!_ne _ _ _ _ (by omega)]
    · rw [e]; exact ⟨rfl, fun _ _ => rfl, List.Perm.refl _⟩
  · rw [elevate_id values level trail lits off size h]
    exact ⟨rfl, fun _ _ => rfl, List.Perm.refl _⟩

/-- Two segments that are permutations of each other and agree on their first position agree, as
  multisets, on the other positions. -/
theorem seg_tail_mem {a b : U32Vec} {off n : Nat} (hp : (seg a off n).Perm (seg b off n))
    (h0 : a.get! off = b.get! off) {k : Nat} (hk1 : 1 ≤ k) (hk2 : k < n) :
    ∃ k', 1 ≤ k' ∧ k' < n ∧ a.get! (off + k) = b.get! (off + k') := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hs : ∀ v : U32Vec, seg v off (m + 1) = v.get! off :: (List.range m).map (fun k => v.get! (off + (k + 1))) := by
    intro v; unfold seg; rw [List.range_succ_eq_map]; simp
  rw [hs a, hs b, h0, List.perm_cons] at hp
  have hm : a.get! (off + k) ∈ (List.range m).map (fun k => a.get! (off + (k + 1))) :=
    List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩
  obtain ⟨k', hk', e⟩ := List.mem_map.mp (hp.subset hm)
  exact ⟨k' + 1, by omega, by simp at hk'; omega, e.symm⟩

/-- `sortTwo` with a first literal that is not false and a false second literal: every literal from
  position 1 on is false. -/
theorem sortTwo_assert (values : ByteArray) (level : UInt32 → UInt32) (lits : U32Vec) (off size : Nat)
    (h3 : 2 < size) (hsz : off + size ≤ lits.size)
    (h0 : vNeg (values.get! ((sortTwo values level lits off size).get! off).toNat) = false)
    (h1 : vNeg (values.get! ((sortTwo values level lits off size).get! (off + 1)).toNat) = true) :
    ∀ k, 1 ≤ k → k < size → vNeg (values.get! ((sortTwo values level lits off size).get! (off + k)).toNat) = true := by
  unfold sortTwo at h0 h1 ⊢
  obtain ⟨e1, _⟩ := moveSmallest_extra values level false lits off 0 size (by omega) hsz
  have a1 := (moveSmallest_spec values level false lits off 0 size (by omega) hsz).1
  generalize moveSmallestLiteralToFront values level false lits off 0 size = R at e1 a1 h0 h1 ⊢
  obtain ⟨u, l1⟩ := R
  dsimp only at e1 a1 h0 h1 ⊢
  rw [ite_eq_left h3] at h0 h1 ⊢
  obtain ⟨b1, b2, _, b4, _⟩ := moveSmallest_spec values level (!vNeg u) l1 off 1 size (by omega) (by omega)
  obtain ⟨_, f2⟩ := moveSmallest_extra values level (!vNeg u) l1 off 1 size (by omega) (by omega)
  have b0 := b2 off (by omega)
  generalize (moveSmallestLiteralToFront values level (!vNeg u) l1 off 1 size).2 = l2 at b1 b2 b4 f2 b0 h0 h1 ⊢
  rw [Nat.add_zero, ← b0] at e1
  have hu : vNeg u = false := by rw [e1]; exact h0
  rw [hu] at f2
  have hall : ∀ k, 1 ≤ k → k < size → vNeg (values.get! (l1.get! (off + k)).toNat) = true := by
    intro k hk1 hk2
    apply Classical.byContradiction
    intro hn
    have := f2 rfl ⟨k, hk1, hk2, by simpa using hn⟩
    rw [h1] at this; exact absurd this (by decide)
  intro k hk1 hk2
  obtain ⟨k', hk1', hk2', e⟩ := seg_tail_mem b4 b0 hk1 hk2
  rw [e]; exact hall k' hk1' hk2'

/-! ### The lemmas on `sortTwo` for `sortLiterals` -/

theorem sortLiterals_spec (values : ByteArray) (level trail : UInt32 → UInt32) (lits : U32Vec) (off size : Nat)
    (h2 : 2 ≤ size) (hsz : off + size ≤ lits.size) :
    (sortLiterals values level trail lits off size).size = lits.size ∧
    (∀ j, (j < off ∨ off + size ≤ j) → (sortLiterals values level trail lits off size).get! j = lits.get! j) ∧
    (seg (sortLiterals values level trail lits off size) off size).Perm (seg lits off size) ∧
    ((∃ k, k < size ∧ vNeg (values.get! (lits.get! (off + k)).toNat) = false) →
      vNeg (values.get! ((sortLiterals values level trail lits off size).get! off).toNat) = false) := by
  rw [sortLiterals_eq values level trail lits off size h2 hsz]
  obtain ⟨a1, a2, a3, a4⟩ := sortTwo_spec values level lits off size h2 hsz
  obtain ⟨b1, b2, b3⟩ := elevate_spec values level trail (sortTwo values level lits off size) off size
    (by rw [a1]; exact hsz)
  refine ⟨by rw [b1, a1], fun j hj => ?_, b3.trans a3, fun h => ?_⟩
  · rw [b2 j (by omega), a2 j hj]
  · rw [b2 off (by omega)]; exact a4 h

theorem sortLiterals_second (values : ByteArray) (level trail : UInt32 → UInt32) (lits : U32Vec) (off size : Nat)
    (h3 : 2 < size) (hsz : off + size ≤ lits.size)
    (h : ∃ k1 k2, k1 < size ∧ k2 < size ∧ k1 ≠ k2 ∧ vNeg (values.get! (lits.get! (off + k1)).toNat) = false ∧
      vNeg (values.get! (lits.get! (off + k2)).toNat) = false) :
    vNeg (values.get! ((sortLiterals values level trail lits off size).get! (off + 1)).toNat) = false := by
  have hs := sortTwo_second values level lits off size h3 hsz h
  rw [sortLiterals_eq values level trail lits off size (by omega) hsz,
    elevate_id _ _ _ _ _ _ (fun h' => by rw [hs] at h'; exact absurd h'.2.2.1 (by decide))]
  exact hs

/-- `kissat_sort_literals` when every assigned literal has level `0`: the second literal is not false
  or one of the first two literals before sorting. -/
theorem sortLiterals_root1 (values : ByteArray) (level trail : UInt32 → UInt32) (lits : U32Vec) (off size : Nat)
    (h3 : 2 < size) (hsz : off + size ≤ lits.size)
    (hlev : ∀ b ∈ seg lits off size, vNeg (values.get! b.toNat) = true → level (IDX b) = 0)
    (hlevT : ∀ b ∈ seg lits off size, vPos (values.get! b.toNat) = true → level (IDX b) = 0) :
    vNeg (values.get! ((sortLiterals values level trail lits off size).get! (off + 1)).toNat) = false ∨
    (sortLiterals values level trail lits off size).get! (off + 1) = lits.get! off ∨
    (sortLiterals values level trail lits off size).get! (off + 1) = lits.get! (off + 1) := by
  obtain ⟨_, _, a3, _⟩ := sortTwo_spec values level lits off size (by omega) hsz
  have hmem : (sortTwo values level lits off size).get! off ∈ seg lits off size := by
    apply a3.subset
    have : 0 < (seg (sortTwo values level lits off size) off size).length := by rw [seg_length]; omega
    have e := seg_getElem (sortTwo values level lits off size) off size 0 this
    rw [Nat.add_zero] at e; rw [← e]; exact List.getElem_mem this
  rw [sortLiterals_eq values level trail lits off size (by omega) hsz,
    elevate_id _ _ _ _ _ _ (fun h' => by
      rw [hlevT _ hmem h'.2.1] at h'; exact absurd h'.2.2.2 (by simp))]
  exact sortTwo_root1 values level lits off size h3 hsz hlev

theorem sortLiterals_allFalse (values : ByteArray) (level trail : UInt32 → UInt32) (lits : U32Vec)
    (off size : Nat) (k : UInt32) (h2 : 2 ≤ size)
    (hf : ∀ j, j < size → vNeg (values.get! (lits.get! (off + j)).toNat) = true)
    (hl : ∀ j, j < size → level (IDX (lits.get! (off + j))) = k) (hsz : off + size ≤ lits.size) :
    sortLiterals values level trail lits off size = lits := by
  rw [sortLiterals_eq values level trail lits off size h2 hsz, sortTwo_allFalse values level lits off size k h2 hf hl]
  apply elevate_id
  intro h'
  have := hf 0 (by omega)
  rw [Nat.add_zero] at this
  rw [vNeg_vPos_false _ this] at h'
  exact absurd h'.2.1 (by decide)

/-- `kissat_sort_literals` with a first literal that is not false and a false second literal: every
  literal from position 1 on is false. -/
theorem sortLiterals_assert (values : ByteArray) (level trail : UInt32 → UInt32) (lits : U32Vec)
    (off size : Nat) (h3 : 2 < size) (hsz : off + size ≤ lits.size)
    (h0 : vNeg (values.get! ((sortLiterals values level trail lits off size).get! off).toNat) = false)
    (h1 : vNeg (values.get! ((sortLiterals values level trail lits off size).get! (off + 1)).toNat) = true) :
    ∀ k, 1 ≤ k → k < size →
      vNeg (values.get! ((sortLiterals values level trail lits off size).get! (off + k)).toNat) = true := by
  have a1 := (sortTwo_spec values level lits off size (by omega) hsz).1
  rw [sortLiterals_eq values level trail lits off size (by omega) hsz] at h0 h1 ⊢
  generalize ht : sortTwo values level lits off size = t at a1 h0 h1 ⊢
  have hsz' : off + size ≤ t.size := by rw [a1]; exact hsz
  obtain ⟨_, b2, b3⟩ := elevate_spec values level trail t off size hsz'
  have b0 := b2 off (by omega)
  rw [b0] at h0
  by_cases h : size > 2 ∧ vPos (values.get! (t.get! off).toNat) = true ∧
      vNeg (values.get! (t.get! (off + 1)).toNat) = true ∧
      level (IDX (t.get! (off + 1))) < level (IDX (t.get! off))
  · have hall := sortTwo_assert values level lits off size h3 hsz (by rw [ht]; exact h0)
      (by rw [ht]; exact h.2.2.1)
    rw [ht] at hall
    intro k hk1 hk2
    obtain ⟨k', hk1', hk2', e'⟩ := seg_tail_mem b3 b0 hk1 hk2
    rw [e']; exact hall k' hk1' hk2'
  · rw [elevate_id values level trail t off size h] at h1 ⊢
    have hall := sortTwo_assert values level lits off size h3 hsz (by rw [ht]; exact h0) (by rw [ht]; exact h1)
    rw [ht] at hall
    exact hall

/-- What the extended elevation step adds: with a true first literal and a false second literal,
  every literal from position 1 on is false (C asserts it in the loop), and the first literal has a
  level at most the level of the second one, or the second one has the largest trail position of
  the literals from position 1 on. -/
theorem sortLiterals_elev (values : ByteArray) (level trail : UInt32 → UInt32) (lits : U32Vec) (off size : Nat)
    (h3 : 2 < size) (hsz : off + size ≤ lits.size)
    (h0 : vPos (values.get! ((sortLiterals values level trail lits off size).get! off).toNat) = true)
    (h1 : vNeg (values.get! ((sortLiterals values level trail lits off size).get! (off + 1)).toNat) = true) :
    (∀ k, 1 ≤ k → k < size →
      vNeg (values.get! ((sortLiterals values level trail lits off size).get! (off + k)).toNat) = true) ∧
    (level (IDX ((sortLiterals values level trail lits off size).get! off)) ≤
        level (IDX ((sortLiterals values level trail lits off size).get! (off + 1))) ∨
      ∀ k, 1 ≤ k → k < size → trail (IDX ((sortLiterals values level trail lits off size).get! (off + k))) ≤
        trail (IDX ((sortLiterals values level trail lits off size).get! (off + 1)))) := by
  have a1 := (sortTwo_spec values level lits off size (by omega) hsz).1
  rw [sortLiterals_eq values level trail lits off size (by omega) hsz] at h0 h1 ⊢
  generalize ht : sortTwo values level lits off size = t at a1 h0 h1 ⊢
  have hsz' : off + size ≤ t.size := by rw [a1]; exact hsz
  obtain ⟨_, b2, b3⟩ := elevate_spec values level trail t off size hsz'
  have b0 := b2 off (by omega)
  rw [b0] at h0
  by_cases h : size > 2 ∧ vPos (values.get! (t.get! off).toNat) = true ∧
      vNeg (values.get! (t.get! (off + 1)).toNat) = true ∧
      level (IDX (t.get! (off + 1))) < level (IDX (t.get! off))
  · have hall := sortTwo_assert values level lits off size h3 hsz (by rw [ht]; exact vPos_vNeg _ h.2.1)
      (by rw [ht]; exact h.2.2.1)
    rw [ht] at hall
    obtain ⟨pos, p1, p2, p3, e⟩ := elevate_fire values level trail t off size h
    have h1' : (elevate values level trail t off size).get! (off + 1) = t.get! (off + pos) := by
      rcases e with e | ⟨ep, e⟩
      · rw [e, U32Vec.get!_set!_self _ _ _ (by simp; omega)]
      · rw [e, ep]
    refine ⟨fun k hk1 hk2 => ?_, Or.inr fun k hk1 hk2 => ?_⟩
    · obtain ⟨k', hk1', hk2', e'⟩ := seg_tail_mem b3 b0 hk1 hk2
      rw [e']; exact hall k' hk1' hk2'
    · obtain ⟨k', hk1', hk2', e'⟩ := seg_tail_mem b3 b0 hk1 hk2
      rw [e', h1']
      exact p3 k' hk1' hk2'
  · rw [elevate_id values level trail t off size h] at h1 ⊢
    have hall := sortTwo_assert values level lits off size h3 hsz (by rw [ht]; exact vPos_vNeg _ h0)
      (by rw [ht]; exact h1)
    rw [ht] at hall
    refine ⟨hall, Or.inl ?_⟩
    exact UInt32.not_lt.mp (fun hl => h ⟨h3, h0, h1, hl⟩)

end LeanKissat
