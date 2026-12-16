import LeanKissat.Proofs.RedArena

/-!
# `kissat_sort_literals`: a permutation that moves a non-false literal to the front
-/

namespace LeanKissat
open Solver

/-- The segment `[off, off + n)` of a vector. -/
def seg (v : U32Vec) (off n : Nat) : List UInt32 := (List.range n).map (fun k => v.get! (off + k))

theorem seg_length (v : U32Vec) (off n : Nat) : (seg v off n).length = n := by simp [seg]

theorem seg_getElem (v : U32Vec) (off n k : Nat) (h : k < (seg v off n).length) :
    (seg v off n)[k] = v.get! (off + k) := by simp [seg]

theorem seg_swap (v : U32Vec) (off n i j : Nat) (hi : i < n) (hj : j < n) (hs : off + n ≤ v.size) :
    (seg ((v.set! (off + i) (v.get! (off + j))).set! (off + j) (v.get! (off + i))) off n).Perm (seg v off n) := by
  have hi' : i < (seg v off n).length := by rw [seg_length]; exact hi
  have hj' : j < (seg v off n).length := by rw [seg_length]; exact hj
  have e : seg ((v.set! (off + i) (v.get! (off + j))).set! (off + j) (v.get! (off + i))) off n =
      ((seg v off n).set i (seg v off n)[j]).set j (seg v off n)[i] := by
    apply List.ext_getElem
    · simp [seg_length]
    · intro k h1 h2
      have hk : k < n := by simpa [seg_length] using h1
      simp only [List.getElem_set, seg, List.getElem_map, List.getElem_range]
      rw [U32Vec.get!_set!, U32Vec.get!_set!]
      simp only [U32Vec.size_set!]
      by_cases ekj : j = k
      · subst ekj; simp [show off + j < v.size by omega]
      · by_cases eki : i = k
        · subst eki
          have : off + j ≠ off + i := by omega
          simp [ekj, show off + i < v.size by omega]
        · have h1 : off + j ≠ off + k := by omega
          have h2 : off + i ≠ off + k := by omega
          simp [ekj, eki]
  rw [e]; exact List.set_set_perm hi' hj'

theorem vNeg_vPos : ∀ (v : UInt8), v ≠ 0 → vNeg v = false → vPos v = true := by decide

theorem vPos_vNeg : ∀ (v : UInt8), vPos v = true → vNeg v = false := by decide

/-- The scan loop of `move_smallest_literal_to_front`. -/
theorem moveSmallestLoop_spec (values : ByteArray) (level : UInt32 → UInt32) (sat : Bool) (lits : U32Vec)
    (off size start : Nat) :
    ∀ (pos : Nat) (best : Lit) (u : Value) (k : UInt32) (i : Nat),
    start + 1 ≤ i → (pos = 0 → best = lits.get! (off + start)) →
    (pos ≠ 0 → start < pos ∧ pos < size ∧ best = lits.get! (off + pos)) →
    u = values.get! best.toNat → u ≠ 0 →
    (sat = false → vNeg u = true → ∀ k, start ≤ k → k < i → vNeg (values.get! (lits.get! (off + k)).toNat) = true) →
    let r := moveSmallestLoop values level sat lits off size pos best u k i
    (r.1 = 0 → r.2.1 = lits.get! (off + start)) ∧
    (r.1 ≠ 0 → start < r.1 ∧ r.1 < size ∧ r.2.1 = lits.get! (off + r.1)) ∧
    r.2.2 = values.get! r.2.1.toNat ∧
    (sat = false → vNeg r.2.2 = true →
      ∀ k, start ≤ k → k < size → vNeg (values.get! (lits.get! (off + k)).toNat) = true) := by
  intro pos best u k i
  induction pos, best, u, k, i using moveSmallestLoop.induct values level sat lits off size with
  | case1 pos best u k i hi b v hv =>
    intro h1 h2 h3 h4 h5 h6
    rw [moveSmallestLoop, ite_eq_left hi]; dsimp only; rw [ite_eq_left hv]
    refine ⟨fun e => by omega, fun _ => ⟨by omega, hi, by rfl⟩, by rfl,
      fun hs hn => ?_⟩
    exfalso
    simp only [hs, Bool.and_false, Bool.or_false, beq_iff_eq] at hv
    simp only [v] at hv; rw [hv] at hn; simp [vNeg] at hn
  | case2 pos best u k i hi b v hv l better hb ih =>
    intro h1 h2 h3 h4 h5 h6
    rw [moveSmallestLoop, ite_eq_left hi]; dsimp only; rw [ite_eq_right hv]
    simp only [l, better, b, v, dite_eq_ite] at hb ih ⊢
    rw [ite_eq_left hb]
    have hv0 : values.get! (lits.get! (off + i)).toNat ≠ 0 := by
      intro e; apply hv; simp [v, b, e]
    apply ih (by omega) (fun e => by omega) (fun _ => ⟨by omega, hi, by first | rfl | trivial⟩)
      (by first | rfl | trivial) hv0
    intro hs hn k' hk1 hk2
    by_cases e : k' = i
    · subst e; exact hn
    · apply h6 hs _ k' hk1 (by omega)
      -- the previous best was false as well
      by_cases hu : vNeg u = true
      · exact hu
      · exfalso
        have hpu : vPos u = true := vNeg_vPos u h5 (by simpa using hu)
        have hnv : vNeg (values.get! (lits.get! (off + i)).toNat) = true := hn
        have : (vPos u && vNeg (values.get! (lits.get! (off + i)).toNat)) = true := by simp [hpu, hnv]
        rw [ite_eq_right (by simp [hu]), ite_eq_left this] at hb
        exact absurd hb (by simp)
  | case3 pos best u k i hi b v hv l better hb ih =>
    intro h1 h2 h3 h4 h5 h6
    rw [moveSmallestLoop, ite_eq_left hi]; dsimp only; rw [ite_eq_right hv]
    simp only [l, better, b, v, dite_eq_ite] at hb ih ⊢
    rw [ite_eq_right hb]
    apply ih (by omega) h2 h3 h4 h5
    intro hs hn k' hk1 hk2
    by_cases e : k' = i
    · subst e
      have hv0 : values.get! (lits.get! (off + k')).toNat ≠ 0 := by
        intro e; apply hv; simp [v, b, e]
      by_cases hneg : vNeg (values.get! (lits.get! (off + k')).toNat) = true
      · exact hneg
      · exfalso
        have hpv : vPos (values.get! (lits.get! (off + k')).toNat) = true := vNeg_vPos _ hv0 (by simpa using hneg)
        rw [ite_eq_left (by simp [hn, hpv])] at hb
        exact hb rfl
    · exact h6 hs hn k' hk1 (by omega)
  | case4 pos best u k i hi =>
    intro h1 h2 h3 h4 h5 h6
    rw [moveSmallestLoop, ite_eq_right hi]
    exact ⟨h2, h3, h4, fun hs hn k' hk1 hk2 => h6 hs hn k' hk1 (by omega)⟩

theorem moveSmallest_spec (values : ByteArray) (level : UInt32 → UInt32) (sat : Bool) (lits : U32Vec)
    (off start size : Nat) (hst : start < size) (hsz : off + size ≤ lits.size) :
    (moveSmallestLiteralToFront values level sat lits off start size).2.size = lits.size ∧
    (∀ j, j < off + start → (moveSmallestLiteralToFront values level sat lits off start size).2.get! j = lits.get! j) ∧
    (∀ j, off + size ≤ j → (moveSmallestLiteralToFront values level sat lits off start size).2.get! j = lits.get! j) ∧
    (seg (moveSmallestLiteralToFront values level sat lits off start size).2 off size).Perm (seg lits off size) ∧
    (sat = false → (∃ k, start ≤ k ∧ k < size ∧ vNeg (values.get! (lits.get! (off + k)).toNat) = false) →
      vNeg (values.get! ((moveSmallestLiteralToFront values level sat lits off start size).2.get! (off + start)).toNat)
        = false) := by
  unfold moveSmallestLiteralToFront
  dsimp only
  by_cases h0 : ((values.get! (lits.get! (off + start)).toNat == 0) ||
      (vPos (values.get! (lits.get! (off + start)).toNat) && sat)) = true
  · rw [ite_eq_left h0]
    refine ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, List.Perm.refl _, fun hs _ => ?_⟩
    simp only [hs, Bool.and_false, Bool.or_false, beq_iff_eq] at h0
    rw [h0]; rfl
  · rw [ite_eq_right h0]
    have hu0 : values.get! (lits.get! (off + start)).toNat ≠ 0 := by
      intro e; apply h0; simp [e]
    have L := moveSmallestLoop_spec values level sat lits off size start 0 (lits.get! (off + start))
      (values.get! (lits.get! (off + start)).toNat)
      (if values.get! (lits.get! (off + start)).toNat != 0 then level (IDX (lits.get! (off + start)))
        else UInt32.ofNat 4294967295) (start + 1) (Nat.le_refl _) (fun _ => rfl) (fun h => absurd rfl h) rfl hu0
      (fun _ hn k h1 h2 => by rw [show k = start by omega]; exact hn)
    generalize moveSmallestLoop values level sat lits off size 0 (lits.get! (off + start))
      (values.get! (lits.get! (off + start)).toNat)
      (if values.get! (lits.get! (off + start)).toNat != 0 then level (IDX (lits.get! (off + start)))
        else UInt32.ofNat 4294967295) (start + 1) = r at L ⊢
    obtain ⟨pos, best, u⟩ := r
    obtain ⟨l1, l2, l3, l4⟩ := L
    dsimp only at l1 l2 l3 l4 ⊢
    by_cases hp : pos = 0
    · rw [ite_eq_left (by simp [hp])]
      refine ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, List.Perm.refl _, fun hs ⟨k, hk1, hk2, hk3⟩ => ?_⟩
      apply Classical.byContradiction; intro hn
      have hneg : vNeg u = true := by rw [l3, l1 hp]; simpa using hn
      rw [l4 hs hneg k hk1 hk2] at hk3; exact absurd hk3 (by simp)
    · rw [ite_eq_right (by simp [hp])]
      obtain ⟨p1, p2, p3⟩ := l2 hp
      rw [p3]
      have hne : off + start ≠ off + pos := by omega
      refine ⟨by simp, fun j hj => ?_, fun j hj => ?_, seg_swap lits off size start pos hst p2 hsz,
        fun hs ⟨k, hk1, hk2, hk3⟩ => ?_⟩
      · rw [U32Vec.get!_set!_ne _ _ _ _ (by omega), U32Vec.get!_set!_ne _ _ _ _ (by omega)]
      · rw [U32Vec.get!_set!_ne _ _ _ _ (by omega), U32Vec.get!_set!_ne _ _ _ _ (by omega)]
      · rw [U32Vec.get!_set!_ne _ _ _ _ (Ne.symm hne), U32Vec.get!_set!_self _ _ _ (by omega)]
        apply Classical.byContradiction; intro hn
        have hneg : vNeg u = true := by rw [l3, p3]; simpa using hn
        rw [l4 hs hneg k hk1 hk2] at hk3; exact absurd hk3 (by simp)

/-- The two `move_smallest_literal_to_front` calls of `kissat_sort_literals` (sort.c), before its
  extended elevation step (`Proofs/SortElev.lean`). -/
def sortTwo (values : ByteArray) (level : UInt32 → UInt32) (lits : U32Vec) (off size : Nat) : U32Vec :=
  let (u, lits) := moveSmallestLiteralToFront values level false lits off 0 size
  if size > 2 then (moveSmallestLiteralToFront values level (!vNeg u) lits off 1 size).2 else lits

theorem sortTwo_spec (values : ByteArray) (level : UInt32 → UInt32) (lits : U32Vec) (off size : Nat)
    (h2 : 2 ≤ size) (hsz : off + size ≤ lits.size) :
    (sortTwo values level lits off size).size = lits.size ∧
    (∀ j, (j < off ∨ off + size ≤ j) → (sortTwo values level lits off size).get! j = lits.get! j) ∧
    (seg (sortTwo values level lits off size) off size).Perm (seg lits off size) ∧
    ((∃ k, k < size ∧ vNeg (values.get! (lits.get! (off + k)).toNat) = false) →
      vNeg (values.get! ((sortTwo values level lits off size).get! off).toNat) = false) := by
  unfold sortTwo
  obtain ⟨a1, a2, a3, a4, a5⟩ := moveSmallest_spec values level false lits off 0 size (by omega) hsz
  generalize moveSmallestLiteralToFront values level false lits off 0 size = R at a1 a2 a3 a4 a5 ⊢
  obtain ⟨u, l1⟩ := R
  dsimp only at a1 a2 a3 a4 a5 ⊢
  have a5' : (∃ k, k < size ∧ vNeg (values.get! (lits.get! (off + k)).toNat) = false) →
      vNeg (values.get! (l1.get! off).toNat) = false := by
    intro ⟨k, hk1, hk2⟩; have := a5 rfl ⟨k, Nat.zero_le _, hk1, hk2⟩; simpa using this
  split
  · obtain ⟨b1, b2, b3, b4, _⟩ := moveSmallest_spec values level (!vNeg u) l1 off 1 size (by omega) (by omega)
    refine ⟨by rw [b1, a1], fun j hj => ?_, b4.trans a4, fun h => ?_⟩
    · rcases hj with hj | hj
      · rw [b2 j (by omega), a2 j (by omega)]
      · rw [b3 j hj, a3 j hj]
    · rw [b2 off (by omega)]; exact a5' h
  · refine ⟨a1, fun j hj => ?_, a4, a5'⟩
    rcases hj with hj | hj
    · exact a2 j (by omega)
    · exact a3 j hj


/-- With `satisfiedIsEnough`, the scan loop stops at a non-false literal when there is one. -/
theorem moveSmallestLoop_sat (values : ByteArray) (level : UInt32 → UInt32) (lits : U32Vec)
    (off size start : Nat) :
    ∀ (pos : Nat) (best : Lit) (u : Value) (k : UInt32) (i : Nat), start + 1 ≤ i →
    (∃ k', i ≤ k' ∧ k' < size ∧ vNeg (values.get! (lits.get! (off + k')).toNat) = false) →
    (moveSmallestLoop values level true lits off size pos best u k i).1 ≠ 0 ∧
    vNeg (moveSmallestLoop values level true lits off size pos best u k i).2.2 = false := by
  intro pos best u k i
  induction pos, best, u, k, i using moveSmallestLoop.induct values level true lits off size with
  | case1 pos best u k i hi b v hv =>
    intro h1 _
    rw [moveSmallestLoop, ite_eq_left hi]; dsimp only; rw [ite_eq_left hv]
    refine ⟨by omega, ?_⟩
    simp only [Bool.and_true, Bool.or_eq_true, beq_iff_eq] at hv
    rcases hv with hv | hv
    · show vNeg v = false; rw [hv]; rfl
    · exact vPos_vNeg _ hv
  | case2 pos best u k i hi b v hv l better hb ih =>
    intro h1 ⟨k', hk1, hk2, hk3⟩
    rw [moveSmallestLoop, ite_eq_left hi]; dsimp only; rw [ite_eq_right hv]
    simp only [l, better, b, v, dite_eq_ite] at hb ih ⊢
    rw [ite_eq_left hb]
    apply ih (by omega)
    refine ⟨k', ?_, hk2, hk3⟩
    by_cases e : k' = i
    · exfalso; subst e
      have hv0 : values.get! (lits.get! (off + k')).toNat ≠ 0 := by intro e; apply hv; simp [v, b, e]
      have := vNeg_vPos _ hv0 hk3
      apply hv; simp [v, b, this]
    · omega
  | case3 pos best u k i hi b v hv l better hb ih =>
    intro h1 ⟨k', hk1, hk2, hk3⟩
    rw [moveSmallestLoop, ite_eq_left hi]; dsimp only; rw [ite_eq_right hv]
    simp only [l, better, b, v, dite_eq_ite] at hb ih ⊢
    rw [ite_eq_right hb]
    apply ih (by omega)
    refine ⟨k', ?_, hk2, hk3⟩
    by_cases e : k' = i
    · exfalso; subst e
      have hv0 : values.get! (lits.get! (off + k')).toNat ≠ 0 := by intro e; apply hv; simp [v, b, e]
      have := vNeg_vPos _ hv0 hk3
      apply hv; simp [v, b, this]
    · omega
  | case4 pos best u k i hi =>
    intro _ ⟨k', hk1, hk2, _⟩
    omega

/-- More on `move_smallest_literal_to_front`: the returned value is the one of the new literal at
  `start`, and with `satisfiedIsEnough` that literal is not false when some literal is not. -/
theorem moveSmallest_extra (values : ByteArray) (level : UInt32 → UInt32) (sat : Bool) (lits : U32Vec)
    (off start size : Nat) (hst : start < size) (hsz : off + size ≤ lits.size) :
    (moveSmallestLiteralToFront values level sat lits off start size).1 =
      values.get! ((moveSmallestLiteralToFront values level sat lits off start size).2.get! (off + start)).toNat ∧
    (sat = true → (∃ k, start ≤ k ∧ k < size ∧ vNeg (values.get! (lits.get! (off + k)).toNat) = false) →
      vNeg (values.get! ((moveSmallestLiteralToFront values level sat lits off start size).2.get! (off + start)).toNat)
        = false) := by
  unfold moveSmallestLiteralToFront
  dsimp only
  by_cases h0 : ((values.get! (lits.get! (off + start)).toNat == 0) ||
      (vPos (values.get! (lits.get! (off + start)).toNat) && sat)) = true
  · rw [ite_eq_left h0]
    refine ⟨rfl, fun hs _ => ?_⟩
    simp only [hs, Bool.and_true, Bool.or_eq_true, beq_iff_eq] at h0
    rcases h0 with h0 | h0
    · rw [h0]; rfl
    · exact vPos_vNeg _ h0
  · rw [ite_eq_right h0]
    have hu0 : values.get! (lits.get! (off + start)).toNat ≠ 0 := by
      intro e; apply h0; simp [e]
    have L := moveSmallestLoop_spec values level sat lits off size start 0 (lits.get! (off + start))
      (values.get! (lits.get! (off + start)).toNat)
      (if values.get! (lits.get! (off + start)).toNat != 0 then level (IDX (lits.get! (off + start)))
        else UInt32.ofNat 4294967295) (start + 1) (Nat.le_refl _) (fun _ => rfl) (fun h => absurd rfl h) rfl hu0
      (fun _ hn k h1 h2 => by rw [show k = start by omega]; exact hn)
    have S : sat = true → (∃ k, start ≤ k ∧ k < size ∧ vNeg (values.get! (lits.get! (off + k)).toNat) = false) →
        (moveSmallestLoop values level sat lits off size 0 (lits.get! (off + start))
          (values.get! (lits.get! (off + start)).toNat)
          (if values.get! (lits.get! (off + start)).toNat != 0 then level (IDX (lits.get! (off + start)))
            else UInt32.ofNat 4294967295) (start + 1)).1 ≠ 0 ∧
        vNeg (moveSmallestLoop values level sat lits off size 0 (lits.get! (off + start))
          (values.get! (lits.get! (off + start)).toNat)
          (if values.get! (lits.get! (off + start)).toNat != 0 then level (IDX (lits.get! (off + start)))
            else UInt32.ofNat 4294967295) (start + 1)).2.2 = false := by
      intro hs ⟨k, hk1, hk2, hk3⟩
      subst hs
      apply moveSmallestLoop_sat values level lits off size start _ _ _ _ _ (Nat.le_refl _)
      refine ⟨k, ?_, hk2, hk3⟩
      by_cases e : k = start
      · exfalso; subst e
        have := vNeg_vPos _ hu0 hk3
        apply h0; simp [this]
      · omega
    generalize moveSmallestLoop values level sat lits off size 0 (lits.get! (off + start))
      (values.get! (lits.get! (off + start)).toNat)
      (if values.get! (lits.get! (off + start)).toNat != 0 then level (IDX (lits.get! (off + start)))
        else UInt32.ofNat 4294967295) (start + 1) = r at L S ⊢
    obtain ⟨pos, best, u⟩ := r
    obtain ⟨l1, l2, l3, _⟩ := L
    dsimp only at l1 l2 l3 S ⊢
    by_cases hp : pos = 0
    · rw [ite_eq_left (by simp [hp])]
      refine ⟨by rw [l3, l1 hp], fun hs hk => absurd hp (S hs hk).1⟩
    · rw [ite_eq_right (by simp [hp])]
      obtain ⟨p1, p2, p3⟩ := l2 hp
      have hne : off + start ≠ off + pos := by omega
      have e : ((lits.set! (off + start) best).set! (off + pos) (lits.get! (off + start))).get! (off + start) = best := by
        rw [U32Vec.get!_set!_ne _ _ _ _ (Ne.symm hne), U32Vec.get!_set!_self _ _ _ (by omega)]
      rw [e]
      exact ⟨l3, fun hs hk => by rw [← l3]; exact (S hs hk).2⟩

/-- Two positions of a list satisfying `p` give a count of at least two. -/
theorem two_le_countP {α : Type} {p : α → Bool} :
    ∀ {l : List α} {i j : Nat} (hi : i < l.length) (hj : j < l.length), i ≠ j → p l[i] = true → p l[j] = true →
      2 ≤ l.countP p
  | [], _, _, hi, _, _, _, _ => by simp at hi
  | _ :: _, 0, 0, _, _, hij, _, _ => absurd rfl hij
  | a :: t, 0, j + 1, _, hj, _, hpi, hpj => by
    have h1 : 0 < t.countP p := List.countP_pos_iff.mpr ⟨t[j]'(by simp at hj; omega), List.getElem_mem _, hpj⟩
    have h2 : p a = true := hpi
    rw [List.countP_cons, ite_eq_left h2]; omega
  | a :: t, i + 1, 0, hi, _, _, hpi, hpj => by
    have h1 : 0 < t.countP p := List.countP_pos_iff.mpr ⟨t[i]'(by simp at hi; omega), List.getElem_mem _, hpi⟩
    have h2 : p a = true := hpj
    rw [List.countP_cons, ite_eq_left h2]; omega
  | _ :: t, i + 1, j + 1, hi, hj, hij, hpi, hpj => by
    have := two_le_countP (l := t) (i := i) (j := j) (by simp at hi; omega) (by simp at hj; omega)
      (by omega) hpi hpj
    rw [List.countP_cons]; split <;> omega

/-- After `kissat_sort_literals` on at least three literals with two non-false ones, the second
  literal is not false either. -/
theorem sortTwo_second (values : ByteArray) (level : UInt32 → UInt32) (lits : U32Vec) (off size : Nat)
    (h3 : 2 < size) (hsz : off + size ≤ lits.size)
    (h : ∃ k1 k2, k1 < size ∧ k2 < size ∧ k1 ≠ k2 ∧ vNeg (values.get! (lits.get! (off + k1)).toNat) = false ∧
      vNeg (values.get! (lits.get! (off + k2)).toNat) = false) :
    vNeg (values.get! ((sortTwo values level lits off size).get! (off + 1)).toNat) = false := by
  obtain ⟨k1, k2, hk1, hk2, hne, hv1, hv2⟩ := h
  unfold sortTwo
  obtain ⟨a1, _, _, a4, a5⟩ := moveSmallest_spec values level false lits off 0 size (by omega) hsz
  obtain ⟨e1, _⟩ := moveSmallest_extra values level false lits off 0 size (by omega) hsz
  generalize moveSmallestLiteralToFront values level false lits off 0 size = R at a1 a4 a5 e1 ⊢
  obtain ⟨u, l1⟩ := R
  dsimp only at a1 a4 a5 e1 ⊢
  have hu : vNeg u = false := by
    rw [e1]; have := a5 rfl ⟨k1, Nat.zero_le _, hk1, hv1⟩; simpa using this
  rw [ite_eq_left (by simpa using h3), hu]
  apply (moveSmallest_extra values level (!false) l1 off 1 size (by omega) (by omega)).2 rfl
  -- a second non-false literal is at a position `≥ 1` of `l1`
  let q : UInt32 → Bool := fun v => !vNeg (values.get! v.toNat)
  have hc : 2 ≤ (seg lits off size).countP q :=
    two_le_countP (i := k1) (j := k2) (by rw [seg_length]; exact hk1) (by rw [seg_length]; exact hk2) hne
      (by rw [seg_getElem]; simp [q, hv1]) (by rw [seg_getElem]; simp [q, hv2])
  rw [← a4.countP_eq] at hc
  obtain ⟨n, hn⟩ : ∃ n, size = n + 1 := ⟨size - 1, by omega⟩
  have hseg : seg l1 off size = l1.get! (off + 0) :: (List.range n).map (fun k => l1.get! (off + (k + 1))) := by
    unfold seg; rw [hn, List.range_succ_eq_map]; simp
  rw [hseg, List.countP_cons] at hc
  have hpos : 0 < ((List.range n).map (fun k => l1.get! (off + (k + 1)))).countP q := by
    split at hc <;> omega
  obtain ⟨x, hx, hqx⟩ := List.countP_pos_iff.mp hpos
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  refine ⟨k + 1, by omega, by simp at hk; omega, by simpa [q] using hqx⟩

/-- The scan loop from a true best only picks true literals. -/
theorem moveSmallestLoop_pos (values : ByteArray) (level : UInt32 → UInt32) (sat : Bool) (lits : U32Vec)
    (off size : Nat) :
    ∀ (pos : Nat) (best : Lit) (u : Value) (k : UInt32) (i : Nat), vPos u = true →
    vNeg (moveSmallestLoop values level sat lits off size pos best u k i).2.2 = false := by
  intro pos best u k i
  induction pos, best, u, k, i using moveSmallestLoop.induct values level sat lits off size with
  | case1 pos best u k i hi b v hv =>
    intro _
    rw [moveSmallestLoop, ite_eq_left hi]; dsimp only; rw [ite_eq_left hv]
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hv
    rcases hv with hv | ⟨hv, _⟩
    · show vNeg v = false; rw [hv]; rfl
    · exact vPos_vNeg _ hv
  | case2 pos best u k i hi b v hv l better hb ih =>
    intro hu
    rw [moveSmallestLoop, ite_eq_left hi]; dsimp only; rw [ite_eq_right hv]
    simp only [l, better, b, v, dite_eq_ite] at hb ih ⊢
    rw [ite_eq_left hb]
    have hv0 : values.get! (lits.get! (off + i)).toNat ≠ 0 := by
      intro e; apply hv; simp [v, b, e]
    apply ih
    apply vNeg_vPos _ hv0
    apply Classical.byContradiction; intro hn
    have hn' : vNeg (values.get! (lits.get! (off + i)).toNat) = true := by simpa using hn
    have hnu : vNeg u = false := vPos_vNeg _ hu
    rw [ite_eq_right (by simp [hnu]), ite_eq_left (by simp [hu, hn'])] at hb
    exact absurd hb (by simp)
  | case3 pos best u k i hi b v hv l better hb ih =>
    intro hu
    rw [moveSmallestLoop, ite_eq_left hi]; dsimp only; rw [ite_eq_right hv]
    simp only [l, better, b, v, dite_eq_ite] at hb ih ⊢
    rw [ite_eq_right hb]
    exact ih hu
  | case4 pos best u k i hi =>
    intro hu
    rw [moveSmallestLoop, ite_eq_right hi]
    exact vPos_vNeg _ hu

/-- The scan loop from a false best of level `0`, when every false literal has level `0`: the best
  position is kept or the new best is not false. -/
theorem moveSmallestLoop_root (values : ByteArray) (level : UInt32 → UInt32) (sat : Bool) (lits : U32Vec)
    (off size : Nat) (hlev : ∀ j, j < size → vNeg (values.get! (lits.get! (off + j)).toNat) = true →
      level (IDX (lits.get! (off + j))) = 0) :
    ∀ (pos : Nat) (best : Lit) (u : Value) (k : UInt32) (i : Nat), vNeg u = true → k = 0 →
    (moveSmallestLoop values level sat lits off size pos best u k i).1 = pos ∨
    vNeg (moveSmallestLoop values level sat lits off size pos best u k i).2.2 = false := by
  intro pos best u k i
  induction pos, best, u, k, i using moveSmallestLoop.induct values level sat lits off size with
  | case1 pos best u k i hi b v hv =>
    intro _ _
    rw [moveSmallestLoop, ite_eq_left hi]; dsimp only; rw [ite_eq_left hv]
    right
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hv
    rcases hv with hv | ⟨hv, _⟩
    · show vNeg v = false; rw [hv]; rfl
    · exact vPos_vNeg _ hv
  | case2 pos best u k i hi b v hv l better hb ih =>
    intro hu hk
    rw [moveSmallestLoop, ite_eq_left hi]; dsimp only; rw [ite_eq_right hv]
    simp only [l, better, b, v, dite_eq_ite] at hb ih ⊢
    rw [ite_eq_left hb]
    have hv0 : values.get! (lits.get! (off + i)).toNat ≠ 0 := by
      intro e; apply hv; simp [v, b, e]
    by_cases hp : vPos (values.get! (lits.get! (off + i)).toNat) = true
    · right; exact moveSmallestLoop_pos values level sat lits off size _ _ _ _ _ hp
    · exfalso
      have hn : vNeg (values.get! (lits.get! (off + i)).toNat) = true := by
        apply Classical.byContradiction; intro hn
        exact hp (vNeg_vPos _ hv0 (by simpa using hn))
      have hl := hlev i hi hn
      have hpu : vPos u = false := by
        apply Classical.byContradiction; intro h'
        have := vPos_vNeg u (by simpa using h'); rw [hu] at this; exact absurd this (by simp)
      rw [ite_eq_right (by simp [hp]), ite_eq_right (by simp [hpu]), ite_eq_left hu,
        ite_eq_left (by simpa using hv0), hl, hk] at hb
      exact absurd hb (by decide)
  | case3 pos best u k i hi b v hv l better hb ih =>
    intro hu hk
    rw [moveSmallestLoop, ite_eq_left hi]; dsimp only; rw [ite_eq_right hv]
    simp only [l, better, b, v, dite_eq_ite] at hb ih ⊢
    rw [ite_eq_right hb]
    exact ih hu hk
  | case4 pos best u k i hi =>
    intro _ _
    rw [moveSmallestLoop, ite_eq_right hi]
    left; rfl

/-- `move_smallest_literal_to_front` when every false literal has level `0`: the literal at
  `start` is kept or replaced by a non-false one; the other positions keep their literal or get
  the one of `start`. -/
theorem moveSmallest_root (values : ByteArray) (level : UInt32 → UInt32) (sat : Bool) (lits : U32Vec)
    (off start size : Nat) (hst : start < size) (hsz : off + size ≤ lits.size)
    (hlev : ∀ j, j < size → vNeg (values.get! (lits.get! (off + j)).toNat) = true →
      level (IDX (lits.get! (off + j))) = 0) :
    ((moveSmallestLiteralToFront values level sat lits off start size).2.get! (off + start) =
        lits.get! (off + start) ∨
      vNeg (values.get! ((moveSmallestLiteralToFront values level sat lits off start size).2.get!
        (off + start)).toNat) = false) ∧
    (∀ j, j < size → j ≠ start →
      (moveSmallestLiteralToFront values level sat lits off start size).2.get! (off + j) = lits.get! (off + j) ∨
      (moveSmallestLiteralToFront values level sat lits off start size).2.get! (off + j) =
        lits.get! (off + start)) := by
  unfold moveSmallestLiteralToFront
  dsimp only
  by_cases h0 : ((values.get! (lits.get! (off + start)).toNat == 0) ||
      (vPos (values.get! (lits.get! (off + start)).toNat) && sat)) = true
  · rw [ite_eq_left h0]
    exact ⟨Or.inl rfl, fun _ _ _ => Or.inl rfl⟩
  · rw [ite_eq_right h0]
    have hu0 : values.get! (lits.get! (off + start)).toNat ≠ 0 := by
      intro e; apply h0; simp [e]
    have L := moveSmallestLoop_spec values level sat lits off size start 0 (lits.get! (off + start))
      (values.get! (lits.get! (off + start)).toNat)
      (if values.get! (lits.get! (off + start)).toNat != 0 then level (IDX (lits.get! (off + start)))
        else UInt32.ofNat 4294967295) (start + 1) (Nat.le_refl _) (fun _ => rfl) (fun h => absurd rfl h) rfl hu0
      (fun _ hn k h1 h2 => by rw [show k = start by omega]; exact hn)
    have R : vNeg (moveSmallestLoop values level sat lits off size 0 (lits.get! (off + start))
          (values.get! (lits.get! (off + start)).toNat)
          (if values.get! (lits.get! (off + start)).toNat != 0 then level (IDX (lits.get! (off + start)))
            else UInt32.ofNat 4294967295) (start + 1)).2.2 = false ∨
        (moveSmallestLoop values level sat lits off size 0 (lits.get! (off + start))
          (values.get! (lits.get! (off + start)).toNat)
          (if values.get! (lits.get! (off + start)).toNat != 0 then level (IDX (lits.get! (off + start)))
            else UInt32.ofNat 4294967295) (start + 1)).1 = 0 := by
      by_cases hp : vPos (values.get! (lits.get! (off + start)).toNat) = true
      · exact Or.inl (moveSmallestLoop_pos values level sat lits off size _ _ _ _ _ hp)
      · have hn : vNeg (values.get! (lits.get! (off + start)).toNat) = true := by
          apply Classical.byContradiction; intro hn
          exact hp (vNeg_vPos _ hu0 (by simpa using hn))
        rcases moveSmallestLoop_root values level sat lits off size hlev 0 (lits.get! (off + start))
          (values.get! (lits.get! (off + start)).toNat)
          (if values.get! (lits.get! (off + start)).toNat != 0 then level (IDX (lits.get! (off + start)))
            else UInt32.ofNat 4294967295) (start + 1) hn
          (by rw [ite_eq_left (by simpa using hu0)]; exact hlev start hst hn) with e | e
        · exact Or.inr e
        · exact Or.inl e
    generalize moveSmallestLoop values level sat lits off size 0 (lits.get! (off + start))
      (values.get! (lits.get! (off + start)).toNat)
      (if values.get! (lits.get! (off + start)).toNat != 0 then level (IDX (lits.get! (off + start)))
        else UInt32.ofNat 4294967295) (start + 1) = r at L R ⊢
    obtain ⟨pos, best, u⟩ := r
    obtain ⟨l1, l2, l3, _⟩ := L
    dsimp only at l1 l2 l3 R ⊢
    by_cases hp : pos = 0
    · rw [ite_eq_left (by simp [hp])]
      exact ⟨Or.inl rfl, fun _ _ _ => Or.inl rfl⟩
    · rw [ite_eq_right (by simp [hp])]
      obtain ⟨p1, p2, p3⟩ := l2 hp
      have hne : off + start ≠ off + pos := by omega
      refine ⟨Or.inr ?_, fun j hj hjs => ?_⟩
      · rw [U32Vec.get!_set!_ne _ _ _ _ (Ne.symm hne), U32Vec.get!_set!_self _ _ _ (by omega), ← l3]
        rcases R with R | R
        · exact R
        · exact absurd R hp
      · by_cases ej : j = pos
        · subst ej
          right; rw [U32Vec.get!_set!_self _ _ _ (by simp; omega)]
        · left
          rw [U32Vec.get!_set!_ne _ _ _ _ (by omega), U32Vec.get!_set!_ne _ _ _ _ (by omega)]

/-- `kissat_sort_literals` when every false literal has level `0`: the second literal is not false
  or one of the first two literals before sorting. -/
theorem sortTwo_root1 (values : ByteArray) (level : UInt32 → UInt32) (lits : U32Vec) (off size : Nat)
    (h3 : 2 < size) (hsz : off + size ≤ lits.size)
    (hlev : ∀ b ∈ seg lits off size, vNeg (values.get! b.toNat) = true → level (IDX b) = 0) :
    vNeg (values.get! ((sortTwo values level lits off size).get! (off + 1)).toNat) = false ∨
    (sortTwo values level lits off size).get! (off + 1) = lits.get! off ∨
    (sortTwo values level lits off size).get! (off + 1) = lits.get! (off + 1) := by
  have hpos : ∀ (v : U32Vec), (∀ b ∈ seg v off size, vNeg (values.get! b.toNat) = true → level (IDX b) = 0) →
      ∀ j, j < size → vNeg (values.get! (v.get! (off + j)).toNat) = true → level (IDX (v.get! (off + j))) = 0 := by
    intro v hv j hj hn
    apply hv _ _ hn
    have : j < (seg v off size).length := by rw [seg_length]; exact hj
    rw [← seg_getElem v off size j this]; exact List.getElem_mem this
  unfold sortTwo
  obtain ⟨_, _, _, a4, _⟩ := moveSmallest_spec values level false lits off 0 size (by omega) hsz
  obtain ⟨_, m2⟩ := moveSmallest_root values level false lits off 0 size (by omega) hsz (hpos lits hlev)
  have a1 := (moveSmallest_spec values level false lits off 0 size (by omega) hsz).1
  generalize moveSmallestLiteralToFront values level false lits off 0 size = R at a1 a4 m2 ⊢
  obtain ⟨u, l1⟩ := R
  dsimp only at a1 a4 m2 ⊢
  rw [ite_eq_left (by simpa using h3)]
  have hl1 : ∀ b ∈ seg l1 off size, vNeg (values.get! b.toNat) = true → level (IDX b) = 0 :=
    fun b hb => hlev b (a4.subset hb)
  obtain ⟨n1, _⟩ := moveSmallest_root values level (!vNeg u) l1 off 1 size (by omega) (by omega) (hpos l1 hl1)
  rcases n1 with e | e
  · right
    rw [e]
    rcases m2 1 (by omega) (by omega) with e' | e'
    · right; exact e'
    · left; simpa using e'
  · left; exact e

end LeanKissat
