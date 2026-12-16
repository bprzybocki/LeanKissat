import LeanKissat.Proofs.CompactRen
import LeanKissat.Proofs.SortElev

/-!
# Rewatching renamed clauses

Sorting the literals of a clause (`sortLiterals`) commutes with a renaming that preserves
values, levels and trail positions; hence `rewatchClauses` preserves `Ren`.
-/

namespace LeanKissat
namespace Solver
open Arena

/-- The comparison of `move_smallest_literal_to_front`. -/
def betterF (u v : Value) (k l : UInt32) : Bool :=
  if vNeg u && vPos v then true else if vPos u && vNeg v then false else if vNeg u then k < l else k > l

theorem moveSmallestLoop_step (values : ByteArray) (level : UInt32 → UInt32) (sat : Bool) (lits : U32Vec)
    (off size pos : Nat) (best : Lit) (u : Value) (k : UInt32) (i : Nat) (hi : i < size) :
    moveSmallestLoop values level sat lits off size pos best u k i =
      let b := lits.get! (off + i)
      let v := values.get! b.toNat
      if v == 0 || (vPos v && sat) then (i, b, v) else
      let l : UInt32 := if v != 0 then level (IDX b) else UInt32.ofNat 0xFFFFFFFF
      if betterF u v k l then moveSmallestLoop values level sat lits off size i b v l (i + 1)
      else moveSmallestLoop values level sat lits off size pos best u k (i + 1) := by
  rw [moveSmallestLoop.eq_def, ite_eq_left hi]; rfl

theorem moveSmallestLoop_end (values : ByteArray) (level : UInt32 → UInt32) (sat : Bool) (lits : U32Vec)
    (off size pos : Nat) (best : Lit) (u : Value) (k : UInt32) (i : Nat) (hi : ¬ i < size) :
    moveSmallestLoop values level sat lits off size pos best u k i = (pos, best, u) := by
  rw [moveSmallestLoop.eq_def, ite_eq_right hi]

/-- The scan loop on renamed literals. -/
theorem moveSmallestLoop_couple (va vb : ByteArray) (la lb : UInt32 → UInt32) (sat : Bool) (A B : U32Vec)
    (off size : Nat) (f : Lit → Lit) (KK : Lit → Prop)
    (hv : ∀ x, KK x → vb.get! (f x).toNat = va.get! x.toNat)
    (hl : ∀ x, KK x → lb (IDX (f x)) = la (IDX x)) :
    ∀ (fuel : Nat) (pos : Nat) (best : Lit) (u : Value) (k : UInt32) (i : Nat), size - i ≤ fuel →
    (∀ j, i ≤ j → j < size → B.get! (off + j) = f (A.get! (off + j)) ∧ KK (A.get! (off + j))) →
    moveSmallestLoop vb lb sat B off size pos (f best) u k i =
      ((moveSmallestLoop va la sat A off size pos best u k i).1,
       f (moveSmallestLoop va la sat A off size pos best u k i).2.1,
       (moveSmallestLoop va la sat A off size pos best u k i).2.2) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pos best u k i hf _
    rw [moveSmallestLoop_end _ _ _ _ _ _ _ _ _ _ _ (by omega), moveSmallestLoop_end _ _ _ _ _ _ _ _ _ _ _ (by omega)]
  | succ n ih =>
    intro pos best u k i hf hAB
    by_cases hi : i < size
    · obtain ⟨e1, e2⟩ := hAB i (Nat.le_refl _) hi
      rw [moveSmallestLoop_step _ _ _ _ _ _ _ _ _ _ _ hi, moveSmallestLoop_step _ _ _ _ _ _ _ _ _ _ _ hi]
      dsimp only
      rw [e1, hv _ e2, hl _ e2]
      have hrest : ∀ j, i + 1 ≤ j → j < size → B.get! (off + j) = f (A.get! (off + j)) ∧ KK (A.get! (off + j)) :=
        fun j h1 h2 => hAB j (by omega) h2
      generalize A.get! (off + i) = bb at hrest ⊢
      generalize va.get! bb.toNat = v
      by_cases hc : (v == 0 || (vPos v && sat)) = true
      · rw [ite_eq_left hc, ite_eq_left hc]
      · rw [ite_eq_right hc, ite_eq_right hc]
        generalize (if (v != 0) = true then la (IDX bb) else UInt32.ofNat 4294967295) = l
        by_cases hb : betterF u v k l = true
        · rw [ite_eq_left hb, ite_eq_left hb]; exact ih _ _ _ _ _ (by omega) hrest
        · rw [ite_eq_right hb, ite_eq_right hb]; exact ih _ _ _ _ _ (by omega) hrest
    · rw [moveSmallestLoop_end _ _ _ _ _ _ _ _ _ _ _ hi, moveSmallestLoop_end _ _ _ _ _ _ _ _ _ _ _ hi]


theorem swap2_get (A : U32Vec) (i j : Nat) (v w : UInt32) (x : Nat) :
    ((A.set! i v).set! j w).get! x = if x = j ∧ x < A.size then w else if x = i ∧ x < A.size then v else A.get! x := by
  rw [U32Vec.get!_set!, U32Vec.get!_set!, U32Vec.size_set!]
  by_cases h1 : x = j ∧ x < A.size
  · rw [ite_eq_left ⟨h1.1.symm, h1.2⟩, ite_eq_left h1]
  · rw [ite_eq_right (fun h => h1 ⟨h.1.symm, h.2⟩), ite_eq_right h1]
    by_cases h2 : x = i ∧ x < A.size
    · rw [ite_eq_left ⟨h2.1.symm, h2.2⟩, ite_eq_left h2]
    · rw [ite_eq_right (fun h => h2 ⟨h.1.symm, h.2⟩), ite_eq_right h2]

/-- Literal arrays related on the slice `[off, off + size)`. -/
def SegRel (f : Lit → Lit) (KK : Lit → Prop) (A B : U32Vec) (off size : Nat) : Prop :=
  ∀ j < size, B.get! (off + j) = f (A.get! (off + j)) ∧ KK (A.get! (off + j))

theorem moveSmallest_couple (va vb : ByteArray) (la lb : UInt32 → UInt32) (sat : Bool) (A B : U32Vec)
    (off start size : Nat) (f : Lit → Lit) (KK : Lit → Prop)
    (hv : ∀ x, KK x → vb.get! (f x).toNat = va.get! x.toNat)
    (hl : ∀ x, KK x → lb (IDX (f x)) = la (IDX x))
    (hAB : SegRel f KK A B off size) (hst : start < size) (hszB : B.size = A.size) :
    (moveSmallestLiteralToFront vb lb sat B off start size).1 = (moveSmallestLiteralToFront va la sat A off start size).1 ∧
    SegRel f KK (moveSmallestLiteralToFront va la sat A off start size).2
      (moveSmallestLiteralToFront vb lb sat B off start size).2 off size ∧
    (∀ j, (j < off ∨ off + size ≤ j) → (moveSmallestLiteralToFront va la sat A off start size).2.get! j = A.get! j ∧
      (moveSmallestLiteralToFront vb lb sat B off start size).2.get! j = B.get! j) := by
  obtain ⟨e1, e2⟩ := hAB start hst
  unfold moveSmallestLiteralToFront
  dsimp only
  rw [e1, hv _ e2]
  by_cases hc : (va.get! (A.get! (off + start)).toNat == 0 || (vPos (va.get! (A.get! (off + start)).toNat) && sat)) = true
  · rw [ite_eq_left hc, ite_eq_left hc]; exact ⟨rfl, hAB, fun j _ => by simp⟩
  rw [ite_eq_right hc, ite_eq_right hc]
  have hu0 : va.get! (A.get! (off + start)).toNat ≠ 0 := by
    intro h; apply hc; simp [h]
  have hk : (if (va.get! (A.get! (off + start)).toNat != 0) = true then lb (IDX (f (A.get! (off + start))))
      else UInt32.ofNat 4294967295) =
      (if (va.get! (A.get! (off + start)).toNat != 0) = true then la (IDX (A.get! (off + start)))
      else UInt32.ofNat 4294967295) := by rw [hl _ e2]
  rw [hk]
  have hL := moveSmallestLoop_couple va vb la lb sat A B off size f KK hv hl size 0 (A.get! (off + start))
    (va.get! (A.get! (off + start)).toNat)
    (if (va.get! (A.get! (off + start)).toNat != 0) = true then la (IDX (A.get! (off + start))) else UInt32.ofNat 4294967295)
    (start + 1) (by omega) (fun j _ h2 => hAB j h2)
  rw [hL]
  obtain ⟨s1, s2, _, _⟩ := moveSmallestLoop_spec va la sat A off size start 0 (A.get! (off + start))
    (va.get! (A.get! (off + start)).toNat)
    (if (va.get! (A.get! (off + start)).toNat != 0) = true then la (IDX (A.get! (off + start))) else UInt32.ofNat 4294967295)
    (start + 1) (Nat.le_refl _) (fun _ => rfl) (fun h => absurd rfl h) rfl hu0
    (fun _ _ k h1 h2 => by
      have hks : k = start := by omega
      rw [hks]; assumption)
  generalize moveSmallestLoop va la sat A off size 0 (A.get! (off + start)) (va.get! (A.get! (off + start)).toNat)
    (if (va.get! (A.get! (off + start)).toNat != 0) = true then la (IDX (A.get! (off + start)))
    else UInt32.ofNat 4294967295) (start + 1) = r at s1 s2 ⊢
  obtain ⟨p, bst, w⟩ := r
  dsimp only at s1 s2 ⊢
  by_cases hp : p = 0
  · subst hp; simp only [beq_self_eq_true, ite_true]; exact ⟨by first | rfl | trivial, hAB, fun j _ => by simp⟩
  have hp' : (p == 0) = false := by simpa using hp
  simp only [hp', Bool.false_eq_true, ite_false]
  obtain ⟨q1, q2, q3⟩ := s2 hp
  refine ⟨by first | rfl | trivial, fun j hj => ?_, fun j hj => ?_⟩
  · rw [swap2_get, swap2_get, hszB]
    by_cases ep : off + j = off + p ∧ off + j < A.size
    · have : j = p := by omega
      subst this; rw [ite_eq_left ep, ite_eq_left ep]; exact ⟨rfl, e2⟩
    · rw [ite_eq_right ep, ite_eq_right ep]
      by_cases es : off + j = off + start ∧ off + j < A.size
      · have : j = start := by omega
        subst this; rw [ite_eq_left es, ite_eq_left es, q3]; exact ⟨rfl, (hAB p q2).2⟩
      · rw [ite_eq_right es, ite_eq_right es]; exact hAB j hj
  · rw [swap2_get, swap2_get, hszB, ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega),
      ite_eq_right (fun h => by omega)]
    exact ⟨rfl, rfl⟩

theorem sortTwo_couple (va vb : ByteArray) (la lb : UInt32 → UInt32) (A B : U32Vec) (off size : Nat)
    (f : Lit → Lit) (KK : Lit → Prop)
    (hv : ∀ x, KK x → vb.get! (f x).toNat = va.get! x.toNat)
    (hl : ∀ x, KK x → lb (IDX (f x)) = la (IDX x))
    (hAB : SegRel f KK A B off size) (h2 : 2 ≤ size) (hsz : off + size ≤ A.size) (hszB : B.size = A.size) :
    SegRel f KK (sortTwo va la A off size) (sortTwo vb lb B off size) off size ∧
    (∀ j, (j < off ∨ off + size ≤ j) → (sortTwo va la A off size).get! j = A.get! j ∧
      (sortTwo vb lb B off size).get! j = B.get! j) := by
  unfold sortTwo
  obtain ⟨m1, m2, m3⟩ := moveSmallest_couple va vb la lb false A B off 0 size f KK hv hl hAB (by omega) hszB
  have ma := moveSmallest_spec va la false A off 0 size (by omega) hsz
  have mb := moveSmallest_spec vb lb false B off 0 size (by omega) (by rw [hszB]; exact hsz)
  generalize moveSmallestLiteralToFront va la false A off 0 size = Ra at m1 m2 m3 ma ⊢
  generalize moveSmallestLiteralToFront vb lb false B off 0 size = Rb at m1 m2 m3 mb ⊢
  obtain ⟨ua, A1⟩ := Ra
  obtain ⟨ub, B1⟩ := Rb
  dsimp only at m1 m2 m3 ma mb ⊢
  subst m1
  by_cases h3 : size > 2
  · rw [ite_eq_left h3, ite_eq_left h3]
    obtain ⟨n1, n2, n3⟩ := moveSmallest_couple va vb la lb (!vNeg ub) A1 B1 off 1 size f KK hv hl m2 (by omega)
      (by rw [mb.1, ma.1, hszB])
    refine ⟨n2, fun j hj => ⟨(n3 j hj).1.trans (m3 j hj).1, (n3 j hj).2.trans (m3 j hj).2⟩⟩
  · rw [ite_eq_right h3, ite_eq_right h3]; exact ⟨m2, m3⟩


theorem maxTrailLoop_couple (ta tb : UInt32 → UInt32) (A B : U32Vec) (off size : Nat) (f : Lit → Lit)
    (KK : Lit → Prop) (ht : ∀ x, KK x → tb (IDX (f x)) = ta (IDX x)) (hAB : SegRel f KK A B off size) :
    ∀ (m : UInt32) (pos i : Nat), maxTrailLoop tb B off size m pos i = maxTrailLoop ta A off size m pos i := by
  intro m pos i
  induction m, pos, i using maxTrailLoop.induct ta A off size with
  | case1 m pos i hi t hlt ih =>
    obtain ⟨e1, e2⟩ := hAB i hi
    rw [maxTrailLoop.eq_1 tb B off size m pos i, maxTrailLoop.eq_1 ta A off size m pos i, ite_eq_left hi,
      ite_eq_left hi]
    dsimp only
    rw [e1, ht _ e2, ite_eq_left hlt, ite_eq_left hlt]; exact ih
  | case2 m pos i hi t hlt ih =>
    obtain ⟨e1, e2⟩ := hAB i hi
    rw [maxTrailLoop.eq_1 tb B off size m pos i, maxTrailLoop.eq_1 ta A off size m pos i, ite_eq_left hi,
      ite_eq_left hi]
    dsimp only
    rw [e1, ht _ e2, ite_eq_right hlt, ite_eq_right hlt]; exact ih
  | case3 m pos i hi =>
    rw [maxTrailLoop.eq_1 tb B off size m pos i, maxTrailLoop.eq_1 ta A off size m pos i, ite_eq_right hi,
      ite_eq_right hi]

theorem elevate_couple (va vb : ByteArray) (la lb ta tb : UInt32 → UInt32) (A B : U32Vec) (off size : Nat)
    (f : Lit → Lit) (KK : Lit → Prop)
    (hv : ∀ x, KK x → vb.get! (f x).toNat = va.get! x.toNat)
    (hl : ∀ x, KK x → lb (IDX (f x)) = la (IDX x))
    (ht : ∀ x, KK x → tb (IDX (f x)) = ta (IDX x))
    (hAB : SegRel f KK A B off size) (hszB : B.size = A.size) :
    SegRel f KK (elevate va la ta A off size) (elevate vb lb tb B off size) off size := by
  unfold elevate
  by_cases h3 : size > 2
  · rw [ite_eq_left h3, ite_eq_left h3]
    obtain ⟨a0, k0⟩ := hAB 0 (by omega)
    obtain ⟨a1, k1⟩ := hAB 1 (by omega)
    rw [Nat.add_zero] at a0 k0
    rw [a0, a1, hv _ k0, hv _ k1]
    by_cases hc : (vPos (va.get! (A.get! off).toNat) && vNeg (va.get! (A.get! (off + 1)).toNat)) = true
    · rw [ite_eq_left hc, ite_eq_left hc]
      dsimp only
      rw [hl _ k0, hl _ k1]
      by_cases hlv : la (IDX (A.get! off)) > la (IDX (A.get! (off + 1)))
      · rw [ite_eq_left hlv, ite_eq_left hlv, ht _ k1,
          maxTrailLoop_couple ta tb A B off size f KK ht hAB]
        obtain ⟨p1, p2, _⟩ := maxTrailLoop_spec ta A off size (ta (IDX (A.get! (off + 1)))) 1 2
          (Nat.le_refl _) (by omega) (by omega) rfl
          (fun j hj1 hj2 _ => by rw [show j = 1 by omega]; exact UInt32.le_refl _)
        generalize maxTrailLoop ta A off size (ta (IDX (A.get! (off + 1)))) 1 2 = pos at p1 p2 ⊢
        by_cases hp : pos > 1
        · rw [ite_eq_left hp, ite_eq_left hp]
          obtain ⟨ap, kp⟩ := hAB pos p2
          rw [ap, ← a1]
          intro j hj
          rw [swap2_get, swap2_get, hszB]
          by_cases e1 : off + j = off + 1 ∧ off + j < A.size
          · rw [ite_eq_left e1, ite_eq_left e1]; exact ⟨rfl, kp⟩
          · rw [ite_eq_right e1, ite_eq_right e1]
            by_cases e2 : off + j = off + pos ∧ off + j < A.size
            · rw [ite_eq_left e2, ite_eq_left e2, a1]; exact ⟨rfl, k1⟩
            · rw [ite_eq_right e2, ite_eq_right e2]; exact hAB j hj
        · rw [ite_eq_right hp, ite_eq_right hp]; exact hAB
      · rw [ite_eq_right hlv, ite_eq_right hlv]; exact hAB
    · rw [ite_eq_right hc, ite_eq_right hc]; exact hAB
  · rw [ite_eq_right h3, ite_eq_right h3]; exact hAB

theorem sortLiterals_couple (va vb : ByteArray) (la lb ta tb : UInt32 → UInt32) (A B : U32Vec) (off size : Nat)
    (f : Lit → Lit) (KK : Lit → Prop)
    (hv : ∀ x, KK x → vb.get! (f x).toNat = va.get! x.toNat)
    (hl : ∀ x, KK x → lb (IDX (f x)) = la (IDX x))
    (ht : ∀ x, KK x → tb (IDX (f x)) = ta (IDX x))
    (hAB : SegRel f KK A B off size) (h2 : 2 ≤ size) (hsz : off + size ≤ A.size) (hszB : B.size = A.size) :
    SegRel f KK (sortLiterals va la ta A off size) (sortLiterals vb lb tb B off size) off size ∧
    (∀ j, (j < off ∨ off + size ≤ j) → (sortLiterals va la ta A off size).get! j = A.get! j ∧
      (sortLiterals vb lb tb B off size).get! j = B.get! j) := by
  obtain ⟨S1, S2⟩ := sortTwo_couple va vb la lb A B off size f KK hv hl hAB h2 hsz hszB
  have sa := (sortTwo_spec va la A off size h2 hsz).1
  have sb := (sortTwo_spec vb lb B off size h2 (by rw [hszB]; exact hsz)).1
  rw [sortLiterals_eq va la ta A off size h2 hsz, sortLiterals_eq vb lb tb B off size h2 (by rw [hszB]; exact hsz)]
  obtain ⟨_, ea, _⟩ := elevate_spec va la ta (sortTwo va la A off size) off size (by rw [sa]; exact hsz)
  obtain ⟨_, eb, _⟩ := elevate_spec vb lb tb (sortTwo vb lb B off size) off size (by rw [sb, hszB]; exact hsz)
  refine ⟨elevate_couple va vb la lb ta tb _ _ off size f KK hv hl ht S1 (by rw [sa, sb, hszB]), fun j hj => ?_⟩
  rw [ea j (by omega), eb j (by omega)]
  exact S2 j hj

/-- The watch-list part of `Ren`. -/
structure WRen (R : RenMap) (a b : Solver) : Prop where
  ent : ∀ y : Lit, b.entries y = if (IDX y).toNat < R.n' then (a.entries (R.sL y)).map (renE R.rL) else []
  entK : ∀ y : Lit, (IDX y).toNat < R.n' → ∀ e ∈ a.entries (R.sL y), match e with
    | .bin o => R.KA o
    | .large bl _ => R.KA bl
  wordsB : ∀ l, WordsOK (b.watchesOf l).data.toList
  wordsA : ∀ l, WordsOK (a.watchesOf l).data.toList
  wszB : 2 * R.n' ≤ b.watches.size
  wszA : 2 * R.n ≤ a.watches.size
  entA : ∀ x : Lit, ¬ R.KA x → a.entries x = []

theorem lit_lt_of_idx {x : Lit} {n : Nat} (h : (IDX x).toNat < n) : x.toNat < 2 * n := by
  rw [IDX_toNat] at h; omega

theorem WRen.push {R : RenMap} {a b : Solver} (h : WRen R a b) {x bl : Lit} {r : Ref} (hx : R.KA x) (hb : R.KA bl)
    (hr : r.toNat < 2 ^ 31) : WRen R (a.watchBlocking x bl r) (b.watchBlocking (R.rL x) (R.rL bl) r) := by
  have hxA := hx
  have hbA := hb
  replace hx := hx.kl
  replace hb := hb.kl
  have hxn := (R.kρ _ hx).1
  have hbn := (R.kρ _ hb).1
  have hsm := R.small
  have hx' := R.rL_lt hx
  have hb' := R.rL_lt hb
  have l1 := lit_lt_of_idx (show (IDX x).toNat < R.n from hxn)
  have l2 := lit_lt_of_idx (show (IDX bl).toNat < R.n from hbn)
  have l3 := lit_lt_of_idx hx'
  have l4 := lit_lt_of_idx hb'
  have w1 := h.wszA
  have w2 := h.wszB
  have hle := R.le
  obtain ⟨a1, a2, a3⟩ := watchBlocking_entries a x bl r (by omega) (by omega) hr h.wordsA
  obtain ⟨b1, b2, b3⟩ := watchBlocking_entries b (R.rL x) (R.rL bl) r (by omega) (by omega) hr h.wordsB
  have hA : ∀ y : Lit, ¬ R.KA y → (a.watchBlocking x bl r).entries y = [] := by
    intro y hy
    have hne : ¬ y = x := fun e => hy (e ▸ hxA)
    rw [a2, h.entA y hy]; simp [hne]
  refine ⟨fun y => ?_, fun y hy e he => ?_, b1, a1, by rw [b3]; exact h.wszB, by rw [a3]; exact h.wszA, hA⟩
  · rw [b2, h.ent y]
    by_cases hy : (IDX y).toNat < R.n'
    · rw [ite_eq_left hy, ite_eq_left hy, a2]
      by_cases e : y = R.rL x
      · subst e; rw [R.sL_rL hx]; simp [renE]
      · have : R.sL y ≠ x := fun h' => e (by rw [← h', R.rL_sL hy])
        simp [e, this]
    · rw [ite_eq_right hy, ite_eq_right hy]
      have : y ≠ R.rL x := fun h' => hy (h' ▸ hx')
      simp [this]
  · rw [a2] at he
    rcases List.mem_append.mp he with he | he
    · exact h.entK y hy e he
    · by_cases e' : R.sL y = x
      · rw [ite_eq_left e'] at he; simp at he; subst he; exact hbA
      · rw [ite_eq_right e'] at he; simp at he


/-- The state of the coupled rewatch loop. -/
structure RWC (R : RenMap) (a b sa sb : Solver) : Prop where
  stA : stripRW sa = stripRW a
  stB : stripRW sb = stripRW b
  wA : sa.arena.words.size = a.arena.words.size
  wB : sb.arena.words.size = b.arena.words.size
  hdA : ∀ r ∈ a.arena.chain 0 a.arena.sizeWards, sa.arena.word0 r = a.arena.word0 r ∧ sa.arena.size r = a.arena.size r
  hdB : ∀ r ∈ a.arena.chain 0 a.arena.sizeWards, sb.arena.word0 r = b.arena.word0 r ∧ sb.arena.size r = b.arena.size r
  rel : ∀ r ∈ a.arena.chain 0 a.arena.sizeWards, sb.arena.searched r = sa.arena.searched r ∧
    ∀ i < (a.arena.size r).toNat, sb.arena.lit r i = R.rL (sa.arena.lit r i) ∧ R.KA (sa.arena.lit r i)
  wren : WRen R sa sb

/-- The positions of a clause `r'` other than `r` are outside the words that rewatching `r` changes. -/
theorem other_pos {A : Arena} (hl : A.Layout) {r r' : Ref} (hr : r ∈ A.chain 0 A.sizeWards)
    (hr' : r' ∈ A.chain 0 A.sizeWards) (hne : r' ≠ r) {j : Nat} (hj : 4 * r'.toNat ≤ j)
    (hj2 : j < 4 * r'.toNat + 3 + (A.size r').toNat) :
    j ≠ 4 * r.toNat + 1 ∧ (j < litPos r 0 ∨ litPos r 0 + (A.size r).toNat ≤ j) := by
  have h1 := size_le_ext A r
  have h2 := size_le_ext A r'
  have f1 := fits_ext' A r
  have f2 := fits_ext' A r'
  rcases hl.disjoint hr' hr hne with h | h <;> (simp only [litPos, base]; omega)


theorem stripRW_asg {s t : Solver} (h : stripRW t = stripRW s) : t.asg = s.asg := by
  have := congrArg Solver.asg h; exact this

theorem WRen.congr {R : RenMap} {a b a' b' : Solver} (h : WRen R a b) (ha : a'.watches = a.watches)
    (hb : b'.watches = b.watches) : WRen R a' b' := by
  have e1 : ∀ l, b'.entries l = b.entries l := fun l => by simp [entries, watchesOf, hb]
  have e2 : ∀ l, a'.entries l = a.entries l := fun l => by simp [entries, watchesOf, ha]
  refine ⟨fun y => by rw [e1, e2]; exact h.ent y, fun y hy e he => by rw [e2] at he; exact h.entK y hy e he,
    fun l => by simp only [watchesOf, hb]; exact h.wordsB l, fun l => by simp only [watchesOf, ha]; exact h.wordsA l,
    by rw [hb]; exact h.wszB, by rw [ha]; exact h.wszA, fun x hx => by rw [e2]; exact h.entA x hx⟩

theorem rewatchClause_arena (s : Solver) (r : Ref) : (s.rewatchClause r).arena = s.rwArena r := by
  rw [rewatchClause_eq]; rfl

theorem rewatchClause_stripRW (s : Solver) (r : Ref) : stripRW (s.rewatchClause r) = stripRW s := by
  rw [rewatchClause_eq, (watchBlocking_fields _ _ _ _).2.2, (watchBlocking_fields _ _ _ _).2.2, (rwS_fields _ _).2.2]

/-- One clause of the coupled rewatch loop. -/
theorem RWC.step {R : RenMap} {a b sa sb : Solver} (h : RWC R a b sa sb) (hR : Ren R a b) (hl : a.arena.Layout)
    {r : Ref} (hr : r ∈ a.arena.chain 0 a.arena.sizeWards) (h2 : 2 ≤ (a.arena.size r).toNat) :
    RWC R a b (sa.rewatchClause r) (sb.rewatchClause r) := by
  have hmb := hl.mem_bounds hr
  have hm4 := hl.mult4
  have hfit := fits_ext' a.arena r
  have hse := size_le_ext a.arena r
  have hr31 : r.toNat < 2 ^ 31 := by have := hl.bound; have := wardsOfClause_pos (a.arena.ext r); omega
  obtain ⟨d0, ds⟩ := h.hdA r hr
  obtain ⟨e0, es⟩ := h.hdB r hr
  have hsab : sb.arena.size r = sa.arena.size r := by rw [es, ds, hR.arena.cl r hr |>.2.2.1]
  have hin : litPos r 0 + (sa.arena.size r).toNat ≤ sa.arena.words.size := by
    rw [h.wA, ds]; simp only [litPos, base]; unfold sizeWards at hmb; omega
  have hinb : litPos r 0 + (sb.arena.size r).toNat ≤ sb.arena.words.size := by
    rw [h.wB, hsab, hR.arena.wsize]; exact h.wA ▸ hin
  obtain ⟨A1, A2, A3, A4, A5, _, _⟩ := rwArena_spec sa r (by rw [ds]; exact h2) hin
  obtain ⟨B1, B2, B3, B4, B5, _, _⟩ := rwArena_spec sb r (by rw [hsab, ds]; exact h2) hinb
  have hasa := stripRW_asg h.stA
  have hasb := stripRW_asg h.stB
  -- the sorted literals are related
  obtain ⟨S1, S2⟩ := sortLiterals_couple sa.asg.values sb.asg.values (fun idx => sa.asg.aLevel.get! idx.toNat)
    (fun idx => sb.asg.aLevel.get! idx.toNat) (fun idx => sa.asg.aTrail.get! idx.toNat)
    (fun idx => sb.asg.aTrail.get! idx.toNat) sa.arena.words sb.arena.words (litPos r 0) (sa.arena.size r).toNat
    R.rL R.KA
    (fun x hx => by
      rw [hasa, hasb, hR.val, ite_eq_left (R.rL_lt hx.kl), R.sL_rL hx.kl])
    (fun x hx => by
      show sb.asg.aLevel.get! (IDX (R.rL x)).toNat = sa.asg.aLevel.get! (IDX x).toNat
      rw [hasa, hasb, R.idx_rL hx.kl, hR.lvl _ (R.kρ _ hx.kl).2.1, (R.kρ _ hx.kl).2.2])
    (fun x hx => by
      show sb.asg.aTrail.get! (IDX (R.rL x)).toNat = sa.asg.aTrail.get! (IDX x).toNat
      rw [hasa, hasb, R.idx_rL hx.kl, hR.atrail _ (R.kρ _ hx.kl).2.1 (by rw [(R.kρ _ hx.kl).2.2]; exact hx.2),
        (R.kρ _ hx.kl).2.2])
    (fun j hj => by
      obtain ⟨_, hrl⟩ := h.rel r hr
      exact hrl j (by rw [← ds]; exact hj))
    (by rw [ds]; exact h2) hin (by rw [h.wB, h.wA, hR.arena.wsize])
  have hlitA : ∀ k < (sa.arena.size r).toNat, (sa.rwArena r).lit r k = (sa.rwWords r).get! (litPos r 0 + k) := by
    intro k _
    show ((sa.rwWords r).set! (4 * r.toNat + 1) 2).get! (litPos r 0 + k) = _
    rw [U32Vec.get!_set!, ite_eq_right (by simp only [litPos, base]; omega)]
  have hlitB : ∀ k < (sb.arena.size r).toNat, (sb.rwArena r).lit r k = (sb.rwWords r).get! (litPos r 0 + k) := by
    intro k _
    show ((sb.rwWords r).set! (4 * r.toNat + 1) 2).get! (litPos r 0 + k) = _
    rw [U32Vec.get!_set!, ite_eq_right (by simp only [litPos, base]; omega)]
  have hseg : ∀ k < (sa.arena.size r).toNat, (sb.rwArena r).lit r k = R.rL ((sa.rwArena r).lit r k) ∧
      R.KA ((sa.rwArena r).lit r k) := by
    intro k hk
    rw [hlitA k hk, hlitB k (by rw [hsab]; exact hk)]
    unfold rwWords; rw [hsab]
    exact S1 k hk
  have hsa2 : 2 ≤ (sa.arena.size r).toNat := by rw [ds]; exact h2
  obtain ⟨g0, gK0⟩ := hseg 0 (by omega)
  obtain ⟨g1, gK1⟩ := hseg 1 (by omega)
  have hW0 : WRen R (sa.rwS r) (sb.rwS r) := h.wren.congr (by simp only [rwS]) (by simp only [rwS])
  have hW1 : WRen R (sa.rewatchClause r) (sb.rewatchClause r) := by
    rw [rewatchClause_eq sa, rewatchClause_eq sb, g0, g1]; exact (hW0.push gK0 gK1 hr31).push gK1 gK0 hr31
  have hsz' : ∀ r' ∈ a.arena.chain 0 a.arena.sizeWards, sb.arena.size r' = sa.arena.size r' := fun r' hr' => by
    rw [(h.hdB r' hr').2, (h.hdA r' hr').2, (hR.arena.cl r' hr').2.2.1]
  -- words of the other clauses are unchanged
  have hoth : ∀ r' ∈ a.arena.chain 0 a.arena.sizeWards, r' ≠ r → ∀ j, 4 * r'.toNat ≤ j →
      j < 4 * r'.toNat + 3 + (a.arena.size r').toNat →
      (sa.rwArena r).words.get! j = sa.arena.words.get! j ∧ (sb.rwArena r).words.get! j = sb.arena.words.get! j := by
    intro r' hr' hne j h1 h2'
    obtain ⟨k1, k2⟩ := other_pos hl hr hr' hne h1 h2'
    refine ⟨A2 j k1 (by rw [ds]; exact k2), B2 j k1 (by rw [hsab, ds]; exact k2)⟩
  refine ⟨by rw [rewatchClause_stripRW]; exact h.stA, by rw [rewatchClause_stripRW]; exact h.stB,
    by rw [rewatchClause_arena, A1]; exact h.wA, by rw [rewatchClause_arena, B1]; exact h.wB,
    fun r' hr' => ?_, fun r' hr' => ?_, fun r' hr' => ?_, hW1⟩
  · rw [rewatchClause_arena]
    by_cases e : r' = r
    · subst e; rw [A3, A4]; exact h.hdA r' hr'
    · obtain ⟨x0, x1⟩ := h.hdA r' hr'
      have q0 := (hoth r' hr' e (4 * r'.toNat) (Nat.le_refl _) (by omega)).1
      have q2 := (hoth r' hr' e (4 * r'.toNat + 2) (by omega) (by omega)).1
      exact ⟨by show (sa.rwArena r).words.get! (4 * r'.toNat) = _; rw [q0]; exact x0,
        by show (sa.rwArena r).words.get! (4 * r'.toNat + 2) = _; rw [q2]; exact x1⟩
  · rw [rewatchClause_arena]
    by_cases e : r' = r
    · subst e; rw [B3, B4]; exact h.hdB r' hr'
    · obtain ⟨x0, x1⟩ := h.hdB r' hr'
      have q0 := (hoth r' hr' e (4 * r'.toNat) (Nat.le_refl _) (by omega)).2
      have q2 := (hoth r' hr' e (4 * r'.toNat + 2) (by omega) (by omega)).2
      exact ⟨by show (sb.rwArena r).words.get! (4 * r'.toNat) = _; rw [q0]; exact x0,
        by show (sb.rwArena r).words.get! (4 * r'.toNat + 2) = _; rw [q2]; exact x1⟩
  · rw [rewatchClause_arena, rewatchClause_arena]
    by_cases e : r' = r
    · subst e
      refine ⟨by rw [A5, B5], fun i hi => hseg i (by rw [ds]; exact hi)⟩
    · obtain ⟨x1, x2⟩ := h.rel r' hr'
      have q1 := hoth r' hr' e (4 * r'.toNat + 1) (by omega) (by omega)
      have hs1 : (sb.rwArena r).searched r' = (sa.rwArena r).searched r' := by
        show (sb.rwArena r).words.get! (4 * r'.toNat + 1) = (sa.rwArena r).words.get! (4 * r'.toNat + 1)
        rw [q1.1, q1.2]; exact x1
      refine ⟨hs1, fun i hi => ?_⟩
      have qi := hoth r' hr' e (4 * r'.toNat + 3 + i) (by omega) (by omega)
      show (sb.rwArena r).words.get! (4 * r'.toNat + 3 + i) = R.rL ((sa.rwArena r).words.get! (4 * r'.toNat + 3 + i)) ∧
        R.KA ((sa.rwArena r).words.get! (4 * r'.toNat + 3 + i))
      rw [qi.1, qi.2]; exact x2 i hi


theorem stripRen_of_stripRW {x y : Solver} (h : stripRW x = stripRW y) : stripRen x = stripRen y := by
  have e : ∀ z : Solver, stripRen z = stripRen (stripRW z) := fun _ => rfl
  rw [e x, e y, h]

theorem RWC.fold {R : RenMap} {a b : Solver} (hR : Ren R a b) (hl : a.arena.Layout)
    (h2 : ∀ r ∈ a.arena.chain 0 a.arena.sizeWards, 2 ≤ (a.arena.size r).toNat) :
    ∀ (M : List Ref) (sa sb : Solver), (∀ r ∈ M, r ∈ a.arena.chain 0 a.arena.sizeWards) → RWC R a b sa sb →
      RWC R a b (M.foldl rewatchClause sa) (M.foldl rewatchClause sb) := by
  intro M
  induction M with
  | nil => intro sa sb _ h; exact h
  | cons r M ih =>
    intro sa sb hM h
    have hr := hM r (by simp)
    rw [List.foldl_cons, List.foldl_cons]
    exact ih (sa.rewatchClause r) (sb.rewatchClause r) (fun x hx => hM x (by simp [hx])) (h.step hR hl hr (h2 r hr))

theorem Ren.layout {R : RenMap} {a b : Solver} (hR : Ren R a b) (hl : a.arena.Layout)
    (hshr : ∀ r ∈ a.refsL, a.arena.shrunken r = false) : b.arena.Layout := by
  have hsw : b.arena.sizeWards = a.arena.sizeWards := by unfold Arena.sizeWards; rw [hR.arena.wsize]
  refine ⟨?_, by rw [hR.arena.wsize, hsw]; exact hl.mult4, by rw [hsw]; exact hl.bound⟩
  rw [hR.arena.chain]
  apply layoutFrom_congr hsw.symm _ 0 _ hl.chain
  intro x hx
  have hsb : b.arena.shrunken x = false := by
    unfold Arena.shrunken; rw [flag_eq_of_word0 (hR.arena.cl x hx).1]; exact hshr x hx
  exact ⟨by rw [ext_of_not_shrunken _ _ (hshr x hx), ext_of_not_shrunken _ _ hsb, (hR.arena.cl x hx).2.2.1],
    fun _ => termOK_of_not_shrunken _ _ hsb⟩

/-- Rewatching all clauses preserves the renaming. -/
theorem rewatch_ren {R : RenMap} {a b : Solver} (hR : Ren R a b) (hl : a.arena.Layout)
    (hshr : ∀ r ∈ a.arena.chain 0 a.arena.sizeWards, a.arena.shrunken r = false)
    (h2 : ∀ r ∈ a.arena.chain 0 a.arena.sizeWards, 2 ≤ (a.arena.size r).toNat)
    (hwa : ∀ l, WordsOK (a.watchesOf l).data.toList) (hwsa : 2 * R.n ≤ a.watches.size) :
    Ren R (a.rewatchClauses 0) (b.rewatchClauses 0) := by
  have hC : b.arena.chain 0 b.arena.sizeWards = a.arena.chain 0 a.arena.sizeWards := hR.arena.chain
  rw [rewatchClauses_eq (layoutFrom_iff.mp hl.chain), rewatchClauses_eq (layoutFrom_iff.mp (hR.layout hl hshr).chain)]
  rw [hC]
  have h0 : RWC R a b a b := ⟨rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩,
    fun r hr => ⟨(hR.arena.cl r hr).2.1, fun i hi => ⟨(hR.arena.cl r hr).2.2.2 i hi, hR.arena.kept r hr i hi⟩⟩,
    ⟨hR.ent, hR.entK, hR.words, hwa, hR.wsz, hwsa, hR.entA⟩⟩
  have hF := RWC.fold hR hl h2 _ a b (fun r hr => hr) h0
  generalize (a.arena.chain 0 a.arena.sizeWards).foldl rewatchClause a = a' at hF
  generalize (a.arena.chain 0 a.arena.sizeWards).foldl rewatchClause b = b' at hF
  obtain ⟨stA, stB, wA, wB, hdA, hdB, rel, wren⟩ := hF
  have ea := stripRW_asg stA
  have eb := stripRW_asg stB
  have ef : a'.flags = a.flags := by have := congrArg Solver.flags stA; exact this
  have efb : b'.flags = b.flags := by have := congrArg Solver.flags stB; exact this
  have ev : a'.vars = a.vars := by have := congrArg Solver.vars stA; exact this
  have evb : b'.vars = b.vars := by have := congrArg Solver.vars stB; exact this
  have efd : a'.frameDecision = a.frameDecision := by have := congrArg Solver.frameDecision stA; exact this
  have efdb : b'.frameDecision = b.frameDecision := by have := congrArg Solver.frameDecision stB; exact this
  have hswA : a'.arena.sizeWards = a.arena.sizeWards := by unfold Arena.sizeWards; rw [wA]
  have hswB : b'.arena.sizeWards = a.arena.sizeWards := by unfold Arena.sizeWards; rw [wB, hR.arena.wsize]
  have hshA : ∀ r ∈ a.arena.chain 0 a.arena.sizeWards, a'.arena.shrunken r = false := by
    intro r hr; unfold Arena.shrunken; rw [flag_eq_of_word0 (hdA r hr).1]; exact hshr r hr
  have hshB : ∀ r ∈ a.arena.chain 0 a.arena.sizeWards, b.arena.shrunken r = false := by
    intro r hr; unfold Arena.shrunken; rw [flag_eq_of_word0 (hR.arena.cl r hr).1]; exact hshr r hr
  have hchA : a'.arena.chain 0 a'.arena.sizeWards = a.arena.chain 0 a.arena.sizeWards := by
    rw [hswA]; exact (chain_congr' hswA.symm _ 0 (fun x hx => ⟨(hdA x hx).2.symm, hshr x hx, hshA x hx⟩)).symm
  have hswb : b'.arena.sizeWards = b.arena.sizeWards := by unfold Arena.sizeWards; rw [wB]
  have hshB' : ∀ r ∈ a.arena.chain 0 a.arena.sizeWards, b'.arena.shrunken r = false := by
    intro r hr; unfold Arena.shrunken; rw [flag_eq_of_word0 (hdB r hr).1]; exact hshB r hr
  have hchB : b'.arena.chain 0 b'.arena.sizeWards = a.arena.chain 0 a.arena.sizeWards := by
    have := chain_congr' hswb.symm b.arena.sizeWards 0 (fun x hx => by
      rw [hC] at hx; exact ⟨(hdB x hx).2.symm, hshB x hx, hshB' x hx⟩)
    rw [hswb, ← this, hC]
  have htr : a'.trailL = a.trailL := by simp [trailL, ea]
  have htrb : b'.trailL = b.trailL := by simp [trailL, eb]
  refine ⟨(stripRen_of_stripRW stB).trans (hR.strip.trans (stripRen_of_stripRW stA).symm),
    by rw [ev, evb]; exact hR.vars, fun y => by rw [ea, eb]; exact hR.val y, fun v hv => by rw [ea, eb]; exact hR.lvl v hv,
    fun v hv => by rw [ea, eb]; exact hR.atrail v hv, fun v hv => by rw [ea, eb]; exact hR.bits v hv,
    fun v => by rw [ea, eb]; exact hR.bitsF v,
    fun v hv => by rw [ea, eb]; exact hR.reason v hv, by rw [htr, htrb]; exact hR.trail,
    by rw [htr]; exact hR.trailK, by rw [eb]; exact hR.asz, by rw [ea, eb]; exact hR.unassigned,
    by rw [ea, eb]; exact hR.unflushed, ⟨by rw [wA, wB]; exact hR.arena.wsize, by rw [hchA, hchB],
      fun r hr => ?_, fun r hr i hi => ?_⟩, wren.ent, wren.entK, wren.wordsB, wren.wszB,
    fun v hv => by rw [ef, efb]; exact hR.flags v hv, by rw [efb]; exact hR.fsize,
    fun v hv => by rw [efb]; exact hR.fhi v hv, fun j hj => by rw [eb]; exact hR.vz j hj,
    fun v hv => by rw [efb]; exact hR.ahi v hv, wren.entA,
    fun L h0 hL hk => by rw [efd] at hL hk ⊢; rw [efdb]; exact hR.fdec L h0 hL hk, by rw [eb]; exact hR.tsz⟩
  · rw [hchA] at hr
    obtain ⟨c1, c2, c3, _⟩ := hR.arena.cl r hr
    obtain ⟨r1, r2⟩ := rel r hr
    refine ⟨by rw [(hdB r hr).1, (hdA r hr).1, c1], r1, by rw [(hdB r hr).2, (hdA r hr).2, c3],
      fun i hi => (r2 i (by rw [(hdA r hr).2] at hi; exact hi)).1⟩
  · rw [hchA] at hr
    exact (rel r hr).2 i (by rw [(hdA r hr).2] at hi; exact hi) |>.2

end Solver
end LeanKissat
