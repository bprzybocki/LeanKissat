import LeanKissat.Proofs.KittenQueue

/-!
# Kitten proofs: backtracking
-/

namespace LeanKissat
namespace Kitten

/-! ### Unassigning a literal -/

theorem unassign_eq (k : Kitten) (lit : UInt32) :
    k.unassign lit = { k with
      values := (k.values.set! lit.toNat 0).set! (lit ^^^ 1).toNat 0
      unassigned := k.unassigned + 1
      qsearch := if k.lstamp[(lit / 2).toNat]! > k.lstamp[k.qsearch.toNat]! then lit / 2 else k.qsearch } := by
  unfold unassign updateSearch
  dsimp only
  split <;> rfl

theorem get_out (V : Array Int8) {x : Nat} (h : ¬ x < V.size) : V[x]! = 0 := by
  rw [getElem!_neg V x h]; rfl

theorem unassign_vals_get (V : Array Int8) (a : Nat) (x : Nat) :
    ((V.set! a 0).set! (a ^^^ 1) 0)[x]! = if x / 2 = a / 2 then 0 else V[x]! := by
  rw [gs, gs]
  simp only [Array.size_set!]
  by_cases e : x / 2 = a / 2
  · rw [ite_eq_left e]
    rcases same_var e with e' | e'
    · subst e'
      have hne : x ^^^ 1 ≠ x := xor_one_ne x
      rw [ite_eq_right (fun h => hne h.1)]
      split
      · rfl
      · rename_i h; exact get_out V (fun h' => h ⟨rfl, h'⟩)
    · subst e'
      split
      · rfl
      · rename_i h
        rw [ite_eq_right (fun h' => xor_one_ne a h'.1.symm)]
        exact get_out V (fun h' => h ⟨rfl, h'⟩)
  · rw [ite_eq_right e]
    have h1 : a ^^^ 1 ≠ x := fun e' => e (by rw [← e', xor_one_div])
    have h2 : a ≠ x := fun e' => e (by rw [e'])
    rw [ite_eq_right (fun h => h1 h.1), ite_eq_right (fun h => h2 h.1)]

theorem countU_le (V : Array Int8) (n : Nat) : countU V n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ m ih => simp only [countU]; split <;> omega

theorem countU_change (V V' : Array Int8) (w : Nat) :
    ∀ n, (∀ v, v < n → v ≠ w → V'[2 * v]! = V[2 * v]!) → V[2 * w]! ≠ 0 → V'[2 * w]! = 0 →
      countU V' n = countU V n + if w < n then 1 else 0 := by
  intro n
  induction n with
  | zero => intro _ _ _; simp [countU]
  | succ m ih =>
    intro hf h1 h2
    simp only [countU]
    rw [ih (fun v hv hne => hf v (by omega) hne) h1 h2]
    by_cases e : m = w
    · subst e
      have a1 : ¬ (m < m) := Nat.lt_irrefl m
      have a2 : m < m + 1 := Nat.lt_succ_self m
      simp only [a1, a2, h2, h1, ↓reduceIte]
    · rw [hf m (by omega) e]
      have : (w < m + 1) = (w < m) := propext ⟨fun h => by omega, fun h => by omega⟩
      simp only [this]
      omega

theorem zeros_unassign (a : Array Int8) (x : Nat) (hx : x < a.size) (hx1 : x ^^^ 1 < a.size)
    (h0 : a[x]! ≠ 0) (h1 : a[x ^^^ 1]! ≠ 0) :
    zeros ((a.set! x 0).set! (x ^^^ 1) 0) = zeros a + 2 := by
  have e1 := zeros_set a x 0 hx
  have e2 := zeros_set (a.set! x 0) (x ^^^ 1) 0 (by simp; omega)
  rw [gs_ne a 0 (xor_one_ne x).symm] at e2
  rw [ite_eq_right h0, ite_eq_left rfl] at e1
  rw [ite_eq_right h1, ite_eq_left rfl] at e2
  omega

/-- `unassign` keeps the queue invariant. -/
theorem QOK.unassign {k : Kitten} (h : QOK k) (hev : k.lits % 2 = 0) {lit : UInt32}
    (hl : lit.toNat < k.lits) :
    QOK (k.unassign lit) := by
  rw [unassign_eq]
  obtain ⟨Q, hL, hS⟩ := h
  refine ⟨Q, hL, hS.inc, hS.lt, fun hQ => ?_⟩
  obtain ⟨s1, s2⟩ := hS.search hQ
  have hidx : lit / 2 ∈ Q := (hL.mem _).mpr (by rw [toNat_div_two]; omega)
  have gV : ∀ x : UInt32, ((k.values.set! lit.toNat 0).set! (lit ^^^ 1).toNat 0)[2 * x.toNat]! =
      if x = lit / 2 then 0 else k.values[2 * x.toNat]! := fun x => by
    rw [toNat_xor_one, unassign_vals_get]
    have : 2 * x.toNat / 2 = x.toNat := by omega
    rw [this]
    by_cases e : x = lit / 2
    · rw [ite_eq_left (by rw [e, toNat_div_two]), ite_eq_left e]
    · rw [ite_eq_right (fun e' => e (UInt32.toNat_inj.mp (by rw [e', toNat_div_two]))), ite_eq_right e]
  split
  · rename_i hgt
    refine ⟨hidx, fun x hx hlt => ?_⟩
    rw [gV]
    have hne : x ≠ lit / 2 := fun e => by rw [e] at hlt; exact UInt64.lt_irrefl _ hlt
    rw [ite_eq_right hne]
    exact s2 x hx (UInt64.lt_trans hgt hlt)
  · rename_i hle
    refine ⟨s1, fun x hx hlt => ?_⟩
    rw [gV]
    have hne : x ≠ lit / 2 := fun e => by
      rw [e] at hlt; exact hle hlt
    rw [ite_eq_right hne]
    exact s2 x hx hlt

/-! ### The loop of `backtrack` -/

/-- The variable of literal `x` is on the trail `T` at a position `≥ n`. -/
def Popped (T : Array UInt32) (n x : Nat) : Prop :=
  ∃ i, n ≤ i ∧ i < T.size ∧ T[i]!.toNat / 2 = x / 2

/-- The facts about the trail of `k0` that `backtrack` to `jump` needs. -/
structure BFacts (k0 : Kitten) (jump : UInt32) : Prop where
  lit : ∀ i, i < k0.trail.size → k0.trail[i]!.toNat < k0.lits ∧ k0.values[k0.trail[i]!.toNat]! = 1
  nodup : ∀ i j, i < k0.trail.size → j < k0.trail.size → i ≠ j →
    k0.trail[i]!.toNat / 2 ≠ k0.trail[j]!.toNat / 2
  sorted : ∀ i j, i ≤ j → j < k0.trail.size →
    k0.levels[k0.trail[i]!.toNat / 2]! ≤ k0.levels[k0.trail[j]!.toNat / 2]!
  jump : jump = 0 ∨ ∃ q, q < k0.trail.size ∧ k0.levels[k0.trail[q]!.toNat / 2]! = jump
  vals : ValsP k0.values k0.lits
  even : k0.lits % 2 = 0
  lits : k0.lits ≤ 2 ^ 32
  size : k0.lits ≤ k0.values.size

/-- The state of the loop of `backtrack`: the trail `T` is a prefix of the trail of `k0`, the
  popped literals are above `jump` and unassigned. -/
structure BI (k0 : Kitten) (jump : UInt32) (T : Array UInt32) (V : Array Int8) (u s : UInt32) :
    Prop where
  le : T.size ≤ k0.trail.size
  pre : ∀ i, i < T.size → T[i]! = k0.trail[i]!
  above : ∀ i, T.size ≤ i → i < k0.trail.size → jump < k0.levels[k0.trail[i]!.toNat / 2]!
  popped : ∀ x, Popped k0.trail T.size x → V[x]! = 0
  kept : ∀ x, ¬ Popped k0.trail T.size x → V[x]! = k0.values[x]!
  size : V.size = k0.values.size
  counter : k0.unassigned.toNat = countU k0.values (k0.lits / 2) → u.toNat = countU V (k0.lits / 2)
  qok : QOK k0 → QOK { k0 with trail := T, values := V, unassigned := u, qsearch := s }
  zeros : 2 * T.size + zeros V = 2 * k0.trail.size + zeros k0.values

theorem BI.init (k0 : Kitten) (jump : UInt32) :
    BI k0 jump k0.trail k0.values k0.unassigned k0.qsearch :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun i h1 h2 => absurd h2 (by omega),
    fun _ ⟨i, h1, h2, _⟩ => absurd h2 (by omega), fun _ _ => rfl, rfl, id, id, rfl⟩

theorem backtrackLoop_spec (k0 : Kitten) (jump : UInt32) (hF : BFacts k0 jump) :
    ∀ n (T : Array UInt32) (V : Array Int8) (u s : UInt32), T.size = n → BI k0 jump T V u s →
    ∃ (T' : Array UInt32) (V' : Array Int8) (u' s' : UInt32),
      ({ k0 with trail := T, values := V, unassigned := u, qsearch := s } : Kitten).backtrackLoop jump =
        { k0 with trail := T', values := V', unassigned := u', qsearch := s' } ∧
      BI k0 jump T' V' u' s' ∧
      (T'.size = 0 ∨ k0.levels[T'[T'.size - 1]!.toNat / 2]! = jump) := by
  intro n
  induction n with
  | zero =>
    intro T V u s hn hb
    refine ⟨T, V, u, s, ?_, hb, Or.inl hn⟩
    rw [backtrackLoop]
    exact dite_eq_right (fun h => absurd h (by show ¬ 0 < T.size; omega))
  | succ n ih =>
    intro T V u s hn hb
    rw [backtrackLoop]
    rw [dite_eq_left (show 0 < T.size by omega)]
    dsimp only
    generalize hl : T[T.size - 1] = lit
    have elit : lit = k0.trail[n]! := by
      rw [← hl, ← hb.pre n (by omega), getElem!_pos T n (by omega)]
      simp only [hn, Nat.add_sub_cancel]
    by_cases hj : (k0.levels[(lit / 2).toNat]! == jump) = true
    · refine ⟨T, V, u, s, ite_eq_left hj, hb, Or.inr ?_⟩
      rw [hn, Nat.add_sub_cancel, hb.pre n (by omega), ← elit, ← toNat_div_two]
      simpa using hj
    · rw [ite_eq_right hj, unassign_eq]
      have hj' : k0.levels[lit.toNat / 2]! ≠ jump := by
        rw [← toNat_div_two]; intro e; exact hj (beq_iff_eq.mpr e)
      have hnT : n < k0.trail.size := by have := hb.le; omega
      obtain ⟨hlt, hv1⟩ := hF.lit n hnT
      rw [← elit] at hlt hv1
      have hev := hF.even
      have hlv := hF.size
      have hs := hb.size
      have hl1 : lit.toNat ^^^ 1 < k0.lits := xor_one_lt hev hlt
      -- the variable of `lit` is not popped yet
      have hnp : ∀ x, x / 2 = lit.toNat / 2 → ¬ Popped k0.trail (n + 1) x := by
        intro x hx ⟨i, h1, h2, h3⟩
        exact hF.nodup i n h2 hnT (by omega) (by rw [h3, hx, elit])
      have hV : V[lit.toNat]! = 1 := by rw [hb.kept _ (hn ▸ hnp _ rfl), hv1]
      have hV1 : V[lit.toNat ^^^ 1]! = -1 := by
        rw [hb.kept _ (hn ▸ hnp _ (xor_one_div _)), hF.vals.neg, hv1]
      have gV : ∀ x, ((V.set! lit.toNat 0).set! (lit ^^^ 1).toNat 0)[x]! =
          if x / 2 = lit.toNat / 2 then 0 else V[x]! := fun x => by
        rw [toNat_xor_one]; exact unassign_vals_get V lit.toNat x
      have hPop : ∀ x, Popped k0.trail n x ↔ x / 2 = lit.toNat / 2 ∨ Popped k0.trail (n + 1) x := by
        intro x
        constructor
        · intro ⟨i, h1, h2, h3⟩
          by_cases e : i = n
          · subst e; left; rw [← h3, elit]
          · right; exact ⟨i, by omega, h2, h3⟩
        · intro h
          rcases h with h | ⟨i, h1, h2, h3⟩
          · exact ⟨n, Nat.le_refl _, hnT, by rw [h, elit]⟩
          · exact ⟨i, by omega, h2, h3⟩
      have hpn : T.pop.size = n := by simp only [Array.size_pop]; omega
      have hBI : BI k0 jump T.pop ((V.set! lit.toNat 0).set! (lit ^^^ 1).toNat 0) (u + 1)
          (if k0.lstamp[(lit / 2).toNat]! > k0.lstamp[s.toNat]! then lit / 2 else s) := by
       refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
       · intro i hi
         rw [gpop T (by omega)]; exact hb.pre i (by omega)
       · intro i h1 h2
         by_cases e : i = n
         · rw [e]
           rcases hF.jump with h0 | ⟨q, hq, hql⟩
           · subst h0
             rw [← elit]
             exact UInt32.lt_iff_toNat_lt.mpr (by
               have : (k0.levels[lit.toNat / 2]!).toNat ≠ 0 := fun e' =>
                 hj' (UInt32.toNat_inj.mp (by rw [e']; rfl))
               simp only [UInt32.toNat_zero]; omega)
           · have hqn : q ≤ T.pop.size := by
               rw [hpn]
               exact Classical.byContradiction fun hq' => by
                 have := hb.above q (by omega) hq
                 rw [hql] at this; exact UInt32.lt_irrefl _ this
             have hso := hF.sorted q T.pop.size (by omega) (by omega)
             rw [hql, hpn, ← elit] at hso
             rw [← elit]
             exact UInt32.lt_of_le_of_ne hso (Ne.symm hj')
         · exact hb.above i (by omega) h2
       · intro x hx
         rw [gV]
         rw [hpn] at hx
         rcases (hPop x).mp hx with h | h
         · rw [ite_eq_left h]
         · split
           · rfl
           · exact hb.popped x (hn ▸ h)
       · intro x hx
         rw [gV]
         rw [hpn] at hx
         have h1 : ¬ x / 2 = lit.toNat / 2 := fun h => hx ((hPop x).mpr (Or.inl h))
         rw [ite_eq_right h1]
         exact hb.kept x (fun h => hx ((hPop x).mpr (Or.inr (hn ▸ h))))
       · simp only [Array.size_set!]; exact hs
       · intro hc
         have hw : lit.toNat / 2 < k0.lits / 2 := by omega
         have hc' := countU_change V ((V.set! lit.toNat 0).set! (lit ^^^ 1).toNat 0) (lit.toNat / 2)
           (k0.lits / 2) (fun v _ hne => by
             rw [gV, ite_eq_right (show ¬ 2 * v / 2 = lit.toNat / 2 by omega)])
           (by
             rw [hb.kept _ (hn ▸ hnp _ (by omega))]
             exact (hF.vals.var hev (by rw [hv1]; decide)).2)
           (by rw [gV, ite_eq_left (by omega)])
         rw [ite_eq_left hw] at hc'
         have hle := countU_le ((V.set! lit.toNat 0).set! (lit ^^^ 1).toNat 0) (k0.lits / 2)
         have hlp := hF.lits
         have hu := hb.counter hc
         rw [UInt32.toNat_add, hu]
         simp only [UInt32.reduceToNat]
         omega
       · intro hq
         have := QOK.unassign (hb.qok hq) hev (lit := lit) hlt
         rw [unassign_eq] at this
         exact this
       · have hz := zeros_unassign V lit.toNat (by omega) (by omega)
           (by rw [hV]; decide) (by rw [hV1]; decide)
         rw [← toNat_xor_one] at hz
         rw [hz, hpn]
         have := hb.zeros
         omega
      obtain ⟨T', V', u', s', e, hb', hend⟩ := ih T.pop ((V.set! lit.toNat 0).set! (lit ^^^ 1).toNat 0)
        (u + 1) (if k0.lstamp[(lit / 2).toNat]! > k0.lstamp[s.toNat]! then lit / 2 else s)
        (by simp only [Array.size_pop]; omega) hBI
      exact ⟨T', V', u', s', e, hb', hend⟩
/-! ### `backtrack` -/

theorem BFacts.congr {k k' : Kitten} {jump : UInt32} (h : BFacts k jump) (hT : k'.trail = k.trail)
    (hV : k'.values = k.values) (hL : k'.levels = k.levels) (hl : k'.lits = k.lits) :
    BFacts k' jump :=
  ⟨by rw [hT, hV, hl]; exact h.lit, by rw [hT]; exact h.nodup, by rw [hT, hL]; exact h.sorted,
    by rw [hT, hL]; exact h.jump, by rw [hV, hl]; exact h.vals, by rw [hl]; exact h.even,
    by rw [hl]; exact h.lits, by rw [hV, hl]; exact h.size⟩

theorem KT.bfacts {k : Kitten} (h : KS k) (hkt : KT k) {jump : UInt32}
    (hj : jump = 0 ∨ ∃ q, q < k.trail.size ∧ k.levels[k.trail[q]!.toNat / 2]! = jump) :
    BFacts k jump :=
  ⟨fun i hi => ⟨(hkt.trail_lit i hi).1, hkt.trail_true i hi⟩, hkt.trail_nodup, hkt.sorted, hj,
    h.vals, by rw [h.lits_eq]; omega, h.lits_le_pow, by rw [h.values_size]; exact h.lits_le⟩

/-- A variable on the kept part of the trail is not popped. -/
theorem BI.not_popped {k0 : Kitten} {jump : UInt32} {T : Array UInt32} {V : Array Int8} {u s : UInt32}
    (hF : BFacts k0 jump) (hb : BI k0 jump T V u s) {i x : Nat} (hi : i < T.size)
    (hx : x / 2 = k0.trail[i]!.toNat / 2) : ¬ Popped k0.trail T.size x := by
  intro ⟨m, h1, h2, h3⟩
  exact hF.nodup i m (by have := hb.le; omega) h2 (by omega) (by rw [h3, hx])

/-- A literal that is false and assigned at a level `≤ jump` is not popped. -/
theorem BI.not_popped_level {k0 : Kitten} {jump : UInt32} {T : Array UInt32} {V : Array Int8}
    {u s : UInt32} (hb : BI k0 jump T V u s) {x : Nat}
    (hx : k0.levels[x / 2]! ≤ jump) : ¬ Popped k0.trail T.size x := by
  intro ⟨m, h1, h2, h3⟩
  have := hb.above m h1 h2
  rw [h3] at this
  exact UInt32.lt_irrefl _ (UInt32.lt_of_lt_of_le this hx)

theorem backtrack_spec (k : Kitten) (jump : UInt32) (hF : BFacts k jump) :
    ∃ (T' : Array UInt32) (V' : Array Int8) (u' s' : UInt32),
      k.backtrack jump = { k with
        trail := T'
        values := V'
        unassigned := u'
        qsearch := s'
        propagated := UInt32.ofNat T'.size
        level := jump } ∧
      BI k jump T' V' u' s' ∧ (∀ i, i < T'.size → k.levels[T'[i]!.toNat / 2]! ≤ jump) := by
  obtain ⟨T', V', u', s', e, hb, hend⟩ :=
    backtrackLoop_spec k jump hF k.trail.size k.trail k.values k.unassigned k.qsearch rfl (BI.init k jump)
  have e' : k.backtrackLoop jump =
      { k with trail := T', values := V', unassigned := u', qsearch := s' } := e
  refine ⟨T', V', u', s', ?_, hb, ?_⟩
  · unfold backtrack; rw [e']
  · intro i hi
    rcases hend with h0 | hl
    · omega
    · rw [hb.pre i hi]
      have := hF.sorted i (T'.size - 1) (by omega) (by have := hb.le; omega)
      rw [← hb.pre (T'.size - 1) (by omega), hl] at this
      exact this

theorem BI.vals {k0 : Kitten} {jump : UInt32} {T : Array UInt32} {V : Array Int8} {u s : UInt32}
    (hF : BFacts k0 jump) (hb : BI k0 jump T V u s) : ValsP V k0.lits := by
  have gp : ∀ x, Popped k0.trail T.size (x ^^^ 1) ↔ Popped k0.trail T.size x := fun x => by
    unfold Popped; rw [xor_one_div]
  refine ⟨fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · by_cases hp : Popped k0.trail T.size x
    · exact Or.inl (hb.popped x hp)
    · rw [hb.kept x hp]; exact hF.vals.vals x
  · by_cases hp : Popped k0.trail T.size x
    · rw [hb.popped x hp, hb.popped _ ((gp x).mpr hp)]; rfl
    · rw [hb.kept x hp, hb.kept _ (fun h => hp ((gp x).mp h))]; exact hF.vals.neg x
  · by_cases hp : Popped k0.trail T.size x
    · exact hb.popped x hp
    · rw [hb.kept x hp]; exact hF.vals.inactive x hx

theorem KS.backtrack {k : Kitten} (h : KS k) {jump : UInt32} (hF : BFacts k jump) :
    KS (k.backtrack jump) := by
  obtain ⟨T', V', u', s', e, hb, _⟩ := backtrack_spec k jump hF
  rw [e]
  have hT := h.trail_lt_pow
  refine { h with
    values_size := ?_
    vals := ?_
    propagated := ?_
    trail_lt := ?_
    trail_bound := ?_ }
  · show V'.size = k.size; rw [hb.size]; exact h.values_size
  · show ValsP V' k.lits; exact hb.vals hF
  · show (UInt32.ofNat T'.size).toNat ≤ T'.size
    have := hb.le; rw [toNat_ofNat_lt (by omega)]; exact Nat.le_refl _
  · intro i (hi : i < T'.size)
    show T'[i]!.toNat < k.lits
    rw [hb.pre i hi]; exact h.trail_lt i (by have := hb.le; omega)
  · show 2 * T'.size + zeros V' ≤ k.size
    rw [hb.zeros]; exact h.trail_bound

theorem RootOK.backtrack {k : Kitten} {jump : UInt32} {T' : Array UInt32} {V' : Array Int8}
    {u' s' : UInt32} (hb : BI k jump T' V' u' s') {v : Nat} (h : RootOK k v)
    (hp : ¬ Popped k.trail T'.size (2 * v)) :
    RootOK { k with
      trail := T'
      values := V'
      unassigned := u'
      qsearch := s'
      propagated := UInt32.ofNat T'.size
      level := jump } v := by
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨a, b, c, d, ?_⟩
  show V'[clit k.klauses k.reasons[v]!.toNat 0]! = 1
  rw [hb.kept _ (by unfold Popped at hp ⊢; rw [d]; rw [show 2 * v / 2 = v by omega] at hp; exact hp)]
  exact e

theorem KT.backtrack {k : Kitten} (h : KS k) (hkt : KT k) {jump : UInt32} (hF : BFacts k jump)
    (hjl : jump ≤ k.level) : KT (k.backtrack jump) := by
  obtain ⟨T', V', u', s', e, hb, hlev⟩ := backtrack_spec k jump hF
  rw [e]
  have hT := h.trail_lt_pow
  have hle := hb.le
  have hev := hF.even
  have keepT : ∀ i, i < T'.size → V'[T'[i]!.toNat]! = k.values[k.trail[i]!.toNat]! := fun i hi => by
    rw [hb.pre i hi]; exact hb.kept _ (hb.not_popped hF hi rfl)
  have notP : ∀ v, V'[2 * v]! ≠ 0 → ¬ Popped k.trail T'.size (2 * v) := fun v hv hp =>
    hv (hb.popped _ hp)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i (hi : i < T'.size)
    show T'[i]!.toNat < k.lits ∧ V'[T'[i]!.toNat]! ≠ 0
    rw [keepT i hi, hb.pre i hi]; exact hkt.trail_lit i (by omega)
  · intro i j (hi : i < T'.size) (hj : j < T'.size) hij
    show T'[i]!.toNat / 2 ≠ T'[j]!.toNat / 2
    rw [hb.pre i hi, hb.pre j hj]; exact hkt.trail_nodup i j (by omega) (by omega) hij
  · intro v hv hval
    have hval' : V'[2 * v]! ≠ 0 := hval
    have hp := notP v hval'
    rw [hb.kept _ hp] at hval'
    rcases hkt.assigned v hv hval' with ⟨i, hi, hiv⟩ | ⟨h0, hr⟩
    · have hiT' : i < T'.size := Classical.byContradiction fun hn =>
        hp ⟨i, by omega, hi, by rw [hiv]; omega⟩
      exact Or.inl ⟨i, hiT', by show T'[i]!.toNat / 2 = v; rw [hb.pre i hiT']; exact hiv⟩
    · exact Or.inr ⟨h0, hr.backtrack hb hp⟩
  · exact hb.counter hkt.counter
  · exact hb.qok hkt.qok
  · exact hkt.ant
  · intro i (hi : i < T'.size)
    show V'[T'[i]!.toNat]! = 1
    rw [keepT i hi]; exact hkt.trail_true i (by omega)
  · intro i (hi : i < T'.size); exact hlev i hi
  · intro i j hij (hj : j < T'.size)
    show k.levels[T'[i]!.toNat / 2]! ≤ k.levels[T'[j]!.toNat / 2]!
    rw [hb.pre i (by omega), hb.pre j hj]; exact hkt.sorted i j hij (by omega)
  · intro i hi1 (hi2 : i < T'.size)
    have : (UInt32.ofNat T'.size).toNat = T'.size := toNat_ofNat_lt (by omega)
    exact absurd hi2 (by show ¬ i < T'.size; rw [this] at hi1; omega)
  · intro v hv hval h0
    have hp := notP v hval
    have hval' : k.values[2 * v]! ≠ 0 := by rw [← hb.kept _ hp]; exact hval
    exact (hkt.root v hv hval' h0).backtrack hb hp
  · intro i (hi : i < T'.size) hl0
    have eTi : T'[i]! = k.trail[i]! := hb.pre i hi
    have hiT : i < k.trail.size := by omega
    have hl0' : k.levels[k.trail[i]!.toNat / 2]! ≠ 0 := by
      have : k.levels[T'[i]!.toNat / 2]! ≠ 0 := hl0
      rw [eTi] at this; exact this
    unfold ReasonOK
    dsimp only
    rw [eTi]
    rcases hkt.reason i hiT hl0' with hr | hro
    · exact Or.inl hr
    · right
      unfold ReasonOK at hro
      dsimp only at hro
      obtain ⟨r1, r2, r3⟩ := hro
      refine ⟨r1, r2, fun j hj hne => ?_⟩
      obtain ⟨q1, q2⟩ := r3 j hj hne
      have hnp : ¬ Popped k.trail T'.size
          (clit k.klauses k.reasons[k.trail[i]!.toNat / 2]!.toNat j) := by
        rcases q2 with q2 | ⟨i', hi', hi'T, hi'v⟩
        · apply hb.not_popped_level
          have := hlev i hi
          rw [eTi] at this
          exact UInt32.le_of_lt (UInt32.lt_of_lt_of_le q2 this)
        · exact hb.not_popped hF (i := i') (by omega) hi'v.symm
      refine ⟨by rw [hb.kept _ hnp]; exact q1, ?_⟩
      rcases q2 with q2 | ⟨i', hi', hi'T, hi'v⟩
      · exact Or.inl q2
      · right
        refine ⟨i', hi', by omega, ?_⟩
        rw [hb.pre i' (by omega)]; exact hi'v
  · intro i (hi : i < T'.size) hl0 hr j hj
    show k.levels[T'[j]!.toNat / 2]! < k.levels[T'[i]!.toNat / 2]!
    have e1 := hb.pre i hi
    have e2 := hb.pre j (by omega)
    rw [e1, e2]
    rw [e1] at hl0 hr
    exact hkt.decision i (by omega) hl0 hr j hj
  · intro l hl1 hl2
    have hjl' : l ≤ k.level.toNat := by
      have : jump.toNat ≤ k.level.toNat := UInt32.le_iff_toNat_le.mp hjl
      exact Nat.le_trans hl2 this
    obtain ⟨i, hi, hil⟩ := hkt.levels l hl1 hjl'
    have hiT : i < T'.size := Classical.byContradiction fun hn => by
      have := hb.above i (by omega) hi
      have := UInt32.lt_iff_toNat_lt.mp this
      have : jump.toNat ≥ l := hl2
      omega
    refine ⟨i, hiT, ?_⟩
    show (k.levels[T'[i]!.toNat / 2]!).toNat = l
    rw [hb.pre i hiT]; exact hil

end Kitten
end LeanKissat
