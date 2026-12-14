import LeanKissat.Proofs.KittenDecide

/-!
# Kitten proofs: backtracking to the root level and resetting

`completely_backtrack_to_root_level`, `reset_assumptions`, `reset_core` and
`reset_incremental` keep the structural invariant; while the arena is not exhausted they leave
the kitten at the root level with an empty trail and all variables unassigned.
-/

namespace LeanKissat
namespace Kitten

/-! ### Unassigning -/

theorem ValsP.unassign {V : Array Int8} {lits : Nat} (h : ValsP V lits) (hev : lits % 2 = 0)
    {a : Nat} (ha : a < lits) : ValsP ((V.set! a 0).set! (a ^^^ 1) 0) lits := by
  refine ⟨fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · rw [unassign_vals_get]; split
    · exact Or.inl rfl
    · exact h.vals x
  · rw [unassign_vals_get, unassign_vals_get, xor_one_div]; split
    · rfl
    · exact h.neg x
  · rw [unassign_vals_get, ite_eq_right (by omega)]; exact h.inactive x hx

theorem unassign_shape (k : Kitten) (lit : UInt32) :
    ∃ s, k.unassign lit = { k with
      values := (k.values.set! lit.toNat 0).set! (lit.toNat ^^^ 1) 0
      unassigned := k.unassigned + 1
      qsearch := s } :=
  ⟨_, by rw [unassign_eq, toNat_xor_one]⟩

/-- Unassigning an assigned literal keeps the counter of unassigned variables. -/
theorem counter_unassign {k : Kitten} (hv : ValsP k.values k.lits) (hev : k.lits % 2 = 0)
    (hlp : k.lits ≤ 2 ^ 32) (hc : k.unassigned.toNat = countU k.values (k.lits / 2))
    {lit : UInt32} (hl : lit.toNat < k.lits) (ha : k.values[lit.toNat]! ≠ 0) :
    (k.unassigned + 1).toNat =
      countU ((k.values.set! lit.toNat 0).set! (lit.toNat ^^^ 1) 0) (k.lits / 2) := by
  have hw : k.values[2 * (lit.toNat / 2)]! ≠ 0 := (hv.var hev ha).2
  have e := countU_change k.values ((k.values.set! lit.toNat 0).set! (lit.toNat ^^^ 1) 0)
    (lit.toNat / 2) (k.lits / 2)
    (fun v _ hne => by rw [unassign_vals_get, ite_eq_right (by omega)]) hw
    (by rw [unassign_vals_get, ite_eq_left (by omega)])
  rw [ite_eq_left (by omega)] at e
  have := countU_le ((k.values.set! lit.toNat 0).set! (lit.toNat ^^^ 1) 0) (k.lits / 2)
  rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat]
  omega

/-! ### The trail loop -/

/-- The trail loop unassigns the variables of the trail from position `i` on. -/
theorem cbTrail_spec (k : Kitten) (i : Nat) (hv : ValsP k.values k.lits) (hev : k.lits % 2 = 0)
    (hlp : k.lits ≤ 2 ^ 32) (ht : ∀ j, j < k.trail.size → k.trail[j]!.toNat < k.lits) :
    ∃ V u s, k.cbTrail i = { k with values := V, unassigned := u, qsearch := s } ∧
      V.size = k.values.size ∧ ValsP V k.lits ∧
      (∀ x : Nat, V[x]! ≠ 0 → V[x]! = k.values[x]!) ∧
      (∀ j, i ≤ j → j < k.trail.size → V[k.trail[j]!.toNat]! = 0) ∧
      (QOK k → QOK { k with values := V, unassigned := u, qsearch := s }) ∧
      (k.unassigned.toNat = countU k.values (k.lits / 2) →
        (∀ j, i ≤ j → j < k.trail.size → k.values[k.trail[j]!.toNat]! ≠ 0) →
        (∀ j j', i ≤ j → i ≤ j' → j < k.trail.size → j' < k.trail.size → j ≠ j' →
          k.trail[j]!.toNat / 2 ≠ k.trail[j']!.toNat / 2) →
        u.toNat = countU V (k.lits / 2)) := by
  induction hn : k.trail.size - i generalizing k i with
  | zero =>
    rw [cbTrail, ite_eq_right (by omega)]
    exact ⟨k.values, k.unassigned, k.qsearch, rfl, rfl, hv, fun _ _ => rfl,
      fun j hj hj' => absurd hj' (by omega), id, fun hc _ _ => hc⟩
  | succ n ih =>
    have hi : i < k.trail.size := by omega
    rw [cbTrail, ite_eq_left hi]
    obtain ⟨s1, e1⟩ := unassign_shape k k.trail[i]!
    have hl := ht i hi
    have hv1 := hv.unassign hev hl
    have gV1 : ∀ x : Nat, ((k.values.set! k.trail[i]!.toNat 0).set! (k.trail[i]!.toNat ^^^ 1) 0)[x]! =
        if x / 2 = k.trail[i]!.toNat / 2 then 0 else k.values[x]! := fun x => unassign_vals_get _ _ x
    obtain ⟨V, u, s, e, hs, hvV, hm, hz, hq, hc⟩ := ih
      { k with values := (k.values.set! k.trail[i]!.toNat 0).set! (k.trail[i]!.toNat ^^^ 1) 0
               unassigned := k.unassigned + 1
               qsearch := s1 } (i + 1) hv1 hev hlp ht (by dsimp only; omega)
    rw [e1, e]
    refine ⟨V, u, s, rfl, by rw [hs]; simp, hvV, fun x hx => ?_, fun j hj hj' => ?_,
      fun hq0 => hq (by rw [← e1]; exact hq0.unassign hev hl), fun hc0 ha hnd => ?_⟩
    · have := hm x hx
      dsimp only at this
      rw [gV1] at this
      by_cases e : x / 2 = k.trail[i]!.toNat / 2
      · rw [ite_eq_left e] at this; exact absurd this hx
      · rw [ite_eq_right e] at this; exact this
    · by_cases hji : j = i
      · subst hji
        by_cases h0 : V[k.trail[j]!.toNat]! = 0
        · exact h0
        · have := hm _ h0
          dsimp only at this
          rw [this, gV1, ite_eq_left rfl]
      · exact hz j (by omega) hj'
    · apply hc
      · exact counter_unassign hv hev hlp hc0 hl (ha i (Nat.le_refl _) hi)
      · intro j hj hj'
        dsimp only
        rw [gV1, ite_eq_right (hnd j i (by omega) (Nat.le_refl _) hj' hi (by omega))]
        exact ha j (by omega) hj'
      · intro j j' hj hj' h1 h2 h3
        exact hnd j j' (by omega) (by omega) h1 h2 h3

/-! ### The unit loop -/

/-- The unit loop unassigns the true unit literals from position `i` of `units` on. -/
theorem cbUnits_spec (k : Kitten) (i : Nat) (hv : ValsP k.values k.lits) (hev : k.lits % 2 = 0)
    (hlp : k.lits ≤ 2 ^ 32) (hu : ∀ j, j < k.units.size → (k.klit k.units[j]!.toNat 0).toNat < k.lits) :
    ∃ V u s, k.cbUnits i = { k with values := V, unassigned := u, qsearch := s } ∧
      V.size = k.values.size ∧ ValsP V k.lits ∧
      (∀ x : Nat, V[x]! ≠ 0 → V[x]! = k.values[x]!) ∧
      (∀ j, i ≤ j → j < k.units.size → V[(k.klit k.units[j]!.toNat 0).toNat]! ≤ 0) ∧
      (QOK k → QOK { k with values := V, unassigned := u, qsearch := s }) ∧
      (k.unassigned.toNat = countU k.values (k.lits / 2) → u.toNat = countU V (k.lits / 2)) := by
  induction hn : k.units.size - i generalizing k i with
  | zero =>
    rw [cbUnits, ite_eq_right (by omega)]
    exact ⟨k.values, k.unassigned, k.qsearch, rfl, rfl, hv, fun _ _ => rfl,
      fun j hj hj' => absurd hj' (by omega), id, id⟩
  | succ n ih =>
    have hi : i < k.units.size := by omega
    rw [cbUnits, ite_eq_left hi]
    dsimp only
    have hl := hu i hi
    by_cases hle : k.values[(k.klit k.units[i]!.toNat 0).toNat]! ≤ 0
    · rw [ite_eq_left hle]
      obtain ⟨V, u, s, e, hs, hvV, hm, hz, hq, hc⟩ := ih k (i + 1) hv hev hlp hu (by omega)
      refine ⟨V, u, s, e, hs, hvV, hm, fun j hj hj' => ?_, hq, hc⟩
      by_cases hji : j = i
      · subst hji
        by_cases h0 : V[(k.klit k.units[j]!.toNat 0).toNat]! = 0
        · rw [h0]; exact Int8.le_refl _
        · rw [hm _ h0]; exact hle
      · exact hz j (by omega) hj'
    · rw [ite_eq_right hle]
      obtain ⟨s1, e1⟩ := unassign_shape k (k.klit k.units[i]!.toNat 0)
      have hv1 := hv.unassign hev hl
      have gV1 : ∀ x : Nat, ((k.values.set! (k.klit k.units[i]!.toNat 0).toNat 0).set!
          ((k.klit k.units[i]!.toNat 0).toNat ^^^ 1) 0)[x]! =
          if x / 2 = (k.klit k.units[i]!.toNat 0).toNat / 2 then 0 else k.values[x]! :=
        fun x => unassign_vals_get _ _ x
      obtain ⟨V, u, s, e, hs, hvV, hm, hz, hq, hc⟩ := ih
        { k with values := (k.values.set! (k.klit k.units[i]!.toNat 0).toNat 0).set!
                   ((k.klit k.units[i]!.toNat 0).toNat ^^^ 1) 0
                 unassigned := k.unassigned + 1
                 qsearch := s1 } (i + 1) hv1 hev hlp hu (by dsimp only; omega)
      rw [e1, e]
      have hne : k.values[(k.klit k.units[i]!.toNat 0).toNat]! ≠ 0 := fun h0 => hle (by
        rw [h0]; exact Int8.le_refl _)
      refine ⟨V, u, s, rfl, by rw [hs]; simp, hvV, fun x hx => ?_, fun j hj hj' => ?_,
        fun hq0 => hq (by rw [← e1]; exact hq0.unassign hev hl),
        fun hc0 => hc (counter_unassign hv hev hlp hc0 hl hne)⟩
      · have := hm x hx
        dsimp only at this
        rw [gV1] at this
        by_cases e : x / 2 = (k.klit k.units[i]!.toNat 0).toNat / 2
        · rw [ite_eq_left e] at this; exact absurd this hx
        · rw [ite_eq_right e] at this; exact this
      · by_cases hji : j = i
        · subst hji
          by_cases h0 : V[(k.klit k.units[j]!.toNat 0).toNat]! = 0
          · rw [h0]; exact Int8.le_refl _
          · have := hm _ h0
            dsimp only at this
            rw [this, gV1, ite_eq_left rfl]; exact Int8.le_refl _
        · exact hz j (by omega) hj'

/-! ### `completely_backtrack_to_root_level` -/

theorem KS.units_lit {k : Kitten} (h : KS k) :
    ∀ j, j < k.units.size → (k.klit k.units[j]!.toNat 0).toNat < k.lits := fun j hj => by
  have hm : k.units[j]! ∈ k.units.toList := by
    rw [getElem!_pos k.units j hj]; exact Array.getElem_mem_toList hj
  obtain ⟨h1, h2⟩ := h.units.mem _ hm
  exact h.arena.lit_lt _ h1 0 (by omega)

/-- `completely_backtrack_to_root_level` changes the values, the counter, the search position,
  the trail, the propagated position and the level; while the arena is not exhausted all
  variables are unassigned afterwards. -/
theorem cb_spec (k : Kitten) (h : KS k) :
    ∃ V u s, k.completelyBacktrackToRootLevel = { k with
        values := V
        unassigned := u
        qsearch := s
        trail := #[]
        propagated := 0
        level := 0 } ∧
      V.size = k.values.size ∧ ValsP V k.lits ∧
      (k.outOfResources = false → KW k → (∀ x : Nat, V[x]! = 0) ∧
        QOK { k with values := V, unassigned := u, qsearch := s } ∧
        u.toNat = countU V (k.lits / 2)) := by
  have hev : k.lits % 2 = 0 := by rw [h.lits_eq]; omega
  have hlp := h.lits_le_pow
  obtain ⟨V1, u1, s1, e1, hs1, hv1, hm1, hz1, hq1, hc1⟩ :=
    cbTrail_spec k 0 h.vals hev hlp h.trail_lt
  obtain ⟨V2, u2, s2, e2, hs2, hv2, hm2, hz2, hq2, hc2⟩ :=
    cbUnits_spec ({ ({ k with values := V1, unassigned := u1, qsearch := s1 } : Kitten) with trail := #[] })
      0 hv1 hev hlp h.units_lit
  refine ⟨V2, u2, s2, ?_, by rw [hs2]; exact hs1, hv2, fun _ hkw => ⟨fun x => ?_, ?_, ?_⟩⟩
  · unfold completelyBacktrackToRootLevel
    dsimp only
    rw [e1, e2]
  · dsimp only at hm2 hz2
    refine Classical.byContradiction fun hx => ?_
    have e21 := hm2 x hx
    have hx1 : V1[x]! ≠ 0 := by rw [← e21]; exact hx
    have e10 := hm1 x hx1
    have hx0 : k.values[x]! ≠ 0 := by rw [← e10]; exact hx1
    obtain ⟨hxl, hvar⟩ := h.vals.var hev hx0
    rcases hkw.assigned (x / 2) (by omega) hvar with ⟨i, hi, ei⟩ | ⟨_, hr⟩
    · have := hz1 i (Nat.zero_le _) hi
      rcases same_var ei.symm with e | e
      · rw [e] at hx1; exact hx1 this
      · rw [e, hv1.neg, this] at hx1; exact hx1 rfl
    · obtain ⟨r1, r2, r3, r4, r5⟩ := hr
      obtain ⟨j, hj, ej⟩ := Array.getElem_of_mem r1
      have hz : V2[(k.klit k.units[j]!.toNat 0).toNat]! ≤ 0 := hz2 j (Nat.zero_le _) hj
      rw [← getElem!_pos k.units j hj] at ej
      have hkl : (k.klit k.units[j]!.toNat 0).toNat = clit k.klauses k.reasons[x / 2]!.toNat 0 := by
        rw [ej]; rfl
      rw [hkl] at hz
      have h0 : V2[clit k.klauses k.reasons[x / 2]!.toNat 0]! = 0 := by
        refine Classical.byContradiction fun hne => ?_
        have a1 := hm2 _ hne
        have a2 := hm1 _ (by rw [← a1]; exact hne)
        rw [a1, a2, r5] at hz
        exact absurd hz (by decide)
      rcases same_var (x := x) (y := clit k.klauses k.reasons[x / 2]!.toNat 0) (by omega) with e | e
      · rw [e] at hx; exact hx h0
      · rw [e, hv2.neg, h0] at hx; exact hx rfl
  · exact hq2 (hq1 hkw.qok)
  · exact hc2 (hc1 hkw.counter (fun j _ hj => (hkw.trail_lit j hj).2)
      (fun j j' _ _ h1 h2 h3 => hkw.trail_nodup j j' h1 h2 h3))

theorem zerosFrom_le (a : Array Int8) : ∀ i, zerosFrom a i ≤ a.size - i := by
  intro i
  induction hn : a.size - i generalizing i with
  | zero => rw [zerosFrom_end a (by omega)]; exact Nat.le_refl _
  | succ n ih =>
    rw [zerosFrom_succ a (by omega)]
    have := ih (i + 1) (by omega)
    split <;> omega

theorem zeros_le (a : Array Int8) : zeros a ≤ a.size := zerosFrom_le a 0

theorem KS.cb {k : Kitten} (h : KS k) : KS k.completelyBacktrackToRootLevel := by
  obtain ⟨V, u, s, e, hs, hv, _⟩ := cb_spec k h
  rw [e]
  have := zeros_le V
  exact { h with
    values_size := hs.trans h.values_size
    vals := hv
    propagated := by show (0 : UInt32).toNat ≤ 0; exact Nat.le_refl _
    trail_lt := fun i hi => absurd hi (by show ¬ i < 0; omega)
    trail_bound := by
      show 2 * 0 + zeros V ≤ k.size
      rw [← h.values_size, ← hs]; omega }

theorem KT.cb {k : Kitten} (h : KS k) (hf : k.outOfResources = false) (hkw : KW k) :
    KT k.completelyBacktrackToRootLevel := by
  obtain ⟨V, u, s, e, _, _, hz⟩ := cb_spec k h
  obtain ⟨h0, hq, hc⟩ := hz hf hkw
  rw [e]
  exact ⟨⟨fun i hi => absurd hi (by show ¬ i < 0; omega),
    fun i _ hi => absurd hi (by show ¬ i < 0; omega),
    fun v _ hval => absurd (h0 (2 * v)) hval, hc, hq, hkw.ant⟩,
    fun i hi => absurd hi (by show ¬ i < 0; omega),
    fun i hi => absurd hi (by show ¬ i < 0; omega),
    fun i j _ hj => absurd hj (by show ¬ j < 0; omega),
    fun i _ hi => absurd hi (by show ¬ i < 0; omega),
    fun v _ hval => absurd (h0 (2 * v)) hval,
    fun i hi => absurd hi (by show ¬ i < 0; omega),
    fun i hi => absurd hi (by show ¬ i < 0; omega),
    fun l h1 h2 => absurd h2 (by show ¬ l ≤ (0 : UInt32).toNat; simp only [UInt32.toNat_zero]; omega)⟩

/-! ### `reset_assumptions` -/

theorem resetAssumptionsLoop_eq (k : Kitten) :
    ∃ (A : Array UInt32) (F : Array Bool),
      k.resetAssumptionsLoop = { k with assumptions := A, failed := F } ∧ F.size = k.failed.size := by
  induction hn : k.assumptions.size generalizing k with
  | zero =>
    rw [resetAssumptionsLoop, dite_eq_right (by omega)]
    exact ⟨k.assumptions, k.failed, rfl, rfl⟩
  | succ n ih =>
    rw [resetAssumptionsLoop, dite_eq_left (by omega)]
    obtain ⟨A, F, e, hs⟩ := ih { k with
      assumptions := k.assumptions.pop
      failed := k.failed.set! k.assumptions[k.assumptions.size - 1]!.toNat false }
      (by simp only [Array.size_pop]; omega)
    have ha : k.assumptions[k.assumptions.size - 1] = k.assumptions[k.assumptions.size - 1]! := by
      rw [getElem!_pos k.assumptions _ (by omega)]
    rw [ha, e]
    exact ⟨A, F, rfl, by rw [hs]; simp⟩

theorem resetAssumptions_eq (k : Kitten) :
    ∃ F : Array Bool, k.resetAssumptions =
      { k with assumptions := #[], failed := F, failing := INVALID } ∧ F.size = k.failed.size := by
  obtain ⟨A, F, e, hs⟩ := resetAssumptionsLoop_eq k
  refine ⟨F, ?_, hs⟩
  unfold resetAssumptions
  rw [e]
  dsimp only
  split
  · rfl
  · rename_i hne
    have : k.failing = INVALID := by simpa using hne
    rw [← this]

theorem KS.resetAssumptions {k : Kitten} (h : KS k) : KS k.resetAssumptions := by
  obtain ⟨F, e, hs⟩ := resetAssumptions_eq k
  rw [e]
  exact { h with
    failed_size := hs.trans h.failed_size
    failing := Or.inl rfl
    assumptions := fun a ha => absurd ha (by simp)
    assumptions_size := by show (#[] : Array UInt32).size < 2 ^ 31; simp }

theorem KW.resetAssumptions {k : Kitten} (h : KW k) : KW k.resetAssumptions := by
  obtain ⟨F, e, _⟩ := resetAssumptions_eq k
  rw [e]
  exact { h with }

/-! ### Changing core flags -/

/-- The arena `A'` differs from `A` at most in the flag words of the clauses of `A`, and keeps
  their learned bits. -/
structure FlagFrame (ant : Bool) (A A' : Array UInt32) : Prop where
  size : A'.size = A.size
  same : ∀ i, (∀ c, IsCl ant A c → i ≠ c + 2) → A'[i]! = A[i]!
  learned : ∀ c, IsCl ant A c → (A'[c + 2]! &&& LEARNED_FLAG) = (A[c + 2]! &&& LEARNED_FLAG)

theorem FlagFrame.refl (ant : Bool) (A : Array UInt32) : FlagFrame ant A A :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

section FlagFrame
variable {ant : Bool} {A A' : Array UInt32}

theorem header_not_flag (hp : Parse ant A 0 (starts ant A 0)) {c d : Nat} (hc : IsCl ant A c)
    (hd : IsCl ant A d) : c ≠ d + 2 ∧ c + 1 ≠ d + 2 := by
  have bc := IsCl.bounds hp hc
  have bd := IsCl.bounds hp hd
  rcases Nat.lt_trichotomy c d with h | h | h
  · omega
  · omega
  · have := IsCl.sep hp hd hc h; omega

theorem FlagFrame.nextK_eq (h : FlagFrame ant A A') (hp : Parse ant A 0 (starts ant A 0)) {c : Nat}
    (hc : IsCl ant A c) : nextK ant A' c = nextK ant A c := by
  have h0 : A'[c]! = A[c]! := h.same c fun d hd => (header_not_flag hp hc hd).1
  have h1 : A'[c + 1]! = A[c + 1]! := h.same (c + 1) fun d hd => (header_not_flag hp hc hd).2
  unfold Kitten.nextK
  rw [h0, h1, h.learned c hc]

theorem FlagFrame.starts_eq (h : FlagFrame ant A A') (hp : Parse ant A 0 (starts ant A 0)) :
    starts ant A' 0 = starts ant A 0 :=
  starts_frame hp h.size fun _ hd => h.nextK_eq hp hd

theorem FlagFrame.isCl (h : FlagFrame ant A A') (hp : Parse ant A 0 (starts ant A 0)) (c : Nat) :
    IsCl ant A' c ↔ IsCl ant A c := by
  unfold IsCl; rw [h.starts_eq hp]

theorem FlagFrame.csize_eq (h : FlagFrame ant A A') (hp : Parse ant A 0 (starts ant A 0)) {c : Nat}
    (hc : IsCl ant A c) : Kitten.csize A' c = Kitten.csize A c := by
  unfold Kitten.csize; rw [h.same (c + 1) fun d hd => (header_not_flag hp hc hd).2]

theorem FlagFrame.clit_eq (h : FlagFrame ant A A') (hp : Parse ant A 0 (starts ant A 0)) {c i : Nat}
    (hc : IsCl ant A c) (hi : i < Kitten.csize A c) : Kitten.clit A' c i = Kitten.clit A c i := by
  unfold Kitten.clit
  rw [h.same (c + 3 + i) fun d hd => (lit_ne_header hp hc hd hi).2.2]

theorem FlagFrame.ext (h : FlagFrame ant A A') (hp : Parse ant A 0 (starts ant A 0)) :
    Ext ant A A' := fun c hc =>
  ⟨(h.isCl hp c).mpr hc, h.csize_eq hp hc, fun _ hi => h.clit_eq hp hc hi⟩

theorem FlagFrame.parse (h : FlagFrame ant A A') (hp : Parse ant A 0 (starts ant A 0)) :
    Parse ant A' 0 (starts ant A' 0) := by
  rw [h.starts_eq hp]
  exact hp.frame h.size fun _ hd => h.nextK_eq hp hd

theorem FlagFrame.trans {A'' : Array UInt32} (h1 : FlagFrame ant A A') (h2 : FlagFrame ant A' A'')
    (hp : Parse ant A 0 (starts ant A 0)) : FlagFrame ant A A'' :=
  ⟨h2.size.trans h1.size,
    fun i hi => (h2.same i fun c hc => hi c ((h1.isCl hp c).mp hc)).trans (h1.same i hi),
    fun c hc => (h2.learned c ((h1.isCl hp c).mpr hc)).trans (h1.learned c hc)⟩

/-- The antecedent words of a learned clause are not flag words. -/
theorem ant_not_flag (hp : Parse ant A 0 (starts ant A 0)) {c d j : Nat} (hc : IsCl ant A c)
    (hd : IsCl ant A d) (ha : ant = true) (hl : (A[c + 2]! &&& LEARNED_FLAG != 0) = true)
    (hj : j < A[c]!.toNat) : c + 3 + Kitten.csize A c + j ≠ d + 2 := by
  have bc := IsCl.bounds hp hc
  have bd := IsCl.bounds hp hd
  have hn : Kitten.nextK ant A c = c + 3 + Kitten.csize A c + A[c]!.toNat := by
    unfold Kitten.nextK Kitten.csize; subst ha; simp only [Bool.true_and, hl, ↓reduceIte]
  rcases Nat.lt_trichotomy c d with h | h | h
  · have := IsCl.sep hp hc hd h; omega
  · omega
  · have := IsCl.sep hp hd hc h; omega

theorem FlagFrame.antOK (h : FlagFrame ant A A') (hp : Parse ant A 0 (starts ant A 0))
    (hA : AntOK ant A) : AntOK ant A' := by
  intro ha c hc hfl j hj
  have hc' := (h.isCl hp c).mp hc
  have hfl' : (A[c + 2]! &&& LEARNED_FLAG != 0) = true := by rw [← h.learned c hc']; exact hfl
  have h0 : A'[c]! = A[c]! := h.same c fun d hd => (header_not_flag hp hc' hd).1
  rw [h0] at hj
  rw [h.csize_eq hp hc', h.same _ fun d hd => ant_not_flag hp hc' hd ha hfl' hj]
  obtain ⟨a1, a2⟩ := hA ha c hc' hfl' j hj
  exact ⟨(h.isCl hp _).mpr a1, a2⟩

end FlagFrame

theorem WatchOK.flag {ant : Bool} {A A' : Array UInt32} (he : Ext ant A A') {l : Nat} {w : Katch}
    (h : WatchOK ant A l w) : WatchOK ant A' l w := h.ext he

/-- A change of core flags keeps the structural invariant. -/
theorem KSb.flagFrame {k : Kitten} {wl : Nat → List Katch} (h : KSb k wl) {A' : Array UInt32}
    (hF : FlagFrame k.antecedents k.klauses A') : KSb { k with klauses := A' } wl := by
  have hp := h.arena.parse
  have hcl := hF.isCl hp
  have he := hF.ext hp
  refine { h with
    arena := ⟨hF.parse hp, fun c hc => h.arena.ref_lt c ((hcl c).mp hc), fun c hc i hi => ?_,
      fun c hc i j hi hj hij => ?_⟩
    watch := ⟨fun l w hw => (h.watch.ok l w hw).ext he, h.watch.nodup, fun c hc h2 => ?_⟩
    units := ⟨fun u hu => ?_, fun c hc h1 => ?_⟩
    learned := fun hl c hc => ?_
    endOrig := ?_
    inc := ?_
    failing := failing_congr h.failing rfl rfl rfl id fun hc => (hcl _).mpr hc }
  · have hc' := (hcl c).mp hc
    rw [hF.csize_eq hp hc'] at hi
    rw [hF.clit_eq hp hc' hi]; exact h.arena.lit_lt c hc' i hi
  · have hc' := (hcl c).mp hc
    rw [hF.csize_eq hp hc'] at hi hj
    show Kitten.clit A' c i / 2 ≠ Kitten.clit A' c j / 2
    rw [hF.clit_eq hp hc' hi, hF.clit_eq hp hc' hj]; exact h.arena.distinct c hc' i j hi hj hij
  · have hc' := (hcl c).mp hc
    show (∃ w ∈ wl (Kitten.clit A' c 0), w.ref.toNat = c) ∧ (∃ w ∈ wl (Kitten.clit A' c 1), w.ref.toNat = c)
    have h2' : 2 ≤ Kitten.csize k.klauses c := by rw [← hF.csize_eq hp hc']; exact h2
    rw [hF.clit_eq hp hc' (by omega), hF.clit_eq hp hc' (by omega)]
    exact h.watch.complete c hc' h2'
  · obtain ⟨m1, m2⟩ := h.units.mem u hu
    exact ⟨(hcl _).mpr m1, (hF.csize_eq hp m1).trans m2⟩
  · have hc' := (hcl c).mp hc
    exact h.units.complete c hc' ((hF.csize_eq hp hc').symm.trans h1)
  · have hc' := (hcl c).mp hc
    show (A'[c + 2]! &&& LEARNED_FLAG != 0) = false
    rw [hF.learned c hc']; exact h.learned hl c hc'
  · show IsCl k.antecedents A' k.endOriginalRef ∨ k.endOriginalRef = A'.size
    rw [hF.size]
    rcases h.endOrig with e | e
    · exact Or.inl ((hcl _).mpr e)
    · exact Or.inr e
  · show k.inconsistent = INVALID ∨ IsCl k.antecedents A' k.inconsistent.toNat
    rcases h.inc with e | e
    · exact Or.inl e
    · exact Or.inr ((hcl _).mpr e)

theorem KW.flagFrame {k : Kitten} (h : KW k) (hp : Parse k.antecedents k.klauses 0
    (starts k.antecedents k.klauses 0)) {A' : Array UInt32}
    (hF : FlagFrame k.antecedents k.klauses A') : KW { k with klauses := A' } :=
  h.ext rfl rfl rfl rfl rfl rfl h.qok (fun _ hu => hu) rfl (hF.ext hp) (hF.antOK hp h.ant)

theorem KT.flagFrame {k : Kitten} (h : KT k) (hp : Parse k.antecedents k.klauses 0
    (starts k.antecedents k.klauses 0)) {A' : Array UInt32}
    (hF : FlagFrame k.antecedents k.klauses A') : KT { k with klauses := A' } :=
  h.ext rfl rfl rfl rfl rfl rfl h.qok (fun _ hu => hu) rfl (hF.ext hp) (hF.antOK hp h.ant)
    rfl rfl rfl

/-! ### `reset_core` -/

theorem unsetCore_frame {ant : Bool} {A0 : Array UInt32} (hp : Parse ant A0 0 (starts ant A0 0))
    {k : Kitten} (hF : FlagFrame ant A0 k.klauses) {c : Nat} (hc : IsCl ant A0 c) :
    FlagFrame ant A0 (k.unsetCore c).klauses := by
  have bc := IsCl.bounds hp hc
  have hcs : c + 2 < k.klauses.size := by rw [hF.size]; omega
  refine ⟨?_, fun i hi => ?_, fun d hd => ?_⟩
  · show (k.klauses.set! (c + 2) (k.klauses[c + 2]! &&& ~~~CORE_FLAG)).size = A0.size
    simp only [Array.size_set!]; exact hF.size
  · show (k.klauses.set! (c + 2) (k.klauses[c + 2]! &&& ~~~CORE_FLAG))[i]! = A0[i]!
    rw [gs_ne _ _ (hi c hc).symm]; exact hF.same i hi
  · show ((k.klauses.set! (c + 2) (k.klauses[c + 2]! &&& ~~~CORE_FLAG))[d + 2]! &&& LEARNED_FLAG) =
      (A0[d + 2]! &&& LEARNED_FLAG)
    by_cases e : d = c
    · subst e
      rw [gs_self _ _ _ hcs, ← hF.learned d hd, UInt32.and_assoc]; rfl
    · rw [gs_ne _ _ (by omega)]; exact hF.learned d hd

theorem resetCoreLoop_spec {ant : Bool} {A0 : Array UInt32} (hp : Parse ant A0 0 (starts ant A0 0))
    {c : Nat} {L : List Nat} (hL : Parse ant A0 c L) (hm : ∀ d ∈ L, IsCl ant A0 d) :
    ∀ k : Kitten, k.antecedents = ant → FlagFrame ant A0 k.klauses →
      ∃ B, k.resetCoreLoop A0.size c = { k with klauses := B } ∧ FlagFrame ant A0 B := by
  induction hL with
  | nil =>
    intro k _ hF
    refine ⟨k.klauses, ?_, hF⟩
    unfold resetCoreLoop
    rw [ite_eq_right (by omega)]
  | cons hc hp' ih =>
    rename_i c' L'
    clear hp'
    intro k ha hF
    have hcl : IsCl ant A0 c' := hm c' (List.mem_cons_self ..)
    have hn : k.nextKlause c' = nextK ant A0 c' := by
      rw [nextKlause_eq, ha]; exact hF.nextK_eq hp hcl
    unfold resetCoreLoop
    rw [ite_eq_left hc]
    dsimp only
    rw [hn]
    by_cases hco : k.isCore c' = true
    · rw [ite_eq_left hco]
      obtain ⟨B, e, hB⟩ := ih (fun d hd => hm d (List.mem_cons_of_mem _ hd)) (k.unsetCore c') ha
        (unsetCore_frame hp hF hcl)
      exact ⟨B, e, hB⟩
    · rw [ite_eq_right hco]
      exact ih (fun d hd => hm d (List.mem_cons_of_mem _ hd)) k ha hF

theorem resetCore_eq (k : Kitten) (hp : Parse k.antecedents k.klauses 0 (starts k.antecedents k.klauses 0)) :
    ∃ B, k.resetCore = { k with klauses := B, core := #[] } ∧ FlagFrame k.antecedents k.klauses B := by
  obtain ⟨B, e, hB⟩ := resetCoreLoop_spec hp hp (fun _ hd => hd) k rfl (FlagFrame.refl _ _)
  refine ⟨B, ?_, hB⟩
  unfold resetCore; rw [e]

theorem KS.resetCore {k : Kitten} (h : KS k) : KS k.resetCore := by
  obtain ⟨B, e, hB⟩ := resetCore_eq k h.arena.parse
  rw [e]
  have h1 := h.toKSb.flagFrame hB
  exact { h1 with marks := h.marks, analyzed := h.analyzed, resolved := h.resolved, klause := h.klause }

theorem KT.resetCore {k : Kitten} (h : KS k) (hkt : KT k) : KT k.resetCore := by
  obtain ⟨B, e, hB⟩ := resetCore_eq k h.arena.parse
  rw [e]
  have h1 := KT.flagFrame (k := k) hkt h.arena.parse hB
  exact { h1 with }

theorem resetCore_fields (k : Kitten) (h : KS k) :
    k.resetCore.status = k.status ∧ k.resetCore.failing = k.failing ∧
      k.resetCore.inconsistent = k.inconsistent ∧ k.resetCore.outOfResources = k.outOfResources ∧
      k.resetCore.level = k.level ∧ k.resetCore.assumptions = k.assumptions := by
  obtain ⟨B, e, _⟩ := resetCore_eq k h.arena.parse
  rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem KT.resetAssumptions {k : Kitten} (h : KT k) (h0 : k.level = 0) : KT k.resetAssumptions := by
  obtain ⟨F, e, _⟩ := resetAssumptions_eq k
  rw [e]
  exact { h with
    levels := fun l _ h2 => absurd h2 (by
      show ¬ l ≤ k.level.toNat
      rw [h0]; intro h3; simp only [UInt32.toNat_zero] at h3; omega) }

/-! ### `reset_incremental` -/

/-- What `reset_incremental` and `completely_backtrack_to_root_level` give: the structural
  invariant at the root level with an empty trail, the trail invariant while `outOfResources` is
  not set, and the kept empty clause and exhaustion flag. -/
structure RootSt (k r : Kitten) : Prop where
  ks : KS r
  level : r.level = 0
  trail : r.trail = #[]
  propagated : r.propagated = 0
  flag : r.outOfResources = k.outOfResources
  inconsistent : r.inconsistent = k.inconsistent
  kt : k.outOfResources = false → KT r

theorem rootSt_cb (k : Kitten) (h : KS k) (hkw : k.outOfResources = false → KW k) :
    RootSt k k.completelyBacktrackToRootLevel := by
  obtain ⟨V, u, s, e, -⟩ := cb_spec k h
  refine ⟨KS.cb h, ?_, ?_, ?_, ?_, ?_, fun hf => KT.cb h hf (hkw hf)⟩ <;> rw [e]

theorem RootSt.resetAssumptions {k r : Kitten} (h : RootSt k r) : RootSt k r.resetAssumptions := by
  obtain ⟨F, e, _⟩ := resetAssumptions_eq r
  refine ⟨KS.resetAssumptions h.ks, ?_, ?_, ?_, ?_, ?_, fun hf => KT.resetAssumptions (h.kt hf) h.level⟩ <;>
    rw [e]
  · exact h.level
  · exact h.trail
  · exact h.propagated
  · exact h.flag
  · exact h.inconsistent

theorem RootSt.resetCore {k r : Kitten} (h : RootSt k r) : RootSt k r.resetCore := by
  obtain ⟨B, e, _⟩ := resetCore_eq r h.ks.arena.parse
  refine ⟨KS.resetCore h.ks, ?_, ?_, ?_, ?_, ?_, fun hf => KT.resetCore h.ks (h.kt hf)⟩ <;> rw [e]
  · exact h.level
  · exact h.trail
  · exact h.propagated
  · exact h.flag
  · exact h.inconsistent

theorem RootSt.setStatus {k r : Kitten} (h : RootSt k r) :
    RootSt k { r with status := 0 } :=
  ⟨{ h.ks with status := Or.inl rfl, status_flag := fun hne => absurd rfl hne }, h.level, h.trail, h.propagated, h.flag,
    h.inconsistent, fun hf => { h.kt hf with }⟩

/-- `reset_incremental` resets to the root level, clears the assumptions and the failing
  assumption and sets the status to 0. -/
theorem resetIncremental_spec (k : Kitten) (h : KInv k) :
    RootSt k k.resetIncremental ∧ k.resetIncremental.status = 0 ∧
      k.resetIncremental.failing = INVALID := by
  have h1 := rootSt_cb k h.1 h.2.2
  have hf1 : k.completelyBacktrackToRootLevel.failing = k.failing ∧
      k.completelyBacktrackToRootLevel.assumptions = k.assumptions := by
    obtain ⟨V, u, s, e, -⟩ := cb_spec k h.1
    rw [e]; exact ⟨rfl, rfl⟩
  unfold resetIncremental
  dsimp only
  generalize k.completelyBacktrackToRootLevel = k1 at h1 hf1
  have h2 : RootSt k (if k1.assumptions.size != 0 then k1.resetAssumptions else k1) ∧
      (if k1.assumptions.size != 0 then k1.resetAssumptions else k1).failing = INVALID := by
    split
    · refine ⟨h1.resetAssumptions, ?_⟩
      obtain ⟨F, e, _⟩ := resetAssumptions_eq k1
      rw [e]
    · rename_i hne
      refine ⟨h1, ?_⟩
      have hA : k1.assumptions.size = 0 := by simpa using hne
      rcases h1.ks.failing with e | ⟨_, e, _⟩
      · exact e
      · exact absurd hA e
  generalize (if k1.assumptions.size != 0 then k1.resetAssumptions else k1) = k2 at h2
  have h3 : RootSt k (if k2.status == 21 then k2.resetCore else k2) ∧
      (if k2.status == 21 then k2.resetCore else k2).failing = INVALID := by
    split
    · refine ⟨h2.1.resetCore, ?_⟩
      obtain ⟨B, e, _⟩ := resetCore_eq k2 h2.1.ks.arena.parse
      rw [e]; exact h2.2
    · exact h2
  generalize (if k2.status == 21 then k2.resetCore else k2) = k3 at h3
  exact ⟨h3.1.setStatus, rfl, h3.2⟩

theorem KInv.resetIncremental {k : Kitten} (h : KInv k) : KInv k.resetIncremental := by
  obtain ⟨h1, _, h3⟩ := resetIncremental_spec k h
  exact ⟨h1.ks, fun _ => h3, fun hf => (h1.kt (by rw [← h1.flag]; exact hf)).toKW⟩

theorem KInv.cb {k : Kitten} (h : KInv k) : KInv k.completelyBacktrackToRootLevel := by
  have h1 := rootSt_cb k h.1 h.2.2
  obtain ⟨V, u, s, e, -⟩ := cb_spec k h.1
  refine ⟨h1.ks, fun hs => ?_, fun hf => (h1.kt (by rw [← h1.flag]; exact hf)).toKW⟩
  rw [e] at hs ⊢
  exact h.2.1 hs

theorem KInv.setKissat {k : Kitten} (h : KInv k) (e : Embedding) : KInv { k with kissat := e } :=
  ⟨{ h.1 with }, h.2.1, fun hf => { h.2.2 hf with }⟩

end Kitten
end LeanKissat
