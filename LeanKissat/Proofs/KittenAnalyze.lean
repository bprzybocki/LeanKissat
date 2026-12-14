import LeanKissat.Proofs.KittenBack

/-!
# Kitten proofs: conflict analysis (`analyze`)
-/

namespace LeanKissat
namespace Kitten

/-! ### The trail invariant under arena extensions -/

theorem ReasonOK.ext {k k' : Kitten} {i : Nat} (h : ReasonOK k i) (hT : k'.trail = k.trail)
    (hv : k'.values = k.values) (hlev : k'.levels = k.levels) (hr : k'.reasons = k.reasons)
    (ha : k'.antecedents = k.antecedents) (he : Ext k.antecedents k.klauses k'.klauses) :
    ReasonOK k' i := by
  unfold ReasonOK at h ⊢
  dsimp only at h ⊢
  rw [hT, hr, hv, hlev]
  obtain ⟨r1, r2, r3⟩ := h
  obtain ⟨c1, c2, c3⟩ := he _ r1
  refine ⟨by unfold IsClK; rw [ha]; exact c1, ?_, ?_⟩
  · obtain ⟨j, hj1, hj2, hj3⟩ := r2
    exact ⟨j, hj1, by rw [c2]; exact hj2, by rw [c3 j hj2]; exact hj3⟩
  · intro j hj hne
    rw [c2] at hj
    rw [c3 j hj] at hne ⊢
    exact r3 j hj hne

theorem KT.ext {k k' : Kitten} (h : KT k) (hT : k'.trail = k.trail) (hv : k'.values = k.values)
    (hl : k'.lits = k.lits) (hlev : k'.levels = k.levels) (hr : k'.reasons = k.reasons)
    (hun : k'.unassigned = k.unassigned) (hq : QOK k') (hu : ∀ u ∈ k.units, u ∈ k'.units)
    (ha : k'.antecedents = k.antecedents) (he : Ext k.antecedents k.klauses k'.klauses)
    (hant : AntOK k'.antecedents k'.klauses) (hL : k'.level = k.level)
    (hP : k'.propagated = k.propagated) (hA : k'.assumptions = k.assumptions) : KT k' := by
  refine ⟨h.toKW.ext hT hv hl hlev hr hun hq hu ha he hant, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hT, hv]; exact h.trail_true
  · rw [hT, hlev, hL]; exact h.level_le
  · rw [hT, hlev]; exact h.sorted
  · rw [hT, hlev, hL, hP]; exact h.pending
  · intro v hv1 hv2 hv3
    rw [hl] at hv1; rw [hv] at hv2; rw [hlev] at hv3
    exact (h.root v hv1 hv2 hv3).ext hr hu ha he hv
  · intro i hi hl0
    rw [hT] at hi; rw [hT, hlev] at hl0
    rcases h.reason i hi hl0 with h1 | h1
    · left; rw [hr, hT]; exact h1
    · right; exact h1.ext hT hv hlev hr ha he
  · rw [hT, hlev, hr]; exact h.decision
  · rw [hT, hlev, hL, hA]; exact h.levels

/-! ### The watches of a learned clause -/

theorem wlOf_newLearned (k : Kitten) (hlt : k.klauses.size < MAX_REF)
    (hKs : k.klause.size < 2 ^ 32) (h2 : 2 ≤ k.klause.size)
    (h0 : k.klause[0]!.toNat < k.watches.size) (h1 : k.klause[1]!.toNat < k.watches.size) :
    wlOf k.newLearnedKlause.2 =
      addW (wlOf k) (lArena k.antecedents k.klauses k.klause k.resolved) k.klause
        (UInt32.ofNat k.klauses.size) := by
  rw [newLearnedKlause_snd' k hlt hKs]
  have href : (UInt32.ofNat k.klauses.size).toNat = k.klauses.size :=
    toNat_ofNat_lt (by unfold MAX_REF at hlt; omega)
  funext l
  unfold wlOf addW
  dsimp only
  rw [ite_eq_left h2]
  unfold cW
  rw [ite_eq_right (by omega), href,
    lArena_K _ _ _ _ (show 0 < k.klause.size by omega),
    lArena_K _ _ _ _ (show 1 < k.klause.size by omega)]
  rw [gmodify, gmodify, gmodify]
  simp only [Array.size_modify]
  by_cases e0 : k.klause[0]!.toNat = l <;> by_cases e1 : k.klause[1]!.toNat = l
  · subst e0
    simp [e1, h0]
  · subst e0
    simp [e1, Ne.symm e1, h0]
  · subst e1
    simp [e0, Ne.symm e0, h1]
  · simp [e0, e1, Ne.symm e0, Ne.symm e1]

/-! ### Facts about assigned literals in the search -/

theorem cntL_false (T lev : Array UInt32) (L : UInt32) {M : Array Bool} (hM : ∀ v : Nat, M[v]! = false) :
    ∀ p, cntL T lev L M p = 0
  | 0 => rfl
  | p + 1 => by
    simp only [cntL, cntL_false T lev L hM p, hM, Bool.false_eq_true, false_and, ↓reduceIte]

/-- An assigned literal has its variable on the trail or at the root level. -/
theorem KT.lit_assigned {k : Kitten} (h : KS k) (hkt : KT k) {l : Nat} (hv : k.values[l]! ≠ 0) :
    l < k.lits ∧ ((∃ i, OnTrail k.trail (l / 2) i) ∨ k.levels[l / 2]! = 0) := by
  have hev : k.lits % 2 = 0 := by rw [h.lits_eq]; omega
  obtain ⟨hl, hv2⟩ := h.vals.var hev hv
  refine ⟨hl, ?_⟩
  rcases hkt.assigned (l / 2) (by omega) hv2 with h1 | ⟨h1, _⟩
  · exact Or.inl h1
  · exact Or.inr h1

theorem KT.lit_level_le {k : Kitten} (h : KS k) (hkt : KT k) {l : Nat} (hv : k.values[l]! ≠ 0) :
    k.levels[l / 2]! ≤ k.level := by
  rcases (hkt.lit_assigned h hv).2 with ⟨i, hi, e⟩ | e
  · rw [← e]; exact hkt.level_le i hi
  · rw [e]; exact UInt32.zero_le

/-! ### The analysis loop from the conflict -/

theorem anSt_init (k : Kitten) (ha : k.analyzed = #[]) (hr : k.resolved = #[]) :
    anSt k k.marks #[] #[] (k.klause.push INVALID) = { k with klause := k.klause.push INVALID } := by
  unfold anSt; cases k; cases ha; cases hr; rfl

theorem anaLoop_init {k0 : Kitten} (h : KS k0) (hkt : KT k0) (hL : k0.level ≠ 0) {conflict : UInt32}
    (hc : ConflictOK k0 conflict.toNat) :
    ∃ (M' : Array Bool) (A' R' K' : Array UInt32) (jump' size' : UInt32) (q : Nat),
      ({ k0 with klause := k0.klause.push INVALID } : Kitten).anaLoop k0.level conflict k0.trail.size 0 0 1 =
        (anSt k0 M' A' R' K', k0.trail[q]!, jump') ∧
      MarkP k0.marks.size (AVar k0) M' A' ∧ KlP k0 M' K' jump' size' ∧
      (∀ y ∈ R', IsClK k0 y.toNat) ∧ R'.size ≤ k0.trail.size + 1 ∧
      q < k0.trail.size ∧ k0.levels[k0.trail[q]!.toNat / 2]! = k0.level ∧
      M'[k0.trail[q]!.toNat / 2]! = true := by
  have e0 := anSt_init k0 h.analyzed h.resolved
  rw [h.klause] at e0 ⊢
  rw [← e0]
  have hk1 : (#[] : Array UInt32).push INVALID = #[INVALID] := rfl
  rw [hk1]
  obtain ⟨c1, c2, ⟨j, hj, hjl⟩⟩ := hc
  apply anaLoop_spec k0 h hkt hL k0.trail.size k0.marks #[] #[] #[INVALID] conflict 0 0 1
  · exact ⟨rfl, fun v hv => absurd hv (by rw [h.marks v]; decide),
      fun i hi => absurd hi (by simp), fun i j hi => absurd hi (by simp)⟩
  · exact ⟨by simp, by simp, fun i h1 h2 => absurd h2 (by simp; omega),
      fun i j h1 h2 h3 => absurd h3 (by simp; omega), fun _ => rfl, fun h' => absurd h' (by simp)⟩
  · rw [cntL_false _ _ _ h.marks]; rfl
  · exact Nat.le_refl _
  · exact c1
  · intro t ht
    right
    have hv := c2 t ht
    have hv0 : k0.values[clit k0.klauses conflict.toNat t]! ≠ 0 := by rw [hv]; decide
    obtain ⟨hl, hon⟩ := hkt.lit_assigned h hv0
    refine ⟨hl, hv, ?_⟩
    rcases hon with ⟨i, hi, e⟩ | e
    · have := hkt.level_le i hi
      rw [e] at this
      rcases UInt32.lt_or_eq_of_le this with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨h1, i, hi, e⟩
    · left; rw [e]; exact UInt32.lt_iff_toNat_lt.mpr (by
        have : k0.level.toNat ≠ 0 := fun e' => hL (UInt32.toNat_inj.mp (by rw [e']; rfl))
        simp only [UInt32.toNat_zero]; omega)
  · right
    have hv := c2 j hj
    have hv0 : k0.values[clit k0.klauses conflict.toNat j]! ≠ 0 := by rw [hv]; decide
    rcases (hkt.lit_assigned h hv0).2 with ⟨i, hi, e⟩ | e
    · exact ⟨j, hj, i, hi, e, hjl⟩
    · rw [hjl] at e; exact absurd e hL
  · intro y hy; simp at hy
  · simp

/-! ### Backtracking and assigning the UIP -/

/-- The clause `K` is the clause `ref` of the arena (a unit clause is in `units`). -/
structure LearnedAt (k : Kitten) (ref : UInt32) (K : Array UInt32) : Prop where
  cl : IsClK k ref.toNat
  size : csize k.klauses ref.toNat = K.size
  lit : ∀ i, i < K.size → clit k.klauses ref.toNat i = K[i]!.toNat
  unit : K.size = 1 → ref ∈ k.units

/-- The end of `analyze` (kitten.c): backtracking to `jump` and assigning the negated UIP with
  the learned clause as reason. -/
theorem analyze_tail {k : Kitten} (h : KS k) (hs : k.status = 0) {jump uip ref : UInt32}
    {K : Array UInt32} {q : Nat} (hF : BFacts k jump) (hq : q < k.trail.size)
    (huip : k.trail[q]! = uip) (hqL : jump < k.levels[uip.toNat / 2]!)
    (hK0 : K[0]! = uip ^^^ 1) (hKpos : 1 ≤ K.size)
    (hKl : ∀ i, 1 ≤ i → i < K.size →
      k.values[K[i]!.toNat]! = -1 ∧ k.levels[K[i]!.toNat / 2]! ≤ jump)
    (hlearn : LearnedAt k ref K ∨ (MAX_REF ≤ k.klauses.size ∧ k.outOfResources = true))
    (hkt : k.outOfResources = false → KT k) (hjl : jump ≤ k.level) :
    KS ((k.backtrack jump).assign (uip ^^^ 1) ref) ∧
      ((k.backtrack jump).assign (uip ^^^ 1) ref).status = 0 ∧
      ((k.backtrack jump).assign (uip ^^^ 1) ref).failing = k.failing ∧
      ((k.backtrack jump).assign (uip ^^^ 1) ref).inconsistent = k.inconsistent ∧
      k.klauses.size ≤ ((k.backtrack jump).assign (uip ^^^ 1) ref).klauses.size ∧
      (((k.backtrack jump).assign (uip ^^^ 1) ref).outOfResources = false →
        KT ((k.backtrack jump).assign (uip ^^^ 1) ref) ∧ k.outOfResources = false) := by
  have h8 := KS.backtrack h hF
  have hkt8 : k.outOfResources = false → KT (k.backtrack jump) := fun hf =>
    KT.backtrack h (hkt hf) hF hjl
  obtain ⟨T', V', u', s', e, hb, hlev⟩ := backtrack_spec k jump hF
  rw [e] at h8 hkt8 ⊢
  have hlit := (hF.lit q hq).1
  rw [huip] at hlit
  have hx : (uip ^^^ 1).toNat < k.lits := by rw [toNat_xor_one]; exact xor_one_lt hF.even hlit
  -- the negated UIP is unassigned after backtracking
  have hqT : T'.size ≤ q := Classical.byContradiction fun hn => by
    have := hlev q (by omega)
    rw [hb.pre q (by omega), huip] at this
    exact UInt32.lt_irrefl _ (UInt32.lt_of_lt_of_le hqL this)
  have hV0 : V'[(uip ^^^ 1).toNat]! = 0 :=
    hb.popped _ ⟨q, hqT, hq, by rw [huip, toNat_xor_one, xor_one_div]⟩
  have hgr : GoodReason { k with
      trail := T'
      values := V'
      unassigned := u'
      qsearch := s'
      propagated := UInt32.ofNat T'.size
      level := jump } (uip ^^^ 1) ref ∨ (MAX_REF ≤ k.klauses.size ∧ k.outOfResources = true) := by
    rcases hlearn with hl | hl
    · left
      have hothers : ∀ j, j < csize k.klauses ref.toNat → clit k.klauses ref.toNat j ≠ (uip ^^^ 1).toNat →
          V'[clit k.klauses ref.toNat j]! = -1 := by
        intro j hj hne
        rw [hl.size] at hj
        rw [hl.lit j hj] at hne ⊢
        have hj1 : 1 ≤ j := Classical.byContradiction fun h0 => hne (by
          rw [show j = 0 by omega, hK0])
        obtain ⟨a1, a2⟩ := hKl j hj1 hj
        rw [hb.kept _ (hb.not_popped_level a2)]; exact a1
      refine ⟨fun _ => Or.inr ⟨hl.cl, ⟨0, by omega, by rw [hl.size]; omega, ?_⟩, hothers⟩, fun _ => ?_⟩
      · rw [hl.lit 0 hKpos, hK0]
      · by_cases h1 : K.size = 1
        · left
          refine ⟨hl.cl, by rw [hl.size]; exact h1, hl.unit h1, ?_⟩
          rw [hl.lit 0 hKpos, hK0]
        · right
          exact ⟨hl.cl, by rw [hl.size]; omega, hothers⟩
    · exact Or.inr hl
  obtain ⟨hks, hpf⟩ := KS.assign h8 hs hx hV0 (fun h0 => by
    rcases hgr with hg | hg
    · exact hg.ks h0
    · exact Or.inr (Or.inr hg.1))
  obtain ⟨A, U, L, E, F, rr, ea, _, _⟩ := assign_shape { k with
      trail := T'
      values := V'
      unassigned := u'
      qsearch := s'
      propagated := UInt32.ofNat T'.size
      level := jump } (uip ^^^ 1) ref h.resolved h.klause
  refine ⟨hks, by rw [hpf.status]; exact hs, by rw [ea], by rw [ea], ?_, fun hf => ?_⟩
  · rcases assign_grow { k with
        trail := T'
        values := V'
        unassigned := u'
        qsearch := s'
        propagated := UInt32.ofNat T'.size
        level := jump } (uip ^^^ 1) ref with g | g
    · rw [g.1]; exact Nat.le_refl _
    · exact Nat.le_of_lt g.2
  · have hf8 : k.outOfResources = false := by
      cases e8 : k.outOfResources
      · rfl
      · have := assign_flag_mono { k with
          trail := T'
          values := V'
          unassigned := u'
          qsearch := s'
          propagated := UInt32.ofNat T'.size
          level := jump } (uip ^^^ 1) ref h.resolved h.klause e8
        rw [hf] at this; exact absurd this (by decide)
    refine ⟨KT.assign (hkt8 hf8) h8.toKSb h.resolved h.klause hx hV0 ?_ hf, hf8⟩
    rcases hgr with hg | hg
    · exact hg
    · rw [hg.2] at hf8; exact absurd hf8 (by decide)

/-! ### `analyze` -/

/-- The state of `analyze` after bumping. -/
abbrev aSt5 (k0 : Kitten) (M : Array Bool) (R K : Array UInt32) (f l : UInt32) (N P : Array UInt32)
    (S : Array UInt64) (qs : UInt64) (F : Bool) : Kitten :=
  { k0 with
    marks := M
    analyzed := #[]
    resolved := R
    klause := K
    qfirst := f
    qlast := l
    lnext := N
    lprev := P
    lstamp := S
    qstamp := qs
    outOfResources := F }

theorem analyze_split (k0 : Kitten) (conflict : UInt32) {k2 : Kitten} {uip jmp : UInt32}
    (hr : ({ k0 with klause := k0.klause.push INVALID } : Kitten).anaLoop k0.level conflict
      k0.trail.size 0 0 1 = (k2, uip, jmp)) :
    k0.analyze conflict =
      (({ ({ ({ k2 with klause := k2.klause.set! 0 (uip ^^^ 1) } : Kitten).bump with
          analyzed := #[] } : Kitten).newLearnedKlause.2 with
        resolved := #[]
        klause := #[] } : Kitten).backtrack jmp).assign (uip ^^^ 1)
        ({ ({ k2 with klause := k2.klause.set! 0 (uip ^^^ 1) } : Kitten).bump with
          analyzed := #[] } : Kitten).newLearnedKlause.1 := by
  unfold Kitten.analyze
  dsimp only
  rw [hr]

/-- `analyze` (kitten.c) keeps the structural invariant and, while the arena is not full, the
  trail invariant; then the arena grows. For a conflict above the root level of a search state. -/
theorem KS.analyze {k0 : Kitten} (h : KS k0) (hs : k0.status = 0) (hkt : KT k0) (hL : k0.level ≠ 0)
    {conflict : UInt32} (hc : ConflictOK k0 conflict.toNat) :
    KS (k0.analyze conflict) ∧ (k0.analyze conflict).status = 0 ∧
      (k0.analyze conflict).failing = k0.failing ∧
      (k0.analyze conflict).inconsistent = k0.inconsistent ∧
      ((k0.analyze conflict).outOfResources = false →
        KT (k0.analyze conflict) ∧ k0.klauses.size < MAX_REF ∧
        k0.klauses.size < (k0.analyze conflict).klauses.size) := by
  have hev : k0.lits % 2 = 0 := by rw [h.lits_eq]; omega
  have hlp := h.lits_le_pow
  have hTp := h.trail_lt_pow
  have hp := h.arena.parse
  have hLpos : 0 < k0.level.toNat := by
    have : k0.level.toNat ≠ 0 := fun e' => hL (UInt32.toNat_inj.mp (by rw [e']; rfl))
    omega
  obtain ⟨M', A', R', K', jump', size', q, eA, hM, hK, hR, hRs, hq, hqL, hqM⟩ :=
    anaLoop_init h hkt hL hc
  rw [analyze_split k0 conflict eA]
  generalize hb : ({ anSt k0 M' A' R' K' with
    klause := (anSt k0 M' A' R' K').klause.set! 0 (k0.trail[q]! ^^^ 1) } : Kitten).bump = k4
  generalize hn : ({ k4 with analyzed := #[] } : Kitten).newLearnedKlause = r2
  obtain ⟨ref, k6⟩ := r2
  dsimp only
  generalize hk7 : ({ k6 with resolved := #[], klause := #[] } : Kitten) = k7
  -- the UIP and the learned clause
  have hlitq := (hkt.trail_lit q hq).1
  have hx : (k0.trail[q]! ^^^ 1).toNat < k0.lits := by
    rw [toNat_xor_one]; exact xor_one_lt hev hlitq
  generalize hK2 : K'.set! 0 (k0.trail[q]! ^^^ 1) = K2
  have hK2s : K2.size = K'.size := by rw [← hK2]; simp
  have hK20 : K2[0]! = k0.trail[q]! ^^^ 1 := by rw [← hK2]; exact gs_self _ _ _ hK.pos
  have hK2i : ∀ i, 1 ≤ i → K2[i]! = K'[i]! := fun i hi => by rw [← hK2]; exact gs_ne _ _ (by omega)
  have hKsz := hK.size_le hev
  have hK2lt : K2.size < 2 ^ 32 := by omega
  have hK2l : ∀ i, i < K2.size → K2[i]!.toNat < k0.lits := fun i hi => by
    by_cases e : i = 0
    · subst e; rw [hK20]; exact hx
    · rw [hK2i i (by omega)]; exact (hK.lit i (by omega) (by omega)).1
  have hK2d : ∀ i j, i < K2.size → j < K2.size → i ≠ j → K2[i]!.toNat / 2 ≠ K2[j]!.toNat / 2 := by
    have h0 : ∀ j, 1 ≤ j → j < K2.size → K2[0]!.toNat / 2 ≠ K2[j]!.toNat / 2 := fun j hj1 hj2 e => by
      rw [hK20, hK2i j hj1, toNat_xor_one, xor_one_div] at e
      have := (hK.lit j hj1 (by omega)).2.2.1
      rw [← e, hqL] at this
      exact UInt32.lt_irrefl _ this
    intro i j hi hj hij
    by_cases ei : i = 0
    · subst ei; exact h0 j (by omega) hj
    · by_cases ej : j = 0
      · subst ej; exact fun e => h0 i (by omega) hi e.symm
      · rw [hK2i i (by omega), hK2i j (by omega)]
        exact hK.distinct i j (by omega) (by omega) (by omega) (by omega) hij
  have hRa : lAux k0.antecedents R' < 2 ^ 32 := by unfold lAux; split <;> omega
  -- bumping
  have hb' : (anSt k0 M' A' R' K2).bumpLoop A' 0 = k4 := by rw [← hb, ← hK2]; rfl
  have hsz2 : k0.lits / 2 ≤ k0.size / 2 := Nat.div_le_div_right h.lits_le
  obtain ⟨M, f, l, N, P, S, qs, F, eB, hMs, hNs, hPs, hSs, hFm, hMm, hQ⟩ :=
    bumpLoop_spec A' (anSt k0 M' A' R' K2) 0
      (by show _ ≤ k0.lnext.size; rw [h.lnext_size]; exact hsz2)
      (by show _ ≤ k0.lprev.size; rw [h.lprev_size]; exact hsz2)
      (by show _ ≤ k0.lstamp.size; rw [h.lstamp_size]; exact hsz2) (by show k0.lits / 2 ≤ _; omega)
      (fun j _ hj => (hM.prop j hj).1)
  rw [eB] at hb'
  subst hb'
  have hn' : (aSt5 k0 M R' K2 f l N P S qs F).newLearnedKlause = (ref, k6) := hn
  have hMf : ∀ v : Nat, M[v]! = false := fun v => by
    cases hv : M[v]!
    · rfl
    · obtain ⟨a1, a2⟩ := hMm v hv
      obtain ⟨i, hi, ei⟩ := hM.mem v a1
      exact absurd ei (a2 i (Nat.zero_le _) hi)
  have hb5 : KSb (aSt5 k0 M R' K2 f l N P S qs F) (wlOf k0) :=
    { h.toKSb with
      marks_size := by show M.size = _; rw [hMs]; show M'.size = _; rw [hM.size]; exact h.marks_size
      lnext_size := by show N.size = _; rw [hNs]; exact h.lnext_size
      lprev_size := by show P.size = _; rw [hPs]; exact h.lprev_size
      lstamp_size := by show S.size = _; rw [hSs]; exact h.lstamp_size
      failing := failing_congr h.failing rfl rfl rfl (fun hF => by
        cases hk : k0.outOfResources
        · rfl
        · have := hFm hk; rw [this] at hF; simp at hF) id
      status_flag := fun hne => absurd hs hne }
  -- the jump level
  have hjump : jump' = 0 ∨ ∃ q', q' < k0.trail.size ∧ k0.levels[k0.trail[q']!.toNat / 2]! = jump' := by
    by_cases h1 : K'.size = 1
    · exact Or.inl (hK.jump0 h1)
    · have hj1 := hK.jump1 (by have := hK.pos; omega)
      obtain ⟨_, hv1, _, _, _⟩ := hK.lit 1 (Nat.le_refl _) (by have := hK.pos; omega)
      rcases (hkt.lit_assigned h (l := K'[1]!.toNat) (by rw [hv1]; decide)).2 with ⟨i, hi, e⟩ | e
      · exact Or.inr ⟨i, hi, by rw [e, hj1]⟩
      · left; rw [← hj1, e]
  have hjl : jump' < k0.level := by
    by_cases h1 : K'.size = 1
    · rw [hK.jump0 h1]; exact UInt32.lt_iff_toNat_lt.mpr (by simp only [UInt32.toNat_zero]; omega)
    · have hj1 := hK.jump1 (by have := hK.pos; omega)
      have := (hK.lit 1 (Nat.le_refl _) (by have := hK.pos; omega)).2.2.1
      rw [hj1] at this; exact this
  have hF0 := KT.bfacts h hkt hjump
  have hKl : ∀ i, 1 ≤ i → i < K2.size →
      k0.values[K2[i]!.toNat]! = -1 ∧ k0.levels[K2[i]!.toNat / 2]! ≤ jump' := fun i h1 h2 => by
    rw [hK2i i h1]
    obtain ⟨_, a2, _, _, a5⟩ := hK.lit i h1 (by omega)
    exact ⟨a2, a5⟩
  by_cases hlt : k0.klauses.size < MAX_REF
  · -- the learned clause is added
    have hlt5 : (aSt5 k0 M R' K2 f l N P S qs F).klauses.size < MAX_REF := hlt
    have e6 := newLearnedKlause_snd' (aSt5 k0 M R' K2 f l N P S qs F) hlt5 hK2lt
    have e6f := newLearnedKlause_fst (aSt5 k0 M R' K2 f l N P S qs F) hlt5
    have hnl := hb5.newLearned hlt5 hK2l hK2d hK2lt hRa
      (fun h0 => by have : K2.size = 0 := h0; have := hK.pos; omega)
    have hwl : wlOf (aSt5 k0 M R' K2 f l N P S qs F).newLearnedKlause.2 =
        addW (wlOf k0) (lArena k0.antecedents k0.klauses K2 R') K2 (UInt32.ofNat k0.klauses.size) := by
      by_cases h2 : 2 ≤ K2.size
      · exact wlOf_newLearned (aSt5 k0 M R' K2 f l N P S qs F) hlt5 hK2lt h2
          (by show K2[0]!.toNat < k0.watches.size; rw [h.watches_size]; have := hK2l 0 (by omega)
              have := h.lits_le; omega)
          (by show K2[1]!.toNat < k0.watches.size; rw [h.watches_size]; have := hK2l 1 (by omega)
              have := h.lits_le; omega)
      · rw [addW_short (wlOf k0) _ K2 _ (by omega), e6]
        have hcw : cW k0.watches (lArena k0.antecedents k0.klauses K2 R') K2.size
            (UInt32.ofNat k0.klauses.size) = k0.watches := by
          unfold cW; rw [ite_eq_left (Or.inr (by have := hK.pos; omega))]
        unfold wlOf
        dsimp only [aSt5]
        rw [hcw]
    rw [hn'] at e6 e6f hnl hwl
    dsimp only at e6 e6f hnl hwl
    subst e6f
    rw [← hwl] at hnl
    have hsz : (UInt32.ofNat k0.klauses.size).toNat = k0.klauses.size :=
      toNat_ofNat_lt (by unfold MAX_REF at hlt; omega)
    have hcl := isCl_lArena k0.antecedents k0.klauses K2 R' hp hK2lt hRa
    have h7 : KS k7 := by
      rw [← hk7]
      exact ⟨hnl.temps _ _ _, by rw [e6]; exact hMf, by rw [e6], rfl, rfl⟩
    have hLA : LearnedAt k7 (UInt32.ofNat k0.klauses.size) K2 := by
      rw [← hk7, e6]
      refine ⟨?_, ?_, ?_, ?_⟩
      · show IsCl k0.antecedents _ _; rw [hsz]; exact (hcl _).mpr (Or.inr rfl)
      · show csize (lArena k0.antecedents k0.klauses K2 R') _ = _
        rw [hsz]; exact csize_lArena_new _ _ _ _ hK2lt
      · intro i hi
        show clit (lArena k0.antecedents k0.klauses K2 R') _ i = _
        rw [hsz]; exact clit_lArena_new _ _ _ _ hi
      · intro h1
        show UInt32.ofNat k0.klauses.size ∈ (if K2.size = 1 then _ else _)
        rw [ite_eq_left h1]; simp
    have hkt7 : k7.outOfResources = false → KT k7 := fun hf => by
      rw [← hk7, e6] at hf ⊢
      have hF' : F = false := hf
      refine hkt.ext rfl rfl rfl rfl rfl rfl ?_ ?_ rfl (Ext.lArena hp _ _ hK2lt hRa)
        (AntOK.lArena hp hkt.ant _ _ hK2lt hRa (fun _ y hy => hR y hy)) rfl rfl rfl
      · have := hQ hF' hkt.qok
        rw [eB] at this
        exact this
      · intro u hu
        show u ∈ (if K2.size = 1 then _ else _)
        split
        · exact Array.mem_push_of_mem _ hu
        · exact hu
    have hF7 : BFacts k7 jump' := hF0.congr (by rw [← hk7, e6]) (by rw [← hk7, e6])
      (by rw [← hk7, e6]) (by rw [← hk7, e6])
    have hs7 : k7.status = 0 := by rw [← hk7, e6]; exact hs
    have hT7 : k7.trail = k0.trail := by rw [← hk7, e6]
    have hV7 : k7.values = k0.values := by rw [← hk7, e6]
    have hL7 : k7.levels = k0.levels := by rw [← hk7, e6]
    have hlev7 : k7.level = k0.level := by rw [← hk7, e6]
    have hA7 : k7.klauses.size = k0.klauses.size + 3 + K2.size + lAux k0.antecedents R' := by
      rw [← hk7, e6]; exact lArena_size _ _ _ _
    have hfail7 : k7.failing = k0.failing := by rw [← hk7, e6]
    have hinc7 : k7.inconsistent = k0.inconsistent := by
      rw [← hk7, e6]
      show (if K2.size = 0 ∧ k0.inconsistent = INVALID then _ else _) = _
      rw [ite_eq_right (fun h' => by have := hK.pos; omega)]
    obtain ⟨t1, t2, t3, t3', t4, t5⟩ := analyze_tail h7 hs7 hF7 (q := q) (by rw [hT7]; exact hq)
      (by rw [hT7]) (by rw [hL7]; rw [hqL]; exact hjl) hK20 (by rw [hK2s]; exact hK.pos)
      (by rw [hV7, hL7]; exact hKl) (Or.inl hLA) hkt7 (by rw [hlev7]; exact UInt32.le_of_lt hjl)
    refine ⟨t1, t2, by rw [t3, hfail7], by rw [t3', hinc7], fun hf => ⟨(t5 hf).1, hlt, by omega⟩⟩
  · -- the arena is full
    have hge : MAX_REF ≤ (aSt5 k0 M R' K2 f l N P S qs F).klauses.size := by
      show MAX_REF ≤ k0.klauses.size; omega
    rw [newLearnedKlause_full _ hge] at hn'
    simp only [Prod.mk.injEq] at hn'
    obtain ⟨-, e6⟩ := hn'
    subst e6
    have h7 : KS k7 := by
      rw [← hk7]
      exact ⟨{ hb5 with
        status_flag := fun hne => absurd hs hne
        failing := failing_congr hb5.failing rfl rfl rfl (fun hf => by simp at hf) id },
        hMf, rfl, rfl, rfl⟩
    have hF7 : BFacts k7 jump' := hF0.congr (by rw [← hk7]) (by rw [← hk7]) (by rw [← hk7])
      (by rw [← hk7])
    have hs7 : k7.status = 0 := by rw [← hk7]; exact hs
    have hT7 : k7.trail = k0.trail := by rw [← hk7]
    have hV7 : k7.values = k0.values := by rw [← hk7]
    have hL7 : k7.levels = k0.levels := by rw [← hk7]
    have hlev7 : k7.level = k0.level := by rw [← hk7]
    have hfl7 : k7.outOfResources = true := by rw [← hk7]
    have hfail7 : k7.failing = k0.failing := by rw [← hk7]
    have hinc7 : k7.inconsistent = k0.inconsistent := by rw [← hk7]
    obtain ⟨t1, t2, t3, t3', _, t5⟩ := analyze_tail h7 hs7 hF7 (q := q) (by rw [hT7]; exact hq)
      (by rw [hT7]) (by rw [hL7]; rw [hqL]; exact hjl) hK20 (by rw [hK2s]; exact hK.pos)
      (by rw [hV7, hL7]; exact hKl) (Or.inr ⟨by rw [← hk7]; exact hge, hfl7⟩)
      (fun hf => absurd hf (by rw [hfl7]; decide)) (by rw [hlev7]; exact UInt32.le_of_lt hjl)
    refine ⟨t1, t2, by rw [t3, hfail7], by rw [t3', hinc7],
      fun hf => absurd (t5 hf).2 (by rw [hfl7]; decide)⟩

end Kitten
end LeanKissat
