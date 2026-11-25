import LeanKissat.Proofs.ProbeTransitive

/-!
# Probing (`kissat_probe`)

`probe_ok`: the probing procedure (backbone computation and transitive reduction) meets `ProbeOK`.
During probing the state is at the root, propagated and flushed (`PGood`); every technique keeps
`PGood` or stops at an unported procedure or a failed check (`notPorted`).
-/

namespace LeanKissat
namespace Solver

/-! ### The entries of the unported techniques -/

theorem sfr_delays (t : Solver) (d : Delays) : SFr { t with delays := d } t := by sf_rfl

theorem sfr_lcw (t : Solver) (b : Bool) : SFr { t with largeClausesWatchedAfterBinaryClauses := b } t := by sf_rfl

theorem congruenceEntry_cases (t : Solver) : SFr t.congruenceEntry t ∨ t.congruenceEntry.notPorted = true := by
  unfold congruenceEntry
  dsimp only
  repeat' split
  all_goals first | exact Or.inl (SFr.refl _) | exact Or.inr rfl | exact Or.inl (sfr_delays _ _)

theorem substituteEntry_cases (t : Solver) : SFr t.substituteEntry t ∨ t.substituteEntry.notPorted = true := by
  unfold substituteEntry
  dsimp only
  repeat' split
  all_goals first | exact Or.inl (SFr.refl _) | exact Or.inr rfl | exact Or.inl (sfr_lcw _ _)

theorem sweepEntry_cases (t : Solver) : SFr t.sweepEntry t ∨ t.sweepEntry.notPorted = true := by
  unfold sweepEntry
  dsimp only
  repeat' split
  all_goals first | exact Or.inl (SFr.refl _) | exact Or.inr rfl | exact Or.inl (sfr_delays _ _)

theorem factorEntry_cases (t : Solver) : SFr t.factorEntry t ∨ t.factorEntry.notPorted = true := by
  unfold factorEntry
  repeat' split
  all_goals first | exact Or.inl (SFr.refl _) | exact Or.inr rfl

theorem vivify_cases (t : Solver) : SFr t.vivify t ∨ t.vivify.notPorted = true := by
  unfold vivify
  split
  · exact Or.inl (SFr.refl _)
  split
  · exact Or.inl (SFr.refl _)
  split
  · exact Or.inl (SFr.refl _)
  dsimp only
  have hD : SFr (if (t.delays.vivifyirr.count != 0) = true then
      { t with delays := { t.delays with vivifyirr := { t.delays.vivifyirr with count := t.delays.vivifyirr.count - 1 } } }
      else t) t := by
    split
    · exact sfr_delays _ _
    · exact SFr.refl _
  generalize (if (t.delays.vivifyirr.count != 0) = true then
      { t with delays := { t.delays with vivifyirr := { t.delays.vivifyirr with count := t.delays.vivifyirr.count - 1 } } }
      else t) = D at hD ⊢
  repeat' split
  all_goals first | exact Or.inl hD | exact Or.inr rfl

theorem congruenceEntry_ok (Φ : (Nat → Bool) → Prop) (s0 : Solver) : PStepOK Φ s0 congruenceEntry :=
  PStepOK.of_sfr congruenceEntry_cases
theorem substituteEntry_ok (Φ : (Nat → Bool) → Prop) (s0 : Solver) : PStepOK Φ s0 substituteEntry :=
  PStepOK.of_sfr substituteEntry_cases
theorem sweepEntry_ok (Φ : (Nat → Bool) → Prop) (s0 : Solver) : PStepOK Φ s0 sweepEntry :=
  PStepOK.of_sfr sweepEntry_cases
theorem factorEntry_ok (Φ : (Nat → Bool) → Prop) (s0 : Solver) : PStepOK Φ s0 factorEntry :=
  PStepOK.of_sfr factorEntry_cases
theorem vivify_ok (Φ : (Nat → Bool) → Prop) (s0 : Solver) : PStepOK Φ s0 vivify :=
  PStepOK.of_sfr vivify_cases

/-! ### Transitive reduction -/

theorem transitive_ok (Φ : (Nat → Bool) → Prop) (s0 : Solver) : PStepOK Φ s0 transitiveReduction :=
  transitive_ok' s0

/-! ### The rounds -/

theorem bpft_root (s : Solver) (h : s.level = 0) : s.backtrackPropagateAndFlushTrail = s := by
  unfold backtrackPropagateAndFlushTrail; rw [ite_eq_right (by simp [h])]

theorem bpft_ok (Φ : (Nat → Bool) → Prop) (s0 : Solver) : PStepOK Φ s0 backtrackPropagateAndFlushTrail := by
  intro t _ h
  have hl : t.level = 0 := by
    cases hinc : t.inconsistent
    · exact (h.2 hinc).2.2.1
    · exact (h.1 hinc).2
  rw [bpft_root t hl]; exact Or.inr h

theorem probeRound_res {Φ : (Nat → Bool) → Prop} {s0 t : Solver}
    (h : PRes Φ s0 (unlessNP backtrackPropagateAndFlushTrail t)) : PRes Φ s0 t.probeRound := by
  unfold probeRound
  dsimp only
  exact unlessNP_res (factorEntry_ok Φ s0) (unlessNP_res (backbone_ok Φ s0) (unlessNP_res (transitive_ok Φ s0)
    (unlessNP_res (substituteEntry_ok Φ s0) (unlessNP_res (sweepEntry_ok Φ s0) (unlessNP_res (vivify_ok Φ s0)
    (unlessNP_res (backbone_ok Φ s0) (unlessNP_res (substituteEntry_ok Φ s0)
    (unlessNP_res (congruenceEntry_ok Φ s0) h))))))))

/-- The state after the probing rounds. -/
def PEnd (Φ : (Nat → Bool) → Prop) (s0 t : Solver) : Prop :=
  t.notPorted = true ∨ ((t.inconsistent = true → ¬ ∃ β, Φ β) ∧
    (t.inconsistent = false → SearchInv Φ t ∧ Cont Φ s0 Φ t))

theorem PRes.toEnd {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : PRes Φ s0 t) : PEnd Φ s0 t := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr ⟨fun e => (h.1 e).1, fun e => ⟨(h.2 e).1, (h.2 e).2.1⟩⟩

theorem probeRounds_end {Φ : (Nat → Bool) → Prop} {s0 : Solver} (t : Solver) (r m : Nat)
    (h1 : PRes Φ s0 (unlessNP backtrackPropagateAndFlushTrail t)) (h2 : PEnd Φ s0 t) :
    PEnd Φ s0 (probeRounds t r m) := by
  fun_induction probeRounds t r m with
  | case1 t round hlt before t' hstop =>
    exact (probeRound_res h1).toEnd
  | case2 t round hlt before t' hstop ih =>
    have hr := probeRound_res h1
    exact ih (unlessNP_res (bpft_ok Φ s0) hr) hr.toEnd
  | case3 t round hlt => exact h2

theorem PEnd.of_sfr {Φ : (Nat → Bool) → Prop} {s0 t t' : Solver} (h : PEnd Φ s0 t) (hs : SFr t' t)
    (hn : t'.notPorted = t.notPorted) : PEnd Φ s0 t' := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl (by rw [hn]; exact h)
  · refine Or.inr ⟨fun e => h1 (by rw [← Flg.inconsistent hs.flg]; exact e), fun e => ?_⟩
    rw [Flg.inconsistent hs.flg] at e
    obtain ⟨a, b⟩ := h2 e
    exact ⟨hs.searchInv a, b.trans (hs.imono.cont (hs.searchInv a).inv.core)⟩

theorem updateProbeLimit_sf (s : Solver) : SFr s.updateProbeLimit s ∧ s.updateProbeLimit.notPorted = s.notPorted := by
  unfold updateProbeLimit
  split
  · exact ⟨SFr.refl _, rfl⟩
  · dsimp only
    have h := conflictsPlus_sf s (s.updateConflictLimitDelta s.options.probeint s.stats.probings (kNlogpown · 1) true
      (UInt64.ofNat s.options.probeint))
    have hn : (s.conflictsPlus (s.updateConflictLimitDelta s.options.probeint s.stats.probings (kNlogpown · 1) true
      (UInt64.ofNat s.options.probeint))).2.notPorted = s.notPorted := by
      unfold conflictsPlus; dsimp only; split <;> rfl
    generalize s.conflictsPlus _ = R at h hn ⊢
    obtain ⟨lim, u⟩ := R
    exact ⟨(show SFr { u with limits := { u.limits with probeConflicts := lim } } u by sf_rfl).trans h, hn⟩

/-- The result of probing from the state after the rounds. -/
theorem finish_res {Φ : (Nat → Bool) → Prop} {s0 X : Solver} (hX : PEnd Φ s0 X) :
    ((if (X.inconsistent && !X.notPorted) = true then (20 : UInt32) else 0) = 20 → ¬ ∃ β, Φ β) ∧
    ((if (X.inconsistent && !X.notPorted) = true then (20 : UInt32) else 0) = 0 ∨
      (if (X.inconsistent && !X.notPorted) = true then (20 : UInt32) else 0) = 20) ∧
    ((if (X.inconsistent && !X.notPorted) = true then (20 : UInt32) else 0) = 0 →
      Flagged X ∨ ∃ Φ', SearchInv Φ' X ∧ Cont Φ s0 Φ' X ∧ X.inconsistent = false) := by
  refine ⟨fun e => ?_, ?_, fun e => ?_⟩
  · have hb : (X.inconsistent && !X.notPorted) = true := by
      apply Classical.byContradiction; intro hb
      rw [ite_eq_right (by simpa using hb)] at e; simp at e
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
    rcases hX with h | ⟨h1, _⟩
    · rw [hb.2] at h; simp at h
    · exact h1 hb.1
  · split
    · right; rfl
    · left; rfl
  · cases hn : X.notPorted
    · rcases hX with h | ⟨_, h2⟩
      · rw [hn] at h; simp at h
      · have hi : X.inconsistent = false := by
          cases hi : X.inconsistent
          · rfl
          · rw [hi, hn] at e; simp at e
        exact Or.inr ⟨Φ, (h2 hi).1, (h2 hi).2, hi⟩
    · exact Or.inl (Or.inr (Or.inr hn))

theorem probeFinish_ok {Φ : (Nat → Bool) → Prop} {s0 s3 : Solver} (hE3 : PEnd Φ s0 s3) :
    ((probeFinish s3).1 = 20 → ¬ ∃ β, Φ β) ∧ ((probeFinish s3).1 = 0 ∨ (probeFinish s3).1 = 20) ∧
    ((probeFinish s3).1 = 0 → Flagged (probeFinish s3).2 ∨
      ∃ Φ', SearchInv Φ' (probeFinish s3).2 ∧ Cont Φ s0 Φ' (probeFinish s3).2 ∧ (probeFinish s3).2.inconsistent = false) := by
  have hE4 := hE3.of_sfr (classify_sf s3) (by unfold classify; dsimp only; split <;> rfl)
  obtain ⟨f5, n5⟩ := updateProbeLimit_sf s3.classify
  have hE5 := hE4.of_sfr f5 n5
  have hE6 := hE5.of_sfr (show SFr { s3.classify.updateProbeLimit with last := { s3.classify.updateProbeLimit.last with
    ticksProbe := s3.classify.updateProbeLimit.stats.search_ticks } } s3.classify.updateProbeLimit by sf_rfl) rfl
  have hE7 : PEnd Φ s0 { ({ s3.classify.updateProbeLimit with last := { s3.classify.updateProbeLimit.last with
      ticksProbe := s3.classify.updateProbeLimit.stats.search_ticks } } : Solver) with probing := false } := by
    rcases hE6 with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, fun e => ⟨(h2 e).1.withProbing false,
        (h2 e).2.trans ((IMono.withProbing _ false).cont ((h2 e).1.withProbing false).inv.core)⟩⟩
  exact finish_res hE7

theorem probe_ok (Φ : (Nat → Bool) → Prop) : ProbeOK Φ Solver.probe := by
  intro s hS hc hp hu0
  unfold probe probeStart
  -- the start of probing
  have hS1 : SFr (INC! s probings) s := by sf_rfl
  have hopt : s.options = ({ (INC! s probings) with probing := true } : Solver).options := rfl
  rw [hopt]
  generalize INC! s probings = s1 at hS1
  have hT2 := (hS1.searchInv hS).withProbing true
  have hM2 : IMono s { s1 with probing := true } := hS1.imono.trans (IMono.withProbing s1 true)
  have hC2 : Cont Φ s Φ { s1 with probing := true } := hM2.cont hT2.inv.core
  have hc2 : ({ s1 with probing := true } : Solver).inconsistent = false := by
    show s1.inconsistent = false; rw [Flg.inconsistent hS1.flg]; exact hc
  have hp2 : ({ s1 with probing := true } : Solver).propagate = ({ s1 with probing := true } : Solver).trailL.length := by
    show s1.propagate = s1.trailL.length; rw [hS1.same.propagate, hp]; simp [trailL, hS1.same.asg]
  have hu2 : ({ s1 with probing := true } : Solver).level = 0 →
      ({ s1 with probing := true } : Solver).asg.unflushed = 0 := by
    show s1.level = 0 → s1.asg.unflushed = 0; rw [hS1.same.level, hS1.same.asg]; exact hu0
  generalize hs2 : ({ s1 with probing := true } : Solver) = s2 at hT2 hM2 hC2 hc2 hp2 hu2
  have hE2 : PEnd Φ s s2 := Or.inr ⟨fun e => by rw [hc2] at e; simp at e, fun _ => ⟨hT2, hC2⟩⟩
  have hR2 : PRes Φ s (unlessNP backtrackPropagateAndFlushTrail s2) := by
    unfold unlessNP
    cases hn : s2.notPorted
    · simp only [Bool.false_eq_true, ite_false]
      obtain ⟨b1, b2⟩ := bpft_spec hT2 hp2
      rcases b2 with hn' | ⟨a, b, c, d⟩
      · exact Or.inl hn'
      · rcases bpft_unflushed s2 hu2 with hn' | hf
        · exact Or.inl hn'
        · exact Or.inr ⟨fun e => ⟨b1 e, d⟩, fun _ => ⟨a, hC2.trans (b.cont a.inv.core), d, c, hf d⟩⟩
    · simp only [ite_true]; exact Or.inl hn
  have hE3 := probeRounds_end s2 0 s2.options.proberounds hR2 hE2
  generalize probeRounds s2 0 s2.options.proberounds = s3 at hE3
  exact probeFinish_ok hE3

end Solver
end LeanKissat
