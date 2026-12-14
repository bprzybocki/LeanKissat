import LeanKissat.Proofs.ProbeTransitive
import LeanKissat.Proofs.VivifyRound
import LeanKissat.Proofs.SubstRoundSpec
import LeanKissat.Proofs.ProbeBBLev
import LeanKissat.Proofs.FactorSpec

/-!
# Probing (`kissat_probe`)

`probe_ok`: the probing procedure (backbone computation and transitive reduction) meets `ProbeOK`.
During probing the state is at the root, propagated and flushed (`PGood`); every technique keeps
`PGood` or stops at an unported procedure or a failed check (`notPorted`). Factorization changes the
formula (extension variables), so across the rounds the formula is one that continues the formula
before probing (`PResX`).
-/

namespace LeanKissat
namespace Solver

/-! ### The entries of the unported techniques -/

theorem sfr_delays (t : Solver) (d : Delays) : SFr { t with delays := d } t := by sf_rfl

theorem sfr_lcw (t : Solver) (b : Bool) : SFr { t with largeClausesWatchedAfterBinaryClauses := b } t := by sf_rfl

theorem congruenceEntry_cases (t : Solver) :
    SFr t.congruenceEntry.2 t ∨ t.congruenceEntry.2.notPorted = true := by
  unfold congruenceEntry
  dsimp only
  repeat' split
  all_goals first | exact Or.inl (SFr.refl _) | exact Or.inr rfl | exact Or.inl (sfr_delays _ _)

theorem sweepEntry_cases (t : Solver) : SFr t.sweepEntry.2 t ∨ t.sweepEntry.2.notPorted = true := by
  unfold sweepEntry
  dsimp only
  repeat' split
  all_goals first | exact Or.inl (SFr.refl _) | exact Or.inr rfl | exact Or.inl (sfr_delays _ _)

theorem congruenceEntry_ok (Φ : (Nat → Bool) → Prop) (s0 : Solver) :
    PStepOK Φ s0 (fun t => t.congruenceEntry.2) :=
  PStepOK.of_sfr congruenceEntry_cases
theorem sweepEntry_ok (Φ : (Nat → Bool) → Prop) (s0 : Solver) : PStepOK Φ s0 (fun t => t.sweepEntry.2) :=
  PStepOK.of_sfr sweepEntry_cases
theorem substitute_ok (Φ : (Nat → Bool) → Prop) (s0 : Solver) : PStepOK Φ s0 (substituteG false) :=
  substitute_ok' Φ s0 false

theorem vivify_ok (Φ : (Nat → Bool) → Prop) (s0 : Solver) : PStepOK Φ s0 vivifyG :=
  vivify_ok' Φ s0

/-! ### The rounds -/

theorem bpft_root (s : Solver) (h : s.level = 0) : s.backtrackPropagateAndFlushTrailG = s := by
  unfold backtrackPropagateAndFlushTrailG; rw [ite_eq_right (by simp [h])]

theorem bpft_ok (Φ : (Nat → Bool) → Prop) (s0 : Solver) : PStepOK Φ s0 backtrackPropagateAndFlushTrailG := by
  intro t _ h
  have hl : t.level = 0 := by
    cases hinc : t.inconsistent
    · exact (h.2 hinc).2.2.1
    · exact (h.1 hinc).2
  rw [bpft_root t hl]; exact Or.inr h

variable {J0 J : Solver → Prop} {Kb : Solver → Array Lit → Nat → Array Lit → Prop} {Kt : Solver → Prop}
  {KSt : UInt32 → Solver → Prop}

theorem probeRound_res (H : ProbeHooksG J0 J Kb Kt KSt) (hKl : ∀ {s c f u}, Kb s c f u → LcwOK s)
    {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (ht : J0 t)
    (h : PResX Φ s0 (unlessNP backtrackPropagateAndFlushTrailG t)) : PResX Φ s0 (probeRoundG H t ht) := by
  unfold probeRoundG
  dsimp only
  refine facStep_resX (h.lift fun Φ s0 h => ?_) _
  exact bbStep_res H.hbb hKl _ (trStep_res H.htr _
    (unlessNP_res (substitute_ok Φ s0) (unlessNP_res (sweepEntry_ok Φ s0) (unlessNP_res (vivify_ok Φ s0)
    (bbStep_res H.hbb hKl _ (unlessNP_res (substitute_ok Φ s0) (unlessNP_res (congruenceEntry_ok Φ s0) h)))))))

/-- The state after the probing rounds. -/
def PEnd (Φ : (Nat → Bool) → Prop) (s0 t : Solver) : Prop :=
  t.notPorted = true ∨ ((t.inconsistent = true → ¬ ∃ β, Φ β) ∧
    (t.inconsistent = false → ∃ Φ', SearchInv Φ' t ∧ Cont Φ s0 Φ' t))

theorem PResX.toEnd {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : PResX Φ s0 t) : PEnd Φ s0 t := by
  rcases h with h | h
  · exact Or.inl h
  · refine Or.inr ⟨fun e => (h.1 e).1, fun e => ?_⟩
    obtain ⟨Φ', a, b, -⟩ := h.2 e
    exact ⟨Φ', a, b⟩

theorem probeRounds_end (H : ProbeHooksG J0 J Kb Kt KSt) (hKl : ∀ {s c f u}, Kb s c f u → LcwOK s)
    {Φ : (Nat → Bool) → Prop} {s0 : Solver} (t : Solver)
    (ht : J0 t) (r m : Nat) (h1 : PResX Φ s0 (unlessNP backtrackPropagateAndFlushTrailG t)) (h2 : PEnd Φ s0 t) :
    PEnd Φ s0 (probeRoundsG H t ht r m) := by
  rw [probeRoundsG]
  split
  · dsimp only
    have hr := probeRound_res H hKl ht h1
    split
    · exact hr.toEnd
    · exact probeRounds_end H hKl _ _ (r + 1) m (unlessNP_resX bpft_ok hr) hr.toEnd
  · exact h2
termination_by m - r

theorem PEnd.of_sfr {Φ : (Nat → Bool) → Prop} {s0 t t' : Solver} (h : PEnd Φ s0 t) (hs : SFr t' t)
    (hn : t'.notPorted = t.notPorted) : PEnd Φ s0 t' := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl (by rw [hn]; exact h)
  · refine Or.inr ⟨fun e => h1 (by rw [← Flg.inconsistent hs.flg]; exact e), fun e => ?_⟩
    rw [Flg.inconsistent hs.flg] at e
    obtain ⟨Φ', a, b⟩ := h2 e
    exact ⟨Φ', hs.searchInv a, b.trans (hs.imono.cont (hs.searchInv a).inv.core)⟩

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
        obtain ⟨Φ', a, b⟩ := h2 hi
        exact Or.inr ⟨Φ', a, b, hi⟩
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
    · refine Or.inr ⟨h1, fun e => ?_⟩
      obtain ⟨Φ', a, b⟩ := h2 e
      exact ⟨Φ', a.withProbing false, b.trans ((IMono.withProbing _ false).cont (a.withProbing false).inv.core)⟩
  exact finish_res hE7

/-- The start of probing. -/
theorem probeStart_res {Φ : (Nat → Bool) → Prop} {s : Solver} (hS : SearchInv Φ s) (hc : s.inconsistent = false)
    (hp : s.propagate = s.trailL.length) (hu0 : s.level = 0 → s.asg.unflushed = 0) :
    PRes Φ s (unlessNP backtrackPropagateAndFlushTrailG s.probeStart) ∧ PEnd Φ s s.probeStart := by
  unfold probeStart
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
  have hE2 : PEnd Φ s s2 := Or.inr ⟨fun e => by rw [hc2] at e; simp at e, fun _ => ⟨Φ, hT2, hC2⟩⟩
  have hR2 : PRes Φ s (unlessNP backtrackPropagateAndFlushTrailG s2) := by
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
  exact ⟨hR2, hE2⟩

theorem probe_ok (H : ProbeHooksG J0 J Kb Kt KSt) (hKl : ∀ {s c f u}, Kb s c f u → LcwOK s)
    (Φ : (Nat → Bool) → Prop) :
    ∀ s (h : J0 s.probeStart), ProbeAt Φ s (s.probeG H h) := by
  intro s h hS hc hp hu0
  obtain ⟨hR2, hE2⟩ := probeStart_res hS hc hp hu0
  unfold probeG
  exact probeFinish_ok (probeRounds_end H hKl _ h 0 _ hR2.x hE2)

/-! ### The erased invariants of probing -/

/-- The invariant of the backbone rounds. -/
def KbI (s : Solver) (c : Array Lit) (f : Nat) (u : Array Lit) : Prop :=
  ∃ Φ s0, RStart Φ s0 s ∧ CandOK s c ∧ (∀ x ∈ u.toList, Implied Φ [x]) ∧ f = u.size ∧ LcwOK s

/-- The invariant between the probes of transitive reduction. -/
def KtI (s : Solver) : Prop := ∃ Φ s0, RStart Φ s0 s

/-- The invariant during the probes of the two literals of `idx`. -/
def KStI (idx : UInt32) (s : Solver) : Prop :=
  ∃ Φ s0, RStart Φ s0 s ∧ idx.toNat < s.vars.toNat ∧ nvF s.flags s.asg idx.toNat = false

/-- The invariant between the probing techniques. -/
def JI (t : Solver) : Prop := ∃ Φ s0, PRes Φ s0 t

/-- The invariant at the start of a probing round. -/
def J0I (t : Solver) : Prop := JI (unlessNP backtrackPropagateAndFlushTrailG t)

theorem JI.step {f : Solver → Solver} (hf : ∀ Φ s0, PStepOK Φ s0 f) {t : Solver} (h : JI t) :
    JI (unlessNP f t) := by
  obtain ⟨Φ, s0, h⟩ := h; exact ⟨Φ, s0, unlessNP_res (hf Φ s0) h⟩

theorem JI.facPre {t : Solver} (h : JI t) (hn : t.notPorted = false) : FactorPre t := by
  obtain ⟨Φ, s0, h | h⟩ := h
  · rw [hn] at h; exact absurd h (by decide)
  · exact factorPre_of h hn

theorem JI.facStep {t : Solver} (h : JI t) (hc : t.notPorted = false → FactorPre t) : JI (facStep t hc) := by
  obtain ⟨Φ, s0, h⟩ := h; exact (facStep_resX h.x hc).ex

theorem JI.rstart {t : Solver} (h : JI t) (hn : t.notPorted = false) (hi : t.inconsistent = false) :
    ∃ Φ s0, RStart Φ s0 t := by
  obtain ⟨Φ, s0, h | h⟩ := h
  · rw [hn] at h; exact absurd h (by decide)
  · obtain ⟨a, b, c, d, e⟩ := h.2 hi
    exact ⟨Φ, s0, hi, a, b, c, d, e⟩

theorem kbI_lcw {s : Solver} {c : Array Lit} {f : Nat} {u : Array Lit} (hk : KbI s c f u) : LcwOK s := by
  obtain ⟨_, _, _, _, _, _, hl⟩ := hk; exact hl

theorem BBI.lcwOK {Φ : (Nat → Bool) → Prop} {S x : Solver} (h : BBI Φ S x) (hl : LcwOK S) : LcwOK x := by
  have e1 : x.watches = S.watches := by
    have := congrArg Solver.watches h.strip; unfold stripBB at this; exact this
  have e2 : x.vars = S.vars := by
    have := congrArg Solver.vars h.strip; unfold stripBB at this; exact this
  intro e; rw [h.lcw] at e; rw [e1, e2]; exact hl e

/-- The certificate of the backbone analyses of a round. -/
theorem kbI_ana {s : Solver} {c : Array Lit} {f : Nat} {u : Array Lit} (hk : KbI s c f u) : BBCandPre c s := by
  obtain ⟨Φ, s0, hR, hC, -, -, hl⟩ := hk
  have hS := hR.inv
  have hST := trail_nil_of_unflushed hS.inv hR.level hR.unfl
  have hSp : s.propagate = 0 := by rw [hR.prop, hST]; rfl
  exact bbCandPre_of ⟨hS, hR.level, hST, hSp, hl⟩ hC (BBH.init hST hSp hS.clean hS.anaEmpty)

theorem bbHooks : BBHooksG KbI where
  bin := fun ⟨_, _, hR, _⟩ => hR.inv.binOK
  ana := kbI_ana
  round := by
    intro s c f u tl hb hk hs _
    obtain ⟨Φ, s0, hR, hC, hu, hf, hl⟩ := id hk
    have hS := hR.inv
    have hST := trail_nil_of_unflushed hS.inv hR.level hR.unfl
    have hSp : s.propagate = 0 := by rw [hR.prop, hST]; rfl
    have hL := bbCandLoop_spec ⟨hS, hR.level, hST, hSp, hl⟩ c hC tl f (c.size + 1) 0 #[] f u s hb (kbI_ana hk)
      (by omega) (BBH.init hST hSp hS.clean hS.anaEmpty) (fun _ h => by simp at h)
      ⟨hu, hf, by omega, fun k hk hk0 => by omega, fun j k hj hk hj0 _ _ => by omega⟩ (fun _ => hR.level)
    obtain ⟨-, e2⟩ := roundEnd_spec hR f _ hL
    obtain ⟨t1, t2, t3, t4, -⟩ := e2 hs
    exact ⟨Φ, s0, t1, t2, t3, t4, roundEndG_lcw f _ (hL.1.lcwOK hl)⟩

theorem trHooks : TRHooksG KtI KStI where
  flag := fun s idx ⟨Φ, s0, hR⟩ => ⟨Φ, s0, hR.of_sfr (sfr_setTr s idx)⟩
  start := by
    intro s idx ⟨Φ, s0, hR⟩ ha
    have hact : actF s.flags idx.toNat = true := by simpa [isActive, varFlags, actF] using ha
    exact ⟨Φ, s0, hR, hR.inv.act.core.bound _ hact, by unfold nvF; rw [hact]; rfl⟩
  bin := fun _ _ ⟨_, _, hR, _⟩ => hR.inv.binOK
  step := by
    intro idx sign s limit hb ⟨Φ, s0, hR, hi, hn⟩ hs hv hinc
    have hsm := hR.inv.inv.ws.varsBound
    have hidx : IDX (2 * idx + UInt32.ofNat sign) = idx := IDX_sign idx sign hs (by omega)
    have hval : s.ValidLit (2 * idx + UInt32.ofNat sign) := by unfold ValidLit; rw [hidx]; exact hi
    obtain ⟨-, r2, r3, r4⟩ := transitiveReduce_spec hR hb hval (unas_of_value hv) (by rw [hidx]; exact hn) limit
    exact ⟨Φ, s0, r2 hinc, by rw [r3]; exact hi, by rw [r4 _ hi]; exact hn⟩
  back := fun _ _ ⟨Φ, s0, hR, _⟩ => ⟨Φ, s0, hR⟩

theorem bbPre_of (u : Solver) (hu : JI u) (hl : u.notPorted = false → u.inconsistent = false → LcwOK u) :
    BBPre KbI u := by
  intro hn hi
  obtain ⟨Φ, s0, hR⟩ := hu.rstart hn hi
  have hR1 : RStart Φ s0 (INC! u backbone_computations) := hR.of_sfr (by sf_rfl)
  exact ⟨Φ, s0, hR1, schedule_candOK hR1.inv.inv.ws.varsBound, by simp, rfl, hl hn hi⟩

/-- Substitution establishes the binaries-first watch lists when it sets the flag. -/
theorem subst_lcw' (complete : Bool) (t : Solver) (ht : JI t) : (unlessNP (substituteG complete) t).notPorted = false →
    (unlessNP (substituteG complete) t).inconsistent = false → LcwOK (unlessNP (substituteG complete) t) := by
  intro hn hi
  by_cases h : t.notPorted = true
  · simp [unlessNP, h] at hn
  · have h' : t.notPorted = false := by simpa using h
    simp only [unlessNP, h', Bool.false_eq_true, ↓reduceIte] at hi ⊢
    obtain ⟨Φ, s0, hP | hP⟩ := ht
    · rw [h'] at hP; exact absurd hP (by decide)
    · exact substituteG_lcw h' hP hi

theorem subst_lcw (t : Solver) (ht : JI t) : (unlessNP (substituteG false) t).notPorted = false →
    (unlessNP (substituteG false) t).inconsistent = false → LcwOK (unlessNP (substituteG false) t) :=
  subst_lcw' false t ht

theorem trStepG_inc {K : Solver → Prop} {KS : UInt32 → Solver → Prop} (hT : TRHooksG K KS) {t : Solver}
    (hc : t.notPorted = false → t.inconsistent = false → K t.prioritizeBinaries) :
    (trStepG hT t hc).notPorted = false → (trStepG hT t hc).inconsistent = false →
      t.notPorted = false ∧ t.inconsistent = false := by
  intro hn hi
  unfold trStepG at hn hi
  by_cases h : t.notPorted = true
  · rw [dite_eq_left h] at hn; rw [h] at hn; exact absurd hn (by decide)
  · rw [dite_eq_right h] at hi
    refine ⟨by simpa using h, ?_⟩
    unfold transitiveReductionG at hi
    by_cases h2 : t.inconsistent = true
    · rw [dite_eq_left h2] at hi; rw [h2] at hi; exact absurd hi (by decide)
    · simpa using h2

theorem probe_tr (t : Solver) (h : JI t) (hn : t.notPorted = false) (hi : t.inconsistent = false) :
    KtI t.prioritizeBinaries := by
  obtain ⟨Φ, s0, hR⟩ := h.rstart hn hi
  exact ⟨Φ, s0, (prioritize_rstart hR).1⟩

theorem probe_bbKeep (t : Solver) (hb : BBPre KbI t) (ht : JI t) : JI (bbStepG bbHooks t hb) := by
  obtain ⟨Φ, s0, h⟩ := id ht; exact ⟨Φ, s0, bbStep_res bbHooks kbI_lcw _ h⟩

theorem probe_trKeep (t : Solver) (ht : JI t) : JI (trStepG trHooks t (probe_tr t ht)) := by
  obtain ⟨Φ, s0, h⟩ := id ht; exact ⟨Φ, s0, trStep_res trHooks _ h⟩

theorem probe_bbS (t : Solver) (ht : JI t) : BBPre KbI (unlessNP (substituteG false) t) :=
  bbPre_of _ (ht.step substitute_ok) (subst_lcw t ht)

/-- After transitive reduction, which keeps the binaries-first watch lists. -/
theorem probe_bbT (t : Solver) (ht : JI t)
    (hc : (unlessNP (substituteG false) t).notPorted = false → (unlessNP (substituteG false) t).inconsistent = false →
      KtI (unlessNP (substituteG false) t).prioritizeBinaries) :
    BBPre KbI (trStepG trHooks (unlessNP (substituteG false) t) hc) := by
  have h7 : JI (unlessNP (substituteG false) t) := ht.step substitute_ok
  refine bbPre_of _ (probe_trKeep _ h7) ?_
  intro hn hi
  obtain ⟨n7, i7⟩ := trStepG_inc trHooks hc hn hi
  obtain ⟨Φ, s0, hP⟩ := id h7
  exact trStepG_lcw trHooks hc hP (subst_lcw t ht n7 i7)

/-- The erased invariants of the probing rounds. -/
theorem probeHooks : ProbeHooksG J0I JI KbI KtI KStI where
  first := fun _ h => h
  cong := fun _ h => h.step congruenceEntry_ok
  subst := fun _ h => h.step substitute_ok
  viv := fun _ h => h.step vivify_ok
  sweep := fun _ h => h.step sweepEntry_ok
  facPre := fun _ h => h.facPre
  factor := fun _ h => h.facStep _
  hbb := bbHooks
  bbS := probe_bbS
  bbT := fun t ht => probe_bbT t ht _
  bbKeep := probe_bbKeep
  htr := trHooks
  tr := probe_tr
  trKeep := probe_trKeep
  last := fun _ h => h.step bpft_ok

/-- The invariant at the start of probing from a propagated state of the search loop. -/
theorem j0_probeStart {Φ : (Nat → Bool) → Prop} {s : Solver} (hS : SearchInv Φ s) (hc : s.inconsistent = false)
    (hp : s.propagate = s.trailL.length) (hu0 : s.level = 0 → s.asg.unflushed = 0) : J0I s.probeStart :=
  ⟨Φ, s, (probeStart_res hS hc hp hu0).1⟩

end Solver
end LeanKissat
