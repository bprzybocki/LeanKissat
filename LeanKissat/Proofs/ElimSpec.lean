import LeanKissat.Proofs.ProbeSpec
import LeanKissat.Proofs.ElimResumeInv
import LeanKissat.Proofs.ElimG

/-!
# Variable elimination (`kissat_eliminate`)

`elimDense_spec`: from a propagated root-level state, entering dense mode, the elimination rounds and
resuming sparse mode give a refuted state or a search state with fewer models (or a flagged state).
`eliminate_ok`: the elimination procedure meets `ProbeOK`.
-/

namespace LeanKissat
namespace Solver

section ElimSpec
variable {Φ : (Nat → Bool) → Prop}

/-- Every watch of the state after `flushLargeWatches` is binary. -/
theorem flushLargeWatches_allBin {E : Solver} (hS : SearchInv Φ E) : AllBinW E.flushLargeWatches := by
  obtain ⟨-, -, F2, F3, -, -⟩ := flushLargeWatches_spec hS.inv hS.marks
  have hW := hS.inv.ws
  intro l
  by_cases hl' : l.toNat < 2 * E.vars.toNat
  · obtain ⟨g1, g2⟩ := F2 l.toNat hl'
    apply allBin_of_parse _ g2
    rw [g1]
    intro e he; obtain ⟨o, -, rfl⟩ := List.mem_map.mp he; exact ⟨o, rfl⟩
  · have e3 := F3 l.toNat (by omega)
    have hw := hW.words l
    have hh := hW.high l (by omega)
    unfold watchesOf at hw ⊢; rw [e3]
    apply allBin_of_parse _ hw
    intro e he; unfold entries watchesOf at hh; rw [hh] at he; simp at he

/-- The dense part of `eliminate` from a propagated root-level state `E`. -/
theorem elimDense_spec {E : Solver} (hS : SearchInv Φ E) (hl : E.level = 0) (hp : E.propagate = E.trailL.length)
    (hu : E.asg.unflushed = 0) (hc : E.inconsistent = false) :
    (({ E.flushLargeWatches with watching := false } : Solver).eliminateVariablesG.resumeSparseModeElimG.inconsistent
        = true → ¬ ∃ β, Φ β) ∧
    (({ E.flushLargeWatches with watching := false } : Solver).eliminateVariablesG.resumeSparseModeElimG.inconsistent
        = false →
      Flagged ({ E.flushLargeWatches with watching := false } : Solver).eliminateVariablesG.resumeSparseModeElimG ∨
      (SearchInv Φ ({ E.flushLargeWatches with watching := false } : Solver).eliminateVariablesG.resumeSparseModeElimG ∧
        CovRel E ({ E.flushLargeWatches with watching := false } : Solver).eliminateVariablesG.resumeSparseModeElimG)) := by
  obtain ⟨D0, -, -⟩ := di_entry hS hl hp hu hc hS.x
  obtain ⟨F0, -⟩ := flushLargeWatches_spec hS.inv hS.marks
  have hB := flushLargeWatches_allBin hS
  have ht := trail_empty_root hS.inv hu hl
  have hO : OptsOK E := hS.imp.2.2.2.2
  generalize hd : ({ E.flushLargeWatches with watching := false } : Solver) = d at D0
  have hdE : d = { E with
      watches := E.flushLargeWatches.watches, flags := E.flushLargeWatches.flags,
      stats := E.flushLargeWatches.stats, watching := false } := by
    rw [← hd]; conv => lhs; rw [F0]
  have hdc : d.inconsistent = false := by rw [hdE]; exact hc
  have hdp : d.propagate = 0 := by
    rw [hdE]; show E.propagate = 0; rw [hp, ht]; rfl
  have hdtr : d.trailL = E.trailL := by rw [hdE]; rfl
  have hdB : AllBinW d := by
    rw [← hd]; intro l w hw; exact hB l w hw
  have hRI : RInv Φ E d d := by
    refine ⟨fun e => by rw [hdc] at e; simp at e, fun _ => ?_, fun _ => hdB, fun _ _ => D0.cov.covRel,
      fun _ j => ?_, fun _ => rfl, fun _ => rfl, fun _ e => e, fun _ => by rw [hdp, hdtr, ht]; rfl⟩
    · rw [hdp]; exact D0.recov (CovP.of trivial)
    · rw [hdE]; exact hS.marks.1 j
  have hocc : d.options.eliminateocclim < 2 ^ 31 := by rw [hdE]; exact hO.eliminateocclim
  have hsub : d.options.subsumeocclim < MAX_SIZE_T := by rw [hdE]; exact hO.subsumeocclim
  have R := eliminateVariables_spec hocc hsub d hdc hRI
  generalize d.eliminateVariablesG = t at R
  by_cases hti : t.inconsistent = true
  · have e : t.resumeSparseModeElimG = t := by unfold resumeSparseModeElimG; rw [ite_eq_left hti]
    rw [e]
    exact ⟨R.unsat, fun h => by rw [hti] at h; exact absurd h (by simp)⟩
  have htc : t.inconsistent = false := by simpa using hti
  obtain ⟨r1, r2, -, -, r5, -⟩ := resumeSparseModeElim_spec (R.di htc) (R.prop htc) (R.bin htc) (R.clean htc)
  refine ⟨r1, fun hi => ?_⟩
  obtain ⟨g1, -, g3⟩ := r2 hi
  cases ho : t.outOfResources
  · exact Or.inr ⟨g1, (R.cov htc ho).trans g3⟩
  · exact Or.inl (Or.inr (Or.inl (by rw [r5, ho])))


/-- After `backtrack_propagate_and_flush_trail` a consistent state stays consistent unless the port
  stopped. -/
theorem bpft_consistent {s : Solver} (hS : SearchInv Φ s) (hc : s.inconsistent = false) :
    s.backtrackPropagateAndFlushTrailG.notPorted = true ∨ s.backtrackPropagateAndFlushTrailG.inconsistent = false := by
  unfold backtrackPropagateAndFlushTrailG
  split
  · rename_i hlv
    have hl0 : s.level ≠ 0 := by simpa using hlv
    unfold backtrackInConsistentState
    have h1 := updateTargetAndBestPhases_sf s
    have hS1 := h1.searchInv hS
    have hl1 : s.updateTargetAndBestPhases.level ≠ 0 := by rw [h1.same.level]; exact hl0
    obtain ⟨b1, -, -⟩ := backtrack0_spec hS1 hl1
    have hfb : Flg (s.updateTargetAndBestPhases.backtrackWithoutUpdatingPhases 0) = Flg s :=
      (flg_of_anaSide (backtrack_anaSide _ 0)).trans h1.flg
    dsimp only
    generalize s.updateTargetAndBestPhases.backtrackWithoutUpdatingPhases 0 = b at b1 hfb ⊢
    have hbc : b.inconsistent = false := by rw [Flg.inconsistent hfb]; exact hc
    have key : (if b.probing then b.probingPropagateG none true else b.searchPropagateG).2 = none →
        (if b.probing then b.probingPropagateG none true else b.searchPropagateG).1.inconsistent = false := by
      have hsd := searchPropagate_side b1.inv b1.invS
      split
      · obtain ⟨e1, e2, -⟩ := probingPropagate_sf b
        intro h; rw [Flg.inconsistent e2.flg]; rw [e1] at h; rw [hsd.2.2.2.2.1 h]; exact hbc
      · intro h; rw [hsd.2.2.2.2.1 h]; exact hbc
    generalize (if b.probing then b.probingPropagateG none true else b.searchPropagateG) = R at key ⊢
    obtain ⟨t, res⟩ := R
    cases res with
    | none => right; simp only [Option.isSome_none, Bool.false_eq_true, ite_false]; exact key rfl
    | some c => left; simp only [Option.isSome_some, ite_true]
  · exact Or.inr hc

/-! ### The end of `kissat_eliminate` -/

/-- The state at the end of elimination. -/
def EEnd (Φ : (Nat → Bool) → Prop) (s0 X : Solver) : Prop :=
  (X.inconsistent = true → ¬ ∃ β, Φ β) ∧ (X.inconsistent = false → Flagged X ∨ (SearchInv Φ X ∧ Cont Φ s0 Φ X))

theorem EEnd.of_sfr {s0 X X' : Solver} (h : EEnd Φ s0 X) (hs : SFr X' X) (hf : FlagM X' X) : EEnd Φ s0 X' := by
  refine ⟨fun e => h.1 (by rw [← Flg.inconsistent hs.flg]; exact e), fun e => ?_⟩
  rw [Flg.inconsistent hs.flg] at e
  rcases h.2 e with g | ⟨g1, g2⟩
  · exact Or.inl (hf.flagged g)
  · exact Or.inr ⟨hs.searchInv g1, g2.trans (hs.imono.cont (hs.searchInv g1).inv.core)⟩

theorem updateEliminateLimit_sf (s : Solver) : SFr s.updateEliminateLimit s ∧ FlagM s.updateEliminateLimit s := by
  unfold updateEliminateLimit
  split
  · exact ⟨SFr.refl _, FlagM.refl _⟩
  · dsimp only
    have h := conflictsPlus_sf s (s.updateConflictLimitDelta s.options.eliminateint s.stats.eliminations
      (kNlogpown · 2) true (UInt64.ofNat s.options.eliminateint))
    have hf := conflictsPlus_fm s (s.updateConflictLimitDelta s.options.eliminateint s.stats.eliminations
      (kNlogpown · 2) true (UInt64.ofNat s.options.eliminateint))
    generalize s.conflictsPlus _ = R at h hf ⊢
    obtain ⟨lim, u⟩ := R
    exact ⟨(show SFr { u with limits := { u.limits with eliminateConflicts := lim } } u by sf_rfl).trans h,
      (show FlagM { u with limits := { u.limits with eliminateConflicts := lim } } u by fm_rfl).trans hf⟩

theorem elimFinish_res {s0 X : Solver} (hX : EEnd Φ s0 X) :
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
    exact hX.1 hb.1
  · split
    · right; rfl
    · left; rfl
  · cases hi : X.inconsistent
    · rcases hX.2 hi with g | ⟨g1, g2⟩
      · exact Or.inl g
      · exact Or.inr ⟨Φ, g1, g2, rfl⟩
    · cases hn : X.notPorted
      · rw [hi, hn] at e; simp at e
      · exact Or.inl (Or.inr (Or.inr hn))

end ElimSpec

/-- The last stages of `kissat_eliminate`. -/
def elimTail (s2 : Solver) : UInt32 × Solver :=
  let s := s2.classify
  let s := s.updateEliminateLimit
  let s := { s with last := { s.last with ticksEliminate := s.stats.search_ticks } }
  (if s.inconsistent && !s.notPorted then 20 else 0, s)

theorem eliminate_eq (s : Solver) : Solver.eliminateG s = elimTail (INC! s eliminations).eliminateCoreG := by
  unfold eliminateG; rfl

/-- The kitten is not part of the search invariant. -/
theorem searchInv_initMapAndKitten {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) :
    SearchInv Φ s.initMapAndKitten := by
  unfold initMapAndKitten
  split
  · exact h
  · have hf : SFr { s with kitten := ⟨Kitten.kittenEmbedded s.kittenEmbedding, Kitten.KInv.kittenEmbedded _⟩ } s := by
      sf_rfl
    exact hf.searchInv h

theorem covRel_initMapAndKitten (b : Solver) : CovRel b b.initMapAndKitten := by
  unfold initMapAndKitten
  split
  · exact CovRel.refl b
  · exact CovRel.of_tau (s := b) (fun _ hτ => ⟨hτ.neg, fun d hd => hτ.irr d hd, fun y hy => hτ.roots y hy⟩) rfl rfl rfl

/-- `reset_map_and_kitten`: the kitten is not part of the invariant, and running out of resources
  in kitten flags the state. -/
theorem EEnd.reset {Φ : (Nat → Bool) → Prop} {s0 X : Solver} (h : EEnd Φ s0 X) : EEnd Φ s0 X.resetMapAndKitten := by
  unfold resetMapAndKitten
  dsimp only
  split
  · exact ⟨fun e => h.1 e, fun _ => Or.inl (Or.inr (Or.inl rfl))⟩
  · exact h.of_sfr (by sf_rfl) (by fm_rfl)

/-- The state after `eliminateCoreG`. -/
theorem elimCore_end {Φ : (Nat → Bool) → Prop} {s : Solver} (hS : SearchInv Φ s) (hc : s.inconsistent = false)
    (hp : s.propagate = s.trailL.length) (hu0 : s.level = 0 → s.asg.unflushed = 0) :
    EEnd Φ s (INC! s eliminations).eliminateCoreG := by
  have hS1 : SFr (INC! s eliminations) s := by sf_rfl
  generalize INC! s eliminations = s1 at hS1 ⊢
  have hT1 := hS1.searchInv hS
  have hc1 : s1.inconsistent = false := by rw [Flg.inconsistent hS1.flg]; exact hc
  have hp1 : s1.propagate = s1.trailL.length := by
    rw [hS1.same.propagate, hp]; simp [trailL, hS1.same.asg]
  have hu1 : s1.level = 0 → s1.asg.unflushed = 0 := by rw [hS1.same.level, hS1.same.asg]; exact hu0
  have hC1 : Cont Φ s Φ s1 := hS1.imono.cont hT1.inv.core
  unfold eliminateCoreG
  obtain ⟨b1, b2⟩ := bpft_spec hT1 hp1
  have bu := bpft_unflushed s1 hu1
  have bc := bpft_consistent hT1 hc1
  generalize s1.backtrackPropagateAndFlushTrailG = b at b1 b2 bu bc
  by_cases hn : b.notPorted = true
  · rw [ite_eq_left hn]
    exact ⟨b1, fun _ => Or.inl (Or.inr (Or.inr hn))⟩
  rw [ite_eq_right hn]
  have hn' : b.notPorted = false := by simpa using hn
  rcases b2 with h | ⟨bS, bM, bp, bl⟩
  · exact absurd h hn
  rcases bu with h | bu
  · exact absurd h hn
  have hbc : b.inconsistent = false := by
    rcases bc with h | h
    · exact absurd h hn
    · exact h
  have hk : ∀ x : Solver, (x = b ∨ ∃ k, x = { b with kitten := k }) → x.level = b.level ∧ x.propagate = b.propagate ∧
      x.trailL = b.trailL ∧ x.asg = b.asg ∧ x.inconsistent = b.inconsistent := by
    rintro x (rfl | ⟨k, rfl⟩) <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := hk b.initMapAndKitten (by
    unfold initMapAndKitten; split
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩)
  obtain ⟨d1, d2⟩ := elimDense_spec (searchInv_initMapAndKitten bS) (k1.trans bl) (by rw [k2, k3]; exact bp)
    (by rw [k4]; exact bu bl) (k5.trans hbc)
  refine EEnd.reset ⟨d1, fun e => ?_⟩
  rcases d2 e with g | ⟨g1, g2⟩
  · exact Or.inl g
  · exact Or.inr ⟨g1, hC1.trans ⟨id, (bM.cov bS.inv.core).trans ((covRel_initMapAndKitten b).trans g2)⟩⟩

theorem elimTail_spec {Φ : (Nat → Bool) → Prop} {s s2 : Solver} (hE : EEnd Φ s s2) :
    ((elimTail s2).1 = 20 → ¬ ∃ β, Φ β) ∧ ((elimTail s2).1 = 0 ∨ (elimTail s2).1 = 20) ∧
    ((elimTail s2).1 = 0 → Flagged (elimTail s2).2 ∨ ∃ Φ', SearchInv Φ' (elimTail s2).2 ∧
      Cont Φ s Φ' (elimTail s2).2 ∧ (elimTail s2).2.inconsistent = false) := by
  unfold elimTail
  dsimp only
  have hE3 := hE.of_sfr (classify_sf s2) (classify_fm s2)
  have hU := updateEliminateLimit_sf s2.classify
  have hE4 := hE3.of_sfr hU.1 hU.2
  have hE5 := hE4.of_sfr (show SFr { s2.classify.updateEliminateLimit with last := { s2.classify.updateEliminateLimit.last with
    ticksEliminate := s2.classify.updateEliminateLimit.stats.search_ticks } } s2.classify.updateEliminateLimit by sf_rfl)
    (by fm_rfl)
  exact elimFinish_res hE5

/-- Elimination keeps the search invariants. -/
theorem eliminate_ok (Φ : (Nat → Bool) → Prop) : ProbeOK Φ Solver.eliminateG := by
  intro s hS hc hp hu0
  rw [eliminate_eq s]
  exact elimTail_spec (elimCore_end hS hc hp hu0)

end Solver
end LeanKissat
