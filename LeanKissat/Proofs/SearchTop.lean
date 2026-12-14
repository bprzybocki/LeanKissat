import LeanKissat.Proofs.Lucky

/-!
# `kissat_search`: lucky phases, search initialization, the search loop
-/

namespace LeanKissat
namespace Solver


theorem initConflictLimit_sf (s : Solver) (n : Nat) (b : Bool) : SFr (s.initConflictLimit n b).2 s := by
  unfold initConflictLimit; exact conflictsPlus_sf _ _

theorem initModeLimit_sf (s : Solver) : SFr s.initModeLimit s := by
  unfold initModeLimit; split
  · dsimp only; sf_fields
  · exact SFr.refl _

theorem initLimitWith_sf (s : Solver) (e : Bool) (n : Nat) (b : Bool) (set : UInt64 → Solver → Solver)
    (hset : ∀ l u, SFr (set l u) u) : SFr (s.initLimitWith e n b set) s := by
  unfold initLimitWith; split
  · exact (hset _ _).trans (initConflictLimit_sf _ _ _)
  · exact SFr.refl _

theorem ite_sf (c : Bool) (f : Solver → Solver) (hf : ∀ u, SFr (f u) u) (u : Solver) :
    SFr (if c then f u else u) u := by
  split
  · exact hf u
  · exact SFr.refl _

theorem initLimits_sf (s : Solver) : SFr s.initLimits s := by
  unfold initLimits
  dsimp only
  refine (initLimitWith_sf _ _ _ _ _ (fun _ _ => by sf_rfl)).trans ?_
  refine (initLimitWith_sf _ _ _ _ _ (fun _ _ => by sf_rfl)).trans ?_
  refine (initModeLimit_sf _).trans ?_
  refine (ite_sf _ _ updateFocusedRestartLimit_sf _).trans ?_
  refine (initLimitWith_sf _ _ _ _ _ (fun _ _ => by sf_rfl)).trans ?_
  refine (initLimitWith_sf _ _ _ _ _ (fun _ _ => by sf_rfl)).trans ?_
  refine (initLimitWith_sf _ _ _ _ _ (fun _ _ => by sf_rfl)).trans ?_
  refine (initLimitWith_sf _ _ _ _ _ (fun _ _ => by sf_rfl)).trans ?_
  unfold initEnabled; sf_rfl

theorem classify_sf (s : Solver) : SFr s.classify s := by
  unfold classify; dsimp only; split <;> sf_rfl

theorem initTier_sf (s : Solver) (st : Nat) : SFr (s.initTier st) s := by
  unfold initTier; split
  · dsimp only; split <;> sf_rfl
  · exact SFr.refl _

theorem setSeed_sf (u : Solver) : SFr u.setSeed u := by unfold setSeed; sf_rfl
theorem searchesInc_fields (u : Solver) : SFrF u.searchesInc u := by
  unfold searchesInc; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
theorem initTiers_sf (u : Solver) : SFr u.initTiers u := (initTier_sf _ _).trans (initTier_sf _ _)

/-- The initial mode of `start_search` (stable iff `stable = 2`), with `kissat_update_scores`
  in stable mode. -/
theorem startMode_sf (s : Solver) (hn : s.vars.toNat < 2 ^ 30) (hs0 : s.stable = false) :
    SFr s.searchesInc.initAverages.classify.stableInit s := by
  have hF : SFrF s.searchesInc.initAverages.classify s :=
    (classify_sf _).fields.trans ((initAverages_sf _).fields.trans (searchesInc_fields s))
  have hX : s.searchesInc.initAverages.classify.queue = s.queue ∧
      s.searchesInc.initAverages.classify.scores = s.scores ∧
      s.searchesInc.initAverages.classify.flags = s.flags ∧ s.searchesInc.initAverages.classify.vars = s.vars := by
    unfold classify initAverages searchesInc modifyAverages; dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  generalize s.searchesInc.initAverages.classify = X at hF hX
  obtain ⟨hq, hh, hf, hv⟩ := hX
  unfold stableInit
  split
  · rename_i hst
    exact stableScores_sf s _ ((initReluctant_sf _).fields.trans hF) hq hh hf hv hst hn
  · rename_i hst
    exact toFocused_sf hF hq hh (by simpa using hst) hs0

theorem startSearch_sf (s : Solver) (hn : s.vars.toNat < 2 ^ 30) (hs0 : s.stable = false) :
    SFr s.startSearch s := by
  unfold startSearch
  exact (setSeed_sf _).trans ((initLimits_sf _).trans ((initTiers_sf _).trans (startMode_sf s hn hs0)))

/-- Leaving the search with every variable assigned (`kissat_stop_search` clears `stable`). -/
theorem stopSearch_sf (s : Solver) (hall : s.asg.unassigned = 0) : SFr s.stopSearch s := by
  unfold stopSearch
  exact SFrF.sfr ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
    (fun hA hD => hD.toFocused (hD.vq.focus_of_all (hA.all_assigned hall)))

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-- The stop flags only become set. -/
def FlagM (t s : Solver) : Prop :=
  (s.overflowed = true → t.overflowed = true) ∧ t.outOfResources = s.outOfResources ∧ t.notPorted = s.notPorted

theorem FlagM.refl (s : Solver) : FlagM s s := ⟨id, rfl, rfl⟩
theorem FlagM.trans {a b c : Solver} (h1 : FlagM a b) (h2 : FlagM b c) : FlagM a c :=
  ⟨fun h => h1.1 (h2.1 h), h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
theorem FlagM.flagged {s t : Solver} (h : FlagM t s) (hf : Flagged s) : Flagged t := by
  rcases hf with e | e | e
  · exact Or.inl (h.1 e)
  · exact Or.inr (Or.inl (by rw [h.2.1]; exact e))
  · exact Or.inr (Or.inr (by rw [h.2.2]; exact e))

macro "fm_rfl" : tactic => `(tactic| exact ⟨id, rfl, rfl⟩)

theorem conflictsPlus_fm (s : Solver) (d : UInt64) : FlagM (s.conflictsPlus d).2 s := by
  unfold conflictsPlus; dsimp only; split
  · exact ⟨fun _ => rfl, rfl, rfl⟩
  · fm_rfl

theorem initLimitWith_fm (s : Solver) (e : Bool) (n : Nat) (b : Bool) (set : UInt64 → Solver → Solver)
    (hset : ∀ l u, FlagM (set l u) u) : FlagM (s.initLimitWith e n b set) s := by
  unfold initLimitWith; split
  · exact (hset _ _).trans (conflictsPlus_fm _ _)
  · exact FlagM.refl _

theorem updateFocusedRestartLimit_fm (s : Solver) : FlagM s.updateFocusedRestartLimit s := by
  unfold updateFocusedRestartLimit; dsimp only
  exact (show FlagM { (s.conflictsPlus _).2 with limits := _ } (s.conflictsPlus _).2 by fm_rfl).trans
    (conflictsPlus_fm _ _)

theorem initModeLimit_fm (s : Solver) : FlagM s.initModeLimit s := by
  unfold initModeLimit; split
  · dsimp only
    exact (show FlagM _ (s.conflictsPlus _).2 by fm_rfl).trans (conflictsPlus_fm _ _)
  · exact FlagM.refl _

theorem ite_fm (c : Bool) (f : Solver → Solver) (hf : ∀ u, FlagM (f u) u) (u : Solver) :
    FlagM (if c then f u else u) u := by
  split
  · exact hf u
  · exact FlagM.refl _

theorem initLimits_fm (s : Solver) : FlagM s.initLimits s := by
  unfold initLimits
  dsimp only
  refine (initLimitWith_fm _ _ _ _ _ (fun _ _ => by fm_rfl)).trans ?_
  refine (initLimitWith_fm _ _ _ _ _ (fun _ _ => by fm_rfl)).trans ?_
  refine (initModeLimit_fm _).trans ?_
  refine (ite_fm _ _ updateFocusedRestartLimit_fm _).trans ?_
  refine (initLimitWith_fm _ _ _ _ _ (fun _ _ => by fm_rfl)).trans ?_
  refine (initLimitWith_fm _ _ _ _ _ (fun _ _ => by fm_rfl)).trans ?_
  refine (initLimitWith_fm _ _ _ _ _ (fun _ _ => by fm_rfl)).trans ?_
  refine (initLimitWith_fm _ _ _ _ _ (fun _ _ => by fm_rfl)).trans ?_
  unfold initEnabled; fm_rfl

theorem updateScoresLoop_fm (n : Nat) : ∀ (s : Solver) (i : Nat), FlagM (updateScoresLoop n s i) s := by
  intro s i
  fun_induction updateScoresLoop n s i with
  | case1 s i hi idx s' ih => exact ih.trans (by simp only [s']; split <;> fm_rfl)
  | case2 s i hi => exact FlagM.refl _

theorem startSearch_fm (s : Solver) : FlagM s.startSearch s := by
  unfold startSearch
  have h1 : ∀ u : Solver, FlagM u.setSeed u := fun u => by unfold setSeed; fm_rfl
  have h2' : ∀ (u : Solver) (st : Nat), FlagM (u.initTier st) u := fun u st => by
    unfold initTier; split
    · dsimp only; split <;> fm_rfl
    · fm_rfl
  have h2 : ∀ u : Solver, FlagM u.initTiers u := fun u => (h2' _ _).trans (h2' _ _)
  have h3 : ∀ u : Solver, FlagM u.stableInit u := fun u => by
    unfold stableInit; split
    · exact (updateScoresLoop_fm _ _ _).trans (by unfold initReluctant; fm_rfl)
    · exact FlagM.refl _
  have h4 : ∀ u : Solver, FlagM u.classify u := fun u => by unfold classify; dsimp only; split <;> fm_rfl
  have h5 : ∀ u : Solver, FlagM u.initAverages u := fun u => by unfold initAverages; fm_rfl
  have h6 : ∀ u : Solver, FlagM u.searchesInc u := fun u => by unfold searchesInc; fm_rfl
  exact (h1 _).trans ((initLimits_fm _).trans ((h2 _).trans ((h3 _).trans ((h4 _).trans ((h5 _).trans (h6 _))))))

theorem classify_fm (u : Solver) : FlagM u.classify u := by unfold classify; dsimp only; split <;> fm_rfl

theorem lucky_flagged (u : Solver) (h : Flagged u) : u.luckyP = (0, u) := by
  unfold luckyP
  split
  · rfl
  · rw [ite_eq_left (by rcases h with e | e | e <;> simp [e])]

theorem SATState.sfr {Φ : (Nat → Bool) → Prop} {s0 t u : Solver} (h : SATState Φ s0 t) (hu : SFr u t) :
    SATState Φ s0 u :=
  ⟨hu.same.sinv h.inv, fun c hc => by unfold InvS; rw [hu.same.invSAt, hu.same.propagate]; exact h.invS c ((hu.same.inDB c).mp hc),
   by rw [hu.same.propagate, h.prop]; simp [trailL, hu.same.asg], by rw [hu.same.asg]; exact h.unassigned,
   h.cov.trans (hu.imono.cov (hu.same.sinv h.inv).core), h.imp.flg hu.flg,
   h.act.of_dec hu.act hu.same.asg hu.same.vars hu.same.inDB hu.dec hu.fx hu.ukey⟩

end Solver
end LeanKissat
