import LeanKissat.Proofs.SweepLoop

/-!
# Sweeping keeps the invariants of probing

`sweep_res`: `kissat_sweep` keeps `PGood` with the same formula (the units and binary clauses it
adds are implied, and the substituted clauses are equivalent given the binary clauses), or stops.
-/

namespace LeanKissat
namespace Solver

variable {Φ : (Nat → Bool) → Prop}

/-- `LcwOK` for a state with the same flag, watch lists and variables. -/
theorem lcwOK_of_eq {t u : Solver} (h : LcwOK t)
    (e1 : u.largeClausesWatchedAfterBinaryClauses = t.largeClausesWatchedAfterBinaryClauses)
    (e2 : u.watches = t.watches) (e3 : u.vars = t.vars) : LcwOK u := by
  intro e; rw [e2, e3]; exact h (e1 ▸ e)

/-- The erased certificates of `kissat_sweep` (`SweepPre`) from the invariant of probing: the
scheduling chain and the hooks of the rounds with their invariant `SwLJ`. -/
theorem sweepPre_of {s0 t : Solver} (h : PGood Φ s0 t) (_hn : t.notPorted = false) : SweepPre t := by
  intro _ hc ht _
  obtain ⟨hS, -, -, -, -⟩ := h.2 hc
  have ch := sweepSched_chain t hS.inv.ws.varsBound hS.imp.2.2.2.2 (fun i hi => hS.act.core.bound i.toNat hi)
  exact ⟨ch, SwLJ Φ t t.vars.toNat, swHooks t _, swLJ_begin h hc ht ch, fun _ _ _ hJ => swLJ_fin hJ⟩

/-- The end of `kissat_sweep` keeps the invariant of probing or stops. -/
theorem sweepEnd_res {s0 t : Solver} (h : PGood Φ s0 t) (hi : t.inconsistent = false)
    (R : Solver × Sweeper × SKit × Nat) (hJ : SwLJ Φ t t.vars.toNat R.1 R.2.1 R.2.2.1)
    (hF : SweepFin R.1 R.2.1 R.2.2.1) : PRes Φ s0 (sweepEnd t R hF).2 := by
  unfold sweepEnd
  dsimp only
  split
  · exact Or.inl rfl
  · exact Or.inr ((swFinish_pgood h hi hJ hF.chain hF.fin).of_sfr (sweepDelay_sfr _ _ _))

/-- After the end of `kissat_sweep`, the large clauses are watched after the binary ones
(`kissat_resume_sparse_mode`). -/
theorem sweepEnd_lcw {t : Solver}
    (R : Solver × Sweeper × SKit × Nat) (hJ : SwLJ Φ t t.vars.toNat R.1 R.2.1 R.2.2.1)
    (hF : SweepFin R.1 R.2.1 R.2.2.1) :
    (sweepEnd t R hF).2.notPorted = false → (sweepEnd t R hF).2.inconsistent = false →
      LcwOK (sweepEnd t R hF).2 := by
  unfold sweepEnd
  dsimp only
  split
  · intro e; simp at e
  · intro _ hc
    have hd := sweepDelay_sfr (sweepFinish (unscheduleSweeping R.1 R.2.1 hF.chain) R.2.2.1 hF.fin)
      (sweepEliminated t.incSweep (sweepFinish (unscheduleSweeping R.1 R.2.1 hF.chain) R.2.2.1 hF.fin)).toNat
      R.2.2.2
    rw [Flg.inconsistent hd.flg] at hc
    obtain ⟨u1, -, -, -, u5⟩ := unscheduleSweeping_b (Φ := Φ) (S := CovRel t) (N := NR R.2.1) (t := R.1) R.2.1
      hF.chain
    by_cases hu : R.1.inconsistent = true
    · rw [sweepFinish_incons R.2.2.1 hF.fin (by rw [u1]; exact hu), (releaseKitten_incons _ _).1, u1, hu] at hc
      exact absurd hc (by decide)
    · obtain ⟨-, hB, -, -⟩ := hJ.2.2.2 (by simpa using hu)
      have hB' := u5 hB
      obtain ⟨-, F⟩ := sweepFinish_spec R.2.2.1 (by rw [← hB'.plen]; exact hB'.di.forget) hB'.plen hB'.marks hB'.nv
      obtain ⟨-, F2, -, -, -⟩ := F hF.fin
      exact lcwOK_of_eq (F2 hc).2.2.2.2 (by unfold sweepDelay; split <;> rfl) (by unfold sweepDelay; split <;> rfl)
        (by unfold sweepDelay; split <;> rfl)

/-- The main part of `kissat_sweep` (from `init_sweeper` to `release_sweeper`) keeps the invariant
of probing or stops, and watches the large clauses after the binary ones. -/
theorem sweepRun_res {s0 t : Solver} (h : PGood Φ s0 t) (hi : t.inconsistent = false)
    (ht : t.terminationFlagged = false) (H : SweepRunOK t) :
    PRes Φ s0 (sweepRun t H).2 ∧
      ((sweepRun t H).2.notPorted = false → (sweepRun t H).2.inconsistent = false → LcwOK (sweepRun t H).2) := by
  have hJ := sweepMainLoop_J (SwLJ Φ t t.vars.toNat) (swHooks t _) _ _ _ _ 0 H.loop rfl
    (swLJ_begin h hi ht H.chain)
  exact ⟨sweepEnd_res h hi _ hJ _, sweepEnd_lcw _ hJ _⟩

/-- `kissat_sweep` keeps the invariant of probing with the same formula, or stops. -/
theorem sweep_res {s0 t : Solver} (h : PGood Φ s0 t) (_hn : t.notPorted = false) (hc : SweepPre t) :
    PRes Φ s0 (t.sweep hc).2 := by
  unfold sweep
  split
  · exact Or.inr h
  split
  · exact Or.inr h
  dsimp only
  split
  · exact Or.inr h
  split
  · exact Or.inr (h.of_sfr (by sf_rfl))
  rename_i hi ht _
  exact (sweepRun_res h (by simpa using hi) (by simpa using ht) _).1

/-- `kissat_sweep` keeps large clauses watched after binary clauses. -/
theorem sweep_lcw {s0 t : Solver} (h : PGood Φ s0 t) (_hn : t.notPorted = false) (hc : SweepPre t)
    (hl : t.inconsistent = false → LcwOK t) :
    (t.sweep hc).2.notPorted = false → (t.sweep hc).2.inconsistent = false → LcwOK (t.sweep hc).2 := by
  unfold sweep
  split
  · exact fun _ e => hl e
  split
  · exact fun _ e => hl e
  dsimp only
  split
  · exact fun _ e => hl e
  split
  · exact fun _ e => lcwOK_of_eq (hl e) rfl rfl rfl
  rename_i hi ht _
  exact (sweepRun_res h (by simpa using hi) (by simpa using ht) _).2

/-- The sweeping step of probing (`kissat_sweep`, skipped after a stop) keeps `PRes`. -/
theorem swStep_res {s0 t : Solver} (h : PRes Φ s0 t) (hc : t.notPorted = false → SweepPre t) :
    PRes Φ s0 (swStep t hc) := by
  unfold swStep
  split
  · exact h
  · rename_i hn
    have hn' : t.notPorted = false := by simpa using hn
    rcases h with q | q
    · rw [hn'] at q; exact absurd q (by decide)
    · exact sweep_res q hn' _

end Solver
end LeanKissat
