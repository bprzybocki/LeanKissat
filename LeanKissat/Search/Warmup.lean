import LeanKissat.Search.Reduce

/-
Warming up saved phases by unit propagation (`warmup.c`) with beyond-conflict
propagation (`propbeyond.c`, i.e. `proplit.h` with
`CONTINUE_PROPAGATING_AFTER_CONFLICT`).
-/
namespace LeanKissat
namespace Solver

/-- The facts that bound `propagate_literals_beyond_conflicts` (erased; proved in `Exec`): an
  invariant `K` that caps the trail by the number of variables, survives propagating a trail
  literal and resetting the ticks; propagation keeps the number of variables. -/
structure BeyondHooks (K : Solver → Prop) : Prop where
  cap : ∀ s : Solver, K s → s.asg.trail.size ≤ s.vars.toNat
  step : ∀ (s : Solver) (i : Nat), K s → i < s.asg.trail.size → K (s.propagateLiteral none true (s.asg.trail.get! i)).1
  vars : ∀ (s : Solver) (lit : Lit), (s.propagateLiteral none true lit).1.vars = s.vars
  ticks : ∀ s : Solver, K s → K { s with ticks := 0 }

/-- Port of `propagate_literals_beyond_conflicts` (propbeyond.c): propagate all trail
  literals from position `i`, ignoring conflicts (`INC (warming_conflicts)` is a
  STATISTIC). Terminates since the trail stays below `vars` (the certificate `K`). -/
def propagateBeyondLoop {K : Solver → Prop} (hb : BeyondHooks K) (s : Solver) (hs : K s) (i : Nat) :
    Solver × Nat :=
  if h : i < s.asg.trail.size then
    let lit := s.asg.trail.get! i
    propagateBeyondLoop hb (s.propagateLiteral none true lit).1 (hb.step s i hs h) (i + 1)
  else (s, i)
termination_by s.vars.toNat - i
decreasing_by
  have h1 := hb.cap s hs
  have h2 := congrArg UInt32.toNat (hb.vars s (s.asg.trail.get! i))
  omega

/-- Port of `kissat_propagate_beyond_conflicts` (propbeyond.c). -/
def propagateBeyondConflicts {K : Solver → Prop} (hb : BeyondHooks K) (s : Solver) (hs : K s) : Solver :=
  let saved := s.propagate
  let (s, i) := propagateBeyondLoop hb { s with ticks := 0 } (hb.ticks s hs) s.propagate
  let s := { s with propagate := i }
  let propagated := UInt64.ofNat (i - saved)
  -- ADD (ticks, ...): STATISTIC
  let s := ADD! s propagations propagated
  ADD! s warming_propagations propagated

/-- During warm-up in stable mode the decision heuristics use the score heap only. -/
theorem DecPre.ofWarm {s : Solver} (hw : s.warming = true) (hs : s.stable = true) : DecPre s :=
  ⟨fun e => absurd (hw.symm.trans e) (by decide), fun e => absurd (hs.symm.trans e) (by decide)⟩

/-- The number of unassigned variables: the measure of the warm-up loop. -/
def unassignedVars (s : Solver) : Nat :=
  ((List.range s.vars.toNat).filter (fun i => s.asg.values.get! (2 * i) == 0)).length

/-- The facts the warm-up needs (erased; proved in `Exec`): an invariant `W` of the loop states,
  which gives the invariant `K` of beyond-conflict propagation after each decision, holds at the
  start and is kept by each decision and propagation; these also keep `warming` and `stable`, and
  assign at least one variable (the decision). -/
structure WarmHooks (K W : Solver → Prop) : Prop where
  beyond : BeyondHooks K
  dec : ∀ (s : Solver) (h : DecPre s), W s → s.asg.unassigned ≠ 0 → K (s.decide h)
  keep : ∀ (s : Solver) (h : DecPre s) (hw : W s) (hu : s.asg.unassigned ≠ 0),
    W ((s.decide h).propagateBeyondConflicts beyond (dec s h hw hu))
  warm : ∀ (s : Solver) (h : DecPre s) (c : K (s.decide h)),
    ((s.decide h).propagateBeyondConflicts beyond c).warming = s.warming ∧
    ((s.decide h).propagateBeyondConflicts beyond c).stable = s.stable
  start : ∀ s : Solver, W s → W (INC! ({ s with warming := true } : Solver) warmups)
  lt : ∀ (s : Solver) (h : DecPre s) (hw : W s) (hu : s.asg.unassigned ≠ 0),
    ((s.decide h).propagateBeyondConflicts beyond (dec s h hw hu)).unassignedVars < s.unassignedVars

theorem unassigned_ne_of_warm {s : Solver} (h : ¬ (s.asg.unassigned == 0 || s.terminationFlagged) = true) :
    s.asg.unassigned ≠ 0 := fun e => h (by rw [e]; rfl)

/-- The `while (solver->unassigned)` loop of `kissat_warmup`. Every iteration makes a decision,
  which assigns a variable (`WarmHooks.lt`). `TERMINATED (warmup_terminated_1)` only reads
  `termination.flagged`, which cannot change inside the pure core. -/
def warmupLoop {K W : Solver → Prop} (hk : WarmHooks K W) (s : Solver) (hW : W s) (hw : s.warming = true)
    (hs : s.stable = true) : Solver :=
  if hc : s.asg.unassigned == 0 || s.terminationFlagged then s
  else warmupLoop hk ((s.decide (DecPre.ofWarm hw hs)).propagateBeyondConflicts hk.beyond
      (hk.dec s _ hW (unassigned_ne_of_warm hc)))
    (hk.keep s _ hW (unassigned_ne_of_warm hc)) (by rw [(hk.warm s _ _).1]; exact hw)
    (by rw [(hk.warm s _ _).2]; exact hs)
termination_by s.unassignedVars
decreasing_by exact hk.lt s _ hW (unassigned_ne_of_warm hc)

/-- Induction along the warm-up loop: a property kept by every decision with its propagation
  holds at the end. -/
theorem warmupLoop_induct {K W : Solver → Prop} (hk : WarmHooks K W) (P : Solver → Prop)
    (step : ∀ (s : Solver) (h : DecPre s) (hW : W s) (hu : s.asg.unassigned ≠ 0), P s →
      P ((s.decide h).propagateBeyondConflicts hk.beyond (hk.dec s h hW hu)))
    (s : Solver) (hW : W s) (hw : s.warming = true) (hs : s.stable = true) (hp : P s) :
    P (warmupLoop hk s hW hw hs) := by
  rw [warmupLoop]
  split
  · exact hp
  · rename_i hc
    exact warmupLoop_induct hk P step _ _ _ _ (step s _ hW (unassigned_ne_of_warm hc) hp)
termination_by s.unassignedVars
decreasing_by exact hk.lt s _ hW (unassigned_ne_of_warm (by assumption))

/-- The warm-up loop keeps its invariant. -/
theorem warmupLoop_W {K W : Solver → Prop} (hk : WarmHooks K W) (s : Solver) (hW : W s) (hw : s.warming = true)
    (hs : s.stable = true) : W (warmupLoop hk s hW hw hs) :=
  warmupLoop_induct hk W (fun s h hW hu _ => hk.keep s h hW hu) s hW hw hs hW

/-- Port of `kissat_warmup` (warmup.c). -/
def warmup {K W : Solver → Prop} (hk : WarmHooks K W) (s : Solver) (hs : s.stable = true) (hW : W s) :
    Solver :=
  let s0 := s
  let s := { s with warming := true }
  let s := INC! s warmups
  let s := warmupLoop hk s (hk.start s0 hW) rfl hs
  let s := s.backtrackWithoutUpdatingPhases 0
  { s with warming := false }

end Solver
end LeanKissat
