import LeanKissat.Search.Walk

/-
Rephasing (`rephase.c`).
-/
namespace LeanKissat
namespace Solver

/-- Port of `rephase_best` (rephase.c). INC (rephased_best): METRIC. -/
def rephaseBest (s : Solver) : Solver := Id.run do
  let best := s.phaseBest
  let mut saved := s.asg.phaseSaved
  let mut s := { s with asg := { s.asg with phaseSaved := .empty } }
  for i in [0:s.vars.toNat] do
    let b := best.get! i
    if b != 0 then saved := saved.set! i b
  s := { s with asg := { s.asg with phaseSaved := saved } }
  return s

/-- Set all saved phases to `v` (`rephase_original` / `rephase_inverted`). -/
def rephaseConstant (s : Solver) (v : Value) : Solver := Id.run do
  let mut saved := s.asg.phaseSaved
  let mut s := { s with asg := { s.asg with phaseSaved := .empty } }
  for i in [0:s.vars.toNat] do
    saved := saved.set! i v
  s := { s with asg := { s.asg with phaseSaved := saved } }
  return s

/-- `INITIAL_PHASE` (decide.h) as a signed value. -/
@[inline] def initialPhaseValue (s : Solver) : Value :=
  if s.options.phase != 0 then VAL_TRUE else VAL_FALSE

/-- Port of `reset_phases` (rephase.c) with the schedule
  `best, walking, inverted, best, walking, original`. -/
def resetPhases {K W : Solver → Prop} (hk : WarmHooks K W) (s : Solver) (hs : s.stable = true)
    (hW : W s) : Solver := Id.run do
  let s0 := s
  let count := s.stats.rephased
  let select := (count - 1) % 6
  let mut s := s
  let mut isBest := false
  if select == 0 || select == 3 then
    s := s.rephaseBest
    isBest := true
  else if select == 1 || select == 4 then
    -- rephase_walking (INC (rephased_walking): METRIC)
    s := s0.walk hk hs hW
  else if select == 2 then
    -- rephase_inverted (INC (rephased_inverted): METRIC)
    s := s.rephaseConstant s.initialPhaseValue.neg
  else
    -- rephase_original (INC (rephased_original): METRIC)
    s := s.rephaseConstant s.initialPhaseValue
  -- memcpy (solver->phases.target, solver->phases.saved, VARS)
  let saved := s.asg.phaseSaved
  let mut target := s.phaseTarget
  s := { s with phaseTarget := .empty }
  for i in [0:s.vars.toNat] do
    target := target.set! i (saved.get! i)
  s := { s with phaseTarget := target }
  -- UPDATE_CONFLICT_LIMIT (rephase, rephased, NLOG3N, false)
  if !s.inconsistent then
    let delta := s.updateConflictLimitDelta s.options.rephaseint s.stats.rephased
      (kNlogpown · 3) false
      -- CLAMP: `rephaseint ≥ 10` and `n log³ n ≥ 1` for `n = rephased ≥ 1`
      (UInt64.ofNat s.options.rephaseint)
    let (lim, s') := s.conflictsPlus delta
    s := { s' with limits := { s'.limits with rephaseConflicts := lim } }
  s := { s with targetAssigned := 0 }
  if isBest then s := { s with bestAssigned := 0 }
  return s

/-- The facts the rephasing chain needs (erased; proved in `Exec`): the hooks of the warm-up, the
  invariant `W` of the warm-up after `kissat_backtrack_propagate_and_flush_trail` on a state of the
  invariant `I` of the callers, and that this keeps `stable`. -/
structure RephaseHooks (I K W : Solver → Prop) : Prop where
  warm : WarmHooks K W
  bpft : ∀ s : Solver, s.backtrackPropagateAndFlushTrail.stable = s.stable
  pre : ∀ s : Solver, I s → W (INC! s.backtrackPropagateAndFlushTrail rephased)

/-- Port of `kissat_rephase` (rephase.c), called in stable mode. -/
def rephase {I K W : Solver → Prop} (hk : RephaseHooks I K W) (s : Solver) (hs : s.stable = true)
    (h : I s) : Solver :=
  let t := s.backtrackPropagateAndFlushTrail
  let t := INC! t rephased
  t.resetPhases hk.warm (by show s.backtrackPropagateAndFlushTrail.stable = true; rw [hk.bpft]; exact hs)
    (hk.pre s h)

end Solver
end LeanKissat
