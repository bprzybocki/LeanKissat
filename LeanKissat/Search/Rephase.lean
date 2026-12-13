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
    (hW : W s) (hP : WalkingPre (if s.options.warmup != 0 then s.warmup hk hs hW else s)) : Solver := Id.run do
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
    s := s0.walk hk hs hW hP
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
  invariant `I` of the callers, that this keeps `stable`, and the certificate of the walking phase
  on the state after the optional warm-up. -/
structure RephaseHooks (I K W : Solver → Prop) : Prop where
  warm : WarmHooks K W
  bpre : ∀ s : Solver, I s → BpftPre s
  bpft : ∀ (s : Solver) (h : BpftPre s), (s.backtrackPropagateAndFlushTrail h).stable = s.stable
  pre : ∀ (s : Solver) (h : I s), W (INC! (s.backtrackPropagateAndFlushTrail (bpre s h)) rephased)
  walk : ∀ (s : Solver) (h : I s) (hs : (INC! (s.backtrackPropagateAndFlushTrail (bpre s h)) rephased).stable = true),
    WalkingPre (if (INC! (s.backtrackPropagateAndFlushTrail (bpre s h)) rephased).options.warmup != 0 then
      (INC! (s.backtrackPropagateAndFlushTrail (bpre s h)) rephased).warmup warm hs (pre s h)
    else INC! (s.backtrackPropagateAndFlushTrail (bpre s h)) rephased)

/-- Port of `kissat_rephase` (rephase.c), called in stable mode.
  DEVIATION: C asserts `!solver->inconsistent` after
  `kissat_backtrack_propagate_and_flush_trail` (rephase.c:128). That assertion can fail. Here bpft
  sets `notPorted` on that conflict, and rephasing stops so that the search loop stops with
  `unknown`. -/
def rephase {I K W : Solver → Prop} (hk : RephaseHooks I K W) (s : Solver) (hs : s.stable = true)
    (h : I s) : Solver :=
  let t := s.backtrackPropagateAndFlushTrail (hk.bpre s h)
  if t.notPorted then t else
  let t : Solver := INC! t rephased
  have hst : t.stable = true := by
    show (s.backtrackPropagateAndFlushTrail (hk.bpre s h)).stable = true; rw [hk.bpft]; exact hs
  t.resetPhases hk.warm hst (hk.pre s h) (hk.walk s h hst)

end Solver
end LeanKissat
