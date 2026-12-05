import LeanKissat.Search.Resolve

/-!
Bounded variable elimination (`eliminate.c`).

Counters of kind `METRIC` and `STATISTIC` are not kept. General definitions (`definition.c`)
need the `kitten` sub-solver, which is not ported: with `extract` and `definitions` enabled
`kissat_eliminate` stops with `notPorted`.
-/

namespace LeanKissat
namespace Solver

/-! ### Connecting the resolvents -/

/-- The loop of `connect_resolvents` (eliminate.c) over the resolvents `res` (separated by
  `INVALID_LIT`) from position `i`; the current resolvent is collected in `solver->clause`. -/
def connectResolventsLoop (res : Array Lit) (i : Nat) (satisfied : Bool) (s : Solver) : Solver :=
  if i < res.size then
    let other := res[i]!
    if other == INVALID_LIT then
      if satisfied then connectResolventsLoop res (i + 1) false { s with clause := s.clause.clear }
      else
        let size := s.clause.size
        if size == 0 then { s with inconsistent := true }
        else if size == 1 then
          let unit := s.clause.get! 0
          connectResolventsLoop res (i + 1) false { s.learnedUnit unit with clause := s.clause.clear }
        else
          let (_, s) := s.newIrredundantClause
          let s := s.updateAfterAddingStack s.clause.toArray
          connectResolventsLoop res (i + 1) false { s with clause := s.clause.clear }
    else if !satisfied then
      let v := s.value other
      if vPos v then connectResolventsLoop res (i + 1) true s
      else if vNeg v then connectResolventsLoop res (i + 1) false s
      else connectResolventsLoop res (i + 1) false { s with clause := s.clause.push other }
    else connectResolventsLoop res (i + 1) satisfied s
  else s
termination_by res.size - i

/-- Port of `connect_resolvents` (eliminate.c). -/
def connectResolvents (s : Solver) (res : Array Lit) : Solver :=
  connectResolventsLoop res 0 false s

/-! ### Removing the clauses of the eliminated variable -/

/-- The loop over the watches of `lit` in `weaken_clauses` (eliminate.c) from position `p`
  (`push`: the clauses are pushed on the extension stack). -/
def weakenLoop (lit : Lit) (push : Bool) (ws : WVec) (p : Nat) (s : Solver) : Solver :=
  if h : p < ws.size then
    let w := ws[p]
    if watchIsBinary w then
      let other := watchLit w
      let s := if push && !vPos (s.value other) then s.weakenBinary lit other else s
      weakenLoop lit push ws (p + 1) (s.eliminateBinary lit other)
    else
      let c := watchRef w
      if s.arena.garbage c then weakenLoop lit push ws (p + 1) s else
      let s := if push && !s.hasTrueLit c 0 then s.weakenClause lit c else s
      weakenLoop lit push ws (p + 1) (s.eliminateClause c lit)
  else s
termination_by ws.size - p

/-- Port of `weaken_clauses` (eliminate.c). -/
def weakenClauses (s : Solver) (lit : Lit) : Solver :=
  let notLit := NOT lit
  let s := weakenLoop lit true (s.watchesOf lit) 0 s
  let s := s.modifyWatches lit (fun _ => WVec.empty)
  let optimize := s.options.incremental == 0
  let negWatches := s.watchesOf notLit
  let s := weakenLoop notLit (!optimize) negWatches 0 s
  let s := if optimize && negWatches.size != 0 then s.weakenUnit notLit else s
  let s := s.modifyWatches notLit (fun _ => WVec.empty)
  s.flushUnitsWhileConnected

/-! ### Rounds -/

/-- Port of `try_to_eliminate_all_variables_again` (eliminate.c). -/
def tryToEliminateAllVariablesAgain (s : Solver) : Solver :=
  let s := (List.range s.vars.toNat).foldl
    (fun s i => s.setVarFlag (UInt32.ofNat i) VarFlags.eliminate true) s
  { s with limits := { s.limits with eliminateVariablesEliminate := 0 } }

/-- Port of `set_next_elimination_bound` (eliminate.c). -/
def setNextEliminationBound (s : Solver) (complete : Bool) : Solver :=
  let maxBound : UInt32 := UInt32.ofNat s.options.eliminatebound
  let current := s.bounds.eliminateAdditionalClauses
  if !complete then s
  else if current == maxBound then
    let s := { s with limits := { s.limits with
      eliminateVariablesEliminate := s.stats.variables_eliminate
      eliminateVariablesSubsume := s.stats.variables_subsume } }
    { s with bounds := { s.bounds with eliminateMaxBoundCompleted := s.bounds.eliminateMaxBoundCompleted + 1 } }
  else
    let next := if current == 0 then 1 else min (2 * current) maxBound
    let s := { s with bounds := { s.bounds with eliminateAdditionalClauses := next } }
    s.tryToEliminateAllVariablesAgain

/-- Port of `can_eliminate_variable` (eliminate.c). -/
@[inline] def canEliminateVariable (s : Solver) (idx : UInt32) : Bool :=
  let f := s.varFlags idx
  f &&& VarFlags.active != 0 && f &&& VarFlags.eliminate != 0

/-- Port of `eliminate_variable` (eliminate.c). -/
def eliminateVariable (s : Solver) (idx : UInt32) : Bool × Solver :=
  let s := s.setVarFlag idx VarFlags.eliminate false
  match s.generateResolvents idx with
  | (none, s) => (false, s)
  | (some (lit, res), s) =>
    let s := s.connectResolvents res
    let s := if !s.inconsistent then s.weakenClauses lit else s
    let s := INC! s eliminated
    (true, s.markEliminatedVariable idx)

/-- Port of `schedule_variables` (eliminate.c). -/
def scheduleVariables (s : Solver) : Solver :=
  let s := { s with schedule := s.schedule.resize s.vars.toNat }
  (List.range s.vars.toNat).foldl (fun s i =>
    let idx := UInt32.ofNat i
    let f := s.varFlags idx
    if f &&& VarFlags.active == 0 then s
    else if f &&& VarFlags.eliminate == 0 then s
    else s.updateAfterRemovingVariable idx) s

/-- The elimination loop of a round of `eliminate_variables` (eliminate.c): whether the round is
  still complete and the number of eliminated variables.
  -- FUEL: every iteration pops a variable from the schedule, and a variable is only pushed again
  after a clause with it was removed (at most once per clause literal), so the size of the
  arena, the watches and the number of variables bound the number of iterations. -/
def elimLoop (limit : UInt64) (complete : Bool) (eliminated : Nat) (s : Solver) : Nat → Bool × Nat × Solver
  | 0 => (complete, eliminated, { s with notPorted := true })
  | fuel + 1 =>
    if s.inconsistent || s.schedule.isEmpty then (complete, eliminated, s)
    else if s.terminationFlagged then (false, eliminated, s) else
    let (idx, h) := s.schedule.popMax
    let s := { s with schedule := h }
    if !s.canEliminateVariable idx then elimLoop limit complete eliminated s fuel
    else if s.stats.eliminate_resolutions > limit then (false, eliminated, s) else
    let (r, s) := s.eliminateVariable idx
    let eliminated := if r then eliminated + 1 else eliminated
    if s.inconsistent then (complete, eliminated, s) else
    elimLoop limit complete eliminated s.flushUnitsWhileConnected fuel

/-- The fuel of `elimLoop`: an upper bound on the number of pushes on the schedule. -/
def elimFuel (s : Solver) : Nat :=
  let occs := s.watches.foldl (fun n ws => n + ws.size) 0
  4 * (s.arena.words.size + occs + s.vars.toNat + 1) * (s.options.eliminateclslim + 2) *
    (s.options.eliminateocclim + s.bounds.eliminateAdditionalClauses.toNat + 2)

/-- The rounds of `eliminate_variables` (eliminate.c) after round `round` (C: `int round`, at most
  `rounds`). `rounds` is `GET_OPTION (eliminaterounds)`, read once (the options do not change during
  elimination). The test `round == GET_OPTION (eliminaterounds)` bounds the rounds. -/
def elimRounds (limit : UInt64) (forward : Bool) (rounds round : UInt32) (s : Solver) : Solver :=
  -- `round + 1` is the current round (C: `round++`)
  -- `.inl`: the inconsistent state after forward subsumption
  let r : Solver ⊕ (Bool × Solver) :=
    if forward then
      let propagate := s.propagate
      let (complete, s) := s.forwardSubsumeDuringElimination
      if s.inconsistent then .inl s else
      let s := s.flushLargeConnected
      let s := s.connectIrredundantLargeClauses
      let s := { s with propagate := propagate }
      let s := s.flushUnitsWhileConnected
      if s.inconsistent then .inl s else .inr (complete, s)
    else .inr (true, s.connectIrredundantLargeClauses)
  match r with
  | .inl s => s
  | .inr (complete, s) =>
    let s := s.scheduleVariables
    let (complete, eliminated, s) := elimLoop limit complete 0 s (elimFuel s)
    let complete := if eliminated != 0 then false else complete
    let s := if !s.inconsistent then s.flushLargeConnected.denseCollect else s
    if s.inconsistent then s else
    let s := { s with schedule := s.schedule.release }
    if complete then s
    else if h : round + 1 == rounds then s
    else if s.stats.eliminate_resolutions > limit then s
    else if s.terminationFlagged then s
    else elimRounds limit forward rounds (round + 1) s
termination_by (rounds - (round + 1)).toNat
decreasing_by
  have h' : (round + 1).toNat ≠ rounds.toNat := fun e => h (by simp [UInt32.toNat_inj.mp e])
  simp only [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_one] at h' ⊢
  have := UInt32.toNat_lt rounds; have := UInt32.toNat_lt round
  omega

/-- Port of `eliminate_variables` (eliminate.c). -/
def eliminateVariables (s : Solver) : Solver :=
  let limit := s.effortLimit s.stats.eliminate_resolutions s.options.eliminateeffort
  let s := elimRounds limit (s.options.forward != 0) (UInt32.ofNat s.options.eliminaterounds) 0 s
  let remain := s.schedule.sizeHeap
  let s := { s with schedule := s.schedule.release }
  if s.inconsistent then s else
  -- C: `!remain && !last_round_eliminated`, where `last_round_eliminated` is the variable of the
  -- function (always zero), not the one of the rounds
  let complete := remain == 0
  let s := s.setNextEliminationBound complete
  if complete then s else
  (List.range s.vars.toNat).foldl (fun s i => s.setVarFlag (UInt32.ofNat i) VarFlags.eliminate false) s

/-- `UPDATE_CONFLICT_LIMIT (eliminate, eliminations, NLOG2N, true)` (eliminate.c). -/
def updateEliminateLimit (s : Solver) : Solver :=
  if s.inconsistent then s else
  let delta := s.updateConflictLimitDelta s.options.eliminateint s.stats.eliminations (kNlogpown · 2) true
    -- CLAMP: `eliminateint ≥ 10`, `nlog2n (eliminations) ≥ 1` and `scale_delta` scales by at least 25
    (UInt64.ofNat s.options.eliminateint)
  let (lim, s) := s.conflictsPlus delta
  { s with limits := { s.limits with eliminateConflicts := lim } }

/-- Port of `eliminate` (eliminate.c). -/
def eliminateCore (s : Solver) : Solver :=
  let s := s.backtrackPropagateAndFlushTrail
  -- C asserts `!solver->inconsistent`: a conflict of this propagation (impossible in C) stops the
  -- port (`notPorted`), as after the same call in `reduce`
  if s.notPorted then s else
  -- `kissat_enter_dense_mode (solver, 0)`
  let s := s.flushLargeWatches
  let s := { s with watching := false }
  let s := s.eliminateVariables
  s.resumeSparseModeElim

/-- Port of `kissat_eliminate` (eliminate.c). -/
def eliminate (s : Solver) : UInt32 × Solver :=
  -- general definitions need `kitten`, which is not ported
  if s.options.extract != 0 && s.options.definitions != 0 then (0, { s with notPorted := true }) else
  let s := INC! s eliminations
  let s := s.eliminateCore
  let s := s.classify
  let s := s.updateEliminateLimit
  let s := { s with last := { s.last with ticksEliminate := s.stats.search_ticks } }
  -- after a failed check the result is `unknown`
  (if s.inconsistent && !s.notPorted then 20 else 0, s)

end Solver
end LeanKissat
