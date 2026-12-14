import LeanKissat.Search.Eliminate
import LeanKissat.Proofs.CallG

/-!
# The elimination code without its certificates (proof-only models)

The ports in `Search/ElimDense.lean`, `Search/Forward.lean` and `Search/Eliminate.lean` take erased
certificates (`DenseHooks`, `FscHooks`, ..., `ElimHooks`) so that the loop of dense propagation
recurses on `vars - i` without a guard. The proofs of elimination are about the models
below: the same code without the certificates, the dense loop with the bound `i < bound` (never
reached under the certificate). `Proofs/ElimGEq.lean` proves that the ports equal the models, for
all certificates. The models are not executed.
-/

namespace LeanKissat
namespace Solver

/-- The loop of `kissat_dense_propagate` (propdense.c) from trail position `i` (below `bound`,
  the number of variables, as for `searchPropagateLoopG`). -/
def densePropagateLoopG (bound : Nat) (s : Solver) (i : Nat) : Bool × Solver × Nat :=
  if _h : i < s.asg.trail.size ∧ i < bound then
    let lit := s.asg.trail.get! i
    let (res, s) := s.densePropagateLiteral lit
    if !res then (false, s, i + 1) else densePropagateLoopG bound s (i + 1)
  else (true, s, i)
termination_by bound - i

/-- Model of the port of `kissat_dense_propagate` (propdense.c). -/
def densePropagateG (s : Solver) : Bool × Solver :=
  let saved := s.propagate
  let (res, s, i) := densePropagateLoopG s.vars.toNat s saved
  let s := { s with propagate := i }
  let s := ADD! s propagations (UInt64.ofNat (i - saved))
  if !res then (false, { s with inconsistent := true }) else (true, s)

/-- Model of the port of `kissat_flush_units_while_connected` (eliminate.c). -/
def flushUnitsWhileConnectedG (s : Solver) : Solver :=
  let propagate := s.propagate
  if s.asg.trail.size - propagate == 0 then s else
  let (res, s) := s.densePropagateG
  if !res then s else
  flushUnitsLoop s.asg.trail.size propagate s

/-- Model of the port of `remove_all_duplicated_binary_clauses` (forward.c). -/
def removeAllDuplicatedBinaryClausesG (s : Solver) : Solver :=
  let (units, s) := (List.range s.vars.toNat).foldl (fun (p : Array Lit × Solver) i =>
      let (units, s) := p
      let idx := UInt32.ofNat i
      let f := s.varFlags idx
      if f &&& VarFlags.active == 0 || f &&& VarFlags.subsume == 0 then (units, s) else
      let lit := LIT idx
      let (units, s) := s.removeDuplicatedBinaries lit units
      s.removeDuplicatedBinaries (NOT lit) units) (#[], s)
  if units.size == 0 then s else
  let s := dupUnitsLoop units 0 s
  if !s.inconsistent then s.flushUnitsWhileConnectedG else s

/-- Model of the port of `forward_subsumed_clause` (forward.c): whether `c` is subsumed, whether it is
  strengthened, the new binary clauses. -/
def forwardSubsumedClauseG (s : Solver) (c : Ref) (newBinaries : Array Lit) :
    Bool × Bool × Array Lit × Solver :=
  let marks := s.marks
  let s := { s with marks := .empty }
  let (marks, r) := s.fwdMarkScan c 0 marks 0 INVALID_LIT
  let s := { s with marks := marks }
  match r with
  | none =>
    -- satisfied: the marks set so far are cleared
    let s := s.unmarkClause c
    (false, false, newBinaries, s.markClauseAsGarbage c)
  | some (nonFalse, unit) =>
    if nonFalse == 0 then
      let s := s.unmarkClause c
      (false, false, newBinaries, { s with inconsistent := true })
    else if nonFalse == 1 then
      let s := s.unmarkClause c
      let s := s.learnedUnit unit
      let s := s.markClauseAsGarbage c
      (false, false, newBinaries, s.flushUnitsWhileConnectedG)
    else
      let (subsume, remove, s) := s.forwardMarkedClause c
      let s := s.unmarkClause c
      if subsume then
        let s := s.markClauseAsGarbage c
        let s := INC! s subsumed
        (true, false, newBinaries, s)
      else if remove != INVALID_LIT then
        let s := INC! s strengthened
        if nonFalse == 2 then
          let unit := unit ^^^ remove
          let s := s.learnedUnit unit
          let s := s.markClauseAsGarbage c
          (false, true, newBinaries, s.flushUnitsWhileConnectedG)
        else
          let s := s.markRemovedLiteral remove
          if nonFalse > 3 then
            let size := (s.arena.size c).toNat
            let (newSize, s) := fwdShrinkLoop c remove size 0 0 s
            let a := s.arena
            let a := if !a.shrunken c then (a.setShrunken c true).setLit c (size - 1) INVALID_LIT else a
            let a := ((a.setSize c (UInt32.ofNat newSize)).setSearched c 2).setSubsume c true
            (false, true, newBinaries, { s with arena := a })
          else
            let s := { s with arena := s.arena.setGarbage c true }
            let (first, second, s) := fwdPairLoop c remove (s.arena.size c).toNat 0 INVALID_LIT INVALID_LIT s
            let s := (s.watchOther first second).watchOther second first
            let s := DEC! s clauses_irredundant
            let s := INC! s clauses_binary
            (false, true, (newBinaries.push first).push second, s)
      else (false, false, newBinaries, s)

/-- The candidate loop of `forward_subsume_all_clauses` (forward.c) from position `p`: returns
  the stop position. -/
def fwdCandLoopG (cands : Array Ref) (limit : UInt64) (occlim : Nat) (p : Nat) (newBinaries : Array Lit)
    (s : Solver) : Nat × Array Lit × Solver :=
  if p < cands.size then
    if s.stats.forward_steps > limit then (p, newBinaries, s)
    else if s.terminationFlagged then (p, newBinaries, s) else
    let c := cands[p]!
    let (_, _, newBinaries, s) := s.forwardSubsumedClauseG c newBinaries
    if s.inconsistent then (p + 1, newBinaries, s) else
    let s := if !s.arena.garbage c then s.connectSubsuming occlim c else s
    fwdCandLoopG cands limit occlim (p + 1) newBinaries s
  else (p, newBinaries, s)
termination_by cands.size - p

/-- Model of the port of `forward_subsume_all_clauses` (forward.c). -/
def forwardSubsumeAllClausesG (s : Solver) : Bool × Solver :=
  let (s, cands) := s.findForwardCandidates
  let cands := Radix.radixSortArray32 (fun c => s.arena.size c) cands
  let occlim := s.options.subsumeocclim
  let limit := s.effortLimit s.stats.forward_steps s.options.forwardeffort
  let (p, newBinaries, s) := fwdCandLoopG cands limit occlim 0 #[] s
  let s := (List.range s.vars.toNat).foldl (fun s i => s.setVarFlag (UInt32.ofNat i) VarFlags.subsume false) s
  let (s, reactivated) := (List.range cands.size).foldl (fun (q : Solver × Nat) k =>
      let (s, _) := q
      let c := cands[k]!
      if s.arena.garbage c then q
      else if k < p && !s.arena.subsume c then q
      else (s.arena.lits c).foldl reactivateSubsume q) (s, 0)
  let (s, reactivated) := newBinaries.foldr (fun lit q => reactivateSubsume q lit) (s, reactivated)
  let completed := if s.inconsistent then true else reactivated == 0
  (completed, s)

/-- Model of the port of `kissat_forward_subsume_during_elimination` (forward.c). -/
def forwardSubsumeDuringEliminationG (s : Solver) : Bool × Solver :=
  -- INC (forward_subsumptions): METRIC
  let s := s.removeAllDuplicatedBinaryClausesG
  if s.inconsistent then (true, s) else s.forwardSubsumeAllClausesG

/-- Model of the port of `weaken_clauses` (eliminate.c). -/
def weakenClausesG (s : Solver) (lit : Lit) : Solver :=
  let notLit := NOT lit
  let s := weakenLoop lit true (s.watchesOf lit) 0 s
  let s := s.modifyWatches lit (fun _ => WVec.empty)
  let optimize := s.options.incremental == 0
  let negWatches := s.watchesOf notLit
  let s := weakenLoop notLit (!optimize) negWatches 0 s
  let s := if optimize && negWatches.size != 0 then s.weakenUnit notLit else s
  let s := s.modifyWatches notLit (fun _ => WVec.empty)
  s.flushUnitsWhileConnectedG

instance (elits : Array UInt32) (except : UInt32) : Decidable (ExpOK elits except) := by
  unfold ExpOK; infer_instance

instance (s : Solver) (lit : Lit) : Decidable (DefPre s lit) := by
  unfold DefPre; infer_instance

/-- Model of the port of `kissat_find_gates` (gates.c): the model tests the certificate of
  `kissat_find_definition` (it holds on the states of the proofs). -/
def findGatesG (s : Solver) (lit : Lit) : Bool × Gates × Solver :=
  let g : Gates := {}
  if s.options.extract == 0 then (false, g, s) else
  let notLit := NOT lit
  if (s.watchesOf notLit).size == 0 then (false, g, s) else
  match s.findGatesChain lit with
  | (true, g, s) => (true, g, s)
  | (false, g, s) => if h : DefPre s lit then s.findDefinition lit g h else (false, g, s)

theorem findGates_eqG (s : Solver) (lit : Lit) (hc : FGCert s lit) : s.findGates lit hc = s.findGatesG lit := by
  unfold findGates findGatesG
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rename_i g t heq; rw [heq]
  · rename_i g t heq; conv => rhs; rw [heq]
    dsimp only; rw [dite_eq_left (hc g t heq)]

/-- Model of the port of `kissat_generate_resolvents` (resolve.c). -/
def generateResolventsG (s : Solver) (idx : UInt32) : Option (Lit × Array Lit) × Solver :=
  let lit := LIT idx
  let notLit := NOT lit
  let (posCount, update, s) := s.occurrencesLiteral lit false
  let (negCount, update, s) := s.occurrencesLiteral notLit update
  let (lit, posCount, negCount) :=
    if posCount > negCount then (notLit, negCount, posCount) else (lit, posCount, negCount)
  let occlim : UInt64 := UInt64.ofNat s.options.eliminateocclim
  let limit : UInt64 := posCount.toUInt64 + negCount.toUInt64
  if posCount != 0 && limit > occlim then (none, s) else
  if posCount == 0 then (some (lit, #[]), s) else
  let limit := limit + UInt64.ofNat s.bounds.eliminateAdditionalClauses.toNat
  let (gates, g, s) := s.findGatesG lit
  if s.value lit != 0 then (none, s) else
  let (a0, a1) := s.getAntecedents lit g
  let (failed, s, res, _) := s.resolveAll lit gates g a0 a1 limit
  if failed then
    let s := if update then s.updateVariableScore idx else s
    (none, s)
  else (some (lit, res), s)

theorem generateResolvents_eqG (s : Solver) (idx : UInt32) (hc : GRCert s idx) :
    s.generateResolvents idx hc = s.generateResolventsG idx := by
  unfold generateResolvents generateResolventsG
  dsimp only
  obtain ⟨pc, u, s1, e1⟩ : ∃ a b c, s.occurrencesLiteral (LIT idx) false = (a, b, c) := ⟨_, _, _, rfl⟩
  simp only [e1]
  obtain ⟨nc, u2, s2, e2⟩ : ∃ a b c, s1.occurrencesLiteral (NOT (LIT idx)) u = (a, b, c) := ⟨_, _, _, rfl⟩
  simp only [e2, findGates_eqG]
  by_cases hp : pc > nc
  · simp only [hp, ↓reduceIte]
    rfl
  · simp only [hp, ↓reduceIte]
    rfl

/-- Model of the port of `eliminate_variable` (eliminate.c). -/
def eliminateVariableG (s : Solver) (idx : UInt32) : Bool × Solver :=
  let s := s.setVarFlag idx VarFlags.eliminate false
  match s.generateResolventsG idx with
  | (none, s) => (false, s)
  | (some (lit, res), s) =>
    let s := s.connectResolvents res
    let s := if !s.inconsistent then s.weakenClausesG lit else s
    let s := INC! s eliminated
    (true, s.markEliminatedVariable idx)

instance (a b : Nat × Nat × Nat) : Decidable (ElimLe a b) := by unfold ElimLe; infer_instance

/-- The elimination loop of a round of `eliminate_variables` (eliminate.c): whether the round is
  still complete and the number of eliminated variables. The model has no hooks, so it tests that
  the measure does not increase (`ElimLe`, true on the states of the proofs: `LoopHooks.dec`), and
  stops otherwise, marking the state `notPorted`. -/
def elimLoopG (limit : UInt64) (complete : Bool) (eliminated : Nat) (s : Solver) : Bool × Nat × Solver :=
  if h1 : s.inconsistent || s.schedule.isEmpty then (complete, eliminated, s)
  else if s.terminationFlagged then (false, eliminated, s) else
  let p := s.schedule.popMax
  let idx := p.1
  let s1 := { s with schedule := p.2 }
  if !s1.canEliminateVariable idx then elimLoopG limit complete eliminated s1
  else if s1.stats.eliminate_resolutions > limit then (false, eliminated, s1) else
  let R := s1.eliminateVariableG idx
  let eliminated := if R.1 then eliminated + 1 else eliminated
  if R.2.inconsistent then (complete, eliminated, R.2) else
  let t := R.2.flushUnitsWhileConnectedG
  if _hd : ElimLe (elimMeasure t) (elimMeasure s1) then elimLoopG limit complete eliminated t
  else (complete, eliminated, { t with notPorted := true })
termination_by elimMeasure s
decreasing_by
  · exact elimMeasure_pop h1
  · exact mle_lex _hd (elimMeasure_pop h1) ⟨rfl, rfl⟩

/-- The rounds of `eliminate_variables` (eliminate.c) after round `round` (C: `int round`, at most
  `rounds`). `rounds` is `GET_OPTION (eliminaterounds)`, read once (the options do not change during
  elimination). The test `round == GET_OPTION (eliminaterounds)` bounds the rounds. -/
def elimRoundsG (limit : UInt64) (forward : Bool) (rounds round : UInt32) (s : Solver) : Solver :=
  -- `round + 1` is the current round (C: `round++`)
  -- `.inl`: the inconsistent state after forward subsumption
  let r : Solver ⊕ (Bool × Solver) :=
    if forward then
      let propagate := s.propagate
      let (complete, s) := s.forwardSubsumeDuringEliminationG
      if s.inconsistent then .inl s else
      let s := s.flushLargeConnected
      let s := s.connectIrredundantLargeClauses
      let s := { s with propagate := propagate }
      let s := s.flushUnitsWhileConnectedG
      if s.inconsistent then .inl s else .inr (complete, s)
    else .inr (true, s.connectIrredundantLargeClauses)
  match r with
  | .inl s => s
  | .inr (complete, s) =>
    let s := s.scheduleVariables
    let (complete, eliminated, s) := elimLoopG limit complete 0 s
    let complete := if eliminated != 0 then false else complete
    let s := if !s.inconsistent then s.flushLargeConnected.denseCollect else s
    if s.inconsistent then s else
    let s := { s with schedule := s.schedule.release }
    if complete then s
    else if h : round + 1 == rounds then s
    else if s.stats.eliminate_resolutions > limit then s
    else if s.terminationFlagged then s
    else elimRoundsG limit forward rounds (round + 1) s
termination_by (rounds - (round + 1)).toNat
decreasing_by
  have h' : (round + 1).toNat ≠ rounds.toNat := fun e => h (by simp [UInt32.toNat_inj.mp e])
  simp only [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_one] at h' ⊢
  have := UInt32.toNat_lt rounds; have := UInt32.toNat_lt round
  omega

/-- The block of a round before the elimination loop. -/
def rndPre (forward : Bool) (s : Solver) : Solver ⊕ (Bool × Solver) :=
  if forward then
    let propagate := s.propagate
    let (complete, s) := s.forwardSubsumeDuringEliminationG
    if s.inconsistent then .inl s else
    let s := s.flushLargeConnected
    let s := s.connectIrredundantLargeClauses
    let s := { s with propagate := propagate }
    let s := s.flushUnitsWhileConnectedG
    if s.inconsistent then .inl s else .inr (complete, s)
  else .inr (true, s.connectIrredundantLargeClauses)

/-- The block of a round after the block `rndPre`. -/
def rndPost (limit : UInt64) (forward : Bool) (rounds round : UInt32) (r : Solver ⊕ (Bool × Solver)) : Solver :=
  match r with
  | .inl s => s
  | .inr (complete, s) =>
    let s := s.scheduleVariables
    let (complete, eliminated, s) := elimLoopG limit complete 0 s
    let complete := if eliminated != 0 then false else complete
    let s := if !s.inconsistent then s.flushLargeConnected.denseCollect else s
    if s.inconsistent then s else
    let s := { s with schedule := s.schedule.release }
    if complete then s
    else if _h : round + 1 == rounds then s
    else if s.stats.eliminate_resolutions > limit then s
    else if s.terminationFlagged then s
    else elimRoundsG limit forward rounds (round + 1) s

theorem elimRounds_succ (limit : UInt64) (forward : Bool) (rounds round : UInt32) (s : Solver) :
    elimRoundsG limit forward rounds round s = rndPost limit forward rounds round (rndPre forward s) := by
  rw [elimRoundsG]; rfl

/-- Model of the port of `eliminate_variables` (eliminate.c). -/
def eliminateVariablesG (s : Solver) : Solver :=
  let limit := s.effortLimit s.stats.eliminate_resolutions s.options.eliminateeffort
  let s := elimRoundsG limit (s.options.forward != 0) (UInt32.ofNat s.options.eliminaterounds) 0 s
  let remain := s.schedule.sizeHeap
  let s := { s with schedule := s.schedule.release }
  if s.inconsistent then s else
  -- C: `!remain && !last_round_eliminated`, where `last_round_eliminated` is the variable of the
  -- function (always zero), not the one of the rounds
  let complete := remain == 0
  let s := s.setNextEliminationBound complete
  if complete then s else
  (List.range s.vars.toNat).foldl (fun s i => s.setVarFlag (UInt32.ofNat i) VarFlags.eliminate false) s

/-- Model of the port of `eliminate` (eliminate.c). -/
def eliminateCoreG (s : Solver) : Solver :=
  let s := s.backtrackPropagateAndFlushTrailG
  -- C asserts `!solver->inconsistent`: a conflict of this propagation (impossible in C) stops the
  -- port (`notPorted`), as after the same call in `reduce`
  if s.notPorted then s else
  let s := s.initMapAndKitten
  -- `kissat_enter_dense_mode (solver, 0)`
  let s := s.flushLargeWatches
  let s := { s with watching := false }
  let s := s.eliminateVariablesG
  let s := s.resumeSparseModeElimG
  s.resetMapAndKitten

/-- Model of the port of `kissat_eliminate` (eliminate.c). -/
def eliminateG (s : Solver) : UInt32 × Solver :=
  let s := INC! s eliminations
  let s := s.eliminateCoreG
  let s := s.classify
  let s := s.updateEliminateLimit
  let s := { s with last := { s.last with ticksEliminate := s.stats.search_ticks } }
  -- after a failed check the result is `unknown`
  (if s.inconsistent && !s.notPorted then 20 else 0, s)

end Solver
end LeanKissat
