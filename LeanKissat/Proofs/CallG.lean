import LeanKissat.Proofs.PropG
import LeanKissat.Proofs.SortModel

/-!
# Models of the callers of the propagation

The code (`Search/`) passes the certificates of the propagation (`PropPre`, erased at runtime)
from its callers. The proofs reason about the models below: verbatim copies of the code without these certificates,
calling the models of the propagation of `Proofs/PropG.lean` (suffix `G`). The equations
`*_eqG` of `Proofs/CallGEq.lean` show that code and model compute the same.
-/

namespace LeanKissat
namespace Solver

/-! ### Models of `Search/Reduce.lean` -/

def backtrackPropagateAndFlushTrailG (s : Solver) : Solver :=
  if s.level != 0 then
    let s := s.backtrackInConsistentState 0
    (if s.probing then s.probingPropagateG none true else s.searchPropagateG).1
  else s

def flushAndMarkReasonClausesG (s : Solver) (start : Ref) : Bool × Solver :=
  if s.asg.unflushed != 0 then (true, s.backtrackPropagateAndFlushTrailG)
  else (true, s.markReasonClauses start true)

/-! ### Models of `Search/Walk.lean` -/

def resumeSparseModeG (s : Solver) (irr : U32Vec) : Solver :=
  if s.inconsistent then s else
  let s := s.flushLargeConnected
  let s := { s with watching := true }
  let s := s.resumeWatchingIrredundantBinaries irr
  let s := s.watchLargeClauses
  -- `kissat_reset_propagate`
  let s := { s with propagate := 0 }
  if s.probing then (s.probingPropagateG none true).1 else s.searchPropagateG.1

def walkingPhaseG (s : Solver) : Solver :=
  let s := INC! s walks
  -- kissat_enter_dense_mode (solver, &irredundant)
  let (irr, s) := s.flushLargeWatchesIrredundant
  -- kissat_resume_sparse_mode (solver, false, &irredundant)
  (walkMid irr s).resumeSparseModeG irr

def walkG {K W : Solver → Prop} (hk : WarmHooks K W) (s : Solver) (hs : s.stable = true) (hW : W s) :
    Solver :=
  if !s.walking then s else
  let s := if s.options.warmup != 0 then s.warmup hk hs hW else s
  s.walkingPhaseG

/-! ### Models of `Search/Rephase.lean` -/

def resetPhasesG {K W : Solver → Prop} (hk : WarmHooks K W) (s : Solver) (hs : s.stable = true)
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
    s := s0.walkG hk hs hW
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
  -- UPDATE_CONFLICT_LIMIT (rephaseG, rephased, NLOG3N, false)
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

structure RephaseHooksG (I K W : Solver → Prop) : Prop where
  warm : WarmHooks K W
  bpft : ∀ s : Solver, s.backtrackPropagateAndFlushTrailG.stable = s.stable
  pre : ∀ s : Solver, I s → W (INC! s.backtrackPropagateAndFlushTrailG rephased)

def rephaseG {I K W : Solver → Prop} (hk : RephaseHooksG I K W) (s : Solver) (hs : s.stable = true)
    (h : I s) : Solver :=
  let t := s.backtrackPropagateAndFlushTrailG
  let t := INC! t rephased
  t.resetPhasesG hk.warm (by show s.backtrackPropagateAndFlushTrailG.stable = true; rw [hk.bpft]; exact hs)
    (hk.pre s h)

/-! ### Models of `Search/Substitute.lean` -/

-- `drSearchG` decides its certificate classically; these models are never executed.
noncomputable section

def substituteUnitsLoopG (units : Array Lit) : Nat → Solver → Solver
  | 0, s => s
  | i + 1, s =>
    if s.inconsistent then s else
    let unit := units[i]!
    let v := s.value unit
    if vPos v then substituteUnitsLoopG units i s
    else if vNeg v then { s with inconsistent := true }
    else
      -- substitute_units: STATISTIC
      substituteUnitsLoopG units i (s.learnedUnit unit |>.probingPropagateG none false).1

def substituteUnitsG (s : Solver) (units : Array Lit) : Solver :=
  substituteUnitsLoopG units units.size s

open Classical in
/-- The search of `determine_representatives`: the certified search where its certificate holds
  (always, on the states of the proofs). -/
def drSearchG (s : Solver) : SubstDR :=
  if h : DRAct s then s.drSearch h
  else { repr := #[], mark := #[], reach := #[], scc := #[], work := #[], units := #[] }

theorem drSearchG_eq (s : Solver) (h : DRAct s) : s.drSearchG = s.drSearch h := by
  unfold drSearchG; rw [dite_eq_left h]

def determineRepresentativesG (s : Solver) : Array UInt32 × Solver :=
  let d := s.drSearchG
  let s := ADD! s substitute_ticks d.ticks
  let s := s.substituteUnitsG d.units
  (d.repr.mapIdx (fun l r => if r == INVALID_LIT then UInt32.ofNat l else r), s)

def substituteBinariesG (s : Solver) (repr : Array UInt32) : Solver :=
  if s.inconsistent then s else
  let (s, units, deleted) := sbLoop repr (2 * s.vars.toNat) 0 s #[] #[]
  let s := s.substituteUnitsG units
  deleted.foldl (fun s (lit, other) => s.deleteBinary lit other) s

def substituteClausesG (s : Solver) (repr : Array UInt32) : Solver :=
  if s.inconsistent then s else
  let (s, units, garbage) := scLoop repr (s.arena.clauseRefsFrom 0).toList s #[] #[]
  let s := s.substituteUnitsG units
  garbage.foldl (fun s c => s.markClauseAsGarbage c) s

def substituteRoundG (s : Solver) : Bool × Solver :=
  let active := s.active
  let (repr, s) := s.determineRepresentativesG
  let eliminate := s.substituteEliminate repr
  let s := s.substituteBinariesG repr
  let s := s.substituteClausesG repr
  let s := s.removeRepresentativeEquivalences repr eliminate
  (!s.inconsistent && active - s.active != 0, s)

def substituteRoundsLoopG (complete : Bool) (round maxRounds : Nat) (s : Solver) : Solver :=
  if round ≤ maxRounds then
    let before := s.stats.substitute_ticks
    let (more, s) := s.substituteRoundG
    if !more then s else
    let ticks := s.stats.substitute_ticks - before
    let stop := !complete &&
      let reference := s.stats.search_ticks - s.last.ticksProbe
      let fraction := s.options.substituteeffort.toFloat * 1e-3
      ticks > (fraction * reference.toFloat).toUInt64
    if stop then s else substituteRoundsLoopG complete (round + 1) maxRounds s
  else s
termination_by maxRounds + 1 - round

def substituteRoundsG (s : Solver) (complete : Bool) : Solver :=
  -- substitutions: STATISTIC
  let s := substituteRoundsLoopG complete 1 s.options.substituterounds s
  if s.inconsistent then s else
  let s := s.watchLargeClauses
  let s := { s with largeClausesWatchedAfterBinaryClauses := true, propagate := 0 }
  (s.probingPropagateG none true).1

def substituteG (complete : Bool) (s : Solver) : Solver :=
  if s.inconsistent then s else
  let s := { s with largeClausesWatchedAfterBinaryClauses := false }
  if s.options.substitute == 0 then s
  else if s.terminationFlagged then s
  else s.substituteRoundsG complete

/-! ### Models of `Search/Vivify.lean` -/

def vivifyLearnUnitG (s : Solver) (c : Ref) : Solver :=
  let s := s.backtrackWithoutUpdatingPhases 0
  let unit := s.clause.get! 0
  -- `kissat_learned_unit` asserts that the unit is unassigned: it is a candidate literal not
  -- assigned at the root, and only root assignments remain (`vivifyLearnUnit_spec`)
  let s := s.learnedUnit unit
  let s := { s with iterating := true }
  let s := s.markClauseAsGarbage c
  -- vivify_units: STATISTIC
  (s.probingPropagateG none true).1

def vivifyLearnG (s : Solver) (c : Ref) (implied : Lit) : Solver :=
  if s.clause.size == 1 then s.vivifyLearnUnitG c
  else if s.clause.size == 2 then s.vivifyLearnBinary c
  else s.vivifyLearnLarge c implied

def vivifyAssumeLoopG (cand : Ref) (sorted : Array Lit) (i : Nat) (level : UInt32) (s : Solver) :
    VivifyAssume :=
  if h : i < sorted.size then
    let lit := sorted[i]
    let old := level
    let level := level + 1
    let reuse := old < s.level && s.frameDecisionAt level == NOT lit
    if reuse then
      -- vivify_reused, vivify_probes: COUNTER
      let s := INC! s vivify_reused
      let s := INC! s vivify_probes
      vivifyAssumeLoopG cand sorted (i + 1) level s
    else
      let s := if old < s.level then s.backtrackWithoutUpdatingPhases (level - 1) else s
      let v := s.value lit
      if vNeg v then vivifyAssumeLoopG cand sorted (i + 1) level s
      else if vPos v then ⟨s, lit, none⟩
      else
        let s := INC! s vivify_probes
        let s := s.internalAssume (NOT lit)
        let p := s.propagate
        let (s, conflict) := s.probingPropagateG (some cand) true
        match conflict with
        | some c => ⟨s, INVALID_LIT, some c⟩
        | none =>
          let implied := s.vivifyImpliedFrom p
          if implied != INVALID_LIT then ⟨s, implied, none⟩
          else vivifyAssumeLoopG cand sorted (i + 1) level s
  else ⟨s, INVALID_LIT, none⟩
termination_by sorted.size - i

def vivifyInstantiateG (s : Solver) (cand : Ref) (sorted : Array Lit) : Solver × Bool × Option CRef :=
  -- C asserts that the level is above 2 (a vivified clause has at least three sorted literals)
  -- and that it is the number of sorted literals (`inst_level`)
  let lit := sorted.back!
  -- C asserts that `lit` is false on the current level: the sorted literals are the negated
  -- decisions, and the others are on lower levels (`inst_last`); after backtracking one level it
  -- is unassigned
  let s := s.backtrackWithoutUpdatingPhases (s.level - 1)
  let s := s.internalAssume lit
  let (s, conflict) := s.probingPropagateG (some cand) true
  match conflict with
  | some c => (s.vivifyStrengthenAfterInstantiation cand lit, true, some c)
  | none => (s.backtrackWithoutUpdatingPhases (s.level - 2), false, none)

def vivifyOutcomeG (s : Solver) (cand : Ref) (sorted : Array Lit) (implied : Lit)
    (conflict : Option CRef) (subsuming : Option CRef) (redundant : Bool) : Solver × Bool × Option CRef :=
  match subsuming with
  | some sub => (s.vivifySubsumed cand sub, true, conflict)
  | none =>
    if s.vivifyShrinkable sorted conflict.isSome then (s.vivifyLearnG cand implied, true, conflict)
    else if implied != INVALID_LIT && s.arena.redundant cand then
      (s.markClauseAsGarbage cand, true, conflict)
    else if (conflict.isSome || implied != INVALID_LIT) && !s.arena.redundant cand && !redundant then
      (s.markClauseAsGarbage cand, true, conflict)
    else if implied != INVALID_LIT then (s, false, conflict)
    else s.vivifyInstantiateG cand sorted

/-! The models from here on call the model of the deduction `vivifyDeduceG`, which is not
  computable; they are only used in proofs (inside the `noncomputable section` above). -/

open Classical in
/-- The model of `vivify_deduce`: the deduction with its certificate if the certificate
  holds (it does in every vivification, `ded_vdpre`), else a stop. -/
def vivifyDeduceG (s : Solver) (cand : Ref) (conflict : Option CRef) (implied : Lit) :
    Solver × Option CRef × Bool :=
  if h : VDPre s cand conflict implied then s.vivifyDeduce cand conflict implied h
  else ({ s with outOfResources := true }, none, false)

def vivifyClauseG (s : Solver) (counts : Array UInt32) (cand : Ref) : Solver × Bool :=
  let lits := s.arena.lits cand
  match s.vivifyRootLits lits with
  | none => (s.markClauseAsGarbage cand, false)
  | some sorted =>
    -- C asserts that at least two literals are not false at the root: the watches are not (the
    -- root part of the watch invariant, `VB.r0`, as the clause is not satisfied at the root)
    if sorted.size == 2 then (s, false) else
    -- vivify_checks: COUNTER
    let s := INC! s vivify_checks
    let s := s.vivifyReasonBacktrack cand lits
    let sorted := Sorting.sortArrayG (moreOccurrences counts) (moreOccurrences_irrefl counts) sorted
    let s := s.vivifyMarkSorted sorted
    let A := vivifyAssumeLoopG cand sorted 0 0 s
    let s := A.s
    let implied := if A.implied != INVALID_LIT then s.vivifyBetterImplied sorted else INVALID_LIT
    let levelAfter := s.level
    let (s, subsuming, redundant) := s.vivifyDeduceG cand A.conflict implied
    let s := s.vivifyUnmarkSorted sorted
    let (s, res, conflict) := s.vivifyOutcomeG cand sorted implied A.conflict subsuming redundant
    let s := s.resetVivifyAnalyzed
    let s := if conflict.isSome && s.level == levelAfter then
      s.backtrackWithoutUpdatingPhases (s.level - 1) else s
    let s := s.reestablishWatchInvariant cand
    let s := if res then INC! s vivified else s
    (s, res)

def vivifyRoundLoopG (limit : UInt64) (counts : Array UInt32) (schedule : Array Ref) (tried vivified : Nat)
    (s : Solver) : Solver × Array Ref × Nat × Nat :=
  if _h : schedule.size = 0 then (s, schedule, tried, vivified)
  else if s.stats.probing_ticks > limit then (s, schedule, tried, vivified)
  else if s.terminationFlagged then (s, schedule, tried, vivified)
  else
    let cand := schedule.back!
    let schedule := schedule.pop
    -- C asserts that the candidate is not garbage: the scheduled candidates are distinct live
    -- clauses, and vivifying one keeps the other live clauses live
    let tried := tried + 1
    let (s, res) := s.vivifyClauseG counts cand
    let vivified := if res then vivified + 1 else vivified
    if s.inconsistent then (s, schedule, tried, vivified) else
    let s := { s with arena := s.arena.setVivify cand false }
    vivifyRoundLoopG limit counts schedule tried vivified s
termination_by schedule.size
decreasing_by all_goals (simp [Array.size_pop]; omega)

/-- The model of sorting the literals of a clause by counts (with the guarded sort model). -/
def sortClauseByCountsG (a : Arena) (counts : Array UInt32) (c : Ref) : Arena :=
  let lo := Arena.litPos c 0
  { words := Sorting.sortRangeG (moreOccurrences counts) (moreOccurrences_irrefl counts) a.words lo
      (lo + (a.size c).toNat) }

def sortVivificationCandidatesG (s : Solver) (v : Vivifier) : Solver × Vivifier :=
  if v.tier != 0 then
    let a := v.schedule.foldl (fun a c => sortClauseByCountsG a v.counts c) s.arena
    let sched := Sorting.sortArray (worseCandidate a v.counts) (worseCandidate_asymm a v.counts) v.schedule
    ({ s with arena := a }, { v with schedule := sched })
  else
    let crs := v.schedule.map (initCountref s.arena v.counts)
    let crs := Radix.radixSortArray32 (fun cr => ~~~cr.size) crs
    let crs := Radix.radixSortArray32 (fun cr => cr.count) crs
    let crs := Radix.radixSortArray32 (fun cr => if cr.vivify then 1 else 0) crs
    (s, { v with schedule := crs.map (·.ref) })

def roundSetupG (s : Solver) (v : Vivifier) : Solver × Vivifier :=
  let s := s.flushLargeWatches
  let (s, v) := s.scheduleVivificationCandidates v
  let (s, v) := if s.options.vivifysort != 0 then
      if v.tier != 0 || s.stats.clauses_irredundant / 10 ≤ s.stats.clauses_redundant then
        s.sortVivificationCandidatesG v
      else (s, v)
    else (s, v)
  (s.watchLargeClauses, v)

def vivifyRoundG (s : Solver) (v : Vivifier) (limit : UInt64) : Solver × Vivifier :=
  if v.tier != 0 && s.stats.clauses_redundant == 0 then (s, v) else
  let s := s.flushLargeWatches
  let (s, v) := s.scheduleVivificationCandidates v
  let (s, v) := if s.options.vivifysort != 0 then
      if v.tier != 0 || s.stats.clauses_irredundant / 10 ≤ s.stats.clauses_redundant then
        s.sortVivificationCandidatesG v
      else (s, v)
    else (s, v)
  let s := s.watchLargeClauses
  let (s, schedule, tried, vivified) := vivifyRoundLoopG limit v.counts v.schedule 0 0 s
  let s := if s.level != 0 then s.backtrackWithoutUpdatingPhases 0 else s
  (s, { v with schedule := schedule, tried := tried, vivified := vivified })

def vivifyBudgetRoundG (s : Solver) (v : Vivifier) (limit total : UInt64) (sum b : Float) (run : Bool)
    (v' : Vivifier) : Solver × Vivifier × UInt64 :=
  if run then
    let limit := (limit.toFloat + total.toFloat * b / sum).toUInt64
    let r := s.vivifyRoundG v' limit
    (r.1, r.2, limit)
  else (s, v, limit)

def vivifyRoundsIrrG (r : Solver × Vivifier × UInt64) (total : UInt64) (sum irrBudget : Float) : Solver :=
  if irrBudget != 0 && !r.1.inconsistent && !r.1.terminationFlagged then
    let r := r.1.vivifyBudgetRoundG r.2.1 r.2.2 total sum irrBudget true { clearVivifier r.2.1 with tier := 0 }
    let bumpvivifyirrdelay := r.1.options.bumpvivifyirrdelay
    let bumpvivifyirrdelay :=
      if bumpvivifyirrdelay == 1 && average r.2.1.vivified r.2.1.tried < 0.01 then 0 else bumpvivifyirrdelay
    let d := r.1.delays.vivifyirr
    let d := if bumpvivifyirrdelay != 0 then bumpDelay d else reduceDelay d
    { r.1 with delays := { r.1.delays with vivifyirr := d } }
  else r.1

def vivifyRounds3G (r : Solver × Vivifier × UInt64) (total : UInt64) (sum tier3Budget irrBudget : Float) :
    Solver :=
  vivifyRoundsIrrG (r.1.vivifyBudgetRoundG r.2.1 r.2.2 total sum tier3Budget
    (tier3Budget != 0 && !r.1.inconsistent && !r.1.terminationFlagged) { clearVivifier r.2.1 with tier := 3 })
    total sum irrBudget

def vivifyRounds2G (r : Solver × Vivifier × UInt64) (total : UInt64) (sum tier2Budget tier3Budget irrBudget : Float) :
    Solver :=
  vivifyRounds3G (r.1.vivifyBudgetRoundG r.2.1 r.2.2 total sum tier2Budget
    (tier2Budget != 0 && !r.1.inconsistent && !r.1.terminationFlagged) { clearVivifier r.2.1 with tier := 2 })
    total sum tier3Budget irrBudget

def vivifyRoundsG (s : Solver) (total limit : UInt64) (sum tier1Budget tier2Budget tier3Budget irrBudget : Float) :
    Solver :=
  let v : Vivifier := { counts := Array.replicate (2 * s.vars.toNat) 0 }
  vivifyRounds2G (s.vivifyBudgetRoundG v limit total sum tier1Budget (tier1Budget != 0) { v with tier := 1 })
    total sum tier2Budget tier3Budget irrBudget

def vivifyG (s : Solver) : Solver :=
  if s.inconsistent then s
  else if s.options.vivify == 0 then s
  else if s.terminationFlagged then s
  else
    -- `DELAYING (vivifyirr)` decrements the delay counter
    let d := s.delays.vivifyirr
    let delaying := d.count != 0
    let s := if delaying then
      { s with delays := { s.delays with vivifyirr := { d with count := d.count - 1 } } } else s
    let irrBudget : Float := if delaying then 0 else (UInt64.ofNat s.options.vivifyirr).toFloat
    let noRed := s.stats.clauses_redundant == 0
    let tier1Budget : Float := if noRed then 0 else (UInt64.ofNat s.options.vivifytier1).toFloat
    let tier2Budget : Float := if noRed then 0 else (UInt64.ofNat s.options.vivifytier2).toFloat
    let tier3Budget : Float := if noRed then 0 else (UInt64.ofNat s.options.vivifytier3).toFloat
    let sum := irrBudget + tier1Budget + tier2Budget + tier3Budget
    if sum == 0 then s else
    -- vivifications: COUNTER
    let s := INC! s vivifications
    let limit := s.effortLimit s.stats.probing_ticks s.options.vivifyeffort
    let total := limit - s.stats.probing_ticks
    let limit := s.stats.probing_ticks
    let (tier1Budget, tier2Budget) :=
      if tier1Budget != 0 && tier2Budget != 0 && s.vivifyTier1Limit == s.vivifyTier2Limit then
        (tier1Budget + tier2Budget, 0) else (tier1Budget, tier2Budget)
    s.vivifyRoundsG total limit sum tier1Budget tier2Budget tier3Budget irrBudget

/-! ### Models of `Search/Probe.lean` -/

def backboneRoundEndG (previous : Nat) (r : BBRound) : Solver × Array Lit × Bool :=
  let (s, cands) := if r.inconsistent == INVALID_LIT then flushBackboneCandidates r.s r.cands
    else (r.s, r.cands)
  let s := if s.asg.trail.size != 0 then s.backboneBacktrack 0 0 else s
  let failed := r.failed
  let units := r.units
  let (stop, s) :=
    if r.inconsistent == INVALID_LIT && previous < failed then
      let s := learnBackboneUnits units s previous failed
      let (s, c) := s.probingPropagateG none true
      (c.isSome, s)
    else (false, s)
  (s, cands, stop)

structure BBHooksG (K : Solver → Array Lit → Nat → Array Lit → Prop) : Prop where
  bin : ∀ {s c f u}, K s c f u → BinOK s
  ana : ∀ {s c f u}, K s c f u → BBCandPre c s
  round : ∀ s c f u tl (hb : BinOK s) (hk : K s c f u),
    (backboneRoundEndG f (backboneCandLoop c tl 0 #[] f u s hb (ana hk))).2.2 = false →
    (backboneCandLoop c tl 0 #[] f u s hb (ana hk)).inconsistent = INVALID_LIT →
    K (backboneRoundEndG f (backboneCandLoop c tl 0 #[] f u s hb (ana hk))).1
      (backboneRoundEndG f (backboneCandLoop c tl 0 #[] f u s hb (ana hk))).2.1
      (backboneCandLoop c tl 0 #[] f u s hb (ana hk)).failed (backboneCandLoop c tl 0 #[] f u s hb (ana hk)).units

def backboneRoundsG {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooksG K)
    (ticksLimit : UInt64) (roundLimit : Nat) (round : Nat) (cands : Array Lit)
    (failed : Nat) (units : Array Lit) (s : Solver) (h : K s cands failed units) : Solver × Array Lit × Lit :=
  if round ≥ roundLimit then (s, cands, INVALID_LIT)
  else if s.stats.backbone_ticks > ticksLimit then (s, cands, INVALID_LIT)
  else if s.terminationFlagged then (s, cands, INVALID_LIT)
  else
    let previous := failed
    -- backbone_rounds: METRIC
    let r := backboneCandLoop cands ticksLimit 0 #[] failed units s (hK.bin h) (hK.ana h)
    let e := backboneRoundEndG previous r
    -- backbone_implied: METRIC
    if hs : e.2.2 then (e.1, e.2.1, INVALID_LIT)
    else if hi : r.inconsistent != INVALID_LIT then (e.1, e.2.1, r.inconsistent)
    else if e.2.1.isEmpty then (e.1, e.2.1, INVALID_LIT)
    else backboneRoundsG hK ticksLimit roundLimit (round + 1) e.2.1 r.failed r.units e.1
      (hK.round s cands failed units ticksLimit (hK.bin h) h (by simpa using hs) (by simpa using hi))
termination_by roundLimit - round

def computeBackboneG {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooksG K) (s : Solver)
    (h : BBStart K s) : Solver :=
  let cands := s.scheduleBackboneCandidates
  let ticksLimit := s.effortLimit s.stats.backbone_ticks s.options.backboneeffort
  let roundLimit := min (UInt64.ofNat s.options.backbonerounds * s.stats.backbone_computations).toNat
    s.options.backbonemaxrounds
  let (s, cands, inconsistent) := backboneRoundsG hK ticksLimit roundLimit 0 cands 0 #[] s h
  let s :=
    if inconsistent != INVALID_LIT && !s.inconsistent then
      (s.learnedUnit inconsistent).probingPropagateG none true |>.1
    else s
  if s.inconsistent then s else s.keepBackboneCandidates cands

def binaryClausesBackboneG {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooksG K) (s : Solver)
    (h : s.inconsistent = false → BBStart K (INC! s backbone_computations)) : Solver :=
  if hi : s.inconsistent then s
  else if s.options.backbone == 0 then s
  else if s.terminationFlagged then s
  else computeBackboneG hK (INC! s backbone_computations) (h (by simpa using hi))

def transitiveReduceG (s : Solver) (src : Lit) (limit : UInt64) (h : BinOK s) : Solver × Bool :=
  let s := transitiveReduceTicks s src
  let r := transitiveSrcLoop src limit (s.watchesOf src).size 0 0 s ((BinOK.of_frame (t := s) h ⟨rfl, rfl, rfl⟩).tbin src)
  let s := r.s
  let s := if r.reduced != 0 then s.modifyWatches src dropIllegalWatches else s
  if r.failed then
    -- transitive_units: METRIC
    let s := (s.learnedUnit src).probingPropagateG none true |>.1
    (s, true)
  else (s, r.reduced != 0)

structure TRHooksG (K : Solver → Prop) (KS : UInt32 → Solver → Prop) : Prop where
  flag : ∀ s idx, K s → K (s.setVarFlag idx VarFlags.transitive false)
  start : ∀ s idx, K s → s.isActive idx = true → KS idx s
  bin : ∀ idx s, KS idx s → BinOK s
  step : ∀ idx sign s limit (hb : BinOK s), KS idx s → sign < 2 →
    s.value (2 * idx + UInt32.ofNat sign) = 0 →
    (s.transitiveReduceG (2 * idx + UInt32.ofNat sign) limit hb).1.inconsistent = false →
    KS idx (s.transitiveReduceG (2 * idx + UInt32.ofNat sign) limit hb).1
  back : ∀ idx s, KS idx s → K s

def transitiveProbeLoopG.transitiveSign {K : Solver → Prop} {KS : UInt32 → Solver → Prop} (hT : TRHooksG K KS)
    (limit : UInt64) (idx : UInt32) (sign : Nat) (s : Solver) (h : KS idx s) : Solver × Bool :=
  if hs : sign < 2 then
    let lit := 2 * idx + UInt32.ofNat sign
    if hv : s.value lit != 0 then transitiveProbeLoopG.transitiveSign hT limit idx (sign + 1) s h
    else
      let s' := (s.transitiveReduceG lit limit (hT.bin idx s h)).1
      if hc : s'.inconsistent || s'.stats.transitive_ticks > limit || s'.terminationFlagged then (s', true)
      else transitiveProbeLoopG.transitiveSign hT limit idx (sign + 1) s'
        (hT.step idx sign s limit _ h hs (by simpa using hv) (Bool.or3_left hc))
  else (s, false)
termination_by 2 - sign

theorem transitiveSign_KSG {K : Solver → Prop} {KS : UInt32 → Solver → Prop} (hT : TRHooksG K KS)
    (limit : UInt64) (idx : UInt32) (sign : Nat) (s : Solver) (h : KS idx s) :
    (transitiveProbeLoopG.transitiveSign hT limit idx sign s h).2 = false →
      KS idx (transitiveProbeLoopG.transitiveSign hT limit idx sign s h).1 := by
  rw [transitiveProbeLoopG.transitiveSign]
  split
  · dsimp only
    split
    · exact transitiveSign_KSG hT limit idx (sign + 1) s h
    · split
      · intro e; simp at e
      · exact transitiveSign_KSG hT limit idx (sign + 1) _ _
  · intro _; exact h
termination_by 2 - sign

def transitiveProbeLoopG {K : Solver → Prop} {KS : UInt32 → Solver → Prop} (hT : TRHooksG K KS)
    (limit : UInt64) (probes : Array UInt32) (s : Solver) (h : K s) : Solver × Array UInt32 :=
  if _h : probes.size = 0 then (s, probes)
  else
    let idx := probes.back!
    let probes := probes.pop
    let s := s.setVarFlag idx VarFlags.transitive false
    have h1 : K s := hT.flag _ idx h
    if ha : !s.isActive idx then transitiveProbeLoopG hT limit probes s h1
    else
      let r := transitiveProbeLoopG.transitiveSign hT limit idx 0 s (hT.start s idx h1 (by simpa using ha))
      if hr : r.2 then (r.1, probes)
      else transitiveProbeLoopG hT limit probes r.1 (hT.back idx _ (transitiveSign_KSG hT _ _ _ _ _ (by simpa using hr)))
termination_by probes.size
decreasing_by all_goals (simp [Array.size_pop]; omega)

def transitiveReductionG {K : Solver → Prop} {KS : UInt32 → Solver → Prop} (hT : TRHooksG K KS) (s : Solver)
    (h : s.inconsistent = false → K s.prioritizeBinaries) : Solver :=
  if hi : s.inconsistent then s
  else if s.options.transitive == 0 then s
  else if s.terminationFlagged then s
  else
    -- transitive_reductions: METRIC
    let s := s.prioritizeBinaries
    let limit := s.effortLimit s.stats.transitive_ticks s.options.transitiveeffort
    let probes := s.scheduleTransitive
    let (s, probes) := transitiveProbeLoopG hT limit probes s (h (by simpa using hi))
    if s.options.transitivekeep != 0 then s
    else Id.run do
      let mut s := s
      for idx in probes do
        s := s.setVarFlag idx VarFlags.transitive false
      return s

def bbStepG {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooksG K) (s : Solver)
    (h : BBPre K s) : Solver :=
  if hn : s.outOfResources then s else binaryClausesBackboneG hK s (h (by simpa using hn))

def trStepG {K : Solver → Prop} {KS : UInt32 → Solver → Prop} (hT : TRHooksG K KS) (s : Solver)
    (h : s.outOfResources = false → s.inconsistent = false → K s.prioritizeBinaries) : Solver :=
  if hn : s.outOfResources then s else transitiveReductionG hT s (h (by simpa using hn))

structure ProbeHooksG (J0 J : Solver → Prop) (Kb : Solver → Array Lit → Nat → Array Lit → Prop)
    (Kt : Solver → Prop) (KSt : UInt32 → Solver → Prop) : Prop where
  first : ∀ t, J0 t → J (unlessOOR backtrackPropagateAndFlushTrailG t)
  congPre : ∀ t, J t → t.outOfResources = false → CongPre t
  cong : ∀ t (ht : J t), J (congStep t (congPre t ht))
  subst : ∀ t, J t → J (unlessOOR (substituteG false) t)
  viv : ∀ t, J t → J (unlessOOR vivifyG t)
  swPre : ∀ t, J t → t.outOfResources = false → SweepPre t
  sweep : ∀ t (ht : J t), J (swStep t (swPre t ht))
  facPre : ∀ t, J t → t.outOfResources = false → FactorPre t
  factor : ∀ t (ht : J t), J (facStep t (facPre t ht))
  htr : TRHooksG Kt KSt
  tr : ∀ t, J t → t.outOfResources = false → t.inconsistent = false → Kt t.prioritizeBinaries
  trKeep : ∀ t (ht : J t), J (trStepG htr t (tr t ht))
  hbb : BBHooksG Kb
  bbS : ∀ t, J t → BBPre Kb (unlessOOR (substituteG false) t)
  bbT : ∀ t (ht : J t), BBPre Kb (trStepG htr (unlessOOR (substituteG false) t) (tr _ (subst t ht)))
  bbKeep : ∀ t (hb : BBPre Kb t), J t → J (bbStepG hbb t hb)
  last : ∀ t, J t → J0 t

variable {J0 J : Solver → Prop} {Kb : Solver → Array Lit → Nat → Array Lit → Prop} {Kt : Solver → Prop}
  {KSt : UInt32 → Solver → Prop}

def probeRoundG (H : ProbeHooksG J0 J Kb Kt KSt) (s : Solver) (h : J0 s) : Solver :=
  let s1 := unlessOOR backtrackPropagateAndFlushTrailG s
  have h1 := H.first s h
  -- STOP_SEARCH_AND_START_SIMPLIFIER and kissat_phase: profiling and output only
  let s2 := congStep s1 (H.congPre s1 h1)
  have h2 := H.cong s1 h1
  let s3 := unlessOOR (substituteG false) s2
  have h3 := H.subst s2 h2
  let s4 := bbStepG H.hbb s3 (H.bbS s2 h2)
  have h4 := H.bbKeep s3 _ h3
  let s5 := unlessOOR vivifyG s4
  have h5 := H.viv s4 h4
  let s6 := swStep s5 (H.swPre s5 h5)
  have h6 := H.sweep s5 h5
  let s7 := unlessOOR (substituteG false) s6
  have h7 := H.subst s6 h6
  let s8 := trStepG H.htr s7 (H.tr s7 h7)
  let s9 := bbStepG H.hbb s8 (H.bbT s6 h6)
  have h9 := H.bbKeep s8 (H.bbT s6 h6) (H.trKeep s7 h7)
  facStep s9 (H.facPre s9 h9)

theorem probeRound_JG (H : ProbeHooksG J0 J Kb Kt KSt) (s : Solver) (h : J0 s) : J (probeRoundG H s h) :=
  H.factor _ (H.bbKeep _ _ (H.trKeep _ (H.subst _ (H.sweep _ (H.viv _ (H.bbKeep _ _ (H.subst _ (H.cong _
    (H.first _ h)))))))))

def probeRoundsG (H : ProbeHooksG J0 J Kb Kt KSt) (s : Solver) (h : J0 s) (round maxRounds : Nat) : Solver :=
  if round < maxRounds then
    let before := s.active
    let s' := probeRoundG H s h
    if s'.inconsistent || before == s'.active then s'
    else probeRoundsG H s' (H.last _ (probeRound_JG H s h)) (round + 1) maxRounds
  else s
termination_by maxRounds - round

def probeG (H : ProbeHooksG J0 J Kb Kt KSt) (s : Solver) (h : J0 s.probeStart) : UInt32 × Solver :=
  probeFinish (probeRoundsG H s.probeStart h 0 s.options.proberounds)

/-! ### Models of `Search/ElimDense.lean` -/

def resumeSparseModeElimG (s : Solver) : Solver :=
  if s.inconsistent then s else
  let s := s.flushLargeConnected
  let s := { s with watching := true }
  let s := s.resumeWatchingAfterElim
  let s := { s with propagate := 0 }
  if s.probing then (s.probingPropagateG none true).1 else s.searchPropagateG.1

end

end Solver
end LeanKissat
