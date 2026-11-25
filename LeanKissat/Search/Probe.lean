import LeanKissat.Search.Reorder
import LeanKissat.Search.Search

/-!
Probing (`probe.c`): the probing rounds with the binary clause backbone (`backbone.c`) and
transitive reduction (`transitive.c`). The other probing techniques (congruence closure,
substitution, vivification with a positive budget, sweeping, factorization) are not ported: when
one of them would run, the solver stops with `unknown` (`notPorted`).

Counters of kind `METRIC` and `STATISTIC` are not kept (as everywhere in the port); only the
`COUNTER`s that steer the search are.
-/
namespace LeanKissat
namespace Solver

/-! ### Shared helpers -/

/-- `SET_EFFORT_LIMIT (LIMIT, NAME, START)` (kimits.h) for the counter value `start`, with the
  overflow flag of the addition. -/
def effortLimit (s : Solver) (start : UInt64) (effortOpt : Nat) : UInt64 × Bool :=
  let ticks := s.stats.search_ticks
  let last := if s.probing then s.last.ticksProbe else s.last.ticksEliminate
  let reference := ticks - last
  let minEffort : UInt64 := (1e6 * (UInt64.ofNat s.options.mineffort).toFloat).toUInt64
  let reference := if reference < minEffort then minEffort else reference
  let effort := (UInt64.ofNat effortOpt).toFloat * 1e-3
  let delta : UInt64 := (effort * reference.toFloat).toUInt64
  addOverflow start delta

/-- Unassign the trail literals from position `i` on (`values[lit] = values[not_lit] = 0`; C walks
  down from the end, the result is the same). -/
def unassignFrom (values : ByteArray) (trail : U32Vec) (i : Nat) : ByteArray :=
  if i < trail.size then
    let lit := trail.get! i
    unassignFrom ((values.set! lit.toNat 0).set! (NOT lit).toNat 0) trail (i + 1)
  else values
termination_by trail.size - i

/-! ### Entries of the probing techniques that are not ported -/

/-- Port of the entry of `kissat_congruence` (congruence.c). -/
def congruenceEntry (s : Solver) : Solver :=
  if s.inconsistent then s
  else if s.options.congruence == 0 then s
  else if s.options.congruenceands == 0 && s.options.congruenceites == 0 &&
      s.options.congruencexors == 0 then s
  else if s.options.congruenceonce != 0 && s.stats.closures != 0 then s
  else if s.terminationFlagged then s
  else
    let d := s.delays.congruence
    if d.count != 0 then
      { s with delays := { s.delays with congruence := { d with count := d.count - 1 } } }
    else { s with notPorted := true }

/-- Port of the entry of `kissat_substitute` (substitute.c). -/
def substituteEntry (s : Solver) : Solver :=
  if s.inconsistent then s else
  let s := { s with largeClausesWatchedAfterBinaryClauses := false }
  if s.options.substitute == 0 then s
  else if s.terminationFlagged then s
  else { s with notPorted := true }

/-- Port of the entry of `kissat_sweep` (sweep.c). -/
def sweepEntry (s : Solver) : Solver :=
  if s.options.sweep == 0 then s
  else if s.inconsistent then s
  else if s.terminationFlagged then s
  else
    let d := s.delays.sweep
    if d.count != 0 then
      { s with delays := { s.delays with sweep := { d with count := d.count - 1 } } }
    else { s with notPorted := true }

/-- Port of `kissat_factoring` (factor.c). -/
def factoring (s : Solver) : Bool :=
  if s.options.factor == 0 then false
  else if s.active == 0 then false
  else
    let logActive : UInt64 := (Float.log10 s.active.toFloat).toUInt64
    let limit := s.stats.eliminations + UInt64.ofNat s.options.factordelay
    logActive ≤ limit

/-- Port of the entry of `kissat_factor` (factor.c). -/
def factorEntry (s : Solver) : Solver :=
  if s.inconsistent then s
  else if !s.factoring then s
  else if s.limits.factorMarked ≥ s.stats.literals_factor then s
  else { s with notPorted := true }

/-- Port of the entry of `kissat_vivify` (vivify.c). Vivification itself runs only with a
  positive budget, and is not ported. -/
def vivify (s : Solver) : Solver :=
  if s.inconsistent then s
  else if s.options.vivify == 0 then s
  else if s.terminationFlagged then s
  else
    -- `DELAYING (vivifyirr)` decrements the delay counter
    let d := s.delays.vivifyirr
    let delaying := d.count != 0
    let irr := if delaying then 0 else s.options.vivifyirr
    let tiers := if s.stats.clauses_redundant == 0 then 0
      else s.options.vivifytier1 + s.options.vivifytier2 + s.options.vivifytier3
    let s := if delaying then
      { s with delays := { s.delays with vivifyirr := { d with count := d.count - 1 } } } else s
    if irr + tiers == 0 then s else { s with notPorted := true }

/-! ### `backbone.c` -/

/-- `schedule_backbone_candidates` (backbone.c). -/
def scheduleBackboneCandidates (s : Solver) : Array Lit := Id.run do
  let mut cands : Array Lit := #[]
  let mut notRescheduled := 0
  for i in [0:s.vars.toNat] do
    let idx := UInt32.ofNat i
    let f := s.varFlags idx
    if f &&& VarFlags.active == 0 then continue
    let lit := LIT idx
    if f &&& VarFlags.backbone0 != 0 then cands := cands.push lit
    else notRescheduled := notRescheduled + 1
    if f &&& VarFlags.backbone1 != 0 then cands := cands.push (NOT lit)
    else notRescheduled := notRescheduled + 1
  if notRescheduled != 0 then
    for i in [0:s.vars.toNat] do
      let idx := UInt32.ofNat i
      let f := s.varFlags idx
      if f &&& VarFlags.active == 0 then continue
      let lit := LIT idx
      if f &&& VarFlags.backbone0 == 0 then cands := cands.push lit
      if f &&& VarFlags.backbone1 == 0 then cands := cands.push (NOT lit)
  return cands

/-- The backbone flag of a candidate literal. -/
@[inline] def backboneBit (lit : Lit) : UInt32 :=
  if NEGATED lit then VarFlags.backbone1 else VarFlags.backbone0

/-- `keep_backbone_candidates` (backbone.c). -/
def keepBackboneCandidates (s : Solver) (cands : Array Lit) : Solver := Id.run do
  let mut prioritized := 0
  let mut remain := 0
  for lit in cands do
    let idx := IDX lit
    if !s.isActive idx then continue
    remain := remain + 1
    if s.varFlags idx &&& backboneBit lit != 0 then prioritized := prioritized + 1
  if remain == 0 then return s
  if prioritized != 0 then return s
  let mut s := s
  for lit in cands do
    let idx := IDX lit
    if !s.isActive idx then continue
    s := s.setVarFlag idx (backboneBit lit) true
  return s

/-- `backbone_assign` (backbone.c): only the values, the trail, and the reason and level of the
  variable are written. -/
def backboneAssign (s : Solver) (lit : Lit) (reason : UInt32) : Solver :=
  let idx := IDX lit
  let level := s.level
  let a := s.asg
  let s := { s with asg := {} }
  { s with asg := { a with
      values := (a.values.set! lit.toNat VAL_TRUE).set! (NOT lit).toNat VAL_FALSE
      trail := a.trail.push lit
      aReason := a.aReason.set! idx.toNat reason
      aLevel := a.aLevel.set! idx.toNat level } }

/-- The watch loop of `backbone_propagate_literal` (backbone.c) over the watches `ws` of
  `NOT lit`. Returns the conflicting binary clause, if any, and the number of watch words
  touched. -/
def backbonePropLoop (stopEarly : Bool) (ws : WVec) (lit : Lit) (p : Nat) (s : Solver) :
    Solver × Option (Lit × Lit) × Nat :=
  if h : p < ws.size then
    let w := ws[p]
    if watchIsBinary w then
      let other := watchLit w
      let v := s.value other
      if vPos v then backbonePropLoop stopEarly ws lit (p + 1) s
      else if vNeg v then (s, some (NOT lit, other), p + 1)
      else backbonePropLoop stopEarly ws lit (p + 1) (s.backboneAssign other lit)
    else if stopEarly then (s, none, p + 1)
    else backbonePropLoop stopEarly ws lit (p + 2) s
  else (s, none, p)
termination_by ws.size - p

/-- `backbone_propagate_literal` (backbone.c). On a conflict the clause is stored in
  `solver->conflict` (`kissat_binary_conflict`) and the ticks are not counted. -/
def backbonePropagateLiteral (s : Solver) (stopEarly : Bool) (lit : Lit) : Solver × Bool :=
  let (s, c, touched) := backbonePropLoop stopEarly (s.watchesOf (NOT lit)) lit 0 s
  match c with
  | some (a, b) => ({ s with conflictLit0 := a, conflictLit1 := b }, true)
  | none => ({ s with ticks := s.ticks + 1 + cacheLines (UInt64.ofNat touched) }, false)

/-- The loop of `backbone_propagate` (backbone.c).
  -- FUEL: every propagated literal was assigned by `backbone_assign` to an unassigned variable,
  so at most `vars` literals are propagated (`fuel = vars + 1`). -/
def backbonePropagateLoop (stopEarly : Bool) (i : Nat) (s : Solver) : Nat → Solver × Bool × Nat
  | 0 => (s, false, i)
  | fuel + 1 =>
    if i < s.asg.trail.size then
      let (s, c) := s.backbonePropagateLiteral stopEarly (s.asg.trail.get! i)
      if c then (s, true, i + 1) else backbonePropagateLoop stopEarly (i + 1) s fuel
    else (s, false, i)

/-- Port of `backbone_propagate` (backbone.c). -/
def backbonePropagate (s : Solver) : Solver × Bool :=
  let stopEarly := s.largeClausesWatchedAfterBinaryClauses
  let s := { s with ticks := 0 }
  let saved := s.propagate
  let (s, c, i) := backbonePropagateLoop stopEarly saved s (s.vars.toNat + 1)
  let s := { s with propagate := i }
  -- backbone_propagations, probing_propagations: METRIC
  let s := ADD! s propagations (UInt64.ofNat (i - saved))
  let t := s.ticks
  let s := ADD! s backbone_ticks t
  let s := ADD! s probing_ticks t
  -- ticks: STATISTIC
  (s, c)

/-- Port of `backbone_backtrack` (backbone.c). -/
def backboneBacktrack (s : Solver) (saved : Nat) (level : UInt32) : Solver :=
  let a := s.asg
  let s := { s with asg := {} }
  { s with
    asg := { a with values := unassignFrom a.values a.trail saved, trail := a.trail.shrink saved }
    level := level
    propagate := saved }

/-- The trail walk of `backbone_analyze` (backbone.c) from trail position `t` down. C asserts
  that the walk stays inside the trail and that the analyzed literals have binary reasons
  (checked). -/
def backboneAnalyzeLoop (s : Solver) : Nat → Solver × Lit
  | 0 => ({ s with notPorted := true }, INVALID_LIT)
  | t + 1 =>
    let lit := s.asg.trail.get! t
    let idx := IDX lit
    if !s.isAnalyzed idx then backboneAnalyzeLoop s t
    else
      let reason := s.asg.aReason.get! idx.toNat
      if reason == UNIT_REASON || reason == DECISION_REASON then ({ s with notPorted := true }, INVALID_LIT)
      else
        let ridx := IDX reason
        if !s.isAnalyzed ridx then backboneAnalyzeLoop (s.pushAnalyzed ridx) t
        else (s.resetOnlyAnalyzedLiterals, reason)

/-- Port of `backbone_analyze` (backbone.c): the conflict is the binary clause in
  `solver->conflict`. Returns the backbone UIP. -/
def backboneAnalyze (s : Solver) : Solver × Lit :=
  let s := s.pushAnalyzed (IDX s.conflictLit0)
  let s := s.pushAnalyzed (IDX s.conflictLit1)
  backboneAnalyzeLoop s s.asg.trail.size

/-- The result of the candidate loop of one backbone round. -/
structure BBRound where
  s : Solver
  /-- the remaining candidates (`candidates` after the loop) -/
  cands : Array Lit
  failed : Nat
  units : Array Lit
  /-- the literal whose propagation failed after a failed probe, or `INVALID_LIT` -/
  inconsistent : Lit

/-- The candidate loop of a backbone round (`compute_backbone`, backbone.c): `kept` are the
  candidates kept so far (`candidates[0..q)`), `i` is the read position `p`. -/
def backboneCandLoop (cands : Array Lit) (ticksLimit : UInt64) (i : Nat) (kept : Array Lit)
    (failed : Nat) (units : Array Lit) (s : Solver) : BBRound :=
  if h : i < cands.size then
    let probe := cands[i]
    let v := s.value probe
    if vPos v then
      let s := s.setVarFlag (IDX probe) (backboneBit probe) false
      backboneCandLoop cands ticksLimit (i + 1) kept failed units s
    else if vNeg v then
      if s.asg.aLevel.get! (IDX probe).toNat != 0 then
        backboneCandLoop cands ticksLimit (i + 1) (kept.push probe) failed units s
      else backboneCandLoop cands ticksLimit (i + 1) kept failed units s
    else if s.stats.backbone_ticks > ticksLimit || s.terminationFlagged then
      ⟨s, kept ++ cands.extract i cands.size, failed, units, INVALID_LIT⟩
    else
      let level := s.level
      let saved := s.asg.trail.size
      let s := { s with level := level + 1 }
      -- backbone_probes: METRIC
      let s := s.backboneAssign probe DECISION_REASON
      let (s, c) := s.backbonePropagate
      if !c then backboneCandLoop cands ticksLimit (i + 1) (kept.push probe) failed units s
      else
        -- backbone_units: STATISTIC
        let (s, uip) := s.backboneAnalyze
        -- a failed check in the analysis stops the computation (the search ends with `unknown`)
        if s.notPorted then ⟨s, kept, failed + 1, units, INVALID_LIT⟩ else
        let notUip := NOT uip
        let s := s.backboneBacktrack saved level
        -- C asserts in `backbone_assign` that the literal is unassigned (checked)
        if s.value notUip != 0 then ⟨{ s with notPorted := true }, kept, failed + 1, units, INVALID_LIT⟩ else
        let units := units.push notUip
        let s := s.backboneAssign notUip UNIT_REASON
        let (s, c) := s.backbonePropagate
        if c then ⟨s, kept ++ cands.extract (i + 1) cands.size, failed + 1, units, notUip⟩
        else backboneCandLoop cands ticksLimit (i + 1) kept (failed + 1) units s
  else ⟨s, kept, failed, units, INVALID_LIT⟩
termination_by cands.size - i

/-- The flush of the satisfied candidates at the end of a consistent backbone round. -/
def flushBackboneCandidates (s : Solver) (cands : Array Lit) : Solver × Array Lit := Id.run do
  let mut s := s
  let mut kept : Array Lit := #[]
  for probe in cands do
    if vPos (s.value probe) then
      s := s.setVarFlag (IDX probe) (backboneBit probe) false
    else kept := kept.push probe
  return (s, kept)

/-- `kissat_learned_unit` for the backbone units `units[i..n)`. -/
def learnBackboneUnits (units : Array Lit) (s : Solver) (i n : Nat) : Solver :=
  if i < n then learnBackboneUnits units (s.learnedUnit (units[i]!)) (i + 1) n else s
termination_by n - i

/-- The rounds of `compute_backbone` (backbone.c). Returns the solver, the remaining candidates and
  the literal of a failed forced assignment (or `INVALID_LIT`). -/
def backboneRounds (ticksLimit : UInt64) (roundLimit : Nat) (round : Nat) (cands : Array Lit)
    (failed : Nat) (units : Array Lit) (s : Solver) : Solver × Array Lit × Lit :=
  if round ≥ roundLimit then (s, cands, INVALID_LIT)
  else if s.stats.backbone_ticks > ticksLimit then (s, cands, INVALID_LIT)
  else if s.terminationFlagged then (s, cands, INVALID_LIT)
  else
    let previous := failed
    -- backbone_rounds: METRIC
    let r := backboneCandLoop cands ticksLimit 0 #[] failed units s
    -- after a failed check the computation stops (the search ends with `unknown`)
    if r.s.notPorted then (r.s, r.cands, INVALID_LIT) else
    let (s, cands) := if r.inconsistent == INVALID_LIT then flushBackboneCandidates r.s r.cands
      else (r.s, r.cands)
    let s := if s.asg.trail.size != 0 then s.backboneBacktrack 0 0 else s
    let failed := r.failed
    let units := r.units
    let (stop, s) :=
      if r.inconsistent == INVALID_LIT && previous < failed then
        let s := learnBackboneUnits units s previous failed
        let (s, c) := s.probingPropagate none true
        (c.isSome, s)
      else (false, s)
    -- backbone_implied: METRIC
    if stop then (s, cands, INVALID_LIT)
    else if r.inconsistent != INVALID_LIT then (s, cands, r.inconsistent)
    else if cands.isEmpty then (s, cands, INVALID_LIT)
    else backboneRounds ticksLimit roundLimit (round + 1) cands failed units s
termination_by roundLimit - round

/-- Port of `compute_backbone` (backbone.c). -/
def computeBackbone (s : Solver) : Solver :=
  let cands := s.scheduleBackboneCandidates
  let (ticksLimit, o) := s.effortLimit s.stats.backbone_ticks s.options.backboneeffort
  let s := if o then { s with overflowed := true } else s
  let roundLimit := min (s.options.backbonerounds * s.stats.backbone_computations.toNat)
    s.options.backbonemaxrounds
  let (s, cands, inconsistent) := backboneRounds ticksLimit roundLimit 0 cands 0 #[] s
  if s.notPorted then s else
  let s :=
    if inconsistent != INVALID_LIT && !s.inconsistent then
      (s.learnedUnit inconsistent).probingPropagate none true |>.1
    else s
  if s.inconsistent then s else s.keepBackboneCandidates cands

/-- Port of `kissat_binary_clauses_backbone` (backbone.c). -/
def binaryClausesBackbone (s : Solver) : Solver :=
  if s.inconsistent then s
  else if s.options.backbone == 0 then s
  else if s.terminationFlagged then s
  else (INC! s backbone_computations).computeBackbone

/-! ### `transitive.c` -/

/-- One watch list of `prioritize_binaries` (transitive.c): the binary watches first, then the
  large watches, both in their order. -/
def prioritizeWatches (ws : WVec) : WVec := Id.run do
  let mut bin : Array UInt32 := #[]
  let mut large : Array UInt32 := #[]
  let mut p := 0
  -- FUEL: every iteration consumes at least one word
  for _ in [0:ws.size] do
    if p ≥ ws.size then break
    let w := ws.get! p
    if watchIsBinary w then
      bin := bin.push w
      p := p + 1
    else
      large := (large.push w).push (ws.get! (p + 1))
      p := p + 2
  return ⟨bin ++ large⟩

/-- Port of `prioritize_binaries` (transitive.c). -/
def prioritizeBinaries (s : Solver) : Solver := Id.run do
  let mut wss := s.watches
  let s := { s with watches := #[] }
  for lit in [0:2 * s.vars.toNat] do
    wss := wss.modify lit prioritizeWatches
  return { s with watches := wss }

/-- `transitive_assign` (transitive.c): only the values and the trail are written. -/
def transitiveAssign (s : Solver) (lit : Lit) : Solver :=
  let a := s.asg
  let s := { s with asg := {} }
  { s with asg := { a with
      values := (a.values.set! lit.toNat VAL_TRUE).set! (NOT lit).toNat VAL_FALSE
      trail := a.trail.push lit } }

/-- Port of `transitive_backtrack` (transitive.c). -/
def transitiveBacktrack (s : Solver) (saved : Nat) : Solver :=
  let a := s.asg
  let s := { s with asg := {} }
  { s with
    asg := { a with values := unassignFrom a.values a.trail saved, trail := a.trail.shrink saved }
    propagate := saved
    level := 0 }

/-- The outcome of visiting one watch list in the propagation of `transitive_reduce`. -/
inductive TStop where
  | none
  | transitive
  | failed
  deriving BEq, Inhabited

/-- The watch loop of the propagation of `transitive_reduce` (transitive.c) over the watches `ws`
  of `notLit`; `pi` is the position of the probed watch in the watches of `src`. -/
def transitiveWatchLoop (src dst notLit : Lit) (pi : Nat) (ws : WVec) (j : Nat) (s : Solver) :
    Solver × TStop :=
  if h : j < ws.size then
    if notLit == src && j == pi then transitiveWatchLoop src dst notLit pi ws (j + 1) s
    else
      let w := ws[j]
      if !watchIsBinary w then (s, .none)
      else if notLit == src && watchLit w == ILLEGAL_LIT then
        transitiveWatchLoop src dst notLit pi ws (j + 1) s
      else
        let other := watchLit w
        if other == dst then (s, .transitive)
        else
          let v := s.value other
          if vNeg v then (s, .failed)
          else if v == 0 then transitiveWatchLoop src dst notLit pi ws (j + 1) (s.transitiveAssign other)
          else transitiveWatchLoop src dst notLit pi ws (j + 1) s
  else (s, .none)
termination_by ws.size - j

/-- The propagation loop of `transitive_reduce` (transitive.c) from trail position `i`; returns the
  outcome, the next trail position and the inner ticks.
  -- FUEL: every propagated literal was assigned to an unassigned variable, so at most `vars`
  literals are propagated (`fuel = vars + 1`). -/
def transitivePropLoop (src dst : Lit) (pi : Nat) (i : Nat) (ticks : UInt64) (s : Solver) :
    Nat → Solver × TStop × Nat × UInt64
  | 0 => (s, .none, i, ticks)
  | fuel + 1 =>
    if i < s.asg.trail.size then
      let lit := s.asg.trail.get! i
      let notLit := NOT lit
      let ws := s.watchesOf notLit
      let ticks := ticks + 1 + cacheLines (UInt64.ofNat ws.size)
      let (s, r) := transitiveWatchLoop src dst notLit pi ws 0 s
      if r == .none then transitivePropLoop src dst pi (i + 1) ticks s fuel
      else (s, r, i + 1, ticks)
    else (s, .none, i, ticks)

/-- The result of `transitive_reduce`. -/
structure TReduce where
  s : Solver
  reduced : Nat
  failed : Bool

/-- The start of a probe of `transitive_reduce` (transitive.c): `NOT src` assigned on level one. -/
def transitiveProbeStart (src : Lit) (s : Solver) : Solver :=
  let s := { s with level := 1 }
  s.transitiveAssign (NOT src)

/-- The end of a probe of `transitive_reduce` (transitive.c): counting the propagations and
  ticks of the propagation result `R`, and backtracking to the saved trail position. -/
def transitiveProbeEnd (saved : Nat) (R : Solver × TStop × Nat × UInt64) : Solver × TStop :=
  let (s, r, i, innerTicks) := R
  -- transitive_propagations, probing_propagations: METRIC
  let s := ADD! s propagations (UInt64.ofNat (i - saved))
  let s := ADD! s transitive_ticks innerTicks
  let s := ADD! s probing_ticks innerTicks
  -- ticks: STATISTIC
  (s.transitiveBacktrack saved, r)

/-- One probe of `transitive_reduce` (transitive.c): assign `NOT src`, propagate the binary
  clauses looking for `dst` (the probed watch at position `pi` of `src` excluded), backtrack. -/
def transitiveProbe (src dst : Lit) (pi : Nat) (s : Solver) : Solver × TStop :=
  let saved := s.propagate
  let s := transitiveProbeStart src s
  transitiveProbeEnd saved (transitivePropLoop src dst pi s.propagate 0 s (s.vars.toNat + 1))

/-- The removal of the reduced binary clause `src ∨ dst` of `transitive_reduce`: its watch in the
  list of `dst` is removed, the one at position `pi` of `src` is marked `ILLEGAL_LIT`. -/
def transitiveRemove (src dst : Lit) (pi : Nat) (s : Solver) : Solver :=
  let s := s.modifyWatches dst (removeFromVector · (binaryWatch src))
  let s := s.deleteBinary src dst
  s.modifyWatches src (·.set! pi (binaryWatch ILLEGAL_LIT))

/-- The loop of `transitive_reduce` (transitive.c) over the binary watches of `src`, from position
  `pi`; `n` is the size of the watches of `src` at the start (C keeps the end pointer). -/
def transitiveSrcLoop (src : Lit) (limit : UInt64) (n : Nat) (pi : Nat) (reduced : Nat) (s : Solver) :
    TReduce :=
  if pi < n then
    let w := (s.watchesOf src).get! pi
    if !watchIsBinary w then ⟨s, reduced, false⟩
    else
      let dst := watchLit w
      if dst < src then transitiveSrcLoop src limit n (pi + 1) reduced s
      else if s.value dst != 0 then transitiveSrcLoop src limit n (pi + 1) reduced s
      else
        let (s, r) := transitiveProbe src dst pi s
        let (s, reduced) :=
          if r == .transitive then
            -- transitive_reduced: METRIC
            (transitiveRemove src dst pi s, reduced + 1)
          else (s, reduced)
        if r == .failed then ⟨s, reduced, true⟩
        else if s.stats.transitive_ticks > limit || s.terminationFlagged then ⟨s, reduced, false⟩
        else transitiveSrcLoop src limit n (pi + 1) reduced s
  else ⟨s, reduced, false⟩
termination_by n - pi

/-- The compaction at the end of `transitive_reduce` (transitive.c): drop the reduced (illegal)
  binary watches. -/
def dropIllegalWatches (ws : WVec) : WVec := Id.run do
  let mut out : Array UInt32 := #[]
  let mut p := 0
  -- FUEL: every iteration consumes at least one word
  for _ in [0:ws.size] do
    if p ≥ ws.size then break
    let w := ws.get! p
    if !watchIsBinary w then
      out := (out.push w).push (ws.get! (p + 1))
      p := p + 2
    else
      if watchLit w != ILLEGAL_LIT then out := out.push w
      p := p + 1
  return ⟨out⟩

/-- The ticks of the watches of `src` at the start of `transitive_reduce` (transitive.c). -/
def transitiveReduceTicks (s : Solver) (src : Lit) : Solver :=
  let srcTicks := 1 + cacheLines (UInt64.ofNat (s.watchesOf src).size)
  let s := ADD! s transitive_ticks srcTicks
  ADD! s probing_ticks srcTicks
  -- ticks: STATISTIC; transitive_probes: METRIC

/-- Port of `transitive_reduce` (transitive.c). Returns the solver and whether it succeeded. -/
def transitiveReduce (s : Solver) (src : Lit) (limit : UInt64) : Solver × Bool :=
  let s := transitiveReduceTicks s src
  let r := transitiveSrcLoop src limit (s.watchesOf src).size 0 0 s
  let s := r.s
  let s := if r.reduced != 0 then s.modifyWatches src dropIllegalWatches else s
  if r.failed then
    -- transitive_units: METRIC
    let s := (s.learnedUnit src).probingPropagate none true |>.1
    (s, true)
  else (s, r.reduced != 0)

/-- `less_stable_transitive` (transitive.c). The comparator takes `IDX` of the scheduled
  elements, which are variable indices (as in C). -/
def lessStableTransitive (s : Solver) (a b : UInt32) : Bool :=
  let i := IDX a
  let j := IDX b
  let p := s.varFlags i &&& VarFlags.transitive != 0
  let q := s.varFlags j &&& VarFlags.transitive != 0
  if !p && q then true
  else if p && !q then false
  else
    let si := s.scores.getScore i
    let sj := s.scores.getScore j
    if si < sj then true
    else if si > sj then false
    else i < j

/-- `less_focused_transitive` (transitive.c), with the same use of `IDX` as C. -/
def lessFocusedTransitive (s : Solver) (a b : UInt32) : Bool :=
  let i := IDX a
  let j := IDX b
  let p := s.varFlags i &&& VarFlags.transitive != 0
  let q := s.varFlags j &&& VarFlags.transitive != 0
  if !p && q then true
  else if p && !q then false
  else s.queue.stamps.get! i.toNat < s.queue.stamps.get! j.toNat

/-- `schedule_transitive` (transitive.c). -/
def scheduleTransitive (s : Solver) : Array UInt32 := Id.run do
  let mut probes : Array UInt32 := #[]
  for i in [0:s.vars.toNat] do
    if s.isActive (UInt32.ofNat i) then probes := probes.push (UInt32.ofNat i)
  return if s.stable then Sorting.sortArray (s.lessStableTransitive) probes
    else Sorting.sortArray (s.lessFocusedTransitive) probes

/-- The probing loop of `kissat_transitive_reduction` (transitive.c): pops the probes from the
  end. Returns the solver and the remaining probes. -/
def transitiveProbeLoop (limit : UInt64) (probes : Array UInt32) (s : Solver) :
    Solver × Array UInt32 :=
  if _h : probes.size = 0 then (s, probes)
  else
    let idx := probes.back!
    let probes := probes.pop
    let s := s.setVarFlag idx VarFlags.transitive false
    if !s.isActive idx then transitiveProbeLoop limit probes s
    else
      let (s, stop) := transitiveSign limit idx 0 s
      if stop then (s, probes) else transitiveProbeLoop limit probes s
termination_by probes.size
decreasing_by all_goals (simp [Array.size_pop]; omega)
where
  /-- Both signs of `idx`; returns whether to terminate. -/
  transitiveSign (limit : UInt64) (idx : UInt32) (sign : Nat) (s : Solver) : Solver × Bool :=
    if sign < 2 then
      let lit := 2 * idx + UInt32.ofNat sign
      if s.value lit != 0 then transitiveSign limit idx (sign + 1) s
      else
        let (s, _) := s.transitiveReduce lit limit
        if s.inconsistent || s.stats.transitive_ticks > limit || s.terminationFlagged then (s, true)
        else transitiveSign limit idx (sign + 1) s
    else (s, false)
  termination_by 2 - sign

/-- Port of `kissat_transitive_reduction` (transitive.c). -/
def transitiveReduction (s : Solver) : Solver :=
  if s.inconsistent then s
  else if s.options.transitive == 0 then s
  else if s.terminationFlagged then s
  else
    -- transitive_reductions: METRIC
    let s := s.prioritizeBinaries
    let (limit, o) := s.effortLimit s.stats.transitive_ticks s.options.transitiveeffort
    let s := if o then { s with overflowed := true } else s
    let probes := s.scheduleTransitive
    let (s, probes) := transitiveProbeLoop limit probes s
    if s.options.transitivekeep != 0 then s
    else Id.run do
      let mut s := s
      for idx in probes do
        s := s.setVarFlag idx VarFlags.transitive false
      return s

/-! ### `probe.c` -/

/-- Run `f` unless the solver already stopped at an unported procedure or a failed check (the
  search then ends with `unknown`; C has no such state). -/
@[inline] def unlessNP (f : Solver → Solver) (s : Solver) : Solver := if s.notPorted then s else f s

/-- Port of `probe` (probe.c). -/
def probeRound (s : Solver) : Solver :=
  let s := unlessNP backtrackPropagateAndFlushTrail s
  -- STOP_SEARCH_AND_START_SIMPLIFIER and kissat_phase: profiling and output only
  let s := unlessNP congruenceEntry s
  let s := unlessNP substituteEntry s
  let s := unlessNP binaryClausesBackbone s
  let s := unlessNP vivify s
  let s := unlessNP sweepEntry s
  let s := unlessNP substituteEntry s
  let s := unlessNP transitiveReduction s
  let s := unlessNP binaryClausesBackbone s
  unlessNP factorEntry s

/-- The rounds of `kissat_probe` (probe.c). -/
def probeRounds (s : Solver) (round maxRounds : Nat) : Solver :=
  if round < maxRounds then
    let before := s.active
    let s := s.probeRound
    if s.inconsistent || before == s.active then s
    else probeRounds s (round + 1) maxRounds
  else s
termination_by maxRounds - round

/-- `UPDATE_CONFLICT_LIMIT (probe, probings, NLOGN, true)` (probe.c). -/
def updateProbeLimit (s : Solver) : Solver :=
  if s.inconsistent then s else
  let delta := s.updateConflictLimitDelta s.options.probeint s.stats.probings (kNlogpown · 1) true
    -- CLAMP: `probeint ≥ 2`, `nlogn (probings) ≥ 1` and `scale_delta` scales by at least 25
    (UInt64.ofNat s.options.probeint)
  let (lim, s) := s.conflictsPlus delta
  { s with limits := { s.limits with probeConflicts := lim } }

/-- The start of `kissat_probe` (probe.c). -/
def probeStart (s : Solver) : Solver :=
  let s := INC! s probings
  { s with probing := true }

/-- The end of `kissat_probe` (probe.c). -/
def probeFinish (s : Solver) : UInt32 × Solver :=
  let s := s.classify
  let s := s.updateProbeLimit
  let s := { s with last := { s.last with ticksProbe := s.stats.search_ticks } }
  let s := { s with probing := false }
  -- after an unported procedure or a failed check the result is `unknown`
  (if s.inconsistent && !s.notPorted then 20 else 0, s)

/-- Port of `kissat_probe` (probe.c). -/
def probe (s : Solver) : UInt32 × Solver :=
  probeFinish (probeRounds s.probeStart 0 s.options.proberounds)

end Solver
end LeanKissat
