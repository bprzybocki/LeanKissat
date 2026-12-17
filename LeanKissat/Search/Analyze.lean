import LeanKissat.Search.Minimize

/-
Conflict analysis: `analyze.c`, `deduce.c`, `strengthen.c`.
-/
namespace LeanKissat
namespace Solver

@[inline] def setCrefLit (s : Solver) (c : CRef) (i : Nat) (l : Lit) : Solver :=
  match c with
  | .binConflict => if i == 0 then { s with conflictLit0 := l } else { s with conflictLit1 := l }
  | .large ref => { s with arena := s.arena.setLit ref i l }

/-- The level loop of `one_literal_on_conflict_level` over the conflict literals `i..size`:
  `(jumpLevel, conflictLevel, onLevel, forcedLit)`. -/
def conflictLevelLoop (s : Solver) (conflict : CRef) (size i : Nat) (jumpLevel conflictLevel : UInt32)
    (onLevel : Nat) (forcedLit : Lit) : UInt32 × UInt32 × Nat × Lit :=
  if _h : i < size then
    let lit := s.crefLit conflict i
    let litLevel := s.level' lit
    let (jumpLevel, conflictLevel, onLevel, forcedLit) :=
      if conflictLevel == INVALID_LEVEL || conflictLevel < litLevel then
        (conflictLevel, litLevel, 1, lit)
      else
        let jumpLevel := if jumpLevel == INVALID_LEVEL || jumpLevel < litLevel then litLevel else jumpLevel
        (jumpLevel, conflictLevel, if conflictLevel == litLevel then onLevel + 1 else onLevel, forcedLit)
    if onLevel > 1 && conflictLevel == s.level then (jumpLevel, conflictLevel, onLevel, forcedLit)
    else s.conflictLevelLoop conflict size (i + 1) jumpLevel conflictLevel onLevel forcedLit
  else (jumpLevel, conflictLevel, onLevel, forcedLit)
termination_by size - i

/-- The search for the highest literal in `conflict[j..size)` (stopping at `conflictLevel`):
  `(highestPos, highestLit)`. -/
def highestLoop (s : Solver) (conflict : CRef) (size : Nat) (conflictLevel : UInt32) (j : Nat)
    (highestPos : Nat) (highestLit : Lit) (highestLevel : UInt32) : Nat × Lit :=
  if _h : j < size then
    let other := s.crefLit conflict j
    let level := s.level' other
    if highestLevel ≥ level then s.highestLoop conflict size conflictLevel (j + 1) highestPos highestLit highestLevel
    else if level == conflictLevel then (j, other)
    else s.highestLoop conflict size conflictLevel (j + 1) j other level
  else (highestPos, highestLit)
termination_by size - j

/-- One round of the watch update of `one_literal_on_conflict_level` (position `i`). -/
def moveHighest (s : Solver) (conflict : CRef) (size : Nat) (conflictLevel : UInt32) (i : Nat) : Solver :=
  let lit := s.crefLit conflict i
  let (highestPos, highestLit) :=
    s.highestLoop conflict size conflictLevel (i + 1) i lit (s.level' lit)
  if highestPos == i then s else
  let ref := match conflict with | .large r => r | .binConflict => INVALID_REF
  let s := if highestPos > 1 then s.unwatchBlocking lit ref else s
  let s := s.setCrefLit conflict highestPos lit
  let s := s.setCrefLit conflict i highestLit
  if highestPos > 1 then s.watchBlocking (s.crefLit conflict i) (s.crefLit conflict (1 - i)) ref else s

/-- Port of `one_literal_on_conflict_level` (analyze.c). Returns
  `(forced, conflictLevel)`. -/
def oneLiteralOnConflictLevel (s : Solver) (conflict : CRef) : Bool × UInt32 × Solver :=
  let size := s.crefSize conflict
  let (jumpLevel, conflictLevel, onLevel, forcedLit) :=
    s.conflictLevelLoop conflict size 0 INVALID_LEVEL INVALID_LEVEL 0 INVALID_LIT
  if conflictLevel == 0 then (false, conflictLevel, { s with inconsistent := true }) else
  let s := if conflictLevel < s.level then s.backtrackAfterConflict conflictLevel else s
  let s := if size > 2 then (s.moveHighest conflict size conflictLevel 0).moveHighest conflict size conflictLevel 1
    else s
  -- the first watch is now on the conflict level (C relies on it, `moveHighest01_level`)
  if onLevel > 1 then (false, conflictLevel, s) else
  -- the new level is below the conflict level (C asserts it, `conflictLevelLoop_jump`)
  let (newLevel, s1) := s.determineNewLevel jumpLevel
  let s := s1.backtrackAfterConflict newLevel
  -- the forced literal is unassigned and the other literals are false (C asserts it in
  -- `kissat_assign`, `oneLiteralOnConflictLevel_spec`)
  match conflict with
  | .binConflict =>
    let other := s.conflictLit0 ^^^ s.conflictLit1 ^^^ forcedLit
    (true, conflictLevel, s.assignBinary forcedLit other)
  | .large ref => (true, conflictLevel, s.assignReference forcedLit ref)

/-- The conflict loop of `analyze_failed_literal` over `conflict[i..size)`:
  `(done, unresolved, s)`. -/
def failedInit (s : Solver) (conflict : CRef) (notFailed : Lit) (size i unresolved : Nat) :
    Bool × Nat × Solver :=
  if _h : i < size then
    let lit := s.crefLit conflict i
    if lit == notFailed then (true, unresolved, s)
    else
      let idx := IDX lit
      if s.levelIdx idx == 0 then s.failedInit conflict notFailed size (i + 1) unresolved
      else (s.pushAnalyzed idx).failedInit conflict notFailed size (i + 1) (unresolved + 1)
  else (false, unresolved, s)
termination_by size - i

/-- The previous analyzed trail position below `t` (`do lit = *--t; while (!analyzed)`). -/
def prevAnalyzed (s : Solver) : Nat → Option Nat
  | 0 => none
  | t + 1 => if s.isAnalyzed (IDX (s.asg.trail.get! t)) then some t else prevAnalyzed s t

/-- The large-reason loop of `analyze_failed_literal`: `(stop, unresolved, s)`. -/
def failedLarge (s : Solver) (lit unit notFailed : Lit) (ref : Ref) (j n unresolved : Nat) :
    Bool × Nat × Solver :=
  if _h : j < n then
    let other := s.arena.lit ref j
    if other == lit || other == unit then s.failedLarge lit unit notFailed ref (j + 1) n unresolved
    else if other == notFailed then (true, unresolved, s)
    else
      let oidx := IDX other
      if s.levelIdx oidx == 0 || s.isAnalyzed oidx then
        s.failedLarge lit unit notFailed ref (j + 1) n unresolved
      else (s.pushAnalyzed oidx).failedLarge lit unit notFailed ref (j + 1) n (unresolved + 1)
  else (false, unresolved, s)
termination_by n - j

/-- Resolving the analyzed trail literal `lit` in `analyze_failed_literal`: either the final
  state or the state to continue with (and the new `unresolved`, `unit`). -/
def failedResolve (s : Solver) (notFailed lit : Lit) (unresolved : Nat) (unit : Lit) :
    Solver ⊕ (Solver × Nat × Lit) :=
  let idx := IDX lit
  -- a resolved literal is not the decision (C asserts it; `reason_ne_decision`)
  if s.isBinaryReason idx then
    let other := s.reasonIdx idx
    if other == notFailed then .inl s
    else
      let oidx := IDX other
      -- a binary reason literal is not on the root level (C asserts it, `ReasonAt`)
      if !s.isAnalyzed oidx then .inr (s.pushAnalyzed oidx, unresolved + 1 - 1, unit)
      else .inr (s, unresolved - 1, unit)
  else
    let ref := s.reasonIdx idx
    let (stop, unresolved, s) := s.failedLarge lit unit notFailed ref 0 (s.arena.size ref).toNat unresolved
    if stop then .inl s else .inr (s, unresolved - 1, unit)

/-- One resolution step of `analyze_failed_literal` on the analyzed trail literal at `p`. -/
def failedStep (s : Solver) (notFailed : Lit) (p unresolved : Nat) (unit : Lit) :
    Solver ⊕ (Solver × Nat × Lit) :=
  let lit := s.asg.trail.get! p
  if unresolved == 1 then
    ({ s with clause := s.clause.push (NOT lit) } : Solver).failedResolve notFailed lit unresolved (NOT lit)
  else s.failedResolve notFailed lit unresolved unit

theorem prevAnalyzed_lt (s : Solver) : ∀ t p, s.prevAnalyzed t = some p → p < t
  | 0, p, h => by simp [prevAnalyzed] at h
  | t + 1, p, h => by
    unfold prevAnalyzed at h
    split at h
    · cases h; omega
    · have := prevAnalyzed_lt s t p h; omega

/-- The resolution loop of `analyze_failed_literal` (units are collected in `s.clause`).
  It recurses on C's trail pointer `t`, which moves backwards in every round. -/
def failedWalk (s : Solver) (notFailed : Lit) (t unresolved : Nat) (unit : Lit) : Solver :=
  match _h : s.prevAnalyzed t with
  | none => s   -- unreachable: an analyzed literal remains (C asserts it; `failedWalk_spec`)
  | some p =>
    match s.failedStep notFailed p unresolved unit with
    | .inl s => s
    | .inr (s', unresolved, unit) => s'.failedWalk notFailed p unresolved unit
termination_by t
decreasing_by exact prevAnalyzed_lt s t p _h

/-- Assign the learned units `clause[i..n)` at the root level. -/
def learnUnits (s : Solver) (i n : Nat) : Solver :=
  if _h : i < n then
    -- the unit is unassigned (C asserts it in `kissat_learned_unit`; `learnUnits_spec`)
    (s.learnedUnit (s.clause.get! i)).learnUnits (i + 1) n
  else s
termination_by n - i

/-- Backtracking to the root and assigning the units of `analyze_failed_literal`. -/
def failedLearn (s : Solver) : Solver :=
  let s := if !s.probing then s.updateLearned 0 1 else s
  let s := s.backtrackWithoutUpdatingPhases 0
  let s := s.learnUnits 0 s.clause.size
  let s := { s with clause := s.clause.clear }
  if !s.probing then
    let s := { s with iterating := true }
    INC! s iterations
  else s

/-- Learning the units collected by `analyze_failed_literal` and `NOT failed`. -/
def failedFinish (s : Solver) (failed : Lit) : Solver :=
  -- `failed` is the only decision on level 1 (C asserts the level; `failed_notFailed`)
  ({ s with clause := s.clause.push (NOT failed) } : Solver).failedLearn

/-- The resolution phase of `analyze_failed_literal`. -/
def failedCollect (s : Solver) (conflict : CRef) (notFailed : Lit) : Solver :=
  let (done, unresolved, s) := s.failedInit conflict notFailed (s.crefSize conflict) 0 0
  if done then s else s.failedWalk notFailed s.asg.trail.size unresolved INVALID_LIT

/-- Port of `analyze_failed_literal` (analyze.c). -/
def analyzeFailedLiteral (s : Solver) (conflict : CRef) : Solver :=
  let failed := s.frameDecisionAt 1
  (s.failedCollect conflict (NOT failed)).failedFinish failed

/-! ### `strengthen.c` -/

/-- The literal loop of `large_on_the_fly_strengthen`: the non-root literals at positions
  `[i, n)` are moved to `newSize, newSize + 1, …` (marked as added for irredundant clauses). -/
def otfsFilter (s : Solver) (ref : Ref) (irredundant : Bool) (i n newSize : Nat) : Solver × Nat :=
  if i < n then
    let other := s.arena.lit ref i
    if s.level' other == 0 then otfsFilter s ref irredundant (i + 1) n newSize
    else
      let s := { s with arena := s.arena.setLit ref newSize other }
      let s := if irredundant then s.markAddedLiteral other else s
      otfsFilter s ref irredundant (i + 1) n (newSize + 1)
  else (s, newSize)
termination_by n - i

/-- The position of the first literal of the highest level among positions `[i, n)` (or `pos`,
  of level `lvl`, if none is higher). -/
def otfsHighest (s : Solver) (ref : Ref) (i n pos : Nat) (lvl : UInt32) : Nat :=
  if i < n then
    let level := s.level' (s.arena.lit ref i)
    if level ≤ lvl then otfsHighest s ref (i + 1) n pos lvl
    else otfsHighest s ref (i + 1) n i level
  else pos
termination_by n - i

/-- The position of the large watch of `ref` in `ws`, scanning from `p` (the `for (;;)` loop of
  `large_on_the_fly_strengthen`, strengthen.c). At `p = ws.size` C would read past the watch
  list; this boundary is unreachable, since the clause is watched (`findSet_spec`). -/
def otfsFindWatch (ws : WVec) (ref : Ref) (p : Nat) : Nat :=
  if p ≥ ws.size then ws.size
  else if watchIsBinary (ws.get! p) then otfsFindWatch ws ref (p + 1)
  else if ws.get! (p + 1) == ref then p
  else otfsFindWatch ws ref (p + 2)
termination_by ws.size - p

/-- Port of `large_on_the_fly_strengthen` (strengthen.c). -/
def largeOnTheFlyStrengthen (s : Solver) (ref : Ref) (lit : Lit) : Solver :=
  -- INC (on_the_fly_strengthened): STATISTIC
  let s := if s.arena.lit ref 0 == lit then
      let l0 := s.arena.lit ref 0
      let l1 := s.arena.lit ref 1
      { s with arena := (s.arena.setLit ref 0 l1).setLit ref 1 l0 }
    else s
  let s := s.unwatchBlocking lit ref
  let oldSize := (s.arena.size ref).toNat
  let irredundant := !s.arena.redundant ref
  let (s, newSize) := s.otfsFilter ref irredundant 2 oldSize 1
  let s := { s with arena := (s.arena.setSize ref (UInt32.ofNat newSize)).setSearched ref 2 }
  let s := if s.arena.redundant ref && (s.arena.glue ref).toNat ≥ newSize then
      s.promoteClause ref (UInt32.ofNat (newSize - 1))
    else s
  let s := if !s.arena.shrunken ref then
      { s with arena := (s.arena.setShrunken ref true).setLit ref (oldSize - 1) INVALID_LIT }
    else s
  let highestPos := s.otfsHighest ref 2 newSize 1 (s.level' (s.arena.lit ref 1))
  let s := if highestPos != 1 then
      let a := s.arena.lit ref 1
      let b := s.arena.lit ref highestPos
      { s with arena := (s.arena.setLit ref 1 b).setLit ref highestPos a }
    else s
  let l0 := s.arena.lit ref 0
  let l1 := s.arena.lit ref 1
  let s := s.watchBlocking l1 l0 ref
  -- update the blocking literal of the watch of `lits[0]`
  let ws := s.watchesOf l0
  let pos := otfsFindWatch ws ref 0
  if pos < ws.size then s.modifyWatches l0 (·.set! pos (blockingWatch l1)) else s

/-- Port of `binary_on_the_fly_strengthen` (strengthen.c). -/
def binaryOnTheFlyStrengthen (s : Solver) (ref : Ref) (lit : Lit) : Solver := Id.run do
  let mut first := INVALID_LIT
  let mut second := INVALID_LIT
  for i in [0:(s.arena.size ref).toNat] do
    let other := s.arena.lit ref i
    if other == lit then continue
    if s.level' other == 0 then continue
    if first == INVALID_LIT then first := other
    else second := other
  let mut s := s.newBinaryClause first second
  s := s.unwatchBlocking (s.arena.lit ref 0) ref
  s := s.unwatchBlocking (s.arena.lit ref 1) ref
  s := s.markClauseAsGarbage ref
  return { s with conflictLit0 := first, conflictLit1 := second }

/-- Port of `kissat_on_the_fly_strengthen` (strengthen.c). -/
def onTheFlyStrengthen (s : Solver) (ref : Ref) (lit : Lit) : CRef × Solver :=
  let s := if !s.arena.redundant ref then s.markRemovedLiteral lit else s
  if s.antecedentSize == 3 then (.binConflict, s.binaryOnTheFlyStrengthen ref lit)
  else (.large ref, s.largeOnTheFlyStrengthen ref lit)

/-- Port of `kissat_on_the_fly_subsume` (strengthen.c): `c` subsumes the large
  conflict `d`. -/
def onTheFlySubsume (s : Solver) (c : CRef) (d : Ref) : Solver :=
  let s := s.markClauseAsGarbage d
  -- INC (on_the_fly_subsumed): STATISTIC
  -- the static binary conflict clause is never redundant
  let cRed := match c with | .binConflict => false | .large r => s.arena.redundant r
  if s.arena.redundant d then
    match c with
    | .large r => if cRed && s.arena.glue r > s.arena.glue d then s.promoteClause r (s.arena.glue d) else s
    | .binConflict => s
  else if !cRed then s
  else
    match c with
    | .binConflict => s
    | .large r =>
      let size := s.arena.size r
      let s := if size > 2 then
          ({ s with arena := s.arena.setRedundant r false }).updateLastIrredundant r
        else s
      let s := if size > 2 then INC! s clauses_irredundant else INC! s clauses_binary
      DEC! s clauses_redundant

/-! ### `deduce.c` -/

/-- Port of `analyze_literal` (deduce.c). Returns whether the literal is on the
  current level and newly analyzed. -/
def analyzeLiteral (s : Solver) (lit : Lit) : Bool × Solver :=
  let idx := IDX lit
  let level := s.levelIdx idx
  if level == 0 then (false, s) else
  let s := { s with antecedentSize := s.antecedentSize + 1 }
  if s.isAnalyzed idx then (false, s) else
  let s := s.pushAnalyzed idx
  let s := { s with resolventSize := s.resolventSize + 1 }
  if level == s.level then (true, s) else
  let s := { s with clause := s.clause.push lit }
  let used := s.frameUsedAt level
  let s := { s with frameUsed := s.frameUsed.set! level.toNat (used + 1) }
  if used != 0 then (false, s)
  else (false, { s with levels := s.levels.push level })

@[noinline] private def incAntecedent (s : Solver) : Solver :=
  { s with antecedentSize := s.antecedentSize + 1 }

@[noinline] private def markAnalyzed (a : Asg) (idx : UInt32) : Asg :=
  { a with aBits := a.aBits.set! idx.toNat (a.aBits.get! idx.toNat ||| ABits.analyzed) }

@[noinline] private def addAnalyzed (s : Solver) (idx : UInt32) : Solver :=
  { s with
    asg := markAnalyzed s.asg idx
    analyzed := s.analyzed.push idx
    resolventSize := s.resolventSize + 1 }

@[noinline] private def addClauseLiteral (s : Solver) (lit : Lit) : Solver :=
  { s with clause := s.clause.push lit }

@[noinline] private def incUsedFrame (s : Solver) (level used : UInt32) : Solver :=
  { s with frameUsed := s.frameUsed.set! level.toNat (used + 1) }

@[noinline] private def addAnalysisLevel (s : Solver) (level : UInt32) : Solver :=
  { s with levels := s.levels.push level }

/-- Isolate updates from control flow so the compiler can reuse the solver record. -/
def analyzeLiteralFast (s : Solver) (lit : Lit) : Bool × Solver :=
  let idx := IDX lit
  let level := s.levelIdx idx
  if level == 0 then (false, s) else
  let s := incAntecedent s
  if s.isAnalyzed idx then (false, s) else
  let s := addAnalyzed s idx
  if level == s.level then (true, s) else
  let s := addClauseLiteral s lit
  let used := s.frameUsedAt level
  let s := incUsedFrame s level used
  if used != 0 then (false, s)
  else (false, addAnalysisLevel s level)

@[csimp] theorem analyzeLiteral_eq_analyzeLiteralFast : @analyzeLiteral = @analyzeLiteralFast := by
  funext s lit
  rfl

/-- Find the next analyzed literal on the current level going down the trail. -/
def findUip (s : Solver) (t : Nat) : Lit × Nat :=
  if h : t = 0 then (INVALID_LIT, 0) else
  let uip := s.asg.trail.get! (t - 1)
  let idx := IDX uip
  if s.isAnalyzed idx && s.levelIdx idx == s.level then (uip, t - 1)
  else findUip s (t - 1)
termination_by t

theorem findUip_le (s : Solver) : ∀ t, (s.findUip t).2 ≤ t - 1
  | 0 => by rw [findUip]; simp
  | t + 1 => by
    rw [findUip]
    split
    · omega
    · dsimp only
      split
      · simp
      · have := findUip_le s t; simp only [Nat.add_sub_cancel] at *; omega

theorem findUip_lt (s : Solver) (t : Nat) (ht : t ≠ 0) : (s.findUip t).2 < t := by
  have := findUip_le s t; omega

/-- The literal loop over a large reason clause in `kissat_deduce_first_uip_clause`
  (`analyze_literal` on every literal except `uip`; `u` counts new current-level ones). -/
def analyzeReasonLits (s : Solver) (ref : Ref) (uip : Lit) (i n : Nat) (u : Nat) : Nat × Solver :=
  if _h : i < n then
    let lit := s.arena.lit ref i
    if lit == uip then s.analyzeReasonLits ref uip (i + 1) n u
    else
      let (b, s) := s.analyzeLiteral lit
      s.analyzeReasonLits ref uip (i + 1) n (if b then u + 1 else u)
  else (u, s)
termination_by n - i

/-- The solver fields that `analyzeLiteral` updates, taken out of the solver for the
  literal loops of conflict analysis. -/
structure AnaState where
  aBits : ByteArray
  analyzed : U32Vec
  clause : U32Vec
  frameUsed : U32Vec
  levels : U32Vec
  antecedentSize : UInt32
  resolventSize : UInt32

/-- The analysis fields of `s`. -/
@[inline] def anaState (s : Solver) : AnaState :=
  ⟨s.asg.aBits, s.analyzed, s.clause, s.frameUsed, s.levels, s.antecedentSize, s.resolventSize⟩

/-- `s` with its analysis fields replaced by `st`. -/
@[inline] def withAnaState (s : Solver) (st : AnaState) : Solver :=
  { s with asg := { s.asg with aBits := st.aBits }, analyzed := st.analyzed, clause := st.clause,
           frameUsed := st.frameUsed, levels := st.levels, antecedentSize := st.antecedentSize,
           resolventSize := st.resolventSize }

/-- Take the analysis fields out of `s`. -/
@[inline] def detachAna (s : Solver) : Solver × AnaState :=
  let a := s.asg
  let st : AnaState :=
    ⟨a.aBits, s.analyzed, s.clause, s.frameUsed, s.levels, s.antecedentSize, s.resolventSize⟩
  let s := { s with asg := {}, analyzed := .empty, clause := .empty, frameUsed := .empty,
                    levels := .empty }
  let a := { a with aBits := .empty }
  ({ s with asg := a }, st)

/-- `analyzeLiteral` on the detached state; `aLevel` and `level0` are the solver's
  assignment levels and decision level. -/
@[inline] def analyzeLiteralDetached (aLevel : U32Vec) (level0 : UInt32) (st : AnaState)
    (lit : Lit) : Bool × AnaState :=
  let idx := IDX lit
  let level := aLevel.get! idx.toNat
  if level == 0 then (false, st) else
  let st := { st with antecedentSize := st.antecedentSize + 1 }
  let w := st.aBits.get! idx.toNat
  if (w &&& ABits.analyzed) != 0 then (false, st) else
  let st := { st with aBits := st.aBits.set! idx.toNat (w ||| ABits.analyzed),
                      analyzed := st.analyzed.push idx, resolventSize := st.resolventSize + 1 }
  if level == level0 then (true, st) else
  let st := { st with clause := st.clause.push lit }
  let used := st.frameUsed.get! level.toNat
  let st := { st with frameUsed := st.frameUsed.set! level.toNat (used + 1) }
  if used != 0 then (false, st)
  else (false, { st with levels := st.levels.push level })

/-- `analyzeReasonLits` on the detached state. -/
def analyzeReasonLitsDetached (arena : Arena) (aLevel : U32Vec) (level0 : UInt32) (ref : Ref)
    (uip : Lit) (st : AnaState) (i n u : Nat) : Nat × AnaState :=
  if _h : i < n then
    let lit := arena.lit ref i
    if lit == uip then analyzeReasonLitsDetached arena aLevel level0 ref uip st (i + 1) n u
    else
      let (b, st) := analyzeLiteralDetached aLevel level0 st lit
      analyzeReasonLitsDetached arena aLevel level0 ref uip st (i + 1) n (if b then u + 1 else u)
  else (u, st)
termination_by n - i

/-- Executable version of `analyzeReasonLits`; see
  `analyzeReasonLits_eq_analyzeReasonLitsFast`. -/
def analyzeReasonLitsFast (s : Solver) (ref : Ref) (uip : Lit) (i n u : Nat) : Nat × Solver :=
  let (s, st) := detachAna s
  let (u, st) := analyzeReasonLitsDetached s.arena s.asg.aLevel s.level ref uip st i n u
  (u, s.withAnaState st)

private theorem analyzeLiteral_detached (s : Solver) (lit : Lit) :
    s.analyzeLiteral lit =
      let r := analyzeLiteralDetached s.asg.aLevel s.level s.anaState lit
      (r.1, s.withAnaState r.2) := by
  simp only [analyzeLiteral, analyzeLiteralDetached, levelIdx, isAnalyzed, abit, abits,
    frameUsedAt, pushAnalyzed, setABit, anaState, withAnaState, ↓reduceIte]
  by_cases h1 : (s.asg.aLevel.get! (IDX lit).toNat == 0) = true
  · simp only [h1, ↓reduceIte]
  simp only [h1, ↓reduceIte, Bool.false_eq_true]
  by_cases h2 : (s.asg.aBits.get! (IDX lit).toNat &&& ABits.analyzed != 0) = true
  · simp only [h2, ↓reduceIte]
  simp only [h2, ↓reduceIte, Bool.false_eq_true]
  by_cases h3 : (s.asg.aLevel.get! (IDX lit).toNat == s.level) = true
  · simp only [h3, ↓reduceIte]
  simp only [h3, ↓reduceIte, Bool.false_eq_true]
  by_cases h4 : (s.frameUsed.get! (s.asg.aLevel.get! (IDX lit).toNat).toNat != 0) = true
  · simp only [h4, ↓reduceIte]
  simp only [h4, ↓reduceIte, Bool.false_eq_true]

private theorem analyzeReasonLits_detached (s : Solver) (ref : Ref) (uip : Lit) (i n u : Nat) :
    s.analyzeReasonLits ref uip i n u =
      let r := analyzeReasonLitsDetached s.arena s.asg.aLevel s.level ref uip s.anaState i n u
      (r.1, s.withAnaState r.2) := by
  fun_induction s.analyzeReasonLits ref uip i n u
  case case1 s i u hi lit heq ih =>
    rw [ih]
    conv => rhs; unfold analyzeReasonLitsDetached
    rw [dite_eq_left hi]
    dsimp only
    rw [ite_eq_left heq]
  case case2 s i u hi lit hne b s' hx ih =>
    rw [analyzeLiteral_detached] at hx
    conv => rhs; unfold analyzeReasonLitsDetached
    rw [dite_eq_left hi]
    dsimp only
    rw [ite_eq_right hne]
    generalize analyzeLiteralDetached s.asg.aLevel s.level s.anaState (s.arena.lit ref i) = r at hx ⊢
    obtain ⟨b', st⟩ := r
    simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    simp only [dite_eq_ite] at ih
    rw [ih]
    rfl
  case case3 s i u hi =>
    conv => rhs; unfold analyzeReasonLitsDetached
    rw [dite_eq_right hi]
    rfl

/-- The compiler runs `analyzeReasonLitsFast`; proofs reason about `analyzeReasonLits`. -/
@[csimp] theorem analyzeReasonLits_eq_analyzeReasonLitsFast :
    @analyzeReasonLits = @analyzeReasonLitsFast := by
  funext s ref uip i n u
  rw [analyzeReasonLits_detached]
  rfl

/-- The literal loop over the conflict in `kissat_deduce_first_uip_clause`. -/
def analyzeConflictLits (s : Solver) (c : CRef) (i n : Nat) (unres csize : Nat) : Nat × Nat × Solver :=
  if _h : i < n then
    let lit := s.crefLit c i
    let csize := if s.level' lit != 0 then csize + 1 else csize
    let (b, s) := s.analyzeLiteral lit
    s.analyzeConflictLits c (i + 1) n (if b then unres + 1 else unres) csize
  else (unres, csize, s)
termination_by n - i

/-- Resolve the reason of `uip` (analyze its antecedent literals). -/
def resolveReason (s : Solver) (uip : Lit) (unresolved : Nat) : Nat × Solver :=
  let idx := IDX uip
  if s.isBinaryReason idx then
    let (b, s) := s.analyzeLiteral (s.reasonIdx idx)
    (if b then unresolved + 1 else unresolved, s)
  else
    let ref := s.reasonIdx idx
    let (u, s) := s.analyzeReasonLits ref uip 0 (s.arena.size ref).toNat unresolved
    (u, s.markClauseAsUsed ref)

/-- Main resolution loop of `kissat_deduce_first_uip_clause`. Returns
  `none` when the 1st UIP is reached (clause in `s.clause`) or `some c` for a new
  conflict produced by on-the-fly strengthening. It recurses on C's trail pointer `t`, which
  moves backwards in every round. At `t = 0` C's `*--t` would read before the trail; this
  boundary is unreachable, since an analyzed literal on the conflict level remains below `t`
  (`deduceLoop_specO`). -/
def deduceLoop (s : Solver) (conflict : CRef) (otfs : Bool) (conflictSize : Nat)
    (unresolved resolved : Nat) (t : Nat) : Option CRef × Solver :=
  if ht : t = 0 then (none, s) else
    let r := s.findUip t
    let uip := r.1
    if unresolved == 1 then
      (none, { s with clause := s.clause.set! 0 (NOT uip) })
    else
      -- only the 1st UIP can be the decision (C asserts it; `uip_reason`)
      let s := { s with antecedentSize := 1 }
      let resolved := resolved + 1
      let idx := IDX uip
      let (unresolved, s) := s.resolveReason uip unresolved
      let unresolved := unresolved - 1
      let s := { s with resolventSize := s.resolventSize - 1 }
      if otfs && s.antecedentSize > 2 && s.resolventSize < s.antecedentSize then
        let reasonRef := s.reasonIdx idx
        let (res, s) := s.onTheFlyStrengthen reasonRef uip
        let s :=
          if resolved == 1 && s.resolventSize.toNat < conflictSize then
            match conflict with
            | .large d => s.onTheFlySubsume res d
            | .binConflict => s
          else s
        (some res, s)
      else deduceLoop s conflict otfs conflictSize unresolved resolved r.2
termination_by t
decreasing_by exact findUip_lt _ t ht

/-- Port of `kissat_deduce_first_uip_clause` (deduce.c). -/
def deduceFirstUipClause (s : Solver) (conflict : CRef) : Option CRef × Solver :=
  let s := if s.crefSize conflict > 2 then
      match conflict with
      | .large ref => s.markClauseAsUsed ref
      | .binConflict => s
    else s
  let s := { s with clause := s.clause.push INVALID_LIT, antecedentSize := 0, resolventSize := 0 }
  let (unresolved, conflictSize, s) := s.analyzeConflictLits conflict 0 (s.crefSize conflict) 0 0
  let otfs := s.options.otfs != 0
  -- ADD (literals_deduced, ...): METRIC
  s.deduceLoop conflict otfs conflictSize unresolved 0 s.asg.trail.size

/-! ### `analyze.c` -/

/-- Start positions of the levels of `sort_deduced_clause`: the first loop over `levels[0..p)`
  from the end (decreasing level), `pos` the next free position. -/
def sortStarts (levels : Array UInt32) : Nat → U32Vec → UInt32 → U32Vec
  | 0, starts, _ => starts
  | p + 1, starts, pos =>
    let level := levels[p]!
    let used := starts.get! level.toNat
    sortStarts levels p (starts.set! level.toNat pos) (pos + used)

/-- The literal distribution loop of `sort_deduced_clause` over `clause[i..n)`. -/
def sortWrite (s : Solver) (starts shadow : U32Vec) (i n : Nat) : U32Vec × U32Vec :=
  if _h : i < n then
    let lit := s.clause.get! i
    let level := s.level' lit
    let p := starts.get! level.toNat
    sortWrite s (starts.set! level.toNat (p + 1)) (shadow.set! p.toNat lit) (i + 1) n
  else (starts, shadow)
termination_by n - i

/-- Restore the `used` counters after `sort_deduced_clause` (its last loop: the end position of
  each level minus its start). -/
def sortRestore (levels : Array UInt32) : Nat → U32Vec → UInt32 → U32Vec
  | 0, starts, _ => starts
  | p + 1, starts, pos =>
    let level := levels[p]!
    let e := starts.get! level.toNat
    sortRestore levels p (starts.set! level.toNat (e - pos)) e

/-- The sorted copy of the deduced clause (`sort_deduced_clause`): sort literals by decreasing
  level, keeping the relative order within a level (levels are distinct, so any sort of
  `levels` gives C's result of `sort_levels`; the sorted copy is local, as only the set of
  `levels` is read afterwards). Returns `(shadow, used counters)`. -/
def sortShadow (s : Solver) (frameUsed : U32Vec) : U32Vec × U32Vec :=
  let levels := s.levels.toArray.mergeSort
  let starts := sortStarts levels levels.size frameUsed 1
  let n := s.clause.size
  let shadow := (U32Vec.replicate n INVALID_LIT).set! 0 (s.clause.get! 0)
  let (starts, shadow) := s.sortWrite starts shadow 1 n
  (shadow, sortRestore levels levels.size starts 1)

/-- Port of `sort_deduced_clause` (analyze.c), see `sortShadow`. -/
def sortDeducedClause (s : Solver) : Solver :=
  -- Take `frameUsed` out of `s` first: `sortShadow` also reads `s`, so a shared `frameUsed`
  -- would be copied by its first write.
  let frameUsed := s.frameUsed
  let s := { s with frameUsed := .empty }
  let (shadow, starts) := s.sortShadow frameUsed
  { s with clause := shadow, frameUsed := starts }

/-- Port of `reset_levels` (analyze.c). -/
def zeroUsed (levels : U32Vec) (fu : U32Vec) (i n : Nat) : U32Vec :=
  if _h : i < n then zeroUsed levels (fu.set! (levels.get! i).toNat 0) (i + 1) n else fu
termination_by n - i

def resetLevels (s : Solver) : Solver :=
  { s with frameUsed := zeroUsed s.levels s.frameUsed 0 s.levels.size, levels := s.levels.clear }

/-- Port of `kissat_reset_only_analyzed_literals` (analyze.c). -/
def resetOnlyAnalyzedLiterals (s : Solver) : Solver :=
  let s := s.clearBitsUp s.analyzed ABits.analyzed 0 s.analyzed.size
  { s with analyzed := s.analyzed.clear }

/-- Port of `reset_removable` (analyze.c). -/
def resetRemovable (s : Solver) : Solver :=
  let s := s.clearBitsUp s.removable ABits.removable 0 s.removable.size
  { s with removable := s.removable.clear }

/-- Port of `reset_analysis_but_not_analyzed_literals` (analyze.c). -/
def resetAnalysisButNotAnalyzedLiterals (s : Solver) : Solver :=
  let s := s.resetRemovable.resetLevels
  { s with clause := s.clause.clear }

/-- Port of `update_trail_average` (analyze.c). -/
def updateTrailAverage (s : Solver) : Solver :=
  let size := s.asg.trail.size
  let assigned := size - s.asg.unflushed.toNat
  let filled := kissatPercent (UInt64.ofNat assigned).toFloat (UInt64.ofNat s.active.toNat).toFloat
  s.modifyAverages fun a => { a with trail := a.trail.update filled }

/-- Port of `update_decision_rate_average` (analyze.c). -/
def updateDecisionRateAverage (s : Solver) : Solver :=
  let current := s.stats.decisions
  let previous := s.averagesCur.savedDecisions
  let decisions := current - previous
  s.modifyAverages fun a =>
    { a with savedDecisions := current, decisionRate := a.decisionRate.update decisions.toFloat }

/-- The body of `analyze_reason_side_literals` (analyze.c) once enabled. -/
def analyzeReasonSideLiteralsCore (s : Solver) : Solver := Id.run do
  -- DELAYING (bumpreasons)
  let d := s.delays.bumpreasons
  if d.count != 0 then
    return { s with delays := { s.delays with bumpreasons := { d with count := d.count - 1 } } }
  let decisionRate := s.averagesCur.decisionRate.value
  let limitRate := (UInt64.ofNat s.options.bumpreasonsrate).toFloat
  if decisionRate ≥ limitRate then return s
  let saved := s.analyzed.size
  let limit := s.options.bumpreasonslimit * saved
  let mut s := s
  for i in [0:s.clause.size] do
    let lit := s.clause.get! i
    let idx := IDX lit
    let r := s.reasonIdx idx
    if r != DECISION_REASON then
      if s.isBinaryReason idx then
        let other := r
        let oidx := IDX other
        if s.levelIdx oidx != 0 && !s.isAnalyzed oidx then s := s.pushAnalyzed oidx
      else
        s := INC! s search_ticks
        let notLit := NOT lit
        for j in [0:(s.arena.size r).toNat] do
          let other := s.arena.lit r j
          if other == notLit then continue
          let oidx := IDX other
          if s.levelIdx oidx != 0 && !s.isAnalyzed oidx then s := s.pushAnalyzed oidx
          if s.analyzed.size > limit then break
    if s.analyzed.size > limit then break
  if s.analyzed.size > limit then
    for _ in [0:s.analyzed.size - saved] do
      let idx := s.analyzed.back!
      s := { (s.setABit idx ABits.analyzed false) with analyzed := s.analyzed.pop }
    -- BUMP_DELAY (bumpreasons)
    let d := s.delays.bumpreasons
    let cur := d.current + (if d.current < UINT_MAX then 1 else 0)
    return { s with delays := { s.delays with bumpreasons := { current := cur, count := cur } } }
  else
    -- REDUCE_DELAY (bumpreasons)
    let d := s.delays.bumpreasons
    if d.current == 0 then return s
    let cur := d.current / 2
    return { s with delays := { s.delays with bumpreasons := { current := cur, count := cur } } }

/-- Port of `analyze_reason_side_literals` (analyze.c). -/
def analyzeReasonSideLiterals (s : Solver) : Solver :=
  if s.options.bump == 0 || s.options.bumpreasons == 0 || s.probing then s
  else s.analyzeReasonSideLiteralsCore

/-- Port of `update_tier_limits` (analyze.c). -/
def updateTierLimits (s : Solver) : Solver :=
  let s := INC! s retiered
  let s := s.computeAndSetTierLimits
  let iv : UInt64 := s.limits.glueInterval
  let iv : UInt64 := if iv < 65536 then 2 * iv else iv
  { s with limits := { s.limits with glueInterval := iv, glueConflicts := s.nConflicts + iv } }

/-- The precondition of minimizing and shrinking a deduced clause: its literals are false and
  the assignment has the minimization certificate (`MinCert`), and the precondition of
  shrinking (`ShrinkPre`) holds after minimization (`minDedPre_of`). -/
def MinDedPre (s : Solver) : Prop :=
  (s.options.minimize != 0) = true →
    (MinCert s.sortDeducedClause ∧ ClauseFalse s.sortDeducedClause) ∧
    ∀ hc hl, ((s.sortDeducedClause.minimizeClause hc hl).options.shrink != 0) = true →
      ShrinkPre (s.sortDeducedClause.minimizeClause hc hl)
        (s.sortDeducedClause.minimizeClause hc hl).clause.size

/-- Sorting, minimization and shrinking of a deduced clause (in `kissat_analyze`). -/
def minimizeDeduced (s : Solver) (h : MinDedPre s) : Solver :=
  if hm : s.options.minimize != 0 then
    let s1 := s.sortDeducedClause.minimizeClause (h hm).1.1 (h hm).1.2
    if hs : s1.options.shrink != 0 then s1.shrinkClause ((h hm).2 _ _ hs) else s1
  else s

/-- Learning the deduced clause (the non-OTFS branch of `kissat_analyze`). -/
def learnDeduced (s : Solver) (h : MinDedPre s) : Solver :=
  (s.minimizeDeduced h).analyzeReasonSideLiterals.learnClause.resetAnalysisButNotAnalyzedLiterals

/-- The precondition of the bump at the end of an analysis round: in focused mode
  `kissat_bump_analyzed` moves the analyzed variables to the front of the queue, which needs the
  queue invariant (`QueueOK`). -/
abbrev FinPre (s : Solver) : Prop :=
  (s.analyzed.size != 0) = true → (!s.probing && s.options.bump != 0) = true → (!s.stable) = true →
    QueueOK s

/-- Bumping and resetting the analyzed literals at the end of an analysis round. -/
def finishAnalysis (s : Solver) (h : FinPre s) : Solver :=
  if h1 : s.analyzed.size != 0 then
    let s' := if h2 : !s.probing && s.options.bump != 0 then s.bumpAnalyzed (h h1 h2) else s
    s'.resetOnlyAnalyzedLiterals
  else s

/-- The precondition of an analysis round: when the deduced clause is learned, `MinDedPre`
  (`corePre_of`). -/
def CorePre (s : Solver) (c : CRef) : Prop :=
  ∀ forced conflictLevel s1, s.oneLiteralOnConflictLevel c = (forced, conflictLevel, s1) →
    forced = false → (conflictLevel == 0) = false → (conflictLevel == 1) = false →
    ∀ s2, s1.deduceFirstUipClause c = (none, s2) → MinDedPre s2

/-- One iteration of the `do … while (!res)` loop in `kissat_analyze` up to the common tail
  (`kissat_bump_analyzed` and the reset of the analyzed literals, `finishAnalysis`):
  `1` done, `-1` inconsistent, or a new conflict to analyze. -/
def analyzeStepCore (s : Solver) (conflict : CRef) (hm : CorePre s conflict) :
    (Int ⊕ CRef) × Solver :=
  match ho : s.oneLiteralOnConflictLevel conflict with
  | (forced, conflictLevel, s1) =>
  if hf : forced then (.inl 1, s1)
  else if h0 : conflictLevel == 0 then (.inl (-1), s1)
  else if h1 : conflictLevel == 1 then (.inl 1, s1.analyzeFailedLiteral conflict)
  else
    match hd : s1.deduceFirstUipClause conflict with
    | (some c, s) =>
      let s := s.resetAnalysisButNotAnalyzedLiterals
      let s := INC! s conflicts
      let s := if s.nConflicts > s.limits.glueConflicts then s.updateTierLimits else s
      (.inr c, s)
    | (none, s2) => (.inl 1, s2.learnDeduced (hm _ _ _ ho (by simpa using hf) (by simpa using h0)
        (by simpa using h1) s2 hd))

/-- One iteration of the `do … while (!res)` loop in `kissat_analyze`. -/
def analyzeStep (s : Solver) (conflict : CRef) (hm : CorePre s conflict)
    (h : FinPre (s.analyzeStepCore conflict hm).2) : (Int ⊕ CRef) × Solver :=
  let r := s.analyzeStepCore conflict hm
  (r.1, r.2.finishAnalysis h)

/-- The precondition of an analysis round (`CorePre`, and `FinPre` for the bump). -/
def AnaRoundPre (s : Solver) (c : CRef) : Prop :=
  CorePre s c ∧ ∀ hm, FinPre (s.analyzeStepCore c hm).2

/-- The rounds of the analysis loop from `s` and `conflict`. -/
inductive AnaReach : Solver → CRef → Solver → CRef → Prop
  | here (s : Solver) (c : CRef) : AnaReach s c s c
  | next {s : Solver} {c c' : CRef} {u : Solver} {d : CRef} (hm : CorePre s c)
      (h : FinPre (s.analyzeStepCore c hm).2) (e : (s.analyzeStep c hm h).1 = .inr c') :
      AnaReach (s.analyzeStep c hm h).2 c' u d → AnaReach s c u d

/-- The analysis loop (`do … while (!res)` in `kissat_analyze`). Each further round analyzes the
  conflict produced by on-the-fly strengthening, which counts a conflict (`INC (conflicts)`), so
  the loop recurses on `2^64 - CONFLICTS`. Documented change (as in the search loop): when
  `CONFLICTS` wraps around past `2^64` the analysis stops with `unknown` (`overflowed`); C keeps
  running with the wrapped counter. Every round needs `AnaRoundPre` (`AnaReach`). The callers
  pass `n = s.nConflicts`, the counter before the round (PERF: a parameter, so that `s` is not
  read after `analyzeStep`, which would keep it alive and copy its arrays). -/
def analyzeLoop (s : Solver) (conflict : CRef) (n : UInt64)
    (h : ∀ u d, AnaReach s conflict u d → AnaRoundPre u d) : Int × Solver :=
  have h0 := h s conflict (.here s conflict)
  match _h : s.analyzeStep conflict h0.1 (h0.2 h0.1) with
  | (.inl r, s') => (r, s')
  | (.inr c, s') =>
    if _hw : s'.nConflicts ≤ n then (1, { s' with overflowed := true })
    else analyzeLoop s' c s'.nConflicts (fun u d hu => h u d (.next h0.1 (h0.2 h0.1) (by rw [_h])
      (by rw [_h]; exact hu)))
termination_by 2 ^ 64 - n.toNat
decreasing_by
  simp only [UInt64.le_iff_toNat_le, Nat.not_le] at _hw
  have := UInt64.toNat_lt s'.nConflicts
  omega

/-- The average updates at the start of `kissat_analyze`. -/
def updateAnalysisAverages (s : Solver) : Solver :=
  let s := s.updateTrailAverage.updateDecisionRateAverage
  let lvl := (UInt64.ofNat s.level.toNat).toFloat
  s.modifyAverages fun a => { a with level := a.level.update lvl }

/-- The state of `kissat_analyze` before its loop. -/
def analyzeStart (s : Solver) : Solver := if !s.probing then s.updateAnalysisAverages else s

/-- The precondition of `kissat_analyze`: the rounds of the analysis loop (`AnaReach`). -/
abbrev AnaPre (s : Solver) (c : CRef) : Prop :=
  s.inconsistent = false → ∀ u d, AnaReach s.analyzeStart c u d → AnaRoundPre u d

/-- Port of `kissat_analyze` (analyze.c): returns `0` or `20`. -/
def analyze (s : Solver) (conflict : CRef) (h : AnaPre s conflict) : UInt32 × Solver :=
  if hi : s.inconsistent then (20, s) else
  let s0 := s.analyzeStart
  let (res, s) := s0.analyzeLoop conflict s0.nConflicts (h (by simpa using hi))
  (if res > 0 then 0 else 20, s)

end Solver
end LeanKissat
