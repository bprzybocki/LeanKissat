import LeanKissat.Search.Analyze

/-
Lucky phases (`lucky.c`).
-/
namespace LeanKissat
namespace Solver

/-- The literals `i, i+1, ..., n-1` of clause `ref` contain one of the polarity opposite to `neg`
  (positive for `no_all_negative_clauses`) that is not false (`VALUE (lit) >= 0`). -/
def largeHasOtherPolarity (s : Solver) (negative : Bool) (ref : Ref) (n : Nat) (i : Nat) : Bool :=
  if i < n then
    let lit := s.arena.lit ref i
    let wrongSign := if negative then !NEGATED lit else NEGATED lit
    if wrongSign && !vFalse (s.value lit) then true
    else largeHasOtherPolarity s negative ref n (i + 1)
  else false
termination_by n - i

/-- The large-clause loop of `no_all_negative_clauses` / `no_all_positive_clauses` over the
  clauses `refs` (in arena order, up to the last irredundant clause `last`): whether some
  irredundant clause has all literals of polarity `negative` (or false). -/
def existsLargeAllPolarityL (s : Solver) (negative : Bool) (last : Ref) : List Ref → Bool
  | [] => false
  | ref :: refs =>
    if last != INVALID_REF && last < ref then false
    else if s.arena.redundant ref || s.arena.garbage ref then
      existsLargeAllPolarityL s negative last refs
    else if !s.largeHasOtherPolarity negative ref (s.arena.size ref).toNat 0 then true
    else existsLargeAllPolarityL s negative last refs

/-- Shared large-clause check of `no_all_negative_clauses` / `no_all_positive_clauses`:
  some irredundant large clause has all literals of polarity `neg` (or false). -/
def existsLargeAllPolarity (s : Solver) (negative : Bool) : Bool :=
  s.existsLargeAllPolarityL negative s.lastIrredundant (s.arena.clauseRefsFrom 0).toList

/-- The binary watches of `ws` from position `p` in `no_all_negative_clauses` (`negative`) and
  `no_all_positive_clauses` (lucky.c): whether one has an active other literal of that polarity
  (`all_binary_blocking_watches`). -/
def luckyBinScan (s : Solver) (negative : Bool) (ws : WVec) (p : Nat) : Bool :=
  if _h : p < ws.size then
    let w := ws.get! p
    if watchIsBinary w then
      let other := watchLit w
      if NEGATED other == negative && s.isActive (IDX other) then true
      else luckyBinScan s negative ws (p + 1)
    else luckyBinScan s negative ws (p + 2)
  else false
termination_by ws.size - p

/-- The binary-clause loop of `no_all_negative_clauses` (`negative`) / `no_all_positive_clauses`
  over the variables `i, ..., n-1`: whether an active variable has a binary clause with both
  literals of polarity `negative` and active. -/
def luckyBinAny (s : Solver) (negative : Bool) (n : Nat) (i : Nat) : Bool :=
  if i < n then
    let idx := UInt32.ofNat i
    if s.isActive idx && s.luckyBinScan negative (s.watchesOf (if negative then NOT (LIT idx) else LIT idx)) 0 then
      true
    else luckyBinAny s negative n (i + 1)
  else false
termination_by n - i

/-- Port of `no_all_negative_clauses` (lucky.c). -/
def noAllNegativeClauses (s : Solver) : Bool :=
  !s.existsLargeAllPolarity true && !s.luckyBinAny true s.vars.toNat 0

/-- Port of `no_all_positive_clauses` (lucky.c). -/
def noAllPositiveClauses (s : Solver) : Bool :=
  !s.existsLargeAllPolarity false && !s.luckyBinAny false s.vars.toNat 0

/-- The second polarity after a conflict on a decision level above one. The assumed literal is
  unassigned (C asserts it in `kissat_internal_assume`); lucky assigns in order, so backtracking
  keeps no literal and the trail is propagated (`LuckyI`, `backtrackConflict_luckyI`). -/
def luckyFlip (s : Solver) (first : Lit) : Option UInt32 × Solver :=
  let s := s.backtrackWithoutUpdatingPhases (s.level - 1)
  let s := s.internalAssume (NOT first)
  match s.probingPropagate none true with
  | (s, none) => (none, s)
  | (s, some _) => (some 0, s.backtrackWithoutUpdatingPhases 0)

/-- Propagating the units learned from a failed literal. A conflict is on the root level, so
  analysis finds the state inconsistent (C asserts it; `luckyFailedRoot_spec`). -/
def luckyFailedRoot (s : Solver) : Option UInt32 × Solver :=
  match s.probingPropagate none true with
  | (s, some d) => (some 20, (s.analyze d).2)
  | (s, none) => (none, s)

/-- A failed literal on decision level one. -/
def luckyFailed (s : Solver) (c : CRef) : Option UInt32 × Solver :=
  match s.analyze c with
  | (r, s) =>
    -- `r = 20` means `inconsistent` (C continues and finds the conflict again); a flagged
    -- analysis stops with `unknown`.
    if r == 20 then (some 20, s)
    else if s.overflowed || s.outOfResources || s.notPorted then (some 0, s)
    else s.luckyFailedRoot

/-- The conflict branch of a lucky step. -/
def luckyConflict (s : Solver) (first : Lit) (c : CRef) : Option UInt32 × Solver :=
  if s.level > 1 then s.luckyFlip first else s.luckyFailed c

/-- One step of the four `*_satisfiable` functions for import `eidx`.
  `firstPositive` selects whether `lit` or `NOT lit` is assumed first.
  Returns `some res` to stop with result `res`. -/
def luckyStep (s : Solver) (eidx : Nat) (firstPositive : Bool) : Option UInt32 × Solver :=
  let bits := s.importBits.get! eidx
  if bits &&& ImportBits.imported == 0 then (none, s)
  else if bits &&& ImportBits.eliminated != 0 then (none, s)
  else
  let lit := s.importLit.get! eidx
  let idx := IDX lit
  if !s.isActive idx then (none, s)
  else if s.value lit != 0 then (none, s)
  else
  let first := if firstPositive then lit else NOT lit
  -- `kissat_internal_assume`: the trail is propagated (`LuckyI`)
  let s := s.internalAssume first
  match s.probingPropagate none true with
  | (s, none) => (none, s)
  | (s, some c) => s.luckyConflict first c

/-- The loop of `forward_*_satisfiable` / `backward_*_satisfiable` (lucky.c) from position `k`. -/
def luckySatLoop (forward firstPositive : Bool) (n : Nat) (s : Solver) (k : Nat) : UInt32 × Solver :=
  -- a flagged state (`unknown`, only after a failed checked assertion) ends the lucky phases
  if s.overflowed || s.outOfResources || s.notPorted then (0, s)
  else if k < n then
    let eidx := if forward then k else n - 1 - k
    match s.luckyStep eidx firstPositive with
    | (some r, s) => (r, s)
    | (none, s) => luckySatLoop forward firstPositive n s (k + 1)
  else (10, s)
termination_by n - k

/-- `forward_*_satisfiable` / `backward_*_satisfiable` (lucky.c). -/
def luckySatisfiable (s : Solver) (forward firstPositive : Bool) : UInt32 × Solver :=
  luckySatLoop forward firstPositive s.importLit.size s 0

/-- Assign the active unassigned variables `i, i+1, ..., n-1` to `positive` and propagate. -/
def luckyAssignLoop (positive : Bool) (n : Nat) (s : Solver) (i : Nat) : Solver :=
  if i < n then
    let idx := UInt32.ofNat i
    if !s.isActive idx then luckyAssignLoop positive n s (i + 1)
    else if s.value (LIT idx) != 0 then luckyAssignLoop positive n s (i + 1)
    else
      let s := s.internalAssume (if positive then LIT idx else NOT (LIT idx))
      -- C asserts that no conflict occurs (`no_all_negative_clauses` / `no_all_positive_clauses`
      -- guarantee it, `luckyAssignLoop_spec`) and ignores the propagation result
      luckyAssignLoop positive n (s.probingPropagate none true).1 (i + 1)
  else s
termination_by n - i

/-- Assign all active unassigned variables to `positive` and propagate. -/
def luckyAssignAll (s : Solver) (positive : Bool) : Solver :=
  luckyAssignLoop positive s.vars.toNat s 0

/-- A lucky `SAT` answer: every variable assigned and propagated. -/
@[inline] def luckyComplete (s : Solver) : Bool :=
  s.asg.unassigned == 0 && s.propagate == s.asg.trail.size

/-- The two `*_satisfiable` phases assigning all variables to the same polarity. -/
def luckyAssignPhase (s : Solver) : UInt32 × Solver :=
  if s.noAllNegativeClauses then (10, s.luckyAssignAll true)
  else if s.noAllPositiveClauses then (10, s.luckyAssignAll false)
  else (0, s)

/-- The four `forward/backward_false/true_satisfiable` phases. -/
def luckySatPhases (s : Solver) : UInt32 × Solver :=
  match s.luckySatisfiable true false with
  | (0, s) =>
    match s.luckySatisfiable true true with
    | (0, s) =>
      match s.luckySatisfiable false false with
      | (0, s) => s.luckySatisfiable false true
      | r => r
    | r => r
  | r => r

/-- Port of `kissat_lucky` (lucky.c). -/
def lucky (s : Solver) : UInt32 × Solver :=
  if s.inconsistent then (0, s)
  -- a flagged state (`unknown`) is left alone
  else if s.overflowed || s.outOfResources || s.notPorted then (0, s)
  else if s.options.lucky == 0 then (0, s)
  else
  let s := { s with probing := true }
  match s.luckyAssignPhase with
  | (res, s) =>
    match (if res == 0 then s.luckySatPhases else (res, s)) with
    | (res, s) =>
      -- ASSERT (checked): a lucky assignment is complete and propagated (C claims `SAT`
      -- without checking); otherwise stop with `unknown`.
      if res == 10 && !s.luckyComplete then (0, { s with probing := false, notPorted := true })
      else (res, { s with probing := false })

end Solver
end LeanKissat
