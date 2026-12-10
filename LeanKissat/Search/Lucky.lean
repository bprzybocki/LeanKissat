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

/-! ### The analyses of lucky

Lucky runs with `probing` set, so its analyses do not bump (`FinPre`). The code cannot see that
`probing` stays set, so the analysis calls take `AnaPre` like the search loop: the
preconditions below collect it along the lucky phases (erased at runtime). -/

/-- The precondition of `luckyFailedRoot`: the analysis of a conflict. -/
abbrev LuckyRootPre (s : Solver) : Prop :=
  ∀ t d, s.probingPropagate none true = (t, some d) → AnaPre t d

/-- Propagating the units learned from a failed literal. A conflict is on the root level, so
  analysis finds the state inconsistent (C asserts it; `luckyFailedRoot_spec`). -/
def luckyFailedRoot (s : Solver) (h : LuckyRootPre s) : Option UInt32 × Solver :=
  match hp : s.probingPropagate none true with
  | (s', some d) => (some 20, (s'.analyze d (h s' d hp)).2)
  | (s', none) => (none, s')

/-- The precondition of `luckyFailed`: the analysis of the failed literal, then `LuckyRootPre`. -/
abbrev LuckyFailedPre (s : Solver) (c : CRef) : Prop :=
  AnaPre s c ∧ ∀ h : AnaPre s c, (s.analyze c h).1 ≠ 20 →
    ((s.analyze c h).2.overflowed || (s.analyze c h).2.outOfResources || (s.analyze c h).2.notPorted) = false →
    LuckyRootPre (s.analyze c h).2

/-- A failed literal on decision level one. -/
def luckyFailed (s : Solver) (c : CRef) (h : LuckyFailedPre s c) : Option UInt32 × Solver :=
  match hr : s.analyze c h.1 with
  | (r, s') =>
    -- `r = 20` means `inconsistent` (C continues and finds the conflict again); a flagged
    -- analysis stops with `unknown`.
    if h20 : r == 20 then (some 20, s')
    else if hf : s'.overflowed || s'.outOfResources || s'.notPorted then (some 0, s')
    else s'.luckyFailedRoot (by
      have := h.2 h.1; rw [hr] at this; exact this (by simpa using h20) (by simpa using hf))

/-- The precondition of `luckyConflict`. -/
abbrev LuckyConflictPre (s : Solver) (c : CRef) : Prop := ¬ s.level > 1 → LuckyFailedPre s c

/-- The conflict branch of a lucky step. -/
def luckyConflict (s : Solver) (first : Lit) (c : CRef) (h : LuckyConflictPre s c) :
    Option UInt32 × Solver :=
  if hl : s.level > 1 then s.luckyFlip first else s.luckyFailed c (h hl)

/-- The precondition of `luckyStep`: a conflict after assuming the literal (C's tests first). -/
abbrev LuckyStepPre (s : Solver) (eidx : Nat) (firstPositive : Bool) : Prop :=
  (s.importBits.get! eidx &&& ImportBits.imported == 0) = false →
  (s.importBits.get! eidx &&& ImportBits.eliminated != 0) = false →
  (!s.isActive (IDX (s.importLit.get! eidx))) = false → (s.value (s.importLit.get! eidx) != 0) = false →
  ∀ t c, (s.internalAssume (if firstPositive then s.importLit.get! eidx else NOT (s.importLit.get! eidx))).probingPropagate
    none true = (t, some c) → LuckyConflictPre t c

/-- One step of the four `*_satisfiable` functions for import `eidx`.
  `firstPositive` selects whether `lit` or `NOT lit` is assumed first.
  Returns `some res` to stop with result `res`. -/
def luckyStep (s : Solver) (eidx : Nat) (firstPositive : Bool) (h : LuckyStepPre s eidx firstPositive) :
    Option UInt32 × Solver :=
  let bits := s.importBits.get! eidx
  if h1 : bits &&& ImportBits.imported == 0 then (none, s)
  else if h2 : bits &&& ImportBits.eliminated != 0 then (none, s)
  else
  let lit := s.importLit.get! eidx
  let idx := IDX lit
  if h3 : !s.isActive idx then (none, s)
  else if h4 : s.value lit != 0 then (none, s)
  else
  let first := if firstPositive then lit else NOT lit
  -- `kissat_internal_assume`: the trail is propagated (`LuckyI`)
  let s' := s.internalAssume first
  match hp : s'.probingPropagate none true with
  | (t, none) => (none, t)
  | (t, some c) => t.luckyConflict first c
      (h (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4) t c hp)

/-- The states of the loop of `forward_*_satisfiable` / `backward_*_satisfiable` from `s` at
  position `k`: `SatReach s k t j` when the loop reaches `t` at position `j`. -/
inductive SatReach (forward firstPositive : Bool) (n : Nat) : Solver → Nat → Solver → Nat → Prop
  | here (s : Solver) (k : Nat) : SatReach forward firstPositive n s k s k
  | step {s : Solver} {k : Nat} {s' t : Solver} {j : Nat}
      (hf : (s.overflowed || s.outOfResources || s.notPorted) = false) (hk : k < n)
      (h : LuckyStepPre s (if forward then k else n - 1 - k) firstPositive)
      (e : s.luckyStep (if forward then k else n - 1 - k) firstPositive h = (none, s')) :
      SatReach forward firstPositive n s' (k + 1) t j → SatReach forward firstPositive n s k t j

/-- The precondition of the loop: `LuckyStepPre` at every step. -/
abbrev SatPre (forward firstPositive : Bool) (n : Nat) (s : Solver) (k : Nat) : Prop :=
  ∀ t j, SatReach forward firstPositive n s k t j → (t.overflowed || t.outOfResources || t.notPorted) = false →
    j < n → LuckyStepPre t (if forward then j else n - 1 - j) firstPositive

/-- The loop of `forward_*_satisfiable` / `backward_*_satisfiable` (lucky.c) from position `k`. -/
def luckySatLoop (forward firstPositive : Bool) (n : Nat) (s : Solver) (k : Nat)
    (h : SatPre forward firstPositive n s k) : UInt32 × Solver :=
  -- a flagged state (`unknown`, only after a failed checked assertion) ends the lucky phases
  if hf : s.overflowed || s.outOfResources || s.notPorted then (0, s)
  else if hk : k < n then
    let eidx := if forward then k else n - 1 - k
    match he : s.luckyStep eidx firstPositive (h s k (.here s k) (by simpa using hf) hk) with
    | (some r, s') => (r, s')
    | (none, s') => luckySatLoop forward firstPositive n s' (k + 1)
        (fun t j ht => h t j (.step (by simpa using hf) hk _ he ht))
  else (10, s)
termination_by n - k

/-- The precondition of `luckySatisfiable`. -/
abbrev SatisfiablePre (forward firstPositive : Bool) (s : Solver) : Prop :=
  SatPre forward firstPositive s.importLit.size s 0

/-- `forward_*_satisfiable` / `backward_*_satisfiable` (lucky.c). -/
def luckySatisfiable (s : Solver) (forward firstPositive : Bool) (h : SatisfiablePre forward firstPositive s) :
    UInt32 × Solver :=
  luckySatLoop forward firstPositive s.importLit.size s 0 h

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

/-- The precondition of the phase `forward`/`firstPositive` followed by `Q` when it returns `0`. -/
abbrev ThenPre (forward firstPositive : Bool) (Q : Solver → Prop) (s : Solver) : Prop :=
  SatisfiablePre forward firstPositive s ∧ ∀ h : SatisfiablePre forward firstPositive s,
    (s.luckySatisfiable forward firstPositive h).1 = 0 → Q (s.luckySatisfiable forward firstPositive h).2

/-- The precondition of `luckySatPhases`. -/
abbrev PhasesPre (s : Solver) : Prop :=
  ThenPre true false (ThenPre true true (ThenPre false false (SatisfiablePre false true))) s

theorem ThenPre.next {fw fp : Bool} {Q : Solver → Prop} {s t : Solver} (h : ThenPre fw fp Q s)
    (e : s.luckySatisfiable fw fp h.1 = (0, t)) : Q t := by
  have := h.2 h.1 (by rw [e]); rw [e] at this; exact this

/-- The four `forward/backward_false/true_satisfiable` phases. -/
def luckySatPhases (s : Solver) (h : PhasesPre s) : UInt32 × Solver :=
  match e1 : s.luckySatisfiable true false h.1 with
  | (0, s1) =>
    have h1 := h.next e1
    match e2 : s1.luckySatisfiable true true h1.1 with
    | (0, s2) =>
      have h2 := h1.next e2
      match e3 : s2.luckySatisfiable false false h2.1 with
      | (0, s3) => s3.luckySatisfiable false true (h2.next e3)
      | r => r
    | r => r
  | r => r

/-- The precondition of `kissat_lucky`: the analyses of the phases. -/
abbrev LuckyPre (s : Solver) : Prop :=
  s.inconsistent = false → (s.overflowed || s.outOfResources || s.notPorted) = false →
    s.options.lucky ≠ 0 → ({ s with probing := true }.luckyAssignPhase).1 = 0 →
    PhasesPre ({ s with probing := true }.luckyAssignPhase).2

/-- Port of `kissat_lucky` (lucky.c). -/
def lucky (s : Solver) (h : LuckyPre s) : UInt32 × Solver :=
  if h1 : s.inconsistent then (0, s)
  -- a flagged state (`unknown`) is left alone
  else if h2 : s.overflowed || s.outOfResources || s.notPorted then (0, s)
  else if h3 : s.options.lucky == 0 then (0, s)
  else
  let s' := { s with probing := true }
  match ha : s'.luckyAssignPhase with
  | (res, s'') =>
    match (if hr : res == 0 then s''.luckySatPhases (by
        have := h (by simpa using h1) (by simpa using h2) (by simpa using h3); rw [ha] at this
        exact this (by simpa using hr)) else (res, s'')) with
    | (res, s) =>
      -- ASSERT (checked): a lucky assignment is complete and propagated (C claims `SAT`
      -- without checking); otherwise stop with `unknown`.
      if res == 10 && !s.luckyComplete then (0, { s with probing := false, notPorted := true })
      else (res, { s with probing := false })

end Solver
end LeanKissat
