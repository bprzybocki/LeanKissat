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
abbrev FlipPre (s : Solver) (first : Lit) : Prop :=
  PropPre none ((s.backtrackWithoutUpdatingPhases (s.level - 1)).internalAssume (NOT first))

def luckyFlip (s : Solver) (first : Lit) (h : FlipPre s first) : Option UInt32 × Solver :=
  let s := s.backtrackWithoutUpdatingPhases (s.level - 1)
  let s := s.internalAssume (NOT first)
  match s.probingPropagate none true h with
  | (s, none) => (none, s)
  | (s, some _) => (some 0, s.backtrackWithoutUpdatingPhases 0)

/-! ### The analyses of lucky

Lucky runs with `probing` set, so its analyses do not bump (`FinPre`). The code cannot see that
`probing` stays set, so the analysis calls take `AnaPre` like the search loop: the
preconditions below collect it along the lucky phases (erased at runtime). -/

/-- The precondition of `luckyFailedRoot`: the certificate of the propagation and the analysis of
  a conflict. -/
abbrev LuckyRootPre (s : Solver) : Prop :=
  PropPre none s ∧ ∀ h t d, s.probingPropagate none true h = (t, some d) → AnaPre t d

/-- Propagating the units learned from a failed literal. A conflict is on the root level, so
  analysis finds the state inconsistent (C asserts it; `luckyFailedRoot_spec`). -/
def luckyFailedRoot (s : Solver) (h : LuckyRootPre s) : Option UInt32 × Solver :=
  match hp : s.probingPropagate none true h.1 with
  | (s', some d) => (some 20, (s'.analyze d (h.2 h.1 s' d hp)).2)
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
abbrev LuckyConflictPre (s : Solver) (first : Lit) (c : CRef) : Prop :=
  (s.level > 1 → FlipPre s first) ∧ (¬ s.level > 1 → LuckyFailedPre s c)

/-- The conflict branch of a lucky step. -/
def luckyConflict (s : Solver) (first : Lit) (c : CRef) (h : LuckyConflictPre s first c) :
    Option UInt32 × Solver :=
  if hl : s.level > 1 then s.luckyFlip first (h.1 hl) else s.luckyFailed c (h.2 hl)

/-- The precondition of `luckyStep`: a conflict after assuming the literal (C's tests first). -/
abbrev LuckyStepPre (s : Solver) (eidx : Nat) (firstPositive : Bool) : Prop :=
  (s.importBits.get! eidx &&& ImportBits.imported == 0) = false →
  (s.importBits.get! eidx &&& ImportBits.eliminated != 0) = false →
  (!s.isActive (IDX (s.importLit.get! eidx))) = false → (s.value (s.importLit.get! eidx) != 0) = false →
  PropPre none (s.internalAssume (if firstPositive then s.importLit.get! eidx else NOT (s.importLit.get! eidx))) ∧
  ∀ h t c, (s.internalAssume (if firstPositive then s.importLit.get! eidx else NOT (s.importLit.get! eidx))).probingPropagate
    none true h = (t, some c) →
    LuckyConflictPre t (if firstPositive then s.importLit.get! eidx else NOT (s.importLit.get! eidx)) c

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
  have hc := h (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4)
  match hp : s'.probingPropagate none true hc.1 with
  | (t, none) => (none, t)
  | (t, some c) => t.luckyConflict first c (hc.2 hc.1 t c hp)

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

/-- The literal `luckyAssignLoop` assigns for variable `i`. -/
@[inline] def luckyLit (positive : Bool) (i : Nat) : Lit :=
  if positive then LIT (UInt32.ofNat i) else NOT (LIT (UInt32.ofNat i))

/-- The states of `luckyAssignLoop` from position `i`: `AssignReach positive n s i t j` when the
  loop at `(s, i)` gets to `(t, j)`. -/
inductive AssignReach (positive : Bool) (n : Nat) : Solver → Nat → Solver → Nat → Prop
  | here (s : Solver) (i : Nat) : AssignReach positive n s i s i
  | skip {s : Solver} {i : Nat} {t : Solver} {j : Nat} (hi : i < n)
      (hs : (!s.isActive (UInt32.ofNat i)) = true ∨ (s.value (LIT (UInt32.ofNat i)) != 0) = true) :
      AssignReach positive n s (i + 1) t j → AssignReach positive n s i t j
  | assign {s : Solver} {i : Nat} {t : Solver} {j : Nat} (hi : i < n)
      (ha : (!s.isActive (UInt32.ofNat i)) = false) (hv : (s.value (LIT (UInt32.ofNat i)) != 0) = false)
      (h : PropPre none (s.internalAssume (luckyLit positive i))) :
      AssignReach positive n ((s.internalAssume (luckyLit positive i)).probingPropagate none true h).1 (i + 1) t j →
      AssignReach positive n s i t j

/-- The precondition of `luckyAssignLoop`: the certificate of every propagation. -/
abbrev AssignPre (positive : Bool) (n : Nat) (s : Solver) (i : Nat) : Prop :=
  ∀ t j, AssignReach positive n s i t j → j < n → (!t.isActive (UInt32.ofNat j)) = false →
    (t.value (LIT (UInt32.ofNat j)) != 0) = false → PropPre none (t.internalAssume (luckyLit positive j))

/-- Assign the active unassigned variables `i, i+1, ..., n-1` to `positive` and propagate. -/
def luckyAssignLoop (positive : Bool) (n : Nat) (s : Solver) (i : Nat) (h : AssignPre positive n s i) :
    Solver :=
  if hi : i < n then
    let idx := UInt32.ofNat i
    if ha : !s.isActive idx then
      luckyAssignLoop positive n s (i + 1) (fun t j r => h t j (.skip hi (Or.inl ha) r))
    else if hv : s.value (LIT idx) != 0 then
      luckyAssignLoop positive n s (i + 1) (fun t j r => h t j (.skip hi (Or.inr hv) r))
    else
      have hp := h s i (.here s i) hi (by simpa using ha) (by simpa using hv)
      let s := s.internalAssume (luckyLit positive i)
      -- C asserts that no conflict occurs (`no_all_negative_clauses` / `no_all_positive_clauses`
      -- guarantee it, `luckyAssignLoop_spec`) and ignores the propagation result
      luckyAssignLoop positive n (s.probingPropagate none true hp).1 (i + 1)
        (fun t j r => h t j (.assign hi (by simpa using ha) (by simpa using hv) hp r))
  else s
termination_by n - i

/-- Assign all active unassigned variables to `positive` and propagate. -/
def luckyAssignAll (s : Solver) (positive : Bool) (h : AssignPre positive s.vars.toNat s 0) : Solver :=
  luckyAssignLoop positive s.vars.toNat s 0 h

/-- The precondition of `luckyAssignPhase`. -/
abbrev AssignPhasePre (s : Solver) : Prop :=
  (s.noAllNegativeClauses = true → AssignPre true s.vars.toNat s 0) ∧
  (s.noAllPositiveClauses = true → AssignPre false s.vars.toNat s 0)

/-- The two `*_satisfiable` phases assigning all variables to the same polarity. -/
def luckyAssignPhase (s : Solver) (h : AssignPhasePre s) : UInt32 × Solver :=
  if hn : s.noAllNegativeClauses then (10, s.luckyAssignAll true (h.1 hn))
  else if hp : s.noAllPositiveClauses then (10, s.luckyAssignAll false (h.2 hp))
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
    s.options.lucky ≠ 0 → AssignPhasePre { s with probing := true } ∧
    ∀ ha, ({ s with probing := true }.luckyAssignPhase ha).1 = 0 →
    PhasesPre ({ s with probing := true }.luckyAssignPhase ha).2

/-- Port of `kissat_lucky` (lucky.c). -/
def lucky (s : Solver) (h : LuckyPre s) : UInt32 × Solver :=
  if h1 : s.inconsistent then (0, s)
  -- a flagged state (`unknown`) is left alone
  else if h2 : s.overflowed || s.outOfResources || s.notPorted then (0, s)
  else if h3 : s.options.lucky == 0 then (0, s)
  else
  let s' := { s with probing := true }
  have hl := h (by simpa using h1) (by simpa using h2) (by simpa using h3)
  match ha : s'.luckyAssignPhase hl.1 with
  | (res, s'') =>
    match (if hr : res == 0 then s''.luckySatPhases (by
        have := hl.2 hl.1; rw [ha] at this
        exact this (by simpa using hr)) else (res, s'')) with
    | (res, s) =>
      -- C claims `SAT` without checking: every lucky step assigns or skips its variable and no
      -- step activates or unassigns one, so the assignment is complete and propagated (`lucky_spec`).
      (res, { s with probing := false })

end Solver
end LeanKissat
