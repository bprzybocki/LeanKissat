import LeanKissat.Core.NewClause

/-
Unit propagation: `proplit.h` instantiated as in `propsearch.c` (and parameterized
for the probing / beyond-conflict variants), `kissat_update_conflicts_and_trail`.
-/
namespace LeanKissat
namespace Solver

/-- Search for a replacement literal in `lits[i..stop)` that is not false
  (`value >= 0`). Returns its position, or `stop` if there is none. -/
def findReplacement (arena : Arena) (values : ByteArray) (ref : Ref) (i stop : Nat) : Nat :=
  if h : i < stop then
    let r := arena.lit ref i
    if !vFalse (values.get! r.toNat) then i
    else findReplacement arena values ref (i + 1) stop
  else stop
termination_by stop - i

/-- `kissat_watch_large_delayed` (proplit.h) on the watch array. -/
def watchLargeDelayedLoop (d : U32Vec) (wss : Array WVec) (k : Nat) : Array WVec :=
  if h : k + 2 < d.size then
    let lit := d.get! k
    let w := d.get! (k + 1)
    let ref := d.get! (k + 2)
    let wss := wss.modify lit.toNat (fun ws => (ws.push (blockingWatch (watchLit w))).push (largeWatch ref))
    watchLargeDelayedLoop d wss (k + 3)
  else wss
termination_by d.size - k

def watchLargeDelayed (s : Solver) : Solver :=
  let d := s.delayed
  let wss := s.watches
  let s := { s with delayed := .empty, watches := #[] }
  let wss := watchLargeDelayedLoop d wss 0
  { s with delayed := d.clear, watches := wss }

/-- Result of the watch loop (a single structure, allocated once per literal). -/
structure PropResult where
  ws : WVec
  p : Nat
  q : Nat
  a : Asg
  arena : Arena
  delayed : U32Vec
  s : Solver
  ticks : UInt64
  res : Option CRef

/-- The main watch-list loop of `PROPAGATE_LITERAL` (proplit.h).
  `ws` is the watch list of `notLit`, taken out of `s.watches`; `p` is the read and
  `q` the write position. The assignment record `a`, the `arena` and the `delayed`
  stack are taken out of `s` and threaded as parameters, so that no large structure
  is rebuilt per iteration. `jump` is `GET_OPTION (jumpreasons) && bigbig`. -/
def propLoop (ignore : Option Ref) (beyond probing jump : Bool) (level : UInt32)
    (notLit : Lit) (ws : WVec) (p q : Nat) (a : Asg) (arena : Arena) (delayed : U32Vec)
    (s : Solver) (ticks : UInt64) (res : Option CRef) : PropResult :=
  if hp : p < ws.size then
    if res.isSome && !beyond then ⟨ws, p, q, a, arena, delayed, s, ticks, res⟩ else
    let head := ws[p]
    let blocking := watchLit head
    let blockingValue := a.values.get! blocking.toNat
    if watchIsBinary head then
      let ws := ws.set! q head
      if vTrue blockingValue then
        propLoop ignore beyond probing jump level notLit ws (p + 1) (q + 1) a arena delayed s ticks res
      else if vFalse blockingValue then
        let s := { s with conflictLit0 := notLit, conflictLit1 := blocking }
        propLoop ignore beyond probing jump level notLit ws (p + 1) (q + 1) a arena delayed s ticks
          (some .binConflict)
      else
        -- `kissat_fast_binary_assign` (fastassign.h)
        let oidx := IDX notLit
        let reason :=
          if jump && level != 0 && (a.aBits.get! oidx.toNat &&& ABits.binary) != 0 then
            a.aReason.get! oidx.toNat
          else notLit
        let s := if level == 0 then s.markFixedLiteral blocking else s
        let a := a.assign probing level true blocking reason
        propLoop ignore beyond probing jump level notLit ws (p + 1) (q + 1) a arena delayed s
          (ticks + 1) res
    else
      let tail := ws.get! (p + 1)
      let ws := (ws.set! q head).set! (q + 1) tail
      let q := q + 2
      if vTrue blockingValue then
        propLoop ignore beyond probing jump level notLit ws (p + 2) q a arena delayed s ticks res
      else
      let ref := watchRef tail
      let ticks := ticks + 1
      if arena.garbage ref then
        propLoop ignore beyond probing jump level notLit ws (p + 2) (q - 2) a arena delayed s ticks res
      else
      let other := arena.lit ref 0 ^^^ arena.lit ref 1 ^^^ notLit
      let otherValue := a.values.get! other.toNat
      if vTrue otherValue then
        let ws := ws.set! (q - 2) (blockingWatch other)
        propLoop ignore beyond probing jump level notLit ws (p + 2) q a arena delayed s ticks res
      else
      let size := (arena.size ref).toNat
      let searched := (arena.searched ref).toNat
      let r := findReplacement arena a.values ref searched size
      let r := if r < size then r else
        let r' := findReplacement arena a.values ref 2 searched
        if r' < searched then r' else size
      if r < size then
        let replacement := arena.lit ref r
        let arena := (((arena.setSearched ref (UInt32.ofNat r)).setLit ref 0 other).setLit
            ref 1 replacement).setLit ref r notLit
        let delayed := ((delayed.push replacement).push (blockingWatch other)).push ref
        propLoop ignore beyond probing jump level notLit ws (p + 2) (q - 2) a arena delayed s
          (ticks + 1) res
      else if ignore == some ref then
        propLoop ignore beyond probing jump level notLit ws (p + 2) q a arena delayed s ticks res
      else if otherValue != 0 then
        propLoop ignore beyond probing jump level notLit ws (p + 2) q a arena delayed s ticks
          (some (.large ref))
      else
        -- `kissat_fast_assign_reference` (fastassign.h)
        let alevel := asgAssignmentLevel arena a.aLevel other ref 0 size 0
        let s := if alevel == 0 then s.markFixedLiteral other else s
        let a := a.assign probing alevel false other ref
        propLoop ignore beyond probing jump level notLit ws (p + 2) q a arena delayed s
          (ticks + 1) res
  else ⟨ws, p, q, a, arena, delayed, s, ticks, res⟩
termination_by ws.size - p
decreasing_by all_goals (simp_all [WVec.size_set!]; try omega)

/-- `while (p != end_watches) *q++ = *p++;` -/
def copyRest (ws : WVec) (p q : Nat) : WVec × Nat :=
  if h : p < ws.size then copyRest (ws.set! q (ws[p])) (p + 1) (q + 1)
  else (ws, q)
termination_by ws.size - p
decreasing_by simp_all [WVec.size_set!]; omega

/-- Port of `PROPAGATE_LITERAL` (proplit.h). Adds the ticks to `s.ticks`. -/
def propagateLiteral (s : Solver) (ignore : Option Ref) (beyond : Bool) (lit : Lit) :
    Solver × Option CRef :=
  let notLit := NOT lit
  let a := s.asg
  let arena := s.arena
  let delayed := s.delayed
  let wss := s.watches
  let s := { s with asg := {}, arena := {}, delayed := .empty, watches := #[] }
  let ws := wss[notLit.toNat]!
  let wss := wss.set! notLit.toNat WVec.empty
  let ticks : UInt64 := 1 + cacheLines (UInt64.ofNat ws.size)
  let probing := s.probing
  let jump := s.options.jumpreasons != 0 && s.classification.bigbig
  let level := a.aLevel.get! (IDX lit).toNat
  match propLoop ignore beyond probing jump level notLit ws 0 0 a arena delayed s ticks none with
  | ⟨ws, p, q, a, arena, delayed, s, ticks, res⟩ =>
    let (ws, q) := copyRest ws p q
    let ws := ws.shrink q
    let wss := wss.set! notLit.toNat ws
    let wss := watchLargeDelayedLoop delayed wss 0
    ({ s with watches := wss, ticks := s.ticks + ticks, asg := a, arena := arena,
              delayed := delayed.clear }, res)

/-- `kissat_flush_trail` (trail.c). -/
def flushTrail (s : Solver) : Solver :=
  { s with asg := { s.asg with trail := s.asg.trail.clear, unflushed := 0 }, propagate := 0 }

/-- `kissat_update_conflicts_and_trail` (proplit.h); `countConflicts` is false for
  probing propagation. -/
def updateConflictsAndTrail (s : Solver) (conflict : Option CRef) (flush : Bool)
    (countConflicts : Bool) : Solver :=
  match conflict with
  | some _ =>
    let s := if countConflicts then INC! s conflicts else s
    if s.level == 0 then { s with inconsistent := true } else s
  | none =>
    if flush && s.level == 0 && s.asg.unflushed != 0 then s.flushTrail else s

/-- `update_search_propagation_statistics` (propsearch.c). -/
def updateSearchPropagationStatistics (s : Solver) (savedPropagate : Nat) : Solver :=
  let propagated := UInt64.ofNat (s.propagate - savedPropagate)
  let t := s.ticks
  let s := ADD! s propagations propagated
  -- ticks, search_propagations, {stable,focused}_{propagations,ticks}: METRIC/STATISTIC
  ADD! s search_ticks t

/-! ### The propagation loops without a bound

C's propagation loops end because the trail holds at most `vars` literals (each assignment
pushes an unassigned variable; `kissat_push_trail` writes into an array of `vars` entries). The
loops below have no bound: they take the certificate `PropOK` (erased at runtime) that the trail
stays within the variables on the states the loop visits, and recurse on `vars − i`. The guarded
versions above (suffix `G`) are the proof models (`searchPropagateLoop_eqG`). -/

/-- The states of a propagation loop from trail position `i` until a conflict:
  `PropReach ignore s i t j` when the loop at `(s, i)` gets to `(t, j)`. -/
inductive PropReach (ignore : Option Ref) : Solver → Nat → Solver → Nat → Prop
  | here (s : Solver) (i : Nat) : PropReach ignore s i s i
  | step {s : Solver} {i : Nat} {t : Solver} {j : Nat} (hi : i < s.asg.trail.size)
      (hn : (s.propagateLiteral ignore false (s.asg.trail.get! i)).2 = none) :
      PropReach ignore (s.propagateLiteral ignore false (s.asg.trail.get! i)).1 (i + 1) t j →
      PropReach ignore s i t j

/-- The certificate of the propagation loops: on the states of the loop the trail has at most
  `vars` literals and `vars` is kept. -/
def PropOK (ignore : Option Ref) (s : Solver) (i : Nat) : Prop :=
  ∀ t j, PropReach ignore s i t j → t.asg.trail.size ≤ t.vars.toNat ∧ t.vars = s.vars

theorem PropOK.cap {ig : Option Ref} {s : Solver} {i : Nat} (h : PropOK ig s i) :
    s.asg.trail.size ≤ s.vars.toNat := (h s i (.here s i)).1

theorem PropOK.vars {ig : Option Ref} {s : Solver} {i : Nat} (h : PropOK ig s i) (hi : i < s.asg.trail.size)
    (hn : (s.propagateLiteral ig false (s.asg.trail.get! i)).2 = none) :
    (s.propagateLiteral ig false (s.asg.trail.get! i)).1.vars = s.vars :=
  (h _ _ (.step hi hn (.here _ _))).2

theorem PropOK.next {ig : Option Ref} {s : Solver} {i : Nat} (h : PropOK ig s i) (hi : i < s.asg.trail.size)
    (hn : (s.propagateLiteral ig false (s.asg.trail.get! i)).2 = none) :
    PropOK ig (s.propagateLiteral ig false (s.asg.trail.get! i)).1 (i + 1) := fun t j r =>
  ⟨(h t j (.step hi hn r)).1, (h t j (.step hi hn r)).2.trans (h.vars hi hn).symm⟩

/-- `search_propagate` (propsearch.c): propagate trail literals from position `i`.
  The local `propagate` pointer is the explicit parameter `i` as in C. -/
def searchPropagateLoop (s : Solver) (i : Nat) (h : PropOK none s i) : Solver × Option CRef × Nat :=
  if hi : i < s.asg.trail.size then
    let r := s.propagateLiteral none false (s.asg.trail.get! i)
    if hr : r.2.isSome then (r.1, r.2, i + 1)
    else searchPropagateLoop r.1 (i + 1) (h.next hi (by simpa using hr))
  else (s, none, i)
termination_by s.vars.toNat - i
decreasing_by
  rw [h.vars hi (by simpa using hr)]
  have := h.cap
  omega

/-- Generic propagation loop over the trail with `ignore` (probing variants). -/
def propagateTrailLoop (ignore : Option Ref) (s : Solver) (i : Nat) (h : PropOK ignore s i) :
    Solver × Option CRef × Nat :=
  if hi : i < s.asg.trail.size then
    let r := s.propagateLiteral ignore false (s.asg.trail.get! i)
    if hr : r.2.isSome then (r.1, r.2, i + 1)
    else propagateTrailLoop ignore r.1 (i + 1) (h.next hi (by simpa using hr))
  else (s, none, i)
termination_by s.vars.toNat - i
decreasing_by
  rw [h.vars hi (by simpa using hr)]
  have := h.cap
  omega

/-- The certificate of `searchPropagate` and `probingPropagate` (erased at runtime): `PropOK`
  from the propagation pointer. -/
abbrev PropPre (ignore : Option Ref) (s : Solver) : Prop := PropOK ignore { s with ticks := 0 } s.propagate

/-- Port of `kissat_search_propagate` (propsearch.c). -/
def searchPropagate (s : Solver) (h : PropPre none s) : Solver × Option CRef :=
  let s := { s with ticks := 0 }
  let saved := s.propagate
  let (s, conflict, i) := searchPropagateLoop s s.propagate h
  let s := { s with propagate := i }
  let s := s.updateSearchPropagationStatistics saved
  let s := s.updateConflictsAndTrail conflict true true
  let s := if conflict.isSome && s.randec != 0 then { s with randec := s.randec - 1 } else s
  (s, conflict)

/-- Port of `kissat_probing_propagate` (proprobe.c). -/
def probingPropagate (s : Solver) (ignore : Option Ref) (flush : Bool) (h : PropPre ignore s) :
    Solver × Option CRef :=
  let s := { s with ticks := 0 }
  let saved := s.propagate
  let (s, conflict, i) := propagateTrailLoop ignore s s.propagate h
  let propagated := UInt64.ofNat (i - saved)
  let s := { s with propagate := i }
  let t := s.ticks
  let s := ADD! s propagations propagated
  -- probing_propagations: METRIC; ticks: STATISTIC
  let s := ADD! s probing_ticks t
  let s := s.updateConflictsAndTrail conflict flush false
  (s, conflict)

/-- `kissat_propagated` (trail.h? inline): all trail literals propagated. -/
@[inline] def propagated (s : Solver) : Bool := s.propagate == s.asg.trail.size

end Solver
end LeanKissat
