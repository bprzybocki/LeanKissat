import LeanKissat.Search.Search
import LeanKissat.Search.Vivify

/-!
Dense mode for variable elimination (`dense.c`, `propdense.c`, `collect.c`, `watch.c`) and the
schedule of the elimination candidates (`eliminate.c`).

In dense mode (`watching = false`) the watch lists hold the binary watches and one-word large
watches ("occurrences") of the connected irredundant large clauses.

Counters of kind `METRIC` and `STATISTIC` are not kept.
-/

namespace LeanKissat
namespace Solver

/-! ### The schedule (`eliminate.c`) -/

/-- Port of `variable_score` (eliminate.c). -/
def variableScore (s : Solver) (idx : UInt32) : Float :=
  let lit := LIT idx
  let notLit := NOT lit
  let occlim := s.options.eliminateocclim
  let pos := min (s.watchesOf lit).size occlim
  let neg := min (s.watchesOf notLit).size occlim
  let prod : Float := (UInt64.ofNat (pos * neg)).toFloat
  let sum : Float := (UInt64.ofNat (pos + neg)).toFloat
  let occlim2 : Float := (UInt64.ofNat occlim).toFloat * (UInt64.ofNat occlim).toFloat
  let score := prod - sum
  let relevancy : Float :=
    if s.stable then s.scores.getScore idx else (s.queue.stamps.get! idx.toNat).toFloat
  relevancy + score - occlim2

/-- Port of `update_variable_score` (eliminate.c). -/
def updateVariableScore (s : Solver) (idx : UInt32) : Solver :=
  let newScore := s.variableScore idx
  { s with schedule := s.schedule.update idx (-newScore) }

/-- Port of `update_after_adding_stack` (eliminate.c). -/
def updateAfterAddingStack (s : Solver) (stack : Array Lit) : Solver :=
  if s.schedule.size == 0 then s else
  stack.foldl (fun s lit => s.updateVariableScore (IDX lit)) s

/-- Port of `update_after_removing_variable` (eliminate.c). -/
def updateAfterRemovingVariable (s : Solver) (idx : UInt32) : Solver :=
  if s.schedule.size == 0 then s else
  if s.varFlags idx &&& VarFlags.fixed != 0 then s else
  let s := s.updateVariableScore idx
  if !s.schedule.contains idx then { s with schedule := s.schedule.push idx } else s

/-- Port of `update_after_removing_clause` (eliminate.c). -/
def updateAfterRemovingClause (s : Solver) (c : Ref) (except : Lit) : Solver :=
  if s.schedule.size == 0 then s else
  (s.arena.lits c).foldl (fun s lit => if lit != except then s.updateAfterRemovingVariable (IDX lit) else s) s

/-- Port of `kissat_eliminate_binary` (eliminate.c). -/
def eliminateBinary (s : Solver) (lit other : Lit) : Solver :=
  let s := s.disconnectBinary other lit
  let s := s.deleteBinary lit other
  s.updateAfterRemovingVariable (IDX other)

/-- Port of `kissat_eliminate_clause` (eliminate.c). -/
def eliminateClause (s : Solver) (c : Ref) (lit : Lit) : Solver :=
  (s.markClauseAsGarbage c).updateAfterRemovingClause c lit

/-! ### Dense propagation (`propdense.c`) -/

/-- The scan of a large clause in `non_watching_propagate_literal` (propdense.c): satisfied, or
  the number of non-false literals (stopping at the second) and the first of them. -/
inductive DScan where
  | sat
  | cnt (nonFalse : Nat) (unit : Lit)

def denseScan (s : Solver) (c : Ref) (notLit : Lit) (i : Nat) (nonFalse : Nat) (unit : Lit) : DScan :=
  if i < (s.arena.size c).toNat then
    let other := s.arena.lit c i
    if other == notLit then denseScan s c notLit (i + 1) nonFalse unit else
    let v := s.value other
    if vNeg v then denseScan s c notLit (i + 1) nonFalse unit
    else if vPos v then .sat
    else if nonFalse == 0 then denseScan s c notLit (i + 1) 1 other
    else .cnt 2 unit
  else .cnt nonFalse unit
termination_by (s.arena.size c).toNat - i

/-- The watch loop of `non_watching_propagate_literal` (propdense.c) over the watches `ws` of
  `notLit` from position `i`: `false` on a conflict. -/
def denseWatchLoop (notLit : Lit) (ws : WVec) (i : Nat) (s : Solver) : Bool × Solver :=
  if h : i < ws.size then
    let w := ws[i]
    if watchIsBinary w then
      let other := watchLit w
      let v := s.value other
      if vPos v then denseWatchLoop notLit ws (i + 1) s
      else if vNeg v then (false, s)
      else if s.varFlags (IDX other) &&& VarFlags.eliminated != 0 then denseWatchLoop notLit ws (i + 1) s
      else denseWatchLoop notLit ws (i + 1) (s.fastBinaryAssign s.probing 0 other notLit)
    else
      let ref := watchRef w
      if s.arena.garbage ref then denseWatchLoop notLit ws (i + 1) s else
      match s.denseScan ref notLit 0 0 INVALID_LIT with
      | .sat => denseWatchLoop notLit ws (i + 1) (s.markClauseAsGarbage ref)
      | .cnt 0 _ => (false, s)
      | .cnt 1 unit => denseWatchLoop notLit ws (i + 1) (s.assignReference unit ref)
      | .cnt _ _ => denseWatchLoop notLit ws (i + 1) s
  else (true, s)
termination_by ws.size - i

/-- Port of `non_watching_propagate_literal` (propdense.c). -/
def densePropagateLiteral (s : Solver) (lit : Lit) : Bool × Solver :=
  let notLit := NOT lit
  denseWatchLoop notLit (s.watchesOf notLit) 0 s

/-- The erased certificate of the loop of `kissat_dense_propagate`: `K s i` bounds the trail
  by the number of variables and is kept by propagating the literal at position `i` without a
  conflict. C relies on the same fact (every variable is assigned at most once, so the trail never
  passes its capacity `vars`). -/
structure DenseHooks (K : Solver → Nat → Prop) : Prop where
  cap : ∀ (s : Solver) (i : Nat), K s i → s.asg.trail.size ≤ s.vars.toNat
  step : ∀ (s : Solver) (i : Nat), K s i → i < s.asg.trail.size →
    (s.densePropagateLiteral (s.asg.trail.get! i)).1 = true →
      K (s.densePropagateLiteral (s.asg.trail.get! i)).2 (i + 1)
  vars : ∀ (s : Solver) (lit : Lit), (s.densePropagateLiteral lit).2.vars = s.vars

/-- The certificate `K` at the propagation position of `s`. -/
abbrev KAt (K : Solver → Nat → Prop) (s : Solver) : Prop := K s s.propagate

/-- The loop of `kissat_dense_propagate` (propdense.c) from trail position `i`. -/
def densePropagateLoop {K : Solver → Nat → Prop} (hd : DenseHooks K) (s : Solver) (i : Nat) (hs : K s i) :
    Bool × Solver × Nat :=
  if h : i < s.asg.trail.size then
    let lit := s.asg.trail.get! i
    let r := s.densePropagateLiteral lit
    if hr : r.1 = true then densePropagateLoop hd r.2 (i + 1) (hd.step s i hs h hr)
    else (false, r.2, i + 1)
  else (true, s, i)
termination_by s.vars.toNat - i
decreasing_by
  have h1 := hd.cap s i hs
  have h2 := congrArg UInt32.toNat (hd.vars s (s.asg.trail.get! i))
  omega

/-- Port of `kissat_dense_propagate` (propdense.c). -/
def densePropagate {K : Solver → Nat → Prop} (hd : DenseHooks K) (s : Solver) (hs : KAt K s) : Bool × Solver :=
  let saved := s.propagate
  let (res, s, i) := densePropagateLoop hd s saved hs
  let s := { s with propagate := i }
  let s := ADD! s propagations (UInt64.ofNat (i - saved))
  if !res then (false, { s with inconsistent := true }) else (true, s)

/-! ### Flushing units (`eliminate.c`) -/

/-- The watch loop of `kissat_flush_units_while_connected` (eliminate.c) over the watches of the
  unit `unit` from position `p`: binary watches are kept (`out`), the clauses of large watches are
  eliminated. -/
def flushUnitWatches (unit : Lit) (ws : WVec) (p : Nat) (out : Array UInt32) (s : Solver) :
    Array UInt32 × Solver :=
  if h : p < ws.size then
    let w := ws[p]
    if watchIsBinary w then
      let other := watchLit w
      let s := if s.value other == 0 then s.updateAfterRemovingVariable (IDX other) else s
      flushUnitWatches unit ws (p + 1) (out.push w) s
    else
      let ref := watchRef w
      let s := if !s.arena.garbage ref then s.eliminateClause ref unit else s
      flushUnitWatches unit ws (p + 1) out s
  else (out, s)
termination_by ws.size - p

/-- The unit loop of `kissat_flush_units_while_connected` (eliminate.c) over the trail from
  position `i` below `e`. -/
def flushUnitsLoop (e : Nat) (i : Nat) (s : Solver) : Solver :=
  if i < e then
    let unit := s.asg.trail.get! i
    let ws := s.watchesOf unit
    if ws.size == 0 then flushUnitsLoop e (i + 1) s else
    let (out, s) := flushUnitWatches unit ws 0 #[] s
    let s := if out.size == ws.size then s else s.modifyWatches unit (fun _ => ⟨out⟩)
    flushUnitsLoop e (i + 1) s
  else s
termination_by e - i

/-- Port of `kissat_flush_units_while_connected` (eliminate.c). -/
def flushUnitsWhileConnected {K : Solver → Nat → Prop} (hd : DenseHooks K) (s : Solver) (hs : KAt K s) : Solver :=
  let propagate := s.propagate
  if s.asg.trail.size - propagate == 0 then s else
  let (res, s) := s.densePropagate hd hs
  if !res then s else
  flushUnitsLoop s.asg.trail.size propagate s

/-! ### Connecting clauses (`watch.c`) -/

/-- The scan of `kissat_connect_irredundant_large_clauses` (watch.c): the clause `c` has a true
  literal from position `i`. -/
def hasTrueLit (s : Solver) (c : Ref) (i : Nat) : Bool :=
  if i < (s.arena.size c).toNat then
    if vPos (s.value (s.arena.lit c i)) then true else s.hasTrueLit c (i + 1)
  else false
termination_by (s.arena.size c).toNat - i

/-- The loop of `kissat_connect_irredundant_large_clauses` (watch.c) over the clauses `cs` (up
  to the last irredundant one). -/
def connectIrrLoop (last : Ref) : List Ref → Solver → Solver
  | [], s => s
  | c :: cs, s =>
    if last != INVALID_REF && c > last then s
    else if s.arena.redundant c then connectIrrLoop last cs s
    else if s.arena.garbage c then connectIrrLoop last cs s
    else if s.hasTrueLit c 0 then connectIrrLoop last cs (s.markClauseAsGarbage c)
    else connectIrrLoop last cs (s.connectClause c)

/-- Port of `kissat_connect_irredundant_large_clauses` (watch.c). -/
def connectIrredundantLargeClauses (s : Solver) : Solver :=
  connectIrrLoop s.lastIrredundant (s.arena.clauseRefsFrom 0).toList s

/-! ### Dense garbage collection (`collect.c`) -/

/-- `memmove` of `n` words from `src` down to `dst ≤ src` within one array, in increasing order. -/
def moveWordsDown (w : U32Vec) (src dst n : Nat) (i : Nat) : U32Vec :=
  if i < n then moveWordsDown (w.set! (dst + i) (w.get! (src + i))) src dst n (i + 1) else w
termination_by n - i

/-- The clause loop of `dense_sweep_garbage_clauses` (collect.c),
  `for (clause *src = begin; src != end; src = next)`: the non-garbage clauses from `src` are moved
  down to `dst`. A next clause starting at or below `src` (the reference wrapping around) would leave
  the arena in C. -/
def denseSweepLoop (endRef : Ref) (a : Arena) (src dst : Ref) (first last : Option Ref) :
    Arena × Ref × Option Ref × Option Ref :=
  if _h : src < endRef then
    let next := a.nextClause src
    if _hn : src < next then
      if a.garbage src then denseSweepLoop endRef a next dst first last else
      let size := (a.size src).toNat
      let searched := a.searched src
      let b := a.setWord0 dst (a.word0 src)
      let b := b.setSearched dst searched
      let b := b.setSize dst (UInt32.ofNat size)
      let b := b.setShrunken dst false
      let b : Arena := { words := moveWordsDown b.words (Arena.litPos src 0) (Arena.litPos dst 0) size 0 }
      let (first, last) :=
        if !b.redundant dst then (first, some dst)
        else (if first.isNone then some dst else first, last)
      denseSweepLoop endRef b next (b.nextClause dst) first last
    else (a, dst, first, last)
  else (a, dst, first, last)
termination_by endRef.toNat - src.toNat
decreasing_by
  all_goals (change src < a.nextClause src at _hn; rw [UInt32.lt_iff_toNat_lt] at _h _hn; omega)

/-- Port of `kissat_dense_collect` (collect.c). -/
def denseCollect (s : Solver) : Solver :=
  -- INC (garbage_collections), INC (dense_garbage_collections): METRIC
  let a := s.arena
  let s := { s with arena := {} }
  let (a, dst, first, last) := denseSweepLoop (UInt32.ofNat a.sizeWards) a 0 0 none none
  let s := { s with arena := { words := a.words.shrink (4 * dst.toNat) } }
  ((s.updateFirstReducibleEnd dst first).updateLastIrredundantEnd dst last).resetLastLearned

/-! ### Resuming sparse mode after elimination (`dense.c`) -/

/-- The scan of `resume_watching_large_clauses_after_elimination` (dense.c): the clause `c` has a
  true literal or a literal of an eliminated variable from position `i`. -/
def collectAfterElim (s : Solver) (c : Ref) (i : Nat) : Bool :=
  if i < (s.arena.size c).toNat then
    let lit := s.arena.lit c i
    if vPos (s.value lit) then true
    else if s.varFlags (IDX lit) &&& VarFlags.eliminated != 0 then true
    else s.collectAfterElim c (i + 1)
  else false
termination_by (s.arena.size c).toNat - i

/-- The body of the clause loop of `resume_watching_large_clauses_after_elimination` (dense.c). -/
def resumeWatchStep (s : Solver) (ref : Ref) : Solver :=
  if s.arena.garbage ref then s else
  if s.collectAfterElim ref 0 then s.markClauseAsGarbage ref else
  let size := (s.arena.size ref).toNat
  let a := s.arena
  let s := { s with arena := {} }
  let words := sortLiterals s.asg.values (fun idx => s.asg.aLevel.get! idx.toNat) (fun idx => s.asg.aTrail.get! idx.toNat)
    a.words (Arena.litPos ref 0) size
  let arena : Arena := { words := words }
  let arena := arena.setSearched ref 2
  let s := { s with arena := arena }
  let l0 := s.arena.lit ref 0
  let l1 := s.arena.lit ref 1
  let s := s.watchBlocking l0 l1 ref
  s.watchBlocking l1 l0 ref

/-- Port of `resume_watching_large_clauses_after_elimination` (dense.c). -/
def resumeWatchingAfterElim (s : Solver) : Solver :=
  (s.arena.clauseRefsFrom 0).foldl resumeWatchStep s

/-- The state of `kissat_resume_sparse_mode` (dense.c) before the propagation. -/
def resumeElimState (s : Solver) : Solver :=
  { { s.flushLargeConnected with watching := true }.resumeWatchingAfterElim with propagate := 0 }

/-- The certificate of `resumeSparseModeElim` (erased): the propagation after resuming stays
  within the trail capacity. -/
abbrev ResumeElimPre (s : Solver) : Prop := s.inconsistent = false → PropPre none s.resumeElimState

/-- Port of `kissat_resume_sparse_mode` (dense.c) for `flush_eliminated = true` and no saved
  irredundant binaries. -/
def resumeSparseModeElim (s : Solver) (h : ResumeElimPre s) : Solver :=
  if hi : s.inconsistent then s else
  let s' := s.resumeElimState
  have h : PropPre none s' := h (by simpa using hi)
  if s'.probing then (s'.probingPropagate none true h).1 else (s'.searchPropagate h).1

end Solver
end LeanKissat
