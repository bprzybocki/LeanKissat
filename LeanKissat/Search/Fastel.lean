import LeanKissat.Search.ElimDense
import LeanKissat.Search.Probe

/-!
Fast variable elimination (`fastel.c`), run in the rounds of the initial preprocessing
(`preprocess.c`, option `fastel`).

In dense mode (`watching = false`) the watch lists hold the binary watches and one-word
occurrences of the connected irredundant large clauses. A variable with few occurrences is
eliminated by adding its resolvents (`do_fast_eliminate`) and pushing its clauses on the extension
stack (`fast_delete_and_weaken_clauses`). Unlike bounded variable elimination (`eliminate.c`), the
binary clauses of an eliminated variable are only deleted: their watches in the lists of the other
literals stay until they are flushed (`flush_occurrences`, `flush_eliminated_binary_clauses`).

The loops over the watch lists of the pivot (`resolvents_limited`, `do_fast_eliminate`) read the
two lists once. C reloads its pointers into them after every resolvent because adding a clause may
move the watch vectors; their contents do not change, since neither a resolvent nor a strengthened
clause contains the pivot.

The certificates are erased: the invariant `L` of the hooks (`FastelHooks`) is kept by the
gathering of candidates and by the steps of the candidate loop. It gives the certificate of dense
propagation after an attempt to eliminate a variable (`kissat_flush_units_while_connected`) and of
the propagation after resuming sparse mode.

Counters of kind `METRIC` and `STATISTIC` are not kept (`eliminate_units`, `weakened`, ...).
Messages, `REPORT`, `START` and `STOP` are output only.
-/

namespace LeanKissat
namespace Solver

/-! ### Forward subsumption (`fast_forward_subsumed`) -/

/-- The first literal loop of `fast_forward_subsumed` (fastel.c) over the literals of `c` from
  position `i` below `n`: the active literal with the most watches (`max_occurring`), marking every
  active literal that raises the maximum so far (only those are marked, as in C). -/
def ffsMaxLoop (s : Solver) (c : Ref) (n i : Nat) (maxOccurring : Lit) (maxOccurrence : Nat)
    (marks : ByteArray) : Lit × ByteArray :=
  if i < n then
    let other := s.arena.lit c i
    if !s.isActive (IDX other) then s.ffsMaxLoop c n (i + 1) maxOccurring maxOccurrence marks else
    let otherOccurrence := (s.watchesOf other).size
    if otherOccurrence ≤ maxOccurrence then s.ffsMaxLoop c n (i + 1) maxOccurring maxOccurrence marks
    else s.ffsMaxLoop c n (i + 1) other otherOccurrence (marks.set! other.toNat 1)
  else (maxOccurring, marks)
termination_by n - i

/-- The literal loop of a large clause `d` in `fast_forward_subsumed` (fastel.c) from position `i`
  below `n`: every literal of `d` that is not false is marked. -/
def ffsAllMarked (s : Solver) (marks : ByteArray) (d : Ref) (n i : Nat) : Bool :=
  if i < n then
    let other2 := s.arena.lit d i
    if vNeg (s.value other2) then s.ffsAllMarked marks d n (i + 1)
    else if marks.get! other2.toNat == 0 then false
    else s.ffsAllMarked marks d n (i + 1)
  else true
termination_by n - i

/-- The watch loop of `fast_forward_subsumed` (fastel.c) over the watches `ws` of a literal of `c`
  from position `p`, with the current value of `subsumed`. A binary watch whose other literal is
  marked subsumes `c` (`break`). A large clause `d` other than `c`, not garbage and not larger than
  `c`, sets `subsumed` to whether its literals that are not false are all marked; the loop goes on,
  so a later clause can reset it, as in C. -/
def ffsWatchLoop (s : Solver) (marks : ByteArray) (c : Ref) (csize : UInt32) (ws : WVec) (p : Nat)
    (subsumed : Bool) : Bool :=
  if h : p < ws.size then
    let w := ws[p]
    if watchIsBinary w then
      if marks.get! (watchLit w).toNat != 0 then true
      else s.ffsWatchLoop marks c csize ws (p + 1) subsumed
    else
      let d := watchRef w
      if d == c then s.ffsWatchLoop marks c csize ws (p + 1) subsumed
      else if s.arena.garbage d then s.ffsWatchLoop marks c csize ws (p + 1) subsumed
      else if s.arena.size d > csize then s.ffsWatchLoop marks c csize ws (p + 1) subsumed
      else s.ffsWatchLoop marks c csize ws (p + 1) (s.ffsAllMarked marks d (s.arena.size d).toNat 0)
  else subsumed
termination_by ws.size - p

/-- The second literal loop of `fast_forward_subsumed` (fastel.c) over the literals of `c` from
  position `i` below `n`: the watches of every active literal other than `max_occurring` with at
  most `fasteloccs` watches are searched for a subsuming clause. -/
def ffsLitLoop (s : Solver) (marks : ByteArray) (c : Ref) (n : Nat) (maxOccurring : Lit) (i : Nat) : Bool :=
  if i < n then
    let other := s.arena.lit c i
    if other == maxOccurring then s.ffsLitLoop marks c n maxOccurring (i + 1)
    else if !s.isActive (IDX other) then s.ffsLitLoop marks c n maxOccurring (i + 1)
    else
      let ws := s.watchesOf other
      if ws.size > s.options.fasteloccs then s.ffsLitLoop marks c n maxOccurring (i + 1)
      else if s.ffsWatchLoop marks c (s.arena.size c) ws 0 false then true
      else s.ffsLitLoop marks c n maxOccurring (i + 1)
  else false
termination_by n - i

/-- `for (all_literals_in_clause (other, c)) marks[other] = 0` over the literals of `c` from
  position `i` below `n`. -/
def unmarkLits (s : Solver) (c : Ref) (n i : Nat) (marks : ByteArray) : ByteArray :=
  if i < n then s.unmarkLits c n (i + 1) (marks.set! (s.arena.lit c i).toNat 0) else marks
termination_by n - i

/-- Port of `fast_forward_subsumed` (fastel.c): whether the large irredundant clause `c` is
  subsumed by a binary or large clause in the watches of one of its literals; `c` is then garbage. -/
def fastForwardSubsumed (s : Solver) (c : Ref) : Bool × Solver :=
  let n := (s.arena.size c).toNat
  let marks := s.marks
  let s := { s with marks := .empty }
  let (maxOccurring, marks) := s.ffsMaxLoop c n 0 INVALID_LIT 0 marks
  let subsumed := s.ffsLitLoop marks c n maxOccurring 0
  let marks := s.unmarkLits c n 0 marks
  let s := { s with marks := marks }
  if subsumed then
    let s := s.markClauseAsGarbage c
    let s := INC! s subsumed
    (true, INC! s fast_subsumed)
  else (false, s)

/-! ### Flushing occurrences (`flush_occurrences`) -/

/-- The literal loop of a large clause `c` in `flush_occurrences` (fastel.c) from position `i`
  below `n`, with the compaction position `q`. In C the `continue` after a true literal continues
  this loop, so every true literal marks `c` as garbage once more and drops one more kept watch
  (`q--`). The branch is never taken: when `flush_occurrences` runs, every connected clause with a
  true literal is already garbage. -/
def flushOccSatLoop (c : Ref) (n i q : Nat) (s : Solver) : Nat × Solver :=
  if i < n then
    let other := s.arena.lit c i
    if vPos (s.value other) then flushOccSatLoop c n (i + 1) (q - 1) (s.markClauseAsGarbage c)
    else flushOccSatLoop c n (i + 1) q s
  else (q, s)
termination_by n - i

/-- The loop of `flush_occurrences` (fastel.c) over the watches of `lit` from position `p` below
  `e` (C: `end`), compacting them in place in the watch list of `lit` (C: `*q++ = *p++`); `res`
  counts the occurrences. Returns the final `p`, `q` and `res`. The compaction is done in the watch
  list of the solver itself, since `fast_forward_subsumed` reads the watches of `lit` while they are
  compacted. -/
def flushOccLoop (lit : Lit) (e p q res : Nat) (s : Solver) : Nat × Nat × Nat × Solver :=
  if p < e then
    let w := (s.watchesOf lit).get! p
    let s := s.modifyWatches lit (·.set! q w)
    if watchIsBinary w then
      let other := watchLit w
      if vPos (s.value other) then flushOccLoop lit e (p + 1) (q + 1) res s
      else if s.varFlags (IDX other) &&& VarFlags.eliminated != 0 then flushOccLoop lit e (p + 1) q res s
      else if res + 1 > s.options.fasteloccs then (p + 1, q + 1, res + 1, s)
      else flushOccLoop lit e (p + 1) (q + 1) (res + 1) s
    else
      let ref := watchRef w
      if s.arena.garbage ref then flushOccLoop lit e (p + 1) q res s
      else if (s.arena.size ref).toNat > s.options.fastelclslim then (p + 1, q + 1, s.options.fasteloccs + 1, s)
      else
        let (q, s) := flushOccSatLoop ref (s.arena.size ref).toNat 0 (q + 1) s
        let (sub, s) := if s.options.fastelsub != 0 then s.fastForwardSubsumed ref else (false, s)
        if sub then flushOccLoop lit e (p + 1) (q - 1) res s
        else if res + 1 > s.options.fasteloccs then (p + 1, q, res + 1, s)
        else flushOccLoop lit e (p + 1) q (res + 1) s
  else (p, q, res, s)
termination_by e - p

/-- `while (p != end) *q++ = *p++` (fastel.c): the watches from position `p` below `e` are moved
  down to position `q`; returns the final `q`. -/
def moveWatchesDown (ws : WVec) (e p q : Nat) : WVec × Nat :=
  if p < e then moveWatchesDown (ws.set! q (ws.get! p)) e (p + 1) (q + 1) else (ws, q)
termination_by e - p

/-- Port of `flush_occurrences` (fastel.c): the watches of `lit` without the garbage clauses, the
  subsumed clauses and the binary clauses of eliminated variables, up to the first one beyond
  `fasteloccs`, and the number of occurrences counted (`fasteloccs + 1` for a clause longer than
  `fastelclslim`). -/
def flushOccurrences (s : Solver) (lit : Lit) : Nat × Solver :=
  let e := (s.watchesOf lit).size
  let (p, q, res, s) := flushOccLoop lit e 0 0 0 s
  if q < p then
    -- `while (p != end) *q++ = *p++; SET_END_OF_WATCHES (*watches, q)`
    (res, s.modifyWatches lit (fun ws => let (ws, q) := moveWatchesDown ws e p q; ws.shrink q))
  else (res, s)

/-! ### Adding resolvents (`do_fast_resolve`) -/

/-- Port of `do_fast_resolve_binary_binary` (fastel.c). -/
def doFastResolveBinaryBinary (s : Solver) (clit dlit : Lit) : Solver :=
  if clit == NOT dlit then s else
  let cval := s.value clit
  if vPos cval then s else
  let dval := s.value dlit
  if vPos dval then s
  else if vNeg cval && vNeg dval then { s with inconsistent := true }
  -- `INC (eliminate_units)`: STATISTIC
  else if vNeg cval then s.learnedUnit dlit
  else if vNeg dval then s.learnedUnit clit
  else if clit == dlit then s.learnedUnit clit
  else
    let s := { s with clause := (s.clause.push clit).push dlit }
    let (_, s) := s.newIrredundantClause
    { s with clause := s.clause.clear }

/-- The literal loop of `do_fast_resolve_binary_large` (fastel.c) over the literals of `c` from
  position `i` below `n`: `false` if the resolvent is tautological or `c` is satisfied (then
  garbage), otherwise the literals of the resolvent are pushed on `solver->clause`. -/
def dfrBinLargeLoop (pivot : UInt32) (lit : Lit) (c : Ref) (n i : Nat) (s : Solver) : Bool × Solver :=
  if i < n then
    let other := s.arena.lit c i
    if IDX other == pivot then dfrBinLargeLoop pivot lit c n (i + 1) s
    else if other == lit then dfrBinLargeLoop pivot lit c n (i + 1) s
    else if other == NOT lit then (false, s)
    else
      let v := s.value other
      if vNeg v then dfrBinLargeLoop pivot lit c n (i + 1) s
      else if vPos v then (false, s.markClauseAsGarbage c)
      else dfrBinLargeLoop pivot lit c n (i + 1) { s with clause := s.clause.push other }
  else (true, s)
termination_by n - i

/-- Port of `do_fast_resolve_binary_large` (fastel.c): the resolvent of the binary clause with the
  other literal `lit` and the large clause `c`. -/
def doFastResolveBinaryLarge (s : Solver) (pivot : UInt32) (lit : Lit) (c : Ref) : Solver :=
  if s.arena.garbage c then s else
  let litVal := s.value lit
  if vPos litVal then s else
  let s := if litVal == 0 then { s with clause := s.clause.push lit } else s
  let (ok, s) := dfrBinLargeLoop pivot lit c (s.arena.size c).toNat 0 s
  if !ok then { s with clause := s.clause.clear } else
  let size := s.clause.size
  if size == 0 then { s with inconsistent := true }
  else if size == 1 then
    let unit := s.clause.get! 0
    let s := { s with clause := s.clause.clear }
    s.learnedUnit unit
  else
    let (_, s) := s.newIrredundantClause
    { s with clause := s.clause.clear }

/-- The loop over the first antecedent `c` in `do_fast_resolve_large_large` (fastel.c) from
  position `i` below `n`: `false` if a literal is true, otherwise the literals that are not false
  (except the pivot) are pushed and marked. -/
def dfrLargeFirstLoop (s : Solver) (pivot : UInt32) (c : Ref) (n i : Nat) (clause : U32Vec)
    (marks : ByteArray) : Bool × U32Vec × ByteArray :=
  if i < n then
    let other := s.arena.lit c i
    if IDX other == pivot then s.dfrLargeFirstLoop pivot c n (i + 1) clause marks else
    let v := s.value other
    if vNeg v then s.dfrLargeFirstLoop pivot c n (i + 1) clause marks
    else if vPos v then (false, clause, marks)
    else s.dfrLargeFirstLoop pivot c n (i + 1) (clause.push other) (marks.set! other.toNat 1)
  else (true, clause, marks)
termination_by n - i

/-- The loop over the second antecedent `d` in `do_fast_resolve_large_large` (fastel.c) from
  position `i` below `n`: `false` if a literal is true or the resolvent is tautological, otherwise
  the literals that are not false, not marked and not the pivot are pushed. -/
def dfrLargeSecondLoop (s : Solver) (pivot : UInt32) (d : Ref) (n i : Nat) (clause : U32Vec)
    (marks : ByteArray) : Bool × U32Vec :=
  if i < n then
    let other := s.arena.lit d i
    if IDX other == pivot then s.dfrLargeSecondLoop pivot d n (i + 1) clause marks else
    let v := s.value other
    if vNeg v then s.dfrLargeSecondLoop pivot d n (i + 1) clause marks
    else if vPos v then (false, clause)
    else if marks.get! other.toNat != 0 then s.dfrLargeSecondLoop pivot d n (i + 1) clause marks
    else if marks.get! (NOT other).toNat != 0 then (false, clause)
    else s.dfrLargeSecondLoop pivot d n (i + 1) (clause.push other) marks
  else (true, clause)
termination_by n - i

/-- `for (all_stack (unsigned, other, *clause)) marks[other] = 0` over the first `n` literals of
  `clause` from position `i`. -/
def unmarkStack (clause : U32Vec) (n i : Nat) (marks : ByteArray) : ByteArray :=
  if i < n then unmarkStack clause n (i + 1) (marks.set! (clause.get! i).toNat 0) else marks
termination_by n - i

/-- Port of `do_fast_resolve_large_large` (fastel.c): the resolvent of the large clauses `c` and
  `d`. -/
def doFastResolveLargeLarge (s : Solver) (pivot : UInt32) (c d : Ref) : Solver :=
  if s.arena.garbage c then s
  else if s.arena.garbage d then s else
  let clause := s.clause
  let marks := s.marks
  let s := { s with clause := .empty, marks := .empty }
  let (ok, clause, marks) := s.dfrLargeFirstLoop pivot c (s.arena.size c).toNat 0 clause marks
  if !ok then
    let marks := unmarkStack clause clause.size 0 marks
    { s with clause := clause.clear, marks := marks }
  else
  let marked := clause.size
  let (ok, clause) := s.dfrLargeSecondLoop pivot d (s.arena.size d).toNat 0 clause marks
  if !ok then
    let marks := unmarkStack clause clause.size 0 marks
    { s with clause := clause.clear, marks := marks }
  else
  let size := clause.size
  if size == 0 then { s with clause := clause, marks := marks, inconsistent := true }
  else if size == 1 then
    let unit := clause.get! 0
    let s := { s with clause := clause.clear, marks := marks.set! unit.toNat 0 }
    s.learnedUnit unit
  else
    let s := { s with clause := clause, marks := marks }
    let (_, s) := s.newIrredundantClause
    -- `RESIZE_STACK (*clause, marked)`: only the literals of `c` are marked
    let clause := s.clause.shrink marked
    let marks := s.marks
    let s := { s with clause := .empty, marks := .empty }
    let marks := unmarkStack clause clause.size 0 marks
    { s with clause := clause.clear, marks := marks }

/-- Port of `do_fast_resolve` (fastel.c): the resolvent of the antecedents with the watches `cw` (of
  the pivot literal) and `dw` (of its negation). -/
def doFastResolve (s : Solver) (pivot : UInt32) (cw dw : UInt32) : Solver :=
  let clit := watchLit cw
  let dlit := watchLit dw
  let cref := watchRef cw
  let dref := watchRef dw
  let cbin := watchIsBinary cw
  let dbin := watchIsBinary dw
  if cbin && dbin then s.doFastResolveBinaryBinary clit dlit
  else if cbin && !dbin then s.doFastResolveBinaryLarge pivot clit dref
  else if !cbin && dbin then s.doFastResolveBinaryLarge pivot dlit cref
  else s.doFastResolveLargeLarge pivot cref dref

/-! ### Eliminating the pivot (`do_fast_eliminate`) -/

/-- The loop over the watches of `lit` in `fast_delete_and_weaken_clauses` (fastel.c) from position
  `p`. -/
def fastDeleteAndWeakenLoop (lit : Lit) (ws : WVec) (p : Nat) (s : Solver) : Solver :=
  if h : p < ws.size then
    let w := ws[p]
    if watchIsBinary w then
      let other := watchLit w
      let s := if !vPos (s.value other) then s.weakenBinary lit other else s
      fastDeleteAndWeakenLoop lit ws (p + 1) (s.deleteBinary lit other)
    else
      let c := watchRef w
      if s.arena.garbage c then fastDeleteAndWeakenLoop lit ws (p + 1) s else
      let s := if !s.hasTrueLit c 0 then s.weakenClause lit c else s
      fastDeleteAndWeakenLoop lit ws (p + 1) (s.markClauseAsGarbage c)
  else s
termination_by ws.size - p

/-- Port of `fast_delete_and_weaken_clauses` (fastel.c): the clauses of `lit` that are not
  satisfied are pushed on the extension stack with the witness `lit`, and deleted; the watches of
  `lit` are released (`RELEASE_WATCHES`). -/
def fastDeleteAndWeakenClauses (s : Solver) (lit : Lit) : Solver :=
  let s := fastDeleteAndWeakenLoop lit (s.watchesOf lit) 0 s
  s.modifyWatches lit (fun _ => WVec.empty)

/-- The inner loop of `do_fast_eliminate` (fastel.c) over the watches `qs` of the negation of the
  pivot literal from position `j`, with the watch `cw` of the pivot literal: `false` after an
  inconsistency. -/
def doFastEliminateInner (pivot : UInt32) (cw : UInt32) (qs : WVec) (j : Nat) (s : Solver) : Bool × Solver :=
  if h : j < qs.size then
    let s := s.doFastResolve pivot cw qs[j]
    if s.inconsistent then (false, s)
    else doFastEliminateInner pivot cw qs (j + 1) s
  else (true, s)
termination_by qs.size - j

/-- The outer loop of `do_fast_eliminate` (fastel.c) over the watches `ps` of the pivot literal from
  position `i`: `false` after an inconsistency. -/
def doFastEliminateOuter (pivot : UInt32) (ps qs : WVec) (i : Nat) (s : Solver) : Bool × Solver :=
  if h : i < ps.size then
    let (ok, s) := doFastEliminateInner pivot ps[i] qs 0 s
    if !ok then (false, s)
    else doFastEliminateOuter pivot ps qs (i + 1) s
  else (true, s)
termination_by ps.size - i

/-- Port of `do_fast_eliminate` (fastel.c): all resolvents on the pivot are added, then the pivot
  is marked eliminated and its clauses are deleted and pushed on the extension stack. -/
def doFastEliminate (s : Solver) (pivot : UInt32) : Solver :=
  let lit := LIT pivot
  let notLit := NOT lit
  let (ok, s) := doFastEliminateOuter pivot (s.watchesOf lit) (s.watchesOf notLit) 0 s
  if !ok then s else
  let s := INC! s eliminated
  let s := INC! s fast_eliminated
  let s := s.markEliminatedVariable pivot
  let s := s.fastDeleteAndWeakenClauses lit
  s.fastDeleteAndWeakenClauses notLit

/-! ### Counting resolvents (`can_fast_resolve`) -/

/-- Port of `can_fast_resolve_binary_binary` (fastel.c). -/
def canFastResolveBinaryBinary (s : Solver) (clit dlit : Lit) : Bool × Solver :=
  if clit == NOT dlit then (false, s) else
  let cval := s.value clit
  if vPos cval then (false, s) else
  let dval := s.value dlit
  if vPos dval then (false, s)
  else if vNeg cval && vNeg dval then (false, { s with inconsistent := true })
  -- `INC (eliminate_units)`: STATISTIC
  else if vNeg cval then (false, s.learnedUnit dlit)
  else if vNeg dval then (false, s.learnedUnit clit)
  else if clit == dlit then (false, s.learnedUnit clit)
  else (true, s)

/-- The first literal loop of `can_fast_resolve_binary_large` (fastel.c) over the literals of `c`
  from position `i` below `n`: `none` if `c` contains `NOT lit` or a true literal (then `c` is
  garbage), otherwise whether `c` contains `lit`. -/
def cfrBinLargeScan (lit : Lit) (c : Ref) (n i : Nat) (foundLit : Bool) (s : Solver) : Option Bool × Solver :=
  if i < n then
    let other := s.arena.lit c i
    let foundLit := foundLit || other == lit
    if other == NOT lit then (none, s)
    else if vPos (s.value other) then (none, s.markClauseAsGarbage c)
    else cfrBinLargeScan lit c n (i + 1) foundLit s
  else (some foundLit, s)
termination_by n - i

/-- The second literal loop of `can_fast_resolve_binary_large` (fastel.c) over the literals of `c`
  from position `i` below `n`: the literals that are not false and not the pivot are pushed on
  `solver->clause` (the self-subsuming resolvent). -/
def cfrStrengthenLoop (s : Solver) (pivot : UInt32) (c : Ref) (n i : Nat) (clause : U32Vec) : U32Vec :=
  if i < n then
    let other := s.arena.lit c i
    if IDX other == pivot then s.cfrStrengthenLoop pivot c n (i + 1) clause
    else if vNeg (s.value other) then s.cfrStrengthenLoop pivot c n (i + 1) clause
    else s.cfrStrengthenLoop pivot c n (i + 1) (clause.push other)
  else clause
termination_by n - i

/-- Port of `can_fast_resolve_binary_large` (fastel.c): whether the binary clause with the other
  literal `lit` and the large clause `c` have a resolvent to count. If `c` contains `lit`, the
  resolvent strengthens `c`: it is added and `c` is garbage. -/
def canFastResolveBinaryLarge (s : Solver) (pivot : UInt32) (lit : Lit) (c : Ref) : Bool × Solver :=
  if s.arena.garbage c then (false, s) else
  if vPos (s.value lit) then (false, s) else
  match cfrBinLargeScan lit c (s.arena.size c).toNat 0 false s with
  | (none, s) => (false, s)
  | (some false, s) => (true, s)
  | (some true, s) =>
    let clause := s.clause
    let s := { s with clause := .empty }
    let clause := s.cfrStrengthenLoop pivot c (s.arena.size c).toNat 0 clause
    let s := { s with clause := clause }
    let s := INC! s strengthened
    let s := INC! s fast_strengthened
    let size := s.clause.size
    let s :=
      if size == 0 then { s with inconsistent := true }
      else if size == 1 then s.learnedUnit (s.clause.get! 0)
      else (s.newIrredundantClause).2
    let s := { s with clause := s.clause.clear }
    (false, s.markClauseAsGarbage c)

/-- The loop over the first antecedent `c` in `can_fast_resolve_large_large` (fastel.c) from
  position `i` below `n`: `false` if a literal is true (then `c` is garbage), otherwise the literals
  that are not false (except the pivot) are marked and pushed. -/
def cfrLargeFirstLoop (pivot : UInt32) (c : Ref) (n i : Nat) (s : Solver) : Bool × Solver :=
  if i < n then
    let other := s.arena.lit c i
    if IDX other == pivot then cfrLargeFirstLoop pivot c n (i + 1) s else
    let v := s.value other
    if vNeg v then cfrLargeFirstLoop pivot c n (i + 1) s
    else if vPos v then (false, s.markClauseAsGarbage c)
    else cfrLargeFirstLoop pivot c n (i + 1)
      { s with marks := s.marks.set! other.toNat 1, clause := s.clause.push other }
  else (true, s)
termination_by n - i

/-- The result of the loop over the second antecedent in `can_fast_resolve_large_large`. -/
inductive CfrScan where
  | satisfied
  | tautological
  | done

/-- The loop over the second antecedent `d` in `can_fast_resolve_large_large` (fastel.c) from
  position `i` below `n`: satisfied (then `d` is garbage), tautological, or the literals that are
  not false, not marked and not the pivot are pushed. -/
def cfrLargeSecondLoop (pivot : UInt32) (d : Ref) (n i : Nat) (s : Solver) : CfrScan × Solver :=
  if i < n then
    let other := s.arena.lit d i
    if IDX other == pivot then cfrLargeSecondLoop pivot d n (i + 1) s else
    let v := s.value other
    if vNeg v then cfrLargeSecondLoop pivot d n (i + 1) s
    else if vPos v then (.satisfied, s.markClauseAsGarbage d)
    else if s.marks.get! (NOT other).toNat != 0 then (.tautological, s)
    else if s.marks.get! other.toNat != 0 then cfrLargeSecondLoop pivot d n (i + 1) s
    else cfrLargeSecondLoop pivot d n (i + 1) { s with clause := s.clause.push other }
  else (.done, s)
termination_by n - i

/-- `for (all_stack (unsigned, other, *clause)) marks[other] = 1` over the literals of `clause`
  from position `i`. -/
def markStack (clause : U32Vec) (i : Nat) (marks : ByteArray) : ByteArray :=
  if i < clause.size then markStack clause (i + 1) (marks.set! (clause.get! i).toNat 1) else marks
termination_by clause.size - i

/-- The number of marked literals of the clause `c` from position `i` below `n` (`count`). -/
def countMarked (s : Solver) (marks : ByteArray) (c : Ref) (n i count : Nat) : Nat :=
  if i < n then
    s.countMarked marks c n (i + 1) (if marks.get! (s.arena.lit c i).toNat != 0 then count + 1 else count)
  else count
termination_by n - i

/-- The self-subsumption test of `can_fast_resolve_large_large` (fastel.c) for a resolvent of at
  least two literals in `solver->clause`: whether it subsumes `c`, whether it subsumes `d`, and the
  marks after marking the resolvent (if it is shorter than one of them) and unmarking it again. -/
def cfrSubsumed (s : Solver) (c d : Ref) (marks : ByteArray) : Bool × Bool × ByteArray :=
  let size := s.clause.size
  let csize := (s.arena.size c).toNat
  let dsize := (s.arena.size d).toNat
  let marked := size < csize || size < dsize
  let marks := if marked then markStack s.clause 0 marks else marks
  let cSubsumed := size < csize && s.countMarked marks c csize 0 0 ≥ size
  let dSubsumed := size < dsize && s.countMarked marks d dsize 0 0 ≥ size
  let marks := if marked then unmarkStack s.clause size 0 marks else marks
  (cSubsumed, dSubsumed, marks)

/-- Port of `can_fast_resolve_large_large` (fastel.c): whether the large clauses `c` and `d` have a
  resolvent to count. A resolvent that subsumes `c` or `d` strengthens them: it is added and the
  subsumed antecedents are garbage. -/
def canFastResolveLargeLarge (s : Solver) (pivot : UInt32) (c d : Ref) : Bool × Solver :=
  if s.arena.garbage c then (false, s)
  else if s.arena.garbage d then (false, s) else
  let (ok, s) := cfrLargeFirstLoop pivot c (s.arena.size c).toNat 0 s
  let (r, s) := if ok then cfrLargeSecondLoop pivot d (s.arena.size d).toNat 0 s else (.satisfied, s)
  let s := { s with marks := s.unmarkLits c (s.arena.size c).toNat 0 s.marks }
  match r with
  | .satisfied => (false, { s with clause := s.clause.clear })
  | .tautological => (false, { s with clause := s.clause.clear })
  | .done =>
    let size := s.clause.size
    if size == 0 then (false, { s with clause := s.clause.clear, inconsistent := true })
    else if size == 1 then
      -- `INC (eliminate_units)`: STATISTIC
      let s := s.learnedUnit (s.clause.get! 0)
      (false, { s with clause := s.clause.clear })
    else
      let marks := s.marks
      let s := { s with marks := .empty }
      let (cSubsumed, dSubsumed, marks) := s.cfrSubsumed c d marks
      let s := { s with marks := marks }
      if cSubsumed || dSubsumed then
        let s := INC! s strengthened
        let s := INC! s fast_strengthened
        let (_, s) := s.newIrredundantClause
        let s := if cSubsumed then s.markClauseAsGarbage c else s
        let s := if dSubsumed then s.markClauseAsGarbage d else s
        let s := if cSubsumed && dSubsumed then INC! s fast_subsumed else s
        (false, { s with clause := s.clause.clear })
      else (true, { s with clause := s.clause.clear })

/-- Port of `can_fast_resolve` (fastel.c). -/
def canFastResolve (s : Solver) (pivot : UInt32) (cw dw : UInt32) : Bool × Solver :=
  let clit := watchLit cw
  let dlit := watchLit dw
  let cref := watchRef cw
  let dref := watchRef dw
  let cbin := watchIsBinary cw
  let dbin := watchIsBinary dw
  if cbin && dbin then s.canFastResolveBinaryBinary clit dlit
  else if cbin && !dbin then s.canFastResolveBinaryLarge pivot clit dref
  else if !cbin && dbin then s.canFastResolveBinaryLarge pivot dlit cref
  else s.canFastResolveLargeLarge pivot cref dref

/-- The inner loop of `resolvents_limited` (fastel.c) over the watches `qs` of the negation of the
  pivot literal from position `j`, with the watch `cw` of the pivot literal and the number
  `resolved` of counted resolvents: `none` when `resolvents_limited` returns `false`. -/
def resolventsLimitedInner (pivot : UInt32) (limit : Nat) (cw : UInt32) (qs : WVec) (j : Nat)
    (resolved : Nat) (s : Solver) : Option Nat × Solver :=
  if h : j < qs.size then
    let (b, s) := s.canFastResolve pivot cw qs[j]
    let resolved := if b then resolved + 1 else resolved
    if b && resolved > limit then (none, s)
    else if s.inconsistent then (none, s)
    else resolventsLimitedInner pivot limit cw qs (j + 1) resolved s
  else (some resolved, s)
termination_by qs.size - j

/-- The outer loop of `resolvents_limited` (fastel.c) over the watches `ps` of the pivot literal from
  position `i`. -/
def resolventsLimitedOuter (pivot : UInt32) (limit : Nat) (ps qs : WVec) (i : Nat) (resolved : Nat)
    (s : Solver) : Bool × Solver :=
  if h : i < ps.size then
    match resolventsLimitedInner pivot limit ps[i] qs 0 resolved s with
    | (none, s) => (false, s)
    | (some resolved, s) => resolventsLimitedOuter pivot limit ps qs (i + 1) resolved s
  else (true, s)
termination_by ps.size - i

/-- Port of `resolvents_limited` (fastel.c): whether the pivot has at most `limit` resolvents to
  count (the counting can learn units, strengthen and delete clauses). -/
def resolventsLimited (s : Solver) (pivot : UInt32) (limit : Nat) : Bool × Solver :=
  let lit := LIT pivot
  let notLit := NOT lit
  resolventsLimitedOuter pivot limit (s.watchesOf lit) (s.watchesOf notLit) 0 0 s

/-- Port of `try_to_fast_eliminate` (fastel.c): whether the pivot is eliminated. -/
def tryToFastEliminate (s : Solver) (pivot : UInt32) : Bool × Solver :=
  if !s.isActive pivot then (false, s) else
  let lit := LIT pivot
  let notLit := NOT lit
  let fasteloccs := s.options.fasteloccs
  let (pos, s) := s.flushOccurrences lit
  if pos > fasteloccs then (false, s) else
  let (neg, s) := s.flushOccurrences notLit
  if neg > fasteloccs then (false, s) else
  let sum := pos + neg
  let product := pos * neg
  if sum > fasteloccs then (false, s) else
  let fastelim := s.options.fastelim
  if product ≤ fastelim then (true, s.doFastEliminate pivot) else
  let (limited, s) := s.resolventsLimited pivot fastelim
  if limited then (true, s.doFastEliminate pivot) else (false, s)

/-! ### Flushing the binary clauses of eliminated variables -/

/-- The loop of `flush_eliminated_binary_clauses_of_literal` (fastel.c) over the watches `ws` from
  position `p`: the binary watches of eliminated variables are dropped (`out` is the compacted
  list). -/
def flushElimBinLoop (s : Solver) (ws : WVec) (p : Nat) (out : Array UInt32) : Array UInt32 :=
  if h : p < ws.size then
    let w := ws[p]
    if watchIsBinary w && s.varFlags (IDX (watchLit w)) &&& VarFlags.eliminated != 0 then
      s.flushElimBinLoop ws (p + 1) out
    else s.flushElimBinLoop ws (p + 1) (out.push w)
  else out
termination_by ws.size - p

/-- Port of `flush_eliminated_binary_clauses_of_literal` (fastel.c). -/
def flushEliminatedBinaryClausesOfLiteral (s : Solver) (lit : Lit) : Solver :=
  let out := s.flushElimBinLoop (s.watchesOf lit) 0 #[]
  s.modifyWatches lit (fun _ => ⟨out⟩)

/-- Port of `flush_eliminated_binary_clauses` (fastel.c). -/
def flushEliminatedBinaryClauses (s : Solver) : Solver :=
  (List.range s.vars.toNat).foldl (fun s i =>
    let lit := LIT (UInt32.ofNat i)
    (s.flushEliminatedBinaryClausesOfLiteral lit).flushEliminatedBinaryClausesOfLiteral (NOT lit)) s

/-! ### The rounds -/

/-- `struct candidate` (fastel.c). -/
structure FastelCandidate where
  pivot : UInt32
  score : UInt32
  deriving Inhabited

/-- The gathering loop of `kissat_fast_variable_elimination` (fastel.c) over the variables from
  `pivot` below `n`. The second occurrence count is taken for `LIT (pivot)` again: C writes
  `const unsigned not_lit = LIT (pivot)`, not `NOT (lit)`. So the score is twice the number of
  positive occurrences and the occurrences of the negative literal are not flushed here; this only
  changes which variables are tried (`try_to_fast_eliminate` flushes both literals). -/
def gatherLoop (n pivot : Nat) (cands : Array FastelCandidate) (s : Solver) :
    Array FastelCandidate × Solver :=
  if pivot < n then
    let idx := UInt32.ofNat pivot
    if !s.isActive idx then gatherLoop n (pivot + 1) cands s
    else if s.varFlags idx &&& VarFlags.eliminate == 0 then gatherLoop n (pivot + 1) cands s else
    let fasteloccs := s.options.fasteloccs
    let lit := LIT idx
    let (pos, s) := s.flushOccurrences lit
    if pos > fasteloccs then gatherLoop n (pivot + 1) cands s else
    -- C: `const unsigned not_lit = LIT (pivot)` (see above)
    let notLit := LIT idx
    let (neg, s) := s.flushOccurrences notLit
    if neg > fasteloccs then gatherLoop n (pivot + 1) cands s else
    let score := UInt32.ofNat (pos + neg)
    if score.toNat > fasteloccs then gatherLoop n (pivot + 1) cands s
    else gatherLoop n (pivot + 1) (cands.push ⟨idx, score⟩) s
  else (cands, s)
termination_by n - pivot

/-- The gathering of the candidates of a round of `kissat_fast_variable_elimination` (fastel.c),
  sorted by their score (`RADIX_STACK`). -/
def gatherCandidates (s : Solver) : Array FastelCandidate × Solver :=
  let (cands, s) := gatherLoop s.vars.toNat 0 #[] s
  (Radix.radixSortArray32 (fun c => c.score) cands, s)

/-- The state after an attempt to eliminate `pivot` in the candidate loop of
  `kissat_fast_variable_elimination` (fastel.c), before the flush: `pivot_flags->eliminate = false`. -/
abbrev fastelTried (s : Solver) (pivot : UInt32) : Solver :=
  (s.tryToFastEliminate pivot).2.setVarFlag pivot VarFlags.eliminate false

/-- The canonical certificate of dense propagation in fast elimination: that of some hooks. -/
def FKD (s : Solver) (i : Nat) : Prop := ∃ K : Solver → Nat → Prop, DenseHooks K ∧ K s i

theorem denseHooks_FKD (h : ∃ K : Solver → Nat → Prop, DenseHooks K) : DenseHooks FKD where
  cap s i := by rintro ⟨K, hK, hs⟩; exact hK.cap s i hs
  step s i := by rintro ⟨K, hK, hs⟩ hi hr; exact ⟨K, hK, hK.step s i hs hi hr⟩
  vars s lit := by obtain ⟨K, hK⟩ := h; exact hK.vars s lit

/-- The state at the end of `kissat_fast_variable_elimination` (fastel.c) before resuming sparse
  mode: every `eliminate` flag set and the binary watches of eliminated variables flushed. -/
def fastelEnd (s : Solver) : Solver :=
  let s := (List.range s.vars.toNat).foldl (fun s i => s.setVarFlag (UInt32.ofNat i) VarFlags.eliminate true) s
  s.flushEliminatedBinaryClauses

/-- The erased certificates of `kissat_fast_variable_elimination`: the invariant `L` at the heads of
  the rounds and of the candidate loop gives the certificate of dense propagation after an attempt to
  eliminate a variable (`flush`), is kept by the flush after it (`next`) and by the gathering of
  candidates (`gather`), and gives the certificate of the propagation after resuming sparse mode,
  also on an inconsistent state (`resume`). -/
structure FastelHooks (L : Solver → Prop) : Prop where
  dense : ∃ K : Solver → Nat → Prop, DenseHooks K
  flush : ∀ (s : Solver) (pivot : UInt32), L s → (s.tryToFastEliminate pivot).2.inconsistent = false →
    KAt FKD (s.fastelTried pivot)
  next : ∀ (s : Solver) (pivot : UInt32) (hd : DenseHooks FKD) (hs : KAt FKD (s.fastelTried pivot)), L s →
    (s.tryToFastEliminate pivot).2.inconsistent = false →
    ((s.fastelTried pivot).flushUnitsWhileConnected hd hs).inconsistent = false →
    L ((s.fastelTried pivot).flushUnitsWhileConnected hd hs)
  gather : ∀ (s : Solver), L s → L s.gatherCandidates.2
  resume : ∀ (s : Solver), L s ∨ s.inconsistent = true → ResumeElimPre s.fastelEnd

/-- The certificate at a head of the rounds or of the candidate loop (erased): the invariant of some
  hooks holds. -/
def FLoopOK (s : Solver) : Prop := ∃ L : Solver → Prop, FastelHooks L ∧ L s

/-- The certificate at the end of the rounds (erased): the invariant of some hooks holds, or the
  state is inconsistent. -/
def FEndOK (s : Solver) : Prop := ∃ L : Solver → Prop, FastelHooks L ∧ (L s ∨ s.inconsistent = true)

theorem FLoopOK.dense {s : Solver} (h : FLoopOK s) : DenseHooks FKD := by
  obtain ⟨L, H, -⟩ := h; exact denseHooks_FKD H.dense

theorem FLoopOK.flush {s : Solver} (h : FLoopOK s) (pivot : UInt32)
    (hi : (s.tryToFastEliminate pivot).2.inconsistent = false) : KAt FKD (s.fastelTried pivot) := by
  obtain ⟨L, H, hL⟩ := h; exact H.flush s pivot hL hi

theorem FLoopOK.next {s : Solver} (h : FLoopOK s) (pivot : UInt32) (hd : DenseHooks FKD)
    (hs : KAt FKD (s.fastelTried pivot)) (hi : (s.tryToFastEliminate pivot).2.inconsistent = false)
    (hi2 : ((s.fastelTried pivot).flushUnitsWhileConnected hd hs).inconsistent = false) :
    FLoopOK ((s.fastelTried pivot).flushUnitsWhileConnected hd hs) := by
  obtain ⟨L, H, hL⟩ := h; exact ⟨L, H, H.next s pivot hd hs hL hi hi2⟩

theorem FLoopOK.gather {s : Solver} (h : FLoopOK s) : FLoopOK s.gatherCandidates.2 := by
  obtain ⟨L, H, hL⟩ := h; exact ⟨L, H, H.gather s hL⟩

theorem FLoopOK.fend {s : Solver} (h : FLoopOK s) : FEndOK s := by
  obtain ⟨L, H, hL⟩ := h; exact ⟨L, H, Or.inl hL⟩

theorem FLoopOK.incons {s t : Solver} (h : FLoopOK s) (ht : t.inconsistent = true) : FEndOK t := by
  obtain ⟨L, H, -⟩ := h; exact ⟨L, H, Or.inr ht⟩

theorem FEndOK.resume {s : Solver} (h : FEndOK s) : ResumeElimPre s.fastelEnd := by
  obtain ⟨L, H, hL⟩ := h; exact H.resume s hL

theorem bool_false_of_not {b : Bool} (h : ¬ b = true) : b = false := by cases b <;> simp_all

/-- The candidate loop of a round of `kissat_fast_variable_elimination` (fastel.c) from position
  `i`: whether the elimination is `done` (termination or inconsistency), the number of variables
  eliminated in this round and the state. -/
def fastelCandLoop (cands : Array FastelCandidate) (i eliminated : Nat) (s : Solver) (h : FLoopOK s) :
    Bool × Nat × Solver :=
  if hi : i < cands.size then
    let pivot := cands[i].pivot
    if !s.isActive pivot then fastelCandLoop cands (i + 1) eliminated s h
    else if s.varFlags pivot &&& VarFlags.eliminate == 0 then fastelCandLoop cands (i + 1) eliminated s h
    -- `TERMINATED (fastel_terminated_1)`
    else if s.terminationFlagged then (true, eliminated, s) else
    let r := s.tryToFastEliminate pivot
    let eliminated := if r.1 then eliminated + 1 else eliminated
    if hr : r.2.inconsistent then (true, eliminated, r.2) else
    have hr' : (s.tryToFastEliminate pivot).2.inconsistent = false := bool_false_of_not hr
    let t0 := r.2.setVarFlag pivot VarFlags.eliminate false
    let t := t0.flushUnitsWhileConnected h.dense (h.flush pivot hr')
    if ht : t.inconsistent then (true, eliminated, t)
    else fastelCandLoop cands (i + 1) eliminated t (h.next pivot _ _ hr' (bool_false_of_not ht))
  else (false, eliminated, s)
termination_by cands.size - i

/-- The candidate loop ends on a state with the invariant, which is consistent unless the loop is
  `done`. -/
theorem fastelCandLoop_ok (cands : Array FastelCandidate) (i eliminated : Nat) (s : Solver) (h : FLoopOK s) :
    FEndOK (fastelCandLoop cands i eliminated s h).2.2 ∧
    ((fastelCandLoop cands i eliminated s h).1 = false → FLoopOK (fastelCandLoop cands i eliminated s h).2.2) := by
  rw [fastelCandLoop]
  by_cases hi : i < cands.size
  · rw [dite_eq_left hi]
    dsimp only
    by_cases c1 : (!s.isActive cands[i].pivot) = true
    · rw [ite_eq_left c1]; exact fastelCandLoop_ok cands (i + 1) eliminated s h
    rw [ite_eq_right c1]
    by_cases c2 : (s.varFlags cands[i].pivot &&& VarFlags.eliminate == 0) = true
    · rw [ite_eq_left c2]; exact fastelCandLoop_ok cands (i + 1) eliminated s h
    rw [ite_eq_right c2]
    by_cases c3 : s.terminationFlagged = true
    · rw [ite_eq_left c3]; exact ⟨h.fend, fun e => by cases e⟩
    rw [ite_eq_right c3]
    by_cases c4 : (s.tryToFastEliminate cands[i].pivot).2.inconsistent = true
    · rw [dite_eq_left c4]; exact ⟨h.incons c4, fun e => by cases e⟩
    rw [dite_eq_right c4]
    split
    · rename_i ht; exact ⟨h.incons ht, fun e => by cases e⟩
    · exact fastelCandLoop_ok cands (i + 1) _ _ _
  · rw [dite_eq_right hi]; exact ⟨h.fend, fun _ => h⟩
termination_by cands.size - i

/-- The rounds of `kissat_fast_variable_elimination` (fastel.c) from round `round` on, at most
  `rounds` (`fastelrounds`). A round gathers the candidates, sorted by their score, and tries to
  eliminate them; the rounds end when a round eliminates no variable, on termination or on
  inconsistency. -/
def fastelRounds (rounds round : Nat) (s : Solver) (h : FLoopOK s) : Solver :=
  -- C: `if (round++ >= fastelrounds) break`
  if round ≥ rounds then s else
  let g := s.gatherCandidates
  let cands := g.1
  let s1 := g.2
  have h1 : FLoopOK s1 := h.gather
  let r := fastelCandLoop cands 0 0 s1 h1
  -- `if (!eliminated_this_round) done = true`
  if hd : r.1 || r.2.1 == 0 then r.2.2
  else fastelRounds rounds (round + 1) r.2.2
    ((fastelCandLoop_ok cands 0 0 s1 h1).2 (by simp only [Bool.or_eq_true, not_or] at hd; exact bool_false_of_not hd.1))
termination_by rounds - round

theorem fastelRounds_ok (rounds round : Nat) (s : Solver) (h : FLoopOK s) :
    FEndOK (fastelRounds rounds round s h) := by
  rw [fastelRounds]
  by_cases hr : round ≥ rounds
  · rw [ite_eq_left hr]; exact h.fend
  rw [ite_eq_right hr]
  dsimp only
  split
  · exact (fastelCandLoop_ok _ _ _ _ _).1
  · exact fastelRounds_ok rounds (round + 1) _ _
termination_by rounds - round

/-- The state of `kissat_fast_variable_elimination` (fastel.c) in dense mode before the rounds:
  `kissat_enter_dense_mode (solver, 0)` and `kissat_connect_irredundant_large_clauses`. -/
def fastelStart (s : Solver) : Solver :=
  ({ s.flushLargeWatches with watching := false } : Solver).connectIrredundantLargeClauses

/-- The certificate of `kissat_fast_variable_elimination` (erased), when it runs. -/
abbrev FastelPre (s : Solver) : Prop :=
  s.inconsistent = false → s.options.fastel ≠ 0 → FLoopOK s.fastelStart

/-- Port of `kissat_fast_variable_elimination` (fastel.c).

  DEVIATION: when the arena is exhausted while a resolvent or a strengthened clause is allocated, C
  aborts (`kissat_fatal` in `kissat_allocate_clause`). Here the allocation sets `outOfResources`
  and fast elimination finishes; the solver then stops with `unknown` (`notPorted`), since the
  clauses of an eliminated variable may have been deleted without all their resolvents. -/
def fastVariableElimination (s : Solver) (h : FastelPre s) : Solver :=
  if hi : s.inconsistent then s
  else if hf : s.options.fastel == 0 then s
  else
    have h0 : FLoopOK s.fastelStart := h (bool_false_of_not hi) (by simpa using hf)
    let t := fastelRounds s.options.fastelrounds 0 s.fastelStart h0
    have ht : FEndOK t := fastelRounds_ok _ _ _ _
    let s := t.fastelEnd.resumeSparseModeElim ht.resume
    if s.outOfResources then { s with notPorted := true } else s

end Solver
end LeanKissat
