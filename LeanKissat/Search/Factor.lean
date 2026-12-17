import LeanKissat.Search.Vivify
import LeanKissat.Proofs.Loop

/-!
# Factorization (`factor.c`)

Port of `kissat_factor`, bounded variable addition. A *matrix* of irredundant clauses
`{f_p ∨ Q_k}` (the factors `f_0, …, f_q` times the quotients `Q_0, …, Q_m`) is replaced by the
dividers `{x ∨ f_p}` and the quotients `{¬x ∨ Q_k}` for a fresh extension variable `x`
(`kissat_fresh_literal`, import.c) when this reduces the number of clauses by more than
`bounds.eliminate.additional_clauses`.

The procedure runs in dense mode (`kissat_enter_dense_mode`): the watch lists hold the binary
clauses and one-word occurrences of the irredundant large clauses connected by
`connect_clauses_to_factor`.

The quotient computations (`first_factor`, `next_factor`, `factorize_next`) only change the marks
(`FACTOR`, `QUOTIENT`, `NOUNTED`), the `quotient` bits of the clauses and the statistics: they run on
the scratch state `FW` taken out of the solver, so that the solver itself stays unchanged.
The quotients of `struct factoring` are an array: the `id` of a quotient is its position, and
`prev` and `next` are the neighbours. The candidate heap `schedule` is kept outside the record.

Messages, `REPORT` and `START`/`STOP` are output only and not ported. The statistics
`clauses_factored`, `literals_factored`, `clauses_unfactored`, `literals_unfactored` and `fresh`
are `STATISTIC`s and not kept (see `Core/Macros.lean`).

The loops terminate as follows.
* The scheduling loop of `run_factorization` pops a candidate from the heap in each round. Only
  a successful `apply_factoring` pushes candidates again, and it imports a fresh external
  variable: the measure is the number of external variables left below `EXTERNAL_MAX_VAR`, then the
  size of the heap.
* The loop over `next_factor` and `factorize_next` marks a new factor, a literal at most
  `initial` without the `FACTOR` mark, in each round.
-/

namespace LeanKissat

/-- The mark bits of factorization (factor.c). -/
def FACTOR : UInt8 := 1
def QUOTIENT : UInt8 := 2
def NOUNTED : UInt8 := 4

/-- `struct quotient` (factor.c): the factor and the clauses (watches) of the quotient. `matched`
  holds, for each clause, the position of the matched clause in the previous quotient. -/
structure Quotient where
  factor : Lit
  clauses : Array UInt32
  matched : Array Nat
  deriving Inhabited

/-- `struct factoring` (factor.c) without the candidate heap `schedule`. `score[i]` and `scored[i]`
  are `scores[i].score` and `scores[i].scored`. -/
structure Factoring where
  size : Nat
  allocated : Nat
  initial : Lit
  count : Array UInt32
  score : Array FloatArray
  scored : Array (Array UInt32)
  hops : Nat
  bound : UInt32
  fresh : Array Lit
  counted : Array Lit
  nounted : Array Lit
  qlauses : Array Ref
  limit : UInt64
  quotients : Array Quotient
  deriving Inhabited

/-- The scratch state of the quotient computations: the marks, the arena (the `quotient` bits of
  the clauses) and the statistics (`factor_ticks`). -/
structure FW where
  marks : ByteArray
  arena : Arena
  stats : Counters
  deriving Inhabited

namespace Solver

/-! ### `kissat_fresh_literal` (import.c) -/

/-- The certificate of `kissat_fresh_literal` (erased): the precondition of activating the
  imported literal. -/
abbrev FreshPre (s : Solver) : Prop :=
  s.importLit.size < EXTERNAL_MAX_VAR →
    ActPre (s.importLiteralAux (Int.ofNat s.importLit.size) true).2 ∧
    (IDX (s.importLiteralAux (Int.ofNat s.importLit.size) true).1).toNat <
      (s.importLiteralAux (Int.ofNat s.importLit.size) true).2.vars.toNat

/-- Port of `kissat_fresh_literal` (import.c). The size of the import stack is `importLit.size`.

  DEVIATION: C refuses a fresh variable only when `imported == EXTERNAL_MAX_VAR` and asserts
  `imported <= EXTERNAL_MAX_VAR`. If the input uses the external variable `2^30 - 1`, the import
  stack has size `2^30`: the assertion fails, and the release build imports the extension variable
  `2^30`, outside the legal range; with enough such variables the internal literals no longer fit
  in 31 bits. The port refuses when `imported >= EXTERNAL_MAX_VAR`, which agrees with C on every
  state where C's assertion holds. `INC (fresh)` is a `STATISTIC`. -/
def freshLiteral (s : Solver) (h : FreshPre s) : Lit × Solver :=
  let imported := s.importLit.size
  if hi : imported ≥ EXTERNAL_MAX_VAR then (INVALID_LIT, s) else
  let r := s.importLiteralAux (Int.ofNat imported) true
  (r.1, r.2.activateLiteral r.1 (h (by omega)).1 (h (by omega)).2)

/-! ### Candidates and quotients -/

/-- Port of `update_candidate` (factor.c). -/
def updateCandidate (s : Solver) (cands : Heap) (lit : Lit) : Heap :=
  let size := (s.watchesOf lit).size
  if size > 1 then
    let cands := cands.adjust lit
    let cands := cands.update lit size.toFloat
    if !cands.contains lit then cands.push lit else cands
  else if cands.contains lit then cands.pop lit
  else cands

/-- The `factor` bits of the flags of `idx` (`f->factor`). -/
@[inline] def factorBits (s : Solver) (idx : UInt32) : UInt32 :=
  (s.varFlags idx &&& VarFlags.factorMask) >>> VarFlags.factorShift

/-- The loop of `schedule_factorization` (factor.c) from variable `idx` below `n`. -/
def scheduleLoop (s : Solver) (n idx : Nat) (cands : Heap) : Heap :=
  if idx < n then
    let i := UInt32.ofNat idx
    let cands :=
      if s.isActive i then
        let lit := LIT i
        let cands := if s.factorBits i &&& 1 != 0 then s.updateCandidate cands lit else cands
        if s.factorBits i &&& 2 != 0 then s.updateCandidate cands (NOT lit) else cands
      else cands
    scheduleLoop s n (idx + 1) cands
  else cands
termination_by n - idx

/-- Port of `schedule_factorization` (factor.c). -/
def scheduleFactorization (s : Solver) : Heap := s.scheduleLoop s.vars.toNat 0 {}

/-- Port of `init_factoring` (factor.c). -/
def initFactoring (s : Solver) (limit : UInt64) : Factoring :=
  let lits := 2 * s.vars.toNat
  let hops := if s.options.factorstructural != 0 then s.options.factorhops else 0
  { size := lits, allocated := lits, initial := UInt32.ofNat lits, count := Array.replicate lits 0,
    score := Array.replicate hops ⟨Array.replicate s.vars.toNat (-1.0)⟩,
    scored := Array.replicate hops #[], hops, bound := s.bounds.eliminateAdditionalClauses,
    fresh := #[], counted := #[], nounted := #[], qlauses := #[], limit, quotients := #[] }

end Solver

namespace Factoring

/-- Port of `new_quotient` (factor.c). -/
def newQuotient (f : Factoring) (w : FW) (factor : Lit) : Factoring × FW :=
  ({ f with quotients := f.quotients.push { factor, clauses := #[], matched := #[] } },
    { w with marks := w.marks.set! factor.toNat FACTOR })

/-- The last quotient. -/
@[inline] def lastQ (f : Factoring) : Quotient := f.quotients.back!

/-- `quotient[i].clauses := c` -/
@[inline] def setClauses (f : Factoring) (i : Nat) (c : Array UInt32) : Factoring :=
  { f with quotients := f.quotients.modify i (fun q => { q with clauses := c }) }

/-- Port of `first_factor` (factor.c). In the release build every watch counts a tick: the
  `continue` for binary watches is under `#ifndef NDEBUG`. -/
def firstFactor (s : Solver) (f : Factoring) (w : FW) (factor : Lit) : Nat × Factoring × FW :=
  let (f, w) := f.newQuotient w factor
  let ws := s.watchesOf factor
  let f := f.setClauses (f.quotients.size - 1) ws.data
  let ticks : UInt64 := UInt64.ofNat ws.size
  (ws.size, f, { w with stats := w.stats.add Counters.idx_factor_ticks ticks })

/-- `marks[lit] |= bit` -/
@[inline] def orMark (m : ByteArray) (lit : Lit) (bit : UInt8) : ByteArray :=
  m.set! lit.toNat (m.get! lit.toNat ||| bit)

/-- `marks[lit] &= ~bit` -/
@[inline] def clearMark (m : ByteArray) (lit : Lit) (bit : UInt8) : ByteArray :=
  m.set! lit.toNat (m.get! lit.toNat &&& ~~~bit)

/-- `if (!count[next]) PUSH_STACK (*counted, next); count[next]++;` -/
@[inline] def countNext (f : Factoring) (next : Lit) : Factoring :=
  let counted := if f.count[next.toNat]! == 0 then f.counted.push next else f.counted
  { f with counted, count := f.count.modify next.toNat (· + 1) }

/-- The binary case of `next_factor` (factor.c): the binary watches of `q` from position `j`. -/
def nfBinLoop (s : Solver) (marks : ByteArray) (ws : WVec) (j : Nat) (f : Factoring) : Factoring :=
  if j < ws.size then
    let nw := ws.get! j
    if !watchIsBinary nw then nfBinLoop s marks ws (j + 1) f
    else
      let next := watchLit nw
      -- as in C: `next > initial` (`initial` is `LITS` at the start, so `>=` was probably
      -- intended to skip the literals of the extension variables); a heuristic only
      if next > f.initial then nfBinLoop s marks ws (j + 1) f
      else if marks.get! next.toNat &&& FACTOR != 0 then nfBinLoop s marks ws (j + 1) f
      else if !s.isActive (IDX next) then nfBinLoop s marks ws (j + 1) f
      else nfBinLoop s marks ws (j + 1) (f.countNext next)
  else f
termination_by ws.size - j

/-- The first literal loop over the large clause `c` in `next_factor` and `factorize_next`
  (factor.c): counts the factors (stopping at the second one), marks the other literals `QUOTIENT`
  and selects the one with the fewest watches. Returns the marks, `min_lit` and `factors`. -/
def scanClause (s : Solver) (a : Arena) (c : Ref) (i : Nat) (marks : ByteArray) (minLit : Lit)
    (minSize factors : Nat) : ByteArray × Lit × Nat :=
  if i < (a.size c).toNat then
    let other := a.lit c i
    if marks.get! other.toNat &&& FACTOR != 0 then
      if factors != 0 then (marks, minLit, factors + 1)
      else scanClause s a c (i + 1) marks minLit minSize (factors + 1)
    else
      let marks := orMark marks other QUOTIENT
      let otherSize := (s.watchesOf other).size
      if minLit != INVALID_LIT && minSize ≤ otherSize then
        scanClause s a c (i + 1) marks minLit minSize factors
      else scanClause s a c (i + 1) marks other otherSize factors
  else (marks, minLit, factors)
termination_by (a.size c).toNat - i

/-- `for (all_literals_in_clause (other, c)) marks[other] &= ~bit;` from position `i`. -/
def unmarkClause (a : Arena) (c : Ref) (bit : UInt8) (i : Nat) (marks : ByteArray) : ByteArray :=
  if i < (a.size c).toNat then unmarkClause a c bit (i + 1) (clearMark marks (a.lit c i) bit)
  else marks
termination_by (a.size c).toNat - i

/-- The literal loop over the clause `d` in `next_factor`: the single literal of `d` without the
  `QUOTIENT` mark (`next`), or `none` (`goto CONTINUE_WITH_NEXT_MIN_WATCH`). -/
def nfScanD (a : Arena) (d : Ref) (marks : ByteArray) (i : Nat) (next : Lit) : Option Lit :=
  if i < (a.size d).toNat then
    let other := a.lit d i
    let mark := marks.get! other.toNat
    if mark &&& QUOTIENT != 0 then nfScanD a d marks (i + 1) next
    else if mark &&& FACTOR != 0 then none
    else if mark &&& NOUNTED != 0 then none
    else if next != INVALID_LIT then none
    else nfScanD a d marks (i + 1) other
  else some next
termination_by (a.size d).toNat - i

/-- The loop over the watches of `min_lit` in `next_factor` (factor.c) from position `j`. -/
def nfLargeLoop (s : Solver) (cRef : Ref) (cSize : UInt32) (ws : WVec) (j : Nat) (f : Factoring)
    (w : FW) (ticks : UInt64) : Factoring × FW × UInt64 :=
  if j < ws.size then
    let mw := ws.get! j
    if watchIsBinary mw then nfLargeLoop s cRef cSize ws (j + 1) f w ticks
    else
      let dRef := watchRef mw
      if cRef == dRef then nfLargeLoop s cRef cSize ws (j + 1) f w ticks
      else
        let ticks := ticks + 1
        if w.arena.quotient dRef then nfLargeLoop s cRef cSize ws (j + 1) f w ticks
        else if w.arena.size dRef != cSize then nfLargeLoop s cRef cSize ws (j + 1) f w ticks
        else
          match nfScanD w.arena dRef w.marks 0 INVALID_LIT with
          | none => nfLargeLoop s cRef cSize ws (j + 1) f w ticks
          | some next =>
            -- `assert (next != INVALID_LIT)`: if it failed, `next > initial` skips `d`; as in C
            -- `next > initial` and not `next >= initial` (see `nfBinLoop`)
            if next > f.initial then nfLargeLoop s cRef cSize ws (j + 1) f w ticks
            else if !s.isActive (IDX next) then nfLargeLoop s cRef cSize ws (j + 1) f w ticks
            else
              let w := { w with marks := orMark w.marks next NOUNTED, arena := w.arena.setQuotient dRef true }
              let f := { f with nounted := f.nounted.push next, qlauses := f.qlauses.push dRef }
              nfLargeLoop s cRef cSize ws (j + 1) (f.countNext next) w ticks
  else (f, w, ticks)
termination_by ws.size - j

/-- Clear the `NOUNTED` marks of the literals from position `i` of `nounted`. -/
def clearNountedLoop (nounted : Array Lit) (i : Nat) (marks : ByteArray) : ByteArray :=
  if i < nounted.size then clearNountedLoop nounted (i + 1) (clearMark marks nounted[i]! NOUNTED)
  else marks
termination_by nounted.size - i

/-- Port of `clear_nounted` (factor.c). -/
def clearNounted (f : Factoring) (w : FW) : Factoring × FW :=
  ({ f with nounted := #[] }, { w with marks := clearNountedLoop f.nounted 0 w.marks })

/-- Clear the `quotient` bits of the clauses from position `i` of `qlauses`. -/
def clearQlausesLoop (qlauses : Array Ref) (i : Nat) (a : Arena) : Arena :=
  if i < qlauses.size then clearQlausesLoop qlauses (i + 1) (a.setQuotient qlauses[i]! false)
  else a
termination_by qlauses.size - i

/-- Port of `clear_qlauses` (factor.c). -/
def clearQlauses (f : Factoring) (w : FW) : Factoring × FW :=
  ({ f with qlauses := #[] }, { w with arena := clearQlausesLoop f.qlauses 0 w.arena })

/-- The large case of the clause loop of `next_factor` (factor.c) for the clause `cRef`. -/
def nfLarge (s : Solver) (cRef : Ref) (f : Factoring) (w : FW) (ticks : UInt64) :
    Factoring × FW × UInt64 :=
  let ticks := ticks + 1
  let (marks, minLit, factors) := scanClause s w.arena cRef 0 w.marks INVALID_LIT 0 0
  let w := { w with marks }
  let (f, w, ticks) :=
    if factors == 1 then
      let mws := s.watchesOf minLit
      let ticks := ticks + 1 + cacheLines (UInt64.ofNat mws.size)
      let (f, w, ticks) := nfLargeLoop s cRef (w.arena.size cRef) mws 0 f w ticks
      let (f, w) := clearNounted f w
      (f, w, ticks)
    else (f, w, ticks)
  (f, { w with marks := unmarkClause w.arena cRef QUOTIENT 0 w.marks }, ticks)

/-- The clause loop of `next_factor` (factor.c) over the clauses of the last quotient from
  position `i`. It stops when the ticks limit is exceeded. -/
def nfLoop (s : Solver) (clauses : Array UInt32) (i : Nat) (f : Factoring) (w : FW) (ticks : UInt64) :
    Factoring × FW :=
  if i < clauses.size then
    let qw := clauses[i]!
    let (f, w, ticks) :=
      if watchIsBinary qw then
        let qws := s.watchesOf (watchLit qw)
        let ticks := ticks + 1 + cacheLines (UInt64.ofNat qws.size)
        (nfBinLoop s w.marks qws 0 f, w, ticks)
      else nfLarge s (watchRef qw) f w ticks
    let w := { w with stats := w.stats.add Counters.idx_factor_ticks ticks }
    if w.stats.factor_ticks > f.limit then (f, w)
    else nfLoop s clauses (i + 1) f w 0
  else (f, w)
termination_by clauses.size - i

/-- The first selection loop of `next_factor`: the largest count with the number of ties. -/
def selLoop (f : Factoring) (i : Nat) (nextCount : UInt32) (next : Lit) (ties : Nat) :
    UInt32 × Lit × Nat :=
  if i < f.counted.size then
    let lit := f.counted[i]!
    let litCount := f.count[lit.toNat]!
    if litCount < nextCount then selLoop f (i + 1) nextCount next ties
    else if litCount == nextCount then selLoop f (i + 1) nextCount next (ties + 1)
    else selLoop f (i + 1) litCount lit 1
  else (nextCount, next, ties)
termination_by f.counted.size - i

/-- `res += distinct_paths (...)` over the literals of the clause `c` other than `src` from
  position `i`. -/
def dpClauseLoop (rec : Lit → Factoring → Counters → Float × Factoring × Counters) (a : Arena) (c : Ref)
    (src : Lit) (i : Nat) (res : Float) (f : Factoring) (st : Counters) : Float × Factoring × Counters :=
  if i < (a.size c).toNat then
    let other := a.lit c i
    if other != src then
      let (r, f, st) := rec other f st
      dpClauseLoop rec a c src (i + 1) (res + r) f st
    else dpClauseLoop rec a c src (i + 1) res f st
  else (res, f, st)
termination_by (a.size c).toNat - i

/-- The watch loop of `distinct_paths` (factor.c) for the literal `src` from position `j`. -/
def dpWatchLoop (rec : Lit → Factoring → Counters → Float × Factoring × Counters) (a : Arena) (src : Lit)
    (ws : WVec) (j : Nat) (res : Float) (ticks : UInt64) (f : Factoring) (st : Counters) :
    Float × UInt64 × Factoring × Counters :=
  if j < ws.size then
    let w := ws.get! j
    if watchIsBinary w then
      let (r, f, st) := rec (watchLit w) f st
      dpWatchLoop rec a src ws (j + 1) (res + r) ticks f st
    else
      let (res, f, st) := dpClauseLoop rec a (watchRef w) src 0 res f (st)
      dpWatchLoop rec a src ws (j + 1) res (ticks + 1) f st
  else (res, ticks, f, st)
termination_by ws.size - j

/-- Port of `distinct_paths` (factor.c), by recursion on the hops. -/
def distinctPaths (s : Solver) (a : Arena) (dstIdx : UInt32) : Nat → Lit → Factoring → Counters →
    Float × Factoring × Counters
  | 0, srcLit, f, st => (if IDX srcLit == dstIdx then 1 else 0, f, st)
  | hops + 1, srcLit, f, st =>
    let srcIdx := IDX srcLit
    let res := (f.score[hops]!).get! srcIdx.toNat
    if res ≥ 0 then (res, f, st) else
    let res : Float := if srcIdx == dstIdx then 1 else 0
    let rec_ := distinctPaths s a dstIdx hops
    let ws0 := s.watchesOf srcLit
    let (res, ticks, f, st) := dpWatchLoop rec_ a srcLit ws0 0 res (1 + cacheLines (UInt64.ofNat ws0.size)) f st
    let st := st.add Counters.idx_factor_ticks ticks
    let ws1 := s.watchesOf (srcLit ^^^ 1)
    let (res, ticks, f, st) :=
      dpWatchLoop rec_ a (srcLit ^^^ 1) ws1 0 res (1 + cacheLines (UInt64.ofNat ws1.size)) f st
    let st := st.add Counters.idx_factor_ticks ticks
    let f := { f with
      score := f.score.modify hops (·.set! srcIdx.toNat res),
      scored := f.scored.modify hops (·.push srcIdx) }
    (res, f, st)

/-- Port of `tied_next_factor_score` (factor.c) with `structural_score` and `watches_score`. -/
def tiedScore (s : Solver) (f : Factoring) (w : FW) (lit : Lit) : Float × Factoring × FW :=
  if f.hops != 0 then
    let firstIdx := IDX (f.quotients[0]!).factor
    let (r, f, st) := distinctPaths s w.arena firstIdx f.hops lit f w.stats
    (r, f, { w with stats := st })
  else ((s.watchesOf lit).size.toFloat, f, w)

/-- The tie-breaking loop of `next_factor` (factor.c) from position `i` of `counted` (`counted` and
  `count` do not change in it). -/
def tieLoop (s : Solver) (counted : Array Lit) (count : Array UInt32) (nextCount : UInt32) (i : Nat)
    (nextScore : Float) (next : Lit) (f : Factoring) (w : FW) : Lit × Factoring × FW :=
  if i < counted.size then
    let lit := counted[i]!
    if count[lit.toNat]! != nextCount then tieLoop s counted count nextCount (i + 1) nextScore next f w
    else
      let (litScore, f, w) := tiedScore s f w lit
      if litScore ≤ nextScore then tieLoop s counted count nextCount (i + 1) nextScore next f w
      else tieLoop s counted count nextCount (i + 1) litScore lit f w
  else (next, f, w)
termination_by counted.size - i

/-- Reset `count` on the literals from position `i` of `counted`. -/
def resetCountLoop (counted : Array Lit) (i : Nat) (count : Array UInt32) : Array UInt32 :=
  if i < counted.size then resetCountLoop counted (i + 1) (count.set! counted[i]!.toNat 0)
  else count
termination_by counted.size - i

/-- Port of `next_factor` (factor.c): the next factor (or `INVALID_LIT`) and its count. -/
def nextFactor (s : Solver) (f : Factoring) (w : FW) : Lit × UInt32 × Factoring × FW :=
  let lastClauses := f.lastQ.clauses
  let ticks := 1 + cacheLines (UInt64.ofNat lastClauses.size)
  let (f, w) := nfLoop s lastClauses 0 f w ticks
  let (f, w) := clearQlauses f w
  let (nextCount, next, f, w) :=
    if w.stats.factor_ticks ≤ f.limit then
      let (nextCount, next, ties) := selLoop f 0 0 INVALID_LIT 0
      if nextCount < 2 then (nextCount, INVALID_LIT, f, w)
      else if ties > 1 then
        let (next, f, w) := tieLoop s f.counted f.count nextCount 0 (-1) next f w
        (nextCount, next, f, w)
      else (nextCount, next, f, w)
    else (0, INVALID_LIT, f, w)
  let f := { f with count := resetCountLoop f.counted 0 f.count, counted := #[] }
  (next, nextCount, f, w)

/-- `PUSH_STACK (*next_clauses, watch); PUSH_STACK (*matches, i);` on the last quotient. -/
@[inline] def pushMatch (f : Factoring) (watch : UInt32) (i : Nat) : Factoring :=
  -- The quotients are taken out of `f` first, so that they are updated in place.
  let qs := f.quotients
  let f := { f with quotients := #[] }
  let qs := qs.modify (qs.size - 1)
    (fun q => { q with clauses := q.clauses.push watch, matched := q.matched.push i })
  { f with quotients := qs }

/-- Whether the binary watch of `next` is in the watches `ws` from position `j` (the binary case
  of `factorize_next`). -/
def fnBinFind (ws : WVec) (next : Lit) (j : Nat) : Bool :=
  if j < ws.size then
    let qw := ws.get! j
    if watchIsBinary qw && watchLit qw == next then true else fnBinFind ws next (j + 1)
  else false
termination_by ws.size - j

/-- Whether every literal of `d` from position `i` is marked `QUOTIENT` or is `next` (the literal
  loop over the clause `d` of `factorize_next`). -/
def fnScanD (a : Arena) (d : Ref) (marks : ByteArray) (next : Lit) (i : Nat) : Bool :=
  if i < (a.size d).toNat then
    let other := a.lit d i
    if marks.get! other.toNat &&& QUOTIENT != 0 then fnScanD a d marks next (i + 1)
    else if other != next then false
    else fnScanD a d marks next (i + 1)
  else true
termination_by (a.size d).toNat - i

/-- The loop over the watches of `min_lit` in `factorize_next` (factor.c) from position `j`: the
  first matching clause is added to the new quotient. -/
def fnLargeLoop (cRef : Ref) (cSize : UInt32) (next : Lit) (idx : Nat) (ws : WVec) (j : Nat) (f : Factoring)
    (w : FW) (ticks : UInt64) : Factoring × FW × UInt64 :=
  if j < ws.size then
    let mw := ws.get! j
    if watchIsBinary mw then fnLargeLoop cRef cSize next idx ws (j + 1) f w ticks
    else
      let dRef := watchRef mw
      if cRef == dRef then fnLargeLoop cRef cSize next idx ws (j + 1) f w ticks
      else
        let ticks := ticks + 1
        if w.arena.quotient dRef then fnLargeLoop cRef cSize next idx ws (j + 1) f w ticks
        else if w.arena.size dRef != cSize then fnLargeLoop cRef cSize next idx ws (j + 1) f w ticks
        else if !fnScanD w.arena dRef w.marks next 0 then fnLargeLoop cRef cSize next idx ws (j + 1) f w ticks
        else
          let f := (f.pushMatch mw idx)
          ({ f with qlauses := f.qlauses.push dRef }, { w with arena := w.arena.setQuotient dRef true }, ticks)
  else (f, w, ticks)
termination_by ws.size - j

/-- The large case of the clause loop of `factorize_next` (factor.c) for the clause `cRef` at
  position `idx` of the last quotient. -/
def fnLarge (s : Solver) (next : Lit) (idx : Nat) (cRef : Ref) (f : Factoring) (w : FW) (ticks : UInt64) :
    Factoring × FW × UInt64 :=
  let ticks := ticks + 1
  let (marks, minLit, factors) := scanClause s w.arena cRef 0 w.marks INVALID_LIT 0 0
  let w := { w with marks }
  let (f, w, ticks) :=
    if factors == 1 then
      let mws := s.watchesOf minLit
      let ticks := ticks + 1 + cacheLines (UInt64.ofNat mws.size)
      fnLargeLoop cRef (w.arena.size cRef) next idx mws 0 f w ticks
    else (f, w, ticks)
  (f, { w with marks := unmarkClause w.arena cRef QUOTIENT 0 w.marks }, ticks)

/-- The clause loop of `factorize_next` (factor.c) over the clauses `lastClauses` of the previous
  quotient from position `i`. -/
def fnLoop (s : Solver) (next : Lit) (lastClauses : Array UInt32) (i : Nat) (f : Factoring) (w : FW)
    (ticks : UInt64) : Factoring × FW × UInt64 :=
  if i < lastClauses.size then
    let lw := lastClauses[i]!
    let (f, w, ticks) :=
      if watchIsBinary lw then
        let qws := s.watchesOf (watchLit lw)
        let ticks := ticks + 1 + cacheLines (UInt64.ofNat qws.size)
        (if fnBinFind qws next 0 then f.pushMatch lw i else f, w, ticks)
      else fnLarge s next i (watchRef lw) f w ticks
    fnLoop s next lastClauses (i + 1) f w ticks
  else (f, w, ticks)
termination_by lastClauses.size - i

/-- Port of `factorize_next` (factor.c). -/
def factorizeNext (s : Solver) (next : Lit) (f : Factoring) (w : FW) : Factoring × FW :=
  let lastClauses := f.lastQ.clauses
  let (f, w) := f.newQuotient w next
  let ticks := 1 + cacheLines (UInt64.ofNat lastClauses.size)
  let (f, w, ticks) := fnLoop s next lastClauses 0 f w ticks
  let (f, w) := clearQlauses f w
  (f, { w with stats := w.stats.add Counters.idx_factor_ticks ticks })

/-! ### The quotient loop -/

/-! #### The marks and the counted literals of the quotient computations -/

/-- Two marks with the same size and the same `FACTOR` bits. -/
def FEq (m m' : ByteArray) : Prop := m'.size = m.size ∧ ∀ l, m'.get! l &&& FACTOR = m.get! l &&& FACTOR

theorem FEq.refl (m : ByteArray) : FEq m m := ⟨rfl, fun _ => rfl⟩

theorem FEq.trans {a b c : ByteArray} (h1 : FEq a b) (h2 : FEq b c) : FEq a c :=
  ⟨h2.1.trans h1.1, fun l => (h2.2 l).trans (h1.2 l)⟩

theorem u8_or_and_other' (w b c : UInt8) (h : b &&& c = 0) : ((w ||| b) &&& c) = (w &&& c) := by
  bv_k
theorem u8_andnot_and_other' (w b c : UInt8) (h : b &&& c = 0) : ((w &&& ~~~b) &&& c) = (w &&& c) := by
  bv_k

theorem orMark_feq (m : ByteArray) (lit : Lit) (bit : UInt8) (hb : bit &&& FACTOR = 0) :
    FEq m (orMark m lit bit) := by
  refine ⟨by simp [orMark], fun l => ?_⟩
  unfold orMark; rw [ByteArray.get!_set!]; split
  · rename_i h; obtain ⟨rfl, -⟩ := h; exact u8_or_and_other' _ _ _ hb
  · rfl

theorem clearMark_feq (m : ByteArray) (lit : Lit) (bit : UInt8) (hb : bit &&& FACTOR = 0) :
    FEq m (clearMark m lit bit) := by
  refine ⟨by simp [clearMark], fun l => ?_⟩
  unfold clearMark; rw [ByteArray.get!_set!]; split
  · rename_i h; obtain ⟨rfl, -⟩ := h; exact u8_andnot_and_other' _ _ _ hb

  · rfl

theorem quotient_factor : QUOTIENT &&& FACTOR = 0 := by decide
theorem nounted_factor : NOUNTED &&& FACTOR = 0 := by decide

theorem scanClause_feq (s : Solver) (a : Arena) (c : Ref) (i : Nat) (marks : ByteArray) (minLit : Lit)
    (minSize factors : Nat) : FEq marks (scanClause s a c i marks minLit minSize factors).1 := by
  fun_induction scanClause s a c i marks minLit minSize factors
  all_goals first
    | exact FEq.refl _
    | assumption
    | (rename_i ih; exact (orMark_feq _ _ _ quotient_factor).trans ih)

theorem unmarkClause_feq (a : Arena) (c : Ref) (bit : UInt8) (hb : bit &&& FACTOR = 0) (i : Nat)
    (marks : ByteArray) : FEq marks (unmarkClause a c bit i marks) := by
  fun_induction unmarkClause a c bit i marks with
  | case1 _ _ _ ih => exact (clearMark_feq _ _ _ hb).trans ih
  | case2 => exact FEq.refl _

theorem countNext_mem (f : Factoring) (next x : Lit) (h : x ∈ (f.countNext next).counted) :
    x ∈ f.counted ∨ x = next := by
  unfold countNext at h; dsimp only at h
  split at h
  · rcases Array.mem_push.mp h with h | h
    · exact Or.inl h
    · exact Or.inr h
  · exact Or.inl h

theorem nfBinLoop_ok (s : Solver) (marks : ByteArray) (ws : WVec) (j : Nat) (f : Factoring) (i0 : Lit)
    (P : Lit → Prop)
    (hP : ∀ x, ¬ x > i0 → marks.get! x.toNat &&& FACTOR = 0 → s.isActive (IDX x) = true → P x) :
    f.initial = i0 → (∀ x ∈ f.counted, P x) →
      (nfBinLoop s marks ws j f).initial = i0 ∧ ∀ x ∈ (nfBinLoop s marks ws j f).counted, P x := by
  fun_induction nfBinLoop s marks ws j f with
  | case5 j f hj nw hb next hgt hmark hact ih =>
    intro hi hc
    apply ih (by rw [← hi]; rfl)
    intro x hx
    rcases countNext_mem _ _ _ hx with hx | hx
    · exact hc x hx
    · subst hx; rw [hi] at hgt
      exact hP _ hgt (by simpa using hmark) (by simpa using hact)
  | case6 => intro hi hc; exact ⟨hi, hc⟩
  | _ => intro hi hc; rename_i ih; exact ih hi hc

theorem nfScanD_some (a : Arena) (d : Ref) (marks : ByteArray) (i : Nat) (n0 r : Lit)
    (h : nfScanD a d marks i n0 = some r) : r = n0 ∨ marks.get! r.toNat &&& FACTOR = 0 := by
  fun_induction nfScanD a d marks i n0 with
  | case5 i next _ other mark h1 h2 h3 h4 ih =>
    rcases ih h with e | e
    · right; subst e
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h2
      exact h2
    · exact Or.inr e
  | case6 => cases h; exact Or.inl rfl
  | case1 => rename_i ih; exact ih h
  | _ => cases h

theorem nfLargeLoop_ok (s : Solver) (cRef : Ref) (cSize : UInt32) (ws : WVec) (j : Nat) (f : Factoring)
    (w : FW) (ticks : UInt64) (i0 : Lit) (m0 : ByteArray) (P : Lit → Prop) (hI : INVALID_LIT > i0)
    (hP : ∀ x, ¬ x > i0 → m0.get! x.toNat &&& FACTOR = 0 → s.isActive (IDX x) = true → P x) :
    f.initial = i0 → (∀ x ∈ f.counted, P x) → FEq m0 w.marks →
      (nfLargeLoop s cRef cSize ws j f w ticks).1.initial = i0 ∧
      (∀ x ∈ (nfLargeLoop s cRef cSize ws j f w ticks).1.counted, P x) ∧
      FEq m0 (nfLargeLoop s cRef cSize ws j f w ticks).2.1.marks := by
  fun_induction nfLargeLoop s cRef cSize ws j f w ticks with
  | case8 j f w ticks hj mw hb dRef hc ticks' hq hs next hn hgt hact w' f' ih =>
    intro hi hcnt hm
    apply ih (by rw [← hi]; rfl) _ (hm.trans (orMark_feq _ _ _ nounted_factor))
    intro x hx
    rcases countNext_mem _ _ _ hx with hx | hx
    · exact hcnt x hx
    · subst hx; rw [hi] at hgt
      rcases nfScanD_some _ _ _ _ _ _ hn with e | e
      · rw [e] at hgt; exact absurd hI hgt
      · exact hP _ hgt (by rw [← hm.2]; exact e) (by simpa using hact)
  | case9 => intro hi hc hm; exact ⟨hi, hc, hm⟩
  | _ => intro hi hc hm; rename_i ih; exact ih hi hc hm

theorem clearNountedLoop_feq (nounted : Array Lit) (i : Nat) (marks : ByteArray) :
    FEq marks (clearNountedLoop nounted i marks) := by
  fun_induction clearNountedLoop nounted i marks with
  | case1 _ _ _ ih => exact (clearMark_feq _ _ _ nounted_factor).trans ih
  | case2 => exact FEq.refl _

theorem nfLarge_ok (s : Solver) (cRef : Ref) (f : Factoring) (w : FW) (ticks : UInt64) (i0 : Lit)
    (m0 : ByteArray) (P : Lit → Prop) (hI : INVALID_LIT > i0)
    (hP : ∀ x, ¬ x > i0 → m0.get! x.toNat &&& FACTOR = 0 → s.isActive (IDX x) = true → P x)
    (hi : f.initial = i0) (hc : ∀ x ∈ f.counted, P x) (hm : FEq m0 w.marks) :
    (nfLarge s cRef f w ticks).1.initial = i0 ∧ (∀ x ∈ (nfLarge s cRef f w ticks).1.counted, P x) ∧
      FEq m0 (nfLarge s cRef f w ticks).2.1.marks := by
  unfold nfLarge
  dsimp only
  have h1 := hm.trans (scanClause_feq s w.arena cRef 0 w.marks INVALID_LIT 0 0)
  generalize scanClause s w.arena cRef 0 w.marks INVALID_LIT 0 0 = R at h1 ⊢
  obtain ⟨marks, minLit, factors⟩ := R
  dsimp only at h1 ⊢
  split
  · have h2 := nfLargeLoop_ok s cRef (w.arena.size cRef) (s.watchesOf minLit) 0 f { w with marks }
      (ticks + 1 + 1 + cacheLines (UInt64.ofNat (s.watchesOf minLit).size)) i0 m0 P hI hP hi hc h1
    generalize nfLargeLoop _ _ _ _ _ _ _ _ = R at h2 ⊢
    obtain ⟨f', w', t'⟩ := R
    obtain ⟨a1, a2, a3⟩ := h2
    exact ⟨a1, a2, (a3.trans (clearNountedLoop_feq _ _ _)).trans (unmarkClause_feq _ _ _ quotient_factor _ _)⟩
  · exact ⟨hi, hc, h1.trans (unmarkClause_feq _ _ _ quotient_factor _ _)⟩

theorem nfStep_ok (s : Solver) (qw : UInt32) (f : Factoring) (w : FW) (ticks : UInt64)
    (i0 : Lit) (m0 : ByteArray) (P : Lit → Prop) (hI : INVALID_LIT > i0)
    (hP : ∀ x, ¬ x > i0 → m0.get! x.toNat &&& FACTOR = 0 → s.isActive (IDX x) = true → P x)
    (hi0 : f.initial = i0) (hc : ∀ x ∈ f.counted, P x) (hm : FEq m0 w.marks) :
    let r := (if _h : watchIsBinary qw = true then
      have qws := s.watchesOf (watchLit qw)
      have ticks := ticks + 1 + cacheLines (UInt64.ofNat qws.size)
      (nfBinLoop s w.marks qws 0 f, w, ticks)
    else nfLarge s (watchRef qw) f w ticks)
    r.1.initial = i0 ∧ (∀ x ∈ r.1.counted, P x) ∧ FEq m0 r.2.1.marks := by
  intro r
  unfold r
  split
  · obtain ⟨a, b⟩ := nfBinLoop_ok s w.marks (s.watchesOf (watchLit qw)) 0 f i0 P
      (fun x h1 h2 h3 => hP x h1 (by rw [← hm.2]; exact h2) h3) hi0 hc
    exact ⟨a, b, hm⟩
  · exact nfLarge_ok s (watchRef qw) f w ticks i0 m0 P hI hP hi0 hc hm

theorem nfLoop_ok (s : Solver) (clauses : Array UInt32) (i : Nat) (f : Factoring) (w : FW) (ticks : UInt64)
    (i0 : Lit) (m0 : ByteArray) (P : Lit → Prop) (hI : INVALID_LIT > i0)
    (hP : ∀ x, ¬ x > i0 → m0.get! x.toNat &&& FACTOR = 0 → s.isActive (IDX x) = true → P x) :
    f.initial = i0 → (∀ x ∈ f.counted, P x) → FEq m0 w.marks →
      (nfLoop s clauses i f w ticks).1.initial = i0 ∧ (∀ x ∈ (nfLoop s clauses i f w ticks).1.counted, P x) ∧
      FEq m0 (nfLoop s clauses i f w ticks).2.marks := by
  fun_induction nfLoop s clauses i f w ticks with
  | case1 i f w ticks hi qw R f' w' heq w'' hlim =>
    intro hi0 hc hm
    have h := nfStep_ok s qw f w ticks i0 m0 P hI hP hi0 hc hm
    rw [heq] at h; exact h
  | case2 i f w ticks hi qw R f' w' heq w'' hlim ih =>
    intro hi0 hc hm
    have h := nfStep_ok s qw f w ticks i0 m0 P hI hP hi0 hc hm
    rw [heq] at h; exact ih h.1 h.2.1 h.2.2
  | case3 => intro hi hc hm; exact ⟨hi, hc, hm⟩

theorem getElem!_mem' {α : Type} [Inhabited α] {a : Array α} {i : Nat} (hi : i < a.size) : a[i]! ∈ a := by
  rw [getElem!_pos a i hi]; exact Array.getElem_mem hi

theorem selLoop_mem (f : Factoring) (i : Nat) (nc : UInt32) (next : Lit) (ties : Nat) :
    (selLoop f i nc next ties).2.1 = next ∨ (selLoop f i nc next ties).2.1 ∈ f.counted := by
  fun_induction selLoop f i nc next ties with
  | case3 i nc next ties hi lit lc h1 h2 ih =>
    rcases ih with e | e
    · right; rw [e]; exact getElem!_mem' hi
    · exact Or.inr e
  | case4 => exact Or.inl rfl
  | _ => rename_i ih; exact ih

/-- `initial` and `counted` are unchanged. -/
def IC (f f' : Factoring) : Prop := f'.initial = f.initial ∧ f'.counted = f.counted

theorem IC.trans {a b c : Factoring} (h1 : IC a b) (h2 : IC b c) : IC a c := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem dpClauseLoop_ic (rec : Lit → Factoring → Counters → Float × Factoring × Counters)
    (hrec : ∀ l f st, IC f (rec l f st).2.1) (a : Arena) (c : Ref) (src : Lit) (i : Nat) (res : Float)
    (f : Factoring) (st : Counters) : IC f (dpClauseLoop rec a c src i res f st).2.1 := by
  fun_induction dpClauseLoop rec a c src i res f st with
  | case1 i res f st hi other hne r f' st' heq ih =>
    have h := hrec other f st; rw [heq] at h; exact h.trans ih
  | case2 => rename_i ih; exact ih
  | case3 => exact ⟨rfl, rfl⟩

theorem dpWatchLoop_ic (rec : Lit → Factoring → Counters → Float × Factoring × Counters)
    (hrec : ∀ l f st, IC f (rec l f st).2.1) (a : Arena) (src : Lit) (ws : WVec) (j : Nat) (res : Float)
    (ticks : UInt64) (f : Factoring) (st : Counters) : IC f (dpWatchLoop rec a src ws j res ticks f st).2.2.1 := by
  fun_induction dpWatchLoop rec a src ws j res ticks f st with
  | case1 j res ticks f st hj w hb r f' st' heq ih =>
    have h := hrec (watchLit w) f st; rw [heq] at h; exact h.trans ih
  | case2 j res ticks f st hj w hb r f' st' heq ih =>
    have h := dpClauseLoop_ic rec hrec a (watchRef w) src 0 res f st; rw [heq] at h; exact h.trans ih
  | case3 => exact ⟨rfl, rfl⟩

theorem distinctPaths_ic (s : Solver) (a : Arena) (d : UInt32) :
    ∀ n l (f : Factoring) st, IC f (distinctPaths s a d n l f st).2.1
  | 0, l, f, st => ⟨rfl, rfl⟩
  | n + 1, l, f, st => by
    unfold distinctPaths
    dsimp only
    split
    · exact ⟨rfl, rfl⟩
    · have h1 := dpWatchLoop_ic (distinctPaths s a d n) (distinctPaths_ic s a d n) a l (s.watchesOf l) 0
        (if IDX l == d then 1 else 0) (1 + cacheLines (UInt64.ofNat (s.watchesOf l).size)) f st
      generalize dpWatchLoop _ _ _ _ _ _ _ f st = R at h1 ⊢
      obtain ⟨r, t, f1, st1⟩ := R
      dsimp only at h1 ⊢
      have h2 := dpWatchLoop_ic (distinctPaths s a d n) (distinctPaths_ic s a d n) a (l ^^^ 1) (s.watchesOf (l ^^^ 1)) 0
        r (1 + cacheLines (UInt64.ofNat (s.watchesOf (l ^^^ 1)).size)) f1 (st1.add Counters.idx_factor_ticks t)
      generalize dpWatchLoop _ _ _ _ _ _ _ f1 _ = R at h2 ⊢
      obtain ⟨r2, t2, f2, st2⟩ := R
      exact h1.trans h2

theorem tiedScore_frame (s : Solver) (f : Factoring) (w : FW) (lit : Lit)
    (hd : ∀ (a : Arena) (d : UInt32) n l (f : Factoring) st,
      (distinctPaths s a d n l f st).2.1.initial = f.initial ∧ (distinctPaths s a d n l f st).2.1.counted = f.counted) :
    (tiedScore s f w lit).2.1.initial = f.initial ∧ (tiedScore s f w lit).2.1.counted = f.counted ∧
      (tiedScore s f w lit).2.2.marks = w.marks := by
  unfold tiedScore
  split
  · exact ⟨(hd _ _ _ _ _ _).1, (hd _ _ _ _ _ _).2, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem tieLoop_ok (s : Solver) (counted : Array Lit) (count : Array UInt32) (nc : UInt32) (i : Nat)
    (ns : Float) (next : Lit) (f : Factoring) (w : FW)
    (hd : ∀ (a : Arena) (d : UInt32) n l (f : Factoring) st,
      (distinctPaths s a d n l f st).2.1.initial = f.initial ∧ (distinctPaths s a d n l f st).2.1.counted = f.counted) :
    ((tieLoop s counted count nc i ns next f w).1 = next ∨ (tieLoop s counted count nc i ns next f w).1 ∈ counted) ∧
    (tieLoop s counted count nc i ns next f w).2.1.initial = f.initial ∧
    (tieLoop s counted count nc i ns next f w).2.1.counted = f.counted ∧
    (tieLoop s counted count nc i ns next f w).2.2.marks = w.marks := by
  fun_induction tieLoop s counted count nc i ns next f w with
  | case1 i ns next f w hi lit h ih => exact ih
  | case2 i ns next f w hi lit h ls f' w' heq hle ih =>
    have hf := tiedScore_frame s f w lit hd
    rw [heq] at hf
    obtain ⟨a, b, c, d⟩ := ih
    exact ⟨a, b.trans hf.1, c.trans hf.2.1, d.trans hf.2.2⟩
  | case3 i ns next f w hi lit h ls f' w' heq hle ih =>
    have hf := tiedScore_frame s f w lit hd
    rw [heq] at hf
    obtain ⟨a, b, c, d⟩ := ih
    refine ⟨?_, b.trans hf.1, c.trans hf.2.1, d.trans hf.2.2⟩
    rcases a with a | a
    · right; rw [a]; exact getElem!_mem' hi
    · exact Or.inr a
  | case4 => exact ⟨Or.inl rfl, rfl, rfl, rfl⟩

theorem nextFactor_spec' (s : Solver) (f : Factoring) (w : FW) (hc : f.counted = #[])
    (hI : INVALID_LIT > f.initial) :
    FEq w.marks (nextFactor s f w).2.2.2.marks ∧ (nextFactor s f w).2.2.1.initial = f.initial ∧
    (nextFactor s f w).2.2.1.counted = #[] ∧
    ((nextFactor s f w).1 = INVALID_LIT ∨ (¬ (nextFactor s f w).1 > f.initial ∧
      w.marks.get! (nextFactor s f w).1.toNat &&& FACTOR = 0 ∧ s.isActive (IDX (nextFactor s f w).1) = true)) := by
  have hd := distinctPaths_ic s
  unfold nextFactor
  dsimp only
  have h1 := nfLoop_ok s f.lastQ.clauses 0 f w (1 + cacheLines (UInt64.ofNat f.lastQ.clauses.size)) f.initial
    w.marks (fun x => ¬ x > f.initial ∧ w.marks.get! x.toNat &&& FACTOR = 0 ∧ s.isActive (IDX x) = true) hI
    (fun x a b c => ⟨a, b, c⟩) rfl (by rw [hc]; simp) (FEq.refl _)
  generalize nfLoop _ _ _ _ _ _ = R at h1 ⊢
  obtain ⟨f1, w1⟩ := R
  obtain ⟨i1, c1, m1⟩ := h1
  dsimp only at i1 c1 m1 ⊢
  unfold clearQlauses
  dsimp only
  split
  · have hs := selLoop_mem { f1 with qlauses := #[] } 0 0 INVALID_LIT 0
    generalize selLoop _ _ _ _ _ = S at hs ⊢
    obtain ⟨nc, next, ties⟩ := S
    dsimp only at hs ⊢
    split
    · exact ⟨m1, i1, rfl, Or.inl rfl⟩
    · split
      · have ht := tieLoop_ok s f1.counted f1.count nc 0 (-1) next { f1 with qlauses := #[] }
          { w1 with arena := clearQlausesLoop f1.qlauses 0 w1.arena } hd
        generalize tieLoop _ _ _ _ _ _ _ _ _ = T at ht ⊢
        obtain ⟨next', f3, w3⟩ := T
        obtain ⟨t1, t2, t3, t4⟩ := ht
        dsimp only at t1 t2 t3 t4 ⊢
        refine ⟨by rw [t4]; exact m1, by rw [t2, i1], rfl, ?_⟩
        rcases t1 with e | e
        · subst e
          rcases hs with e | e
          · exact Or.inl e
          · exact Or.inr (c1 _ e)
        · exact Or.inr (c1 _ e)
      · refine ⟨m1, i1, rfl, ?_⟩
        rcases hs with e | e
        · exact Or.inl e
        · exact Or.inr (c1 _ e)
  · exact ⟨m1, i1, rfl, Or.inl rfl⟩

theorem fnLargeLoop_ok (cRef : Ref) (cSize : UInt32) (next : Lit) (idx : Nat) (ws : WVec) (j : Nat)
    (f : Factoring) (w : FW) (ticks : UInt64) :
    IC f (fnLargeLoop cRef cSize next idx ws j f w ticks).1 ∧
      (fnLargeLoop cRef cSize next idx ws j f w ticks).2.1.marks = w.marks := by
  fun_induction fnLargeLoop cRef cSize next idx ws j f w ticks
  all_goals first
    | exact ⟨⟨rfl, rfl⟩, rfl⟩
    | assumption

theorem fnLarge_ok (s : Solver) (next : Lit) (idx : Nat) (cRef : Ref) (f : Factoring) (w : FW) (ticks : UInt64) :
    IC f (fnLarge s next idx cRef f w ticks).1 ∧ FEq w.marks (fnLarge s next idx cRef f w ticks).2.1.marks := by
  unfold fnLarge
  dsimp only
  have h1 := scanClause_feq s w.arena cRef 0 w.marks INVALID_LIT 0 0
  generalize scanClause s w.arena cRef 0 w.marks INVALID_LIT 0 0 = R at h1 ⊢
  obtain ⟨marks, minLit, factors⟩ := R
  dsimp only at h1 ⊢
  split
  · have h2 := fnLargeLoop_ok cRef (w.arena.size cRef) next idx (s.watchesOf minLit) 0 f { w with marks }
      (ticks + 1 + 1 + cacheLines (UInt64.ofNat (s.watchesOf minLit).size))
    generalize fnLargeLoop _ _ _ _ _ _ _ _ _ = R at h2 ⊢
    obtain ⟨f', w', t'⟩ := R
    obtain ⟨a1, a2⟩ := h2
    dsimp only at a2 ⊢
    exact ⟨a1, h1.trans (by rw [← a2]; exact unmarkClause_feq _ _ _ quotient_factor _ _)⟩
  · exact ⟨⟨rfl, rfl⟩, h1.trans (unmarkClause_feq _ _ _ quotient_factor _ _)⟩

theorem fnLoop_ok (s : Solver) (next : Lit) (lc : Array UInt32) (i : Nat) (f : Factoring) (w : FW)
    (ticks : UInt64) : IC f (fnLoop s next lc i f w ticks).1 ∧ FEq w.marks (fnLoop s next lc i f w ticks).2.1.marks := by
  fun_induction fnLoop s next lc i f w ticks with
  | case1 i f w ticks hi lw f' w' t' heq ih =>
    have h : IC f f' ∧ FEq w.marks w'.marks := by
      have : (f', w', t') = _ := heq.symm
      split at this
      · cases this; exact ⟨by split <;> exact ⟨rfl, rfl⟩, FEq.refl _⟩
      · have h := fnLarge_ok s next i (watchRef lw) f w ticks
        rw [← this] at h; exact h
    exact ⟨h.1.trans ih.1, h.2.trans ih.2⟩
  | case2 => exact ⟨⟨rfl, rfl⟩, FEq.refl _⟩

theorem factorizeNext_spec' (s : Solver) (next : Lit) (f : Factoring) (w : FW) :
    (factorizeNext s next f w).2.marks.size = w.marks.size ∧ (factorizeNext s next f w).1.initial = f.initial ∧
    (factorizeNext s next f w).1.counted = f.counted ∧
    (∀ l, l ≠ next.toNat → (factorizeNext s next f w).2.marks.get! l &&& FACTOR = w.marks.get! l &&& FACTOR) ∧
    (next.toNat < w.marks.size → (factorizeNext s next f w).2.marks.get! next.toNat &&& FACTOR ≠ 0) := by
  unfold factorizeNext newQuotient
  dsimp only
  have h := fnLoop_ok s next f.lastQ.clauses 0 { f with quotients := f.quotients.push { factor := next, clauses := #[], matched := #[] } }
    { w with marks := w.marks.set! next.toNat FACTOR } (1 + cacheLines (UInt64.ofNat f.lastQ.clauses.size))
  generalize fnLoop _ _ _ _ _ _ _ = R at h ⊢
  obtain ⟨f', w', t'⟩ := R
  obtain ⟨⟨i1, c1⟩, m1⟩ := h
  unfold clearQlauses
  dsimp only at i1 c1 m1 ⊢
  refine ⟨by rw [m1.1]; simp, i1, c1, fun l hl => ?_, fun hn => ?_⟩
  · rw [m1.2, ByteArray.get!_set!_ne _ _ _ _ (Ne.symm hl)]
  · rw [m1.2, ByteArray.get!_set!_self _ _ _ hn]; decide

theorem lit_le_idx (x : Lit) : x.toNat ≤ 2 * (IDX x).toNat + 1 := by
  unfold IDX
  rw [UInt32.toNat_shiftRight]
  simp only [Nat.shiftRight_eq_div_pow]
  have : (1 : UInt32).toNat % 32 = 1 := rfl
  rw [this]; omega

/-- The number of literals at most `initial` without the `FACTOR` mark. -/
def unfactored (initial : Lit) (marks : ByteArray) : Nat :=
  (List.range (initial.toNat + 1)).countP (fun l => marks.get! l &&& FACTOR == 0)

theorem countP_lt_of_imp {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x → q x) →
    (∃ x ∈ l, p x = false ∧ q x = true) → l.countP p < l.countP q
  | [], _, ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | a :: l, h, ⟨x, hx, hpx, hqx⟩ => by
    simp only [List.countP_cons]
    have hm := List.countP_mono_left (l := l) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rcases List.mem_cons.mp hx with e | e
    · subst e; simp [hpx, hqx]; omega
    · have ih := countP_lt_of_imp (fun y hy => h y (List.mem_cons_of_mem _ hy)) ⟨x, e, hpx, hqx⟩
      have ha := h a List.mem_cons_self
      cases hp : p a <;> cases hq : q a <;> simp_all; omega

theorem unfactored_lt {initial : Lit} {m m' : ByteArray} {next : Lit} (hn : next ≤ initial)
    (h0 : m.get! next.toNat &&& FACTOR = 0) (h1 : m'.get! next.toNat &&& FACTOR ≠ 0)
    (h2 : ∀ l, l ≠ next.toNat → (m.get! l &&& FACTOR ≠ 0 → m'.get! l &&& FACTOR ≠ 0)) :
    unfactored initial m' < unfactored initial m := by
  unfold unfactored
  apply countP_lt_of_imp
  · intro l _ hl
    by_cases e : l = next.toNat
    · subst e; simp at hl; exact absurd hl h1
    · simp only [beq_iff_eq] at hl ⊢
      apply Classical.byContradiction; intro hc
      exact h2 l e hc hl
  · refine ⟨next.toNat, List.mem_range.mpr (by have := UInt32.le_iff_toNat_le.mp hn; omega), ?_, ?_⟩
    · simpa using h1
    · simpa using h0

/-- Active variables have their literals in the marks. -/
abbrev MarksPre (s : Solver) (marks : ByteArray) : Prop :=
  ∀ v : UInt32, s.isActive v = true → 2 * v.toNat + 1 < marks.size

/-- The certificate of the quotient loop (erased): active variables have their literals in the
  marks, no literal is counted (`assert (EMPTY_STACK (*counted))` in `next_factor`) and `initial` is
  a valid literal. -/
structure QPre (s : Solver) (f : Factoring) (marks : ByteArray) : Prop where
  marks : MarksPre s marks
  counted : f.counted = #[]
  initial : INVALID_LIT > f.initial

theorem quotientLoop_pre (s : Solver) (f : Factoring) (w : FW) (h : QPre s f w.marks) :
    QPre s (Factoring.factorizeNext s (Factoring.nextFactor s f w).1 (Factoring.nextFactor s f w).2.2.1
        (Factoring.nextFactor s f w).2.2.2).1
      (Factoring.factorizeNext s (Factoring.nextFactor s f w).1 (Factoring.nextFactor s f w).2.2.1
        (Factoring.nextFactor s f w).2.2.2).2.marks := by
  obtain ⟨n1, n2, n3, -⟩ := nextFactor_spec' s f w h.counted h.initial
  obtain ⟨g1, g2, g3, -, -⟩ := factorizeNext_spec' s (Factoring.nextFactor s f w).1 (Factoring.nextFactor s f w).2.2.1
    (Factoring.nextFactor s f w).2.2.2
  exact ⟨fun v hv => by rw [g1, n1.1]; exact h.marks v hv, by rw [g3, n3], by rw [g2, n2]; exact h.initial⟩

theorem quotientLoop_dec (s : Solver) (f : Factoring) (w : FW) (h : QPre s f w.marks)
    (hn : (Factoring.nextFactor s f w).1 ≠ INVALID_LIT) :
    unfactored (Factoring.factorizeNext s (Factoring.nextFactor s f w).1 (Factoring.nextFactor s f w).2.2.1
        (Factoring.nextFactor s f w).2.2.2).1.initial
      (Factoring.factorizeNext s (Factoring.nextFactor s f w).1 (Factoring.nextFactor s f w).2.2.1
        (Factoring.nextFactor s f w).2.2.2).2.marks < unfactored f.initial w.marks := by
  obtain ⟨n1, n2, -, n4⟩ := nextFactor_spec' s f w h.counted h.initial
  obtain ⟨-, g2, -, g4, g5⟩ := factorizeNext_spec' s (Factoring.nextFactor s f w).1 (Factoring.nextFactor s f w).2.2.1
    (Factoring.nextFactor s f w).2.2.2
  rcases n4 with e | ⟨a, b, c⟩
  · exact absurd e hn
  rw [g2, n2]
  have hlt : (Factoring.nextFactor s f w).1.toNat < w.marks.size := by
    have := h.marks _ c; have := lit_le_idx (Factoring.nextFactor s f w).1; omega
  have hle : (Factoring.nextFactor s f w).1 ≤ f.initial := by
    have := mt UInt32.lt_iff_toNat_lt.mpr a
    exact UInt32.le_iff_toNat_le.mpr (by omega)
  refine unfactored_lt hle b (g5 (by rw [n1.1]; exact hlt)) ?_
  intro l hl hm
  rw [g4 l hl, n1.2 l]; exact hm

/-- The loop of `run_factorization` (factor.c) over `next_factor` and `factorize_next`. -/
def quotientLoop (s : Solver) (f : Factoring) (w : FW) (h : QPre s f w.marks) : Factoring × FW :=
  if _hn : (Factoring.nextFactor s f w).1 == INVALID_LIT then
    ((Factoring.nextFactor s f w).2.2.1, (Factoring.nextFactor s f w).2.2.2)
  -- `assert (next_count > 1); if (next_count < 2) break;`
  else if (Factoring.nextFactor s f w).2.1 < 2 then
    ((Factoring.nextFactor s f w).2.2.1, (Factoring.nextFactor s f w).2.2.2)
  else
    quotientLoop s
      (Factoring.factorizeNext s (Factoring.nextFactor s f w).1 (Factoring.nextFactor s f w).2.2.1
        (Factoring.nextFactor s f w).2.2.2).1
      (Factoring.factorizeNext s (Factoring.nextFactor s f w).1 (Factoring.nextFactor s f w).2.2.1
        (Factoring.nextFactor s f w).2.2.2).2 (quotientLoop_pre s f w h)
termination_by unfactored f.initial w.marks
decreasing_by exact quotientLoop_dec s f w h (by simpa using _hn)

/-- Port of `best_quotient` (factor.c) from position `i`: the best quotient and its reduction. -/
def bestQuotient (f : Factoring) (i : Nat) (factors : Nat) (best : Option Nat) (bestReduction : Nat) :
    Option Nat × Nat :=
  if i < f.quotients.size then
    let quotients := (f.quotients[i]!).clauses.size
    let before := quotients * factors
    let after := quotients + factors
    if before ≤ after then bestQuotient f (i + 1) (factors + 1) best bestReduction
    else
      let delta := before - after
      if best.isNone || bestReduction < delta then bestQuotient f (i + 1) (factors + 1) (some i) delta
      else bestQuotient f (i + 1) (factors + 1) best bestReduction
  else (best, bestReduction)
termination_by f.quotients.size - i

/-- Reset the cached scores of the variables from position `i` of `scored`. -/
def resetScoredLoop (scored : Array UInt32) (i : Nat) (score : FloatArray) : FloatArray :=
  if i < scored.size then resetScoredLoop scored (i + 1) (score.set! scored[scored.size - 1 - i]!.toNat (-1))
  else score
termination_by scored.size - i

/-- Clear the `FACTOR` marks of the factors from quotient `i` on. -/
def clearFactorsLoop (qs : Array Quotient) (i : Nat) (marks : ByteArray) : ByteArray :=
  if i < qs.size then clearFactorsLoop qs (i + 1) (marks.set! (qs[i]!).factor.toNat 0) else marks
termination_by qs.size - i

/-- Port of `release_quotients` (factor.c). -/
def releaseQuotients (f : Factoring) (marks : ByteArray) : Factoring × ByteArray :=
  let marks := clearFactorsLoop f.quotients 0 marks
  let score := (List.range f.hops).foldl
    (fun sc i => sc.modify i (fun a => resetScoredLoop (f.scored[i]!) 0 a)) f.score
  ({ f with quotients := #[], score, scored := f.scored.map (fun _ => #[]) }, marks)

/-! ### Applying a factorization -/

/-- Port of `resize_factoring` (factor.c) for the literal `lit`. -/
def resizeFactoring (f : Factoring) (lit : Lit) (h : 0 < f.allocated) : Factoring :=
  let newSize := lit.toNat + 1
  if newSize > f.allocated then
    let newAllocated := Heap.doubleUntilAbove lit.toNat (2 * f.allocated) (by omega)
    let count := f.count ++ Array.replicate (newAllocated - f.allocated) 0
    let score := f.score.map (fun a => ⟨a.data ++ Array.replicate (newAllocated / 2 - f.allocated / 2) (-1.0)⟩)
    { f with count, score, allocated := newAllocated, size := newSize }
  else { f with size := newSize }

/-- The copying loop of `flush_unmatched_clauses` (factor.c) from position `i` below `n`. -/
def flushLoop (qm : Array Nat) (prevIsFirst : Bool) (n i : Nat) (prev : Quotient) : Quotient :=
  if i < n then
    let j := qm[i]!
    let prev := if !prevIsFirst then { prev with matched := prev.matched.set! i prev.matched[j]! } else prev
    flushLoop qm prevIsFirst n (i + 1) { prev with clauses := prev.clauses.set! i prev.clauses[j]! }
  else prev
termination_by n - i

/-- Port of `flush_unmatched_clauses` (factor.c) for the quotient `p ≥ 1`. -/
def flushUnmatched (f : Factoring) (p : Nat) : Factoring :=
  let q := f.quotients[p]!
  let prev := f.quotients[p - 1]!
  let prevIsFirst := p - 1 == 0
  let n := q.clauses.size
  let prev := flushLoop q.matched prevIsFirst n 0 prev
  let prev := if !prevIsFirst then { prev with matched := prev.matched.shrink n } else prev
  let prev := { prev with clauses := prev.clauses.shrink n }
  { f with quotients := f.quotients.set! (p - 1) prev }

/-- `for (quotient *p = q; p->prev; p = p->prev) flush_unmatched_clauses (solver, p);` -/
def flushAll (f : Factoring) : Nat → Factoring
  | 0 => f
  | p + 1 => flushAll (f.flushUnmatched (p + 1)) p

theorem flushAll_allocated (f : Factoring) : ∀ p, (f.flushAll p).allocated = f.allocated
  | 0 => rfl
  | p + 1 => (flushAll_allocated (f.flushUnmatched (p + 1)) p).trans rfl

end Factoring

namespace Solver

/-- The index of the first watch `needle` in `ws` from position `j` (`ws.size` if there is none:
  C would read beyond the watches). -/
def findWatch (ws : WVec) (needle : UInt32) (j : Nat) : Nat :=
  if j < ws.size then if ws.get! j == needle then j else findWatch ws needle (j + 1) else j
termination_by ws.size - j

theorem findWatch_lt (ws : WVec) (needle : UInt32) :
    ∀ j, (∃ k, j ≤ k ∧ k < ws.size ∧ ws.get! k = needle) → findWatch ws needle j < ws.size := by
  intro j
  fun_induction findWatch ws needle j with
  | case1 j hj _ => intro _; exact hj
  | case2 j hj hne ih =>
    rintro ⟨k, hk, hks, hkv⟩
    refine ih ⟨k, ?_, hks, hkv⟩
    rcases Nat.lt_or_eq_of_le hk with h | h
    · exact h
    · subst h; exact absurd (by simp [hkv]) hne
  | case3 j hj => rintro ⟨k, hk, hks, _⟩; omega

theorem findWatch_lt_of_mem {ws : WVec} {needle : UInt32} (h : needle ∈ ws.data.toList) :
    findWatch ws needle 0 < ws.size := by
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp h
  refine findWatch_lt ws needle 0 ⟨k, Nat.zero_le _, by simpa [WVec.size] using hk, ?_⟩
  show ws.data[k]! = needle
  rw [getElem!_pos ws.data k (by simpa using hk)]
  simpa using e

/-- Port of `eagerly_remove_watch` (factor.c): removes the first watch `needle`, which C asserts to
  be present (erased certificate). -/
def eagerlyRemoveWatch (s : Solver) (lit : Lit) (needle : UInt32)
    (h : needle ∈ (s.watchesOf lit).data.toList) : Solver :=
  let ws := s.watchesOf lit
  s.modifyWatches lit (fun _ => ⟨ws.data.eraseIdx (findWatch ws needle 0) (findWatch_lt_of_mem h)⟩)

theorem eagerlyRemoveWatch_ne (s : Solver) (l l' : Lit) (n : UInt32) (h : n ∈ (s.watchesOf l).data.toList)
    (hne : l' ≠ l) : (s.eagerlyRemoveWatch l n h).watchesOf l' = s.watchesOf l' := by
  show (s.watches.modify l.toNat _)[l'.toNat]! = s.watches[l'.toNat]!
  have hne' : l.toNat ≠ l'.toNat := fun e => hne (UInt32.toNat_inj.mp e).symm
  by_cases hj : l'.toNat < s.watches.size
  · rw [getElem!_pos _ l'.toNat (by simpa using hj), getElem!_pos s.watches l'.toNat hj, Array.getElem_modify]
    simp [hne']
  · rw [getElem!_neg _ l'.toNat (by simpa using hj), getElem!_neg s.watches l'.toNat hj]

/-- The certificate of removing the occurrence `watch` of `c` from the watches of its literals from
  position `i` (erased): the literals are distinct and the watches of each of them still hold the
  occurrence. -/
def RemovePre (c : Ref) (watch : UInt32) (i : Nat) (s : Solver) : Prop :=
  (∀ j k, i ≤ j → j < k → k < (s.arena.size c).toNat → s.arena.lit c j ≠ s.arena.lit c k) ∧
  ∀ j, i ≤ j → j < (s.arena.size c).toNat → watch ∈ (s.watchesOf (s.arena.lit c j)).data.toList

theorem RemovePre.next {c : Ref} {watch : UInt32} {i : Nat} {s : Solver} (h : RemovePre c watch i s)
    (hi : i < (s.arena.size c).toNat) :
    RemovePre c watch (i + 1) (s.eagerlyRemoveWatch (s.arena.lit c i) watch (h.2 i (Nat.le_refl _) hi)) := by
  refine ⟨fun j k hj hjk hk => h.1 j k (by omega) hjk hk, fun j hj hjs => ?_⟩
  show watch ∈ ((s.eagerlyRemoveWatch (s.arena.lit c i) watch _).watchesOf (s.arena.lit c j)).data.toList
  rw [eagerlyRemoveWatch_ne _ _ _ _ _ (h.1 i j (Nat.le_refl _) (by omega) hjs).symm]
  exact h.2 j (by omega) hjs

/-- Port of `add_factored_divider` (factor.c). -/
@[inline] def addFactoredDivider (s : Solver) (factor fresh : Lit) : Solver :=
  s.newBinaryClause fresh factor

/-- `PUSH_STACK (*clause, other)` for the literals of `c` other than `factor` from position `i`. -/
def quotientLits (a : Arena) (c : Ref) (factor : Lit) (i : Nat) (clause : U32Vec) : U32Vec :=
  if i < (a.size c).toNat then
    let other := a.lit c i
    quotientLits a c factor (i + 1) (if other == factor then clause else clause.push other)
  else clause
termination_by (a.size c).toNat - i

/-- One clause of `add_factored_quotient` (factor.c). -/
def addFactoredQuotientClause (factor notFresh : Lit) (s : Solver) (watch : UInt32) : Solver :=
  if watchIsBinary watch then s.newBinaryClause notFresh (watchLit watch)
  else
    let clause := quotientLits s.arena (watchRef watch) factor 0 (s.clause.push notFresh)
    let (_, s) := ({ s with clause } : Solver).newIrredundantClause
    { s with clause := s.clause.clear }

/-- Port of `add_factored_quotient` (factor.c). -/
def addFactoredQuotient (s : Solver) (q : Quotient) (notFresh : Lit) : Solver :=
  q.clauses.foldl (addFactoredQuotientClause q.factor notFresh) s

/-- `eagerly_remove_watch` of `watch` from the watches of the literals of `c` from position `i`. -/
def removeLargeLoop (c : Ref) (watch : UInt32) (i : Nat) (s : Solver) (h : RemovePre c watch i s) : Solver :=
  if hi : i < (s.arena.size c).toNat then
    removeLargeLoop c watch (i + 1) (s.eagerlyRemoveWatch (s.arena.lit c i) watch (h.2 i (Nat.le_refl _) hi))
      (h.next hi)
  else s
termination_by (s.arena.size c).toNat - i
decreasing_by
  have : (s.eagerlyRemoveWatch (s.arena.lit c i) watch (h.2 i (Nat.le_refl _) hi)).arena = s.arena := rfl
  rw [this]; omega

/-- The certificate of one clause of `delete_unfactored` (factor.c) (erased): the watches to remove
  are present, as C asserts in `eagerly_remove_watch`. -/
def DelPre (factor : Lit) (s : Solver) (watch : UInt32) : Prop :=
  (watchIsBinary watch = true → watchLit watch ≠ factor ∧
    binaryWatch factor ∈ (s.watchesOf (watchLit watch)).data.toList ∧
    binaryWatch (watchLit watch) ∈ (s.watchesOf factor).data.toList) ∧
  (watchIsBinary watch = false → RemovePre (watchRef watch) watch 0 s)

/-- One clause of `delete_unfactored` (factor.c). -/
def deleteUnfactoredClause (factor : Lit) (s : Solver) (watch : UInt32) (h : DelPre factor s watch) : Solver :=
  if hb : watchIsBinary watch then
    let other := watchLit watch
    have hb' := h.1 hb
    let s1 := s.eagerlyRemoveWatch other (binaryWatch factor) hb'.2.1
    let s2 := s1.eagerlyRemoveWatch factor (binaryWatch other)
      (by rw [eagerlyRemoveWatch_ne _ _ _ _ _ hb'.1.symm]; exact hb'.2.2)
    s2.deleteBinary factor other
  else (removeLargeLoop (watchRef watch) watch 0 s (h.2 (by simpa using hb))).markClauseAsGarbage (watchRef watch)

/-- The hooks of the deletion loops of `apply_factoring` (erased): an invariant `K` of the state
  before the clause `i` of the quotient `p`. -/
structure DelHooks (K : Solver → Nat → Nat → Prop) (qs : Array Quotient) : Prop where
  pre : ∀ (t : Solver) (p i : Nat) (hi : i < qs[p]!.clauses.size), K t p i →
    DelPre qs[p]!.factor t (qs[p]!.clauses[i]'hi)
  next : ∀ (t : Solver) (p i : Nat) (hi : i < qs[p]!.clauses.size) (h : DelPre qs[p]!.factor t (qs[p]!.clauses[i]'hi)),
    K t p i → K (deleteUnfactoredClause qs[p]!.factor t (qs[p]!.clauses[i]'hi) h) p (i + 1)
  down : ∀ (t : Solver) (p : Nat), K t (p + 1) qs[p + 1]!.clauses.size → K t p 0

/-- The certificate of the deletion loops (erased): the invariant of some hooks holds. -/
def DelOK (qs : Array Quotient) (s : Solver) (p i : Nat) : Prop :=
  ∃ K, DelHooks K qs ∧ K s p i

theorem DelOK.pre {qs : Array Quotient} {s : Solver} {p i : Nat} (h : DelOK qs s p i)
    (hi : i < qs[p]!.clauses.size) : DelPre qs[p]!.factor s (qs[p]!.clauses[i]'hi) := by
  obtain ⟨K, H, hK⟩ := h; exact H.pre s p i hi hK

theorem DelOK.next {qs : Array Quotient} {s : Solver} {p i : Nat} (h : DelOK qs s p i)
    (hi : i < qs[p]!.clauses.size) :
    DelOK qs (deleteUnfactoredClause qs[p]!.factor s (qs[p]!.clauses[i]'hi) (h.pre hi)) p (i + 1) := by
  obtain ⟨K, H, hK⟩ := h; exact ⟨K, H, H.next s p i hi _ hK⟩

theorem DelOK.down {qs : Array Quotient} {s : Solver} {p : Nat} (h : DelOK qs s (p + 1) qs[p + 1]!.clauses.size) :
    DelOK qs s p 0 := by
  obtain ⟨K, H, hK⟩ := h; exact ⟨K, H, H.down s p hK⟩

/-- The loop of `delete_unfactored` (factor.c) over the clauses of the quotient `p` from position `i`. -/
def deleteLoop (qs : Array Quotient) (p i : Nat) (s : Solver) (h : DelOK qs s p i) : Solver :=
  if hi : i < qs[p]!.clauses.size then
    deleteLoop qs p (i + 1) (deleteUnfactoredClause qs[p]!.factor s (qs[p]!.clauses[i]'hi) (h.pre hi)) (h.next hi)
  else s
termination_by qs[p]!.clauses.size - i

theorem deleteLoop_end (qs : Array Quotient) (p : Nat) :
    ∀ i s (h : DelOK qs s p i), i ≤ qs[p]!.clauses.size → DelOK qs (deleteLoop qs p i s h) p qs[p]!.clauses.size := by
  intro i s h
  induction i, s, h using deleteLoop.induct qs p with
  | case1 i s h hi ih => intro _; rw [deleteLoop, dite_eq_left hi]; exact ih (by omega)
  | case2 i s h hi =>
    intro hle
    rw [deleteLoop, dite_eq_right hi]
    have : i = qs[p]!.clauses.size := by omega
    subst this; exact h

/-- Port of `delete_unfactored` (factor.c) for the quotient `p`. -/
def deleteUnfactored (qs : Array Quotient) (p : Nat) (s : Solver) (h : DelOK qs s p 0) : Solver :=
  deleteLoop qs p 0 s h

/-- `for (quotient *p = q; p; p = p->prev) delete_unfactored (factoring, p);` -/
def deleteDown (qs : Array Quotient) : (p : Nat) → (s : Solver) → DelOK qs s p 0 → Solver
  | 0, s, h => deleteUnfactored qs 0 s h
  | p + 1, s, h => deleteDown qs p (deleteUnfactored qs (p + 1) s h)
      (deleteLoop_end qs (p + 1) 0 s h (Nat.zero_le _)).down

/-- `update_candidate` on the literals of `c` other than `factor` from position `i`. -/
def updateLargeLoop (s : Solver) (c : Ref) (factor : Lit) (i : Nat) (cands : Heap) : Heap :=
  if i < (s.arena.size c).toNat then
    let lit := s.arena.lit c i
    updateLargeLoop s c factor (i + 1) (if lit != factor then s.updateCandidate cands lit else cands)
  else cands
termination_by (s.arena.size c).toNat - i

/-- Port of `update_factored` (factor.c). -/
def updateFactored (s : Solver) (q : Quotient) (cands : Heap) : Heap :=
  let cands := s.updateCandidate cands q.factor
  let cands := s.updateCandidate cands (NOT q.factor)
  q.clauses.foldl (fun cands watch =>
    if watchIsBinary watch then s.updateCandidate cands (watchLit watch)
    else s.updateLargeLoop (watchRef watch) q.factor 0 cands) cands

/-- `for (quotient *p = q; p; p = p->prev)` over the quotients `p, …, 0`. -/
def downFrom {α : Type} (qs : Array Quotient) (g : α → Quotient → α) : Nat → α → α
  | 0, a => g a qs[0]!
  | p + 1, a => downFrom qs g p (g a qs[p + 1]!)

/-- The new clauses of `apply_factoring` (factor.c): the dividers and the factored quotient. -/
def addClauses (s : Solver) (qs : Array Quotient) (q : Nat) (fresh : Lit) : Solver :=
  let s := downFrom qs (fun s p => s.addFactoredDivider p.factor fresh) q s
  s.addFactoredQuotient qs[q]! (NOT fresh)

/-- The certificate of `apply_factoring` (factor.c) for the quotient `q` (erased): the deletion loops
  after the new clauses find the watches they remove. -/
def ApplyPre (s : Solver) (f : Factoring) (q : Nat) : Prop :=
  ∀ (h : FreshPre s) (fresh : Lit) (t : Solver), s.freshLiteral h = (fresh, t) → fresh ≠ INVALID_LIT →
    DelOK (({ f with fresh := f.fresh.push fresh } : Factoring).flushAll q).quotients
      ((INC! t factored).addClauses (({ f with fresh := f.fresh.push fresh } : Factoring).flushAll q).quotients
        q fresh) q 0

/-- Port of `apply_factoring` (factor.c) for the quotient `q`: `false` if no fresh variable is
  left. -/
def applyFactoring (s : Solver) (f : Factoring) (sched : Heap) (q : Nat) (h : FreshPre s)
    (ha : 0 < f.allocated) (hd : ApplyPre s f q) : Bool × Solver × Factoring × Heap :=
  match hr : s.freshLiteral h with
  | (fresh, s1) =>
  if hf : fresh == INVALID_LIT then (false, s1, f, sched) else
  let s := INC! s1 factored
  let f1 := { f with fresh := f.fresh.push fresh }
  let f2 := f1.flushAll q
  let s := deleteDown f2.quotients q (s.addClauses f2.quotients q fresh) (hd h fresh s1 hr (by simpa using hf))
  let sched := downFrom f2.quotients (fun c p => s.updateFactored p c) q sched
  (true, s, f2.resizeFactoring (NOT fresh) (by rw [Factoring.flushAll_allocated]; exact ha), sched)

/-! ### `adjust_scores_and_phases_of_fresh_variables` -/

/-- The front insertion of the variable `idx` into the queue (after `kissat_dequeue_links`). -/
def queueFront (q : Queue) (idx : UInt32) : Queue :=
  let q := if DISCONNECTED q.first then { q with last := idx }
    else { q with prev := q.prev.set! q.first.toNat idx }
  { q with next := q.next.set! idx.toNat q.first, first := idx }

/-- The queue after moving the fresh variables to the front, before the stamps are renumbered. -/
def frontQueue (q : Queue) (fresh : Array Lit) : Queue :=
  let q := fresh.foldl (fun q lit => q.dequeueLinks (IDX lit)) q
  fresh.foldl (fun q lit => queueFront q (IDX lit)) q

/-- The certificate of `adjust_scores_and_phases_of_fresh_variables` (erased): the queue after the
  front insertion is a list. -/
abbrev AdjustPre (s : Solver) (fresh : Array Lit) : Prop :=
  Queue.ChainPre (frontQueue s.queue fresh).next (frontQueue s.queue fresh).first

/-- Port of `adjust_scores_and_phases_of_fresh_variables` (factor.c). -/
def adjustFresh (s : Solver) (fresh : Array Lit) (h : AdjustPre s fresh) : Solver :=
  let scores := fresh.foldr (fun lit sc => sc.update (IDX lit) 0) s.scores
  let q := frontQueue s.queue fresh
  let (stamps, stamp) := Queue.reassignLoop q.next q.stamps q.first 0 h
  { s with scores, queue := { q with stamps, stamp, searchIdx := q.last, searchStamp := stamp } }

/-! ### `connect_clauses_to_factor` -/

/-- The binary watches of the literal `lit` from position `j` counted into `bincount` when
  `lit ≤ other`. -/
def binCountWatches (lit : Lit) (ws : WVec) (j : Nat) (bincount : Array Nat) : Array Nat :=
  if j < ws.size then
    let other := watchLit (ws.get! j)
    let bincount := if lit > other then bincount
      else (bincount.modify lit.toNat (· + 1)).modify other.toNat (· + 1)
    binCountWatches lit ws (j + 1) bincount
  else bincount
termination_by ws.size - j

/-- The binary counts of `connect_clauses_to_factor` (factor.c) over the literals from `lit` below
  `n`. -/
def binCountLoop (s : Solver) (n lit : Nat) (bincount : Array Nat) : Array Nat :=
  if lit < n then
    let l := UInt32.ofNat lit
    let bincount := if !s.isActive (IDX l) then bincount else binCountWatches l (s.watchesOf l) 0 bincount
    binCountLoop s n (lit + 1) bincount
  else bincount
termination_by n - lit

/-- The candidate clause filter of `connect_clauses_to_factor` (factor.c): `none` to skip the
  clause (`continue`), `some false` to stop (`break`), `some true` for a candidate. -/
def factorCandidate (a : Arena) (last : Ref) (sizeLimit : Nat) (c : Ref) : Option Bool :=
  if a.garbage c then none
  else if last != INVALID_REF && c > last then some false
  else if a.redundant c then none
  else if (a.size c).toNat > sizeLimit then none
  else some true

/-- Whether every literal of `c` occurs at least twice (`bincount[lit] + largecount[lit] ≥ 2`). -/
def countsOK (a : Arena) (c : Ref) (bincount largecount : Array Nat) : Bool :=
  (List.range (a.size c).toNat).all (fun i =>
    let lit := a.lit c i
    bincount[lit.toNat]! + largecount[lit.toNat]! ≥ 2)

/-- Count the literals of `c` into `counts`. -/
def countLits (a : Arena) (c : Ref) (counts : Array Nat) : Array Nat :=
  (List.range (a.size c).toNat).foldl (fun counts i => counts.modify (a.lit c i).toNat (· + 1)) counts

/-- The initial large counts of `connect_clauses_to_factor` (factor.c) and the number of
  candidates. -/
def initialLargeCounts (a : Arena) (last : Ref) (sizeLimit : Nat) : List Ref → Array Nat → Nat → Array Nat × Nat
  | [], counts, n => (counts, n)
  | c :: cs, counts, n =>
    match factorCandidate a last sizeLimit c with
    | none => initialLargeCounts a last sizeLimit cs counts n
    | some false => (counts, n)
    | some true => initialLargeCounts a last sizeLimit cs (countLits a c counts) (n + 1)

/-- The large counts of one round of `connect_clauses_to_factor` (factor.c) and the number of
  candidates. -/
def roundLargeCounts (a : Arena) (last : Ref) (sizeLimit : Nat) (bincount largecount : Array Nat) :
    List Ref → Array Nat → Nat → Array Nat × Nat
  | [], counts, n => (counts, n)
  | c :: cs, counts, n =>
    match factorCandidate a last sizeLimit c with
    | none => roundLargeCounts a last sizeLimit bincount largecount cs counts n
    | some false => (counts, n)
    | some true =>
      if countsOK a c bincount largecount then
        roundLargeCounts a last sizeLimit bincount largecount cs (countLits a c counts) (n + 1)
      else roundLargeCounts a last sizeLimit bincount largecount cs counts n

/-- The rounds of `connect_clauses_to_factor` (factor.c) from round `round` up to `rounds`. -/
def candRounds (a : Arena) (last : Ref) (sizeLimit lits : Nat) (refs : List Ref) (bincount : Array Nat)
    (rounds round : Nat) (largecount : Array Nat) (candidates : Nat) : Array Nat :=
  if round ≤ rounds then
    let (newlargecount, newCandidates) :=
      roundLargeCounts a last sizeLimit bincount largecount refs (Array.replicate lits 0) 0
    if candidates == newCandidates then newlargecount
    else candRounds a last sizeLimit lits refs bincount rounds (round + 1) newlargecount newCandidates
  else largecount
termination_by rounds + 1 - round

/-- The connecting loop of `connect_clauses_to_factor` (factor.c). -/
def connectCands (last : Ref) (sizeLimit : Nat) (bincount largecount : Array Nat) : List Ref → Solver → Solver
  | [], s => s
  | c :: cs, s =>
    match factorCandidate s.arena last sizeLimit c with
    | none => connectCands last sizeLimit bincount largecount cs s
    | some false => s
    | some true =>
      if countsOK s.arena c bincount largecount then
        connectCands last sizeLimit bincount largecount cs (s.connectClause c)
      else connectCands last sizeLimit bincount largecount cs s

/-- Port of `connect_clauses_to_factor` (factor.c). -/
def connectClausesToFactor (s : Solver) : Solver :=
  let sizeLimit := s.options.factorsize
  if sizeLimit < 3 then s else
  let last := s.lastIrredundant
  let lits := 2 * s.vars.toNat
  let bincount := s.binCountLoop lits 0 (Array.replicate lits 0)
  let refs := (s.arena.clauseRefsFrom 0).toList
  let (largecount, candidates) := initialLargeCounts s.arena last sizeLimit refs (Array.replicate lits 0) 0
  let largecount := candRounds s.arena last sizeLimit lits refs bincount s.options.factorcandrounds 1
    largecount candidates
  connectCands last sizeLimit bincount largecount refs s

/-! ### The import stack is unchanged by the clause changes of `apply_factoring` -/

theorem markAddedLiteral_imp (s : Solver) (l : Lit) : (s.markAddedLiteral l).importLit = s.importLit := rfl

theorem markRemovedLiteral_imp (s : Solver) (l : Lit) : (s.markRemovedLiteral l).importLit = s.importLit := by
  unfold markRemovedLiteral; dsimp only; split
  · rfl
  · split <;> rfl

theorem foldl_imp {α : Type} (g : Solver → α → Solver) (hg : ∀ s a, (g s a).importLit = s.importLit) :
    ∀ (L : List α) (s : Solver), (L.foldl g s).importLit = s.importLit
  | [], _ => rfl
  | a :: L, s => by rw [List.foldl_cons, foldl_imp g hg L, hg]

theorem afoldl_imp {α : Type} (g : Solver → α → Solver) (hg : ∀ s a, (g s a).importLit = s.importLit)
    (A : Array α) (s : Solver) : (A.foldl g s).importLit = s.importLit := by
  rw [← Array.foldl_toList]; exact foldl_imp g hg _ s

theorem decClause_imp (s : Solver) (r b : Bool) : (s.decClause r b).importLit = s.importLit := by
  unfold decClause; split
  · rfl
  · split <;> rfl

theorem incClause_imp (s : Solver) (o r b : Bool) : (s.incClause o r b).importLit = s.importLit := rfl

theorem newBinaryClauseAux_imp (s : Solver) (o w : Bool) (a b : Lit) :
    (s.newBinaryClauseAux o w a b).importLit = s.importLit := by
  unfold newBinaryClauseAux
  dsimp only
  rw [incClause_imp, markAddedLiteral_imp, markAddedLiteral_imp]
  split <;> rfl

theorem newBinaryClause_imp (s : Solver) (a b : Lit) : (s.newBinaryClause a b).importLit = s.importLit :=
  newBinaryClauseAux_imp s false true a b

theorem connectClause_imp (s : Solver) (ref : Ref) : (s.connectClause ref).importLit = s.importLit := by
  have H := forIn_range_all (β := Solver) (fun _ t => t.importLit = s.importLit) (s.arena.size ref).toNat
    (fun i u => ForInStep.yield (u.connectLiteral (u.arena.lit ref i) ref)) (fun j t _ ht => ⟨_, rfl, ht⟩) s rfl
  unfold connectClause
  exact H

theorem markAddedLiterals_imp (s : Solver) (lits : Array Lit) :
    (s.markAddedLiterals lits).importLit = s.importLit := by
  unfold markAddedLiterals; exact afoldl_imp _ markAddedLiteral_imp _ _

theorem newLargeClause_imp (s : Solver) (o r : Bool) (g : UInt32) (lits : U32Vec) :
    (s.newLargeClause o r g lits).2.importLit = s.importLit := by
  unfold newLargeClause
  dsimp only
  generalize s.arena.allocate r g lits = A
  obtain ⟨res, b⟩ := A
  cases res with
  | none => rfl
  | some res =>
    dsimp only
    have h1 : (if ({ s with arena := b } : Solver).watching then
        ({ s with arena := b } : Solver).watchReference (lits.get! 0) (lits.get! 1) res
        else ({ s with arena := b } : Solver).connectClause res).importLit = s.importLit := by
      split
      · rfl
      · exact connectClause_imp _ _
    generalize (if ({ s with arena := b } : Solver).watching then
        ({ s with arena := b } : Solver).watchReference (lits.get! 0) (lits.get! 1) res
        else ({ s with arena := b } : Solver).connectClause res) = t at h1
    show ((if r then (if t.firstReducible == INVALID_REF then { t with firstReducible := res } else t)
      else { t.markAddedLiterals lits.toArray with lastIrredundant := res }).incClause o r false).importLit = s.importLit
    split
    · split
      · exact h1
      · exact h1
    · exact (markAddedLiterals_imp _ _).trans h1

theorem newIrredundantClause_imp (s : Solver) : (s.newIrredundantClause).2.importLit = s.importLit := by
  unfold newIrredundantClause newClause
  split
  · exact newBinaryClauseAux_imp _ _ _ _ _
  · exact newLargeClause_imp _ _ _ _ _

theorem arena_upd_imp (t : Solver) (A : Arena) : ({ t with arena := A } : Solver).importLit = t.importLit := rfl

theorem markClauseAsGarbage_imp (s : Solver) (r : Ref) : (s.markClauseAsGarbage r).importLit = s.importLit := by
  unfold markClauseAsGarbage
  dsimp only
  have h1 : (if (!s.arena.redundant r) = true then s.markRemovedLiterals (s.arena.lits r) else s).importLit =
      s.importLit := by
    split
    · unfold markRemovedLiterals; exact afoldl_imp _ markRemovedLiteral_imp _ _
    · rfl
  generalize (if (!s.arena.redundant r) = true then s.markRemovedLiterals (s.arena.lits r) else s) = t at h1 ⊢
  rw [arena_upd_imp, decClause_imp]; exact h1

theorem deleteBinary_imp (s : Solver) (a b : Lit) : (s.deleteBinary a b).importLit = s.importLit := by
  unfold deleteBinary; dsimp only
  rw [decClause_imp, markRemovedLiteral_imp, markRemovedLiteral_imp]

theorem eagerlyRemoveWatch_imp (s : Solver) (l : Lit) (n : UInt32) (h : n ∈ (s.watchesOf l).data.toList) :
    (s.eagerlyRemoveWatch l n h).importLit = s.importLit := rfl

theorem removeLargeLoop_imp (c : Ref) (watch : UInt32) (i : Nat) (s : Solver) (h : RemovePre c watch i s) :
    (removeLargeLoop c watch i s h).importLit = s.importLit := by
  fun_induction removeLargeLoop c watch i s h with
  | case1 i s h hi ih => exact ih
  | case2 => rfl

theorem deleteUnfactoredClause_imp (factor : Lit) (s : Solver) (w : UInt32) (h : DelPre factor s w) :
    (deleteUnfactoredClause factor s w h).importLit = s.importLit := by
  unfold deleteUnfactoredClause
  split
  · dsimp only; rw [deleteBinary_imp, eagerlyRemoveWatch_imp, eagerlyRemoveWatch_imp]
  · rw [markClauseAsGarbage_imp, removeLargeLoop_imp]

theorem deleteLoop_imp (qs : Array Quotient) (p i : Nat) (s : Solver) (h : DelOK qs s p i) :
    (deleteLoop qs p i s h).importLit = s.importLit := by
  induction i, s, h using deleteLoop.induct qs p with
  | case1 i s h hi ih => rw [deleteLoop, dite_eq_left hi, ih, deleteUnfactoredClause_imp]
  | case2 i s h hi => rw [deleteLoop, dite_eq_right hi]

theorem deleteDown_imp (qs : Array Quotient) : ∀ p s (h : DelOK qs s p 0),
    (deleteDown qs p s h).importLit = s.importLit
  | 0, s, h => deleteLoop_imp qs 0 0 s h
  | p + 1, s, h => by
    unfold deleteDown; exact (deleteDown_imp qs p _ _).trans (deleteLoop_imp qs (p + 1) 0 s h)

theorem addFactoredQuotientClause_imp (factor nf : Lit) (s : Solver) (w : UInt32) :
    (addFactoredQuotientClause factor nf s w).importLit = s.importLit := by
  unfold addFactoredQuotientClause
  split
  · exact newBinaryClause_imp _ _ _
  · dsimp only
    have h := newIrredundantClause_imp ({ s with clause := quotientLits s.arena (watchRef w) factor 0 (s.clause.push nf) } : Solver)
    generalize ({ s with clause := quotientLits s.arena (watchRef w) factor 0 (s.clause.push nf) } : Solver).newIrredundantClause = R at h ⊢
    obtain ⟨r, t⟩ := R
    exact h

theorem addFactoredQuotient_imp (s : Solver) (q : Quotient) (nf : Lit) :
    (s.addFactoredQuotient q nf).importLit = s.importLit :=
  afoldl_imp _ (addFactoredQuotientClause_imp q.factor nf) _ _

theorem downFrom_imp {qs : Array Quotient} (g : Solver → Quotient → Solver)
    (hg : ∀ s p, (g s p).importLit = s.importLit) : ∀ n s, (downFrom qs g n s).importLit = s.importLit
  | 0, s => hg _ _
  | n + 1, s => by unfold downFrom; rw [downFrom_imp g hg n, hg]

theorem addClauses_imp (s : Solver) (qs : Array Quotient) (q : Nat) (fresh : Lit) :
    (s.addClauses qs q fresh).importLit = s.importLit := by
  unfold addClauses
  dsimp only
  rw [addFactoredQuotient_imp]
  exact downFrom_imp _ (fun s p => newBinaryClause_imp _ _ _) _ _

theorem growU32_size' (a : U32Vec) (n : Nat) (v : UInt32) : (growU32 a n v).size = max a.size n := by
  fun_induction growU32 a n v with
  | case1 a h ih => rw [ih]; simp [U32Vec.size_push]; omega
  | case2 a h => omega

theorem increaseSize_imp (s : Solver) (n : UInt32) : (s.increaseSize n).importLit = s.importLit := by
  unfold increaseSize; dsimp only; split <;> rfl

theorem enlargeVariables_imp (s : Solver) (n : UInt32) : (s.enlargeVariables n).importLit = s.importLit := by
  unfold enlargeVariables
  split
  · rfl
  · dsimp only
    split
    · exact increaseSize_imp _ _
    · rfl

theorem adjustExports_importLit (s : Solver) (e : Nat) (x : Bool) :
    (s.adjustExports e x).importLit = (s.enlargeVariables (s.vars + 1)).importLit.set! e (2 * s.vars) := by
  unfold adjustExports; dsimp only; split <;> rfl

theorem adjustExports_imps (s : Solver) (e : Nat) (x : Bool) :
    (s.adjustExports e x).importLit.size = s.importLit.size := by
  rw [adjustExports_importLit, U32Vec.size_set!, enlargeVariables_imp]

theorem importLiteralAux_imps (s : Solver) (n : Nat) (x : Bool) :
    (s.importLiteralAux (Int.ofNat n) x).2.importLit.size = max s.importLit.size (n + 1) := by
  unfold importLiteralAux
  dsimp only
  have h1 : (s.adjustImports n).importLit.size = max s.importLit.size (n + 1) := by
    unfold adjustImports
    split
    · omega
    · show (growU32 s.importLit (n + 1)).size = _
      rw [growU32_size']
  have hn : (Int.ofNat n).natAbs = n := rfl
  rw [hn]
  generalize s.adjustImports n = t at h1 ⊢
  split
  · exact h1
  · dsimp only
    have h2 : (if t.importBitsAt n &&& ImportBits.imported == 0 then t.adjustExports n x else t).importLit.size =
        max s.importLit.size (n + 1) := by
      split
      · rw [adjustExports_imps]; exact h1
      · exact h1
    generalize (if t.importBitsAt n &&& ImportBits.imported == 0 then t.adjustExports n x else t) = u at h2 ⊢
    exact h2

theorem activateCore_imp (s : Solver) (idx : UInt32) (h : Queue.EnqueuePre (s.queue.detach idx) idx) :
    (s.activateCore idx h).importLit = s.importLit := rfl

theorem activateLiteral_imp (s : Solver) (lit : Lit) (h : ActPre s) (hl : (IDX lit).toNat < s.vars.toNat) :
    (s.activateLiteral lit h hl).importLit = s.importLit := by
  unfold activateLiteral
  dsimp only
  split
  · rfl
  · rw [markAddedLiteral_imp, markRemovedLiteral_imp, activateCore_imp]

/-- Where the port imports a fresh variable, C's assertion `imported <= EXTERNAL_MAX_VAR`
  (`kissat_fresh_literal`) holds, and the import stack grows by one. -/
theorem freshLiteral_imps (s : Solver) (h : FreshPre s) (hf : (s.freshLiteral h).1 ≠ INVALID_LIT) :
    s.importLit.size < EXTERNAL_MAX_VAR ∧ (s.freshLiteral h).2.importLit.size = s.importLit.size + 1 := by
  unfold freshLiteral at hf ⊢
  dsimp only at hf ⊢
  split
  · rename_i hi; rw [dite_eq_left hi] at hf; exact absurd rfl hf
  · rename_i hi
    refine ⟨by omega, ?_⟩
    rw [activateLiteral_imp, importLiteralAux_imps]; omega

/-- Fresh variables never push the import stack beyond `EXTERNAL_MAX_VAR`. -/
theorem freshLiteral_size (s : Solver) (h : FreshPre s) :
    (s.freshLiteral h).2.importLit.size ≤ max s.importLit.size EXTERNAL_MAX_VAR := by
  unfold freshLiteral
  dsimp only
  split
  · exact Nat.le_max_left _ _
  · rename_i hi
    rw [activateLiteral_imp, importLiteralAux_imps]; omega

/-! ### `run_factorization` -/

/-- The certificate of a round of the scheduling loop (erased): the certificate of the quotient
  loop. -/
structure FacRoundPre (s : Solver) (f : Factoring) : Prop where
  marks : Factoring.MarksPre s s.marks
  counted : f.counted = #[]
  initial : INVALID_LIT > f.initial

/-- `f->factor &= ~bit` for the candidate `first`. -/
def clearFactorBit (s : Solver) (first : Lit) : Solver :=
  let bit : UInt32 := if NEGATED first then 2 else 1
  s.setVarFlag (IDX first) (bit <<< VarFlags.factorShift) false

theorem clearFactorBit_isActive (s : Solver) (first : Lit) (v : UInt32) :
    (s.clearFactorBit first).isActive v = s.isActive v := by
  unfold clearFactorBit Solver.isActive Solver.setVarFlag Solver.varFlags
  dsimp only
  rw [U32Vec.get!_set!]
  split
  · rename_i h
    rw [← h.1]
    generalize s.flags.get! (IDX first).toNat = w
    unfold VarFlags.active VarFlags.factorShift
    show ((w &&& ~~~((if NEGATED first then (2 : UInt32) else 1) <<< 5)) &&& 1 != 0) = (w &&& 1 != 0)
    cases NEGATED first
    · show ((w &&& ~~~((1 : UInt32) <<< 5)) &&& 1 != 0) = (w &&& 1 != 0)
      rw [UInt32.and_assoc, show (~~~((1 : UInt32) <<< 5)) &&& 1 = 1 from by decide]
    · show ((w &&& ~~~((2 : UInt32) <<< 5)) &&& 1 != 0) = (w &&& 1 != 0)
      rw [UInt32.and_assoc, show (~~~((2 : UInt32) <<< 5)) &&& 1 = 1 from by decide]
  · rfl

theorem firstFactor_marks (s : Solver) (f : Factoring) (w : FW) (factor : Lit) :
    (f.firstFactor s w factor).2.2.marks.size = w.marks.size := by
  show (w.marks.set! factor.toNat FACTOR).size = _
  simp

/-- The quotients of the candidate `first` in `run_factorization` (factor.c): `first_factor`, the
  loop over `next_factor` and `factorize_next`, and `best_quotient`. The scratch state is taken out
  of the solver and put back. Returns the quotient to apply, if any. -/
def quotients (s : Solver) (f : Factoring) (first : Lit) (h : FacRoundPre s f) :
    Factoring × Solver × Option Nat :=
  let w : FW := ⟨s.marks, s.arena, s.stats⟩
  let s0 : Solver := { s with marks := .empty, arena := {}, stats := Counters.empty }
  let r := f.firstFactor s0 w first
  let (f, w, best) :=
    if r.1 > 1 then
      let (f, w) := r.2.1.quotientLoop s0 r.2.2 ⟨fun v hv => by rw [firstFactor_marks]; exact h.marks v hv,
        h.counted, h.initial⟩
      let (q, reduction) := f.bestQuotient 0 1 none 0
      (f, w, if q.isSome && reduction > f.bound.toNat then q else none)
    else (r.2.1, r.2.2, none)
  (f, { s0 with marks := w.marks, arena := w.arena, stats := w.stats }, best)

theorem applyFactoring_imports (s : Solver) (f : Factoring) (sched : Heap) (q : Nat) (h : FreshPre s)
    (ha : 0 < f.allocated) (hd : ApplyPre s f q) : (s.applyFactoring f sched q h ha hd).1 = true →
      s.importLit.size < EXTERNAL_MAX_VAR ∧
        (s.applyFactoring f sched q h ha hd).2.1.importLit.size = s.importLit.size + 1 := by
  have hf := freshLiteral_imps s h
  unfold applyFactoring
  split
  rename_i fresh s1 hr
  rw [hr] at hf
  dsimp only at hf ⊢
  split
  · intro e; cases e
  · rename_i hne
    intro _
    obtain ⟨a, b⟩ := hf (by simpa using hne)
    refine ⟨a, ?_⟩
    rw [deleteDown_imp, addClauses_imp]; exact b

theorem popMax_size (h : Heap) (hn : h.isEmpty = false) : h.popMax.2.stack.size < h.stack.size := by
  have hne : 0 < h.stack.size := by
    unfold Heap.isEmpty at hn; simp at hn; omega
  rw [Heap.size_popMax h hne]; omega

/-- `release_quotients` on the marks of the solver: the factoring and the solver. -/
def releaseMarks (s : Solver) (f : Factoring) : Factoring × Solver :=
  let marks := s.marks
  let s := { s with marks := .empty }
  let (f, marks) := f.releaseQuotients marks
  (f, { s with marks })

/-- The end of a round without a quotient to apply: `release_quotients`. -/
def noneRound (s : Solver) (f : Factoring) : Solver × Factoring :=
  let r := s.releaseMarks f
  (r.2, r.1)

/-- A round with the quotient `q` to apply: `apply_factoring` and `release_quotients`. Returns whether a
  fresh variable was left. -/
def applyRound (s : Solver) (f : Factoring) (sched : Heap) (q : Nat) (h : FreshPre s) (ha : 0 < f.allocated)
    (hd : ApplyPre s f q) : Bool × Solver × Heap × Factoring :=
  let a := s.applyFactoring f sched q h ha hd
  let r := a.2.1.releaseMarks a.2.2.1
  (a.1, r.2, a.2.2.2, r.1)

/-- The hooks of the scheduling loop (erased): the invariant `J` of the loop gives the certificate
  of a round and is kept by the rounds. -/
structure FacLoopHooks (J : Solver → Heap → Factoring → Prop) : Prop where
  pre : ∀ s sched f, J s sched f → FacRoundPre s f
  pop : ∀ s sched f, J s sched f → sched.isEmpty = false → J s sched.popMax.2 f
  skip : ∀ s sched f, J s sched f → ∀ first, J (s.clearFactorBit first) sched f
  none : ∀ s sched f (h : FacRoundPre s f) first, s.isActive (IDX first) = true → J s sched f →
    J (noneRound (s.quotients f first h).2.1 (s.quotients f first h).1).1 sched
      (noneRound (s.quotients f first h).2.1 (s.quotients f first h).1).2
  fresh : ∀ s sched f (h : FacRoundPre s f) first, s.isActive (IDX first) = true → J s sched f →
    FreshPre (s.quotients f first h).2.1 ∧ 0 < (s.quotients f first h).1.allocated
  del : ∀ s sched f (h : FacRoundPre s f) first q, s.isActive (IDX first) = true → J s sched f →
    (s.quotients f first h).2.2 = some q →
    ApplyPre (s.quotients f first h).2.1 (s.quotients f first h).1 q
  apply : ∀ s sched f (h : FacRoundPre s f) first q (hf : FreshPre (s.quotients f first h).2.1)
    (ha : 0 < (s.quotients f first h).1.allocated) (hd : ApplyPre (s.quotients f first h).2.1 (s.quotients f first h).1 q),
    s.isActive (IDX first) = true → J s sched f → (s.quotients f first h).2.2 = some q →
    J (applyRound (s.quotients f first h).2.1 (s.quotients f first h).1 sched q hf ha hd).2.1
      (applyRound (s.quotients f first h).2.1 (s.quotients f first h).1 sched q hf ha hd).2.2.1
      (applyRound (s.quotients f first h).2.1 (s.quotients f first h).1 sched q hf ha hd).2.2.2

/-- The hooks of factorization (erased). `K` is the invariant at the start of the scheduling loop
  and `J` the invariant of the loop. -/
structure FactorHooks (K : Solver → Prop) (J : Solver → Heap → Factoring → Prop) : Prop where
  loop : FacLoopHooks J
  start : ∀ s limit, K s → J s s.scheduleFactorization (s.initFactoring limit)
  adjust : ∀ s sched f, J s sched f → AdjustPre s f.fresh
  resume : ∀ s sched f (h : AdjustPre s f.fresh), J s sched f → ResumePre (s.adjustFresh f.fresh h) .empty

/-- The certificate of the scheduling loop (erased): the loop invariant of some hooks holds. -/
def LoopOK (s : Solver) (sched : Heap) (f : Factoring) : Prop :=
  ∃ (K : Solver → Prop) (J : Solver → Heap → Factoring → Prop), FactorHooks K J ∧ J s sched f

theorem LoopOK.pre {s : Solver} {sched : Heap} {f : Factoring} (h : LoopOK s sched f) : FacRoundPre s f := by
  obtain ⟨_, _, H, hJ⟩ := h; exact H.loop.pre _ _ _ hJ

theorem LoopOK.pop {s : Solver} {sched : Heap} {f : Factoring} (h : LoopOK s sched f)
    (hs : sched.isEmpty = false) : LoopOK s sched.popMax.2 f := by
  obtain ⟨K, J, H, hJ⟩ := h; exact ⟨K, J, H, H.loop.pop _ _ _ hJ hs⟩

theorem LoopOK.skip {s : Solver} {sched : Heap} {f : Factoring} (h : LoopOK s sched f) (first : Lit) :
    LoopOK (s.clearFactorBit first) sched f := by
  obtain ⟨K, J, H, hJ⟩ := h; exact ⟨K, J, H, H.loop.skip _ _ _ hJ first⟩

theorem LoopOK.none {s : Solver} {sched : Heap} {f : Factoring} (h : LoopOK s sched f)
    (hm : FacRoundPre s f) (first : Lit) (hA : s.isActive (IDX first) = true) :
    LoopOK (noneRound (s.quotients f first hm).2.1 (s.quotients f first hm).1).1 sched
      (noneRound (s.quotients f first hm).2.1 (s.quotients f first hm).1).2 := by
  obtain ⟨K, J, H, hJ⟩ := h; exact ⟨K, J, H, H.loop.none _ _ _ hm first hA hJ⟩

theorem LoopOK.fresh {s : Solver} {sched : Heap} {f : Factoring} (h : LoopOK s sched f)
    (hm : FacRoundPre s f) (first : Lit) (hA : s.isActive (IDX first) = true) :
    FreshPre (s.quotients f first hm).2.1 ∧ 0 < (s.quotients f first hm).1.allocated := by
  obtain ⟨_, _, H, hJ⟩ := h; exact H.loop.fresh _ _ _ hm first hA hJ

theorem LoopOK.del {s : Solver} {sched : Heap} {f : Factoring} (h : LoopOK s sched f)
    (hm : FacRoundPre s f) (first : Lit) (q : Nat) (hA : s.isActive (IDX first) = true)
    (hq : (s.quotients f first hm).2.2 = some q) :
    ApplyPre (s.quotients f first hm).2.1 (s.quotients f first hm).1 q := by
  obtain ⟨_, _, H, hJ⟩ := h; exact H.loop.del _ _ _ hm first q hA hJ hq

theorem LoopOK.apply {s : Solver} {sched : Heap} {f : Factoring} (h : LoopOK s sched f)
    (hm : FacRoundPre s f) (first : Lit) (q : Nat) (hf : FreshPre (s.quotients f first hm).2.1)
    (ha : 0 < (s.quotients f first hm).1.allocated)
    (hd : ApplyPre (s.quotients f first hm).2.1 (s.quotients f first hm).1 q) (hA : s.isActive (IDX first) = true)
    (hq : (s.quotients f first hm).2.2 = some q) :
    LoopOK (applyRound (s.quotients f first hm).2.1 (s.quotients f first hm).1 sched q hf ha hd).2.1
      (applyRound (s.quotients f first hm).2.1 (s.quotients f first hm).1 sched q hf ha hd).2.2.1
      (applyRound (s.quotients f first hm).2.1 (s.quotients f first hm).1 sched q hf ha hd).2.2.2 := by
  obtain ⟨K, J, H, hJ⟩ := h; exact ⟨K, J, H, H.loop.apply _ _ _ hm first q hf ha hd hA hJ hq⟩

theorem LoopOK.adjust {s : Solver} {sched : Heap} {f : Factoring} (h : LoopOK s sched f) :
    AdjustPre s f.fresh := by
  obtain ⟨_, _, H, hJ⟩ := h; exact H.adjust _ _ _ hJ

theorem LoopOK.resume {s : Solver} {sched : Heap} {f : Factoring} (h : LoopOK s sched f)
    (ha : AdjustPre s f.fresh) : ResumePre (s.adjustFresh f.fresh ha) .empty := by
  obtain ⟨_, _, H, hJ⟩ := h; exact H.resume _ _ _ ha hJ

theorem clearFactorBit_imp (s : Solver) (first : Lit) : (s.clearFactorBit first).importLit = s.importLit := rfl

theorem quotients_imp (s : Solver) (f : Factoring) (first : Lit) (h : FacRoundPre s f) :
    (s.quotients f first h).2.1.importLit = s.importLit := by
  unfold quotients
  dsimp only

theorem noneRound_imp (s : Solver) (f : Factoring) : (noneRound s f).1.importLit = s.importLit := rfl

theorem applyRound_imps (s : Solver) (f : Factoring) (sched : Heap) (q : Nat) (h : FreshPre s) (ha : 0 < f.allocated)
    (hd : ApplyPre s f q) (hr : (applyRound s f sched q h ha hd).1 = true) :
    s.importLit.size < EXTERNAL_MAX_VAR ∧ (applyRound s f sched q h ha hd).2.1.importLit.size = s.importLit.size + 1 :=
  applyFactoring_imports s f sched q h ha hd hr

theorem lex_right {a b c : Nat} (h : b < c) : Prod.Lex (· < ·) (· < ·) (a, b) (a, c) := Prod.Lex.right _ h

/-- The scheduling loop of `run_factorization` (factor.c). It ends when the heap is empty, when no
  fresh variable is left (`done`), at the ticks limit or on termination. -/
def runLoop (s : Solver) (sched : Heap) (f : Factoring) (hJ : LoopOK s sched f) : Solver × Heap × Factoring :=
  if hs : sched.isEmpty then (s, sched, f) else
  have hJ' := hJ.pop (by simpa using hs)
  if hA : !s.isActive (IDX sched.popMax.1) then runLoop s sched.popMax.2 f hJ'
  -- the ticks limit and `TERMINATED (factor_terminated_1)`
  else if s.stats.factor_ticks > f.limit then (s, sched.popMax.2, f)
  else if s.terminationFlagged then (s, sched.popMax.2, f)
  else if s.factorBits (IDX sched.popMax.1) &&& (if NEGATED sched.popMax.1 then 2 else 1) == 0 then
    runLoop s sched.popMax.2 f hJ'
  else
    have hJ1 := hJ'.skip sched.popMax.1
    have hP := hJ1.pre
    have hA1 : (s.clearFactorBit sched.popMax.1).isActive (IDX sched.popMax.1) = true := by
      rw [clearFactorBit_isActive]; simpa using hA
    match hq : ((s.clearFactorBit sched.popMax.1).quotients f sched.popMax.1 hP).2.2 with
    | none =>
      runLoop (noneRound ((s.clearFactorBit sched.popMax.1).quotients f sched.popMax.1 hP).2.1
          ((s.clearFactorBit sched.popMax.1).quotients f sched.popMax.1 hP).1).1 sched.popMax.2
        (noneRound ((s.clearFactorBit sched.popMax.1).quotients f sched.popMax.1 hP).2.1
          ((s.clearFactorBit sched.popMax.1).quotients f sched.popMax.1 hP).1).2
        (hJ1.none hP _ hA1)
    | some q =>
      have hf := hJ1.fresh hP sched.popMax.1 hA1
      have hd := hJ1.del hP sched.popMax.1 q hA1 hq
      if ha : (applyRound ((s.clearFactorBit sched.popMax.1).quotients f sched.popMax.1 hP).2.1
          ((s.clearFactorBit sched.popMax.1).quotients f sched.popMax.1 hP).1 sched.popMax.2 q hf.1 hf.2 hd).1 then
        runLoop (applyRound ((s.clearFactorBit sched.popMax.1).quotients f sched.popMax.1 hP).2.1
            ((s.clearFactorBit sched.popMax.1).quotients f sched.popMax.1 hP).1 sched.popMax.2 q hf.1 hf.2 hd).2.1
          (applyRound ((s.clearFactorBit sched.popMax.1).quotients f sched.popMax.1 hP).2.1
            ((s.clearFactorBit sched.popMax.1).quotients f sched.popMax.1 hP).1 sched.popMax.2 q hf.1 hf.2 hd).2.2.1
          (applyRound ((s.clearFactorBit sched.popMax.1).quotients f sched.popMax.1 hP).2.1
            ((s.clearFactorBit sched.popMax.1).quotients f sched.popMax.1 hP).1 sched.popMax.2 q hf.1 hf.2 hd).2.2.2
          (hJ1.apply hP _ q hf.1 hf.2 hd hA1 hq)
      else
        let a := applyRound ((s.clearFactorBit sched.popMax.1).quotients f sched.popMax.1 hP).2.1
          ((s.clearFactorBit sched.popMax.1).quotients f sched.popMax.1 hP).1 sched.popMax.2 q hf.1 hf.2 hd
        (a.2.1, a.2.2.1, a.2.2.2)
termination_by (EXTERNAL_MAX_VAR - s.importLit.size, sched.stack.size)
decreasing_by
  · exact lex_right (popMax_size _ (by simpa using hs))
  · exact lex_right (popMax_size _ (by simpa using hs))
  · rw [noneRound_imp, quotients_imp, clearFactorBit_imp]
    exact lex_right (popMax_size _ (by simpa using hs))
  · obtain ⟨h1, h2⟩ := applyRound_imps _ _ _ _ _ _ _ ha
    rw [quotients_imp, clearFactorBit_imp] at h1 h2
    apply Prod.Lex.left
    rw [h2]; omega

/-- Induction over the scheduling loop: a property kept by the pops, the cleared candidate bits
  and the two kinds of rounds holds at the end. -/
theorem runLoop_rec (P : Solver → Heap → Factoring → Prop)
    (pop : ∀ s sched f, LoopOK s sched f → sched.isEmpty = false → P s sched f → P s sched.popMax.2 f)
    (skip : ∀ s sched f first, LoopOK s sched f → P s sched f → P (s.clearFactorBit first) sched f)
    (none : ∀ s sched f (h : FacRoundPre s f) first, s.isActive (IDX first) = true → LoopOK s sched f →
      (s.quotients f first h).2.2 = none →
      P s sched f →
      P (noneRound (s.quotients f first h).2.1 (s.quotients f first h).1).1 sched
        (noneRound (s.quotients f first h).2.1 (s.quotients f first h).1).2)
    (apply : ∀ s sched f (h : FacRoundPre s f) first q (hf : FreshPre (s.quotients f first h).2.1)
      (ha : 0 < (s.quotients f first h).1.allocated)
      (hd : ApplyPre (s.quotients f first h).2.1 (s.quotients f first h).1 q), s.isActive (IDX first) = true →
      LoopOK s sched f → (s.quotients f first h).2.2 = some q → P s sched f →
      P (applyRound (s.quotients f first h).2.1 (s.quotients f first h).1 sched q hf ha hd).2.1
        (applyRound (s.quotients f first h).2.1 (s.quotients f first h).1 sched q hf ha hd).2.2.1
        (applyRound (s.quotients f first h).2.1 (s.quotients f first h).1 sched q hf ha hd).2.2.2)
    (s : Solver) (sched : Heap) (f : Factoring) (hJ : LoopOK s sched f) (hp : P s sched f) :
    P (runLoop s sched f hJ).1 (runLoop s sched f hJ).2.1 (runLoop s sched f hJ).2.2 := by
  induction s, sched, f, hJ using runLoop.induct with
  | case1 s sched f hJ hs => rw [runLoop.eq_1, dite_eq_left hs]; exact hp
  | case2 s sched f hJ hs hJ' ha ih =>
    rw [runLoop.eq_1, dite_eq_right hs]; dsimp only; rw [dite_eq_left ha]
    exact ih (pop _ _ _ hJ (by simpa using hs) hp)
  | case3 s sched f hJ hs hJ' ha ht =>
    rw [runLoop.eq_1, dite_eq_right hs]; dsimp only; rw [dite_eq_right ha, ite_eq_left ht]
    exact pop _ _ _ hJ (by simpa using hs) hp
  | case4 s sched f hJ hs hJ' ha ht hT =>
    rw [runLoop.eq_1, dite_eq_right hs]; dsimp only; rw [dite_eq_right ha, ite_eq_right ht, ite_eq_left hT]
    exact pop _ _ _ hJ (by simpa using hs) hp
  | case5 s sched f hJ hs hJ' ha ht hT hb ih =>
    simp only [dite_eq_ite] at hb
    rw [runLoop.eq_1, dite_eq_right hs]; dsimp only
    rw [dite_eq_right ha, ite_eq_right ht, ite_eq_right hT, ite_eq_left hb]
    exact ih (pop _ _ _ hJ (by simpa using hs) hp)
  | case6 s sched f hJ hs hJ' ha ht hT hb hJ1 hP hA1 hq ih =>
    simp only [dite_eq_ite] at hb
    rw [runLoop.eq_1, dite_eq_right hs]; dsimp only
    rw [dite_eq_right ha, ite_eq_right ht, ite_eq_right hT, ite_eq_right hb]
    split
    · exact ih (none _ _ _ hP _ hA1 hJ1 hq (skip _ _ _ _ hJ' (pop _ _ _ hJ (by simpa using hs) hp)))
    · next q h => rw [hq] at h; cases h
  | case7 s sched f hJ hs hJ' ha ht hT hb hJ1 hP hA1 q hq hf hd hr ih =>
    simp only [dite_eq_ite] at hb
    rw [runLoop.eq_1, dite_eq_right hs]; dsimp only
    rw [dite_eq_right ha, ite_eq_right ht, ite_eq_right hT, ite_eq_right hb]
    split
    · next h => rw [hq] at h; cases h
    · next q' h =>
      rw [hq] at h; cases h; rw [dite_eq_left hr]
      exact ih (apply _ _ _ hP _ q hf.1 hf.2 hd hA1 hJ1 hq (skip _ _ _ _ hJ' (pop _ _ _ hJ (by simpa using hs) hp)))
  | case8 s sched f hJ hs hJ' ha ht hT hb hJ1 hP hA1 q hq hf hd hr =>
    simp only [dite_eq_ite] at hb
    rw [runLoop.eq_1, dite_eq_right hs]; dsimp only
    rw [dite_eq_right ha, ite_eq_right ht, ite_eq_right hT, ite_eq_right hb]
    split
    · next h => rw [hq] at h; cases h
    · next q' h =>
      rw [hq] at h; cases h; rw [dite_eq_right hr]; dsimp only
      exact apply _ _ _ hP _ q hf.1 hf.2 hd hA1 hJ1 hq (skip _ _ _ _ hJ' (pop _ _ _ hJ (by simpa using hs) hp))

theorem runLoop_ok (s : Solver) (sched : Heap) (f : Factoring) (hJ : LoopOK s sched f) :
    LoopOK (runLoop s sched f hJ).1 (runLoop s sched f hJ).2.1 (runLoop s sched f hJ).2.2 :=
  runLoop_rec LoopOK (fun _ _ _ h hs _ => h.pop hs) (fun _ _ _ first h _ => h.skip first)
    (fun _ _ _ hm first hA h _ _ => h.none hm first hA) (fun _ _ _ hm first q hf ha hd hA h hq _ => h.apply hm first q hf ha hd hA hq)
    s sched f hJ hJ

/-- The certificate of `run_factorization` (erased): the start invariant of some hooks holds. -/
def RunOK (s : Solver) : Prop :=
  ∃ (K : Solver → Prop) (J : Solver → Heap → Factoring → Prop), FactorHooks K J ∧ K s

theorem RunOK.start {s : Solver} (h : RunOK s) (limit : UInt64) :
    LoopOK s s.scheduleFactorization (s.initFactoring limit) := by
  obtain ⟨K, J, H, hK⟩ := h; exact ⟨K, J, H, H.start s limit hK⟩

/-- Port of `run_factorization` (factor.c) up to `release_factoring`, with
  `kissat_resume_sparse_mode (solver, false, 0)`: whether the schedule was completed. The quotients
  are released at the end of every round, so `release_factoring` changes no state. -/
def runFactorization (s : Solver) (limit : UInt64) (h : RunOK s) : Bool × Solver :=
  let r := runLoop s s.scheduleFactorization (s.initFactoring limit) (h.start limit)
  have hJ := runLoop_ok s s.scheduleFactorization (s.initFactoring limit) (h.start limit)
  let completed := r.2.1.isEmpty
  let s := r.1.adjustFresh r.2.2.fresh hJ.adjust
  (completed, s.resumeSparseMode .empty (hJ.resume hJ.adjust))

/-- Port of `kissat_factoring` (factor.c). -/
def factoring (s : Solver) : Bool :=
  if s.options.factor == 0 then false
  else if s.active == 0 then false
  else
    let logActive : UInt64 := (Float.log10 s.active.toFloat).toUInt64
    let limit := s.stats.eliminations + UInt64.ofNat s.options.factordelay
    logActive ≤ limit

/-- The state at the start of the scheduling loop: `INC (factorizations)`, dense mode and the
  connected candidate clauses. -/
def factorStart (s : Solver) : Solver :=
  let s := INC! s factorizations
  ({ s.flushLargeWatches with watching := false } : Solver).connectClausesToFactor

/-- The ticks limit of `kissat_factor` (factor.c), after `INC (factorizations)`. -/
def factorLimit (s : Solver) : UInt64 :=
  if s.stats.factorizations > 1 then s.effortLimit s.stats.factor_ticks s.options.factoreffort
  else ((UInt64.ofNat s.options.factoriniticks).toFloat * 1e6).toUInt64 + s.stats.factor_ticks

/-- The certificate of `kissat_factor` (erased), when factorization runs. -/
abbrev FactorPre (s : Solver) : Prop :=
  s.inconsistent = false → s.factoring = true → s.limits.factorMarked < s.stats.literals_factor →
    RunOK s.factorStart

/-- Port of `kissat_factor` (factor.c).

  DEVIATION: when the arena is exhausted while a factored quotient clause is allocated, C aborts
  (`kissat_fatal` in `kissat_allocate_clause`). Here the allocation sets `outOfResources` and
  factorization finishes; the solver then stops with `unknown`, since the clauses of the matrix are
  deleted without their replacement. -/
def factor (s : Solver) (h : FactorPre s) : Solver :=
  if hi : s.inconsistent then s
  else if hf : !s.factoring then s
  else if hm : s.limits.factorMarked ≥ s.stats.literals_factor then s
  else
    let limit := (INC! s factorizations).factorLimit
    let (completed, s) := runFactorization s.factorStart limit
      (h (by simpa using hi) (by simpa using hf) (by simpa using hm))
    if completed then { s with limits := { s.limits with factorMarked := s.stats.literals_factor } } else s

end Solver
end LeanKissat
