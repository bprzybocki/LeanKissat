import LeanKissat.Search.Compact
import LeanKissat.Util.Radix

/-
Garbage collection of the clause arena (`collect.c`). The non-compacting functions
(`compact = false`) are kept separate from the compacting variants (suffix `Map`,
`compact = true`, used together with `compact.c`, see `Compact.lean`).

The non-compacting functions are written as recursive loops (for the proofs). Checked
preconditions (C `assert`s, or facts implied by the C invariants) set `notPorted`
when they fail, so the solver stops with `unknown`.
-/
namespace LeanKissat
namespace Solver

/-- Port of `kissat_reset_last_learned` (internal.c). -/
def resetLastLearned (s : Solver) : Solver :=
  { s with lastLearned := #[INVALID_REF, INVALID_REF, INVALID_REF, INVALID_REF] }

/-- Port of `kissat_map_literal` (inline.h) for `map = false`. -/
@[inline] def mapLiteralNoCompact (lit : Lit) : Lit := lit

/-- Loop of `flush_watched_clauses_by_literal` (collect.c), `compact = false`, over the
  watch list `ws` of `lit` from position `p`; the kept watches are pushed to `out`.

  Deviation: large watches of clauses before `start` are kept even if `lit` is fixed at
  the root level (C drops them). After `kissat_flush_and_mark_reason_clauses` the trail
  holds no root-level literal, so the watch list of a root-level fixed literal is never
  visited again by propagation and the difference is not observable; keeping the
  watches keeps every live large clause watched by its first two literals. -/
def flushLoop (lit : Lit) (litFixed : Value) (start : Ref) (ws : WVec) (s : Solver) (out : WVec)
    (p : Nat) : Solver × WVec :=
  if h : p < ws.size then
    let head := ws[p]
    if watchIsBinary head then
      let other := watchLit head
      if vTrue litFixed || vTrue (s.fixedValue other) then
        flushLoop lit litFixed start ws (if lit < other then s.deleteBinary lit other else s) out (p + 1)
      else
        flushLoop lit litFixed start ws s (out.push (binaryWatch other)) (p + 1)
    else
      let tail := ws.get! (p + 1)
      if watchRef tail < start then
        flushLoop lit litFixed start ws s ((out.push head).push tail) (p + 2)
      else
        flushLoop lit litFixed start ws s out (p + 2)
  else (s, out)
termination_by ws.size - p

/-- Port of `flush_watched_clauses_by_literal` (collect.c), `compact = false`. -/
def flushWatchedClausesByLiteral (s : Solver) (lit : Lit) (start : Ref) : Solver :=
  let r := flushLoop lit (s.fixedValue lit) start (s.watchesOf lit) s WVec.empty 0
  r.1.modifyWatches lit (fun _ => r.2)

/-- Loop of `flush_all_watched_clauses` (collect.c) over the variables `[i, n)`. -/
def flushAllLoop (start : Ref) (n : Nat) (s : Solver) (i : Nat) : Solver :=
  if i < n then
    let lit := LIT (UInt32.ofNat i)
    flushAllLoop start n
      ((s.flushWatchedClausesByLiteral lit start).flushWatchedClausesByLiteral (NOT lit) start) (i + 1)
  else s
termination_by n - i

/-- Port of `flush_all_watched_clauses` (collect.c), `compact = false`. -/
def flushAllWatchedClauses (s : Solver) (start : Ref) : Solver :=
  flushAllLoop start s.vars.toNat s 0

/-- Port of `update_large_reason` (collect.c). -/
def updateLargeReason (s : Solver) (forced : Lit) (dst : Ref) : Solver :=
  let fidx := IDX forced
  let s := if s.reasonIdx fidx != dst then
      { s with asg := { s.asg with aReason := s.asg.aReason.set! fidx.toNat dst } }
    else s
  { s with arena := s.arena.setReason dst false }

/-- Checked precondition of moving the reason of `forced` away from the clause at `old`:
  C asserts `forced != INVALID_LIT` and `!a->binary`, and the reason is `old`. -/
@[inline] def reasonMoves (s : Solver) (forced : Lit) (old : Ref) : Bool :=
  forced != INVALID_LIT && IDX forced < s.vars &&
    !s.isBinaryReason (IDX forced) && s.reasonIdx (IDX forced) == old

/-- `update_large_reason` for a reason clause moved from `old` to `dst` (checked). -/
def updateLargeReasonFrom (s : Solver) (forced : Lit) (old dst : Ref) : Solver :=
  if s.reasonMoves forced old then s.updateLargeReason forced dst else { s with notPorted := true }

/-- Loop of `get_forced` (collect.c). -/
def getForcedLoop (s : Solver) (dst : Ref) (n : Nat) (i : Nat) : Lit :=
  if i < n then
    let lit := s.arena.lit dst i
    if vTrue (s.value lit) then lit else getForcedLoop s dst n (i + 1)
  else INVALID_LIT
termination_by n - i

/-- Port of `get_forced` (collect.c). -/
def getForced (s : Solver) (dst : Ref) : Lit := s.getForcedLoop dst (s.arena.size dst).toNat 0

/-- `update_first_reducible` (collect.c) with `end` given as ward index. -/
def updateFirstReducibleEnd (s : Solver) (endRef : Ref) (first : Option Ref) : Solver :=
  match first with
  | none => { s with firstReducible := INVALID_REF }
  | some r => if r ≥ endRef then { s with firstReducible := INVALID_REF } else { s with firstReducible := r }

/-- `update_last_irredundant` (collect.c) with `end` given as ward index. -/
def updateLastIrredundantEnd (s : Solver) (endRef : Ref) (last : Option Ref) : Solver :=
  match last with
  | none => { s with lastIrredundant := INVALID_REF }
  | some r => if endRef ≤ r then { s with lastIrredundant := INVALID_REF } else { s with lastIrredundant := r }

/-- Copy the header word 0 and set size/searched/shrunken of a clause at `dst`. -/
@[inline] def _root_.LeanKissat.Arena.copyWord0 (a : Arena) (dst src : Ref) : Arena :=
  a.setWord0 dst (a.word0 src)

/-- State of the sparse sweep loop. -/
structure SweepState where
  dst : Ref
  firstRedundant : Option Ref := none
  firstReducible : Option Ref := none
  lastIrredundant : Option Ref

/-- `last_irredundant` update for the clause at `src` that disappears. -/
@[inline] def SweepState.dropLast (st : SweepState) (src first : Ref) : SweepState :=
  if st.lastIrredundant == some src then
    { st with lastIrredundant := if first == 0 then none else some first }
  else st

/-- State of the literal loop of `sparse_sweep_garbage_clauses`. -/
structure SweepLits where
  words : U32Vec
  qpos : Nat
  mfirst : Lit := INVALID_LIT
  msecond : Lit := INVALID_LIT
  forced : Lit := INVALID_LIT
  other : Lit := INVALID_LIT
  nonFalse : Nat := 0

/-- `lit` is false at the root level (C: `value < 0 && !level`). -/
@[inline] def rootF (s : Solver) (x : Lit) : Bool := vFalse (s.value x) && s.level' x == 0
/-- `lit` is true at the root level (C: `value > 0 && !level`). -/
@[inline] def rootT (s : Solver) (x : Lit) : Bool := vTrue (s.value x) && s.level' x == 0

/-- Keep the literal `lit` with value `tmp`, written as `mlit` (body of the literal loop of
  `sparse_sweep_garbage_clauses`; `mlit = kissat_map_literal (solver, lit, compact)`). -/
@[inline] def SweepLits.keep (L : SweepLits) (tmp : Value) (lit mlit : Lit) : SweepLits :=
  let L := if vTrue tmp then
      { L with forced := if L.nonFalse == 0 then lit else INVALID_LIT, nonFalse := L.nonFalse + 1 }
    else if vFalse tmp then { L with other := lit } else L
  let L := if L.mfirst == INVALID_LIT then { L with mfirst := mlit }
    else if L.msecond == INVALID_LIT then { L with msecond := mlit } else L
  { L with words := L.words.set! L.qpos mlit, qpos := L.qpos + 1 }

/-- Literal loop of `sparse_sweep_garbage_clauses` (collect.c): the literals at
  `[srcBase + i, srcBase + n)` that are not false at the root level are copied to `qpos`,
  mapped by `m` (`kissat_map_literal`). Returns `false` at the first root-level true literal
  (the words written so far are kept, as in C). -/
def sweepLits (s : Solver) (m : Lit → Lit) (srcBase n : Nat) (L : SweepLits) (i : Nat) : Bool × SweepLits :=
  if i < n then
    let lit := L.words.get! (srcBase + i)
    let tmp := s.value lit
    if s.rootF lit then sweepLits s m srcBase n L (i + 1)
    else if s.rootT lit then (false, L)
    else sweepLits s m srcBase n (L.keep tmp lit (m lit)) (i + 1)
  else (true, L)
termination_by n - i

/-- A swept clause that became binary (collect.c). -/
def sweepBinary (s : Solver) (dst src : Ref) (L : SweepLits) : Solver :=
  let s := INC! s clauses_binary
  let s := if s.arena.redundant dst then DEC! s clauses_redundant else DEC! s clauses_irredundant
  let s := s.watchBinary L.mfirst L.msecond
  if s.arena.reason dst then
    -- C asserts `other != INVALID_LIT`, `forced != INVALID_LIT` and `!a->binary`
    if s.reasonMoves L.forced src && L.other != INVALID_LIT then
      let fidx := IDX L.forced
      let s := s.setABit fidx ABits.binary true
      { s with asg := { s.asg with aReason := s.asg.aReason.set! fidx.toNat L.other } }
    else { s with notPorted := true }
  else s

/-- A swept clause that stays large (collect.c; it has at least three literals, as C asserts). -/
def sweepLarge (s : Solver) (dst src : Ref) (newSize : Nat) (L : SweepLits) (st : SweepState) :
    Solver × SweepState :=
  let s := { s with arena := ((s.arena.setSize dst (UInt32.ofNat newSize)).setShrunken dst false).setSearched dst 2 }
  let s := if s.arena.reason dst then s.updateLargeReasonFrom L.forced src dst else s
  let nextDst := s.arena.nextClause dst
  let st := if s.arena.redundant dst then
      { st with firstReducible := if st.firstReducible.isNone then some dst else st.firstReducible,
                firstRedundant := if st.firstRedundant.isNone then some dst else st.firstRedundant }
    else { st with lastIrredundant := some dst }
  (s, { st with dst := nextDst })

/-- Sweep the clause at `src` (body of `sparse_sweep_garbage_clauses`). -/
def sweepClause (s : Solver) (m : Lit → Lit) (first : Ref) (st : SweepState) (src : Ref) : Solver × SweepState :=
  if s.arena.garbage src then (s, st.dropLast src first) else
  let oldSize := (s.arena.size src).toNat
  let dst := st.dst
  -- Take the arena out of `s` before writing to it: if `s` kept a reference, every write
  -- below would copy the whole arena.
  let a := s.arena
  let s := { s with arena := default }
  let a := a.copyWord0 dst src
  let r := sweepLits s m (Arena.litPos src 0) oldSize { words := a.words, qpos := Arena.litPos dst 0 } 0
  let L := r.2
  let s := { s with arena := { words := L.words } }
  -- `L.words` is the arena now; drop it from `L` so that later writes do not copy it.
  let L := { L with words := default }
  if !r.1 then
    let s := if s.arena.redundant dst then DEC! s clauses_redundant else DEC! s clauses_irredundant
    (s, st.dropLast src first)
  else
    let newSize := L.qpos - Arena.litPos dst 0
    if newSize == 2 then (s.sweepBinary dst src L, st.dropLast src first)
    else s.sweepLarge dst src newSize L st

/-- Clause loop of `sparse_sweep_garbage_clauses` (collect.c),
  `for (clause *src = begin; src != end; src = next)`. A next clause starting at or below `src` (the
  reference wrapping around) would leave the arena in C. -/
def sweepLoop (s : Solver) (m : Lit → Lit) (first endRef : Ref) (st : SweepState) (src : Ref) :
    Solver × SweepState :=
  if _h : src < endRef then
    -- `next` is computed before the clause is swept (so the arena is not shared)
    let next := s.arena.nextClause src
    let r := s.sweepClause m first st src
    if _hn : src < next then sweepLoop r.1 m first endRef r.2 next else r
  else (s, st)
termination_by endRef.toNat - src.toNat
decreasing_by
  change src < s.arena.nextClause src at _hn
  rw [UInt32.lt_iff_toNat_lt] at _h _hn
  omega

/-- Port of `sparse_sweep_garbage_clauses` (collect.c); the clause literals are mapped by `m`
  (`kissat_map_literal (solver, lit, compact)`: the identity unless compacting; the maps do not
  change during the sweep). Returns the reference from which redundant clauses have to be moved
  to the end (or `INVALID_REF`). -/
def sparseSweepGarbageClauses (s : Solver) (start : Ref) (m : Lit → Lit) : Ref × Solver :=
  let endRef : Ref := UInt32.ofNat s.arena.sizeWards
  let st0 : SweepState :=
    { dst := start,
      lastIrredundant := if start != 0 then
        (if s.lastIrredundant == INVALID_REF then none else some s.lastIrredundant) else none }
  let r := sweepLoop s m start endRef st0 start
  let st := r.2
  let dst := st.dst
  let s := ((r.1.updateFirstReducibleEnd dst st.firstReducible).updateLastIrredundantEnd dst
    st.lastIrredundant).resetLastLearned
  let res :=
    match st.firstRedundant, st.lastIrredundant with
    | some fr, some li => if fr < li then fr else INVALID_REF
    | _, _ => INVALID_REF
  (res, { s with arena := { words := s.arena.words.shrink (4 * dst.toNat) } })

/-- Loop of `copyClauseWords`. -/
def copyWordsLoop (src : U32Vec) (srcBase q n : Nat) (w : U32Vec) (i : Nat) : U32Vec :=
  if i < n then copyWordsLoop src srcBase q n (w.set! (q + i) (src.get! (srcBase + i))) (i + 1) else w
termination_by n - i

/-- Copy the words `[srcBase, srcBase + n)` of `srcWords` to word index `q`. -/
def copyClauseWords (a : Arena) (srcWords : U32Vec) (srcBase q n : Nat) : Arena :=
  { words := copyWordsLoop srcWords srcBase q n a.words 0 }

/-- Copy the clause at ward `p` of `old` to ward `q` and update its reason
  (`get_forced_and_update_large_reason`: a marked clause is the reason of its only true literal). -/
def moveClause (old : U32Vec) (s : Solver) (p q wards : Nat) : Solver :=
  let s := { s with arena := copyClauseWords s.arena old (4 * p) (4 * q) (4 * wards) }
  let qr := UInt32.ofNat q
  if s.arena.reason qr then s.updateLargeReason (s.getForced qr) qr else s

/-- First loop of `move_redundant_clauses_to_the_end` (collect.c), `while (p != end)`: irredundant
  clauses are moved down to `q`, redundant ones collected. -/
def moveIrrLoop (old : U32Vec) (endRef : Nat) (s : Solver) (lastIrr : Option Ref) (reds : Array Nat)
    (p q : Nat) : Solver × Option Ref × Array Nat × Nat :=
  if _h : p < endRef then
    let wards := wardsOfClause (old.get! (4 * p + 2)).toNat
    if (old.get! (4 * p) &&& ClauseHeader.redundantBit) != 0 then
      moveIrrLoop old endRef s lastIrr (reds.push p) (p + wards) q
    else
      moveIrrLoop old endRef (moveClause old s p q wards) (some (UInt32.ofNat q)) reds (p + wards) (q + wards)
  else (s, lastIrr, reds, q)
termination_by endRef - p
decreasing_by all_goals (unfold wardsOfClause; omega)

/-- Second loop of `move_redundant_clauses_to_the_end` (collect.c). -/
def moveRedLoop (old : U32Vec) (s : Solver) (first : Option Ref) (q : Nat) : List Nat → Solver × Option Ref × Nat
  | [] => (s, first, q)
  | r :: rs =>
    let wards := wardsOfClause (old.get! (4 * r + 2)).toNat
    moveRedLoop old (moveClause old s r q wards) (if first.isNone then some (UInt32.ofNat q) else first)
      (q + wards) rs

/-- Port of `move_redundant_clauses_to_the_end` (collect.c). -/
def moveRedundantClausesToTheEnd (s : Solver) (ref : Ref) : Solver :=
  -- INC (moved): METRIC
  let s := s.markReasonClauses ref true
  let endRef := s.arena.sizeWards
  let old := s.arena.words      -- copy of the region (C: malloc'ed buffer)
  let lastIrr := if s.lastIrredundant == INVALID_REF then none else some s.lastIrredundant
  let r1 := moveIrrLoop old endRef s lastIrr #[] ref.toNat ref.toNat
  let r2 := moveRedLoop old r1.1 none r1.2.2.2 r1.2.2.1.toList
  let q := r2.2.2
  ((r2.1.updateFirstReducibleEnd (UInt32.ofNat q) r2.2.1).updateLastIrredundantEnd (UInt32.ofNat q)
    r1.2.1).resetLastLearned

/-- Rewatch the clause at `ref` (body of `rewatch_clauses`). -/
def rewatchClause (s : Solver) (ref : Ref) : Solver :=
  let size := (s.arena.size ref).toNat
  let words := sortLiterals s.asg.values (fun idx => s.asg.aLevel.get! idx.toNat)
    s.arena.words (Arena.litPos ref 0) size
  let s := { s with arena := ({ words := words } : Arena).setSearched ref 2 }
  let l0 := s.arena.lit ref 0
  let l1 := s.arena.lit ref 1
  (s.watchBlocking l0 l1 ref).watchBlocking l1 l0 ref

/-- Port of `rewatch_clauses` (collect.c). -/
def rewatchClauses (s : Solver) (start : Ref) : Solver :=
  (s.arena.clauseRefsFrom start).foldl rewatchClause s

/-! ### Compacting variants (`compact = true`) -/

/-- The loop `while (p != end_watches)` of `flush_watched_clauses_by_literal` (collect.c),
  `compact = true`, over the watch list `ws` of `lit` from position `p`. -/
def fwmLoop (lit : Lit) (litFixed : Value) (start : Ref) (ws : WVec) (p : Nat) (s : Solver) (out : WVec) :
    Solver × WVec :=
  if _h : p < ws.size then
    let head := ws.get! p
    if watchIsBinary head then
      let other := watchLit head
      let otherValue := s.value other
      let otherFixed : Value := if otherValue != 0 && s.level' other == 0 then otherValue else 0
      let mother := s.mapLiteral other
      if vTrue litFixed || vTrue otherFixed || mother == INVALID_LIT then
        fwmLoop lit litFixed start ws (p + 1) (if lit < other then s.deleteBinary lit other else s) out
      else fwmLoop lit litFixed start ws (p + 1) s (out.push (binaryWatch mother))
    else
      let tail := ws.get! (p + 1)
      if litFixed == 0 && watchRef tail < start then
        fwmLoop lit litFixed start ws (p + 2) s ((out.push head).push tail)
      else fwmLoop lit litFixed start ws (p + 2) s out
  else (s, out)
termination_by ws.size - p

/-- Port of `flush_watched_clauses_by_literal` (collect.c), `compact = true`:
  binary watches are mapped and the watch list is moved to `watches[mlit]`. -/
def flushWatchedClausesByLiteralMap (s : Solver) (lit : Lit) (start : Ref) : Solver :=
  let litValue := s.value lit
  let litFixed : Value := if litValue != 0 && s.level' lit == 0 then litValue else 0
  let mlit := s.mapLiteral lit
  let ws := s.watchesOf lit
  let r := fwmLoop lit litFixed start ws 0 (s.modifyWatches lit (fun _ => WVec.empty)) WVec.empty
  if mlit == INVALID_LIT then r.1.modifyWatches lit (fun _ => r.2)
  else if litFixed != 0 then r.1.modifyWatches lit (fun _ => r.2)
  -- `*mlit_watches = *lit_watches; memset (lit_watches, 0, ...)`
  else if mlit < lit then r.1.modifyWatches mlit (fun _ => r.2)
  else r.1.modifyWatches lit (fun _ => r.2)

/-- Port of `flush_all_watched_clauses` (collect.c), `compact = true`. -/
def flushAllWatchedClausesMap (s : Solver) (start : Ref) : Solver := Id.run do
  let mut s := s
  for i in [0:s.vars.toNat] do
    let lit := LIT (UInt32.ofNat i)
    s := s.flushWatchedClausesByLiteralMap lit start
    s := s.flushWatchedClausesByLiteralMap (NOT lit) start
  return s

/-- Port of `kissat_compacting` (collect.c). -/
def compacting (s : Solver) : Bool :=
  if s.options.compact == 0 then false
  else
    let inactive := s.vars - s.active
    let limit : UInt32 := ((UInt64.ofNat s.options.compactlim).toFloat / 1e2 *
      (UInt64.ofNat s.vars.toNat).toFloat).toUInt32
    inactive > limit

/-- The steps of the compacting collection before `compact_queue` keep the queue (erased hooks,
  proved in `Exec`). -/
structure CollectHooks : Prop where
  flush : ∀ (s : Solver) (start : Ref), (s.flushAllWatchedClausesMap start).queue = s.queue
  sweep : ∀ (s : Solver) (start : Ref) (m : Lit → Lit), (s.sparseSweepGarbageClauses start m).2.queue = s.queue

theorem chainPre_of_queue {s t : Solver} (e : t.queue = s.queue) (h : Queue.ChainPre s.queue.next s.queue.first) :
    Queue.ChainPre t.queue.next t.queue.first := by
  rw [e]; exact h

theorem compactLiterals_queue (s : Solver) : s.compactLiterals.2.2.queue = s.queue := by
  unfold compactLiterals; rfl

/-- Port of `kissat_sparse_collect` (collect.c), compacting path, after the sweep. -/
def sparseCollectTail (s : Solver) (start : Ref) (vars : UInt32) (mfixed : Lit) (move : Ref)
    (h : Queue.ChainPre s.queue.next s.queue.first) : Solver :=
  let s := s.finalizeCompacting vars mfixed h
  let s := if move != INVALID_REF then s.moveRedundantClausesToTheEnd move else s
  s.rewatchClauses start

/-- Port of `kissat_sparse_collect` (collect.c), compacting path. The queue is a chain from
  `first` (for `compact_queue`). -/
def sparseCollectCompact (s : Solver) (start : Ref) (hk : CollectHooks)
    (h : Queue.ChainPre s.queue.next s.queue.first) : Solver :=
  let r := s.compactLiterals
  let s1 := r.2.2.flushAllWatchedClausesMap start
  let r2 := s1.sparseSweepGarbageClauses start s1.mapLiteral
  r2.2.sparseCollectTail start r.1 r.2.1 r2.1 (chainPre_of_queue
    ((hk.sweep s1 start s1.mapLiteral).trans ((hk.flush r.2.2 start).trans (compactLiterals_queue s))) h)

/-- Port of `kissat_sparse_collect` (collect.c). When compacting, the queue is a chain from
  `first`. -/
def sparseCollect (s : Solver) (compact : Bool) (start : Ref) (hk : CollectHooks)
    (h : compact = true → Queue.ChainPre s.queue.next s.queue.first) : Solver :=
  if hc : compact then s.sparseCollectCompact start hk (h hc) else
  -- INC (garbage_collections), INC (sparse_gcs): METRIC
  let s := s.flushAllWatchedClauses start
  let r := s.sparseSweepGarbageClauses start mapLiteralNoCompact
  -- irredundant clauses after the first redundant one (on-the-fly subsumption turns
  -- redundant reason clauses irredundant)
  let s := if r.1 != INVALID_REF then r.2.moveRedundantClausesToTheEnd r.1 else r.2
  s.rewatchClauses start

end Solver
end LeanKissat
