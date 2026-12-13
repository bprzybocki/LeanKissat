import LeanKissat.Search.Collect

/-
Learned clause reduction (`reduce.c`) and `kissat_flush_and_mark_reason_clauses`
(`trail.c`), `kissat_backtrack_propagate_and_flush_trail` (`backtrack.c`).
-/
namespace LeanKissat
namespace Solver

/-- The certificate of `kissat_backtrack_propagate_and_flush_trail` (erased): the propagation after
  backtracking to the root level. -/
abbrev BpftPre (s : Solver) : Prop := s.level ≠ 0 → PropPre none (s.backtrackInConsistentState 0)

/-- Port of `kissat_backtrack_propagate_and_flush_trail` (backtrack.c).
  DEVIATION: C asserts that propagation finds no conflict (backtrack.c:172). That assertion
  can fail. Here a conflict sets `notPorted`, so the solver stops with `unknown`. -/
def backtrackPropagateAndFlushTrail (s : Solver) (h : BpftPre s) : Solver :=
  if hl : s.level != 0 then
    let t := s.backtrackInConsistentState 0
    let r := if t.probing then t.probingPropagate none true (h (by simpa using hl))
      else t.searchPropagate (h (by simpa using hl))
    if r.2.isSome then { r.1 with notPorted := true } else r.1
  else s

/-- Port of `kissat_flush_and_mark_reason_clauses` (trail.c). -/
def flushAndMarkReasonClauses (s : Solver) (start : Ref) (h : BpftPre s) : Bool × Solver :=
  if s.asg.unflushed != 0 then (true, s.backtrackPropagateAndFlushTrail h)
  else (true, s.markReasonClauses start true)

/-- A reducible candidate: `rank` and reference. -/
structure Reducible where
  rank : UInt64
  ref : Ref
  deriving Inhabited

/-- Index of the first redundant clause of `refs` at or after `k` (first loop of
  `collect_reducibles`). -/
def skipIrredundant (a : Arena) (refs : Array Ref) (k : Nat) : Nat :=
  if h : k < refs.size then
    if a.redundant refs[k] then k else skipIrredundant a refs (k + 1)
  else k
termination_by refs.size - k

/-- Candidate loop of `collect_reducibles` (reduce.c). -/
def collectLoop (refs : Array Ref) (tier1 tier2 : UInt32) (s : Solver) (reds : Array Reducible)
    (i : Nat) : Solver × Array Reducible :=
  if h : i < refs.size then
    let c := refs[i]
    if !s.arena.redundant c || s.arena.garbage c then collectLoop refs tier1 tier2 s reds (i + 1) else
    let used := s.arena.used c
    let s := if used != 0 then { s with arena := s.arena.setUsed c (used - 1) } else s
    if s.arena.reason c then collectLoop refs tier1 tier2 s reds (i + 1) else
    let glue := s.arena.glue c
    if (glue ≤ tier1 && used != 0) || (glue ≤ tier2 && used ≥ MAX_USED - 1) then
      collectLoop refs tier1 tier2 s reds (i + 1)
    else
      -- C: `~c->size` is a 32-bit complement (zero-extended); `~c->glue` is an `int`
      -- complement, of which only the low 32 bits survive the shift by 32.
      let negSize : UInt64 := (~~~(s.arena.size c)).toUInt64
      let negGlue : UInt64 := (~~~glue).toUInt64
      collectLoop refs tier1 tier2 s (reds.push { rank := negSize ||| (negGlue <<< 32), ref := c }) (i + 1)
  else (s, reds)
termination_by refs.size - i

/-- The candidates of `collect_reducibles` from the first redundant clause `refs[k]`. -/
def collectFrom (refs : Array Ref) (k : Nat) (s : Solver) : Option (Array Reducible) × Solver :=
  let tier1 := s.tier1Limit
  let tier2 := max tier1 s.tier2Limit
  let r := collectLoop refs tier1 tier2 s #[] k
  if r.2.isEmpty then (none, r.1) else (some r.2, r.1)

/-- Port of `collect_reducibles` (reduce.c). -/
def collectReducibles (s : Solver) (start : Ref) : Option (Array Reducible) × Solver :=
  let refs := s.arena.clauseRefsFrom start
  let k := skipIrredundant s.arena refs 0
  if k ≥ refs.size then (none, { s with firstReducible := INVALID_REF }) else
  collectFrom refs k { s with firstReducible := refs[k]! }

/-- Marking loop of `mark_less_useful_clauses_as_garbage` (reduce.c). -/
def markGarbageLoop (reds : Array Reducible) (n : Nat) (s : Solver) (i : Nat) : Solver :=
  if i < n then markGarbageLoop reds n (s.markClauseAsGarbage reds[i]!.ref) (i + 1) else s
termination_by n - i

/-- Port of `mark_less_useful_clauses_as_garbage` (reduce.c). -/
def markLessUsefulClausesAsGarbage (s : Solver) (reds : Array Reducible) : Solver :=
  let high := (UInt64.ofNat s.options.reducehigh).toFloat * 0.1
  let low := (UInt64.ofNat s.options.reducelow).toFloat * 0.1
  let percent :=
    if low < high then
      let delta := high - low
      high - delta / Float.log10 ((s.stats.reductions + 9).toFloat)
    else low
  let fraction := percent / 100.0
  let size := reds.size
  let target := ((UInt64.ofNat size).toFloat * fraction).toUInt64.toNat
  -- clauses_reduced*: STATISTIC
  markGarbageLoop reds (min target size) s 0

/-- The steps of `kissat_reduce` between flushing and collecting keep the queue (erased hooks,
  proved in `Exec`). -/
structure ReduceHooks : Prop extends CollectHooks where
  collect : ∀ (s : Solver) (start : Ref), (s.collectReducibles start).2.queue = s.queue
  mark : ∀ (s : Solver) (reds : Array Reducible), (s.markLessUsefulClausesAsGarbage reds).queue = s.queue

/-- `kissat_reduce` after `collect_reducibles` (reduce.c) with the candidates `reds?`. When
  compacting, the queue is a chain from `first`. -/
def reduceCollected (reds? : Option (Array Reducible)) (s : Solver) (compact : Bool) (start : Ref)
    (hk : ReduceHooks) (h : compact = true → Queue.ChainPre s.queue.next s.queue.first) : Solver :=
  match reds? with
  | some reds =>
    (s.markLessUsefulClausesAsGarbage (Radix.radixSortArray64 (·.rank) reds)).sparseCollect compact start
      hk.toCollectHooks (fun hc => chainPre_of_queue (hk.mark _ _) (h hc))
  | none =>
    if compact then s.sparseCollect compact start hk.toCollectHooks h else s.markReasonClauses start false

/-- `kissat_reduce` from `collect_reducibles` (reduce.c). -/
def reduceCollect (s : Solver) (compact : Bool) (start : Ref) (hk : ReduceHooks)
    (h : compact = true → Queue.ChainPre s.queue.next s.queue.first) : Solver :=
  let r := s.collectReducibles start
  reduceCollected r.1 r.2 compact start hk (fun hc => chainPre_of_queue (hk.collect s start) (h hc))

/-- Body of `kissat_reduce` from `start` (reduce.c). When compacting, the queue after flushing
  is a chain from `first` (for `compact_queue`). -/
def reduceFrom (s : Solver) (compact : Bool) (start : Ref) (hk : ReduceHooks) (hb : BpftPre s)
    (h : compact = true → (s.flushAndMarkReasonClauses start hb).2.notPorted = false →
      Queue.ChainPre (s.flushAndMarkReasonClauses start hb).2.queue.next
        (s.flushAndMarkReasonClauses start hb).2.queue.first) : Solver :=
  let r := s.flushAndMarkReasonClauses start hb
  let s := r.2
  if !r.1 then s else
  -- a checked condition failed (the solver stops with `unknown`)
  if hn : s.notPorted then s else
  reduceCollect s compact start hk (fun hc => h hc (Bool.eq_false_of_ne_true hn))

/-- `UPDATE_CONFLICT_LIMIT (reduce, reductions, SQRT, false)` (reduce.c). -/
def updateReduceLimit (s : Solver) : Solver :=
  let delta := s.updateConflictLimitDelta s.options.reduceint s.stats.reductions kSqrt false
    -- CLAMP: `reduceint ≥ 2` and `sqrt (reductions) ≥ 1`
    (UInt64.ofNat s.options.reduceint)
  let (lim, s3) := s.conflictsPlus delta
  { s3 with limits := { s3.limits with reduceConflicts := lim } }

/-- The precondition of the reduction from `t` (erased): the certificate of flushing, and when
  compacting, the queue after flushing is a chain from `first`. -/
def ReduceStartPre (t : Solver) : Prop :=
  BpftPre t ∧ ∀ hb : BpftPre t, t.compacting = true → (t.flushAndMarkReasonClauses 0 hb).2.notPorted = false →
    Queue.ChainPre (t.flushAndMarkReasonClauses 0 hb).2.queue.next (t.flushAndMarkReasonClauses 0 hb).2.queue.first

theorem reduceStartPre_start {t : Solver} (h : ReduceStartPre t) :
    t.compacting = true → (t.flushAndMarkReasonClauses (if t.compacting then 0 else t.firstReducible) h.1).2.notPorted = false →
      Queue.ChainPre (t.flushAndMarkReasonClauses (if t.compacting then 0 else t.firstReducible) h.1).2.queue.next
        (t.flushAndMarkReasonClauses (if t.compacting then 0 else t.firstReducible) h.1).2.queue.first := by
  intro hc
  simp only [hc, ite_true]
  exact h.2 h.1 hc

/-- `kissat_reduce` (reduce.c) after the tier limits. -/
def reduceStart (s : Solver) (hk : ReduceHooks) (h : ReduceStartPre s) : Solver :=
  let compact := s.compacting
  let start := if compact then 0 else s.firstReducible
  if start != INVALID_REF then s.reduceFrom compact start hk h.1 (reduceStartPre_start h) else s

/-- The precondition of `kissat_reduce` (erased): the certificate of flushing, and when
  compacting, the queue after flushing is a chain from `first`. -/
def ReducePre (s : Solver) : Prop := ReduceStartPre (INC! s reductions).computeAndSetTierLimits

/-- Port of `kissat_reduce` (reduce.c). -/
def reduce (s : Solver) (hk : ReduceHooks) (h : ReducePre s) : UInt32 × Solver :=
  let s := ((INC! s reductions).computeAndSetTierLimits).reduceStart hk h
  let s := s.classify
  let s := if !s.inconsistent then s.updateReduceLimit else s
  let s := { s with last := { s.last with conflictsReduce := s.nConflicts } }
  (if s.inconsistent then 20 else 0, s)

end Solver
end LeanKissat
