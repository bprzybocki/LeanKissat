import LeanKissat.Search.Reduce
import LeanKissat.Proofs.CallGEq

/-!
# Non-dependent forms of the compacting reduction

`compact_queue` takes the (erased) fact that the queue is a chain from `first` (`ChainPre`), and
so do its callers up to `kissat_reduce`. The proofs use non-dependent forms: `compactQueueP`
makes the call when the fact holds (classically), and the `P` forms of the callers are the code
with `compactQueueP`. They agree with the code for every proof of the preconditions
(`reduce_eqP` and the lemmas before it), so a proof can rewrite the code into them first.
-/

namespace LeanKissat
namespace Solver

open Classical in
/-- `compact_queue` when the queue is a chain from `first`. -/
noncomputable def compactQueueP (s : Solver) : Solver :=
  if h : Queue.ChainPre s.queue.next s.queue.first then s.compactQueue h else s

theorem compactQueue_eqP (s : Solver) (h : Queue.ChainPre s.queue.next s.queue.first) :
    s.compactQueue h = s.compactQueueP := by
  unfold compactQueueP; rw [dite_eq_left_of_eq_true (eq_true h)]

theorem compactQueue_with (s : Solver) (h : Queue.ChainPre s.queue.next s.queue.first) :
    s.compactQueue h = { s with queue := (s.compactQueue h).queue } := by
  unfold compactQueue; rfl

/-- `compactQueueP` only changes the queue. -/
theorem compactQueueP_with (s : Solver) : s.compactQueueP = { s with queue := s.compactQueueP.queue } := by
  unfold compactQueueP
  split
  · exact compactQueue_with _ _
  · rfl

/-- `compact_stack` of the sweep schedule after `compactQueueP` only changes the queue and the
  schedule. -/
theorem compactQueueP_sched_with (s : Solver) : s.compactQueueP.compactSweepSchedule =
    { s with queue := s.compactQueueP.queue, sweepSchedule := s.compactSweepSchedule.sweepSchedule } := by
  conv => lhs; rw [compactQueueP_with]
  rfl

/-- `compactScores` does not read the sweep schedule. -/
theorem compactScores_sched (s : Solver) (v : UInt32) :
    (s.compactSweepSchedule.compactScores v).scores = (s.compactScores v).scores := by
  unfold compactScores compactSweepSchedule mapIdx
  dsimp only [Id.run]
  split <;> rfl

/-- `kissat_finalize_compacting` with `compactQueueP`. -/
noncomputable def finalizeCompactingP (s : Solver) (vars : UInt32) (mfixed : Lit) : Solver := Id.run do
  if vars == s.vars then return s
  let mut ex := s.exportMap
  let mut s := { s with exportMap := .empty }
  let mut first := true
  for i in [0:s.vars.toNat] do
    let f := s.varFlags (UInt32.ofNat i)
    if f &&& VarFlags.fixed != 0 && first then first := false
    else if f &&& VarFlags.active == 0 then
      ex := ex.set! i 0
  s := { s with exportMap := ex }
  s := s.compactTrail
  s := s.compactLiteralsLoop
  if mfixed != INVALID_LIT then s := s.compactUnits mfixed
  s := s.compactQueueP
  s := s.compactSweepSchedule
  s := s.compactScores vars
  s := s.compactFrames
  s := s.compactExport vars
  s := s.compactBestAndTargetValues vars
  s := { s with vars := vars }
  return s.decreaseSize

theorem finalizeCompacting_eqP (s : Solver) (vars : UInt32) (mfixed : Lit)
    (h : Queue.ChainPre s.queue.next s.queue.first) :
    s.finalizeCompacting vars mfixed h = s.finalizeCompactingP vars mfixed := by
  unfold finalizeCompacting finalizeCompactingP finalizeTail
  by_cases hv : (vars == s.vars) = true
  · rw [ite_eq_left hv]; simp only [hv, Id.run, ite_true]; rfl
  · rw [ite_eq_right hv, compactQueue_eqP]
    simp only [hv, Id.run, Bool.false_eq_true, ite_false]
    unfold finalizeHead
    simp only [Id.run]
    split <;> rfl

/-- The compacting path of `kissat_sparse_collect` with `finalizeCompactingP`. -/
noncomputable def sparseCollectCompactP (s : Solver) (start : Ref) : Solver :=
  let (vars, mfixed, s) := s.compactLiterals
  let s := s.flushAllWatchedClausesMap start
  let (move, s) := s.sparseSweepGarbageClauses start s.mapLiteral
  let s := s.finalizeCompactingP vars mfixed
  let s := if move != INVALID_REF then s.moveRedundantClausesToTheEnd move else s
  s.rewatchClauses start

theorem sparseCollectCompact_eqP (s : Solver) (start : Ref) (hk : CollectHooks)
    (h : Queue.ChainPre s.queue.next s.queue.first) :
    s.sparseCollectCompact start hk h = s.sparseCollectCompactP start := by
  unfold sparseCollectCompact sparseCollectTail
  simp only [finalizeCompacting_eqP]
  rfl

/-- `kissat_sparse_collect` with `sparseCollectCompactP`. -/
noncomputable def sparseCollectP (s : Solver) (compact : Bool) (start : Ref) : Solver :=
  if compact then s.sparseCollectCompactP start else
  let s := s.flushAllWatchedClauses start
  let r := s.sparseSweepGarbageClauses start mapLiteralNoCompact
  let s := if r.1 != INVALID_REF then r.2.moveRedundantClausesToTheEnd r.1 else r.2
  s.rewatchClauses start

theorem sparseCollect_eqP (s : Solver) (compact : Bool) (start : Ref) (hk : CollectHooks)
    (h : compact = true → Queue.ChainPre s.queue.next s.queue.first) :
    s.sparseCollect compact start hk h = s.sparseCollectP compact start := by
  unfold sparseCollect sparseCollectP
  cases compact
  · rfl
  · simp only [dite_true, ite_true, sparseCollectCompact_eqP]

/-- The body of `kissat_reduce` from `start` with `sparseCollectP`. -/
noncomputable def reduceFromP (s : Solver) (compact : Bool) (start : Ref) : Solver :=
  let r := s.flushAndMarkReasonClausesG start
  let s := r.2
  if !r.1 then s else
  let r := s.collectReducibles start
  match r.1 with
  | some reds =>
    (r.2.markLessUsefulClausesAsGarbage (Radix.radixSortArray64 (·.rank) reds)).sparseCollectP compact start
  | none =>
    if compact then r.2.sparseCollectP compact start else r.2.markReasonClauses start false

theorem reduceCollected_eqP (reds? : Option (Array Reducible)) (s : Solver) (compact : Bool) (start : Ref)
    (hk : ReduceHooks) (h : compact = true → Queue.ChainPre s.queue.next s.queue.first) :
    reduceCollected reds? s compact start hk h =
      match reds? with
      | some reds =>
        (s.markLessUsefulClausesAsGarbage (Radix.radixSortArray64 (·.rank) reds)).sparseCollectP compact start
      | none => if compact then s.sparseCollectP compact start else s.markReasonClauses start false := by
  unfold reduceCollected
  cases reds? with
  | some reds => exact sparseCollect_eqP _ _ _ _ _
  | none =>
    dsimp only
    split
    · exact sparseCollect_eqP _ _ _ _ _
    · rfl

theorem reduceFrom_eqP (s : Solver) (compact : Bool) (start : Ref) (hk : ReduceHooks) (hb : BpftPre s)
    (h : compact = true → Queue.ChainPre (s.flushAndMarkReasonClauses start hb).2.queue.next
      (s.flushAndMarkReasonClauses start hb).2.queue.first) :
    s.reduceFrom compact start hk hb h = s.reduceFromP compact start := by
  unfold reduceFrom reduceFromP reduceCollect
  dsimp only
  simp only [flushAndMarkReasonClauses_eqG]
  split
  · rfl
  · rw [reduceCollected_eqP]

/-- `kissat_reduce` with `reduceFromP`. -/
noncomputable def reduceP (s : Solver) : UInt32 × Solver :=
  let s := (INC! s reductions).computeAndSetTierLimits
  let compact := s.compacting
  let start := if compact then 0 else s.firstReducible
  let s := if start != INVALID_REF then s.reduceFromP compact start else s
  let s := s.classify
  let s := if !s.inconsistent then s.updateReduceLimit else s
  let s := { s with last := { s.last with conflictsReduce := s.nConflicts } }
  (if s.inconsistent then 20 else 0, s)

theorem reduce_eqP (s : Solver) (hk : ReduceHooks) (h : ReducePre s) : s.reduce hk h = s.reduceP := by
  unfold reduce reduceP reduceStart
  simp only [reduceFrom_eqP]

end Solver
end LeanKissat
