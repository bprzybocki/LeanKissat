import LeanKissat.Exec.Loop

/-!
# The search invariant of the VMTF queue

C keeps the search cursor of the decision queue at or after the last unassigned enqueued
variable: `kissat_update_queue` in `add_unassigned_variable_back_to_queue` (backtrack.c), in
`kissat_enqueue`, `kissat_dequeue` and `kissat_move_to_front` (inlinequeue.h). Hence the walk of
`last_enqueued_unassigned_variable` (decide.c) along `prev` finds an unassigned variable in
focused mode (C asserts `solver->unassigned`).

`QV`: the stamps increase along the queue, are positive and bounded by `queue.stamp`, the search
stamp is the stamp of the search cursor (0 if it is disconnected), and in focused mode every
active variable with a larger stamp is assigned.
-/

namespace LeanKissat
namespace Solver

/-- The search invariant of the VMTF queue. -/
structure QV (s : Solver) : Prop where
  sorted : ∀ L, Queue.QLL (actF s.flags) s.vars.toNat s.queue L →
    L.Pairwise (fun x y => s.queue.stamps.get! x.toNat < s.queue.stamps.get! y.toNat)
  sstamp : s.queue.searchIdx ≠ DISCONNECT →
    s.queue.searchStamp = s.queue.stamps.get! s.queue.searchIdx.toNat
  focused : s.stable = false → ∀ v, v < s.vars.toNat → actF s.flags v = true →
    s.queue.searchStamp < s.queue.stamps.get! v → asgF s.asg v = true
  /-- `queue.stamp` is the largest stamp (`++queue->stamp` in `kissat_enqueue_links`) -/
  top : ∀ v, v < s.vars.toNat → actF s.flags v = true → s.queue.stamps.get! v ≤ s.queue.stamp
  /-- stamps start at 1 (also after `kissat_reassign_queue_stamps`) -/
  pos : ∀ v, v < s.vars.toNat → actF s.flags v = true → 0 < s.queue.stamps.get! v
  /-- a disconnected cursor has stamp 0 (`kissat_dequeue`) -/
  dzero : s.stable = false → s.queue.searchIdx = DISCONNECT → s.queue.searchStamp = 0

end Solver

namespace Queue

/-- `prev` followed `n` times from `x`. -/
def prevIter (prev : U32Vec) (n : Nat) (x : UInt32) : UInt32 :=
  Nat.repeat (fun y => prev.get! y.toNat) n x

/-- Some variable on the `prev` chain from `res` is unassigned (`values` literal-indexed): the
  precondition of the fuel-free walk of `last_enqueued_unassigned_variable`. -/
def WalkPre (prev : U32Vec) (values : ByteArray) (res : UInt32) : Prop :=
  ∃ n, values.get! (LIT (prevIter prev n res)).toNat = 0

end Queue
end LeanKissat
