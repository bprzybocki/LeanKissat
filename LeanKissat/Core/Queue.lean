import LeanKissat.Core.Basic
import LeanKissat.Util.U32Vec
import LeanKissat.Util.LeastW
import LeanKissat.Proofs.Vec

/-
VMTF queue (`queue.c/h`, `inlinequeue.h`, plus the queue walks of `decide.c` and
`backtrack.c`).

Representation (C → Lean). C keeps `solver->links` (array of `struct links`
`{prev, next, stamp}` indexed by variable) and `solver->queue`
`{first, last, stamp, search.{idx, stamp}}` separately; here both live in one
structure `Queue`:
* `solver->links[idx].prev`  → `q.prev[idx]`   (`U32Vec`)
* `solver->links[idx].next`  → `q.next[idx]`   (`U32Vec`)
* `solver->links[idx].stamp` → `q.stamps[idx]` (`U32Vec`)
* `solver->queue.first/last/stamp` → `q.first/last/stamp`
* `solver->queue.search.idx/stamp` → `q.searchIdx/searchStamp`
The link vectors have length `solver->size` (C `NREALLOC_VARIABLE_INDEXED`, so new
entries are uninitialized in C; here they are `DISCONNECT`/`DISCONNECT`/`0`, which is
unobservable since `kissat_enqueue` initializes `prev`/`next` and the stamp).

Solver state read by the C code is passed explicitly:
* `kissat_enqueue` / `kissat_move_to_front` read `VALUE (LIT (idx))`; pass
  `assigned := values[LIT idx] != 0`.
* `kissat_reassign_queue_stamps` prints a `kissat_very_verbose` message
  ("need to reassign enqueue stamps on queue"). It is triggered from
  `enqueueLinks` exactly when `q.stamp == UINT_MAX` on entry; the solver can test
  `Queue.willReassign q` before calling `enqueue`, or before `moveToFront q idx` when
  `idx != q.last` (otherwise `moveToFront` returns early), and print.
-/
namespace LeanKissat

/-- C `UINT_MAX`. -/
def UINT_MAX : UInt32 := UInt32.ofNat 0xFFFFFFFF

/-- `DISCONNECT` (queue.h). -/
def DISCONNECT : UInt32 := UInt32.ofNat 0xFFFFFFFF

/-- `DISCONNECTED (IDX)`: `(int) IDX < 0`. -/
@[inline] def DISCONNECTED (x : UInt32) : Bool := x ≥ 0x80000000

/-- `solver->links` and `solver->queue`. -/
structure Queue where
  prev : U32Vec := .empty
  next : U32Vec := .empty
  stamps : U32Vec := .empty
  first : UInt32 := DISCONNECT
  last : UInt32 := DISCONNECT
  stamp : UInt32 := 0
  searchIdx : UInt32 := DISCONNECT
  searchStamp : UInt32 := 0

instance : Inhabited Queue := ⟨{}⟩

namespace Queue

/-- Port of `kissat_init_queue` (queue.c). C requires `stamp = search.stamp = 0`
  (fresh solver); we set them. -/
def init (q : Queue) : Queue :=
  { q with first := DISCONNECT, last := DISCONNECT, searchIdx := DISCONNECT }

def resizeVec (a : U32Vec) (n : Nat) (v : UInt32) : U32Vec :=
  if a.size < n then resizeVec (a.push v) n v else a.shrink n
termination_by n - a.size
decreasing_by simp; omega

/-- Reallocation of `solver->links` to `newSize` variables (`resize.c`,
  `NREALLOC_VARIABLE_INDEXED (links, links)` in `kissat_increase_size` and
  `kissat_decrease_size`). -/
def resizeLinks (q : Queue) (newSize : Nat) : Queue :=
  match q with
  | { prev, next, stamps, first, last, stamp, searchIdx, searchStamp } =>
    { prev := resizeVec prev newSize DISCONNECT, next := resizeVec next newSize DISCONNECT,
      stamps := resizeVec stamps newSize 0, first, last, stamp, searchIdx, searchStamp }

/-- `solver->links[idx].stamp`. -/
@[inline] def linkStamp (q : Queue) (idx : UInt32) : UInt32 := q.stamps.get! idx.toNat
/-- `solver->links[idx].prev`. -/
@[inline] def linkPrev (q : Queue) (idx : UInt32) : UInt32 := q.prev.get! idx.toNat
/-- `solver->links[idx].next`. -/
@[inline] def linkNext (q : Queue) (idx : UInt32) : UInt32 := q.next.get! idx.toNat

/-- Port of `kissat_update_queue` (inlinequeue.h). -/
@[inline] def updateQueue (q : Queue) (idx : UInt32) : Queue :=
  { q with searchIdx := idx, searchStamp := q.stamps.get! idx.toNat }

/-- Port of `kissat_reset_search_of_queue` (queue.c). Requires a non-empty queue. -/
def resetSearch (q : Queue) : Queue := q.updateQueue q.last

/-- `prev` followed `n` times from `x`. -/
def prevIter (prev : U32Vec) (n : Nat) (x : UInt32) : UInt32 :=
  Nat.repeat (fun y => prev.get! y.toNat) n x

/-! ### Chains of links

C walks the `next` links from `queue.first` until `DISCONNECT` (`compact_queue`, the stamp
reassignment); it relies on the links being acyclic. The Lean loops take `ChainPre` (the chain
reaches `DISCONNECT`) and recurse on the number of steps to it (`leastW`). -/

theorem prevIter_succ (link : U32Vec) (n : Nat) (x : UInt32) :
    prevIter link (n + 1) x = link.get! (prevIter link n x).toNat := rfl

theorem prevIter_zero (link : U32Vec) (x : UInt32) : prevIter link 0 x = x := rfl

/-- The `link` chain from `x` reaches `DISCONNECT`. -/
def ChainPre (link : U32Vec) (x : UInt32) : Prop := ∃ n, prevIter link n x = DISCONNECT

theorem chainPre_next {link : U32Vec} {x : UInt32} (h : ChainPre link x) (hx : x ≠ DISCONNECT) :
    ChainPre link (link.get! x.toNat) := by
  obtain ⟨k, hk⟩ := exists_succ_of h hx
  exact ⟨k, by unfold prevIter at hk ⊢; rw [← repeat_succ_start]; exact hk⟩

theorem leastW_chainPre_next {link : U32Vec} {x : UInt32} (h : ChainPre link x) (hx : x ≠ DISCONNECT) :
    ∀ h' : ChainPre link (link.get! x.toNat), leastW h' < leastW h :=
  fun h' => leastW_step (fun y => link.get! y.toNat) (fun y => y = DISCONNECT) x h hx h'

theorem ne_disconnect_of {x : UInt32} (h : ¬ DISCONNECTED x = true) : x ≠ DISCONNECT := by
  rintro rfl; exact h (by decide)

/-- Loop of `kissat_reassign_queue_stamps`: stamps `1, 2, ...` along `next` from `idx` until a
  disconnected index. It recurses on the number of steps to `DISCONNECT` (`ChainPre`: C relies on
  the queue being a list, `Queue.QL`). -/
def reassignLoop (next stamps : U32Vec) (idx stamp : UInt32) (h : ChainPre next idx) :
    U32Vec × UInt32 :=
  if hd : DISCONNECTED idx then (stamps, stamp)
  else
    let stamp := stamp + 1
    reassignLoop next (stamps.set! idx.toNat stamp) (next.get! idx.toNat) stamp
      (chainPre_next h (ne_disconnect_of hd))
termination_by leastW h
decreasing_by exact leastW_chainPre_next h (ne_disconnect_of hd) _

/-- Port of `kissat_reassign_queue_stamps` (queue.c), without the verbose message
  (see module comment). -/
def reassignStamps (q : Queue) (h : ChainPre q.next q.first) : Queue :=
  let (stamps, stamp) := reassignLoop q.next q.stamps q.first 0 h
  let searchStamp :=
    if !DISCONNECTED q.searchIdx then stamps.get! q.searchIdx.toNat else q.searchStamp
  { q with stamps, stamp, searchStamp }

/-- Whether the next `enqueueLinks` will call `kissat_reassign_queue_stamps`. -/
@[inline] def willReassign (q : Queue) : Bool := q.stamp == UINT_MAX

/-- The linking part of `kissat_enqueue_links` (inlinequeue.h): `i` becomes the last variable of
  the queue. -/
def appendLink (q : Queue) (i : UInt32) : Queue :=
  match q with
  | { prev, next, stamps, first, last, stamp, searchIdx, searchStamp } =>
    let j := last
    let prev := prev.set! i.toNat j
    let last := i
    let (first, next) :=
      if DISCONNECTED j then (i, next) else (first, next.set! j.toNat i)
    { prev, next, stamps, first, last, stamp, searchIdx, searchStamp }

/-- The precondition of linking `i` at the end of `q`: the `next` chain from `first` reaches
  `DISCONNECT` afterwards (C relies on the queue being a list, `Queue.QL.enqueuePre`). -/
abbrev EnqueuePre (q : Queue) (i : UInt32) : Prop := ChainPre (q.appendLink i).next (q.appendLink i).first

/-- Port of `kissat_enqueue_links` (inlinequeue.h). Requires `prev[i]` and `next[i]`
  disconnected. -/
def enqueueLinks (q : Queue) (i : UInt32) (h : EnqueuePre q i) : Queue :=
  if q.stamp == UINT_MAX then (q.appendLink i).reassignStamps h
  else
    let q := q.appendLink i
    let stamp := q.stamp + 1
    { q with stamps := q.stamps.set! i.toNat stamp, stamp }

/-- Port of `kissat_dequeue_links` (inlinequeue.h). -/
def dequeueLinks (q : Queue) (i : UInt32) : Queue :=
  match q with
  | { prev, next, stamps, first, last, stamp, searchIdx, searchStamp } =>
    let j := prev.get! i.toNat
    let k := next.get! i.toNat
    let prev := prev.set! i.toNat DISCONNECT
    let next := next.set! i.toNat DISCONNECT
    let (first, next) := if DISCONNECTED j then (k, next) else (first, next.set! j.toNat k)
    let (last, prev) := if DISCONNECTED k then (j, prev) else (last, prev.set! k.toNat j)
    { prev, next, stamps, first, last, stamp, searchIdx, searchStamp }

/-- `kissat_enqueue` first disconnects the links of `idx`. -/
def detach (q : Queue) (idx : UInt32) : Queue :=
  match q with
  | { prev, next, stamps, first, last, stamp, searchIdx, searchStamp } =>
    { prev := prev.set! idx.toNat DISCONNECT, next := next.set! idx.toNat DISCONNECT,
      stamps, first, last, stamp, searchIdx, searchStamp }

/-- Port of `kissat_enqueue` (inlinequeue.h). `assigned = (VALUE (LIT (idx)) != 0)`. -/
def enqueue (q : Queue) (idx : UInt32) (assigned : Bool) (h : EnqueuePre (q.detach idx) idx) : Queue :=
  let q := (q.detach idx).enqueueLinks idx h
  if !assigned then q.updateQueue idx else q

/-- Port of `kissat_dequeue` (inlinequeue.h). -/
def dequeue (q : Queue) (idx : UInt32) : Queue :=
  let q :=
    if q.searchIdx == idx then
      let search := q.next.get! idx.toNat
      let search := if search == DISCONNECT then q.prev.get! idx.toNat else search
      if search == DISCONNECT then { q with searchIdx := DISCONNECT, searchStamp := 0 }
      else q.updateQueue search
    else q
  q.dequeueLinks idx

/-- The search cursor update of `kissat_move_to_front` before the variable moves: an assigned
  cursor variable hands the cursor to a neighbour. -/
def mtfCursor (q : Queue) (idx : UInt32) (assigned : Bool) : Queue :=
  if assigned && q.searchIdx == idx then
    let p := q.prev.get! idx.toNat
    if !DISCONNECTED p then q.updateQueue p
    else q.updateQueue (q.next.get! idx.toNat)
  else q

/-- The precondition of `kissat_move_to_front` (`Queue.QL.moveToFrontPre`). -/
abbrev MoveToFrontPre (q : Queue) (idx : UInt32) (assigned : Bool) : Prop :=
  EnqueuePre ((q.mtfCursor idx assigned).dequeueLinks idx) idx

/-- Port of `kissat_move_to_front` (inlinequeue.h). `assigned = (VALUE (LIT (idx)) != 0)`. -/
def moveToFront (q : Queue) (idx : UInt32) (assigned : Bool) (h : MoveToFrontPre q idx assigned) :
    Queue :=
  if idx == q.last then q
  else
    let q := ((q.mtfCursor idx assigned).dequeueLinks idx).enqueueLinks idx h
    if !assigned then q.updateQueue idx else q

/-- Some variable on the `prev` chain from `res` is unassigned (`values` literal-indexed): the
  precondition of the walk of `last_enqueued_unassigned_variable` (C asserts
  `solver->unassigned`, and the search cursor is at or after the last unassigned variable). -/
def WalkPre (prev : U32Vec) (values : ByteArray) (res : UInt32) : Prop :=
  ∃ n, values.get! (LIT (prevIter prev n res)).toNat = 0

/-- Walk of `last_enqueued_unassigned_variable` (decide.c) along `prev` while the variable is
  assigned. It recurses on the number of steps to the first unassigned variable (`WalkPre`). -/
def walkPrevAssigned (prev : U32Vec) (values : ByteArray) (res : UInt32) (h : WalkPre prev values res) :
    UInt32 :=
  if hv : values.get! (LIT res).toNat != 0 then
    walkPrevAssigned prev values (prev.get! res.toNat) (by
      have h0 : ¬ values.get! (LIT (prevIter prev 0 res)).toNat = 0 := by
        show ¬ values.get! (LIT res).toNat = 0; simpa using hv
      obtain ⟨n, hn⟩ := exists_succ_of h h0
      exact ⟨n, by unfold prevIter at hn ⊢; rw [← repeat_succ_start]; exact hn⟩)
  else res
termination_by leastW h
decreasing_by
  have h0 : ¬ values.get! (LIT res).toNat = 0 := by simpa using hv
  have key : ∀ q : WalkPre prev values (prev.get! res.toNat), leastW q < leastW h :=
    fun q => leastW_step (fun y => prev.get! y.toNat) (fun y => values.get! (LIT y).toNat = 0) res h h0 q
  exact key _

/-- Port of `last_enqueued_unassigned_variable` (decide.c, static). Returns the
  variable and the queue (search cursor updated if it moved). Requires at least one
  unassigned variable at or before the search cursor (`WalkPre`). -/
def lastEnqueuedUnassigned (q : Queue) (values : ByteArray)
    (h : values.get! (LIT q.searchIdx).toNat != 0 → WalkPre q.prev values (q.prev.get! q.searchIdx.toNat)) :
    UInt32 × Queue :=
  let res := q.searchIdx
  if hv : values.get! (LIT res).toNat != 0 then
    let res := walkPrevAssigned q.prev values (q.prev.get! res.toNat) (h hv)
    (res, q.updateQueue res)
  else (res, q)

/-- Port of `add_unassigned_variable_back_to_queue` (backtrack.c, static; focused mode). -/
@[inline] def addUnassignedBack (q : Queue) (idx : UInt32) : Queue :=
  if q.stamps.get! idx.toNat > q.searchStamp then q.updateQueue idx else q

/-! ### Chains of links (continued) -/

theorem chain_pos {link : U32Vec} {x : UInt32} (h : ChainPre link x) (hx : x ≠ DISCONNECT) : 0 < leastW h := by
  rcases Nat.eq_zero_or_pos (leastW h) with e | e
  · exfalso; have := (leastW_spec h).1; rw [e] at this; exact hx this
  · exact e

/-- A position whose link points to the start of the chain is not on the chain (before
  `DISCONNECT`): otherwise the chain would cycle. -/
theorem chain_avoid {link : U32Vec} {x j : UInt32} (h : ChainPre link x) (hj : link.get! j.toNat = x) :
    ∀ i < leastW h, prevIter link i x ≠ j := by
  intro i hi e
  have hper : prevIter link (i + 1) x = x := by rw [prevIter_succ, e, hj]
  have hne : ∀ n, prevIter link n x ≠ DISCONNECT := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      by_cases hn : n ≤ i
      · exact (leastW_spec h).2 n (by omega)
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + (i + 1) := ⟨n - (i + 1), by omega⟩
        have e2 : prevIter link (m + (i + 1)) x = prevIter link m x := by
          unfold prevIter at hper ⊢
          rw [repeat_add_start, hper]
        rw [e2]; exact ih m (by omega)
  exact hne _ (leastW_spec h).1

/-- Writing at a position that points to the start of the chain keeps the rest of the chain. -/
theorem chain_set (v : UInt32) {link : U32Vec} {x j : UInt32} (h : ChainPre link x)
    (hj : link.get! j.toNat = x) :
    ∀ i, i + 1 ≤ leastW h → prevIter (link.set! j.toNat v) i (link.get! x.toNat) = prevIter link (i + 1) x := by
  intro i
  induction i with
  | zero => intro _; rw [prevIter_zero, prevIter_succ, prevIter_zero]
  | succ i ih =>
    intro hi
    rw [prevIter_succ, prevIter_succ (n := i + 1), ih (by omega)]
    exact U32Vec.get!_set!_ne link j.toNat _ v
      (fun e => chain_avoid h hj (i + 1) (by omega) (UInt32.toNat_inj.mp e).symm)

theorem chainPre_set (v : UInt32) {link : U32Vec} {x j : UInt32} (h : ChainPre link x) (hx : x ≠ DISCONNECT)
    (hj : link.get! j.toNat = x) : ChainPre (link.set! j.toNat v) (link.get! x.toNat) := by
  have h1 := chain_pos h hx
  refine ⟨leastW h - 1, ?_⟩
  rw [chain_set v h hj _ (by omega), show leastW h - 1 + 1 = leastW h by omega]
  exact (leastW_spec h).1

theorem leastW_chainPre_set (v : UInt32) {link : U32Vec} {x j : UInt32} (h : ChainPre link x)
    (hx : x ≠ DISCONNECT) (hj : link.get! j.toNat = x) :
    ∀ h' : ChainPre (link.set! j.toNat v) (link.get! x.toNat), leastW h' < leastW h := by
  intro h'
  have h1 := chain_pos h hx
  have := leastW_le h' (k := leastW h - 1) (by
    rw [chain_set v h hj _ (by omega), show leastW h - 1 + 1 = leastW h by omega]
    exact (leastW_spec h).1)
  omega


/-- The write `*p = v` of `compact_queue`, where `p` is `&queue.first` (`pOld = none`) or
  `&links[pOld].next`. -/
@[inline] def cqWrite (q : Queue) (pOld : Option UInt32) (v : UInt32) : Queue :=
  match pOld with
  | none => { q with first := v }
  | some j => { q with next := q.next.set! j.toNat v }

/-- The visit of `idx` in the first loop of `compact_queue`: `l->prev = prev`,
  `l->stamp = ++queue.stamp`, and the search cursor moved to `midx`. -/
@[inline] def cqVisit (q : Queue) (idx midx prev : UInt32) : Queue :=
  let stamp := q.stamp + 1
  let q := { q with prev := q.prev.set! idx.toNat prev, stamps := q.stamps.set! idx.toNat stamp, stamp := stamp }
  if idx == q.searchIdx then { q with searchIdx := midx, searchStamp := stamp } else q

theorem cqVisit_next (q : Queue) (idx midx prev : UInt32) : (q.cqVisit idx midx prev).next = q.next := by
  unfold cqVisit; dsimp only; split <;> rfl

/-- After the write of `compact_queue`, the chain from the next variable is the rest of the chain. -/
theorem cqWrite_pre {q : Queue} {pOld : Option UInt32} {idx : UInt32} (v : UInt32) (h : ChainPre q.next idx)
    (hx : idx ≠ DISCONNECT) (hj : ∀ j, pOld = some j → q.next.get! j.toNat = idx) :
    ChainPre (q.cqWrite pOld v).next ((q.cqWrite pOld v).next.get! idx.toNat) ∧
    ∀ h' : ChainPre (q.cqWrite pOld v).next ((q.cqWrite pOld v).next.get! idx.toNat), leastW h' < leastW h := by
  cases pOld with
  | none => exact ⟨chainPre_next h hx, leastW_chainPre_next h hx⟩
  | some j =>
    have hj' := hj j rfl
    have hne : j.toNat ≠ idx.toNat := fun e =>
      chain_avoid h hj' 0 (chain_pos h hx) (UInt32.toNat_inj.mp e).symm
    have e : (q.next.set! j.toNat v).get! idx.toNat = q.next.get! idx.toNat := U32Vec.get!_set!_ne _ _ _ _ hne
    show ChainPre (q.next.set! j.toNat v) ((q.next.set! j.toNat v).get! idx.toNat) ∧
      ∀ h' : ChainPre (q.next.set! j.toNat v) ((q.next.set! j.toNat v).get! idx.toNat), leastW h' < leastW h
    rw [e]
    exact ⟨chainPre_set v h hx hj', leastW_chainPre_set v h hx hj'⟩

theorem disconnect_of_not {x : UInt32} (h : ¬ DISCONNECTED x = true) : x ≠ DISCONNECT := by
  intro e; subst e; exact h (by decide)

theorem leastW_link_congr {l1 l2 : U32Vec} (e : l1 = l2) {x : UInt32} (h1 : ChainPre l1 x)
    (h2 : ChainPre l2 x) : leastW h1 = leastW h2 := by
  subst e; rfl

/-- One iteration of the first loop of `compact_queue`: after the visit and the write, the chain
  from the next variable is the rest of the chain, which is shorter. -/
theorem cqStep_pre {q : Queue} {pOld : Option UInt32} {idx : UInt32} (midx prev : UInt32)
    (h : ChainPre q.next idx) (hx : idx ≠ DISCONNECT) (hj : ∀ j, pOld = some j → q.next.get! j.toNat = idx) :
    ChainPre ((q.cqVisit idx midx prev).cqWrite pOld midx).next
        (((q.cqVisit idx midx prev).cqWrite pOld midx).next.get! idx.toNat) ∧
    ∀ h' : ChainPre ((q.cqVisit idx midx prev).cqWrite pOld midx).next
        (((q.cqVisit idx midx prev).cqWrite pOld midx).next.get! idx.toNat), leastW h' < leastW h := by
  have e := cqVisit_next q idx midx prev
  have h1 : ChainPre (q.cqVisit idx midx prev).next idx := by rw [e]; exact h
  obtain ⟨a, b⟩ := cqWrite_pre (q := q.cqVisit idx midx prev) (pOld := pOld) midx h1 hx
    (fun j hj' => by rw [e]; exact hj j hj')
  exact ⟨a, fun h' => by rw [← leastW_link_congr e h1 h]; exact b h'⟩

/-! ### Basic lemmas -/

theorem size_reassignLoop (next stamps : U32Vec) (idx stamp : UInt32) (h : ChainPre next idx) :
    (reassignLoop next stamps idx stamp h).1.size = stamps.size := by
  fun_induction reassignLoop next stamps idx stamp h with
  | case1 => rfl
  | case2 => rename_i ih; rw [ih]; rfl

theorem updateQueue_searchIdx (q : Queue) (idx : UInt32) :
    (q.updateQueue idx).searchIdx = idx := rfl

end Queue
end LeanKissat
