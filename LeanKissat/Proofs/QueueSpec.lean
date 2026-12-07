import LeanKissat.Proofs.Vec
import LeanKissat.Core.Queue

/-!
# The VMTF queue (`queue.c`, `inlinequeue.h`)

`QOK G q`: the search pointer, the last element and the links of every `G`-variable are
`DISCONNECT` or `G`-variables. The decision walk (`last_enqueued_unassigned_variable`) along
`prev` from the search pointer then only meets `G`-variables (or stops at a disconnected index).
-/

namespace LeanKissat
namespace Queue

/-- `DISCONNECT` or good. -/
def GoodD (G : UInt32 → Prop) (x : UInt32) : Prop := x = DISCONNECT ∨ G x

structure QOK (G : UInt32 → Prop) (q : Queue) : Prop where
  search : GoodD G q.searchIdx
  last : GoodD G q.last
  prev : ∀ v, G v → GoodD G (q.prev.get! v.toNat)
  next : ∀ v, G v → GoodD G (q.next.get! v.toNat)

theorem goodD_disc (G : UInt32 → Prop) : GoodD G DISCONNECT := Or.inl rfl

theorem QOK.congr {G G' : UInt32 → Prop} {q : Queue} (hG : ∀ x, G' x ↔ G x) (h : QOK G q) : QOK G' q := by
  have e : ∀ x, GoodD G' x ↔ GoodD G x := fun x => by unfold GoodD; rw [hG]
  exact ⟨(e _).mpr h.search, (e _).mpr h.last, fun v hv => (e _).mpr (h.prev v ((hG v).mp hv)),
    fun v hv => (e _).mpr (h.next v ((hG v).mp hv))⟩

/-- The links of good variables are good. -/
def LinksOK (G : UInt32 → Prop) (a : U32Vec) : Prop := ∀ v, G v → GoodD G (a.get! v.toNat)

theorem LinksOK.set {G : UInt32 → Prop} {a : U32Vec} (h : LinksOK G a) (n : Nat) {x : UInt32} (hx : GoodD G x) :
    LinksOK G (a.set! n x) := by
  intro v hv
  rw [U32Vec.get!_set!]; split
  · exact hx
  · exact h v hv

theorem QOK.mk' {G : UInt32 → Prop} {q : Queue} (h1 : GoodD G q.searchIdx) (h2 : GoodD G q.last)
    (h3 : LinksOK G q.prev) (h4 : LinksOK G q.next) : QOK G q := ⟨h1, h2, h3, h4⟩

theorem updateQueue_ok {G : UInt32 → Prop} {q : Queue} (h : QOK G q) {x : UInt32} (hx : GoodD G x) :
    QOK G (q.updateQueue x) := ⟨hx, h.last, h.prev, h.next⟩

theorem resetSearch_ok {G : UInt32 → Prop} {q : Queue} (h : QOK G q) : QOK G q.resetSearch :=
  updateQueue_ok h h.last

theorem addUnassignedBack_ok {G : UInt32 → Prop} {q : Queue} (h : QOK G q) {x : UInt32} (hx : G x) :
    QOK G (q.addUnassignedBack x) := by
  unfold addUnassignedBack; split
  · exact updateQueue_ok h (Or.inr hx)
  · exact h

theorem reassignStamps_ok {G : UInt32 → Prop} {q : Queue} (h : QOK G q) : QOK G q.reassignStamps := by
  obtain ⟨prev, next, stamps, first, last, stamp, searchIdx, searchStamp⟩ := q
  exact ⟨h.search, h.last, h.prev, h.next⟩

theorem dequeueLinks_fields (q : Queue) (i : UInt32) :
    (q.dequeueLinks i).searchIdx = q.searchIdx ∧
    (q.dequeueLinks i).last = (if DISCONNECTED (q.next.get! i.toNat) then q.prev.get! i.toNat else q.last) ∧
    (q.dequeueLinks i).prev = (if DISCONNECTED (q.next.get! i.toNat) then q.prev.set! i.toNat DISCONNECT
      else (q.prev.set! i.toNat DISCONNECT).set! (q.next.get! i.toNat).toNat (q.prev.get! i.toNat)) ∧
    (q.dequeueLinks i).next = (if DISCONNECTED (q.prev.get! i.toNat) then q.next.set! i.toNat DISCONNECT
      else (q.next.set! i.toNat DISCONNECT).set! (q.prev.get! i.toNat).toNat (q.next.get! i.toNat)) := by
  obtain ⟨prev, next, stamps, first, last, stamp, searchIdx, searchStamp⟩ := q
  unfold dequeueLinks
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (repeat' split) <;> rfl

theorem dequeueLinks_ok {G : UInt32 → Prop} {q : Queue} (h : QOK G q) {i : UInt32} (hi : G i) :
    QOK G (q.dequeueLinks i) := by
  obtain ⟨e1, e2, e3, e4⟩ := dequeueLinks_fields q i
  have hj : GoodD G (q.prev.get! i.toNat) := h.prev i hi
  have hk : GoodD G (q.next.get! i.toNat) := h.next i hi
  have p1 : LinksOK G (q.prev.set! i.toNat DISCONNECT) := LinksOK.set h.prev _ (goodD_disc G)
  have n1 : LinksOK G (q.next.set! i.toNat DISCONNECT) := LinksOK.set h.next _ (goodD_disc G)
  refine QOK.mk' (by rw [e1]; exact h.search) ?_ ?_ ?_
  · rw [e2]; split
    · exact hj
    · exact h.last
  · rw [e3]; split
    · exact p1
    · exact p1.set _ hj
  · rw [e4]; split
    · exact n1
    · exact n1.set _ hk

theorem setSearch_ok {G : UInt32 → Prop} {q : Queue} (h : QOK G q) {x : UInt32} (hx : GoodD G x) (st : UInt32) :
    QOK G { q with searchIdx := x, searchStamp := st } := by
  cases q; exact ⟨hx, h.last, h.prev, h.next⟩

theorem dequeue_ok {G : UInt32 → Prop} {q : Queue} (h : QOK G q) {i : UInt32} (hi : G i) :
    QOK G (q.dequeue i) := by
  unfold dequeue
  dsimp only
  apply fun h' => dequeueLinks_ok h' hi
  split
  · have hs : GoodD G (if (q.next.get! i.toNat == DISCONNECT) = true then q.prev.get! i.toNat
        else q.next.get! i.toNat) := by
      split
      · exact h.prev i hi
      · exact h.next i hi
    generalize (if (q.next.get! i.toNat == DISCONNECT) = true then q.prev.get! i.toNat
        else q.next.get! i.toNat) = S at hs ⊢
    split
    · exact setSearch_ok h (goodD_disc G) 0
    · exact updateQueue_ok h hs
  · exact h

theorem enqueueLinks_fields (q : Queue) (i : UInt32) :
    (q.enqueueLinks i).searchIdx = q.searchIdx ∧ (q.enqueueLinks i).last = i ∧
    (q.enqueueLinks i).prev = q.prev.set! i.toNat q.last ∧
    (q.enqueueLinks i).next = (if DISCONNECTED q.last then q.next else q.next.set! q.last.toNat i) := by
  obtain ⟨prev, next, stamps, first, last, stamp, searchIdx, searchStamp⟩ := q
  unfold enqueueLinks
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (repeat' split) <;> rfl

theorem enqueueLinks_ok {G : UInt32 → Prop} {q : Queue} (h : QOK G q) {i : UInt32} (hi : G i) :
    QOK G (q.enqueueLinks i) := by
  obtain ⟨e1, e2, e3, e4⟩ := enqueueLinks_fields q i
  refine QOK.mk' (by rw [e1]; exact h.search) (by rw [e2]; exact Or.inr hi) (by rw [e3]; exact LinksOK.set h.prev _ h.last) ?_
  rw [e4]; split
  · exact h.next
  · exact LinksOK.set h.next _ (Or.inr hi)

/-- Enqueuing a newly good variable. -/
theorem enqueue_ok {G G' : UInt32 → Prop} {q : Queue} (h : QOK G q) {i : UInt32} (hG : ∀ x, G x → G' x)
    (hG' : ∀ x, G' x → G x ∨ x = i) (hi : G' i) (hsz : i.toNat < q.prev.size ∧ i.toNat < q.next.size)
    (b : Bool) : QOK G' (q.enqueue i b) := by
  have hD : ∀ x, GoodD G x → GoodD G' x := fun x hx => hx.elim Or.inl (fun h' => Or.inr (hG x h'))
  have hL : ∀ a : U32Vec, i.toNat < a.size → LinksOK G a → LinksOK G' (a.set! i.toNat DISCONNECT) := by
    intro a hs ha v hv
    rw [U32Vec.get!_set!]; split
    · exact goodD_disc G'
    · rename_i hn
      rcases hG' v hv with h1 | h1
      · exact hD _ (ha v h1)
      · subst h1; exact absurd ⟨rfl, hs⟩ hn
  obtain ⟨prev, next, stamps, first, last, stamp, searchIdx, searchStamp⟩ := q
  unfold enqueue
  dsimp only
  have h1 : QOK G' ⟨prev.set! i.toNat DISCONNECT, next.set! i.toNat DISCONNECT, stamps, first, last, stamp, searchIdx, searchStamp⟩ :=
    QOK.mk' (hD _ h.search) (hD _ h.last) (hL _ hsz.1 h.prev) (hL _ hsz.2 h.next)
  have h2 := enqueueLinks_ok h1 hi
  split
  · exact updateQueue_ok h2 (Or.inr hi)
  · exact h2

theorem moveToFront_ok {G : UInt32 → Prop} {q : Queue} (h : QOK G q) {i : UInt32} (hi : G i) (b : Bool) :
    QOK G (q.moveToFront i b) := by
  unfold moveToFront
  split
  · exact h
  dsimp only
  have h1 : QOK G (if (b && q.searchIdx == i) = true then
      (if (!DISCONNECTED (q.prev.get! i.toNat)) = true then q.updateQueue (q.prev.get! i.toNat)
        else q.updateQueue (q.next.get! i.toNat)) else q) := by
    split
    · split
      · exact updateQueue_ok h (h.prev i hi)
      · exact updateQueue_ok h (h.next i hi)
    · exact h
  have h2 := enqueueLinks_ok (dequeueLinks_ok h1 hi) hi
  split
  · exact updateQueue_ok h2 (Or.inr hi)
  · exact h2

theorem enqueueLinks_sizes (q : Queue) (i : UInt32) :
    (q.enqueueLinks i).prev.size = q.prev.size ∧ (q.enqueueLinks i).next.size = q.next.size := by
  obtain ⟨-, -, e3, e4⟩ := enqueueLinks_fields q i
  rw [e3, e4]
  constructor
  · simp
  · split <;> simp

theorem dequeueLinks_sizes (q : Queue) (i : UInt32) :
    (q.dequeueLinks i).prev.size = q.prev.size ∧ (q.dequeueLinks i).next.size = q.next.size := by
  obtain ⟨-, -, e3, e4⟩ := dequeueLinks_fields q i
  rw [e3, e4]
  constructor
  · split <;> simp
  · split <;> simp

theorem moveToFront_sizes (q : Queue) (i : UInt32) (b : Bool) :
    (q.moveToFront i b).prev.size = q.prev.size ∧ (q.moveToFront i b).next.size = q.next.size := by
  unfold moveToFront
  split
  · exact ⟨rfl, rfl⟩
  dsimp only
  have h1 : ∀ q' : Queue, q'.prev = q.prev → q'.next = q.next →
      ((q'.dequeueLinks i).enqueueLinks i).prev.size = q.prev.size ∧
      ((q'.dequeueLinks i).enqueueLinks i).next.size = q.next.size := by
    intro q' e1 e2
    obtain ⟨a1, a2⟩ := enqueueLinks_sizes (q'.dequeueLinks i) i
    obtain ⟨b1, b2⟩ := dequeueLinks_sizes q' i
    rw [a1, a2, b1, b2, e1, e2]; exact ⟨rfl, rfl⟩
  have h2 := h1 (if (b && q.searchIdx == i) = true then
      (if (!DISCONNECTED (q.prev.get! i.toNat)) = true then q.updateQueue (q.prev.get! i.toNat)
        else q.updateQueue (q.next.get! i.toNat)) else q) (by split; split; all_goals rfl) (by split; split; all_goals rfl)
  split
  · exact h2
  · exact h2

theorem enqueue_sizes (q : Queue) (i : UInt32) (b : Bool) :
    (q.enqueue i b).prev.size = q.prev.size ∧ (q.enqueue i b).next.size = q.next.size := by
  obtain ⟨prev, next, stamps, first, last, stamp, searchIdx, searchStamp⟩ := q
  unfold enqueue
  dsimp only
  have := enqueueLinks_sizes ⟨prev.set! i.toNat DISCONNECT, next.set! i.toNat DISCONNECT, stamps, first, last, stamp,
    searchIdx, searchStamp⟩ i
  simp only [U32Vec.size_set!] at this
  split <;> exact this

/-- The decision walk stays on good variables. -/
theorem walkPrevAssigned_ok {G : UInt32 → Prop} (prev : U32Vec) (values : ByteArray) (hl : LinksOK G prev)
    (hv : values.get! (LIT DISCONNECT).toNat = 0) :
    ∀ (res : UInt32) (hw : WalkPre prev values res), GoodD G res →
      GoodD G (walkPrevAssigned prev values res hw) := by
  intro res hw
  fun_induction walkPrevAssigned prev values res hw with
  | case1 res hw hne ih =>
    intro h
    rcases h with hd | hg
    · rw [hd, hv] at hne; exact absurd hne (by decide)
    · exact ih (hl res hg)
  | case2 res hw hne => intro h; exact h

theorem lastEnqueued_links (q : Queue) (values : ByteArray) (hw) :
    (q.lastEnqueuedUnassigned values hw).2.prev = q.prev ∧ (q.lastEnqueuedUnassigned values hw).2.next = q.next := by
  unfold lastEnqueuedUnassigned
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem lastEnqueued_ok {G : UInt32 → Prop} {q : Queue} (h : QOK G q) (values : ByteArray) (hw)
    (hv : values.get! (LIT DISCONNECT).toNat = 0) :
    GoodD G (q.lastEnqueuedUnassigned values hw).1 ∧ QOK G (q.lastEnqueuedUnassigned values hw).2 := by
  unfold lastEnqueuedUnassigned
  dsimp only
  split
  · rename_i hne
    have hs : G q.searchIdx := by
      rcases h.search with hd | hg
      · rw [hd, hv] at hne; exact absurd hne (by decide)
      · exact hg
    have hw' := walkPrevAssigned_ok q.prev values h.prev hv _ (hw hne) (h.prev _ hs)
    exact ⟨hw', updateQueue_ok h hw'⟩
  · exact ⟨h.search, h⟩

theorem resizeVec_size (a : U32Vec) (n : Nat) (v : UInt32) : (resizeVec a n v).size = n := by
  fun_induction resizeVec a n v with
  | case1 a h ih => exact ih
  | case2 a h => simp [U32Vec.size_shrink]; omega

end Queue
end LeanKissat
