import LeanKissat.Proofs.QueueSpec

/-!
# The VMTF queue as a doubly linked list

`Linked link x L`: `L` is the list linked from `x` through `link`. `QLL A n q L`: the queue `q`
links exactly the variables `A` below `n` in both directions; the links of the other variables
are disconnected. `QL A n q`: some such list holds the search cursor. The queue operations keep it
(`QL.enqueue`, `QL.dequeue`, `QL.moveToFront`, …). Compaction traverses the list.
-/

namespace LeanKissat
namespace Queue

/-- `L` is the list linked from `x` through `link`, ending at `DISCONNECT`. -/
def Linked (link : U32Vec) : UInt32 → List UInt32 → Prop
  | x, [] => x = DISCONNECT
  | x, y :: L => x = y ∧ y.toNat < 2 ^ 31 ∧ Linked link (link.get! y.toNat) L

/-- A linked list ends: the chain from its start reaches `DISCONNECT`. -/
theorem Linked.chain {link : U32Vec} : ∀ {x : UInt32} {L : List UInt32}, Linked link x L → ChainPre link x
  | _, [], h => ⟨0, h⟩
  | _, _ :: _, ⟨h1, _, h3⟩ => by
    obtain ⟨n, hn⟩ := Linked.chain h3
    subst h1
    exact ⟨n + 1, (repeat_succ_start (fun y : UInt32 => link.get! y.toNat) n _).trans hn⟩

/-- The linked variables are connected (below `2^31`). -/
theorem Linked.small {link : U32Vec} : ∀ {x : UInt32} {L : List UInt32} {y : UInt32}, Linked link x L → y ∈ L →
    y.toNat < 2 ^ 31
  | _, [], _, _, hy => absurd hy List.not_mem_nil
  | _, z :: L, y, ⟨_, h2, h3⟩, hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h2
      · exact Linked.small h3 hy

theorem Linked.congr {link link' : U32Vec} : ∀ {x : UInt32} {L : List UInt32}, Linked link x L →
    (∀ y ∈ L, link'.get! y.toNat = link.get! y.toNat) → Linked link' x L
  | _, [], h, _ => h
  | _, y :: L, ⟨h1, h2, h3⟩, hc => ⟨h1, h2, by
      rw [hc y (List.mem_cons_self ..)]
      exact Linked.congr h3 (fun z hz => hc z (List.mem_cons_of_mem _ hz))⟩

theorem Linked.head {link : U32Vec} : ∀ {x : UInt32} {L : List UInt32}, Linked link x L →
    x = L.head?.getD DISCONNECT
  | _, [], h => h
  | _, _ :: _, ⟨h1, _, _⟩ => h1

theorem Linked.after {link : U32Vec} : ∀ {x : UInt32} (P : List UInt32) {y : UInt32} {Q : List UInt32},
    Linked link x (P ++ y :: Q) → Linked link (link.get! y.toNat) Q
  | _, [], _, _, ⟨_, _, h3⟩ => h3
  | _, _ :: P, _, _, ⟨_, _, h3⟩ => Linked.after P h3

theorem Linked.mem_lt {link : U32Vec} : ∀ {x : UInt32} {L : List UInt32}, Linked link x L →
    ∀ y ∈ L, y.toNat < 2 ^ 31
  | _, [], _, _, h => absurd h (by simp)
  | _, z :: L, ⟨_, h2, h3⟩, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h2
    · exact Linked.mem_lt h3 y hy

theorem disc_ne_of_lt {y : UInt32} (h : y.toNat < 2 ^ 31) : y ≠ DISCONNECT := by
  intro e; subst e; simp [DISCONNECT] at h

theorem disconnected_of_lt {y : UInt32} (h : y.toNat < 2 ^ 31) : DISCONNECTED y = false := by
  unfold DISCONNECTED; simp only [ge_iff_le, decide_eq_false_iff_not, UInt32.not_le]
  rw [UInt32.lt_iff_toNat_lt]; simp; omega

theorem disconnected_disc : DISCONNECTED DISCONNECT = true := by decide

/-- Appending `i` at the end. -/
theorem Linked.snoc {link : U32Vec} : ∀ {x : UInt32} {L : List UInt32} (hL : L ≠ []), Linked link x L → L.Nodup →
    ∀ {i : UInt32}, i ∉ L → i.toNat < 2 ^ 31 → link.get! i.toNat = DISCONNECT →
    (L.getLast hL).toNat < link.size →
    Linked (link.set! (L.getLast hL).toNat i) x (L ++ [i])
  | _, [], hL, _, _, _, _, _, _, _ => absurd rfl hL
  | _, [y], _, ⟨h1, h2, _⟩, _, i, hi, hi31, hd, hsz => by
    have hne' : y.toNat ≠ i.toNat := fun e => hi (by simp [UInt32.toNat_inj.mp e])
    simp only [List.getLast_singleton] at hsz ⊢
    refine ⟨h1, h2, ?_⟩
    rw [U32Vec.get!_set!_self _ _ _ hsz]
    refine ⟨rfl, hi31, ?_⟩
    rw [U32Vec.get!_set!_ne _ _ _ _ hne']; exact hd
  | _, y :: z :: L, _, ⟨h1, h2, h3⟩, hnd, i, hi, hi31, hd, hsz => by
    have hlast : (y :: z :: L).getLast (by simp) = (z :: L).getLast (by simp) := List.getLast_cons (by simp)
    rw [hlast] at hsz ⊢
    have hny : y ∉ z :: L := (List.nodup_cons.mp hnd).1
    have hne : y.toNat ≠ ((z :: L).getLast (by simp)).toNat := by
      intro e; apply hny; rw [UInt32.toNat_inj.mp e]; exact List.getLast_mem _
    refine ⟨h1, h2, ?_⟩
    rw [U32Vec.get!_set!_ne _ _ _ _ (Ne.symm hne)]
    exact Linked.snoc (by simp) h3 (List.nodup_cons.mp hnd).2 (fun h' => hi (List.mem_cons_of_mem _ h')) hi31 hd hsz

theorem Linked.single {link : U32Vec} {i : UInt32} (hi31 : i.toNat < 2 ^ 31) (hd : link.get! i.toNat = DISCONNECT) :
    Linked link i [i] := ⟨rfl, hi31, hd⟩

/-- Removing `i` from the list `A ++ i :: B`. -/
theorem Linked.remove {link : U32Vec} : ∀ {x : UInt32} (A : List UInt32) {i : UInt32} {B : List UInt32},
    Linked link x (A ++ i :: B) → (A ++ i :: B).Nodup → (∀ y ∈ A, y.toNat < link.size) →
    ∀ (hA : A ≠ []), Linked ((link.set! i.toNat DISCONNECT).set! (A.getLast hA).toNat (link.get! i.toNat)) x (A ++ B)
  | _, [], _, _, _, _, _, hA => absurd rfl hA
  | _, [y], i, B, ⟨h1, h2, h3⟩, hnd, hsz, _ => by
    simp only [List.getLast_singleton, List.singleton_append] at hsz ⊢
    have hyi : y ≠ i := fun e => by subst e; simp at hnd
    have hne : y.toNat ≠ i.toNat := fun e => hyi (UInt32.toNat_inj.mp e)
    refine ⟨h1, h2, ?_⟩
    have hy : y.toNat < (link.set! i.toNat DISCONNECT).size := by rw [U32Vec.size_set!]; exact hsz y (by simp)
    rw [U32Vec.get!_set!_self _ _ _ hy]
    obtain ⟨_, _, g3⟩ := h3
    have hnd' : (y :: i :: B).Nodup := hnd
    have hiB : i ∉ B := (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).1
    have hyB : y ∉ B := fun h' => (List.nodup_cons.mp hnd').1 (List.mem_cons_of_mem _ h')
    apply g3.congr
    intro z hz
    have hzi : i.toNat ≠ z.toNat := fun e => hiB (by rw [UInt32.toNat_inj.mp e]; exact hz)
    have hzy : y.toNat ≠ z.toNat := fun e => hyB (by rw [UInt32.toNat_inj.mp e]; exact hz)
    rw [U32Vec.get!_set!_ne _ _ _ _ hzy, U32Vec.get!_set!_ne _ _ _ _ hzi]
  | _, y :: w :: A, i, B, ⟨h1, h2, h3⟩, hnd, hsz, _ => by
    have hlast : (y :: w :: A).getLast (by simp) = (w :: A).getLast (by simp) := List.getLast_cons (by simp)
    rw [hlast]
    have hnd' : (y :: (w :: A ++ i :: B)).Nodup := hnd
    have hny : y ∉ w :: A ++ i :: B := (List.nodup_cons.mp hnd').1
    have hyl : y.toNat ≠ ((w :: A).getLast (by simp)).toNat := by
      intro e; apply hny; rw [UInt32.toNat_inj.mp e]; exact List.mem_append_left _ (List.getLast_mem _)
    have hyi : y.toNat ≠ i.toNat := by
      intro e; apply hny; rw [UInt32.toNat_inj.mp e]; simp
    refine ⟨h1, h2, ?_⟩
    rw [U32Vec.get!_set!_ne _ _ _ _ (Ne.symm hyl), U32Vec.get!_set!_ne _ _ _ _ (Ne.symm hyi)]
    exact Linked.remove (w :: A) h3 (List.nodup_cons.mp hnd').2 (fun z hz => hsz z (List.mem_cons_of_mem _ hz))
      (by simp)

/-- Removing the head `i` of the list `i :: B`. -/
theorem Linked.removeHead {link : U32Vec} {x i : UInt32} {B : List UInt32} (h : Linked link x (i :: B))
    (hnd : (i :: B).Nodup) : Linked (link.set! i.toNat DISCONNECT) (link.get! i.toNat) B := by
  obtain ⟨_, _, g3⟩ := h
  apply g3.congr
  intro z hz
  have hzi : i.toNat ≠ z.toNat := fun e => (List.nodup_cons.mp hnd).1 (by rw [UInt32.toNat_inj.mp e]; exact hz)
  rw [U32Vec.get!_set!_ne _ _ _ _ hzi]

theorem appendLink_first (q : Queue) (i : UInt32) :
    (q.appendLink i).first = if DISCONNECTED q.last then i else q.first := (appendLink_fields q i).2.2.2.2.1

theorem enqueueLinks_first (q : Queue) (i : UInt32) (h : EnqueuePre q i) :
    (q.enqueueLinks i h).first = if DISCONNECTED q.last then i else q.first :=
  (enqueueLinks_links q i h).2.2.1.trans (appendLink_first q i)

theorem appendLink_sizes (q : Queue) (i : UInt32) :
    (q.appendLink i).prev.size = q.prev.size ∧ (q.appendLink i).next.size = q.next.size := by
  obtain ⟨-, -, e3, e4, -⟩ := appendLink_fields q i
  rw [e3, e4]
  constructor
  · simp
  · split <;> simp

theorem dequeueLinks_first (q : Queue) (i : UInt32) :
    (q.dequeueLinks i).first = if DISCONNECTED (q.prev.get! i.toNat) then q.next.get! i.toNat else q.first := by
  obtain ⟨prev, next, stamps, first, last, stamp, searchIdx, searchStamp⟩ := q
  unfold dequeueLinks; dsimp only; (repeat' split) <;> rfl

/-- The doubly linked list of the queue holds exactly the variables `A` below `n`; the links of
  the other variables are disconnected. -/
structure QLL (A : Nat → Bool) (n : Nat) (q : Queue) (L : List UInt32) : Prop where
  fwd : Linked q.next q.first L
  bwd : Linked q.prev q.last L.reverse
  nodup : L.Nodup
  mem : ∀ x : UInt32, x ∈ L ↔ x.toNat < n ∧ A x.toNat = true
  outP : ∀ i < q.prev.size, ¬ (i < n ∧ A i = true) → q.prev.get! i = DISCONNECT
  outN : ∀ i < q.next.size, ¬ (i < n ∧ A i = true) → q.next.get! i = DISCONNECT
  size : n ≤ q.prev.size ∧ n ≤ q.next.size

/-- The list invariant of the queue, with the search cursor on the list. -/
def QL (A : Nat → Bool) (n : Nat) (q : Queue) : Prop :=
  ∃ L, QLL A n q L ∧ (q.searchIdx = DISCONNECT ∨ q.searchIdx ∈ L)

theorem QLL.lt {A : Nat → Bool} {n : Nat} {q : Queue} {L : List UInt32} (h : QLL A n q L) {x : UInt32}
    (hx : x ∈ L) : x.toNat < n := ((h.mem x).mp hx).1

theorem QLL.prev_lt {A : Nat → Bool} {n : Nat} {q : Queue} {L : List UInt32} (h : QLL A n q L) {x : UInt32}
    (hx : x ∈ L) : x.toNat < q.prev.size := by have := h.lt hx; have := h.size.1; omega

theorem QLL.next_lt {A : Nat → Bool} {n : Nat} {q : Queue} {L : List UInt32} (h : QLL A n q L) {x : UInt32}
    (hx : x ∈ L) : x.toNat < q.next.size := by have := h.lt hx; have := h.size.2; omega

theorem rev_head (L : List UInt32) (hL : L ≠ []) : L.reverse.head?.getD DISCONNECT = L.getLast hL := by
  rw [List.head?_reverse, List.getLast?_eq_some_getLast hL]; rfl

theorem QLL.congr_q {A : Nat → Bool} {n : Nat} {q q' : Queue} {L : List UInt32} (h : QLL A n q L)
    (hp : q'.prev = q.prev) (hn : q'.next = q.next) (hf : q'.first = q.first) (hl : q'.last = q.last) :
    QLL A n q' L := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
  exact ⟨by rw [hn, hf]; exact a1, by rw [hp, hl]; exact a2, a3, a4, by rw [hp]; exact a5, by rw [hn]; exact a6,
    by rw [hp, hn]; exact a7⟩

/-- The linking of `kissat_enqueue_links` appends a variable that is not on the list. -/
theorem QLL.appendLink {A A' : Nat → Bool} {n : Nat} {q : Queue} {L : List UInt32} (h : QLL A n q L)
    {i : UInt32} (hi31 : i.toNat < 2 ^ 31) (hi : i.toNat < n) (hAi : A i.toNat = false)
    (hA' : A' i.toNat = true) (hA'' : ∀ j, j ≠ i.toNat → A' j = A j) :
    QLL A' n (q.appendLink i) (L ++ [i]) := by
  obtain ⟨_, e2, e3, e4, -⟩ := appendLink_fields q i
  have e1 := appendLink_first q i
  have hiL : i ∉ L := fun h' => by rw [(h.mem i).mp h' |>.2] at hAi; simp at hAi
  have hpi : q.prev.get! i.toNat = DISCONNECT := h.outP _ (by have := h.size.1; omega) (by rw [hAi]; simp)
  have hni : q.next.get! i.toNat = DISCONNECT := h.outN _ (by have := h.size.2; omega) (by rw [hAi]; simp)
  have hlast := h.bwd.head
  refine ⟨?_, ?_, ?_, fun x => ?_, fun j hj hnj => ?_, fun j hj hnj => ?_, ?_⟩
  · rw [e1, e4]
    by_cases hL : L = []
    · subst hL
      have : q.last = DISCONNECT := h.bwd
      rw [this, ite_eq_left disconnected_disc, ite_eq_left disconnected_disc]
      exact Linked.single hi31 hni
    · have hl : q.last = L.getLast hL := by rw [hlast, rev_head L hL]
      have hlt := Linked.mem_lt h.fwd _ (List.getLast_mem hL)
      rw [hl, ite_eq_right (by rw [disconnected_of_lt hlt]; simp), ite_eq_right (by rw [disconnected_of_lt hlt]; simp)]
      exact Linked.snoc hL h.fwd h.nodup hiL hi31 hni (h.next_lt (List.getLast_mem hL))
  · rw [e2, e3, List.reverse_append]
    refine ⟨rfl, hi31, ?_⟩
    rw [U32Vec.get!_set!_self _ _ _ (by have := h.size.1; omega)]
    apply h.bwd.congr
    intro y hy
    have hne : i.toNat ≠ y.toNat := fun e => hiL (by rw [UInt32.toNat_inj.mp e]; exact List.mem_reverse.mp hy)
    rw [U32Vec.get!_set!_ne _ _ _ _ hne]
  · exact List.nodup_append.mpr ⟨h.nodup, by simp, fun a ha b hb => by
      simp at hb; subst hb; exact fun e => hiL (e ▸ ha)⟩
  · simp only [List.mem_append, List.mem_singleton]
    rw [h.mem x]
    by_cases hx : x = i
    · subst hx; simp [hi, hA']
    · have hx' : x.toNat ≠ i.toNat := fun e => hx (UInt32.toNat_inj.mp e)
      rw [hA'' _ hx']; simp [hx]
  · rw [e3] at hj ⊢
    rw [U32Vec.size_set!] at hj
    have hji : j ≠ i.toNat := fun e => hnj ⟨by rw [e]; exact hi, by rw [e]; exact hA'⟩
    rw [U32Vec.get!_set!_ne _ _ _ _ (Ne.symm hji)]
    exact h.outP j hj (by rw [← hA'' j hji]; exact hnj)
  · have hj' : j < q.next.size := by rw [← (appendLink_sizes q i).2]; exact hj
    rw [e4]
    have hji : j ≠ i.toNat := fun e => hnj ⟨by rw [e]; exact hi, by rw [e]; exact hA'⟩
    have hnA : ¬ (j < n ∧ A j = true) := by rw [← hA'' j hji]; exact hnj
    split
    · exact h.outN j hj' hnA
    · rename_i hd
      have hne : q.last.toNat ≠ j := by
        intro e
        by_cases hL : L = []
        · subst hL; have : q.last = DISCONNECT := h.bwd; rw [this] at hd; simp [disconnected_disc] at hd
        · have hl : q.last ∈ L := by rw [hlast, rev_head L hL]; exact List.getLast_mem _
          exact hnA ((h.mem _).mp hl |> fun h' => by rw [e] at h'; exact h')
      rw [U32Vec.get!_set!_ne _ _ _ _ hne]
      exact h.outN j hj' hnA
  · obtain ⟨s1, s2⟩ := appendLink_sizes q i
    exact ⟨by rw [s1]; exact h.size.1, by rw [s2]; exact h.size.2⟩

/-- `kissat_enqueue_links` appends a variable that is not on the list. -/
theorem QLL.enqueueLinks {A A' : Nat → Bool} {n : Nat} {q : Queue} {L : List UInt32} (h : QLL A n q L)
    {i : UInt32} (hi31 : i.toNat < 2 ^ 31) (hi : i.toNat < n) (hAi : A i.toNat = false)
    (hA' : A' i.toNat = true) (hA'' : ∀ j, j ≠ i.toNat → A' j = A j) (hc : EnqueuePre q i) :
    QLL A' n (q.enqueueLinks i hc) (L ++ [i]) := by
  obtain ⟨l1, l2, l3, l4, -⟩ := enqueueLinks_links q i hc
  exact (h.appendLink hi31 hi hAi hA' hA'').congr_q l1 l2 l3 l4

/-- Linking a variable that is not on the list keeps the `next` chain from `first` finite. -/
theorem QLL.enqueuePre {A : Nat → Bool} {n : Nat} {q : Queue} {L : List UInt32} (h : QLL A n q L)
    {i : UInt32} (hi31 : i.toNat < 2 ^ 31) (hi : i.toNat < n) (hAi : A i.toNat = false) : EnqueuePre q i :=
  (h.appendLink (A' := fun j => if j = i.toNat then true else A j) hi31 hi hAi (by simp)
    (fun j hj => by simp [hj])).fwd.chain

theorem nodup_rev {α : Type} {l : List α} (h : l.Nodup) : l.reverse.Nodup :=
  List.pairwise_reverse.mpr (h.imp (fun h' e => h' e.symm))

theorem erase_split {L P S : List UInt32} {i : UInt32} (hL : L = P ++ i :: S) (hnd : L.Nodup) : L.erase i = P ++ S := by
  subst hL
  have hiP : i ∉ P := fun h' => by
    have := List.nodup_append.mp hnd
    exact this.2.2 i h' i (List.mem_cons_self ..) rfl
  rw [List.erase_append_right _ hiP, List.erase_cons_head]

/-- `kissat_dequeue_links` removes a variable from the list. -/
theorem QLL.dequeueLinks {A A' : Nat → Bool} {n : Nat} {q : Queue} {L : List UInt32} (h : QLL A n q L)
    {i : UInt32} (hiL : i ∈ L) (hA' : A' i.toNat = false) (hA'' : ∀ j, j ≠ i.toNat → A' j = A j) :
    QLL A' n (q.dequeueLinks i) (L.erase i) := by
  obtain ⟨P, S, hPS⟩ := List.append_of_mem hiL
  have hE := erase_split hPS h.nodup
  rw [hE]
  have hnd := h.nodup
  rw [hPS] at hnd
  have hfwd := h.fwd
  rw [hPS] at hfwd
  have hbwd := h.bwd
  rw [hPS, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] at hbwd
  have hk : q.next.get! i.toNat = S.head?.getD DISCONNECT := (Linked.after P hfwd).head
  have hj : q.prev.get! i.toNat = P.reverse.head?.getD DISCONNECT := (Linked.after S.reverse hbwd).head
  have hndr : (S.reverse ++ i :: P.reverse).Nodup := by
    have := nodup_rev hnd
    rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] at this; exact this
  have hmemL : ∀ x, x ∈ P ++ S → x ∈ L := fun x hx => by
    rw [hPS]; rcases List.mem_append.mp hx with h' | h'
    · exact List.mem_append_left _ h'
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h')
  have hiPS : i ∉ P ++ S := by
    intro h'
    rcases List.mem_append.mp h' with h' | h'
    · exact (List.nodup_append.mp hnd).2.2 i h' i (List.mem_cons_self ..) rfl
    · exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 h'
  obtain ⟨_, e2, e3, e4⟩ := dequeueLinks_fields q i
  have e1 := dequeueLinks_first q i
  refine ⟨?_, ?_, ?_, fun x => ?_, fun j hjs hnj => ?_, fun j hjs hnj => ?_, ?_⟩
  · rw [e1, e4]
    by_cases hP : P = []
    · subst hP
      simp only [List.reverse_nil, List.head?_nil, Option.getD_none] at hj
      rw [hj, ite_eq_left disconnected_disc, ite_eq_left disconnected_disc, List.nil_append]
      exact Linked.removeHead hfwd hnd
    · have hj' : q.prev.get! i.toNat = P.getLast hP := by rw [hj, rev_head P hP]
      have hlt := Linked.mem_lt h.fwd _ (hmemL _ (List.mem_append_left _ (List.getLast_mem hP)))
      rw [hj', ite_eq_right (by rw [disconnected_of_lt hlt]; simp), ite_eq_right (by rw [disconnected_of_lt hlt]; simp)]
      exact Linked.remove P hfwd hnd (fun y hy => h.next_lt (hmemL _ (List.mem_append_left _ hy))) hP
  · rw [e2, e3, List.reverse_append]
    by_cases hS : S = []
    · subst hS
      simp only [List.head?_nil, Option.getD_none] at hk
      rw [hk, ite_eq_left disconnected_disc, ite_eq_left disconnected_disc, List.reverse_nil, List.nil_append]
      simp only [List.reverse_nil, List.nil_append] at hbwd hndr
      exact Linked.removeHead hbwd hndr
    · have hSr : S.reverse ≠ [] := by simpa using hS
      have hk' : q.next.get! i.toNat = S.reverse.getLast hSr := by
        rw [hk, List.getLast_reverse]; cases S with
        | nil => exact absurd rfl hS
        | cons a S' => rfl
      have hlt := Linked.mem_lt h.fwd _ (hmemL _ (List.mem_append_right _ (List.mem_reverse.mp (List.getLast_mem hSr))))
      rw [hk', ite_eq_right (by rw [disconnected_of_lt hlt]; simp), ite_eq_right (by rw [disconnected_of_lt hlt]; simp)]
      exact Linked.remove S.reverse hbwd hndr
        (fun y hy => h.prev_lt (hmemL _ (List.mem_append_right _ (List.mem_reverse.mp hy)))) hSr
  · exact (List.nodup_append.mpr ⟨(List.nodup_append.mp hnd).1, (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2,
      fun a ha b hb => (List.nodup_append.mp hnd).2.2 a ha b (List.mem_cons_of_mem _ hb)⟩)
  · constructor
    · intro hx
      have hxi : x ≠ i := fun e => hiPS (e ▸ hx)
      have hx' : x.toNat ≠ i.toNat := fun e => hxi (UInt32.toNat_inj.mp e)
      rw [hA'' _ hx']; exact (h.mem x).mp (hmemL x hx)
    · intro ⟨hxn, hxA⟩
      have hxi : x.toNat ≠ i.toNat := fun e => by rw [e, hA'] at hxA; simp at hxA
      rw [hA'' _ hxi] at hxA
      have hxL := (h.mem x).mpr ⟨hxn, hxA⟩
      rw [hPS] at hxL
      rcases List.mem_append.mp hxL with h' | h'
      · exact List.mem_append_left _ h'
      · rcases List.mem_cons.mp h' with h'' | h''
        · exact absurd (congrArg UInt32.toNat h'') hxi
        · exact List.mem_append_right _ h''
  · have hj2 : j < q.prev.size := by rw [← (dequeueLinks_sizes q i).1]; exact hjs
    rw [e3]
    by_cases hji : j = i.toNat
    · subst hji
      split
      · exact U32Vec.get!_set!_self _ _ _ hj2
      · rename_i hd
        have hne : (q.next.get! i.toNat).toNat ≠ i.toNat := by
          intro e; rw [hk] at e hd
          cases S with
          | nil => simp [disconnected_disc] at hd
          | cons a S' =>
            simp only [List.head?_cons, Option.getD_some] at e
            exact hiPS (List.mem_append_right _ (by rw [UInt32.toNat_inj.mp e]; simp))
        rw [U32Vec.get!_set!_ne _ _ _ _ hne]; exact U32Vec.get!_set!_self _ _ _ hj2
    · have hnA : ¬ (j < n ∧ A j = true) := by rw [← hA'' j hji]; exact hnj
      have hne : i.toNat ≠ j := Ne.symm hji
      split
      · rw [U32Vec.get!_set!_ne _ _ _ _ hne]; exact h.outP j hj2 hnA
      · rename_i hd
        have hne2 : (q.next.get! i.toNat).toNat ≠ j := by
          intro e
          apply hnA
          rw [hk] at e hd
          cases S with
          | nil => simp [disconnected_disc] at hd
          | cons a S' =>
            simp only [List.head?_cons, Option.getD_some] at e
            have := (h.mem a).mp (hmemL a (List.mem_append_right _ (by simp)))
            rw [e] at this; exact this
        rw [U32Vec.get!_set!_ne _ _ _ _ hne2, U32Vec.get!_set!_ne _ _ _ _ hne]; exact h.outP j hj2 hnA
  · have hj2 : j < q.next.size := by rw [← (dequeueLinks_sizes q i).2]; exact hjs
    rw [e4]
    by_cases hji : j = i.toNat
    · subst hji
      split
      · exact U32Vec.get!_set!_self _ _ _ hj2
      · rename_i hd
        have hne : (q.prev.get! i.toNat).toNat ≠ i.toNat := by
          intro e; rw [hj] at e hd
          cases hP : P.reverse with
          | nil => rw [hP] at hd; simp [disconnected_disc] at hd
          | cons a P' =>
            rw [hP] at e
            simp only [List.head?_cons, Option.getD_some] at e
            have ha : a ∈ P := List.mem_reverse.mp (by rw [hP]; simp)
            exact hiPS (List.mem_append_left _ (by rw [UInt32.toNat_inj.mp e] at ha; exact ha))
        rw [U32Vec.get!_set!_ne _ _ _ _ hne]; exact U32Vec.get!_set!_self _ _ _ hj2
    · have hnA : ¬ (j < n ∧ A j = true) := by rw [← hA'' j hji]; exact hnj
      have hne : i.toNat ≠ j := Ne.symm hji
      split
      · rw [U32Vec.get!_set!_ne _ _ _ _ hne]; exact h.outN j hj2 hnA
      · rename_i hd
        have hne2 : (q.prev.get! i.toNat).toNat ≠ j := by
          intro e
          apply hnA
          rw [hj] at e hd
          cases hP : P.reverse with
          | nil => rw [hP] at hd; simp [disconnected_disc] at hd
          | cons a P' =>
            rw [hP] at e
            simp only [List.head?_cons, Option.getD_some] at e
            have ha : a ∈ P := List.mem_reverse.mp (by rw [hP]; simp)
            have := (h.mem a).mp (hmemL a (List.mem_append_left _ ha))
            rw [e] at this; exact this
        rw [U32Vec.get!_set!_ne _ _ _ _ hne2, U32Vec.get!_set!_ne _ _ _ _ hne]; exact h.outN j hj2 hnA
  · obtain ⟨s1, s2⟩ := dequeueLinks_sizes q i
    exact ⟨by rw [s1]; exact h.size.1, by rw [s2]; exact h.size.2⟩

theorem QLL.congr_A {A A' : Nat → Bool} {n : Nat} {q : Queue} {L : List UInt32} (h : QLL A n q L)
    (hA : ∀ i < n, A' i = A i) : QLL A' n q L := by
  have e : ∀ i, (i < n ∧ A' i = true) ↔ (i < n ∧ A i = true) := fun i =>
    ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [← hA i h1]; exact h2⟩, fun ⟨h1, h2⟩ => ⟨h1, by rw [hA i h1]; exact h2⟩⟩
  exact ⟨h.fwd, h.bwd, h.nodup, fun x => (h.mem x).trans (e _).symm, fun i hi hn => h.outP i hi (by rw [← e]; exact hn),
    fun i hi hn => h.outN i hi (by rw [← e]; exact hn), h.size⟩

/-- The link of a list element is the next element or disconnected. -/
theorem Linked.link_mem {link : U32Vec} {x : UInt32} {L : List UInt32} (h : Linked link x L) {y : UInt32}
    (hy : y ∈ L) : link.get! y.toNat = DISCONNECT ∨ link.get! y.toNat ∈ L := by
  obtain ⟨P, S, rfl⟩ := List.append_of_mem hy
  have := (Linked.after P h).head
  cases S with
  | nil => left; simpa using this
  | cons a S' => right; simp only [List.head?_cons, Option.getD_some] at this; rw [this]; simp

theorem QL.updateQueue {A : Nat → Bool} {n : Nat} {q : Queue} {L : List UInt32} (h : QLL A n q L) {x : UInt32}
    (hx : x = DISCONNECT ∨ x ∈ L) : QL A n (q.updateQueue x) :=
  ⟨L, h.congr_q rfl rfl rfl rfl, by rw [updateQueue_searchIdx]; exact hx⟩

theorem QLL.last_mem {A : Nat → Bool} {n : Nat} {q : Queue} {L : List UInt32} (h : QLL A n q L) :
    q.last = DISCONNECT ∨ q.last ∈ L := by
  have := h.bwd.head
  by_cases hL : L = []
  · left; subst hL; simpa using this
  · right; rw [this, rev_head L hL]; exact List.getLast_mem hL

theorem QL.resetSearch {A : Nat → Bool} {n : Nat} {q : Queue} (h : QL A n q) : QL A n q.resetSearch := by
  obtain ⟨L, hL, _⟩ := h
  exact QL.updateQueue hL hL.last_mem

theorem QL.addUnassignedBack {A : Nat → Bool} {n : Nat} {q : Queue} (h : QL A n q) {i : UInt32}
    (hi : i.toNat < n) (hA : A i.toNat = true) : QL A n (q.addUnassignedBack i) := by
  obtain ⟨L, hL, hs⟩ := h
  unfold Queue.addUnassignedBack
  split
  · exact QL.updateQueue hL (Or.inr ((hL.mem i).mpr ⟨hi, hA⟩))
  · exact ⟨L, hL, hs⟩

theorem QL.reassignStamps {A : Nat → Bool} {n : Nat} {q : Queue} (h : QL A n q) (hc : ChainPre q.next q.first) :
    QL A n (q.reassignStamps hc) := by
  obtain ⟨L, hL, hs⟩ := h
  exact ⟨L, hL.congr_q rfl rfl rfl rfl, hs⟩

theorem walkPrev_mem {A : Nat → Bool} {n : Nat} {q : Queue} {L : List UInt32} (h : QLL A n q L)
    (values : ByteArray) (hv : values.get! (LIT DISCONNECT).toNat = 0) :
    ∀ (res : UInt32) (hw : WalkPre q.prev values res), (res = DISCONNECT ∨ res ∈ L) →
      walkPrevAssigned q.prev values res hw = DISCONNECT ∨ walkPrevAssigned q.prev values res hw ∈ L := by
  intro res hw
  fun_induction walkPrevAssigned q.prev values res hw with
  | case1 res hw hne ih =>
    intro hr
    apply ih
    rcases hr with rfl | hr
    · rw [hv] at hne; simp at hne
    · have := h.bwd.link_mem (List.mem_reverse.mpr hr)
      rcases this with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_reverse.mp h')
  | case2 res hw hne => intro hr; exact hr

theorem QL.lastEnqueued {A : Nat → Bool} {n : Nat} {q : Queue} (h : QL A n q) (values : ByteArray) (hw)
    (hv : values.get! (LIT DISCONNECT).toNat = 0) : QL A n (q.lastEnqueuedUnassigned values hw).2 := by
  obtain ⟨L, hL, hs⟩ := h
  unfold lastEnqueuedUnassigned
  dsimp only
  split
  · rename_i hne
    apply QL.updateQueue hL
    apply walkPrev_mem hL values hv
    rcases hs with e | hs
    · rw [e, hv] at hne; simp at hne
    · have := hL.bwd.link_mem (List.mem_reverse.mpr hs)
      rcases this with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_reverse.mp h')
  · exact ⟨L, hL, hs⟩

theorem QLL.congr_get {A : Nat → Bool} {n : Nat} {q q' : Queue} {L : List UInt32} (h : QLL A n q L)
    (hp : ∀ j, q'.prev.get! j = q.prev.get! j) (hn : ∀ j, q'.next.get! j = q.next.get! j)
    (hps : q'.prev.size = q.prev.size) (hns : q'.next.size = q.next.size)
    (hf : q'.first = q.first) (hl : q'.last = q.last) : QLL A n q' L :=
  ⟨by rw [hf]; exact h.fwd.congr (fun y _ => hn _), by rw [hl]; exact h.bwd.congr (fun y _ => hp _), h.nodup, h.mem,
    fun i hi hni => by rw [hp]; exact h.outP i (by rw [← hps]; exact hi) hni,
    fun i hi hni => by rw [hn]; exact h.outN i (by rw [← hns]; exact hi) hni, by rw [hps, hns]; exact h.size⟩

theorem set!_get!_same (a : U32Vec) (i : Nat) : ∀ j, (a.set! i (a.get! i)).get! j = a.get! j := by
  intro j; rw [U32Vec.get!_set!]; split
  · rename_i h; rw [h.1]
  · rfl

theorem enqueueLinks_search (q : Queue) (i : UInt32) (h : EnqueuePre q i) :
    (q.enqueueLinks i h).searchIdx = q.searchIdx :=
  (enqueueLinks_fields q i h).1
theorem dequeueLinks_search (q : Queue) (i : UInt32) : (q.dequeueLinks i).searchIdx = q.searchIdx :=
  (dequeueLinks_fields q i).1

/-- Disconnecting a variable that is not on the list (`kissat_enqueue`) keeps the list. -/
theorem QLL.detach {A : Nat → Bool} {n : Nat} {q : Queue} {L : List UInt32} (hL : QLL A n q L) {i : UInt32}
    (hi : i.toNat < n) (hAi : A i.toNat = false) : QLL A n (q.detach i) L := by
  have hpi : q.prev.get! i.toNat = DISCONNECT := hL.outP _ (by have := hL.size.1; omega) (by rw [hAi]; simp)
  have hni : q.next.get! i.toNat = DISCONNECT := hL.outN _ (by have := hL.size.2; omega) (by rw [hAi]; simp)
  obtain ⟨d1, d2, d3, d4, -⟩ := detach_fields q i
  exact hL.congr_get (fun j => by rw [d1, ← hpi]; exact set!_get!_same _ _ j)
    (fun j => by rw [d2, ← hni]; exact set!_get!_same _ _ j) (by rw [d1]; simp) (by rw [d2]; simp) d3 d4

/-- The precondition of `kissat_enqueue` of a variable that is not on the list. -/
theorem QL.enqueuePre {A : Nat → Bool} {n : Nat} {q : Queue} (h : QL A n q) {i : UInt32}
    (hi31 : i.toNat < 2 ^ 31) (hi : i.toNat < n) (hAi : A i.toNat = false) : EnqueuePre (q.detach i) i := by
  obtain ⟨L, hL, -⟩ := h
  exact (hL.detach hi hAi).enqueuePre hi31 hi hAi

/-- `kissat_enqueue` of a variable that is not on the list. -/
theorem QL.enqueue {A A' : Nat → Bool} {n : Nat} {q : Queue} (h : QL A n q) {i : UInt32}
    (hi31 : i.toNat < 2 ^ 31) (hi : i.toNat < n) (hAi : A i.toNat = false) (hA' : A' i.toNat = true) (hA'' : ∀ j, j ≠ i.toNat → A' j = A j)
    (b : Bool) (hc : EnqueuePre (q.detach i) i) : QL A' n (q.enqueue i b hc) := by
  obtain ⟨L, hL, hs⟩ := h
  unfold Queue.enqueue
  dsimp only
  have h1 := (hL.detach hi hAi).enqueueLinks hi31 hi hAi hA' hA'' hc
  have hs1 := enqueueLinks_search (q.detach i) i hc
  rw [(detach_fields q i).2.2.2.2.1] at hs1
  split
  · exact QL.updateQueue h1 (Or.inr (by simp))
  · refine ⟨_, h1, ?_⟩
    rw [hs1]; rcases hs with e | e
    · exact Or.inl e
    · exact Or.inr (List.mem_append_left _ e)

/-- `kissat_dequeue` of a variable on the list. -/
theorem QL.dequeue {A A' : Nat → Bool} {n : Nat} {q : Queue} (h : QL A n q) {i : UInt32}
    (hi : i.toNat < n) (hAi : A i.toNat = true) (hA' : A' i.toNat = false) (hA'' : ∀ j, j ≠ i.toNat → A' j = A j) :
    QL A' n (q.dequeue i) := by
  obtain ⟨L, hL, hs⟩ := h
  have hiL : i ∈ L := (hL.mem i).mpr ⟨hi, hAi⟩
  obtain ⟨P, S, hPS⟩ := List.append_of_mem hiL
  have hE := erase_split hPS hL.nodup
  have hfwd := hL.fwd
  rw [hPS] at hfwd
  have hbwd := hL.bwd
  rw [hPS, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] at hbwd
  have hk : q.next.get! i.toNat = S.head?.getD DISCONNECT := (Linked.after P hfwd).head
  have hj : q.prev.get! i.toNat = P.reverse.head?.getD DISCONNECT := (Linked.after S.reverse hbwd).head
  have hnd := hL.nodup
  rw [hPS] at hnd
  have hiPS : i ∉ P ++ S := by
    intro h'
    rcases List.mem_append.mp h' with h' | h'
    · exact (List.nodup_append.mp hnd).2.2 i h' i (List.mem_cons_self ..) rfl
    · exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 h'
  -- the search cursor moves away from `i`
  generalize hq1 : (if (q.searchIdx == i) = true then
      (if ((if (q.next.get! i.toNat == DISCONNECT) = true then q.prev.get! i.toNat else q.next.get! i.toNat) ==
        DISCONNECT) = true then { q with searchIdx := DISCONNECT, searchStamp := 0 }
      else q.updateQueue (if (q.next.get! i.toNat == DISCONNECT) = true then q.prev.get! i.toNat
        else q.next.get! i.toNat)) else q) = q1
  have hq1 : q1.prev = q.prev ∧ q1.next = q.next ∧ q1.first = q.first ∧ q1.last = q.last ∧
      (q1.searchIdx = DISCONNECT ∨ q1.searchIdx ∈ P ++ S) := by
    rw [← hq1]
    by_cases hsi : (q.searchIdx == i) = true
    · rw [ite_eq_left hsi]
      by_cases hk0 : (q.next.get! i.toNat == DISCONNECT) = true
      · rw [ite_eq_left hk0]
        by_cases hj0 : (q.prev.get! i.toNat == DISCONNECT) = true
        · rw [ite_eq_left hj0]; exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
        · rw [ite_eq_right hj0]
          refine ⟨rfl, rfl, rfl, rfl, Or.inr ?_⟩
          rw [updateQueue_searchIdx]
          rw [hj] at hj0 ⊢
          cases hP : P.reverse with
          | nil => rw [hP] at hj0; simp at hj0
          | cons a P' =>
            simp only [List.head?_cons, Option.getD_some]
            exact List.mem_append_left _ (List.mem_reverse.mp (by rw [hP]; simp))
      · rw [ite_eq_right hk0, ite_eq_right hk0]
        refine ⟨rfl, rfl, rfl, rfl, Or.inr ?_⟩
        rw [updateQueue_searchIdx, hk]
        rw [hk] at hk0
        cases S with
        | nil => simp at hk0
        | cons a S' => simp
    · rw [ite_eq_right hsi]
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      rcases hs with e | e
      · exact Or.inl e
      · right; rw [← hE]; exact (List.mem_erase_of_ne (by simpa using hsi)).mpr e
  obtain ⟨g1, g2, g3, g4, g5⟩ := hq1
  have hL1 : QLL A n q1 L := hL.congr_q g1 g2 g3 g4
  unfold Queue.dequeue
  dsimp only
  rw [hq1]
  refine ⟨L.erase i, hL1.dequeueLinks hiL hA' hA'', ?_⟩
  rw [dequeueLinks_search, hE]; exact g5

/-- The cursor update of `kissat_move_to_front` keeps the list. -/
theorem QLL.mtfCursor {A : Nat → Bool} {n : Nat} {q : Queue} {L : List UInt32} (hL : QLL A n q L)
    (hs : q.searchIdx = DISCONNECT ∨ q.searchIdx ∈ L) {i : UInt32} (hiL : i ∈ L) (b : Bool) :
    (q.mtfCursor i b).prev = q.prev ∧ (q.mtfCursor i b).next = q.next ∧ (q.mtfCursor i b).first = q.first ∧
      (q.mtfCursor i b).last = q.last ∧
      ((q.mtfCursor i b).searchIdx = DISCONNECT ∨ (q.mtfCursor i b).searchIdx ∈ L) := by
    unfold Queue.mtfCursor
    split
    · dsimp only; split
      · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        rw [updateQueue_searchIdx]
        rcases hL.bwd.link_mem (List.mem_reverse.mpr hiL) with h' | h'
        · exact Or.inl h'
        · exact Or.inr (List.mem_reverse.mp h')
      · exact ⟨rfl, rfl, rfl, rfl, by rw [updateQueue_searchIdx]; exact hL.fwd.link_mem hiL⟩
    · exact ⟨rfl, rfl, rfl, rfl, hs⟩

/-- The precondition of `kissat_move_to_front` of a variable on the list. -/
theorem QL.moveToFrontPre {A : Nat → Bool} {n : Nat} {q : Queue} (h : QL A n q) {i : UInt32}
    (hi : i.toNat < n) (hAi : A i.toNat = true) (b : Bool) : MoveToFrontPre q i b := by
  obtain ⟨L, hL, hs⟩ := h
  have hiL : i ∈ L := (hL.mem i).mpr ⟨hi, hAi⟩
  have hi31 : i.toNat < 2 ^ 31 := hL.fwd.small hiL
  obtain ⟨g1, g2, g3, g4, -⟩ := hL.mtfCursor hs hiL b
  have hL1 : QLL A n (q.mtfCursor i b) L := hL.congr_q g1 g2 g3 g4
  let A' : Nat → Bool := fun j => if j = i.toNat then false else A j
  have h2 := hL1.dequeueLinks (A' := A') hiL (by simp [A']) (fun j hj => by simp [A', hj])
  exact h2.enqueuePre hi31 hi (by simp [A'])

/-- `kissat_move_to_front` of a variable on the list. -/
theorem QL.moveToFront {A : Nat → Bool} {n : Nat} {q : Queue} (h : QL A n q) {i : UInt32}
    (hi : i.toNat < n) (hAi : A i.toNat = true) (b : Bool) (hc : MoveToFrontPre q i b) :
    QL A n (q.moveToFront i b hc) := by
  obtain ⟨L, hL, hs⟩ := h
  have hiL : i ∈ L := (hL.mem i).mpr ⟨hi, hAi⟩
  have hi31 : i.toNat < 2 ^ 31 := hL.fwd.small hiL
  unfold Queue.moveToFront
  split
  · exact ⟨L, hL, hs⟩
  dsimp only
  obtain ⟨g1, g2, g3, g4, g5⟩ := hL.mtfCursor hs hiL b
  have hL1 : QLL A n (q.mtfCursor i b) L := hL.congr_q g1 g2 g3 g4
  let A' : Nat → Bool := fun j => if j = i.toNat then false else A j
  have h2 := hL1.dequeueLinks (A' := A') hiL (by simp [A']) (fun j hj => by simp [A', hj])
  have h3 := h2.enqueueLinks (A' := A) hi31 hi (by simp [A']) hAi (fun j hj => by simp [A', hj]) hc
  have hmem : ∀ x, x ∈ L.erase i ++ [i] ↔ x ∈ L := fun x => by
    rw [List.mem_append, List.mem_singleton]
    constructor
    · rintro (h' | rfl)
      · exact List.mem_of_mem_erase h'
      · exact hiL
    · intro h'
      by_cases e : x = i
      · exact Or.inr e
      · exact Or.inl ((List.mem_erase_of_ne e).mpr h')
  have hs3 : (((q.mtfCursor i b).dequeueLinks i).enqueueLinks i hc).searchIdx = (q.mtfCursor i b).searchIdx := by
    rw [enqueueLinks_search, dequeueLinks_search]
  split
  · exact QL.updateQueue h3 (Or.inr ((hmem i).mpr hiL))
  · refine ⟨_, h3, ?_⟩
    rw [hs3]; rcases g5 with e | e
    · exact Or.inl e
    · exact Or.inr ((hmem _).mpr e)

theorem resizeVec_get (a : U32Vec) (m : Nat) (v : UInt32) (j : Nat) :
    (resizeVec a m v).get! j = if j < m then (if j < a.size then a.get! j else v) else 0 := by
  fun_induction resizeVec a m v with
  | case1 a h ih =>
    rw [ih, U32Vec.get!_push, U32Vec.size_push]
    by_cases h1 : j < m
    · simp only [h1, ite_true]
      by_cases h2 : j < a.size
      · simp [h2, show j < a.size + 1 by omega]
      · by_cases h3 : j = a.size
        · simp [h3]
        · simp [h2, show ¬ j < a.size + 1 by omega]
    · simp [h1]
  | case2 a h =>
    rw [U32Vec.get!_shrink]
    by_cases h1 : j < m
    · simp [h1, show j < a.size by omega]
    · simp [h1]

theorem resizeLinks_fields (q : Queue) (m : Nat) :
    (q.resizeLinks m).prev = resizeVec q.prev m DISCONNECT ∧ (q.resizeLinks m).next = resizeVec q.next m DISCONNECT ∧
    (q.resizeLinks m).first = q.first ∧ (q.resizeLinks m).last = q.last ∧
    (q.resizeLinks m).searchIdx = q.searchIdx := by
  cases q; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Reallocating the links to at least `n` variables. -/
theorem QL.resizeLinks {A : Nat → Bool} {n : Nat} {q : Queue} (h : QL A n q) {m : Nat} (hm : n ≤ m) :
    QL A n (q.resizeLinks m) := by
  obtain ⟨L, hL, hs⟩ := h
  obtain ⟨f1, f2, f3, f4, f5⟩ := resizeLinks_fields q m
  have hp : ∀ y ∈ L, (resizeVec q.prev m DISCONNECT).get! y.toNat = q.prev.get! y.toNat := fun y hy => by
    rw [resizeVec_get, ite_eq_left (by have := hL.lt hy; omega), ite_eq_left (hL.prev_lt hy)]
  have hn : ∀ y ∈ L, (resizeVec q.next m DISCONNECT).get! y.toNat = q.next.get! y.toNat := fun y hy => by
    rw [resizeVec_get, ite_eq_left (by have := hL.lt hy; omega), ite_eq_left (hL.next_lt hy)]
  refine ⟨L, ⟨by rw [f2, f3]; exact hL.fwd.congr hn, by rw [f1, f4]; exact hL.bwd.congr (fun y hy => hp y (List.mem_reverse.mp hy)),
    hL.nodup, hL.mem, fun i hi hni => ?_, fun i hi hni => ?_, ?_⟩, by rw [f5]; exact hs⟩
  · rw [f1, resizeVec_size] at hi; rw [f1, resizeVec_get, ite_eq_left hi]
    split
    · exact hL.outP i (by assumption) hni
    · rfl
  · rw [f2, resizeVec_size] at hi; rw [f2, resizeVec_get, ite_eq_left hi]
    split
    · exact hL.outN i (by assumption) hni
    · rfl
  · rw [f1, f2, resizeVec_size, resizeVec_size]; exact ⟨hm, hm⟩

/-- One more variable that is not on the list. -/
theorem QL.succ {A : Nat → Bool} {n : Nat} {q : Queue} (h : QL A n q) (hA : A n = false)
    (hsz : n + 1 ≤ q.prev.size ∧ n + 1 ≤ q.next.size) : QL A (n + 1) q := by
  obtain ⟨L, hL, hs⟩ := h
  have e : ∀ i, (i < n + 1 ∧ A i = true) ↔ (i < n ∧ A i = true) := fun i => by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_cases e : i = n
      · subst e; rw [hA] at h2; simp at h2
      · omega
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  exact ⟨L, ⟨hL.fwd, hL.bwd, hL.nodup, fun x => (hL.mem x).trans (e _).symm,
    fun i hi hni => hL.outP i hi (by rw [← e]; exact hni), fun i hi hni => hL.outN i hi (by rw [← e]; exact hni),
    hsz⟩, hs⟩

/-- The empty queue. -/
theorem QL.empty {A : Nat → Bool} {q : Queue} (hf : q.first = DISCONNECT) (hl : q.last = DISCONNECT)
    (hs : q.searchIdx = DISCONNECT) (hp : ∀ i < q.prev.size, q.prev.get! i = DISCONNECT)
    (hn : ∀ i < q.next.size, q.next.get! i = DISCONNECT) : QL A 0 q :=
  ⟨[], ⟨by rw [hf]; rfl, by rw [hl]; rfl, List.nodup_nil, fun x => by simp,
    fun i hi _ => hp i hi, fun i hi _ => hn i hi, ⟨Nat.zero_le _, Nat.zero_le _⟩⟩, Or.inl hs⟩

theorem QL.congr_A {A A' : Nat → Bool} {n : Nat} {q : Queue} (h : QL A n q) (hA : ∀ i < n, A' i = A i) :
    QL A' n q := by
  obtain ⟨L, hL, hs⟩ := h; exact ⟨L, hL.congr_A hA, hs⟩

/-- An empty list for `n` variables is an empty list for none. -/
theorem QL.zero_of_none {A : Nat → Bool} {n : Nat} {q : Queue} (h : QL (fun _ => false) n q) : QL A 0 q := by
  obtain ⟨L, hL, hs⟩ := h
  have hL0 : L = [] := by
    cases L with
    | nil => rfl
    | cons x L => exact absurd ((hL.mem x).mp (List.mem_cons_self ..)).2 (by simp)
  subst hL0
  exact ⟨[], ⟨hL.fwd, hL.bwd, hL.nodup, fun x => by simp, fun i hi _ => hL.outP i hi (by simp),
    fun i hi _ => hL.outN i hi (by simp), ⟨Nat.zero_le _, Nat.zero_le _⟩⟩, hs⟩

/-- Adding variables that are not on the list. -/
theorem QL.extend {A : Nat → Bool} {q : Queue} {m : Nat} (h : QL A m q) :
    ∀ n, m ≤ n → (∀ i, m ≤ i → i < n → A i = false) → n ≤ q.prev.size ∧ n ≤ q.next.size → QL A n q := by
  intro n
  induction n with
  | zero => intro hmn _ _; rw [show m = 0 by omega] at h; exact h
  | succ k ih =>
    intro hmn hA hsz
    by_cases e : m = k + 1
    · rw [← e]; exact h
    · exact (ih (by omega) (fun i h1 h2 => hA i h1 (by omega)) ⟨by omega, by omega⟩).succ
        (hA k (by omega) (by omega)) hsz

/-- The links of a fresh queue resized to `n` variables: no variable is on the list. -/
theorem QL.init_resize {A : Nat → Bool} (n : Nat) (hA : ∀ i < n, A i = false) :
    QL A n (({} : Queue).init.resizeLinks n) := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := resizeLinks_fields ({} : Queue).init n
  have hd : ∀ v : U32Vec, v.size = 0 → ∀ i < (resizeVec v n DISCONNECT).size,
      (resizeVec v n DISCONNECT).get! i = DISCONNECT := by
    intro v hv i hi
    rw [resizeVec_size] at hi
    rw [resizeVec_get, ite_eq_left hi, ite_eq_right (by omega)]
  have h0 : QL A 0 (({} : Queue).init.resizeLinks n) :=
    QL.empty (by rw [f3]; rfl) (by rw [f4]; rfl) (by rw [f5]; rfl)
      (by rw [f1]; exact hd _ rfl) (by rw [f2]; exact hd _ rfl)
  refine h0.extend n (Nat.zero_le _) (fun i _ hi => hA i hi) ?_
  rw [f1, f2, resizeVec_size, resizeVec_size]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

end Queue
end LeanKissat
