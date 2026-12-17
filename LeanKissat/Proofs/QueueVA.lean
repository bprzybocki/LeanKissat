import LeanKissat.Proofs.QueueList


/-!
# The VMTF queue search invariant on the queue

C keeps the search cursor of the decision queue at or after the last unassigned enqueued variable
(`kissat_update_queue` in `add_unassigned_variable_back_to_queue`, `kissat_enqueue`,
`kissat_dequeue`, `kissat_move_to_front`). On the list `L` of the queue (`QVL`): the focused-mode condition
becomes "every variable after the search cursor on `L` is assigned" (`fwd`), which does not
depend on the stamps. `QVA` packs `QVL` with the list invariant `QLL`.

The queue operations keep `QVA`: dequeuing (`QVA.dequeue`), moving to the front
(`QVA.moveToFront`, including the reassignment of the stamps), enqueuing (`QVA.enqueue`),
putting back unassigned variables (`QVA.addBack`), resetting the search cursor
(`QVA.resetSearch`) and the walk of `last_enqueued_unassigned_variable` (`QVA.lastEnqueued`).
The walk finds an unassigned variable within its fuel (`walk_spec`).
-/

namespace LeanKissat
namespace Queue

/-! ### Order on a list -/

/-- `x` occurs strictly before `y` in the list. -/
def Prec : List UInt32 → UInt32 → UInt32 → Prop
  | [], _, _ => False
  | z :: L, x, y => (z = x ∧ y ∈ L) ∨ Prec L x y

theorem prec_mem : ∀ {L : List UInt32} {x y : UInt32}, Prec L x y → x ∈ L ∧ y ∈ L
  | [], _, _, h => absurd h id
  | z :: L, x, y, h => by
    rcases h with ⟨rfl, hy⟩ | h
    · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hy⟩
    · obtain ⟨h1, h2⟩ := prec_mem h
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

theorem prec_pairwise {R : UInt32 → UInt32 → Prop} :
    ∀ {L : List UInt32} {x y : UInt32}, L.Pairwise R → Prec L x y → R x y
  | [], _, _, _, h => absurd h id
  | z :: L, x, y, hp, h => by
    rw [List.pairwise_cons] at hp
    rcases h with ⟨rfl, hy⟩ | h
    · exact hp.1 y hy
    · exact prec_pairwise hp.2 h

theorem prec_total : ∀ {L : List UInt32} {x y : UInt32}, x ∈ L → y ∈ L → x ≠ y → Prec L x y ∨ Prec L y x
  | [], _, _, hx, _, _ => absurd hx List.not_mem_nil
  | z :: L, x, y, hx, hy, hne => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hne
      · exact Or.inl (Or.inl ⟨rfl, hy'⟩)
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inr (Or.inl ⟨rfl, hx'⟩)
      · rcases prec_total hx' hy' hne with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)

theorem prec_append : ∀ {A B : List UInt32} {x y : UInt32},
    Prec (A ++ B) x y ↔ Prec A x y ∨ (x ∈ A ∧ y ∈ B) ∨ Prec B x y
  | [], B, x, y => by simp [Prec]
  | z :: A, B, x, y => by
    show ((z = x ∧ y ∈ A ++ B) ∨ Prec (A ++ B) x y) ↔ ((z = x ∧ y ∈ A) ∨ Prec A x y) ∨ (x ∈ z :: A ∧ y ∈ B) ∨ Prec B x y
    rw [prec_append]
    constructor
    · rintro (⟨rfl, hy⟩ | h | ⟨hx, hy⟩ | h)
      · rcases List.mem_append.mp hy with hy | hy
        · exact Or.inl (Or.inl ⟨rfl, hy⟩)
        · exact Or.inr (Or.inl ⟨List.mem_cons_self .., hy⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl ⟨List.mem_cons_of_mem _ hx, hy⟩)
      · exact Or.inr (Or.inr h)
    · rintro ((⟨rfl, hy⟩ | h) | ⟨hx, hy⟩ | h)
      · exact Or.inl ⟨rfl, List.mem_append_left _ hy⟩
      · exact Or.inr (Or.inl h)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl ⟨rfl, List.mem_append_right _ hy⟩
        · exact Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))
      · exact Or.inr (Or.inr (Or.inr h))

theorem prec_single (a x y : UInt32) : ¬ Prec [a] x y := by
  intro h; rcases h with ⟨_, h⟩ | h
  · exact List.not_mem_nil h
  · exact h

/-- Removing an element keeps the order of the others. -/
theorem prec_of_erase {P Q : List UInt32} {i x y : UInt32} (h : Prec (P ++ Q) x y) : Prec (P ++ i :: Q) x y := by
  rw [prec_append] at h ⊢
  rcases h with h | ⟨hx, hy⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨hx, List.mem_cons_of_mem _ hy⟩)
  · exact Or.inr (Or.inr (Or.inr h))

/-- On a list sorted by `f` (strictly), `f` orders the elements as the list. -/
theorem lt_iff_prec {f : UInt32 → Nat} {L : List UInt32} (hs : L.Pairwise (fun x y => f x < f y))
    {x y : UInt32} (hx : x ∈ L) (hy : y ∈ L) : f x < f y ↔ Prec L x y := by
  constructor
  · intro hlt
    have hne : x ≠ y := fun e => by subst e; omega
    rcases prec_total hx hy hne with h | h
    · exact h
    · have := prec_pairwise hs h; omega
  · exact prec_pairwise hs

/-! ### Uniqueness of the linked list -/

theorem Linked.unique {link : U32Vec} : ∀ {x : UInt32} {L L' : List UInt32}, Linked link x L → Linked link x L' → L = L'
  | _, [], [], _, _ => rfl
  | _, [], y :: L', h, ⟨h1, h2, _⟩ => by
    exfalso; have : (y : UInt32) = DISCONNECT := by rw [← h1]; exact h
    exact disc_ne_of_lt h2 this
  | _, y :: L, [], ⟨h1, h2, _⟩, h => by
    exfalso; have : (y : UInt32) = DISCONNECT := by rw [← h1]; exact h
    exact disc_ne_of_lt h2 this
  | _, y :: L, z :: L', ⟨h1, _, h3⟩, ⟨g1, _, g3⟩ => by
    have e : y = z := h1.symm.trans g1
    subst e
    rw [Linked.unique h3 g3]

theorem QLL.unique {A : Nat → Bool} {n : Nat} {q : Queue} {L L' : List UInt32} (h : QLL A n q L)
    (h' : QLL A n q L') : L' = L := Linked.unique h'.fwd h.fwd

theorem nodup_map_toNat : ∀ {L : List UInt32}, L.Nodup → (L.map UInt32.toNat).Nodup
  | [], _ => List.nodup_nil
  | x :: L, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_toNat h.2⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hm
    exact h.1 (by rw [← UInt32.toNat_inj.mp e]; exact hy)

theorem QLL.length_le {A : Nat → Bool} {n : Nat} {q : Queue} {L : List UInt32} (h : QLL A n q L) :
    L.length ≤ n := by
  have hsub : L.map UInt32.toNat ⊆ List.range n := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact List.mem_range.mpr (h.lt hx)
  have hnd : (L.map UInt32.toNat).Nodup :=
    nodup_map_toNat h.nodup
  have := List.Nodup.length_le_of_subset hnd hsub
  simpa using this

theorem QLL.length_small {A : Nat → Bool} {n : Nat} {q : Queue} {L : List UInt32} (h : QLL A n q L) :
    L.length ≤ 2 ^ 31 := by
  have hsub : L.map UInt32.toNat ⊆ List.range (2 ^ 31) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact List.mem_range.mpr (h.fwd.small hx)
  have := List.Nodup.length_le_of_subset (nodup_map_toNat h.nodup) hsub
  simpa using this

/-! ### The search invariant on the list -/

/-- The stamp of a variable index. -/
@[inline] def st (q : Queue) (x : UInt32) : Nat := (q.stamps.get! x.toNat).toNat

/-- The search invariant of the queue `q` with list `L` (`S`: assigned variables, `stb`: stable mode). -/
structure QVL (S : Nat → Bool) (stb : Bool) (q : Queue) (L : List UInt32) : Prop where
  sorted : L.Pairwise (fun x y => q.st x < q.st y)
  top : ∀ x ∈ L, q.stamps.get! x.toNat ≤ q.stamp
  pos : ∀ x ∈ L, 0 < q.stamps.get! x.toNat
  sstamp : q.searchIdx ≠ DISCONNECT → q.searchStamp = q.stamps.get! q.searchIdx.toNat
  dzero : q.searchIdx = DISCONNECT → q.searchStamp = 0
  fwd : stb = false → ∀ v, Prec L q.searchIdx v → S v.toNat = true
  dall : stb = false → q.searchIdx = DISCONNECT → ∀ v ∈ L, S v.toNat = true

/-- The list invariant and the search invariant of the queue. -/
def QVA (A : Nat → Bool) (n : Nat) (S : Nat → Bool) (stb : Bool) (q : Queue) : Prop :=
  ∃ L, QLL A n q L ∧ (q.searchIdx = DISCONNECT ∨ q.searchIdx ∈ L) ∧ QVL S stb q L

theorem QVA.ql {A : Nat → Bool} {n : Nat} {S : Nat → Bool} {stb : Bool} {q : Queue} (h : QVA A n S stb q) :
    QL A n q := by
  obtain ⟨L, h1, h2, _⟩ := h; exact ⟨L, h1, h2⟩

theorem stamps_lt_iff {q : Queue} {x y : UInt32} : q.stamps.get! x.toNat < q.stamps.get! y.toNat ↔ q.st x < q.st y :=
  UInt32.lt_iff_toNat_lt

/-- The stamped size: a positive stamp is in range. -/
theorem lt_size_of_pos {a : U32Vec} {i : Nat} (h : 0 < a.get! i) : i < a.size := by
  rw [U32Vec.get!_eq] at h
  split at h
  · assumption
  · exact absurd h (by decide)

theorem QVL.mono {S S' : Nat → Bool} {stb : Bool} {q : Queue} {L : List UInt32} (h : QVL S stb q L)
    (hS : ∀ v ∈ L, S v.toNat = true → S' v.toNat = true) : QVL S' stb q L :=
  ⟨h.sorted, h.top, h.pos, h.sstamp, h.dzero, fun hs v hv => hS v (prec_mem hv).2 (h.fwd hs v hv),
    fun hs hd v hv => hS v hv (h.dall hs hd v hv)⟩

theorem QVA.mono {A : Nat → Bool} {n : Nat} {S S' : Nat → Bool} {stb : Bool} {q : Queue} (h : QVA A n S stb q)
    (hS : ∀ v, v < n → A v = true → S v = true → S' v = true) : QVA A n S' stb q := by
  obtain ⟨L, h1, h2, h3⟩ := h
  exact ⟨L, h1, h2, h3.mono (fun v hv => hS _ (h1.lt hv) ((h1.mem v).mp hv).2)⟩

theorem QVA.congr_A {A A' : Nat → Bool} {n : Nat} {S : Nat → Bool} {stb : Bool} {q : Queue} (h : QVA A n S stb q)
    (hA : ∀ i < n, A' i = A i) : QVA A' n S stb q := by
  obtain ⟨L, h1, h2, h3⟩ := h
  exact ⟨L, h1.congr_A hA, h2, h3⟩

/-- Leaving focused mode. -/
theorem QVA.stable {A : Nat → Bool} {n : Nat} {S : Nat → Bool} {stb : Bool} {q : Queue} (h : QVA A n S stb q) :
    QVA A n S true q := by
  obtain ⟨L, h1, h2, h3⟩ := h
  exact ⟨L, h1, h2, ⟨h3.sorted, h3.top, h3.pos, h3.sstamp, h3.dzero,
    fun e => absurd e (by decide), fun e => absurd e (by decide)⟩⟩


theorem QVA.small {A : Nat → Bool} {n : Nat} {S : Nat → Bool} {stb : Bool} {q : Queue} (h : QVA A n S stb q)
    {x : UInt32} (hx : x.toNat < n) (hA : A x.toNat = true) : x.toNat < 2 ^ 31 := by
  obtain ⟨L, hL, _, _⟩ := h
  exact hL.fwd.small ((hL.mem x).mpr ⟨hx, hA⟩)

/-- In stable mode the search condition is vacuous. -/
theorem QVA.anyS {A : Nat → Bool} {n : Nat} {S S' : Nat → Bool} {q : Queue} (h : QVA A n S true q) :
    QVA A n S' true q := by
  obtain ⟨L, h1, h2, h3⟩ := h
  exact ⟨L, h1, h2, ⟨h3.sorted, h3.top, h3.pos, h3.sstamp, h3.dzero,
    fun e => absurd e (by decide), fun e => absurd e (by decide)⟩⟩

/-- With every listed variable assigned the focused-mode condition holds. -/
theorem QVA.focus_of_all {A : Nat → Bool} {n : Nat} {S : Nat → Bool} {stb : Bool} {q : Queue}
    (h : QVA A n S stb q) (hall : ∀ v, v < n → A v = true → S v = true) : QVA A n S false q := by
  obtain ⟨L, h1, h2, h3⟩ := h
  have hL : ∀ v ∈ L, S v.toNat = true := fun v hv => hall _ (h1.lt hv) ((h1.mem v).mp hv).2
  exact ⟨L, h1, h2, ⟨h3.sorted, h3.top, h3.pos, h3.sstamp, h3.dzero,
    fun _ v hv => hL v (prec_mem hv).2, fun _ _ v hv => hL v hv⟩⟩

/-- A queue linking no variable. -/
theorem QVA.ofEmpty {A : Nat → Bool} {n : Nat} {S : Nat → Bool} {stb : Bool} {q : Queue} (h : QL A n q)
    (hA : ∀ i < n, A i = false) (hz : q.searchStamp = 0) : QVA A n S stb q := by
  obtain ⟨L, hL, hc⟩ := h
  have hL0 : L = [] := by
    cases L with
    | nil => rfl
    | cons x L' =>
      exfalso
      have := (hL.mem x).mp (List.mem_cons_self ..)
      rw [hA _ this.1] at this; simp at this
  subst hL0
  refine ⟨[], hL, hc, ⟨List.Pairwise.nil, fun x hx => absurd hx List.not_mem_nil,
    fun x hx => absurd hx List.not_mem_nil, fun hne => ?_, fun _ => hz, fun _ v hv => absurd hv id,
    fun _ _ v hv => absurd hv List.not_mem_nil⟩⟩
  rcases hc with e | e
  · exact absurd e hne
  · exact absurd e List.not_mem_nil

/-- A new inactive variable. -/
theorem QVA.succ {A : Nat → Bool} {n : Nat} {S : Nat → Bool} {stb : Bool} {q : Queue} (h : QVA A n S stb q)
    (hA : A n = false) (hsz : n + 1 ≤ q.prev.size ∧ n + 1 ≤ q.next.size) : QVA A (n + 1) S stb q := by
  obtain ⟨L, hL, hs, hq⟩ := h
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
    hsz⟩, hs, hq⟩

theorem QLL.resizeLinks {A : Nat → Bool} {n : Nat} {q : Queue} {L : List UInt32} (hL : QLL A n q L) {m : Nat}
    (hm : n ≤ m) : QLL A n (q.resizeLinks m) L := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := resizeLinks_fields q m
  have hp : ∀ y ∈ L, (resizeVec q.prev m DISCONNECT).get! y.toNat = q.prev.get! y.toNat := fun y hy => by
    rw [resizeVec_get, ite_eq_left (by have := hL.lt hy; omega), ite_eq_left (hL.prev_lt hy)]
  have hn : ∀ y ∈ L, (resizeVec q.next m DISCONNECT).get! y.toNat = q.next.get! y.toNat := fun y hy => by
    rw [resizeVec_get, ite_eq_left (by have := hL.lt hy; omega), ite_eq_left (hL.next_lt hy)]
  refine ⟨by rw [f2, f3]; exact hL.fwd.congr hn, by rw [f1, f4]; exact hL.bwd.congr (fun y hy => hp y (List.mem_reverse.mp hy)),
    hL.nodup, hL.mem, fun i hi hni => ?_, fun i hi hni => ?_, ?_⟩
  · rw [f1, resizeVec_size] at hi; rw [f1, resizeVec_get, ite_eq_left hi]
    split
    · exact hL.outP i (by assumption) hni
    · rfl
  · rw [f2, resizeVec_size] at hi; rw [f2, resizeVec_get, ite_eq_left hi]
    split
    · exact hL.outN i (by assumption) hni
    · rfl
  · rw [f1, f2, resizeVec_size, resizeVec_size]; exact ⟨hm, hm⟩

/-- Reallocating the links keeps the search invariant. -/
theorem QVA.resizeLinks {A : Nat → Bool} {n : Nat} {S : Nat → Bool} {stb : Bool} {q : Queue}
    (h : QVA A n S stb q) {m : Nat} (hm : n ≤ m) : QVA A n S stb (q.resizeLinks m) := by
  obtain ⟨L, hL, hs, hq⟩ := h
  have hst : (q.resizeLinks m).stamps = resizeVec q.stamps m 0 := by cases q; rfl
  have hk : (q.resizeLinks m).stamp = q.stamp ∧ (q.resizeLinks m).searchIdx = q.searchIdx ∧
      (q.resizeLinks m).searchStamp = q.searchStamp := by cases q; exact ⟨rfl, rfl, rfl⟩
  have hg : ∀ y ∈ L, (q.resizeLinks m).stamps.get! y.toNat = q.stamps.get! y.toNat := fun y hy => by
    rw [hst, resizeVec_get, ite_eq_left (by have := hL.lt hy; omega), ite_eq_left (lt_size_of_pos (hq.pos y hy))]
  have hsL : ∀ y ∈ L, (q.resizeLinks m).st y = q.st y := fun y hy => by unfold st; rw [hg y hy]
  refine ⟨L, hL.resizeLinks hm, by rw [hk.2.1]; exact hs, ⟨?_, fun x hx => ?_, fun x hx => ?_, fun hne => ?_,
    fun hd => ?_, fun hstb v hv => ?_, fun hstb hd v hv => ?_⟩⟩
  · exact (List.pairwise_iff_forall_sublist.mpr fun {a b} hab => by
      rw [hsL a (hab.subset (List.mem_cons_self ..)), hsL b (hab.subset (List.mem_cons_of_mem _ (List.mem_singleton_self _)))]
      exact List.pairwise_iff_forall_sublist.mp hq.sorted hab)
  · rw [hg x hx, hk.1]; exact hq.top x hx
  · rw [hg x hx]; exact hq.pos x hx
  · rw [hk.2.1] at hne
    rw [hk.2.2, hk.2.1, hg _ (hs.resolve_left hne)]; exact hq.sstamp hne
  · rw [hk.2.1] at hd; rw [hk.2.2]; exact hq.dzero hd
  · rw [hk.2.1] at hv; exact hq.fwd hstb v hv
  · rw [hk.2.1] at hd; exact hq.dall hstb hd v hv

theorem qll_ne_disc {A : Nat → Bool} {n : Nat} {q : Queue} {L : List UInt32} (hL : QLL A n q L) {x : UInt32}
    (hx : x ∈ L) : x ≠ DISCONNECT := disc_ne_of_lt (hL.fwd.small hx)

/-! ### Putting back an unassigned variable (focused backtracking) -/

theorem QVA.addBack {A : Nat → Bool} {n : Nat} {S S' : Nat → Bool} {q : Queue} (h : QVA A n S false q)
    {i : UInt32} (hi : i.toNat < n) (hA : A i.toNat = true) (hS : ∀ v, v ≠ i.toNat → S' v = S v) :
    QVA A n S' false (q.addUnassignedBack i) := by
  obtain ⟨L, hL, hc, hq⟩ := h
  have hiL : i ∈ L := (hL.mem i).mpr ⟨hi, hA⟩
  have hS' : ∀ v : UInt32, v ≠ i → S v.toNat = true → S' v.toNat = true := fun v hne hv => by
    rw [hS _ (fun e => hne (UInt32.toNat_inj.mp e))]; exact hv
  unfold Queue.addUnassignedBack
  split
  · rename_i hgt
    refine ⟨L, hL.congr_q rfl rfl rfl rfl, Or.inr hiL, ⟨hq.sorted, hq.top, hq.pos, fun _ => rfl,
      fun e => absurd e (qll_ne_disc hL hiL), fun _ v hv => ?_, fun _ e => absurd e (qll_ne_disc hL hiL)⟩⟩
    have hv' := (prec_mem hv).2
    have hiv : q.st i < q.st v := prec_pairwise hq.sorted hv
    have hne : v ≠ i := fun e => by subst e; omega
    apply hS' v hne
    rcases hc with hd | hc
    · exact hq.dall rfl hd v hv'
    · apply hq.fwd rfl
      rw [← lt_iff_prec hq.sorted hc hv']
      have h1 : q.searchStamp < q.stamps.get! i.toNat := hgt
      rw [hq.sstamp (qll_ne_disc hL hc)] at h1
      have h1' : q.st q.searchIdx < q.st i := UInt32.lt_iff_toNat_lt.mp h1
      omega
  · rename_i hle
    have hcd : q.searchIdx ≠ DISCONNECT := by
      intro hd
      apply hle
      show q.searchStamp < q.stamps.get! i.toNat
      rw [hq.dzero hd]; exact hq.pos i hiL
    have hc' : q.searchIdx ∈ L := hc.resolve_left hcd
    refine ⟨L, hL, hc, ⟨hq.sorted, hq.top, hq.pos, hq.sstamp, hq.dzero, fun _ v hv => ?_,
      fun _ e => absurd e hcd⟩⟩
    have hcv : q.st q.searchIdx < q.st v := prec_pairwise hq.sorted hv
    have hne : v ≠ i := by
      intro e; subst e
      apply hle
      show q.searchStamp < q.stamps.get! v.toNat
      rw [hq.sstamp hcd]; exact UInt32.lt_iff_toNat_lt.mpr hcv
    exact hS' v hne (hq.fwd rfl v hv)

/-! ### Dequeuing -/

theorem dequeueLinks_st (q : Queue) (i : UInt32) :
    (q.dequeueLinks i).stamps = q.stamps ∧ (q.dequeueLinks i).stamp = q.stamp ∧
    (q.dequeueLinks i).searchStamp = q.searchStamp := by
  obtain ⟨prev, next, stamps, first, last, stamp, searchIdx, searchStamp⟩ := q
  unfold dequeueLinks; dsimp only; refine ⟨?_, ?_, ?_⟩ <;> (repeat' split) <;> rfl

theorem head_disc {Q : List UInt32} {link : U32Vec} {x : UInt32} (hl : Linked link x Q)
    (h : Q.head?.getD DISCONNECT = DISCONNECT) : Q = [] := by
  cases Q with
  | nil => rfl
  | cons a Q' =>
    simp only [List.head?_cons, Option.getD_some] at h
    exact absurd h (disc_ne_of_lt hl.2.1)

theorem QVA.dequeue {A A' : Nat → Bool} {n : Nat} {S : Nat → Bool} {stb : Bool} {q : Queue} (h : QVA A n S stb q)
    {i : UInt32} (hi : i.toNat < n) (hAi : A i.toNat = true) (hA' : A' i.toNat = false)
    (hA'' : ∀ j, j ≠ i.toNat → A' j = A j) : QVA A' n S stb (q.dequeue i) := by
  obtain ⟨L, hL, hs, hq⟩ := h
  have hiL : i ∈ L := (hL.mem i).mpr ⟨hi, hAi⟩
  obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hiL
  have hE := erase_split hPQ hL.nodup
  have hfwd := hL.fwd
  rw [hPQ] at hfwd
  have hbwd := hL.bwd
  rw [hPQ, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] at hbwd
  have hk : q.next.get! i.toNat = Q.head?.getD DISCONNECT := (Linked.after P hfwd).head
  have hj : q.prev.get! i.toNat = P.reverse.head?.getD DISCONNECT := (Linked.after Q.reverse hbwd).head
  have hQl : Linked q.next (q.next.get! i.toNat) Q := Linked.after P hfwd
  have hPl : Linked q.prev (q.prev.get! i.toNat) P.reverse := Linked.after Q.reverse hbwd
  have hmemL : ∀ x, x ∈ P ++ Q → x ∈ L := fun x hx => by
    rw [hPQ]; rcases List.mem_append.mp hx with h' | h'
    · exact List.mem_append_left _ h'
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h')
  have hsortPQ : (P ++ Q).Pairwise (fun x y => q.st x < q.st y) := by
    have := hq.sorted; rw [hPQ] at this
    exact this.sublist (List.Sublist.append (List.Sublist.refl P) (List.sublist_cons_self i Q))
  have hstL : ∀ x y, x ∈ L → y ∈ L → q.st x < q.st y → Prec L x y := fun x y hx hy h' =>
    (lt_iff_prec hq.sorted hx hy).mp h'
  generalize hq1 : (if (q.searchIdx == i) = true then
      (if ((if (q.next.get! i.toNat == DISCONNECT) = true then q.prev.get! i.toNat else q.next.get! i.toNat) ==
        DISCONNECT) = true then { q with searchIdx := DISCONNECT, searchStamp := 0 }
      else q.updateQueue (if (q.next.get! i.toNat == DISCONNECT) = true then q.prev.get! i.toNat
        else q.next.get! i.toNat)) else q) = q1
  have hq1 : q1.prev = q.prev ∧ q1.next = q.next ∧ q1.first = q.first ∧ q1.last = q.last ∧
      q1.stamps = q.stamps ∧ q1.stamp = q.stamp ∧
      (q1.searchIdx = DISCONNECT ∨ q1.searchIdx ∈ P ++ Q) ∧
      (q1.searchIdx ≠ DISCONNECT → q1.searchStamp = q.stamps.get! q1.searchIdx.toNat) ∧
      (q1.searchIdx = DISCONNECT → q1.searchStamp = 0) ∧
      (stb = false → ∀ v, Prec (P ++ Q) q1.searchIdx v → S v.toNat = true) ∧
      (stb = false → q1.searchIdx = DISCONNECT → ∀ v ∈ P ++ Q, S v.toNat = true) := by
    rw [← hq1]
    by_cases hsi : (q.searchIdx == i) = true
    · have hci : q.searchIdx = i := by simpa using hsi
      rw [ite_eq_left hsi]
      by_cases hk0 : (q.next.get! i.toNat == DISCONNECT) = true
      · rw [ite_eq_left hk0]
        have hQ0 : Q = [] := head_disc hQl (by rw [← hk]; simpa using hk0)
        subst hQ0
        by_cases hj0 : (q.prev.get! i.toNat == DISCONNECT) = true
        · rw [ite_eq_left hj0]
          have hP0 : P.reverse = [] := head_disc hPl (by rw [← hj]; simpa using hj0)
          have hP0' : P = [] := List.reverse_eq_nil_iff.mp hP0
          subst hP0'
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, fun e => absurd rfl e, fun _ => rfl,
            fun _ v hv => absurd hv id, fun _ _ v hv => absurd hv List.not_mem_nil⟩
        · rw [ite_eq_right hj0]
          cases hP : P.reverse with
          | nil => rw [hP] at hj; rw [hj] at hj0; simp at hj0
          | cons p P'' =>
            rw [hP] at hj
            simp only [List.head?_cons, Option.getD_some] at hj
            have hPe : P = P''.reverse ++ [p] := by
              rw [← List.reverse_reverse P, hP]; simp
            have hpP : p ∈ P := by rw [hPe]; simp
            rw [hj]
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (by rw [updateQueue_searchIdx]; simp [hpP]), fun _ => rfl,
              fun e => absurd e (qll_ne_disc hL (hmemL p (by simp [hpP]))), fun _ v hv => ?_,
              fun _ e => absurd e (qll_ne_disc hL (hmemL p (by simp [hpP])))⟩
            exfalso
            simp only [List.append_nil] at hv
            have hlt : q.st p < q.st v := prec_pairwise (hsortPQ.sublist (by simp)) hv
            have hv' := (prec_mem hv).2
            rw [hPe] at hv'
            rcases List.mem_append.mp hv' with hv'' | hv''
            · have hp2 : Prec P v p := by rw [hPe, prec_append]; exact Or.inr (Or.inl ⟨hv'', by simp⟩)
              have : q.st v < q.st p := prec_pairwise (hsortPQ.sublist (by simp)) hp2
              omega
            · simp at hv''; subst hv''; omega
      · rw [ite_eq_right hk0, ite_eq_right hk0]
        cases Q with
        | nil => simp at hk; rw [hk] at hk0; simp at hk0
        | cons a Q' =>
          simp only [List.head?_cons, Option.getD_some] at hk
          rw [hk]
          have haL : a ∈ L := hmemL a (by simp)
          have hia : Prec L i a := by
            rw [hPQ, prec_append]; exact Or.inr (Or.inr (Or.inl ⟨rfl, List.mem_cons_self ..⟩))
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (by rw [updateQueue_searchIdx]; simp), fun _ => rfl,
            fun e => absurd e (qll_ne_disc hL haL), fun hst v hv => ?_, fun _ e => absurd e (qll_ne_disc hL haL)⟩
          rw [updateQueue_searchIdx] at hv
          have h1 : q.st a < q.st v := prec_pairwise hsortPQ hv
          have h2 : q.st i < q.st a := prec_pairwise hq.sorted hia
          have hvL := hmemL v (prec_mem hv).2
          have := hq.fwd hst v (by rw [hci]; exact hstL i v hiL hvL (by omega))
          exact this
    · rw [ite_eq_right hsi]
      have hci : q.searchIdx ≠ i := by simpa using hsi
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, hq.sstamp, hq.dzero, fun hst v hv => ?_,
        fun hst hd v hv => hq.dall hst hd v (hmemL v hv)⟩
      · rcases hs with e | e
        · exact Or.inl e
        · right; rw [← hE]; exact (List.mem_erase_of_ne hci).mpr e
      · apply hq.fwd hst v
        rw [hPQ]; exact prec_of_erase hv
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := hq1
  have hL1 : QLL A n q1 L := hL.congr_q g1 g2 g3 g4
  obtain ⟨d1, d2, d3⟩ := dequeueLinks_st q1 i
  have ds := dequeueLinks_search q1 i
  unfold Queue.dequeue
  dsimp only
  rw [hq1]
  refine ⟨L.erase i, hL1.dequeueLinks hiL hA' hA'', by rw [ds, hE]; exact g7, ?_⟩
  rw [hE]
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_, fun hne => ?_, fun hd => ?_, fun hst v hv => ?_,
    fun hst hd v hv => ?_⟩
  · unfold Queue.st; rw [d1, g5]; exact hsortPQ
  · rw [d1, d2, g5, g6]; exact hq.top x (hmemL x hx)
  · rw [d1, g5]; exact hq.pos x (hmemL x hx)
  · rw [ds] at hne; rw [d3, d1, ds, g5]; exact g8 hne
  · rw [ds] at hd; rw [d3]; exact g9 hd
  · rw [ds] at hv; exact g10 hst v hv
  · rw [ds] at hd; exact g11 hst hd v hv

/-! ### Resetting the search cursor -/

theorem QVA.resetSearch {A : Nat → Bool} {n : Nat} {S : Nat → Bool} {stb stb' : Bool} {q : Queue}
    (h : QVA A n S stb q) (hne : ∃ v, v < n ∧ A v = true) (hn : n < 2 ^ 32) : QVA A n S stb' q.resetSearch := by
  obtain ⟨L, hL, _, hq⟩ := h
  obtain ⟨v0, hv0, hAv0⟩ := hne
  have hv0L : UInt32.ofNat v0 ∈ L := (hL.mem _).mpr (by
    rw [show (UInt32.ofNat v0).toNat = v0 by simp only [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)]
    exact ⟨hv0, hAv0⟩)
  have hlast := hL.bwd.head
  cases hR : L.reverse with
  | nil => rw [List.reverse_eq_nil_iff] at hR; rw [hR] at hv0L; exact absurd hv0L List.not_mem_nil
  | cons a R =>
    rw [hR] at hlast
    simp only [List.head?_cons, Option.getD_some] at hlast
    have hLe : L = R.reverse ++ [a] := by rw [← List.reverse_reverse L, hR]; simp
    have haL : a ∈ L := by rw [hLe]; simp
    unfold Queue.resetSearch
    rw [hlast]
    refine ⟨L, hL.congr_q rfl rfl rfl rfl, Or.inr (by rw [updateQueue_searchIdx]; exact haL),
      ⟨hq.sorted, hq.top, hq.pos, fun _ => rfl, fun e => absurd e (qll_ne_disc hL haL), fun _ v hv => ?_,
        fun _ e => absurd e (qll_ne_disc hL haL)⟩⟩
    exfalso
    rw [updateQueue_searchIdx] at hv
    have h1 : q.st a < q.st v := prec_pairwise hq.sorted hv
    have hvL := (prec_mem hv).2
    rw [hLe] at hvL
    rcases List.mem_append.mp hvL with hv' | hv'
    · have hp : Prec L v a := by rw [hLe, prec_append]; exact Or.inr (Or.inl ⟨hv', by simp⟩)
      have : q.st v < q.st a := prec_pairwise hq.sorted hp
      omega
    · simp at hv'; subst hv'; omega

/-! ### The decision walk -/

theorem prevIter_succ_start (prev : U32Vec) (n : Nat) (x : UInt32) :
    prevIter prev (n + 1) x = prevIter prev n (prev.get! x.toNat) := repeat_succ_start _ n x

/-- The walk along `prev` from `x` (linking the list `R`) stops at the first unassigned variable. -/
theorem walk_spec (prev : U32Vec) (values : ByteArray) : ∀ (x : UInt32) (hw : WalkPre prev values x)
    (R : List UInt32), Linked prev x R → (∃ y ∈ R, values.get! (LIT y).toNat = 0) →
    ∃ R1 r R2, R = R1 ++ r :: R2 ∧ walkPrevAssigned prev values x hw = r ∧
      values.get! (LIT r).toNat = 0 ∧ (∀ y ∈ R1, values.get! (LIT y).toNat ≠ 0) ∧
      prevIter prev R1.length x = r := by
  intro x hw
  fun_induction walkPrevAssigned prev values x hw with
  | case1 x hw hv ih =>
    intro R hl hex
    cases R with
    | nil => obtain ⟨_, hy, _⟩ := hex; exact absurd hy List.not_mem_nil
    | cons y R =>
      obtain ⟨hx, _, hl'⟩ := hl
      subst hx
      have hy : values.get! (LIT x).toNat ≠ 0 := by simpa using hv
      have hzR : ∃ z ∈ R, values.get! (LIT z).toNat = 0 := by
        obtain ⟨z, hz, hzv⟩ := hex
        rcases List.mem_cons.mp hz with rfl | h'
        · exact absurd hzv hy
        · exact ⟨z, h', hzv⟩
      obtain ⟨R1, r, R2, e1, e2, e3, e4, e5⟩ := ih R hl' hzR
      refine ⟨x :: R1, r, R2, by rw [e1]; rfl, e2, e3, fun w hw => ?_, ?_⟩
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact hy
        · exact e4 w hw
      · show prevIter prev (R1.length + 1) x = r
        rw [prevIter_succ_start]; exact e5
  | case2 x hw hv =>
    intro R hl hex
    cases R with
    | nil => obtain ⟨_, hy, _⟩ := hex; exact absurd hy List.not_mem_nil
    | cons y R =>
      obtain ⟨hx, _, _⟩ := hl
      subst hx
      exact ⟨[], x, R, rfl, rfl, by simpa using hv, fun _ h => absurd h List.not_mem_nil, rfl⟩

theorem lit_toNat (x : UInt32) (h : x.toNat < 2 ^ 31) : (LIT x).toNat = 2 * x.toNat := by
  unfold LIT; rw [UInt32.toNat_shiftLeft]; simp; omega

theorem lit_val_iff {values : ByteArray} {x : UInt32} (hx : x.toNat < 2 ^ 31) :
    (values.get! (2 * x.toNat) != 0) = true ↔ values.get! (LIT x).toNat ≠ 0 := by
  rw [lit_toNat x hx]; simp

/-- The decision walk in focused mode: with an unassigned active variable, the cursor is at or
  after the last unassigned variable, the walk finds one within its fuel and the cursor moves to it. -/
theorem QVA.lastEnqueued {A : Nat → Bool} {n : Nat} {q : Queue} {values : ByteArray}
    (h : QVA A n (fun v => values.get! (2 * v) != 0) false q)
    (hex : ∃ v, v < n ∧ A v = true ∧ values.get! (2 * v) = 0) (hn : n < 2 ^ 32)
    (hw : values.get! (LIT q.searchIdx).toNat != 0 → WalkPre q.prev values (q.prev.get! q.searchIdx.toNat)) :
    ((q.lastEnqueuedUnassigned values hw).1.toNat < n ∧ A (q.lastEnqueuedUnassigned values hw).1.toNat = true ∧
      values.get! (2 * (q.lastEnqueuedUnassigned values hw).1.toNat) = 0) ∧
    QVA A n (fun v => values.get! (2 * v) != 0) false (q.lastEnqueuedUnassigned values hw).2 := by
  obtain ⟨L, hL, hc, hq⟩ := h
  obtain ⟨v0, hv0, hA0, hz0⟩ := hex
  have e0 : (UInt32.ofNat v0).toNat = v0 := by
    simp only [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hu : UInt32.ofNat v0 ∈ L := (hL.mem _).mpr (by rw [e0]; exact ⟨hv0, hA0⟩)
  have huS : (values.get! (2 * (UInt32.ofNat v0).toNat) != 0) = false := by rw [e0, hz0]; rfl
  have hval : ∀ x ∈ L, ((values.get! (2 * x.toNat) != 0) = true ↔ values.get! (LIT x).toNat ≠ 0) :=
    fun x hx => lit_val_iff (hL.fwd.small hx)
  have hcL : q.searchIdx ∈ L := by
    rcases hc with hd | hc
    · have := hq.dall rfl hd _ hu; rw [huS] at this; exact absurd this (by decide)
    · exact hc
  obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hcL
  have hgood : ∀ x ∈ L, x.toNat < n ∧ A x.toNat = true := fun x hx => (hL.mem x).mp hx
  unfold lastEnqueuedUnassigned
  dsimp only
  by_cases hca : values.get! (LIT q.searchIdx).toNat = 0
  · rw [dite_eq_right_of_eq_false (eq_false (by simp [hca]))]
    have hS : (values.get! (2 * q.searchIdx.toNat) != 0) = false := by
      cases e : (values.get! (2 * q.searchIdx.toNat) != 0)
      · rfl
      · exact absurd hca ((hval _ hcL).mp e)
    exact ⟨⟨(hgood _ hcL).1, (hgood _ hcL).2, by simpa using hS⟩, ⟨L, hL, Or.inr hcL, hq⟩⟩
  · rw [dite_eq_left_of_eq_true (eq_true (by simpa using hca))]
    -- the unassigned variable is before the cursor
    have huP : UInt32.ofNat v0 ∈ P := by
      have hm := hu; rw [hPQ] at hm
      rcases List.mem_append.mp hm with h' | h'
      · exact h'
      · rcases List.mem_cons.mp h' with h'' | h''
        · rw [h''] at huS
          have := (hval _ hcL).mpr hca; rw [this] at huS; exact absurd huS (by decide)
        · have hp : Prec L q.searchIdx (UInt32.ofNat v0) := by
            rw [hPQ, prec_append]; exact Or.inr (Or.inr (Or.inl ⟨rfl, h''⟩))
          have := hq.fwd rfl _ hp; rw [huS] at this; exact absurd this (by decide)
    have hbwd := hL.bwd
    rw [hPQ, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] at hbwd
    have hPl : Linked q.prev (q.prev.get! q.searchIdx.toNat) P.reverse := Linked.after Q.reverse hbwd
    have hPL : ∀ x ∈ P, x ∈ L := fun x hx => by rw [hPQ]; exact List.mem_append_left _ hx
    obtain ⟨R1, r, R2, e1, e2, e3, e4, e5⟩ := walk_spec q.prev values _ (hw (by simpa using hca)) P.reverse hPl
      ⟨UInt32.ofNat v0, List.mem_reverse.mpr huP, by
        have h1 : ¬ (values.get! (LIT (UInt32.ofNat v0)).toNat ≠ 0) := fun hne => by
          have := (hval _ hu).mpr hne; rw [huS] at this; exact absurd this (by decide)
        exact Decidable.byContradiction h1⟩
    rw [e2]
    have hrP : r ∈ P := List.mem_reverse.mp (by rw [e1]; simp)
    have hrL := hPL r hrP
    have hPe : P = R2.reverse ++ r :: R1.reverse := by
      rw [← List.reverse_reverse P, e1]; simp
    refine ⟨⟨(hgood _ hrL).1, (hgood _ hrL).2, ?_⟩, ⟨L, hL.congr_q rfl rfl rfl rfl, Or.inr hrL, ⟨hq.sorted, hq.top, hq.pos,
      fun _ => rfl, fun e => absurd e (qll_ne_disc hL hrL), fun _ v hv => ?_,
      fun _ e => absurd e (qll_ne_disc hL hrL)⟩⟩⟩
    · rw [← lit_toNat r (hL.fwd.small hrL)]; exact e3
    · rw [updateQueue_searchIdx] at hv
      have hrv : q.st r < q.st v := prec_pairwise hq.sorted hv
      have hvL := (prec_mem hv).2
      have hLe : L = R2.reverse ++ r :: (R1.reverse ++ q.searchIdx :: Q) := by rw [hPQ, hPe]; simp
      have hvm := hvL
      rw [hLe] at hvm
      rcases List.mem_append.mp hvm with h' | h'
      · exfalso
        have hp : Prec L v r := by rw [hLe, prec_append]; exact Or.inr (Or.inl ⟨h', List.mem_cons_self ..⟩)
        have : q.st v < q.st r := prec_pairwise hq.sorted hp
        omega
      · rcases List.mem_cons.mp h' with h'' | h''
        · subst h''; omega
        · rcases List.mem_append.mp h'' with h3 | h3
          · exact (hval _ hvL).mpr (e4 v (List.mem_reverse.mp h3))
          · rcases List.mem_cons.mp h3 with h4 | h4
            · rw [h4]; exact (hval _ hcL).mpr hca
            · apply hq.fwd rfl
              rw [hPQ, prec_append]; exact Or.inr (Or.inr (Or.inl ⟨rfl, h4⟩))

/-! ### Reassigning the stamps -/

theorem reassignLoop_spec (next : U32Vec) : ∀ (R : List UInt32) (x : UInt32) (stamps : U32Vec) (st0 : UInt32)
    (h : ChainPre next x), Linked next x R → R.Nodup → st0.toNat + R.length < 2 ^ 32 →
    (∀ y ∈ R, y.toNat < stamps.size) →
    (reassignLoop next stamps x st0 h).2.toNat = st0.toNat + R.length ∧
    R.Pairwise (fun a b => ((reassignLoop next stamps x st0 h).1.get! a.toNat).toNat <
      ((reassignLoop next stamps x st0 h).1.get! b.toNat).toNat) ∧
    (∀ y ∈ R, st0.toNat < ((reassignLoop next stamps x st0 h).1.get! y.toNat).toNat ∧
      ((reassignLoop next stamps x st0 h).1.get! y.toNat).toNat ≤ st0.toNat + R.length) ∧
    (∀ j, (∀ y ∈ R, y.toNat ≠ j) → (reassignLoop next stamps x st0 h).1.get! j = stamps.get! j)
  | [], x, stamps, st0, h, hl, _, _, _ => by
    have hx : x = DISCONNECT := hl
    subst hx
    have e : reassignLoop next stamps DISCONNECT st0 h = (stamps, st0) := by
      rw [reassignLoop, dite_eq_left disconnected_disc]
    rw [e]
    exact ⟨by simp, List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
  | y :: R, x, stamps, st0, h, ⟨hx, hy31, hl⟩, hnd, hst, hsz => by
    subst y
    have hnd' := List.nodup_cons.mp hnd
    have hst' : st0.toNat + 1 + R.length < 2 ^ 32 := by simp only [List.length_cons] at hst; omega
    have hs1 : (st0 + 1).toNat = st0.toNat + 1 := by
      rw [UInt32.toNat_add]; simp; omega
    have hne : x ≠ DISCONNECT := disc_ne_of_lt hy31
    obtain ⟨i1, i2, i3, i4⟩ := reassignLoop_spec next R _ (stamps.set! x.toNat (st0 + 1)) (st0 + 1)
      (chainPre_next h hne) hl hnd'.2 (by rw [hs1]; omega)
      (by intro z hz; rw [U32Vec.size_set!]; exact hsz z (List.mem_cons_of_mem _ hz))
    rw [reassignLoop, dite_eq_right (by rw [disconnected_of_lt hy31]; decide)]
    generalize reassignLoop next (stamps.set! x.toNat (st0 + 1)) (next.get! x.toNat) (st0 + 1)
      (chainPre_next h hne) = res at i1 i2 i3 i4 ⊢
    have hyv : res.1.get! x.toNat = st0 + 1 := by
      rw [i4 x.toNat (fun z hz e => hnd'.1 (by rw [← UInt32.toNat_inj.mp e]; exact hz)),
        U32Vec.get!_set!_self _ _ _ (hsz x (List.mem_cons_self ..))]
    refine ⟨by rw [i1, hs1]; simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
    · rw [List.pairwise_cons]; refine ⟨fun z hz => ?_, i2⟩
      rw [hyv, hs1]; have := (i3 z hz).1; rw [hs1] at this; omega
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · rw [hyv, hs1]; simp only [List.length_cons]; omega
      · have := i3 z hz; rw [hs1] at this; simp only [List.length_cons]; omega
    · intro j hj
      rw [i4 j (fun z hz => hj z (List.mem_cons_of_mem _ hz)),
        U32Vec.get!_set!_ne _ _ _ _ (hj x (List.mem_cons_self ..))]

theorem reassignStamps_spec (q : Queue) (hc0 : ChainPre q.next q.first) (L : List UInt32)
    (hf : Linked q.next q.first L) (hnd : L.Nodup)
    (hn : L.length < 2 ^ 32) (hsz : ∀ y ∈ L, y.toNat < q.stamps.size)
    (hc : q.searchIdx = DISCONNECT ∨ q.searchIdx ∈ L) :
    L.Pairwise (fun a b => (q.reassignStamps hc0).st a < (q.reassignStamps hc0).st b) ∧
    (∀ y ∈ L, 0 < (q.reassignStamps hc0).stamps.get! y.toNat ∧
      (q.reassignStamps hc0).stamps.get! y.toNat ≤ (q.reassignStamps hc0).stamp) ∧
    (q.searchIdx ≠ DISCONNECT →
      (q.reassignStamps hc0).searchStamp = (q.reassignStamps hc0).stamps.get! q.searchIdx.toNat) ∧
    (q.searchIdx = DISCONNECT → (q.reassignStamps hc0).searchStamp = q.searchStamp) ∧
    (q.reassignStamps hc0).stamps.size = q.stamps.size := by
  obtain ⟨i1, i2, i3, _⟩ := reassignLoop_spec q.next L q.first q.stamps 0 hc0 hf hnd (by simpa using hn) hsz
  have hsize := size_reassignLoop q.next q.stamps q.first 0 hc0
  unfold reassignStamps
  generalize reassignLoop q.next q.stamps q.first 0 hc0 = res at i1 i2 i3 hsize ⊢
  obtain ⟨stamps', stamp'⟩ := res
  simp only at i1 i2 i3 hsize ⊢
  refine ⟨i2, fun y hy => ⟨?_, ?_⟩, fun hne => ?_, fun hd => ?_, hsize⟩
  · rw [UInt32.lt_iff_toNat_lt]; have := (i3 y hy).1; simpa using this
  · rw [UInt32.le_iff_toNat_le, i1]; have := (i3 y hy).2; simpa using this
  · have hcL : q.searchIdx ∈ L := hc.resolve_left hne
    rw [ite_eq_left (by rw [disconnected_of_lt (hf.small hcL)]; decide)]
  · rw [hd, ite_eq_right (by rw [disconnected_disc]; decide)]

/-! ### Appending to the queue -/

theorem enqueueLinks_eq (q : Queue) (i : UInt32) (hc : EnqueuePre q i) :
    (q.stamp = UINT_MAX ∧ q.enqueueLinks i hc = (q.appendLink i).reassignStamps hc) ∨
    (q.stamp ≠ UINT_MAX ∧ q.enqueueLinks i hc =
      { q.appendLink i with stamps := q.stamps.set! i.toNat (q.stamp + 1), stamp := q.stamp + 1 }) := by
  unfold enqueueLinks
  obtain ⟨-, -, -, -, -, a6, a7, -⟩ := appendLink_fields q i
  by_cases h : q.stamp = UINT_MAX
  · left; exact ⟨h, by rw [ite_eq_left (by simp [h])]⟩
  · right; refine ⟨h, ?_⟩; rw [ite_eq_right (by simpa using h)]; dsimp only; rw [a6, a7]

/-! #### The size of the stamps -/

theorem reassignStamps_ssize (q : Queue) (hc : ChainPre q.next q.first) :
    (q.reassignStamps hc).stamps.size = q.stamps.size := by
  unfold reassignStamps
  have := size_reassignLoop q.next q.stamps q.first 0 hc
  generalize reassignLoop q.next q.stamps q.first 0 hc = r at this ⊢
  obtain ⟨st, sp⟩ := r
  exact this

theorem enqueueLinks_ssize (q : Queue) (i : UInt32) (hc : EnqueuePre q i) :
    (q.enqueueLinks i hc).stamps.size = q.stamps.size := by
  rcases enqueueLinks_eq q i hc with ⟨_, e⟩ | ⟨_, e⟩
  · rw [e, reassignStamps_ssize, (appendLink_fields q i).2.2.2.2.2.1]
  · rw [e]; exact U32Vec.size_set! _ _ _

theorem dequeue_stamps (q : Queue) (i : UInt32) : (q.dequeue i).stamps = q.stamps := by
  unfold dequeue
  dsimp only
  rw [(dequeueLinks_st _ i).1]
  repeat' split
  all_goals rfl

theorem addUnassignedBack_stamps (q : Queue) (i : UInt32) : (q.addUnassignedBack i).stamps = q.stamps := by
  unfold addUnassignedBack; split <;> rfl

theorem mtfCursor_stamps (q : Queue) (i : UInt32) (b : Bool) : (q.mtfCursor i b).stamps = q.stamps := by
  unfold mtfCursor; split
  · dsimp only; split <;> rfl
  · rfl

theorem moveToFront_ssize (q : Queue) (i : UInt32) (b : Bool) (hc : MoveToFrontPre q i b) :
    (q.moveToFront i b hc).stamps.size = q.stamps.size := by
  unfold moveToFront
  have key : (((q.mtfCursor i b).dequeueLinks i).enqueueLinks i hc).stamps.size = q.stamps.size := by
    rw [enqueueLinks_ssize, (dequeueLinks_st _ i).1, mtfCursor_stamps]
  split
  · rfl
  · dsimp only
    split
    · exact key
    · exact key

theorem enqueue_ssize (q : Queue) (i : UInt32) (b : Bool) (hc : EnqueuePre (q.detach i) i) :
    (q.enqueue i b hc).stamps.size = q.stamps.size := by
  unfold enqueue
  have key : ((q.detach i).enqueueLinks i hc).stamps.size = q.stamps.size := by
    rw [enqueueLinks_ssize, (detach_fields q i).2.2.2.2.2.1]
  dsimp only
  split
  · exact key
  · exact key

theorem lastEnqueued_stamps (q : Queue) (values : ByteArray) (hw) :
    (q.lastEnqueuedUnassigned values hw).2.stamps = q.stamps := by
  unfold lastEnqueuedUnassigned; dsimp only; split <;> rfl

theorem enqueueLinks_stamps {A A' : Nat → Bool} {n : Nat} {q : Queue} {M : List UInt32} (h : QLL A n q M)
    {i : UInt32} (hi31 : i.toNat < 2 ^ 31) (hi : i.toNat < n) (hAi : A i.toNat = false) (hA' : A' i.toNat = true)
    (hA'' : ∀ j, j ≠ i.toNat → A' j = A j)
    (hsorted : M.Pairwise (fun x y => q.st x < q.st y)) (htop : ∀ x ∈ M, q.stamps.get! x.toNat ≤ q.stamp)
    (hpos : ∀ x ∈ M, 0 < q.stamps.get! x.toNat) (hisz : i.toNat < q.stamps.size)
    (hss : q.searchIdx ∈ M → q.searchStamp = q.stamps.get! q.searchIdx.toNat)
    (hcur : q.searchIdx = DISCONNECT ∨ q.searchIdx ∈ M ∨ q.searchIdx = i) (hc : EnqueuePre q i) :
    QLL A' n (q.enqueueLinks i hc) (M ++ [i]) ∧
    (M ++ [i]).Pairwise (fun x y => (q.enqueueLinks i hc).st x < (q.enqueueLinks i hc).st y) ∧
    (∀ x ∈ M ++ [i], (q.enqueueLinks i hc).stamps.get! x.toNat ≤ (q.enqueueLinks i hc).stamp) ∧
    (∀ x ∈ M ++ [i], 0 < (q.enqueueLinks i hc).stamps.get! x.toNat) ∧
    (q.enqueueLinks i hc).searchIdx = q.searchIdx ∧
    (q.searchIdx ∈ M → (q.enqueueLinks i hc).searchStamp = (q.enqueueLinks i hc).stamps.get! q.searchIdx.toNat) ∧
    (q.searchIdx = DISCONNECT → (q.enqueueLinks i hc).searchStamp = q.searchStamp) ∧
    (q.enqueueLinks i hc).stamps.size = q.stamps.size := by
  have hQ := h.enqueueLinks hi31 hi hAi hA' hA'' hc
  have hiM : i ∉ M := fun h' => by rw [((h.mem i).mp h').2] at hAi; simp at hAi
  have hszM : ∀ x ∈ M, x.toNat < q.stamps.size := fun x hx => lt_size_of_pos (hpos x hx)
  have hne : ∀ x ∈ M, x.toNat ≠ i.toNat := fun x hx e => hiM (by rw [← UInt32.toNat_inj.mp e]; exact hx)
  have hsi := enqueueLinks_search q i hc
  refine ⟨hQ, ?_⟩
  rcases enqueueLinks_eq q i hc with ⟨hst, e⟩ | ⟨hst, e⟩
  · -- the stamps are reassigned
    obtain ⟨l1, l2, l3, l4, l5⟩ := reassignStamps_links (q.appendLink i) hc
    obtain ⟨a1, -, -, -, -, a6, -, a8⟩ := appendLink_fields q i
    have hf : Linked (q.appendLink i).next (q.appendLink i).first (M ++ [i]) := by
      have := hQ.fwd; rw [e, l2, l3] at this; exact this
    obtain ⟨r1, r2, r3, r4, r5⟩ := reassignStamps_spec (q.appendLink i) hc (M ++ [i]) hf hQ.nodup
      (by have := hQ.length_small; omega)
      (by intro y hy; rw [a6]
          rcases List.mem_append.mp hy with hy | hy
          · exact hszM y hy
          · simp at hy; rw [hy]; exact hisz)
      (by rw [a1]
          rcases hcur with h' | h' | h'
          · exact Or.inl h'
          · exact Or.inr (List.mem_append_left _ h')
          · exact Or.inr (by rw [h']; simp))
    rw [a1] at l5 r3 r4
    rw [a8] at r4
    rw [a6] at r5
    rw [e]
    exact ⟨r1, fun x hx => (r2 x hx).2, fun x hx => (r2 x hx).1, l5,
      fun hm => r3 (qll_ne_disc h hm), r4, r5⟩
  · -- the new variable gets the next stamp
    have hs1 : (q.stamp + 1).toNat = q.stamp.toNat + 1 := by
      have : q.stamp.toNat ≠ 2 ^ 32 - 1 := fun h' => hst (UInt32.toNat_inj.mp (by rw [h']; rfl))
      rw [UInt32.toNat_add]; simp; have := q.stamp.toNat_lt; omega
    have hgetM : ∀ x ∈ M, (q.stamps.set! i.toNat (q.stamp + 1)).get! x.toNat = q.stamps.get! x.toNat :=
      fun x hx => U32Vec.get!_set!_ne _ _ _ _ (Ne.symm (hne x hx))
    have hgeti : (q.stamps.set! i.toNat (q.stamp + 1)).get! i.toNat = q.stamp + 1 := U32Vec.get!_set!_self _ _ _ hisz
    rw [e]
    refine ⟨?_, fun x hx => ?_, fun x hx => ?_, rfl, fun hcM => ?_, fun _ => rfl, by simp⟩
    · show (M ++ [i]).Pairwise (fun x y => ((q.stamps.set! i.toNat (q.stamp + 1)).get! x.toNat).toNat <
        ((q.stamps.set! i.toNat (q.stamp + 1)).get! y.toNat).toNat)
      rw [List.pairwise_append]
      refine ⟨?_, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
      · exact (List.pairwise_iff_forall_sublist.mpr fun {a b} hab => by
          have ha := hab.subset (List.mem_cons_self ..)
          have hb := hab.subset (List.mem_cons_of_mem _ (List.mem_singleton_self _))
          rw [hgetM a ha, hgetM b hb]
          exact List.pairwise_iff_forall_sublist.mp hsorted hab)
      · simp at hy; subst hy
        rw [hgetM x hx, hgeti, hs1]
        have := UInt32.le_iff_toNat_le.mp (htop x hx); omega
    · show (q.stamps.set! i.toNat (q.stamp + 1)).get! x.toNat ≤ q.stamp + 1
      rcases List.mem_append.mp hx with hx | hx
      · rw [hgetM x hx, UInt32.le_iff_toNat_le, hs1]; have := UInt32.le_iff_toNat_le.mp (htop x hx); omega
      · simp at hx; subst hx; rw [hgeti]; exact UInt32.le_refl _
    · show 0 < (q.stamps.set! i.toNat (q.stamp + 1)).get! x.toNat
      rcases List.mem_append.mp hx with hx | hx
      · rw [hgetM x hx]; exact hpos x hx
      · simp at hx; subst hx; rw [hgeti, UInt32.lt_iff_toNat_lt, hs1]; simp
    · show q.searchStamp = (q.stamps.set! i.toNat (q.stamp + 1)).get! q.searchIdx.toNat
      rw [hgetM _ hcM]; exact hss hcM

theorem prec_last_none {M : List UInt32} {i v : UInt32} (hiM : i ∉ M) : ¬ Prec (M ++ [i]) i v := by
  intro hp
  rw [prec_append] at hp
  rcases hp with hp | ⟨hp, _⟩ | hp
  · exact hiM (prec_mem hp).1
  · exact hiM hp
  · exact prec_single _ _ _ hp

theorem prec_snoc {M : List UInt32} {i c v : UInt32} (hp : Prec (M ++ [i]) c v) : v = i ∨ Prec M c v := by
  rw [prec_append] at hp
  rcases hp with hp | ⟨_, hv⟩ | hp
  · exact Or.inr hp
  · simp at hv; exact Or.inl hv
  · exact absurd hp (prec_single _ _ _)

/-- `kissat_move_to_front` keeps the search invariant (`b`: the variable is assigned). -/
theorem QVA.moveToFront {A : Nat → Bool} {n : Nat} {S : Nat → Bool} {stb : Bool} {q : Queue}
    (h : QVA A n S stb q) {i : UInt32} (hi : i.toNat < n) (hAi : A i.toNat = true) {b : Bool}
    (hb : b = S i.toNat) (hc : MoveToFrontPre q i b) : QVA A n S stb (q.moveToFront i b hc) := by
  obtain ⟨L, hL, hs, hq⟩ := h
  have hiL : i ∈ L := (hL.mem i).mpr ⟨hi, hAi⟩
  have hi31 : i.toNat < 2 ^ 31 := hL.fwd.small hiL
  unfold Queue.moveToFront
  split
  · exact ⟨L, hL, hs, hq⟩
  rename_i hnl
  dsimp only
  obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hiL
  have hE := erase_split hPQ hL.nodup
  have hnd := hL.nodup
  rw [hPQ] at hnd
  have hiP : i ∉ P := fun h' => (List.nodup_append.mp hnd).2.2 i h' i (List.mem_cons_self ..) rfl
  have hiQ : i ∉ Q := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  have hfwd := hL.fwd
  rw [hPQ] at hfwd
  have hbwd := hL.bwd
  rw [hPQ, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] at hbwd
  have hk : q.next.get! i.toNat = Q.head?.getD DISCONNECT := (Linked.after P hfwd).head
  have hj : q.prev.get! i.toNat = P.reverse.head?.getD DISCONNECT := (Linked.after Q.reverse hbwd).head
  have hmemM : ∀ x, x ∈ P ++ Q → x ∈ L := fun x hx => by
    rw [hPQ]; rcases List.mem_append.mp hx with h' | h'
    · exact List.mem_append_left _ h'
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h')
  have hMi : i ∉ P ++ Q := fun h' => by
    rcases List.mem_append.mp h' with h' | h'
    · exact hiP h'
    · exact hiQ h'
  -- the cursor before moving
  have hq1 : (q.mtfCursor i b).prev = q.prev ∧ (q.mtfCursor i b).next = q.next ∧
      (q.mtfCursor i b).first = q.first ∧ (q.mtfCursor i b).last = q.last ∧
      (q.mtfCursor i b).stamps = q.stamps ∧ (q.mtfCursor i b).stamp = q.stamp ∧
      ((q.mtfCursor i b).searchIdx = DISCONNECT ∨ (q.mtfCursor i b).searchIdx ∈ P ++ Q ∨
        (b = false ∧ (q.mtfCursor i b).searchIdx = i)) ∧
      ((q.mtfCursor i b).searchIdx ∈ P ++ Q →
        (q.mtfCursor i b).searchStamp = q.stamps.get! (q.mtfCursor i b).searchIdx.toNat) ∧
      ((q.mtfCursor i b).searchIdx = DISCONNECT → q.searchIdx = DISCONNECT ∧
        (q.mtfCursor i b).searchStamp = q.searchStamp) ∧
      (b = true → stb = false → ∀ v, Prec (P ++ Q) (q.mtfCursor i b).searchIdx v → S v.toNat = true) := by
    unfold Queue.mtfCursor
    by_cases hcc : (b && q.searchIdx == i) = true
    · rw [ite_eq_left hcc]
      dsimp only
      have hbt : b = true := by simp at hcc; exact hcc.1
      have hci : q.searchIdx = i := by simp at hcc; exact hcc.2
      split
      · rename_i hpc
        cases hP : P.reverse with
        | nil => rw [hP] at hj; rw [hj] at hpc; simp [disconnected_disc] at hpc
        | cons p P'' =>
          rw [hP] at hj
          simp only [List.head?_cons, Option.getD_some] at hj
          rw [hj]
          have hPe : P = P''.reverse ++ [p] := by rw [← List.reverse_reverse P, hP]; simp
          have hpP : p ∈ P := by rw [hPe]; simp
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inl (by rw [updateQueue_searchIdx]; simp [hpP])),
            fun _ => rfl, fun e => absurd e (qll_ne_disc hL (hmemM p (by simp [hpP]))), fun _ hst v hv => ?_⟩
          rw [updateQueue_searchIdx] at hv
          have hvM := (prec_mem hv).2
          have hLe : L = P''.reverse ++ p :: i :: Q := by rw [hPQ, hPe]; simp
          have hnd2 := hL.nodup
          rw [hLe] at hnd2
          have hpA : p ∉ P''.reverse := fun h' => (List.nodup_append.mp hnd2).2.2 p h' p (List.mem_cons_self ..) rfl
          have hpB : p ∉ i :: Q := (List.nodup_cons.mp (List.nodup_append.mp hnd2).2.1).1
          have hPQe : P ++ Q = P''.reverse ++ p :: Q := by rw [hPe]; simp
          rw [hPQe, prec_append] at hv
          rcases hv with hv | ⟨hv, _⟩ | hv
          · exact absurd (prec_mem hv).1 hpA
          · exact absurd hv hpA
          · rcases hv with ⟨_, hv⟩ | hv
            · apply hq.fwd hst v
              rw [hci, hPQ, prec_append]; exact Or.inr (Or.inr (Or.inl ⟨rfl, hv⟩))
            · exact absurd (List.mem_cons_of_mem _ (prec_mem hv).1) hpB
      · rename_i hpc
        cases Q with
        | nil =>
          exfalso; apply hnl
          have hlast := hL.bwd.head
          rw [hPQ] at hlast
          simp at hlast; rw [hlast]; simp
        | cons a Q' =>
          simp only [List.head?_cons, Option.getD_some] at hk
          rw [hk]
          have haL : a ∈ L := hmemM a (by simp)
          have hia : Prec L i a := by
            rw [hPQ, prec_append]; exact Or.inr (Or.inr (Or.inl ⟨rfl, List.mem_cons_self ..⟩))
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inl (by rw [updateQueue_searchIdx]; simp)),
            fun _ => rfl, fun e => absurd e (qll_ne_disc hL haL), fun _ hst v hv => ?_⟩
          rw [updateQueue_searchIdx] at hv
          have hsortM : (P ++ a :: Q').Pairwise (fun x y => q.st x < q.st y) := by
            have := hq.sorted; rw [hPQ] at this
            exact this.sublist (List.Sublist.append (List.Sublist.refl P) (List.sublist_cons_self i _))
          have h1 : q.st a < q.st v := prec_pairwise hsortM hv
          have h2 : q.st i < q.st a := prec_pairwise hq.sorted hia
          have hvL := hmemM v (prec_mem hv).2
          exact hq.fwd hst v (by rw [hci]; exact (lt_iff_prec hq.sorted hiL hvL).mp (by omega))
    · rw [ite_eq_right hcc]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, fun hm => hq.sstamp (qll_ne_disc hL (hmemM _ hm)),
        fun e => ⟨e, rfl⟩, fun hbt hst v hv => ?_⟩
      · rcases hs with e | e
        · exact Or.inl e
        · by_cases hci : q.searchIdx = i
          · right; right; refine ⟨?_, hci⟩
            cases b with
            | false => rfl
            | true => simp [hci] at hcc
          · right; left; rw [← hE]; exact (List.mem_erase_of_ne hci).mpr e
      · apply hq.fwd hst v
        rw [hPQ]; exact prec_of_erase hv
  revert hc
  show ∀ hc : EnqueuePre ((q.mtfCursor i b).dequeueLinks i) i, _
  generalize q.mtfCursor i b = q1 at hq1
  intro hc
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hq1
  have hL1 : QLL A n q1 L := hL.congr_q g1 g2 g3 g4
  let A' : Nat → Bool := fun j => if j = i.toNat then false else A j
  have h2 := hL1.dequeueLinks (A' := A') hiL (by simp [A']) (fun j hj => by simp [A', hj])
  rw [hE] at h2
  obtain ⟨d1, d2, d3⟩ := dequeueLinks_st q1 i
  have ds := dequeueLinks_search q1 i
  have hsortM : (P ++ Q).Pairwise (fun x y => q.st x < q.st y) := by
    have := hq.sorted; rw [hPQ] at this
    exact this.sublist (List.Sublist.append (List.Sublist.refl P) (List.sublist_cons_self i Q))
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := enqueueLinks_stamps (A := A') (A' := A) h2 hi31 hi (by simp [A']) hAi
    (fun j hj => by simp [A', hj])
    (by unfold Queue.st; rw [d1, g5]; exact hsortM)
    (fun x hx => by rw [d1, d2, g5, g6]; exact hq.top x (hmemM x hx))
    (fun x hx => by rw [d1, g5]; exact hq.pos x (hmemM x hx))
    (by rw [d1, g5]; exact lt_size_of_pos (hq.pos i hiL))
    (fun hm => by rw [ds] at hm ⊢; rw [d3, d1, g5]; exact g8 hm)
    (by rw [ds]; rcases g7 with e | e | ⟨_, e⟩
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr e)) hc
  generalize (q1.dequeueLinks i).enqueueLinks i hc = q3 at e1 e2 e3 e4 e5 e6 e7 e8 ⊢
  rw [ds] at e5 e6 e7
  have hmem3 : ∀ x, x ∈ P ++ Q ++ [i] → x ∈ L := fun x hx => by
    rcases List.mem_append.mp hx with h' | h'
    · exact hmemM x h'
    · simp at h'; rw [h']; exact hiL
  cases b with
  | false =>
    rw [ite_eq_left (show (!false) = true from rfl)]
    refine ⟨P ++ Q ++ [i], e1.congr_q rfl rfl rfl rfl, Or.inr (by rw [updateQueue_searchIdx]; simp),
      ⟨e2, e3, e4, fun _ => rfl, fun e => absurd e (disc_ne_of_lt hi31), fun _ v hv => ?_,
        fun _ e => absurd e (disc_ne_of_lt hi31)⟩⟩
    rw [updateQueue_searchIdx] at hv
    exact absurd hv (prec_last_none hMi)
  | true =>
    rw [ite_eq_right (by decide : ¬ ((!true) = true))]
    have hcur : q3.searchIdx = DISCONNECT ∨ q3.searchIdx ∈ P ++ Q := by
      rcases g7 with e | e | ⟨e, _⟩
      · exact Or.inl (by rw [e5]; exact e)
      · exact Or.inr (by rw [e5]; exact e)
      · exact absurd e (by decide)
    refine ⟨P ++ Q ++ [i], e1, ?_, ⟨e2, e3, e4, fun hne => ?_, fun hd => ?_, fun hst v hv => ?_,
      fun hst hd v hv => ?_⟩⟩
    · rcases hcur with e | e
      · exact Or.inl e
      · exact Or.inr (List.mem_append_left _ e)
    · rw [e5]; exact e6 (by rw [← e5]; exact hcur.resolve_left hne)
    · rw [e5] at hd
      rw [e7 hd, d3]
      obtain ⟨h1, h2⟩ := g9 hd
      rw [h2]; exact hq.dzero h1
    · rw [e5] at hv
      rcases prec_snoc hv with e | e
      · rw [e]; exact hb.symm
      · exact g10 rfl hst v e
    · rw [e5] at hd
      obtain ⟨h1, _⟩ := g9 hd
      rcases List.mem_append.mp hv with h' | h'
      · exact hq.dall hst h1 v (hmemM v h')
      · simp at h'; rw [h']; exact hb.symm

/-- `kissat_enqueue` of a variable that is not on the list (`b`: the variable is assigned). -/
theorem QVA.enqueue {A A' : Nat → Bool} {n : Nat} {S : Nat → Bool} {stb : Bool} {q : Queue}
    (h : QVA A n S stb q) {i : UInt32} (hi31 : i.toNat < 2 ^ 31) (hi : i.toNat < n) (hAi : A i.toNat = false)
    (hA' : A' i.toNat = true) (hA'' : ∀ j, j ≠ i.toNat → A' j = A j) (hisz : i.toNat < q.stamps.size)
    {b : Bool} (hb : b = S i.toNat) (hc : EnqueuePre (q.detach i) i) : QVA A' n S stb (q.enqueue i b hc) := by
  obtain ⟨L, hL, hs, hq⟩ := h
  have hiL : i ∉ L := fun h' => by rw [(hL.mem i).mp h' |>.2] at hAi; simp at hAi
  have hL0 : QLL A n (q.detach i) L := hL.detach hi hAi
  obtain ⟨-, -, -, -, d5, d6, d7, d8⟩ := detach_fields q i
  unfold Queue.enqueue
  dsimp only
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := enqueueLinks_stamps (A := A) (A' := A') hL0 hi31 hi hAi hA' hA''
    (by unfold Queue.st; rw [d6]; exact hq.sorted) (by rw [d6, d7]; exact hq.top) (by rw [d6]; exact hq.pos)
    (by rw [d6]; exact hisz) (fun hm => by rw [d5] at hm ⊢; rw [d8, d6]; exact hq.sstamp (qll_ne_disc hL hm))
    (by rw [d5]; rcases hs with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)) hc
  generalize (q.detach i).enqueueLinks i hc = q3 at e1 e2 e3 e4 e5 e6 e7 e8 ⊢
  rw [d5] at e5 e6 e7
  rw [d8] at e7
  cases b with
  | false =>
    rw [ite_eq_left (show (!false) = true from rfl)]
    refine ⟨L ++ [i], e1.congr_q rfl rfl rfl rfl, Or.inr (by rw [updateQueue_searchIdx]; simp),
      ⟨e2, e3, e4, fun _ => rfl, fun e => absurd e (disc_ne_of_lt hi31), fun _ v hv => ?_,
        fun _ e => absurd e (disc_ne_of_lt hi31)⟩⟩
    rw [updateQueue_searchIdx] at hv
    exact absurd hv (prec_last_none hiL)
  | true =>
    rw [ite_eq_right (by decide : ¬ ((!true) = true))]
    refine ⟨L ++ [i], e1, ?_, ⟨e2, e3, e4, fun hne => ?_, fun hd => ?_, fun hst v hv => ?_,
      fun hst hd v hv => ?_⟩⟩
    · rw [e5]; rcases hs with e | e
      · exact Or.inl e
      · exact Or.inr (List.mem_append_left _ e)
    · rw [e5] at hne ⊢; exact e6 (hs.resolve_left hne)
    · rw [e5] at hd; rw [e7 hd]; exact hq.dzero hd
    · rw [e5] at hv
      rcases prec_snoc hv with e | e
      · rw [e]; exact hb.symm
      · exact hq.fwd hst v e
    · rw [e5] at hd
      rcases List.mem_append.mp hv with h' | h'
      · exact hq.dall hst hd v h'
      · simp at h'; rw [h']; exact hb.symm


/-! ### Non-dependent forms

The queue operations that may reassign the stamps take the fact that the `next` chain is finite.
The proofs use non-dependent forms: they make the call when the fact holds (classically) and
agree with the code for every proof of it (`enqueue_eqP`, `moveToFront_eqP`). -/

open Classical in
/-- `kissat_enqueue` when its precondition holds. -/
noncomputable def enqueueP (q : Queue) (i : UInt32) (b : Bool) : Queue :=
  if h : EnqueuePre (q.detach i) i then q.enqueue i b h else q

theorem enqueue_eqP (q : Queue) (i : UInt32) (b : Bool) (h : EnqueuePre (q.detach i) i) :
    q.enqueue i b h = q.enqueueP i b := by
  unfold enqueueP; rw [dite_eq_left h]

open Classical in
/-- `kissat_move_to_front` when its precondition holds. -/
noncomputable def moveToFrontP (q : Queue) (i : UInt32) (b : Bool) : Queue :=
  if h : MoveToFrontPre q i b then q.moveToFront i b h else q

theorem moveToFront_eqP (q : Queue) (i : UInt32) (b : Bool) (h : MoveToFrontPre q i b) :
    q.moveToFront i b h = q.moveToFrontP i b := by
  unfold moveToFrontP; rw [dite_eq_left h]

theorem enqueueP_sizes (q : Queue) (i : UInt32) (b : Bool) :
    (q.enqueueP i b).prev.size = q.prev.size ∧ (q.enqueueP i b).next.size = q.next.size := by
  unfold enqueueP; split
  · exact enqueue_sizes _ _ _ _
  · exact ⟨rfl, rfl⟩

theorem enqueueP_ssize (q : Queue) (i : UInt32) (b : Bool) : (q.enqueueP i b).stamps.size = q.stamps.size := by
  unfold enqueueP; split
  · exact enqueue_ssize _ _ _ _
  · rfl

theorem moveToFrontP_sizes (q : Queue) (i : UInt32) (b : Bool) :
    (q.moveToFrontP i b).prev.size = q.prev.size ∧ (q.moveToFrontP i b).next.size = q.next.size := by
  unfold moveToFrontP; split
  · exact moveToFront_sizes _ _ _ _
  · exact ⟨rfl, rfl⟩

theorem moveToFrontP_ssize (q : Queue) (i : UInt32) (b : Bool) :
    (q.moveToFrontP i b).stamps.size = q.stamps.size := by
  unfold moveToFrontP; split
  · exact moveToFront_ssize _ _ _ _
  · rfl

theorem moveToFrontP_ok {G : UInt32 → Prop} {q : Queue} (h : QOK G q) {i : UInt32} (hi : G i) (b : Bool) :
    QOK G (q.moveToFrontP i b) := by
  unfold moveToFrontP; split
  · exact moveToFront_ok h hi b _
  · exact h

theorem QL.moveToFrontP {A : Nat → Bool} {n : Nat} {q : Queue} (h : QL A n q) {i : UInt32}
    (hi : i.toNat < n) (hAi : A i.toNat = true) (b : Bool) : QL A n (q.moveToFrontP i b) := by
  rw [← moveToFront_eqP q i b (h.moveToFrontPre hi hAi b)]; exact h.moveToFront hi hAi b _

theorem QVA.moveToFrontP {A : Nat → Bool} {n : Nat} {S : Nat → Bool} {stb : Bool} {q : Queue}
    (h : QVA A n S stb q) {i : UInt32} (hi : i.toNat < n) (hAi : A i.toNat = true) {b : Bool}
    (hb : b = S i.toNat) : QVA A n S stb (q.moveToFrontP i b) := by
  rw [← moveToFront_eqP q i b (h.ql.moveToFrontPre hi hAi b)]; exact h.moveToFront hi hAi hb _

end Queue
end LeanKissat
