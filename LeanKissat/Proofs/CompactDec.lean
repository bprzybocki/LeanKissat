import LeanKissat.Proofs.CompactImports

/-!
# The decision structures after compaction

`compactQueue_out`: `compact_queue` relinks the list of the queue through the variable map (the
first loop walks the list from `first` and renames the links, the second moves the links of every
kept variable to its new index). `cqOut_ql`: after the reallocation to the new number of
variables the queue holds exactly the active variables. `compactScores_spec`: `compact_scores`
rebuilds a consistent heap that contains the renamed old heap. `compact_dec`: the compacted state
meets `DecF` (queue list and links, heap).
-/

namespace LeanKissat
namespace Heap

theorem pushN_get_lt (a : U32Vec) (k : Nat) (v : UInt32) {j : Nat} (hj : j < a.size) :
    (pushN a k v).get! j = a.get! j := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    unfold pushN
    rw [ih _ (by simp; omega), U32Vec.get!_push, ite_eq_left hj]

/-- `kissat_resize_heap` keeps a consistent heap and its contents. -/
theorem resize_spec (h : Heap) (hw : WF h) (m : Nat) :
    WF (h.resize m) ∧ (h.resize m).vars = h.vars ∧ (h.resize m).cont = h.cont ∧
    h.pos.size ≤ (h.resize m).pos.size := by
  obtain ⟨tainted, vars, size, stack, score, pos⟩ := h
  unfold resize
  dsimp only
  split
  · exact ⟨hw, rfl, rfl, Nat.le_refl _⟩
  · have hps : vars ≤ pos.size := hw.posSize
    have hg : ∀ v < vars, (pushN pos (m - size) DISCONTAIN).get! v = pos.get! v :=
      fun v hv => pushN_get_lt _ _ _ (by omega)
    refine ⟨⟨by show vars ≤ (pushN pos (m - size) DISCONTAIN).size; rw [pushN_size]; omega, hw.small, fun i hi => ?_, fun v hv hd => ?_⟩, rfl, ?_,
      by rw [pushN_size]; omega⟩
    · obtain ⟨a1, a2⟩ := hw.stk i hi
      exact ⟨a1, by rw [hg _ a1]; exact a2⟩
    · rw [hg v hv] at hd ⊢; exact hw.pos v hv hd
    · funext v
      unfold cont
      dsimp only
      by_cases hv : v < vars
      · rw [hg v hv]
      · simp [hv]

end Heap

namespace Queue

/-- The renaming of a link value. -/
def mh (m : UInt32 → UInt32) (y : UInt32) : UInt32 := if y = DISCONNECT then DISCONNECT else m y

theorem mh_disc (m : UInt32 → UInt32) : mh m DISCONNECT = DISCONNECT := by unfold mh; simp

theorem mh_of_lt (m : UInt32 → UInt32) {y : UInt32} (h : y.toNat < 2 ^ 31) : mh m y = m y := by
  unfold mh; rw [ite_eq_right (disc_ne_of_lt h)]

/-- A linked list renamed through `m`. -/
theorem Linked.map {link link' : U32Vec} {m : UInt32 → UInt32} : ∀ {x : UInt32} {L : List UInt32},
    Linked link x L → (∀ y ∈ L, (m y).toNat < 2 ^ 31) →
    (∀ y ∈ L, link'.get! (m y).toNat = mh m (link.get! y.toNat)) → Linked link' (mh m x) (L.map m)
  | _, [], h, _, _ => by rw [h, mh_disc]; rfl
  | _, y :: L, ⟨h1, h2, h3⟩, hs, hl => by
      refine ⟨by rw [h1, mh_of_lt m h2], hs y (List.mem_cons_self ..), ?_⟩
      rw [hl y (List.mem_cons_self ..)]
      exact Linked.map h3 (fun z hz => hs z (List.mem_cons_of_mem _ hz))
        (fun z hz => hl z (List.mem_cons_of_mem _ hz))

end Queue

namespace Solver
open Queue

/-- The first loop of `compact_queue` after the variables `P` of the list `P ++ R`. -/
structure I1 (q0 : Queue) (m : UInt32 → UInt32) (P R : List UInt32) (b : Queue × Option UInt32 × UInt32) : Prop where
  pold : b.2.1 = P.getLast?
  prev : b.2.2 = (P.getLast?.map m).getD DISCONNECT
  pin : ∀ x ∈ P, b.1.prev.get! x.toNat = mh m (q0.prev.get! x.toNat)
  pout : ∀ p, (∀ x ∈ P, x.toNat ≠ p) → b.1.prev.get! p = q0.prev.get! p
  nin : ∀ x ∈ P, b.2.1 ≠ some x → b.1.next.get! x.toNat = mh m (q0.next.get! x.toNat)
  nout : ∀ p, (∀ x ∈ P, x.toNat ≠ p) → b.1.next.get! p = q0.next.get! p
  nlast : ∀ x, b.2.1 = some x → b.1.next.get! x.toNat = q0.next.get! x.toNat
  first : b.1.first = if P = [] then q0.first else mh m q0.first
  last : b.1.last = q0.last
  psz : b.1.prev.size = q0.prev.size
  nsz : b.1.next.size = q0.next.size
  srch : b.1.searchIdx = DISCONNECT ∨ b.1.searchIdx ∈ R ∨ b.1.searchIdx ∈ P.map m

theorem len_le_of_lt {L : List UInt32} (hnd : L.Nodup) {n : Nat} (h : ∀ x ∈ L, x.toNat < n) : L.length ≤ n := by
  have h1 : (L.map UInt32.toNat).Nodup := hnd.map UInt32.toNat (fun a b h e => h (UInt32.toNat_inj.mp e))
  have h2 : L.map UInt32.toNat ⊆ List.range n := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact List.mem_range.mpr (h y hy)
  have := List.Nodup.length_le_of_subset h1 h2
  simpa using this

theorem I1.init (q0 : Queue) (m : UInt32 → UInt32) (L : List UInt32)
    (hs : q0.searchIdx = DISCONNECT ∨ q0.searchIdx ∈ L) (q : Queue) (hp : q.prev = q0.prev) (hn : q.next = q0.next)
    (hf : q.first = q0.first) (hl : q.last = q0.last) (hsr : q.searchIdx = q0.searchIdx) :
    I1 q0 m [] L (q, none, DISCONNECT) :=
  ⟨rfl, rfl, fun _ h => absurd h List.not_mem_nil, fun p _ => by rw [hp], fun _ h => absurd h List.not_mem_nil,
    fun p _ => by rw [hn], fun _ h => by simp at h, by rw [hf]; rfl, hl, by rw [hp], by rw [hn],
    by rw [hsr]; rcases hs with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩

/-- The current link of the first loop is the head of the rest of the list. -/
theorem I1.ptr {q0 : Queue} {m : UInt32 → UInt32} {P R : List UInt32} {b : Queue × Option UInt32 × UInt32}
    (h : I1 q0 m P R b) (hL : Linked q0.next q0.first (P ++ R)) :
    (match b.2.1 with | none => b.1.first | some j => b.1.next.get! j.toNat) = R.head?.getD DISCONNECT := by
  rcases List.eq_nil_or_concat P with hP | ⟨P', x, hP⟩
  · subst hP
    rw [h.pold]
    simp only [List.getLast?_nil]
    rw [h.first, ite_eq_left rfl]
    exact hL.head
  · subst hP
    rw [List.concat_eq_append] at h hL
    rw [h.pold, List.getLast?_concat]
    dsimp only
    rw [h.nlast x (by rw [h.pold, List.getLast?_concat])]
    rw [List.append_assoc, List.singleton_append] at hL
    exact (hL.after P').head

theorem take_drop_succ {L R : List UInt32} {j : Nat} {y : UInt32} (h : L.drop j = y :: R) :
    L.take (j + 1) = L.take j ++ [y] ∧ L.drop (j + 1) = R := by
  have hj : j < L.length := by
    apply Classical.byContradiction; intro hj
    rw [List.drop_eq_nil_of_le (by omega)] at h; simp at h
  have hy : L[j] = y := by
    have := congrArg List.head? h
    rw [List.head?_drop] at this; simp at this
    rw [List.getElem?_eq_getElem hj] at this; simpa using this
  refine ⟨?_, ?_⟩
  · rw [List.take_add_one, List.getElem?_eq_getElem hj, hy]; rfl
  · rw [← List.drop_drop, h]; rfl

/-- One step of the first loop of `compact_queue`. -/
theorem I1.step {q0 : Queue} {m : UInt32 → UInt32} {L P R : List UInt32} {y : UInt32}
    {b : Queue × Option UInt32 × UInt32} (h : I1 q0 m P (y :: R) b) (hLe : L = P ++ y :: R)
    (hL : Linked q0.next q0.first L) (hLb : Linked q0.prev q0.last L.reverse) (hnd : L.Nodup)
    (hsz : ∀ x ∈ L, x.toNat < q0.prev.size ∧ x.toNat < q0.next.size) (q' : Queue)
    (e1 : q'.prev = b.1.prev.set! y.toNat b.2.2)
    (e2 : q'.next = (match b.2.1 with | none => b.1.next | some j => b.1.next.set! j.toNat (m y)))
    (e3 : q'.first = (match b.2.1 with | none => m y | some _ => b.1.first))
    (e4 : q'.last = b.1.last)
    (e5 : q'.searchIdx = if y = b.1.searchIdx then m y else b.1.searchIdx) :
    I1 q0 m (P ++ [y]) R (q', some y, m y) := by
  subst hLe
  have hyP : y ∉ P := fun hy => by
    have := List.nodup_append.mp hnd
    exact this.2.2 y hy y (List.mem_cons_self ..) rfl
  have hyn : ∀ x ∈ P, x.toNat ≠ y.toNat := fun x hx e => hyP (by rw [← UInt32.toNat_inj.mp e]; exact hx)
  have hy31 : y.toNat < 2 ^ 31 := hL.small (List.mem_append_right _ (List.mem_cons_self ..))
  have hysz := hsz y (List.mem_append_right _ (List.mem_cons_self ..))
  -- the previous link of `y` is the last of `P`
  have hpy : q0.prev.get! y.toNat = P.getLast?.getD DISCONNECT := by
    rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] at hLb
    have := (hLb.after R.reverse).head
    rw [List.head?_reverse] at this; exact this
  -- the next link of the last of `P` is `y`
  have hnl : ∀ x, b.2.1 = some x → q0.next.get! x.toNat = y := by
    intro x hx
    have := h.ptr hL; rw [hx] at this; dsimp only at this
    rw [← h.nlast x hx]; exact this
  have hxP : ∀ x, b.2.1 = some x → x ∈ P := by
    intro x hx; rw [h.pold] at hx; exact List.mem_of_getLast? hx
  have hpsz : y.toNat < b.1.prev.size := by rw [h.psz]; exact hysz.1
  refine ⟨by simp, by simp, fun x hx => ?_, fun p hp => ?_, fun x hx hne => ?_, fun p hp => ?_, fun x hx => ?_,
    ?_, by rw [e4, h.last], by rw [e1, U32Vec.size_set!, h.psz], ?_, ?_⟩
  · rw [e1]
    rcases List.mem_append.mp hx with hx | hx
    · rw [U32Vec.get!_set!_ne _ _ _ _ (Ne.symm (hyn x hx))]; exact h.pin x hx
    · rw [List.mem_singleton.mp hx, U32Vec.get!_set!_self _ _ _ hpsz, h.prev, hpy]
      rcases List.eq_nil_or_concat P with hP | ⟨P', z, hP⟩
      · subst hP; simp [mh_disc]
      · subst hP
        rw [List.concat_eq_append] at hL ⊢
        rw [List.getLast?_concat]
        show m z = mh m z
        rw [mh_of_lt m (hL.small (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))]
  · rw [e1, U32Vec.get!_set!_ne _ _ _ _ (fun e => hp y (by simp) e)]
    exact h.pout p (fun x hx => hp x (List.mem_append_left _ hx))
  · have hxP' : x ∈ P := by
      rcases List.mem_append.mp hx with hx | hx
      · exact hx
      · exact absurd (by rw [List.mem_singleton.mp hx]) hne
    rw [e2]
    cases hpo : b.2.1 with
    | none => dsimp only; exact h.nin x hxP' (by rw [hpo]; simp)
    | some j =>
      dsimp only
      by_cases hjx : j = x
      · subst hjx
        rw [U32Vec.get!_set!_self _ _ _ (by rw [h.nsz]; exact (hsz j (List.mem_append_left _ hxP')).2), hnl j hpo,
          mh_of_lt m hy31]
      · rw [U32Vec.get!_set!_ne _ _ _ _ (fun e => hjx (UInt32.toNat_inj.mp e))]
        exact h.nin x hxP' (by rw [hpo]; simp; exact fun e => hjx e)
  · rw [e2]
    cases hpo : b.2.1 with
    | none => dsimp only; exact h.nout p (fun x hx => hp x (List.mem_append_left _ hx))
    | some j =>
      dsimp only
      rw [U32Vec.get!_set!_ne _ _ _ _ (fun e => hp j (List.mem_append_left _ (hxP j hpo)) e)]
      exact h.nout p (fun x hx => hp x (List.mem_append_left _ hx))
  · simp only [Option.some.injEq] at hx; subst hx
    rw [e2]
    cases hpo : b.2.1 with
    | none => dsimp only; exact h.nout _ hyn
    | some j =>
      dsimp only
      rw [U32Vec.get!_set!_ne _ _ _ _ (hyn j (hxP j hpo))]
      exact h.nout _ hyn
  · rw [e3, ite_eq_right (by simp)]
    cases hpo : b.2.1 with
    | none =>
      dsimp only
      have hP : P = [] := by rw [h.pold] at hpo; exact List.getLast?_eq_none_iff.mp hpo
      subst hP
      rw [show q0.first = y from by have := hL.head; simpa using this, mh_of_lt m hy31]
    | some j =>
      dsimp only
      have hP : P ≠ [] := fun e => by rw [h.pold, e] at hpo; simp at hpo
      rw [h.first, ite_eq_right hP]
  · rw [e2]
    cases hpo : b.2.1
    · exact h.nsz
    · show (b.1.next.set! _ _).size = _; rw [U32Vec.size_set!]; exact h.nsz
  · rw [e5]
    split
    · right; right; simp
    · rename_i hne
      rcases h.srch with e | e | e
      · left; exact e
      · rcases List.mem_cons.mp e with e | e
        · exact absurd e.symm hne
        · right; left; exact e
      · right; right; rw [List.map_append]; exact List.mem_append_left _ e

/-- The queue after the first loop of `compact_queue` and the terminating link. -/
structure Q1 (q0 : Queue) (m : UInt32 → UInt32) (L : List UInt32) (q : Queue) : Prop where
  pin : ∀ y ∈ L, q.prev.get! y.toNat = mh m (q0.prev.get! y.toNat)
  pout : ∀ p, (∀ y ∈ L, y.toNat ≠ p) → q.prev.get! p = q0.prev.get! p
  nin : ∀ y ∈ L, q.next.get! y.toNat = mh m (q0.next.get! y.toNat)
  nout : ∀ p, (∀ y ∈ L, y.toNat ≠ p) → q.next.get! p = q0.next.get! p
  first : q.first = mh m q0.first
  last : q.last = mh m q0.last
  srch : q.searchIdx = DISCONNECT ∨ q.searchIdx ∈ L.map m
  psz : q.prev.size = q0.prev.size
  nsz : q.next.size = q0.next.size

theorem I1.fin {q0 : Queue} {m : UInt32 → UInt32} {L : List UInt32} {b : Queue × Option UInt32 × UInt32}
    (h : I1 q0 m L [] b) (hL : Linked q0.next q0.first L) (hLb : Linked q0.prev q0.last L.reverse)
    (hsz : ∀ x ∈ L, x.toNat < q0.next.size) (q : Queue) (hp : q.prev = b.1.prev)
    (hn : q.next = (match b.2.1 with | none => b.1.next | some j => b.1.next.set! j.toNat DISCONNECT))
    (hf : q.first = (match b.2.1 with | none => DISCONNECT | some _ => b.1.first))
    (hl : q.last = b.2.2) (hs : q.searchIdx = b.1.searchIdx) : Q1 q0 m L q := by
  have hlast : q0.last = L.getLast?.getD DISCONNECT := by
    have := hLb.head; rw [List.head?_reverse] at this; exact this
  have hxL : ∀ x, b.2.1 = some x → x ∈ L := fun x hx => by rw [h.pold] at hx; exact List.mem_of_getLast? hx
  -- the next link of the last variable is disconnected
  have hnl : ∀ x, b.2.1 = some x → q0.next.get! x.toNat = DISCONNECT := by
    intro x hx
    rw [h.pold] at hx
    obtain ⟨P', hP'⟩ := List.getLast?_eq_some_iff.mp hx
    rw [hP'] at hL
    exact (hL.after P')
  refine ⟨fun y hy => by rw [hp]; exact h.pin y hy, fun p hp' => by rw [hp]; exact h.pout p hp', fun y hy => ?_,
    fun p hp' => ?_, ?_, ?_, ?_, by rw [hp]; exact h.psz, ?_⟩
  · rw [hn]
    cases hpo : b.2.1 with
    | none => exact h.nin y hy (by rw [hpo]; simp)
    | some j =>
      show (b.1.next.set! j.toNat DISCONNECT).get! y.toNat = _
      by_cases hjy : j = y
      · subst hjy
        rw [U32Vec.get!_set!_self _ _ _ (by rw [h.nsz]; exact hsz j hy), hnl j hpo, mh_disc]
      · rw [U32Vec.get!_set!_ne _ _ _ _ (fun e => hjy (UInt32.toNat_inj.mp e))]
        exact h.nin y hy (by rw [hpo]; simp; exact hjy)
  · rw [hn]
    cases hpo : b.2.1 with
    | none => exact h.nout p hp'
    | some j =>
      show (b.1.next.set! j.toNat DISCONNECT).get! p = _
      rw [U32Vec.get!_set!_ne _ _ _ _ (hp' j (hxL j hpo))]
      exact h.nout p hp'
  · rw [hf]
    cases hpo : b.2.1 with
    | none =>
      have hL0 : L = [] := by rw [h.pold] at hpo; exact List.getLast?_eq_none_iff.mp hpo
      subst hL0
      show DISCONNECT = _
      rw [show q0.first = DISCONNECT from hL, mh_disc]
    | some j =>
      show b.1.first = _
      have hL0 : L ≠ [] := fun e => by rw [h.pold, e] at hpo; simp at hpo
      rw [h.first, ite_eq_right hL0]
  · rw [hl, h.prev, hlast]
    cases hg : L.getLast? with
    | none => simp [mh_disc]
    | some z =>
      show m z = mh m z
      rw [mh_of_lt m (hL.small (List.mem_of_getLast? hg))]
  · rw [hs]
    rcases h.srch with e | e | e
    · exact Or.inl e
    · exact absurd e List.not_mem_nil
    · exact Or.inr e
  · rw [hn]
    cases hpo : b.2.1
    · exact h.nsz
    · show (b.1.next.set! _ _).size = _; rw [U32Vec.size_set!]; exact h.nsz

/-- The second loop of `compact_queue` after the variables below `t`. -/
structure I2 (q1 : Queue) (k : Nat → Bool) (ρ : Nat → Nat) (t : Nat) (q : Queue) : Prop where
  moved : ∀ i < t, k i = true → q.prev.get! (ρ i) = q1.prev.get! i ∧ q.next.get! (ρ i) = q1.next.get! i
  rest : ∀ p, t ≤ p → q.prev.get! p = q1.prev.get! p ∧ q.next.get! p = q1.next.get! p
  first : q.first = q1.first
  last : q.last = q1.last
  srch : q.searchIdx = q1.searchIdx
  psz : q.prev.size = q1.prev.size
  nsz : q.next.size = q1.next.size

theorem I2.step {q1 : Queue} {k : Nat → Bool} {ρ : Nat → Nat} {t : Nat} {q : Queue} (h : I2 q1 k ρ t q)
    (hk : k t = true) (hle : ∀ j, k j = true → ρ j ≤ j) (hinj : ∀ i j, k i = true → k j = true → ρ i = ρ j → i = j)
    (hsz : t < q1.prev.size ∧ t < q1.next.size) (q' : Queue)
    (e1 : q'.prev = q.prev.set! (ρ t) (q.prev.get! t)) (e2 : q'.next = q.next.set! (ρ t) (q.next.get! t))
    (e3 : q'.first = q.first) (e4 : q'.last = q.last) (e5 : q'.searchIdx = q.searchIdx) :
    I2 q1 k ρ (t + 1) q' := by
  have hρt := hle t hk
  have hp : ρ t < q.prev.size := by rw [h.psz]; omega
  have hn : ρ t < q.next.size := by rw [h.nsz]; omega
  refine ⟨fun i hi hki => ?_, fun p hp' => ?_, by rw [e3, h.first], by rw [e4, h.last], by rw [e5, h.srch],
    by rw [e1, U32Vec.size_set!, h.psz], by rw [e2, U32Vec.size_set!, h.nsz]⟩
  · rw [e1, e2]
    by_cases hit : i = t
    · subst hit
      rw [U32Vec.get!_set!_self _ _ _ hp, U32Vec.get!_set!_self _ _ _ hn]
      exact h.rest i (Nat.le_refl _)
    · have hne : ρ t ≠ ρ i := fun e => hit (hinj i t hki hk e.symm)
      rw [U32Vec.get!_set!_ne _ _ _ _ hne, U32Vec.get!_set!_ne _ _ _ _ hne]
      exact h.moved i (by omega) hki
  · rw [e1, e2, U32Vec.get!_set!_ne _ _ _ _ (by omega), U32Vec.get!_set!_ne _ _ _ _ (by omega)]
    exact h.rest p (by omega)

theorem I2.skip {q1 : Queue} {k : Nat → Bool} {ρ : Nat → Nat} {t : Nat} {q : Queue} (h : I2 q1 k ρ t q)
    (hk : k t = false) : I2 q1 k ρ (t + 1) q :=
  ⟨fun i hi hki => h.moved i (by
    by_cases hit : i = t
    · subst hit; rw [hk] at hki; exact absurd hki (by simp)
    · omega) hki, fun p hp => h.rest p (by omega), h.first, h.last, h.srch, h.psz, h.nsz⟩

theorem cqLoop2 (m : UInt32 → UInt32) (k : Nat → Bool) (ρ : Nat → Nat) (n : Nat) (q1 : Queue)
    (hm : ∀ j < n, m (UInt32.ofNat j) = if k j then UInt32.ofNat (ρ j) else INVALID_IDX)
    (hinv : ∀ j < n, k j = true → (UInt32.ofNat (ρ j) == INVALID_IDX) = false ∧ (UInt32.ofNat (ρ j)).toNat = ρ j)
    (hle : ∀ j, k j = true → ρ j ≤ j) (hinj : ∀ i j, k i = true → k j = true → ρ i = ρ j → i = j)
    (hsz : n ≤ q1.prev.size ∧ n ≤ q1.next.size) :
    I2 q1 k ρ n (forIn (m := Id) [:n] q1 (fun i (q : Queue) =>
      if (m (UInt32.ofNat i) == INVALID_IDX) = true then pure (ForInStep.yield q)
      else pure (ForInStep.yield
        { prev := q.prev.set! (m (UInt32.ofNat i)).toNat (q.prev.get! i),
          next := q.next.set! (m (UInt32.ofNat i)).toNat (q.next.get! i),
          stamps := q.stamps.set! (m (UInt32.ofNat i)).toNat (q.stamps.get! i),
          first := q.first, last := q.last, stamp := q.stamp, searchIdx := q.searchIdx,
          searchStamp := q.searchStamp }))) := by
  refine forIn_range_yield (fun t q => I2 q1 k ρ t q) _ _ (fun t q ht hq => ?_) q1
    ⟨fun i hi _ => absurd hi (Nat.not_lt_zero _), fun p _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  rw [hm t ht]
  cases hk : k t
  · refine ⟨_, ?_, hq.skip hk⟩
    simp only [Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]; rfl
  · obtain ⟨e1, e2⟩ := hinv t ht hk
    simp only [ite_true, e1, Bool.false_eq_true, ite_false]
    refine ⟨_, rfl, hq.step hk hle hinj ⟨by omega, by omega⟩ _ ?_ ?_ rfl rfl rfl⟩
    · show q.prev.set! _ _ = _; rw [e2]
    · show q.next.set! _ _ = _; rw [e2]

/-- The links after `compact_queue`, in terms of the old queue `q0` with list `L`. -/
structure CQOut (q0 : Queue) (m : UInt32 → UInt32) (L : List UInt32) (ρ : Nat → Nat) (k : Nat → Bool) (n : Nat)
    (q : Queue) : Prop where
  nin : ∀ y ∈ L, q.next.get! (ρ y.toNat) = mh m (q0.next.get! y.toNat)
  pin : ∀ y ∈ L, q.prev.get! (ρ y.toNat) = mh m (q0.prev.get! y.toNat)
  out : ∀ j < n, k j = true → (∀ y ∈ L, y.toNat ≠ j) →
    q.prev.get! (ρ j) = q0.prev.get! j ∧ q.next.get! (ρ j) = q0.next.get! j
  first : q.first = mh m q0.first
  last : q.last = mh m q0.last
  srch : q.searchIdx = DISCONNECT ∨ q.searchIdx ∈ L.map m
  psz : q.prev.size = q0.prev.size
  nsz : q.next.size = q0.next.size

theorem cq_final {q0 : Queue} {m : UInt32 → UInt32} {L : List UInt32} {k : Nat → Bool} {ρ : Nat → Nat} {n : Nat}
    {A : Nat → Bool} (hL : QLL A n q0 L) (hkL : ∀ y ∈ L, k y.toNat = true) {q1 q2 : Queue}
    (h1 : Q1 q0 m L q1) (h2 : I2 q1 k ρ n q2) : CQOut q0 m L ρ k n q2 := by
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun j hj hk hjL => ?_, by rw [h2.first, h1.first], by rw [h2.last, h1.last],
    by rw [h2.srch]; exact h1.srch, by rw [h2.psz, h1.psz], by rw [h2.nsz, h1.nsz]⟩
  · rw [(h2.moved _ (hL.lt hy) (hkL y hy)).2]; exact h1.nin y hy
  · rw [(h2.moved _ (hL.lt hy) (hkL y hy)).1]; exact h1.pin y hy
  · obtain ⟨a1, a2⟩ := h2.moved j hj hk
    rw [a1, a2, h1.pout j hjL, h1.nout j hjL]; exact ⟨rfl, rfl⟩

theorem compactQueue_out (s : Solver) {A : Nat → Bool} {n : Nat} (L : List UInt32) (hL : QLL A n s.queue L)
    (hv : s.vars.toNat = n) (hsr : s.queue.searchIdx = DISCONNECT ∨ s.queue.searchIdx ∈ L)
    (k : Nat → Bool) (ρ : Nat → Nat)
    (hm : ∀ j < n, s.mapIdx (UInt32.ofNat j) = if k j then UInt32.ofNat (ρ j) else INVALID_IDX)
    (hkL : ∀ y ∈ L, k y.toNat = true) (hle : ∀ j, k j = true → ρ j ≤ j)
    (hinj : ∀ i j, k i = true → k j = true → ρ i = ρ j → i = j) (hn : n < 2 ^ 31) :
    CQOut s.queue s.mapIdx L ρ k n s.compactQueue.queue := by
  subst hv
  have hmi : ∀ x, ({ s with queue := {} } : Solver).mapIdx x = s.mapIdx x := fun _ => rfl
  have hlen : L.length ≤ s.vars.toNat := len_le_of_lt hL.nodup (fun x hx => hL.lt hx)
  have hszL : ∀ x ∈ L, x.toNat < s.queue.prev.size ∧ x.toNat < s.queue.next.size :=
    fun x hx => ⟨hL.prev_lt hx, hL.next_lt hx⟩
  have hinv : ∀ j < s.vars.toNat, k j = true →
      (UInt32.ofNat (ρ j) == INVALID_IDX) = false ∧ (UInt32.ofNat (ρ j)).toNat = ρ j := by
    intro j hjn hj
    have := hle j hj
    have e : (UInt32.ofNat (ρ j)).toNat = ρ j := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
    refine ⟨?_, e⟩
    simp only [beq_eq_false_iff_ne]; intro h'
    have := congrArg UInt32.toNat h'; rw [e] at this; simp [INVALID_IDX] at this; omega
  unfold compactQueue
  dsimp only [Id.run]
  simp only [hmi]
  refine id_bind_inv (Q := fun b => I1 s.queue s.mapIdx L [] b)
    (P := fun r : Solver => CQOut s.queue s.mapIdx L ρ k s.vars.toNat r.queue) ?_ ?_
  · refine forIn_range_idx_done (fun j b => j ≤ L.length ∧ I1 s.queue s.mapIdx (L.take j) (L.drop j) b)
      (fun b => I1 s.queue s.mapIdx L [] b) _ _ ?_ ?_ _ ⟨Nat.zero_le _, by
        simp only [List.take_zero, List.drop_zero]; exact I1.init s.queue s.mapIdx L hsr _ rfl rfl rfl rfl rfl⟩
    · intro j ⟨q, pOld, prev⟩ hj ⟨hjl, hb⟩
      have hptr := hb.ptr (by rw [List.take_append_drop]; exact hL.fwd)
      cases hR : L.drop j with
      | nil =>
        have hjL : j = L.length := by
          have := List.drop_eq_nil_iff.mp hR; omega
        right
        refine ⟨(q, pOld, prev), ?_, by rw [hjL, List.take_length, List.drop_length] at hb; exact hb⟩
        rw [hR] at hptr
        simp only [List.head?_nil, Option.getD_none] at hptr
        cases pOld with
        | none =>
          dsimp only at hptr ⊢
          rw [hptr, ite_eq_left disconnected_disc]; rfl
        | some x =>
          dsimp only at hptr ⊢
          simp only [hptr, disconnected_disc, ite_true]; rfl
      | cons y R' =>
        left
        rw [hR] at hptr hb
        simp only [List.head?_cons, Option.getD_some] at hptr
        obtain ⟨t1, t2⟩ := take_drop_succ hR
        have hLe : L = L.take j ++ y :: R' := by rw [← hR, List.take_append_drop]
        have hy31 : y.toNat < 2 ^ 31 := hL.fwd.small (by rw [hLe]; simp)
        have hjl' : j + 1 ≤ L.length := by
          have := congrArg List.length hR; simp at this; omega
        cases pOld with
        | none =>
          dsimp only at hptr ⊢
          rw [hptr, ite_eq_right (by rw [disconnected_of_lt hy31]; simp)]
          split
          · rename_i hs
            refine ⟨_, rfl, hjl', ?_⟩
            rw [t1, t2]
            exact hb.step hLe hL.fwd hL.bwd hL.nodup hszL _ rfl rfl rfl rfl
              (by rw [ite_eq_left (by simpa using hs)])
          · rename_i hs
            refine ⟨_, rfl, hjl', ?_⟩
            rw [t1, t2]
            exact hb.step hLe hL.fwd hL.bwd hL.nodup hszL _ rfl rfl rfl rfl
              (by rw [ite_eq_right (by simpa using hs)])
        | some x =>
          dsimp only at hptr ⊢
          simp only [hptr, disconnected_of_lt hy31, Bool.false_eq_true, ite_false]
          split
          · rename_i hs
            refine ⟨_, rfl, hjl', ?_⟩
            rw [t1, t2]
            exact hb.step hLe hL.fwd hL.bwd hL.nodup hszL _ rfl rfl rfl rfl
              (by rw [ite_eq_left (by simpa using hs)])
          · rename_i hs
            refine ⟨_, rfl, hjl', ?_⟩
            rw [t1, t2]
            exact hb.step hLe hL.fwd hL.bwd hL.nodup hszL _ rfl rfl rfl rfl
              (by rw [ite_eq_right (by simpa using hs)])
    · intro b ⟨h1, _⟩; omega
  · intro b hb
    obtain ⟨q, pOld, prev⟩ := b
    dsimp only
    refine id_bind_inv (Q := fun q2 => ∃ q1, Q1 s.queue s.mapIdx L q1 ∧ I2 q1 k ρ s.vars.toNat q2)
      (P := fun r : Solver => CQOut s.queue s.mapIdx L ρ k s.vars.toNat r.queue) ?_
      (fun q2 ⟨q1, h1, h2⟩ => cq_final hL hkL h1 h2)
    have hsz := hL.size
    cases pOld with
    | none =>
      refine ⟨_, ?_, cqLoop2 s.mapIdx k ρ s.vars.toNat _ hm hinv hle hinj ⟨by rw [hb.psz]; exact hsz.1,
        by show s.vars.toNat ≤ q.next.size; rw [hb.nsz]; exact hsz.2⟩⟩
      exact hb.fin hL.fwd hL.bwd (fun x hx => (hszL x hx).2) _ rfl rfl rfl rfl rfl
    | some x =>
      refine ⟨_, ?_, cqLoop2 s.mapIdx k ρ s.vars.toNat _ hm hinv hle hinj ⟨by rw [hb.psz]; exact hsz.1,
        by show s.vars.toNat ≤ (q.next.set! _ _).size; rw [U32Vec.size_set!, hb.nsz]; exact hsz.2⟩⟩
      exact hb.fin hL.fwd hL.bwd (fun x hx => (hszL x hx).2) _ rfl rfl rfl rfl rfl

theorem nodup_map_on {L : List UInt32} (f : UInt32 → UInt32) (hnd : L.Nodup)
    (hinj : ∀ y ∈ L, ∀ z ∈ L, f y = f z → y = z) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a L ih =>
    have h1 := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih h1.2 (fun y hy z hz e => hinj y (List.mem_cons_of_mem _ hy) z
      (List.mem_cons_of_mem _ hz) e)⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
    have := hinj a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) e.symm
    subst this; exact h1.1 hb

/-- The list invariant of the compacted queue (after the reallocation to `n'` variables). -/
theorem cqOut_ql {q0 q2 : Queue} {m : UInt32 → UInt32} {L : List UInt32} {ρ : Nat → Nat} {k : Nat → Bool}
    {n n' : Nat} {A A' : Nat → Bool} (hL : QLL A n q0 L) (h : CQOut q0 m L ρ k n q2)
    (hmL : ∀ y ∈ L, m y = UInt32.ofNat (ρ y.toNat)) (hAk : ∀ j < n, A j = true → k j = true)
    (hρ : ∀ j < n, k j = true → ρ j < n') (hinj : ∀ i j, k i = true → k j = true → ρ i = ρ j → i = j)
    (hsurj : ∀ p < n', ∃ j < n, k j = true ∧ ρ j = p) (hA' : ∀ j < n, k j = true → A' (ρ j) = A j)
    (hn' : n' ≤ n) (hn : n < 2 ^ 31) :
    QLL A' n' (q2.resizeLinks n') (L.map m) ∧
      ((q2.resizeLinks n').searchIdx = DISCONNECT ∨ (q2.resizeLinks n').searchIdx ∈ L.map m) := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := resizeLinks_fields q2 n'
  have hkL : ∀ y ∈ L, k y.toNat = true := fun y hy => hAk _ (hL.lt hy) ((hL.mem y).mp hy).2
  have hρL : ∀ y ∈ L, ρ y.toNat < n' := fun y hy => hρ _ (hL.lt hy) (hkL y hy)
  have hmT : ∀ y ∈ L, (m y).toNat = ρ y.toNat := fun y hy => by
    rw [hmL y hy]; exact UInt32.toNat_ofNat_of_lt' (by have := hρL y hy; simp [UInt32.size]; omega)
  have hn0 : n ≤ q2.prev.size ∧ n ≤ q2.next.size := by rw [h.psz, h.nsz]; exact hL.size
  have gP : ∀ p < n', (q2.resizeLinks n').prev.get! p = q2.prev.get! p := fun p hp => by
    rw [f1, resizeVec_get, ite_eq_left hp, ite_eq_left (by omega)]
  have gN : ∀ p < n', (q2.resizeLinks n').next.get! p = q2.next.get! p := fun p hp => by
    rw [f2, resizeVec_get, ite_eq_left hp, ite_eq_left (by omega)]
  have hs31 : ∀ y ∈ L, (m y).toNat < 2 ^ 31 := fun y hy => by rw [hmT y hy]; have := hρL y hy; omega
  -- the out-of-list variables
  have hout : ∀ i < n', A' i = false → (q2.resizeLinks n').prev.get! i = DISCONNECT ∧
      (q2.resizeLinks n').next.get! i = DISCONNECT := by
    intro i hi hA
    obtain ⟨j, hj, hk, rfl⟩ := hsurj i hi
    have hAj : A j = false := by rw [← hA' j hj hk]; exact hA
    have hjL : ∀ y ∈ L, y.toNat ≠ j := fun y hy e => by
      have := ((hL.mem y).mp hy).2; rw [e, hAj] at this; simp at this
    obtain ⟨o1, o2⟩ := h.out j hj hk hjL
    rw [gP _ hi, gN _ hi, o1, o2]
    exact ⟨hL.outP j (by have := hL.size.1; omega) (by rw [hAj]; simp),
      hL.outN j (by have := hL.size.2; omega) (by rw [hAj]; simp)⟩
  refine ⟨⟨?_, ?_, ?_, fun x => ?_, fun i hi hnA => ?_, fun i hi hnA => ?_, ?_⟩, ?_⟩
  · rw [f3, h.first]
    exact hL.fwd.map hs31 (fun y hy => by rw [hmT y hy, gN _ (hρL y hy)]; exact h.nin y hy)
  · rw [f4, h.last, ← List.map_reverse]
    exact hL.bwd.map (fun y hy => hs31 y (List.mem_reverse.mp hy))
      (fun y hy => by
        have hy' := List.mem_reverse.mp hy
        rw [hmT y hy', gP _ (hρL y hy')]; exact h.pin y hy')
  · refine nodup_map_on m hL.nodup (fun y hy z hz e => ?_)
    have e' : ρ y.toNat = ρ z.toNat := by rw [← hmT y hy, ← hmT z hz, e]
    exact UInt32.toNat_inj.mp (hinj _ _ (hkL y hy) (hkL z hz) e')
  · constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rw [hmT y hy, hA' _ (hL.lt hy) (hkL y hy)]
      exact ⟨hρL y hy, ((hL.mem y).mp hy).2⟩
    · rintro ⟨hx, hAx⟩
      obtain ⟨j, hj, hk, hρj⟩ := hsurj _ hx
      have hAj : A j = true := by rw [← hA' j hj hk, hρj]; exact hAx
      have hjT : (UInt32.ofNat j).toNat = j := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
      have hyL : UInt32.ofNat j ∈ L := (hL.mem _).mpr ⟨by rw [hjT]; exact hj, by rw [hjT]; exact hAj⟩
      refine List.mem_map.mpr ⟨_, hyL, ?_⟩
      rw [hmL _ hyL, hjT, hρj, UInt32.ofNat_toNat]
  · rw [f1, resizeVec_size] at hi
    have hA : A' i = false := by
      cases e : A' i
      · rfl
      · exact absurd ⟨hi, e⟩ hnA
    exact (hout i hi hA).1
  · rw [f2, resizeVec_size] at hi
    have hA : A' i = false := by
      cases e : A' i
      · rfl
      · exact absurd ⟨hi, e⟩ hnA
    exact (hout i hi hA).2
  · rw [f1, f2, resizeVec_size, resizeVec_size]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · rw [f5]; exact h.srch

/-- A list invariant on all variables below `n` gives the queue invariant. -/
theorem QL.qok {A : Nat → Bool} {n : Nat} {q : Queue} (h : QL A n q) {G : UInt32 → Prop}
    (hG : ∀ v : UInt32, G v ↔ v.toNat < n) : QOK G q := by
  obtain ⟨L, hL, hs⟩ := h
  have hgL : ∀ x ∈ L, G x := fun x hx => (hG x).mpr (hL.lt hx)
  have gd : ∀ x, x = DISCONNECT ∨ x ∈ L → GoodD G x := fun x hx => by
    rcases hx with e | e
    · exact Or.inl e
    · exact Or.inr (hgL x e)
  refine ⟨gd _ hs, gd _ hL.last_mem, fun v hv => ?_, fun v hv => ?_⟩
  · have hvn := (hG v).mp hv
    by_cases hvL : v ∈ L
    · rcases hL.bwd.link_mem (List.mem_reverse.mpr hvL) with e | e
      · exact Or.inl e
      · exact gd _ (Or.inr (List.mem_reverse.mp e))
    · exact Or.inl (hL.outP _ (by have := hL.size.1; omega) (fun ⟨_, h2⟩ => hvL ((hL.mem v).mpr ⟨hvn, h2⟩)))
  · have hvn := (hG v).mp hv
    by_cases hvL : v ∈ L
    · exact gd _ (hL.fwd.link_mem hvL)
    · exact Or.inl (hL.outN _ (by have := hL.size.2; omega) (fun ⟨_, h2⟩ => hvL ((hL.mem v).mpr ⟨hvn, h2⟩)))


/-- The heap invariant along the pushes of `compact_scores`. -/
structure CSInv (old : Heap) (k : Nat → Bool) (ρ : Nat → Nat) (n' : Nat) (i : Nat) (h : Heap) : Prop where
  wf : Heap.WF h
  vars : h.vars ≤ n'
  pos : n' ≤ h.pos.size
  ssz : h.stack.size ≤ i
  cont : ∀ x, h.cont x = true ↔ ∃ p < i, k (old.stack.get! p).toNat = true ∧ ρ (old.stack.get! p).toNat = x

theorem compactScores_spec (s : Solver) (v : UInt32) (k : Nat → Bool) (ρ : Nat → Nat) (n' : Nat)
    (hv : v.toNat = n') (hn' : n' ≤ s.vars.toNat)
    (hm : ∀ j < s.vars.toNat, s.mapIdx (UInt32.ofNat j) = if k j then UInt32.ofNat (ρ j) else INVALID_IDX)
    (hρ : ∀ j, k j = true → ρ j < n') (hinj : ∀ i j, k i = true → k j = true → ρ i = ρ j → i = j)
    (hw : Heap.WF s.scores) (hsv : s.scores.vars ≤ s.vars.toNat) (hn : s.vars.toNat < 2 ^ 30) :
    Heap.WF (s.compactScores v).scores ∧ (s.compactScores v).scores.vars ≤ n' ∧
    n' ≤ (s.compactScores v).scores.pos.size ∧
    ∀ j, s.scores.cont j = true → k j = true → (s.compactScores v).scores.cont (ρ j) = true := by
  have hmi : ∀ x, ({ s with scores := {} } : Solver).mapIdx x = s.mapIdx x := fun _ => rfl
  have hinv : UInt32.ofNat (2 ^ 32 - 1) = INVALID_IDX := rfl
  have hmρ : ∀ j, k j = true → (UInt32.ofNat (ρ j) == INVALID_IDX) = false ∧ (UInt32.ofNat (ρ j)).toNat = ρ j := by
    intro j hj
    have := hρ j hj
    have e : (UInt32.ofNat (ρ j)).toNat = ρ j := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
    refine ⟨?_, e⟩
    simp only [beq_eq_false_iff_ne]; intro h'
    have := congrArg UInt32.toNat h'; rw [e] at this; simp [INVALID_IDX] at this; omega
  -- the empty heap of size `n'`
  have h0 : Heap.WF (({} : Heap).resize v.toNat) ∧ (({} : Heap).resize v.toNat).vars = 0 ∧
      n' ≤ (({} : Heap).resize v.toNat).pos.size ∧ (({} : Heap).resize v.toNat).stack.size = 0 := by
    by_cases hz : v.toNat = 0
    · have e : ({} : Heap).resize v.toNat = {} := by
        unfold Heap.resize; dsimp only; rw [ite_eq_left (by omega)]
      rw [e]; exact ⟨Heap.wf_of_empty _ rfl rfl, rfl, by rw [← hv, hz]; simp, rfl⟩
    · obtain ⟨r1, r2, r3⟩ := Heap.resize_empty v.toNat (by omega)
      exact ⟨Heap.wf_of_empty _ r1 r2, r2, by rw [← hv]; exact r3, r1⟩
  -- the update loop keeps the empty contents
  have hstk : ∀ p < s.scores.stack.size, (s.scores.stack.get! p).toNat < s.vars.toNat := fun p hp => by
    have := (hw.stk p hp).1; omega
  have hmS : ∀ p < s.scores.stack.size, s.mapIdx (s.scores.stack.get! p) =
      if k (s.scores.stack.get! p).toNat then UInt32.ofNat (ρ (s.scores.stack.get! p).toNat) else INVALID_IDX := by
    intro p hp
    have := hm _ (hstk p hp); rw [UInt32.ofNat_toNat] at this; exact this
  -- the push loop
  have hpush : ∀ h1 : Heap, Heap.WF h1 → h1.vars ≤ n' → n' ≤ h1.pos.size → h1.stack.size = 0 →
      (∀ x, h1.cont x = false) →
      CSInv s.scores k ρ n' s.scores.stack.size (forIn (m := Id) [:s.scores.stack.size] h1 (fun i (h : Heap) =>
        if (s.mapIdx (s.scores.stack.get! i) == INVALID_IDX) = true then pure (ForInStep.yield h)
        else pure (ForInStep.yield (h.push (s.mapIdx (s.scores.stack.get! i)))))) := by
    intro h1 w1 w2 w3 w4 w5
    refine forIn_range_yield (CSInv s.scores k ρ n') _ _ (fun i h hi hh => ?_) h1
      ⟨w1, w2, w3, by rw [w4]; exact Nat.zero_le _, fun x => by rw [w5 x]; simp⟩
    rw [hmS i hi]
    by_cases hk : k (s.scores.stack.get! i).toNat = true
    · rw [ite_eq_left hk, ite_eq_right (by rw [(hmρ _ hk).1]; simp)]
      obtain ⟨e1, e2⟩ := hmρ _ hk
      have hlt : (UInt32.ofNat (ρ (s.scores.stack.get! i).toNat)).toNat < h.pos.size := by
        rw [e2]; have := hρ _ hk; have := hh.pos; omega
      have hnc : h.contains (UInt32.ofNat (ρ (s.scores.stack.get! i).toNat)) = false := by
        rw [Heap.contains_eq, e2]
        cases hc : h.cont (ρ (s.scores.stack.get! i).toNat)
        · rfl
        · obtain ⟨p, hp, hkp, hρp⟩ := (hh.cont _).mp hc
          have := hinj _ _ hkp hk hρp
          have hpi : p = i := by
            have a1 := (hw.stk p (by omega)).2
            have a2 := (hw.stk i hi).2
            rw [this] at a1; omega
          omega
      have hsm : h.stack.size + 1 < 2 ^ 31 := by
        have := hw.small; have := hh.ssz; omega
      obtain ⟨p1, p2, _, _, p5, p6, p7⟩ := Heap.push_spec h hh.wf _ hlt hnc hsm
      refine ⟨_, rfl, ⟨p1, by have := hh.vars; rw [e2] at p7; have := hρ _ hk; omega, by rw [p2]; exact hh.pos,
        by rw [p5]; have := hh.ssz; omega, fun x => ?_⟩⟩
      rw [p6, e2]
      simp only [Bool.or_eq_true, beq_iff_eq]
      rw [hh.cont x]
      constructor
      · rintro (⟨p, hp, hkp, hρp⟩ | hx)
        · exact ⟨p, by omega, hkp, hρp⟩
        · exact ⟨i, by omega, hk, hx.symm⟩
      · rintro ⟨p, hp, hkp, hρp⟩
        by_cases hpi : p = i
        · subst hpi; right; exact hρp.symm
        · left; exact ⟨p, by omega, hkp, hρp⟩
    · rw [ite_eq_right hk, ite_eq_left (by simp)]
      refine ⟨_, rfl, ⟨hh.wf, hh.vars, hh.pos, by have := hh.ssz; omega, fun x => ?_⟩⟩
      rw [hh.cont x]
      constructor
      · rintro ⟨p, hp, hkp, hρp⟩; exact ⟨p, by omega, hkp, hρp⟩
      · rintro ⟨p, hp, hkp, hρp⟩
        by_cases hpi : p = i
        · subst hpi; rw [hkp] at hk; simp at hk
        · exact ⟨p, by omega, hkp, hρp⟩
  -- the update loop
  have hupd : ∀ h1 : Heap, Heap.WF h1 → h1.vars ≤ n' → n' ≤ h1.pos.size → h1.stack.size = 0 →
      (∀ x, h1.cont x = false) →
      let r := forIn (m := Id) [:s.vars.toNat] h1 (fun i (h : Heap) =>
        if (s.mapIdx (UInt32.ofNat i) == INVALID_IDX) = true then pure (ForInStep.yield h)
        else pure (ForInStep.yield (h.update (s.mapIdx (UInt32.ofNat i)) (s.scores.getScore (UInt32.ofNat i)))))
      Heap.WF r ∧ r.vars ≤ n' ∧ n' ≤ r.pos.size ∧ r.stack.size = 0 ∧ ∀ x, r.cont x = false := by
    intro h1 w1 w2 w3 w4 w5
    refine forIn_range_yield (fun _ (h : Heap) => Heap.WF h ∧ h.vars ≤ n' ∧ n' ≤ h.pos.size ∧ h.stack.size = 0 ∧
      ∀ x, h.cont x = false) _ _ (fun i h hi hh => ?_) h1 ⟨w1, w2, w3, w4, w5⟩
    obtain ⟨g1, g2, g3, g4, g5⟩ := hh
    rw [hm i hi]
    by_cases hk : k i = true
    · rw [ite_eq_left hk, ite_eq_right (by rw [(hmρ _ hk).1]; simp)]
      obtain ⟨_, e2⟩ := hmρ _ hk
      have hlt : (UInt32.ofNat (ρ i)).toNat < h.pos.size := by rw [e2]; have := hρ _ hk; omega
      obtain ⟨u1, u2, _, _, u5, u6, u7⟩ := Heap.update_spec h g1 _ (s.scores.getScore (UInt32.ofNat i)) hlt
      refine ⟨_, rfl, u1, by rw [e2] at u7; have := hρ _ hk; omega, by rw [u2]; exact g3, by rw [u5]; exact g4,
        fun x => by rw [u6]; exact g5 x⟩
    · rw [ite_eq_right hk, ite_eq_left (by simp)]
      exact ⟨_, rfl, g1, g2, g3, g4, g5⟩
  obtain ⟨i1, i2, i3, i4⟩ := h0
  have i5 : ∀ x, (({} : Heap).resize v.toNat).cont x = false := Heap.cont_of_empty _ i2
  have hfin : ∀ (h2 : Heap), CSInv s.scores k ρ n' s.scores.stack.size h2 →
      Heap.WF h2 ∧ h2.vars ≤ n' ∧ n' ≤ h2.pos.size ∧
      ∀ j, s.scores.cont j = true → k j = true → h2.cont (ρ j) = true := by
    intro h2 hc
    refine ⟨hc.wf, hc.vars, hc.pos, fun j hj hkj => (hc.cont _).mpr ?_⟩
    have hjv : j < s.scores.vars := by unfold Heap.cont at hj; simp at hj; exact hj.1
    obtain ⟨p1, p2⟩ := hw.pos j hjv (by unfold Heap.cont at hj; simp at hj; simpa using hj.2)
    exact ⟨(s.scores.pos.get! j).toNat, p1, by rw [p2]; exact hkj, by rw [p2]⟩
  unfold compactScores
  dsimp only [Id.run]
  simp only [hmi]
  split
  · obtain ⟨j1, j2, j3, j4, j5⟩ := hupd _ i1 (by omega) i3 i4 i5
    exact hfin _ (hpush _ j1 j2 j3 j4 j5)
  · exact hfin _ (hpush _ i1 (by omega) i3 i4 i5)


open Arena


/-- The queue and the heap after the tail of the finalization. -/
theorem finTail_qs (S : Solver) (vars : UInt32) (mf : Lit) :
    ∃ U : Solver, U.queue = S.queue ∧ U.scores = S.scores ∧ U.vars = S.vars ∧ U.exportMap = S.exportMap ∧
      U.importBits = S.importBits ∧ U.importLit = (finTail S vars mf).importLit ∧
      (finTail S vars mf).queue = U.compactQueue.queue.resizeLinks vars.toNat ∧
      (finTail S vars mf).scores = (U.compactQueue.compactScores vars).scores.resize vars.toNat ∧
      (finTail S vars mf).stable = S.stable := by
  rw [finTail_eq]
  generalize hU : (if (mf != INVALID_LIT) = true then S.compactTrail.compactLiteralsLoop.compactUnits mf
    else S.compactTrail.compactLiteralsLoop) = U
  have eU : U.queue = S.queue ∧ U.scores = S.scores ∧ U.vars = S.vars ∧ U.exportMap = S.exportMap ∧
      U.importBits = S.importBits ∧ U.stable = S.stable := by
    rw [← hU]; split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have eS : (U.compactQueue.compactScores vars).queue = U.compactQueue.queue ∧
      (U.compactQueue.compactScores vars).stable = U.stable ∧
      (U.compactQueue.compactScores vars).importLit = U.importLit := by
    unfold compactScores; dsimp only [Id.run]; split <;> exact ⟨rfl, rfl, rfl⟩
  refine ⟨U, eU.1, eU.2.1, eU.2.2.1, eU.2.2.2.1, eU.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
  all_goals generalize U.compactQueue.compactScores vars = V at eS ⊢
  · show U.importLit = V.importLit
    rw [eS.2.2]
  · show V.queue.resizeLinks vars.toNat = _
    rw [eS.1]
  · rfl
  · show V.stable = S.stable
    rw [eS.2.1, eU.2.2.2.2.2]


/-- `map_idx` during the finalization of compaction. -/
theorem mapIdx_compact {Φ : (Nat → Bool) → Prop} {u b W X : Solver} {st : U32Vec × ByteArray × U32Vec × Lit × UInt32}
    (h : CmpPre Φ u) (hB : BMaps u b) (himp : ImportOK b) (hI : CLInv u u.vars.toNat st)
    (x3 : X.exportMap = st.2.2.1) (x5 : X.vars = u.vars) (x6 : actF X.flags = actF u.flags)
    (x7 : fxS X.flags = fxS u.flags) (hE : W.exportMap = clearExport X) (hIB : W.importBits = b.importBits)
    (hIL : W.importLit = b.importLit) :
    ∀ j < u.vars.toNat, W.mapIdx (UInt32.ofNat j) =
      if keepV u.flags j then UInt32.ofNat (cntK u.flags j) else INVALID_IDX := by
  intro j hj
  have hn := h.sinv.ws.varsBound
  have hjT : (UInt32.ofNat j).toNat = j := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  have hF : fixF X.flags = fixF u.flags := funext (fxK_fix (congrArg Prod.fst x7))
  have hfirst : firstF X.flags j = firstF u.flags j := by unfold firstF anyFixed; rw [hF]
  have hce := clearExport_spec X (by rw [x5]; exact hn) j
  rw [hfirst, x6, x5, x3, hI.em j] at hce
  have hW : W.exportMap.get! j = if j < u.vars.toNat ∧ firstF u.flags j = false ∧ actF u.flags j = false then 0
      else (if j < u.vars.toNat ∧ clrV u.flags j = true then 0 else u.exportMap.get! j) := by rw [hE]; exact hce
  unfold mapIdx
  dsimp only
  rw [hIB, hIL, hjT, hW]
  cases hk : keepV u.flags j
  · -- a dropped variable: its export is cleared
    have hf0 : firstF u.flags j = false := by unfold keepV at hk; simp at hk; exact hk.1
    have ha0 : actF u.flags j = false := by
      cases e : actF u.flags j
      · rfl
      · exfalso
        unfold keepV at hk; rw [hf0, e] at hk; simp at hk
        have := h.fna j hj hk; rw [e] at this; simp at this
    have hc : j < u.vars.toNat ∧ firstF u.flags j = false ∧ actF u.flags j = false := ⟨hj, hf0, ha0⟩
    rw [ite_eq_left hc]
    rfl
  · have hc : ¬ (j < u.vars.toNat ∧ firstF u.flags j = false ∧ actF u.flags j = false) := by
      rintro ⟨_, h1, h2⟩; unfold keepV at hk; rw [h1, h2] at hk; simp at hk
    have hd0 : dropV u.flags j = false := keepV_not_drop hk
    have hd : ¬ (j < u.vars.toNat ∧ clrV u.flags j = true) := by
      rintro ⟨_, h1⟩; rw [dropV_of_clrV h1] at hd0; simp at hd0
    rw [ite_eq_right hc, ite_eq_right hd]
    have hne0 := h.em.nelim hj hd0
    have e1 := (h.imp.2.1 j hj).1
    obtain ⟨e2, e3⟩ := h.live hj hne0
    generalize hen : u.exportMap.get! j = en at e1 e2 e3 ⊢
    have hne : (en == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro e; rw [e] at e1; simp at e1
    rw [hne, ite_eq_right (by simp), ite_eq_left rfl]
    -- the external variable stays imported
    have hIb : b.Imported en.toNat := by
      refine (hB.imp _).mpr ⟨e2, fun k hkv hdk e => ?_⟩
      have hke : elimF u.flags k = false := by
        cases e' : elimF u.flags k
        · rfl
        · have := (h.elink k hkv).mp e'; rw [e] at this; exact absurd this (not_elimImp_of_imported e2)
      have f3 := (h.live hkv hke).2
      rw [e, e3] at f3
      have hkj : k = j := by
        have := congrArg (fun l : Lit => (IDX l).toNat) f3
        rw [IDX_LIT_toNat _ (by rw [hjT]; omega), IDX_LIT_toNat _ (by simp; omega), hjT,
          UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)] at this
        exact this.symm
      rw [hkj, hd0] at hdk; simp at hdk
    rw [ite_eq_right (by have := (himp.1 _ hIb).2.2; simp [this])]
    have hidx : (IDX (u.importLit.get! en.toNat)).toNat = j := by
      rw [e3, IDX_LIT_toNat _ (by rw [hjT]; omega), hjT]
    have hcl : cntK u.flags j < 2 ^ 30 := by have := cntK_le u.flags j; omega
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]
    cases hfx : fixF u.flags j
    · rw [hB.unfixed _ hIb (by rw [hidx]; exact hfx), e3]
      unfold newLit
      rw [ite_eq_right (by unfold NEGATED LIT; simp; bv_k), IDX_LIT_toNat (UInt32.ofNat j) (by rw [hjT]; omega), hjT,
        IDX_LIT_toNat _ (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega),
        UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]
    · have hff := ff0_of_keep hj hfx hk
      obtain ⟨m1, m2⟩ := idx_mfx u hn
      by_cases hrt : u.RootTrue (u.importLit.get! en.toNat)
      · rw [hB.fixedT _ hIb (by rw [hidx]; exact hfx) hrt, m1, hff]
      · rw [hB.fixedF _ hIb (by rw [hidx]; exact hfx) hrt, m2, hff]

/-! ### The stamps of the compacted queue

The first loop of `compact_queue` stamps the variables `1, 2, …` in list order and moves the
search cursor to the new index; the second loop copies the stamps to the new indices. -/

theorem nodup_idx_unique {L : List UInt32} (hnd : L.Nodup) {i j : Nat} {x : UInt32}
    (hi : L[i]? = some x) (hj : L[j]? = some x) : i = j := by
  obtain ⟨hi1, hi2⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj1, hj2⟩ := List.getElem?_eq_some_iff.mp hj
  exact (List.Nodup.getElem_inj hnd).mp (hi2.trans hj2.symm)

/-- The stamps and the search cursor in the first loop of `compact_queue` after `P` of `P ++ R`. -/
structure J1 (q0 : Queue) (m : UInt32 → UInt32) (P R : List UInt32) (b : Queue × Option UInt32 × UInt32) : Prop where
  stamp : b.1.stamp.toNat = P.length
  sin : ∀ k (hk : k < P.length), (b.1.stamps.get! (P[k]).toNat).toNat = k + 1
  sout : ∀ p, (∀ x ∈ P, x.toNat ≠ p) → b.1.stamps.get! p = q0.stamps.get! p
  ssz : b.1.stamps.size = q0.stamps.size
  sD : q0.searchIdx = DISCONNECT → b.1.searchIdx = DISCONNECT ∧ b.1.searchStamp = q0.searchStamp
  sR : ∀ i, (P ++ R)[i]? = some q0.searchIdx →
    (P.length ≤ i → b.1.searchIdx = q0.searchIdx ∧ b.1.searchStamp = q0.searchStamp) ∧
    (i < P.length → ∃ k, i ≤ k ∧ ∃ hk : k < P.length, b.1.searchIdx = m (P[k]) ∧ b.1.searchStamp.toNat = k + 1)

theorem J1.init (q0 : Queue) (m : UInt32 → UInt32) (L : List UInt32) (q : Queue) (hst : q.stamp = 0)
    (hs : q.stamps = q0.stamps) (hsi : q.searchIdx = q0.searchIdx) (hss : q.searchStamp = q0.searchStamp) :
    J1 q0 m [] L (q, none, DISCONNECT) :=
  ⟨by show q.stamp.toNat = 0; rw [hst]; rfl, fun k hk => absurd hk (Nat.not_lt_zero _),
    fun p _ => by show q.stamps.get! p = _; rw [hs], by show q.stamps.size = _; rw [hs],
    fun e => ⟨by show q.searchIdx = _; rw [hsi, e], hss⟩,
    fun _ _ => ⟨fun _ => ⟨hsi, hss⟩, fun hi => absurd hi (Nat.not_lt_zero _)⟩⟩

theorem J1.step {q0 : Queue} {m : UInt32 → UInt32} {L P R : List UInt32} {y : UInt32}
    {b : Queue × Option UInt32 × UInt32} (h : J1 q0 m P (y :: R) b) (hLe : L = P ++ y :: R) (hnd : L.Nodup)
    (hy31 : y.toNat < 2 ^ 31) (hysz : y.toNat < q0.stamps.size) (hlen : L.length < 2 ^ 32) (q' : Queue)
    (e5 : q'.searchIdx = if y = b.1.searchIdx then m y else b.1.searchIdx)
    (e6 : q'.stamps = b.1.stamps.set! y.toNat (b.1.stamp + 1)) (e7 : q'.stamp = b.1.stamp + 1)
    (e8 : q'.searchStamp = if y = b.1.searchIdx then b.1.stamp + 1 else b.1.searchStamp) :
    J1 q0 m (P ++ [y]) R (q', some y, m y) := by
  subst hLe
  have hyP : y ∉ P := fun hy => (List.nodup_append.mp hnd).2.2 y hy y (List.mem_cons_self ..) rfl
  have hyn : ∀ x ∈ P, x.toNat ≠ y.toNat := fun x hx e => hyP (by rw [← UInt32.toNat_inj.mp e]; exact hx)
  have hlenP : P.length + 1 < 2 ^ 32 := by simp at hlen; omega
  have hs1 : (b.1.stamp + 1).toNat = P.length + 1 := by
    rw [UInt32.toNat_add, h.stamp]; simp; omega
  have hysz' : y.toNat < b.1.stamps.size := by rw [h.ssz]; exact hysz
  have hyD : y ≠ DISCONNECT := disc_ne_of_lt hy31
  have hyi : (P ++ y :: R)[P.length]? = some y := by simp
  refine ⟨?_, fun k hk => ?_, fun p hp => ?_, by show q'.stamps.size = _; rw [e6, U32Vec.size_set!, h.ssz],
    fun hd => ?_, fun i hi => ?_⟩
  · show q'.stamp.toNat = (P ++ [y]).length; rw [e7, hs1]; simp
  · show (q'.stamps.get! ((P ++ [y])[k]).toNat).toNat = k + 1
    rw [e6]
    by_cases hkP : k < P.length
    · rw [List.getElem_append_left hkP, U32Vec.get!_set!_ne _ _ _ _ (Ne.symm (hyn _ (List.getElem_mem hkP)))]
      exact h.sin k hkP
    · have hk' : k = P.length := by simp at hk; omega
      subst hk'
      have e : (P ++ [y])[P.length]'hk = y := by simp
      rw [e, U32Vec.get!_set!_self _ _ _ hysz', hs1]
  · show q'.stamps.get! p = _
    rw [e6, U32Vec.get!_set!_ne _ _ _ _ (fun e => hp y (by simp) e)]
    exact h.sout p (fun x hx => hp x (List.mem_append_left _ hx))
  · obtain ⟨h1, h2⟩ := h.sD hd
    have hne : ¬ y = b.1.searchIdx := by rw [h1]; exact hyD
    exact ⟨by show q'.searchIdx = _; rw [e5, ite_eq_right hne, h1], by show q'.searchStamp = _; rw [e8, ite_eq_right hne, h2]⟩
  · have hi' : (P ++ y :: R)[i]? = some q0.searchIdx := by simpa using hi
    obtain ⟨g1, g2⟩ := h.sR i hi'
    refine ⟨fun hle => ?_, fun hlt => ?_⟩
    · have hle' : P.length ≤ i := by simp at hle; omega
      obtain ⟨c1, c2⟩ := g1 hle'
      have hne : ¬ y = b.1.searchIdx := by
        intro e
        rw [c1] at e
        rw [← e] at hi'
        have := nodup_idx_unique hnd hyi hi'
        simp at hle; omega
      exact ⟨by show q'.searchIdx = _; rw [e5, ite_eq_right hne, c1],
        by show q'.searchStamp = _; rw [e8, ite_eq_right hne, c2]⟩
    · by_cases hiP : i < P.length
      · obtain ⟨k, hik, hk, c1, c2⟩ := g2 hiP
        by_cases he : y = b.1.searchIdx
        · refine ⟨P.length, by omega, by simp, ?_, ?_⟩
          · show q'.searchIdx = _; rw [e5, ite_eq_left he]; simp
          · show q'.searchStamp.toNat = _; rw [e8, ite_eq_left he, hs1]
        · refine ⟨k, hik, by simp; omega, ?_, ?_⟩
          · show q'.searchIdx = _; rw [e5, ite_eq_right he, c1, List.getElem_append_left hk]
          · show q'.searchStamp.toNat = _; rw [e8, ite_eq_right he]; exact c2
      · have hiE : i = P.length := by simp at hlt; omega
        subst hiE
        obtain ⟨c1, c2⟩ := g1 (Nat.le_refl _)
        have hy0 : y = q0.searchIdx := by rw [hyi] at hi'; simpa using hi'
        have he : y = b.1.searchIdx := by rw [c1]; exact hy0
        refine ⟨P.length, Nat.le_refl _, by simp, ?_, ?_⟩
        · show q'.searchIdx = _; rw [e5, ite_eq_left he]; simp
        · show q'.searchStamp.toNat = _; rw [e8, ite_eq_left he, hs1]


/-- The stamps and the search cursor after the first loop and the terminating link. -/
structure JQ1 (q0 : Queue) (m : UInt32 → UInt32) (L : List UInt32) (q : Queue) : Prop where
  stamp : q.stamp.toNat = L.length
  sin : ∀ k (hk : k < L.length), (q.stamps.get! (L[k]).toNat).toNat = k + 1
  ssz : q.stamps.size = q0.stamps.size
  sD : q0.searchIdx = DISCONNECT → q.searchIdx = DISCONNECT ∧ q.searchStamp = q0.searchStamp
  sR : ∀ i, L[i]? = some q0.searchIdx →
    ∃ k, i ≤ k ∧ ∃ hk : k < L.length, q.searchIdx = m (L[k]) ∧ q.searchStamp.toNat = k + 1

theorem J1.fin {q0 : Queue} {m : UInt32 → UInt32} {L : List UInt32} {b : Queue × Option UInt32 × UInt32}
    (h : J1 q0 m L [] b) (q : Queue) (hs : q.stamps = b.1.stamps) (hst : q.stamp = b.1.stamp)
    (hsi : q.searchIdx = b.1.searchIdx) (hss : q.searchStamp = b.1.searchStamp) : JQ1 q0 m L q :=
  ⟨by rw [hst]; exact h.stamp, fun k hk => by rw [hs]; exact h.sin k hk, by rw [hs]; exact h.ssz,
   fun e => by rw [hsi, hss]; exact h.sD e,
   fun i hi => by
     have hi' : (L ++ [])[i]? = some q0.searchIdx := by simpa using hi
     have hlt : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
     obtain ⟨k, hik, hk, c1, c2⟩ := (h.sR i hi').2 hlt
     exact ⟨k, hik, hk, by rw [hsi]; exact c1, by rw [hss]; exact c2⟩⟩

/-- The stamps in the second loop of `compact_queue` after the variables below `t`. -/
structure J2 (q1 : Queue) (k : Nat → Bool) (ρ : Nat → Nat) (t : Nat) (q : Queue) : Prop where
  moved : ∀ i < t, k i = true → q.stamps.get! (ρ i) = q1.stamps.get! i
  rest : ∀ p, t ≤ p → q.stamps.get! p = q1.stamps.get! p
  stamp : q.stamp = q1.stamp
  srch : q.searchIdx = q1.searchIdx
  sst : q.searchStamp = q1.searchStamp
  ssz : q.stamps.size = q1.stamps.size

theorem cqLoop2s (m : UInt32 → UInt32) (k : Nat → Bool) (ρ : Nat → Nat) (n : Nat) (q1 : Queue)
    (hm : ∀ j < n, m (UInt32.ofNat j) = if k j then UInt32.ofNat (ρ j) else INVALID_IDX)
    (hinv : ∀ j < n, k j = true → (UInt32.ofNat (ρ j) == INVALID_IDX) = false ∧ (UInt32.ofNat (ρ j)).toNat = ρ j)
    (hle : ∀ j, k j = true → ρ j ≤ j) (hinj : ∀ i j, k i = true → k j = true → ρ i = ρ j → i = j)
    (hsz : n ≤ q1.stamps.size) :
    J2 q1 k ρ n (forIn (m := Id) [:n] q1 (fun i (q : Queue) =>
      if (m (UInt32.ofNat i) == INVALID_IDX) = true then pure (ForInStep.yield q)
      else pure (ForInStep.yield
        { prev := q.prev.set! (m (UInt32.ofNat i)).toNat (q.prev.get! i),
          next := q.next.set! (m (UInt32.ofNat i)).toNat (q.next.get! i),
          stamps := q.stamps.set! (m (UInt32.ofNat i)).toNat (q.stamps.get! i),
          first := q.first, last := q.last, stamp := q.stamp, searchIdx := q.searchIdx,
          searchStamp := q.searchStamp }))) := by
  refine forIn_range_yield (fun t q => J2 q1 k ρ t q) _ _ (fun t q ht hq => ?_) q1
    ⟨fun i hi _ => absurd hi (Nat.not_lt_zero _), fun p _ => rfl, rfl, rfl, rfl, rfl⟩
  rw [hm t ht]
  cases hk : k t
  · refine ⟨_, ?_, ⟨fun i hi hki => hq.moved i (by
        by_cases hit : i = t
        · subst hit; rw [hk] at hki; exact absurd hki (by simp)
        · omega) hki, fun p hp => hq.rest p (by omega), hq.stamp, hq.srch, hq.sst, hq.ssz⟩⟩
    simp only [Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]; rfl
  · obtain ⟨e1, e2⟩ := hinv t ht hk
    simp only [ite_true, e1, Bool.false_eq_true, ite_false]
    refine ⟨_, rfl, ?_⟩
    have hρt := hle t hk
    have hs : ρ t < q.stamps.size := by rw [hq.ssz]; omega
    refine ⟨fun i hi hki => ?_, fun p hp => ?_, hq.stamp, hq.srch, hq.sst, ?_⟩
    · show (q.stamps.set! (UInt32.ofNat (ρ t)).toNat (q.stamps.get! t)).get! (ρ i) = _
      rw [e2]
      by_cases hit : i = t
      · subst hit
        rw [U32Vec.get!_set!_self _ _ _ hs]
        exact hq.rest i (Nat.le_refl _)
      · have hne : ρ t ≠ ρ i := fun e => hit (hinj i t hki hk e.symm)
        rw [U32Vec.get!_set!_ne _ _ _ _ hne]
        exact hq.moved i (by omega) hki
    · show (q.stamps.set! (UInt32.ofNat (ρ t)).toNat (q.stamps.get! t)).get! p = _
      rw [e2, U32Vec.get!_set!_ne _ _ _ _ (by omega)]
      exact hq.rest p (by omega)
    · show (q.stamps.set! (UInt32.ofNat (ρ t)).toNat (q.stamps.get! t)).size = _
      rw [U32Vec.size_set!, hq.ssz]

/-- The stamps and the search cursor after `compact_queue`. -/
structure CQS (q0 : Queue) (m : UInt32 → UInt32) (L : List UInt32) (ρ : Nat → Nat) (q : Queue) : Prop where
  sin : ∀ k (hk : k < L.length), (q.stamps.get! (ρ (L[k]).toNat)).toNat = k + 1
  stamp : q.stamp.toNat = L.length
  ssz : q.stamps.size = q0.stamps.size
  sD : q0.searchIdx = DISCONNECT → q.searchIdx = DISCONNECT ∧ q.searchStamp = q0.searchStamp
  sR : ∀ i, L[i]? = some q0.searchIdx →
    ∃ k, i ≤ k ∧ ∃ hk : k < L.length, q.searchIdx = m (L[k]) ∧ q.searchStamp.toNat = k + 1

theorem cqs_final {q0 : Queue} {m : UInt32 → UInt32} {L : List UInt32} {k : Nat → Bool} {ρ : Nat → Nat} {n : Nat}
    (hkL : ∀ y ∈ L, k y.toNat = true) (hlt : ∀ y ∈ L, y.toNat < n) {q1 q2 : Queue}
    (h1 : JQ1 q0 m L q1) (h2 : J2 q1 k ρ n q2) : CQS q0 m L ρ q2 :=
  ⟨fun j hj => by
      rw [h2.moved _ (hlt _ (List.getElem_mem hj)) (hkL _ (List.getElem_mem hj))]; exact h1.sin j hj,
    by rw [h2.stamp]; exact h1.stamp, by rw [h2.ssz, h1.ssz],
    fun e => by rw [h2.srch, h2.sst]; exact h1.sD e,
    fun i hi => by
      obtain ⟨j, hij, hj, c1, c2⟩ := h1.sR i hi
      exact ⟨j, hij, hj, by rw [h2.srch]; exact c1, by rw [h2.sst]; exact c2⟩⟩

/-- `compact_queue` stamps the list in order and moves the search cursor forward along it. -/
theorem compactQueue_stamps (s : Solver) {A : Nat → Bool} {n : Nat} (L : List UInt32) (hL : QLL A n s.queue L)
    (hv : s.vars.toNat = n) (hsr : s.queue.searchIdx = DISCONNECT ∨ s.queue.searchIdx ∈ L)
    (k : Nat → Bool) (ρ : Nat → Nat)
    (hm : ∀ j < n, s.mapIdx (UInt32.ofNat j) = if k j then UInt32.ofNat (ρ j) else INVALID_IDX)
    (hkL : ∀ y ∈ L, k y.toNat = true) (hle : ∀ j, k j = true → ρ j ≤ j)
    (hinj : ∀ i j, k i = true → k j = true → ρ i = ρ j → i = j) (hn : n < 2 ^ 31)
    (hss : s.queue.stamps.size = s.queue.prev.size) :
    CQS s.queue s.mapIdx L ρ s.compactQueue.queue := by
  subst hv
  have hmi : ∀ x, ({ s with queue := {} } : Solver).mapIdx x = s.mapIdx x := fun _ => rfl
  have hlen : L.length ≤ s.vars.toNat := len_le_of_lt hL.nodup (fun x hx => hL.lt hx)
  have hszL : ∀ x ∈ L, x.toNat < s.queue.prev.size ∧ x.toNat < s.queue.next.size :=
    fun x hx => ⟨hL.prev_lt hx, hL.next_lt hx⟩
  have hinv : ∀ j < s.vars.toNat, k j = true →
      (UInt32.ofNat (ρ j) == INVALID_IDX) = false ∧ (UInt32.ofNat (ρ j)).toNat = ρ j := by
    intro j hjn hj
    have := hle j hj
    have e : (UInt32.ofNat (ρ j)).toNat = ρ j := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
    refine ⟨?_, e⟩
    simp only [beq_eq_false_iff_ne]; intro h'
    have := congrArg UInt32.toNat h'; rw [e] at this; simp [INVALID_IDX] at this; omega
  unfold compactQueue
  dsimp only [Id.run]
  simp only [hmi]
  refine id_bind_inv (Q := fun b => I1 s.queue s.mapIdx L [] b ∧ J1 s.queue s.mapIdx L [] b)
    (P := fun r : Solver => CQS s.queue s.mapIdx L ρ r.queue) ?_ ?_
  · refine forIn_range_idx_done (fun j b => j ≤ L.length ∧ I1 s.queue s.mapIdx (L.take j) (L.drop j) b ∧
        J1 s.queue s.mapIdx (L.take j) (L.drop j) b)
      (fun b => I1 s.queue s.mapIdx L [] b ∧ J1 s.queue s.mapIdx L [] b) _ _ ?_ ?_ _ ⟨Nat.zero_le _, by
        simp only [List.take_zero, List.drop_zero]
        exact ⟨I1.init s.queue s.mapIdx L hsr _ rfl rfl rfl rfl rfl, J1.init s.queue s.mapIdx L _ rfl rfl rfl rfl⟩⟩
    · intro j ⟨q, pOld, prev⟩ hj ⟨hjl, hb, hc⟩
      have hptr := hb.ptr (by rw [List.take_append_drop]; exact hL.fwd)
      cases hR : L.drop j with
      | nil =>
        have hjL : j = L.length := by
          have := List.drop_eq_nil_iff.mp hR; omega
        right
        refine ⟨(q, pOld, prev), ?_, by rw [hjL, List.take_length, List.drop_length] at hb hc; exact ⟨hb, hc⟩⟩
        rw [hR] at hptr
        simp only [List.head?_nil, Option.getD_none] at hptr
        cases pOld with
        | none =>
          dsimp only at hptr ⊢
          rw [hptr, ite_eq_left disconnected_disc]; rfl
        | some x =>
          dsimp only at hptr ⊢
          simp only [hptr, disconnected_disc, ite_true]; rfl
      | cons y R' =>
        left
        rw [hR] at hptr hb hc
        simp only [List.head?_cons, Option.getD_some] at hptr
        obtain ⟨t1, t2⟩ := take_drop_succ hR
        have hLe : L = L.take j ++ y :: R' := by rw [← hR, List.take_append_drop]
        have hy31 : y.toNat < 2 ^ 31 := hL.fwd.small (by rw [hLe]; simp)
        have hysz : y.toNat < s.queue.stamps.size := by
          rw [hss]; exact (hszL y (by rw [hLe]; simp)).1
        have hlen32 : L.length < 2 ^ 32 := by omega
        have hjl' : j + 1 ≤ L.length := by
          have := congrArg List.length hR; simp at this; omega
        cases pOld with
        | none =>
          dsimp only at hptr ⊢
          rw [hptr, ite_eq_right (by rw [disconnected_of_lt hy31]; simp)]
          split
          · rename_i hs
            refine ⟨_, rfl, hjl', ?_⟩
            rw [t1, t2]
            exact ⟨hb.step hLe hL.fwd hL.bwd hL.nodup hszL _ rfl rfl rfl rfl
              (by rw [ite_eq_left (by simpa using hs)]),
              hc.step hLe hL.nodup hy31 hysz hlen32 _ (by rw [ite_eq_left (by simpa using hs)]) rfl rfl
                (by rw [ite_eq_left (by simpa using hs)])⟩
          · rename_i hs
            refine ⟨_, rfl, hjl', ?_⟩
            rw [t1, t2]
            exact ⟨hb.step hLe hL.fwd hL.bwd hL.nodup hszL _ rfl rfl rfl rfl
              (by rw [ite_eq_right (by simpa using hs)]),
              hc.step hLe hL.nodup hy31 hysz hlen32 _ (by rw [ite_eq_right (by simpa using hs)]) rfl rfl
                (by rw [ite_eq_right (by simpa using hs)])⟩
        | some x =>
          dsimp only at hptr ⊢
          simp only [hptr, disconnected_of_lt hy31, Bool.false_eq_true, ite_false]
          split
          · rename_i hs
            refine ⟨_, rfl, hjl', ?_⟩
            rw [t1, t2]
            exact ⟨hb.step hLe hL.fwd hL.bwd hL.nodup hszL _ rfl rfl rfl rfl
              (by rw [ite_eq_left (by simpa using hs)]),
              hc.step hLe hL.nodup hy31 hysz hlen32 _ (by rw [ite_eq_left (by simpa using hs)]) rfl rfl
                (by rw [ite_eq_left (by simpa using hs)])⟩
          · rename_i hs
            refine ⟨_, rfl, hjl', ?_⟩
            rw [t1, t2]
            exact ⟨hb.step hLe hL.fwd hL.bwd hL.nodup hszL _ rfl rfl rfl rfl
              (by rw [ite_eq_right (by simpa using hs)]),
              hc.step hLe hL.nodup hy31 hysz hlen32 _ (by rw [ite_eq_right (by simpa using hs)]) rfl rfl
                (by rw [ite_eq_right (by simpa using hs)])⟩
    · intro b ⟨h1, _⟩; omega
  · intro b hb
    obtain ⟨q, pOld, prev⟩ := b
    dsimp only
    refine id_bind_inv (Q := fun q2 => ∃ q1, JQ1 s.queue s.mapIdx L q1 ∧ J2 q1 k ρ s.vars.toNat q2)
      (P := fun r : Solver => CQS s.queue s.mapIdx L ρ r.queue) ?_
      (fun q2 ⟨q1, h1, h2⟩ => cqs_final hkL (fun y hy => hL.lt hy) h1 h2)
    have hsz : s.vars.toNat ≤ q.stamps.size := by
      rw [hb.2.ssz, hss]; exact hL.size.1
    cases pOld with
    | none =>
      refine ⟨_, ?_, cqLoop2s s.mapIdx k ρ s.vars.toNat _ hm hinv hle hinj ?_⟩
      · exact hb.2.fin _ rfl rfl rfl rfl
      · exact hsz
    | some x =>
      refine ⟨_, ?_, cqLoop2s s.mapIdx k ρ s.vars.toNat _ hm hinv hle hinj ?_⟩
      · exact hb.2.fin _ rfl rfl rfl rfl
      · exact hsz


theorem prec_of_idx : ∀ {L : List UInt32} {i j : Nat} {x y : UInt32}, i < j → L[i]? = some x → L[j]? = some y →
    Queue.Prec L x y
  | [], _, _, _, _, _, h, _ => by simp at h
  | _ :: _, _, 0, _, _, hij, _, _ => absurd hij (Nat.not_lt_zero _)
  | _ :: L, 0, j + 1, _, _, _, hx, hy => by
    simp at hx hy; exact Or.inl ⟨hx, List.mem_of_getElem? hy⟩
  | _ :: _, i + 1, j + 1, _, _, hij, hx, hy => by
    simp at hx hy; exact Or.inr (prec_of_idx (by omega) hx hy)

theorem idx_of_prec : ∀ {L : List UInt32} {x y : UInt32}, Queue.Prec L x y →
    ∃ i j : Nat, i < j ∧ L[i]? = some x ∧ L[j]? = some y
  | [], _, _, h => absurd h id
  | _ :: L, x, y, h => by
    rcases h with ⟨rfl, hy⟩ | h
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hy
      exact ⟨0, j + 1, by omega, by simp, by simpa using hj⟩
    · obtain ⟨i, j, hij, h1, h2⟩ := idx_of_prec h
      exact ⟨i + 1, j + 1, by omega, by simpa using h1, by simpa using h2⟩

/-- The search invariant of the compacted queue (on the renamed list). -/
theorem cq_qva {q0 q2 : Queue} {m : UInt32 → UInt32} {L : List UInt32} {ρ : Nat → Nat} {n n' : Nat}
    {A A' S S' : Nat → Bool} {stb : Bool}
    (hL : QLL A n q0 L) (hsr : q0.searchIdx = DISCONNECT ∨ q0.searchIdx ∈ L) (hq : QVL S stb q0 L)
    (hcs : CQS q0 m L ρ q2) (hQ : QLL A' n' (q2.resizeLinks n') (L.map m))
    (hsr' : (q2.resizeLinks n').searchIdx = DISCONNECT ∨ (q2.resizeLinks n').searchIdx ∈ L.map m)
    (hmL : ∀ y ∈ L, m y = UInt32.ofNat (ρ y.toNat)) (hρL : ∀ y ∈ L, ρ y.toNat < n')
    (hinjL : ∀ y ∈ L, ∀ z ∈ L, ρ y.toNat = ρ z.toNat → y = z)
    (hS : ∀ y ∈ L, S' (ρ y.toNat) = S y.toNat) (hn' : n' < 2 ^ 31) (hsz2 : n' ≤ q2.stamps.size) :
    QVA A' n' S' stb (q2.resizeLinks n') := by
  have hmT : ∀ y ∈ L, (m y).toNat = ρ y.toNat := fun y hy => by
    rw [hmL y hy]; exact UInt32.toNat_ofNat_of_lt' (by have := hρL y hy; simp [UInt32.size]; omega)
  have hst : ∀ y ∈ L, (q2.resizeLinks n').stamps.get! (m y).toNat = q2.stamps.get! (ρ y.toNat) := by
    intro y hy
    rw [resizeLinks_stamps, Queue.resizeVec_get, hmT y hy, ite_eq_left (hρL y hy), ite_eq_left (by have := hρL y hy; omega)]
  have hk : ∀ k (hk : k < L.length), ((q2.resizeLinks n').stamps.get! (m (L[k])).toNat).toNat = k + 1 := by
    intro k hk; rw [hst _ (List.getElem_mem hk)]; exact hcs.sin k hk
  have hrs : (q2.resizeLinks n').stamp = q2.stamp ∧ (q2.resizeLinks n').searchIdx = q2.searchIdx ∧
      (q2.resizeLinks n').searchStamp = q2.searchStamp := by cases q2; exact ⟨rfl, rfl, rfl⟩
  have hmD : ∀ y ∈ L, m y ≠ DISCONNECT := fun y hy e => by
    have := hmT y hy; rw [e] at this; have := hρL y hy; simp [DISCONNECT] at *; omega
  -- the new cursor
  have hcur : (q0.searchIdx = DISCONNECT ∧ q2.searchIdx = DISCONNECT ∧ q2.searchStamp = q0.searchStamp) ∨
      ∃ i k, i ≤ k ∧ ∃ hk : k < L.length, L[i]? = some q0.searchIdx ∧ q2.searchIdx = m (L[k]) ∧
        q2.searchStamp.toNat = k + 1 := by
    rcases hsr with e | e
    · exact Or.inl ⟨e, hcs.sD e⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp e
      obtain ⟨k, hik, hk, c1, c2⟩ := hcs.sR i hi
      exact Or.inr ⟨i, k, hik, hk, hi, c1, c2⟩
  refine ⟨L.map m, hQ, hsr', ⟨?_, fun x hx => ?_, fun x hx => ?_, fun hne => ?_, fun hd => ?_,
    fun hstb v hv => ?_, fun hstb hd v hv => ?_⟩⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_map, Queue.st]
    have hi' : i < L.length := by simpa using hi
    have hj' : j < L.length := by simpa using hj
    rw [hk i hi', hk j hj']; omega
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hy
    rw [UInt32.le_iff_toNat_le, hk k hk', hrs.1, hcs.stamp]; omega
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hy
    rw [UInt32.lt_iff_toNat_lt, hk k hk']; simp
  · rw [hrs.2.2, hrs.2.1]
    rw [hrs.2.1] at hne
    rcases hcur with ⟨_, h2, _⟩ | ⟨i, k, _, hk', _, c1, c2⟩
    · exact absurd h2 hne
    · rw [c1]; apply UInt32.toNat_inj.mp; rw [c2, hk k hk']
  · rw [hrs.2.2]
    rw [hrs.2.1] at hd
    rcases hcur with ⟨h1, _, h3⟩ | ⟨i, k, _, hk', _, c1, _⟩
    · rw [h3]; exact hq.dzero h1
    · exact absurd (c1 ▸ hd) (hmD _ (List.getElem_mem hk'))
  · rw [hrs.2.1] at hv
    rcases hcur with ⟨_, h2, _⟩ | ⟨i, k, hik, hk', hi, c1, _⟩
    · rw [h2] at hv
      obtain ⟨y, hy, e⟩ := List.mem_map.mp (Queue.prec_mem hv).1
      exact absurd e (hmD y hy)
    · rw [c1] at hv
      obtain ⟨a, b, hab, ha, hb⟩ := idx_of_prec hv
      have hbL : b < L.length := by have := (List.getElem?_eq_some_iff.mp hb).1; simpa using this
      have haL : a < L.length := by omega
      rw [List.getElem?_map, List.getElem?_eq_getElem haL] at ha
      rw [List.getElem?_map, List.getElem?_eq_getElem hbL] at hb
      simp only [Option.map_some, Option.some.injEq] at ha hb
      have hak : L[a] = L[k] := by
        apply hinjL _ (List.getElem_mem haL) _ (List.getElem_mem hk')
        rw [← hmT _ (List.getElem_mem haL), ← hmT _ (List.getElem_mem hk'), ha]
      have hak' : a = k := nodup_idx_unique hL.nodup (List.getElem?_eq_getElem haL)
        (by rw [hak]; exact List.getElem?_eq_getElem hk')
      subst hak'
      have hp : Queue.Prec L q0.searchIdx L[b] := prec_of_idx (by omega) hi (List.getElem?_eq_getElem hbL)
      have := hq.fwd hstb _ hp
      rw [← hb, hmT _ (List.getElem_mem hbL), hS _ (List.getElem_mem hbL)]; exact this
  · rw [hrs.2.1] at hd
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
    rcases hcur with ⟨h1, _, _⟩ | ⟨i, k, _, hk', _, c1, _⟩
    · rw [hmT y hy, hS y hy]; exact hq.dall hstb h1 y hy
    · exact absurd (c1 ▸ hd) (hmD _ (List.getElem_mem hk'))


/-- The decision structures of the compacted state. -/
theorem compact_dec {Φ : (Nat → Bool) → Prop} {u a : Solver} {M : Lit → Lit} (hP : CmpPre Φ u)
    (hD : DecF u.flags u.asg u.vars.toNat u.queue u.scores u.stable)
    (hR : Ren (compactRen u.flags u.vars.toNat hP.sinv.ws.varsBound M) a (u.sparseCollect true 0))
    (himp : ImportOK (u.sparseCollect true 0)) (hB : BMaps u (u.sparseCollect true 0))
    (hfa : actF a.flags = actF u.flags) (hfx : fxS a.flags = fxS u.flags)
    (haV : a.asg.values = u.asg.values) (haS : a.stable = u.stable)
    (hcore : ActF (u.sparseCollect true 0).flags (u.sparseCollect true 0).asg (u.sparseCollect true 0).vars.toNat) :
    DecF (u.sparseCollect true 0).flags (u.sparseCollect true 0).asg (u.sparseCollect true 0).vars.toNat
      (u.sparseCollect true 0).queue (u.sparseCollect true 0).scores (u.sparseCollect true 0).stable := by
  obtain ⟨st, X, hI, x1, x2, x3, x4, x5, x6, x7, xQ, xH, hQ⟩ := collect_chain hP
  generalize hb : u.sparseCollect true 0 = b at hR himp hB hcore hQ ⊢
  have hn := hP.sinv.ws.varsBound
  have hσ := compactRen_σ u.flags u.vars.toNat hn M
  have hn'R := compactRen_n' u.flags u.vars.toNat hn M
  have hvb : b.vars.toNat = cntK u.flags u.vars.toNat := hR.vars.2
  have hbS : b.stable = u.stable := by
    have := congrArg Solver.stable hR.strip; exact this.trans haS
  have kfx : ∀ j, fixF a.flags j = fixF u.flags j := fxK_fix (congrArg Prod.fst hfx)
  have hS : ∀ v < cntK u.flags u.vars.toNat, sigV u.flags u.vars.toNat v < u.vars.toNat ∧
      keepV u.flags (sigV u.flags u.vars.toNat v) = true ∧ cntK u.flags (sigV u.flags u.vars.toNat v) = v :=
    fun v hv => sigV_spec u.flags hv
  -- the renamed flags and assignment
  have eAct : ∀ v < cntK u.flags u.vars.toNat, actF b.flags v = actF u.flags (sigV u.flags u.vars.toNat v) := by
    intro v hv
    have := (hR.flags v (by rw [hn'R]; exact hv)).1; rw [hσ, hfa] at this; exact this
  have eFix : ∀ v < cntK u.flags u.vars.toNat, fixF b.flags v = fixF u.flags (sigV u.flags u.vars.toNat v) := by
    intro v hv
    have := congrArg Prod.fst (hR.flags v (by rw [hn'R]; exact hv)).2; rw [hσ] at this
    exact this.trans (kfx _)
  have eAsg : ∀ v < cntK u.flags u.vars.toNat, asgF b.asg v = asgF u.asg (sigV u.flags u.vars.toNat v) := by
    intro v hv
    have := hR.asgF_eq (v := v) (by rw [hn'R]; exact hv); rw [hσ] at this
    rw [this]; unfold asgF; rw [haV]
  -- every new variable is good
  have hgood : ∀ v < cntK u.flags u.vars.toNat, nvF b.flags b.asg v = false := by
    intro v hv
    obtain ⟨s1, s2, _⟩ := hS v hv
    unfold nvF
    cases ha : actF b.flags v
    · have hfj : fixF u.flags (sigV u.flags u.vars.toNat v) = true := by
        rw [eAct v hv] at ha; unfold keepV firstF at s2; rw [ha] at s2; simp at s2; exact s2.1
      have := ((hcore.fixd v (by rw [hvb]; exact hv)).mp (by rw [eFix v hv]; exact hfj)).1
      rw [this]; rfl
    · rfl
  have bQ : b.queue = (X.finalizeCompacting st.2.2.2.2 st.2.2.2.1).queue := congrArg (fun p => p.1) hQ
  have bH : b.scores = (X.finalizeCompacting st.2.2.2.2 st.2.2.2.1).scores := congrArg (fun p => p.2.1) hQ
  have bL : b.importLit = (X.finalizeCompacting st.2.2.2.2 st.2.2.2.1).importLit :=
    congrArg (fun p => p.2.2.2.2.1) hQ
  have bB : b.importBits = (X.finalizeCompacting st.2.2.2.2 st.2.2.2.1).importBits :=
    congrArg (fun p => p.2.2.2.2.2.1) hQ
  have hvs : st.2.2.2.2.toNat = cntK u.flags u.vars.toNat := by
    rw [hI.vars]; exact UInt32.toNat_ofNat_of_lt' (by have := cntK_le u.flags u.vars.toNat; simp [UInt32.size]; omega)
  rw [hvb]
  by_cases heq : st.2.2.2.2 = X.vars
  · -- no variable is dropped
    rw [heq, finalize_eq_self] at bQ bH
    have hall : cntK u.flags u.vars.toNat = u.vars.toNat := by rw [← hvs, heq, x5]
    obtain ⟨c1, c2⟩ := cntK_all hall
    have hsid : ∀ v < u.vars.toNat, sigV u.flags u.vars.toNat v = v := fun v hv => by
      have := sigV_cntK u.flags hv (c2 v hv); rwa [c1 v (by omega)] at this
    rw [bQ, bH, xQ, xH, hbS, hall]
    refine hD.mono (fun v hv => ?_) (fun v hv h1 h2 => ?_) (fun v hv => ?_)
    · unfold nvF; rw [eAct v (by omega), eAsg v (by omega), hsid v hv]
    · rw [eAct v (by omega), hsid v hv] at h1; rw [eAsg v (by omega), hsid v hv] at h2; exact ⟨h1, h2⟩
    · rw [eAct v (by omega), hsid v hv]
  · rw [finalize_eq _ _ _ heq] at bQ bH bL bB
    obtain ⟨U, u1, u2, u3, u4, u5, u6, u7, u8, _⟩ := finTail_qs { X with exportMap := clearExport X } st.2.2.2.2 st.2.2.2.1
    have hIB : U.importBits = b.importBits := by
      rw [bB, (finTail_maps { X with exportMap := clearExport X } st.2.2.2.2 st.2.2.2.1).1, u5]
    have hm := mapIdx_compact hP hB himp hI x3 x5 x6 x7 u4 hIB (by rw [u6, bL])
    have hUv : U.vars.toNat = u.vars.toNat := by rw [u3]; show X.vars.toNat = _; rw [x5]
    have hle' : (cntK u.flags u.vars.toNat) ≤ u.vars.toNat := cntK_le u.flags u.vars.toNat
    have hkn : ∀ j, keepV u.flags j = true → j < u.vars.toNat := by
      intro j hk
      apply Classical.byContradiction; intro hj
      have hj' : u.vars.toNat ≤ j := by omega
      obtain ⟨f1, f2⟩ := hP.act.hi j hj'
      unfold keepV firstF at hk; rw [f1] at hk; simp at hk
      have := hP.act.bound j hk; omega
    have hρ : ∀ j, keepV u.flags j = true → cntK u.flags j < (cntK u.flags u.vars.toNat) := fun j hk => cntK_lt u.flags (hkn j hk) hk
    have hinj : ∀ i j, keepV u.flags i = true → keepV u.flags j = true → cntK u.flags i = cntK u.flags j → i = j :=
      fun i j hi hj e => cntK_inj u.flags hi hj e
    have hAk : ∀ j < u.vars.toNat, actF u.flags j = true → keepV u.flags j = true := by
      intro j hj ha
      unfold keepV
      cases hf : fixF u.flags j
      · rw [ha]; simp
      · have := hP.fna j hj hf; rw [ha] at this; simp at this
    -- the queue
    obtain ⟨L, hL, hsr, hqv⟩ := hD.vq
    have hLU : Queue.QLL (actF u.flags) u.vars.toNat U.queue L := by rw [u1]; show Queue.QLL _ u.vars.toNat X.queue L; rw [xQ]; exact hL
    have hsrU : U.queue.searchIdx = DISCONNECT ∨ U.queue.searchIdx ∈ L := by
      rw [u1]; show X.queue.searchIdx = _ ∨ X.queue.searchIdx ∈ L; rw [xQ]; exact hsr
    have hkL : ∀ y ∈ L, keepV u.flags y.toNat = true := fun y hy =>
      hAk _ (hLU.lt hy) ((hLU.mem y).mp hy).2
    have hcq := compactQueue_out U L hLU hUv hsrU (keepV u.flags) (cntK u.flags) (by rw [← hUv]; intro j hj; exact hm j (by omega))
      hkL (fun j _ => cntK_le u.flags j) hinj (by omega)
    have hmL : ∀ y ∈ L, U.mapIdx y = UInt32.ofNat (cntK u.flags y.toNat) := fun y hy => by
      have := hm y.toNat (hLU.lt hy); rw [UInt32.ofNat_toNat, ite_eq_left (hkL y hy)] at this; exact this
    have hql2 := cqOut_ql (A' := actF b.flags) (n' := cntK u.flags u.vars.toNat) hLU hcq hmL hAk
      (fun j _ hk => hρ j hk) hinj (fun p hp => by obtain ⟨s1, s2, s3⟩ := hS p hp; exact ⟨_, s1, s2, s3⟩)
      (fun j hj hk => by rw [eAct _ (hρ j hk), sigV_cntK u.flags hj hk]) hle' (by omega)
    have hql : Queue.QL (actF b.flags) (cntK u.flags u.vars.toNat) b.queue := by
      rw [bQ, u7, hvs]; exact ⟨_, hql2.1, hql2.2⟩
    have hcs := compactQueue_stamps U L hLU hUv hsrU (keepV u.flags) (cntK u.flags)
      (by rw [← hUv]; intro j hj; exact hm j (by omega)) hkL (fun j _ => cntK_le u.flags j) hinj (by omega)
      (by rw [u1]; show X.queue.stamps.size = X.queue.prev.size; rw [xQ]; exact hD.ssize)
    have hqva : Queue.QVA (actF b.flags) (cntK u.flags u.vars.toNat) (asgF b.asg) u.stable b.queue := by
      rw [bQ, u7, hvs]
      have hqvU : Queue.QVL (asgF u.asg) u.stable U.queue L := by
        rw [u1]; show Queue.QVL _ _ X.queue L; rw [xQ]; exact hqv
      refine cq_qva hLU hsrU hqvU hcs hql2.1 hql2.2 hmL (fun y hy => hρ _ (hkL y hy))
        (fun y hy z hz e => UInt32.toNat_inj.mp (hinj _ _ (hkL y hy) (hkL z hz) e))
        (fun y hy => by rw [eAsg _ (hρ _ (hkL y hy)), sigV_cntK u.flags (hLU.lt hy) (hkL y hy)]) (by omega) ?_
      rw [hcs.ssz, u1]; show cntK u.flags u.vars.toNat ≤ X.queue.stamps.size; rw [xQ, hD.ssize]
      have := hL.size.1; omega
    -- the heap
    have hsc := compactScores_spec U.compactQueue st.2.2.2.2 (keepV u.flags) (cntK u.flags) (cntK u.flags u.vars.toNat) hvs
      (by show (cntK u.flags u.vars.toNat) ≤ U.vars.toNat; rw [hUv]; exact hle') (fun j hj => hm j (by have : U.compactQueue.vars = U.vars := rfl; rw [this, hUv] at hj; exact hj))
      hρ hinj (by show Heap.WF U.scores; rw [u2]; show Heap.WF X.scores; rw [xH]; exact hD.wf)
      (by show U.scores.vars ≤ U.vars.toNat; rw [u2, hUv]; show X.scores.vars ≤ _; rw [xH]; exact hD.hvars)
      (by show U.vars.toNat < _; rw [hUv]; exact hn)
    obtain ⟨w1, w2, w3, w4⟩ := hsc
    obtain ⟨r1, r2, r3, r4⟩ := Heap.resize_spec _ w1 st.2.2.2.2.toNat
    have hUQ : U.compactQueue.scores = u.scores := by
      show U.scores = _; rw [u2]; exact xH
    rw [bH, u8, hbS, hvs]
    rw [hvs] at r1 r2 r3 r4
    refine ⟨QL.qok hql (fun v => ⟨fun h => h.1, fun h => ⟨h, hgood _ h⟩⟩), ?_, r1, by omega, by rw [r2]; exact w2,
      fun v hv => ?_, fun hst v hv h1 h2 => ?_, hqva,
      by rw [bQ, u7, hvs, resizeLinks_stamps, (Queue.resizeLinks_fields _ _).1, Queue.resizeVec_size,
        Queue.resizeVec_size]⟩
    · rw [bQ, u7, hvs, (Queue.resizeLinks_fields _ _).1, (Queue.resizeLinks_fields _ _).2.1, Queue.resizeVec_size,
        Queue.resizeVec_size]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · rw [r3] at hv
      have hlt : v < (cntK u.flags u.vars.toNat) := by
        unfold Heap.cont at hv; simp at hv; have := hv.1; omega
      exact ⟨hlt, hgood v hlt⟩
    · obtain ⟨s1, s2, s3⟩ := hS v hv
      rw [eAct v hv] at h1
      rw [eAsg v hv] at h2
      have hc := hD.complete hst _ s1 h1 h2
      rw [← hUQ] at hc
      rw [r3, ← s3]
      exact w4 _ hc s2

end Solver
end LeanKissat
