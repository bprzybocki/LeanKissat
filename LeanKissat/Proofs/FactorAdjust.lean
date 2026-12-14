import LeanKissat.Proofs.FactorInv

/-!
# The frame steps of factorization

The steps of the scheduling loop of `run_factorization` (factor.c) that keep the invariant `FI` of
the dense state: clearing the `factor` bit of a candidate (`fi_clearFactorBit`), replacing the marks
or the statistics (`fi_marks`, `fi_stats`), and the certificate of a round (`fi_roundPre`). A formula
with the same models on the variables of the state (up to extension) can replace the formula of the
invariant (`fi_reformula`).

`adjust_scores_and_phases_of_fresh_variables` moves the fresh variables to the front of the queue,
renumbers the stamps along the queue, and resets the scores of the fresh variables. The queue stays
a doubly linked list of the active variables (`frontQueue_qll`), so the stamp reassignment
terminates (`adjust_pre`), and the decision invariant holds again with the search cursor on the last
variable of the queue (`adjust_fi`).
-/

namespace LeanKissat
namespace Queue

/-! ### Moving variables to the front of the queue -/

/-- The fields of the queue after the front insertion of `i`. -/
theorem queueFront_fields (q : Queue) (i : UInt32) :
    (Solver.queueFront q i).next = q.next.set! i.toNat q.first ∧ (Solver.queueFront q i).first = i ∧
    (Solver.queueFront q i).prev = (if DISCONNECTED q.first then q.prev else q.prev.set! q.first.toNat i) ∧
    (Solver.queueFront q i).last = (if DISCONNECTED q.first then i else q.last) ∧
    (Solver.queueFront q i).stamps = q.stamps := by
  unfold Solver.queueFront
  cases DISCONNECTED q.first <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The front insertion of a variable that is not on the list. -/
theorem QLL.queueFront {A A' : Nat → Bool} {n : Nat} {q : Queue} {L : List UInt32} (h : QLL A n q L)
    {i : UInt32} (hi31 : i.toNat < 2 ^ 31) (hi : i.toNat < n) (hAi : A i.toNat = false)
    (hA' : A' i.toNat = true) (hA'' : ∀ j, j ≠ i.toNat → A' j = A j) :
    QLL A' n (Solver.queueFront q i) (i :: L) := by
  obtain ⟨e1, e2, e3, e4, -⟩ := queueFront_fields q i
  have hiL : i ∉ L := fun h' => by rw [(h.mem i).mp h' |>.2] at hAi; simp at hAi
  have hip : i.toNat < q.prev.size := by have := h.size.1; omega
  have hin : i.toNat < q.next.size := by have := h.size.2; omega
  have hpi : q.prev.get! i.toNat = DISCONNECT := h.outP _ hip (by rw [hAi]; simp)
  have hfirst : ∀ hL : L ≠ [], q.first = L.head hL := fun hL => by
    rw [h.fwd.head]; cases L with
    | nil => exact absurd rfl hL
    | cons a L => rfl
  have hfd : L = [] → q.first = DISCONNECT := fun hL => by subst hL; exact h.fwd
  refine ⟨?_, ?_, List.nodup_cons.mpr ⟨hiL, h.nodup⟩, fun x => ?_, fun j hj hnj => ?_, fun j hj hnj => ?_, ?_⟩
  · rw [e1, e2]
    refine ⟨rfl, hi31, ?_⟩
    rw [U32Vec.get!_set!_self _ _ _ hin]
    apply h.fwd.congr
    intro y hy
    have hne : i.toNat ≠ y.toNat := fun e => hiL (by rw [UInt32.toNat_inj.mp e]; exact hy)
    rw [U32Vec.get!_set!_ne _ _ _ _ hne]
  · rw [e3, e4, List.reverse_cons]
    by_cases hL : L = []
    · subst hL
      rw [hfd rfl, ite_eq_left disconnected_disc, ite_eq_left disconnected_disc]
      exact Linked.single hi31 hpi
    · have hlt := Linked.mem_lt h.fwd _ (List.head_mem hL)
      rw [hfirst hL, ite_eq_right (by rw [disconnected_of_lt hlt]; simp),
        ite_eq_right (by rw [disconnected_of_lt hlt]; simp)]
      have hL' : L.reverse ≠ [] := by simpa using hL
      have := Linked.snoc hL' h.bwd (nodup_rev h.nodup) (fun h' => hiL (List.mem_reverse.mp h')) hi31 hpi
        (by rw [List.getLast_reverse]; exact h.prev_lt (List.head_mem hL))
      rwa [List.getLast_reverse] at this
  · rw [List.mem_cons, h.mem x]
    by_cases hx : x = i
    · subst hx; simp [hi, hA']
    · have hx' : x.toNat ≠ i.toNat := fun e => hx (UInt32.toNat_inj.mp e)
      rw [hA'' _ hx']; simp [hx]
  · have hji : j ≠ i.toNat := fun e => hnj ⟨by rw [e]; exact hi, by rw [e]; exact hA'⟩
    have hnA : ¬ (j < n ∧ A j = true) := by rw [← hA'' j hji]; exact hnj
    rw [e3] at hj ⊢
    by_cases hd : DISCONNECTED q.first = true
    · rw [ite_eq_left hd] at hj ⊢; exact h.outP j hj hnA
    · rw [ite_eq_right hd] at hj ⊢
      rw [U32Vec.size_set!] at hj
      have hL : L ≠ [] := fun hL => hd (by rw [hfd hL]; exact disconnected_disc)
      have hfm : q.first ∈ L := by rw [hfirst hL]; exact List.head_mem hL
      have hne : q.first.toNat ≠ j := fun e => hnA (by rw [← e]; exact (h.mem _).mp hfm)
      rw [U32Vec.get!_set!_ne _ _ _ _ hne]
      exact h.outP j hj hnA
  · have hji : j ≠ i.toNat := fun e => hnj ⟨by rw [e]; exact hi, by rw [e]; exact hA'⟩
    have hnA : ¬ (j < n ∧ A j = true) := by rw [← hA'' j hji]; exact hnj
    rw [e1] at hj ⊢
    rw [U32Vec.size_set!] at hj
    rw [U32Vec.get!_set!_ne _ _ _ _ (Ne.symm hji)]
    exact h.outN j hj hnA
  · rw [e1, e3, U32Vec.size_set!]
    refine ⟨?_, h.size.2⟩
    split
    · exact h.size.1
    · rw [U32Vec.size_set!]; exact h.size.1

/-- The membership of the list determines the variables of the queue. -/
theorem QLL.retarget {A B : Nat → Bool} {n : Nat} {q : Queue} {L : List UInt32} (h : QLL A n q L)
    (hn : n ≤ 2 ^ 32) (hB : ∀ x : UInt32, x ∈ L ↔ x.toNat < n ∧ B x.toNat = true) : QLL B n q L := by
  have e : ∀ i, (i < n ∧ A i = true) → (i < n ∧ B i = true) := by
    intro i hi
    have hx : (UInt32.ofNat i).toNat = i := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
    have := (hB _).mp ((h.mem _).mpr (by rw [hx]; exact hi))
    rw [hx] at this; exact this
  exact ⟨h.fwd, h.bwd, h.nodup, hB, fun i hi hn' => h.outP i hi (fun h' => hn' (e i h')),
    fun i hi hn' => h.outN i hi (fun h' => hn' (e i h')), h.size⟩

theorem deqFold_fields : ∀ (M : List Lit) (q : Queue),
    (M.foldl (fun q l => q.dequeueLinks (IDX l)) q).stamps = q.stamps ∧
    (M.foldl (fun q l => q.dequeueLinks (IDX l)) q).prev.size = q.prev.size ∧
    (M.foldl (fun q l => q.dequeueLinks (IDX l)) q).next.size = q.next.size
  | [], _ => ⟨rfl, rfl, rfl⟩
  | l :: M, q => by
    obtain ⟨a, b, c⟩ := deqFold_fields M (q.dequeueLinks (IDX l))
    rw [List.foldl_cons]
    obtain ⟨-, -, e3, e4⟩ := dequeueLinks_fields q (IDX l)
    refine ⟨a.trans (dequeueLinks_st q _).1, b.trans ?_, c.trans ?_⟩
    · rw [e3]; split <;> simp
    · rw [e4]; split <;> simp

theorem frontFold_fields : ∀ (M : List Lit) (q : Queue),
    (M.foldl (fun q l => Solver.queueFront q (IDX l)) q).stamps = q.stamps ∧
    (M.foldl (fun q l => Solver.queueFront q (IDX l)) q).prev.size = q.prev.size ∧
    (M.foldl (fun q l => Solver.queueFront q (IDX l)) q).next.size = q.next.size
  | [], _ => ⟨rfl, rfl, rfl⟩
  | l :: M, q => by
    obtain ⟨a, b, c⟩ := frontFold_fields M (Solver.queueFront q (IDX l))
    rw [List.foldl_cons]
    obtain ⟨e1, -, e3, -, e5⟩ := queueFront_fields q (IDX l)
    refine ⟨a.trans e5, b.trans ?_, c.trans ?_⟩
    · rw [e3]; split <;> simp
    · rw [e1]; simp

theorem frontQueue_fields (q : Queue) (fresh : Array Lit) :
    (Solver.frontQueue q fresh).stamps = q.stamps ∧ (Solver.frontQueue q fresh).prev.size = q.prev.size ∧
    (Solver.frontQueue q fresh).next.size = q.next.size := by
  unfold Solver.frontQueue
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  obtain ⟨a, b, c⟩ := deqFold_fields fresh.toList q
  obtain ⟨a', b', c'⟩ := frontFold_fields fresh.toList (fresh.toList.foldl (fun q l => q.dequeueLinks (IDX l)) q)
  exact ⟨a'.trans a, b'.trans b, c'.trans c⟩

/-- Dequeuing distinct variables of the list. -/
theorem qll_deqFold {n : Nat} : ∀ (M : List Lit) {A : Nat → Bool} {q : Queue} {L : List UInt32},
    QLL A n q L → (M.map IDX).Nodup → (∀ l ∈ M, IDX l ∈ L) →
    ∃ A' L', QLL A' n (M.foldl (fun q l => q.dequeueLinks (IDX l)) q) L' ∧ ∀ x, x ∈ L' ↔ x ∈ L ∧ x ∉ M.map IDX
  | [], A, q, L, h, _, _ => ⟨A, L, h, fun x => by simp⟩
  | l :: M, A, q, L, h, hnd, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hiL : IDX l ∈ L := hm l (List.mem_cons_self ..)
    have h1 := h.dequeueLinks (A' := fun j => if j = (IDX l).toNat then false else A j) hiL (by simp)
      (fun j hj => by simp [hj])
    have hm' : ∀ l' ∈ M, IDX l' ∈ L.erase (IDX l) := by
      intro l' hl'
      rw [List.Nodup.mem_erase_iff h.nodup]
      exact ⟨fun e => hnd.1 (List.mem_map.mpr ⟨l', hl', e⟩), hm l' (List.mem_cons_of_mem _ hl')⟩
    obtain ⟨A2, L2, h2, hmem⟩ := qll_deqFold M h1 hnd.2 hm'
    refine ⟨A2, L2, h2, fun x => ?_⟩
    rw [hmem x, List.Nodup.mem_erase_iff h.nodup, List.map_cons, List.mem_cons]
    constructor
    · rintro ⟨⟨hne, hx⟩, hx'⟩; exact ⟨hx, fun e => e.elim hne hx'⟩
    · rintro ⟨hx, hx'⟩; exact ⟨⟨fun e => hx' (Or.inl e), hx⟩, fun e => hx' (Or.inr e)⟩

/-- Inserting distinct variables that are not on the list at the front. -/
theorem qll_frontFold {n : Nat} : ∀ (M : List Lit) {A : Nat → Bool} {q : Queue} {L : List UInt32},
    QLL A n q L → (M.map IDX).Nodup → (∀ l ∈ M, IDX l ∉ L ∧ (IDX l).toNat < n ∧ (IDX l).toNat < 2 ^ 31) →
    ∃ A', QLL A' n (M.foldl (fun q l => Solver.queueFront q (IDX l)) q) ((M.map IDX).reverse ++ L)
  | [], A, q, L, h, _, _ => ⟨A, h⟩
  | l :: M, A, q, L, h, hnd, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hiL, hin, hi31⟩ := hm l (List.mem_cons_self ..)
    have hAi : A (IDX l).toNat = false := by
      cases e : A (IDX l).toNat
      · rfl
      · exact absurd ((h.mem _).mpr ⟨hin, e⟩) hiL
    have h1 := h.queueFront (A' := fun j => if j = (IDX l).toNat then true else A j) hi31 hin hAi (by simp)
      (fun j hj => by simp [hj])
    have hm' : ∀ l' ∈ M, IDX l' ∉ IDX l :: L ∧ (IDX l').toNat < n ∧ (IDX l').toNat < 2 ^ 31 := by
      intro l' hl'
      obtain ⟨a, b, c⟩ := hm l' (List.mem_cons_of_mem _ hl')
      refine ⟨fun hx => ?_, b, c⟩
      rcases List.mem_cons.mp hx with e | e
      · exact hnd.1 (List.mem_map.mpr ⟨l', hl', e⟩)
      · exact a e
    obtain ⟨A2, h2⟩ := qll_frontFold M h1 hnd.2 hm'
    refine ⟨A2, ?_⟩
    rw [List.foldl_cons, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact h2

/-- Moving distinct variables of the list to the front keeps a list of the same variables. -/
theorem frontQueue_qll {A : Nat → Bool} {n : Nat} {q : Queue} {L : List UInt32} (h : QLL A n q L)
    (hn : n ≤ 2 ^ 32) {fresh : Array Lit} (hnd : (fresh.toList.map IDX).Nodup)
    (hf : ∀ l ∈ fresh.toList, IDX l ∈ L) : ∃ L', QLL A n (Solver.frontQueue q fresh) L' := by
  obtain ⟨A1, L1, h1, hm1⟩ := qll_deqFold fresh.toList h hnd hf
  obtain ⟨A2, h2⟩ := qll_frontFold fresh.toList h1 hnd (fun l hl =>
    ⟨fun hx => ((hm1 _).mp hx).2 (List.mem_map.mpr ⟨l, hl, rfl⟩), ((h.mem _).mp (hf l hl)).1,
      h.fwd.mem_lt _ (hf l hl)⟩)
  refine ⟨(fresh.toList.map IDX).reverse ++ L1, ?_⟩
  unfold Solver.frontQueue
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  refine h2.retarget hn (fun x => ?_)
  rw [← h.mem x, List.mem_append, List.mem_reverse, hm1 x]
  constructor
  · rintro (hx | ⟨hx, -⟩)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx; exact hf l hl
    · exact hx
  · intro hx
    by_cases hx' : x ∈ fresh.toList.map IDX
    · exact Or.inl hx'
    · exact Or.inr ⟨hx, hx'⟩

/-! ### Renumbering the stamps with the search cursor on the last variable -/

/-- The stamp reassignment stops at `DISCONNECT`. -/
theorem reassignLoop_disc (next stamps : U32Vec) (x st : UInt32) (h : ChainPre next x) (hx : x = DISCONNECT) :
    reassignLoop next stamps x st h = (stamps, st) := by
  subst hx; rw [reassignLoop, dite_eq_left disconnected_disc]

/-- The last variable of the list gets the final stamp. -/
theorem reassignLoop_last (next : U32Vec) : ∀ (R : List UInt32) (x : UInt32) (stamps : U32Vec) (st0 : UInt32)
    (h : ChainPre next x) (hR : R ≠ []), Linked next x R → (∀ y ∈ R, y.toNat < stamps.size) →
    (reassignLoop next stamps x st0 h).1.get! (R.getLast hR).toNat = (reassignLoop next stamps x st0 h).2
  | [], _, _, _, _, hR, _, _ => absurd rfl hR
  | [y], x, stamps, st0, h, _, ⟨hx, hy31, hl⟩, hsz => by
    subst y
    rw [reassignLoop, dite_eq_right (by rw [disconnected_of_lt hy31]; decide)]
    rw [reassignLoop_disc _ _ _ _ _ hl]
    exact U32Vec.get!_set!_self _ _ _ (hsz x (List.mem_cons_self ..))
  | y :: z :: R, x, stamps, st0, h, _, ⟨hx, hy31, hl⟩, hsz => by
    subst y
    rw [reassignLoop, dite_eq_right (by rw [disconnected_of_lt hy31]; decide)]
    rw [List.getLast_cons (by simp)]
    exact reassignLoop_last next (z :: R) _ _ _ _ (by simp) hl
      (fun w hw => by rw [U32Vec.size_set!]; exact hsz w (List.mem_cons_of_mem _ hw))

/-- Nothing follows the last variable of the list. -/
theorem QLL.not_prec_last {A : Nat → Bool} {n : Nat} {q : Queue} {L : List UInt32} (hL : QLL A n q L)
    (v : UInt32) : ¬ Prec L q.last v := by
  intro hv
  have hne : L ≠ [] := by rintro rfl; exact absurd (prec_mem hv).1 List.not_mem_nil
  have hl : q.last = L.getLast hne := by rw [hL.bwd.head, rev_head L hne]
  rw [hl] at hv
  have hsplit := List.dropLast_concat_getLast hne
  have hnd := hL.nodup
  rw [← hsplit] at hnd
  have hz : L.getLast hne ∉ L.dropLast := fun hm =>
    (List.nodup_append.mp hnd).2.2 _ hm _ (List.mem_singleton_self _) rfl
  have hv' : Prec (L.dropLast ++ [L.getLast hne]) (L.getLast hne) v := by rw [hsplit]; exact hv
  exact prec_last_none hz hv'

/-- The stamps renumbered along the list with the search cursor on the last variable. -/
theorem QLL.adjust {A : Nat → Bool} {n : Nat} {S : Nat → Bool} {stb : Bool} {q : Queue} {L : List UInt32}
    (hL : QLL A n q L) (hc : ChainPre q.next q.first) (hs : ∀ y ∈ L, y.toNat < q.stamps.size) :
    QVA A n S stb { q with
      stamps := (reassignLoop q.next q.stamps q.first 0 hc).1,
      stamp := (reassignLoop q.next q.stamps q.first 0 hc).2,
      searchIdx := q.last,
      searchStamp := (reassignLoop q.next q.stamps q.first 0 hc).2 } := by
  obtain ⟨i1, i2, i3, -⟩ := reassignLoop_spec q.next L q.first q.stamps 0 hc hL.fwd hL.nodup
    (by have := hL.length_small; simp; omega) hs
  have i5 : ∀ hne : L ≠ [], (reassignLoop q.next q.stamps q.first 0 hc).1.get! (L.getLast hne).toNat =
      (reassignLoop q.next q.stamps q.first 0 hc).2 :=
    fun hne => reassignLoop_last q.next L q.first q.stamps 0 hc hne hL.fwd hs
  have hlast : ∀ hne : L ≠ [], q.last = L.getLast hne := fun hne => by rw [hL.bwd.head, rev_head L hne]
  have hnil : q.last = DISCONNECT → L = [] := fun e => by
    by_cases hne : L = []
    · exact hne
    · exact absurd ((hlast hne).symm.trans e) (qll_ne_disc hL (List.getLast_mem hne))
  have hnp := hL.not_prec_last
  generalize reassignLoop q.next q.stamps q.first 0 hc = R at i1 i2 i3 i5 ⊢
  refine ⟨L, hL.congr_q rfl rfl rfl rfl, hL.last_mem, ⟨i2, fun x hx => ?_, fun x hx => ?_, fun hne => ?_,
    fun hd => ?_, fun _ v hv => absurd hv (hnp v), fun _ hd v hv => ?_⟩⟩
  · rw [UInt32.le_iff_toNat_le, i1]; have := (i3 x hx).2; simpa using this
  · rw [UInt32.lt_iff_toNat_lt]; have := (i3 x hx).1; simpa using this
  · have hLne : L ≠ [] := fun e => hne (by subst e; exact hL.bwd)
    show R.2 = R.1.get! q.last.toNat
    rw [hlast hLne, i5 hLne]
  · show R.2 = 0
    have hL0 := hnil hd
    apply UInt32.toNat_inj.mp
    rw [i1, hL0]; rfl
  · rw [hnil hd] at hv; exact absurd hv List.not_mem_nil

/-- The links of a list of good variables are good. -/
theorem QLL.links {A : Nat → Bool} {n : Nat} {q : Queue} {L : List UInt32} (h : QLL A n q L) {G : UInt32 → Prop}
    (hG : ∀ x ∈ L, G x) (hGn : ∀ v, G v → v.toNat < n) :
    LinksOK G q.prev ∧ LinksOK G q.next ∧ GoodD G q.last := by
  refine ⟨fun v hv => ?_, fun v hv => ?_, ?_⟩
  · by_cases hvL : v ∈ L
    · rcases h.bwd.link_mem (List.mem_reverse.mpr hvL) with e | e
      · exact Or.inl e
      · exact Or.inr (hG _ (List.mem_reverse.mp e))
    · exact Or.inl (h.outP _ (by have := hGn v hv; have := h.size.1; omega) (fun hm => hvL ((h.mem v).mpr hm)))
  · by_cases hvL : v ∈ L
    · rcases h.fwd.link_mem hvL with e | e
      · exact Or.inl e
      · exact Or.inr (hG _ e)
    · exact Or.inl (h.outN _ (by have := hGn v hv; have := h.size.2; omega) (fun hm => hvL ((h.mem v).mpr hm)))
  · rcases h.last_mem with e | e
    · exact Or.inl e
    · exact Or.inr (hG _ e)

end Queue

namespace Heap

/-- Updating the scores of variables in range keeps the heap consistent and the contained set. -/
theorem update_fold {n : Nat} : ∀ (M : List Lit) (h : Heap), WF h → n ≤ h.pos.size → h.vars ≤ n →
    (∀ l ∈ M, (IDX l).toNat < n) →
    WF (M.foldr (fun lit sc => sc.update (IDX lit) 0) h) ∧
    (M.foldr (fun lit sc => sc.update (IDX lit) 0) h).pos.size = h.pos.size ∧
    (M.foldr (fun lit sc => sc.update (IDX lit) 0) h).vars ≤ n ∧
    (M.foldr (fun lit sc => sc.update (IDX lit) 0) h).size = h.size ∧
    ∀ v, (M.foldr (fun lit sc => sc.update (IDX lit) 0) h).cont v = h.cont v
  | [], _, hw, _, hv, _ => ⟨hw, rfl, hv, rfl, fun _ => rfl⟩
  | l :: M, h, hw, hp, hv, hl => by
    obtain ⟨a, b, c, d, e⟩ := update_fold M h hw hp hv (fun l' hl' => hl l' (List.mem_cons_of_mem _ hl'))
    rw [List.foldr_cons]
    generalize M.foldr (fun lit sc => sc.update (IDX lit) 0) h = h1 at a b c d e
    have hi := hl l (List.mem_cons_self ..)
    obtain ⟨u1, u2, -, u4, -, u6, u7⟩ := update_spec h1 a (IDX l) 0 (by omega)
    exact ⟨u1, u2.trans b, Nat.le_trans u7 (Nat.max_le.mpr ⟨c, hi⟩), u4.trans d, fun v => (u6 v).trans (e v)⟩

end Heap

namespace Solver

variable {Φ0 Φ Φ' : (Nat → Bool) → Prop} {E : Solver}

/-! ### Frame steps -/

/-- The coverage of the binary view carries over to a state with at most the models of the binary
  view, the same import maps and extension stack, and the same allocation status. -/
theorem fiCov {s t : Solver} (h : s.outOfResources = false → CovRel E (bv s))
    (hτ : ∀ τ, TauOK (bv t) τ → TauOK (bv s) τ) (ho : t.outOfResources = s.outOfResources)
    (hl : t.importLit = s.importLit) (hb : t.importBits = s.importBits) (he : t.extend = s.extend) :
    t.outOfResources = false → CovRel E (bv t) :=
  fun h0 => (h (ho ▸ h0)).trans (TRel.of_tau hτ hl hb he).covRel

/-- The marks are not part of the invariant (only their size). -/
theorem fi_marks {s : Solver} (hI : FI Φ0 E Φ s) (m : ByteArray) (hm : m.size = s.marks.size) :
    FI Φ0 E Φ { s with marks := m } :=
  ⟨hI.di.marks m hm, ⟨hI.wl.nodup, hI.wl.occ⟩, hI.nv, hI.trail, hI.unsat,
    fiCov hI.cov (fun _ hτ => ⟨hτ.neg, fun d hd => hτ.irr d hd, fun y hy => hτ.roots y hy⟩) rfl rfl rfl rfl⟩

/-- The statistics are not part of the invariant. -/
theorem fi_stats {s : Solver} (hI : FI Φ0 E Φ s) (st : Counters) : FI Φ0 E Φ { s with stats := st } :=
  ⟨hI.di.stats st, ⟨hI.wl.nodup, hI.wl.occ⟩, hI.nv, hI.trail, hI.unsat,
    fiCov hI.cov (fun _ hτ => ⟨hτ.neg, fun d hd => hτ.irr d hd, fun y hy => hτ.roots y hy⟩) rfl rfl rfl rfl⟩

/-- The `factor` bit of a literal is neither the `active` bit nor a `fixed` or `eliminated` bit. -/
theorem factorBit_bits (first : Lit) :
    ((if NEGATED first then (2 : UInt32) else 1) <<< VarFlags.factorShift) &&& VarFlags.active = 0 ∧
    ((if NEGATED first then (2 : UInt32) else 1) <<< VarFlags.factorShift) &&&
      (VarFlags.fixed ||| VarFlags.eliminated) = 0 := by
  cases NEGATED first <;> decide

theorem clearFactorBit_eq (s : Solver) (first : Lit) :
    s.clearFactorBit first = { s with flags := s.flags.set! (IDX first).toNat (s.flags.get! (IDX first).toNat &&&
      ~~~((if NEGATED first then (2 : UInt32) else 1) <<< VarFlags.factorShift)) } := rfl

theorem clearFactorBit_act (s : Solver) (first : Lit) : actF (s.clearFactorBit first).flags = actF s.flags := by
  rw [clearFactorBit_eq]; exact actF_set_and _ _ _ (factorBit_bits first).1

/-- `f->factor &= ~bit` keeps the invariant: the `active`, `fixed` and `eliminated` bits stay. -/
theorem fi_clearFactorBit {s : Solver} (hI : FI Φ0 E Φ s) (first : Lit) : FI Φ0 E Φ (s.clearFactorBit first) := by
  have ha := actF_set_and s.flags (IDX first).toNat _ (factorBit_bits first).1
  have hx := fxS_set_and s.flags (IDX first).toNat _ (factorBit_bits first).2
  rw [clearFactorBit_eq]
  generalize s.flags.set! (IDX first).toNat (s.flags.get! (IDX first).toNat &&&
    ~~~((if NEGATED first then (2 : UInt32) else 1) <<< VarFlags.factorShift)) = f at ha hx
  have hnv : ∀ v, nvF f s.asg v = nvF s.flags s.asg v := by intro v; unfold nvF; rw [ha]
  refine ⟨hI.di.flagsStats f s.stats ha hx, ⟨hI.wl.nodup, hI.wl.occ⟩, fun r hr x hx => ?_, hI.trail, hI.unsat,
    fiCov hI.cov (fun _ hτ => ⟨hτ.neg, fun d hd => hτ.irr d hd, fun y hy => hτ.roots y hy⟩) rfl rfl rfl rfl⟩
  show nvF f s.asg _ = false
  rw [hnv]; exact hI.nv r hr x hx

/-- Clearing a `factor` bit keeps the fresh variables active. -/
theorem freshOK_clearFactorBit {s : Solver} {fresh : Array Lit} (h : FreshOK s fresh) (first : Lit) :
    FreshOK (s.clearFactorBit first) fresh := by
  refine ⟨h.1, fun l hl => ?_⟩
  rw [clearFactorBit_act]
  exact h.2 l hl

/-- The certificate of a round: the marks hold the literals of the variables (dense mode keeps
  clean marks for all variables), and the factoring record between the rounds. -/
theorem fi_roundPre {s : Solver} {f : Factoring} (hI : FI Φ0 E Φ s) (hF : FP f) : FacRoundPre s f := by
  refine ⟨fun v hv => ?_, hF.counted, hF.initial⟩
  have h1 : v.toNat < s.vars.toNat := hI.di.shd.act.core.bound v.toNat hv
  have h2 : 2 * s.vars.toNat ≤ (zm s.marks).size := hI.di.shd.marks.2
  rw [zm_size] at h2
  omega

/-! ### Replacing the formula -/

/-- An implied clause over the variables below `n` is implied by a formula whose models extend
  to models of the old formula on these variables. -/
theorem Implied.reform {c : List Lit} {n : Nat} (h : Implied Φ c)
    (hΦ : ∀ β, Φ' β → ∃ γ, Φ γ ∧ ∀ v < n, γ v = β v) (hc : ∀ x ∈ c, (IDX x).toNat < n) : Implied Φ' c := by
  intro β hβ
  obtain ⟨γ, hγ, he⟩ := hΦ β hβ
  obtain ⟨x, hx, hv⟩ := h γ hγ
  refine ⟨x, hx, ?_⟩
  unfold litVal at hv ⊢
  rw [← he _ (hc x hx)]; exact hv

/-- At the root, the search invariant carries over to a formula with the models of the old one on
  the variables of the state. -/
theorem SInv.reform {s : Solver} (h : SInv Φ s) (hl : s.level = 0)
    (hΦ : ∀ β, Φ' β → ∃ γ, Φ γ ∧ ∀ v < s.vars.toNat, γ v = β v) : SInv Φ' s := by
  refine ⟨h.core, h.levelOK, h.ws, h.layout, h.reasons, fun l hl' h0 => ?_, h.rsizes, fun c hc => ?_,
    fun l hl' hp => ?_⟩
  · refine (h.roots l hl' h0).reform hΦ (fun x hx => ?_)
    rw [List.mem_singleton] at hx; subst hx; exact h.rsizes.valid hl'
  · exact (h.db c hc).reform hΦ (fun x hx => db_valid h hc hx)
  · have := h.levelOK.trueLe l hl'
    rw [hl] at this; simp at this; omega

theorem SearchInv.reform {s : Solver} (h : SearchInv Φ s) (hl : s.level = 0) (hi : s.inconsistent = false)
    (hΦ : ∀ β, Φ' β → ∃ γ, Φ γ ∧ ∀ v < s.vars.toNat, γ v = β v) : SearchInv Φ' s :=
  { h with inv := h.inv.reform hl hΦ, incons := fun e => absurd (hi.symm.trans e) (by decide) }

/-- The invariant of dense mode carries over to a formula with the models of the old one on the
  variables of the state. -/
theorem DI.reform {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t)
    (hΦ : ∀ β, Φ' β → ∃ γ, Φ γ ∧ ∀ v < t.vars.toNat, γ v = β v) : DI Φ' S P conn t :=
  { h with shd := h.shd.reform h.level h.incons hΦ,
           db := fun r hr => (h.db r hr).reform hΦ (fun x hx => (h.live r hr).2.2 x hx) }

/-- A formula whose models restrict to models of the old formula on the variables of the state,
  and which is unsatisfiable only if the old formula is, can replace the formula of the invariant. -/
theorem fi_reformula {u : Solver} (hI : FI Φ0 E Φ u)
    (hΦ : ∀ β, Φ' β → ∃ γ, Φ γ ∧ ∀ v < u.vars.toNat, γ v = β v)
    (hu : (¬ ∃ β, Φ' β) → ¬ ∃ β, Φ β) : FI Φ0 E Φ' u :=
  ⟨hI.di.reform hΦ, hI.wl, hI.nv, hI.trail, fun h => hI.unsat (hu h), hI.cov⟩

/-! ### `adjust_scores_and_phases_of_fresh_variables` -/

/-- The state after `adjust_scores_and_phases_of_fresh_variables`. -/
theorem adjustFresh_eq (t : Solver) (fresh : Array Lit) (h : AdjustPre t fresh) :
    t.adjustFresh fresh h = { t with
      scores := fresh.foldr (fun lit sc => sc.update (IDX lit) 0) t.scores,
      queue := { frontQueue t.queue fresh with
        stamps := (Queue.reassignLoop (frontQueue t.queue fresh).next (frontQueue t.queue fresh).stamps
          (frontQueue t.queue fresh).first 0 h).1,
        stamp := (Queue.reassignLoop (frontQueue t.queue fresh).next (frontQueue t.queue fresh).stamps
          (frontQueue t.queue fresh).first 0 h).2,
        searchIdx := (frontQueue t.queue fresh).last,
        searchStamp := (Queue.reassignLoop (frontQueue t.queue fresh).next (frontQueue t.queue fresh).stamps
          (frontQueue t.queue fresh).first 0 h).2 } } := rfl

/-- The queue of the decision structures moved by the fresh variables is a list. -/
theorem frontQueue_list {f : U32Vec} {a : Asg} {n : Nat} {q : Queue} {sc : Heap} {stb : Bool}
    (hD : DecF f a n q sc stb) (hn : n ≤ 2 ^ 32) {fresh : Array Lit}
    (hnd : (fresh.toList.map (fun l => (IDX l).toNat)).Nodup)
    (hf : ∀ l ∈ fresh.toList, (IDX l).toNat < n ∧ actF f (IDX l).toNat = true) :
    ∃ L, Queue.QLL (actF f) n (frontQueue q fresh) L := by
  obtain ⟨L, hL, -, -⟩ := hD.vq
  have hnd' : (fresh.toList.map IDX).Nodup := by
    have h1 : ((fresh.toList.map IDX).map UInt32.toNat).Nodup := by rw [List.map_map]; exact hnd
    exact (List.pairwise_map.mp h1).imp (fun h e => h (congrArg UInt32.toNat e))
  exact Queue.frontQueue_qll hL hn hnd' (fun l hl => (hL.mem _).mpr (hf l hl))

/-- The stamp reassignment of `adjust_scores_and_phases_of_fresh_variables` terminates: the queue
  after the front insertion of the fresh variables is a list. -/
theorem adjust_pre {t : Solver} {fresh : Array Lit} (hI : FI Φ0 E Φ t) (hF : FreshOK t fresh) :
    AdjustPre t fresh := by
  obtain ⟨L, hL⟩ := frontQueue_list hI.di.shd.act.dec (Nat.le_of_lt (UInt32.toNat_lt _)) hF.1
    (fun l hl => ⟨(hF.2 l hl).2.1, (hF.2 l hl).2.2.1⟩)
  exact hL.fwd.chain

/-- The decision structures after `adjust_scores_and_phases_of_fresh_variables`. -/
theorem adjust_decF {t : Solver} {fresh : Array Lit} (hF : FreshOK t fresh) (h : AdjustPre t fresh)
    (hD : DecF t.flags t.asg t.vars.toNat t.queue t.scores t.stable) :
    DecF t.flags t.asg t.vars.toNat (t.adjustFresh fresh h).queue (t.adjustFresh fresh h).scores t.stable ∧
    (t.adjustFresh fresh h).queue.prev.size = t.queue.prev.size ∧
    (t.adjustFresh fresh h).queue.next.size = t.queue.next.size ∧
    (t.adjustFresh fresh h).scores.pos.size = t.scores.pos.size ∧
    (t.adjustFresh fresh h).scores.size = t.scores.size := by
  obtain ⟨L, hL⟩ := frontQueue_list hD (Nat.le_of_lt (UInt32.toNat_lt _)) hF.1
    (fun l hl => ⟨(hF.2 l hl).2.1, (hF.2 l hl).2.2.1⟩)
  obtain ⟨fs, fp, fn⟩ := Queue.frontQueue_fields t.queue fresh
  have hs : ∀ y ∈ L, y.toNat < (frontQueue t.queue fresh).stamps.size := by
    intro y hy
    rw [fs, hD.ssize]; have := hL.lt hy; have := hD.qsize.1; omega
  obtain ⟨u1, u2, u3, u4, u5⟩ := Heap.update_fold fresh.toList t.scores hD.wf hD.hsize hD.hvars
    (fun l hl => (hF.2 l hl).2.1)
  rw [Array.foldr_toList] at u1 u2 u3 u4 u5
  have hG : ∀ x ∈ L, goodV t.flags t.asg t.vars.toNat x := by
    intro x hx
    obtain ⟨h1, h2⟩ := (hL.mem x).mp hx
    exact ⟨h1, by unfold nvF; rw [h2]; rfl⟩
  obtain ⟨l1, l2, l3⟩ := hL.links hG (fun v hv => hv.1)
  rw [adjustFresh_eq]
  refine ⟨⟨Queue.QOK.mk' l3 l3 l1 l2, hL.size, u1, by rw [u2]; exact hD.hsize, u3,
    fun v hv => hD.sound v (by rw [← u5 v]; exact hv),
    fun hst v hv ha has => by rw [u5 v]; exact hD.complete hst v hv ha has, hL.adjust h hs, ?_⟩,
    fp, fn, u2, u4⟩
  show (Queue.reassignLoop _ _ _ 0 h).1.size = _
  rw [Queue.size_reassignLoop, fs, hD.ssize, ← fp]

/-- `adjust_scores_and_phases_of_fresh_variables` keeps the invariant: only the queue and the
  scores change, and the decision structures stay consistent. -/
theorem adjust_fi {t : Solver} {fresh : Array Lit} (hI : FI Φ0 E Φ t) (hF : FreshOK t fresh) (h : AdjustPre t fresh) :
    FI Φ0 E Φ (t.adjustFresh fresh h) := by
  obtain ⟨hd, hp, hn, hh, hs⟩ := adjust_decF hF h hI.di.shd.act.dec
  have hfr : SFr { dsh t with queue := (t.adjustFresh fresh h).queue, scores := (t.adjustFresh fresh h).scores }
      (dsh t) :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ _ => hd, rfl, rfl, SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl hp hn hh hs⟩
  have hY := hfr.searchInv hI.di.shd
  rw [adjustFresh_eq] at hY ⊢
  exact ⟨{ hI.di with shd := hY, cov := hI.di.cov.trans (TRel.of_tau (fun _ hτ => ⟨hτ.neg, fun d hd => hτ.irr d hd,
    fun y hy => hτ.roots y hy⟩) rfl rfl rfl) }, ⟨hI.wl.nodup, hI.wl.occ⟩, hI.nv, hI.trail, hI.unsat,
    fiCov hI.cov (fun _ hτ => ⟨hτ.neg, fun d hd => hτ.irr d hd, fun y hy => hτ.roots y hy⟩) rfl rfl rfl rfl⟩

end Solver
end LeanKissat
