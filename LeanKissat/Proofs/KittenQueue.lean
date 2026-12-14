import LeanKissat.Proofs.KittenAna

/-!
# Kitten proofs: moving a variable to the front of the decision queue
-/

namespace LeanKissat
namespace Kitten

theorem moveToFront_eq (k : Kitten) (idx : UInt32) (hne : idx ≠ k.qlast)
    (hn : k.lnext[idx.toNat]! ≠ INVALID) (hl : k.qlast ≠ INVALID) :
    k.moveToFront idx = { k with
      qfirst := if k.lprev[idx.toNat]! = INVALID then k.lnext[idx.toNat]! else k.qfirst
      lnext := ((if k.lprev[idx.toNat]! = INVALID then k.lnext
          else k.lnext.set! k.lprev[idx.toNat]!.toNat k.lnext[idx.toNat]!).set! k.qlast.toNat idx).set!
            idx.toNat INVALID
      lprev := (k.lprev.set! k.lnext[idx.toNat]!.toNat k.lprev[idx.toNat]!).set! idx.toNat k.qlast
      qlast := idx
      lstamp := k.lstamp.set! idx.toNat k.qstamp
      qstamp := k.qstamp + 1
      outOfResources := k.outOfResources || k.qstamp == 0xFFFFFFFFFFFFFFFF } := by
  unfold moveToFront dequeue enqueue
  by_cases hp : k.lprev[idx.toNat]! = INVALID
  · simp [hne, hn, hl, hp]
  · simp [hne, hn, hl, hp]

/-! ### The queue with a variable moved to the end -/

/-- The queue `Q` with the variable at position `j` moved to the end. -/
def mvQ (Q : List UInt32) (j : Nat) : List UInt32 := Q.eraseIdx j ++ [Q[j]!]

section MvQ
variable (Q : List UInt32) (j : Nat) (hj : j < Q.length)
include hj

theorem mvQ_length : (mvQ Q j).length = Q.length := by
  simp [mvQ, List.length_eraseIdx_of_lt hj]; omega

theorem mvQ_lt {i : Nat} (hi : i < j) : (mvQ Q j)[i]! = Q[i]! := by
  have hl := List.length_eraseIdx_of_lt hj
  unfold mvQ
  rw [getElem!_pos _ i (by simp; omega), List.getElem_append_left (by omega),
    List.getElem_eraseIdx_of_lt _ hi, getElem!_pos Q i (by omega)]

theorem mvQ_mid {i : Nat} (hi : j ≤ i) (hi2 : i + 1 < Q.length) : (mvQ Q j)[i]! = Q[i + 1]! := by
  have hl := List.length_eraseIdx_of_lt hj
  unfold mvQ
  rw [getElem!_pos _ i (by simp; omega), List.getElem_append_left (by omega),
    List.getElem_eraseIdx_of_ge _ hi, getElem!_pos Q (i + 1) hi2]

theorem mvQ_last : (mvQ Q j)[Q.length - 1]! = Q[j]! := by
  have hl := List.length_eraseIdx_of_lt hj
  unfold mvQ
  rw [getElem!_pos _ (Q.length - 1) (by simp; omega), List.getElem_append_right (by omega)]
  simp [hl]

theorem mem_mvQ (x : UInt32) : x ∈ mvQ Q j ↔ x ∈ Q := by
  unfold mvQ
  rw [List.mem_append, List.mem_eraseIdx_iff_getElem, getElem!_pos Q j hj]
  constructor
  · rintro (⟨i, hi, _, rfl⟩ | h)
    · exact List.getElem_mem _
    · rw [List.mem_singleton] at h; rw [h]; exact List.getElem_mem _
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
    by_cases e : i = j
    · subst e; right; exact List.mem_singleton.mpr rfl
    · left; exact ⟨i, hi, e, rfl⟩

theorem nodup_mvQ (hn : Q.Nodup) : (mvQ Q j).Nodup := by
  unfold mvQ
  rw [List.nodup_append, getElem!_pos Q j hj]
  refine ⟨hn.eraseIdx j, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun a ha b hb e => ?_⟩
  rw [List.mem_singleton] at hb
  subst e; subst hb
  obtain ⟨i, hi, hij, e⟩ := List.mem_eraseIdx_iff_getElem.mp ha
  exact hij ((List.nodup_iff_eq_of_getElem_eq.mp hn) i j hi hj e)

end MvQ

theorem headD_pos {Q : List UInt32} (d : UInt32) (h : 0 < Q.length) : Q.headD d = Q[0]! := by
  rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem h,
    getElem!_pos Q 0 h]; rfl

theorem getLastD_pos {Q : List UInt32} (d : UInt32) (h : 0 < Q.length) :
    Q.getLastD d = Q[Q.length - 1]! := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
    List.getElem?_eq_getElem (by omega : Q.length - 1 < Q.length), getElem!_pos Q _ (by omega)]; rfl

theorem gsu {α : Type} [Inhabited α] (a : Array α) (y x : UInt32) (v : α) (hy : y.toNat < a.size) :
    (a.set! y.toNat v)[x.toNat]! = if y = x then v else a[x.toNat]! := by
  rw [gs]
  by_cases e : y = x
  · subst e; simp [hy]
  · have : y.toNat ≠ x.toNat := fun e' => e (UInt32.toNat_inj.mp e')
    simp [this, e]

theorem list_getElem!_mem {Q : List UInt32} {i : Nat} (hi : i < Q.length) : Q[i]! ∈ Q := by
  rw [getElem!_pos Q i hi]; exact List.getElem_mem _

theorem QListP.inj {vars : Nat} {first last : UInt32} {N P : Array UInt32} {Q : List UInt32}
    (h : QListP vars first last N P Q) {a b : Nat} (ha : a < Q.length) (hb : b < Q.length)
    (e : Q[a]! = Q[b]!) : a = b := by
  rw [getElem!_pos Q a ha, getElem!_pos Q b hb] at e
  exact (List.nodup_iff_eq_of_getElem_eq.mp h.nodup) a b ha hb e

theorem QListP.ne_invalid {vars : Nat} {first last : UInt32} {N P : Array UInt32} {Q : List UInt32}
    (h : QListP vars first last N P Q) (hv : vars ≤ 2 ^ 31) {x : UInt32} (hx : x ∈ Q) : x ≠ INVALID :=
  fun e => by have := (h.mem x).mp hx; rw [e, toNat_INVALID] at this; omega

theorem QListP.prev' {vars : Nat} {first last : UInt32} {N P : Array UInt32} {Q : List UInt32}
    (h : QListP vars first last N P Q) {i : Nat} (hi : i < Q.length) :
    P[Q[i]!.toNat]! = if i = 0 then INVALID else Q[i - 1]! := by
  rw [getElem!_pos Q i hi]; exact h.prev i hi

theorem QListP.next' {vars : Nat} {first last : UInt32} {N P : Array UInt32} {Q : List UInt32}
    (h : QListP vars first last N P Q) {i : Nat} (hi : i < Q.length) :
    N[Q[i]!.toNat]! = if i + 1 = Q.length then INVALID else Q[i + 1]! := by
  rw [getElem!_pos Q i hi]; exact h.next i hi

/-- Moving the variable at position `j` (not the last) to the end of the queue. -/
theorem QListP.move {vars : Nat} {first last : UInt32} {N P : Array UInt32} {Q : List UInt32}
    (h : QListP vars first last N P Q) (hNs : vars ≤ N.size) (hPs : vars ≤ P.size)
    (hv : vars ≤ 2 ^ 31) {j : Nat} (hj : j + 1 < Q.length) :
    QListP vars (if P[Q[j]!.toNat]! = INVALID then N[Q[j]!.toNat]! else first) Q[j]!
      (((if P[Q[j]!.toNat]! = INVALID then N
          else N.set! P[Q[j]!.toNat]!.toNat N[Q[j]!.toNat]!).set! last.toNat Q[j]!).set!
            Q[j]!.toNat INVALID)
      ((P.set! N[Q[j]!.toNat]!.toNat P[Q[j]!.toNat]!).set! Q[j]!.toNat last)
      (mvQ Q j) := by
  have hj' : j < Q.length := by omega
  have hlen := mvQ_length Q j hj'
  have hmem : ∀ i, i < Q.length → Q[i]! ∈ Q := fun i hi => list_getElem!_mem hi
  have hlt : ∀ i, i < Q.length → Q[i]!.toNat < vars := fun i hi => (h.mem _).mp (hmem i hi)
  have hne : ∀ a b, a < Q.length → b < Q.length → a ≠ b → Q[a]! ≠ Q[b]! := fun a b ha hb hab e =>
    hab (h.inj ha hb e)
  -- the links of the moved variable
  have ha : P[Q[j]!.toNat]! = if j = 0 then INVALID else Q[j - 1]! := h.prev' hj'
  have hb : N[Q[j]!.toNat]! = Q[j + 1]! := by
    rw [h.next' hj', ite_eq_right (by omega)]
  have hlast : last = Q[Q.length - 1]! := by rw [h.last]; exact getLastD_pos _ (by omega)
  have hfirst : first = Q[0]! := by rw [h.first]; exact headD_pos _ (by omega)
  have hinv : ∀ i, i < Q.length → Q[i]! ≠ INVALID := fun i hi => h.ne_invalid hv (hmem i hi)
  rw [ha, hb, hlast]
  refine ⟨nodup_mvQ Q j hj' h.nodup, fun x => by rw [mem_mvQ Q j hj']; exact h.mem x, ?_, ?_, ?_, ?_⟩
  · -- first
    rw [headD_pos _ (by omega)]
    by_cases e : j = 0
    · subst e; rw [ite_eq_left rfl, ite_eq_left rfl, mvQ_mid Q 0 hj' (Nat.le_refl _) (by omega)]
    · rw [ite_eq_right e, ite_eq_right (fun e' => hinv _ (by omega) e'), mvQ_lt Q j hj' (by omega),
        hfirst]
  · -- last
    rw [getLastD_pos _ (by omega), hlen, mvQ_last Q j hj']
  · -- prev
    intro i hi
    rw [hlen] at hi
    rw [← getElem!_pos (mvQ Q j) i (by omega)]
    have hPs1 : ∀ x : UInt32, x ∈ Q →
        x.toNat < (P.set! Q[j + 1]!.toNat (if j = 0 then INVALID else Q[j - 1]!)).size := by
      intro x hx; rw [Array.size_set!]; exact Nat.lt_of_lt_of_le ((h.mem x).mp hx) hPs
    have hPs0 : ∀ x : UInt32, x ∈ Q → x.toNat < P.size := by
      intro x hx; exact Nat.lt_of_lt_of_le ((h.mem x).mp hx) hPs
    by_cases e1 : i + 1 = Q.length
    · -- the moved variable at the end
      have : i = Q.length - 1 := by omega
      subst this
      rw [mvQ_last Q j hj', gsu _ _ _ _ (hPs1 _ (hmem j hj')), ite_eq_left rfl,
        ite_eq_right (by omega), mvQ_mid Q j hj' (by omega) (by omega)]
      congr 2; omega
    · by_cases e2 : i < j
      · rw [mvQ_lt Q j hj' e2, gsu _ _ _ _ (hPs1 _ (hmem j hj')),
          ite_eq_right (hne _ _ hj' (by omega) (by omega)),
          gsu _ _ _ _ (hPs0 _ (hmem (j + 1) (by omega))),
          ite_eq_right (hne _ _ (by omega) (by omega) (by omega)), h.prev' (by omega)]
        by_cases e3 : i = 0
        · rw [ite_eq_left e3, ite_eq_left e3]
        · rw [ite_eq_right e3, ite_eq_right e3, mvQ_lt Q j hj' (by omega)]
      · rw [mvQ_mid Q j hj' (by omega) (by omega), gsu _ _ _ _ (hPs1 _ (hmem j hj')),
          ite_eq_right (hne _ _ hj' (by omega) (by omega)),
          gsu _ _ _ _ (hPs0 _ (hmem (j + 1) (by omega)))]
        by_cases e3 : i = j
        · subst e3
          rw [ite_eq_left rfl]
          by_cases e4 : i = 0
          · rw [ite_eq_left e4, ite_eq_left e4]
          · rw [ite_eq_right e4, ite_eq_right e4, mvQ_lt Q i hj' (by omega)]
        · rw [ite_eq_right (hne _ _ (by omega) (by omega) (by omega)), h.prev' (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), mvQ_mid Q j hj' (by omega) (by omega)]
          congr 2; omega
  · -- next
    intro i hi
    rw [hlen] at hi ⊢
    rw [← getElem!_pos (mvQ Q j) i (by omega)]
    have hc : ∀ (A B : Array UInt32),
        (if (if j = 0 then INVALID else Q[j - 1]!) = INVALID then A else B) = (if j = 0 then A else B) := by
      intro A B
      by_cases e : j = 0
      · rw [ite_eq_left e, ite_eq_left rfl, ite_eq_left e]
      · rw [ite_eq_right e, ite_eq_right e, ite_eq_right (hinv _ (by omega))]
    rw [hc]
    have hN1 : ∀ (x : UInt32), x ∈ Q →
        x.toNat < (if j = 0 then N else N.set! (if j = 0 then INVALID else Q[j - 1]!).toNat Q[j + 1]!).size := by
      intro x hx; split
      · exact Nat.lt_of_lt_of_le ((h.mem x).mp hx) hNs
      · rw [Array.size_set!]; exact Nat.lt_of_lt_of_le ((h.mem x).mp hx) hNs
    have hN2 : ∀ (x : UInt32), x ∈ Q →
        x.toNat < ((if j = 0 then N else N.set! (if j = 0 then INVALID else Q[j - 1]!).toNat Q[j + 1]!).set!
          Q[Q.length - 1]!.toNat Q[j]!).size := by
      intro x hx; rw [Array.size_set!]; exact hN1 x hx
    have hx : ∀ x : UInt32, x ∈ Q → x ≠ Q[j]! → x ≠ Q[Q.length - 1]! →
        (((if j = 0 then N else N.set! (if j = 0 then INVALID else Q[j - 1]!).toNat Q[j + 1]!).set!
          Q[Q.length - 1]!.toNat Q[j]!).set! Q[j]!.toNat INVALID)[x.toNat]! =
        if j ≠ 0 ∧ x = Q[j - 1]! then Q[j + 1]! else N[x.toNat]! := by
      intro x hx h1 h2
      rw [gsu _ _ _ _ (hN2 _ (hmem j hj')), ite_eq_right (Ne.symm h1),
        gsu _ _ _ _ (hN1 _ (hmem _ (by omega))), ite_eq_right (Ne.symm h2)]
      by_cases e : j = 0
      · rw [ite_eq_left e, ite_eq_right (fun h' => h'.1 e)]
      · rw [ite_eq_right e, ite_eq_right e, gsu _ _ _ _ (Nat.lt_of_lt_of_le (hlt _ (by omega)) hNs)]
        by_cases e' : Q[j - 1]! = x
        · rw [ite_eq_left e', ite_eq_left ⟨e, e'.symm⟩]
        · rw [ite_eq_right e', ite_eq_right (fun h' => e' h'.2.symm)]
    by_cases e1 : i + 1 = Q.length
    · have : i = Q.length - 1 := by omega
      subst this
      rw [mvQ_last Q j hj', gsu _ _ _ _ (hN2 _ (hmem j hj')), ite_eq_left rfl,
        ite_eq_left (show Q.length - 1 + 1 = Q.length by omega)]
    · rw [ite_eq_right e1]
      by_cases e2 : i + 2 = Q.length
      · -- the old last variable now points to the moved one
        have : i = Q.length - 2 := by omega
        subst this
        rw [mvQ_mid Q j hj' (by omega) (by omega), show Q.length - 2 + 1 = Q.length - 1 by omega,
          mvQ_last Q j hj', gsu _ _ _ _ (hN2 _ (hmem j hj')),
          ite_eq_right (hne _ _ hj' (by omega) (by omega)),
          gsu _ _ _ _ (hN1 _ (hmem _ (by omega))), ite_eq_left rfl]
      · by_cases e3 : i < j
        · rw [mvQ_lt Q j hj' e3, hx _ (hmem i (by omega)) (hne _ _ (by omega) hj' (by omega))
            (hne _ _ (by omega) (by omega) (by omega))]
          by_cases e4 : i + 1 = j
          · rw [ite_eq_left ⟨show j ≠ 0 by omega, by rw [show j - 1 = i by omega]⟩,
              mvQ_mid Q j hj' (show j ≤ i + 1 by omega) (by omega), show i + 1 + 1 = j + 1 by omega]
          · rw [ite_eq_right (fun h' => hne i (j - 1) (by omega) (by omega) (by omega) h'.2),
              h.next' (by omega), ite_eq_right e1, mvQ_lt Q j hj' (show i + 1 < j by omega)]
        · rw [mvQ_mid Q j hj' (by omega) (by omega), hx _ (hmem _ (by omega))
            (hne _ _ (by omega) hj' (by omega)) (hne _ _ (by omega) (by omega) (by omega)),
            ite_eq_right (fun h' => hne (i + 1) (j - 1) (by omega) (by omega) (by omega) h'.2),
            h.next' (by omega), ite_eq_right (show ¬ (i + 1 + 1 = Q.length) by omega),
            mvQ_mid Q j hj' (show j ≤ i + 1 by omega) (by omega)]

theorem mvQ_get (Q : List UInt32) (j : Nat) (hj : j < Q.length) (i : Nat) (hi : i + 1 < Q.length) :
    (mvQ Q j)[i]! = Q[if i < j then i else i + 1]! := by
  split
  · exact mvQ_lt Q j hj (by omega)
  · exact mvQ_mid Q j hj (by omega) hi

theorem QStampP.move {V : Array Int8} {S : Array UInt64} {qs : UInt64} {search : UInt32}
    {Q : List UInt32} (h : QStampP V S qs search Q) (hQ : Q.Nodup) {j : Nat} (hj : j < Q.length)
    (hS : Q[j]!.toNat < S.size) (hw : qs ≠ 0xFFFFFFFFFFFFFFFF) (hv : V[2 * Q[j]!.toNat]! ≠ 0) :
    QStampP V (S.set! Q[j]!.toNat qs) (qs + 1) search (mvQ Q j) := by
  have hlen := mvQ_length Q j hj
  have hinj : ∀ a b, a < Q.length → b < Q.length → Q[a]! = Q[b]! → a = b := fun a b ha hb e => by
    rw [getElem!_pos Q a ha, getElem!_pos Q b hb] at e
    exact (List.nodup_iff_eq_of_getElem_eq.mp hQ) a b ha hb e
  have hlt1 : qs < qs + 1 := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
    have : qs.toNat ≠ 2 ^ 64 - 1 := fun e => hw (UInt64.toNat_inj.mp (by rw [e]; rfl))
    have := UInt64.toNat_lt qs
    simp only [UInt64.reduceToNat]
    omega
  have gS : ∀ x : UInt32, (S.set! Q[j]!.toNat qs)[x.toNat]! = if Q[j]! = x then qs else S[x.toNat]! :=
    fun x => gsu S _ x qs hS
  have hmemQ : ∀ x, x ∈ mvQ Q j ↔ x ∈ Q := mem_mvQ Q j hj
  have hlt : ∀ x ∈ Q, S[x.toNat]! < qs := h.lt
  refine ⟨fun a c ha hc hac => ?_, fun x hx => ?_, fun hne => ?_⟩
  · rw [← getElem!_pos (mvQ Q j) a ha, ← getElem!_pos (mvQ Q j) c hc]
    rw [hlen] at ha hc
    by_cases ec : c + 1 = Q.length
    · have : c = Q.length - 1 := by omega
      subst this
      rw [mvQ_last Q j hj, gS Q[j]!, ite_eq_left rfl, mvQ_get Q j hj a (by omega), gS]
      have hne : Q[j]! ≠ Q[if a < j then a else a + 1]! := fun e => by
        have := hinj _ _ hj (by split <;> omega) e
        split at this <;> omega
      rw [ite_eq_right hne]
      exact hlt _ (list_getElem!_mem (by split <;> omega))
    · rw [mvQ_get Q j hj a (by omega), mvQ_get Q j hj c (by omega), gS, gS]
      have hne : ∀ b, b < Q.length - 1 → Q[j]! ≠ Q[if b < j then b else b + 1]! := fun b hb e => by
        have := hinj _ _ hj (by split <;> omega) e
        split at this <;> omega
      rw [ite_eq_right (hne a (by omega)), ite_eq_right (hne c (by omega))]
      have := h.inc (if a < j then a else a + 1) (if c < j then c else c + 1)
        (by split <;> omega) (by split <;> omega) (by split <;> split <;> omega)
      rw [← getElem!_pos Q _ (by split <;> omega), ← getElem!_pos Q _ (by split <;> omega)] at this
      exact this
  · rw [gS]
    split
    · exact hlt1
    · exact UInt64.lt_trans (hlt x ((hmemQ x).mp hx)) hlt1
  · have hQne : Q ≠ [] := fun e => by subst e; simp at hj
    obtain ⟨hs1, hs2⟩ := h.search hQne
    refine ⟨(hmemQ search).mpr hs1, fun x hx hsx => ?_⟩
    rw [gS, gS] at hsx
    by_cases ex : Q[j]! = x
    · rw [← ex]; exact hv
    · rw [ite_eq_right ex] at hsx
      by_cases es : Q[j]! = search
      · rw [ite_eq_left es] at hsx
        exact absurd (UInt64.lt_trans hsx (hlt x ((hmemQ x).mp hx))) (UInt64.lt_irrefl _)
      · rw [ite_eq_right es] at hsx
        exact hs2 x ((hmemQ x).mp hx) hsx

/-- `move_to_front` of an assigned variable keeps the queue invariant (if the stamp does not
  wrap). -/
theorem QOK.moveToFront {k : Kitten} (h : QOK k) (hn : k.lits / 2 ≤ k.lnext.size)
    (hp : k.lits / 2 ≤ k.lprev.size) (hs : k.lits / 2 ≤ k.lstamp.size) (hv : k.lits / 2 ≤ 2 ^ 31)
    {idx : UInt32} (hidx : idx.toNat < k.lits / 2) (hval : k.values[2 * idx.toNat]! ≠ 0)
    (hf : (k.moveToFront idx).outOfResources = false) : QOK (k.moveToFront idx) := by
  by_cases hl : idx = k.qlast
  · unfold Kitten.moveToFront; rw [ite_eq_left (by simp [hl])]; exact h
  obtain ⟨Q, hL, hS⟩ := h
  have hmem : idx ∈ Q := (hL.mem idx).mpr hidx
  obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp hmem
  have ej' : Q[j]! = idx := by rw [getElem!_pos Q j hj]; exact ej
  have hQpos : 0 < Q.length := by omega
  have hlast : k.qlast = Q[Q.length - 1]! := by rw [hL.last]; exact getLastD_pos _ hQpos
  have hj1 : j + 1 < Q.length := by
    by_cases e : j + 1 = Q.length
    · exfalso; apply hl; rw [hlast, ← ej']; congr 1; omega
    · omega
  have hnext : k.lnext[idx.toNat]! = Q[j + 1]! := by
    rw [← ej', hL.next' hj, ite_eq_right (by omega)]
  have hnI : k.lnext[idx.toNat]! ≠ INVALID := by
    rw [hnext]; exact hL.ne_invalid hv (list_getElem!_mem hj1)
  have hlI : k.qlast ≠ INVALID := by
    rw [hlast]; exact hL.ne_invalid hv (list_getElem!_mem (by omega))
  have e := moveToFront_eq k idx hl hnI hlI
  rw [e] at hf ⊢
  have hw : k.qstamp ≠ 0xFFFFFFFFFFFFFFFF := by
    intro e'; simp [e'] at hf
  refine ⟨mvQ Q j, ?_, ?_⟩
  · have := hL.move hn hp hv hj1
    rw [ej'] at this
    exact this
  · have := hS.move hL.nodup hj (by rw [ej']; omega) hw (by rw [ej']; exact hval)
    rw [ej'] at this
    exact this

theorem dequeue_shape (k : Kitten) (idx : UInt32) :
    ∃ (f l : UInt32) (N P : Array UInt32),
      k.dequeue idx = { k with qfirst := f, qlast := l, lnext := N, lprev := P } ∧
      N.size = k.lnext.size ∧ P.size = k.lprev.size := by
  unfold dequeue
  dsimp only
  split <;> split <;> exact ⟨_, _, _, _, rfl, by simp, by simp⟩

theorem enqueue_shape (k : Kitten) (idx : UInt32) :
    ∃ (f : UInt32) (N P : Array UInt32) (S : Array UInt64),
      k.enqueue idx = { k with
        qfirst := f
        qlast := idx
        lnext := N
        lprev := P
        lstamp := S
        qstamp := k.qstamp + 1
        outOfResources := k.outOfResources || k.qstamp == 0xFFFFFFFFFFFFFFFF } ∧
      N.size = k.lnext.size ∧ P.size = k.lprev.size ∧ S.size = k.lstamp.size := by
  unfold enqueue
  dsimp only
  split
  · exact ⟨_, _, _, _, rfl, by simp, by simp, by simp⟩
  · exact ⟨_, _, _, _, rfl, by simp, by simp, by simp⟩

/-- `move_to_front` changes only the queue and the exhaustion flag. -/
theorem moveToFront_shape (k : Kitten) (idx : UInt32) :
    ∃ (f l : UInt32) (N P : Array UInt32) (S : Array UInt64) (qs : UInt64) (F : Bool),
      k.moveToFront idx = { k with
        qfirst := f
        qlast := l
        lnext := N
        lprev := P
        lstamp := S
        qstamp := qs
        outOfResources := F } ∧
      N.size = k.lnext.size ∧ P.size = k.lprev.size ∧ S.size = k.lstamp.size ∧
      (k.outOfResources = true → F = true) := by
  unfold Kitten.moveToFront
  split
  · exact ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, id⟩
  · obtain ⟨f, l, N, P, e, n1, p1⟩ := dequeue_shape k idx
    rw [e]
    obtain ⟨f', N', P', S', e', n2, p2, s2⟩ := enqueue_shape
      { k with qfirst := f, qlast := l, lnext := N, lprev := P } idx
    rw [e']
    refine ⟨_, _, _, _, _, _, _, rfl, by rw [n2, ← n1], by rw [p2, ← p1], s2, fun hf => ?_⟩
    show (k.outOfResources || _) = true
    rw [hf]; rfl

/-- `bump` (kitten.c) from position `i`: clears the marks of the variables and moves them to the
  front of the queue. -/
theorem bumpLoop_spec (an : Array UInt32) :
    ∀ (k : Kitten) (i : Nat), k.lits / 2 ≤ k.lnext.size → k.lits / 2 ≤ k.lprev.size →
      k.lits / 2 ≤ k.lstamp.size → k.lits / 2 ≤ 2 ^ 31 →
      (∀ j, i ≤ j → j < an.size → an[j]!.toNat < k.lits / 2 ∧ k.values[2 * an[j]!.toNat]! ≠ 0) →
      ∃ (M : Array Bool) (f l : UInt32) (N P : Array UInt32) (S : Array UInt64) (qs : UInt64) (F : Bool),
        k.bumpLoop an i = { k with
          marks := M
          qfirst := f
          qlast := l
          lnext := N
          lprev := P
          lstamp := S
          qstamp := qs
          outOfResources := F } ∧
        M.size = k.marks.size ∧ N.size = k.lnext.size ∧ P.size = k.lprev.size ∧
        S.size = k.lstamp.size ∧ (k.outOfResources = true → F = true) ∧
        (∀ v : Nat, M[v]! = true → k.marks[v]! = true ∧ ∀ j, i ≤ j → j < an.size → an[j]!.toNat ≠ v) ∧
        (F = false → QOK k → QOK (k.bumpLoop an i)) := by
  intro k i
  induction hn : an.size - i generalizing k i with
  | zero =>
    intro _ _ _ _ _
    refine ⟨k.marks, k.qfirst, k.qlast, k.lnext, k.lprev, k.lstamp, k.qstamp, k.outOfResources,
      ?_, rfl, rfl, rfl, rfl, id, fun v hv => ⟨hv, fun j h1 h2 => by omega⟩,
      fun _ h => by rw [bumpLoop, ite_eq_right (by omega)]; exact h⟩
    rw [bumpLoop, ite_eq_right (by omega)]
  | succ d ih =>
    intro hN hP hS hv han
    rw [bumpLoop, ite_eq_left (by omega)]
    dsimp only
    generalize hk1 : ({ k with marks := k.marks.set! an[i]!.toNat false } : Kitten) = k1
    obtain ⟨f1, l1, N1, P1, S1, qs1, F1, e1, n1, p1, s1, fl1⟩ := moveToFront_shape k1 an[i]!
    have hq1 : QOK k → F1 = false → QOK (k1.moveToFront an[i]!) := fun hq hF => by
      have hq' : QOK k1 := by rw [← hk1]; exact hq
      obtain ⟨a1, a2⟩ := han i (Nat.le_refl _) (by omega)
      exact hq'.moveToFront (by rw [← hk1]; exact hN) (by rw [← hk1]; exact hP)
        (by rw [← hk1]; exact hS) (by rw [← hk1]; exact hv) (by rw [← hk1]; exact a1)
        (by rw [← hk1]; exact a2) (by rw [e1]; exact hF)
    rw [e1] at hq1 ⊢
    obtain ⟨M, f, l, N, P, S, qs, F, e, h1, h2, h3, h4, h5, h6, h7⟩ := ih
      { k1 with
        qfirst := f1
        qlast := l1
        lnext := N1
        lprev := P1
        lstamp := S1
        qstamp := qs1
        outOfResources := F1 } (i + 1) (by omega)
      (by rw [← hk1] at n1 ⊢; show _ ≤ N1.size; rw [n1]; exact hN)
      (by rw [← hk1] at p1 ⊢; show _ ≤ P1.size; rw [p1]; exact hP)
      (by rw [← hk1] at s1 ⊢; show _ ≤ S1.size; rw [s1]; exact hS) (by rw [← hk1]; exact hv)
      (fun j h1 h2 => by rw [← hk1]; exact han j (by omega) h2)
    rw [e]
    subst hk1
    refine ⟨M, f, l, N, P, S, qs, F, rfl, by rw [h1]; simp, by rw [h2, n1], by rw [h3, p1],
      by rw [h4, s1], fun hf => h5 (fl1 hf), fun v hv => ?_, fun hF hq => ?_⟩
    · obtain ⟨a1, a2⟩ := h6 v hv
      dsimp only at a1
      have hne : an[i]!.toNat ≠ v := fun e' => by
        rw [← e', gs_false] at a1; exact absurd a1 (by decide)
      rw [gs_ne _ _ hne] at a1
      refine ⟨a1, fun j hj1 hj2 => ?_⟩
      by_cases ej : j = i
      · subst ej; exact hne
      · exact a2 j (by omega) hj2
    · have hF1 : F1 = false := by
        cases hF1 : F1
        · rfl
        · have := h5 hF1; rw [hF] at this; exact absurd this (by decide)
      have := h7 hF (hq1 hq hF1)
      rw [e] at this
      exact this

end Kitten
end LeanKissat
