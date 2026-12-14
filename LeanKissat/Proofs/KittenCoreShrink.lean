import LeanKissat.Proofs.KittenDecide

/-!
# Kitten proofs: shrinking to the clausal core

Shrinking to the clausal core keeps the invariant `KInv`. The compaction loop moves the original
core clauses down, clears their core flags and rebuilds the watches and units with the new
references. The result consists of exactly the original core clauses
(`KInv.kittenShrinkToClausalCore_spec`).
-/

namespace LeanKissat
namespace Kitten

/-! ### Words and bits -/

private theorem xor_xor_self_left (a b : UInt32) : a ^^^ b ^^^ a = b := by
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_xor]
  rw [BitVec.xor_comm, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem xor_xor_self_right (a b : UInt32) : a ^^^ b ^^^ b = a := by
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_xor]
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem and_not_core_learned (x : UInt32) :
    (x &&& ~~~CORE_FLAG) &&& LEARNED_FLAG = x &&& LEARNED_FLAG := by
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_not, BitVec.and_assoc]
  rfl

private theorem and_not_core_core (x : UInt32) : (x &&& ~~~CORE_FLAG) &&& CORE_FLAG = 0 := by
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_not, BitVec.and_assoc]
  rw [show ~~~CORE_FLAG.toBitVec &&& CORE_FLAG.toBitVec = 0#32 from rfl, BitVec.and_zero]
  rfl

private theorem beq_two_iff (x : UInt32) : (x == 2) = true ↔ x.toNat = 2 := by
  rw [beq_iff_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => UInt32.toNat_inj.mp h⟩

/-- `moveWords` copies the words `[src, src + n)` to `[dst, dst + n)` for `dst ≤ src`. -/
private theorem moveWords_spec : ∀ (n : Nat) (a : Array UInt32) (src dst : Nat), dst ≤ src →
    (moveWords a src dst n).size = a.size ∧ ∀ i, (moveWords a src dst n)[i]! =
      if dst ≤ i ∧ i < dst + n then a[src + (i - dst)]! else a[i]! := by
  intro n
  induction n with
  | zero =>
    intro a src dst _
    rw [moveWords, ite_eq_left rfl]
    exact ⟨rfl, fun i => by rw [ite_eq_right (by omega)]⟩
  | succ n ih =>
    intro a src dst hds
    rw [moveWords, ite_eq_right (by omega), Nat.add_sub_cancel]
    obtain ⟨h1, h2⟩ := ih (a.set! dst a[src]!) (src + 1) (dst + 1) (by omega)
    refine ⟨by rw [h1, Array.size_set!], fun i => ?_⟩
    rw [h2 i]
    by_cases hi : dst + 1 ≤ i ∧ i < dst + 1 + n
    · rw [ite_eq_left hi, ite_eq_left (by omega), gs_ne _ _ (by omega)]
      congr 1; omega
    · rw [ite_eq_right hi]
      by_cases hd : i = dst
      · subst hd
        rw [ite_eq_left (by omega), Nat.sub_self, Nat.add_zero, gs]
        split
        · rfl
        · rename_i hne
          rw [getElem!_neg a i (by omega), getElem!_neg a src (by omega)]
      · rw [gs_ne _ _ (Ne.symm hd), ite_eq_right (by omega)]

private theorem clearValues_spec : ∀ (V : Array Int8) (i n : Nat),
    (clearValues V i n).size = V.size ∧
      ∀ j, (clearValues V i n)[j]! = if i ≤ j ∧ j < n then 0 else V[j]! := by
  intro V i n
  induction hm : n - i generalizing V i with
  | zero =>
    rw [clearValues, ite_eq_right (by omega)]
    exact ⟨rfl, fun j => by rw [ite_eq_right (by omega)]⟩
  | succ m ih =>
    rw [clearValues, ite_eq_left (by omega)]
    obtain ⟨h1, h2⟩ := ih (V.set! i 0) (i + 1) (by omega)
    refine ⟨by rw [h1, Array.size_set!], fun j => ?_⟩
    rw [h2 j, gs]
    by_cases hj : i + 1 ≤ j ∧ j < n
    · rw [ite_eq_left hj, ite_eq_left (by omega)]
    · rw [ite_eq_right hj]
      by_cases e : j = i
      · subst e
        rw [ite_eq_left (show j ≤ j ∧ j < n by omega)]
        split
        · rfl
        · rename_i hne
          rw [getElem!_neg V j (by omega)]; rfl
      · rw [ite_eq_right (show ¬ (i = j ∧ i < V.size) by omega),
          ite_eq_right (show ¬ (i ≤ j ∧ j < n) by omega)]

private theorem clearWatches_spec : ∀ (k : Kitten) (l n : Nat), ∃ W : Array (Array Katch),
    k.clearWatches l n = { k with watches := W } ∧ W.size = k.watches.size ∧
      ∀ j, W[j]! = if l ≤ j ∧ j < n then #[] else k.watches[j]! := by
  intro k l n
  induction hm : n - l generalizing k l with
  | zero =>
    rw [clearWatches, ite_eq_right (by omega)]
    exact ⟨k.watches, rfl, rfl, fun j => by rw [ite_eq_right (by omega)]⟩
  | succ m ih =>
    rw [clearWatches, ite_eq_left (by omega)]
    obtain ⟨W, e, h1, h2⟩ := ih { k with watches := k.watches.set! l #[] } (l + 1) (by omega)
    refine ⟨W, by rw [e], by rw [h1]; exact Array.size_set! .., fun j => ?_⟩
    rw [h2 j]
    show _ = if l ≤ j ∧ j < n then #[] else k.watches[j]!
    rw [gs]
    by_cases hj : l + 1 ≤ j ∧ j < n
    · rw [ite_eq_left hj, ite_eq_left (by omega)]
    · rw [ite_eq_right hj]
      by_cases e : j = l
      · subst e
        rw [ite_eq_left (show j ≤ j ∧ j < n by omega)]
        split
        · rfl
        · rename_i hne
          rw [getElem!_neg k.watches j (by omega)]; rfl
      · rw [ite_eq_right (show ¬ (l = j ∧ l < k.watches.size) by omega),
          ite_eq_right (show ¬ (l ≤ j ∧ j < n) by omega)]

/-! ### The layout of the kept clauses -/

/-- Word `j` of the clause `c` of `A0` with the core flag cleared. -/
private def fl (A0 : Array UInt32) (c j : Nat) : UInt32 :=
  if j = 2 then A0[c + 2]! &&& ~~~CORE_FLAG else A0[c + j]!

/-- The clause `c` of `A0` is not learned. -/
private def NL (A0 : Array UInt32) (c : Nat) : Prop := (A0[c + 2]! &&& LEARNED_FLAG != 0) = false

/-- The kept clauses `M` (old and new reference, newest first) are laid out in `A` from 0 to
  `e`. -/
private def LayR (A0 A : Array UInt32) : List (Nat × Nat) → Nat → Prop
  | [], e => e = 0
  | p :: M, e => p.2 + (3 + csize A0 p.1) = e ∧
      (∀ j, j < 3 + csize A0 p.1 → A[p.2 + j]! = fl A0 p.1 j) ∧ LayR A0 A M p.2

private theorem LayR.bound {A0 A : Array UInt32} : ∀ {M : List (Nat × Nat)} {e : Nat},
    LayR A0 A M e → ∀ p ∈ M, p.2 + (3 + csize A0 p.1) ≤ e
  | [], _, _, _, hp => absurd hp List.not_mem_nil
  | _ :: _, _, ⟨h1, _, h3⟩, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · omega
    · have := LayR.bound h3 p hp; omega

private theorem LayR.words {A0 A : Array UInt32} : ∀ {M : List (Nat × Nat)} {e : Nat},
    LayR A0 A M e → ∀ p ∈ M, ∀ j, j < 3 + csize A0 p.1 → A[p.2 + j]! = fl A0 p.1 j
  | [], _, _, _, hp => absurd hp List.not_mem_nil
  | _ :: _, _, ⟨_, h2, h3⟩, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h2
    · exact LayR.words h3 p hp

private theorem LayR.frame {A0 A A' : Array UInt32} : ∀ {M : List (Nat × Nat)} {e : Nat},
    LayR A0 A M e → (∀ i, i < e → A'[i]! = A[i]!) → LayR A0 A' M e
  | [], _, h, _ => h
  | _ :: _, _, ⟨h1, h2, h3⟩, hA =>
    ⟨h1, fun j hj => by rw [hA _ (by omega)]; exact h2 j hj,
      LayR.frame h3 fun i hi => hA i (by omega)⟩

/-- `PP ant B c L e`: the arena `B` from `c` to `e` consists of the clauses at the positions
  `L`. -/
private inductive PP (ant : Bool) (B : Array UInt32) : Nat → List Nat → Nat → Prop
  | nil (e : Nat) : PP ant B e [] e
  | cons {c e : Nat} {L : List Nat} : c < e → PP ant B (nextK ant B c) L e → PP ant B c (c :: L) e

private theorem PP.snoc {ant : Bool} {B : Array UInt32} {c d e : Nat} {L : List Nat}
    (h : PP ant B c L d) (hd : d < e) (hn : nextK ant B d = e) : PP ant B c (L ++ [d]) e := by
  induction h with
  | nil => exact .cons hd (by rw [hn]; exact .nil e)
  | cons hc _ ih => exact .cons (by omega) (ih hd hn)

private theorem PP.parse {ant : Bool} {B : Array UInt32} {c : Nat} {L : List Nat}
    (h : PP ant B c L B.size) : Parse ant B c L := by
  generalize he : B.size = e at h
  induction h with
  | nil => rw [← he]; exact .nil
  | cons hc _ ih => exact .cons (by omega) (ih he)

private theorem fl_one (A0 : Array UInt32) (c : Nat) : fl A0 c 1 = A0[c + 1]! := rfl

private theorem fl_lit (A0 : Array UInt32) (c i : Nat) : fl A0 c (3 + i) = A0[c + 3 + i]! := by
  unfold fl; rw [ite_eq_right (by omega), Nat.add_assoc]

private theorem fl_learned (A0 : Array UInt32) (c : Nat) :
    fl A0 c 2 &&& LEARNED_FLAG = A0[c + 2]! &&& LEARNED_FLAG := by
  unfold fl; rw [ite_eq_left rfl, and_not_core_learned]

private theorem LayR.pp {ant : Bool} {A0 A B : Array UInt32} : ∀ {M : List (Nat × Nat)} {e : Nat},
    LayR A0 A M e → (∀ p ∈ M, NL A0 p.1) → (∀ i, i < e → B[i]! = A[i]!) →
    PP ant B 0 (M.reverse.map Prod.snd) e
  | [], e, h, _, _ => by
    have : e = 0 := h
    subst this; exact .nil 0
  | p :: M, e, ⟨h1, h2, h3⟩, hn, hB => by
    rw [List.reverse_cons, List.map_append]
    have ih := LayR.pp (ant := ant) h3 (fun q hq => hn q (List.mem_cons_of_mem _ hq))
      (fun i hi => hB i (by omega))
    refine PP.snoc ih (by omega) ?_
    have e1 : B[p.2 + 1]! = A0[p.1 + 1]! := by rw [hB _ (by omega), h2 1 (by omega)]; rfl
    have e2 : B[p.2 + 2]! &&& LEARNED_FLAG = A0[p.1 + 2]! &&& LEARNED_FLAG := by
      rw [hB _ (by omega), h2 2 (by omega), fl_learned]
    have hnl : (A0[p.1 + 2]! &&& LEARNED_FLAG != 0) = false := hn p (List.mem_cons_self ..)
    unfold nextK
    rw [e1, e2, hnl, Bool.and_false]
    unfold csize at h1
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

/-! ### The watches and units of the kept clauses -/

/-- The watches `W` are those of the kept clauses `M` with at least two literals. -/
private structure WI (A0 : Array UInt32) (M : List (Nat × Nat)) (W : Array (Array Katch)) :
    Prop where
  ok : ∀ l : Nat, ∀ w ∈ (W[l]!).toList, ∃ p ∈ M, w.ref.toNat = p.2 ∧ 2 ≤ csize A0 p.1 ∧
    w.binary = (A0[p.1 + 1]! == 2) ∧
    ((l = clit A0 p.1 0 ∧ w.blit = A0[p.1 + 3 + 1]!) ∨
      (l = clit A0 p.1 1 ∧ w.blit = A0[p.1 + 3 + 0]!))
  nodup : ∀ l : Nat, ((W[l]!).toList.map (·.ref)).Nodup
  complete : ∀ p ∈ M, 2 ≤ csize A0 p.1 →
    (∃ w ∈ (W[clit A0 p.1 0]!).toList, w.ref.toNat = p.2) ∧
    (∃ w ∈ (W[clit A0 p.1 1]!).toList, w.ref.toNat = p.2)

/-- The units `U` are those of the kept clauses `M`. -/
private structure UI (A0 : Array UInt32) (M : List (Nat × Nat)) (U : Array UInt32) : Prop where
  mem : ∀ u ∈ U.toList, ∃ p ∈ M, u.toNat = p.2 ∧ csize A0 p.1 = 1
  complete : ∀ p ∈ M, csize A0 p.1 = 1 → ∃ u ∈ U.toList, u.toNat = p.2

private theorem WI.cons {A0 : Array UInt32} {M : List (Nat × Nat)} {W : Array (Array Katch)}
    (h : WI A0 M W) (p : Nat × Nat) (hp : csize A0 p.1 < 2) : WI A0 (p :: M) W where
  ok l w hw := by
    obtain ⟨p', hp', e⟩ := h.ok l w hw
    exact ⟨p', List.mem_cons_of_mem _ hp', e⟩
  nodup := h.nodup
  complete p' hp' h2 := by
    rcases List.mem_cons.mp hp' with rfl | hp'
    · omega
    · exact h.complete p' hp' h2

private theorem UI.cons {A0 : Array UInt32} {M : List (Nat × Nat)} {U : Array UInt32}
    (h : UI A0 M U) (p : Nat × Nat) (hp : csize A0 p.1 ≠ 1) : UI A0 (p :: M) U where
  mem u hu := by
    obtain ⟨p', hp', e⟩ := h.mem u hu
    exact ⟨p', List.mem_cons_of_mem _ hp', e⟩
  complete p' hp' h1 := by
    rcases List.mem_cons.mp hp' with rfl | hp'
    · omega
    · exact h.complete p' hp' h1

private theorem UI.push {A0 : Array UInt32} {M : List (Nat × Nat)} {U : Array UInt32}
    (h : UI A0 M U) {c q : Nat} (hq : q < 2 ^ 32) (h1 : csize A0 c = 1) :
    UI A0 ((c, q) :: M) (U.push (UInt32.ofNat q)) where
  mem u hu := by
    rw [Array.toList_push] at hu
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨p', hp', e⟩ := h.mem u hu
      exact ⟨p', List.mem_cons_of_mem _ hp', e⟩
    · rw [List.mem_singleton] at hu
      subst hu
      exact ⟨(c, q), List.mem_cons_self .., toNat_ofNat_lt hq, h1⟩
  complete p' hp' h1' := by
    rw [Array.toList_push]
    rcases List.mem_cons.mp hp' with rfl | hp'
    · exact ⟨UInt32.ofNat q, List.mem_append_right _ (List.mem_singleton_self _), toNat_ofNat_lt hq⟩
    · obtain ⟨u, hu, e⟩ := h.complete p' hp' h1'
      exact ⟨u, List.mem_append_left _ hu, e⟩

private theorem get_modify2 (W : Array (Array Katch)) {l0 l1 : Nat} (hne : l0 ≠ l1)
    (h0 : l0 < W.size) (h1 : l1 < W.size) (w0 w1 : Katch) (l : Nat) :
    ((W.modify l0 (·.push w0)).modify l1 (·.push w1))[l]! =
      if l = l0 then W[l0]!.push w0 else if l = l1 then W[l1]!.push w1 else W[l]! := by
  rw [gmodify, gmodify, gmodify, Array.size_modify]
  by_cases e0 : l = l0
  · subst e0
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left rfl]
  · by_cases e1 : l = l1
    · subst e1
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right e0, ite_eq_left rfl]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right e0, ite_eq_right e1]

private theorem nodup_snoc {L : List UInt32} {x : UInt32} (h : L.Nodup) (hx : x ∉ L) :
    (L ++ [x]).Nodup := by
  rw [List.nodup_append]
  exact ⟨h, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun a ha b hb e => by
    simp at hb; subst hb; subst e; exact hx ha⟩

private theorem WI.add {A0 : Array UInt32} {M : List (Nat × Nat)} {W : Array (Array Katch)}
    (h : WI A0 M W) {c q : Nat} (hq : q < 2 ^ 32) (hlt : ∀ p ∈ M, p.2 < q)
    (h2 : 2 ≤ csize A0 c) (hne : clit A0 c 0 ≠ clit A0 c 1) (hl0 : clit A0 c 0 < W.size)
    (hl1 : clit A0 c 1 < W.size) :
    WI A0 ((c, q) :: M) ((W.modify (A0[c + 3 + 0]!).toNat
      (·.push ⟨A0[c + 3 + 1]!, UInt32.ofNat q, A0[c + 1]! == 2⟩)).modify (A0[c + 3 + 1]!).toNat
      (·.push ⟨A0[c + 3 + 0]!, UInt32.ofNat q, A0[c + 1]! == 2⟩)) := by
  have e := get_modify2 (l0 := (A0[c + 3 + 0]!).toNat) (l1 := (A0[c + 3 + 1]!).toNat) W hne hl0 hl1
    ⟨A0[c + 3 + 1]!, UInt32.ofNat q, A0[c + 1]! == 2⟩
    ⟨A0[c + 3 + 0]!, UInt32.ofNat q, A0[c + 1]! == 2⟩
  have hfresh : ∀ l : Nat, UInt32.ofNat q ∉ (W[l]!).toList.map (·.ref) := fun l hm => by
    obtain ⟨w, hw, hr⟩ := List.mem_map.mp hm
    obtain ⟨p, hp, e1, _⟩ := h.ok l w hw
    have := hlt p hp
    rw [hr, toNat_ofNat_lt hq] at e1
    omega
  have hsub : ∀ l : Nat, ∀ w ∈ (W[l]!).toList, w ∈ ((W.modify (A0[c + 3 + 0]!).toNat
      (·.push ⟨A0[c + 3 + 1]!, UInt32.ofNat q, A0[c + 1]! == 2⟩)).modify (A0[c + 3 + 1]!).toNat
      (·.push ⟨A0[c + 3 + 0]!, UInt32.ofNat q, A0[c + 1]! == 2⟩))[l]!.toList := by
    intro l w hw
    rw [e l]
    split
    · subst_vars; rw [Array.toList_push]; exact List.mem_append_left _ hw
    · split
      · subst_vars; rw [Array.toList_push]; exact List.mem_append_left _ hw
      · exact hw
  have hmem : ∀ p ∈ M, p ∈ (c, q) :: M := fun p hp => List.mem_cons_of_mem _ hp
  refine ⟨fun l w hw => ?_, fun l => ?_, fun p hp h2' => ?_⟩
  · rw [e l] at hw
    split at hw
    · rename_i hl
      subst hl
      rw [Array.toList_push] at hw
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨p, hp, r⟩ := h.ok _ w hw
        exact ⟨p, hmem p hp, r⟩
      · rw [List.mem_singleton] at hw
        subst hw
        exact ⟨(c, q), List.mem_cons_self .., toNat_ofNat_lt hq, h2, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · split at hw
      · rename_i hl
        subst hl
        rw [Array.toList_push] at hw
        rcases List.mem_append.mp hw with hw | hw
        · obtain ⟨p, hp, r⟩ := h.ok _ w hw
          exact ⟨p, hmem p hp, r⟩
        · rw [List.mem_singleton] at hw
          subst hw
          exact ⟨(c, q), List.mem_cons_self .., toNat_ofNat_lt hq, h2, rfl, Or.inr ⟨rfl, rfl⟩⟩
      · obtain ⟨p, hp, r⟩ := h.ok l w hw
        exact ⟨p, hmem p hp, r⟩
  · rw [e l]
    split
    · rw [Array.toList_push, List.map_append]
      exact nodup_snoc (h.nodup _) (hfresh _)
    · split
      · rw [Array.toList_push, List.map_append]
        exact nodup_snoc (h.nodup _) (hfresh _)
      · exact h.nodup l
  · rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨⟨⟨A0[c + 3 + 1]!, UInt32.ofNat q, A0[c + 1]! == 2⟩, ?_, toNat_ofNat_lt hq⟩,
        ⟨⟨A0[c + 3 + 0]!, UInt32.ofNat q, A0[c + 1]! == 2⟩, ?_, toNat_ofNat_lt hq⟩⟩
      · rw [e, ite_eq_left (show clit A0 c 0 = (A0[c + 3 + 0]!).toNat from rfl), Array.toList_push]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      · rw [e, ite_eq_right (show ¬ clit A0 c 1 = (A0[c + 3 + 0]!).toNat from hne.symm),
          ite_eq_left (show clit A0 c 1 = (A0[c + 3 + 1]!).toNat from rfl), Array.toList_push]
        exact List.mem_append_right _ (List.mem_singleton_self _)
    · obtain ⟨⟨w0, hw0, r0⟩, ⟨w1, hw1, r1⟩⟩ := h.complete p hp h2'
      exact ⟨⟨w0, hsub _ w0 hw0, r0⟩, ⟨w1, hsub _ w1 hw1, r1⟩⟩

/-! ### The compaction loop -/

private theorem next_pos {ant : Bool} {A : Array UInt32} (hp : Parse ant A 0 (starts ant A 0))
    {c : Nat} (hc : IsCl ant A c) : nextK ant A c ∈ starts ant A 0 ∨ nextK ant A c = A.size := by
  have key : ∀ x L, Parse ant A x L → ∀ c ∈ L, nextK ant A c ∈ L ∨ nextK ant A c = A.size := by
    intro x L h
    induction h with
    | nil => intro c hc; simp at hc
    | cons _ hp' ih =>
      rename_i c' L'
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · have e := hp'.eq_starts
        by_cases h : nextK ant A c < A.size
        · left
          rw [e, starts, ite_eq_left h]
          exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · right; have := hp'.le; omega
      · rcases ih c hc with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h
  exact key 0 _ hp c hc

/-- The clause `d` is an original core clause before the end of the original clauses. -/
private def keepQ (k7 : Kitten) (d : Nat) : Bool :=
  decide (d < k7.endOriginalRef) && !(k7.klauses[d + 2]! &&& LEARNED_FLAG != 0) &&
    (k7.klauses[d + 2]! &&& CORE_FLAG != 0)

private theorem starts_cons {ant : Bool} {A : Array UInt32} {c : Nat} (h : c < A.size) :
    starts ant A c = c :: starts ant A (nextK ant A c) := by
  conv => lhs; rw [starts]
  rw [ite_eq_left h]

private theorem starts_ge_aux {ant : Bool} {A : Array UInt32} :
    ∀ n c, A.size - c = n → ∀ d ∈ starts ant A c, c ≤ d := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro c hn d hd
  rw [starts] at hd
  split at hd
  · rcases List.mem_cons.mp hd with rfl | hd
    · exact Nat.le_refl _
    · have := nextK_gt ant A c
      have := ih _ (by omega) _ rfl d hd
      omega
  · exact absurd hd List.not_mem_nil

/-- The context of the compaction loop. -/
private structure SC (k7 : Kitten) : Prop where
  arena : ArenaP k7.antecedents k7.klauses k7.lits
  stop : IsCl k7.antecedents k7.klauses k7.endOriginalRef ∨ k7.endOriginalRef = k7.klauses.size
  wsize : k7.lits ≤ k7.watches.size

/-- The invariant of the compaction loop from the kitten `k7` at clause `c` writing to `q`, with
  the kept clauses `M`. -/
private structure SI (k7 : Kitten) (c q : Nat) (M : List (Nat × Nat)) (k : Kitten) : Prop where
  shape : ∃ A W U I, k = { k7 with klauses := A, watches := W, units := U, inconsistent := I }
  pos : c ∈ starts k7.antecedents k7.klauses 0 ∨ c = k7.klauses.size
  cle : c ≤ k7.endOriginalRef
  qle : q ≤ c
  size : k.klauses.size = k7.klauses.size
  suffix : ∀ i, c ≤ i → k.klauses[i]! = k7.klauses[i]!
  lay : LayR k7.klauses k.klauses M q
  mem : ∀ p ∈ M, IsCl k7.antecedents k7.klauses p.1 ∧ p.2 ≤ p.1 ∧ NL k7.klauses p.1
  wsize : k.watches.size = k7.watches.size
  wi : WI k7.klauses M k.watches
  ui : UI k7.klauses M k.units
  inc : k.inconsistent = INVALID ∨ (∃ p ∈ M, k.inconsistent.toNat = p.2 ∧ csize k7.klauses p.1 = 0) ∨
    (c = 0 ∧ k.inconsistent = 0 ∧ 0 < k7.endOriginalRef ∧ NL k7.klauses 0 ∧
      (k7.klauses[0 + 2]! &&& CORE_FLAG != 0) = true ∧ csize k7.klauses 0 = 0)
  inc0 : k7.inconsistent = INVALID → k.inconsistent = INVALID
  inc1 : k7.inconsistent ≠ INVALID → k.inconsistent ≠ INVALID
  refs : M.reverse.map Prod.fst ++ (starts k7.antecedents k7.klauses c).filter (keepQ k7) =
    (starts k7.antecedents k7.klauses 0).filter (keepQ k7)

/-- The kitten after keeping the clause `c` at `q` (before moving it). -/
private def keepK (k : Kitten) (c q : Nat) : Kitten :=
  let k1 := k.unsetCore c
  let dst := UInt32.ofNat q
  let size := k1.ksize c
  if size == 0 then
    if k1.inconsistent == 0 then { k1 with inconsistent := dst } else k1
  else if size == 1 then { k1 with units := k1.units.push dst }
  else
    let k3 := k1.watchKlauseOf (k1.klit c 0) c dst
    k3.watchKlauseOf (k3.klit c 1) c dst

private theorem shrinkLoop_skip (k : Kitten) (stop c q : Nat) (hc : c < stop)
    (h : k.isLearned c = true ∨ k.isCore c = false) :
    k.shrinkLoop stop c q = k.shrinkLoop stop (k.nextKlause c) q := by
  rw [shrinkLoop, ite_eq_left hc]
  dsimp only
  by_cases hl : k.isLearned c = true
  · rw [ite_eq_left hl]
  · rw [ite_eq_right hl]
    have h' : k.isCore c = false := by
      rcases h with h | h
      · exact absurd h hl
      · exact h
    rw [ite_eq_left (by simp [h'])]

private theorem shrinkLoop_keep (k : Kitten) (stop c q : Nat) (hc : c < stop)
    (hl : k.isLearned c = false) (hcore : k.isCore c = true) :
    k.shrinkLoop stop c q = if c == q then (keepK k c q).shrinkLoop stop (k.nextKlause c) (k.nextKlause c)
      else { keepK k c q with klauses := moveWords (keepK k c q).klauses c q (k.nextKlause c - c) }.shrinkLoop
        stop (k.nextKlause c) (q + (k.nextKlause c - c)) := by
  rw [shrinkLoop, ite_eq_left hc]
  dsimp only
  rw [ite_eq_right (by simp [hl]), ite_eq_right (by simp [hcore])]
  rfl

private theorem beq_zero_iff (x : UInt32) : (x == 0) = true ↔ x.toNat = 0 := by
  rw [beq_iff_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => UInt32.toNat_inj.mp h⟩

private theorem beq_one_iff (x : UInt32) : (x == 1) = true ↔ x.toNat = 1 := by
  rw [beq_iff_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => UInt32.toNat_inj.mp h⟩

/-- Keeping the clause `c` at `q`: the core flag is cleared and the watches, units or
  inconsistent clause get the new reference. -/
private theorem keepK_spec {k7 k : Kitten} (hC : SC k7) {c q : Nat} {M : List (Nat × Nat)}
    (hI : SI k7 c q M k) (hcl : IsCl k7.antecedents k7.klauses c) :
    ∃ W U I, keepK k c q = { k7 with
        klauses := k.klauses.set! (c + 2) (k.klauses[c + 2]! &&& ~~~CORE_FLAG),
        watches := W, units := U, inconsistent := I } ∧
      W.size = k7.watches.size ∧ WI k7.klauses ((c, q) :: M) W ∧ UI k7.klauses ((c, q) :: M) U ∧
      (I = INVALID ∨ ∃ p ∈ (c, q) :: M, I.toNat = p.2 ∧ csize k7.klauses p.1 = 0) ∧
      (k7.inconsistent = INVALID → I = INVALID) ∧ (k7.inconsistent ≠ INVALID → I ≠ INVALID) := by
  have hp := hC.arena.parse
  have hb := IsCl.bounds hp hcl
  have hq : q < 2 ^ 32 := by
    have := hC.arena.ref_lt c hcl; have := hI.qle; unfold MAX_REF at *; omega
  have hlt : ∀ p ∈ M, p.2 < q := fun p hp' => by have := hI.lay.bound p hp'; omega
  have hws := hI.wsize
  have hwi := hI.wi
  have hui := hI.ui
  have hinc := hI.inc
  have hinc0 := hI.inc0
  have hinc1 := hI.inc1
  have hsuf := hI.suffix
  obtain ⟨A, W, U, I, rfl⟩ := hI.shape
  have hsuf' : ∀ i, c ≤ i → A[i]! = k7.klauses[i]! := hsuf
  have e2 : (A.set! (c + 2) (A[c + 2]! &&& ~~~CORE_FLAG))[c + 1]! = k7.klauses[c + 1]! := by
    rw [gs_ne _ _ (by omega)]; exact hsuf' _ (by omega)
  have elit : ∀ i, (A.set! (c + 2) (A[c + 2]! &&& ~~~CORE_FLAG))[c + 3 + i]! =
      k7.klauses[c + 3 + i]! := fun i => by
    rw [gs_ne _ _ (by omega)]; exact hsuf' _ (by omega)
  have hk1 : ({ k7 with klauses := A, watches := W, units := U, inconsistent := I } : Kitten).unsetCore c =
      { k7 with
        klauses := A.set! (c + 2) (A[c + 2]! &&& ~~~CORE_FLAG), watches := W, units := U,
        inconsistent := I } := rfl
  have es : ({ k7 with
      klauses := A.set! (c + 2) (A[c + 2]! &&& ~~~CORE_FLAG), watches := W,
      units := U, inconsistent := I } : Kitten).ksize c = k7.klauses[c + 1]! := e2
  unfold keepK
  dsimp only
  rw [hk1, es]
  by_cases h0 : (k7.klauses[c + 1]! == 0) = true
  · have hc0 : csize k7.klauses c = 0 := (beq_zero_iff _).mp h0
    rw [ite_eq_left h0]
    by_cases hI0 : (I == 0) = true
    · rw [ite_eq_left hI0]
      refine ⟨W, U, UInt32.ofNat q, rfl, hws, hwi.cons _ (by show csize k7.klauses c < 2; omega),
        hui.cons _ (by show csize k7.klauses c ≠ 1; omega),
        Or.inr ⟨(c, q), List.mem_cons_self .., toNat_ofNat_lt hq, hc0⟩, fun h => ?_, fun _ e => ?_⟩
      · have := hinc0 h
        rw [beq_iff_eq] at hI0
        exact absurd (this.symm.trans hI0) (by decide)
      · have h1 := congrArg UInt32.toNat e
        have := hC.arena.ref_lt c hcl
        have := hI.qle
        rw [toNat_ofNat_lt hq, toNat_INVALID] at h1
        unfold MAX_REF at *; omega
    · rw [ite_eq_right hI0]
      refine ⟨W, U, I, rfl, hws, hwi.cons _ (by show csize k7.klauses c < 2; omega),
        hui.cons _ (by show csize k7.klauses c ≠ 1; omega), ?_, hinc0, hinc1⟩
      rcases hinc with e | ⟨p, hp', e⟩ | ⟨_, e, _⟩
      · exact Or.inl e
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp', e⟩
      · have e' : I = 0 := e
        exact absurd (by rw [e']; rfl) hI0
  · have hc0 : csize k7.klauses c ≠ 0 := fun h => h0 ((beq_zero_iff _).mpr h)
    have hinc' : I = INVALID ∨ ∃ p ∈ (c, q) :: M, I.toNat = p.2 ∧ csize k7.klauses p.1 = 0 := by
      rcases hinc with e | ⟨p, hp', e⟩ | ⟨e1, _, _, _, _, hz⟩
      · exact Or.inl e
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp', e⟩
      · subst e1; exact absurd hz hc0
    rw [ite_eq_right h0]
    by_cases h1 : (k7.klauses[c + 1]! == 1) = true
    · have hc1 : csize k7.klauses c = 1 := (beq_one_iff _).mp h1
      rw [ite_eq_left h1]
      exact ⟨W, U.push (UInt32.ofNat q), I, rfl, hws, hwi.cons _ (by show csize k7.klauses c < 2; omega),
        hui.push hq hc1, hinc', hinc0, hinc1⟩
    · have hc1 : csize k7.klauses c ≠ 1 := fun h => h1 ((beq_one_iff _).mpr h)
      rw [ite_eq_right h1]
      have h2 : 2 ≤ csize k7.klauses c := by omega
      have hne : clit k7.klauses c 0 ≠ clit k7.klauses c 1 := fun e =>
        hC.arena.distinct c hcl 0 1 (by omega) (by omega) (by decide) (by rw [e])
      have hl0 := hC.arena.lit_lt c hcl 0 (by omega)
      have hl1 := hC.arena.lit_lt c hcl 1 (by omega)
      have hw7 := hC.wsize
      refine ⟨_, U, I, ?_, ?_, hwi.add hq hlt h2 hne (by omega) (by omega),
        hui.cons _ (by show csize k7.klauses c ≠ 1; omega), hinc', hinc0, hinc1⟩
      · simp only [watchKlauseOf, klit, ksize, elit, e2, xor_xor_self_left, xor_xor_self_right]
      · simp only [Array.size_modify]; exact hws

private theorem shrinkLoop_spec (k7 : Kitten) (hC : SC k7) : ∀ (n c q : Nat) (M : List (Nat × Nat))
    (k : Kitten), k7.endOriginalRef - c = n → SI k7 c q M k →
    ∃ M' kf qf, k.shrinkLoop k7.endOriginalRef c q = (kf, qf) ∧ SI k7 k7.endOriginalRef qf M' kf := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro c q M k hn hI
  by_cases hcs : c < k7.endOriginalRef
  · have hp := hC.arena.parse
    have hstle : k7.endOriginalRef ≤ k7.klauses.size := by
      rcases hC.stop with h | h
      · have := IsCl.bounds hp h; omega
      · omega
    have hcl : IsCl k7.antecedents k7.klauses c := by
      rcases hI.pos with h | h
      · exact h
      · omega
    have hb := IsCl.bounds hp hcl
    obtain ⟨A, W, U, I, hk⟩ := hI.shape
    have hsuf : ∀ i, c ≤ i → k.klauses[i]! = k7.klauses[i]! := hI.suffix
    have hnext : k.nextKlause c = nextK k7.antecedents k7.klauses c := by
      rw [nextKlause_eq, show k.antecedents = k7.antecedents by rw [hk]]
      exact nextK_congr (hsuf _ (by omega)) (hsuf _ (by omega)) (hsuf _ (by omega))
    have hnpos := next_pos hp hcl
    have hnle : nextK k7.antecedents k7.klauses c ≤ k7.endOriginalRef := by
      rcases hC.stop with h | h
      · exact IsCl.sep hp hcl h hcs
      · omega
    have hgt := nextK_gt k7.antecedents k7.klauses c
    have hfl : k.kflags c = k7.klauses[c + 2]! := hsuf _ (by omega)
    -- skipping the clause
    have skip : (k7.klauses[c + 2]! &&& LEARNED_FLAG != 0) = true ∨
        (k7.klauses[c + 2]! &&& CORE_FLAG != 0) = false →
        SI k7 (nextK k7.antecedents k7.klauses c) q M k := fun hsk =>
      { hI with
        pos := hnpos, cle := hnle, qle := by have := hI.qle; omega
        suffix := fun i h => hsuf i (by omega)
        inc := by
          rcases hI.inc with e | e | ⟨e1, _, _, hnl, hcore, _⟩
          · exact Or.inl e
          · exact Or.inr (Or.inl e)
          · subst e1
            unfold NL at hnl
            rcases hsk with hsk | hsk
            · rw [hnl] at hsk; exact absurd hsk (by decide)
            · rw [hcore] at hsk; exact absurd hsk (by decide)
        refs := by
          have e1 := hI.refs
          rw [starts_cons (show c < k7.klauses.size by omega), List.filter_cons,
            ite_eq_right (by unfold keepQ; rcases hsk with hsk | hsk <;> simp [hsk])] at e1
          exact e1 }
    by_cases hlearn : k.isLearned c = true
    · rw [shrinkLoop_skip k _ c q hcs (Or.inl hlearn), hnext]
      have hl' : (k7.klauses[c + 2]! &&& LEARNED_FLAG != 0) = true := by
        unfold isLearned at hlearn; rw [hfl] at hlearn; exact hlearn
      exact ih _ (by omega) _ q M k rfl (skip (Or.inl hl'))
    by_cases hcore : k.isCore c = false
    · rw [shrinkLoop_skip k _ c q hcs (Or.inr hcore), hnext]
      have hc' : (k7.klauses[c + 2]! &&& CORE_FLAG != 0) = false := by
        unfold isCore at hcore; rw [hfl] at hcore; exact hcore
      exact ih _ (by omega) _ q M k rfl (skip (Or.inr hc'))
    -- keeping the clause
    have hl : k.isLearned c = false := by simpa using hlearn
    have hcr : k.isCore c = true := by simpa using hcore
    have hnl : NL k7.klauses c := by
      unfold NL; unfold isLearned at hl; rw [hfl] at hl; exact hl
    have hlen : nextK k7.antecedents k7.klauses c = c + (3 + csize k7.klauses c) := by
      unfold nextK; unfold NL at hnl; rw [hnl, Bool.and_false]
      unfold csize; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    rw [shrinkLoop_keep k _ c q hcs hl hcr, hnext]
    obtain ⟨W', U', I', ek, hws', hwi', hui', hinc', hinc0', hinc1'⟩ := keepK_spec hC hI hcl
    have hkq : keepQ k7 c = true := by
      have hc' : (k7.klauses[c + 2]! &&& CORE_FLAG != 0) = true := by
        unfold isCore at hcr; rw [hfl] at hcr; exact hcr
      unfold keepQ; unfold NL at hnl; simp [hcs, hnl, hc']
    have hqc := hI.qle
    have hks := hI.size
    have common : ∀ A' : Array UInt32, A'.size = k7.klauses.size →
        (∀ i, A'[i]! = if q ≤ i ∧ i < q + (nextK k7.antecedents k7.klauses c - c) then
          (k.klauses.set! (c + 2) (k.klauses[c + 2]! &&& ~~~CORE_FLAG))[c + (i - q)]!
          else (k.klauses.set! (c + 2) (k.klauses[c + 2]! &&& ~~~CORE_FLAG))[i]!) →
        SI k7 (nextK k7.antecedents k7.klauses c) (q + (nextK k7.antecedents k7.klauses c - c))
          ((c, q) :: M) { k7 with klauses := A', watches := W', units := U', inconsistent := I' } := by
      intro A' hs' hg
      have hA1 : ∀ i, i ≠ c + 2 →
          (k.klauses.set! (c + 2) (k.klauses[c + 2]! &&& ~~~CORE_FLAG))[i]! = k.klauses[i]! :=
        fun i hi => gs_ne _ _ (Ne.symm hi)
      have hA2 : (k.klauses.set! (c + 2) (k.klauses[c + 2]! &&& ~~~CORE_FLAG))[c + 2]! =
          k7.klauses[c + 2]! &&& ~~~CORE_FLAG := by
        rw [gs_self _ _ _ (by omega), hsuf _ (by omega)]
      exact {
        shape := ⟨A', W', U', I', rfl⟩
        pos := hnpos
        cle := hnle
        qle := by omega
        size := hs'
        suffix := fun i h => by
          show A'[i]! = _
          rw [hg i, ite_eq_right (by omega), hA1 i (by omega)]
          exact hsuf i (by omega)
        lay := by
          show q + (3 + csize k7.klauses c) = _ ∧
            (∀ j, j < 3 + csize k7.klauses c → A'[q + j]! = fl k7.klauses c j) ∧ LayR k7.klauses A' M q
          refine ⟨by omega, fun j hj => ?_, ?_⟩
          · rw [hg, ite_eq_left (by omega), show c + (q + j - q) = c + j by omega]
            unfold fl
            by_cases hj2 : j = 2
            · subst hj2; rw [ite_eq_left rfl]; exact hA2
            · rw [ite_eq_right hj2, hA1 _ (by omega)]; exact hsuf _ (by omega)
          · refine hI.lay.frame fun i hi => ?_
            rw [hg i, ite_eq_right (by omega), hA1 i (by omega)]
        mem := fun p hp' => by
          rcases List.mem_cons.mp hp' with rfl | hp'
          · exact ⟨hcl, hqc, hnl⟩
          · exact hI.mem p hp'
        wsize := hws'
        wi := hwi'
        ui := hui'
        inc := by
          rcases hinc' with e | e
          · exact Or.inl e
          · exact Or.inr (Or.inl e)
        inc0 := hinc0'
        inc1 := hinc1'
        refs := by
          have e1 := hI.refs
          rw [starts_cons (show c < k7.klauses.size by omega), List.filter_cons, ite_eq_left hkq] at e1
          rw [← e1, List.reverse_cons, List.map_append, List.append_assoc]
          rfl }
    by_cases hcq : (c == q) = true
    · rw [ite_eq_left hcq]
      have e : c = q := by simpa using hcq
      subst e
      rw [ek]
      have := common (k.klauses.set! (c + 2) (k.klauses[c + 2]! &&& ~~~CORE_FLAG))
        (by rw [Array.size_set!]; exact hks) (fun i => by
          split
          · rw [show c + (i - c) = i by omega]
          · rfl)
      rw [show c + (nextK k7.antecedents k7.klauses c - c) = nextK k7.antecedents k7.klauses c by omega]
        at this
      exact ih _ (by omega) _ _ _ _ rfl this
    · rw [ite_eq_right hcq, ek]
      have hcq' : c ≠ q := by simpa using hcq
      obtain ⟨m1, m2⟩ := moveWords_spec (nextK k7.antecedents k7.klauses c - c)
        (k.klauses.set! (c + 2) (k.klauses[c + 2]! &&& ~~~CORE_FLAG)) c q hqc
      have := common _ (by rw [m1, Array.size_set!]; exact hks) m2
      exact ih _ (by omega) _ _ _ _ rfl this
  · rw [shrinkLoop, ite_eq_right hcs]
    have e : c = k7.endOriginalRef := by have := hI.cle; omega
    subst e
    exact ⟨M, k, q, rfl, hI⟩

/-! ### The cleared state -/

private theorem zerosFrom_le_size (a : Array Int8) : ∀ i, zerosFrom a i ≤ a.size - i := by
  intro i
  induction hn : a.size - i generalizing i with
  | zero => rw [zerosFrom_end a (by omega)]; exact Nat.le_refl _
  | succ n ih =>
    rw [zerosFrom_succ a (by omega)]
    have := ih (i + 1) (by omega)
    split <;> omega

private theorem countU_all (V : Array Int8) : ∀ n, (∀ v, v < n → V[2 * v]! = 0) → countU V n = n
  | 0, _ => rfl
  | n + 1, h => by
    rw [countU, countU_all V n fun v hv => h v (by omega), ite_eq_left (h n (by omega))]

private theorem qok_last {k : Kitten} (h : QOK k) (V : Array Int8) :
    QOK { k with qsearch := k.qlast, values := V } := by
  obtain ⟨Q, hQL, hQS⟩ := h
  refine ⟨Q, hQL, ⟨hQS.inc, hQS.lt, fun hne => ?_⟩⟩
  obtain ⟨L, a, rfl⟩ : ∃ L a, Q = L ++ [a] := by
    rcases List.eq_nil_or_concat Q with e | ⟨L, a, e⟩
    · exact absurd e hne
    · exact ⟨L, a, by rw [e, List.concat_eq_append]⟩
  have hlast : k.qlast = a := by rw [hQL.last]; simp
  show k.qlast ∈ L ++ [a] ∧ ∀ x ∈ L ++ [a], k.lstamp[k.qlast.toNat]! < k.lstamp[x.toNat]! → _
  rw [hlast]
  refine ⟨List.mem_append_right _ (List.mem_singleton_self _), fun x hx hlt => ?_⟩
  exfalso
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := hQS.inc i L.length (by simp; omega) (by simp) hi
    simp only [List.getElem_append_left hi, List.getElem_concat_length] at this
    rw [UInt64.lt_iff_toNat_lt] at this hlt
    omega
  · rw [List.mem_singleton] at hx
    subst hx
    exact absurd hlt (by rw [UInt64.lt_iff_toNat_lt]; omega)

/-! ### Shrinking -/

/-- The state before the compaction loop, before the watches are cleared. -/
private def k4of (k : Kitten) : Kitten :=
  { k with trail := #[], unassigned := UInt32.ofNat (k.lits / 2), propagated := 0, level := 0,
           qsearch := k.qlast, values := clearValues k.values 0 k.lits }

private def k7of (k5 : Kitten) : Kitten :=
  { (if k5.isLearned k5.inconsistent.toNat || k5.ksize k5.inconsistent.toNat != 0 then
      { k5 with inconsistent := INVALID } else k5) with units := #[] }

private def finOf (k7 : Kitten) : Kitten :=
  match k7.shrinkLoop k7.endOriginalRef 0 0 with
  | (k8, q) =>
    let k9 := { k8 with klauses := k8.klauses.shrink q }
    let k10 := { k9 with endOriginalRef := k9.klauses.size }
    { k10 with core := #[], status := 0 }

private theorem shrink_eq (k : Kitten)
    (hs : k.status = 21 ∧ k.inconsistent ≠ INVALID ∧
      (k.isLearned k.inconsistent.toNat ∨ k.ksize k.inconsistent.toNat ≠ 0 ∨ k.inconsistent = 0)) :
    k.kittenShrinkToClausalCore hs = finOf (k7of ((k4of k).clearWatches 0 k.lits)) := rfl

/-- The start of the compaction loop. -/
private theorem shrink_start {k : Kitten} (h : KInv k) (W5 : Array (Array Katch))
    (hW5s : W5.size = k.watches.size)
    (hW5 : ∀ j, W5[j]! = if 0 ≤ j ∧ j < k.lits then #[] else k.watches[j]!) (I6 : UInt32)
    (hI6 : I6 = INVALID ∨ (I6 = 0 ∧ 0 < k.endOriginalRef ∧ NL k.klauses 0 ∧
      (k.klauses[0 + 2]! &&& CORE_FLAG != 0) = true ∧ csize k.klauses 0 = 0)) :
    SC { k4of k with watches := W5, inconsistent := I6, units := #[] } ∧
      SI { k4of k with watches := W5, inconsistent := I6, units := #[] } 0 0 []
        { k4of k with watches := W5, inconsistent := I6, units := #[] } := by
  have hks := h.1
  have hC : SC { k4of k with watches := W5, inconsistent := I6, units := #[] } :=
    ⟨hks.arena, hks.endOrig, by
      show k.lits ≤ W5.size
      rw [hW5s, hks.watches_size]; exact hks.lits_le⟩
  have hempty : ∀ l : Nat, k.lits ≤ l → (k.watches[l]!).toList = [] := fun l hl => by
    cases e : (k.watches[l]!).toList with
    | nil => rfl
    | cons w L =>
      exfalso
      have o := hks.watch.ok l w (by show w ∈ (k.watches[l]!).toList; rw [e]; exact List.mem_cons_self ..)
      have h2 := o.two
      have := hks.arena.lit_lt _ o.cl 0 (by omega)
      have := hks.arena.lit_lt _ o.cl 1 (by omega)
      rcases o.pos with e' | e' <;> omega
  have hW5l : ∀ l : Nat, (W5[l]!).toList = [] := fun l => by
    rw [hW5 l]
    split
    · rfl
    · exact hempty l (by omega)
  have h0 : SI { k4of k with watches := W5, inconsistent := I6, units := #[] } 0 0 []
      { k4of k with watches := W5, inconsistent := I6, units := #[] } := {
    shape := ⟨k.klauses, W5, #[], I6, rfl⟩
    pos := by
      by_cases hz : 0 < k.klauses.size
      · left
        show 0 ∈ starts k.antecedents k.klauses 0
        rw [starts, ite_eq_left hz]
        exact List.mem_cons_self ..
      · right
        show 0 = k.klauses.size
        omega
    cle := Nat.zero_le _
    qle := Nat.le_refl _
    size := rfl
    suffix := fun _ _ => rfl
    lay := rfl
    mem := fun _ hp => absurd hp List.not_mem_nil
    wsize := rfl
    wi := ⟨fun l w hw => by
        have : w ∈ (W5[l]!).toList := hw
        rw [hW5l l] at this; exact absurd this List.not_mem_nil,
      fun l => by
        show ((W5[l]!).toList.map (·.ref)).Nodup
        rw [hW5l l]; exact List.nodup_nil,
      fun _ hp => absurd hp List.not_mem_nil⟩
    ui := ⟨fun _ hu => absurd hu List.not_mem_nil, fun _ hp => absurd hp List.not_mem_nil⟩
    inc := by
      rcases hI6 with e | ⟨e1, e2, e3, e4, e5⟩
      · exact Or.inl e
      · exact Or.inr (Or.inr ⟨rfl, e1, e2, e3, e4, e5⟩)
    inc0 := fun e => e
    inc1 := fun e => e
    refs := rfl }
  exact ⟨hC, h0⟩

private theorem shrink_final {k : Kitten} (h : KInv k) (hst : k.status = 21)
    (hinc : k.inconsistent ≠ INVALID) (W5 : Array (Array Katch)) (hW5s : W5.size = k.watches.size)
    (hW5 : ∀ j, W5[j]! = if 0 ≤ j ∧ j < k.lits then #[] else k.watches[j]!) (I6 : UInt32)
    (hI6 : I6 = INVALID ∨ (I6 = 0 ∧ 0 < k.endOriginalRef ∧ NL k.klauses 0 ∧
      (k.klauses[0 + 2]! &&& CORE_FLAG != 0) = true ∧ csize k.klauses 0 = 0)) :
    KInv (finOf { k4of k with watches := W5, inconsistent := I6, units := #[] }) := by
  have hks := h.1
  have hf : k.outOfResources = false := hks.status_flag (by rw [hst]; decide)
  have hw := h.2.2 hf
  have hstle : k.endOriginalRef ≤ k.klauses.size := by
    rcases hks.endOrig with e | e
    · have := IsCl.bounds hks.arena.parse e; omega
    · omega
  obtain ⟨hC, h0⟩ := shrink_start h W5 hW5s hW5 I6 hI6
  obtain ⟨M, kf, qf, hl, hSI⟩ := shrinkLoop_spec _ hC _ 0 0 [] _ rfl h0
  unfold finOf
  rw [hl]
  obtain ⟨A, W, U, I, rfl⟩ := hSI.shape
  show KInv { k with
    trail := #[], unassigned := UInt32.ofNat (k.lits / 2), propagated := 0, level := 0,
    qsearch := k.qlast, values := clearValues k.values 0 k.lits, watches := W, inconsistent := I,
    units := U, klauses := A.shrink qf, endOriginalRef := (A.shrink qf).size, core := #[], status := 0 }
  -- the values
  obtain ⟨hVs, hVg⟩ := clearValues_spec k.values 0 k.lits
  have hV0 : ∀ x : Nat, (clearValues k.values 0 k.lits)[x]! = 0 := fun x => by
    rw [hVg]
    split
    · rfl
    · exact hks.vals.inactive x (by omega)
  generalize clearValues k.values 0 k.lits = V at hVs hV0
  -- the arena
  have hAs : A.size = k.klauses.size := hSI.size
  have hqf : qf ≤ k.endOriginalRef := hSI.qle
  have hlay : LayR k.klauses A M qf := hSI.lay
  have hmem : ∀ p ∈ M, IsCl k.antecedents k.klauses p.1 ∧ p.2 ≤ p.1 ∧ NL k.klauses p.1 := hSI.mem
  have hwi : WI k.klauses M W := hSI.wi
  have hui : UI k.klauses M U := hSI.ui
  have hWs : W.size = k.size := by
    have : W.size = W5.size := hSI.wsize
    rw [this, hW5s, hks.watches_size]
  have hincR : I = INVALID ∨ ∃ p ∈ M, I.toNat = p.2 := by
    rcases hSI.inc with e | ⟨p, hp, e, _⟩ | ⟨e1, _, e3, _⟩
    · exact Or.inl e
    · exact Or.inr ⟨p, hp, e⟩
    · omega
  have hBs : (A.shrink qf).size = qf := by rw [Array.size_shrink]; omega
  have hBg : ∀ i, i < qf → (A.shrink qf)[i]! = A[i]! := fun i hi => gshrink A hi
  generalize A.shrink qf = B at hBs hBg
  have hpp := hlay.pp (ant := k.antecedents) (fun p hp => (hmem p hp).2.2) hBg
  rw [← hBs] at hpp
  have hparse : Parse k.antecedents B 0 (M.reverse.map Prod.snd) := hpp.parse
  have hst' : starts k.antecedents B 0 = M.reverse.map Prod.snd := hparse.eq_starts.symm
  have hcl : ∀ d, IsCl k.antecedents B d ↔ ∃ p ∈ M, p.2 = d := fun d => by
    unfold IsCl; rw [hst']; simp
  have hword : ∀ p ∈ M, ∀ j, j < 3 + csize k.klauses p.1 → B[p.2 + j]! = fl k.klauses p.1 j :=
    fun p hp j hj => by
      rw [hBg _ (by have := hlay.bound p hp; omega)]; exact hlay.words p hp j hj
  have hcs : ∀ p ∈ M, csize B p.2 = csize k.klauses p.1 := fun p hp => by
    unfold csize; rw [hword p hp 1 (by omega), fl_one]
  have hcli : ∀ p ∈ M, ∀ i, i < csize k.klauses p.1 → clit B p.2 i = clit k.klauses p.1 i :=
    fun p hp i hi => by
      unfold clit
      rw [show p.2 + 3 + i = p.2 + (3 + i) by omega, hword p hp (3 + i) (by omega), fl_lit]
  have hlearn : ∀ d, IsCl k.antecedents B d → (B[d + 2]! &&& LEARNED_FLAG != 0) = false :=
    fun d hd => by
      obtain ⟨p, hp, rfl⟩ := (hcl d).mp hd
      rw [hword p hp 2 (by omega), fl_learned]; exact (hmem p hp).2.2
  have har : ArenaP k.antecedents B k.lits := {
    parse := by rw [hst']; exact hparse
    ref_lt := fun d hd => by
      obtain ⟨p, hp, rfl⟩ := (hcl d).mp hd
      have := hks.arena.ref_lt _ (hmem p hp).1
      have := (hmem p hp).2.1
      omega
    lit_lt := fun d hd i hi => by
      obtain ⟨p, hp, rfl⟩ := (hcl d).mp hd
      rw [hcs p hp] at hi
      rw [hcli p hp i hi]
      exact hks.arena.lit_lt _ (hmem p hp).1 i hi
    distinct := fun d hd i j hi hj hij => by
      obtain ⟨p, hp, rfl⟩ := (hcl d).mp hd
      rw [hcs p hp] at hi hj
      rw [hcli p hp i hi, hcli p hp j hj]
      exact hks.arena.distinct _ (hmem p hp).1 i j hi hj hij }
  have hwatch : WatchP k.antecedents B (fun l => (W[l]!).toList) := {
    ok := fun l w hw => by
      obtain ⟨p, hp, hr, h2, hbin, hpos⟩ := hwi.ok l w hw
      have hpc := (hmem p hp).1
      have hd : clit k.klauses p.1 0 ≠ clit k.klauses p.1 1 := fun h' =>
        hks.arena.distinct _ hpc 0 1 (by omega) (by omega) (by decide) (by rw [h'])
      constructor
      · rw [hr]; exact (hcl _).mpr ⟨p, hp, rfl⟩
      · rw [hr, hcs p hp]; exact h2
      · rw [hr, hcli p hp 0 (by omega), hcli p hp 1 (by omega)]
        rcases hpos with ⟨e, _⟩ | ⟨e, _⟩
        · exact Or.inl e
        · exact Or.inr e
      · rw [hr]
        rcases hpos with ⟨_, e⟩ | ⟨_, e⟩
        · exact ⟨1, by rw [hcs p hp]; omega, by rw [hcli p hp 1 (by omega), e]; rfl⟩
        · exact ⟨0, by rw [hcs p hp]; omega, by rw [hcli p hp 0 (by omega), e]; rfl⟩
      · rcases hpos with ⟨e1, e⟩ | ⟨e1, e⟩
        · rw [e, e1]; exact fun h' => hd h'.symm
        · rw [e, e1]; exact fun h' => hd h'
      · rw [hbin, hr, hcs p hp]; exact beq_two_iff _
    nodup := hwi.nodup
    complete := fun d hd h2 => by
      obtain ⟨p, hp, rfl⟩ := (hcl d).mp hd
      rw [hcs p hp] at h2
      rw [hcli p hp 0 (by omega), hcli p hp 1 (by omega)]
      exact hwi.complete p hp h2 }
  have hunits : UnitsP k.antecedents B U.toList := {
    mem := fun u hu => by
      obtain ⟨p, hp, e, h1⟩ := hui.mem u hu
      rw [e]
      exact ⟨(hcl _).mpr ⟨p, hp, rfl⟩, by rw [hcs p hp]; exact h1⟩
    complete := fun d hd h1 => by
      obtain ⟨p, hp, rfl⟩ := (hcl d).mp hd
      rw [hcs p hp] at h1
      exact hui.complete p hp h1 }
  have hincB : I = INVALID ∨ IsCl k.antecedents B I.toNat := by
    rcases hincR with e | ⟨p, hp, e⟩
    · exact Or.inl e
    · exact Or.inr ((hcl _).mpr ⟨p, hp, e.symm⟩)
  have hfail : k.failing = INVALID := by
    rcases hks.failing with e | ⟨e, _⟩
    · exact e
    · exact absurd e hinc
  have hlp := hks.lits_le_pow
  refine ⟨{
    size_even := hks.size_even, lits_le := hks.lits_le, lits_eq := hks.lits_eq
    values_size := by rw [hVs]; exact hks.values_size
    failed_size := hks.failed_size
    watches_size := hWs
    marks_size := hks.marks_size, phases_size := hks.phases_size, levels_size := hks.levels_size
    reasons_size := hks.reasons_size, lnext_size := hks.lnext_size, lprev_size := hks.lprev_size
    lstamp_size := hks.lstamp_size
    imports := hks.imports, esize := hks.esize
    vals := ⟨fun x => Or.inl (hV0 x), fun x => by rw [hV0, hV0]; rfl, fun x _ => hV0 x⟩
    phases := hks.phases
    arena := har, watch := hwatch, units := hunits
    learned := fun _ c hc => hlearn c hc
    endOrig := Or.inr rfl
    inc := hincB
    failing := Or.inl hfail
    assumptions := hks.assumptions, assumptions_size := hks.assumptions_size
    status := Or.inl rfl
    status_flag := fun h' => absurd rfl h'
    propagated := Nat.zero_le _
    trail_lt := fun _ hi => absurd hi (Nat.not_lt_zero _)
    trail_bound := by
      show 2 * 0 + zeros V ≤ k.size
      have := zerosFrom_le_size V 0
      have := hks.values_size
      unfold zeros; omega
    marks := hks.marks, analyzed := hks.analyzed, resolved := hks.resolved
    klause := hks.klause }, fun _ => hfail, fun _ => {
    trail_lit := fun _ hi => absurd hi (Nat.not_lt_zero _)
    trail_nodup := fun _ _ hi => absurd hi (Nat.not_lt_zero _)
    assigned := fun _ _ hv => absurd (hV0 _) hv
    counter := by
      show (UInt32.ofNat (k.lits / 2)).toNat = countU V (k.lits / 2)
      rw [toNat_ofNat_lt (by omega), countU_all V _ fun v _ => hV0 _]
    qok := qok_last hw.qok V
    ant := fun _ c hc hl => by rw [hlearn c hc] at hl; exact absurd hl (by decide) }⟩

/-- The state after shrinking: the values are cleared, the status is 0, and the arena consists of
  the original core clauses (pairs of old and new references `M`) with their words, without
  learned or core bits; the inconsistent clause is cleared or a kept empty clause. -/
private theorem shrink_final_spec {k : Kitten} (h : KInv k) (W5 : Array (Array Katch)) (hW5s : W5.size = k.watches.size)
    (hW5 : ∀ j, W5[j]! = if 0 ≤ j ∧ j < k.lits then #[] else k.watches[j]!) (I6 : UInt32)
    (hI6 : I6 = INVALID ∨ (I6 = 0 ∧ 0 < k.endOriginalRef ∧ NL k.klauses 0 ∧
      (k.klauses[0 + 2]! &&& CORE_FLAG != 0) = true ∧ csize k.klauses 0 = 0)) (r : Kitten)
    (hr : r = finOf { k4of k with watches := W5, inconsistent := I6, units := #[] }) :
    r.antecedents = k.antecedents ∧ r.exports = k.exports ∧ r.imports = k.imports ∧
    r.assumptions = k.assumptions ∧ r.status = 0 ∧ r.outOfResources = k.outOfResources ∧
    r.endOriginalRef = r.klauses.size ∧ (∀ x : Nat, r.values[x]! = 0) ∧
    ∃ M : List (Nat × Nat),
      starts r.antecedents r.klauses 0 = M.reverse.map Prod.snd ∧
      M.reverse.map Prod.fst = (starts k.antecedents k.klauses 0).filter (fun d =>
        decide (d < k.endOriginalRef) && !(k.klauses[d + 2]! &&& LEARNED_FLAG != 0) &&
          (k.klauses[d + 2]! &&& CORE_FLAG != 0)) ∧
      (∀ p ∈ M, IsCl k.antecedents k.klauses p.1 ∧ r.klauses[p.2]! = k.klauses[p.1]! ∧
        csize r.klauses p.2 = csize k.klauses p.1 ∧
        (∀ i, i < csize k.klauses p.1 → clit r.klauses p.2 i = clit k.klauses p.1 i) ∧
        (r.klauses[p.2 + 2]! &&& LEARNED_FLAG != 0) = false ∧
        (r.klauses[p.2 + 2]! &&& CORE_FLAG != 0) = false) ∧
      (r.inconsistent = INVALID ∨ ∃ p ∈ M, r.inconsistent.toNat = p.2 ∧ csize k.klauses p.1 = 0) ∧
      (I6 ≠ INVALID → r.inconsistent ≠ INVALID) := by
  have hks := h.1
  have hstle : k.endOriginalRef ≤ k.klauses.size := by
    rcases hks.endOrig with e | e
    · have := IsCl.bounds hks.arena.parse e; omega
    · omega
  obtain ⟨hC, h0⟩ := shrink_start h W5 hW5s hW5 I6 hI6
  obtain ⟨M, kf, qf, hl, hSI⟩ := shrinkLoop_spec _ hC _ 0 0 [] _ rfl h0
  obtain ⟨A, W, U, I, rfl⟩ := hSI.shape
  have er : r = { k with
      trail := #[], unassigned := UInt32.ofNat (k.lits / 2), propagated := 0, level := 0,
      qsearch := k.qlast, values := clearValues k.values 0 k.lits, watches := W, inconsistent := I,
      units := U, klauses := A.shrink qf, endOriginalRef := (A.shrink qf).size, core := #[],
      status := 0 } := by
    rw [hr]; unfold finOf; rw [hl]; rfl
  subst er
  have hAs : A.size = k.klauses.size := hSI.size
  have hqf : qf ≤ k.endOriginalRef := hSI.qle
  have hlay : LayR k.klauses A M qf := hSI.lay
  have hmem : ∀ p ∈ M, IsCl k.antecedents k.klauses p.1 ∧ p.2 ≤ p.1 ∧ NL k.klauses p.1 := hSI.mem
  have hinc := hSI.inc
  have hinc1 := hSI.inc1
  have hrefs := hSI.refs
  have hBs : (A.shrink qf).size = qf := by rw [Array.size_shrink]; omega
  have hBg : ∀ i, i < qf → (A.shrink qf)[i]! = A[i]! := fun i hi => gshrink A hi
  obtain ⟨_, hVg⟩ := clearValues_spec k.values 0 k.lits
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun x => ?_, ?_⟩
  · show (clearValues k.values 0 k.lits)[x]! = 0
    rw [hVg]
    split
    · rfl
    · exact hks.vals.inactive x (by omega)
  generalize A.shrink qf = B at hBs hBg ⊢
  have hpp := hlay.pp (ant := k.antecedents) (fun p hp => (hmem p hp).2.2) hBg
  rw [← hBs] at hpp
  have hst' : starts k.antecedents B 0 = M.reverse.map Prod.snd := hpp.parse.eq_starts.symm
  have hword : ∀ p ∈ M, ∀ j, j < 3 + csize k.klauses p.1 → B[p.2 + j]! = fl k.klauses p.1 j :=
    fun p hp j hj => by
      rw [hBg _ (by have := hlay.bound p hp; omega)]; exact hlay.words p hp j hj
  refine ⟨M, hst', ?_, fun p hp => ⟨(hmem p hp).1, ?_, ?_, fun i hi => ?_, ?_, ?_⟩, ?_, hinc1⟩
  · have e : (starts k.antecedents k.klauses k.endOriginalRef).filter
        (keepQ { k4of k with watches := W5, inconsistent := I6, units := #[] }) = [] :=
      List.filter_eq_nil_iff.mpr fun d hd => by
        have := starts_ge_aux _ _ rfl d hd
        unfold keepQ
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rintro ⟨⟨h1, -⟩, -⟩
        exact absurd h1 (by show ¬ d < k.endOriginalRef; omega)
    have hr' : M.reverse.map Prod.fst ++
        (starts k.antecedents k.klauses k.endOriginalRef).filter
          (keepQ { k4of k with watches := W5, inconsistent := I6, units := #[] }) =
        (starts k.antecedents k.klauses 0).filter
          (keepQ { k4of k with watches := W5, inconsistent := I6, units := #[] }) := hrefs
    rw [e, List.append_nil] at hr'
    exact hr'
  · have := hword p hp 0 (by omega)
    rw [Nat.add_zero] at this
    exact this
  · unfold csize; rw [hword p hp 1 (by omega), fl_one]
  · unfold clit
    rw [show p.2 + 3 + i = p.2 + (3 + i) by omega, hword p hp (3 + i) (by omega), fl_lit]
  · rw [hword p hp 2 (by omega), fl_learned]; exact (hmem p hp).2.2
  · rw [hword p hp 2 (by omega)]
    unfold fl
    rw [ite_eq_left rfl, and_not_core_core]
    rfl
  · rcases hinc with e | e | ⟨e1, _, e3, _⟩
    · exact Or.inl e
    · exact Or.inr e
    · exact absurd e3 (by show ¬ 0 < k.endOriginalRef; omega)

/-- Shrinking to the clausal core keeps the invariant. The extra hypothesis `hkeep` is needed
  when the inconsistent clause is kept (an empty original clause at reference 0): it must be in
  the core and before the end of the original clauses, so that it stays at reference 0. -/
theorem KInv.kittenShrinkToClausalCore {k : Kitten} (h : KInv k)
    (hs : k.status = 21 ∧ k.inconsistent ≠ INVALID ∧
      (k.isLearned k.inconsistent.toNat ∨ k.ksize k.inconsistent.toNat ≠ 0 ∨ k.inconsistent = 0))
    (hkeep : k.isLearned k.inconsistent.toNat = false → k.ksize k.inconsistent.toNat = 0 →
      k.isCore k.inconsistent.toNat = true ∧ k.inconsistent.toNat < k.endOriginalRef) :
    KInv (k.kittenShrinkToClausalCore hs) := by
  rw [shrink_eq]
  obtain ⟨W5, e5, hW5s, hW5⟩ := clearWatches_spec (k4of k) 0 k.lits
  rw [e5]
  by_cases hc : (k.isLearned k.inconsistent.toNat || k.ksize k.inconsistent.toNat != 0) = true
  · have hc' : (({ k4of k with watches := W5 } : Kitten).isLearned
        ({ k4of k with watches := W5 } : Kitten).inconsistent.toNat ||
        ({ k4of k with watches := W5 } : Kitten).ksize
          ({ k4of k with watches := W5 } : Kitten).inconsistent.toNat != 0) = true := hc
    have e7 : k7of { k4of k with watches := W5 } =
        { k4of k with watches := W5, inconsistent := INVALID, units := #[] } := by
      unfold k7of; rw [ite_eq_left hc']
    rw [e7]
    exact shrink_final h hs.1 hs.2.1 W5 hW5s hW5 INVALID (Or.inl rfl)
  · have hc' : ¬ (({ k4of k with watches := W5 } : Kitten).isLearned
        ({ k4of k with watches := W5 } : Kitten).inconsistent.toNat ||
        ({ k4of k with watches := W5 } : Kitten).ksize
          ({ k4of k with watches := W5 } : Kitten).inconsistent.toNat != 0) = true := hc
    have e7 : k7of { k4of k with watches := W5 } =
        { k4of k with watches := W5, inconsistent := k.inconsistent, units := #[] } := by
      unfold k7of; rw [ite_eq_right hc']; rfl
    rw [e7]
    have hl : k.isLearned k.inconsistent.toNat = false := by
      cases e : k.isLearned k.inconsistent.toNat
      · rfl
      · rw [e] at hc; exact absurd rfl hc
    have hz : k.ksize k.inconsistent.toNat = 0 := by
      by_cases e : k.ksize k.inconsistent.toNat = 0
      · exact e
      · exact absurd (by simp [e]) hc
    have h0 : k.inconsistent = 0 := by
      rcases hs.2.2 with e | e | e
      · rw [hl] at e; exact absurd e (by decide)
      · exact absurd hz e
      · exact e
    obtain ⟨hcore, hlt⟩ := hkeep hl hz
    rw [h0] at hl hz hcore hlt
    refine shrink_final h hs.1 hs.2.1 W5 hW5s hW5 k.inconsistent (Or.inr ⟨h0, hlt, hl, hcore, ?_⟩)
    show (k.klauses[0 + 1]!).toNat = 0
    have : k.klauses[0 + 1]! = 0 := hz
    rw [this]; rfl

/-- Shrinking to the clausal core keeps exactly the original core clauses: the arena consists of
  them in arena order (`M` pairs their old and new references) with the same identifiers, sizes
  and literals and without learned or core bits. The inconsistent clause is cleared or a kept
  empty clause, and an empty original inconsistent clause is kept. The values are cleared, the
  status is 0 and the original clauses end at the end of the arena. -/
theorem KInv.kittenShrinkToClausalCore_spec {k : Kitten} (h : KInv k)
    (hs : k.status = 21 ∧ k.inconsistent ≠ INVALID ∧
      (k.isLearned k.inconsistent.toNat ∨ k.ksize k.inconsistent.toNat ≠ 0 ∨ k.inconsistent = 0))
    (hkeep : k.isLearned k.inconsistent.toNat = false → k.ksize k.inconsistent.toNat = 0 →
      k.isCore k.inconsistent.toNat = true ∧ k.inconsistent.toNat < k.endOriginalRef) :
    let r := k.kittenShrinkToClausalCore hs
    r.antecedents = k.antecedents ∧ r.exports = k.exports ∧ r.imports = k.imports ∧
    r.assumptions = k.assumptions ∧ r.status = 0 ∧ r.outOfResources = k.outOfResources ∧
    r.endOriginalRef = r.klauses.size ∧ (∀ x : Nat, r.values[x]! = 0) ∧
    ∃ M : List (Nat × Nat),
      starts r.antecedents r.klauses 0 = M.reverse.map Prod.snd ∧
      M.reverse.map Prod.fst = (starts k.antecedents k.klauses 0).filter (fun d =>
        decide (d < k.endOriginalRef) && !(k.klauses[d + 2]! &&& LEARNED_FLAG != 0) &&
          (k.klauses[d + 2]! &&& CORE_FLAG != 0)) ∧
      (∀ p ∈ M, IsCl k.antecedents k.klauses p.1 ∧ r.klauses[p.2]! = k.klauses[p.1]! ∧
        csize r.klauses p.2 = csize k.klauses p.1 ∧
        (∀ i, i < csize k.klauses p.1 → clit r.klauses p.2 i = clit k.klauses p.1 i) ∧
        (r.klauses[p.2 + 2]! &&& LEARNED_FLAG != 0) = false ∧
        (r.klauses[p.2 + 2]! &&& CORE_FLAG != 0) = false) ∧
      (r.inconsistent = INVALID ∨ ∃ p ∈ M, r.inconsistent.toNat = p.2 ∧ csize k.klauses p.1 = 0) ∧
      (k.isLearned k.inconsistent.toNat = false → k.ksize k.inconsistent.toNat = 0 →
        r.inconsistent ≠ INVALID) := by
  intro r
  have hr : r = finOf (k7of ((k4of k).clearWatches 0 k.lits)) := shrink_eq k hs
  obtain ⟨W5, e5, hW5s, hW5⟩ := clearWatches_spec (k4of k) 0 k.lits
  rw [e5] at hr
  by_cases hc : (k.isLearned k.inconsistent.toNat || k.ksize k.inconsistent.toNat != 0) = true
  · have hc' : (({ k4of k with watches := W5 } : Kitten).isLearned
        ({ k4of k with watches := W5 } : Kitten).inconsistent.toNat ||
        ({ k4of k with watches := W5 } : Kitten).ksize
          ({ k4of k with watches := W5 } : Kitten).inconsistent.toNat != 0) = true := hc
    have e7 : k7of { k4of k with watches := W5 } =
        { k4of k with watches := W5, inconsistent := INVALID, units := #[] } := by
      unfold k7of; rw [ite_eq_left hc']
    rw [e7] at hr
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, M, b1, b2, b3, b4, -⟩ :=
      shrink_final_spec h W5 hW5s hW5 INVALID (Or.inl rfl) r hr
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, M, b1, b2, b3, b4, fun hl hz => ?_⟩
    rw [hl, hz] at hc
    exact absurd hc (by decide)
  · have hc' : ¬ (({ k4of k with watches := W5 } : Kitten).isLearned
        ({ k4of k with watches := W5 } : Kitten).inconsistent.toNat ||
        ({ k4of k with watches := W5 } : Kitten).ksize
          ({ k4of k with watches := W5 } : Kitten).inconsistent.toNat != 0) = true := hc
    have e7 : k7of { k4of k with watches := W5 } =
        { k4of k with watches := W5, inconsistent := k.inconsistent, units := #[] } := by
      unfold k7of; rw [ite_eq_right hc']; rfl
    rw [e7] at hr
    have hl : k.isLearned k.inconsistent.toNat = false := by
      cases e : k.isLearned k.inconsistent.toNat
      · rfl
      · rw [e] at hc; exact absurd rfl hc
    have hz : k.ksize k.inconsistent.toNat = 0 := by
      by_cases e : k.ksize k.inconsistent.toNat = 0
      · exact e
      · exact absurd (by simp [e]) hc
    have h0 : k.inconsistent = 0 := by
      rcases hs.2.2 with e | e | e
      · rw [hl] at e; exact absurd e (by decide)
      · exact absurd hz e
      · exact e
    obtain ⟨hcore, hlt⟩ := hkeep hl hz
    rw [h0] at hl hz hcore hlt
    have hI6 : k.inconsistent = INVALID ∨ (k.inconsistent = 0 ∧ 0 < k.endOriginalRef ∧
        NL k.klauses 0 ∧ (k.klauses[0 + 2]! &&& CORE_FLAG != 0) = true ∧ csize k.klauses 0 = 0) := by
      refine Or.inr ⟨h0, hlt, hl, hcore, ?_⟩
      show (k.klauses[0 + 1]!).toNat = 0
      have : k.klauses[0 + 1]! = 0 := hz
      rw [this]; rfl
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, M, b1, b2, b3, b4, b5⟩ :=
      shrink_final_spec h W5 hW5s hW5 k.inconsistent hI6 r hr
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, M, b1, b2, b3, b4, fun _ _ => b5 hs.2.1⟩

end Kitten
end LeanKissat
