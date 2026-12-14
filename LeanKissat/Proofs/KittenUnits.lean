import LeanKissat.Proofs.KittenPropagate

/-!
# Kitten proofs: `assign`, the unit loop and the loop of `inconsistent`
-/

namespace LeanKissat
namespace Kitten

/-- `assign` of an unassigned literal keeps the structural invariant. -/
theorem KS.assign {k : Kitten} (h : KS k) (hs : k.status = 0) {lit reason : UInt32}
    (hl : lit.toNat < k.lits) (hv : k.values[lit.toNat]! = 0)
    (hr : k.level = 0 →
      IsClK k reason.toNat ∨ (k.ksize reason.toNat).toNat ≤ 1 ∨ MAX_REF ≤ k.klauses.size) :
    KS (k.assign lit reason) ∧ PFrame k (k.assign lit reason) := by
  obtain ⟨h1, h2, h3⟩ := h.toKSb.assign h.resolved h.klause hl hv hs hr
  have hf := PFrame.assign h.toKSb h.resolved h.klause hl hv (reason := reason)
  obtain ⟨A, U, L, E, F, rr, e, _, _⟩ := assign_shape k lit reason h.resolved h.klause
  have hw : wlOf (k.assign lit reason) = wlOf k := by rw [e]; rfl
  refine ⟨⟨by rw [hw]; exact h1, ?_, ?_, h2, h3⟩, hf⟩
  · intro v; rw [hf.marks]; exact h.marks v
  · rw [hf.analyzed]; exact h.analyzed

/-! ### The unit loop -/

theorem KS.unitsLoop (k : Kitten) (next : Nat) (h : KS k) (hs : k.status = 0) :
    KS (k.unitsLoop next).1 ∧ PFrame k (k.unitsLoop next).1 ∧
      ((k.unitsLoop next).2 = INVALID ∨ IsClK (k.unitsLoop next).1 (k.unitsLoop next).2.toNat) := by
  induction k, next using Kitten.unitsLoop.induct with
  | case1 k next hn _ _ _ hv ih =>
    rw [Kitten.unitsLoop, dite_eq_left hn]
    dsimp only
    rw [ite_eq_left hv]
    exact ih h hs
  | case2 k next hn _ _ _ hv hneg =>
    rw [Kitten.unitsLoop, dite_eq_left hn]
    dsimp only
    rw [ite_eq_right hv, ite_eq_left hneg]
    have hu := h.units.mem k.units[next] (by simp)
    exact ⟨h, PFrame.refl k, Or.inr hu.1⟩
  | case3 k next hn _ _ _ hv hneg ih =>
    rw [Kitten.unitsLoop, dite_eq_left hn]
    dsimp only
    rw [ite_eq_right hv, ite_eq_right hneg]
    have hu := h.units.mem k.units[next] (by simp)
    have hl : (k.klit k.units[next].toNat 0).toNat < k.lits :=
      h.arena.lit_lt _ hu.1 0 (by rw [hu.2]; omega)
    obtain ⟨h1, h2⟩ := h.assign hs hl (int8_eq_zero hv hneg)
      (fun _ => Or.inr (Or.inl (by show csize k.klauses k.units[next].toNat ≤ 1; omega)))
    obtain ⟨i1, i2, i3⟩ := ih h1 (h2.status.trans hs)
    exact ⟨i1, h2.trans i2, i3⟩
  | case4 k next hn =>
    rw [Kitten.unitsLoop, dite_eq_right hn]
    exact ⟨h, PFrame.refl k, Or.inl rfl⟩

/-! ### The loop of `inconsistent` -/

/-- The number of unmarked variables below `m`. -/
def countF (marks : Array Bool) : Nat → Nat
  | 0 => 0
  | v + 1 => countF marks v + (if marks[v]! then 0 else 1)

theorem countF_set (marks : Array Bool) (v : Nat) (hv : v < marks.size) (hf : marks[v]! = false) :
    ∀ m, v < m → countF (marks.set! v true) m + 1 = countF marks m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [countF]
    by_cases e : v = m
    · subst e
      have : countF (marks.set! v true) v = countF marks v := by
        clear ih hm
        have : ∀ n, n ≤ v → countF (marks.set! v true) n = countF marks n := by
          intro n hn
          induction n with
          | zero => rfl
          | succ n ihn => simp only [countF]; rw [ihn (by omega), gs_ne _ _ (by omega)]
        exact this v (Nat.le_refl _)
      rw [this, gs_self _ _ _ hv, hf]; simp
    · rw [gs_ne _ _ e]
      have := ih (by omega)
      omega

theorem countF_set_out (marks : Array Bool) (v : Nat) (hv : marks.size ≤ v) (m : Nat) :
    countF (marks.set! v true) m = countF marks m := by
  have : marks.set! v true = marks := by
    apply Array.ext
    · simp
    · intro i h1 h2
      simp only [Array.size_set!] at h1
      rw [← getElem!_pos (marks.set! v true) i (by simp; omega), ← getElem!_pos marks i h2,
        gs_ne _ _ (by omega)]
  rw [this]

/-- In-range entries (below `m`). -/
def inR (m : Nat) (x : UInt32) : Bool := decide (x.toNat < m)

theorem incMarkLoop_spec (c n m : Nat) :
    ∀ (k : Kitten) (i : Nat), k.marks.size = m →
      ∃ (M : Array Bool) (L : List UInt32),
        incMark.incMarkLoop k c i n = { k with marks := M, analyzed := k.analyzed ++ L.toArray } ∧
        M.size = m ∧ countF M m + L.countP (inR m) = countF k.marks m ∧
        ((∀ j, i ≤ j → j < n → (k.klit c j / 2).toNat < m) → L.countP (fun x => !inR m x) = 0) := by
  intro k i
  induction hn : n - i generalizing k i with
  | zero =>
    intro hs
    rw [incMark.incMarkLoop, ite_eq_right (by omega)]
    exact ⟨k.marks, [], by simp, hs, by simp, fun _ => by simp⟩
  | succ d ih =>
    intro hs
    have hi : i < n := by omega
    rw [incMark.incMarkLoop, ite_eq_left hi]
    dsimp only
    split
    · obtain ⟨M, L, e, h1, h2, h3⟩ := ih k (i + 1) (by omega) hs
      exact ⟨M, L, e, h1, h2, fun hj => h3 (fun j h1 h2 => hj j (by omega) h2)⟩
    · rename_i hm
      have hm' : k.marks[(k.klit c i / 2).toNat]! = false := by simpa using hm
      generalize hx : (k.klit c i / 2).toNat = x at hm' ⊢
      obtain ⟨M, L, e, h1, h2, h3⟩ := ih { { k with marks := k.marks.set! x true } with
          analyzed := k.analyzed.push (UInt32.ofNat x) } (i + 1) (by omega)
        (by show (k.marks.set! x true).size = m; simp [hs])
      have hlt : (UInt32.ofNat x).toNat = x := by
        have : x < 2 ^ 32 := by rw [← hx]; exact UInt32.toNat_lt _
        simp; omega
      refine ⟨M, UInt32.ofNat x :: L, ?_, h1, ?_, ?_⟩
      · rw [e]; simp
      · rw [List.countP_cons]
        have h2' : countF M m + L.countP (inR m) = countF (k.marks.set! x true) m := h2
        by_cases hin : x < m
        · have := countF_set k.marks x (by omega) hm' m hin
          simp only [inR, hlt, hin, decide_true, ↓reduceIte]
          omega
        · have := countF_set_out k.marks x (by omega) m
          simp only [inR, hlt, hin, decide_false, Bool.false_eq_true, ↓reduceIte]
          omega
      · intro hj
        have h0 : x < m := by rw [← hx]; exact hj i (Nat.le_refl _) hi
        rw [List.countP_cons]
        simp only [inR, hlt, h0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero]
        exact h3 (fun j h1 h2 => hj j (by omega) h2)

theorem acc_of_wf {α β : Type} (R : α → α → Prop) (r : β → β → Prop) (hwf : WellFounded r)
    (I : α → Prop) (μ : α → β) (h : ∀ s t, I s → R t s → I t ∧ r (μ t) (μ s)) :
    ∀ s, I s → Acc R s := by
  have : ∀ b, ∀ s, μ s = b → I s → Acc R s := fun b =>
    hwf.induction (C := fun b => ∀ s, μ s = b → I s → Acc R s) b
      (fun b ih s hb hs => ⟨_, fun t ht => ih (μ t) (hb ▸ (h s t hs ht).2) t rfl (h s t hs ht).1⟩)
  exact fun s hs => this _ s rfl hs

/-- The lexicographic order on triples of numbers. -/
abbrev lex3 : WellFoundedRelation (Nat × Nat × Nat) :=
  Prod.lex (measure id) (Prod.lex (measure id) (measure id))

theorem lex3_left {a b : Nat} {x y : Nat × Nat} (h : a < b) : lex3.rel (a, x) (b, y) :=
  Prod.Lex.left _ _ h

theorem lex3_mid {a b c : Nat} {x y : Nat} (h : b < c) : lex3.rel (a, b, x) (a, c, y) :=
  Prod.Lex.right _ (Prod.Lex.left _ _ h)

theorem lex3_right {a b x y : Nat} (h : x < y) : lex3.rel (a, b, x) (a, b, y) :=
  Prod.Lex.right _ (Prod.Lex.right _ h)

/-- The measure of the loop of `inconsistent`: the unmarked variables, and the pending analyzed
  entries in range and out of range. -/
def incMeasure (m : Nat) (s : Kitten × Nat) : Nat × Nat × Nat :=
  (countF s.1.marks m, (s.1.analyzed.toList.drop s.2).countP (inR m),
    (s.1.analyzed.toList.drop s.2).countP (fun x => !inR m x))

/-- What the loop of `inconsistent` keeps. -/
def IncI (k0 : Kitten) (m : Nat) (s : Kitten × Nat) : Prop :=
  s.1.marks.size = m ∧ s.1.reasons.size = m ∧ s.1.klauses = k0.klauses ∧ s.2 ≤ s.1.analyzed.size

theorem incMark_spec (k : Kitten) (ref : UInt32) (m : Nat) (hs : k.marks.size = m) :
    ∃ (M : Array Bool) (L : List UInt32),
      k.incMark ref = { k with
        marks := M
        analyzed := k.analyzed ++ L.toArray
        resolved := k.resolved.push ref } ∧
      M.size = m ∧ countF M m + L.countP (inR m) = countF k.marks m ∧
      ((∀ j, j < (k.ksize ref.toNat).toNat → (k.klit ref.toNat j / 2).toNat < m) →
        L.countP (fun x => !inR m x) = 0) := by
  unfold incMark
  dsimp only
  obtain ⟨M, L, e, h1, h2, h3⟩ := incMarkLoop_spec ref.toNat
    (({ k with resolved := k.resolved.push ref } : Kitten).ksize ref.toNat).toNat m
    { k with resolved := k.resolved.push ref } 0 hs
  exact ⟨M, L, by rw [e], h1, h2, fun hj => h3 (fun j _ h2 => hj j h2)⟩

/-- The loop of `inconsistent` ends when the literals of the clause at reference 0 are in
  range. -/
theorem accInc_of (k0 : Kitten) (m : Nat)
    (h0 : ∀ j, j < (k0.ksize 0).toNat → (k0.klit 0 j / 2).toNat < m) :
    ∀ s, IncI k0 m s → Acc (WhileR incCont incBody) s :=
  acc_of_wf _ lex3.rel lex3.wf (IncI k0 m) (incMeasure m) (fun s t hi ht => by
    obtain ⟨hc, e⟩ := ht
    subst e
    obtain ⟨k, next⟩ := s
    obtain ⟨hm, hr, hk, hn⟩ := hi
    simp only [incCont, bne_iff_ne, ne_eq] at hc
    dsimp only at hm hr hk hn hc
    have hlt : next < k.analyzed.size := by omega
    unfold incBody
    dsimp only
    obtain ⟨M, L, e, h1, h2, h3⟩ := incMark_spec k k.reasons[k.analyzed[next]!.toNat]! m hm
    rw [e]
    refine ⟨⟨h1, hr, hk, by simp; omega⟩, ?_⟩
    unfold incMeasure
    dsimp only
    have hd : (k.analyzed ++ L.toArray).toList.drop (next + 1) =
        k.analyzed.toList.drop (next + 1) ++ L := by
      simp only [Array.toList_append]
      rw [List.drop_append_of_le_length (by simp; omega)]
    have hd0 : k.analyzed.toList.drop next = k.analyzed[next]! :: k.analyzed.toList.drop (next + 1) := by
      rw [getElem!_pos k.analyzed next hlt]; exact toList_drop_cons k.analyzed hlt
    rw [hd, hd0, List.countP_append, List.countP_append, List.countP_cons, List.countP_cons]
    by_cases hL : 0 < L.countP (inR m)
    · exact lex3_left (by omega)
    · have e1 : countF M m = countF k.marks m := by omega
      rw [e1]
      by_cases hin : inR m k.analyzed[next]! = true
      · simp only [hin, ↓reduceIte]
        exact lex3_mid (by omega)
      · have hin' : m ≤ k.analyzed[next]!.toNat := by simp [inR] at hin; omega
        have hr0 : k.reasons[k.analyzed[next]!.toNat]! = 0 := by
          rw [getElem!_neg k.reasons _ (by omega)]; rfl
        have hz : L.countP (fun x => !inR m x) = 0 := h3 (by
          rw [hr0]; intro j hj
          have e1 : (k.ksize (0 : UInt32).toNat).toNat = (k0.ksize 0).toNat := by
            unfold Kitten.ksize; rw [hk]; rfl
          have e2 : k.klit (0 : UInt32).toNat j = k0.klit 0 j := by
            unfold Kitten.klit; rw [hk]; rfl
          rw [e2]; exact h0 j (by rw [← e1]; exact hj))
        simp only [hin, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Bool.not_false]
        have hL0 : L.countP (inR m) = 0 := by omega
        rw [hz, hL0, Nat.add_zero, Nat.add_zero]
        exact lex3_right (by omega))

/-- The literals of the clause at reference 0 are in range. -/
theorem KSb.clause0 {k : Kitten} {wl : Nat → List Katch} (h : KSb k wl) :
    ∀ j, j < (k.ksize 0).toNat → (k.klit 0 j / 2).toNat < k.size / 2 := by
  intro j hj
  by_cases he : 0 < k.klauses.size
  · have hc : IsClK k 0 := by unfold IsClK IsCl; rw [starts]; simp [he]
    have := h.arena.lit_lt 0 hc j hj
    have := h.lits_le
    have := h.size_even
    rw [toNat_div_two]
    show clit k.klauses 0 j / 2 < k.size / 2
    omega
  · have : (k.ksize 0).toNat = 0 := by
      unfold Kitten.ksize; rw [getElem!_neg _ _ (by omega)]; rfl
    omega

/-- The loop of `inconsistent` ends. -/
theorem KS.accInc {k : Kitten} (h : KS k) (ref : UInt32) :
    Acc (WhileR incCont incBody) (k.incMark ref, 0) := by
  obtain ⟨M, L, e, h1, _, _⟩ := incMark_spec k ref (k.size / 2) h.marks_size
  refine accInc_of (k.incMark ref) (k.size / 2) ?_ _ ⟨?_, ?_, rfl, Nat.zero_le _⟩
  · have := h.clause0; rw [e]; exact this
  · rw [e]; exact h1
  · rw [e]; exact h.reasons_size

end Kitten
end LeanKissat
