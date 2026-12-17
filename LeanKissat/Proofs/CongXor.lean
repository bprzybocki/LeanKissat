import LeanKissat.Proofs.CongPrimE

/-!
# Congruence closure: XOR gate extraction (`extract_xor_gates`)

For every irredundant base clause with `n + 1` unassigned literals whose `2ⁿ` clauses of the same
parity (up to false literals) all exist, the XOR gate is added (`new_xor_gate`). The side clauses
are enumerated by incrementing the sign pattern as a binary number.

* Sign patterns (`Pat`): lists of literals with the variables of the base literals. `inc_lits` is
  the binary increment of the signs (`incL`, `numL_incL`); after `incToParity` the tail of the
  pattern (all signs but the first) is incremented once per side clause (`itp_step`), so the
  `2ⁿ` iterations meet every tail, hence every pattern of the parity of the base clause
  (`Cov`, `cov_all`).
* Then every model gives the base literals odd parity (`xor_true`), which is the semantics of the
  gates `lhs = XOR rhs` of `xbGateLoop` (`gate_sem`).
* Frame: the candidate clauses are live irredundant clauses of the root state, the watch lists hold
  their large watches (`WL`), the marks are set and cleared by `find_large_xor_side_clause`, and
  satisfied clauses become garbage (`EF.garbage`).
-/

namespace LeanKissat
namespace Closure
namespace CXor
open Solver

variable {Φ : (Nat → Bool) → Prop}

/-! ### Sign patterns -/

/-- `inc_lits` on lists: the binary increment of the signs, least significant first. -/
def incL : List Lit → List Lit
  | [] => []
  | x :: r => NOT x :: (if NEGATED x then incL r else r)

/-- The parity of the negated literals. -/
def parL : List Lit → Bool
  | [] => false
  | x :: r => NEGATED x ^^ parL r

/-- The signs as a binary number, least significant first. -/
def numL : List Lit → Nat
  | [] => 0
  | x :: r => (if NEGATED x then 1 else 0) + 2 * numL r

/-- `T` is a sign pattern of `B`: the same variables. -/
def Pat (B T : List Lit) : Prop := List.Forall₂ (fun t b => IDX t = IDX b) T B

theorem foldl_par (l : List Lit) (a : Bool) :
    l.foldl (fun p lit => p != NEGATED lit) a = (a ^^ parL l) := by
  induction l generalizing a with
  | nil => cases a <;> rfl
  | cons x r ih =>
    rw [List.foldl_cons, ih]
    simp only [parL]
    cases a <;> cases NEGATED x <;> cases parL r <;> rfl

theorem parityLits_eq (a : Array Lit) : parityLits a = parL a.toList := by
  unfold parityLits
  rw [← Array.foldl_toList, foldl_par]
  cases parL a.toList <;> rfl

theorem incLoop_toList (n : Nat) (a : Array Lit) (i : Nat) (hn : a.size = n) :
    (incLoop n a i).toList = a.toList.take i ++ incL (a.toList.drop i) := by
  rw [incLoop]
  split
  · rename_i hi
    have hi' : i < a.toList.length := by simp; omega
    have hg : a[i]! = a.toList[i] := by
      rw [getElem!_pos a i (by omega)]; rfl
    dsimp only
    rw [List.drop_eq_getElem_cons hi']
    simp only [incL]
    rw [← hg]
    split
    · rename_i hc
      have hneg : NEGATED a[i]! = true := by
        rw [negated_not] at hc; revert hc; cases NEGATED a[i]! <;> simp
      rw [incLoop_toList n _ (i + 1) (by simp [hn]), Array.toList_set!, List.drop_set,
        ite_eq_left (by omega), List.take_set, List.take_add_one, List.set_append]
      rw [ite_eq_left hneg]
      have hl : (List.take i a.toList).length = i := by simp; omega
      rw [ite_eq_right (by omega), hl, Nat.sub_self]
      rw [List.getElem?_eq_getElem hi']
      simp
    · rename_i hc
      have hneg : NEGATED a[i]! = false := by
        rw [negated_not] at hc; revert hc; cases NEGATED a[i]! <;> simp
      rw [ite_eq_right (by rw [hneg]; decide), Array.toList_set!, List.set_eq_take_append_cons_drop,
        ite_eq_left hi']
  · rename_i hi
    have : a.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [this, List.take_of_length_le (by simp; omega)]
    simp [incL]
termination_by n - i

theorem incLits_toList (a : Array Lit) : (incLits a).toList = incL a.toList := by
  unfold incLits
  rw [incLoop_toList a.size a 0 rfl]
  simp

theorem pat_incL {B T : List Lit} (h : Pat B T) : Pat B (incL T) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hx _ ih =>
    unfold incL
    refine List.Forall₂.cons (by rw [IDX_NOT]; exact hx) ?_
    split
    · exact ih
    · assumption

theorem pat_len {B T : List Lit} (h : Pat B T) : T.length = B.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem numL_lt (l : List Lit) : numL l < 2 ^ l.length := by
  induction l with
  | nil => simp [numL]
  | cons x r ih =>
    simp only [numL, List.length_cons, Nat.pow_succ]
    split <;> omega

theorem numL_incL (l : List Lit) : numL (incL l) = (numL l + 1) % 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons x r ih =>
    simp only [incL, numL, List.length_cons, negated_not]
    cases hx : NEGATED x
    · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
      have := numL_lt r
      rw [Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; omega)]
      omega
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, ih]
      rw [Nat.pow_succ, show 1 + 2 * numL r + 1 = 2 * (numL r + 1) by omega, Nat.mul_comm (2 ^ r.length) 2,
        Nat.mul_mod_mul_left]
      omega

theorem lit_eq {x y : Lit} (hi : IDX x = IDX y) (hn : NEGATED x = NEGATED y) : x = y := by
  rcases (IDX_eq_iff x y).mp hi with e | e
  · exact e
  · rw [e, negated_not] at hn; revert hn; cases NEGATED y <;> simp

theorem pat_eq_of_num {B T1 T2 : List Lit} (h1 : Pat B T1) (h2 : Pat B T2) (hn : numL T1 = numL T2) :
    T1 = T2 := by
  induction h1 generalizing T2 with
  | nil => cases h2; rfl
  | @cons x b r1 Bt hx h1' ih =>
    cases h2 with
    | @cons x2 _ r2 _ hy h2' =>
      simp only [numL] at hn
      have hb : NEGATED x = NEGATED x2 := by
        revert hn; cases NEGATED x <;> cases NEGATED x2 <;> simp <;> omega
      have hr : numL r1 = numL r2 := by
        rw [hb] at hn; omega
      rw [ih h2' hr, lit_eq (hx.trans hy.symm) hb]

theorem pat_unique {b : Lit} {Bt T1 T2 : List Lit} (h1 : Pat (b :: Bt) T1) (h2 : Pat (b :: Bt) T2)
    (hp : parL T1 = parL T2) (hn : numL T1.tail = numL T2.tail) : T1 = T2 := by
  cases h1 with
  | cons hx h1' =>
    cases h2 with
    | cons hy h2' =>
      rename_i x1 r1 x2 r2
      have hr : r1 = r2 := pat_eq_of_num h1' h2' hn
      subst hr
      simp only [parL] at hp
      have hb : NEGATED x1 = NEGATED x2 := by
        revert hp; cases NEGATED x1 <;> cases NEGATED x2 <;> cases parL r1 <;> simp
      rw [lit_eq (hx.trans hy.symm) hb]

/-! ### `incToParity` -/

theorem itp_inv (p : Bool) (P : Array Lit → Prop) (hP : ∀ b, P b → P (incLits b))
    (a : Array Lit) (h : 0 < a.size) (ha : P a) :
    P (incToParity p a h) ∧ parityLits (incToParity p a h) = p := by
  rw [incToParity]
  split
  · exact itp_inv p P hP _ _ (hP a ha)
  · rename_i hp
    refine ⟨ha, ?_⟩
    revert hp; cases parityLits a <;> cases p <;> simp
termination_by parityMeasure p a
decreasing_by exact parityMeasure_lt p a h ‹_›

theorem incL_cons (x : Lit) (r : List Lit) :
    incL (x :: r) = NOT x :: (if NEGATED x then incL r else r) := rfl

/-- `incToParity` on a pattern `z :: q`: the tail is unchanged if no increment carries. -/
theorem itp_tail (p : Bool) (a : Array Lit) (h : 0 < a.size) {z : Lit} {q : List Lit}
    (ha : a.toList = z :: q) :
    (incToParity p a h).toList.tail = if parL (z :: q) = p ∨ NEGATED z = false then q else incL q := by
  rw [incToParity]
  split
  · rename_i hp
    have hp' : parL (z :: q) ≠ p := by
      rw [← ha, ← parityLits_eq]; revert hp; cases parityLits a <;> cases p <;> simp
    have h1 : (incLits a).toList = NOT z :: (if NEGATED z then incL q else q) := by
      rw [incLits_toList, ha]; rfl
    cases hz : NEGATED z
    · -- one increment without carry
      rw [ite_eq_left (Or.inr rfl)]
      rw [hz] at h1
      simp only [Bool.false_eq_true, ite_false] at h1
      rw [incToParity]
      split
      · rename_i hp2
        exfalso
        rw [parityLits_eq, h1] at hp2
        simp only [parL, negated_not, hz] at hp2 hp'
        revert hp2 hp'; cases parL q <;> cases p <;> simp
      · rw [h1]; rfl
    · rw [ite_eq_right (by simp [hp'])]
      rw [hz] at h1
      simp only [ite_true] at h1
      rw [incToParity]
      split
      · rename_i hp2
        have h2 : (incLits (incLits a)).toList = z :: incL q := by
          rw [incLits_toList, h1, incL_cons, negated_not, hz, NOT_NOT]; rfl
        rw [incToParity]
        split
        · rename_i hp3
          exfalso
          rw [parityLits_eq, h2] at hp3
          rw [parityLits_eq, h1] at hp2
          simp only [parL, negated_not, hz] at hp2 hp3
          revert hp2 hp3; cases parL (incL q) <;> cases p <;> simp
        · rw [h2]; rfl
      · rw [h1]; rfl
  · rename_i hp
    have hp' : parL (z :: q) = p := by
      rw [← ha, ← parityLits_eq]; revert hp; cases parityLits a <;> cases p <;> simp
    rw [ite_eq_left (Or.inl hp'), ha]; rfl

/-- After a pattern `x :: r` of parity `p`, `incToParity` of its increment increments the tail. -/
theorem itp_step (p : Bool) (a : Array Lit) (h : 0 < a.size) {x : Lit} {r : List Lit}
    (ha : a.toList = incL (x :: r)) (hp : parL (x :: r) = p) :
    (incToParity p a h).toList.tail = incL r := by
  have h1 : a.toList = NOT x :: (if NEGATED x then incL r else r) := by rw [ha]; rfl
  cases hx : NEGATED x
  · rw [hx] at h1
    simp only [Bool.false_eq_true, ite_false] at h1
    rw [itp_tail p _ h h1, ite_eq_right]
    intro hc
    simp only [parL, negated_not, hx] at hp hc
    subst hp
    revert hc; cases parL r <;> decide
  · rw [hx] at h1
    simp only [ite_true] at h1
    rw [itp_tail p _ h h1, ite_eq_left (Or.inr (by rw [negated_not, hx]; rfl))]

/-! ### Coverage of the patterns -/

/-- The patterns of `B` of parity `p` whose tails have the numbers `numL B.tail + j` (modulo
  `2ⁿ`) for `j < k` are implied. -/
def Cov (Φ : (Nat → Bool) → Prop) (B : List Lit) (p : Bool) (k : Nat) : Prop :=
  ∀ T, Pat B T → parL T = p → (∃ j, j < k ∧ numL T.tail = (numL B.tail + j) % 2 ^ B.tail.length) →
    Implied Φ T

theorem cov_zero (B : List Lit) (p : Bool) : Cov Φ B p 0 := fun _ _ _ ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)

theorem cov_step {B : List Lit} {p : Bool} {k : Nat} (hc : Cov Φ B p k) {y : List Lit} (hy : Pat B y)
    (hyp : parL y = p) (hyn : numL y.tail = (numL B.tail + k) % 2 ^ B.tail.length) (himp : Implied Φ y)
    (hB : B ≠ []) : Cov Φ B p (k + 1) := by
  intro T hT hTp ⟨j, hj, hjn⟩
  by_cases e : j < k
  · exact hc T hT hTp ⟨j, e, hjn⟩
  · have ej : j = k := by omega
    subst ej
    obtain ⟨b, Bt, rfl⟩ : ∃ b Bt, B = b :: Bt := by
      cases B with
      | nil => exact absurd rfl hB
      | cons b Bt => exact ⟨b, Bt, rfl⟩
    rw [pat_unique hT hy (hTp.trans hyp.symm) (hjn.trans hyn.symm)]
    exact himp

theorem pat_tail {B T : List Lit} (h : Pat B T) : Pat B.tail T.tail := by
  cases h with
  | nil => exact List.Forall₂.nil
  | cons _ h' => exact h'

theorem cov_all {B : List Lit} {p : Bool} (hc : Cov Φ B p (2 ^ B.tail.length)) :
    ∀ T, Pat B T → parL T = p → Implied Φ T := by
  intro T hT hTp
  have hM : 0 < 2 ^ B.tail.length := Nat.pos_of_ne_zero (by simp)
  have ha := numL_lt B.tail
  have hb := numL_lt T.tail
  rw [pat_len (pat_tail hT)] at hb
  refine hc T hT hTp ⟨(numL T.tail + 2 ^ B.tail.length - numL B.tail) % 2 ^ B.tail.length, Nat.mod_lt _ hM, ?_⟩
  rw [Nat.add_mod_mod, show numL B.tail + (numL T.tail + 2 ^ B.tail.length - numL B.tail) =
    numL T.tail + 2 ^ B.tail.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

/-! ### The parity of the values -/

theorem pat_iff {B T : List Lit} : Pat B T ↔ T.map IDX = B.map IDX := by
  induction T generalizing B with
  | nil =>
    cases B with
    | nil => exact ⟨fun _ => rfl, fun _ => List.Forall₂.nil⟩
    | cons b Bt => exact ⟨fun h => (by cases h), fun h => (by simp at h)⟩
  | cons x r ih =>
    cases B with
    | nil => exact ⟨fun h => (by cases h), fun h => (by simp at h)⟩
    | cons b Bt =>
      constructor
      · intro h
        cases h with
        | cons hx h' => simp [hx, ih.mp h']
      · intro h
        simp only [List.map_cons, List.cons.injEq] at h
        exact List.Forall₂.cons h.1 (ih.mpr h.2)

theorem litVal_eq (β : Nat → Bool) (x : Lit) : litVal β x = (β (IDX x).toNat ^^ NEGATED x) := rfl

theorem parity_pat (β : Nat → Bool) {B T : List Lit} (h : Pat B T) :
    parity (T.map (litVal β)) = (parity (B.map (litVal β)) ^^ (parL T ^^ parL B)) := by
  induction h with
  | nil => rfl
  | @cons x b r Bt hx _ ih =>
    simp only [List.map_cons, parity, parL]
    rw [ih, litVal_eq, litVal_eq, hx]
    generalize β (IDX b).toNat = v
    cases v <;> cases NEGATED x <;> cases NEGATED b <;> cases parity (List.map (litVal β) Bt) <;>
      cases parL r <;> cases parL Bt <;> rfl

theorem parity_false (β : Nat → Bool) : ∀ (l : List Lit), (∀ x ∈ l, litVal β x = false) →
    parity (l.map (litVal β)) = false
  | [], _ => rfl
  | x :: r, h => by
    simp only [List.map_cons, parity]
    rw [h x List.mem_cons_self, parity_false β r (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

/-- If all patterns of the parity of `B` are implied, the values of `B` have odd parity. -/
theorem xor_true {B : List Lit} (hall : ∀ T, Pat B T → parL T = parL B → Implied Φ T) :
    ∀ β, Φ β → parity (B.map (litVal β)) = true := by
  intro β hβ
  have hT : Pat B (B.map (fun x => if litVal β x then NOT x else x)) := by
    rw [pat_iff, List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp]
    split
    · exact IDX_NOT x
    · rfl
  have hf : ∀ x ∈ B.map (fun x => if litVal β x then NOT x else x), litVal β x = false := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    split
    · rename_i h; rw [litVal_NOT, h]; rfl
    · rename_i h; simpa using h
  by_cases e : parL (B.map (fun x => if litVal β x then NOT x else x)) = parL B
  · obtain ⟨x, hx, hv⟩ := hall _ hT e β hβ
    rw [hf x hx] at hv; cases hv
  · have h1 := parity_pat β hT
    rw [parity_false β _ hf] at h1
    revert h1 e
    cases parity (B.map (litVal β)) <;> cases parL (B.map (fun x => if litVal β x then NOT x else x)) <;>
      cases parL B <;> simp

theorem parity_set_not (β : Nat → Bool) : ∀ (l : List Lit) (q : Nat) (hq : q < l.length),
    parity ((l.set q (NOT l[q])).map (litVal β)) = !parity (l.map (litVal β))
  | [], _, hq => absurd hq (by simp)
  | x :: r, 0, _ => by
    simp only [List.set_cons_zero, List.getElem_cons_zero, List.map_cons, parity, litVal_NOT]
    cases litVal β x <;> cases parity (r.map (litVal β)) <;> rfl
  | x :: r, q + 1, hq => by
    simp only [List.set_cons_succ, List.getElem_cons_succ, List.map_cons, parity]
    rw [parity_set_not β r q (by simpa using hq)]
    cases litVal β x <;> cases parity (r.map (litVal β)) <;> rfl

theorem idx_ne {x y : Lit} (h : IDX x ≠ IDX y) : x ≠ y ∧ x ≠ NOT y := by
  refine ⟨fun e => h (by rw [e]), fun e => h (by rw [e, IDX_NOT])⟩

/-- Removing the literals of the variable of `y` (once in `l`) removes the value of `y`. -/
theorem filter_parity (β : Nat → Bool) : ∀ {l : List Lit}, (l.map IDX).Nodup → ∀ {y lhs : Lit}, y ∈ l →
    IDX lhs = IDX y →
    parity ((l.filter (fun x => x != lhs && x != NOT lhs)).map (litVal β)) =
      (parity (l.map (litVal β)) ^^ litVal β y)
  | [], _, _, _, hy, _ => absurd hy (by simp)
  | x :: r, hnd, y, lhs, hy, hl => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hy with rfl | hy'
    · have hx : (y != lhs && y != NOT lhs) = false := by
        rcases (IDX_eq_iff y lhs).mp hl.symm with e | e
        · rw [e]; simp
        · rw [e]; simp
      have hr : r.filter (fun x => x != lhs && x != NOT lhs) = r := by
        rw [List.filter_eq_self]
        intro z hz
        have hzi : IDX z ≠ IDX lhs := by
          rw [hl]; intro e; exact hnd.1 (List.mem_map.mpr ⟨z, hz, e⟩)
        obtain ⟨e1, e2⟩ := idx_ne hzi
        simp [e1, e2]
      rw [List.filter_cons, hx]
      simp only [Bool.false_eq_true, ite_false, List.map_cons, parity]
      rw [hr]
      cases litVal β y <;> cases parity (r.map (litVal β)) <;> rfl
    · have hxi : IDX x ≠ IDX lhs := by
        rw [hl]; intro e; exact hnd.1 (List.mem_map.mpr ⟨y, hy', e.symm⟩)
      obtain ⟨e1, e2⟩ := idx_ne hxi
      have hx : (x != lhs && x != NOT lhs) = true := by simp [e1, e2]
      rw [List.filter_cons, hx]
      simp only [ite_true, List.map_cons, parity]
      rw [filter_parity β hnd.2 hy' hl]
      cases litVal β x <;> cases litVal β y <;> cases parity (r.map (litVal β)) <;> rfl

theorem nodup_of_map_idx {l : List Lit} (h : (l.map IDX).Nodup) : l.Nodup :=
  List.Pairwise.of_map IDX (fun a b hab e => hab (by rw [e])) h

theorem filter_nodup {l : List Lit} (h : (l.map IDX).Nodup) (f : Lit → Bool) : (l.filter f).Nodup :=
  List.Pairwise.filter f (nodup_of_map_idx h)

/-! ### Literals of the base clause -/

theorem lvl0 {u : Solver} (hR : Root Φ u) {l : Lit} (hl : u.IsTrue l) : u.lvl l = 0 := by
  have := hR.inv.inv.levelOK.trueLe l hl; rw [hR.lvl] at this; simpa using this

/-- A false literal of the root state is root-false. -/
theorem rootTrue_not {u : Solver} (hR : Root Φ u) {x : Lit} (hx : vFalse (u.value x) = true) :
    u.RootTrue (NOT x) := by
  have hF : u.IsFalse x := by
    unfold IsFalse; unfold value at hx; simpa [vFalse, VAL_FALSE] using hx
  have hT : u.IsTrue (NOT x) := (hR.inv.inv.core.valCons (NOT x)).1.mpr (by rw [NOT_NOT]; exact hF)
  exact ⟨hT, lvl0 hR hT⟩

theorem value_zero_of {u : Solver} (hc : u.Core) {x : Lit} (h1 : vFalse (u.value x) = false)
    (h2 : vTrue (u.value x) = false) : u.value x = 0 := by
  unfold value at *
  rcases hc.domain x.toNat with e | e | e <;> rw [e] at h1 h2
  · exact e
  · simp [vTrue, VAL_TRUE] at h2
  · simp [vFalse, VAL_FALSE] at h1

/-- An unassigned literal of a live clause is a closure literal. -/
theorem litE_of_live {u : Solver} (hS : SearchInv Φ u) {d : Ref} (hd : u.LiveRef d) {x : Lit}
    (hx : x ∈ u.clauseL d) (h0 : u.value x = 0) : LitE u x := by
  have hv : u.ValidLit x := (hS.inv.ws.live d hd).2.2.2.2.2.2 x hx
  refine ⟨hv, h0, ?_⟩
  have hN := hS.act.db (u.clauseL d) (Or.inl ⟨d, hd, rfl⟩) x hx hv
  have hun : ¬ u.IsTrue x ∧ ¬ u.IsFalse x := by
    unfold IsTrue IsFalse; unfold value at h0; rw [h0]; exact ⟨by decide, by decide⟩
  have hA := asgF_of_unassigned hS.inv.core hun
  unfold nvF at hN; rw [hA] at hN
  cases e : actF u.flags (IDX x).toNat
  · rw [e] at hN; simp at hN
  · rfl

theorem litE_not {u : Solver} (hc : u.Core) {x : Lit} (h : LitE u x) : LitE u (NOT x) := by
  refine ⟨validLit_not h.valid, ?_, by rw [IDX_NOT]; exact h.act⟩
  have := unassigned_of_value hc h.unas false
  simp only [Bool.false_eq_true, ite_false] at this
  exact (value_zero hc _).mpr this

/-- The literals of a clause without duplicates and complementary pairs have distinct variables. -/
theorem nodup_idx : ∀ {l : List Lit}, l.Nodup → NoTaut l → (l.map IDX).Nodup
  | [], _, _ => List.nodup_nil
  | x :: r, hnd, ht => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_idx hnd.2 (fun y hy hn => ht y (List.mem_cons_of_mem _ hy)
      (List.mem_cons_of_mem _ hn))⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hm
    rcases (IDX_eq_iff y x).mp e with rfl | rfl
    · exact hnd.1 hy
    · exact ht x List.mem_cons_self (List.mem_cons_of_mem _ hy)

/-- A clause whose literals of a live irredundant clause are in `L` or false is implied. -/
theorem implied_of_cover {u t : Solver} (hR : Root Φ u) (hf : EF u t) {d : Ref}
    (hd : d ∈ u.arena.chain 0 u.arena.sizeWards) (hr : u.arena.redundant d = false)
    (hg : t.arena.garbage d = false) {L : List Lit}
    (hall : ∀ j, j < (t.arena.size d).toNat → vFalse (t.value (t.arena.lit d j)) = true ∨ t.arena.lit d j ∈ L) :
    Implied Φ L := by
  have hl := hR.inv.inv.layout
  obtain ⟨-, -, hlits⟩ := hf.gset.size hl hd
  obtain ⟨hsz, -, -⟩ := hf.gset.size hl hd
  have hgu : u.arena.garbage d = false := by
    cases e : u.arena.garbage d
    · rfl
    · have := (hf.gset.flags hd).2.2 e; rw [hg] at this; exact absurd this (by simp)
  have hirr : u.InIrrDB (u.clauseL d) := Or.inl ⟨d, ⟨hd, hgu⟩, hr, rfl⟩
  apply Sub.implied hR.inv.inv
  refine Or.inr ⟨u.clauseL d, hirr, fun x hx => ?_⟩
  have hx' : x ∈ t.arena.litsL d := by rw [hlits]; exact hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx'
  rw [List.mem_range] at hj
  rcases hall j hj with h | h
  · right; apply rootTrue_not hR; rw [← stripE_value hf.st]; exact h
  · left; exact h

/-! ### The watch lists during XOR extraction -/

/-- The large words of the watch lists are watches of live irredundant clauses of `u`. -/
def WL (u s : Solver) : Prop :=
  ∀ (l : Lit) (w : UInt32), w ∈ (s.watchesOf l).data.toList → watchIsBinary w = false →
    watchRef w ∈ u.arena.chain 0 u.arena.sizeWards ∧ u.arena.redundant (watchRef w) = false

/-- The invariant of the XOR extraction loops. -/
structure XI (Φ : (Nat → Bool) → Prop) (u : Solver) (c : Closure) (s : Solver) : Prop where
  ec : EC Φ u c s
  marks : MarksClean s
  ana : s.analyzed.size = 0
  msz : s.marks.size = u.marks.size
  wl : WL u s

/-- `XI` or a refutation. -/
def XO (Φ : (Nat → Bool) → Prop) (u : Solver) (c : Closure) (s : Solver) : Prop :=
  (s.inconsistent = true → (¬ ∃ β, Φ β) ∧ s.level = 0 ∧ s.terminationFlagged = false) ∧
  (s.inconsistent = false → XI Φ u c s)

/-- The frame of the extraction steps: the solver fields of `XI` that are kept. -/
structure SF (u s t : Solver) : Prop where
  fr : EF u t
  watches : t.watches = s.watches
  marks : t.marks = s.marks
  ana : t.analyzed = s.analyzed
  watching : t.watching = s.watching

theorem SF.refl {u s : Solver} (h : EF u s) : SF u s s := ⟨h, rfl, rfl, rfl, rfl⟩

theorem SF.trans {u s t w : Solver} (h1 : SF u s t) (h2 : SF u t w) : SF u s w :=
  ⟨h2.fr, h2.watches.trans h1.watches, h2.marks.trans h1.marks, h2.ana.trans h1.ana,
    h2.watching.trans h1.watching⟩

theorem ecFrame {u s t : Solver} {c : Closure} (h : EC Φ u c s) (hf : EF u t) (hw : t.watches = s.watches)
    (hwt : t.watching = s.watching) : EC Φ u c t :=
  { h with
    fr := hf
    wsz := by rw [hw]; exact h.wsz
    whigh := by rw [hw]; exact h.whigh
    watching := by rw [hwt]; exact h.watching }

theorem XI.sf {u s t : Solver} {c : Closure} (h : XI Φ u c s) (hs : SF u s t) : XI Φ u c t := by
  have hv : t.vars = s.vars := by rw [stripE_vars hs.fr.st, stripE_vars h.ec.fr.st]
  refine ⟨ecFrame h.ec hs.fr hs.watches hs.watching, ?_, by rw [hs.ana]; exact h.ana,
    by rw [hs.marks]; exact h.msz, ?_⟩
  · unfold MarksClean; rw [hs.marks, hv]; exact h.marks
  · intro l w hw; unfold watchesOf at hw; rw [hs.watches] at hw; exact h.wl l w hw

theorem XI.xo {u s : Solver} {c : Closure} (h : XI Φ u c s) : XO Φ u c s :=
  ⟨fun e => (by rw [h.ec.inc] at e; cases e), fun _ => h⟩

theorem ecSetLits {u s : Solver} {c : Closure} (h : EC Φ u c s) (g : Array Lit) :
    EC Φ u { c with lits := g } s :=
  { h with ci := ⟨h.ci.rsize, h.ci.repr, h.ci.tab, h.ci.gates⟩ }

theorem ecSetLarge {u s : Solver} {c : Closure} (h : EC Φ u c s) (g : Array Nat) :
    EC Φ u { c with largecount := g } s :=
  { h with ci := ⟨h.ci.rsize, h.ci.repr, h.ci.tab, h.ci.gates⟩ }

theorem XI.setLits {u s : Solver} {c : Closure} (h : XI Φ u c s) (g : Array Lit) :
    XI Φ u { c with lits := g } s := { h with ec := ecSetLits h.ec g }

/-- `mark_clause_as_garbage` on an irredundant clause only changes the arena, flags and stats. -/
theorem mcg_fields (s : Solver) (d : Ref) (hr : s.arena.redundant d = false) :
    (s.markClauseAsGarbage d).watches = s.watches ∧ (s.markClauseAsGarbage d).marks = s.marks ∧
      (s.markClauseAsGarbage d).analyzed = s.analyzed ∧ (s.markClauseAsGarbage d).watching = s.watching := by
  have e := markClauseAsGarbage_irr_strip s d hr
  generalize s.markClauseAsGarbage d = M at e ⊢
  have e1 := congrArg Solver.watches e
  have e2 := congrArg Solver.marks e
  have e3 := congrArg Solver.analyzed e
  have e4 := congrArg Solver.watching e
  exact ⟨e1, e2, e3, e4⟩

/-- Marking a satisfied candidate clause as garbage. -/
theorem SF.mcg {u s t : Solver} (hR : Root Φ u) (h : SF u s t) {d : Ref}
    (hd : d ∈ u.arena.chain 0 u.arena.sizeWards) (hr : u.arena.redundant d = false)
    (hg : t.arena.garbage d = false) {i : Nat} (hi : i < (t.arena.size d).toNat)
    (ht : vTrue (t.value (t.arena.lit d i)) = true) : SF u s (t.markClauseAsGarbage d) := by
  have hrt : t.arena.redundant d = false := by
    rw [(h.fr.gset.flags hd).1]; exact hr
  obtain ⟨e1, e2, e3, e4⟩ := mcg_fields t d hrt
  exact h.trans ⟨h.fr.garbage hR.inv.inv.layout hd hg hrt hi ht, e1, e2, e3, e4⟩

/-- Candidate clauses: live irredundant clauses of `u`. -/
def Cand (u : Solver) (cands : Array Ref) : Prop :=
  ∀ d ∈ cands.toList, d ∈ u.arena.chain 0 u.arena.sizeWards ∧ u.arena.garbage d = false ∧
    u.arena.redundant d = false

/-! ### `init_xor_gate_extraction` -/

theorem xorSize_sat (s : Solver) (a : Arena) (d : Ref) (sl : Nat) (i n size : Nat)
    (h : xorSize s a d sl i n size = some none) : ∃ j, j < n ∧ vTrue (s.value (a.lit d j)) = true := by
  rw [xorSize] at h
  split at h
  · rename_i hi
    dsimp only at h
    split at h
    · exact xorSize_sat s a d sl _ n _ h
    · split at h
      · exact ⟨i, hi, ‹_›⟩
      · split at h
        · cases h
        · exact xorSize_sat s a d sl _ n _ h
  · cases h
termination_by n - i

theorem cand_push {u s : Solver} (hf : EF u s) {cands : Array Ref} (hc : Cand u cands) {d : Ref}
    (hd : d ∈ u.arena.chain 0 u.arena.sizeWards) (hg : s.arena.garbage d = false)
    (hr : s.arena.redundant d = false) : Cand u (cands.push d) := by
  intro x hx
  rw [Array.toList_push, List.mem_append] at hx
  rcases hx with hx | hx
  · exact hc x hx
  · rw [List.mem_singleton] at hx
    subst hx
    refine ⟨hd, ?_, by rw [← (hf.gset.flags hd).1]; exact hr⟩
    cases e : u.arena.garbage x
    · rfl
    · have := (hf.gset.flags hd).2.2 e; rw [hg] at this; exact absurd this (by simp)

theorem xorCount_spec {u v : Solver} (hR : Root Φ u) (last : Ref) (sl : Nat) :
    ∀ (ds : List Ref) (s : Solver) (counts : Array Nat) (cands : Array Ref),
    (∀ d ∈ ds, d ∈ u.arena.chain 0 u.arena.sizeWards) → SF u v s → Cand u cands →
    SF u v (xorCount last sl ds s counts cands).1 ∧ Cand u (xorCount last sl ds s counts cands).2.2
  | [], _, _, _, _, hs, hc => ⟨hs, hc⟩
  | d :: ds, s, counts, cands, hds, hs, hc => by
    have hd := hds d List.mem_cons_self
    have hds' : ∀ d' ∈ ds, d' ∈ u.arena.chain 0 u.arena.sizeWards :=
      fun d' h => hds d' (List.mem_cons_of_mem _ h)
    rw [xorCount]; dsimp only
    split
    · exact xorCount_spec hR last sl ds s counts cands hds' hs hc
    · rename_i hg
      have hgd : s.arena.garbage d = false := by simpa using hg
      split
      · exact ⟨hs, hc⟩
      · split
        · exact xorCount_spec hR last sl ds s counts cands hds' hs hc
        · rename_i hred
          have hrd : s.arena.redundant d = false := by simpa using hred
          have hru : u.arena.redundant d = false := by rw [← (hs.fr.gset.flags hd).1]; exact hrd
          split
          · rename_i hx
            obtain ⟨j, hj, ht⟩ := xorSize_sat _ _ _ _ _ _ _ hx
            exact xorCount_spec hR last sl ds _ counts cands hds' (hs.mcg hR hd hru hgd hj ht) hc
          · exact xorCount_spec hR last sl ds s counts cands hds' hs hc
          · split
            · exact xorCount_spec hR last sl ds s counts cands hds' hs hc
            · exact xorCount_spec hR last sl ds s _ _ hds' hs (cand_push hs.fr hc hd hgd hrd)

theorem cand_get {cands : Array Ref} {i : Nat} (hi : i < cands.size) :
    cands[i]! ∈ cands.toList := by
  rw [getElem!_pos cands i hi]; exact Array.getElem_mem_toList hi

theorem xorRound_cand {u : Solver} (s : Solver) (counts : Array Nat) (cands : Array Ref) (i : Nat)
    (kept : Array Ref) (nc : Array Nat) (rem : Nat) (hc : Cand u cands) (hk : Cand u kept) :
    Cand u (xorRound s counts cands i kept nc rem).1 := by
  rw [xorRound]
  split
  · rename_i hi
    dsimp only
    split
    · exact xorRound_cand s counts cands (i + 1) kept _ _ hc hk
    · apply xorRound_cand s counts cands (i + 1) _ _ rem hc
      intro x hx
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hk x hx
      · exact hc _ (cand_get hi)
  · exact hk
termination_by cands.size - i

theorem xorRounds_cand {u : Solver} (s : Solver) (lits rounds round : Nat) (counts : Array Nat)
    (cands : Array Ref) (hc : Cand u cands) : Cand u (xorRounds s lits rounds round counts cands).2 := by
  rw [xorRounds]
  split
  · have hc' : Cand u (xorRound s counts cands 0 #[] (Array.replicate lits 0) 0).1 :=
      xorRound_cand s counts cands 0 #[] _ 0 hc (fun x hx => by simp at hx)
    generalize xorRound s counts cands 0 #[] (Array.replicate lits 0) 0 = r at hc' ⊢
    obtain ⟨k1, k2, k3⟩ := r
    dsimp only
    split
    · exact hc'
    · exact xorRounds_cand s lits rounds (round + 1) k2 k1 hc'
  · exact hc
termination_by rounds + 1 - round

/-- The occurrence of `ref` pushed on the list of its literal `i`. -/
def cwStep (a : Arena) (ref : Ref) (W : Array WVec) (i : Nat) : Array WVec :=
  W.modify (a.lit ref i).toNat (·.push (largeWatch ref))

theorem connectClause_eq (s : Solver) (ref : Ref) :
    s.connectClause ref =
      { s with watches := (List.range (s.arena.size ref).toNat).foldl (cwStep s.arena ref) s.watches } := by
  have H := forIn_range_all (β := Solver)
    (fun j t => t = { s with watches := (List.range j).foldl (cwStep s.arena ref) s.watches })
    (s.arena.size ref).toNat (fun i u => ForInStep.yield (u.connectLiteral (u.arena.lit ref i) ref))
    (fun j t _ ht => ⟨_, rfl, by rw [ht, List.range_succ, List.foldl_append]; rfl⟩) s rfl
  unfold connectClause
  exact H

theorem modify_get (W : Array WVec) (j l : Nat) (f : WVec → WVec) :
    (W.modify j f)[l]! = if j = l ∧ j < W.size then f W[l]! else W[l]! := by
  by_cases hl : l < W.size
  · rw [getElem!_pos (W.modify j f) l (by simpa using hl), Array.getElem_modify, getElem!_pos W l hl]
    by_cases e : j = l
    · subst e; simp [hl]
    · simp [e]
  · rw [getElem!_neg _ l (by simpa using hl), getElem!_neg W l hl]
    have : ¬ (j = l ∧ j < W.size) := fun ⟨e, h⟩ => hl (e ▸ h)
    simp [this]

theorem cw_fold (a : Arena) (ref : Ref) (N : Nat) : ∀ (L : List Nat) (W : Array WVec),
    (∀ i ∈ L, (a.lit ref i).toNat < N) →
    (L.foldl (cwStep a ref) W).size = W.size ∧ (∀ l, N ≤ l → (L.foldl (cwStep a ref) W)[l]! = W[l]!) ∧
    ∀ (l : Nat) (w : UInt32), w ∈ ((L.foldl (cwStep a ref) W)[l]!).data.toList →
      w ∈ (W[l]!).data.toList ∨ w = largeWatch ref
  | [], W, _ => ⟨rfl, fun _ _ => rfl, fun _ _ h => Or.inl h⟩
  | i :: L, W, hL => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := cw_fold a ref N L (cwStep a ref W i) (fun j hj => hL j (List.mem_cons_of_mem _ hj))
    have hi := hL i List.mem_cons_self
    refine ⟨by rw [h1]; exact Array.size_modify, fun l hl => ?_, fun l w hw => ?_⟩
    · rw [h2 l hl]; unfold cwStep; rw [modify_get, ite_eq_right (fun h => by omega)]
    · rcases h3 l w hw with h | h
      · unfold cwStep at h; rw [modify_get] at h
        split at h
        · simp only [WVec.push, Array.toList_push, List.mem_append, List.mem_singleton] at h
          exact h
        · exact Or.inl h
      · exact Or.inr h

/-- The solver during the connection of the candidates. -/
structure CF (u v s : Solver) : Prop where
  fr : EF u s
  marks : s.marks = v.marks
  ana : s.analyzed = v.analyzed
  watching : s.watching = v.watching
  wsz : s.watches.size = u.watches.size
  whigh : ∀ l, 2 * u.vars.toNat ≤ l → s.watches[l]! = u.watches[l]!
  wl : WL u s

theorem connect_cf {u v s : Solver} (hR : Root Φ u) (h : CF u v s) {d : Ref}
    (hd : d ∈ u.arena.chain 0 u.arena.sizeWards) (hg : u.arena.garbage d = false)
    (hr : u.arena.redundant d = false) : CF u v (s.connectClause d) := by
  have hl := hR.inv.inv.layout
  obtain ⟨hsz, -, hlits⟩ := h.fr.gset.size hl hd
  have hlt : ∀ i ∈ List.range (s.arena.size d).toNat, (s.arena.lit d i).toNat < 2 * u.vars.toNat := by
    intro i hi
    rw [List.mem_range] at hi
    have hm : s.arena.lit d i ∈ u.clauseL d := by
      show s.arena.lit d i ∈ u.arena.litsL d
      rw [← hlits]; exact lit_mem_litsL _ _ _ hi
    exact validLit_lt ((hR.inv.inv.ws.live d ⟨hd, hg⟩).2.2.2.2.2.2 _ hm)
  obtain ⟨f1, f2, f3⟩ := cw_fold s.arena d (2 * u.vars.toNat) _ s.watches hlt
  rw [connectClause_eq]
  refine ⟨h.fr.of_strip rfl rfl rfl rfl, h.marks, h.ana, h.watching, by rw [← h.wsz]; exact f1,
    fun l hl' => by rw [← h.whigh l hl']; exact f2 l hl', fun l w hw hb => ?_⟩
  rcases f3 l.toNat w hw with h' | rfl
  · exact h.wl l w h' hb
  · rw [watchRef_largeWatch d (ref_lt_of_mem hl hd)]; exact ⟨hd, hr⟩

theorem connect_fold {u v : Solver} (hR : Root Φ u) : ∀ (L : List Ref) (s : Solver),
    (∀ d ∈ L, d ∈ u.arena.chain 0 u.arena.sizeWards ∧ u.arena.garbage d = false ∧
      u.arena.redundant d = false) → CF u v s → CF u v (L.foldl (fun s d => s.connectClause d) s)
  | [], _, _, h => h
  | d :: L, s, hL, h => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := hL d List.mem_cons_self
    exact connect_fold hR L _ (fun d' hd' => hL d' (List.mem_cons_of_mem _ hd')) (connect_cf hR h h1 h2 h3)

theorem parse_nil {L : List UInt32} (hw : WordsOK L) (hp : parseWatches L = []) : L = [] := by
  match L, hw, hp with
  | [], _, _ => rfl
  | w :: rest, hw, hp =>
    unfold parseWatches at hp
    unfold WordsOK at hw
    split at hp
    · cases hp
    · rename_i hb
      rw [ite_eq_right hb] at hw
      split at hp
      · cases hp
      · exact absurd hw (by simp_all)

/-- The watch lists at the start of the XOR extraction are empty. -/
theorem wl_init {u v : Solver} {c : Closure} (h : EI Φ u c v) : WL u v := by
  intro l w hw _
  exfalso
  have hnil : (v.watchesOf l).data.toList = [] := by
    by_cases hl : l.toNat < 2 * u.vars.toNat
    · have := h.wlow l.toNat hl
      exact List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact this)
    · have e : v.watchesOf l = u.watchesOf l := h.whigh l.toNat (by omega)
      rw [e]
      exact parse_nil (h.root.inv.inv.ws.words l) (h.root.inv.inv.ws.high l (by omega))
  rw [hnil] at hw
  exact List.not_mem_nil hw

theorem cf_init {u v : Solver} {c : Closure} (h : EI Φ u c v) : CF u v v :=
  ⟨h.fr, rfl, rfl, rfl, h.wsz, h.whigh, wl_init h⟩

theorem CF.of_sf {u v s : Solver} (h0 : CF u v v) (hs : SF u v s) : CF u v s :=
  ⟨hs.fr, hs.marks, hs.ana, hs.watching, by rw [hs.watches]; exact h0.wsz,
    by rw [hs.watches]; exact h0.whigh,
    fun l w hw => h0.wl l w (by unfold watchesOf at hw ⊢; rw [hs.watches] at hw; exact hw)⟩

theorem xi_of_cf {u v s : Solver} {c c' : Closure} (h : EI Φ u c v) (hs : CF u v s) (hc : EC Φ u c' v) :
    XI Φ u c' s := by
  have hv : s.vars = v.vars := by rw [stripE_vars hs.fr.st, stripE_vars h.fr.st]
  refine ⟨{ hc with
      fr := hs.fr
      wsz := hs.wsz
      whigh := hs.whigh
      watching := by rw [hs.watching]; exact h.watching }, ?_, by rw [hs.ana]; exact h.ana,
    by rw [hs.marks]; exact h.msz, hs.wl⟩
  unfold MarksClean; rw [hs.marks, hv]; exact h.marks

theorem init_spec {u v : Solver} {c : Closure} (h : EI Φ u c v) :
    XI Φ u (c.initXorGateExtraction v).2.1 (c.initXorGateExtraction v).2.2 ∧
      Cand u (c.initXorGateExtraction v).1 := by
  have hR := h.root
  have hl := hR.inv.inv.layout
  have hds : ∀ d ∈ (v.arena.clauseRefsFrom 0).toList, d ∈ u.arena.chain 0 u.arena.sizeWards := by
    intro d hd
    rw [Arena.clauseRefsFrom_eq0 (h.fr.gset.layout hl)] at hd
    rw [← h.fr.gset.chain hl]; simpa using hd
  have hX := xorCount_spec (v := v) hR v.lastIrredundant (v.options.congruencexorarity + 1)
    (v.arena.clauseRefsFrom 0).toList v (Array.replicate (2 * v.vars.toNat) 0) #[] hds (SF.refl h.fr)
    (fun x hx => by simp at hx)
  unfold initXorGateExtraction
  dsimp only
  generalize xorCount v.lastIrredundant (v.options.congruencexorarity + 1) (v.arena.clauseRefsFrom 0).toList v
    (Array.replicate (2 * v.vars.toNat) 0) #[] = X at hX ⊢
  obtain ⟨s1, cs1, cd1⟩ := X
  dsimp only
  have hY := xorRounds_cand (u := u) s1 (2 * v.vars.toNat) s1.options.congruencexorcounts 1 cs1 cd1 hX.2
  generalize xorRounds s1 (2 * v.vars.toNat) s1.options.congruencexorcounts 1 cs1 cd1 = Y at hY ⊢
  obtain ⟨cs2, cd2⟩ := Y
  dsimp only
  have hcf := connect_fold hR cd2.toList s1 hY ((cf_init h).of_sf hX.1)
  rw [Array.foldl_toList] at hcf
  exact ⟨xi_of_cf h hcf (ecSetLarge h.toEC cs2), hY⟩

/-! ### `find_large_xor_side_clause` -/

theorem scan_none (s : Solver) (M : ByteArray) (a : Arena) (d : Ref) (i n : Nat)
    (h : xorSideScan s M a d i n = none) : ∃ j, j < n ∧ vTrue (s.value (a.lit d j)) = true := by
  rw [xorSideScan] at h
  split at h
  · rename_i hi
    dsimp only at h
    split at h
    · exact scan_none s M a d (i + 1) n h
    · split at h
      · exact ⟨i, hi, ‹_›⟩
      · split at h
        · exact scan_none s M a d (i + 1) n h
        · cases h
  · cases h
termination_by n - i

theorem scan_true (s : Solver) (M : ByteArray) (a : Arena) (d : Ref) (i n : Nat)
    (h : xorSideScan s M a d i n = some true) :
    ∀ j, i ≤ j → j < n → vFalse (s.value (a.lit d j)) = true ∨ M.get! (a.lit d j).toNat ≠ 0 := by
  rw [xorSideScan] at h
  split at h
  · rename_i hi
    dsimp only at h
    split at h
    · rename_i hf
      intro j hj1 hj2
      by_cases e : j = i
      · subst e; exact Or.inl hf
      · exact scan_true s M a d (i + 1) n h j (by omega) hj2
    · split at h
      · cases h
      · split at h
        · rename_i hm
          intro j hj1 hj2
          by_cases e : j = i
          · subst e; right; simpa using hm
          · exact scan_true s M a d (i + 1) n h j (by omega) hj2
        · cases h
  · intro j hj1 hj2; omega
termination_by n - i

theorem sideLoop_spec {u s0 : Solver} (hR : Root Φ u) (ws : WVec) (sz : Nat) (M : ByteArray)
    (hws : ∀ w ∈ ws.data.toList, watchIsBinary w = false →
      watchRef w ∈ u.arena.chain 0 u.arena.sizeWards ∧ u.arena.redundant (watchRef w) = false)
    (p : Nat) (s : Solver) (hs : SF u s0 s) :
    SF u s0 (xorSideLoop ws sz M p s).2 ∧ ∀ d, (xorSideLoop ws sz M p s).1 = some d →
      d ∈ u.arena.chain 0 u.arena.sizeWards ∧ u.arena.redundant d = false ∧
      (xorSideLoop ws sz M p s).2.arena.garbage d = false ∧
      ∀ j, j < ((xorSideLoop ws sz M p s).2.arena.size d).toNat →
        vFalse ((xorSideLoop ws sz M p s).2.value ((xorSideLoop ws sz M p s).2.arena.lit d j)) = true ∨
        M.get! ((xorSideLoop ws sz M p s).2.arena.lit d j).toNat ≠ 0 := by
  rw [xorSideLoop]
  split
  · rename_i hp
    dsimp only
    have hw : ws.get! p ∈ ws.data.toList := by
      show ws.data[p]! ∈ ws.data.toList
      rw [getElem!_pos ws.data p hp]; exact Array.getElem_mem_toList hp
    split
    · exact ⟨hs, fun d hd => by cases hd⟩
    · rename_i hb
      have hb' : watchIsBinary (ws.get! p) = false := by simpa using hb
      obtain ⟨hd, hr⟩ := hws _ hw hb'
      split
      · exact sideLoop_spec hR ws sz M hws (p + 1) s hs
      · rename_i hg
        have hg' : s.arena.garbage (watchRef (ws.get! p)) = false := by simpa using hg
        split
        · exact sideLoop_spec hR ws sz M hws (p + 1) s hs
        · split
          · rename_i hsc
            obtain ⟨j, hj, ht⟩ := scan_none _ _ _ _ _ _ hsc
            exact sideLoop_spec hR ws sz M hws (p + 1) _ (hs.mcg hR hd hr hg' hj ht)
          · rename_i hsc
            refine ⟨hs, fun d hd' => ?_⟩
            cases hd'
            exact ⟨hd, hr, hg', fun j hj => scan_true _ _ _ _ _ _ hsc j (Nat.zero_le _) hj⟩
          · exact sideLoop_spec hR ws sz M hws (p + 1) s hs
  · exact ⟨hs, fun d hd => by cases hd⟩
termination_by ws.size - p

theorem fold_fst {α β : Type} (f : ByteArray × α → β → ByteArray × α) (g : ByteArray → β → ByteArray)
    (hf : ∀ acc b, (f acc b).1 = g acc.1 b) :
    ∀ (L : List β) (acc : ByteArray × α), (L.foldl f acc).1 = L.foldl g acc.1
  | [], _ => rfl
  | b :: L, acc => by rw [List.foldl_cons, List.foldl_cons, fold_fst f g hf L, hf]

theorem set1_fold : ∀ (L : List Lit) (M : ByteArray) (P : List Lit), (∀ x ∈ L, x ∈ P) →
    (∀ j, M.get! j = 0 ∨ (j < M.size ∧ ∃ x ∈ P, x.toNat = j)) →
    (L.foldl (fun m lit => m.set! lit.toNat 1) M).size = M.size ∧
    ∀ j, (L.foldl (fun m lit => m.set! lit.toNat 1) M).get! j = 0 ∨ (j < M.size ∧ ∃ x ∈ P, x.toNat = j)
  | [], _, _, _, hM => ⟨rfl, hM⟩
  | x :: L, M, P, hL, hM => by
    rw [List.foldl_cons]
    have hs : (M.set! x.toNat 1).size = M.size := ByteArray.size_set! _ _ _
    obtain ⟨h1, h2⟩ := set1_fold L (M.set! x.toNat 1) P (fun y hy => hL y (List.mem_cons_of_mem _ hy)) (by
      intro j
      rw [ByteArray.get!_set!, hs]
      split
      · rename_i hc; exact Or.inr ⟨hc.1 ▸ hc.2, x, hL x List.mem_cons_self, hc.1⟩
      · exact hM j)
    rw [hs] at h1 h2
    exact ⟨h1, h2⟩

theorem set0_fold : ∀ (L : List Lit) (M : ByteArray),
    (∀ j, M.get! j = 0 ∨ (j < M.size ∧ ∃ x ∈ L, x.toNat = j)) →
    (L.foldl (fun m lit => m.set! lit.toNat 0) M).size = M.size ∧
      ∀ j, (L.foldl (fun m lit => m.set! lit.toNat 0) M).get! j = 0
  | [], _, hM => ⟨rfl, fun j => by
      rcases hM j with h | ⟨_, x, hx, _⟩
      · exact h
      · exact absurd hx (List.not_mem_nil)⟩
  | x :: L, M, hM => by
    rw [List.foldl_cons]
    have hs : (M.set! x.toNat 0).size = M.size := ByteArray.size_set! _ _ _
    obtain ⟨h1, h2⟩ := set0_fold L (M.set! x.toNat 0) (by
      intro j
      rw [ByteArray.get!_set!, hs]
      split
      · exact Or.inl rfl
      · rename_i hc
        rcases hM j with h | ⟨hj, y, hy, e⟩
        · exact Or.inl h
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd ⟨e, e ▸ hj⟩ hc
          · exact Or.inr ⟨hj, y, hy', e⟩)
    rw [hs] at h1
    exact ⟨h1, h2⟩

theorem find_eq (c : Closure) (s : Solver) (L : Array Lit) (F : ByteArray × Lit × Nat)
    (hF : L.foldl (fun (acc : ByteArray × Lit × Nat) lit =>
      let (marks, least, count) := acc
      let marks := marks.set! lit.toNat 1
      let k := c.largecount[lit.toNat]!
      if k >= count then (marks, least, count) else (marks, lit, k)) (s.marks, INVALID_LIT, UINT_MAX.toNat) = F)
    (R : Option Ref × Solver)
    (hR : xorSideLoop (s.watchesOf F.2.1) L.size F.1 0 { s with marks := .empty } = R) :
    c.findLargeXorSideClause s L = (R.1, { R.2 with marks := L.foldl (fun m lit => m.set! lit.toNat 0) F.1 }) := by
  subst hF hR; rfl

theorem find_eq' (c : Closure) (s : Solver) (L : Array Lit) :
    ∃ F : ByteArray × Lit × Nat, F.1 = L.toList.foldl (fun m lit => m.set! lit.toNat 1) s.marks ∧
      c.findLargeXorSideClause s L =
        ((xorSideLoop (s.watchesOf F.2.1) L.size F.1 0 { s with marks := .empty }).1,
          { (xorSideLoop (s.watchesOf F.2.1) L.size F.1 0 { s with marks := .empty }).2 with
            marks := L.foldl (fun m lit => m.set! lit.toNat 0) F.1 }) := by
  refine ⟨_, ?_, find_eq c s L _ rfl _ rfl⟩
  rw [← Array.foldl_toList]
  apply fold_fst
  intro acc b
  obtain ⟨m, l, k⟩ := acc
  dsimp only
  split <;> rfl

theorem find_spec {u s : Solver} {c : Closure} (h : XI Φ u c s) (L : Array Lit) :
    XI Φ u c (c.findLargeXorSideClause s L).2 ∧
      ∀ d, (c.findLargeXorSideClause s L).1 = some d → Implied Φ L.toList := by
  have hR := h.ec.root
  obtain ⟨F, hF1, heq⟩ := find_eq' c s L
  rw [heq]
  obtain ⟨hs1, hg1⟩ := set1_fold L.toList s.marks L.toList (fun x hx => hx) (fun j => Or.inl (h.marks.1 j))
  rw [← hF1] at hs1 hg1
  have hsf0 : SF u { s with marks := .empty } { s with marks := .empty } :=
    SF.refl (h.ec.fr.of_strip rfl rfl rfl rfl)
  obtain ⟨hsf, hfound⟩ := sideLoop_spec hR (s.watchesOf F.2.1) L.size F.1
    (fun w hw hb => h.wl F.2.1 w hw hb) 0 _ hsf0
  generalize xorSideLoop (s.watchesOf F.2.1) L.size F.1 0 { s with marks := .empty } = R at hsf hfound ⊢
  obtain ⟨hs2, hg2⟩ := set0_fold L.toList F.1 (by rw [hs1]; exact hg1)
  rw [Array.foldl_toList] at hs2 hg2
  have hv : s.vars = u.vars := stripE_vars h.ec.fr.st
  have hv2 : R.2.vars = u.vars := stripE_vars hsf.fr.st
  refine ⟨⟨ecFrame h.ec (hsf.fr.of_strip rfl rfl rfl rfl) hsf.watches hsf.watching, ⟨hg2, ?_⟩,
    by show R.2.analyzed.size = 0; rw [hsf.ana]; exact h.ana, ?_, ?_⟩, ?_⟩
  · show 2 * R.2.vars.toNat ≤ (L.foldl (fun m lit => m.set! lit.toNat 0) F.1).size
    rw [hs2, hs1, hv2, ← hv]; exact h.marks.2
  · show (L.foldl (fun m lit => m.set! lit.toNat 0) F.1).size = u.marks.size
    rw [hs2, hs1]; exact h.msz
  · intro l w hw hb
    have hw' : w ∈ (s.watchesOf l).data.toList := by
      have e : R.2.watches = s.watches := hsf.watches
      unfold watchesOf at hw ⊢; rw [← e]; exact hw
    exact h.wl l w hw' hb
  · intro d hd
    obtain ⟨hdc, hdr, hdg, hall⟩ := hfound d hd
    refine implied_of_cover hR hsf.fr hdc hdr hdg (fun j hj => ?_)
    rcases hall j hj with h' | h'
    · exact Or.inl h'
    · right
      rcases hg1 _ with h0 | ⟨_, x, hx, e⟩
      · exact absurd h0 h'
      · rw [← UInt32.toNat_inj.mp e]; exact hx

/-! ### The base clause and the side clause loop -/

theorem parL_append (l1 l2 : List Lit) : parL (l1 ++ l2) = (parL l1 ^^ parL l2) := by
  induction l1 with
  | nil => show parL l2 = (false ^^ parL l2); cases parL l2 <;> rfl
  | cons x r ih =>
    simp only [List.cons_append, parL, ih]
    cases NEGATED x <;> cases parL r <;> cases parL l2 <;> rfl

/-- The facts of `xbLits` from `i`. -/
def XBF (s : Solver) (a : Arena) (d : Ref) (n i : Nat) (lits : Array Lit) (negated : Bool) (L : Array Lit)
    (neg : Bool) : Prop :=
  (∀ j, i ≤ j → j < n → vFalse (s.value (a.lit d j)) = true ∨ a.lit d j ∈ L.toList) ∧
  (∃ S, L.toList = lits.toList ++ S ∧ S.Sublist ((List.range' i (n - i)).map (a.lit d)) ∧
    ∀ x ∈ S, vFalse (s.value x) = false ∧ vTrue (s.value x) = false) ∧
  (negated = parL lits.toList → neg = parL L.toList)

theorem range'_cons {i n : Nat} (hi : i < n) : List.range' i (n - i) = i :: List.range' (i + 1) (n - (i + 1)) := by
  rw [show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ]

theorem xbf_skip {s : Solver} {a : Arena} {d : Ref} {n i : Nat} {lits : Array Lit} {negated : Bool}
    {L : Array Lit} {neg : Bool} (hi : i < n) (hf : vFalse (s.value (a.lit d i)) = true)
    (h : XBF s a d n (i + 1) lits negated L neg) : XBF s a d n i lits negated L neg := by
  obtain ⟨A, ⟨S, hS, hsub, hv⟩, C⟩ := h
  refine ⟨fun j hj1 hj2 => ?_, ⟨S, hS, ?_, hv⟩, C⟩
  · by_cases e : j = i
    · subst e; exact Or.inl hf
    · exact A j (by omega) hj2
  · rw [range'_cons hi, List.map_cons]; exact hsub.cons _

theorem xbf_push {s : Solver} {a : Arena} {d : Ref} {n i : Nat} {lits : Array Lit} {negated : Bool}
    {L : Array Lit} {neg : Bool} (hi : i < n) (hf : ¬ vFalse (s.value (a.lit d i)) = true)
    (ht : ¬ vTrue (s.value (a.lit d i)) = true) (hn2 : ¬ (NEGATED (a.lit d i) && negated) = true)
    (h : XBF s a d n (i + 1) (lits.push (a.lit d i)) (negated || NEGATED (a.lit d i)) L neg) :
    XBF s a d n i lits negated L neg := by
  obtain ⟨A, ⟨S, hS, hsub, hv⟩, C⟩ := h
  refine ⟨fun j hj1 hj2 => ?_, ⟨a.lit d i :: S, ?_, ?_, ?_⟩, ?_⟩
  · by_cases e : j = i
    · subst e; right; rw [hS]; simp
    · exact A j (by omega) hj2
  · rw [hS, Array.toList_push]; simp
  · rw [range'_cons hi, List.map_cons]; exact hsub.cons_cons _
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨by simpa using hf, by simpa using ht⟩
    · exact hv x hx
  · intro hneg
    apply C
    rw [Array.toList_push, parL_append, ← hneg]
    simp only [parL]
    revert hn2; cases negated <;> cases NEGATED (a.lit d i) <;> simp

theorem xbLits_inr (s : Solver) (sl : Nat) (a : Arena) (d : Ref) (n : Nat) (i : Nat) (lits : Array Lit)
    (largest : Lit) (negated : Bool) (L : Array Lit) (neg : Bool)
    (h : xbLits s sl a d i n lits largest negated = .inr (L, neg)) : XBF s a d n i lits negated L neg := by
  rw [xbLits] at h
  split at h
  · rename_i hi
    dsimp only at h
    repeat' (split at h)
    all_goals first
      | (cases h; done)
      | exact xbf_skip hi (by assumption) (xbLits_inr s sl a d n (i + 1) _ _ _ L neg h)
      | exact xbf_push hi (by assumption) (by assumption) (by assumption)
          (xbLits_inr s sl a d n (i + 1) _ _ _ L neg h)
  · cases h
    exact ⟨fun j hj1 hj2 => by omega, ⟨[], by simp, List.nil_sublist _, by simp⟩, fun h => h⟩
termination_by n - i

theorem xbLits_sat (s : Solver) (sl : Nat) (a : Arena) (d : Ref) (n : Nat) (i : Nat) (lits : Array Lit)
    (largest : Lit) (negated : Bool) (b : Bool)
    (h : xbLits s sl a d i n lits largest negated = .inl (some b)) :
    ∃ j, j < n ∧ vTrue (s.value (a.lit d j)) = true := by
  rw [xbLits] at h
  split at h
  · rename_i hi
    dsimp only at h
    repeat' (split at h)
    all_goals first
      | (cases h; done)
      | exact ⟨i, hi, by assumption⟩
      | exact xbLits_sat s sl a d n (i + 1) _ _ _ b h
  · cases h
termination_by n - i

theorem garb_u {u t : Solver} (hf : EF u t) {d : Ref} (hd : d ∈ u.arena.chain 0 u.arena.sizeWards)
    (hg : t.arena.garbage d = false) : u.arena.garbage d = false := by
  cases e : u.arena.garbage d
  · rfl
  · have := (hf.gset.flags hd).2.2 e; rw [hg] at this; exact absurd this (by simp)

/-- The facts on the literals of the base clause. -/
structure BF (Φ : (Nat → Bool) → Prop) (u : Solver) (B : List Lit) (p : Bool) : Prop where
  lit : ∀ x ∈ B, LitE u x
  nd : (B.map IDX).Nodup
  par : parL B = p
  imp : Implied Φ B

theorem base_spec {u s : Solver} {c : Closure} (h : XI Φ u c s) {d : Ref}
    (hd : d ∈ u.arena.chain 0 u.arena.sizeWards) (hr : u.arena.redundant d = false)
    (hg : s.arena.garbage d = false) {sl : Nat} {L : Array Lit} {neg : Bool}
    (hx : xbLits s sl s.arena d 0 (s.arena.size d).toNat #[] 0 false = .inr (L, neg)) : BF Φ u L.toList neg := by
  obtain ⟨A, ⟨S, hS, hsub, hv⟩, C⟩ := xbLits_inr _ _ _ _ _ _ _ _ _ _ _ hx
  have hR := h.ec.root
  have hl := hR.inv.inv.layout
  have hf := h.ec.fr
  obtain ⟨-, -, hlits⟩ := hf.gset.size hl hd
  have hlive : u.LiveRef d := ⟨hd, garb_u hf hd hg⟩
  have hS' : L.toList = S := by rw [hS]; rfl
  have e : (List.range' 0 ((s.arena.size d).toNat - 0)).map (s.arena.lit d) = u.clauseL d := by
    rw [Nat.sub_zero, ← List.range_eq_range']; exact hlits
  rw [e] at hsub
  rw [← hS'] at hsub hv
  refine ⟨fun x hx => ?_, ?_, (C rfl).symm, implied_of_cover hR hf hd hr hg (fun j hj => A j (Nat.zero_le _) hj)⟩
  · obtain ⟨h1, h2⟩ := hv x hx
    rw [stripE_value hf.st] at h1 h2
    exact litE_of_live hR.inv hlive (hsub.subset hx) (value_zero_of hR.inv.inv.core h1 h2)
  · exact (hsub.map IDX).nodup (nodup_idx (hR.inv.inv.ws.live d hlive).2.1 (hR.inv.x.taut d hlive))

theorem cov_mono {B : List Lit} {p : Bool} {k m : Nat} (hc : Cov Φ B p k) (hk : m ≤ k) : Cov Φ B p m :=
  fun T hT hTp ⟨j, hj, e⟩ => hc T hT hTp ⟨j, by omega, e⟩

theorem itp_pat {B : List Lit} (p : Bool) (a : Array Lit) (h : 0 < a.size) (ha : Pat B a.toList) :
    Pat B (incToParity p a h).toList ∧ parL (incToParity p a h).toList = p := by
  obtain ⟨h1, h2⟩ := itp_inv p (fun a => Pat B a.toList)
    (fun b hb => by show Pat B (incLits b).toList; rw [incLits_toList]; exact pat_incL hb) a h ha
  exact ⟨h1, by rw [← parityLits_eq]; exact h2⟩

/-- The side clause loop of `extract_xor_gates_with_base_clause` from `k ≥ 1`. -/
theorem side_spec {u : Solver} {c : Closure} {B : List Lit} (hB : B ≠ []) (p : Bool) (stop : Nat)
    (hstop : stop = 2 ^ B.tail.length) (k : Nat) (lits : Array Lit) (h : 0 < lits.size) (s : Solver)
    (hs : XI Φ u c s) (hk : 1 ≤ k) (hP : Pat B lits.toList)
    (hY : ∃ y, Pat B y ∧ parL y = p ∧ lits.toList = incL y ∧
      numL y.tail = (numL B.tail + (k - 1)) % 2 ^ B.tail.length)
    (hc : Cov Φ B p k) :
    XI Φ u c (xbSideLoop c p stop k lits h s).2 ∧
      ∀ L', (xbSideLoop c p stop k lits h s).1 = some L' → Cov Φ B p stop ∧ Pat B L'.toList := by
  obtain ⟨y, hy, hyp, hly, hyn⟩ := hY
  rw [xbSideLoop]
  split
  · rename_i hks
    dsimp only
    have hk0 : (k != 0) = true := by simp; omega
    have hl' : (if (k != 0) = true then incToParity p lits h else lits) = incToParity p lits h :=
      ite_eq_left hk0
    split
    · obtain ⟨x, r, rfl⟩ : ∃ x r, y = x :: r := by
        cases hy with
        | nil => exact absurd rfl hB
        | cons => exact ⟨_, _, rfl⟩
      obtain ⟨hP1, hp1⟩ := itp_pat (B := B) p lits h hP
      have ht := itp_step p lits h hly hyp
      have hrl : r.length = B.tail.length := pat_len (pat_tail hy)
      obtain ⟨hf1, hf2⟩ := find_spec hs (incToParity p lits h)
      split
      · rename_i s1 heq
        rw [heq] at hf1
        exact ⟨hf1, fun L' hL' => by cases hL'⟩
      · rename_i d s1 heq
        rw [heq] at hf1 hf2
        have himp := hf2 d rfl
        apply side_spec hB p stop hstop (k + 1) _ _ s1 hf1 (by omega)
        · first | rw [hl', incLits_toList] | rw [incLits_toList]
          exact pat_incL hP1
        · refine ⟨(incToParity p lits h).toList, hP1, hp1, by first | rw [hl', incLits_toList] | rw [incLits_toList], ?_⟩
          rw [ht, numL_incL, hrl, show (List.tail (x :: r)) = r from rfl] at *
          rw [hyn, Nat.mod_add_mod, show k + 1 - 1 = (k - 1) + 1 by omega, Nat.add_assoc]
        · refine cov_step hc hP1 hp1 ?_ himp hB
          rw [ht, numL_incL, hrl]
          simp only [List.tail_cons] at hyn
          rw [hyn, Nat.mod_add_mod, Nat.add_assoc, show k - 1 + 1 = k by omega]
    · rename_i hn; exact absurd hk0 hn
  · rename_i hks
    exact ⟨hs, fun L' hL' => by cases hL'; exact ⟨cov_mono hc (by omega), hP⟩⟩
termination_by stop - k

/-- The side clause loop from `k = 0`, where the pattern is the base clause. -/
theorem side_spec0 {u : Solver} {c : Closure} {B : List Lit} (hB : B ≠ []) (p : Bool) (hBp : parL B = p)
    (stop : Nat) (hstop : stop = 2 ^ B.tail.length) (lits : Array Lit) (hl : lits.toList = B)
    (h : 0 < lits.size) (s : Solver) (hs : XI Φ u c s) (himp : Implied Φ B) :
    XI Φ u c (xbSideLoop c p stop 0 lits h s).2 ∧
      ∀ L', (xbSideLoop c p stop 0 lits h s).1 = some L' → Cov Φ B p stop ∧ Pat B L'.toList := by
  have hM : 0 < 2 ^ B.tail.length := Nat.pos_of_ne_zero (by simp)
  have hPB : Pat B B := pat_iff.mpr rfl
  have hn : numL B.tail = (numL B.tail + (1 - 1)) % 2 ^ B.tail.length := by
    rw [Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt (numL_lt _)]
  rw [xbSideLoop]
  split
  · dsimp only
    split
    · rename_i hn0; exact absurd hn0 (by decide)
    · apply side_spec hB p stop hstop (0 + 1) _ _ s hs (by omega)
      · rw [incLits_toList, hl]; exact pat_incL hPB
      · exact ⟨B, hPB, hBp, by rw [incLits_toList, hl], hn⟩
      · exact cov_step (cov_zero B p) hPB hBp hn himp hB
  · rename_i hs0; rw [hstop] at hs0; exact absurd hM hs0

theorem exists_neg : ∀ {l : List Lit}, parL l = true → ∃ j, ∃ hj : j < l.length, NEGATED l[j] = true
  | [], h => by simp [parL] at h
  | x :: r, h => by
    cases hx : NEGATED x
    · simp only [parL, hx, Bool.false_xor] at h
      obtain ⟨j, hj, e⟩ := exists_neg h
      exact ⟨j + 1, by simp; omega, by simpa using e⟩
    · exact ⟨0, by simp, by simpa using hx⟩

theorem firstNegated_lt (lits : Array Lit) (p : Nat)
    (h : ∃ j, p ≤ j ∧ j < lits.size ∧ NEGATED lits[j]! = true) : firstNegated lits p < lits.size := by
  rw [firstNegated]
  split
  · rename_i hp
    split
    · exact hp
    · rename_i hn
      apply firstNegated_lt
      obtain ⟨j, h1, h2, h3⟩ := h
      refine ⟨j, ?_, h2, h3⟩
      by_cases e : j = p
      · subst e; exact absurd h3 hn
      · omega
  · obtain ⟨j, h1, h2, _⟩ := h; omega
termination_by lits.size - p

/-- The facts on the literals of the gates. -/
structure GF (Φ : (Nat → Bool) → Prop) (u : Solver) (p : Bool) (g : Array Lit) : Prop where
  lit : ∀ x ∈ g.toList, LitE u x
  nd : (g.toList.map IDX).Nodup
  par : ∀ β, Φ β → parity (g.toList.map (litVal β)) = !p

theorem gf_of {u : Solver} (hc : u.Core) {B : List Lit} {p : Bool} (hb : BF Φ u B p)
    (hall : ∀ T, Pat B T → parL T = p → Implied Φ T) (L' : Array Lit) (hL' : Pat B L'.toList)
    (h : 0 < L'.size) : GF Φ u p (xbGateLits p L' h) := by
  have hx := xor_true (Φ := Φ) (B := B) (fun T hT hTp => hall T hT (hTp.trans hb.par))
  obtain ⟨hg0P, hg0p⟩ := itp_pat p L' h hL'
  have hsz : 0 < (incToParity p L' h).size := by rw [incToParity_size]; exact h
  unfold xbGateLits
  dsimp only
  generalize incToParity p L' h = g0 at hg0P hg0p hsz ⊢
  have hpar0 : ∀ β, Φ β → parity (g0.toList.map (litVal β)) = true := by
    intro β hβ
    rw [parity_pat β hg0P, hx β hβ, hg0p, hb.par]
    cases p <;> rfl
  have hlitB : ∀ x, IDX x ∈ B.map IDX → LitE u x := by
    intro x hx'
    obtain ⟨b, hb', e⟩ := List.mem_map.mp hx'
    rcases (IDX_eq_iff x b).mp e.symm with rfl | rfl
    · exact hb.lit _ hb'
    · exact litE_not hc (hb.lit _ hb')
  have hm0 := pat_iff.mp hg0P
  cases p
  · simp only [Bool.false_eq_true, ite_false]
    refine ⟨fun x hx' => hlitB x ?_, by rw [hm0]; exact hb.nd, hpar0⟩
    rw [← hm0]; exact List.mem_map_of_mem hx'
  · simp only [ite_true]
    obtain ⟨j, hj, hjn⟩ := exists_neg hg0p
    have hq : firstNegated g0 0 < g0.size :=
      firstNegated_lt g0 0 ⟨j, Nat.zero_le _, by simpa using hj, by
        rw [getElem!_pos g0 j (by simpa using hj)]; simpa using hjn⟩
    generalize firstNegated g0 0 = q at hq
    have hget : g0[q]! = g0.toList[q]'(by simpa using hq) := by
      rw [getElem!_pos g0 q hq]; rfl
    have hgl : (g0.set! q (NOT g0[q]!)).toList = g0.toList.set q (NOT (g0.toList[q]'(by simpa using hq))) := by
      rw [Array.toList_set!, hget]
    have hm : (g0.set! q (NOT g0[q]!)).toList.map IDX = B.map IDX := by
      rw [hgl, List.map_set, IDX_NOT, ← hm0]
      apply List.ext_getElem (by simp)
      intro n h1 h2
      rw [List.getElem_set]
      split
      · rename_i e; subst e; simp
      · rfl
    refine ⟨fun x hx' => hlitB x ?_, by rw [hm]; exact hb.nd, fun β hβ => ?_⟩
    · rw [← hm]; exact List.mem_map_of_mem hx'
    · rw [hgl, parity_set_not β _ _ (by simpa using hq), hpar0 β hβ]

/-! ### The gates -/

theorem rhs_fold (lhs : Lit) : ∀ (L : List Lit) (acc : Array Lit),
    (L.foldl (fun acc lit => if (lit != lhs && lit != NOT lhs) = true then acc.push lit else acc) acc).toList =
      acc.toList ++ L.filter (fun x => x != lhs && x != NOT lhs)
  | [], acc => by simp
  | x :: L, acc => by
    rw [List.foldl_cons, rhs_fold lhs L, List.filter_cons]
    split
    · rw [Array.toList_push]; simp
    · rfl

theorem newXorRhs_toList (c : Closure) (lhs : Lit) :
    (newXorRhs c lhs).toList = c.lits.toList.filter (fun x => x != lhs && x != NOT lhs) := by
  unfold newXorRhs
  dsimp only
  rw [← Array.foldl_toList, rhs_fold]
  rfl

theorem gateOut_xor (β : Nat → Bool) (rhs : Array Lit) :
    gateOut β XOR_GATE rhs = parity (rhs.toList.map (litVal β)) := by
  unfold gateOut; rw [ite_eq_right (by decide), ite_eq_left rfl]

theorem xi_step {u s s' : Solver} {c c' : Closure} (h : XI Φ u c s) (hs : EStep s s') (h' : EC Φ u c' s') :
    XI Φ u c' s' := by
  refine ⟨h', ?_, by rw [hs.ana]; exact h.ana, by rw [hs.marks]; exact h.msz, ?_⟩
  · unfold MarksClean; rw [hs.marks, hs.vars]; exact h.marks
  · intro l w hw; unfold watchesOf at hw; rw [hs.watches] at hw; exact h.wl l w hw

/-- The gate loop of `extract_xor_gates_with_base_clause`. -/
theorem gate_spec {u : Solver} {p : Bool} {g : Array Lit} (hG : GF Φ u p g) (i : Nat) (c : Closure)
    (s : Solver) (hs : XI Φ u c s) (hl : c.lits = g) :
    XbgPre p g i c s ∧ ∀ h, XO Φ u (xbGateLoop p g i c s h).1 (xbGateLoop p g i c s h).2 := by
  have hcore := hs.ec.root.inv.inv.core
  by_cases hi : i < g.size
  · have hy : g[i]! ∈ g.toList := by rw [getElem!_pos g i hi]; exact Array.getElem_mem_toList hi
    have hlhs : LitE u (if !p then NOT g[i]! else g[i]!) := by
      split
      · exact litE_not hcore (hG.lit _ hy)
      · exact hG.lit _ hy
    have hlits : ∀ x ∈ c.lits.toList, LitE u x := by rw [hl]; exact hG.lit
    have hidx : IDX (if !p then NOT g[i]! else g[i]!) = IDX g[i]! := by
      split
      · exact IDX_NOT _
      · rfl
    have hnd : (newXorRhs c (if !p then NOT g[i]! else g[i]!)).toList.Nodup := by
      rw [newXorRhs_toList, hl]; exact filter_nodup hG.nd _
    have hsem : ∀ β, Φ β → litVal β (if !p then NOT g[i]! else g[i]!) =
        gateOut β XOR_GATE (newXorRhs c (if !p then NOT g[i]! else g[i]!)) := by
      intro β hβ
      rw [gateOut_xor, newXorRhs_toList, hl, filter_parity β hG.nd hy hidx, hG.par β hβ]
      cases p
      · simp only [Bool.not_false, ite_true, litVal_NOT]
        cases litVal β g[i]! <;> rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        cases litVal β g[i]! <;> rfl
    obtain ⟨hpre, hpost⟩ := newXorE_spec hs.ec hlhs hlits hnd hsem
    refine ⟨(XbgPre.eq_1 _ _ _ _ _).mpr (fun _ => ⟨hpre, fun hn hinc => ?_⟩), fun h => ?_⟩
    · obtain ⟨e1, e2, e3⟩ := hpost hn
      have hc' := e1.2 (by simpa using hinc)
      exact (gate_spec hG (i + 1) _ _ (xi_step hs e2 hc') (e3.lits.trans hl)).1
    · rw [xbGateLoop]
      dsimp only
      rw [dite_eq_left hi]
      obtain ⟨e1, e2, e3⟩ := hpost hpre
      by_cases hinc : (c.newXorGate s (if !p then NOT g[i]! else g[i]!) hpre).2.2.inconsistent = true
      · rw [dite_eq_left hinc]
        exact ⟨e1.1, fun e => by rw [hinc] at e; cases e⟩
      · rw [dite_eq_right hinc]
        have hc' := e1.2 (by simpa using hinc)
        exact (gate_spec hG (i + 1) _ _ (xi_step hs e2 hc') (e3.lits.trans hl)).2 _
  · refine ⟨(XbgPre.eq_1 _ _ _ _ _).mpr (fun h => absurd h hi), fun h => ?_⟩
    rw [xbGateLoop]
    dsimp only
    rw [dite_eq_right hi]
    exact hs.xo
termination_by g.size - i

/-! ### `extract_xor_gates_with_base_clause` and `extract_xor_gates` -/

theorem stop_eq {L : Array Lit} : 1 <<< (L.size - 1) = 2 ^ L.toList.tail.length := by
  rw [Nat.one_shiftLeft, List.length_tail, Array.length_toList]

/-- After all side clauses are found, the gates hold. -/
theorem exb_core {u s : Solver} {c : Closure} (h : XI Φ u c s) {d : Ref}
    (hd : d ∈ u.arena.chain 0 u.arena.sizeWards) (hr : u.arena.redundant d = false)
    (hg : s.arena.garbage d = false) {sl : Nat} {L : Array Lit} {neg : Bool}
    (hxb : xbLits s sl s.arena d 0 (s.arena.size d).toNat #[] 0 false = .inr (L, neg)) (hs : ¬ L.size < 3)
    {L' : Array Lit} {s' : Solver}
    (hx : xbSideLoop c neg (1 <<< (L.size - 1)) 0 L (by omega) s = (some L', s')) :
    XI Φ u c s' ∧ ∀ hp : 0 < L'.size, GF Φ u neg (xbGateLits neg L' hp) := by
  have hb := base_spec h hd hr hg hxb
  have hB : L.toList ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  have H := side_spec0 hB neg hb.par _ stop_eq L rfl (by omega) s h hb.imp
  rw [hx] at H
  obtain ⟨hcov, hpat⟩ := H.2 L' rfl
  rw [stop_eq] at hcov
  exact ⟨H.1, fun hp => gf_of h.ec.root.inv.inv.core hb (cov_all hcov) L' hpat hp⟩

theorem exb_spec {u s : Solver} {c : Closure} (h : XI Φ u c s) {d : Ref}
    (hd : d ∈ u.arena.chain 0 u.arena.sizeWards) (hr : u.arena.redundant d = false)
    (hg : s.arena.garbage d = false) :
    ExbPre c s d ∧ ∀ hx, XO Φ u (c.extractXorGatesWithBaseClause s d hx).1
      (c.extractXorGatesWithBaseClause s d hx).2 := by
  have hR := h.ec.root
  refine ⟨?_, fun hx => ?_⟩
  · unfold ExbPre
    intro sl L neg hxb hs _ L' s' hx
    obtain ⟨h1, h2⟩ := exb_core h hd hr hg hxb hs hx
    exact (gate_spec (h2 _) 0 _ _ (h1.setLits _) rfl).1
  · unfold extractXorGatesWithBaseClause
    dsimp only
    split
    · rename_i b hxb
      obtain ⟨j, hj, ht⟩ := xbLits_sat _ _ _ _ _ _ _ _ _ _ hxb
      exact (h.sf ((SF.refl h.ec.fr).mcg hR hd hr hg hj ht)).xo
    · exact h.xo
    · rename_i L neg hxb
      split
      · exact h.xo
      · rename_i hs
        split
        · exact h.xo
        · split
          · rename_i s1 hx
            have hb := base_spec h hd hr hg hxb
            have hB : L.toList ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
            have H := side_spec0 hB neg hb.par _ stop_eq L rfl (by omega) s h hb.imp
            rw [hx] at H
            exact H.1.xo
          · rename_i L' s' hx
            obtain ⟨h1, h2⟩ := exb_core h hd hr hg hxb hs hx
            exact (gate_spec (h2 _) 0 _ _ (h1.setLits _) rfl).2 _

theorem xo_incons {u s : Solver} {c : Closure} (h : XO Φ u c s) : s.terminationFlagged = false := by
  cases hi : s.inconsistent
  · rw [stripE_term (h.2 hi).ec.fr.st]; exact (h.2 hi).ec.root.term
  · exact (h.1 hi).2.2

/-- The candidate loop of `extract_xor_gates`. -/
theorem exg_spec {u : Solver} {cands : Array Ref} (hC : Cand u cands) (i : Nat) (c : Closure) (s : Solver)
    (hs : XO Φ u c s) : ExgPre cands i c s ∧ ∀ h, XO Φ u (exgLoop cands i c s h).1 (exgLoop cands i c s h).2 := by
  by_cases hi : i < cands.size
  · by_cases hinc : s.inconsistent = true
    · refine ⟨(ExgPre.eq_1 _ _ _ _).mpr (fun _ _ h2 => absurd hinc h2), fun h => ?_⟩
      rw [exgLoop]
      dsimp only
      rw [dite_eq_left hi]
      split
      · exact hs
      · exact hs
    · have hx := hs.2 (by simpa using hinc)
      obtain ⟨hd1, -, hd3⟩ := hC _ (cand_get hi)
      have hE := fun hg => exb_spec hx hd1 hd3 hg
      refine ⟨(ExgPre.eq_1 _ _ _ _).mpr (fun _ _ _ => ⟨fun _ => (exg_spec hC (i + 1) c s hs).1,
        fun hg => ⟨(hE (by simpa using hg)).1,
          fun h => (exg_spec hC (i + 1) _ _ ((hE (by simpa using hg)).2 h)).1⟩⟩), fun h => ?_⟩
      rw [exgLoop]
      dsimp only
      rw [dite_eq_left hi]
      split
      · exact hs
      · split
        · exact (exg_spec hC (i + 1) c s hs).2 _
        · rename_i hg
          exact (exg_spec hC (i + 1) _ _ ((hE (by simpa using hg)).2 _)).2 _
  · refine ⟨(ExgPre.eq_1 _ _ _ _).mpr (fun h => absurd h hi), fun h => ?_⟩
    rw [exgLoop]
    dsimp only
    rw [dite_eq_right hi]
    exact hs
termination_by cands.size - i

theorem set_get (W : Array WVec) (j l : Nat) (x : WVec) :
    (W.set! j x)[l]! = if j = l ∧ j < W.size then x else W[l]! := by
  by_cases e : j = l
  · subst e
    by_cases hj : j < W.size
    · rw [Array.getElem!_set!_self _ _ _ hj, ite_eq_left ⟨rfl, hj⟩]
    · rw [getElem!_neg (W.set! j x) j (by rw [Array.size_set!]; exact hj), getElem!_neg W j hj,
        ite_eq_right (fun h => hj h.2)]
  · rw [Array.getElem!_set!_ne _ _ _ _ e, ite_eq_right (fun h => e h.1)]

theorem flush_fold : ∀ (L : List Nat) (W : Array WVec),
    (L.foldl (fun w l => w.set! l WVec.empty) W).size = W.size ∧
      ∀ l : Nat, (L.foldl (fun w l => w.set! l WVec.empty) W)[l]! =
        if l ∈ L ∧ l < W.size then WVec.empty else W[l]!
  | [], W => ⟨rfl, fun l => by simp⟩
  | x :: L, W => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := flush_fold L (W.set! x WVec.empty)
    rw [Array.size_set!] at h1
    refine ⟨h1, fun l => ?_⟩
    rw [h2 l, Array.size_set!, set_get]
    by_cases hl : l < W.size
    · by_cases e : x = l
      · subst e; simp [hl]
      · by_cases hm : l ∈ L
        · simp [hm, hl]
        · simp [hm, e, Ne.symm e]
    · have : ¬ (x = l ∧ x < W.size) := fun ⟨e, h'⟩ => hl (e ▸ h')
      simp [hl, this]

/-- `reset_xor_gate_extraction` with `kissat_flush_all_connected`. -/
theorem final_eo {u s : Solver} {c : Closure} (h : XO Φ u c s) :
    EO Φ u { c with largecount := #[] } s.flushAllConnected := by
  refine ⟨fun hi => h.1 hi, fun hi => ?_⟩
  have hx := h.2 hi
  have hv : s.vars = u.vars := stripE_vars hx.ec.fr.st
  obtain ⟨f1, f2⟩ := flush_fold (List.range (2 * s.vars.toNat)) s.watches
  have hw : s.flushAllConnected.watches =
      (List.range (2 * s.vars.toNat)).foldl (fun w l => w.set! l WVec.empty) s.watches := rfl
  have hwh : ∀ l, 2 * u.vars.toNat ≤ l → s.flushAllConnected.watches[l]! = u.watches[l]! := by
    intro l hl
    rw [hw, f2, ite_eq_right (fun h' => by rw [List.mem_range, hv] at h'; omega)]
    exact hx.ec.whigh l hl
  have hEC : EC Φ u { c with largecount := #[] } s.flushAllConnected :=
    { ecSetLarge hx.ec #[] with
      fr := hx.ec.fr.of_strip rfl rfl rfl rfl
      wsz := by rw [hw, f1]; exact hx.ec.wsz
      whigh := hwh
      watching := hx.ec.watching }
  refine { toEC := hEC, marks := hx.marks, ana := hx.ana, wlow := fun l hl => ?_, msz := hx.msz }
  rw [hw, f2]
  split
  · rfl
  · rename_i hn
    have hl' : ¬ l < s.watches.size := fun h' => hn ⟨by rw [List.mem_range, hv]; exact hl, h'⟩
    rw [getElem!_neg s.watches l hl']; rfl

end CXor

open Solver

variable {Φ : (Nat → Bool) → Prop}

open CXor in
/-- `extract_xor_gates`. -/
theorem xor_spec {u v : Solver} {c : Closure} (h : EI Φ u c v) :
    c.XorPre v ∧ ∀ hx, EO Φ u (c.extractXorGates v hx).1 (c.extractXorGates v hx).2 := by
  obtain ⟨hi1, hi2⟩ := init_spec h
  have hE := exg_spec hi2 0 _ _ hi1.xo
  refine ⟨fun _ => hE.1, fun hx => ?_⟩
  unfold extractXorGates
  split
  · exact ⟨fun e => (by rw [stripE_inconsistent h.fr.st, h.root.inc] at e; cases e), fun _ => h⟩
  · exact final_eo (hE.2 _)

end Closure
end LeanKissat
