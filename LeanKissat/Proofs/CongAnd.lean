import LeanKissat.Proofs.CongPrimE

/-!
# Congruence closure: AND gate extraction (`extract_and_gates`)

The saved binary clauses are watched (`init_and_gate_extraction`); for every irredundant base
clause `lhs ∨ x₁ ∨ … ∨ xₙ` (unassigned literals) whose literals `NOT xᵢ` all have a binary clause
`NOT lhs ∨ NOT xᵢ`, the AND gate `lhs = AND (NOT xᵢ)` is added (`new_and_gate`). The binary
clauses have no duplicates, so counting the matched binary watches finds all of them.
-/

namespace LeanKissat
namespace Closure
namespace CAnd
open Solver

variable {Φ : (Nat → Bool) → Prop}

/-! ### Basic facts -/

theorem wlb (b : Lit) (hb : b.toNat < 2 ^ 31) : watchLit (binaryWatch b) = b := by
  have := lt31 hb
  simp only [watchLit, binaryWatch, WATCH_BINARY_BIT]; bv_k

theorem litE_not {u : Solver} (hc : u.Core) {x : Lit} (h : LitE u x) : LitE u (NOT x) := by
  refine ⟨validLit_not h.valid, ?_, by rw [IDX_NOT]; exact h.act⟩
  have := unassigned_of_value hc h.unas false
  simp only [Bool.false_eq_true, ite_false] at this
  exact (value_zero hc _).mpr this

theorem toNat_inj {a b : Lit} (h : a.toNat = b.toNat) : a = b := UInt32.toNat_inj.mp h

theorem nodup_len_le : ∀ {l₁ l₂ : List Lit}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | x :: l₁, l₂, hn, hs => by
    have hx : x ∈ l₂ := hs x List.mem_cons_self
    rw [List.nodup_cons] at hn
    have ih := nodup_len_le (l₂ := l₂.erase x) hn.2 (fun y hy =>
      (List.mem_erase_of_ne (fun e => hn.1 (by rw [← e]; exact hy))).mpr (hs y (List.mem_cons_of_mem _ hy)))
    rw [List.length_erase_of_mem hx] at ih
    have := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

theorem modify_get! {α : Type} [Inhabited α] (a : Array α) (k j : Nat) (f : α → α) :
    (a.modify k f)[j]! = if k = j ∧ k < a.size then f a[j]! else a[j]! := by
  by_cases hj : j < a.size
  · rw [getElem!_pos _ j (by simpa using hj), Array.getElem_modify, getElem!_pos a j hj]
    by_cases e : k = j
    · subst e; simp [hj]
    · simp [e]
  · rw [getElem!_neg _ j (by simpa using hj), getElem!_neg a j hj]
    have : ¬ (k = j ∧ k < a.size) := fun ⟨e, h⟩ => hj (e ▸ h)
    simp [this]

/-! ### `init_and_gate_extraction` -/

/-- The watches of a saved binary clause. -/
def wstep (w : Array WVec) (p : Lit × Lit) : Array WVec :=
  (w.modify p.1.toNat (·.push (binaryWatch p.2))).modify p.2.toNat (·.push (binaryWatch p.1))

/-- The negated binary counts of a saved binary clause. -/
def nstep (n : Array Nat) (p : Lit × Lit) : Array Nat :=
  (n.modify (NOT p.1).toNat (· + 1)).modify (NOT p.2).toNat (· + 1)

theorem init_fold (l : List (Lit × Lit)) : ∀ (n : Array Nat) (t : Solver),
    l.foldl (fun (acc : Array Nat × Solver) pair =>
      let (neg, s) := acc
      let neg := neg.modify (NOT pair.1).toNat (· + 1)
      let neg := neg.modify (NOT pair.2).toNat (· + 1)
      (neg, s.watchBinary pair.1 pair.2)) (n, t) =
    (l.foldl nstep n, { t with watches := l.foldl wstep t.watches }) := by
  induction l with
  | nil => intro n t; rfl
  | cons p l ih =>
    intro n t
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons]
    exact ih _ _

theorem init_eq (c : Closure) (s : Solver) :
    c.initAndGateExtraction s =
      ({ c with negbincount := c.binaries.toList.foldl nstep (Array.replicate (2 * s.vars.toNat) 0) },
        { s with watches := c.binaries.toList.foldl wstep s.watches }) := by
  unfold initAndGateExtraction
  dsimp only
  rw [← Array.foldl_toList, init_fold]

/-- The other literals of the saved binary clauses with literal `j`. -/
def oth (j : Nat) (l : List (Lit × Lit)) : List Lit :=
  l.flatMap (fun p => (if p.1.toNat = j then [p.2] else []) ++ (if p.2.toNat = j then [p.1] else []))

theorem wstep_size (w : Array WVec) (p : Lit × Lit) : (wstep w p).size = w.size := by
  simp [wstep]

theorem wfold_size (l : List (Lit × Lit)) : ∀ (w : Array WVec), (l.foldl wstep w).size = w.size := by
  induction l with
  | nil => intro w; rfl
  | cons p l ih => intro w; rw [List.foldl_cons, ih, wstep_size]

theorem wstep_get (w : Array WVec) (p : Lit × Lit) (j : Nat) (hj : j < w.size) :
    ((wstep w p)[j]!).data.toList = (w[j]!).data.toList ++
      ((if p.1.toNat = j then [p.2] else []) ++ (if p.2.toNat = j then [p.1] else [])).map binaryWatch := by
  unfold wstep
  rw [modify_get!, modify_get!]
  simp only [Array.size_modify]
  by_cases h1 : p.1.toNat = j <;> by_cases h2 : p.2.toNat = j
  · subst h1; simp [h2, hj, WVec.push]
  · subst h1; simp [h2, hj, WVec.push]
  · subst h2; simp [h1, hj, WVec.push]
  · simp [h1, h2]

theorem wfold_get (l : List (Lit × Lit)) : ∀ (w : Array WVec) (j : Nat), j < w.size →
    ((l.foldl wstep w)[j]!).data.toList = (w[j]!).data.toList ++ (oth j l).map binaryWatch := by
  induction l with
  | nil => intro w j _; simp [oth]
  | cons p l ih =>
    intro w j hj
    rw [List.foldl_cons, ih _ _ (by rw [wstep_size]; exact hj), wstep_get w p j hj]
    simp [oth, List.flatMap_cons, List.map_append, List.append_assoc]

theorem wfold_get_ne (l : List (Lit × Lit)) : ∀ (w : Array WVec) (j : Nat),
    (∀ p ∈ l, p.1.toNat ≠ j ∧ p.2.toNat ≠ j) → (l.foldl wstep w)[j]! = w[j]! := by
  induction l with
  | nil => intro w j _; rfl
  | cons p l ih =>
    intro w j hj
    rw [List.foldl_cons, ih _ _ (fun q hq => hj q (List.mem_cons_of_mem _ hq))]
    have hp := hj p List.mem_cons_self
    unfold wstep
    rw [modify_get!, modify_get!]
    simp [hp.1, hp.2]

theorem mem_oth {j : Nat} {l : List (Lit × Lit)} {o : Lit} :
    o ∈ oth j l ↔ ∃ p ∈ l, (p.1.toNat = j ∧ p.2 = o) ∨ (p.2.toNat = j ∧ p.1 = o) := by
  unfold oth
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, ho⟩
    refine ⟨p, hp, ?_⟩
    rw [List.mem_append] at ho
    rcases ho with ho | ho
    · split at ho
      · simp at ho; exact Or.inl ⟨by assumption, ho.symm⟩
      · simp at ho
    · split at ho
      · simp at ho; exact Or.inr ⟨by assumption, ho.symm⟩
      · simp at ho
  · rintro ⟨p, hp, h | h⟩
    · refine ⟨p, hp, List.mem_append.mpr (Or.inl ?_)⟩
      simp only [h.1, ite_true, h.2, List.mem_singleton]
    · refine ⟨p, hp, List.mem_append.mpr (Or.inr ?_)⟩
      simp only [h.1, ite_true, h.2, List.mem_singleton]

theorem oth_nodup (j : Nat) : ∀ (l : List (Lit × Lit)), l.Nodup → (∀ p ∈ l, p.1 < p.2) → (oth j l).Nodup := by
  intro l
  induction l with
  | nil => intro _ _; simp [oth]
  | cons p l ih =>
    intro hn hlt
    rw [List.nodup_cons] at hn
    have hpl := hlt p List.mem_cons_self
    have ne12 : p.1 ≠ p.2 := fun e => by rw [e] at hpl; exact UInt32.lt_irrefl _ hpl
    have hseg : ((if p.1.toNat = j then [p.2] else []) ++ (if p.2.toNat = j then [p.1] else [])).Nodup := by
      by_cases h1 : p.1.toNat = j <;> by_cases h2 : p.2.toNat = j
      · exact absurd (toNat_inj (h1.trans h2.symm)) ne12
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    have hrest := ih hn.2 (fun q hq => hlt q (List.mem_cons_of_mem _ hq))
    show (((if p.1.toNat = j then [p.2] else []) ++ (if p.2.toNat = j then [p.1] else [])) ++ oth j l).Nodup
    rw [List.nodup_append]
    refine ⟨hseg, hrest, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨q, hq, hq'⟩ := mem_oth.mp hb
    have hql := hlt q (List.mem_cons_of_mem _ hq)
    rw [List.mem_append] at ha
    rcases ha with ha | ha
    · split at ha
      · rename_i h1
        simp at ha; subst ha
        rcases hq' with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · have : q = p := Prod.ext (toNat_inj (e1.trans h1.symm)) e2
          exact hn.1 (this ▸ hq)
        · have a1 : q.2 = p.1 := toNat_inj (e1.trans h1.symm)
          rw [a1, e2] at hql
          exact UInt32.lt_irrefl _ (UInt32.lt_trans hql hpl)
      · simp at ha
    · split at ha
      · rename_i h2
        simp at ha; subst ha
        rcases hq' with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · have a1 : q.1 = p.2 := toNat_inj (e1.trans h2.symm)
          rw [a1, e2] at hql
          exact UInt32.lt_irrefl _ (UInt32.lt_trans hql hpl)
        · have : q = p := Prod.ext e2 (toNat_inj (e1.trans h2.symm))
          exact hn.1 (this ▸ hq)
      · simp at ha

theorem nstep_get (n : Array Nat) (p : Lit × Lit) (j : Nat) (h : (nstep n p)[j]! ≠ 0) :
    n[j]! ≠ 0 ∨ (NOT p.1).toNat = j ∨ (NOT p.2).toNat = j := by
  unfold nstep at h
  rw [modify_get!, modify_get!] at h
  by_cases h1 : (NOT p.1).toNat = j
  · exact Or.inr (Or.inl h1)
  by_cases h2 : (NOT p.2).toNat = j
  · exact Or.inr (Or.inr h2)
  simp only [h1, h2, false_and, ite_false] at h
  exact Or.inl h

theorem nfold_get (l : List (Lit × Lit)) : ∀ (n : Array Nat) (j : Nat), (l.foldl nstep n)[j]! ≠ 0 →
    n[j]! ≠ 0 ∨ ∃ p ∈ l, (NOT p.1).toNat = j ∨ (NOT p.2).toNat = j := by
  induction l with
  | nil => intro n j h; exact Or.inl h
  | cons p l ih =>
    intro n j h
    rw [List.foldl_cons] at h
    rcases ih _ _ h with h | ⟨q, hq, hq'⟩
    · rcases nstep_get n p j h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨p, List.mem_cons_self, h⟩
    · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hq'⟩

theorem replicate_get (N j : Nat) : (Array.replicate N (0 : Nat))[j]! = 0 := by
  by_cases h : j < N
  · rw [getElem!_pos _ j (by simpa using h)]; simp
  · rw [getElem!_neg _ j (by simpa using h)]; rfl

/-- The negated binary count of a literal is nonzero only if its negation is in a saved binary. -/
theorem neg_get {B : List (Lit × Lit)} {N : Nat} (l : Lit) (h : (B.foldl nstep (Array.replicate N 0))[l.toNat]! ≠ 0) :
    ∃ p ∈ B, p.1 = NOT l ∨ p.2 = NOT l := by
  rcases nfold_get B _ _ h with h | ⟨p, hp, h | h⟩
  · exact absurd (replicate_get N _) h
  · exact ⟨p, hp, Or.inl (by rw [← toNat_inj h, NOT_NOT])⟩
  · exact ⟨p, hp, Or.inr (by rw [← toNat_inj h, NOT_NOT])⟩

/-! ### The marking loops -/

theorem or2_ne (x : UInt8) : x ||| 2 ≠ 0 := by revert x; decide

theorem or4_ne (x : UInt8) : x ||| 4 ≠ 0 := by revert x; decide

theorem nz_set {m : ByteArray} {k : Nat} {v : UInt8} (hv : v ≠ 0) (hk : m.get! k ≠ 0) :
    ∀ j, (m.set! k v).get! j ≠ 0 ↔ m.get! j ≠ 0 := by
  intro j
  rw [ByteArray.get!_set!]
  split
  · rename_i h; obtain ⟨rfl, _⟩ := h; exact ⟨fun _ => hk, fun _ => hv⟩
  · exact Iff.rfl

theorem ws_drop (ws : WVec) (p : Nat) (hp : p < ws.size) :
    ws.data.toList.drop p = ws.get! p :: ws.data.toList.drop (p + 1) := by
  have h' : p < ws.data.toList.length := by simpa [WVec.size] using hp
  rw [List.drop_eq_getElem_cons h']
  congr 1
  show ws.data.toList[p] = ws.data[p]!
  rw [getElem!_pos ws.data p hp]; simp only [Array.getElem_toList]; rfl

theorem ffa_loop (ws : WVec) (m₀ : ByteArray) (p : Nat) (marks : ByteArray) (marked : U32Vec) (matched : Nat)
    (hz : ∀ k, marks.get! k ≠ 0 ↔ m₀.get! k ≠ 0) :
    (∀ k, (ffaLoop ws p marks marked matched).1.get! k ≠ 0 ↔ m₀.get! k ≠ 0) ∧
    (ffaLoop ws p marks marked matched).1.size = marks.size ∧
    (ffaLoop ws p marks marked matched).2.2 = matched +
      ((ws.data.toList.drop p).map watchLit).countP (fun o => m₀.get! o.toNat != 0) ∧
    (∀ y ∈ (ffaLoop ws p marks marked matched).2.1.view, y ∈ marked.view ∨ m₀.get! y.toNat ≠ 0) := by
  rw [ffaLoop]
  split
  · rename_i hp
    dsimp only
    split
    · rename_i ht
      have ht' : marks.get! (watchLit (ws.get! p)).toNat ≠ 0 := bne_iff_ne.mp ht
      have hnz := nz_set (v := marks.get! (watchLit (ws.get! p)).toNat ||| 2) (or2_ne _) ht'
      obtain ⟨i1, i2, i3, i4⟩ := ffa_loop ws m₀ (p + 1) _ (marked.push (watchLit (ws.get! p))) (matched + 1)
        (fun k => (hnz k).trans (hz k))
      refine ⟨i1, by rw [i2]; simp, ?_, ?_⟩
      · rw [i3, ws_drop ws p hp, List.map_cons, List.countP_cons]
        have : (m₀.get! (watchLit (ws.get! p)).toNat != 0) = true := bne_iff_ne.mpr ((hz _).mp ht')
        rw [ite_eq_left this]; omega
      · intro y hy
        rcases i4 y hy with h | h
        · rw [U32Vec.view_push, List.mem_append, List.mem_singleton] at h
          rcases h with h | h
          · exact Or.inl h
          · subst h; exact Or.inr ((hz _).mp ht')
        · exact Or.inr h
    · rename_i ht
      have ht' : marks.get! (watchLit (ws.get! p)).toNat = 0 := by simpa using ht
      obtain ⟨i1, i2, i3, i4⟩ := ffa_loop ws m₀ (p + 1) marks marked matched hz
      refine ⟨i1, i2, ?_, i4⟩
      rw [i3, ws_drop ws p hp, List.map_cons, List.countP_cons]
      have : ¬ (m₀.get! (watchLit (ws.get! p)).toNat != 0) = true := by
        rw [bne_iff_ne]; intro h; exact (hz _).mpr h ht'
      rw [ite_eq_right this]; omega
  · rename_i hp
    refine ⟨hz, rfl, ?_, fun y hy => Or.inl hy⟩
    rw [List.drop_eq_nil_of_le (by simp [WVec.size] at hp ⊢; omega)]
    simp
termination_by ws.size - p

theorem fra_loop (ws : WVec) (m₀ : ByteArray) (p : Nat) (marks : ByteArray) (matched : Nat)
    (hz : ∀ k, marks.get! k ≠ 0 ↔ m₀.get! k ≠ 0) :
    (∀ k, (fraLoop ws p marks matched).1.get! k ≠ 0 ↔ m₀.get! k ≠ 0) ∧
    (fraLoop ws p marks matched).1.size = marks.size ∧
    (fraLoop ws p marks matched).2 = matched +
      ((ws.data.toList.drop p).map watchLit).countP (fun o => m₀.get! o.toNat != 0) := by
  rw [fraLoop]
  split
  · rename_i hp
    dsimp only
    split
    · rename_i ht
      have ht' : marks.get! (watchLit (ws.get! p)).toNat = 0 := by simpa using ht
      obtain ⟨i1, i2, i3⟩ := fra_loop ws m₀ (p + 1) marks matched hz
      refine ⟨i1, i2, ?_⟩
      rw [i3, ws_drop ws p hp, List.map_cons, List.countP_cons]
      have : ¬ (m₀.get! (watchLit (ws.get! p)).toNat != 0) = true := by
        rw [bne_iff_ne]; intro h; exact (hz _).mpr h ht'
      rw [ite_eq_right this]; omega
    · rename_i ht
      have ht' : marks.get! (watchLit (ws.get! p)).toNat ≠ 0 := by simpa using ht
      have hc : (m₀.get! (watchLit (ws.get! p)).toNat != 0) = true := bne_iff_ne.mpr ((hz _).mp ht')
      split
      · obtain ⟨i1, i2, i3⟩ := fra_loop ws m₀ (p + 1) marks (matched + 1) hz
        refine ⟨i1, i2, ?_⟩
        rw [i3, ws_drop ws p hp, List.map_cons, List.countP_cons, ite_eq_left hc]; omega
      · have hnz := nz_set (or4_ne (marks.get! (watchLit (ws.get! p)).toNat)) ht'
        obtain ⟨i1, i2, i3⟩ := fra_loop ws m₀ (p + 1) _ (matched + 1) (fun k => (hnz k).trans (hz k))
        refine ⟨i1, by rw [i2]; simp, ?_⟩
        rw [i3, ws_drop ws p hp, List.map_cons, List.countP_cons, ite_eq_left hc]; omega
  · rename_i hp
    refine ⟨hz, rfl, ?_⟩
    rw [List.drop_eq_nil_of_le (by simp [WVec.size] at hp ⊢; omega)]
    simp
termination_by ws.size - p

theorem mip_set {P : Lit → Prop} {m : ByteArray} {y : Lit} (v : UInt8) (hy : P y)
    (h : ∀ k, m.get! k ≠ 0 → ∃ z, P z ∧ z.toNat = k) :
    ∀ k, (m.set! y.toNat v).get! k ≠ 0 → ∃ z, P z ∧ z.toNat = k := by
  intro k hk
  rw [ByteArray.get!_set!] at hk
  split at hk
  · rename_i e; exact ⟨y, hy, e.1⟩
  · exact h k hk

theorem fra_compact (P : Lit → Prop) (notLhs : Lit) (hn : P notLhs) (marked : U32Vec)
    (hm : ∀ y ∈ marked.view, P y) (p : Nat) (kept : U32Vec) (marks : ByteArray)
    (hk : ∀ y ∈ kept.view, P y) (hz : ∀ k, marks.get! k ≠ 0 → ∃ y, P y ∧ y.toNat = k) :
    (∀ y ∈ (fraCompact notLhs marked p kept marks).1.view, P y) ∧
    (∀ k, (fraCompact notLhs marked p kept marks).2.get! k ≠ 0 → ∃ y, P y ∧ y.toNat = k) ∧
    (fraCompact notLhs marked p kept marks).2.size = marks.size := by
  rw [fraCompact]
  split
  · rename_i hp
    have hl : P (marked.get! p) := hm _ (U32Vec.get!_mem_view marked p hp)
    dsimp only
    split
    · obtain ⟨i1, i2, i3⟩ := fra_compact P notLhs hn marked hm (p + 1) kept _ hk (mip_set 1 hn hz)
      exact ⟨i1, i2, by rw [i3]; simp⟩
    · split
      · obtain ⟨i1, i2, i3⟩ := fra_compact P notLhs hn marked hm (p + 1) (kept.push (marked.get! p)) _
          (fun y hy => by
            rw [U32Vec.view_push, List.mem_append, List.mem_singleton] at hy
            rcases hy with hy | hy
            · exact hk y hy
            · rw [hy]; exact hl) (mip_set 3 hl hz)
        exact ⟨i1, i2, by rw [i3]; simp⟩
      · obtain ⟨i1, i2, i3⟩ := fra_compact P notLhs hn marked hm (p + 1) kept _ hk (mip_set 1 hl hz)
        exact ⟨i1, i2, by rw [i3]; simp⟩
  · exact ⟨hk, hz, rfl⟩
termination_by marked.size - p

/-! ### The candidate literals -/

theorem mem_get! (a : Array Lit) (x : Lit) : x ∈ a.toList ↔ ∃ k, k < a.size ∧ a[k]! = x := by
  constructor
  · intro h
    obtain ⟨k, hk, e⟩ := List.getElem_of_mem h
    refine ⟨k, by simpa using hk, ?_⟩
    rw [getElem!_pos a k (by simpa using hk)]; simpa using e
  · rintro ⟨k, hk, rfl⟩
    rw [getElem!_pos a k hk]; exact Array.getElem_mem_toList hk

theorem swap_mem (a : Array Lit) {p r : Nat} (hp : p < a.size) (hr : r < a.size) (hne : r ≠ p) (x : Lit) :
    x ∈ ((a.set! p a[r]!).set! r a[p]!).toList ↔ x ∈ a.toList := by
  rw [mem_get!, mem_get!]
  simp only [Array.size_set!]
  constructor
  · rintro ⟨k, hk, e⟩
    rw [getElem!_set!_ite, getElem!_set!_ite] at e
    simp only [Array.size_set!] at e
    by_cases h1 : r = k
    · rw [ite_eq_left ⟨h1, hr⟩] at e; exact ⟨p, hp, e⟩
    · rw [ite_eq_right (fun h => h1 h.1)] at e
      by_cases h2 : p = k
      · rw [ite_eq_left ⟨h2, hp⟩] at e; exact ⟨r, hr, e⟩
      · rw [ite_eq_right (fun h => h2 h.1)] at e; exact ⟨k, hk, e⟩
  · rintro ⟨k, hk, e⟩
    by_cases h1 : k = p
    · subst h1
      refine ⟨r, hr, ?_⟩
      rw [getElem!_set!_ite]; simp only [Array.size_set!]; rw [ite_eq_left (by simp [hr])]; exact e
    · by_cases h2 : k = r
      · subst h2
        refine ⟨p, hp, ?_⟩
        rw [getElem!_set!_ite, getElem!_set!_ite]; simp only [Array.size_set!]
        rw [ite_eq_right (fun h => hne h.1), ite_eq_left (by simp [hp])]; exact e
      · refine ⟨k, hk, ?_⟩
        rw [getElem!_set!_ite, getElem!_set!_ite]; simp only [Array.size_set!]
        rw [ite_eq_right (fun h => h2 h.1.symm), ite_eq_right (fun h => h1 h.1.symm)]; exact e

theorem get!_mem (a : Array Lit) {k : Nat} (hk : k < a.size) : a[k]! ∈ a.toList :=
  (mem_get! a _).mpr ⟨k, hk, rfl⟩

theorem ea_partition (neg : Array Nat) (arity n : Nat) (L₀ : Array Lit) (hn : n ≤ L₀.size) (p : Nat)
    (lits : Array Lit) (reduced : Nat) (marks : ByteArray) (hr : reduced ≤ p) (hs : lits.size = L₀.size)
    (hm : ∀ x, x ∈ lits.toList ↔ x ∈ L₀.toList)
    (hz : ∀ k, marks.get! k ≠ 0 → ∃ y, (∃ x ∈ L₀.toList, y = NOT x) ∧ y.toNat = k) :
    (eaPartition neg arity n p lits reduced marks).1.size = L₀.size ∧
    (∀ x, x ∈ (eaPartition neg arity n p lits reduced marks).1.toList ↔ x ∈ L₀.toList) ∧
    (∀ k, (eaPartition neg arity n p lits reduced marks).2.2.get! k ≠ 0 →
      ∃ y, (∃ x ∈ L₀.toList, y = NOT x) ∧ y.toNat = k) ∧
    (eaPartition neg arity n p lits reduced marks).2.2.size = marks.size := by
  rw [eaPartition]
  split
  · rename_i hp
    have hpl : p < lits.size := by omega
    have hl : lits[p]! ∈ L₀.toList := (hm _).mp (get!_mem lits hpl)
    have hz' := mip_set (P := fun y => ∃ x ∈ L₀.toList, y = NOT x) (y := NOT lits[p]!) 1 ⟨_, hl, rfl⟩ hz
    dsimp only
    split
    · split
      · rename_i _ hrp
        obtain ⟨i1, i2, i3, i4⟩ := ea_partition neg arity n L₀ hn (p + 1)
          ((lits.set! p lits[reduced]!).set! reduced lits[p]!) (reduced + 1) _ (by omega)
          (by simp [hs]) (fun x => (swap_mem lits hpl (by omega) (by omega) x).trans (hm x)) hz'
        exact ⟨i1, i2, i3, by rw [i4]; simp⟩
      · obtain ⟨i1, i2, i3, i4⟩ := ea_partition neg arity n L₀ hn (p + 1) lits (reduced + 1) _ (by omega)
          hs hm hz'
        exact ⟨i1, i2, i3, by rw [i4]; simp⟩
    · obtain ⟨i1, i2, i3, i4⟩ := ea_partition neg arity n L₀ hn (p + 1) lits reduced _ (by omega) hs hm hz'
      exact ⟨i1, i2, i3, by rw [i4]; simp⟩
  · exact ⟨hs, hm, hz, rfl⟩
termination_by n - p

/-- The candidates of a base clause: the same literals, and marks only on their negations. -/
theorem ea_cands (neg : Array Nat) (lits : Array Lit) (marks : ByteArray) (hz : ∀ k, marks.get! k = 0) :
    (eaCands neg lits marks).1.size = lits.size ∧
    (∀ x, x ∈ (eaCands neg lits marks).1.toList ↔ x ∈ lits.toList) ∧
    (∀ k, (eaCands neg lits marks).2.2.get! k ≠ 0 → ∃ x ∈ (eaCands neg lits marks).1.toList, (NOT x).toNat = k) ∧
    (eaCands neg lits marks).2.2.size = marks.size := by
  obtain ⟨i1, i2, i3, i4⟩ := ea_partition neg (lits.size - 1) lits.size lits (Nat.le_refl _) 0 lits 0 marks
    (Nat.le_refl _) rfl (fun _ => Iff.rfl) (fun k h => absurd (hz k) h)
  have hperm := Sorting.sortArrayRange_perm (smallerNegBinCount neg) (smallerNegBinCount_asymm neg)
    (eaPartition neg (lits.size - 1) lits.size 0 lits 0 marks).1
    (eaPartition neg (lits.size - 1) lits.size 0 lits 0 marks).2.1
    (eaPartition neg (lits.size - 1) lits.size 0 lits 0 marks).1.size (Nat.le_refl _)
  have hmem : ∀ x, x ∈ (eaCands neg lits marks).1.toList ↔ x ∈ lits.toList :=
    fun x => hperm.mem_iff.trans (i2 x)
  refine ⟨?_, hmem, fun k hk => ?_, i4⟩
  · have := hperm.length_eq
    simp only [Array.length_toList] at this
    exact this.trans i1
  · obtain ⟨y, ⟨x, hx, rfl⟩, e⟩ := i3 k hk
    exact ⟨x, (hmem x).mpr hx, e⟩

/-! ### The literals of a base clause -/

theorem ea_lits_some (s : Solver) (neg : Array Nat) (sizeLimit : Nat) (a : Arena) (d : Ref) (i n : Nat)
    (lits : Array Lit) (maxCount : Nat) (b : Bool)
    (h : eaLits s neg sizeLimit a d i n lits maxCount = .inl (some b)) :
    ∃ j, j < n ∧ vTrue (s.value (a.lit d j)) = true := by
  rw [eaLits] at h
  split at h
  · rename_i hi
    dsimp only at h
    split at h
    · exact ea_lits_some s neg sizeLimit a d (i + 1) n lits maxCount b h
    · split at h
      · rename_i ht; exact ⟨i, hi, ht⟩
      · split at h
        · simp at h
        · split at h
          · simp at h
          · exact ea_lits_some s neg sizeLimit a d (i + 1) n _ _ b h
  · simp at h
termination_by n - i

theorem ea_lits_inr (s : Solver) (neg : Array Nat) (sizeLimit : Nat) (a : Arena) (d : Ref) (i n : Nat)
    (lits : Array Lit) (maxCount : Nat) (L : Array Lit) (mc : Nat)
    (h : eaLits s neg sizeLimit a d i n lits maxCount = .inr (L, mc)) :
    (∀ x ∈ L.toList, x ∈ lits.toList ∨ neg[x.toNat]! ≠ 0) ∧
    (∀ j, i ≤ j → j < n → a.lit d j ∈ L.toList ∨ vFalse (s.value (a.lit d j)) = true) ∧
    (∀ x ∈ lits.toList, x ∈ L.toList) := by
  rw [eaLits] at h
  split at h
  · rename_i hi
    dsimp only at h
    split at h
    · rename_i hf
      obtain ⟨i1, i2, i3⟩ := ea_lits_inr s neg sizeLimit a d (i + 1) n lits maxCount L mc h
      refine ⟨i1, fun j hj1 hj2 => ?_, i3⟩
      by_cases e : j = i
      · subst e; exact Or.inr hf
      · exact i2 j (by omega) hj2
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · rename_i hc
            obtain ⟨i1, i2, i3⟩ := ea_lits_inr s neg sizeLimit a d (i + 1) n _ _ L mc h
            refine ⟨fun x hx => ?_, fun j hj1 hj2 => ?_, fun x hx => i3 x (by simp [hx])⟩
            · rcases i1 x hx with h' | h'
              · rw [Array.toList_push, List.mem_append, List.mem_singleton] at h'
                rcases h' with h' | h'
                · exact Or.inl h'
                · subst h'; exact Or.inr (by simpa using hc)
              · exact Or.inr h'
            · by_cases e : j = i
              · subst e; exact Or.inl (i3 _ (by simp))
              · exact i2 j (by omega) hj2
  · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    refine ⟨fun x hx => Or.inl hx, fun j hj1 hj2 => absurd hj2 (by omega), fun x hx => hx⟩
termination_by n - i

/-- A live irredundant base clause without its root-false literals is implied. -/
theorem base_implied {u s : Solver} (hR : Root Φ u) (hF : EF u s) {d : Ref}
    (hd : d ∈ u.arena.chain 0 u.arena.sizeWards) (hg : s.arena.garbage d = false)
    (hr : s.arena.redundant d = false) {L : List Lit}
    (hL : ∀ j, j < (s.arena.size d).toNat → s.arena.lit d j ∈ L ∨ vFalse (s.value (s.arena.lit d j)) = true) :
    Implied Φ L := by
  have hl : u.arena.Layout := hR.inv.inv.layout
  obtain ⟨f1, -, f3⟩ := hF.gset.flags hd
  obtain ⟨-, -, g3⟩ := hF.gset.size hl hd
  have hgu : u.arena.garbage d = false := by
    cases e : u.arena.garbage d
    · rfl
    · rw [f3 e] at hg; cases hg
  have hru : u.arena.redundant d = false := by rw [← f1]; exact hr
  have hirr : u.InIrrDB (u.clauseL d) := Or.inl ⟨d, ⟨hd, hgu⟩, hru, rfl⟩
  refine Sub.implied hR.inv.inv (Or.inr ⟨u.clauseL d, hirr, fun x hx => ?_⟩)
  have hx' : x ∈ s.arena.litsL d := by rw [g3]; exact hx
  unfold Arena.litsL at hx'
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx'
  rw [List.mem_range] at hj
  rcases hL j hj with h | h
  · exact Or.inl h
  · right
    have hf : u.IsFalse (s.arena.lit d j) :=
      (isFalse_iff_vFalse u _).mpr (by rw [stripE_value hF.st] at h; exact h)
    have ht : u.IsTrue (NOT (s.arena.lit d j)) :=
      (hR.inv.inv.core.valCons _).1.mpr (by rw [NOT_NOT]; exact hf)
    refine ⟨ht, ?_⟩
    have := hR.inv.inv.levelOK.trueLe _ ht
    rw [hR.lvl] at this; simpa using this

/-! ### Counting the matched binary watches -/

/-- Matching at least `arity` saved binary watches of `NOT lhs` matches all the other candidate
  literals, since the watched literals are distinct. -/
theorem count_all {B : List (Lit × Lit)} (hlt : ∀ p ∈ B, p.1 < p.2) {lhs : Lit} {L : Array Lit}
    (hl : lhs ∈ L.toList) (h3 : 3 ≤ L.size) (hnd : (oth (NOT lhs).toNat B).Nodup) {m : ByteArray}
    (hz : ∀ k, m.get! k ≠ 0 → ∃ x ∈ L.toList, (NOT x).toNat = k)
    (hc : L.size - 1 ≤ (oth (NOT lhs).toNat B).countP (fun o => m.get! o.toNat != 0)) :
    ∀ x ∈ L.toList, x ≠ lhs → NOT x ∈ oth (NOT lhs).toNat B := by
  intro x₀ hx₀ hne
  refine Classical.byContradiction fun hno => ?_
  have hF := hnd.filter (fun o => m.get! o.toNat != 0)
  have hsub : ∀ o ∈ (oth (NOT lhs).toNat B).filter (fun o => m.get! o.toNat != 0),
      o ∈ ((L.toList.map NOT).erase (NOT lhs)).erase (NOT x₀) := by
    intro o ho
    rw [List.mem_filter] at ho
    obtain ⟨ho1, ho2⟩ := ho
    obtain ⟨x, hx, e⟩ := hz _ (bne_iff_ne.mp ho2)
    have hoe : o = NOT x := toNat_inj e.symm
    have hne1 : o ≠ NOT lhs := by
      obtain ⟨p, hp, hp'⟩ := mem_oth.mp ho1
      have hlt' := hlt p hp
      intro h
      rcases hp' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [toNat_inj e1, e2, h] at hlt'; exact UInt32.lt_irrefl _ hlt'
      · rw [toNat_inj e1, e2, h] at hlt'; exact UInt32.lt_irrefl _ hlt'
    have hne2 : o ≠ NOT x₀ := fun h => hno (h ▸ ho1)
    rw [List.mem_erase_of_ne hne2, List.mem_erase_of_ne hne1]
    exact List.mem_map.mpr ⟨x, hx, hoe.symm⟩
  have hlen := nodup_len_le hF hsub
  have h1 : NOT lhs ∈ L.toList.map NOT := List.mem_map.mpr ⟨lhs, hl, rfl⟩
  have h2 : NOT x₀ ∈ (L.toList.map NOT).erase (NOT lhs) :=
    (List.mem_erase_of_ne (fun h => hne (NOT_inj h))).mpr (List.mem_map.mpr ⟨x₀, hx₀, rfl⟩)
  have hLs : L.toList.length = L.size := Array.length_toList
  rw [List.length_erase_of_mem h2, List.length_erase_of_mem h1, List.length_map, hLs] at hlen
  rw [List.countP_eq_length_filter] at hc
  omega

theorem rhs_fold (lhs y : Lit) (l : List Lit) : ∀ (acc : Array Lit),
    y ∈ (l.foldl (fun acc lit => if lhs != lit then acc.push (NOT lit) else acc) acc).toList ↔
      y ∈ acc.toList ∨ ∃ x ∈ l, x ≠ lhs ∧ y = NOT x := by
  induction l with
  | nil => intro acc; simp
  | cons z l ih =>
    intro acc
    rw [List.foldl_cons, ih]
    by_cases hz : lhs = z
    · subst hz
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, List.mem_cons]
      constructor
      · rintro (h | ⟨x, hx, h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨x, Or.inr hx, h1, h2⟩
      · rintro (h | ⟨x, hx | hx, h1, h2⟩)
        · exact Or.inl h
        · exact absurd hx h1
        · exact Or.inr ⟨x, hx, h1, h2⟩
    · have hb : (lhs != z) = true := bne_iff_ne.mpr hz
      simp only [hb, ite_true, Array.toList_push, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((h | h) | ⟨x, hx, h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨z, Or.inl rfl, fun e => hz e.symm, h⟩
        · exact Or.inr ⟨x, Or.inr hx, h1, h2⟩
      · rintro (h | ⟨x, hx | hx, h1, h2⟩)
        · exact Or.inl (Or.inl h)
        · subst hx; exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨x, hx, h1, h2⟩

theorem newAndRhs_mem' (c : Closure) (lhs y : Lit) :
    y ∈ (newAndRhs c lhs).toList ↔ ∃ x ∈ c.lits.toList, x ≠ lhs ∧ y = NOT x := by
  unfold newAndRhs
  rw [← Array.foldl_toList, rhs_fold]
  simp

/-- The AND gate of a base clause all of whose other literals have a saved binary clause with
  the negated LHS. -/
theorem and_sem {u : Solver} {B : List (Lit × Lit)} (hB : ∀ p ∈ B, BinE Φ u p) {c : Closure} {lhs : Lit}
    (himp : Implied Φ c.lits.toList)
    (hall : ∀ x ∈ c.lits.toList, x ≠ lhs → NOT x ∈ oth (NOT lhs).toNat B) :
    ∀ β, Φ β → litVal β lhs = gateOut β AND_GATE (newAndRhs c lhs) := by
  intro β hβ
  have hbin : ∀ x ∈ c.lits.toList, x ≠ lhs → litVal β lhs = true → litVal β (NOT x) = true := by
    intro x hx hne ht
    obtain ⟨p, hp, hp'⟩ := mem_oth.mp (hall x hx hne)
    obtain ⟨z, hz, hv⟩ := (hB p hp).imp β hβ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hp' with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have e1' : p.1 = NOT lhs := toNat_inj e1
      rcases hz with rfl | rfl
      · rw [e1', litVal_NOT, ht] at hv; cases hv
      · rw [e2] at hv; exact hv
    · have e1' : p.2 = NOT lhs := toNat_inj e1
      rcases hz with rfl | rfl
      · rw [e2] at hv; exact hv
      · rw [e1', litVal_NOT, ht] at hv; cases hv
  unfold gateOut
  rw [ite_eq_left rfl]
  cases hl : litVal β lhs
  · obtain ⟨x, hx, hv⟩ := himp β hβ
    have hne : x ≠ lhs := fun h => by rw [h, hl] at hv; cases hv
    symm
    rw [Bool.eq_false_iff]
    intro hall'
    rw [List.all_eq_true] at hall'
    have := hall' (NOT x) ((newAndRhs_mem' c lhs _).mpr ⟨x, hx, hne, rfl⟩)
    rw [litVal_NOT, hv] at this; cases this
  · symm
    rw [List.all_eq_true]
    intro y hy
    obtain ⟨x, hx, hne, rfl⟩ := (newAndRhs_mem' c lhs y).mp hy
    exact hbin x hx hne hl

/-! ### The states of the extraction -/

/-- A refutation. -/
def Ref0 (Φ : (Nat → Bool) → Prop) (s : Solver) : Prop :=
  (¬ ∃ β, Φ β) ∧ s.level = 0 ∧ s.terminationFlagged = false

/-- The saved binary clauses `B` and their watches `W`. -/
structure AF (Φ : (Nat → Bool) → Prop) (u : Solver) (B : List (Lit × Lit)) (W : Array WVec) : Prop where
  bins : ∀ p ∈ B, BinE Φ u p
  nd : B.Nodup
  wl : ∀ l : Lit, l.toNat < 2 * u.vars.toNat → (W[l.toNat]!).data.toList.map watchLit = oth l.toNat B

/-- The candidate literals `L` of a base clause. -/
structure BF (Φ : (Nat → Bool) → Prop) (u : Solver) (L : Array Lit) : Prop where
  imp : Implied Φ L.toList
  lit : ∀ x ∈ L.toList, LitE u x
  size : 3 ≤ L.size

/-- The state of the LHS loop of a base clause with the candidates `L`: marks only on the
  negated candidates, analyzed literals among them. -/
structure LS (Φ : (Nat → Bool) → Prop) (u : Solver) (W : Array WVec) (neg : Array Nat) (L : Array Lit)
    (c : Closure) (s : Solver) : Prop where
  ec : EC Φ u c s
  w : s.watches = W
  neg : c.negbincount = neg
  lits : c.lits = L
  mrk : ∀ k, s.marks.get! k ≠ 0 → ∃ x ∈ L.toList, (NOT x).toNat = k
  msz : s.marks.size = u.marks.size
  ana : ∀ y ∈ s.analyzed.view, ∃ x ∈ L.toList, y = NOT x

/-- `LS` or a refutation. -/
def LO (Φ : (Nat → Bool) → Prop) (u : Solver) (W : Array WVec) (neg : Array Nat) (L : Array Lit)
    (c : Closure) (s : Solver) : Prop :=
  (s.inconsistent = true → Ref0 Φ s) ∧ (s.inconsistent = false → LS Φ u W neg L c s)

theorem ec_scr {u s : Solver} {c : Closure} (h : EC Φ u c s) (m : ByteArray) (a : U32Vec) :
    EC Φ u c { s with marks := m, analyzed := a } :=
  { h with fr := h.fr.of_strip rfl rfl rfl rfl }

theorem ec_lits {u s : Solver} {c : Closure} (h : EC Φ u c s) (L : Array Lit) : EC Φ u { c with lits := L } s :=
  ⟨h.root, h.fr, ⟨h.ci.rsize, h.ci.repr, h.ci.tab, h.ci.gates⟩, h.bins, h.bcomp, h.lits, h.shape, h.links, h.rneg,
    h.itec, h.occ, h.xnd, h.wsz, h.whigh, h.occb, h.sch, h.hd, h.sched, h.watching, h.schd⟩

theorem ec_neg {u s : Solver} {c : Closure} (h : EC Φ u c s) (n : Array Nat) :
    EC Φ u { c with negbincount := n } s :=
  ⟨h.root, h.fr, ⟨h.ci.rsize, h.ci.repr, h.ci.tab, h.ci.gates⟩, h.bins, h.bcomp, h.lits, h.shape, h.links, h.rneg,
    h.itec, h.occ, h.xnd, h.wsz, h.whigh, h.occb, h.sch, h.hd, h.sched, h.watching, h.schd⟩

theorem view_nil {a : U32Vec} (h : a.size = 0) : a.view = [] :=
  List.eq_nil_of_length_eq_zero (by rw [U32Vec.length_view]; exact h)

/-- The semantics of a found AND gate. -/
theorem gate_ok {u : Solver} {B : List (Lit × Lit)} {W : Array WVec} {L : Array Lit} (hA : AF Φ u B W)
    (hF : BF Φ u L) {lhs : Lit} (hl : lhs ∈ L.toList) {c : Closure} (hc : c.lits = L) {m : ByteArray}
    (hz : ∀ k, m.get! k ≠ 0 → ∃ x ∈ L.toList, (NOT x).toNat = k)
    (hcnt : L.size - 1 ≤ ((W[(NOT lhs).toNat]!).data.toList.map watchLit).countP (fun o => m.get! o.toNat != 0)) :
    ∀ β, Φ β → litVal β lhs = gateOut β AND_GATE (newAndRhs c lhs) := by
  have hlt : ∀ p ∈ B, p.1 < p.2 := fun p hp => (hA.bins p hp).lt
  have hv : (NOT lhs).toNat < 2 * u.vars.toNat := validLit_lt (validLit_not (hF.lit _ hl).valid)
  rw [hA.wl _ hv] at hcnt
  have hall := count_all hlt hl hF.size (oth_nodup _ B hA.nd hlt) hz hcnt
  rw [← hc] at hall
  exact and_sem hA.bins (by rw [hc]; exact hF.imp) hall

/-- The marking loop of `find_first_and_gate`. -/
abbrev ffaR (s : Solver) (lhs : Lit) : ByteArray × U32Vec × Nat :=
  ffaLoop (s.watchesOf (NOT lhs)) 0 s.marks s.analyzed 0

theorem ffa_eq (c : Closure) (s : Solver) (lhs : Lit) (h : c.FfaPre s lhs) :
    c.findFirstAndGate s lhs h =
      if hm : (ffaR s lhs).2.2 < c.lits.size - 1 then
        (none, c, { s with marks := (ffaR s lhs).1, analyzed := (ffaR s lhs).2.1 })
      else c.newAndGate { s with marks := (ffaR s lhs).1, analyzed := (ffaR s lhs).2.1 } lhs (h hm) := rfl

theorem ffa_spec {u : Solver} {B : List (Lit × Lit)} {W : Array WVec} {neg : Array Nat} {L : Array Lit}
    (hA : AF Φ u B W) (hF : BF Φ u L) {lhs : Lit} (hl : lhs ∈ L.toList) {c : Closure} {s : Solver}
    (hS : LS Φ u W neg L c s) :
    c.FfaPre s lhs ∧ ∀ h, LO Φ u W neg L (c.findFirstAndGate s lhs h).2.1 (c.findFirstAndGate s lhs h).2.2 := by
  obtain ⟨i1, i2, i3, i4⟩ := ffa_loop (s.watchesOf (NOT lhs)) s.marks 0 s.marks s.analyzed 0 (fun _ => Iff.rfl)
  have hws : s.watchesOf (NOT lhs) = W[(NOT lhs).toNat]! := by unfold watchesOf; rw [hS.w]
  have hlhs : LitE u lhs := hF.lit _ hl
  have hlits : ∀ x ∈ c.lits.toList, LitE u x := by rw [hS.lits]; exact hF.lit
  have hsem : ¬ (ffaR s lhs).2.2 < c.lits.size - 1 →
      ∀ β, Φ β → litVal β lhs = gateOut β AND_GATE (newAndRhs c lhs) := by
    intro hm
    rw [hS.lits] at hm
    refine gate_ok hA hF hl hS.lits hS.mrk ?_
    rw [← hws]
    have : (ffaR s lhs).2.2 = _ := i3
    rw [List.drop_zero, Nat.zero_add] at this
    omega
  have hec := ec_scr hS.ec (ffaR s lhs).1 (ffaR s lhs).2.1
  have hana : ∀ y ∈ (ffaR s lhs).2.1.view, ∃ x ∈ L.toList, y = NOT x := by
    intro y hy
    rcases i4 y hy with h | h
    · exact hS.ana y h
    · obtain ⟨x, hx, e⟩ := hS.mrk _ h
      exact ⟨x, hx, toNat_inj e.symm⟩
  refine ⟨fun hm => (newAndE_spec hec hlhs hlits (hsem hm)).1, fun h => ?_⟩
  rw [ffa_eq]
  split
  · refine ⟨fun hi => absurd hi (by rw [show ({ s with marks := (ffaR s lhs).1, analyzed := (ffaR s lhs).2.1 } :
      Solver).inconsistent = s.inconsistent from rfl, hS.ec.inc]; simp), fun _ => ⟨hec, hS.w, hS.neg, hS.lits,
      fun k hk => hS.mrk k ((i1 k).mp hk), by rw [i2]; exact hS.msz, hana⟩⟩
  · rename_i hm
    obtain ⟨o1, o2, o3⟩ := (newAndE_spec hec hlhs hlits (hsem hm)).2 (h hm)
    refine ⟨o1.1, fun hi => ⟨o1.2 hi, by rw [o2.watches]; exact hS.w, by rw [o3.neg]; exact hS.neg,
      by rw [o3.lits]; exact hS.lits, ?_, by rw [o2.marks, i2]; exact hS.msz, by rw [o2.ana]; exact hana⟩⟩
    rw [o2.marks]; exact fun k hk => hS.mrk k ((i1 k).mp hk)

/-- The matching loop of `find_remaining_and_gate`. -/
abbrev fraR (s : Solver) (lhs : Lit) : ByteArray × Nat := fraLoop (s.watchesOf (NOT lhs)) 0 s.marks 0

/-- The compaction loop of `find_remaining_and_gate`. -/
abbrev fraK (s : Solver) (lhs : Lit) : U32Vec × ByteArray :=
  fraCompact (NOT lhs) s.analyzed 0 U32Vec.empty (fraR s lhs).1

theorem fra_eq (c : Closure) (s : Solver) (lhs : Lit) (h : c.FraPre s lhs) :
    c.findRemainingAndGate s lhs h =
      if h1 : s.marks.get! (NOT lhs).toNat < 2 then (none, c, s)
      else if hm : (fraR s lhs).2 < c.lits.size - 1 then
        (none, c, { s with marks := (fraK s lhs).2, analyzed := (fraK s lhs).1 })
      else c.newAndGate { s with marks := (fraK s lhs).2, analyzed := (fraK s lhs).1 } lhs (h h1 hm) := rfl

theorem fra_spec {u : Solver} {B : List (Lit × Lit)} {W : Array WVec} {neg : Array Nat} {L : Array Lit}
    (hA : AF Φ u B W) (hF : BF Φ u L) {lhs : Lit} (hl : lhs ∈ L.toList) {c : Closure} {s : Solver}
    (hS : LS Φ u W neg L c s) :
    c.FraPre s lhs ∧ ∀ h, LO Φ u W neg L (c.findRemainingAndGate s lhs h).2.1 (c.findRemainingAndGate s lhs h).2.2 := by
  obtain ⟨i1, i2, i3⟩ := fra_loop (s.watchesOf (NOT lhs)) s.marks 0 s.marks 0 (fun _ => Iff.rfl)
  have hP : ∀ k, (fraR s lhs).1.get! k ≠ 0 → ∃ y, (∃ x ∈ L.toList, y = NOT x) ∧ y.toNat = k := by
    intro k hk
    obtain ⟨x, hx, e⟩ := hS.mrk k ((i1 k).mp hk)
    exact ⟨NOT x, ⟨x, hx, rfl⟩, e⟩
  obtain ⟨k1, k2, k3⟩ := fra_compact (fun y => ∃ x ∈ L.toList, y = NOT x) (NOT lhs) ⟨lhs, hl, rfl⟩ s.analyzed
    hS.ana 0 U32Vec.empty (fraR s lhs).1 (by rw [view_nil rfl]; simp) hP
  have hws : s.watchesOf (NOT lhs) = W[(NOT lhs).toNat]! := by unfold watchesOf; rw [hS.w]
  have hlhs : LitE u lhs := hF.lit _ hl
  have hlits : ∀ x ∈ c.lits.toList, LitE u x := by rw [hS.lits]; exact hF.lit
  have hsem : ¬ (fraR s lhs).2 < c.lits.size - 1 →
      ∀ β, Φ β → litVal β lhs = gateOut β AND_GATE (newAndRhs c lhs) := by
    intro hm
    rw [hS.lits] at hm
    refine gate_ok hA hF hl hS.lits hS.mrk ?_
    rw [← hws]
    have : (fraR s lhs).2 = _ := i3
    rw [List.drop_zero, Nat.zero_add] at this
    omega
  have hec := ec_scr hS.ec (fraK s lhs).2 (fraK s lhs).1
  have hmk : ∀ k, (fraK s lhs).2.get! k ≠ 0 → ∃ x ∈ L.toList, (NOT x).toNat = k := by
    intro k hk
    obtain ⟨y, ⟨x, hx, rfl⟩, e⟩ := k2 k hk
    exact ⟨x, hx, e⟩
  have hsz : (fraK s lhs).2.size = u.marks.size := by rw [k3, i2]; exact hS.msz
  refine ⟨fun h1 hm => (newAndE_spec hec hlhs hlits (hsem hm)).1, fun h => ?_⟩
  rw [fra_eq]
  split
  · exact ⟨fun hi => absurd hi (by rw [hS.ec.inc]; simp), fun _ => hS⟩
  split
  · refine ⟨fun hi => absurd hi (by rw [show ({ s with marks := (fraK s lhs).2, analyzed := (fraK s lhs).1 } :
      Solver).inconsistent = s.inconsistent from rfl, hS.ec.inc]; simp), fun _ =>
      ⟨hec, hS.w, hS.neg, hS.lits, hmk, hsz, k1⟩⟩
  · rename_i h1 hm
    obtain ⟨o1, o2, o3⟩ := (newAndE_spec hec hlhs hlits (hsem hm)).2 (h h1 hm)
    refine ⟨o1.1, fun hi => ⟨o1.2 hi, by rw [o2.watches]; exact hS.w, by rw [o3.neg]; exact hS.neg,
      by rw [o3.lits]; exact hS.lits, by rw [o2.marks]; exact hmk, by rw [o2.marks]; exact hsz,
      by rw [o2.ana]; exact k1⟩⟩

/-- The LHS loop of `extract_and_gates_with_base_clause`. -/
theorem lhs_spec {u : Solver} {B : List (Lit × Lit)} {W : Array WVec} {neg : Array Nat} {L : Array Lit}
    (hA : AF Φ u B W) (hF : BF Φ u L) (d : Ref) (p : Nat) (first : Bool) (c : Closure) (s : Solver)
    (hO : LO Φ u W neg L c s) :
    LhsPre L d p first c s ∧ ∀ h, LO Φ u W neg L (eaLhsLoop L d p first c s h).1 (eaLhsLoop L d p first c s h).2 := by
  constructor
  · rw [LhsPre.eq_1]
    intro hp hi _
    have hS := hO.2 (by simpa using hi)
    have hl : L[p]! ∈ L.toList := get!_mem L hp
    refine ⟨fun _ => ?_, fun _ _ => ?_⟩
    · obtain ⟨f1, f2⟩ := ffa_spec hA hF hl hS
      exact ⟨f1, fun h => (lhs_spec hA hF d (p + 1) false _ _ (f2 h)).1⟩
    · obtain ⟨f1, f2⟩ := fra_spec hA hF hl hS
      exact ⟨f1, fun h => (lhs_spec hA hF d (p + 1) false _ _ (f2 h)).1⟩
  · intro h
    rw [eaLhsLoop]
    dsimp only
    split
    · rename_i hp
      have hl : L[p]! ∈ L.toList := get!_mem L hp
      split
      · exact hO
      · rename_i hi
        split
        · exact hO
        · split
          · exact (lhs_spec hA hF d (p + 1) false _ _ ((ffa_spec hA hF hl (hO.2 (by simpa using hi))).2 _)).2 _
          · split
            · exact hO
            · exact (lhs_spec hA hF d (p + 1) false _ _ ((fra_spec hA hF hl (hO.2 (by simpa using hi))).2 _)).2 _
    · exact hO
termination_by L.size - p

/-- The state between base clauses: clean marks, no analyzed literals. -/
structure OS (Φ : (Nat → Bool) → Prop) (u : Solver) (W : Array WVec) (neg : Array Nat) (c : Closure) (s : Solver) :
    Prop where
  ec : EC Φ u c s
  w : s.watches = W
  neg : c.negbincount = neg
  marks : ∀ j, s.marks.get! j = 0
  msz : s.marks.size = u.marks.size
  ana : s.analyzed.size = 0

/-- `OS` or a refutation. -/
def OO (Φ : (Nat → Bool) → Prop) (u : Solver) (W : Array WVec) (neg : Array Nat) (c : Closure) (s : Solver) :
    Prop :=
  (s.inconsistent = true → Ref0 Φ s) ∧ (s.inconsistent = false → OS Φ u W neg c s)

theorem clear_fold (l : List Lit) : ∀ (m : ByteArray),
    (l.foldl (fun m lit => m.set! (NOT lit).toNat 0) m).size = m.size ∧
    ∀ j, (l.foldl (fun m lit => m.set! (NOT lit).toNat 0) m).get! j =
      if ∃ x ∈ l, (NOT x).toNat = j then 0 else m.get! j := by
  induction l with
  | nil => intro m; exact ⟨rfl, fun j => by simp⟩
  | cons x l ih =>
    intro m
    rw [List.foldl_cons]
    obtain ⟨i1, i2⟩ := ih (m.set! (NOT x).toNat 0)
    refine ⟨by rw [i1]; simp, fun j => ?_⟩
    rw [i2]
    by_cases h1 : ∃ y ∈ l, (NOT y).toNat = j
    · rw [ite_eq_left h1, ite_eq_left (let ⟨y, hy, e⟩ := h1; ⟨y, List.mem_cons_of_mem _ hy, e⟩)]
    · rw [ite_eq_right h1]
      by_cases h2 : (NOT x).toNat = j
      · rw [ite_eq_left ⟨x, List.mem_cons_self, h2⟩, ByteArray.get!_set!]
        split
        · rfl
        · rename_i h3
          exact ByteArray.get!_oob m j (fun h => h3 ⟨h2, h2 ▸ h⟩)
      · have h3 : ¬ ∃ y ∈ x :: l, (NOT y).toNat = j := by
          rintro ⟨y, hy, e⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact h2 e
          · exact h1 ⟨y, hy, e⟩
        rw [ite_eq_right h3, ByteArray.get!_set!_ne _ _ _ _ h2]

/-- The end of a base clause: the marks of the negated candidates are cleared. -/
theorem fin_eab {u : Solver} {W : Array WVec} {neg : Array Nat} {L : Array Lit} {R : Closure × Solver}
    (hlo : LO Φ u W neg L R.1 R.2) :
    OO Φ u W neg R.1 { R.2 with
      marks := R.1.lits.foldl (fun m lit => m.set! (NOT lit).toNat 0) R.2.marks
      analyzed := R.2.analyzed.clear } := by
  refine ⟨fun hi => hlo.1 hi, fun hi => ?_⟩
  have hL := hlo.2 hi
  obtain ⟨c1, c2⟩ := clear_fold R.1.lits.toList R.2.marks
  rw [Array.foldl_toList] at c1 c2
  refine ⟨ec_scr hL.ec _ _, hL.w, hL.neg, fun j => ?_, by rw [c1]; exact hL.msz, ?_⟩
  · show (R.1.lits.foldl (fun m lit => m.set! (NOT lit).toNat 0) R.2.marks).get! j = 0
    rw [c2 j]
    split
    · rfl
    · rename_i hn
      refine Classical.byContradiction fun hne => ?_
      obtain ⟨x, hx, e⟩ := hL.mrk j hne
      exact hn ⟨x, by rw [hL.lits]; exact hx, e⟩
  · show (R.2.analyzed.clear).size = 0
    unfold U32Vec.clear; rw [U32Vec.size_shrink]; simp

/-- `extract_and_gates_with_base_clause`. -/
theorem eab_spec {u : Solver} {B : List (Lit × Lit)} {W : Array WVec} {neg : Array Nat} (hA : AF Φ u B W)
    (hN : ∀ l : Lit, neg[l.toNat]! ≠ 0 → ∃ p ∈ B, p.1 = NOT l ∨ p.2 = NOT l)
    {d : Ref} (hd : d ∈ u.arena.chain 0 u.arena.sizeWards) {c : Closure} {s : Solver} (hS : OS Φ u W neg c s)
    (hr : s.arena.redundant d = false) (hg : s.arena.garbage d = false) :
    c.EabPre s d ∧
      ∀ h, OO Φ u W neg (c.extractAndGatesWithBaseClause s d h).1 (c.extractAndGatesWithBaseClause s d h).2 := by
  have hR := hS.ec.root
  have hcore : u.Core := hR.inv.inv.core
  have hOS : OO Φ u W neg c s := ⟨fun hi => absurd hi (by rw [hS.ec.inc]; simp), fun _ => hS⟩
  have base : ∀ lits mc, eaLits s c.negbincount (min s.options.congruenceandarity MAX_ARITY + 1) s.arena d 0
      (s.arena.size d).toNat #[] 0 = .inr (lits, mc) → ¬ lits.size < 3 →
      BF Φ u (eaCands c.negbincount lits s.marks).1 ∧
      LO Φ u W neg (eaCands c.negbincount lits s.marks).1 { c with lits := (eaCands c.negbincount lits s.marks).1 }
        { s with marks := (eaCands c.negbincount lits s.marks).2.2 } := by
    intro lits mc he h3
    obtain ⟨a1, a2, -⟩ := ea_lits_inr _ _ _ _ _ _ _ _ _ _ _ he
    obtain ⟨e1, e2, e3, e4⟩ := ea_cands c.negbincount lits s.marks hS.marks
    refine ⟨⟨?_, ?_, by rw [e1]; omega⟩, ⟨fun hi => absurd hi (by
      rw [show ({ s with marks := (eaCands c.negbincount lits s.marks).2.2 } : Solver).inconsistent = s.inconsistent
        from rfl, hS.ec.inc]; simp), fun _ =>
      ⟨ec_scr (ec_lits hS.ec _) _ s.analyzed, hS.w, hS.neg, rfl, e3, by rw [e4]; exact hS.msz,
        by rw [view_nil hS.ana]; simp⟩⟩⟩
    · have := base_implied hR hS.ec.fr hd hg hr (L := lits.toList) (fun j hj => a2 j (Nat.zero_le _) hj)
      intro β hβ
      obtain ⟨x, hx, hv⟩ := this β hβ
      exact ⟨x, (e2 x).mpr hx, hv⟩
    · intro x hx
      rcases a1 x ((e2 x).mp hx) with h | h
      · simp at h
      · rw [hS.neg] at h
        obtain ⟨p, hp, hp'⟩ := hN x h
        have hb := hA.bins p hp
        have hn : LitE u (NOT x) := by
          rcases hp' with e | e
          · rw [← e]; exact hb.l1
          · rw [← e]; exact hb.l2
        have := litE_not hcore hn
        rwa [NOT_NOT] at this
  refine ⟨fun lits mc he h1 _ => (lhs_spec hA (base lits mc he h1).1 d _ true _ _ (base lits mc he h1).2).1,
    fun h => ?_⟩
  unfold extractAndGatesWithBaseClause
  dsimp only
  split
  · rename_i he
    obtain ⟨j, hj, ht⟩ := ea_lits_some _ _ _ _ _ _ _ _ _ _ he
    have hl : u.arena.Layout := hR.inv.inv.layout
    have hlv : s.arena.Layout := hS.ec.fr.gset.layout hl
    have hdv : d ∈ s.arena.chain 0 s.arena.sizeWards := by rw [hS.ec.fr.gset.chain hl]; exact hd
    have hst := ((CLFr.refl s).step hlv hdv hg hr hj ht).strip
    have hf := EF.garbage hl hS.ec.fr hd hg hr hj ht
    have em : (s.markClauseAsGarbage d).marks = s.marks := by have := congrArg Solver.marks hst; simp only [strip] at this; exact this
    have ew : (s.markClauseAsGarbage d).watches = s.watches := by
      have := congrArg Solver.watches hst; simp only [strip] at this; exact this
    have ea : (s.markClauseAsGarbage d).analyzed = s.analyzed := by
      have := congrArg Solver.analyzed hst; simp only [strip] at this; exact this
    have ewt : (s.markClauseAsGarbage d).watching = s.watching := by
      have := congrArg Solver.watching hst; simp only [strip] at this; exact this
    have ei : (s.markClauseAsGarbage d).inconsistent = s.inconsistent := by
      have := congrArg Solver.inconsistent hst; simp only [strip] at this; exact this
    refine ⟨fun hi => absurd hi (by rw [ei, hS.ec.inc]; simp), fun _ => ⟨{ hS.ec with
        fr := hf
        wsz := by rw [ew]; exact hS.ec.wsz
        whigh := by rw [ew]; exact hS.ec.whigh
        watching := by rw [ewt]; exact hS.ec.watching }, ew.trans hS.w, hS.neg, by rw [em]; exact hS.marks,
      by rw [em]; exact hS.msz, by rw [ea]; exact hS.ana⟩⟩
  · exact hOS
  · rename_i lits mc he
    split
    · exact hOS
    · split
      · exact hOS
      · rename_i h1 h2
        exact fin_eab ((lhs_spec hA (base lits mc he h1).1 d _ true _ _ (base lits mc he h1).2).2 _)

/-- The clause loop of `extract_and_gates`. -/
theorem eag_spec {u : Solver} {B : List (Lit × Lit)} {W : Array WVec} {neg : Array Nat} (hA : AF Φ u B W)
    (hN : ∀ l : Lit, neg[l.toNat]! ≠ 0 → ∃ p ∈ B, p.1 = NOT l ∨ p.2 = NOT l) (last : Ref) :
    ∀ (ds : List Ref) (c : Closure) (s : Solver), (∀ d ∈ ds, d ∈ u.arena.chain 0 u.arena.sizeWards) →
      OO Φ u W neg c s → EagPre last ds c s ∧ ∀ h, OO Φ u W neg (eagLoop last ds c s h).1 (eagLoop last ds c s h).2
  | [], _, _, _, hO => ⟨trivial, fun _ => hO⟩
  | d :: ds, c, s, hds, hO => by
    have ih := eag_spec hA hN last ds
    have hds' : ∀ x ∈ ds, x ∈ u.arena.chain 0 u.arena.sizeWards := fun x hx => hds x (List.mem_cons_of_mem _ hx)
    have hd := hds d List.mem_cons_self
    constructor
    · intro _ h2 _
      have hS := hO.2 (by simpa using h2)
      refine ⟨(ih c s hds' hO).1, fun h4 h5 => ?_⟩
      obtain ⟨e1, e2⟩ := eab_spec hA hN hd hS (by simpa using h4) (by simpa using h5)
      exact ⟨e1, fun h => (ih _ _ hds' (e2 h)).1⟩
    · intro h
      rw [eagLoop]
      split
      · exact hO
      split
      · exact hO
      split
      · exact hO
      split
      · exact (ih c s hds' hO).2 _
      split
      · exact (ih c s hds' hO).2 _
      rename_i h1 h2 h3 h4 h5
      have hS := hO.2 (by simpa using h2)
      exact (ih _ _ hds' ((eab_spec hA hN hd hS (by simpa using h4) (by simpa using h5)).2 _)).2 _

theorem flush_fold (l : List Nat) : ∀ (w : Array WVec),
    (l.foldl (fun w k => w.set! k WVec.empty) w).size = w.size ∧
    (∀ j, j ∉ l → (l.foldl (fun w k => w.set! k WVec.empty) w)[j]! = w[j]!) ∧
    (∀ j, j ∈ l → ((l.foldl (fun w k => w.set! k WVec.empty) w)[j]!).data.size = 0) := by
  induction l with
  | nil => intro w; exact ⟨rfl, fun _ _ => rfl, fun j hj => absurd hj List.not_mem_nil⟩
  | cons x l ih =>
    intro w
    rw [List.foldl_cons]
    obtain ⟨i1, i2, i3⟩ := ih (w.set! x WVec.empty)
    refine ⟨by rw [i1]; simp, fun j hj => ?_, fun j hj => ?_⟩
    · rw [List.mem_cons, not_or] at hj
      rw [i2 j hj.2, Array.getElem!_set!_ne _ _ _ _ (Ne.symm hj.1)]
    · by_cases hl : j ∈ l
      · exact i3 j hl
      · rw [i2 j hl]
        have e : j = x := by
          rcases List.mem_cons.mp hj with e | e
          · exact e
          · exact absurd e hl
        subst e
        rw [getElem!_set!_ite]
        split
        · rfl
        · rename_i hn
          rw [getElem!_neg w j (fun h => hn ⟨rfl, h⟩)]; rfl

/-- The end of `extract_and_gates`: the watches of the literals are flushed. -/
theorem fin_and {u : Solver} {W : Array WVec} {neg : Array Nat} (hm2 : 2 * u.vars.toNat ≤ u.marks.size)
    {e : Closure × Solver} (hE : OO Φ u W neg e.1 e.2) :
    EO Φ u { e.1 with negbincount := #[] } e.2.flushAllConnected := by
  refine ⟨fun hi => hE.1 hi, fun hi => ?_⟩
  have hS := hE.2 hi
  obtain ⟨f1, f2, f3⟩ := flush_fold (List.range (2 * e.2.vars.toNat)) e.2.watches
  have hv : e.2.vars = u.vars := stripE_vars hS.ec.fr.st
  have hwf : e.2.flushAllConnected.watches =
      (List.range (2 * e.2.vars.toNat)).foldl (fun w l => w.set! l WVec.empty) e.2.watches := rfl
  exact { toEC := { ec_neg hS.ec #[] with
            fr := hS.ec.fr.of_strip rfl rfl rfl rfl
            wsz := by rw [hwf, f1]; exact hS.ec.wsz
            whigh := fun l hl => by
              rw [hwf, f2 l (by rw [List.mem_range, hv]; omega)]; exact hS.ec.whigh l hl
            watching := hS.ec.watching }
          marks := ⟨hS.marks, by show 2 * e.2.vars.toNat ≤ e.2.marks.size; rw [hv, hS.msz]; exact hm2⟩
          ana := hS.ana
          wlow := fun l hl => by rw [hwf]; exact f3 l (by rw [List.mem_range, hv]; exact hl)
          msz := hS.msz }

end CAnd

open Solver

variable {Φ : (Nat → Bool) → Prop}

/-- `extract_and_gates`. -/
theorem and_spec {u v : Solver} {c : Closure} (h : EI Φ u c v) (hnd : c.binaries.toList.Nodup) :
    c.AndPre v ∧ ∀ ha, EO Φ u (c.extractAndGates v ha).1 (c.extractAndGates v ha).2 := by
  have hR := h.root
  have hws := hR.inv.inv.ws
  have hvars : v.vars = u.vars := stripE_vars h.fr.st
  have hN32 : 2 * u.vars.toNat < 2 ^ 31 := by have := hws.varsBound; omega
  have hwsz : 2 * u.vars.toNat ≤ v.watches.size := by rw [h.wsz]; exact hws.watchesSize
  have hm2 : 2 * u.vars.toNat ≤ u.marks.size := by rw [← h.msz, ← hvars]; exact h.marks.2
  have hB : ∀ p ∈ c.binaries.toList, BinE Φ u p := h.bins
  have hBl : ∀ p ∈ c.binaries.toList, p.1.toNat < 2 * u.vars.toNat ∧ p.2.toNat < 2 * u.vars.toNat :=
    fun p hp => ⟨Solver.validLit_lt (hB p hp).l1.valid, Solver.validLit_lt (hB p hp).l2.valid⟩
  have hA : CAnd.AF Φ u c.binaries.toList (c.binaries.toList.foldl CAnd.wstep v.watches) := by
    refine ⟨hB, hnd, fun l hl => ?_⟩
    rw [CAnd.wfold_get _ _ _ (by omega)]
    have h0 : (v.watches[l.toNat]!).data.toList = [] :=
      List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact h.wlow _ hl)
    rw [h0, List.nil_append, List.map_map]
    have : ∀ o ∈ CAnd.oth l.toNat c.binaries.toList, (watchLit ∘ binaryWatch) o = id o := by
      intro o ho
      obtain ⟨p, hp, hp'⟩ := CAnd.mem_oth.mp ho
      have hlt : o.toNat < 2 ^ 31 := by
        rcases hp' with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · have := (hBl p hp).2; omega
        · have := (hBl p hp).1; omega
      exact CAnd.wlb o hlt
    rw [List.map_congr_left this, List.map_id]
  have hN : ∀ l : Lit, (c.binaries.toList.foldl CAnd.nstep (Array.replicate (2 * v.vars.toNat) 0))[l.toNat]! ≠ 0 →
      ∃ p ∈ c.binaries.toList, p.1 = NOT l ∨ p.2 = NOT l := fun l hl => CAnd.neg_get l hl
  have hO : CAnd.OO Φ u (c.binaries.toList.foldl CAnd.wstep v.watches)
      (c.binaries.toList.foldl CAnd.nstep (Array.replicate (2 * v.vars.toNat) 0))
      (c.initAndGateExtraction v).1 (c.initAndGateExtraction v).2 := by
    rw [CAnd.init_eq]
    refine ⟨fun hi => absurd hi (by
      rw [show ({ v with watches := c.binaries.toList.foldl CAnd.wstep v.watches } : Solver).inconsistent =
        v.inconsistent from rfl, h.toEC.inc]; simp), fun _ => ⟨?_, rfl, rfl, h.marks.1, h.msz, h.ana⟩⟩
    exact { CAnd.ec_neg h.toEC _ with
      fr := h.fr.of_strip rfl rfl rfl rfl
      wsz := by show (c.binaries.toList.foldl CAnd.wstep v.watches).size = _; rw [CAnd.wfold_size]; exact h.wsz
      whigh := fun l hl => by
        show (c.binaries.toList.foldl CAnd.wstep v.watches)[l]! = _
        rw [CAnd.wfold_get_ne _ _ _ (fun p hp => ⟨by have := (hBl p hp).1; omega, by have := (hBl p hp).2; omega⟩)]
        exact h.whigh l hl
      watching := h.watching }
  have hds : ∀ d ∈ ((c.initAndGateExtraction v).2.arena.clauseRefsFrom 0).toList,
      d ∈ u.arena.chain 0 u.arena.sizeWards := by
    intro d hd
    rw [CAnd.init_eq] at hd
    have := Arena.mem_clauseRefsFrom hd
    rw [h.fr.gset.chain hR.inv.inv.layout] at this
    exact this
  have E := CAnd.eag_spec hA hN (c.initAndGateExtraction v).2.lastIrredundant _ _ _ hds hO
  refine ⟨fun _ => E.1, fun ha => ?_⟩
  unfold extractAndGates
  split
  · exact ⟨fun hi => absurd hi (by rw [h.toEC.inc]; simp), fun _ => h⟩
  · rename_i h1
    exact CAnd.fin_and hm2 (E.2 (ha h1))

end Closure
end LeanKissat
