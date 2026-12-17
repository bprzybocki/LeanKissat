import LeanKissat.Proofs.CongPrimE

/-!
# Congruence closure: ITE gate extraction (`extract_ite_gates`)

The irredundant ternary clauses are connected; for every literal `cond`, the conditional
equivalences `cond → (lhs = thenLit)` (two ternary clauses) are matched with the ones of
`NOT cond`, which gives the ITE gate `lhs = cond ? thenLit : elseLit` (`new_ite_gate`).

* `init_ite_gate_extraction` marks satisfied irredundant clauses as garbage (`EF.garbage`) and
  connects irredundant clauses with exactly three unassigned and no true literal (`TernU`) to
  the watch lists of their literals (`TW`). The watch lists of the literals are empty before.
* A large watch of an unassigned literal `lit` gives the two other unassigned literals `a, b` of
  its clause, a conditional binary clause `lit ∨ a ∨ b` (`Q`, up to root-false literals).
* Two conditional binary clauses `lit ∨ p ∨ o` and `lit ∨ ¬p ∨ ¬o` give a conditional
  equivalence `(x, y)`: the clauses `lit ∨ x ∨ ¬y` and `lit ∨ ¬x ∨ y` (`PP`). The pair search
  only needs the groups of equal first literals (`groupEnd`) and the soundness of the binary
  search (`findSecond`); sorting permutes the pairs.
* `merge_condeq` matches an equivalence `(lhs, then)` of `¬cond → ...` (pairs of `NOT cond`) with
  `(lhs, else)` of the pairs of `cond`: the four clauses are the ones of the ITE gate.
* The watches, the arena and the scratch fields are kept by `new_ite_gate` (`EStep`), and
  `kissat_flush_all_connected` empties the watch lists of the literals at the end.
-/

namespace LeanKissat
namespace Closure
open Solver

variable {Φ : (Nat → Bool) → Prop}

namespace CIte

/-! ### Conditional binary clauses and equivalences -/

/-- The conditional binary clause `lit ∨ a ∨ b` of literals of the extraction. -/
def Q (u : Solver) (lit a b : Lit) : Prop := Sub u [lit, a, b] ∧ LitE u a ∧ LitE u b

/-- The conditional equivalence `¬lit → x = y`: the clauses `lit ∨ x ∨ ¬y` and `lit ∨ ¬x ∨ y`. -/
def PP (u : Solver) (lit x y : Lit) : Prop := Q u lit x (NOT y) ∧ Q u lit (NOT x) y

theorem Q.symm {u : Solver} {lit a b : Lit} (h : Q u lit a b) : Q u lit b a := by
  refine ⟨h.1.weaken (fun x hx => ?_), h.2.2, h.2.1⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with rfl | rfl | rfl <;> simp

theorem PP.swap {u : Solver} {lit x y : Lit} (h : PP u lit x y) : PP u lit y x := ⟨h.2.symm, h.1.symm⟩

theorem PP.neg {u : Solver} {lit x y : Lit} (h : PP u lit x y) : PP u lit (NOT y) (NOT x) := by
  refine ⟨?_, ?_⟩
  · rw [NOT_NOT]; exact h.1.symm
  · rw [NOT_NOT]; exact h.2.symm

theorem PP.of_neg {u : Solver} {lit p o : Lit} (h1 : Q u lit p o) (h2 : Q u lit (NOT p) (NOT o)) :
    PP u lit (NOT p) o := ⟨h2, by rw [NOT_NOT]; exact h1⟩

theorem PP.of_pos {u : Solver} {lit p o : Lit} (h1 : Q u lit p o) (h2 : Q u lit (NOT p) (NOT o)) :
    PP u lit p (NOT o) := ⟨by rw [NOT_NOT]; exact h1, h2⟩

/-! ### The pair search of `extract_condeq_pairs` -/

theorem groupEnd_get (bins : Array (Lit × Lit)) (lit : Lit) (q : Nat) :
    ∀ j, q ≤ j → j < groupEnd bins lit q → j < bins.size ∧ bins[j]!.1 = lit := by
  rw [groupEnd]
  split
  · split
    · rename_i h1 h2
      intro j hj1 hj2
      by_cases e : j = q
      · subst e; exact ⟨h1, beq_iff_eq.mp h2⟩
      · exact groupEnd_get bins lit (q + 1) j (by omega) hj2
    · intro j h1 h2; omega
  · intro j h1 h2; omega
termination_by bins.size - q

theorem groupEnd_le (bins : Array (Lit × Lit)) (lit : Lit) (q : Nat) (hq : q ≤ bins.size) :
    groupEnd bins lit q ≤ bins.size := by
  rw [groupEnd]
  split
  · split
    · exact groupEnd_le bins lit (q + 1) (by omega)
    · exact hq
  · exact hq
termination_by bins.size - q

theorem findSecond_true (pairs : Array (Lit × Lit)) (lit : Lit) (l r : Nat)
    (h : findSecond pairs lit l r = true) : ∃ m, l ≤ m ∧ m < r ∧ pairs[m]!.2 = lit := by
  rw [findSecond] at h
  split at h
  · rename_i hlr
    dsimp only at h
    split at h
    · obtain ⟨m, h1, h2, h3⟩ := findSecond_true pairs lit _ r h
      exact ⟨m, by omega, h2, h3⟩
    · split at h
      · obtain ⟨m, h1, h2, h3⟩ := findSecond_true pairs lit l _ h
        exact ⟨m, h1, by omega, h3⟩
      · rename_i h1 h2
        refine ⟨l + (r - l) / 2, by omega, by omega, ?_⟩
        have a1 : ¬ pairs[l + (r - l) / 2]!.2 < lit := h1
        have a2 : ¬ pairs[l + (r - l) / 2]!.2 > lit := h2
        rw [UInt32.lt_iff_toNat_lt] at a1
        rw [GT.gt, UInt32.lt_iff_toNat_lt] at a2
        exact UInt32.toNat_inj.mp (by omega)
  · cases h
termination_by r - l

theorem skipNegated_some (pairs : Array (Lit × Lit)) (p : Nat) :
    ∀ q, skipNegated pairs p = some q → q < pairs.size := by
  intro q h
  rw [skipNegated] at h
  split at h
  · split at h
    · cases h; assumption
    · exact skipNegated_some pairs (p + 1) q h
  · cases h
termination_by pairs.size - p

section Search
variable {u : Solver} {lit : Lit}

/-- `search_condeq`: the conditional equivalences of a positive and a negative group. -/
theorem searchCondeq_spec (pairs : Array (Lit × Lit))
    (hQ : ∀ i, i < pairs.size → Q u lit pairs[i]!.1 pairs[i]!.2)
    (pL : Lit) (pb pe : Nat) (nL : Lit) (nb ne : Nat)
    (hP : ∀ k, pb ≤ k → k < pe → k < pairs.size ∧ pairs[k]!.1 = pL)
    (hN : ∀ m, nb ≤ m → m < ne → m < pairs.size ∧ pairs[m]!.1 = nL) (hnl : nL = NOT pL)
    (condeq : Array (Lit × Lit)) (hc : ∀ p ∈ condeq.toList, PP u lit p.1 p.2) :
    ∀ p ∈ (searchCondeq pairs pL pb pe nL nb ne condeq).toList, PP u lit p.1 p.2 := by
  unfold searchCondeq
  have H : ∀ (L : List Nat), (∀ k ∈ L, k < pe - pb) → ∀ (acc : Array (Lit × Lit)),
      (∀ p ∈ acc.toList, PP u lit p.1 p.2) →
      ∀ p ∈ (L.foldl (fun condeq k =>
        let other := pairs[pb + k]!.2
        let notOther := NOT other
        if findSecond pairs notOther nb ne then
          let (first, second) := if NEGATED pL then (nL, other) else (pL, notOther)
          let condeq := condeq.push (first, second)
          if NEGATED second then condeq.push (NOT second, NOT first) else condeq.push (second, first)
        else condeq) acc).toList, PP u lit p.1 p.2 := by
    intro L
    induction L with
    | nil => intro _ acc hacc; exact hacc
    | cons k L ih =>
      intro hL acc hacc
      rw [List.foldl_cons]
      apply ih (fun k' hk' => hL k' (List.mem_cons_of_mem _ hk'))
      have hk := hL k List.mem_cons_self
      dsimp only
      split
      · rename_i hf
        obtain ⟨m, hm1, hm2, hm3⟩ := findSecond_true pairs _ nb ne hf
        obtain ⟨hks, hk1⟩ := hP (pb + k) (by omega) (by omega)
        obtain ⟨hms, hm1'⟩ := hN m hm1 hm2
        have q1 : Q u lit pL pairs[pb + k]!.2 := by have := hQ _ hks; rw [hk1] at this; exact this
        have q2 : Q u lit (NOT pL) (NOT pairs[pb + k]!.2) := by
          have := hQ _ hms; rw [hm1', hm3, hnl] at this; exact this
        have hpp : PP u lit (if NEGATED pL then (nL, pairs[pb + k]!.2) else (pL, NOT pairs[pb + k]!.2)).1
            (if NEGATED pL then (nL, pairs[pb + k]!.2) else (pL, NOT pairs[pb + k]!.2)).2 := by
          split
          · rw [hnl]; exact PP.of_neg q1 q2
          · exact PP.of_pos q1 q2
        generalize (if NEGATED pL then (nL, pairs[pb + k]!.2) else (pL, NOT pairs[pb + k]!.2)) = fs at hpp
        obtain ⟨f1, f2⟩ := fs
        dsimp only at hpp ⊢
        have hpush : ∀ p ∈ (acc.push (f1, f2)).toList, PP u lit p.1 p.2 := by
          intro p hp
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact hacc p hp
          · exact hpp
        split
        · intro p hp
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact hpush p (by simpa using hp)
          · exact hpp.neg
        · intro p hp
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact hpush p (by simpa using hp)
          · exact hpp.swap
      · exact hacc
  exact H _ (fun k hk => List.mem_range.mp hk) condeq hc

/-- The main loop of `extract_condeq_pairs`. -/
theorem ecpLoop_spec (pairs : Array (Lit × Lit))
    (hQ : ∀ i, i < pairs.size → Q u lit pairs[i]!.1 pairs[i]!.2) :
    ∀ (posBegin : Nat) (condeq : Array (Lit × Lit)), (∀ p ∈ condeq.toList, PP u lit p.1 p.2) →
      ∀ p ∈ (ecpLoop pairs posBegin condeq).toList, PP u lit p.1 p.2 := by
  intro posBegin condeq hc
  rw [ecpLoop]
  split
  · rename_i hb
    dsimp only
    have hge := groupEnd_ge pairs pairs[posBegin]!.1 (posBegin + 1)
    have hle := groupEnd_le pairs pairs[posBegin]!.1 (posBegin + 1) (by omega)
    split
    · exact hc
    · rename_i hne
      have hne' : groupEnd pairs pairs[posBegin]!.1 (posBegin + 1) ≠ pairs.size := by simpa using hne
      split
      · split
        · exact hc
        · rename_i pb' hs
          have := skipNegated_ge _ _ pb' hs
          exact ecpLoop_spec pairs hQ pb' condeq hc
      · rename_i hnext
        have hnext' : pairs[groupEnd pairs pairs[posBegin]!.1 (posBegin + 1)]!.1 = NOT pairs[posBegin]!.1 := by
          simpa using hnext
        have hc' := (by
          have hPg : ∀ k, posBegin ≤ k → k < groupEnd pairs pairs[posBegin]!.1 (posBegin + 1) →
              k < pairs.size ∧ pairs[k]!.1 = pairs[posBegin]!.1 := by
            intro k h1 h2
            by_cases e : k = posBegin
            · subst e; exact ⟨hb, rfl⟩
            · exact groupEnd_get pairs _ (posBegin + 1) k (by omega) h2
          have hNg : ∀ m, groupEnd pairs pairs[posBegin]!.1 (posBegin + 1) ≤ m →
              m < groupEnd pairs (NOT pairs[posBegin]!.1) (groupEnd pairs pairs[posBegin]!.1 (posBegin + 1) + 1) →
              m < pairs.size ∧ pairs[m]!.1 = NOT pairs[posBegin]!.1 := by
            intro m h1 h2
            by_cases e : m = groupEnd pairs pairs[posBegin]!.1 (posBegin + 1)
            · subst e; exact ⟨by omega, hnext'⟩
            · exact groupEnd_get pairs _ _ m (by omega) h2
          exact And.intro hPg hNg :
          (∀ k, posBegin ≤ k → k < groupEnd pairs pairs[posBegin]!.1 (posBegin + 1) →
              k < pairs.size ∧ pairs[k]!.1 = pairs[posBegin]!.1) ∧
          (∀ m, groupEnd pairs pairs[posBegin]!.1 (posBegin + 1) ≤ m →
              m < groupEnd pairs (NOT pairs[posBegin]!.1) (groupEnd pairs pairs[posBegin]!.1 (posBegin + 1) + 1) →
              m < pairs.size ∧ pairs[m]!.1 = NOT pairs[posBegin]!.1))
        obtain ⟨hPg, hNg⟩ := hc'
        have hsearch : ∀ p ∈ (if groupEnd pairs pairs[posBegin]!.1 (posBegin + 1) - posBegin ≤
              groupEnd pairs (NOT pairs[posBegin]!.1) (groupEnd pairs pairs[posBegin]!.1 (posBegin + 1) + 1) -
                groupEnd pairs pairs[posBegin]!.1 (posBegin + 1) then
            searchCondeq pairs pairs[posBegin]!.1 posBegin (groupEnd pairs pairs[posBegin]!.1 (posBegin + 1))
              (NOT pairs[posBegin]!.1) (groupEnd pairs pairs[posBegin]!.1 (posBegin + 1))
              (groupEnd pairs (NOT pairs[posBegin]!.1) (groupEnd pairs pairs[posBegin]!.1 (posBegin + 1) + 1)) condeq
          else searchCondeq pairs (NOT pairs[posBegin]!.1) (groupEnd pairs pairs[posBegin]!.1 (posBegin + 1))
              (groupEnd pairs (NOT pairs[posBegin]!.1) (groupEnd pairs pairs[posBegin]!.1 (posBegin + 1) + 1))
              pairs[posBegin]!.1 posBegin (groupEnd pairs pairs[posBegin]!.1 (posBegin + 1)) condeq).toList,
            PP u lit p.1 p.2 := by
          split
          · exact searchCondeq_spec pairs hQ _ _ _ _ _ _ hPg hNg rfl condeq hc
          · exact searchCondeq_spec pairs hQ _ _ _ _ _ _ hNg hPg (by rw [NOT_NOT]) condeq hc
        generalize (if groupEnd pairs pairs[posBegin]!.1 (posBegin + 1) - posBegin ≤
              groupEnd pairs (NOT pairs[posBegin]!.1) (groupEnd pairs pairs[posBegin]!.1 (posBegin + 1) + 1) -
                groupEnd pairs pairs[posBegin]!.1 (posBegin + 1) then
            searchCondeq pairs pairs[posBegin]!.1 posBegin (groupEnd pairs pairs[posBegin]!.1 (posBegin + 1))
              (NOT pairs[posBegin]!.1) (groupEnd pairs pairs[posBegin]!.1 (posBegin + 1))
              (groupEnd pairs (NOT pairs[posBegin]!.1) (groupEnd pairs pairs[posBegin]!.1 (posBegin + 1) + 1)) condeq
          else searchCondeq pairs (NOT pairs[posBegin]!.1) (groupEnd pairs pairs[posBegin]!.1 (posBegin + 1))
              (groupEnd pairs (NOT pairs[posBegin]!.1) (groupEnd pairs pairs[posBegin]!.1 (posBegin + 1) + 1))
              pairs[posBegin]!.1 posBegin (groupEnd pairs pairs[posBegin]!.1 (posBegin + 1)) condeq) = cq at hsearch
        have hge2 := groupEnd_ge pairs (NOT pairs[posBegin]!.1) (groupEnd pairs pairs[posBegin]!.1 (posBegin + 1) + 1)
        split
        · exact hsearch
        · split
          · exact hsearch
          · rename_i pb' hs
            have := skipNegated_ge _ _ pb' hs
            exact ecpLoop_spec pairs hQ pb' cq hsearch
  · exact hc
termination_by posBegin => pairs.size - posBegin
decreasing_by all_goals omega

theorem extractCondeqPairs_spec (pairs : Array (Lit × Lit))
    (hQ : ∀ i, i < pairs.size → Q u lit pairs[i]!.1 pairs[i]!.2) :
    ∀ p ∈ (extractCondeqPairs pairs #[]).toList, PP u lit p.1 p.2 := by
  unfold extractCondeqPairs
  split
  · intro p hp; simp at hp
  · exact ecpLoop_spec pairs hQ _ #[] (fun p hp => by simp at hp)

theorem sortPairs_mem (pairs : Array (Lit × Lit)) (x : Lit × Lit) :
    x ∈ (sortPairs pairs).toList ↔ x ∈ pairs.toList := by
  unfold sortPairs
  split
  · exact (Sorting.sortArray_perm _ _ _).mem_iff
  · exact ((Radix.radixSortArray64_perm _ _).trans (Radix.radixSortArray64_perm _ _)).mem_iff

theorem get_of_mem {pairs : Array (Lit × Lit)} {R : Lit × Lit → Prop} (h : ∀ p ∈ pairs.toList, R p) :
    ∀ i, i < pairs.size → R pairs[i]! := by
  intro i hi
  rw [getElem!_pos pairs i hi]
  exact h _ (Array.getElem_mem_toList hi)

end Search

/-! ### `copy_conditional_equivalences` -/

/-- The inner loop of `copy_conditional_equivalences` skips the assigned literals and `lit`. -/
theorem fs_fold_filter (val : Lit → Value) (lit : Lit) :
    ∀ (L : List Lit) (fs : Lit × Lit),
      L.foldl (fun (fs : Lit × Lit) other =>
        if (val other != 0 || other == lit) = true then fs
        else if (fs.1 == INVALID_LIT) = true then (other, fs.2) else (fs.1, other)) fs =
      (L.filter (fun o => !(val o != 0 || o == lit))).foldl (fun (fs : Lit × Lit) other =>
        if (fs.1 == INVALID_LIT) = true then (other, fs.2) else (fs.1, other)) fs := by
  intro L
  induction L with
  | nil => intro fs; rfl
  | cons o L ih =>
    intro fs
    rw [List.foldl_cons, List.filter_cons]
    cases h : (val o != 0 || o == lit)
    · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true, List.foldl_cons]
      exact ih _
    · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
      exact ih _

theorem copy_pair (s : Solver) (lit : Lit) (d : Ref) (x y : Lit) (hx : x ≠ INVALID_LIT)
    (hf : (s.arena.litsL d).filter (fun o => !(s.value o != 0 || o == lit)) = [x, y]) :
    (List.range (s.arena.size d).toNat).foldl (fun (fs : Lit × Lit) i =>
          if (s.value (s.arena.lit d i) != 0 || s.arena.lit d i == lit) = true then fs
          else if (fs.1 == INVALID_LIT) = true then (s.arena.lit d i, fs.2) else (fs.1, s.arena.lit d i))
        (INVALID_LIT, INVALID_LIT) = (x, y) := by
  rw [← List.foldl_map (f := s.arena.lit d)
    (g := fun (fs : Lit × Lit) other =>
        if (s.value other != 0 || other == lit) = true then fs
        else if (fs.1 == INVALID_LIT) = true then (other, fs.2) else (fs.1, other))]
  have e : (List.range (s.arena.size d).toNat).map (s.arena.lit d) = s.arena.litsL d := rfl
  rw [e, fs_fold_filter, hf]
  have hx' : (x == INVALID_LIT) = false := by simpa using hx
  simp only [List.foldl_cons, List.foldl_nil, beq_self_eq_true, ite_true, hx', Bool.false_eq_true, ite_false]

/-- `copy_conditional_equivalences`: the pairs of the large watches. -/
theorem copy_spec (s : Solver) (lit : Lit) (ws : WVec) {R : Lit × Lit → Prop}
    (hw : ∀ w ∈ ws.data.toList, watchIsBinary w = false →
      ∃ x y, x ≠ INVALID_LIT ∧ R (if x < y then (x, y) else (y, x)) ∧
        (s.arena.litsL (watchRef w)).filter (fun o => !(s.value o != 0 || o == lit)) = [x, y]) :
    ∀ p ∈ (copyCondEquivalences s lit ws).toList, R p := by
  unfold copyCondEquivalences
  have H : ∀ (L : List Nat), (∀ k ∈ L, k < ws.size) → ∀ (acc : Array (Lit × Lit) × Bool),
      (∀ p ∈ acc.1.toList, R p) →
      ∀ p ∈ (L.foldl (fun (acc : Array (Lit × Lit) × Bool) p =>
        let (condbin, stop) := acc
        if stop then acc
        else
          let w := ws.get! p
          if watchIsBinary w then (condbin, true)
          else
            let d := watchRef w
            let (first, second) := (List.range (s.arena.size d).toNat).foldl (fun (fs : Lit × Lit) i =>
              let other := s.arena.lit d i
              if s.value other != 0 || other == lit then fs
              else if fs.1 == INVALID_LIT then (other, fs.2) else (fs.1, other)) (INVALID_LIT, INVALID_LIT)
            let pair := if first < second then (first, second) else (second, first)
            (condbin.push pair, false)) acc).1.toList, R p := by
    intro L
    induction L with
    | nil => intro _ acc hacc; exact hacc
    | cons k L ih =>
      intro hL acc hacc
      rw [List.foldl_cons]
      apply ih (fun k' hk' => hL k' (List.mem_cons_of_mem _ hk'))
      have hk := hL k List.mem_cons_self
      obtain ⟨cb, st⟩ := acc
      dsimp only
      split
      · exact hacc
      · split
        · exact hacc
        · rename_i hb
          have hmem : ws.get! k ∈ ws.data.toList := by
            show ws.data[k]! ∈ ws.data.toList
            rw [getElem!_pos ws.data k hk]; exact Array.getElem_mem_toList hk
          obtain ⟨x, y, hx, hr, hf⟩ := hw _ hmem (by simpa using hb)
          rw [copy_pair s lit _ x y hx hf]
          intro p hp
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact hacc p hp
          · exact hr
  exact H _ (fun k hk => List.mem_range.mp hk) (#[], false) (fun p hp => by simp at hp)

/-! ### The connected ternary clauses -/

/-- A ternary candidate of `init_ite_gate_extraction`: a live irredundant clause of `u` without true
  literals and with exactly three unassigned literals. -/
def TernU (u : Solver) (d : Ref) : Prop :=
  u.LiveRef d ∧ u.arena.redundant d = false ∧ (∀ z ∈ u.clauseL d, ¬ u.IsTrue z) ∧
    ((u.clauseL d).filter (fun o => u.value o == 0)).length = 3

/-- The watch lists of the literals hold large watches of ternary candidates containing the
  literal, with the literals of `u` in the arena `A`. -/
def TW (u : Solver) (A : Arena) (W : Array WVec) : Prop :=
  ∀ l : Lit, l.toNat < 2 * u.vars.toNat → ∀ w ∈ (W[l.toNat]!).data.toList,
    ∃ d, w = largeWatch d ∧ d ∈ u.arena.chain 0 u.arena.sizeWards ∧ TernU u d ∧ l ∈ u.clauseL d ∧
      A.litsL d = u.clauseL d

theorem litE_of_db {u : Solver} (hS : SearchInv Φ u) {c : List Lit} (hc : u.InDB c) {x : Lit} (hx : x ∈ c)
    (hv : u.ValidLit x) (h0 : u.value x = 0) : LitE u x := by
  refine ⟨hv, h0, ?_⟩
  have hN := hS.act.db c hc x hx hv
  have hun : ¬ u.IsTrue x ∧ ¬ u.IsFalse x := by
    unfold IsTrue IsFalse; unfold value at h0; rw [h0]; exact ⟨by decide, by decide⟩
  have hA := asgF_of_unassigned hS.inv.core hun
  unfold nvF at hN; rw [hA] at hN
  cases e : actF u.flags (IDX x).toNat
  · rw [e] at hN; simp at hN
  · rfl

theorem LitE.neg {u : Solver} (hc : u.Core) {x : Lit} (h : LitE u x) : LitE u (NOT x) := by
  refine ⟨validLit_not h.valid, ?_, by rw [IDX_NOT]; exact h.act⟩
  have := unassigned_of_value hc h.unas false
  simp only [Bool.false_eq_true, ite_false] at this
  exact (value_zero hc _).mpr this

theorem LitE.ne_invalid {u : Solver} (hS : SearchInv Φ u) {x : Lit} (h : LitE u x) : x ≠ INVALID_LIT := by
  intro e
  have h1 := validLit_lt h.valid
  have h2 := hS.inv.ws.varsBound
  rw [e] at h1
  have : INVALID_LIT.toNat = 2 ^ 32 - 1 := rfl
  omega

theorem filter_eq (val : Lit → Value) (l : Lit) (L : List Lit) :
    L.filter (fun o => !(val o != 0 || o == l)) = (L.filter (fun o => val o == 0)).filter (fun o => o != l) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro o _
  cases h1 : (val o == 0) <;> cases h2 : (o == l) <;> simp [bne, h1, h2]

/-- The two other unassigned literals of a ternary candidate with the unassigned literal `l`. -/
theorem tern_pair {u : Solver} (hR : Root Φ u) {d : Ref} (hd : TernU u d) {l : Lit} (hl : l ∈ u.clauseL d)
    (h0 : u.value l = 0) :
    ∃ x y, Q u l x y ∧ (u.clauseL d).filter (fun o => !(u.value o != 0 || o == l)) = [x, y] := by
  have hS := hR.inv
  have hco := hS.inv.core
  obtain ⟨-, hnd, -, -, -, -, hval⟩ := hS.inv.ws.live d hd.1
  have hF0nd : ((u.clauseL d).filter (fun o => u.value o == 0)).Nodup := hnd.sublist List.filter_sublist
  have hlF0 : l ∈ (u.clauseL d).filter (fun o => u.value o == 0) := List.mem_filter.mpr ⟨hl, by simp [h0]⟩
  have hlen : ((u.clauseL d).filter (fun o => !(u.value o != 0 || o == l))).length = 2 := by
    rw [filter_eq, ← List.Nodup.erase_eq_filter hF0nd, List.length_erase_of_mem hlF0, hd.2.2.2]
  have hmem : ∀ z, z ∈ (u.clauseL d).filter (fun o => !(u.value o != 0 || o == l)) ↔
      z ∈ u.clauseL d ∧ u.value z = 0 ∧ z ≠ l := by
    intro z
    rw [List.mem_filter]
    cases h1 : (u.value z == 0) <;> cases h2 : (z == l) <;> simp_all [bne]
  generalize hF : (u.clauseL d).filter (fun o => !(u.value o != 0 || o == l)) = F at hlen hmem
  match F, hlen with
  | [x, y], _ =>
    have hx := (hmem x).mp (by simp)
    have hy := (hmem y).mp (by simp)
    have hdb : u.InDB (u.clauseL d) := Or.inl ⟨d, hd.1, rfl⟩
    refine ⟨x, y, ⟨Or.inr ⟨u.clauseL d, Or.inl ⟨d, hd.1, hd.2.1, rfl⟩, fun z hz => ?_⟩,
      litE_of_db hS hdb hx.1 (hval x hx.1) hx.2.1, litE_of_db hS hdb hy.1 (hval y hy.1) hy.2.1⟩, rfl⟩
    by_cases hz0 : u.value z = 0
    · by_cases ezl : z = l
      · exact Or.inl (by rw [ezl]; simp)
      · have := (hmem z).mpr ⟨hz, hz0, ezl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        exact Or.inl (by rcases this with rfl | rfl <;> simp)
    · have hT : u.IsTrue (NOT z) := by
        have hT : ¬ u.IsTrue z := hd.2.2.1 z hz
        have hFz : u.IsFalse z := by
          by_cases hFz : u.IsFalse z
          · exact hFz
          · exact absurd ((value_zero hco z).mpr ⟨hT, hFz⟩) hz0
        exact (hco.valCons (NOT z)).1.mpr (by rw [NOT_NOT]; exact hFz)
      refine Or.inr ⟨hT, ?_⟩
      have := hS.inv.levelOK.trueLe (NOT z) hT
      rw [hR.lvl] at this
      simpa using this

/-- A large watch of an unassigned literal `l` gives a conditional binary clause. -/
theorem watch_pair {u : Solver} (hR : Root Φ u) {A : Arena} {W : Array WVec} (hT : TW u A W) {s : Solver}
    (hA : s.arena = A) (hv : ∀ x, s.value x = u.value x) {l : Lit} (hl : LitE u l) :
    ∀ w ∈ (W[l.toNat]!).data.toList, watchIsBinary w = false →
      ∃ x y, x ≠ INVALID_LIT ∧ Q u l (if x < y then (x, y) else (y, x)).1 (if x < y then (x, y) else (y, x)).2 ∧
        (s.arena.litsL (watchRef w)).filter (fun o => !(s.value o != 0 || o == l)) = [x, y] := by
  intro w hw _
  obtain ⟨d, rfl, hd, hT', hld, hAL⟩ := hT l (validLit_lt hl.valid) w hw
  have hr : watchRef (largeWatch d) = d := watchRef_largeWatch d (ref_lt_of_mem hR.inv.inv.layout hd)
  rw [hr, hA, hAL]
  have hfe : (u.clauseL d).filter (fun o => !(s.value o != 0 || o == l)) =
      (u.clauseL d).filter (fun o => !(u.value o != 0 || o == l)) := by
    apply List.filter_congr; intro o _; rw [hv]
  rw [hfe]
  obtain ⟨x, y, hq, hf⟩ := tern_pair hR hT' hld hl.unas
  refine ⟨x, y, LitE.ne_invalid hR.inv hq.2.1, ?_, hf⟩
  split
  · exact hq
  · exact hq.symm

/-- `find_conditional_equivalences`: the conditional equivalences of an unassigned literal. -/
theorem findCondEq_spec {u : Solver} (hR : Root Φ u) {A : Arena} {W : Array WVec} (hT : TW u A W) {s : Solver}
    (hA : s.arena = A) (hW : s.watches = W) (hv : ∀ x, s.value x = u.value x) {l : Lit} (hl : LitE u l) :
    ∀ p ∈ (findCondEquivalences s l (s.watchesOf l)).toList, PP u l p.1 p.2 := by
  unfold findCondEquivalences
  intro p hp
  rw [sortPairs_mem] at hp
  refine extractCondeqPairs_spec _ ?_ p hp
  refine get_of_mem (R := fun p => Q u l p.1 p.2) (fun q hq => ?_)
  rw [sortPairs_mem] at hq
  have hws : s.watchesOf l = W[l.toNat]! := by unfold watchesOf; rw [hW]
  refine copy_spec s l (s.watchesOf l) (R := fun p => Q u l p.1 p.2) ?_ q hq
  rw [hws]
  exact watch_pair hR hT hA hv hl

/-! ### `init_ite_gate_extraction` -/

theorem xorSize_some (s : Solver)
    (hdom : ∀ j, s.asg.values.get! j = 0 ∨ s.asg.values.get! j = VAL_TRUE ∨ s.asg.values.get! j = VAL_FALSE)
    (a : Arena) (d : Ref) (lim : Nat) :
    ∀ i n size k, xorSize s a d lim i n size = some (some k) → size ≤ lim →
      (∀ j, i ≤ j → j < n → vTrue (s.value (a.lit d j)) = false) ∧ k ≤ lim ∧
      k = size + (((List.range' i (n - i)).map (a.lit d)).filter (fun o => s.value o == 0)).length := by
  intro i n size k h hs
  rw [xorSize] at h
  split at h
  · rename_i hin
    have e : n - i = (n - (i + 1)) + 1 := by omega
    have hdi : s.value (a.lit d i) = 0 ∨ s.value (a.lit d i) = VAL_TRUE ∨ s.value (a.lit d i) = VAL_FALSE :=
      hdom _
    dsimp only at h
    split at h
    · rename_i hf
      obtain ⟨h1, h2, h3⟩ := xorSize_some s hdom a d lim (i + 1) n size k h hs
      refine ⟨fun j hj1 hj2 => ?_, h2, ?_⟩
      · by_cases ej : j = i
        · subst ej
          revert hf; unfold vFalse vTrue
          rcases hdi with e1 | e1 | e1 <;> rw [e1] <;> decide
        · exact h1 j (by omega) hj2
      · rw [e, List.range'_succ, List.map_cons, List.filter_cons]
        have : (s.value (a.lit d i) == 0) = false := by
          revert hf; unfold vFalse
          rcases hdi with e1 | e1 | e1 <;> rw [e1] <;> decide
        rw [this]; exact h3
    · split at h
      · cases h
      · rename_i hf ht
        split at h
        · cases h
        · rename_i hl
          have hs' : size + 1 ≤ lim := by
            have : size ≠ lim := by simpa using hl
            omega
          obtain ⟨h1, h2, h3⟩ := xorSize_some s hdom a d lim (i + 1) n (size + 1) k h hs'
          refine ⟨fun j hj1 hj2 => ?_, h2, ?_⟩
          · by_cases ej : j = i
            · subst ej; simpa using ht
            · exact h1 j (by omega) hj2
          · rw [e, List.range'_succ, List.map_cons, List.filter_cons]
            have : (s.value (a.lit d i) == 0) = true := by
              revert hf ht; unfold vFalse vTrue
              rcases hdi with e1 | e1 | e1 <;> rw [e1] <;> decide
            simp only [this, ite_true, List.length_cons]; omega
  · cases h
    refine ⟨fun j hj1 hj2 => by omega, hs, ?_⟩
    rw [show n - i = 0 by omega]; rfl
termination_by i n => n - i

theorem xorSize_none (s : Solver) (a : Arena) (d : Ref) (lim : Nat) :
    ∀ i n size, xorSize s a d lim i n size = some none →
      ∃ j, i ≤ j ∧ j < n ∧ vTrue (s.value (a.lit d j)) = true := by
  intro i n size h
  rw [xorSize] at h
  split at h
  · dsimp only at h
    split at h
    · obtain ⟨j, h1, h2, h3⟩ := xorSize_none s a d lim (i + 1) n size h
      exact ⟨j, by omega, h2, h3⟩
    · split at h
      · rename_i _ ht; exact ⟨i, Nat.le_refl _, by omega, ht⟩
      · split at h
        · cases h
        · obtain ⟨j, h1, h2, h3⟩ := xorSize_none s a d lim (i + 1) n (size + 1) h
          exact ⟨j, by omega, h2, h3⟩
  · cases h
termination_by i n => n - i

/-- A candidate pushed by the counting loop is a ternary candidate. -/
theorem ternU_of {u s : Solver} (hR : Root Φ u) (hF : EF u s) {d : Ref}
    (hd : d ∈ u.arena.chain 0 u.arena.sizeWards) (hg : s.arena.garbage d = false)
    (hr : s.arena.redundant d = false) {k : Nat} (hk : iteSize s s.arena d = some (some k)) (h3 : ¬ k < 3) :
    TernU u d := by
  have hl := hR.inv.inv.layout
  have hasg : s.asg = u.asg := stripE_asg hF.st
  have hdom : ∀ j, s.asg.values.get! j = 0 ∨ s.asg.values.get! j = VAL_TRUE ∨ s.asg.values.get! j = VAL_FALSE := by
    rw [hasg]; exact hR.inv.inv.core.domain
  have hv : ∀ x, s.value x = u.value x := fun x => stripE_value hF.st x
  unfold iteSize at hk
  obtain ⟨h1, h2, h4⟩ := xorSize_some s hdom s.arena d 3 0 _ 0 k hk (by omega)
  rw [Nat.sub_zero, ← List.range_eq_range'] at h4
  have hL : (List.range (s.arena.size d).toNat).map (s.arena.lit d) = u.clauseL d := by
    show s.arena.litsL d = _
    rw [clauseL_eq_litsL]; exact (hF.gset.size hl hd).2.2
  rw [hL] at h4
  have hgu : u.arena.garbage d = false := by
    cases e : u.arena.garbage d
    · rfl
    · have := (hF.gset.flags hd).2.2 e; rw [hg] at this; cases this
  refine ⟨⟨hd, hgu⟩, by rw [← (hF.gset.flags hd).1]; exact hr, fun z hz hzt => ?_, ?_⟩
  · rw [← hL] at hz
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
    have := h1 j (Nat.zero_le _) (List.mem_range.mp hj)
    rw [hv] at this
    have ht : u.value (s.arena.lit d j) = VAL_TRUE := hzt
    rw [ht] at this; exact absurd this (by decide)
  · have e : (u.clauseL d).filter (fun o => u.value o == 0) = (u.clauseL d).filter (fun o => s.value o == 0) := by
      apply List.filter_congr; intro o _; rw [hv]
    rw [e]; omega

/-- The counting loop of `init_ite_gate_extraction`: satisfied irredundant clauses become garbage,
  and the pushed candidates are ternary candidates. -/
theorem iteCount_spec {u v : Solver} (hR : Root Φ u) (hFv : EF u v) (last : Ref) :
    ∀ (L : List Ref) (s : Solver) (counts : Array Nat) (ternary : Array Ref),
      (∀ d ∈ L, d ∈ u.arena.chain 0 u.arena.sizeWards) → EF u s → CLFr v s →
      (∀ d ∈ ternary.toList, TernU u d ∧ d ∈ u.arena.chain 0 u.arena.sizeWards) →
      EF u (iteCount last L s counts ternary).1 ∧ CLFr v (iteCount last L s counts ternary).1 ∧
      ∀ d ∈ (iteCount last L s counts ternary).2.2.toList, TernU u d ∧ d ∈ u.arena.chain 0 u.arena.sizeWards := by
  have hl := hR.inv.inv.layout
  have hlv : v.arena.Layout := hFv.gset.layout hl
  have hchv : v.arena.chain 0 v.arena.sizeWards = u.arena.chain 0 u.arena.sizeWards := hFv.gset.chain hl
  intro L
  induction L with
  | nil => intro s counts ternary _ hE hC hT; exact ⟨hE, hC, hT⟩
  | cons d ds ih =>
    intro s counts ternary hL hE hC hT
    have hd := hL d List.mem_cons_self
    have hds : ∀ d ∈ ds, d ∈ u.arena.chain 0 u.arena.sizeWards := fun d' h' => hL d' (List.mem_cons_of_mem _ h')
    simp only [iteCount]
    split
    · exact ih s counts ternary hds hE hC hT
    · rename_i hg
      have hg' : s.arena.garbage d = false := by simpa using hg
      split
      · exact ⟨hE, hC, hT⟩
      · split
        · exact ih s counts ternary hds hE hC hT
        · rename_i hr
          have hr' : s.arena.redundant d = false := by simpa using hr
          split
          · rename_i hk
            obtain ⟨j, -, hj, ht⟩ := xorSize_none s s.arena d 3 0 _ 0 hk
            exact ih _ counts ternary hds (hE.garbage hl hd hg' hr' hj ht)
              (CLFr.step hlv hC (by rw [hchv]; exact hd) hg' hr' hj ht) hT
          · exact ih s counts ternary hds hE hC hT
          · rename_i k hk
            split
            · exact ih s counts ternary hds hE hC hT
            · rename_i h3
              refine ih s _ _ hds hE hC (fun d' hd' => ?_)
              simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd'
              rcases hd' with hd' | rfl
              · exact hT d' hd'
              · exact ⟨ternU_of hR hE hd hg' hr' hk h3, hd⟩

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

theorem modify_get! (W : Array WVec) (k l : Nat) (f : WVec → WVec) :
    (W.modify k f)[l]! = if k = l ∧ l < W.size then f W[l]! else W[l]! := by
  by_cases hl : l < W.size
  · rw [getElem!_pos _ l (by rw [Array.size_modify]; exact hl), Array.getElem_modify, getElem!_pos W l hl]
    by_cases e : k = l
    · rw [ite_eq_left e, ite_eq_left ⟨e, hl⟩]
    · rw [ite_eq_right e, ite_eq_right (fun h => e h.1)]
  · rw [getElem!_neg _ l (by rw [Array.size_modify]; exact hl), ite_eq_right (fun h => hl h.2),
      getElem!_neg W l hl]

theorem cw_fold (a : Arena) (ref : Ref) : ∀ (L : List Nat) (W : Array WVec),
    (L.foldl (cwStep a ref) W).size = W.size ∧
    (∀ l w, w ∈ ((L.foldl (cwStep a ref) W)[l]!).data.toList →
      w ∈ (W[l]!).data.toList ∨ (w = largeWatch ref ∧ ∃ i ∈ L, (a.lit ref i).toNat = l)) ∧
    ∀ l, (∀ i ∈ L, (a.lit ref i).toNat ≠ l) → (L.foldl (cwStep a ref) W)[l]! = W[l]! := by
  intro L
  induction L with
  | nil => intro W; exact ⟨rfl, fun l w h => Or.inl h, fun l _ => rfl⟩
  | cons i L ih =>
    intro W
    rw [List.foldl_cons]
    obtain ⟨i1, i2, i3⟩ := ih (cwStep a ref W i)
    have hs : (cwStep a ref W i).size = W.size := Array.size_modify
    refine ⟨i1.trans hs, fun l w hw => ?_, fun l hl => ?_⟩
    · rcases i2 l w hw with h | ⟨e, j, hj, hj'⟩
      · unfold cwStep at h
        rw [modify_get!] at h
        split at h
        · rename_i e
          change w ∈ ((W[l]!).data.push (largeWatch ref)).toList at h
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, i, List.mem_cons_self, e.1⟩
        · exact Or.inl h
      · exact Or.inr ⟨e, j, List.mem_cons_of_mem _ hj, hj'⟩
    · rw [i3 l (fun j hj => hl j (List.mem_cons_of_mem _ hj))]
      unfold cwStep
      rw [modify_get!, ite_eq_right (fun h => hl i List.mem_cons_self h.1)]

/-- The connecting loop of `init_ite_gate_extraction`. -/
theorem connect_fold (counts : Array Nat) (s0 : Solver) : ∀ (T : List Ref) (s : Solver) (W : Array WVec),
    s = { s0 with watches := W } →
    (∃ W', T.foldl (fun s d =>
      match iteTwice s counts s.arena d 0 (s.arena.size d).toNat 0 0 0 with
      | none => s
      | some (twice, _, _) => if twice < 2 then s else s.connectClause d) s = { s0 with watches := W' }) ∧
    (T.foldl (fun s d =>
      match iteTwice s counts s.arena d 0 (s.arena.size d).toNat 0 0 0 with
      | none => s
      | some (twice, _, _) => if twice < 2 then s else s.connectClause d) s).watches.size = W.size ∧
    (∀ l w, w ∈ ((T.foldl (fun s d =>
      match iteTwice s counts s.arena d 0 (s.arena.size d).toNat 0 0 0 with
      | none => s
      | some (twice, _, _) => if twice < 2 then s else s.connectClause d) s).watches[l]!).data.toList →
      w ∈ (W[l]!).data.toList ∨
      ∃ d ∈ T, w = largeWatch d ∧ ∃ i, i < (s0.arena.size d).toNat ∧ (s0.arena.lit d i).toNat = l) ∧
    (∀ l, (∀ d ∈ T, ∀ i, i < (s0.arena.size d).toNat → (s0.arena.lit d i).toNat ≠ l) →
      (T.foldl (fun s d =>
      match iteTwice s counts s.arena d 0 (s.arena.size d).toNat 0 0 0 with
      | none => s
      | some (twice, _, _) => if twice < 2 then s else s.connectClause d) s).watches[l]! = W[l]!) := by
  intro T
  induction T with
  | nil => intro s W hs; subst hs; exact ⟨⟨W, rfl⟩, rfl, fun l w h => Or.inl h, fun l _ => rfl⟩
  | cons d T ih =>
    intro s W hs
    subst hs
    simp only [List.foldl_cons]
    have step : ∃ W1, (match iteTwice { s0 with watches := W } counts s0.arena d 0 (s0.arena.size d).toNat 0 0 0 with
        | none => { s0 with watches := W }
        | some (twice, _, _) => if twice < 2 then { s0 with watches := W }
          else ({ s0 with watches := W } : Solver).connectClause d) = { s0 with watches := W1 } ∧
        W1.size = W.size ∧
        (∀ l w, w ∈ (W1[l]!).data.toList → w ∈ (W[l]!).data.toList ∨
          (w = largeWatch d ∧ ∃ i, i < (s0.arena.size d).toNat ∧ (s0.arena.lit d i).toNat = l)) ∧
        (∀ l, (∀ i, i < (s0.arena.size d).toNat → (s0.arena.lit d i).toNat ≠ l) → W1[l]! = W[l]!) := by
      have hno : ∃ W1, ({ s0 with watches := W } : Solver) = { s0 with watches := W1 } ∧
          W1.size = W.size ∧
          (∀ l w, w ∈ (W1[l]!).data.toList → w ∈ (W[l]!).data.toList ∨
            (w = largeWatch d ∧ ∃ i, i < (s0.arena.size d).toNat ∧ (s0.arena.lit d i).toNat = l)) ∧
          (∀ l, (∀ i, i < (s0.arena.size d).toNat → (s0.arena.lit d i).toNat ≠ l) → W1[l]! = W[l]!) :=
        ⟨W, rfl, rfl, fun l w h => Or.inl h, fun l _ => rfl⟩
      split
      · exact hno
      · split
        · exact hno
        · rw [connectClause_eq]
          obtain ⟨c1, c2, c3⟩ := cw_fold s0.arena d (List.range (s0.arena.size d).toNat) W
          refine ⟨_, rfl, c1, fun l w hw => ?_, fun l hl => c3 l (fun i hi => hl i (List.mem_range.mp hi))⟩
          rcases c2 l w hw with h | ⟨e, i, hi, hi'⟩
          · exact Or.inl h
          · exact Or.inr ⟨e, i, List.mem_range.mp hi, hi'⟩
    obtain ⟨W1, e1, s1, m1, k1⟩ := step
    rw [e1]
    obtain ⟨r1, r2, r3, r4⟩ := ih _ W1 rfl
    refine ⟨r1, r2.trans s1, fun l w hw => ?_, fun l hl => ?_⟩
    · rcases r3 l w hw with h | ⟨d', hd', h'⟩
      · rcases m1 l w h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨d, List.mem_cons_self, h⟩
      · exact Or.inr ⟨d', List.mem_cons_of_mem _ hd', h'⟩
    · rw [r4 l (fun d' hd' => hl d' (List.mem_cons_of_mem _ hd')), k1 l (hl d List.mem_cons_self)]

theorem EC.withLarge {u v : Solver} {c : Closure} (h : EC Φ u c v) (L : Array Nat) :
    EC Φ u { c with largecount := L } v :=
  { root := h.root, fr := h.fr, ci := ⟨h.ci.rsize, h.ci.repr, h.ci.tab, h.ci.gates⟩, bins := h.bins, bcomp := h.bcomp, lits := h.lits,
    shape := h.shape, links := h.links, rneg := h.rneg, itec := h.itec, occ := h.occ, xnd := h.xnd,
    wsz := h.wsz, whigh := h.whigh, occb := h.occb, sch := h.sch, hd := h.hd, sched := h.sched,
    watching := h.watching, schd := h.schd }

/-- `init_ite_gate_extraction`: the invariant without the scratch fields, the marks and analyzed
  literals of `v`, and the connected ternary candidates. -/
theorem init_spec {u v : Solver} {c : Closure} (h : EI Φ u c v) :
    EC Φ u (c.initIteGateExtraction v).1 (c.initIteGateExtraction v).2 ∧
    (c.initIteGateExtraction v).2.marks = v.marks ∧ (c.initIteGateExtraction v).2.analyzed = v.analyzed ∧
    TW u (c.initIteGateExtraction v).2.arena (c.initIteGateExtraction v).2.watches := by
  have hR := h.root
  have hl := hR.inv.inv.layout
  have hchv : v.arena.chain 0 v.arena.sizeWards = u.arena.chain 0 u.arena.sizeWards := h.fr.gset.chain hl
  have hvars : v.vars = u.vars := stripE_vars h.fr.st
  obtain ⟨E0, C0, T0⟩ := iteCount_spec hR h.fr v.lastIrredundant (v.arena.clauseRefsFrom 0).toList v
    (Array.replicate (2 * v.vars.toNat) 0) #[] (fun d hd => by rw [← hchv]; exact Arena.mem_clauseRefsFrom hd)
    h.fr (CLFr.refl v) (fun d hd => by simp at hd)
  unfold initIteGateExtraction
  dsimp only
  generalize iteCount v.lastIrredundant (v.arena.clauseRefsFrom 0).toList v
    (Array.replicate (2 * v.vars.toNat) 0) #[] = R at E0 C0 T0 ⊢
  obtain ⟨s0, counts, ternary⟩ := R
  dsimp only at E0 C0 T0 ⊢
  have hw0 : s0.watches = v.watches := by have := congrArg Solver.watches C0.strip; exact this
  have hm0 : s0.marks = v.marks := by have := congrArg Solver.marks C0.strip; exact this
  have ha0 : s0.analyzed = v.analyzed := by have := congrArg Solver.analyzed C0.strip; exact this
  have hwt0 : s0.watching = v.watching := by have := congrArg Solver.watching C0.strip; exact this
  have hL0 : ∀ d ∈ ternary.toList, s0.arena.litsL d = u.clauseL d := fun d hd => by
    rw [clauseL_eq_litsL]; exact (E0.gset.size hl (T0 d hd).2).2.2
  have hlit : ∀ d ∈ ternary.toList, ∀ i, i < (s0.arena.size d).toNat →
      s0.arena.lit d i ∈ u.clauseL d ∧ (s0.arena.lit d i).toNat < 2 * u.vars.toNat := by
    intro d hd i hi
    have hm : s0.arena.lit d i ∈ u.clauseL d := by rw [← hL0 d hd]; exact lit_mem_litsL _ _ _ hi
    exact ⟨hm, validLit_lt ((hR.inv.inv.ws.live d (T0 d hd).1.1).2.2.2.2.2.2 _ hm)⟩
  have key : ∀ s1 : Solver, (∃ W', s1 = { s0 with watches := W' }) → s1.watches.size = s0.watches.size →
      (∀ l w, w ∈ (s1.watches[l]!).data.toList → w ∈ (s0.watches[l]!).data.toList ∨
        ∃ d ∈ ternary.toList, w = largeWatch d ∧ ∃ i, i < (s0.arena.size d).toNat ∧ (s0.arena.lit d i).toNat = l) →
      (∀ l, (∀ d ∈ ternary.toList, ∀ i, i < (s0.arena.size d).toNat → (s0.arena.lit d i).toNat ≠ l) →
        s1.watches[l]! = s0.watches[l]!) →
      EC Φ u { c with largecount := counts } s1 ∧ s1.marks = v.marks ∧ s1.analyzed = v.analyzed ∧
        TW u s1.arena s1.watches := by
    intro s1 ⟨W', e⟩ hsz hmem hhigh
    subst e
    have hEC : EC Φ u c ({ s0 with watches := W' } : Solver) :=
      { h.toEC with
        fr := E0.of_strip rfl rfl rfl rfl
        wsz := by
          show W'.size = u.watches.size
          rw [← h.wsz, ← hw0]; exact hsz
        whigh := by
          intro l hl'
          rw [← h.whigh l hl', ← hw0]
          exact hhigh l (fun d hd i hi e => by have := (hlit d hd i hi).2; omega)
        watching := by show s0.watching = false; rw [hwt0]; exact h.watching }
    refine ⟨EC.withLarge hEC counts, hm0, ha0, fun l hl' w hw => ?_⟩
    rcases hmem l.toNat w hw with h1 | ⟨d, hd, rfl, i, hi, hi'⟩
    · exfalso
      rw [hw0] at h1
      have h0 := h.wlow l.toNat (by rw [← hvars] at hl' ⊢; exact hl')
      have : (v.watches[l.toNat]!).data.toList = [] := by
        rw [← Array.length_toList] at h0; exact List.eq_nil_of_length_eq_zero h0
      rw [this] at h1; cases h1
    · have hli : s0.arena.lit d i = l := UInt32.toNat_inj.mp hi'
      refine ⟨d, rfl, (T0 d hd).2, (T0 d hd).1, ?_, hL0 d hd⟩
      rw [← hli]; exact (hlit d hd i hi).1
  rw [← Array.foldl_toList]
  obtain ⟨a1, a2, a3, a4⟩ := connect_fold counts s0 ternary.toList s0 s0.watches rfl
  exact key _ a1 a2 a3 a4

/-! ### The gate loops -/

/-- The result of a gate loop from the state `s1` after connecting the candidates: a refutation,
  or the invariant without the scratch fields with the fields of `s1` kept. -/
def Res (Φ : (Nat → Bool) → Prop) (u s1 : Solver) (c : Closure) (s : Solver) : Prop :=
  (s.inconsistent = true → (¬ ∃ β, Φ β) ∧ s.level = 0 ∧ s.terminationFlagged = false) ∧
  (s.inconsistent = false → EC Φ u c s ∧ EStep s1 s)

theorem EStep.refl' (a : Solver) : EStep a a := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem EStep.trans' {a b c : Solver} (h1 : EStep a b) (h2 : EStep b c) (hb : b.inconsistent = false) :
    EStep a c :=
  ⟨h2.marks.trans h1.marks, h2.ana.trans h1.ana, h2.watches.trans h1.watches, h2.arena.trans h1.arena,
    h2.vars.trans h1.vars, h2.options.trans h1.options, h2.last.trans h1.last, h2.level.trans h1.level,
    h2.term.trans h1.term, fun hc => (h2.asg hc).trans (h1.asg hb)⟩

theorem Res.of_ec {u s1 s : Solver} {c : Closure} (h : EC Φ u c s) (hs : EStep s1 s) : Res Φ u s1 c s :=
  ⟨fun e => (by rw [EC.inc h] at e; cases e), fun _ => ⟨h, hs⟩⟩

theorem imp3 {a b c : Lit} (h : Implied Φ [a, b, c]) (β : Nat → Bool) (hβ : Φ β) :
    (litVal β a || litVal β b || litVal β c) = true := by
  obtain ⟨x, hx, hv⟩ := h β hβ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> simp [hv]

/-- The four clauses of an ITE gate give its semantics. -/
theorem ite_sem {lhs cond t e : Lit} (h1 : Implied Φ [NOT cond, NOT t, lhs])
    (h2 : Implied Φ [NOT cond, t, NOT lhs]) (h3 : Implied Φ [cond, NOT e, lhs])
    (h4 : Implied Φ [cond, e, NOT lhs]) :
    ∀ β, Φ β → litVal β lhs = if litVal β cond then litVal β t else litVal β e := by
  intro β hβ
  have c1 := imp3 h1 β hβ
  have c2 := imp3 h2 β hβ
  have c3 := imp3 h3 β hβ
  have c4 := imp3 h4 β hβ
  rw [litVal_NOT, litVal_NOT] at c1 c2
  rw [litVal_NOT] at c3 c4
  revert c1 c2 c3 c4
  cases litVal β cond <;> cases litVal β t <;> cases litVal β e <;> cases litVal β lhs <;> decide

theorem sub_swap {u : Solver} {a b c : Lit} (h : Sub u [a, b, c]) : Sub u [a, c, b] := by
  refine h.weaken (fun x hx => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with rfl | rfl | rfl <;> simp

/-- `new_ite_gate` on a matched pair of conditional equivalences. -/
theorem ite_ok {u v : Solver} {c : Closure} (h : EC Φ u c v) {cond lhs t e : Lit} (hc : LitE u cond)
    (hP : PP u (NOT cond) lhs t) (hN : PP u cond lhs e) :
    c.NewItePre v lhs cond t e ∧ ∀ hn, EOC Φ u (c.newIteGate v lhs cond t e hn).2.1 (c.newIteGate v lhs cond t e hn).2.2 ∧
      EStep v (c.newIteGate v lhs cond t e hn).2.2 ∧ GStep c (c.newIteGate v lhs cond t e hn).2.1 := by
  have hS := h.root.inv.inv
  obtain ⟨⟨q1, l1, -⟩, ⟨q2, -, t1⟩⟩ := hP
  obtain ⟨⟨q3, -, -⟩, ⟨q4, -, e1⟩⟩ := hN
  have c1 : Sub u [NOT cond, NOT t, lhs] := sub_swap q1
  have c2 : Sub u [NOT cond, t, NOT lhs] := sub_swap q2
  have c3 : Sub u [cond, NOT e, lhs] := sub_swap q3
  have c4 : Sub u [cond, e, NOT lhs] := sub_swap q4
  refine newIteE_spec h l1 hc t1 e1
    (ite_sem (Sub.implied hS c1) (Sub.implied hS c2) (Sub.implied hS c3) (Sub.implied hS c4)) (fun C hC => ?_)
  simp only [iteClL, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl
  · exact c1
  · exact c2
  · exact c3
  · exact c4

/-- The inner loop of `merge_condeq`. -/
theorem mcInner_spec {u s1 : Solver} {cond lhs thenLit : Lit} {notCondeq : Array (Lit × Lit)}
    (hc : LitE u cond) (hP : PP u (NOT cond) lhs thenLit)
    (hN : ∀ i, i < notCondeq.size → PP u cond notCondeq[i]!.1 notCondeq[i]!.2) :
    ∀ (q2 : Nat) (c : Closure) (s : Solver), EC Φ u c s → EStep s1 s →
      McInnerPre cond lhs thenLit notCondeq q2 c s ∧
      ∀ hm, Res Φ u s1 (mcInner cond lhs thenLit notCondeq q2 c s hm).1
        (mcInner cond lhs thenLit notCondeq q2 c s hm).2 := by
  intro q2 c s h hs
  have hok : ∀ (hq : q2 < notCondeq.size) (he : (notCondeq[q2]!.1 == lhs) = true),
      c.NewItePre s lhs cond thenLit notCondeq[q2]!.2 ∧ ∀ hn,
        EOC Φ u (c.newIteGate s lhs cond thenLit notCondeq[q2]!.2 hn).2.1
          (c.newIteGate s lhs cond thenLit notCondeq[q2]!.2 hn).2.2 ∧
        EStep s (c.newIteGate s lhs cond thenLit notCondeq[q2]!.2 hn).2.2 ∧
        GStep c (c.newIteGate s lhs cond thenLit notCondeq[q2]!.2 hn).2.1 := by
    intro hq he
    have := hN q2 hq
    rw [beq_iff_eq.mp he] at this
    exact ite_ok h hc hP this
  refine ⟨(McInnerPre.eq_1 _ _ _ _ _ _ _).mpr (fun hq he => ?_), fun hm => ?_⟩
  · obtain ⟨n1, n2⟩ := hok hq he
    refine ⟨n1, fun hn hinc => ?_⟩
    obtain ⟨e1, e2, -⟩ := n2 hn
    have hinc' : (c.newIteGate s lhs cond thenLit notCondeq[q2]!.2 hn).2.2.inconsistent = false := by
      simpa using hinc
    exact (mcInner_spec hc hP hN (q2 + 1) _ _ (e1.2 hinc') (EStep.trans' hs e2 (EC.inc h))).1
  · rw [mcInner]
    split
    · rename_i hq
      split
      · rename_i he
        obtain ⟨-, n2⟩ := hok hq he
        dsimp only
        split
        · rename_i hinc
          obtain ⟨e1, -, -⟩ := n2 _
          exact ⟨fun _ => e1.1 hinc, fun e => by rw [hinc] at e; cases e⟩
        · rename_i hinc
          obtain ⟨e1, e2, -⟩ := n2 _
          have hinc' := by simpa using hinc
          exact (mcInner_spec hc hP hN (q2 + 1) _ _ (e1.2 hinc') (EStep.trans' hs e2 (EC.inc h))).2 _
      · exact Res.of_ec h hs
    · exact Res.of_ec h hs
termination_by q2 => notCondeq.size - q2

/-- `merge_condeq`. -/
theorem mergeCondeq_spec {u s1 : Solver} {cond : Lit} {condeq notCondeq : Array (Lit × Lit)}
    (hc : LitE u cond) (hP : ∀ i, i < condeq.size → PP u (NOT cond) condeq[i]!.1 condeq[i]!.2)
    (hN : ∀ i, i < notCondeq.size → PP u cond notCondeq[i]!.1 notCondeq[i]!.2) :
    ∀ (p q : Nat) (c : Closure) (s : Solver), EC Φ u c s → EStep s1 s →
      McPre cond condeq notCondeq p q c s ∧
      ∀ hm, Res Φ u s1 (mergeCondeq cond condeq notCondeq p q c s hm).1
        (mergeCondeq cond condeq notCondeq p q c s hm).2 := by
  intro p q c s h hs
  refine ⟨(McPre.eq_1 _ _ _ _ _ _ _).mpr (fun hp => ?_), fun hm => ?_⟩
  · have M := mcInner_spec (s1 := s1) hc (hP p hp) hN (mcAdvance notCondeq condeq[p]!.1 q) c s h hs
    refine ⟨M.1, fun hi hinc => ?_⟩
    obtain ⟨-, r2⟩ := M.2 hi
    have hinc' := by simpa using hinc
    obtain ⟨e1, e2⟩ := r2 hinc'
    exact (mergeCondeq_spec hc hP hN (p + 1) _ _ _ e1 e2).1
  · rw [mergeCondeq]
    split
    · rename_i hp
      have M := mcInner_spec (s1 := s1) hc (hP p hp) hN (mcAdvance notCondeq condeq[p]!.1 q) c s h hs
      dsimp only
      split
      · exact M.2 _
      · rename_i hinc
        have hinc' := by simpa using hinc
        obtain ⟨e1, e2⟩ := (M.2 _).2 hinc'
        exact (mergeCondeq_spec hc hP hN (p + 1) _ _ _ e1 e2).2 _
    · exact Res.of_ec h hs
termination_by p => condeq.size - p

/-- `extract_ite_gates_of_literal`. -/
theorem eigl_spec {u s1 : Solver} (hT : TW u s1.arena s1.watches) {c : Closure} {s : Solver}
    (h : EC Φ u c s) (hs : EStep s1 s) {lit notLit : Lit} (hl : LitE u lit) (hn : notLit = NOT lit) :
    c.EiglPre s lit notLit ∧ ∀ he, Res Φ u s1 (c.extractIteGatesOfLiteral s lit notLit he).1
      (c.extractIteGatesOfLiteral s lit notLit he).2 := by
  have hR := h.root
  have hco := hR.inv.inv.core
  have hv : ∀ x, s.value x = u.value x := fun x => stripE_value h.fr.st x
  have hnl : LitE u notLit := by rw [hn]; exact LitE.neg hco hl
  have F0 := get_of_mem (findCondEq_spec hR hT hs.arena hs.watches hv hl)
  have F1 := get_of_mem (findCondEq_spec hR hT hs.arena hs.watches hv hnl)
  have hnn : NOT notLit = lit := by rw [hn, NOT_NOT]
  have F0' : ∀ i, i < (findCondEquivalences s lit (s.watchesOf lit)).size →
      PP u (NOT notLit) (findCondEquivalences s lit (s.watchesOf lit))[i]!.1
        (findCondEquivalences s lit (s.watchesOf lit))[i]!.2 := by rw [hnn]; exact F0
  have F1' : ∀ i, i < (findCondEquivalences s notLit (s.watchesOf notLit)).size →
      PP u (NOT lit) (findCondEquivalences s notLit (s.watchesOf notLit))[i]!.1
        (findCondEquivalences s notLit (s.watchesOf notLit))[i]!.2 := by rw [← hn]; exact F1
  refine ⟨?_, fun he => ?_⟩
  · unfold EiglPre
    dsimp only
    intro _ _
    exact ⟨fun _ => (mergeCondeq_spec hnl F0' F1 0 0 c s h hs).1,
      fun _ => (mergeCondeq_spec hl F1' F0 0 0 c s h hs).1⟩
  · unfold extractIteGatesOfLiteral
    dsimp only
    split
    · exact Res.of_ec h hs
    · split
      · exact Res.of_ec h hs
      · split
        · exact (mergeCondeq_spec hnl F0' F1 0 0 c s h hs).2 _
        · exact (mergeCondeq_spec hl F1' F0 0 0 c s h hs).2 _

/-- `extract_ite_gates_of_variable`. -/
theorem eigv_spec {u s1 : Solver} (hT : TW u s1.arena s1.watches) {c : Closure} {s : Solver}
    (h : EC Φ u c s) (hs : EStep s1 s) {idx : UInt32} (hl : LitE u (LIT idx)) :
    c.EigvPre s idx ∧ ∀ he, Res Φ u s1 (c.extractIteGatesOfVariable s idx he).1
      (c.extractIteGatesOfVariable s idx he).2 := by
  have hco := h.root.inv.inv.core
  have hnl := LitE.neg hco hl
  refine ⟨⟨fun _ _ => (eigl_spec hT h hs hl rfl).1, fun _ _ => (eigl_spec hT h hs hnl (NOT_NOT _).symm).1⟩,
    fun he => ?_⟩
  unfold extractIteGatesOfVariable
  dsimp only
  split
  · split
    · exact (eigl_spec hT h hs hl rfl).2 _
    · exact Res.of_ec h hs
  · split
    · exact (eigl_spec hT h hs hnl (NOT_NOT _).symm).2 _
    · exact Res.of_ec h hs

/-- An active variable at the root gives a literal of the extraction. -/
theorem litE_of_active {u s : Solver} {c : Closure} (h : EC Φ u c s) {idx : Nat} (hi : idx < u.vars.toNat)
    (ha : s.isActive (UInt32.ofNat idx) = true) : LitE u (LIT (UInt32.ofNat idx)) := by
  have hR := h.root
  have hS := hR.inv
  have hvb := hS.inv.ws.varsBound
  have hidx : (UInt32.ofNat idx).toNat = idx := by
    simp [Nat.mod_eq_of_lt (show idx < 2 ^ 32 by omega)]
  have hI : (IDX (LIT (UInt32.ofNat idx))).toNat = idx := IDX_LIT_ofNat idx (by omega)
  have hL : (LIT (UInt32.ofNat idx)).toNat = 2 * idx := by
    rw [LIT_toNat' _ (by rw [hidx]; omega), hidx]
  have hact : actF u.flags (IDX (LIT (UInt32.ofNat idx))).toNat = true := by
    rw [hI, ← h.fr.act]
    have : actF s.flags (UInt32.ofNat idx).toNat = true := ha
    rw [hidx] at this; exact this
  have hun := act_unassigned hS.inv.core hS.inv.levelOK hR.lvl hS.act.core (by rw [hL]; omega) hact
  refine ⟨by show (IDX _).toNat < _; rw [hI]; exact hi, ?_, hact⟩
  unfold asgF at hun
  rw [hI] at hun
  show u.asg.values.get! (LIT (UInt32.ofNat idx)).toNat = 0
  rw [hL]
  simpa using hun

/-- The variable loop of `extract_ite_gates`. -/
theorem eitLoop_spec {u s1 : Solver} (hT : TW u s1.arena s1.watches) (vars : Nat) (hvars : vars = u.vars.toNat) :
    ∀ (idx : Nat) (c : Closure) (s : Solver), EC Φ u c s → EStep s1 s →
      EitPre vars idx c s ∧ ∀ he, Res Φ u s1 (eitLoop vars idx c s he).1 (eitLoop vars idx c s he).2 := by
  intro idx c s h hs
  refine ⟨(EitPre.eq_1 _ _ _ _).mpr (fun hi => ⟨fun _ => (eitLoop_spec hT vars hvars (idx + 1) c s h hs).1,
    fun ha => ?_⟩), fun he => ?_⟩
  · have V := eigv_spec hT h hs (litE_of_active h (by omega) ha)
    refine ⟨V.1, fun hv hinc => ?_⟩
    have hinc' := by simpa using hinc
    obtain ⟨e1, e2⟩ := (V.2 hv).2 hinc'
    exact (eitLoop_spec hT vars hvars (idx + 1) _ _ e1 e2).1
  · rw [eitLoop]
    split
    · rename_i hi
      split
      · rename_i ha
        have V := eigv_spec hT h hs (litE_of_active h (by omega) ha)
        dsimp only
        split
        · exact V.2 _
        · rename_i hinc
          have hinc' := by simpa using hinc
          obtain ⟨e1, e2⟩ := (V.2 _).2 hinc'
          exact (eitLoop_spec hT vars hvars (idx + 1) _ _ e1 e2).2 _
      · exact (eitLoop_spec hT vars hvars (idx + 1) c s h hs).2 _
    · exact Res.of_ec h hs
termination_by idx => vars - idx

/-! ### `reset_ite_gate_extraction` -/

theorem flush_fold : ∀ (L : List Nat) (W : Array WVec),
    (L.foldl (fun w l => w.set! l WVec.empty) W).size = W.size ∧
    ∀ l, (L.foldl (fun w l => w.set! l WVec.empty) W)[l]! = if l ∈ L ∧ l < W.size then WVec.empty else W[l]! := by
  intro L
  induction L with
  | nil => intro W; exact ⟨rfl, fun l => by simp⟩
  | cons i L ih =>
    intro W
    rw [List.foldl_cons]
    obtain ⟨i1, i2⟩ := ih (W.set! i WVec.empty)
    have hs : (W.set! i WVec.empty).size = W.size := Array.size_set! _ _ _
    refine ⟨i1.trans hs, fun l => ?_⟩
    rw [i2 l, hs, getElem!_set!_ite]
    by_cases h2 : i = l
    · subst h2
      by_cases h3 : i < W.size <;> simp_all
    · have h2' : ¬ l = i := fun e => h2 e.symm
      by_cases h1 : l ∈ L <;> by_cases h3 : l < W.size <;> simp_all

/-- `kissat_flush_all_connected` empties the watch lists of the literals and keeps the others. -/
theorem flushAll_watches (s : Solver) :
    s.flushAllConnected.watches.size = s.watches.size ∧
    (∀ l, l < 2 * s.vars.toNat → (s.flushAllConnected.watches[l]!).data.size = 0) ∧
    (∀ l, 2 * s.vars.toNat ≤ l → s.flushAllConnected.watches[l]! = s.watches[l]!) := by
  obtain ⟨f1, f2⟩ := flush_fold (List.range (2 * s.vars.toNat)) s.watches
  refine ⟨f1, fun l hl => ?_, fun l hl => ?_⟩
  · show (((List.range (2 * s.vars.toNat)).foldl (fun w l => w.set! l WVec.empty) s.watches)[l]!).data.size = 0
    rw [f2 l]
    split
    · rfl
    · rename_i hn
      have hl' : ¬ l < s.watches.size := fun h => hn ⟨List.mem_range.mpr hl, h⟩
      rw [getElem!_neg s.watches l hl']; rfl
  · show ((List.range (2 * s.vars.toNat)).foldl (fun w l => w.set! l WVec.empty) s.watches)[l]! = _
    rw [f2 l, ite_eq_right (fun h => by have := List.mem_range.mp h.1; omega)]

end CIte

/-- `extract_ite_gates`. -/
theorem ite_spec {u v : Solver} {c : Closure} (h : EI Φ u c v) :
    c.ItePre v ∧ ∀ hi, EO Φ u (c.extractIteGates v hi).1 (c.extractIteGates v hi).2 := by
  obtain ⟨i1, i2, i3, i4⟩ := CIte.init_spec h
  have hvars : v.vars.toNat = u.vars.toNat := by rw [stripE_vars h.fr.st]
  have L := CIte.eitLoop_spec i4 v.vars.toNat hvars 0 _ _ i1 (CIte.EStep.refl' _)
  refine ⟨fun _ => L.1, fun hi => ?_⟩
  unfold extractIteGates
  split
  · exact ⟨fun e => (by rw [EC.inc h.toEC] at e; cases e), fun _ => h⟩
  · rename_i h1
    dsimp only
    obtain ⟨r1, r2⟩ := L.2 (hi h1)
    generalize eitLoop v.vars.toNat 0 (c.initIteGateExtraction v).1 (c.initIteGateExtraction v).2 (hi h1) = e
      at r1 r2
    refine ⟨fun hinc => r1 hinc, fun hinc => ?_⟩
    obtain ⟨E, S⟩ := r2 hinc
    have hev : e.2.vars = u.vars := stripE_vars E.fr.st
    have hvv : v.vars = u.vars := stripE_vars h.fr.st
    obtain ⟨w1, w2, w3⟩ := CIte.flushAll_watches e.2
    have hm : e.2.flushAllConnected.marks = v.marks := S.marks.trans i2
    have ha : e.2.flushAllConnected.analyzed = v.analyzed := S.ana.trans i3
    exact {
      toEC := { CIte.EC.withLarge E #[] with
        fr := E.fr.of_strip rfl rfl rfl rfl
        wsz := w1.trans E.wsz
        whigh := fun l hl => by rw [w3 l (by rw [hev]; exact hl)]; exact E.whigh l hl
        watching := E.watching }
      marks := MarksClean.congr hm (hev.trans hvv.symm) h.marks
      ana := by rw [ha]; exact h.ana
      wlow := fun l hl => w2 l (by rw [hev]; exact hl)
      msz := by rw [hm]; exact h.msz }

end Closure
end LeanKissat
