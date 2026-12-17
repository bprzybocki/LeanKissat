import LeanKissat.Search.SweepBase
import LeanKissat.Proofs.KittenLim

/-!
# The partition of `sweep_variable` (sweep.c)

The partition holds the equivalence candidates of `sweep_variable`: classes of literals, each
terminated by `INVALID_LIT`. Here:

* `Blocks cs`: the classes `cs` with their terminators; `pairs`: the number of pairs of literals in
  the same class, the measure of the partition loop;
* `PartOK`: the classes have at least two literals (unless the partition has at most two
  entries), and the literals are below `2 ^ 31` with pairwise distinct variables;
* `sweep_refine_partition` keeps the classes split by the sign of kitten's values (`Refines`): the
  pairs do not grow, and they drop if a class has literals of both signs.
-/

namespace LeanKissat
namespace Sweep

/-! ### Pairs -/

/-- `0 + 1 + ... + (n - 1)`: the pairs of a class of `n` literals. -/
def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + n

theorem tri_succ (n : Nat) : tri (n + 1) = tri n + n := rfl

theorem tri_add (p q : Nat) : tri (p + q) = tri p + tri q + p * q := by
  induction q with
  | zero => simp [tri]
  | succ q ih =>
    rw [← Nat.add_assoc, tri_succ, ih, tri_succ, Nat.mul_succ]
    omega

theorem tri_le {m n : Nat} (h : m ≤ n) : tri m ≤ tri n := by
  have := tri_add m (n - m)
  rw [Nat.add_sub_cancel' h] at this
  omega

theorem tri_lt {m n : Nat} (h : m < n) (h2 : 2 ≤ n) : tri m < tri n := by
  have e := tri_add m (n - m)
  rw [Nat.add_sub_cancel' (Nat.le_of_lt h)] at e
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h1 : tri 2 ≤ tri n := tri_le h2
    have h3 : tri 2 = 1 := rfl
    have h4 : tri 0 = 0 := rfl
    omega
  · have : 0 < m * (n - m) := Nat.mul_pos hm (by omega)
    omega

theorem tri_add_lt {p q : Nat} (hp : 0 < p) (hq : 0 < q) : tri p + tri q < tri (p + q) := by
  have := tri_add p q
  have : 0 < p * q := Nat.mul_pos hp hq
  omega

/-- The pairs of literals in the same class, from a position where the current class has `r`
  literals. -/
def pairsAux : List Lit → Nat → Nat
  | [], _ => 0
  | x :: xs, r => if x = INVALID_LIT then pairsAux xs 0 else r + pairsAux xs (r + 1)

/-- The pairs of literals in the same class of the partition. -/
def pairs (part : Array Lit) : Nat := pairsAux part.toList 0

/-- The classes `cs`, each terminated by `INVALID_LIT`. -/
def Blocks : List (List Lit) → List Lit
  | [] => []
  | c :: cs => c ++ INVALID_LIT :: Blocks cs

theorem blocks_append : ∀ (as bs : List (List Lit)), Blocks (as ++ bs) = Blocks as ++ Blocks bs
  | [], _ => rfl
  | a :: as, bs => by simp [Blocks, blocks_append as bs]

/-- The pairs of the classes `cs`. -/
def psum (cs : List (List Lit)) : Nat := (cs.map fun c => tri c.length).sum

theorem psum_cons (c : List Lit) (cs : List (List Lit)) : psum (c :: cs) = tri c.length + psum cs := by
  simp [psum]

theorem psum_append (as bs : List (List Lit)) : psum (as ++ bs) = psum as + psum bs := by
  simp [psum]

theorem pairsAux_app (L : List Lit) : ∀ (c : List Lit) (r : Nat), (∀ x ∈ c, x ≠ INVALID_LIT) →
    pairsAux (c ++ L) r + tri r = tri (r + c.length) + pairsAux L (r + c.length)
  | [], r, _ => by simp only [List.nil_append, List.length_nil, Nat.add_zero]; omega
  | x :: c, r, h => by
    have hx : x ≠ INVALID_LIT := h x (List.mem_cons_self ..)
    have ih := pairsAux_app L c (r + 1) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have e1 : pairsAux (x :: (c ++ L)) r = r + pairsAux (c ++ L) (r + 1) := by
      simp only [pairsAux, hx, ite_false]
    rw [List.cons_append, e1, List.length_cons, show r + (c.length + 1) = r + 1 + c.length by omega]
    rw [tri_succ] at ih
    omega

theorem pairsAux_blocks : ∀ (cs : List (List Lit)), (∀ c ∈ cs, ∀ x ∈ c, x ≠ INVALID_LIT) →
    pairsAux (Blocks cs) 0 = psum cs
  | [], _ => rfl
  | c :: cs, h => by
    have e := pairsAux_app (INVALID_LIT :: Blocks cs) c 0 (h c (List.mem_cons_self ..))
    have ih := pairsAux_blocks cs (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have e2 : pairsAux (INVALID_LIT :: Blocks cs) (0 + c.length) = pairsAux (Blocks cs) 0 := by
      simp only [pairsAux, ite_true]
    rw [e2, ih] at e
    rw [Blocks, psum_cons]
    have : tri 0 = 0 := rfl
    rw [Nat.zero_add] at e
    omega

/-! ### The invariant of the partition -/

/-- The literals of the partition: below `2 ^ 31`, of pairwise distinct variables. -/
def LitsOK (L : List Lit) : Prop := (∀ x ∈ L, x.toNat < 2 ^ 31) ∧ (L.map (· / 2)).Nodup

/-- The partition of `sweep_variable` (erased certificate): classes terminated by `INVALID_LIT`,
  of at least two literals unless the partition has at most two entries, with literals below
  `2 ^ 31` of pairwise distinct variables. -/
def PartOK (part : Array Lit) : Prop :=
  ∃ cs : List (List Lit), part.toList = Blocks cs ∧ ((∀ c ∈ cs, 2 ≤ c.length) ∨ part.size ≤ 2) ∧
    LitsOK cs.flatten

theorem invalid_toNat : INVALID_LIT.toNat = 2 ^ 32 - 1 := rfl

theorem LitsOK.ne {L : List Lit} (h : LitsOK L) {x : Lit} (hx : x ∈ L) : x ≠ INVALID_LIT := by
  intro e; have := h.1 x hx; rw [e, invalid_toNat] at this; omega

theorem LitsOK.flat_ne {cs : List (List Lit)} (h : LitsOK cs.flatten) :
    ∀ c ∈ cs, ∀ x ∈ c, x ≠ INVALID_LIT :=
  fun c hc _ hx => h.ne (List.mem_flatten.mpr ⟨c, hc, hx⟩)

theorem pairs_eq {part : Array Lit} {cs : List (List Lit)} (he : part.toList = Blocks cs)
    (h : LitsOK cs.flatten) : pairs part = psum cs := by
  unfold pairs; rw [he]; exact pairsAux_blocks cs h.flat_ne

theorem PartOK.empty : PartOK #[] := ⟨[], rfl, Or.inl (fun _ h => absurd h List.not_mem_nil), by
  refine ⟨fun x hx => absurd hx List.not_mem_nil, ?_⟩; simp⟩

/-! ### Sub-permutations -/

/-- `l1` is a permutation of a sublist of `l2`. -/
def SP (l1 l2 : List Lit) : Prop := ∃ l : List Lit, l.Perm l1 ∧ l.Sublist l2

theorem SP.refl (l : List Lit) : SP l l := ⟨l, List.Perm.refl l, List.Sublist.refl l⟩

theorem SP.of_sub {a b : List Lit} (h : a.Sublist b) : SP a b := ⟨a, List.Perm.refl a, h⟩

theorem SP.append {a b c d : List Lit} (h1 : SP a c) (h2 : SP b d) : SP (a ++ b) (c ++ d) := by
  obtain ⟨l, p1, s1⟩ := h1
  obtain ⟨l', p2, s2⟩ := h2
  exact ⟨l ++ l', p1.append p2, s1.append s2⟩

theorem SP.trans {a b c : List Lit} (h1 : SP a b) (h2 : SP b c) : SP a c := by
  obtain ⟨l1, p1, s1⟩ := h1
  obtain ⟨l2, p2, s2⟩ := h2
  obtain ⟨l1', p1', s1'⟩ := List.exists_perm_sublist s1 p2.symm
  exact ⟨l1', p1'.trans p1, s1'.trans s2⟩

theorem SP.sub {a b c : List Lit} (h : SP b c) (h2 : a.Sublist b) : SP a c := (SP.of_sub h2).trans h

theorem SP.mem {a b : List Lit} (h : SP a b) {x : Lit} (hx : x ∈ a) : x ∈ b := by
  obtain ⟨l, p, s⟩ := h
  exact s.subset (p.mem_iff.mpr hx)

theorem SP.length_le {a b : List Lit} (h : SP a b) : a.length ≤ b.length := by
  obtain ⟨l, p, s⟩ := h
  rw [← p.length_eq]; exact s.length_le

theorem SP.mem_of_length {a b : List Lit} (h : SP a b) (hl : a.length = b.length) {x : Lit}
    (hx : x ∈ b) : x ∈ a := by
  obtain ⟨l, p, s⟩ := h
  have e : l = b := s.eq_of_length (by rw [p.length_eq, hl])
  rw [← e] at hx
  exact p.mem_iff.mp hx

theorem LitsOK.of_sp {a b : List Lit} (h : LitsOK b) (hs : SP a b) : LitsOK a := by
  refine ⟨fun x hx => h.1 x (hs.mem hx), ?_⟩
  obtain ⟨l, p, s⟩ := hs
  exact (p.map _).nodup_iff.mp (List.Nodup.sublist (s.map _) h.2)

/-- Two disjoint selections from `c` by a predicate and its negation. -/
theorem sel_sp {c P N : List Lit} (q : Lit → Bool) (hP : P.Sublist c) (hN : N.Sublist c)
    (hq : ∀ x ∈ P, q x = true) (hq' : ∀ x ∈ N, q x = false) : SP (P ++ N) c := by
  have h1 : P.Sublist (c.filter q) := by
    have := hP.filter q
    rwa [List.filter_eq_self.mpr hq] at this
  have h2 : N.Sublist (c.filter (fun x => !q x)) := by
    have := hN.filter (fun x => !q x)
    rwa [List.filter_eq_self.mpr (fun x hx => by simp [hq' x hx])] at this
  obtain ⟨l, p, s⟩ := List.exists_perm_sublist (h1.append h2) (List.filter_append_perm q c)
  exact ⟨l, p, s⟩

/-! ### Refinement -/

/-- The class of the selected literals `l`: dropped if it has fewer than two literals. -/
def blkL (l : List Lit) : List (List Lit) := if 2 ≤ l.length then [l] else []

theorem psum_blkL (l : List Lit) : psum (blkL l) = tri l.length := by
  unfold blkL
  split
  · simp [psum]
  · rename_i h
    have : l.length = 0 ∨ l.length = 1 := by omega
    rcases this with e | e <;> rw [e] <;> rfl

theorem flatten_blkL_sub (l : List Lit) : (blkL l).flatten.Sublist l := by
  unfold blkL
  split
  · simp
  · simp

/-- The classes `es` split the classes `cs` by the sign of the values `v` (`sweep_refine_partition`):
  every class gives the literals with a positive value and those with a negative value, each
  dropped if it has fewer than two literals. -/
inductive Refines (v : Lit → Int8) : List (List Lit) → List (List Lit) → Prop
  | nil : Refines v [] []
  | cons {c : List Lit} {cs es : List (List Lit)} {P N : List Lit} : P.Sublist c → N.Sublist c →
      (∀ x ∈ P, v x > 0) → (∀ x ∈ N, v x < 0) → Refines v cs es →
      Refines v (c :: cs) (blkL P ++ blkL N ++ es)

theorem int8_not_lt_of_gt {a : Int8} (h : a > 0) : ¬ a < 0 := by
  intro h'
  rw [gt_iff_lt, Int8.lt_iff_toInt_lt] at h
  rw [Int8.lt_iff_toInt_lt] at h'
  simp at h h'
  omega

theorem cls_sp {v : Lit → Int8} {c P N : List Lit} (hP : P.Sublist c) (hN : N.Sublist c)
    (hp : ∀ x ∈ P, v x > 0) (hn : ∀ x ∈ N, v x < 0) : SP (P ++ N) c :=
  sel_sp (fun x => decide (v x > 0)) hP hN (fun x hx => by simp [hp x hx])
    (fun x hx => decide_eq_false (fun h => int8_not_lt_of_gt h (hn x hx)))

theorem Refines.le {v : Lit → Int8} {cs es : List (List Lit)} (h : Refines v cs es) :
    psum es ≤ psum cs ∧ SP es.flatten cs.flatten := by
  induction h with
  | nil => exact ⟨Nat.le_refl _, SP.refl _⟩
  | cons hP hN hp hn hr ih =>
    rename_i c cs es P N
    have hsp := cls_sp hP hN hp hn
    have hl := hsp.length_le
    simp only [List.length_append] at hl
    refine ⟨?_, ?_⟩
    · rw [psum_append, psum_append, psum_blkL, psum_blkL, psum_cons]
      have := tri_add P.length N.length
      have := tri_le hl
      omega
    · rw [List.flatten_append, List.flatten_append, List.flatten_cons]
      exact SP.append (hsp.sub ((flatten_blkL_sub P).append (flatten_blkL_sub N))) ih.2

/-- A class with a literal `x` of negative value and a literal `y` of positive value is split. -/
theorem cls_lt {v : Lit → Int8} {c P N : List Lit} (hP : P.Sublist c) (hN : N.Sublist c)
    (hp : ∀ x ∈ P, v x > 0) (hn : ∀ x ∈ N, v x < 0) {x y : Lit} (hx : x ∈ c) (hy : y ∈ c)
    (hvx : v x < 0) (hvy : v y > 0) : tri P.length + tri N.length < tri c.length := by
  have hsp := cls_sp hP hN hp hn
  have hl := hsp.length_le
  simp only [List.length_append] at hl
  have hxy : x ≠ y := by intro e; rw [e] at hvx; exact int8_not_lt_of_gt hvy hvx
  have hc2 : 2 ≤ c.length := by
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, ei⟩
    rcases List.mem_iff_getElem.mp hy with ⟨j, hj, ej⟩
    have : i ≠ j := by intro e; subst e; exact hxy (ei.symm.trans ej)
    omega
  by_cases hlt : P.length + N.length < c.length
  · have h1 := tri_add P.length N.length
    have h2 := tri_lt hlt hc2
    omega
  · have he : (P ++ N).length = c.length := by simp only [List.length_append]; omega
    have hxN : x ∈ N := by
      rcases List.mem_append.mp (hsp.mem_of_length he hx) with h | h
      · exact absurd (hp x h) (fun h' => int8_not_lt_of_gt h' hvx)
      · exact h
    have hyP : y ∈ P := by
      rcases List.mem_append.mp (hsp.mem_of_length he hy) with h | h
      · exact h
      · exact absurd (hn y h) (int8_not_lt_of_gt hvy)
    have h1 := tri_add_lt (List.length_pos_of_mem hyP) (List.length_pos_of_mem hxN)
    have h2 : P.length + N.length = c.length := by omega
    rw [h2] at h1
    exact h1

theorem Refines.lt {v : Lit → Int8} {cs es : List (List Lit)} (h : Refines v cs es) {c : List Lit}
    (hc : c ∈ cs) {x y : Lit} (hx : x ∈ c) (hy : y ∈ c) (hvx : v x < 0) (hvy : v y > 0) :
    psum es < psum cs := by
  induction h with
  | nil => exact absurd hc List.not_mem_nil
  | cons hP hN hp hn hr ih =>
    rename_i c' cs es P N
    have hle := hr.le.1
    rw [psum_append, psum_append, psum_blkL, psum_blkL, psum_cons]
    rcases List.mem_cons.mp hc with e | e
    · subst e
      have := cls_lt hP hN hp hn hx hy hvx hvy
      omega
    · have h1 := ih e
      have hsp := cls_sp hP hN hp hn
      have hl := hsp.length_le
      simp only [List.length_append] at hl
      have := tri_add P.length N.length
      have := tri_le hl
      omega

end Sweep

namespace Solver
open Sweep

/-! ### Arrays as lists -/

theorem drop_eq_cons {a : Array Lit} {p : Nat} {x : Lit} {L : List Lit} (h : a.toList.drop p = x :: L) :
    p < a.size ∧ a[p]! = x ∧ a.toList.drop (p + 1) = L := by
  have hp : p < a.size := by
    apply Classical.byContradiction
    intro hc
    rw [List.drop_eq_nil_of_le (by simp only [Array.length_toList]; omega)] at h
    exact absurd h.symm (List.cons_ne_nil _ _)
  refine ⟨hp, ?_, ?_⟩
  · rw [getElem!_pos a p hp]
    have h1 : (a.toList.drop p)[0]? = some x := by rw [h]; rfl
    rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (by simpa using hp)] at h1
    simpa using h1
  · rw [show p + 1 = p + 1 from rfl, ← List.drop_drop, h]; rfl

theorem drop_app {a : Array Lit} {p : Nat} {c L : List Lit} (h : a.toList.drop p = c ++ L) :
    a.toList.drop (p + c.length) = L := by
  rw [← List.drop_drop, h, List.drop_left]

theorem classEnd_eq {a : Array Lit} : ∀ {c : List Lit} {p : Nat} {L : List Lit},
    a.toList.drop p = c ++ INVALID_LIT :: L → (∀ x ∈ c, x ≠ INVALID_LIT) → classEnd a p = p + c.length
  | [], p, L, h, _ => by
    obtain ⟨hp, hx, -⟩ := drop_eq_cons h
    rw [classEnd, ite_eq_left hp, ite_eq_right (by simp [hx])]
    rfl
  | x :: c, p, L, h, hc => by
    obtain ⟨hp, hx, hd⟩ := drop_eq_cons h
    have hne : x ≠ INVALID_LIT := hc x (List.mem_cons_self ..)
    rw [classEnd, ite_eq_left hp, ite_eq_left (by simp [hx, hne])]
    rw [classEnd_eq hd (fun y hy => hc y (List.mem_cons_of_mem _ hy))]
    simp only [List.length_cons]; omega

/-! ### `sweep_refine_partition` -/

theorem refineClassLits_spec (s : Solver) (k : SKit) (hs : k.1.status = 10) (old : Array Lit) (pos : Bool) :
    ∀ (c : List Lit) (q : Nat) (L : List Lit) (r : Reprs) (out : Array Lit) (cnt : Nat),
      old.toList.drop q = c ++ L →
      ∃ sel : List Lit, sel.Sublist c ∧
        (∀ x ∈ sel, ((pos && k.1.kittenValue x hs > 0) || (!pos && k.1.kittenValue x hs < 0)) = true) ∧
        (refineClassLits s k hs old pos (q + c.length) q r out cnt).2.1.toList = out.toList ++ sel ∧
        (refineClassLits s k hs old pos (q + c.length) q r out cnt).2.2 = cnt + sel.length
  | [], q, L, r, out, cnt, _ => by
    refine ⟨[], List.Sublist.refl _, fun _ h => absurd h List.not_mem_nil, ?_, ?_⟩ <;>
      rw [refineClassLits, ite_eq_right (by simp)] <;> simp
  | x :: c, q, L, r, out, cnt, h => by
    obtain ⟨hq, hx, hd⟩ := drop_eq_cons h
    have e : q + (x :: c).length = (q + 1) + c.length := by simp only [List.length_cons]; omega
    rw [e, refineClassLits, ite_eq_left (by omega)]
    dsimp only
    rw [hx]
    split
    · obtain ⟨sel, h1, h2, h3, h4⟩ := refineClassLits_spec s k hs old pos c (q + 1) L _ out cnt hd
      exact ⟨sel, h1.cons _, h2, h3, h4⟩
    · split
      · obtain ⟨sel, h1, h2, h3, h4⟩ := refineClassLits_spec s k hs old pos c (q + 1) L _ out cnt hd
        exact ⟨sel, h1.cons _, h2, h3, h4⟩
      · split
        · rename_i hv
          obtain ⟨sel, h1, h2, h3, h4⟩ :=
            refineClassLits_spec s k hs old pos c (q + 1) L _ (out.push x) (cnt + 1) hd
          refine ⟨x :: sel, h1.cons_cons _, fun y hy => ?_, ?_, ?_⟩
          · rcases List.mem_cons.mp hy with rfl | hy
            · simpa using hv
            · exact h2 y hy
          · rw [h3]; simp
          · rw [h4]; simp only [List.length_cons]; omega
        · obtain ⟨sel, h1, h2, h3, h4⟩ := refineClassLits_spec s k hs old pos c (q + 1) L _ out cnt hd
          exact ⟨sel, h1.cons _, h2, h3, h4⟩

theorem closeClass_spec (out : Array Lit) (L sel : List Lit) (h : out.toList = L ++ sel) :
    (closeClass out (0 + sel.length)).toList = L ++ Blocks (blkL sel) := by
  unfold closeClass blkL
  rw [Nat.zero_add]
  match sel, h with
  | [], h => simp [h, Blocks]
  | [x], h => simp [h, Blocks, Array.toList_pop]
  | x :: y :: sel, h => simp [h, Blocks]

theorem refinePartitionLoop_spec (s : Solver) (k : SKit) (hs : k.1.status = 10) (old : Array Lit) :
    ∀ (cs : List (List Lit)) (p : Nat) (r : Reprs) (out : Array Lit),
      old.toList.drop p = Blocks cs → (∀ c ∈ cs, ∀ x ∈ c, x ≠ INVALID_LIT) →
      ∃ es, Refines (fun x => k.1.kittenValue x hs) cs es ∧
        (refinePartitionLoop s k hs old p r out).2.toList = out.toList ++ Blocks es
  | [], p, r, out, h, _ => by
    refine ⟨[], Refines.nil, ?_⟩
    have hp : ¬ p < old.size := by
      intro hp
      have : (old.toList.drop p).length = old.size - p := by simp
      rw [h] at this; simp [Blocks] at this; omega
    rw [refinePartitionLoop, ite_eq_right hp]
    simp [Blocks]
  | c :: cs, p, r, out, h, hc => by
    have hc0 : ∀ x ∈ c, x ≠ INVALID_LIT := hc c (List.mem_cons_self ..)
    have hd : old.toList.drop p = c ++ INVALID_LIT :: Blocks cs := h
    have hp : p < old.size := by
      have : (old.toList.drop p).length = old.size - p := by simp
      rw [hd] at this; simp at this; omega
    have he := classEnd_eq hd hc0
    rw [refinePartitionLoop, ite_eq_left hp]
    dsimp only
    rw [he]
    obtain ⟨P, hP1, hP2, hP3, hP4⟩ := refineClassLits_spec s k hs old true c p _ r out 0 hd
    generalize refineClassLits s k hs old true (p + c.length) p r out 0 = R1 at hP3 hP4
    obtain ⟨r1, out1, cnt1⟩ := R1
    dsimp only at hP3 hP4 ⊢
    rw [hP4]
    have hC1 := closeClass_spec out1 out.toList P hP3
    generalize closeClass out1 (0 + P.length) = out2 at hC1
    obtain ⟨N, hN1, hN2, hN3, hN4⟩ := refineClassLits_spec s k hs old false c p _ r1 out2 0 hd
    generalize refineClassLits s k hs old false (p + c.length) p r1 out2 0 = R2 at hN3 hN4
    obtain ⟨r2, out3, cnt2⟩ := R2
    dsimp only at hN3 hN4 ⊢
    rw [hN4]
    have hC2 := closeClass_spec out3 out2.toList N hN3
    generalize closeClass out3 (0 + N.length) = out4 at hC2
    have hd' : old.toList.drop (p + c.length + 1) = Blocks cs := by
      have := drop_app hd
      exact (drop_eq_cons this).2.2
    obtain ⟨es, hr, hres⟩ := refinePartitionLoop_spec s k hs old cs (p + c.length + 1) r2 out4 hd'
      (fun d hd => hc d (List.mem_cons_of_mem _ hd))
    refine ⟨blkL P ++ blkL N ++ es, Refines.cons hP1 hN1 (fun x hx => by simpa using hP2 x hx)
      (fun x hx => by simpa using hN2 x hx) hr, ?_⟩
    rw [hres, hC2, hC1, blocks_append, blocks_append]
    simp

/-! ### Writing into arrays -/

theorem set_take_succ {a : Array Lit} {q : Nat} {x : Lit} (h : q < a.size) :
    (a.set! q x).toList.take (q + 1) = a.toList.take q ++ [x] := by
  change (a.setIfInBounds q x).toList.take (q + 1) = _
  rw [Array.toList_setIfInBounds, List.take_add_one, List.take_set_of_le (Nat.le_refl _),
    List.getElem?_set_self (by simpa using h)]
  rfl

theorem set_drop {a : Array Lit} {q n : Nat} {x : Lit} (h : q < n) :
    (a.set! q x).toList.drop n = a.toList.drop n := by
  change (a.setIfInBounds q x).toList.drop n = _
  rw [Array.toList_setIfInBounds, List.drop_set_of_lt h]

theorem set_take {a : Array Lit} {q n : Nat} {x : Lit} (h : n ≤ q) :
    (a.set! q x).toList.take n = a.toList.take n := by
  change (a.setIfInBounds q x).toList.take n = _
  rw [Array.toList_setIfInBounds, List.take_set_of_le h]

theorem take_length_eq {L A : List Lit} {n : Nat} (h : L.take n = A) (hn : n ≤ L.length) : A.length = n := by
  rw [← h, List.length_take]; omega

theorem take_prefix {L A K : List Lit} {q : Nat} (ht : L.take q = A ++ K) : L.take A.length = A := by
  have h1 : (L.take q).take A.length = A := by rw [ht]; simp
  have hq : A.length ≤ q := by
    have := congrArg List.length ht; simp only [List.length_take, List.length_append] at this; omega
  rwa [List.take_take, Nat.min_eq_left hq] at h1

/-! ### `flip_partition_literals` -/

/-- The flip loop over one class (`flipClass`): the literals that cannot be flipped are copied
  to the destination, after the classes already written (`A`); the rest of the partition after
  the class stays. -/
theorem flipClass_spec (e : Nat) (A R : List Lit) : ∀ (cR cP K : List Lit) (part : Array Lit)
    (p q size flipped : Nat) (k : SKit) (hs : k.1.status = 10),
    part.toList.drop p = cR ++ INVALID_LIT :: R → e = p + cR.length → part.toList.take q = A ++ K →
    q ≤ p → K.Sublist cP → size = K.length + cR.length →
    (flipClass part e p q size flipped k hs).1.size = part.size ∧
    (flipClass part e p q size flipped k hs).1.toList.drop e = INVALID_LIT :: R ∧
    (flipClass part e p q size flipped k hs).1.toList.take A.length = A ∧
    A.length ≤ (flipClass part e p q size flipped k hs).2.1 ∧
    (flipClass part e p q size flipped k hs).2.1 ≤ e ∧
    (1 < (flipClass part e p q size flipped k hs).2.2.1 → ∃ K', K'.Sublist (cP ++ cR) ∧
      (flipClass part e p q size flipped k hs).2.2.1 = K'.length ∧
      (flipClass part e p q size flipped k hs).1.toList.take (flipClass part e p q size flipped k hs).2.1 = A ++ K') ∧
    Kitten.LFr k.1 (flipClass part e p q size flipped k hs).2.2.2.2.1.1
  | [], cP, K, part, p, q, size, flipped, k, hs, hd, he, ht, hqp, hK, hsz => by
    simp only [List.length_nil, Nat.add_zero] at he hsz
    have hq : q ≤ part.size := by
      have : (part.toList.drop p).length = part.size - p := by simp
      rw [hd] at this; simp at this; omega
    have hA : A.length + K.length = q := by
      have := take_length_eq ht (by simpa using hq); simpa using this
    rw [flipClass, ite_eq_right (by omega)]
    dsimp only
    exact ⟨rfl, by rw [he]; simpa using hd, take_prefix ht, by omega, by omega,
      fun _ => ⟨K, by simpa using hK, hsz, ht⟩, Kitten.LFr.refl _⟩
  | x :: cR, cP, K, part, p, q, size, flipped, k, hs, hd, he, ht, hqp, hK, hsz => by
    have hd2 : part.toList.drop p = x :: (cR ++ INVALID_LIT :: R) := by rw [hd, List.cons_append]
    obtain ⟨hp, hx, hd'⟩ := drop_eq_cons hd2
    simp only [List.length_cons] at he hsz
    have hq : q ≤ part.size := by omega
    have hA : A.length + K.length = q := by
      have := take_length_eq ht (by simpa using hq); simpa using this
    rw [flipClass, ite_eq_left (by omega)]
    dsimp only
    simp only [hx]
    have hl := Kitten.kittenFlipLiteral_ltk k.1 x hs
    let k' : SKit := ⟨(k.1.kittenFlipLiteral x hs).2, (k.2.flip hs x).1⟩
    split
    · split
      · dsimp only
        refine ⟨rfl, ?_, take_prefix ht, by omega, by omega, fun h => absurd h (by omega), hl⟩
        rw [he, show p + (cR.length + 1) = p + 1 + cR.length by omega, ← List.drop_drop, hd',
          List.drop_left]
      · have ih := flipClass_spec e A R cR (cP ++ [x]) K part (p + 1) q (size - 1) (flipped + 1) k'
          (k.2.flip hs x).2 hd' (by omega) ht (by omega)
          (hK.trans (List.sublist_append_left _ _)) (by omega)
        obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih
        refine ⟨i1, i2, i3, i4, i5, fun h => ?_, hl.trans i7⟩
        obtain ⟨K', h1, h2, h3⟩ := i6 h
        exact ⟨K', by simpa using h1, h2, h3⟩
    · have hqs : q < part.size := by omega
      have ih := flipClass_spec e A R cR (cP ++ [x]) (K ++ [x]) (part.set! q x) (p + 1) (q + 1) size flipped
          k' (k.2.flip hs x).2 (by rw [set_drop (by omega)]; exact hd') (by omega)
          (by rw [set_take_succ hqs, ht, List.append_assoc]) (by omega) (hK.append (List.Sublist.refl _))
          (by simp only [List.length_append, List.length_singleton]; omega)
      obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih
      refine ⟨by rw [i1]; simp, i2, i3, i4, i5, fun h => ?_, hl.trans i7⟩
      · obtain ⟨K', h1, h2, h3⟩ := i6 h
        exact ⟨K', by simpa using h1, h2, h3⟩

theorem drop_lt {a : Array Lit} {p : Nat} {L : List Lit} (h : a.toList.drop p = L) (hL : L ≠ []) :
    p < a.size := by
  apply Classical.byContradiction
  intro hc
  rw [List.drop_eq_nil_of_le (by simp only [Array.length_toList]; omega)] at h
  exact hL h.symm

/-- A step of `flipPartitionRound`, with the certificate of the kitten as a projection. -/
theorem flipPartitionRound_cons (part : Array Lit) (src dst flipped : Nat) (k : SKit)
    (hs : k.1.status = 10) (h : src < part.size) :
    flipPartitionRound part src dst flipped k hs =
      flipPartitionRound
        (if (flipClass part (classEnd part src) src dst (classEnd part src - src) flipped k hs).2.2.1 > 1 then
          (flipClass part (classEnd part src) src dst (classEnd part src - src) flipped k hs).1.set!
            (flipClass part (classEnd part src) src dst (classEnd part src - src) flipped k hs).2.1 INVALID_LIT
        else (flipClass part (classEnd part src) src dst (classEnd part src - src) flipped k hs).1)
        (classEnd part src + 1)
        (if (flipClass part (classEnd part src) src dst (classEnd part src - src) flipped k hs).2.2.1 > 1 then
          (flipClass part (classEnd part src) src dst (classEnd part src - src) flipped k hs).2.1 + 1
        else dst)
        (flipClass part (classEnd part src) src dst (classEnd part src - src) flipped k hs).2.2.2.1
        (flipClass part (classEnd part src) src dst (classEnd part src - src) flipped k hs).2.2.2.2.1
        (flipClass part (classEnd part src) src dst (classEnd part src - src) flipped k hs).2.2.2.2.2 := by
  rw [flipPartitionRound, ite_eq_left h]

/-- One round of `flip_partition_literals`: the classes from `src` are compacted to `dst`; the
  classes left have at least two literals, each a sublist of its old class. -/
theorem flipPartitionRound_spec : ∀ (rest ks : List (List Lit)) (part : Array Lit) (src dst flipped : Nat)
    (k : SKit) (hs : k.1.status = 10),
    part.toList.drop src = Blocks rest → part.toList.take dst = Blocks ks → dst ≤ src →
    (∀ c ∈ rest, ∀ x ∈ c, x ≠ INVALID_LIT) →
    ∃ ks', (flipPartitionRound part src dst flipped k hs).1.toList.take
        (flipPartitionRound part src dst flipped k hs).2.1 = Blocks (ks ++ ks') ∧
      (∀ c ∈ ks', 2 ≤ c.length) ∧ ks'.flatten.Sublist rest.flatten ∧ psum ks' ≤ psum rest ∧
      Kitten.LFr k.1 (flipPartitionRound part src dst flipped k hs).2.2.2.1.1
  | [], ks, part, src, dst, flipped, k, hs, hd, ht, _, _ => by
    have hp : ¬ src < part.size := by
      intro hp
      have : (part.toList.drop src).length = part.size - src := by simp
      rw [hd] at this; simp [Blocks] at this; omega
    rw [flipPartitionRound, ite_eq_right hp]
    exact ⟨[], by simpa using ht, fun _ h => absurd h List.not_mem_nil, by simp, by simp [psum],
      Kitten.LFr.refl _⟩
  | c :: rest, ks, part, src, dst, flipped, k, hs, hd, ht, hds, hc => by
    have hc0 : ∀ x ∈ c, x ≠ INVALID_LIT := hc c (List.mem_cons_self ..)
    have hd1 : part.toList.drop src = c ++ INVALID_LIT :: Blocks rest := hd
    have hp : src < part.size := drop_lt hd1 (by simp)
    have he := classEnd_eq hd1 hc0
    rw [flipPartitionRound_cons _ _ _ _ _ _ hp]
    have hA : (Blocks ks).length = dst := take_length_eq ht (by simp only [Array.length_toList]; omega)
    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := flipClass_spec (classEnd part src) (Blocks ks) (Blocks rest) c
      [] [] part src dst (classEnd part src - src) flipped k hs hd1 he (by rw [List.append_nil]; exact ht)
      hds List.Sublist.slnil (by rw [he]; simp)
    generalize flipClass part (classEnd part src) src dst (classEnd part src - src) flipped k hs = F
      at f1 f2 f3 f4 f5 f6 f7
    obtain ⟨fp, fq, fsize, fflipped, fk⟩ := F
    dsimp only at f1 f2 f3 f4 f5 f6 f7 ⊢
    rw [he] at f2 f5 ⊢
    have hfe : src + c.length < fp.size := drop_lt f2 (by simp)
    have hd2 : fp.toList.drop (src + c.length + 1) = Blocks rest := (drop_eq_cons f2).2.2
    have hr : ∀ d ∈ rest, ∀ x ∈ d, x ≠ INVALID_LIT := fun d hd => hc d (List.mem_cons_of_mem _ hd)
    by_cases h1 : 1 < fsize
    · obtain ⟨K', hK1, hK2, hK3⟩ := f6 h1
      have hK1' : K'.Sublist c := by simpa using hK1
      simp only [gt_iff_lt, h1, ite_true]
      obtain ⟨ks', i1, i2, i3, i4, i5⟩ := flipPartitionRound_spec rest (ks ++ [K']) (fp.set! fq INVALID_LIT)
        (src + c.length + 1) (fq + 1) fflipped fk.1 fk.2
        (by rw [set_drop (by omega)]; exact hd2)
        (by rw [set_take_succ (by omega), hK3, blocks_append]; simp [Blocks])
        (by omega) hr
      refine ⟨K' :: ks', by rw [i1]; simp, ?_, ?_, ?_, f7.trans i5⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · omega
        · exact i2 d hd
      · simp only [List.flatten_cons]; exact hK1'.append i3
      · simp only [psum_cons]; have := tri_le hK1'.length_le; omega
    · simp only [gt_iff_lt, h1, ite_false]
      obtain ⟨ks', i1, i2, i3, i4, i5⟩ := flipPartitionRound_spec rest ks fp (src + c.length + 1) dst fflipped
        fk.1 fk.2 hd2 (by rw [← hA]; exact f3) (by omega) hr
      refine ⟨ks', i1, i2, ?_, ?_, f7.trans i5⟩
      · simp only [List.flatten_cons]; exact i3.trans (List.sublist_append_right _ _)
      · simp only [psum_cons]; omega

theorem ne_of_flat {cs : List (List Lit)} (h : ∀ x ∈ cs.flatten, x ≠ INVALID_LIT) :
    ∀ c ∈ cs, ∀ x ∈ c, x ≠ INVALID_LIT :=
  fun _ hc x hx => h x (List.mem_flatten.mpr ⟨_, hc, hx⟩)

/-- The rounds of `flip_partition_literals`. -/
theorem flipPartitionRounds_spec (s : Solver) (maxRounds : Nat) : ∀ (n round : Nat), maxRounds - round ≤ n →
    ∀ (sw : Sweeper) (k : SKit) (hs : k.1.status = 10) (cs : List (List Lit)),
    sw.partition.toList = Blocks cs → (∀ x ∈ cs.flatten, x ≠ INVALID_LIT) →
    ∃ P ks, (flipPartitionRounds s maxRounds round sw k hs).1 = { sw with partition := P } ∧
      P.toList = Blocks ks ∧ (∀ c ∈ ks, 2 ≤ c.length) ∧ ks.flatten.Sublist cs.flatten ∧ psum ks ≤ psum cs ∧
      Kitten.LFr k.1 (flipPartitionRounds s maxRounds round sw k hs).2.1 := by
  intro n
  induction n with
  | zero =>
    intro round hn sw k hs cs hp hc
    rw [flipPartitionRounds]
    obtain ⟨ks, r1, r2, r3, r4, r5⟩ := flipPartitionRound_spec cs [] sw.partition 0 0 0 k hs
      (by simpa using hp) (by simp [Blocks]) (Nat.le_refl 0) (ne_of_flat hc)
    generalize flipPartitionRound sw.partition 0 0 0 k hs = F at r1 r5
    obtain ⟨part, dst, flipped, k'⟩ := F
    dsimp only at r1 r5 ⊢
    have hP : (part.shrink dst).toList = Blocks ks := by rw [Array.toList_shrink, r1, List.nil_append]
    have hnr : ¬ (flipped != 0 && round + 1 < maxRounds) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    split
    · exact ⟨_, ks, rfl, hP, r2, r3, r4, r5⟩
    · split
      · exact ⟨_, ks, rfl, hP, r2, r3, r4, r5⟩
      · exact ⟨_, ks, rfl, hP, r2, r3, r4, r5⟩
  | succ n ih =>
    intro round hn sw k hs cs hp hc
    rw [flipPartitionRounds]
    obtain ⟨ks, r1, r2, r3, r4, r5⟩ := flipPartitionRound_spec cs [] sw.partition 0 0 0 k hs
      (by simpa using hp) (by simp [Blocks]) (Nat.le_refl 0) (ne_of_flat hc)
    generalize flipPartitionRound sw.partition 0 0 0 k hs = F at r1 r5
    obtain ⟨part, dst, flipped, k'⟩ := F
    dsimp only at r1 r5 ⊢
    have hP : (part.shrink dst).toList = Blocks ks := by rw [Array.toList_shrink, r1, List.nil_append]
    split
    · exact ⟨_, ks, rfl, hP, r2, r3, r4, r5⟩
    · split
      · exact ⟨_, ks, rfl, hP, r2, r3, r4, r5⟩
      · split
        · rename_i hr
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
          obtain ⟨P, ks2, i1, i2, i3, i4, i5, i6⟩ := ih (round + 1) (by omega)
            { sw with partition := part.shrink dst } k'.1 k'.2 ks hP
            (fun x hx => hc x (r3.subset hx))
          exact ⟨P, ks2, i1, i2, i3, i4.trans r3, Nat.le_trans i5 r4, r5.trans i6⟩
        · exact ⟨_, ks, rfl, hP, r2, r3, r4, r5⟩

/-- `flip_partition_literals` keeps the invariant of the partition and does not add pairs. -/
theorem flipPartitionLiterals_spec (s : Solver) (sw : Sweeper) (k : SKit) (h : PartOK sw.partition) :
    ∃ P, (flipPartitionLiterals s sw k).1 = { sw with partition := P } ∧ PartOK P ∧
      pairs P ≤ pairs sw.partition ∧ Kitten.LFr k.1 (flipPartitionLiterals s sw k).2.1 := by
  unfold flipPartitionLiterals
  dsimp only
  split
  · exact ⟨sw.partition, rfl, h, Nat.le_refl _, Kitten.LFr.refl _⟩
  · split
    · rename_i hs
      obtain ⟨cs, h1, -, h3⟩ := h
      obtain ⟨P, ks, i1, i2, i3, i4, i5, i6⟩ :=
        flipPartitionRounds_spec s _ _ 0 (Nat.le_refl _) sw k hs cs h1 (fun x hx => h3.ne hx)
      have hl : LitsOK ks.flatten := h3.of_sp (SP.of_sub i4)
      refine ⟨P, i1, ⟨ks, i2, Or.inl i3, hl⟩, ?_, i6⟩
      rw [pairs_eq i2 hl, pairs_eq h1 h3]; exact i5
    · exact ⟨sw.partition, rfl, h, Nat.le_refl _, Kitten.LFr.refl _⟩

/-! ### The last class of the partition -/

theorem toList_set! (a : Array Lit) (i : Nat) (x : Lit) : (a.set! i x).toList = a.toList.set i x := by
  change (a.setIfInBounds i x).toList = _
  rw [Array.toList_setIfInBounds]

theorem extOK_of_lt {l : Lit} (h : l.toNat < 2 ^ 31) : Kitten.ExtLitOK l := by
  unfold Kitten.ExtLitOK; omega

theorem extOK_not_of_lt {l : Lit} (h : l.toNat < 2 ^ 31) : Kitten.ExtLitOK (NOT l) := by
  unfold Kitten.ExtLitOK NOT
  rw [Kitten.toNat_xor_one, Kitten.xor_one]
  split <;> omega

theorem eq_nil_or_snoc {α : Type} (l : List α) : l = [] ∨ ∃ L x, l = L ++ [x] := by
  rcases List.eq_nil_or_concat l with e | ⟨L, x, e⟩
  · exact Or.inl e
  · exact Or.inr ⟨L, x, by rw [e, List.concat_eq_append]⟩

theorem blocks_last (cs0 : List (List Lit)) (cl : List Lit) :
    Blocks (cs0 ++ [cl]) = Blocks cs0 ++ cl ++ [INVALID_LIT] := by
  rw [blocks_append]; simp [Blocks]

theorem blocks_ends {cs : List (List Lit)} (h : cs ≠ []) : ∃ M, Blocks cs = M ++ [INVALID_LIT] := by
  rcases eq_nil_or_snoc cs with e | ⟨cs0, c, e⟩
  · exact absurd e h
  · exact ⟨Blocks cs0 ++ c, by rw [e, blocks_last]⟩

theorem get!_mid {part : Array Lit} {L R : List Lit} {x : Lit} (h : part.toList = L ++ x :: R) :
    part[L.length]! = x :=
  (drop_eq_cons (by rw [h, List.drop_left])).2.1

/-- A non-empty partition whose classes have at least two literals ends with a class
  `pre ++ [a, b]`. -/
theorem last_class {part : Array Lit} {cs : List (List Lit)} (h : part.toList = Blocks cs)
    (h2 : ∀ c ∈ cs, 2 ≤ c.length) (hne : 0 < part.size) :
    ∃ cs0 pre a b, cs = cs0 ++ [pre ++ [a, b]] := by
  rcases eq_nil_or_snoc cs with e | ⟨cs0, cl, e⟩
  · subst e
    rw [Blocks] at h
    have := congrArg List.length h
    simp only [Array.length_toList, List.length_nil] at this; omega
  · have hcl : 2 ≤ cl.length := h2 cl (by rw [e]; simp)
    rcases eq_nil_or_snoc cl with e1 | ⟨l1, b, e1⟩
    · subst e1; simp at hcl
    · rcases eq_nil_or_snoc l1 with e2 | ⟨pre, a, e2⟩
      · subst e1 e2; simp at hcl
      · exact ⟨cs0, pre, a, b, by rw [e, e1, e2]; simp⟩

/-- The shape of the partition with the last class `pre ++ [a, b]`. -/
theorem part_shape {part : Array Lit} {cs0 : List (List Lit)} {pre : List Lit} {a b : Lit}
    (h : part.toList = Blocks (cs0 ++ [pre ++ [a, b]])) :
    part.toList = (Blocks cs0 ++ pre) ++ [a, b, INVALID_LIT] ∧
      part.size = (Blocks cs0 ++ pre).length + 3 := by
  have e : part.toList = (Blocks cs0 ++ pre) ++ [a, b, INVALID_LIT] := by
    rw [h, blocks_last]; simp
  refine ⟨e, ?_⟩
  rw [← Array.length_toList, e]; simp only [List.length_append, List.length_cons, List.length_nil]

theorem part_lit {part : Array Lit} {L : List Lit} {a b : Lit}
    (e : part.toList = L ++ [a, b, INVALID_LIT]) (hs : part.size = L.length + 3) :
    part[part.size - 3]! = a ∧ part[part.size - 2]! = b := by
  refine ⟨?_, ?_⟩
  · rw [show part.size - 3 = L.length by omega]
    exact get!_mid (R := [b, INVALID_LIT]) e
  · rw [show part.size - 2 = (L ++ [a]).length by simp; omega]
    exact get!_mid (R := [INVALID_LIT]) (by rw [e]; simp)

/-- The literal before the last two (`third` in `sweep_equivalence_candidates`) is `INVALID_LIT`
  exactly if the last class has two literals. -/
theorem third_nil {part : Array Lit} {cs0 : List (List Lit)} {a b : Lit}
    (h : part.toList = Blocks (cs0 ++ [[] ++ [a, b]])) :
    (if part.size == 3 then INVALID_LIT else part[part.size - 4]!) = INVALID_LIT := by
  obtain ⟨e, hs⟩ := part_shape h
  simp only [List.append_nil] at e hs
  by_cases h0 : cs0 = []
  · subst h0; simp [Blocks] at hs; simp [hs]
  · obtain ⟨M, eM⟩ := blocks_ends h0
    rw [eM] at e hs
    simp only [List.length_append, List.length_singleton] at hs
    have h3 : (part.size == 3) = false := by simp; omega
    rw [h3, ite_eq_right (by simp), show part.size - 4 = M.length by omega]
    exact get!_mid (R := [a, b, INVALID_LIT]) (by rw [e]; simp)

theorem third_cons {part : Array Lit} {cs0 : List (List Lit)} {pre : List Lit} {a b : Lit}
    (h : part.toList = Blocks (cs0 ++ [pre ++ [a, b]])) (hp : pre ≠ [])
    (hl : ∀ x ∈ pre, x ≠ INVALID_LIT) :
    (if part.size == 3 then INVALID_LIT else part[part.size - 4]!) ≠ INVALID_LIT := by
  obtain ⟨e, hs⟩ := part_shape h
  rcases eq_nil_or_snoc pre with e1 | ⟨pre0, y, e1⟩
  · exact absurd e1 hp
  · subst e1
    simp only [List.length_append, List.length_singleton] at hs
    have h3 : (part.size == 3) = false := by simp; omega
    rw [h3, ite_eq_right (by simp), show part.size - 4 = (Blocks cs0 ++ pre0).length by simp; omega]
    rw [get!_mid (L := Blocks cs0 ++ pre0) (R := [a, b, INVALID_LIT]) (x := y) (by rw [e]; simp)]
    exact hl y (by simp)

theorem shrink3 {part : Array Lit} {L : List Lit} {a b : Lit}
    (e : part.toList = L ++ [a, b, INVALID_LIT]) (hs : part.size = L.length + 3) :
    (part.shrink (part.size - 3)).toList = L := by
  rw [Array.toList_shrink, e, hs, Nat.add_sub_cancel, List.take_left]

theorem flip1_part {part : Array Lit} {L : List Lit} {a b : Lit}
    (e : part.toList = L ++ [a, b, INVALID_LIT]) (hs : part.size = L.length + 3) :
    (((part.set! (part.size - 3) b).set! (part.size - 2) INVALID_LIT).shrink (part.size - 1)).toList =
      L ++ [b, INVALID_LIT] := by
  rw [Array.toList_shrink, toList_set!, toList_set!, e, hs]
  rw [show L.length + 3 - 3 = L.length by omega, show L.length + 3 - 2 = L.length + 1 by omega,
    show L.length + 3 - 1 = L.length + 2 by omega]
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self,
    List.set_append_right _ _ (by simp), show L.length + 1 - L.length = 1 by omega]
  simp only [List.set_cons_succ, List.set_cons_zero]
  rw [List.take_length_add_append]; rfl

theorem flip2_part {part : Array Lit} {L : List Lit} {a b : Lit}
    (e : part.toList = L ++ [a, b, INVALID_LIT]) (hs : part.size = L.length + 3) :
    ((part.set! (part.size - 2) INVALID_LIT).shrink (part.size - 1)).toList = L ++ [a, INVALID_LIT] := by
  rw [Array.toList_shrink, toList_set!, e, hs]
  rw [show L.length + 3 - 2 = L.length + 1 by omega, show L.length + 3 - 1 = L.length + 2 by omega]
  rw [List.set_append_right _ _ (by simp), show L.length + 1 - L.length = 1 by omega]
  simp only [List.set_cons_succ, List.set_cons_zero]
  rw [List.take_length_add_append]; rfl

theorem partOK_of {P : Array Lit} {ks cs : List (List Lit)} (hP : P.toList = Blocks ks)
    (h2 : ∀ c ∈ ks, 2 ≤ c.length) (hs : SP ks.flatten cs.flatten) (hl : LitsOK cs.flatten) :
    PartOK P ∧ pairs P = psum ks :=
  ⟨⟨ks, hP, Or.inl h2, hl.of_sp hs⟩, pairs_eq hP (hl.of_sp hs)⟩

theorem psum_last (cs0 : List (List Lit)) (c : List Lit) : psum (cs0 ++ [c]) = psum cs0 + tri c.length := by
  rw [psum_append]; simp [psum]

/-! ### `sweep_remove` -/

theorem findInPartition_spec {part : Array Lit} {x : Lit} : ∀ (M : List Lit) (p : Nat) {R : List Lit},
    part.toList.drop p = M ++ x :: R → x ∉ M → findInPartition part x p = p + M.length
  | [], p, R, h, _ => by
    obtain ⟨hp, hx, -⟩ := drop_eq_cons h
    rw [findInPartition, ite_eq_left hp, ite_eq_right (by simp [hx])]
    rfl
  | y :: M, p, R, h, hn => by
    obtain ⟨hp, hy, hd⟩ := drop_eq_cons h
    have hne : y ≠ x := fun e => hn (e ▸ List.mem_cons_self ..)
    rw [findInPartition, ite_eq_left hp, ite_eq_left (by simp [hy, hne])]
    rw [findInPartition_spec M (p + 1) hd (fun hm => hn (List.mem_cons_of_mem _ hm))]
    simp only [List.length_cons]; omega

theorem snoc_ind {α : Type} {m : List α → Prop} (h0 : m []) (h1 : ∀ L x, m L → m (L ++ [x])) :
    ∀ l, m l := by
  intro l
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact h0
  | cons x L ih => rw [List.reverse_cons]; exact h1 _ _ ih

theorem classBegin_spec {part : Array Lit} {M : List Lit} (hM : M = [] ∨ ∃ M', M = M' ++ [INVALID_LIT])
    (P : List Lit) : ∀ (R : List Lit), part.toList = M ++ P ++ R → (∀ y ∈ P, y ≠ INVALID_LIT) →
      classBegin part (M.length + P.length) = M.length := by
  induction P using snoc_ind with
  | h0 =>
    intro R h _
    rcases hM with e | ⟨M', e⟩
    · subst e; rw [List.length_nil, classBegin]; simp
    · rw [List.length_nil, Nat.add_zero, classBegin, ite_eq_left (by rw [e]; simp)]
      have hg : part[M.length - 1]! = INVALID_LIT := by
        rw [show M.length - 1 = M'.length by rw [e]; simp]
        exact get!_mid (R := R) (by rw [h, e]; simp)
      rw [ite_eq_right (by simp [hg])]
  | h1 P y ih =>
    intro R h hP
    have hy : y ≠ INVALID_LIT := hP y (by simp)
    rw [List.length_append, List.length_singleton, ← Nat.add_assoc, classBegin, ite_eq_left (by omega),
      Nat.add_sub_cancel]
    have hg : part[M.length + P.length]! = y := by
      rw [show M.length + P.length = (M ++ P).length by simp]
      exact get!_mid (R := R) (by rw [h]; simp)
    rw [ite_eq_left (by simp [hg, hy])]
    exact ih (y :: R) (by rw [h]; simp) (fun z hz => hP z (by simp [hz]))

theorem extract_zero (a : Array Lit) (n : Nat) : (a.extract 0 n).toList = a.toList.take n := by
  rw [Array.toList_extract, List.extract_eq_take_drop]; simp

theorem extract_end (a : Array Lit) (n : Nat) : (a.extract n a.size).toList = a.toList.drop n := by
  rw [Array.toList_extract, List.extract_eq_take_drop]
  exact List.take_of_length_le (by simp)

/-- `sweep_remove` of the first occurrence `x` of the partition: `x` is removed from its class,
  and a class of two literals is removed. -/
theorem sweepRemove_spec (sw : Sweeper) {A B : List (List Lit)} {P Q : List Lit} {x : Lit}
    (h : sw.partition.toList = Blocks (A ++ (P ++ x :: Q) :: B)) (hA : x ∉ Blocks A ++ P)
    (hP : ∀ y ∈ P, y ≠ INVALID_LIT) (hQ : ∀ y ∈ Q, y ≠ INVALID_LIT) (hx : x ≠ INVALID_LIT) :
    (sweepRemove sw x).partition.toList =
      if P.length + 1 + Q.length = 2 then Blocks (A ++ B) else Blocks (A ++ (P ++ Q) :: B) := by
  have h1 : sw.partition.toList = (Blocks A ++ P) ++ x :: (Q ++ INVALID_LIT :: Blocks B) := by
    rw [h, blocks_append]; simp [Blocks]
  have hf : findInPartition sw.partition x 0 = (Blocks A ++ P).length :=
    (findInPartition_spec (Blocks A ++ P) 0 (by rw [List.drop_zero, h1]) hA).trans (Nat.zero_add _)
  have hM : Blocks A = [] ∨ ∃ M', Blocks A = M' ++ [INVALID_LIT] := by
    by_cases e : A = []
    · subst e; exact Or.inl rfl
    · exact Or.inr (blocks_ends e)
  have hb : classBegin sw.partition (Blocks A ++ P).length = (Blocks A).length := by
    rw [List.length_append]
    exact classBegin_spec hM P (x :: (Q ++ INVALID_LIT :: Blocks B)) h1 hP
  have he : classEnd sw.partition (Blocks A ++ P).length = (Blocks A ++ P).length + (x :: Q).length := by
    apply classEnd_eq (L := Blocks B)
    · rw [h1, List.drop_left, List.cons_append]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hQ y hy
  unfold sweepRemove
  dsimp only
  rw [hf, hb, he]
  simp only [List.length_append, List.length_cons]
  have hsz : (Blocks A).length + P.length + (Q.length + 1) - (Blocks A).length = P.length + 1 + Q.length := by
    omega
  rw [hsz]
  by_cases h2 : P.length + 1 + Q.length = 2
  · rw [ite_eq_left (by simp [h2]), ite_eq_left h2, Array.toList_append, extract_zero, extract_end, h1, blocks_append]
    have e1 : (Blocks A ++ P) ++ x :: (Q ++ INVALID_LIT :: Blocks B) =
        Blocks A ++ ((P ++ x :: Q ++ [INVALID_LIT]) ++ Blocks B) := by simp
    have e2 : Blocks A ++ (P ++ x :: Q ++ [INVALID_LIT] ++ Blocks B) =
        (Blocks A ++ (P ++ x :: Q ++ [INVALID_LIT])) ++ Blocks B := by simp
    rw [e1, List.take_left, e2]
    rw [show (Blocks A).length + P.length + (Q.length + 1) + 1 =
        (Blocks A ++ (P ++ x :: Q ++ [INVALID_LIT])).length by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega, List.drop_left]
  · rw [ite_eq_right (by simp [h2]), ite_eq_right h2, Array.toList_append, extract_zero, extract_end, h1,
      show (Blocks A).length + P.length = (Blocks A ++ P).length by simp, List.take_left,
      ← List.drop_drop, List.drop_left]
    simp [blocks_append, Blocks]

/-! ### The fields of the sweeper -/

theorem setCore_fields (sw : Sweeper) (i : Nat) (c : Array Lit) :
    (sw.setCore i c).partition = sw.partition ∧ (sw.setCore i c).limTicks = sw.limTicks := by
  unfold Sweeper.setCore; split <;> exact ⟨rfl, rfl⟩

theorem addCore_fields (s : Solver) (sw : Sweeper) (i : Nat) :
    (addCore s sw i).2.partition = sw.partition ∧ (addCore s sw i).2.limTicks = sw.limTicks := by
  unfold addCore; dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact setCore_fields _ _ _

theorem clearCore_fields (s : Solver) (sw : Sweeper) (i : Nat) :
    (clearCore s sw i).partition = sw.partition ∧ (clearCore s sw i).limTicks = sw.limTicks := by
  unfold clearCore; split
  · exact ⟨rfl, rfl⟩
  · exact setCore_fields _ _ _

theorem saveCore_fields (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 20) (i : Nat) :
    (saveCore s sw k hs i).1.partition = sw.partition ∧ (saveCore s sw k hs i).1.limTicks = sw.limTicks :=
  setCore_fields _ _ _

theorem scheduleInner_fields (s : Solver) (sw : Sweeper) (idx : UInt32) :
    (scheduleInner s sw idx).partition = sw.partition ∧ (scheduleInner s sw idx).limTicks = sw.limTicks := by
  unfold scheduleInner
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem sweepRefine_eq (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 10) :
    ∃ sw0 : Sweeper, sw0.partition = sw.partition ∧ sw0.reprs = sw.reprs ∧ sw0.limTicks = sw.limTicks ∧
      sweepRefine s sw k hs = if sw0.partition.isEmpty then sw0 else sweepRefinePartition s sw0 k hs := by
  unfold sweepRefine
  dsimp only
  split
  · exact ⟨sw, rfl, rfl, rfl, rfl⟩
  · exact ⟨sweepRefineBackbone s sw k hs, rfl, rfl, rfl, rfl⟩

theorem sweepRefinePartition_fields (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 10) :
    (sweepRefinePartition s sw k hs).partition = (refinePartitionLoop s k hs sw.partition 0 sw.reprs #[]).2 ∧
      (sweepRefinePartition s sw k hs).limTicks = sw.limTicks := by
  unfold sweepRefinePartition
  generalize refinePartitionLoop s k hs sw.partition 0 sw.reprs #[] = R
  obtain ⟨r, out⟩ := R
  exact ⟨rfl, rfl⟩

theorem sweepRefine_fields (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 10)
    (hne : sw.partition.isEmpty = false) :
    (sweepRefine s sw k hs).partition = (refinePartitionLoop s k hs sw.partition 0 sw.reprs #[]).2 ∧
      (sweepRefine s sw k hs).limTicks = sw.limTicks := by
  obtain ⟨sw0, e1, e2, e3, e⟩ := sweepRefine_eq s sw k hs
  rw [e]
  simp only [e1, hne, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨f1, f2⟩ := sweepRefinePartition_fields s sw0 k hs
  rw [f1, f2, e1, e2, e3]
  exact ⟨rfl, rfl⟩

theorem sweepRemove_part {sw sw' : Sweeper} (h : sw.partition = sw'.partition) (x : Lit) :
    (sweepRemove sw x).partition = (sweepRemove sw' x).partition := by
  unfold sweepRemove; rw [h]

/-- `sweep_equivalence`: the partition is that of `sweep_remove` of `lit` or `other`. -/
theorem sweepEquivalence_fields (s : Solver) (sw : Sweeper) (lit other : Lit)
    (hv : lit.toNat / 2 ≠ other.toNat / 2) :
    ∃ x, (x = lit ∨ x = other) ∧
      (sweepEquivalence s sw lit other hv).2.partition = (sweepRemove sw x).partition ∧
      (sweepEquivalence s sw lit other hv).2.limTicks = sw.limTicks := by
  have hc : (sweepEquivalenceCores s sw lit other).2.partition = sw.partition ∧
      (sweepEquivalenceCores s sw lit other).2.limTicks = sw.limTicks := by
    unfold sweepEquivalenceCores
    dsimp only
    obtain ⟨a1, a2⟩ := addCore_fields (s.incSweepEquivalences) sw 0
    generalize addCore (s.incSweepEquivalences) sw 0 = r0 at a1 a2
    obtain ⟨b1, b2⟩ := clearCore_fields (addBinary r0.1 lit (NOT other)) r0.2 0
    generalize clearCore (addBinary r0.1 lit (NOT other)) r0.2 0 = c0 at b1 b2
    obtain ⟨d1, d2⟩ := addCore_fields (addBinary r0.1 lit (NOT other)) c0 1
    generalize addCore (addBinary r0.1 lit (NOT other)) c0 1 = r1 at d1 d2
    obtain ⟨e1, e2⟩ := clearCore_fields (addBinary r1.1 (NOT lit) other) r1.2 1
    exact ⟨e1.trans (d1.trans (b1.trans a1)), e2.trans (d2.trans (b2.trans a2))⟩
  unfold sweepEquivalence
  generalize sweepEquivalenceCores s sw lit other = r at hc
  split
  · refine ⟨other, Or.inr rfl, ?_⟩
    unfold sweepEquivalenceRepr
    dsimp only
    rw [(scheduleInner_fields _ _ _).1, (scheduleInner_fields _ _ _).2]
    exact ⟨sweepRemove_part hc.1 other, hc.2⟩
  · refine ⟨lit, Or.inl rfl, ?_⟩
    unfold sweepEquivalenceRepr
    dsimp only
    rw [(scheduleInner_fields _ _ _).1, (scheduleInner_fields _ _ _).2]
    exact ⟨sweepRemove_part hc.1 lit, hc.2⟩

theorem _root_.LeanKissat.Sweep.Refines.two {v : Lit → Int8} {cs es : List (List Lit)} (h : Refines v cs es) :
    ∀ e ∈ es, 2 ≤ e.length := by
  induction h with
  | nil => intro e he; exact absurd he List.not_mem_nil
  | cons hP hN hp hn hr ih =>
    rename_i c cs es P N
    intro e he
    simp only [List.mem_append] at he
    rcases he with (he | he) | he
    · unfold blkL at he; split at he
      · simp at he; rw [he]; assumption
      · exact absurd he List.not_mem_nil
    · unfold blkL at he; split at he
      · simp at he; rw [he]; assumption
      · exact absurd he List.not_mem_nil
    · exact ih e he

theorem mem_blocks {x : Lit} : ∀ {cs : List (List Lit)}, x ∈ Blocks cs → x = INVALID_LIT ∨ x ∈ cs.flatten
  | [], h => absurd h List.not_mem_nil
  | c :: cs, h => by
    simp only [Blocks, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exact Or.inr (by simp [h])
    · exact Or.inl h
    · rcases mem_blocks h with e | e
      · exact Or.inl e
      · exact Or.inr (by simp [e])

theorem nodup_of_map_half {L : List Lit} (h : (L.map (· / 2)).Nodup) : L.Nodup :=
  List.Pairwise.of_map (R := fun x y : Lit => x ≠ y) (· / 2) (fun _ _ hab e => hab (by rw [e])) h

/-- The last two literals of the partition occur once. -/
theorem last_not_mem {cs0 : List (List Lit)} {pre : List Lit} {a b : Lit}
    (hl : LitsOK (cs0 ++ [pre ++ [a, b]]).flatten) :
    a ∉ Blocks cs0 ++ pre ∧ b ∉ Blocks cs0 ++ (pre ++ [a]) := by
  have hn : (cs0.flatten ++ pre ++ [a, b]).Nodup := by
    have := nodup_of_map_half hl.2; simpa using this
  have ha : a ≠ INVALID_LIT := hl.ne (by simp)
  have hb : b ≠ INVALID_LIT := hl.ne (by simp)
  have hn' : (cs0.flatten ++ (pre ++ [a]) ++ [b]).Nodup := by simpa using hn
  rw [List.nodup_append] at hn hn'
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · have hm' : a ∈ cs0.flatten ++ pre := by
      rcases List.mem_append.mp hm with h | h
      · rcases mem_blocks h with e | e
        · exact absurd e ha
        · exact List.mem_append_left _ e
      · exact List.mem_append_right _ h
    exact hn.2.2 a hm' a (by simp) rfl
  · have hm' : b ∈ cs0.flatten ++ (pre ++ [a]) := by
      rcases List.mem_append.mp hm with h | h
      · rcases mem_blocks h with e | e
        · exact absurd e hb
        · exact List.mem_append_left _ e
      · exact List.mem_append_right _ h
    exact hn'.2.2 b hm' b (by simp) rfl

/-- A partition whose last class `pre ++ [a, b]` lost `a` or `b`. -/
theorem shrunk_ok {part P : Array Lit} {cs0 : List (List Lit)} {pre : List Lit} {a b y : Lit}
    (hcs : part.toList = Blocks (cs0 ++ [pre ++ [a, b]])) (hl : LitsOK (cs0 ++ [pre ++ [a, b]]).flatten)
    (h2 : ∀ c ∈ cs0, 2 ≤ c.length) (hy : y = a ∨ y = b)
    (hP : P.toList = Blocks cs0 ∨ (pre ≠ [] ∧ P.toList = Blocks (cs0 ++ [pre ++ [y]]))) :
    PartOK P ∧ pairs P < pairs part := by
  have hpairs : pairs part = psum cs0 + tri (pre.length + 2) := by
    rw [pairs_eq hcs hl, psum_last]; simp
  rcases hP with hP | ⟨hp, hP⟩
  · obtain ⟨h1, h3⟩ := partOK_of (cs := cs0 ++ [pre ++ [a, b]]) hP h2
      (SP.of_sub (by simp)) hl
    refine ⟨h1, ?_⟩
    rw [h3, hpairs]
    have := tri_lt (m := 0) (n := pre.length + 2) (by omega) (by omega)
    have : tri 0 = 0 := rfl
    omega
  · have hlen : 1 ≤ pre.length := by
      cases pre with
      | nil => exact absurd rfl hp
      | cons _ _ => simp
    have hsub : (cs0 ++ [pre ++ [y]]).flatten.Sublist (cs0 ++ [pre ++ [a, b]]).flatten := by
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
      refine (List.Sublist.refl _).append ((List.Sublist.refl _).append ?_)
      rcases hy with rfl | rfl
      · exact (List.Sublist.refl _).cons_cons _ |>.trans (by simp)
      · exact List.Sublist.cons _ (List.Sublist.refl _)
    obtain ⟨h1, h3⟩ := partOK_of hP (fun c hc => by
      rcases List.mem_append.mp hc with hc | hc
      · exact h2 c hc
      · simp at hc; rw [hc]; simp; omega) (SP.of_sub hsub) hl
    refine ⟨h1, ?_⟩
    rw [h3, hpairs, psum_last]
    have := tri_lt (m := pre.length + 1) (n := pre.length + 2) (by omega) (by omega)
    simp only [List.length_append, List.length_singleton]
    omega

/-- `sweep_refine` keeps the invariant of the partition. -/
theorem sweepRefine_part (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 10)
    (h : PartOK sw.partition) :
    PartOK (sweepRefine s sw k hs).partition ∧ (sweepRefine s sw k hs).limTicks = sw.limTicks := by
  obtain ⟨sw0, e1, e2, e3, e⟩ := sweepRefine_eq s sw k hs
  rw [e]
  split
  · exact ⟨by rw [e1]; exact h, e3⟩
  · obtain ⟨f1, f2⟩ := sweepRefinePartition_fields s sw0 k hs
    rw [f1, f2, e1, e2]
    refine ⟨?_, e3⟩
    obtain ⟨cs, hcs, -, hl⟩ := h
    obtain ⟨es, hes, hres⟩ := refinePartitionLoop_spec s k hs sw.partition cs 0 sw.reprs #[]
      (by rw [List.drop_zero]; exact hcs) hl.flat_ne
    exact (partOK_of (by rw [hres]; simp) hes.two hes.le.2 hl).1

/-! ### The solver calls of `sweep_equivalence_candidates` -/

theorem sweepAssume_val {n : Nat} (k : {k : Kitten // Kitten.SKn n k}) (hn : n ≤ 1) (lit : Lit)
    (hb : Kitten.ExtLitOK lit) : (sweepAssume k hn lit hb).1 = k.1.kittenAssume lit (k.2.assumePre hn) hb := by
  unfold sweepAssume; rfl

theorem sweepAssume_ltk {n : Nat} (k : {k : Kitten // Kitten.SKn n k}) (hn : n ≤ 1) (lit : Lit)
    (hb : Kitten.ExtLitOK lit) : Kitten.LFr k.1 (sweepAssume k hn lit hb).1 := by
  rw [sweepAssume_val]; exact Kitten.kittenAssume_ltk _ _ _ _

theorem sweepSolve_ltk (s : Solver) (k : {k : Kitten // Kitten.SKn 2 k ∧ k.status = 0}) :
    Kitten.LFr k.1 (sweepSolve s k).k.1 := by
  unfold sweepSolve; dsimp only
  exact (Kitten.kittenRandomizePhases_ltk _).trans (Kitten.kittenSolve_ltk _ _)

theorem sweepSolve2_ltk (s : Solver) (k : SKit) (a b : Lit) (ha : Kitten.ExtLitOK a)
    (hb : Kitten.ExtLitOK b) : Kitten.LFr k.1 (sweepSolve2 s k a b ha hb).k.1 := by
  unfold sweepSolve2; dsimp only
  exact ((sweepAssume_ltk ⟨k.1, k.2⟩ (Nat.zero_le _) a ha).trans
    (sweepAssume_ltk ⟨(sweepAssume ⟨k.1, k.2⟩ (Nat.zero_le _) a ha).1,
      (sweepAssume ⟨k.1, k.2⟩ (Nat.zero_le _) a ha).2.1⟩ (Nat.le_refl _) b hb)).trans (sweepSolve_ltk s _)

theorem sweepSolve_model2 (s : Solver) (K : {k : Kitten // Kitten.SKn 2 k ∧ k.status = 0}) {k : Kitten}
    (hk : Kitten.SKn 0 k) (a b : Lit) (ha : Kitten.ExtLitOK a) (hb : Kitten.ExtLitOK b)
    (h1 : k.assumptions.size + 1 < 2 ^ 31) (h2 : (k.kittenAssume a h1 ha).assumptions.size + 1 < 2 ^ 31)
    (e : K.1 = (k.kittenAssume a h1 ha).kittenAssume b h2 hb) (h10 : (sweepSolve s K).res = 10) :
    (sweepSolve s K).k.1.kittenValue a ((sweepSolve s K).hs.trans h10) = 1 ∧
      (sweepSolve s K).k.1.kittenValue b ((sweepSolve s K).hs.trans h10) = 1 := by
  obtain ⟨K1, K2⟩ := K
  dsimp only at e
  unfold sweepSolve at h10 ⊢
  dsimp only at h10 ⊢
  exact Kitten.assume2_solve_model' hk a b ha hb h1 h2 rfl e _ h10 _

theorem sweepSolve2_model (s : Solver) (k : SKit) (a b : Lit) (ha : Kitten.ExtLitOK a)
    (hb : Kitten.ExtLitOK b) (h10 : (sweepSolve2 s k a b ha hb).res = 10) :
    (sweepSolve2 s k a b ha hb).k.1.kittenValue a ((sweepSolve2 s k a b ha hb).hs.trans h10) = 1 ∧
      (sweepSolve2 s k a b ha hb).k.1.kittenValue b ((sweepSolve2 s k a b ha hb).hs.trans h10) = 1 :=
  sweepSolve_model2 s _ k.2 a b ha hb (k.2.assumePre (Nat.zero_le _))
    ((k.2.assume (Nat.zero_le _) a ha).1.assumePre (Nat.le_refl _)) (by simp only [sweepAssume_val]) h10

theorem sweepSolve2_zero (s : Solver) (k : SKit) (a b : Lit) (ha : Kitten.ExtLitOK a)
    (hb : Kitten.ExtLitOK b) (h10 : (sweepSolve2 s k a b ha hb).res ≠ 10)
    (h20 : (sweepSolve2 s k a b ha hb).res ≠ 20) :
    Kitten.LimHit (sweepSolve2 s k a b ha hb).k.1 ∨ (sweepSolve2 s k a b ha hb).k.1.outOfResources = true := by
  have key : ∀ (k3 : Kitten) (hK : Kitten.KInv k3), (k3.kittenSolve hK).1 ≠ 10 →
      (k3.kittenSolve hK).1 ≠ 20 →
      Kitten.LimHit (k3.kittenSolve hK).2 ∨ (k3.kittenSolve hK).2.outOfResources = true := by
    intro k3 hK h1 h2
    rcases Kitten.kittenSolve_res k3 hK with e | e | e
    · exact Kitten.kittenSolve_zero k3 hK e
    · exact absurd e h1
    · exact absurd e h2
  unfold sweepSolve2 sweepSolve at h10 h20 ⊢
  dsimp only at h10 h20 ⊢
  exact key _ _ h10 h20
theorem saveCore_ltk (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 20) (i : Nat) :
    Kitten.LFr k.1 (saveCore s sw k hs i).2.1 :=
  Kitten.kittenComputeClausalCore_ltk _ _ (k.2.sem (k.2.inv.1.status_flag (by rw [hs]; decide))) _

theorem sweepFlipPair_ltk (k : SKit) (lit other : Lit) : Kitten.LFr k.1 (sweepFlipPair k lit other).2.1 := by
  unfold sweepFlipPair
  split
  · dsimp only
    split
    · exact Kitten.kittenFlipLiteral_ltk _ _ _
    · split
      · exact (Kitten.kittenFlipLiteral_ltk _ _ _).trans (Kitten.kittenFlipLiteral_ltk _ _ _)
      · exact (Kitten.kittenFlipLiteral_ltk _ _ _).trans (Kitten.kittenFlipLiteral_ltk _ _ _)
  · exact Kitten.LFr.refl _

/-! ### The certificate of the partition loop -/

/-- The certificate of the partition loop of `sweep_variable` (erased): the invariant of the
  partition, kitten's ticks limit at least that of the sweeper (`set_kitten_ticks_limit`), and the
  termination flag of kitten unset. -/
structure PartPre (sw : Sweeper) (k : SKit) : Prop where
  part : PartOK sw.partition
  lim : sw.limTicks ≤ k.1.limitTicks
  term : k.1.kissat.terminated = false

theorem PartPre.lfr {sw sw' : Sweeper} {k k' : SKit} (h : PartPre sw k) (hp : PartOK sw'.partition)
    (hl : sw'.limTicks = sw.limTicks) (hf : Kitten.LFr k.1 k'.1) : PartPre sw' k' :=
  ⟨hp, by rw [hl, hf.limit]; exact h.lim, by rw [hf.terminated]; exact h.term⟩

/-- Kitten answering 0 hits the ticks limit of the sweeper (`kitten_ticks_limit_hit`). -/
theorem PartPre.hit {sw : Sweeper} {k : SKit} (h : PartPre sw k)
    (hr : Kitten.LimHit k.1 ∨ k.1.outOfResources = true) : kittenTicksLimitHit sw k = true := by
  unfold kittenTicksLimitHit
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rcases hr with (h1 | h1) | h1
  · left
    have := h.lim
    simp only [UInt64.le_iff_toNat_le] at this h1 ⊢
    omega
  · rw [h.term] at h1; exact absurd h1 (by decide)
  · exact Or.inr h1

/-- The end of one round of the partition loop: the certificate holds again, and the ticks limit
  is hit or the pairs of the partition drop. -/
def SecOK (sw sw' : Sweeper) (k' : SKit) : Prop :=
  PartPre sw' k' ∧ (kittenTicksLimitHit sw' k' = true ∨ pairs sw'.partition < pairs sw.partition)

/-- The literals of the last class are below `2 ^ 31`, of distinct variables. -/
theorem part_lits {part : Array Lit} (hp : PartOK part) (h3 : part.size > 2) :
    Kitten.ExtLitOK part[part.size - 3]! ∧ Kitten.ExtLitOK (NOT part[part.size - 3]!) ∧
      Kitten.ExtLitOK part[part.size - 2]! ∧ Kitten.ExtLitOK (NOT part[part.size - 2]!) ∧
      part[part.size - 3]!.toNat / 2 ≠ part[part.size - 2]!.toNat / 2 := by
  obtain ⟨cs, hcs, hc2, hlok⟩ := hp
  have hc2' : ∀ c ∈ cs, 2 ≤ c.length := hc2.resolve_right (by omega)
  obtain ⟨cs0, pre, a, b, rfl⟩ := last_class hcs hc2' (by omega)
  obtain ⟨e, hsz⟩ := part_shape hcs
  obtain ⟨ea, eb⟩ := part_lit e hsz
  rw [ea, eb]
  have ha : a.toNat < 2 ^ 31 := hlok.1 a (by simp)
  have hb : b.toNat < 2 ^ 31 := hlok.1 b (by simp)
  refine ⟨extOK_of_lt ha, extOK_not_of_lt ha, extOK_of_lt hb, extOK_not_of_lt hb, fun hab => ?_⟩
  have hn : (cs0.flatten ++ pre ++ [a, b]).map (· / 2) |>.Nodup := by simpa using hlok.2
  simp only [List.map_append, List.map_cons, List.map_nil] at hn
  have h2 : [a / 2, b / 2].Nodup := (List.nodup_append.mp hn).2.1
  have : a / 2 ≠ b / 2 := by simpa using h2
  apply this
  apply UInt32.toNat_inj.mp
  rw [sw_div2_toNat, sw_div2_toNat]; exact hab

theorem isEmpty_false {α : Type} {a : Array α} (h : a.size ≠ 0) : a.isEmpty = false := by
  cases e : a.isEmpty
  · rfl
  · exact absurd (Array.isEmpty_iff_size_eq_zero.mp e) h

/-- The refinement after kitten found a model where `x` is false and `y` true, for `x` and `y`
  in the last class. -/
theorem refine_ok {s : Solver} {sw sw' : Sweeper} {k : SKit} (hs : k.1.status = 10)
    {cs0 : List (List Lit)} {pre : List Lit} {a b x y : Lit}
    (hcs : sw.partition.toList = Blocks (cs0 ++ [pre ++ [a, b]]))
    (hl : LitsOK (cs0 ++ [pre ++ [a, b]]).flatten) (hx : x = a ∨ x = b) (hy : y = a ∨ y = b)
    (hvx : k.1.kittenValue x hs < 0) (hvy : k.1.kittenValue y hs > 0)
    (hp : sw'.partition = (sweepRefine s sw k hs).partition) :
    PartOK sw'.partition ∧ pairs sw'.partition < pairs sw.partition := by
  have hne : sw.partition.isEmpty = false := by
    obtain ⟨-, hsz⟩ := part_shape hcs
    exact isEmpty_false (by omega)
  obtain ⟨f1, -⟩ := sweepRefine_fields s sw k hs hne
  obtain ⟨es, hes, hres⟩ := refinePartitionLoop_spec s k hs sw.partition _ 0 sw.reprs #[]
    (by rw [List.drop_zero]; exact hcs) hl.flat_ne
  have hP : sw'.partition.toList = Blocks es := by rw [hp, f1, hres]; simp
  have hmem : ∀ z, (z = a ∨ z = b) → z ∈ pre ++ [a, b] := by
    intro z hz; rcases hz with rfl | rfl <;> simp
  have hlt := hes.lt (c := pre ++ [a, b]) (by simp) (hmem x hx) (hmem y hy) hvx hvy
  obtain ⟨h1, h2⟩ := partOK_of hP hes.two hes.le.2 hl
  exact ⟨h1, by rw [h2, pairs_eq hcs hl]; exact hlt⟩

theorem int8_neg_one_lt : (-1 : Int8) < 0 := by decide
theorem int8_one_gt : (1 : Int8) > 0 := by decide

/-- The shape of the partition at a call of `sweep_equivalence_candidates`: the last class ends
  with `lit` and `other`. -/
structure LastOK (part : Array Lit) (cs0 : List (List Lit)) (pre : List Lit) (lit other : Lit) : Prop where
  cs : part.toList = Blocks (cs0 ++ [pre ++ [lit, other]])
  lok : LitsOK (cs0 ++ [pre ++ [lit, other]]).flatten
  c0 : ∀ c ∈ cs0, 2 ≤ c.length
  pre : ∀ x ∈ pre, x ≠ INVALID_LIT

theorem LastOK.congr {part part' : Array Lit} {cs0 : List (List Lit)} {pre : List Lit} {lit other : Lit}
    (h : LastOK part cs0 pre lit other) (e : part' = part) : LastOK part' cs0 pre lit other :=
  ⟨by rw [e]; exact h.cs, h.lok, h.c0, h.pre⟩

theorem LastOK.ne {part : Array Lit} {cs0 : List (List Lit)} {pre : List Lit} {lit other : Lit}
    (h : LastOK part cs0 pre lit other) : part.isEmpty = false := by
  obtain ⟨-, hsz⟩ := part_shape h.cs
  exact isEmpty_false (by omega)

theorem SecOK.of_part {sw sw0 sw' : Sweeper} {k' : SKit} (h : SecOK sw sw' k')
    (e : sw.partition = sw0.partition) : SecOK sw0 sw' k' := by
  unfold SecOK at h ⊢; rw [← e]; exact h

/-- The equivalence of `lit` and `other` found: one of them leaves the partition. -/
theorem secEquiv_ok (s : Solver) (sw : Sweeper) (k : SKit) (lit other : Lit)
    (hv : lit.toNat / 2 ≠ other.toNat / 2) {cs0 : List (List Lit)} {pre : List Lit}
    (h : LastOK sw.partition cs0 pre lit other) (hP : PartPre sw k) :
    SecOK sw (sweepEquivalence s sw lit other hv).2 k := by
  obtain ⟨x, hx, ex, el⟩ := sweepEquivalence_fields s sw lit other hv
  have hnm := last_not_mem h.lok
  have hE : PartOK (sweepEquivalence s sw lit other hv).2.partition ∧
      pairs (sweepEquivalence s sw lit other hv).2.partition < pairs sw.partition := by
    rw [ex]
    rcases hx with rfl | rfl
    · have hrm := sweepRemove_spec sw (A := cs0) (B := []) (P := pre) (Q := [other])
        (h.cs.trans (by simp)) hnm.1 h.pre
        (by intro y hy; simp at hy; rw [hy]; exact h.lok.ne (by simp))
        (h.lok.ne (by simp))
      refine shrunk_ok h.cs h.lok h.c0 (Or.inr rfl) ?_
      rw [hrm]
      by_cases hpn : pre = []
      · left; simp [hpn]
      · right; exact ⟨hpn, by simp [hpn, blocks_append, Blocks]⟩
    · have hrm := sweepRemove_spec sw (A := cs0) (B := []) (P := pre ++ [lit]) (Q := [])
        (h.cs.trans (by simp)) hnm.2
        (by intro y hy; simp at hy; rcases hy with hy | hy
            · exact h.pre y hy
            · rw [hy]; exact h.lok.ne (by simp))
        (fun y hy => absurd hy List.not_mem_nil) (h.lok.ne (by simp))
      refine shrunk_ok h.cs h.lok h.c0 (Or.inl rfl) ?_
      rw [hrm]
      by_cases hpn : pre = []
      · left; simp [hpn]
      · right; exact ⟨hpn, by simp [hpn, blocks_append, Blocks]⟩
  exact ⟨hP.lfr hE.1 el (Kitten.LFr.refl _), Or.inr hE.2⟩

/-- The end of `sweep_equivalence_candidates` after the second solver call. -/
theorem secSolved2_ok (sw : Sweeper) (lit other : Lit) (hv : lit.toNat / 2 ≠ other.toNat / 2)
    (r2 : SolveR) {cs0 : List (List Lit)} {pre : List Lit}
    (h : LastOK sw.partition cs0 pre lit other) (hP : PartPre sw r2.k)
    (y1 : r2.res ≠ 10 → r2.res ≠ 20 → Kitten.LimHit r2.k.1 ∨ r2.k.1.outOfResources = true)
    (n1 : ∀ hq : r2.res = 10, r2.k.1.kittenValue lit (r2.hs.trans hq) = 1 ∧
      r2.k.1.kittenValue (NOT other) (r2.hs.trans hq) = 1) :
    SecOK sw (secSolved2 sw lit other hv r2).2.2.1 (secSolved2 sw lit other hv r2).2.2.2 := by
  unfold secSolved2
  split
  · rename_i hq
    obtain ⟨v1, v2⟩ := n1 hq
    have v3 := Kitten.kittenValue_xor r2.k.2.inv.1 (r2.hs.trans hq) v2 (by decide)
    have hR := refine_ok (s := r2.s)
      (sw' := { sweepRefine r2.s sw r2.k (r2.hs.trans hq) with core0 := #[] }) (r2.hs.trans hq)
      h.cs h.lok (Or.inr rfl) (Or.inl rfl) (by rw [v3]; exact int8_neg_one_lt)
      (by rw [v1]; exact int8_one_gt) rfl
    exact ⟨hP.lfr hR.1 (sweepRefine_fields _ _ _ _ h.ne).2 (Kitten.LFr.refl _), Or.inr hR.2⟩
  · rename_i hq
    split
    · rename_i hq0
      have hP' : PartPre { sw with core0 := #[] } r2.k := hP.lfr hP.part rfl (Kitten.LFr.refl _)
      exact ⟨hP', Or.inl (hP'.hit (y1 hq hq0))⟩
    · rename_i hq0
      have hq20 : r2.res = 20 := Classical.not_not.mp hq0
      have d1 := saveCore_ltk r2.s sw r2.k (r2.hs.trans hq20) 1
      have d2 := saveCore_fields r2.s sw r2.k (r2.hs.trans hq20) 1
      exact SecOK.of_part (secEquiv_ok r2.s _ _ lit other hv (h.congr d2.1)
        (hP.lfr (by rw [d2.1]; exact hP.part) d2.2 d1)) d2.1

/-- `sweep_equivalence_candidates` after the first solver call. -/
theorem secSolved1_ok (sw : Sweeper) (lit other : Lit) (hl : Kitten.ExtLitOK lit)
    (ho' : Kitten.ExtLitOK (NOT other)) (hv : lit.toNat / 2 ≠ other.toNat / 2)
    (r : SolveR) {cs0 : List (List Lit)} {pre : List Lit}
    (h : LastOK sw.partition cs0 pre lit other) (hP : PartPre sw r.k)
    (z1 : r.res ≠ 10 → r.res ≠ 20 → Kitten.LimHit r.k.1 ∨ r.k.1.outOfResources = true)
    (m1 : ∀ hr : r.res = 10, r.k.1.kittenValue (NOT lit) (r.hs.trans hr) = 1 ∧
      r.k.1.kittenValue other (r.hs.trans hr) = 1) :
    SecOK sw (secSolved1 sw lit other hl ho' hv r).2.2.1 (secSolved1 sw lit other hl ho' hv r).2.2.2 := by
  unfold secSolved1
  split
  · rename_i hr
    obtain ⟨v1, v2⟩ := m1 hr
    have v3 := Kitten.kittenValue_xor r.k.2.inv.1 (r.hs.trans hr) v1 (by decide)
    have hR := refine_ok (s := r.s) (sw' := sweepRefine r.s sw r.k (r.hs.trans hr)) (r.hs.trans hr)
      h.cs h.lok (Or.inl rfl) (Or.inr rfl) (by rw [v3]; exact int8_neg_one_lt)
      (by rw [v2]; exact int8_one_gt) rfl
    exact ⟨hP.lfr hR.1 (sweepRefine_fields _ _ _ _ h.ne).2 (Kitten.LFr.refl _), Or.inr hR.2⟩
  · rename_i hr
    split
    · rename_i hr0
      exact ⟨hP, Or.inl (hP.hit (z1 hr hr0))⟩
    · rename_i hr0
      have hr20 : r.res = 20 := Classical.not_not.mp hr0
      have c1 := saveCore_ltk r.s sw r.k (r.hs.trans hr20) 0
      have c2 := saveCore_fields r.s sw r.k (r.hs.trans hr20) 0
      have hPc : PartPre (saveCore r.s sw r.k (r.hs.trans hr20) 0).1
          (saveCore r.s sw r.k (r.hs.trans hr20) 0).2 :=
        hP.lfr (by rw [c2.1]; exact hP.part) c2.2 c1
      have hP2 := hPc.lfr hPc.part rfl
        (sweepSolve2_ltk r.s (saveCore r.s sw r.k (r.hs.trans hr20) 0).2 lit (NOT other) hl ho')
      exact SecOK.of_part (secSolved2_ok _ lit other hv _ (h.congr c2.1) hP2
        (sweepSolve2_zero _ _ _ _ _ _) (sweepSolve2_model _ _ _ _ _ _)) c2.1

/-- `sweep_equivalence_candidates` after flipping. -/
theorem secFlipped_ok (s : Solver) (sw : Sweeper) (k : SKit) (lit other : Lit)
    (hl : Kitten.ExtLitOK lit) (hl' : Kitten.ExtLitOK (NOT lit)) (ho : Kitten.ExtLitOK other)
    (ho' : Kitten.ExtLitOK (NOT other)) (hv : lit.toNat / 2 ≠ other.toNat / 2) (F : Nat × SKit)
    {cs0 : List (List Lit)} {pre : List Lit} (h : LastOK sw.partition cs0 pre lit other)
    (hP : PartPre sw k) (hF : Kitten.LFr k.1 F.2.1) :
    SecOK sw (secFlipped s sw lit other hl hl' ho ho' hv F).2.2.1
      (secFlipped s sw lit other hl hl' ho ho' hv F).2.2.2 := by
  obtain ⟨n, kf⟩ := F
  obtain ⟨e, hsz⟩ := part_shape h.cs
  have hPf : PartPre sw kf := hP.lfr hP.part rfl hF
  have hsh : ∀ (y : Lit) (P : Array Lit), (y = lit ∨ y = other) →
      (P.toList = Blocks cs0 ∨ (pre ≠ [] ∧ P.toList = Blocks (cs0 ++ [pre ++ [y]]))) →
      SecOK sw { sw with partition := P } kf := fun y P hy hP' =>
    have hsk := shrunk_ok h.cs h.lok h.c0 hy hP'
    ⟨hPf.lfr hsk.1 rfl (Kitten.LFr.refl _), Or.inr hsk.2⟩
  have hnil : pre = [] → (if sw.partition.size == 3 then INVALID_LIT else sw.partition[sw.partition.size - 4]!) =
      INVALID_LIT := fun hpn => third_nil (by have := h.cs; rw [hpn] at this; exact this)
  have hcons : pre ≠ [] → ¬ ((if sw.partition.size == 3 then INVALID_LIT
      else sw.partition[sw.partition.size - 4]!) == INVALID_LIT) = true := fun hpn ht =>
    third_cons h.cs hpn h.pre (beq_iff_eq.mp ht)
  unfold secFlipped
  dsimp only
  by_cases hn1 : (n == 1) = true
  · -- `lit` flipped
    rw [ite_eq_left hn1]
    refine hsh other _ (Or.inr rfl) ?_
    by_cases hpn : pre = []
    · rw [hnil hpn, ite_eq_left (beq_self_eq_true _)]
      left; rw [shrink3 e hsz, hpn, List.append_nil]
    · rw [ite_eq_right (hcons hpn)]
      right; exact ⟨hpn, by rw [flip1_part e hsz, blocks_last]; simp⟩
  rw [ite_eq_right hn1]
  by_cases hn2 : (n == 2) = true
  · -- `other` flipped
    rw [ite_eq_left hn2]
    refine hsh lit _ (Or.inl rfl) ?_
    by_cases hpn : pre = []
    · rw [hnil hpn, ite_eq_left (beq_self_eq_true _)]
      left; rw [shrink3 e hsz, hpn, List.append_nil]
    · rw [ite_eq_right (hcons hpn)]
      right; exact ⟨hpn, by rw [flip2_part e hsz, blocks_last]; simp⟩
  rw [ite_eq_right hn2]
  -- the two solver calls
  exact secSolved1_ok sw lit other hl ho' hv _ h
    (hPf.lfr hPf.part rfl (sweepSolve2_ltk s kf (NOT lit) other hl' ho))
    (sweepSolve2_zero s kf (NOT lit) other hl' ho) (sweepSolve2_model s kf (NOT lit) other hl' ho)

/-- `sweep_equivalence_candidates` for the last two literals of the partition. -/
theorem sec_spec (s : Solver) (sw : Sweeper) (k : SKit) (hp : PartPre sw k)
    (h3 : sw.partition.size > 2) (lit other : Lit) (hlit : sw.partition[sw.partition.size - 3]! = lit)
    (hoth : sw.partition[sw.partition.size - 2]! = other) (hl : Kitten.ExtLitOK lit)
    (hl' : Kitten.ExtLitOK (NOT lit)) (ho : Kitten.ExtLitOK other) (ho' : Kitten.ExtLitOK (NOT other))
    (hv : lit.toNat / 2 ≠ other.toNat / 2) :
    SecOK sw (sweepEquivalenceCandidates s sw k lit other hl hl' ho ho' hv).2.2.1
      (sweepEquivalenceCandidates s sw k lit other hl hl' ho ho' hv).2.2.2 := by
  have hP0 := hp
  obtain ⟨⟨cs, hcs, hc2, hlok⟩, -, -⟩ := hp
  have hc2' : ∀ c ∈ cs, 2 ≤ c.length := hc2.resolve_right (by omega)
  obtain ⟨cs0, pre, a, b, rfl⟩ := last_class hcs hc2' (by omega)
  obtain ⟨e, hsz⟩ := part_shape hcs
  obtain ⟨ea, eb⟩ := part_lit e hsz
  have hla : lit = a := hlit.symm.trans ea
  have hob : other = b := hoth.symm.trans eb
  subst hla hob
  have h : LastOK sw.partition cs0 pre lit other :=
    ⟨hcs, hlok, fun c hc => hc2' c (by simp [hc]), fun x hx => hlok.ne (by simp [hx])⟩
  unfold sweepEquivalenceCandidates
  exact secFlipped_ok s sw k lit other hl hl' ho ho' hv _ h hP0 (sweepFlipPair_ltk k lit other)

theorem flipPartitionLiterals_pre (s : Solver) (sw : Sweeper) (k : SKit) (hp : PartPre sw k) :
    PartPre (flipPartitionLiterals s sw k).1 (flipPartitionLiterals s sw k).2 ∧
      pairs (flipPartitionLiterals s sw k).1.partition ≤ pairs sw.partition := by
  obtain ⟨P, e, h1, h2, h3⟩ := flipPartitionLiterals_spec s sw k hp.part
  rw [e]
  exact ⟨hp.lfr h1 rfl h3, h2⟩

/-! ### The measure of the partition loop -/

/-- The measure of the partition loop of `sweep_variable`: 0 once the loop stops at its first
  test, then the pairs of the partition, then its size. -/
def partMeasure (s : Solver) (sw : Sweeper) (k : SKit) : Nat × Nat × Nat :=
  (if s.inconsistent || s.terminationFlagged || kittenTicksLimitHit sw k then 0 else 1,
    pairs sw.partition, sw.partition.size)

theorem partMeasure_sec {s s' : Solver} {sw sw1 sw' : Sweeper} {k k' : SKit}
    (hc : ¬ (s.inconsistent || s.terminationFlagged || kittenTicksLimitHit sw k) = true)
    (hpr : pairs sw1.partition ≤ pairs sw.partition)
    (h : kittenTicksLimitHit sw' k' = true ∨ pairs sw'.partition < pairs sw1.partition) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (partMeasure s' sw' k') (partMeasure s sw k) := by
  unfold partMeasure
  simp only [hc]
  by_cases hc' : (s'.inconsistent || s'.terminationFlagged || kittenTicksLimitHit sw' k') = true
  · simp only [hc', ↓reduceIte]
    exact Prod.Lex.left _ _ (by decide)
  · simp only [hc']
    rcases h with h | h
    · exact absurd (by simp [h]) hc'
    · exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))

theorem partMeasure_clear {s : Solver} {sw sw1 : Sweeper} {k k1 : SKit}
    (hc : ¬ (s.inconsistent || s.terminationFlagged || kittenTicksLimitHit sw k) = true)
    (hne : ¬ sw.partition.isEmpty = true) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (partMeasure s { sw1 with partition := #[] } k1)
      (partMeasure s sw k) := by
  unfold partMeasure
  simp only [hc]
  have h0 : pairs (#[] : Array Lit) = 0 := rfl
  have hsz : 0 < sw.partition.size :=
    Nat.pos_of_ne_zero (fun h => hne (Array.isEmpty_iff_size_eq_zero.mpr h))
  by_cases hc' : (s.inconsistent || s.terminationFlagged || kittenTicksLimitHit { sw1 with partition := #[] } k1) = true
  · simp only [hc', ↓reduceIte]
    exact Prod.Lex.left _ _ (by decide)
  · simp only [hc']
    rw [h0]
    by_cases hp : pairs sw.partition = 0
    · rw [hp]; exact Prod.Lex.right _ (Prod.Lex.right _ (by simpa using hsz))
    · exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))

/-! ### The backbone loop keeps the certificate of the partition loop -/

theorem flipBackboneRound_ltk : ∀ (n : Nat) (bb : Array Lit) (p q flipped : Nat) (k : SKit)
    (hs : k.1.status = 10), bb.size - p = n →
    Kitten.LFr k.1 (flipBackboneRound bb p q flipped k hs).2.2.2.1.1 := by
  intro n
  induction n with
  | zero =>
    intro bb p q flipped k hs hn
    rw [flipBackboneRound, ite_eq_right (by omega)]
    exact Kitten.LFr.refl _
  | succ n ih =>
    intro bb p q flipped k hs hn
    rw [flipBackboneRound, ite_eq_left (by omega)]
    dsimp only
    split
    · exact (Kitten.kittenFlipLiteral_ltk _ _ _).trans (ih _ _ _ _ _ _ (by omega))
    · exact (Kitten.kittenFlipLiteral_ltk _ _ _).trans (ih _ _ _ _ _ _ (by simp; omega))

theorem flipBackboneRounds_pre (s : Solver) (maxRounds : Nat) : ∀ (n round : Nat) (sw : Sweeper)
    (k : SKit) (hs : k.1.status = 10), maxRounds - round = n →
    (flipBackboneRounds s maxRounds round sw k hs).1.partition = sw.partition ∧
      (flipBackboneRounds s maxRounds round sw k hs).1.limTicks = sw.limTicks ∧
      Kitten.LFr k.1 (flipBackboneRounds s maxRounds round sw k hs).2.1 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro round sw k hs hn
  rw [flipBackboneRounds]
  have h1 := flipBackboneRound_ltk _ sw.backbone 0 0 0 k hs rfl
  generalize flipBackboneRound sw.backbone 0 0 0 k hs = R at h1 ⊢
  obtain ⟨bb, q, flipped, k'⟩ := R
  dsimp only at h1 ⊢
  split
  · exact ⟨rfl, rfl, h1⟩
  split
  · exact ⟨rfl, rfl, h1⟩
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have := ih (maxRounds - (round + 1)) (by omega) (round + 1) { sw with backbone := bb.shrink q }
      k'.1 k'.2 rfl
    exact ⟨this.1, this.2.1, h1.trans this.2.2⟩
  · exact ⟨rfl, rfl, h1⟩

theorem flipBackboneLiterals_pre (s : Solver) (sw : Sweeper) (k : SKit) (hp : PartPre sw k) :
    PartPre (flipBackboneLiterals s sw k).1 (flipBackboneLiterals s sw k).2 := by
  have h : (flipBackboneLiterals s sw k).1.partition = sw.partition ∧
      (flipBackboneLiterals s sw k).1.limTicks = sw.limTicks ∧
      Kitten.LFr k.1 (flipBackboneLiterals s sw k).2.1 := by
    unfold flipBackboneLiterals
    dsimp only
    split
    · exact ⟨rfl, rfl, Kitten.LFr.refl _⟩
    split
    · exact flipBackboneRounds_pre s _ _ 0 sw k _ rfl
    · exact ⟨rfl, rfl, Kitten.LFr.refl _⟩
  exact hp.lfr (by rw [h.1]; exact hp.part) h.2.1 h.2.2

theorem sweepFlip1_ltk (k : SKit) (lit : Lit) : Kitten.LFr k.1 (sweepFlip1 k lit).2.1 := by
  unfold sweepFlip1
  split
  · exact Kitten.kittenFlipLiteral_ltk _ _ _
  · exact Kitten.LFr.refl _

theorem saveAddClearCore_pre (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 20)
    (hp : PartPre sw k) :
    PartPre (saveAddClearCore s sw k hs).2.1 (saveAddClearCore s sw k hs).2.2 := by
  have c1 := saveCore_ltk s sw k hs 0
  have c2 := saveCore_fields s sw k hs 0
  unfold saveAddClearCore
  generalize saveCore s sw k hs 0 = c at c1 c2
  obtain ⟨sw1, k1⟩ := c
  dsimp only at c1 c2 ⊢
  obtain ⟨a1, a2⟩ := addCore_fields s sw1 0
  generalize addCore s sw1 0 = r at a1 a2
  obtain ⟨s2, sw2⟩ := r
  dsimp only at a1 a2 ⊢
  obtain ⟨b1, b2⟩ := clearCore_fields s2 sw2 0
  exact hp.lfr (by rw [b1, a1, c2.1]; exact hp.part) (b2.trans (a2.trans c2.2)) c1

theorem sweepBackboneSolved_pre (sw : Sweeper) (r : SolveR) (hp : PartPre sw r.k) :
    PartPre (sweepBackboneSolved sw r).2.2.1 (sweepBackboneSolved sw r).2.2.2 := by
  unfold sweepBackboneSolved
  split
  · rename_i hr
    have h := sweepRefine_part r.s sw r.k (r.hs.trans hr) hp.part
    exact hp.lfr h.1 h.2 (Kitten.LFr.refl _)
  split
  · rename_i hr
    exact saveAddClearCore_pre r.s sw r.k (r.hs.trans hr) hp
  · exact hp

theorem sweepBackboneFlipped_pre (s : Solver) (sw : Sweeper) (k : SKit) (lit : Lit)
    (hb : Kitten.ExtLitOK (NOT lit)) (F : Bool × SKit) (hp : PartPre sw k) (hF : Kitten.LFr k.1 F.2.1) :
    PartPre (sweepBackboneFlipped s sw lit hb F).2.2.1 (sweepBackboneFlipped s sw lit hb F).2.2.2 := by
  obtain ⟨fb, kf⟩ := F
  have hPf : PartPre sw kf := hp.lfr hp.part rfl hF
  unfold sweepBackboneFlipped
  dsimp only
  split
  · exact hPf
  exact sweepBackboneSolved_pre sw _ (hPf.lfr hPf.part rfl
    ((sweepAssume_ltk ⟨kf.1, kf.2⟩ (Nat.zero_le _) (NOT lit) hb).trans (sweepSolve_ltk s _)))

theorem sweepBackboneCandidate_pre (s : Solver) (sw : Sweeper) (k : SKit) (lit : Lit)
    (hb : Kitten.ExtLitOK (NOT lit)) (hp : PartPre sw k) :
    PartPre (sweepBackboneCandidate s sw k lit hb).2.2.1 (sweepBackboneCandidate s sw k lit hb).2.2.2 := by
  unfold sweepBackboneCandidate
  dsimp only
  split
  · exact hp
  · exact sweepBackboneFlipped_pre s sw k lit hb _ hp (sweepFlip1_ltk k lit)

/-! ### The partition of `init_backbone_and_partition` -/

theorem lit_div2 (x : UInt32) (h : x.toNat < 2 ^ 30) :
    LIT x / 2 = x ∧ NOT (LIT x) / 2 = x ∧ (LIT x).toNat < 2 ^ 31 ∧ (NOT (LIT x)).toNat < 2 ^ 31 := by
  have e := sw_LIT_toNat x (by omega)
  have en : (NOT (LIT x)).toNat = 2 * x.toNat + 1 := by
    unfold NOT
    rw [Kitten.toNat_xor_one, Kitten.xor_one, e]
    split <;> omega
  refine ⟨UInt32.toNat_inj.mp ?_, UInt32.toNat_inj.mp ?_, by omega, by omega⟩
  · rw [sw_div2_toNat, e]; omega
  · rw [sw_div2_toNat, en]; omega

theorem initCandidate_fields (s : Solver) (k : SKit) (hs : k.1.status = 10) (sw : Sweeper) (x : UInt32)
    (hx : x.toNat < 2 ^ 30) :
    (initCandidate s k hs sw x).limTicks = sw.limTicks ∧
      ∃ L : List Lit, (initCandidate s k hs sw x).partition.toList = sw.partition.toList ++ L ∧
        (∀ l ∈ L, l.toNat < 2 ^ 31) ∧ (L.map (· / 2)).Sublist [x] := by
  have hl := lit_div2 x hx
  unfold initCandidate
  split
  · exact ⟨rfl, [], by simp, by simp, by simp⟩
  · dsimp only
    refine ⟨rfl, [if k.1.kittenValue (LIT x) hs < 0 then NOT (LIT x) else LIT x], by simp, ?_, ?_⟩
    · intro l hm
      simp only [List.mem_singleton] at hm
      rw [hm]; split
      · exact hl.2.2.2
      · exact hl.2.2.1
    · simp only [List.map_cons, List.map_nil]
      split
      · rw [hl.2.1]; exact List.Sublist.refl _
      · rw [hl.1]; exact List.Sublist.refl _

theorem initFold_fields (s : Solver) (k : SKit) (hs : k.1.status = 10) :
    ∀ (xs : List UInt32) (sw : Sweeper), (∀ x ∈ xs, x.toNat < 2 ^ 30) →
      (xs.foldl (initCandidate s k hs) sw).limTicks = sw.limTicks ∧
      ∃ L : List Lit, (xs.foldl (initCandidate s k hs) sw).partition.toList = sw.partition.toList ++ L ∧
        (∀ l ∈ L, l.toNat < 2 ^ 31) ∧ (L.map (· / 2)).Sublist xs
  | [], sw, _ => ⟨rfl, [], by simp, by simp, by simp⟩
  | x :: xs, sw, hv => by
    simp only [List.foldl_cons]
    obtain ⟨a1, L1, a2, a3, a4⟩ := initCandidate_fields s k hs sw x (hv x (List.mem_cons_self ..))
    obtain ⟨b1, L2, b2, b3, b4⟩ := initFold_fields s k hs xs (initCandidate s k hs sw x)
      (fun y hy => hv y (List.mem_cons_of_mem _ hy))
    refine ⟨b1.trans a1, L1 ++ L2, by rw [b2, a2, List.append_assoc], ?_, ?_⟩
    · intro l hm
      rcases List.mem_append.mp hm with hm | hm
      · exact a3 l hm
      · exact b3 l hm
    · rw [List.map_append]
      exact (a4.append b4)

/-- `init_backbone_and_partition` makes a partition of one class, the candidates. -/
theorem initBackboneAndPartition_part (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 10)
    (h0 : sw.partition = #[]) (hn : sw.vars.toList.Nodup) (hv : ∀ x ∈ sw.vars.toList, x.toNat < 2 ^ 30) :
    PartOK (initBackboneAndPartition s sw k hs).partition ∧
      (initBackboneAndPartition s sw k hs).limTicks = sw.limTicks := by
  unfold initBackboneAndPartition
  dsimp only
  rw [← Array.foldl_toList]
  obtain ⟨a1, L, a2, a3, a4⟩ := initFold_fields s k hs sw.vars.toList sw hv
  refine ⟨⟨[L], ?_, ?_, ?_⟩, a1⟩
  · rw [Array.toList_push, a2, h0]; simp [Blocks]
  · by_cases hL : 2 ≤ L.length
    · left; intro c hc; simp only [List.mem_singleton] at hc; rw [hc]; exact hL
    · right
      have : (List.foldl (initCandidate s k hs) sw sw.vars.toList).partition.size = L.length := by
        rw [← Array.length_toList, a2, h0]; simp
      rw [Array.size_push, this]; omega
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact ⟨a3, a4.nodup hn⟩

end Solver
end LeanKissat
