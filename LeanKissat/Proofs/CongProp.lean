import LeanKissat.Proofs.CongSimp

/-!
# Congruence closure: `propagate_units_and_equivalences`

Rounds of `propagate_units` (the units on the trail simplify the gates of their literals) and
`propagate_equivalence` (the gates of a scheduled literal are rewritten with its representative,
`rewrite_gates`). The number of representatives plus the number of scheduled literals still to
propagate decreases in every round.

The proof (namespace `CProp`): while the gates of `src` are rewritten into `dst`, the invariant is
`WIE (IDX src).toNat` (live ITE gates in the occurrences of the literals of `src` may have lost the
variable of `src`); clearing both occurrence lists restores `WI`. A rewriting step (`RS`) keeps
the invariant, the measure facts of `SStep`, the number of gates and the classes of the
representatives (so `src` and `dst` stay in the same class). An ITE gate that becomes an AND gate
adds its binary clauses: they are not falsified, by unit propagation over the four clauses of the
ITE gate, which stay in the database up to the classes (`ITEC`) on a closure that still has the
ITE gate.
-/

namespace LeanKissat
namespace Closure
open Solver

variable {Φ : (Nat → Bool) → Prop}

namespace CProp
open CSimp

/-! ### Representatives and negation -/

theorem reprLoop_NOT {n : Nat} (repr : Array Lit) (h : ∀ i : Nat, (repr[i]!).toNat ≤ i)
    (hrn : ∀ i, i < n → repr[(NOT (litOf i)).toNat]! = NOT repr[i]!) :
    ∀ x : Lit, x.toNat < n → reprLoop repr h (NOT x) = NOT (reprLoop repr h x) := by
  intro x
  induction x using reprLoop.induct repr h with
  | case1 res next hn =>
    intro hl
    have e : repr[(NOT res).toNat]! = NOT res := by
      have := hrn res.toNat hl; rw [litOf_toNat] at this; rw [this]; exact (congrArg NOT hn).symm
    rw [reprLoop_eq repr h res, ite_eq_left hn, reprLoop_eq repr h (NOT res), ite_eq_left e.symm]
  | case2 res next hn ih =>
    intro hl
    have e : repr[(NOT res).toNat]! = NOT repr[res.toNat]! := by
      have := hrn res.toNat hl; rw [litOf_toNat] at this; exact this
    have hne : ¬ NOT res = repr[(NOT res).toNat]! := by
      rw [e]; exact fun e' => hn (NOT_inj e')
    have hle := h res.toNat
    rw [reprLoop_eq repr h res, ite_eq_right hn, reprLoop_eq repr h (NOT res), ite_eq_right hne, e]
    exact ih (Nat.lt_of_le_of_lt hle hl)

theorem findRepr_NOT {c : Closure} {n : Nat} (hrn : ReprNeg n c) {x : Lit} (hx : x.toNat < n) :
    c.findRepr (NOT x) = NOT (c.findRepr x) :=
  reprLoop_NOT c.repr c.hrepr hrn x hx

theorem sameCls_NOT {c : Closure} {n : Nat} (hrn : ReprNeg n c) {x y : Lit} (hx : x.toNat < n) (hy : y.toNat < n)
    (h : SameCls c x y) : SameCls c (NOT x) (NOT y) := by
  unfold SameCls at *; rw [findRepr_NOT hrn hx, findRepr_NOT hrn hy, h]

theorem sameCls_repr (c : Closure) (x : Lit) : SameCls c x (c.findRepr x) := by
  unfold SameCls; rw [findRepr_idem]

theorem SameCls.trans' {c : Closure} {x y z : Lit} (h1 : SameCls c x y) (h2 : SameCls c y z) : SameCls c x z :=
  h1.trans h2

/-! ### Merging coarsens the classes -/

/-- Setting the representatives of a root `L` and of `NOT L` keeps the classes. -/
theorem cls_set2 {n : Nat} {c C : Closure} {L S : Lit} (hrn : ReprNeg n c) (hL : L.toNat < n)
    (hrL : c.repr[L.toNat]! = L) (hr : C.repr = (c.repr.set! L.toNat S).set! (NOT L).toNat (NOT S)) :
    ∀ x y, SameCls c x y → SameCls C x y := by
  have hNL : c.repr[(NOT L).toNat]! = NOT L := by
    have := hrn L.toNat hL; rw [litOf_toNat, hrL] at this; exact this
  have hag : ∀ y : Lit, c.repr[y.toNat]! ≠ y → C.repr[y.toNat]! = c.repr[y.toNat]! := by
    intro y hy
    have h1 : y.toNat ≠ L.toNat := fun e => hy (by rw [e, hrL]; exact (UInt32.toNat_inj.mp e).symm)
    have h2 : y.toNat ≠ (NOT L).toNat := fun e => hy (by rw [e, hNL]; exact (UInt32.toNat_inj.mp e).symm)
    rw [hr, getElem!_set!_ite, ite_eq_right (fun e => h2 e.1.symm), getElem!_set!_ite,
      ite_eq_right (fun e => h1 e.1.symm)]
  intro x y e
  unfold SameCls findRepr at *
  rw [reprLoop_coarse' c.repr C.repr c.hrepr C.hrepr hag x, reprLoop_coarse' c.repr C.repr c.hrepr C.hrepr hag y, e]

/-- `merge_literals` coarsens the classes. -/
theorem merge_cls {c : Closure} {s : Solver} {lit other : Lit} (hm : c.MergePre s lit other) {n : Nat}
    (hrn : ReprNeg n c) (hl : lit.toNat < n) (ho : other.toNat < n) :
    ∀ x y, SameCls c x y → SameCls (c.mergeLiterals s lit other hm).2.1 x y := by
  unfold mergeLiterals
  dsimp only
  split
  · exact fun _ _ h => h
  split
  · split
    · exact fun _ _ h => h
    split
    · exact fun _ _ h => h
    · exact fun _ _ h => h
  split
  · exact fun _ _ h => h
  split
  · exact fun _ _ h => h
  rename_i hr _ _ _
  have hL : ∀ L : Lit, (L = c.findRepr lit ∨ L = c.findRepr other) → L.toNat < n ∧ c.repr[L.toNat]! = L := by
    intro L hL'
    rcases hL' with rfl | rfl
    · exact ⟨Nat.lt_of_le_of_lt (findRepr_le c lit) hl, findRepr_fix c lit⟩
    · exact ⟨Nat.lt_of_le_of_lt (findRepr_le c other) ho, findRepr_fix c other⟩
  have hLg := hL (if c.findRepr lit < c.findRepr other then c.findRepr other else c.findRepr lit)
    (by split <;> simp)
  refine cls_set2 (S := if c.findRepr lit < c.findRepr other then c.findRepr lit else c.findRepr other)
    hrn hLg.1 hLg.2 ?_
  rw [scheduleLiteral_repr, addBinaryClause_repr, addBinaryClause_repr, setRepr_repr, setRepr_repr]

/-- `merge_literals` keeps the gates. -/
theorem merge_gates (c : Closure) (s : Solver) (lit other : Lit) (hm : c.MergePre s lit other) :
    (c.mergeLiterals s lit other hm).2.1.gates = c.gates := by
  unfold mergeLiterals
  dsimp only
  repeat' split
  all_goals first
    | rfl
    | (rw [scheduleLiteral_gates, addBinaryClause_gates, addBinaryClause_gates]; rfl)


/-- `merge_literals` keeps the number of representatives. -/
theorem merge_rsize (c : Closure) (s : Solver) (lit other : Lit) (hm : c.MergePre s lit other) :
    (c.mergeLiterals s lit other hm).2.1.repr.size = c.repr.size := by
  unfold mergeLiterals
  dsimp only
  repeat' split
  all_goals first
    | rfl
    | (rw [scheduleLiteral_repr, addBinaryClause_repr, addBinaryClause_repr, setRepr_repr, setRepr_repr,
        Array.size_set!, Array.size_set!])

theorem modify_push_mem' {a : Array (Array Nat)} {k l j id : Nat}
    (h : j ∈ ((a.modify k (·.push id))[l]!).toList) : j ∈ (a[l]!).toList ∨ (j = id ∧ l = k) := by
  by_cases hl : l < a.size
  · rw [getElem!_pos _ l (by rw [Array.size_modify]; exact hl), Array.getElem_modify] at h
    rw [getElem!_pos a l hl]
    split at h
    · rename_i e
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, e.symm⟩
    · exact Or.inl h
  · rw [getElem!_neg _ l (by rw [Array.size_modify]; exact hl)] at h
    exact absurd h (by intro h'; cases h')

/-! ### Rewriting steps -/

/-- Only gate `id` changes its semantic fields or gets new occurrences. -/
structure GF (id : Nat) (c c' : Closure) : Prop where
  gate : ∀ j, j ≠ id → (c'.gates[j]!).lhs = (c.gates[j]!).lhs ∧ (c'.gates[j]!).tag = (c.gates[j]!).tag ∧
    (c'.gates[j]!).rhs = (c.gates[j]!).rhs ∧ (c'.gates[j]!).garbage = (c.gates[j]!).garbage
  occ : ∀ (x : Lit) (j : Nat), j ∈ (c'.occurrences[x.toNat]!).toList →
    j ∈ (c.occurrences[x.toNat]!).toList ∨ j = id

theorem GF.refl (id : Nat) (c : Closure) : GF id c c := ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ h => Or.inl h⟩

theorem GF.trans {id : Nat} {a b c : Closure} (h1 : GF id a b) (h2 : GF id b c) : GF id a c := by
  refine ⟨fun j hj => ?_, fun x j hj => (h2.occ x j hj).elim (h1.occ x j) Or.inr⟩
  obtain ⟨a1, a2, a3, a4⟩ := h1.gate j hj
  obtain ⟨b1, b2, b3, b4⟩ := h2.gate j hj
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4⟩

theorem GF.keep {id : Nat} {c c' : Closure} (hk : GKeep c.gates c'.gates) (ho : c'.occurrences = c.occurrences) :
    GF id c c' :=
  ⟨fun j _ => ⟨hk.lhs j, hk.tag j, hk.rhs j, hk.garbage j⟩, fun x j hj => Or.inl (by rw [← ho]; exact hj)⟩

theorem GF.eq {id : Nat} {c c' : Closure} (hg : c'.gates = c.gates) (ho : c'.occurrences = c.occurrences) :
    GF id c c' :=
  GF.keep (by rw [hg]; exact GKeep.refl _) ho

theorem GF.put (c : Closure) (id : Nat) (g : Gate) (hx : g.indexed = (c.gates[id]!).indexed) :
    GF id c (c.putGate id g hx) :=
  ⟨fun j hj => by rw [gates_put_ne _ _ _ _ _ (Ne.symm hj)]; exact ⟨rfl, rfl, rfl, rfl⟩, fun _ _ h => Or.inl h⟩

theorem GF.conn (c : Closure) (lit : Lit) (id : Nat) :
    GF id c { c with occurrences := c.occurrences.modify lit.toNat (·.push id) } := by
  refine ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun x j hj => ?_⟩
  rcases modify_push_mem' hj with h | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

/-- Gate `id` keeps a tag that is not ITE. -/
def TG (id : Nat) (c c' : Closure) : Prop := (c.gates[id]!).tag ≠ ITE_GATE → (c'.gates[id]!).tag ≠ ITE_GATE

theorem TG.put (c : Closure) (id : Nat) (g : Gate) (hx : g.indexed = (c.gates[id]!).indexed)
    (hg : g.tag = (c.gates[id]!).tag ∨ g.tag ≠ ITE_GATE) : TG id c (c.putGate id g hx) := by
  intro ht
  rw [putGate_gates, getElem!_set!_ite]
  split
  · rcases hg with e | e
    · rw [e]; exact ht
    · exact e
  · exact ht

theorem TG.eq {id : Nat} {c c' : Closure} (hg : c'.gates = c.gates) : TG id c c' := by
  unfold TG; rw [hg]; exact fun e => e

theorem TG.of_tag {id : Nat} {c c' : Closure} {T : Nat} (h : (c'.gates[id]!).tag = T)
    (hT : T = AND_GATE ∨ T = XOR_GATE) : TG id c c' := by
  intro _; rw [h]; rcases hT with e | e <;> rw [e]
  · exact and_ne_ite
  · exact xor_ne_ite

/-- One rewriting step of gate `id` from the closure `c` to `(c', s')` with exception `ex`: the
  invariant or a refutation, the measure facts, the sizes, the classes and the frame of the other
  gates. -/
structure RS (ex : Nat) (Φ : (Nat → Bool) → Prop) (s0 : Solver) (id : Nat) (c c' : Closure) (s' : Solver) :
    Prop where
  wo : WOE ex Φ s0 c' s'
  ss : SStep c c'
  sz : c'.gates.size = c.gates.size
  rsz : c'.repr.size = c.repr.size
  cls : ∀ x y, SameCls c x y → SameCls c' x y
  gf : GF id c c'
  tg : TG id c c'

theorem RS.refl {ex : Nat} {s0 : Solver} {id : Nat} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) :
    RS ex Φ s0 id c c s :=
  ⟨⟨fun e => (by rw [h.inc] at e; cases e), fun _ => h⟩, SStep.refl c, rfl, rfl, fun _ _ e => e, GF.refl id c,
    fun e => e⟩

theorem RS.trans {ex : Nat} {s0 : Solver} {id : Nat} {c c1 c2 : Closure} {s1 s2 : Solver}
    (h1 : RS ex Φ s0 id c c1 s1) (h2 : RS ex Φ s0 id c1 c2 s2) : RS ex Φ s0 id c c2 s2 :=
  ⟨h2.wo, SStep.trans h1.ss h2.ss, h2.sz.trans h1.sz, h2.rsz.trans h1.rsz, fun x y e => h2.cls x y (h1.cls x y e),
    GF.trans h1.gf h2.gf, fun e => h2.tg (h1.tg e)⟩

/-- A closure step in front of a rewriting step. -/
theorem RS.pre_c {ex : Nat} {s0 : Solver} {id : Nat} {c c1 c' : Closure} {s' : Solver} (hf : CFr c c1)
    (hsz : c1.gates.size = c.gates.size) (hg : GF id c c1) (ht : TG id c c1) (h : RS ex Φ s0 id c1 c' s') :
    RS ex Φ s0 id c c' s' :=
  ⟨h.wo, SStep.trans hf.sstep h.ss, h.sz.trans hsz, by rw [h.rsz, hf.repr],
    fun x y e => h.cls x y (by rw [sameCls_eq hf.repr]; exact e), GF.trans hg h.gf, fun e => h.tg (ht e)⟩

/-- A step to a closure with the invariant, keeping the representatives. -/
theorem RS.of_cfr {ex : Nat} {s0 : Solver} {id : Nat} {c c' : Closure} {s' : Solver} (h : WIE ex Φ s0 c' s')
    (hf : CFr c c') (hsz : c'.gates.size = c.gates.size) (hg : GF id c c') (ht : TG id c c') :
    RS ex Φ s0 id c c' s' :=
  RS.pre_c hf hsz hg ht (RS.refl h)

theorem RS.garbage {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) (id : Nat) :
    RS ex Φ s0 id c (c.markGateGarbage id) s :=
  RS.of_cfr (wie_garbage h id) (CFr.put _ _ _ _) (putGate_size _ _ _ _) (GF.put _ _ _ _) (TG.put _ _ _ _ (Or.inl rfl))

/-- Learning an implied unit, then marking gate `id` as garbage. -/
theorem learnFinE {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) (id : Nat) {x : Lit}
    (hx : ActW s x) (himp : Implied Φ [x]) :
    s.LearnPre x ∧ ∀ hp, RS ex Φ s0 id c (c.finishGate (s.learnCongruenceUnit x hp).2 id true)
      (s.learnCongruenceUnit x hp).2 := by
  obtain ⟨pre, post⟩ := learnW h hx himp
  refine ⟨pre, fun hp => ?_⟩
  obtain ⟨wo, -, -⟩ := post hp
  generalize (s.learnCongruenceUnit x hp).2 = t at wo ⊢
  unfold finishGate
  cases ht : t.inconsistent
  · simp only [Bool.not_false, Bool.and_self, ite_true]
    exact RS.of_cfr (wie_garbage (wo.2 ht) id) (CFr.put _ _ _ _) (putGate_size _ _ _ _) (GF.put _ _ _ _)
      (TG.put _ _ _ _ (Or.inl rfl))
  · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
    exact ⟨wo, SStep.refl c, rfl, rfl, fun _ _ e => e, GF.refl id c, fun e => e⟩

/-- Merging two equivalent literals, then marking gate `id` as garbage if `b`. -/
theorem mergeFinE {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) (id : Nat) (b : Bool)
    {x y : Lit} (hx : ActW s x) (hy : ActW s y) (hs : SameVal Φ x y) :
    c.MergePre s x y ∧ ∀ hm, RS ex Φ s0 id c
      ((c.mergeLiterals s x y hm).2.1.finishGate (c.mergeLiterals s x y hm).2.2 id b)
      (c.mergeLiterals s x y hm).2.2 := by
  obtain ⟨pre, post⟩ := mergeW h hx hy hs
  refine ⟨pre, fun hm => ?_⟩
  obtain ⟨wo, -, ms, -⟩ := post hm
  have hcl := merge_cls hm h.rneg (actW_lt hx) (actW_lt hy)
  have hrs := merge_rsize c s x y hm
  generalize (c.mergeLiterals s x y hm).2.2 = t at wo ⊢
  generalize (c.mergeLiterals s x y hm).2.1 = c1 at wo ms hcl hrs ⊢
  have hss : SStep c c1 := ⟨ms.units, ms.head, ms.meas⟩
  have hgf : GF id c c1 := GF.eq ms.gates ms.occ
  have htg : TG id c c1 := TG.eq ms.gates
  unfold finishGate
  split
  · rename_i hg
    have hi : t.inconsistent = false := by
      revert hg; cases t.inconsistent <;> simp
    refine ⟨⟨fun e => (by rw [hi] at e; cases e), fun _ => wie_garbage (wo.2 hi) id⟩,
      SStep.trans hss (CFr.put _ _ _ _).sstep, by rw [markGateGarbage_gates, Array.size_set!, ms.gates], hrs,
      fun a b' e => hcl a b' e, GF.trans hgf (GF.put _ _ _ _), fun e => TG.put _ _ _ _ (Or.inl rfl) (htg e)⟩
  · exact ⟨wo, hss, by rw [ms.gates], hrs, hcl, hgf, htg⟩

/-- The update of a gate with one literal on the right-hand side. -/
theorem updateUnaryE {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) (id : Nat)
    (hsv : SameVal Φ (c.gates[id]!).lhs (c.gates[id]!).rhs[0]!) (hl : ActW s (c.gates[id]!).lhs)
    (hr : ActW s (c.gates[id]!).rhs[0]!) :
    UnaryPre c s id ∧ ∀ hu, RS ex Φ s0 id c (c.updateUnary s id hu).1 (c.updateUnary s id hu).2 := by
  have hc := h.inv.inv.core
  have i1 : vTrue (s.value (c.gates[id]!).lhs) = true → Implied Φ [(c.gates[id]!).rhs[0]!] := fun ht =>
    implied_of (fun β hβ => by rw [← hsv β hβ]; exact ((agree h hβ) _).1 ht)
  have i2 : vFalse (s.value (c.gates[id]!).lhs) = true → Implied Φ [NOT (c.gates[id]!).rhs[0]!] := fun hf =>
    implied_of (fun β hβ => by rw [litVal_NOT, ← hsv β hβ, ((agree h hβ) _).2 hf]; rfl)
  refine ⟨⟨fun h1 => (learnFinE h id hr (i1 h1)).1, fun _ h2 => (learnFinE h id (actW_not hc hr) (i2 h2)).1,
    fun _ _ => (mergeFinE h id true hl hr hsv).1⟩, fun hu => ?_⟩
  unfold updateUnary
  dsimp only
  split
  · rename_i h1; exact (learnFinE h id hr (i1 h1)).2 _
  · split
    · rename_i h1 h2; exact (learnFinE h id (actW_not hc hr) (i2 h2)).2 _
    · exact (mergeFinE h id true hl hr hsv).2 _

/-- The facts of the closure after storing the sorted literals of a lookup in gate `id`. -/
structure MSetE (ex : Nat) (Φ : (Nat → Bool) → Prop) (s0 : Solver) (c : Closure) (T id : Nat) (c2 : Closure)
    (s1 : Solver) : Prop where
  wi : WIE ex Φ s0 c2 s1
  cfr : CFr c c2
  sz : c2.gates.size = c.gates.size
  tag : (c2.gates[id]!).tag = T
  live : (c2.gates[id]!).garbage = false
  inc : s1.inconsistent = false
  gf : GF id c c2

theorem matchSetE {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {T id : Nat}
    {r : Array Lit × UInt32 × Option Nat × Closure × Solver} (hid : id < c.gates.size)
    (hl : (c.gates[id]!).garbage = false) (ht : (c.gates[id]!).tag = T) (hT : T = AND_GATE ∨ T = XOR_GATE)
    (hr : FindR T c s id r) :
    MSetE ex Φ s0 c T id (r.2.2.2.1.setGateRhs id r.1) r.2.2.2.2 ∧
      (r.2.2.2.1.setGateRhs id r.1).gates[id]!.rhs = r.1 ∧
      ∀ j, j ≠ id → (r.2.2.2.1.setGateRhs id r.1).gates[j]! = r.2.2.2.1.gates[j]! := by
  obtain ⟨st, est⟩ := hr.st
  obtain ⟨f1, f2, f3, f4, -⟩ := hr.find
  have h1 : WIE ex Φ s0 c r.2.2.2.2 := by rw [est]; exact wie_stats h st
  have h2 : WIE ex Φ s0 r.2.2.2.1 r.2.2.2.2 := wie_cfr h1 hr.cfr f3 f2 f4
  have hid' : id < r.2.2.2.1.gates.size := by rw [f2.size]; exact hid
  have hg : GNew Φ r.2.2.2.2 { r.2.2.2.1.gates[id]! with rhs := r.1 } :=
    (gnew_of h1 hid hl (by rw [ht]; exact hT)).perm (f2.lhs id) (f2.tag id) hr.perm
  have e2 : r.2.2.2.1.setGateRhs id r.1 = r.2.2.2.1.putGate id { r.2.2.2.1.gates[id]! with rhs := r.1 } rfl := rfl
  have hg2 : (r.2.2.2.1.setGateRhs id r.1).gates[id]! = { r.2.2.2.1.gates[id]! with rhs := r.1 } := by
    rw [e2]; exact gates_put_self _ _ _ _ hid'
  have hcf : CFr c (r.2.2.2.1.setGateRhs id r.1) := by rw [e2]; exact CFr.trans hr.cfr (CFr.put _ _ _ _)
  refine ⟨⟨by rw [e2]; exact wie_put h2 id { r.2.2.2.1.gates[id]! with rhs := r.1 } rfl (fun _ => Or.inr hg),
    hcf, by rw [e2, putGate_size, f2.size], by rw [hg2]; exact (f2.tag id).trans ht,
    by rw [hg2]; exact (f2.garbage id).trans hl, by rw [est]; exact h.inc,
    by rw [e2]; exact GF.trans (GF.keep f2 f4) (GF.put _ _ _ _)⟩, by rw [hg2], fun j hj => ?_⟩
  rw [e2]; exact gates_put_ne _ _ _ _ _ (Ne.symm hj)

/-- A lookup that found a gate: the left-hand sides are merged and gate `id` becomes garbage. -/
theorem matchSomeE {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {T id : Nat}
    {r : Array Lit × UInt32 × Option Nat × Closure × Solver} (hid : id < c.gates.size)
    (hl : (c.gates[id]!).garbage = false) (ht : (c.gates[id]!).tag = T) (hT : T = AND_GATE ∨ T = XOR_GATE)
    (hr : FindR T c s id r) {k : Nat} (hh : r.2.2.1 = some k) :
    (r.2.2.2.1.setGateRhs id r.1).MergePre r.2.2.2.2 (r.2.2.2.1.setGateRhs id r.1).gates[id]!.lhs
      (r.2.2.2.1.setGateRhs id r.1).gates[k]!.lhs ∧ ∀ hm,
      RS ex Φ s0 id c (((r.2.2.2.1.setGateRhs id r.1).mergeLiterals r.2.2.2.2 (r.2.2.2.1.setGateRhs id r.1).gates[id]!.lhs
          (r.2.2.2.1.setGateRhs id r.1).gates[k]!.lhs hm).2.1.finishGate
          ((r.2.2.2.1.setGateRhs id r.1).mergeLiterals r.2.2.2.2 (r.2.2.2.1.setGateRhs id r.1).gates[id]!.lhs
            (r.2.2.2.1.setGateRhs id r.1).gates[k]!.lhs hm).2.2 id true)
        ((r.2.2.2.1.setGateRhs id r.1).mergeLiterals r.2.2.2.2 (r.2.2.2.1.setGateRhs id r.1).gates[id]!.lhs
          (r.2.2.2.1.setGateRhs id r.1).gates[k]!.lhs hm).2.2 := by
  obtain ⟨M, hrhs, hne⟩ := matchSetE h hid hl ht hT hr
  obtain ⟨k1, k2, k3, k4, k5⟩ := hr.find.2.2.2.2 k hh
  have hki : k ≠ id := fun e => k5 (by rw [e])
  have ek := hne k hki
  have hk' : k < (r.2.2.2.1.setGateRhs id r.1).gates.size := by rw [M.sz, ← hr.find.2.1.size]; exact k1
  have hid2 : id < (r.2.2.2.1.setGateRhs id r.1).gates.size := by rw [M.sz]; exact hid
  have hkl : ((r.2.2.2.1.setGateRhs id r.1).gates[k]!).garbage = false := by rw [ek]; exact k2
  have hsv : SameVal Φ (r.2.2.2.1.setGateRhs id r.1).gates[id]!.lhs (r.2.2.2.1.setGateRhs id r.1).gates[k]!.lhs :=
    fun β hβ => gateSem_congr ((M.wi.ci.gates id hid2 M.live).1 β hβ) ((M.wi.ci.gates k hk' hkl).1 β hβ)
      (by rw [M.tag, ek, k3]) (by rw [hrhs, ek, k4])
  obtain ⟨pre, post⟩ := mergeFinE M.wi id true (M.wi.lits id hid2 M.live).1 (M.wi.lits k hk' hkl).1 hsv
  exact ⟨pre, fun hm => RS.pre_c M.cfr M.sz M.gf (TG.of_tag M.tag hT) (post hm)⟩

/-- A lookup that found no gate: gate `id` is indexed again. -/
theorem matchNoneE {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {T id : Nat}
    {r : Array Lit × UInt32 × Option Nat × Closure × Solver} (hid : id < c.gates.size)
    (hl : (c.gates[id]!).garbage = false) (ht : (c.gates[id]!).tag = T) (hT : T = AND_GATE ∨ T = XOR_GATE)
    (hr : FindR T c s id r) (hash : UInt32) :
    RS ex Φ s0 id c ((r.2.2.2.1.setGateRhs id r.1).reindexGate r.2.2.2.2 id hash).1
        ((r.2.2.2.1.setGateRhs id r.1).reindexGate r.2.2.2.2 id hash).2 ∧
      ((r.2.2.2.1.setGateRhs id r.1).reindexGate r.2.2.2.2 id hash).2.inconsistent = false ∧
      (((r.2.2.2.1.setGateRhs id r.1).reindexGate r.2.2.2.2 id hash).1.gates[id]!).tag = T ∧
      (((r.2.2.2.1.setGateRhs id r.1).reindexGate r.2.2.2.2 id hash).1.gates[id]!).garbage = false ∧
      GKeep (r.2.2.2.1.setGateRhs id r.1).gates ((r.2.2.2.1.setGateRhs id r.1).reindexGate r.2.2.2.2 id hash).1.gates ∧
      ∀ c0, WIE ex Φ s0 c0 s → WIE ex Φ s0 c0 ((r.2.2.2.1.setGateRhs id r.1).reindexGate r.2.2.2.2 id hash).2 := by
  obtain ⟨M, -, -⟩ := matchSetE h hid hl ht hT hr
  have hid2 : id < (r.2.2.2.1.setGateRhs id r.1).gates.size := by rw [M.sz]; exact hid
  obtain ⟨g1, g2, g3, g4, g5⟩ := reindexGate_fields (r.2.2.2.1.setGateRhs id r.1) r.2.2.2.2 id hash
  have hcf := reindexGate_cfr (r.2.2.2.1.setGateRhs id r.1) r.2.2.2.2 id hash
  obtain ⟨st, est⟩ := hr.st
  have h1 : ∀ c0, WIE ex Φ s0 c0 s → WIE ex Φ s0 c0 r.2.2.2.2 := fun c0 h0 => by rw [est]; exact wie_stats h0 st
  generalize (r.2.2.2.1.setGateRhs id r.1).reindexGate r.2.2.2.2 id hash = x at g1 g2 g3 g4 g5 hcf ⊢
  obtain ⟨c3, s3⟩ := x
  dsimp only at g1 g2 g3 g4 g5 hcf ⊢
  have w3 : WIE ex Φ s0 c3 r.2.2.2.2 := wie_cfr M.wi hcf (g3 hid2 M.wi.ci.tab) g2 g4
  have hw : WIE ex Φ s0 c3 s3 ∧ s3.inconsistent = false ∧ ∀ c0, WIE ex Φ s0 c0 s → WIE ex Φ s0 c0 s3 := by
    rcases g5 with e | e <;> subst e
    · exact ⟨w3, M.inc, h1⟩
    · exact ⟨wie_oor w3 _, M.inc, fun c0 h0 => wie_oor (h1 c0 h0) _⟩
  obtain ⟨w4, hi, h4⟩ := hw
  refine ⟨⟨⟨fun e => (by rw [hi] at e; cases e), fun _ => w4⟩, SStep.trans M.cfr.sstep hcf.sstep,
    by rw [g2.size, M.sz], by rw [g1, M.cfr.repr], fun x y e => ?_, GF.trans M.gf (GF.keep g2 g4),
    TG.of_tag (by rw [g2.tag]; exact M.tag) hT⟩, hi, by rw [g2.tag]; exact M.tag, by rw [g2.garbage]; exact M.live,
    g2, h4⟩
  rw [sameCls_eq hcf.repr, sameCls_eq M.cfr.repr]; exact e

/-- `update_and_gate` on a live AND gate. -/
theorem updateAndE {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {id : Nat}
    (hid : id < c.gates.size) (hl : (c.gates[id]!).garbage = false) (ht : (c.gates[id]!).tag = AND_GATE) {f k : Lit}
    (hf : f ≠ INVALID_LIT ∨ k ≠ INVALID_LIT → Implied Φ [NOT (c.gates[id]!).lhs]) :
    UpdateAndPre c s id f k ∧
      ∀ hp, RS ex Φ s0 id c (c.updateAndGate s id f k hp).1 (c.updateAndGate s id f k hp).2 := by
  have hc := h.inv.inv.core
  have hL := h.lits id hid hl
  have hfa : (f != INVALID_LIT || k != INVALID_LIT) = true → f ≠ INVALID_LIT ∨ k ≠ INVALID_LIT := by
    intro e; simpa using e
  have hfr := findAndLits_spec c s id h.ci.tab
  refine ⟨⟨fun h1 => (learnFinE h id (actW_not hc hL.1) (hf (hfa h1))).1,
    fun _ h2 => (updateUnaryE h id (unary_facts h hid hl (Or.inl ht) h2).1 hL.1
      (unary_facts h hid hl (Or.inl ht) h2).2).1,
    fun _ _ k hh => (matchSomeE h hid hl ht (Or.inl rfl) hfr hh).1⟩, fun hp => ?_⟩
  unfold updateAndGate
  dsimp only
  split
  · rename_i h1; exact (learnFinE h id (actW_not hc hL.1) (hf (hfa h1))).2 _
  split
  · rename_i h1 h2
    exact (updateUnaryE h id (unary_facts h hid hl (Or.inl ht) h2).1 hL.1 (unary_facts h hid hl (Or.inl ht) h2).2).2 _
  split
  · rename_i k hh; exact (matchSomeE h hid hl ht (Or.inl rfl) hfr hh).2 _
  · exact (matchNoneE h hid hl ht (Or.inl rfl) hfr _).1

/-- `update_xor_gate` on a live XOR gate. -/
theorem updateXorE {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {id : Nat}
    (hid : id < c.gates.size) (hl : (c.gates[id]!).garbage = false) (ht : (c.gates[id]!).tag = XOR_GATE) :
    UpdateXorPre c s id ∧ ∀ hp, RS ex Φ s0 id c (c.updateXorGate s id hp).1 (c.updateXorGate s id hp).2 := by
  have hc := h.inv.inv.core
  have hL := h.lits id hid hl
  have i0 : (c.gates[id]!.rhs.size == 0) = true → Implied Φ [NOT (c.gates[id]!).lhs] := by
    intro e
    have e' : (c.gates[id]!).rhs.size = 0 := by simpa using e
    refine implied_of fun β hβ => ?_
    have := (h.ci.gates id hid hl).1 β hβ
    unfold GateSem at this
    rw [litVal_NOT, this, ht, GateSemProof.gateOut_xor, toList_zero e']; rfl
  have hfr := findXorLits_spec c s id h.ci.tab
  refine ⟨⟨fun h1 => (learnFinE h id (actW_not hc hL.1) (i0 h1)).1,
    fun _ h2 => (updateUnaryE h id (unary_facts h hid hl (Or.inr ht) h2).1 hL.1
      (unary_facts h hid hl (Or.inr ht) h2).2).1,
    fun _ _ k hh => (matchSomeE h hid hl ht (Or.inr rfl) hfr hh).1⟩, fun hp => ?_⟩
  unfold updateXorGate
  dsimp only
  split
  · rename_i h1; exact (learnFinE h id (actW_not hc hL.1) (i0 h1)).2 _
  split
  · rename_i h1 h2
    exact (updateUnaryE h id (unary_facts h hid hl (Or.inr ht) h2).1 hL.1 (unary_facts h hid hl (Or.inr ht) h2).2).2 _
  split
  · rename_i k hh; exact (matchSomeE h hid hl ht (Or.inr rfl) hfr hh).2 _
  · exact (matchNoneE h hid hl ht (Or.inr rfl) hfr _).1


/-! ### Transporting the invariant to new gates and occurrences -/

/-- A live ITE gate `g'` replacing the live ITE gate `g`: it holds under the models, its literals
  are active, its clauses are in the database up to the classes of `c`, and it keeps the variables
  of `g` other than `ex`. -/
structure IteNew (ex : Nat) (Φ : (Nat → Bool) → Prop) (s : Solver) (c : Closure) (g g' : Gate) : Prop where
  live : g.garbage = false
  tag : g.tag = ITE_GATE
  tag' : g'.tag = ITE_GATE
  size : g'.rhs.size = 3
  sem : ∀ β, Φ β → GateSem β g'
  lhs : ActW s g'.lhs
  rhs : ∀ x ∈ g'.rhs.toList, ActW s x
  itec : ∀ C ∈ iteCl g', ∃ C0, Sub s C0 ∧ List.Forall₂ (SameCls c) C0 C
  vars : ∀ x : Lit, (IDX x).toNat ≠ ex → (∃ y ∈ g.rhs.toList, IDX y = IDX x) → ∃ y ∈ g'.rhs.toList, IDX y = IDX x

/-- Gate `g'` replaces gate `g`: garbage, the same live gate, a valid new AND or XOR gate, or a
  valid new ITE gate. -/
def GRepE (ex : Nat) (Φ : (Nat → Bool) → Prop) (s : Solver) (c : Closure) (g g' : Gate) : Prop :=
  g'.garbage = false → (g.garbage = false ∧ g'.lhs = g.lhs ∧ g'.tag = g.tag ∧ g'.rhs = g.rhs) ∨ GNew Φ s g' ∨
    IteNew ex Φ s c g g'

theorem grepE_of {ex : Nat} {s : Solver} {c : Closure} {g g' : Gate} (h : GRep Φ s g g') : GRepE ex Φ s c g g' :=
  fun hg => (h hg).elim Or.inl (fun h' => Or.inr (Or.inl h'))

/-- The invariant after replacing gates (`GRepE`) and adding occurrences of gates that are not live
  ITE gates or that have the variable of the literal. -/
theorem wie_gen {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {c' : Closure}
    (hr : c'.repr = c.repr) (hsch : c'.schedule = c.schedule) (hhd : c'.head = c.head)
    (hsd : c'.scheduled = c.scheduled) (ht : TableOK c') (hsz : c'.gates.size = c.gates.size)
    (hg : ∀ j, j < c.gates.size → GRepE ex Φ s c c.gates[j]! c'.gates[j]!)
    (hob : ∀ (l j : Nat), j ∈ (c'.occurrences[l]!).toList → j < c'.gates.size)
    (hocc : ∀ (x : Lit) (j : Nat), j ∈ (c'.occurrences[x.toNat]!).toList → j ∈ (c.occurrences[x.toNat]!).toList ∨
      ((c'.gates[j]!).garbage = false → (c'.gates[j]!).tag = ITE_GATE → (IDX x).toNat ≠ ex →
        ∃ y ∈ (c'.gates[j]!).rhs.toList, IDX y = IDX x)) :
    WIE ex Φ s0 c' s := by
  have hg' : ∀ j, j < c'.gates.size → (c'.gates[j]!).garbage = false →
      ((c.gates[j]!).garbage = false ∧ (c'.gates[j]!).lhs = (c.gates[j]!).lhs ∧
        (c'.gates[j]!).tag = (c.gates[j]!).tag ∧ (c'.gates[j]!).rhs = (c.gates[j]!).rhs) ∨
      GNew Φ s c'.gates[j]! ∨ IteNew ex Φ s c c.gates[j]! c'.gates[j]! :=
    fun j hj hgb => hg j (by rw [← hsz]; exact hj) hgb
  refine {
    inv := h.inv, lvl := h.lvl, prop := h.prop, inc := h.inc, cont := h.cont, term := h.term,
    ci := ?_, lits := ?_, shape := ?_, links := links_of_repr h.links hr, rneg := rneg_of_repr h.rneg hr,
    itec := ?_, occ := ?_, xnd := ?_, occb := hob,
    sch := by rw [hsch]; exact h.sch, hdl := by rw [hhd, hsch]; exact h.hdl,
    sched := by rw [hsd]; exact h.sched, schd := by rw [hsd, hsch]; exact h.schd }
  · refine ⟨by rw [hr]; exact h.ci.rsize, by rw [hr]; exact h.ci.repr, ht, fun j hj hgb => ?_⟩
    rcases hg' j hj hgb with ⟨g1, e1, e2, e3⟩ | hn | hn
    · have := h.ci.gates j (by rw [← hsz]; exact hj) g1
      unfold GOK GateSem at *; rw [e1, e2, e3]; exact this
    · exact hn.gok
    · exact ⟨hn.sem, actW_lt hn.lhs, fun x hx => actW_lt (hn.rhs x hx)⟩
  · intro j hj hgb
    rcases hg' j hj hgb with ⟨g1, e1, e2, e3⟩ | hn | hn
    · rw [e1, e3]; exact h.lits j (by rw [← hsz]; exact hj) g1
    · exact ⟨hn.lhs, hn.rhs⟩
    · exact ⟨hn.lhs, hn.rhs⟩
  · intro j hj hgb
    rcases hg' j hj hgb with ⟨g1, e1, e2, e3⟩ | hn | hn
    · have := h.shape j (by rw [← hsz]; exact hj) g1
      unfold Shape at *; rw [e2, e3]; exact this
    · unfold Shape; rcases hn.tag with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨hn.tag', hn.size⟩)
  · intro j hj hgb htag C hC
    rcases hg' j hj hgb with ⟨g1, e1, e2, e3⟩ | hn | hn
    · have hC' : C ∈ iteCl c.gates[j]! := by unfold iteCl at *; rw [← e1, ← e3]; exact hC
      obtain ⟨C0, hs, hf⟩ := h.itec j (by rw [← hsz]; exact hj) g1 (by rw [← e2]; exact htag) C hC'
      exact ⟨C0, hs, by rw [sameCls_eq hr]; exact hf⟩
    · exact absurd htag hn.ne_ite
    · obtain ⟨C0, hs, hf⟩ := hn.itec C hC
      exact ⟨C0, hs, by rw [sameCls_eq hr]; exact hf⟩
  · intro x hx j hj hjs hgb htag
    rcases hocc x j hj with hm | hn
    · rcases hg' j hjs hgb with ⟨g1, e1, e2, e3⟩ | hn' | hn'
      · obtain ⟨y, hy, e⟩ := h.occ x hx j hm (by rw [← hsz]; exact hjs) g1 (by rw [← e2]; exact htag)
        exact ⟨y, by rw [e3]; exact hy, e⟩
      · exact absurd htag hn'.ne_ite
      · exact hn'.vars x hx (h.occ x hx j hm (by rw [← hsz]; exact hjs) hn'.live hn'.tag)
    · exact hn hgb htag hx
  · intro j hj hgb htag
    rcases hg' j hj hgb with ⟨g1, e1, e2, e3⟩ | hn | hn
    · rw [e3]; exact h.xnd j (by rw [← hsz]; exact hj) g1 (by rw [← e2]; exact htag)
    · exact hn.xnd htag
    · rw [hn.tag'] at htag; exact absurd htag (Ne.symm xor_ne_ite)

/-- Connecting an occurrence of gate `id` for `lit`. -/
theorem wie_conn {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) (lit : Lit) (id : Nat)
    (hid : id < c.gates.size)
    (hok : (c.gates[id]!).garbage = false → (c.gates[id]!).tag = ITE_GATE → (IDX lit).toNat ≠ ex →
      ∃ y ∈ (c.gates[id]!).rhs.toList, IDX y = IDX lit) :
    WIE ex Φ s0 { c with occurrences := c.occurrences.modify lit.toNat (·.push id) } s := by
  refine wie_gen h rfl rfl rfl rfl h.ci.tab rfl (fun j _ hgb => Or.inl ⟨hgb, rfl, rfl, rfl⟩) (fun l j hj => ?_)
    (fun x j hj => ?_)
  · rcases modify_push_mem' hj with h' | ⟨rfl, -⟩
    · exact h.occb l j h'
    · exact hid
  · rcases modify_push_mem' hj with h' | ⟨rfl, e⟩
    · exact Or.inl h'
    · have ex' : x = lit := UInt32.toNat_inj.mp e
      subst ex'
      exact Or.inr hok

theorem wie_connO {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) (lit : Lit) (id : Nat)
    (hid : id < c.gates.size)
    (hok : (c.gates[id]!).garbage = false → (c.gates[id]!).tag = ITE_GATE → (IDX lit).toNat ≠ ex →
      ∃ y ∈ (c.gates[id]!).rhs.toList, IDX y = IDX lit) :
    WIE ex Φ s0 (c.connectOccurrence lit id) s :=
  wie_conn h lit id hid hok

theorem cfr_conn (c : Closure) (lit : Lit) (id : Nat) :
    CFr c { c with occurrences := c.occurrences.modify lit.toNat (·.push id) } := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A fold connecting occurrences of gate `id` for literals of its right-hand side. -/
theorem wie_fold {ex : Nat} {s0 : Solver} {s : Solver} (id : Nat) (f : Closure → Lit → Closure)
    (hf : ∀ d lit, f d lit = d ∨ f d lit = d.connectOccurrence lit id) :
    ∀ (L : List Lit) (d : Closure), WIE ex Φ s0 d s → id < d.gates.size → (∀ x ∈ L, x ∈ (d.gates[id]!).rhs.toList) →
      WIE ex Φ s0 (L.foldl f d) s ∧ CFr d (L.foldl f d) ∧ (L.foldl f d).gates = d.gates
  | [], d, h, _, _ => ⟨h, CFr.refl d, rfl⟩
  | x :: L, d, h, hid, hL => by
    have hx : WIE ex Φ s0 (f d x) s ∧ CFr d (f d x) ∧ (f d x).gates = d.gates := by
      rcases hf d x with e | e <;> rw [e]
      · exact ⟨h, CFr.refl d, rfl⟩
      · exact ⟨wie_connO h x id hid (fun _ _ _ => ⟨x, hL x (by simp), rfl⟩), cfr_conn d x id, rfl⟩
    obtain ⟨a1, a2, a3⟩ := wie_fold id f hf L (f d x) hx.1 (by rw [hx.2.2]; exact hid)
      (fun y hy => by rw [hx.2.2]; exact hL y (by simp [hy]))
    exact ⟨a1, CFr.trans hx.2.1 a2, a3.trans hx.2.2⟩


/-! ### Rewriting AND gates -/

/-- The literal `dst` of a rewriting is active: it is a root, then the representative of the
  active `src`, or it has a link. -/
theorem actW_dst {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {src dst : Lit}
    (hs : ActW s src) (hd : dst.toNat < 2 * s.vars.toNat) (hcl : SameCls c src dst) : ActW s dst := by
  by_cases hroot : c.repr[dst.toNat]! = litOf dst.toNat
  · have e : c.findRepr dst = dst := reprLoop_of_fix _ _ _ (by rw [litOf_toNat] at hroot; exact hroot)
    rw [← e, ← hcl]; exact actW_repr h hs
  · have := h.links dst.toNat hd hroot; rw [litOf_toNat] at this; exact this.1

theorem mem_of_contains {g : Gate} {x : Lit} (h : ¬ (!gateContains g x) = true) : x ∈ g.rhs.toList := by
  unfold gateContains at h; simpa using h

/-- `rewrite_and_gate` after `skip_and_gate` and `gate_contains`, on a live AND gate. -/
theorem rewriteAnd_core {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {id : Nat}
    (hid : id < c.gates.size) (hl : (c.gates[id]!).garbage = false) (ht : (c.gates[id]!).tag = AND_GATE)
    {dst src : Lit} (hsv : SameVal Φ src dst) (hdv : dst.toNat < 2 * s.vars.toNat) (hcl : SameCls c src dst)
    (hcont : src ∈ (c.gates[id]!).rhs.toList) :
    UpdateAndPre (c.setGateLits id (c.gates[id]!).lhs (c.gates[id]!).tag
        (shrinkAndRhs (rewriteAndLoop s (c.gates[id]!).rhs dst src (NOT (c.gates[id]!).lhs) 0 #[] 0 0).1
          (rewriteAndLoop s (c.gates[id]!).rhs dst src (NOT (c.gates[id]!).lhs) 0 #[] 0 0).2.1
          (rewriteAndLoop s (c.gates[id]!).rhs dst src (NOT (c.gates[id]!).lhs) 0 #[] 0 0).2.2)) s id
        (rewriteAndLoop s (c.gates[id]!).rhs dst src (NOT (c.gates[id]!).lhs) 0 #[] 0 0).2.1
        (rewriteAndLoop s (c.gates[id]!).rhs dst src (NOT (c.gates[id]!).lhs) 0 #[] 0 0).2.2 ∧ ∀ hp,
      RS ex Φ s0 id c ((c.setGateLits id (c.gates[id]!).lhs (c.gates[id]!).tag
        (shrinkAndRhs (rewriteAndLoop s (c.gates[id]!).rhs dst src (NOT (c.gates[id]!).lhs) 0 #[] 0 0).1
          (rewriteAndLoop s (c.gates[id]!).rhs dst src (NOT (c.gates[id]!).lhs) 0 #[] 0 0).2.1
          (rewriteAndLoop s (c.gates[id]!).rhs dst src (NOT (c.gates[id]!).lhs) 0 #[] 0 0).2.2)).updateAndGate s id
          (rewriteAndLoop s (c.gates[id]!).rhs dst src (NOT (c.gates[id]!).lhs) 0 #[] 0 0).2.1
          (rewriteAndLoop s (c.gates[id]!).rhs dst src (NOT (c.gates[id]!).lhs) 0 #[] 0 0).2.2 hp).1
        ((c.setGateLits id (c.gates[id]!).lhs (c.gates[id]!).tag
          (shrinkAndRhs (rewriteAndLoop s (c.gates[id]!).rhs dst src (NOT (c.gates[id]!).lhs) 0 #[] 0 0).1
            (rewriteAndLoop s (c.gates[id]!).rhs dst src (NOT (c.gates[id]!).lhs) 0 #[] 0 0).2.1
            (rewriteAndLoop s (c.gates[id]!).rhs dst src (NOT (c.gates[id]!).lhs) 0 #[] 0 0).2.2)).updateAndGate s id
          (rewriteAndLoop s (c.gates[id]!).rhs dst src (NOT (c.gates[id]!).lhs) 0 #[] 0 0).2.1
          (rewriteAndLoop s (c.gates[id]!).rhs dst src (NOT (c.gates[id]!).lhs) 0 #[] 0 0).2.2 hp).2 := by
  have hc := h.inv.inv.core
  have hL := h.lits id hid hl
  have hb := h.inv.inv.ws.varsBound
  have hsA : ActW s src := hL.2 src hcont
  have hdA : ActW s dst := actW_dst h hsA hdv hcl
  have hsm : ∀ x ∈ (c.gates[id]!).rhs.toList, Small x := fun x hx => actW_small hb (hL.2 x hx)
  have hlits := rewriteAndLoop_lits s (c.gates[id]!).rhs (c.gates[id]!).lhs dst src (actW_small hb hdA)
  have hsem : ∀ β, Φ β → _ := fun β hβ => rewriteAndLoop_sem s β (agree h hβ) (c.gates[id]!).rhs (c.gates[id]!).lhs
    dst src hsm (actW_small hb hdA) (actW_small hb hL.1) (hsv β hβ)
    (by have := (h.ci.gates id hid hl).1 β hβ; unfold GateSem at this; rw [this, ht])
  generalize rewriteAndLoop s (c.gates[id]!).rhs dst src (NOT (c.gates[id]!).lhs) 0 #[] 0 0 = R at hlits hsem ⊢
  generalize hK : shrinkAndRhs R.1 R.2.1 R.2.2 = K at hlits hsem ⊢
  have hnew : GNew Φ s { c.gates[id]! with lhs := (c.gates[id]!).lhs, tag := (c.gates[id]!).tag, rhs := K } := by
    refine ⟨fun β hβ => ?_, hL.1, fun x hx => ?_, Or.inl ht, fun e => absurd (ht.symm.trans e) and_ne_xor⟩
    · unfold GateSem
      show litVal β (c.gates[id]!).lhs = gateOut β (c.gates[id]!).tag K
      rw [ht]; exact (hsem β hβ).1
    · rcases hlits x hx with h1 | h1 | h1 | h1 | h1
      · exact hL.2 x h1
      · rw [h1]; exact hdA
      · rw [h1]; exact actW_not hc hdA
      · rw [h1]; exact hL.1
      · rw [h1]; exact actW_not hc hL.1
  have hg1 : (c.setGateLits id (c.gates[id]!).lhs (c.gates[id]!).tag K).gates[id]! =
      { c.gates[id]! with lhs := (c.gates[id]!).lhs, tag := (c.gates[id]!).tag, rhs := K } :=
    gates_put_self _ _ _ _ hid
  have w1 : WIE ex Φ s0 (c.setGateLits id (c.gates[id]!).lhs (c.gates[id]!).tag K) s :=
    wie_put h id { c.gates[id]! with lhs := (c.gates[id]!).lhs, tag := (c.gates[id]!).tag, rhs := K } rfl
      (fun _ => Or.inr hnew)
  have hcf : CFr c (c.setGateLits id (c.gates[id]!).lhs (c.gates[id]!).tag K) := CFr.put _ _ _ _
  have hsz : (c.setGateLits id (c.gates[id]!).lhs (c.gates[id]!).tag K).gates.size = c.gates.size :=
    putGate_size _ _ _ _
  obtain ⟨pre, post⟩ := updateAndE w1 (by rw [hsz]; exact hid) (by rw [hg1]; exact hl) (by rw [hg1]; exact ht)
    (f := R.2.1) (k := R.2.2) (fun hfk => by
      rw [hg1]
      exact implied_of fun β hβ => by
        show litVal β (NOT (c.gates[id]!).lhs) = true
        rw [litVal_NOT, (hsem β hβ).2 hfk]; rfl)
  exact ⟨pre, fun hp => RS.pre_c hcf hsz (GF.put _ _ _ _) (TG.put _ _ _ _ (Or.inl rfl)) (post hp)⟩

/-- `rewrite_and_gate`. -/
theorem rewriteAndE {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {id : Nat}
    (hid : id < c.gates.size) (ht : (c.gates[id]!).tag = AND_GATE) {dst src : Lit} (hsv : SameVal Φ src dst)
    (hdv : dst.toNat < 2 * s.vars.toNat) (hcl : SameCls c src dst) :
    RewriteAndPre c s id dst src ∧ ∀ hp, RS ex Φ s0 id c (c.rewriteAndGate s id dst src hp).1
      (c.rewriteAndGate s id dst src hp).2 := by
  by_cases hg : (c.gates[id]!).garbage = true
  · have e : c.skipAndGate s id = (true, c) := by unfold skipAndGate; dsimp only; rw [ite_eq_left hg]
    refine ⟨fun hs => absurd (by rw [e]) hs, fun hp => ?_⟩
    unfold rewriteAndGate
    dsimp only
    split
    · rw [e]; exact RS.refl h
    · rename_i hs; rw [e] at hs; exact absurd rfl hs
  have hl : (c.gates[id]!).garbage = false := by simpa using hg
  by_cases hv : vTrue (s.value (c.gates[id]!).lhs) = true
  · have e : c.skipAndGate s id = (true, c.markGateGarbage id) := by
      unfold skipAndGate; dsimp only; rw [ite_eq_right hg, ite_eq_left hv]
    refine ⟨fun hs => absurd (by rw [e]) hs, fun hp => ?_⟩
    unfold rewriteAndGate
    dsimp only
    split
    · rw [e]; exact RS.garbage h id
    · rename_i hs; rw [e] at hs; exact absurd rfl hs
  have e : c.skipAndGate s id = (false, c) := by
    unfold skipAndGate; dsimp only; rw [ite_eq_right hg, ite_eq_right hv]
  have e2 : (c.skipAndGate s id).2 = c := by rw [e]
  have key : ∀ X : Closure, X = c → ¬ (!gateContains X.gates[id]! src) = true →
      UpdateAndPre (X.setGateLits id (X.gates[id]!).lhs (X.gates[id]!).tag
        (shrinkAndRhs (rewriteAndLoop s (X.gates[id]!).rhs dst src (NOT (X.gates[id]!).lhs) 0 #[] 0 0).1
          (rewriteAndLoop s (X.gates[id]!).rhs dst src (NOT (X.gates[id]!).lhs) 0 #[] 0 0).2.1
          (rewriteAndLoop s (X.gates[id]!).rhs dst src (NOT (X.gates[id]!).lhs) 0 #[] 0 0).2.2)) s id
        (rewriteAndLoop s (X.gates[id]!).rhs dst src (NOT (X.gates[id]!).lhs) 0 #[] 0 0).2.1
        (rewriteAndLoop s (X.gates[id]!).rhs dst src (NOT (X.gates[id]!).lhs) 0 #[] 0 0).2.2 ∧ ∀ hp,
      RS ex Φ s0 id c ((X.setGateLits id (X.gates[id]!).lhs (X.gates[id]!).tag
        (shrinkAndRhs (rewriteAndLoop s (X.gates[id]!).rhs dst src (NOT (X.gates[id]!).lhs) 0 #[] 0 0).1
          (rewriteAndLoop s (X.gates[id]!).rhs dst src (NOT (X.gates[id]!).lhs) 0 #[] 0 0).2.1
          (rewriteAndLoop s (X.gates[id]!).rhs dst src (NOT (X.gates[id]!).lhs) 0 #[] 0 0).2.2)).updateAndGate s id
          (rewriteAndLoop s (X.gates[id]!).rhs dst src (NOT (X.gates[id]!).lhs) 0 #[] 0 0).2.1
          (rewriteAndLoop s (X.gates[id]!).rhs dst src (NOT (X.gates[id]!).lhs) 0 #[] 0 0).2.2 hp).1
        ((X.setGateLits id (X.gates[id]!).lhs (X.gates[id]!).tag
          (shrinkAndRhs (rewriteAndLoop s (X.gates[id]!).rhs dst src (NOT (X.gates[id]!).lhs) 0 #[] 0 0).1
            (rewriteAndLoop s (X.gates[id]!).rhs dst src (NOT (X.gates[id]!).lhs) 0 #[] 0 0).2.1
            (rewriteAndLoop s (X.gates[id]!).rhs dst src (NOT (X.gates[id]!).lhs) 0 #[] 0 0).2.2)).updateAndGate s id
          (rewriteAndLoop s (X.gates[id]!).rhs dst src (NOT (X.gates[id]!).lhs) 0 #[] 0 0).2.1
          (rewriteAndLoop s (X.gates[id]!).rhs dst src (NOT (X.gates[id]!).lhs) 0 #[] 0 0).2.2 hp).2 := by
    intro X eX hcn; subst eX; exact rewriteAnd_core h hid hl ht hsv hdv hcl (mem_of_contains hcn)
  refine ⟨fun _ hcn => (key _ e2 hcn).1, fun hp => ?_⟩
  unfold rewriteAndGate
  dsimp only
  split
  · rename_i hs; rw [e] at hs; cases hs
  split
  · rw [e2]; exact RS.refl h
  · rename_i _ hcn; exact (key _ e2 hcn).2 _


/-! ### Rewriting XOR gates -/

theorem finishGate_tag (c : Closure) (s : Solver) (id : Nat) (b : Bool) (j : Nat) :
    ((c.finishGate s id b).gates[j]!).tag = (c.gates[j]!).tag := by
  unfold finishGate; split
  · rw [markGateGarbage_gates, getElem!_set!_ite]; split
    · rename_i e; rw [← e.1]
    · rfl
  · rfl

theorem updateUnary_tag (c : Closure) (s : Solver) (id : Nat) (hu : UnaryPre c s id) (j : Nat) :
    ((c.updateUnary s id hu).1.gates[j]!).tag = (c.gates[j]!).tag := by
  unfold updateUnary; dsimp only
  split
  · exact finishGate_tag _ _ _ _ _
  split
  · exact finishGate_tag _ _ _ _ _
  · rw [finishGate_tag, merge_gates]

theorem setGateRhs_tag (c : Closure) (id : Nat) (rhs : Array Lit) (j : Nat) :
    ((c.setGateRhs id rhs).gates[j]!).tag = (c.gates[j]!).tag := by
  unfold setGateRhs; rw [putGate_gates, getElem!_set!_ite]; split
  · rename_i e; rw [← e.1]
  · rfl

theorem updateXor_tag (c : Closure) (s : Solver) (id : Nat) (hp : UpdateXorPre c s id) (ht : TableOK c) (j : Nat) :
    ((c.updateXorGate s id hp).1.gates[j]!).tag = (c.gates[j]!).tag := by
  have hfr := findXorLits_spec c s id ht
  unfold updateXorGate; dsimp only
  split
  · exact finishGate_tag _ _ _ _ _
  split
  · exact updateUnary_tag _ _ _ _ _
  split
  · rw [finishGate_tag, merge_gates, setGateRhs_tag, hfr.find.2.1.tag]
  · rw [(reindexGate_fields _ _ _ _).2.1.tag, setGateRhs_tag, hfr.find.2.1.tag]

theorem actW_strip {s : Solver} (hc : s.Core) {x : Lit} (h : ActW s x) : ActW s (STRIP x) := by
  rcases (IDX_eq_iff (STRIP x) x).mp (IDX_STRIP x) with e | e <;> rw [e]
  · exact h
  · exact actW_not hc h

/-- `rewrite_xor_gate` after the checks, on a live XOR gate containing `src`. -/
theorem rewriteXor_core {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {id : Nat}
    (hid : id < c.gates.size) (hl : (c.gates[id]!).garbage = false) (ht : (c.gates[id]!).tag = XOR_GATE)
    {dst src : Lit} (hsv : SameVal Φ src dst) (hdv : dst.toNat < 2 * s.vars.toNat) (hcl : SameCls c src dst)
    (hcont : src ∈ (c.gates[id]!).rhs.toList) :
    UpdateXorPre (c.rewriteXorSet s id dst src).1 s id ∧ ∀ hp,
      RS ex Φ s0 id c ((c.rewriteXorSet s id dst src).1.updateXorGate s id hp).1
        ((c.rewriteXorSet s id dst src).1.updateXorGate s id hp).2 ∧
      (((c.rewriteXorSet s id dst src).1.updateXorGate s id hp).1.gates[id]!).tag = XOR_GATE := by
  have hc := h.inv.inv.core
  have hL := h.lits id hid hl
  have hsA : ActW s src := hL.2 src hcont
  have hdA : ActW s dst := actW_dst h hsA hdv hcl
  have hnd := h.xnd id hid hl ht
  have hk := rewriteXorLoop_lits s (c.gates[id]!).rhs dst src hnd
  have hsem : ∀ β, Φ β → _ := fun β hβ =>
    rewriteXorLoop_sem s β (agree h hβ) hc.domain (c.gates[id]!).rhs dst src hnd hcont (hsv β hβ)
  unfold rewriteXorSet
  dsimp only at hk hsem ⊢
  generalize rewriteXorLoop s (c.gates[id]!).rhs (STRIP dst) src 0 #[] (NEGATED dst) 0 = R at hk hsem ⊢
  obtain ⟨K0, N, C⟩ := R
  dsimp only at hk hsem ⊢
  generalize hKd : (if (C == 2) = true then K0.filter (· != STRIP dst) else K0) = K at hk hsem ⊢
  generalize hLd : (if N = true then NOT (c.gates[id]!).lhs else (c.gates[id]!).lhs) = L
  have hnew : GNew Φ s { c.gates[id]! with lhs := L, tag := (c.gates[id]!).tag, rhs := K } := by
    refine ⟨fun β hβ => ?_, ?_, fun x hx => ?_, Or.inr ht, fun _ => hk.1⟩
    · have := (h.ci.gates id hid hl).1 β hβ
      unfold GateSem at *
      show litVal β L = gateOut β (c.gates[id]!).tag K
      rw [ht]; rw [ht, hsem β hβ] at this
      rw [← hLd]
      cases N
      · simpa using this
      · simp only [ite_true, litVal_NOT, this]; simp
    · show ActW s L
      rw [← hLd]
      cases N
      · exact hL.1
      · exact actW_not hc hL.1
    · rcases (hk.2 x hx).1 with ⟨h1, -⟩ | h1
      · exact hL.2 x h1
      · rw [h1]; exact actW_strip hc hdA
  have hg1 : (c.setGateLits id L (c.gates[id]!).tag K).gates[id]! =
      { c.gates[id]! with lhs := L, tag := (c.gates[id]!).tag, rhs := K } :=
    gates_put_self _ _ _ _ hid
  have w1 : WIE ex Φ s0 (c.setGateLits id L (c.gates[id]!).tag K) s :=
    wie_put h id { c.gates[id]! with lhs := L, tag := (c.gates[id]!).tag, rhs := K } rfl (fun _ => Or.inr hnew)
  have hcf : CFr c (c.setGateLits id L (c.gates[id]!).tag K) := CFr.put _ _ _ _
  have hsz : (c.setGateLits id L (c.gates[id]!).tag K).gates.size = c.gates.size := putGate_size _ _ _ _
  obtain ⟨pre, post⟩ := updateXorE w1 (by rw [hsz]; exact hid) (by rw [hg1]; exact hl) (by rw [hg1]; exact ht)
  exact ⟨pre, fun hp => ⟨RS.pre_c hcf hsz (GF.put _ _ _ _) (TG.put _ _ _ _ (Or.inl rfl)) (post hp),
    by rw [updateXor_tag _ _ _ _ w1.ci.tab, hg1]; exact ht⟩⟩

/-- `rewrite_xor_gate`. -/
theorem rewriteXorE {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {id : Nat}
    (hid : id < c.gates.size) (ht : (c.gates[id]!).garbage = false → (c.gates[id]!).tag = XOR_GATE) {dst src : Lit}
    (hsv : SameVal Φ src dst) (hdv : dst.toNat < 2 * s.vars.toNat) (hcl : SameCls c src dst) :
    RewriteXorPre c s id dst src ∧ ∀ hp, RS ex Φ s0 id c (c.rewriteXorGate s id dst src hp).1
      (c.rewriteXorGate s id dst src hp).2 := by
  refine ⟨fun h1 _ h3 => (rewriteXor_core h hid (by simpa using h1) (ht (by simpa using h1)) hsv hdv hcl
    (mem_of_contains h3)).1, fun hp => ?_⟩
  unfold rewriteXorGate
  dsimp only
  split
  · exact RS.refl h
  split
  · exact RS.garbage h id
  split
  · exact RS.refl h
  rename_i h1 h2 h3
  have hl : (c.gates[id]!).garbage = false := by simpa using h1
  obtain ⟨-, post⟩ := rewriteXor_core h hid hl (ht hl) hsv hdv hcl (mem_of_contains h3)
  obtain ⟨R, htag⟩ := post (hp h1 h2 h3)
  generalize ((c.rewriteXorSet s id dst src).1.updateXorGate s id (hp h1 h2 h3)) = u at R htag ⊢
  split
  · rename_i hcond
    have hi : u.2.inconsistent = false := by
      revert hcond; cases u.2.inconsistent <;> simp
    have w := R.wo.2 hi
    have hid' : id < u.1.gates.size := by rw [R.sz]; exact hid
    exact RS.trans R (RS.of_cfr (wie_connO w _ id hid' (fun _ e => absurd (htag.symm.trans e) xor_ne_ite))
      (cfr_conn _ _ _) rfl (GF.conn _ _ _) (TG.eq rfl))
  · exact R

/-! ### The occurrences of `NOT src` while rewriting `src` -/

/-- The live ITE gates in the occurrences of `x` contain `x` but not `y`. -/
def OccP (x y : Lit) (c : Closure) : Prop :=
  ∀ j ∈ (c.occurrences[x.toNat]!).toList, j < c.gates.size → (c.gates[j]!).garbage = false →
    (c.gates[j]!).tag = ITE_GATE → x ∈ (c.gates[j]!).rhs.toList ∧ y ∉ (c.gates[j]!).rhs.toList

theorem OccP.step {x y : Lit} {id : Nat} {c c' : Closure} (h : OccP x y c) (hg : GF id c c')
    (hsz : c'.gates.size = c.gates.size) (hid : (c'.gates[id]!).garbage = false → (c'.gates[id]!).tag = ITE_GATE →
      id ∈ (c'.occurrences[x.toNat]!).toList → x ∈ (c'.gates[id]!).rhs.toList ∧ y ∉ (c'.gates[id]!).rhs.toList) :
    OccP x y c' := by
  intro j hj hjs hgb htag
  by_cases e : j = id
  · subst e; exact hid hgb htag hj
  · obtain ⟨-, g2, g3, g4⟩ := hg.gate j e
    rcases hg.occ x j hj with hm | hm
    · rw [g3]; rw [g2] at htag; rw [g4] at hgb
      exact h j hm (by rw [← hsz]; exact hjs) hgb htag
    · exact absurd hm e

theorem OccP.conn {x y : Lit} {c : Closure} (h : OccP x y c) (l : Lit) (id : Nat) (hl : x.toNat ≠ l.toNat) :
    OccP x y { c with occurrences := c.occurrences.modify l.toNat (·.push id) } := by
  intro j hj hjs hgb htag
  rcases modify_push_mem' hj with hm | ⟨-, e⟩
  · exact h j hm hjs hgb htag
  · exact absurd e hl

theorem OccP.clear {x y : Lit} {c : Closure} (h : OccP x y c) (k : Nat) :
    OccP x y { c with occurrences := c.occurrences.set! k #[] } := by
  intro j hj hjs hgb htag
  have hj' : j ∈ ((c.occurrences.set! k #[])[x.toNat]!).toList := hj
  rw [getElem!_set!_ite] at hj'
  split at hj'
  · exact absurd hj' (by intro h'; cases h')
  · exact h j hj' hjs hgb htag

theorem OccP.cleared (x y : Lit) (c : Closure) : OccP x y { c with occurrences := c.occurrences.set! x.toNat #[] } := by
  intro j hj
  have hj' : j ∈ ((c.occurrences.set! x.toNat #[])[x.toNat]!).toList := hj
  rw [getElem!_set!_ite] at hj'
  split at hj'
  · exact absurd hj' (by intro h'; cases h')
  · rename_i hn
    have hlt : x.toNat < c.occurrences.size := by
      rcases Nat.lt_or_ge x.toNat c.occurrences.size with h1 | h1
      · exact h1
      · rw [getElem!_neg _ _ (by omega)] at hj'; exact absurd hj' (by intro h'; cases h')
    exact absurd ⟨rfl, hlt⟩ hn


/-! ### The cases of rewriting an ITE gate -/

theorem ix0 (x y z : Lit) : (#[x, y, z] : Array Lit)[0]! = x := rfl
theorem ix1 (x y z : Lit) : (#[x, y, z] : Array Lit)[1]! = y := rfl
theorem ix2 (x y z : Lit) : (#[x, y, z] : Array Lit)[2]! = z := rfl

/-! ### Values at the root as `Option Bool` -/

def nt (o : Option Bool) : Option Bool := o.map not

/-- Unit propagation over a clause of three literals: not all false, and two false literals make
  the third true. -/
def UP3 (a b c : Option Bool) : Prop :=
  ¬ (a = some false ∧ b = some false ∧ c = some false) ∧ (a = some false → b = some false → c = some true) ∧
    (a = some false → c = some false → b = some true) ∧ (b = some false → c = some false → a = some true)

/-- Unit propagation over the four clauses of the ITE gate `L = a ? b : c`. -/
def IteUP (L a b c : Option Bool) : Prop :=
  UP3 (nt a) (nt b) L ∧ UP3 (nt a) b (nt L) ∧ UP3 a (nt c) L ∧ UP3 a c (nt L)

instance (a b c : Option Bool) : Decidable (UP3 a b c) := by unfold UP3; infer_instance
instance (L a b c : Option Bool) : Decidable (IteUP L a b c) := by unfold IteUP; infer_instance

@[instance_reducible] def decOB {P : Option Bool → Prop} [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff (P none ∧ P (some false) ∧ P (some true))
    ⟨fun ⟨a, b, c⟩ x => by rcases x with _ | _ | _ <;> assumption, fun h => ⟨h _, h _, h _⟩⟩

attribute [local instance] decOB

/-- The binary clauses of an AND gate obtained from an ITE gate are not falsified. -/
abbrev HNF (V : Lit → Option Bool) (k1 : Lit) (r : Array Lit) : Prop :=
  ∀ i < 2, ¬ (V (NOT k1) = some false ∧ V r[i]! = some false)

theorem ne_of_ne_not {x y : Lit} (h : NOT x ≠ y) : x ≠ NOT y := fun e => h (by rw [e, NOT_NOT])

set_option linter.unusedSimpArgs false in
/-- The cases of `rewrite_ite_gate` (`iteRewriteCases`): the merged literal is a literal of the
  gate; a shrunken gate has literals of the gate (with distinct variables for XOR gates, and binary
  clauses that unit propagation over the ITE gate does not falsify for AND gates); otherwise one
  literal `src` is replaced by `dst`. -/
theorem iteCases (g : Gate) (dst src : Lit) (h3 : g.rhs.size = 3) (hcont : src ∈ g.rhs.toList) :
    (∀ other, (iteRewriteCases g dst src).2.2.2.2.2 = some other → other ∈ g.rhs.toList) ∧
    ((iteRewriteCases g dst src).2.2.2.2.2 = none → (iteRewriteCases g dst src).2.2.2.2.1 = true →
      ((iteRewriteCases g dst src).1 = g.lhs ∨ (iteRewriteCases g dst src).1 = NOT g.lhs) ∧
      (∀ i < 2, ∃ y ∈ g.rhs.toList, (iteRewriteCases g dst src).2.1[i]! = y ∨
        (iteRewriteCases g dst src).2.1[i]! = NOT y) ∧
      ((iteRewriteCases g dst src).2.2.1 = XOR_GATE →
        IDX (iteRewriteCases g dst src).2.1[0]! ≠ IDX (iteRewriteCases g dst src).2.1[1]!) ∧
      ((iteRewriteCases g dst src).2.2.1 = AND_GATE → ∀ V : Lit → Option Bool, (∀ x, V (NOT x) = nt (V x)) →
        IteUP (V g.lhs) (V g.rhs[0]!) (V g.rhs[1]!) (V g.rhs[2]!) → V src = V dst →
        HNF V (iteRewriteCases g dst src).1 (iteRewriteCases g dst src).2.1)) ∧
    ((iteRewriteCases g dst src).2.2.2.2.2 = none → (iteRewriteCases g dst src).2.2.2.2.1 = false →
      (iteRewriteCases g dst src).2.1.size = 3 ∧
      (∀ i < 3, (iteRewriteCases g dst src).2.1[i]! = g.rhs[i]! ∨
        (g.rhs[i]! = src ∧ (iteRewriteCases g dst src).2.1[i]! = dst)) ∧
      ((iteRewriteCases g dst src).2.1[0]! ≠ src ∨
        ((iteRewriteCases g dst src).2.1[1]! ≠ src ∧ (iteRewriteCases g dst src).2.1[1]! ≠ NOT src ∧
          (iteRewriteCases g dst src).2.1[2]! ≠ src ∧ (iteRewriteCases g dst src).2.1[2]! ≠ NOT src))) := by
  obtain ⟨lhs, hash, tag, garbage, indexed, ⟨l⟩⟩ := g
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at h3
  have hc' : src = a ∨ src = b ∨ src = c := by simpa using hcont
  clear hcont
  dsimp only [iteRewriteCases]
  have e0 : (Array.mk [a, b, c])[0]! = a := rfl
  have e1 : (Array.mk [a, b, c])[1]! = b := rfl
  have e2 : (Array.mk [a, b, c])[2]! = c := rfl
  simp only [e0, e1, e2]
  have two : ∀ i, i < 2 → i = 0 ∨ i = 1 := by intro i hi; omega
  have three : ∀ i, i < 3 → i = 0 ∨ i = 1 ∨ i = 2 := by intro i hi; omega
  by_cases hsa : src = a
  · subst hsa
    rw [ite_eq_left (beq_iff_eq.mpr rfl)]
    by_cases hbp : dst = b
    · subst hbp
      rw [ite_eq_left (beq_iff_eq.mpr rfl)]
      dsimp only
      refine ⟨fun _ h => (nomatch h), fun _ _ => ⟨Or.inr rfl, fun i hi => ?_, fun h => absurd h and_ne_xor,
        fun _ V hV hup hsd i hi => ?_⟩, fun _ h => (nomatch h)⟩
      · rcases two i hi with rfl | rfl
        · exact ⟨dst, (by simp), Or.inr rfl⟩
        · exact ⟨c, (by simp), Or.inr rfl⟩
      · rcases two i hi with rfl | rfl <;> simp only [hV, NOT_NOT, ix0, ix1, ix2] <;> revert hup hsd <;>
          generalize V lhs = vL <;> generalize V src = va <;> generalize V dst = vb <;> generalize V c = vc <;>
          revert vL va vb vc <;> decide
    rw [ite_eq_right (mt beq_iff_eq.mp hbp)]
    by_cases hbn : NOT dst = b
    · subst hbn
      rw [ite_eq_left (beq_iff_eq.mpr rfl)]
      dsimp only
      refine ⟨fun _ h => (nomatch h), fun _ _ => ⟨Or.inl rfl, fun i hi => ?_, fun h => absurd h and_ne_xor,
        fun _ V hV hup hsd i hi => ?_⟩, fun _ h => (nomatch h)⟩
      · rcases two i hi with rfl | rfl
        · exact ⟨c, (by simp), Or.inl rfl⟩
        · exact ⟨NOT dst, (by simp), Or.inl rfl⟩
      · rcases two i hi with rfl | rfl <;> simp only [hV, NOT_NOT, ix0, ix1, ix2] at hup ⊢ <;> revert hup hsd <;>
          generalize V lhs = vL <;> generalize V src = va <;> generalize V dst = vb <;> generalize V c = vc <;>
          revert vL va vb vc <;> decide
    rw [ite_eq_right (mt beq_iff_eq.mp hbn)]
    by_cases hcp : dst = c
    · subst hcp
      rw [ite_eq_left (beq_iff_eq.mpr rfl)]
      dsimp only
      refine ⟨fun _ h => (nomatch h), fun _ _ => ⟨Or.inl rfl, fun i hi => ?_, fun h => absurd h and_ne_xor,
        fun _ V hV hup hsd i hi => ?_⟩, fun _ h => (nomatch h)⟩
      · rcases two i hi with rfl | rfl
        · exact ⟨dst, (by simp), Or.inl rfl⟩
        · exact ⟨b, (by simp), Or.inl rfl⟩
      · rcases two i hi with rfl | rfl <;> simp only [hV, NOT_NOT, ix0, ix1, ix2] at hup ⊢ <;> revert hup hsd <;>
          generalize V lhs = vL <;> generalize V src = va <;> generalize V b = vb <;> generalize V dst = vc <;>
          revert vL va vb vc <;> decide
    rw [ite_eq_right (mt beq_iff_eq.mp hcp)]
    by_cases hcn : NOT dst = c
    · subst hcn
      rw [ite_eq_left (beq_iff_eq.mpr rfl)]
      dsimp only
      refine ⟨fun _ h => (nomatch h), fun _ _ => ⟨Or.inr rfl, fun i hi => ?_, fun h => absurd h and_ne_xor,
        fun _ V hV hup hsd i hi => ?_⟩, fun _ h => (nomatch h)⟩
      · rcases two i hi with rfl | rfl
        · exact ⟨b, (by simp), Or.inr rfl⟩
        · exact ⟨NOT dst, (by simp), Or.inr rfl⟩
      · rcases two i hi with rfl | rfl <;> simp only [hV, NOT_NOT, ix0, ix1, ix2] at hup ⊢ <;> revert hup hsd <;>
          generalize V lhs = vL <;> generalize V src = va <;> generalize V b = vb <;> generalize V dst = vc <;>
          revert vL va vb vc <;> decide
    rw [ite_eq_right (mt beq_iff_eq.mp hcn)]
    dsimp only
    refine ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ _ => ⟨rfl, fun i hi => ?_, ?_⟩⟩
    · rcases three i hi with rfl | rfl | rfl
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
    · by_cases e : dst = src
      · subst e
        simp only [ix1, ix2]
        exact Or.inr ⟨Ne.symm hbp, fun e => hbn e.symm, Ne.symm hcp, fun e => hcn e.symm⟩
      · exact Or.inl e
  rw [ite_eq_right (mt beq_iff_eq.mp hsa)]
  by_cases hsb : src = b
  · subst hsb
    rw [ite_eq_left (beq_iff_eq.mpr rfl)]
    by_cases hap : dst = a
    · subst hap
      rw [ite_eq_left (beq_iff_eq.mpr rfl)]
      dsimp only
      refine ⟨fun _ h => (nomatch h), fun _ _ => ⟨Or.inr rfl, fun i hi => ?_, fun h => absurd h and_ne_xor,
        fun _ V hV hup hsd i hi => ?_⟩, fun _ h => (nomatch h)⟩
      · rcases two i hi with rfl | rfl
        · exact ⟨dst, (by simp), Or.inr rfl⟩
        · exact ⟨c, (by simp), Or.inr rfl⟩
      · rcases two i hi with rfl | rfl <;> simp only [hV, NOT_NOT, ix0, ix1, ix2] at hup ⊢ <;> revert hup hsd <;>
          generalize V lhs = vL <;> generalize V dst = va <;> generalize V src = vb <;> generalize V c = vc <;>
          revert vL va vb vc <;> decide
    rw [ite_eq_right (mt beq_iff_eq.mp hap)]
    by_cases han : NOT dst = a
    · subst han
      rw [ite_eq_left (beq_iff_eq.mpr rfl)]
      dsimp only
      refine ⟨fun _ h => (nomatch h), fun _ _ => ⟨Or.inl rfl, fun i hi => ?_, fun h => absurd h and_ne_xor,
        fun _ V hV hup hsd i hi => ?_⟩, fun _ h => (nomatch h)⟩
      · rcases two i hi with rfl | rfl
        · exact ⟨NOT dst, (by simp), Or.inr rfl⟩
        · exact ⟨c, (by simp), Or.inl rfl⟩
      · rcases two i hi with rfl | rfl <;> simp only [hV, NOT_NOT, ix0, ix1, ix2] at hup ⊢ <;> revert hup hsd <;>
          generalize V lhs = vL <;> generalize V dst = va <;> generalize V src = vb <;> generalize V c = vc <;>
          revert vL va vb vc <;> decide
    rw [ite_eq_right (mt beq_iff_eq.mp han)]
    by_cases hcp : dst = c
    · rw [ite_eq_left (beq_iff_eq.mpr hcp)]
      dsimp only
      refine ⟨fun o h => ?_, fun h => (nomatch h), fun h => (nomatch h)⟩
      cases h; simp
    rw [ite_eq_right (mt beq_iff_eq.mp hcp)]
    by_cases hcn : NOT dst = c
    · subst hcn
      rw [ite_eq_left (beq_iff_eq.mpr rfl)]
      dsimp only
      refine ⟨fun _ h => (nomatch h), fun _ _ => ⟨Or.inl rfl, fun i hi => ?_, fun _ => ?_,
        fun h => absurd h.symm and_ne_xor⟩, fun _ h => (nomatch h)⟩
      · rcases two i hi with rfl | rfl
        · exact ⟨a, (by simp), Or.inl rfl⟩
        · exact ⟨NOT dst, (by simp), Or.inl rfl⟩
      · simp only [ix0, ix1, IDX_NOT]
        intro e
        rcases (IDX_eq_iff a dst).mp e with e' | e'
        · exact hap e'.symm
        · exact han e'.symm
    rw [ite_eq_right (mt beq_iff_eq.mp hcn)]
    dsimp only
    refine ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ _ => ⟨rfl, fun i hi => ?_, Or.inl (Ne.symm hsa)⟩⟩
    rcases three i hi with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl rfl
  rw [ite_eq_right (mt beq_iff_eq.mp hsb)]
  have hsc : src = c := by
    rcases hc' with h | h | h
    · exact absurd h hsa
    · exact absurd h hsb
    · exact h
  subst hsc
  by_cases hap : dst = a
  · subst hap
    rw [ite_eq_left (beq_iff_eq.mpr rfl)]
    dsimp only
    refine ⟨fun _ h => (nomatch h), fun _ _ => ⟨Or.inl rfl, fun i hi => ?_, fun h => absurd h and_ne_xor,
      fun _ V hV hup hsd i hi => ?_⟩, fun _ h => (nomatch h)⟩
    · rcases two i hi with rfl | rfl
      · exact ⟨dst, (by simp), Or.inl rfl⟩
      · exact ⟨b, (by simp), Or.inl rfl⟩
    · rcases two i hi with rfl | rfl <;> simp only [hV, NOT_NOT, ix0, ix1, ix2] at hup ⊢ <;> revert hup hsd <;>
        generalize V lhs = vL <;> generalize V dst = va <;> generalize V b = vb <;> generalize V src = vc <;>
        revert vL va vb vc <;> decide
  rw [ite_eq_right (mt beq_iff_eq.mp hap)]
  by_cases han : NOT dst = a
  · subst han
    rw [ite_eq_left (beq_iff_eq.mpr rfl)]
    dsimp only
    refine ⟨fun _ h => (nomatch h), fun _ _ => ⟨Or.inr rfl, fun i hi => ?_, fun h => absurd h and_ne_xor,
      fun _ V hV hup hsd i hi => ?_⟩, fun _ h => (nomatch h)⟩
    · rcases two i hi with rfl | rfl
      · exact ⟨NOT dst, (by simp), Or.inl rfl⟩
      · exact ⟨b, (by simp), Or.inr rfl⟩
    · rcases two i hi with rfl | rfl <;> simp only [hV, NOT_NOT, ix0, ix1, ix2] at hup ⊢ <;> revert hup hsd <;>
        generalize V lhs = vL <;> generalize V dst = va <;> generalize V b = vb <;> generalize V src = vc <;>
        revert vL va vb vc <;> decide
  rw [ite_eq_right (mt beq_iff_eq.mp han)]
  by_cases hbp : dst = b
  · rw [ite_eq_left (beq_iff_eq.mpr hbp)]
    dsimp only
    refine ⟨fun o h => ?_, fun h => (nomatch h), fun h => (nomatch h)⟩
    cases h; simp
  rw [ite_eq_right (mt beq_iff_eq.mp hbp)]
  by_cases hbn : NOT dst = b
  · subst hbn
    rw [ite_eq_left (beq_iff_eq.mpr rfl)]
    dsimp only
    refine ⟨fun _ h => (nomatch h), fun _ _ => ⟨Or.inr rfl, fun i hi => ?_, fun _ => ?_,
      fun h => absurd h.symm and_ne_xor⟩, fun _ h => (nomatch h)⟩
    · rcases two i hi with rfl | rfl
      · exact ⟨a, (by simp), Or.inl rfl⟩
      · exact ⟨NOT dst, (by simp), Or.inl rfl⟩
    · simp only [ix0, ix1, IDX_NOT]
      intro e
      rcases (IDX_eq_iff a dst).mp e with e' | e'
      · exact hap e'.symm
      · exact han e'.symm
  rw [ite_eq_right (mt beq_iff_eq.mp hbn)]
  dsimp only
  refine ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ _ => ⟨rfl, fun i hi => ?_, Or.inl (Ne.symm hsa)⟩⟩
  rcases three i hi with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, rfl⟩

/-! ### Unit propagation over the clauses of an ITE gate -/

/-- A root value as `Option Bool`. -/
def ov (v : Value) : Option Bool := if v = 1 then some true else if v = 0xFF then some false else none

theorem ov_not {s : Solver} (hc : s.Core) (x : Lit) : ov (s.value (NOT x)) = nt (ov (s.value x)) := by
  rw [val_not hc]
  rcases val_dom hc x with e | e | e <;> rw [e] <;> decide

theorem ov_false {s : Solver} {x : Lit} (h : ov (s.value x) = some false) : s.IsFalse x := by
  unfold ov at h; rw [val_false]
  by_cases h1 : s.value x = 1
  · rw [ite_eq_left h1] at h; cases h
  · rw [ite_eq_right h1] at h
    by_cases h2 : s.value x = 0xFF
    · exact h2
    · rw [ite_eq_right h2] at h; cases h

theorem ov_of_true {s : Solver} {x : Lit} (h : s.IsTrue x) : ov (s.value x) = some true := by
  unfold ov; rw [ite_eq_left (val_true.mp h)]

theorem valid_true {s : Solver} (hS : SInv Φ s) {x : Lit} (hx : s.IsTrue x) : s.ValidLit x := by
  have := validLit_of_false hS.rsizes (isFalse_not hS.core hx)
  unfold ValidLit at *; rw [IDX_NOT] at this; exact this

theorem irr_valid {s : Solver} (hw : s.WatchStruct) {d : List Lit} (h : s.InIrrDB d) : ∀ x ∈ d, s.ValidLit x := by
  rcases h with ⟨r, hr, -, rfl⟩ | ⟨a, b, hab, rfl⟩
  · exact (hw.live r hr).2.2.2.2.2.2
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (hw.bin _ _ hab).2.1
    · exact (hw.bin _ _ hab).2.2.1

/-- The valid literals of a clause in the database (up to the root). -/
theorem sub_filter {s : Solver} (hS : SInv Φ s) {d : List Lit} (h : Sub s d) :
    Sub s (d.filter (fun y => decide ((IDX y).toNat < s.vars.toNat))) := by
  rcases h with ⟨x, hr, hx⟩ | ⟨d', hd', hsub⟩
  · refine Or.inl ⟨x, hr, ?_⟩
    rcases hx with hx | hx
    · exact Or.inl (List.mem_filter.mpr ⟨hx, decide_eq_true (valid_true hS hr.1)⟩)
    · exact Or.inr hx
  · refine Or.inr ⟨d', hd', fun x hx => ?_⟩
    rcases hsub x hx with h' | h'
    · exact Or.inl (List.mem_filter.mpr ⟨h', decide_eq_true (irr_valid hS.ws hd' x hx)⟩)
    · exact Or.inr h'

theorem val_cls {ex : Nat} {s0 : Solver} {c : Closure} {t : Solver} (h : WIE ex Φ s0 c t) {y0 y : Lit}
    (hv0 : t.ValidLit y0) (hv : t.ValidLit y) (hc : SameCls c y0 y) : t.value y0 = t.value y := by
  rw [← reprVal h y0 hv0, ← reprVal h y hv]; exact congrArg t.value hc

/-- No clause of three literals of the database (up to the classes) is false. -/
theorem up_none {ex : Nat} {s0 : Solver} {c : Closure} {t : Solver} (h : WIE ex Φ s0 c t) {p0 q0 r0 p q r : Lit}
    (hs : Sub t [p0, q0, r0]) (hp : SameCls c p0 p) (hq : SameCls c q0 q) (hr : SameCls c r0 r)
    (vp : t.ValidLit p) (vq : t.ValidLit q) (vr : t.ValidLit r)
    (fp : t.IsFalse p) (fq : t.IsFalse q) (fr : t.IsFalse r) : False := by
  refine Sub.not_allFalse h.inv h.lvl h.prop (sub_filter h.inv.inv hs) (fun y hy => ?_)
  obtain ⟨hm, hval⟩ := List.mem_filter.mp hy
  have hv : (IDX y).toNat < t.vars.toNat := of_decide_eq_true hval
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · rw [val_false, val_cls h hv vp hp]; exact fp
  · rw [val_false, val_cls h hv vq hq]; exact fq
  · rw [val_false, val_cls h hv vr hr]; exact fr

/-- Two false literals of a clause of three literals of the database (up to the classes) make the
  third one true. -/
theorem up_two {ex : Nat} {s0 : Solver} {c : Closure} {t : Solver} (h : WIE ex Φ s0 c t) {p0 q0 r0 p q r : Lit}
    (hs : Sub t [p0, q0, r0]) (hp : SameCls c p0 p) (hq : SameCls c q0 q) (hr : SameCls c r0 r)
    (vp : t.ValidLit p) (vq : t.ValidLit q) (vr : t.ValidLit r)
    (fp : t.IsFalse p) (fq : t.IsFalse q) : t.IsTrue r := by
  have hd := sub_filter h.inv.inv hs
  by_cases v0 : t.ValidLit r0
  · have := Sub.unit h.inv h.lvl h.prop hd (x := r0) (fun y hy hne => by
      obtain ⟨hm, hval⟩ := List.mem_filter.mp hy
      have hv : (IDX y).toNat < t.vars.toNat := of_decide_eq_true hval
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · rw [val_false, val_cls h hv vp hp]; exact fp
      · rw [val_false, val_cls h hv vq hq]; exact fq
      · exact absurd rfl hne)
    rw [val_true, ← val_cls h v0 vr hr]; exact this
  · exfalso
    refine Sub.not_allFalse h.inv h.lvl h.prop hd (fun y hy => ?_)
    obtain ⟨hm, hval⟩ := List.mem_filter.mp hy
    have hv : (IDX y).toNat < t.vars.toNat := of_decide_eq_true hval
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · rw [val_false, val_cls h hv vp hp]; exact fp
    · rw [val_false, val_cls h hv vq hq]; exact fq
    · exact absurd hv v0

theorem up3_of {ex : Nat} {s0 : Solver} {c : Closure} {t : Solver} (h : WIE ex Φ s0 c t) {C0 : List Lit}
    {p q r : Lit} (hs : Sub t C0) (hf : List.Forall₂ (SameCls c) C0 [p, q, r])
    (vp : t.ValidLit p) (vq : t.ValidLit q) (vr : t.ValidLit r) :
    UP3 (ov (t.value p)) (ov (t.value q)) (ov (t.value r)) := by
  match C0, hs, hf with
  | [p0, q0, r0], hs, .cons hp (.cons hq (.cons hr .nil)) =>
  have w1 : ∀ x ∈ [p0, q0, r0], x ∈ [p0, r0, q0] := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp
  have w2 : ∀ x ∈ [p0, q0, r0], x ∈ [q0, r0, p0] := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp
  refine ⟨fun ⟨a, b, d⟩ => up_none h hs hp hq hr vp vq vr (ov_false a) (ov_false b) (ov_false d),
    fun a b => ov_of_true (up_two h hs hp hq hr vp vq vr (ov_false a) (ov_false b)),
    fun a b => ov_of_true (up_two h (hs.weaken w1) hp hr hq vp vr vq (ov_false a) (ov_false b)),
    fun a b => ov_of_true (up_two h (hs.weaken w2) hq hr hp vq vr vp (ov_false a) (ov_false b))⟩

theorem getElem!_mem {a : Array Lit} {i : Nat} (h : i < a.size) : a[i]! ∈ a.toList := by
  rw [getElem!_pos a i h]; exact Array.getElem_mem_toList h

/-- Unit propagation over the four clauses of a live ITE gate. -/
theorem ite_up {ex : Nat} {s0 : Solver} {c : Closure} {t : Solver} (h : WIE ex Φ s0 c t) {id : Nat}
    (hid : id < c.gates.size) (hl : (c.gates[id]!).garbage = false) (ht : (c.gates[id]!).tag = ITE_GATE) :
    IteUP (ov (t.value (c.gates[id]!).lhs)) (ov (t.value (c.gates[id]!).rhs[0]!))
      (ov (t.value (c.gates[id]!).rhs[1]!)) (ov (t.value (c.gates[id]!).rhs[2]!)) := by
  have hc := h.inv.inv.core
  have h3 : (c.gates[id]!).rhs.size = 3 := by
    rcases h.shape id hid hl with e | e | ⟨-, e⟩
    · rw [ht] at e; exact absurd e.symm and_ne_ite
    · rw [ht] at e; exact absurd e.symm xor_ne_ite
    · exact e
  have hL := h.lits id hid hl
  have vl : t.ValidLit (c.gates[id]!).lhs := hL.1.1
  have v : ∀ i < 3, t.ValidLit (c.gates[id]!).rhs[i]! := fun i hi => (hL.2 _ (getElem!_mem (by omega))).1
  have vn : ∀ {x : Lit}, t.ValidLit x → t.ValidLit (NOT x) := fun hx => validLit_not hx
  have hC := h.itec id hid hl ht
  obtain ⟨C1, s1, f1⟩ := hC [NOT (c.gates[id]!).rhs[0]!, NOT (c.gates[id]!).rhs[1]!, (c.gates[id]!).lhs]
    (by unfold iteCl; simp)
  obtain ⟨C2, s2, f2⟩ := hC [NOT (c.gates[id]!).rhs[0]!, (c.gates[id]!).rhs[1]!, NOT (c.gates[id]!).lhs]
    (by unfold iteCl; simp)
  obtain ⟨C3, s3, f3⟩ := hC [(c.gates[id]!).rhs[0]!, NOT (c.gates[id]!).rhs[2]!, (c.gates[id]!).lhs]
    (by unfold iteCl; simp)
  obtain ⟨C4, s4, f4⟩ := hC [(c.gates[id]!).rhs[0]!, (c.gates[id]!).rhs[2]!, NOT (c.gates[id]!).lhs]
    (by unfold iteCl; simp)
  have u1 := up3_of h s1 f1 (vn (v 0 (by omega))) (vn (v 1 (by omega))) vl
  have u2 := up3_of h s2 f2 (vn (v 0 (by omega))) (v 1 (by omega)) (vn vl)
  have u3 := up3_of h s3 f3 (v 0 (by omega)) (vn (v 2 (by omega))) vl
  have u4 := up3_of h s4 f4 (v 0 (by omega)) (v 2 (by omega)) (vn vl)
  rw [ov_not hc, ov_not hc] at u1
  rw [ov_not hc, ov_not hc] at u2
  rw [ov_not hc] at u3
  rw [ov_not hc] at u4
  exact ⟨u1, u2, u3, u4⟩

/-! ### The binary clauses of a new AND gate -/

theorem abc_snd (c c' : Closure) (s : Solver) (a b : Lit) (h : AbcPre s a b) :
    (c.addBinaryClause s a b h).2 = (c'.addBinaryClause s a b h).2 := by
  unfold addBinaryClause
  dsimp only
  repeat' split
  all_goals rfl

theorem abc_inc (c : Closure) (s : Solver) (a b : Lit) (h : AbcPre s a b) (hi : s.inconsistent = true) :
    c.addBinaryClause s a b h = (c, s) := by
  unfold addBinaryClause; simp only [hi, ↓reduceDIte]

theorem aabPre_inc (a : Lit) : ∀ (L : List Lit) (s : Solver), s.inconsistent = true → AabPre a L s
  | [], _, _ => trivial
  | x :: xs, s, hi => ⟨fun h => absurd hi h, fun c h => by rw [abc_inc c s a x h hi]; exact aabPre_inc a xs s hi⟩

theorem aabLoop_inc (a : Lit) : ∀ (L : List Lit) (c : Closure) (s : Solver) (hp : AabPre a L s),
    s.inconsistent = true → aabLoop a L c s hp = (c, s)
  | [], c, s, _, _ => rfl
  | x :: xs, c, s, hp, hi => by
    rw [aabLoop]
    have e := abc_inc c s a x hp.1 hi
    simp only [e]
    exact aabLoop_inc a xs c s _ hi

/-- `add_binary_clause` for the literals of a live AND gate, while a closure `cS` with the same
  solver keeps the invariant. -/
theorem aab_spec {ex : Nat} {s0 : Solver} {c3 cS : Closure} {id : Nat} (hid : id < c3.gates.size)
    (hl : (c3.gates[id]!).garbage = false) (ht : (c3.gates[id]!).tag = AND_GATE)
    (hnf : ∀ t, WIE ex Φ s0 cS t → ∀ x ∈ (c3.gates[id]!).rhs.toList,
      ¬ (vFalse (t.value (NOT (c3.gates[id]!).lhs)) = true ∧ vFalse (t.value x) = true)) :
    ∀ (L : List Lit) (t : Solver), (∀ x ∈ L, x ∈ (c3.gates[id]!).rhs.toList) → WOE ex Φ s0 c3 t →
      (t.inconsistent = false → WIE ex Φ s0 cS t) →
      AabPre (NOT (c3.gates[id]!).lhs) L t ∧ ∀ hp, (aabLoop (NOT (c3.gates[id]!).lhs) L c3 t hp).1 = c3 ∧
        WOE ex Φ s0 c3 (aabLoop (NOT (c3.gates[id]!).lhs) L c3 t hp).2
  | [], t, _, hw, _ => ⟨trivial, fun _ => ⟨rfl, hw⟩⟩
  | x :: xs, t, hL, hw, hs => by
    by_cases hi : t.inconsistent = true
    · exact ⟨aabPre_inc _ _ t hi, fun hp => by rw [aabLoop_inc _ _ c3 t hp hi]; exact ⟨rfl, hw⟩⟩
    have hi' : t.inconsistent = false := by simpa using hi
    have w3 := hw.2 hi'
    have wS := hs hi'
    have hc := w3.inv.inv.core
    have hG := w3.lits id hid hl
    have hx : x ∈ (c3.gates[id]!).rhs.toList := hL x (by simp)
    have himp : Implied Φ [NOT (c3.gates[id]!).lhs, x] := by
      intro β hβ
      have hg := (w3.ci.gates id hid hl).1 β hβ
      unfold GateSem at hg
      rw [ht, GateSemProof.gateOut_and] at hg
      by_cases e : litVal β (c3.gates[id]!).lhs = true
      · rw [e] at hg
        exact ⟨x, by simp, List.all_eq_true.mp hg.symm x hx⟩
      · exact ⟨NOT (c3.gates[id]!).lhs, by simp, by rw [litVal_NOT]; simpa using e⟩
    obtain ⟨pre, post⟩ := addBinW_spec w3 (actW_not hc hG.1) (hG.2 x hx) himp (hnf t wS x hx)
    obtain ⟨-, postS⟩ := addBinW_spec wS (actW_not hc hG.1) (hG.2 x hx) himp (hnf t wS x hx)
    have IH := fun hp => aab_spec hid hl ht hnf xs (c3.addBinaryClause t (NOT (c3.gates[id]!).lhs) x hp).2
      (fun y hy => hL y (by simp [hy])) (post hp).2.1
      (fun e => by rw [abc_snd c3 cS]; exact ((postS hp).2.1).2 (by rw [← abc_snd c3 cS]; exact e))
    refine ⟨⟨pre, fun c' h => by rw [abc_snd c' c3]; exact (IH h).1⟩, fun hp => ?_⟩
    rw [aabLoop]
    have e1 := (post hp.1).1
    obtain ⟨a1, a2⟩ := (IH hp.1).2 (hp.2 c3 hp.1)
    simp only [e1]
    exact ⟨a1, a2⟩


/-! ### Shrinking an ITE gate -/

/-- The left-hand side and the two literals of the shrunken gate (`iteShrinkSet`). -/
def shrinkLits (newLhs : Lit) (rhs : Array Lit) (newTag : Nat) : Lit × Lit × Lit :=
  let r0 := if rhs[0]! > rhs[1]! then rhs[1]! else rhs[0]!
  let r1 := if rhs[0]! > rhs[1]! then rhs[0]! else rhs[1]!
  if newTag == XOR_GATE then
    ((if NEGATED r0 != NEGATED r1 then NOT newLhs else newLhs), (if NEGATED r0 then NOT r0 else r0),
      (if NEGATED r1 then NOT r1 else r1))
  else (newLhs, r0, r1)
theorem iteShrinkSet_eq (c : Closure) (id : Nat) (newLhs : Lit) (rhs : Array Lit) (newTag : Nat) :
    c.iteShrinkSet id newLhs rhs newTag = (c.setGateLits id (shrinkLits newLhs rhs newTag).1 newTag
      #[(shrinkLits newLhs rhs newTag).2.1, (shrinkLits newLhs rhs newTag).2.2], (shrinkLits newLhs rhs newTag).2.1,
      (shrinkLits newLhs rhs newTag).2.2) := rfl
theorem shrinkLits_sem (β : Nat → Bool) (newLhs : Lit) (rhs : Array Lit) (newTag : Nat)
    (ht : newTag = AND_GATE ∨ newTag = XOR_GATE) (hg : litVal β newLhs = gateOut β newTag #[rhs[0]!, rhs[1]!]) :
    litVal β (shrinkLits newLhs rhs newTag).1 =
      gateOut β newTag #[(shrinkLits newLhs rhs newTag).2.1, (shrinkLits newLhs rhs newTag).2.2] :=
  iteShrink_sem β newLhs rhs[0]! rhs[1]! newTag ht hg
theorem shrinkLits_facts (newLhs : Lit) (rhs : Array Lit) (newTag : Nat) :
    ((shrinkLits newLhs rhs newTag).1 = newLhs ∨ (shrinkLits newLhs rhs newTag).1 = NOT newLhs) ∧
    (newTag = AND_GATE → (shrinkLits newLhs rhs newTag).1 = newLhs ∧
      ((shrinkLits newLhs rhs newTag).2.1 = rhs[0]! ∨ (shrinkLits newLhs rhs newTag).2.1 = rhs[1]!) ∧
      ((shrinkLits newLhs rhs newTag).2.2 = rhs[0]! ∨ (shrinkLits newLhs rhs newTag).2.2 = rhs[1]!)) ∧
    (∀ y, y = (shrinkLits newLhs rhs newTag).2.1 ∨ y = (shrinkLits newLhs rhs newTag).2.2 →
      ∃ z, (z = rhs[0]! ∨ z = rhs[1]!) ∧ (y = z ∨ y = NOT z)) ∧
    (IDX rhs[0]! ≠ IDX rhs[1]! → (shrinkLits newLhs rhs newTag).2.1 ≠ (shrinkLits newLhs rhs newTag).2.2) := by
  unfold shrinkLits
  dsimp only
  generalize ha : (if rhs[0]! > rhs[1]! then rhs[1]! else rhs[0]!) = a
  generalize hb : (if rhs[0]! > rhs[1]! then rhs[0]! else rhs[1]!) = b
  have hab : (a = rhs[0]! ∧ b = rhs[1]!) ∨ (a = rhs[1]! ∧ b = rhs[0]!) := by
    rw [← ha, ← hb]; split
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  have hidx : IDX rhs[0]! ≠ IDX rhs[1]! → IDX a ≠ IDX b := by
    intro h e; rcases hab with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at e
    · exact h e
    · exact h e.symm
  have hz : ∀ y, y = a ∨ y = NOT a ∨ y = b ∨ y = NOT b → ∃ z, (z = rhs[0]! ∨ z = rhs[1]!) ∧ (y = z ∨ y = NOT z) := by
    intro y hy
    rcases hab with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hy with h | h | h | h
    · exact ⟨a, Or.inl e1, Or.inl h⟩
    · exact ⟨a, Or.inl e1, Or.inr h⟩
    · exact ⟨b, Or.inr e2, Or.inl h⟩
    · exact ⟨b, Or.inr e2, Or.inr h⟩
    · exact ⟨a, Or.inr e1, Or.inl h⟩
    · exact ⟨a, Or.inr e1, Or.inr h⟩
    · exact ⟨b, Or.inl e2, Or.inl h⟩
    · exact ⟨b, Or.inl e2, Or.inr h⟩
  have hs : ∀ x : Lit, ∀ p : Bool, IDX (if p then NOT x else x) = IDX x := by
    intro x p; cases p
    · rfl
    · exact IDX_NOT x
  have hs2 : ∀ x : Lit, ∀ p : Bool, (if p then NOT x else x) = x ∨ (if p then NOT x else x) = NOT x := by
    intro x p; cases p
    · exact Or.inl rfl
    · exact Or.inr rfl
  split
  · rename_i hx
    refine ⟨?_, fun e => absurd (by rw [e] at hx; exact hx) (by decide), fun y hy => hz y ?_, fun h e => ?_⟩
    · split
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rcases hy with rfl | rfl
      · rcases hs2 a (NEGATED a) with e | e <;> rw [e]
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rcases hs2 b (NEGATED b) with e | e <;> rw [e]
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    · have := congrArg IDX e
      rw [hs, hs] at this
      exact hidx h this
  · refine ⟨Or.inl rfl, fun _ => ⟨rfl, ?_, ?_⟩, fun y hy => hz y ?_, fun h e => hidx h (congrArg IDX e)⟩
    · rcases hab with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact Or.inl e1
      · exact Or.inr e1
    · rcases hab with ⟨-, e2⟩ | ⟨-, e2⟩
      · exact Or.inr e2
      · exact Or.inl e2
    · rcases hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))

/-- A fold connecting occurrences of gate `id` for the literals with `P`. -/
theorem fold_conn (id : Nat) (P : Lit → Bool) :
    ∀ (L : List Lit) (d : Closure),
      (L.foldl (fun c lit => if P lit = true then c.connectOccurrence lit id else c) d).gates = d.gates ∧
      (L.foldl (fun c lit => if P lit = true then c.connectOccurrence lit id else c) d).table = d.table ∧
      CFr d (L.foldl (fun c lit => if P lit = true then c.connectOccurrence lit id else c) d) ∧
      GF id d (L.foldl (fun c lit => if P lit = true then c.connectOccurrence lit id else c) d) ∧
      (∀ (x : Lit) (j : Nat), j ∈ ((L.foldl (fun c lit => if P lit = true then c.connectOccurrence lit id else c)
          d).occurrences[x.toNat]!).toList →
        j ∈ (d.occurrences[x.toNat]!).toList ∨ (j = id ∧ x ∈ L ∧ P x = true))
  | [], d => ⟨rfl, rfl, CFr.refl d, GF.refl id d, fun _ _ h => Or.inl h⟩
  | y :: L, d => by
    have h1 : (if P y = true then d.connectOccurrence y id else d).gates = d.gates ∧
        (if P y = true then d.connectOccurrence y id else d).table = d.table ∧
        CFr d (if P y = true then d.connectOccurrence y id else d) ∧
        GF id d (if P y = true then d.connectOccurrence y id else d) ∧
        (∀ (x : Lit) (j : Nat), j ∈ (((if P y = true then d.connectOccurrence y id else d)).occurrences[x.toNat]!).toList →
          j ∈ (d.occurrences[x.toNat]!).toList ∨ (j = id ∧ x = y ∧ P x = true)) := by
      split
      · rename_i hP
        refine ⟨rfl, rfl, cfr_conn d y id, GF.conn d y id, fun x j hj => ?_⟩
        rcases modify_push_mem' hj with h' | ⟨e1, e2⟩
        · exact Or.inl h'
        · have ex : x = y := UInt32.toNat_inj.mp e2
          subst ex; exact Or.inr ⟨e1, rfl, hP⟩
      · exact ⟨rfl, rfl, CFr.refl d, GF.refl id d, fun _ _ h => Or.inl h⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := h1
    obtain ⟨b1, b2, b3, b4, b5⟩ := fold_conn id P L (if P y = true then d.connectOccurrence y id else d)
    refine ⟨b1.trans a1, b2.trans a2, CFr.trans a3 b3, GF.trans a4 b4, fun x j hj => ?_⟩
    rcases b5 x j hj with h' | ⟨e1, e2, e3⟩
    · rcases a5 x j h' with h'' | ⟨e1, e2, e3⟩
      · exact Or.inl h''
      · exact Or.inr ⟨e1, by simp [e2], e3⟩
    · exact Or.inr ⟨e1, by simp [e2], e3⟩

/-- `connectNewIteLits`. -/
theorem connNew_spec {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (id : Nat) (dst cond th el : Lit) :
    (c.connectNewIteLits id dst cond th el).gates = c.gates ∧ CFr c (c.connectNewIteLits id dst cond th el) ∧
      GF id c (c.connectNewIteLits id dst cond th el) ∧
      (∀ (x : Lit) (j : Nat), j ∈ ((c.connectNewIteLits id dst cond th el).occurrences[x.toNat]!).toList →
        j ∈ (c.occurrences[x.toNat]!).toList ∨
          (j = id ∧ x ∈ (c.gates[id]!).rhs.toList ∧ x ≠ dst ∧ x ≠ cond ∧ x ≠ th ∧ x ≠ el)) ∧
      (WIE ex Φ s0 c s → id < c.gates.size → WIE ex Φ s0 (c.connectNewIteLits id dst cond th el) s) := by
  unfold connectNewIteLits
  rw [← Array.foldl_toList]
  obtain ⟨a1, a2, a3, a4, a5⟩ := fold_conn id (fun lit => lit != dst && lit != cond && lit != th && lit != el)
    (c.gates[id]!).rhs.toList c
  have a5' : ∀ (x : Lit) (j : Nat), j ∈ (((c.gates[id]!).rhs.toList.foldl (fun c lit =>
      if (lit != dst && lit != cond && lit != th && lit != el) = true then c.connectOccurrence lit id else c)
        c).occurrences[x.toNat]!).toList →
      j ∈ (c.occurrences[x.toNat]!).toList ∨
        (j = id ∧ x ∈ (c.gates[id]!).rhs.toList ∧ x ≠ dst ∧ x ≠ cond ∧ x ≠ th ∧ x ≠ el) := by
    intro x j hj
    rcases a5 x j hj with h' | ⟨e1, e2, e3⟩
    · exact Or.inl h'
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at e3
      exact Or.inr ⟨e1, e2, e3.1.1.1, e3.1.1.2, e3.1.2, e3.2⟩
  refine ⟨a1, a3, a4, a5', fun h hid => ?_⟩
  exact (wie_fold id _ (fun d lit => by split <;> simp) _ c h hid (fun _ hx => hx)).1

theorem cases_tag (g : Gate) (dst src : Lit) :
    (iteRewriteCases g dst src).2.2.1 = AND_GATE ∨ (iteRewriteCases g dst src).2.2.1 = XOR_GATE := by
  unfold iteRewriteCases; dsimp only
  repeat' split
  all_goals first | exact Or.inl rfl | exact Or.inr rfl

theorem ov_of_vFalse {t : Solver} {x : Lit} (h : vFalse (t.value x) = true) : ov (t.value x) = some false := by
  have e : t.value x = 0xFF := by unfold vFalse at h; simpa using h
  unfold ov; rw [e]; decide

theorem iteShrinkFind_spec (c : Closure) (s : Solver) (id T : Nat) (a b : Lit) (hT : T = AND_GATE ∨ T = XOR_GATE)
    (hr : (c.gates[id]!).rhs = #[a, b]) (ht : TableOK c) : FindR T c s id (c.iteShrinkFind s id T a b) := by
  unfold iteShrinkFind
  rcases hT with rfl | rfl
  · simp only [show (AND_GATE == AND_GATE) = true from rfl, ↓reduceIte]
    exact findAndLits_spec' c s id #[a, b] hr.symm ht
  · simp only [show (XOR_GATE == AND_GATE) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [← hr]; exact findXorLits_spec c s id ht

theorem setGateRhs_gate (c : Closure) (id : Nat) (R : Array Lit) (hid : id < c.gates.size) :
    (c.setGateRhs id R).gates[id]! = { c.gates[id]! with rhs := R } :=
  gates_put_self _ _ _ _ hid

theorem setGateRhs_size (c : Closure) (id : Nat) (R : Array Lit) :
    (c.setGateRhs id R).gates.size = c.gates.size :=
  putGate_size _ _ _ _

/-- The gate of `iteShrinkSet`. -/
def shrinkGate (g : Gate) (nl : Lit) (R : Array Lit) (T : Nat) : Gate :=
  { g with lhs := (shrinkLits nl R T).1, tag := T, rhs := #[(shrinkLits nl R T).2.1, (shrinkLits nl R T).2.2] }

/-- The facts after the lookup of the shrunken gate found no gate. -/
structure ShrinkNoneH (ex : Nat) (Φ : (Nat → Bool) → Prop) (s0 : Solver) (c : Closure) (id : Nat)
    (N : Closure × Solver) : Prop where
  wi : WIE ex Φ s0 N.1 N.2
  hid : id < N.1.gates.size
  live : (N.1.gates[id]!).garbage = false
  sh : WIE ex Φ s0 c N.2
  nf : (N.1.gates[id]!).tag = AND_GATE → ∀ t, WIE ex Φ s0 c t → ∀ x ∈ (N.1.gates[id]!).rhs.toList,
      ¬ (vFalse (t.value (NOT (N.1.gates[id]!).lhs)) = true ∧ vFalse (t.value x) = true)

/-- The end of the shrinking case: connecting the new literals, and the binary clauses of an AND
  gate. -/
theorem shrinkNoneE {ex : Nat} {s0 : Solver} {c : Closure} {id : Nat} {N : Closure × Solver}
    (H : ShrinkNoneH ex Φ s0 c id N) (dst cond th el : Lit) :
    IteShrinkNonePre N id dst cond th el ∧ ∀ hp,
      RS ex Φ s0 id N.1 (rewriteIteShrinkNone N id dst cond th el hp).1
        (rewriteIteShrinkNone N id dst cond th el hp).2 := by
  obtain ⟨g3, cf3, gf3, -, w3⟩ := connNew_spec (ex := ex) (s0 := s0) (s := N.2) (c := N.1) id dst cond th el
  have W3 := w3 H.wi H.hid
  have hid3 : id < (N.1.connectNewIteLits id dst cond th el).gates.size := by rw [g3]; exact H.hid
  have hl3 : ((N.1.connectNewIteLits id dst cond th el).gates[id]!).garbage = false := by rw [g3]; exact H.live
  have wo3 : WOE ex Φ s0 (N.1.connectNewIteLits id dst cond th el) N.2 :=
    ⟨fun e => (by rw [W3.inc] at e; cases e), fun _ => W3⟩
  have A := fun hand : ((N.1.connectNewIteLits id dst cond th el).gates[id]!).tag = AND_GATE =>
    aab_spec (cS := c) hid3 hl3 hand (by rw [g3] at hand ⊢; exact H.nf hand) _ N.2 (fun x hx => hx) wo3
      (fun _ => H.sh)
  refine ⟨fun hand => (A (by simpa using hand)).1, fun hp => ?_⟩
  unfold rewriteIteShrinkNone
  dsimp only
  split
  · rename_i hand
    have A' := (A (by simpa using hand)).2 (hp hand)
    unfold addAndBinaries
    rw [A'.1]
    exact ⟨A'.2, cf3.sstep, by rw [g3], by rw [cf3.repr], fun x y e => by rw [sameCls_eq cf3.repr]; exact e, gf3,
      TG.eq g3⟩
  · exact RS.of_cfr W3 cf3 (by rw [g3]) gf3 (TG.eq g3)

/-- The shrinking case of rewriting an ITE gate: the new AND or XOR gate, then the lookup, and
  for an AND gate its binary clauses, which are not falsified on closures with the old gate. -/
theorem iteShrinkE {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {id : Nat}
    (hid : id < c.gates.size) (hl : (c.gates[id]!).garbage = false)
    {nl : Lit} {R : Array Lit} {T : Nat} (hT : T = AND_GATE ∨ T = XOR_GATE)
    (hG : GNew Φ s (shrinkGate c.gates[id]! nl R T))
    (hnf : T = AND_GATE → ∀ t, WIE ex Φ s0 c t → ∀ x, (x = (shrinkLits nl R T).2.1 ∨ x = (shrinkLits nl R T).2.2) →
        ¬ (vFalse (t.value (NOT (shrinkLits nl R T).1)) = true ∧ vFalse (t.value x) = true))
    (dst cond th el : Lit) :
    IteShrinkPre c s id dst nl R T cond th el ∧ ∀ hp,
      RS ex Φ s0 id (c.iteShrinkSet id nl R T).1 (c.rewriteIteShrink s id dst nl R T cond th el hp).1
        (c.rewriteIteShrink s id dst nl R T cond th el hp).2 := by
  have h1 : WIE ex Φ s0 (c.iteShrinkSet id nl R T).1 s :=
    wie_put h id (shrinkGate c.gates[id]! nl R T) rfl (fun _ => Or.inr hG)
  have hg1 : (c.iteShrinkSet id nl R T).1.gates[id]! = shrinkGate c.gates[id]! nl R T :=
    gates_put_self c id (shrinkGate c.gates[id]! nl R T) rfl hid
  have hid1 : id < (c.iteShrinkSet id nl R T).1.gates.size := by
    rw [show (c.iteShrinkSet id nl R T).1.gates.size = c.gates.size from
      putGate_size c id (shrinkGate c.gates[id]! nl R T) rfl]; exact hid
  have hl1 : ((c.iteShrinkSet id nl R T).1.gates[id]!).garbage = false := by rw [hg1]; exact hl
  have ht1 : ((c.iteShrinkSet id nl R T).1.gates[id]!).tag = T := by rw [hg1]; rfl
  have hfr : FindR T (c.iteShrinkSet id nl R T).1 s id ((c.iteShrinkSet id nl R T).1.iteShrinkFind s id T
      (c.iteShrinkSet id nl R T).2.1 (c.iteShrinkSet id nl R T).2.2) :=
    iteShrinkFind_spec _ s id T _ _ hT (by rw [hg1]; rfl) h1.ci.tab
  have hN := fun hash => matchNoneE h1 hid1 hl1 ht1 hT hfr hash
  have hS : ∀ hash, ShrinkNoneH ex Φ s0 c id
      ((((c.iteShrinkSet id nl R T).1.iteShrinkFind s id T (c.iteShrinkSet id nl R T).2.1
        (c.iteShrinkSet id nl R T).2.2).2.2.2.1.setGateRhs id
        ((c.iteShrinkSet id nl R T).1.iteShrinkFind s id T (c.iteShrinkSet id nl R T).2.1
        (c.iteShrinkSet id nl R T).2.2).1).reindexGate
        ((c.iteShrinkSet id nl R T).1.iteShrinkFind s id T (c.iteShrinkSet id nl R T).2.1
        (c.iteShrinkSet id nl R T).2.2).2.2.2.2 id hash) := by
    intro hash
    obtain ⟨rsN, incN, tagN, liveN, keepN, shN⟩ := hN hash
    obtain ⟨-, f2, -, -, -⟩ := hfr.find
    have hidr : id < ((c.iteShrinkSet id nl R T).1.iteShrinkFind s id T (c.iteShrinkSet id nl R T).2.1
        (c.iteShrinkSet id nl R T).2.2).2.2.2.1.gates.size := by rw [f2.size]; exact hid1
    have eg := setGateRhs_gate _ id ((c.iteShrinkSet id nl R T).1.iteShrinkFind s id T (c.iteShrinkSet id nl R T).2.1
        (c.iteShrinkSet id nl R T).2.2).1 hidr
    refine ⟨rsN.wo.2 incN, by rw [rsN.sz]; exact hid1, liveN, shN c h, fun hand t ht x hx => ?_⟩
    have el : _ := (keepN.lhs id).trans ((congrArg Gate.lhs eg).trans ((f2.lhs id).trans (congrArg Gate.lhs hg1)))
    have er : _ := (keepN.rhs id).trans (congrArg Gate.rhs eg)
    rw [er] at hx
    have hx' := hfr.perm.mem_iff.mp hx
    rw [hg1] at hx'
    rw [el]
    refine hnf (tagN.symm.trans hand) t ht x ?_
    simpa [shrinkGate] using hx'
  refine ⟨⟨fun k hh => (matchSomeE h1 hid1 hl1 ht1 hT hfr hh).1, fun _ => (shrinkNoneE (hS _) dst cond th el).1⟩,
    fun hp => ?_⟩
  unfold rewriteIteShrink
  dsimp only
  split
  · rename_i k hh; exact (matchSomeE h1 hid1 hl1 ht1 hT hfr hh).2 _
  · exact RS.trans (hN _).1 ((shrinkNoneE (hS _) dst cond th el).2 _)

/-! ### Merging on a closure with a changed gate -/

/-- The closure fields that `merge_literals` reads or writes, apart from the gates. -/
structure CEq (c d : Closure) : Prop where
  repr : c.repr = d.repr
  schedule : c.schedule = d.schedule
  head : c.head = d.head
  scheduled : c.scheduled = d.scheduled
  units : c.units = d.units
  occ : c.occurrences = d.occurrences
  table : c.table = d.table
  bins : c.binaries = d.binaries

theorem CEq.put (c : Closure) (id : Nat) (G : Gate) (hx : G.indexed = (c.gates[id]!).indexed) :
    CEq (c.putGate id G hx) c := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem CEq.setRepr {c d : Closure} (h : CEq c d) (i : Nat) (v : Lit) (h1 : v.toNat ≤ i) (h2 : v.toNat ≤ i) :
    CEq (c.setRepr i v h1) (d.setRepr i v h2) :=
  ⟨by show c.repr.set! i v = d.repr.set! i v; rw [h.repr], h.schedule, h.head, h.scheduled, h.units, h.occ, h.table,
    h.bins⟩

theorem CEq.sched {c d : Closure} (h : CEq c d) (l : Lit) : CEq (c.scheduleLiteral l) (d.scheduleLiteral l) := by
  unfold scheduleLiteral
  dsimp only
  rw [h.scheduled]
  split
  · exact h
  · exact ⟨h.repr, by show c.schedule.push l = d.schedule.push l; rw [h.schedule], h.head, rfl, h.units, h.occ,
      h.table, h.bins⟩

theorem CEq.abc {c d : Closure} (h : CEq c d) {t t' : Solver} (e : t = t') (a b : Lit) (h1 : AbcPre t a b)
    (h2 : AbcPre t' a b) :
    (c.addBinaryClause t a b h1).2 = (d.addBinaryClause t' a b h2).2 ∧
      CEq (c.addBinaryClause t a b h1).1 (d.addBinaryClause t' a b h2).1 := by
  subst e
  unfold addBinaryClause
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨rfl, h⟩
    | exact ⟨rfl, ⟨h.repr, h.schedule, h.head, h.scheduled, h.units, h.occ, h.table,
        by show c.binaries.push _ = d.binaries.push _; rw [h.bins]⟩⟩

theorem CEq.mainMerge {X Y : Closure} (h : CEq X Y) (s : Solver) (nL S L nS : Lit) (p1 p1' : AbcPre s nL S)
    (p2 : AbcPre (X.addBinaryClause s nL S p1).2 L nS) (p2' : AbcPre (Y.addBinaryClause s nL S p1').2 L nS) :
    INC! ((X.addBinaryClause s nL S p1).1.addBinaryClause (X.addBinaryClause s nL S p1).2 L nS p2).2 congruent =
      INC! ((Y.addBinaryClause s nL S p1').1.addBinaryClause (Y.addBinaryClause s nL S p1').2 L nS p2').2 congruent ∧
    CEq (((X.addBinaryClause s nL S p1).1.addBinaryClause (X.addBinaryClause s nL S p1).2 L nS p2).1.scheduleLiteral L)
      (((Y.addBinaryClause s nL S p1').1.addBinaryClause (Y.addBinaryClause s nL S p1').2 L nS p2').1.scheduleLiteral L) := by
  have A := CEq.abc h rfl nL S p1 p1'
  have B := CEq.abc A.2 A.1 L nS p2 p2'
  exact ⟨by rw [B.1], B.2.sched L⟩

theorem merge_put (c : Closure) (id : Nat) (G : Gate) (hx : G.indexed = (c.gates[id]!).indexed) (s : Solver)
    (a b : Lit) (hm : MergePre c s a b) :
    ((c.putGate id G hx).mergeLiterals s a b hm).2.2 = (c.mergeLiterals s a b hm).2.2 ∧
    CEq ((c.putGate id G hx).mergeLiterals s a b hm).2.1 (c.mergeLiterals s a b hm).2.1 := by
  unfold mergeLiterals
  dsimp only
  repeat' split
  all_goals first
    | contradiction
    | exact ⟨rfl, CEq.put c id G hx⟩
    | exact CEq.mainMerge (CEq.setRepr (CEq.setRepr (CEq.put c id G hx) _ _ _ _) _ _ _ _) _ _ _ _ _ _ _ _ _

/-! ### Normalized ITE gates -/

/-- The four cases of `normalizeIteLits`. -/
theorem norm_cases (K : Array Lit) (h3 : K.size = 3) :
    ((normalizeIteLits K).1 = K ∧ (normalizeIteLits K).2 = false) ∨
    ((normalizeIteLits K).1 = #[K[0]!, NOT K[1]!, NOT K[2]!] ∧ (normalizeIteLits K).2 = true) ∨
    ((normalizeIteLits K).1 = #[NOT K[0]!, K[2]!, K[1]!] ∧ (normalizeIteLits K).2 = false) ∨
    ((normalizeIteLits K).1 = #[NOT K[0]!, NOT K[2]!, NOT K[1]!] ∧ (normalizeIteLits K).2 = true) := by
  obtain ⟨l⟩ := K
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at h3
  have e0 : (Array.mk [a, b, c])[0]! = a := rfl
  have e1 : (Array.mk [a, b, c])[1]! = b := rfl
  have e2 : (Array.mk [a, b, c])[2]! = c := rfl
  unfold normalizeIteLits
  simp only [e0, e1, e2]
  cases h0 : NEGATED a
  · cases h1 : NEGATED b
    · simp [h1]
    · simp [h1]
  · cases h1 : NEGATED c
    · simp [h1]
    · simp [h1]

theorem arr3 (K : Array Lit) (h3 : K.size = 3) : K = #[K[0]!, K[1]!, K[2]!] := by
  obtain ⟨l⟩ := K
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at h3
  rfl

/-- The clauses of the normalized ITE gate are clauses of the gate. -/
theorem norm_cl {G G' : Gate} (h3 : G.rhs.size = 3)
    (hl : G'.lhs = if (normalizeIteLits G.rhs).2 then NOT G.lhs else G.lhs) (hr : G'.rhs = (normalizeIteLits G.rhs).1) :
    ∀ C ∈ iteCl G', C ∈ iteCl G := by
  unfold iteCl
  rw [hl, hr]
  rcases norm_cases G.rhs h3 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
  · exact fun C hC => hC
  all_goals simp only [ix0, ix1, ix2, NOT_NOT, ↓reduceIte, Bool.false_eq_true]
  all_goals intro C hC; simp only [List.mem_cons, List.not_mem_nil, or_false] at hC ⊢
  all_goals rcases hC with rfl | rfl | rfl | rfl <;> simp

/-- Every literal of `K` is in the normalized literals, up to negation. -/
theorem norm_mem (K : Array Lit) (h3 : K.size = 3) :
    ∀ y ∈ K.toList, y ∈ (normalizeIteLits K).1.toList ∨ NOT y ∈ (normalizeIteLits K).1.toList := by
  intro y hy
  rw [arr3 K h3] at hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases norm_cases K h3 with ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1]
  · left; rw [arr3 K h3]; simp only [List.mem_cons, List.not_mem_nil, or_false]; rcases hy with rfl | rfl | rfl <;> simp
  all_goals rcases hy with rfl | rfl | rfl <;> simp

/-- A literal `x` whose negation is a new literal of the normalized gate is not in it. -/
theorem norm_occ (K : Array Lit) (h3 : K.size = 3) {x : Lit} (hx : NOT x ∈ (normalizeIteLits K).1.toList)
    (hnk : NOT x ∉ K.toList)
    (h0 : K[0]! ≠ x ∨ (K[1]! ≠ x ∧ K[1]! ≠ NOT x ∧ K[2]! ≠ x ∧ K[2]! ≠ NOT x)) :
    x ∉ (normalizeIteLits K).1.toList := by
  have hK := arr3 K h3
  rw [hK] at hnk
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnk
  obtain ⟨n0, n1, n2⟩ := hnk
  rcases norm_cases K h3 with ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1] at hx ⊢
  · rw [hK] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | e
    · exact absurd e n0
    · exact absurd e n1
    · exact absurd e n2
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx ⊢
  · rcases hx with e | e | e
    · exact absurd e n0
    · have ex : x = K[1]! := NOT_inj e
      have ha : K[0]! ≠ x := h0.elim id (fun h => absurd ex.symm h.1)
      exact ⟨fun e' => ha e'.symm, fun e' => NOT_ne _ (e'.symm.trans ex), fun e' => n2 (by rw [e', NOT_NOT])⟩
    · have ex : x = K[2]! := NOT_inj e
      have ha : K[0]! ≠ x := h0.elim id (fun h => absurd ex.symm h.2.2.1)
      exact ⟨fun e' => ha e'.symm, fun e' => n1 (by rw [e', NOT_NOT]), fun e' => NOT_ne _ (e'.symm.trans ex)⟩
  · rcases hx with e | e | e
    · have ex : x = K[0]! := NOT_inj e
      have hb := h0.elim (fun h => absurd ex.symm h) id
      exact ⟨fun e' => NOT_ne _ (e'.symm.trans ex), fun e' => hb.2.2.1 e'.symm, fun e' => hb.1 e'.symm⟩
    · exact absurd e n2
    · exact absurd e n1
  · rcases hx with e | e | e
    · have ex : x = K[0]! := NOT_inj e
      have hb := h0.elim (fun h => absurd ex.symm h) id
      exact ⟨fun e' => NOT_ne _ (e'.symm.trans ex), fun e' => hb.2.2.2 (by rw [e', NOT_NOT]),
        fun e' => hb.2.1 (by rw [e', NOT_NOT])⟩
    · have ex : x = K[2]! := NOT_inj e
      exact ⟨fun e' => n0 (by rw [e', NOT_NOT]), fun e' => NOT_ne _ (e'.symm.trans ex),
        fun e' => n1 (by rw [e', NOT_NOT])⟩
    · have ex : x = K[1]! := NOT_inj e
      exact ⟨fun e' => n0 (by rw [e', NOT_NOT]), fun e' => n2 (by rw [e', NOT_NOT]),
        fun e' => NOT_ne _ (e'.symm.trans ex)⟩

/-! ### The non-shrinking case -/

/-- `find_ite_lits`: the normalized literals, the lookup facts and the statistics. -/
theorem findIte_spec (c : Closure) (s : Solver) (lits : Array Lit) (id : Nat) (ht : TableOK c) :
    (c.findIteLits s lits (some id)).1 = (normalizeIteLits lits).1 ∧
    (c.findIteLits s lits (some id)).2.1 = (normalizeIteLits lits).2 ∧
    FindOK ITE_GATE (normalizeIteLits lits).1 (some id) c
      ((c.findIteLits s lits (some id)).2.2.2.1, (c.findIteLits s lits (some id)).2.2.2.2.1) ∧
    CFr c (c.findIteLits s lits (some id)).2.2.2.2.1 ∧
    ∃ st, (c.findIteLits s lits (some id)).2.2.2.2.2 = { s with stats := st } := by
  unfold findIteLits
  generalize normalizeIteLits lits = p
  obtain ⟨L, ng⟩ := p
  dsimp only
  have hf := findGate_spec c s ITE_GATE (c.hashLits ITE_GATE L) L (some id) ht
  have hc := findGate_cfr c s ITE_GATE (c.hashLits ITE_GATE L) L (some id)
  generalize c.findGate s ITE_GATE (c.hashLits ITE_GATE L) L (some id) = x at hf hc ⊢
  obtain ⟨g, c', s'⟩ := x
  refine ⟨rfl, rfl, hf.1, hc, ?_⟩
  rcases hf.2 with e | e <;> (dsimp only at e; subst e) <;> cases g
  all_goals exact ⟨_, rfl⟩

theorem tab_put {c : Closure} (h : TableOK c) (id : Nat) (g : Gate) (hx : g.indexed = (c.gates[id]!).indexed) :
    TableOK (c.putGate id g hx) := fun p hp h2 => by rw [putGate_size]; exact h p hp h2

/-- The invariant after replacing gate `id` by a valid new ITE gate. -/
theorem wie_ite {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {id : Nat} {c' : Closure}
    (hf : CFr c c') (ht : TableOK c') (hsz : c'.gates.size = c.gates.size) (hg : GF id c c')
    (ho : c'.occurrences = c.occurrences)
    (hn : (c'.gates[id]!).garbage = false → IteNew ex Φ s c c.gates[id]! c'.gates[id]!) : WIE ex Φ s0 c' s := by
  refine wie_gen h hf.repr hf.schedule hf.head hf.scheduled ht hsz (fun j _ hgb => ?_) (fun l j hj => ?_)
    (fun x j hj => Or.inl (by rw [← ho]; exact hj))
  · by_cases e : j = id
    · subst e; exact Or.inr (Or.inr (hn hgb))
    · obtain ⟨g1, g2, g3, g4⟩ := hg.gate j e
      exact Or.inl ⟨by rw [← g4]; exact hgb, g1, g2, g3⟩
  · rw [hsz]; rw [ho] at hj; exact h.occb l j hj

theorem mem3 {K : Array Lit} (h3 : K.size = 3) {x : Lit} (hx : x ∈ K.toList) : x = K[0]! ∨ x = K[1]! ∨ x = K[2]! := by
  rw [arr3 K h3] at hx; simpa using hx

theorem ite_size {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {id : Nat}
    (hid : id < c.gates.size) (hl : (c.gates[id]!).garbage = false) (ht : (c.gates[id]!).tag = ITE_GATE) :
    (c.gates[id]!).rhs.size = 3 := by
  rcases h.shape id hid hl with e | e | ⟨-, e⟩
  · rw [ht] at e; exact absurd e.symm and_ne_ite
  · rw [ht] at e; exact absurd e.symm xor_ne_ite
  · exact e

theorem f2trans {c : Closure} : ∀ {A B C : List Lit}, List.Forall₂ (SameCls c) A B → List.Forall₂ (SameCls c) B C →
    List.Forall₂ (SameCls c) A C
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h1 t1, .cons h2 t2 => .cons (SameCls.trans' h1 h2) (f2trans t1 t2)

theorem fa3 {c : Closure} {x y z x' y' z' : Lit} (h1 : SameCls c x x') (h2 : SameCls c y y') (h3 : SameCls c z z') :
    List.Forall₂ (SameCls c) [x, y, z] [x', y', z'] := .cons h1 (.cons h2 (.cons h3 .nil))

/-- The ITE gate with `src` replaced by `dst` (positionwise). -/
theorem iteNew_pos {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {id : Nat}
    (hid : id < c.gates.size) (hl : (c.gates[id]!).garbage = false) (ht : (c.gates[id]!).tag = ITE_GATE)
    {src dst : Lit} (hex : ex = (IDX src).toNat) (hdst : ActW s dst) (hcl : SameCls c src dst)
    {K : Array Lit} (hK : K.size = 3)
    (hpos : ∀ i < 3, K[i]! = (c.gates[id]!).rhs[i]! ∨ ((c.gates[id]!).rhs[i]! = src ∧ K[i]! = dst))
    (hsem : ∀ β, Φ β → litVal β (c.gates[id]!).lhs = gateOut β ITE_GATE K) (G : Gate)
    (gl : G.lhs = (c.gates[id]!).lhs) (gt : G.tag = ITE_GATE) (gr : G.rhs = K) :
    IteNew ex Φ s c c.gates[id]! G := by
  have h3 := ite_size h hid hl ht
  have hL := h.lits id hid hl
  have act : ∀ i < 3, ActW s K[i]! := fun i hi => by
    rcases hpos i hi with e | ⟨-, e⟩ <;> rw [e]
    · exact hL.2 _ (getElem!_mem (by omega))
    · exact hdst
  have hS : ∀ i < 3, SameCls c (c.gates[id]!).rhs[i]! K[i]! := fun i hi => by
    rcases hpos i hi with e | ⟨e1, e2⟩
    · rw [e]; rfl
    · rw [e1, e2]; exact hcl
  have hSN : ∀ i < 3, SameCls c (NOT (c.gates[id]!).rhs[i]!) (NOT K[i]!) := fun i hi =>
    sameCls_NOT h.rneg (actW_lt (hL.2 _ (getElem!_mem (by omega)))) (actW_lt (act i hi)) (hS i hi)
  have hC := h.itec id hid hl ht
  refine ⟨hl, ht, gt, by rw [gr]; exact hK, fun β hβ => ?_, by rw [gl]; exact hL.1, fun x hx => ?_, ?_, ?_⟩
  · unfold GateSem; rw [gl, gt, gr]; exact hsem β hβ
  · rw [gr] at hx
    rcases mem3 hK hx with e | e | e <;> rw [e]
    · exact act 0 (by omega)
    · exact act 1 (by omega)
    · exact act 2 (by omega)
  · unfold iteCl; rw [gl, gr]
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl
    · obtain ⟨C0, hs, hf⟩ := hC [NOT (c.gates[id]!).rhs[0]!, NOT (c.gates[id]!).rhs[1]!, (c.gates[id]!).lhs]
        (by unfold iteCl; simp)
      exact ⟨C0, hs, f2trans hf (fa3 (hSN 0 (by omega)) (hSN 1 (by omega)) rfl)⟩
    · obtain ⟨C0, hs, hf⟩ := hC [NOT (c.gates[id]!).rhs[0]!, (c.gates[id]!).rhs[1]!, NOT (c.gates[id]!).lhs]
        (by unfold iteCl; simp)
      exact ⟨C0, hs, f2trans hf (fa3 (hSN 0 (by omega)) (hS 1 (by omega)) rfl)⟩
    · obtain ⟨C0, hs, hf⟩ := hC [(c.gates[id]!).rhs[0]!, NOT (c.gates[id]!).rhs[2]!, (c.gates[id]!).lhs]
        (by unfold iteCl; simp)
      exact ⟨C0, hs, f2trans hf (fa3 (hS 0 (by omega)) (hSN 2 (by omega)) rfl)⟩
    · obtain ⟨C0, hs, hf⟩ := hC [(c.gates[id]!).rhs[0]!, (c.gates[id]!).rhs[2]!, NOT (c.gates[id]!).lhs]
        (by unfold iteCl; simp)
      exact ⟨C0, hs, f2trans hf (fa3 (hS 0 (by omega)) (hS 2 (by omega)) rfl)⟩
  · intro x hx ⟨y, hy, e⟩
    rw [gr]
    have hy' : ∃ i < 3, y = (c.gates[id]!).rhs[i]! := by
      rcases mem3 h3 hy with e' | e' | e'
      · exact ⟨0, by omega, e'⟩
      · exact ⟨1, by omega, e'⟩
      · exact ⟨2, by omega, e'⟩
    obtain ⟨i, hi, rfl⟩ := hy'
    rcases hpos i hi with e' | ⟨e1, -⟩
    · exact ⟨K[i]!, getElem!_mem (by omega), by rw [e', e]⟩
    · rw [e1] at e; rw [← e, ← hex] at hx; exact absurd rfl hx

/-- The left-hand side of the normalized ITE gate. -/
theorem nl_sem (β : Nat → Bool) {L : Lit} {K : Array Lit} (hK : K.size = 3) (h : litVal β L = gateOut β ITE_GATE K) :
    litVal β (if (normalizeIteLits K).2 then NOT L else L) = gateOut β ITE_GATE (normalizeIteLits K).1 := by
  have e := (normalizeIteLits_sem β K hK).2.1
  rw [← h] at e
  cases hn : (normalizeIteLits K).2 <;> rw [hn] at e
  · simpa using e
  · simp only [↓reduceIte, litVal_NOT, e]; cases gateOut β ITE_GATE (normalizeIteLits K).1 <;> rfl

/-- The normalized ITE gate. -/
theorem iteNew_norm {ex : Nat} {s0 : Solver} {c : Closure} {t : Solver} (h : WIE ex Φ s0 c t) {id : Nat}
    (hid : id < c.gates.size) (hl : (c.gates[id]!).garbage = false) (ht : (c.gates[id]!).tag = ITE_GATE) (G : Gate)
    (gl : G.lhs = if (normalizeIteLits (c.gates[id]!).rhs).2 then NOT (c.gates[id]!).lhs else (c.gates[id]!).lhs)
    (gt : G.tag = ITE_GATE) (gr : G.rhs = (normalizeIteLits (c.gates[id]!).rhs).1) : IteNew ex Φ t c c.gates[id]! G := by
  have h3 := ite_size h hid hl ht
  have hL := h.lits id hid hl
  have hc := h.inv.inv.core
  refine ⟨hl, ht, gt, by rw [gr]; exact (normalizeIteLits_sem (fun _ => false) _ h3).1, fun β hβ => ?_, ?_,
    fun x hx => ?_, fun C hC => h.itec id hid hl ht C (norm_cl h3 gl gr C hC), fun x _ ⟨y, hy, e⟩ => ?_⟩
  · have hg := (h.ci.gates id hid hl).1 β hβ
    unfold GateSem at hg ⊢
    rw [ht] at hg
    rw [gl, gt, gr]; exact nl_sem β h3 hg
  · rw [gl]; split
    · exact actW_not hc hL.1
    · exact hL.1
  · rw [gr] at hx
    rcases (normalizeIteLits_sem (fun _ => false) _ h3).2.2 x hx with m | m
    · exact hL.2 x m
    · have := actW_not hc (hL.2 _ m); rwa [NOT_NOT] at this
  · rw [gr]
    rcases norm_mem _ h3 y hy with m | m
    · exact ⟨y, m, e⟩
    · exact ⟨NOT y, m, by rw [IDX_NOT, e]⟩

/-- The invariant on a closure that differs only in the garbage gate `id`. -/
theorem wie_garb_eq {ex : Nat} {s0 : Solver} {c c' : Closure} {s : Solver} (h : WIE ex Φ s0 c s) (he : CEq c' c)
    (hsz : c'.gates.size = c.gates.size) (id : Nat) (hg : ∀ j, j ≠ id → c'.gates[j]! = c.gates[j]!)
    (hgid : (c'.gates[id]!).garbage = true) : WIE ex Φ s0 c' s := by
  refine wie_gen h he.repr he.schedule he.head he.scheduled ?_ hsz (fun j _ hgb => ?_) (fun l j hj => ?_)
    (fun x j hj => Or.inl (by rw [← he.occ]; exact hj))
  · intro p hp h2; rw [hsz, he.table]; rw [he.table] at hp h2; exact h.ci.tab p hp h2
  · by_cases e : j = id
    · subst e; rw [hgid] at hgb; cases hgb
    · rw [hg j e] at hgb ⊢; exact Or.inl ⟨hgb, rfl, rfl, rfl⟩
  · rw [hsz]; rw [he.occ] at hj; exact h.occb l j hj

/-- A rewriting step to a closure that differs only in the garbage gate `id`. -/
theorem RS.transfer {ex : Nat} {s0 : Solver} {id : Nat} {c0 F F' : Closure} {t : Solver}
    (h : RS ex Φ s0 id c0 F' t) (he : CEq F F') (hsz : F.gates.size = F'.gates.size)
    (hg : ∀ j, j ≠ id → F.gates[j]! = F'.gates[j]!) (hgid : t.inconsistent = false → (F.gates[id]!).garbage = true)
    (htg : TG id c0 F) : RS ex Φ s0 id c0 F t :=
  ⟨⟨h.wo.1, fun hi => wie_garb_eq (h.wo.2 hi) he hsz id hg (hgid hi)⟩,
    ⟨he.units.trans h.ss.units, he.head.trans h.ss.head, by rw [roots_eq he.repr, he.schedule]; exact h.ss.meas⟩,
    hsz.trans h.sz, by rw [he.repr]; exact h.rsz, fun x y e => by rw [sameCls_eq he.repr]; exact h.cls x y e,
    ⟨fun j hj => by rw [hg j hj]; exact h.gf.gate j hj, fun x j hj => h.gf.occ x j (by rw [← he.occ]; exact hj)⟩,
    htg⟩

/-- Merging, then marking gate `id` as garbage, on a closure with a changed gate `id`. -/
theorem finish_put (c : Closure) (id : Nat) (G : Gate) (hx : G.indexed = (c.gates[id]!).indexed)
    (hid : id < c.gates.size) (s : Solver) (a b : Lit) (hm : MergePre c s a b) :
    ((c.putGate id G hx).mergeLiterals s a b hm).2.2 = (c.mergeLiterals s a b hm).2.2 ∧
    CEq (((c.putGate id G hx).mergeLiterals s a b hm).2.1.finishGate ((c.putGate id G hx).mergeLiterals s a b hm).2.2
        id true) ((c.mergeLiterals s a b hm).2.1.finishGate (c.mergeLiterals s a b hm).2.2 id true) ∧
    (((c.putGate id G hx).mergeLiterals s a b hm).2.1.finishGate ((c.putGate id G hx).mergeLiterals s a b hm).2.2
        id true).gates.size = ((c.mergeLiterals s a b hm).2.1.finishGate (c.mergeLiterals s a b hm).2.2 id true).gates.size ∧
    (∀ j, j ≠ id → (((c.putGate id G hx).mergeLiterals s a b hm).2.1.finishGate
        ((c.putGate id G hx).mergeLiterals s a b hm).2.2 id true).gates[j]! =
      ((c.mergeLiterals s a b hm).2.1.finishGate (c.mergeLiterals s a b hm).2.2 id true).gates[j]!) ∧
    ((c.mergeLiterals s a b hm).2.2.inconsistent = false → ((((c.putGate id G hx).mergeLiterals s a b hm).2.1.finishGate
        ((c.putGate id G hx).mergeLiterals s a b hm).2.2 id true).gates[id]!).garbage = true) := by
  obtain ⟨e1, e2⟩ := merge_put c id G hx s a b hm
  have g1 := merge_gates (c.putGate id G hx) s a b hm
  have g2 := merge_gates c s a b hm
  rw [putGate_gates] at g1
  have hX : id < ((c.putGate id G hx).mergeLiterals s a b hm).2.1.gates.size := by rw [g1, Array.size_set!]; exact hid
  have hne : ∀ j, j ≠ id → ((c.putGate id G hx).mergeLiterals s a b hm).2.1.gates[j]! =
      (c.mergeLiterals s a b hm).2.1.gates[j]! := fun j hj => by
    rw [g1, g2]; exact Array.getElem!_set!_ne _ _ _ _ (Ne.symm hj)
  rw [e1]
  unfold finishGate
  cases hi : (c.mergeLiterals s a b hm).2.2.inconsistent
  · simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
    refine ⟨trivial, ⟨e2.repr, e2.schedule, e2.head, e2.scheduled, e2.units, e2.occ, e2.table, e2.bins⟩, ?_, ?_, ?_⟩
    · rw [markGateGarbage_gates, markGateGarbage_gates, Array.size_set!, Array.size_set!, g1, g2, Array.size_set!]
    · intro j hj
      rw [markGateGarbage_gates, markGateGarbage_gates, Array.getElem!_set!_ne _ _ _ _ (Ne.symm hj),
        Array.getElem!_set!_ne _ _ _ _ (Ne.symm hj)]
      exact hne j hj
    · intro _
      rw [markGateGarbage_gates, Array.getElem!_set!_self _ _ _ hX]
  · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, e2, by rw [g1, g2, Array.size_set!], hne, fun e => by cases e⟩

theorem setGateLits_gate (c : Closure) (id : Nat) (L : Lit) (T : Nat) (R : Array Lit) (hid : id < c.gates.size) :
    (c.setGateLits id L T R).gates[id]! = { c.gates[id]! with lhs := L, tag := T, rhs := R } :=
  gates_put_self c id { c.gates[id]! with lhs := L, tag := T, rhs := R } rfl hid

/-- A match of the normalized ITE gate: the left-hand sides are merged and gate `id` becomes
  garbage (the merge does not read the gate, whose right-hand side is already normalized). -/
theorem keepSomeE {ex : Nat} {s0 : Solver} {C' : Closure} {s' : Solver} (W' : WIE ex Φ s0 C' s') {id : Nat}
    (hidc : id < C'.gates.size) (e_t : (C'.gates[id]!).tag = ITE_GATE) (lits : Array Lit) {A nl : Lit}
    (hA : ActW s' A) (hnl : ActW s' nl) (hsv : SameVal Φ A nl) (hm : MergePre (C'.setGateRhs id lits) s' A nl) :
    RS ex Φ s0 id C' (((C'.setGateRhs id lits).mergeLiterals s' A nl hm).2.1.finishGate ((C'.setGateRhs id lits).mergeLiterals s' A nl hm).2.2 id true)
        ((C'.setGateRhs id lits).mergeLiterals s' A nl hm).2.2 ∧
      (((C'.setGateRhs id lits).mergeLiterals s' A nl hm).2.1.finishGate ((C'.setGateRhs id lits).mergeLiterals s' A nl hm).2.2 id true).occurrences =
        C'.occurrences := by
  have M := (mergeFinE W' id true hA hnl hsv).2 hm
  have FP := finish_put C' id { C'.gates[id]! with rhs := lits } rfl hidc s' A nl hm
  have ms := ((mergeW W' hA hnl hsv).2 hm).2.2.1
  have e1 : ((C'.setGateRhs id lits).mergeLiterals s' A nl hm).2.2 = (C'.mergeLiterals s' A nl hm).2.2 := FP.1
  have M' : RS ex Φ s0 id C' ((C'.mergeLiterals s' A nl hm).2.1.finishGate (C'.mergeLiterals s' A nl hm).2.2 id true)
      ((C'.setGateRhs id lits).mergeLiterals s' A nl hm).2.2 := by rw [e1]; exact M
  have o' : ((C'.mergeLiterals s' A nl hm).2.1.finishGate (C'.mergeLiterals s' A nl hm).2.2 id true).occurrences =
      C'.occurrences := by
    unfold finishGate
    split
    · exact ms.occ
    · exact ms.occ
  exact ⟨RS.transfer M' FP.2.1 FP.2.2.1 FP.2.2.2.1 (fun hi => FP.2.2.2.2 (by rw [← e1]; exact hi))
    (fun e => absurd e_t e), FP.2.1.occ.trans o'⟩

/-- No match of the normalized ITE gate: the gate is indexed again (with the negated left-hand side
  if the normalization negated it) and connected to its new literals. -/
theorem keepNoneE {ex : Nat} {s0 : Solver} {C' : Closure} {s' : Solver} (W' : WIE ex Φ s0 C' s') {id : Nat}
    (hidc : id < C'.gates.size) (e_g : (C'.gates[id]!).garbage = false) (e_t : (C'.gates[id]!).tag = ITE_GATE)
    {L : Lit} (e_l : (C'.gates[id]!).lhs = L) {K : Array Lit} (e_r : (C'.gates[id]!).rhs = K)
    {lits : Array Lit} {neg : Bool} (r1 : lits = (normalizeIteLits K).1) (r2 : neg = (normalizeIteLits K).2)
    (hash : UInt32) (dst cond th el : Lit) :
    RS ex Φ s0 id C' ((((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).setGateHash id hash).indexGate s' id).1.connectNewIteLits id dst cond th el) (((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).setGateHash id hash).indexGate s' id).2 ∧
      ∀ (x : Lit) (j : Nat), j ∈ (((((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).setGateHash id hash).indexGate s' id).1.connectNewIteLits id dst cond th el).occurrences[x.toNat]!).toList →
        j ∈ (C'.occurrences[x.toNat]!).toList ∨
          (j = id ∧ x ∈ lits.toList ∧ x ≠ dst ∧ x ≠ cond ∧ x ≠ th ∧ x ≠ el ∧ (((((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).setGateHash id hash).indexGate s' id).1.connectNewIteLits id dst cond th el).gates[id]!).rhs = lits) := by
  have hc2 : (C'.setGateRhs id lits).gates[id]! = { C'.gates[id]! with rhs := lits } := setGateRhs_gate _ _ _ hidc
  have hz2 : (C'.setGateRhs id lits).gates.size = C'.gates.size := setGateRhs_size _ _ _
  obtain ⟨a1, a2, a3, a4⟩ := removeGate_fields (C'.setGateRhs id lits) id
  have eA : (((C'.setGateRhs id lits).removeGate id).gates[id]!).lhs = L ∧ (((C'.setGateRhs id lits).removeGate id).gates[id]!).tag = ITE_GATE ∧ (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs = lits ∧
      (((C'.setGateRhs id lits).removeGate id).gates[id]!).garbage = false := by
    rw [a2.lhs id, a2.tag id, a2.rhs id, a2.garbage id, hc2]; exact ⟨e_l, e_t, rfl, e_g⟩
  have hidA : id < ((C'.setGateRhs id lits).removeGate id).gates.size := by rw [a2.size, hz2]; exact hidc
  have tA : TableOK ((C'.setGateRhs id lits).removeGate id) := a3 (tab_put W'.ci.tab _ _ _)
  have hB : CFr ((C'.setGateRhs id lits).removeGate id) (if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)) ∧ GF id ((C'.setGateRhs id lits).removeGate id) (if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)) ∧ (if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).gates.size = ((C'.setGateRhs id lits).removeGate id).gates.size ∧
      (if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).occurrences = ((C'.setGateRhs id lits).removeGate id).occurrences ∧ TableOK (if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)) ∧
      ((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).gates[id]!).lhs = (if neg = true then NOT L else L) ∧ ((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).gates[id]!).tag = ITE_GATE ∧
      ((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).gates[id]!).rhs = lits ∧ ((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).gates[id]!).garbage = false := by
    split
    · rename_i hn
      have e := setGateLits_gate ((C'.setGateRhs id lits).removeGate id) id (NOT L) ITE_GATE
        (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs hidA
      refine ⟨CFr.put _ _ _ _, GF.put _ _ _ _, putGate_size _ _ _ _, rfl, tab_put tA _ _ _, ?_, ?_, ?_, ?_⟩
      · rw [e]
      · rw [e]
      · rw [e]; exact eA.2.2.1
      · rw [e]; exact eA.2.2.2
    · exact ⟨CFr.refl _, GF.refl _ _, rfl, rfl, tA, eA.1, eA.2.1, eA.2.2.1, eA.2.2.2⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hB
  have kC := setGateHash_keep (if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)) id hash
  have hidC : id < ((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).setGateHash id hash).gates.size := by rw [kC.size, b3]; exact hidA
  obtain ⟨i1, i2, i3⟩ := indexGate_fields ((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).setGateHash id hash) s' id
  obtain ⟨o1, o2⟩ := indexGate_occ ((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).setGateHash id hash) s' id
  have icf := indexGate_cfr ((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).setGateHash id hash) s' id
  have W'x : WIE ex Φ s0 C' (((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).setGateHash id hash).indexGate s' id).2 := by
    rcases o2 with e | e <;> rw [e]
    · exact W'
    · exact wie_oor W' _
  have cfX : CFr C' (((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).setGateHash id hash).indexGate s' id).1 :=
    CFr.trans (CFr.put _ _ _ _) (CFr.trans (removeGate_cfr _ _) (CFr.trans b1 (CFr.trans (CFr.put _ _ _ _) icf)))
  have szX : (((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).setGateHash id hash).indexGate s' id).1.gates.size = C'.gates.size := by rw [i2.size, kC.size, b3, a2.size, hz2]
  have gfX : GF id C' (((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).setGateHash id hash).indexGate s' id).1 :=
    GF.trans (GF.put _ _ _ _) (GF.trans (GF.keep a2 a4) (GF.trans b2 (GF.trans (GF.put _ _ _ _) (GF.keep i2 o1))))
  have ocX : (((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).setGateHash id hash).indexGate s' id).1.occurrences = C'.occurrences := by rw [o1]; exact b4.trans a4
  have gX : ((((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).setGateHash id hash).indexGate s' id).1.gates[id]!).lhs = (if neg = true then NOT L else L) ∧ ((((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).setGateHash id hash).indexGate s' id).1.gates[id]!).tag = ITE_GATE ∧
      ((((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).setGateHash id hash).indexGate s' id).1.gates[id]!).rhs = lits ∧ ((((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).setGateHash id hash).indexGate s' id).1.gates[id]!).garbage = false := by
    rw [i2.lhs id, i2.tag id, i2.rhs id, i2.garbage id, kC.lhs id, kC.tag id, kC.rhs id, kC.garbage id]
    exact ⟨b6, b7, b8, b9⟩
  have hidX : id < (((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).setGateHash id hash).indexGate s' id).1.gates.size := by rw [szX]; exact hidc
  have WX : WIE ex Φ s0 (((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).setGateHash id hash).indexGate s' id).1 (((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).setGateHash id hash).indexGate s' id).2 :=
    wie_ite W'x cfX (i3 hidC (tab_put b5 _ _ _)) szX gfX ocX (fun _ => iteNew_norm W'x hidc e_g e_t _
      (by rw [gX.1, e_r, e_l, ← r2]) gX.2.1 (by rw [gX.2.2.1, e_r, ← r1]))
  obtain ⟨g3, cf3, gf3, occ3, w3⟩ := connNew_spec (ex := ex) (s0 := s0) (s := (((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).setGateHash id hash).indexGate s' id).2) (c := (((if neg = true then ((C'.setGateRhs id lits).removeGate id).setGateLits id (NOT L) ITE_GATE (((C'.setGateRhs id lits).removeGate id).gates[id]!).rhs else ((C'.setGateRhs id lits).removeGate id)).setGateHash id hash).indexGate s' id).1) id dst cond th el
  refine ⟨RS.of_cfr (w3 WX hidX) (CFr.trans cfX cf3) (by rw [g3]; exact szX) (GF.trans gfX gf3)
    (fun e => absurd e_t e), fun x j hj => ?_⟩
  rcases occ3 x j hj with h' | ⟨e1, e2, e3⟩
  · exact Or.inl (by rw [← ocX]; exact h')
  · rw [gX.2.2.1] at e2
    exact Or.inr ⟨e1, e2, e3.1, e3.2.1, e3.2.2.1, e3.2.2.2, by rw [g3]; exact gX.2.2.1⟩

/-- The non-shrinking case of rewriting an ITE gate: the gate with `dst` is normalized and looked
  up; a match is merged, otherwise the gate is indexed again and connected to its new literals. -/
theorem iteKeepE {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {id : Nat}
    (hid : id < c.gates.size) (hl : (c.gates[id]!).garbage = false) (ht : (c.gates[id]!).tag = ITE_GATE)
    {src dst : Lit} (hex : ex = (IDX src).toNat) (hdst : ActW s dst) (hcl : SameCls c src dst)
    {K : Array Lit} (hK : K.size = 3)
    (hpos : ∀ i < 3, K[i]! = (c.gates[id]!).rhs[i]! ∨ ((c.gates[id]!).rhs[i]! = src ∧ K[i]! = dst))
    (hsem : ∀ β, Φ β → litVal β (c.gates[id]!).lhs = gateOut β ITE_GATE K) (cond th el : Lit) :
    IteKeepPre c s id (c.gates[id]!).lhs K ∧ ∀ hp,
      RS ex Φ s0 id c (c.rewriteIteKeep s id dst (c.gates[id]!).lhs K cond th el hp).1
        (c.rewriteIteKeep s id dst (c.gates[id]!).lhs K cond th el hp).2 ∧
      ∀ (x : Lit) (j : Nat),
        j ∈ ((c.rewriteIteKeep s id dst (c.gates[id]!).lhs K cond th el hp).1.occurrences[x.toNat]!).toList →
        j ∈ (c.occurrences[x.toNat]!).toList ∨
          (j = id ∧ x ∈ (normalizeIteLits K).1.toList ∧ x ≠ dst ∧ x ≠ cond ∧ x ≠ th ∧ x ≠ el ∧
            ((c.rewriteIteKeep s id dst (c.gates[id]!).lhs K cond th el hp).1.gates[id]!).rhs =
              (normalizeIteLits K).1) := by
  have hc := h.inv.inv.core
  have hG1 := iteNew_pos h hid hl ht hex hdst hcl hK hpos hsem
    { c.gates[id]! with lhs := (c.gates[id]!).lhs, tag := ITE_GATE, rhs := K } rfl rfl rfl
  have eg1 : (c.setGateLits id (c.gates[id]!).lhs ITE_GATE K).gates[id]! =
      { c.gates[id]! with lhs := (c.gates[id]!).lhs, tag := ITE_GATE, rhs := K } :=
    gates_put_self c id { c.gates[id]! with lhs := (c.gates[id]!).lhs, tag := ITE_GATE, rhs := K } rfl hid
  have W1 : WIE ex Φ s0 (c.setGateLits id (c.gates[id]!).lhs ITE_GATE K) s :=
    wie_ite h (CFr.put _ _ _ _) (tab_put h.ci.tab _ _ _) (putGate_size _ _ _ _) (GF.put _ _ _ _) rfl
      (fun _ => by rw [eg1]; exact hG1)
  have hid1 : id < (c.setGateLits id (c.gates[id]!).lhs ITE_GATE K).gates.size := by
    rw [show (c.setGateLits id (c.gates[id]!).lhs ITE_GATE K).gates.size = c.gates.size from
      putGate_size _ _ _ _]; exact hid
  obtain ⟨r1, r2, ⟨f1, f2, f3, f4, f5⟩, cf, st, est⟩ :=
    findIte_spec (c.setGateLits id (c.gates[id]!).lhs ITE_GATE K) s K id W1.ci.tab
  have W' : WIE ex Φ s0 ((c.setGateLits id (c.gates[id]!).lhs ITE_GATE K).findIteLits s K (some id)).2.2.2.2.1 ((c.setGateLits id (c.gates[id]!).lhs ITE_GATE K).findIteLits s K (some id)).2.2.2.2.2 := by rw [est]; exact wie_cfr (wie_stats W1 st) cf f3 f2 f4
  have e_l : (((c.setGateLits id (c.gates[id]!).lhs ITE_GATE K).findIteLits s K (some id)).2.2.2.2.1.gates[id]!).lhs = (c.gates[id]!).lhs := (f2.lhs id).trans (by rw [eg1])
  have e_t : (((c.setGateLits id (c.gates[id]!).lhs ITE_GATE K).findIteLits s K (some id)).2.2.2.2.1.gates[id]!).tag = ITE_GATE := (f2.tag id).trans (by rw [eg1])
  have e_r : (((c.setGateLits id (c.gates[id]!).lhs ITE_GATE K).findIteLits s K (some id)).2.2.2.2.1.gates[id]!).rhs = K := (f2.rhs id).trans (by rw [eg1])
  have e_g : (((c.setGateLits id (c.gates[id]!).lhs ITE_GATE K).findIteLits s K (some id)).2.2.2.2.1.gates[id]!).garbage = false := (f2.garbage id).trans (by rw [eg1]; exact hl)
  have hidc : id < ((c.setGateLits id (c.gates[id]!).lhs ITE_GATE K).findIteLits s K (some id)).2.2.2.2.1.gates.size := by rw [f2.size]; exact hid1
  have RS1 : RS ex Φ s0 id c ((c.setGateLits id (c.gates[id]!).lhs ITE_GATE K).findIteLits s K (some id)).2.2.2.2.1 ((c.setGateLits id (c.gates[id]!).lhs ITE_GATE K).findIteLits s K (some id)).2.2.2.2.2 :=
    RS.of_cfr W' (CFr.trans (CFr.put _ _ _ _) cf) (by rw [f2.size]; exact putGate_size _ _ _ _)
      (GF.trans (GF.put _ _ _ _) (GF.keep f2 f4)) (fun e => absurd ht e)
  have hnl : ActW ((c.setGateLits id (c.gates[id]!).lhs ITE_GATE K).findIteLits s K (some id)).2.2.2.2.2 (if ((c.setGateLits id (c.gates[id]!).lhs ITE_GATE K).findIteLits s K (some id)).2.1 then NOT (c.gates[id]!).lhs else (c.gates[id]!).lhs) := by
    have := (W'.lits id hidc e_g).1
    rw [e_l] at this
    split
    · exact actW_not W'.inv.inv.core this
    · exact this
  have hA : ∀ hid', ((c.setGateLits id (c.gates[id]!).lhs ITE_GATE K).findIteLits s K (some id)).2.2.2.1 = some hid' →
      ActW ((c.setGateLits id (c.gates[id]!).lhs ITE_GATE K).findIteLits s K (some id)).2.2.2.2.2 (((c.setGateLits id (c.gates[id]!).lhs ITE_GATE K).findIteLits s K (some id)).2.2.2.2.1.setGateRhs id ((c.setGateLits id (c.gates[id]!).lhs ITE_GATE K).findIteLits s K (some id)).1).gates[hid']!.lhs ∧
      SameVal Φ (((c.setGateLits id (c.gates[id]!).lhs ITE_GATE K).findIteLits s K (some id)).2.2.2.2.1.setGateRhs id ((c.setGateLits id (c.gates[id]!).lhs ITE_GATE K).findIteLits s K (some id)).1).gates[hid']!.lhs (if ((c.setGateLits id (c.gates[id]!).lhs ITE_GATE K).findIteLits s K (some id)).2.1 then NOT (c.gates[id]!).lhs else (c.gates[id]!).lhs) := by
    intro hid' hh
    obtain ⟨k1, k2, k3, k4, k5⟩ := f5 hid' hh
    have hne : id ≠ hid' := fun e => k5 (by rw [e])
    have eA : (((c.setGateLits id (c.gates[id]!).lhs ITE_GATE K).findIteLits s K (some id)).2.2.2.2.1.setGateRhs id ((c.setGateLits id (c.gates[id]!).lhs ITE_GATE K).findIteLits s K (some id)).1).gates[hid']! = ((c.setGateLits id (c.gates[id]!).lhs ITE_GATE K).findIteLits s K (some id)).2.2.2.2.1.gates[hid']! := gates_put_ne _ _ _ _ _ hne
    rw [eA]
    refine ⟨(W'.lits hid' k1 k2).1, fun β hβ => ?_⟩
    have hg := (W'.ci.gates hid' k1 k2).1 β hβ
    unfold GateSem at hg
    rw [k3, k4] at hg
    rw [hg, r2]; exact (nl_sem β hK (hsem β hβ)).symm
  have occ0 : ∀ (x : Lit), ((c.setGateLits id (c.gates[id]!).lhs ITE_GATE K).findIteLits s K (some id)).2.2.2.2.1.occurrences[x.toNat]! = c.occurrences[x.toNat]! := fun x => by rw [f4]; rfl
  refine ⟨fun hid' hh => (mergeW W' (hA hid' hh).1 hnl (hA hid' hh).2).1, fun hp => ?_⟩
  unfold rewriteIteKeep
  dsimp only
  split
  · rename_i hid' hh
    obtain ⟨A1, A2⟩ := keepSomeE W' hidc e_t _ (hA hid' hh).1 hnl (hA hid' hh).2 (hp hid' hh)
    exact ⟨RS.trans RS1 A1, fun x j hj => Or.inl (by rw [← occ0 x, ← A2]; exact hj)⟩
  · obtain ⟨A1, A2⟩ := keepNoneE W' hidc e_g e_t e_l e_r r1 r2 _ dst cond th el
    exact ⟨RS.trans RS1 A1, fun x j hj => (A2 x j hj).elim (fun h' => Or.inl (by rw [← occ0 x]; exact h'))
      (fun ⟨a, b, c1, c2, c3, c4, c5⟩ => Or.inr ⟨a, by rw [r1] at b; exact b, c1, c2, c3, c4,
        by rw [← r1]; exact c5⟩)⟩

/-- The shrunken gate is a valid new gate, and for an AND gate its binary clauses are not
  falsified on closures with the old ITE gate. -/
theorem shrinkPre {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {id : Nat}
    (hid : id < c.gates.size) (hl : (c.gates[id]!).garbage = false) (htag : (c.gates[id]!).tag = ITE_GATE) {src dst : Lit}
    (hdv : dst.toNat < 2 * s.vars.toNat) (hcl : SameCls c src dst) (hcont : src ∈ (c.gates[id]!).rhs.toList)
    {nl : Lit} {R : Array Lit} {T : Nat} (hT : T = AND_GATE ∨ T = XOR_GATE)
    (hsem : ∀ β, Φ β → litVal β nl = gateOut β T #[R[0]!, R[1]!]) (hlhs : nl = (c.gates[id]!).lhs ∨ nl = NOT (c.gates[id]!).lhs)
    (hr : ∀ i < 2, ∃ y ∈ (c.gates[id]!).rhs.toList, R[i]! = y ∨ R[i]! = NOT y) (hx : T = XOR_GATE → IDX R[0]! ≠ IDX R[1]!)
    (hh : T = AND_GATE → ∀ V : Lit → Option Bool, (∀ x, V (NOT x) = nt (V x)) →
      IteUP (V (c.gates[id]!).lhs) (V (c.gates[id]!).rhs[0]!) (V (c.gates[id]!).rhs[1]!) (V (c.gates[id]!).rhs[2]!) → V src = V dst → HNF V nl R) :
    GNew Φ s (shrinkGate c.gates[id]! nl R T) ∧
    (T = AND_GATE → ∀ t, WIE ex Φ s0 c t → ∀ x, (x = (shrinkLits nl R T).2.1 ∨ x = (shrinkLits nl R T).2.2) →
        ¬ (vFalse (t.value (NOT (shrinkLits nl R T).1)) = true ∧ vFalse (t.value x) = true)) := by
  have hc := h.inv.inv.core
  have hL := h.lits id hid hl
  have actR : ∀ i < 2, ActW s R[i]! := fun i hi => by
    obtain ⟨y, hy, e⟩ := hr i hi
    rcases e with e | e <;> rw [e]
    · exact hL.2 y hy
    · exact actW_not hc (hL.2 y hy)
  have F := shrinkLits_facts nl R T
  refine ⟨⟨fun β hβ => ?_, ?_, fun x hx' => ?_, hT, fun hX => ?_⟩, fun hand t ht' x hx' ⟨f1, f2⟩ => ?_⟩
  · show litVal β (shrinkLits nl R T).1 = gateOut β T #[(shrinkLits nl R T).2.1, (shrinkLits nl R T).2.2]
    exact shrinkLits_sem β nl R T hT (hsem β hβ)
  · show ActW s (shrinkLits nl R T).1
    have hn : ActW s nl := by
      rcases hlhs with e | e <;> rw [e]
      · exact hL.1
      · exact actW_not hc hL.1
    rcases F.1 with e | e <;> rw [e]
    · exact hn
    · exact actW_not hc hn
  · have hx2 : x = (shrinkLits nl R T).2.1 ∨ x = (shrinkLits nl R T).2.2 := by
      have : x ∈ [(shrinkLits nl R T).2.1, (shrinkLits nl R T).2.2] := hx'
      simpa using this
    obtain ⟨z, hz, e⟩ := F.2.2.1 x hx2
    have az : ActW s z := by
      rcases hz with e' | e' <;> rw [e']
      · exact actR 0 (by omega)
      · exact actR 1 (by omega)
    rcases e with e | e <;> rw [e]
    · exact az
    · exact actW_not hc az
  · show [(shrinkLits nl R T).2.1, (shrinkLits nl R T).2.2].Nodup
    have := F.2.2.2 (hx hX)
    simp [this]
  · obtain ⟨e1, ea, eb⟩ := F.2.1 hand
    have vsrc : t.ValidLit src := ((ht'.lits id hid hl).2 src hcont).1
    have vdst : t.ValidLit dst := by
      unfold ValidLit; rw [IDX_toNat]; have e1 := ht'.ci.rsize; have e2 := h.ci.rsize; omega
    have HN := hh hand (fun y => ov (t.value y)) (fun y => ov_not ht'.inv.inv.core y) (ite_up ht' hid hl htag)
      (congrArg ov (val_cls ht' vsrc vdst hcl))
    rw [e1] at f1
    have i : x = R[0]! ∨ x = R[1]! := by
      rcases hx' with e | e <;> rw [e]
      · exact ea
      · exact eb
    rcases i with e | e <;> rw [e] at f2
    · exact HN 0 (by omega) ⟨ov_of_vFalse f1, ov_of_vFalse f2⟩
    · exact HN 1 (by omega) ⟨ov_of_vFalse f1, ov_of_vFalse f2⟩

/-! ### Rewriting ITE gates -/

/-- `rewrite_ite_gate`. -/
theorem rewriteIteE {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {id : Nat}
    (hid : id < c.gates.size) (ht : (c.gates[id]!).garbage = false → (c.gates[id]!).tag = ITE_GATE) {dst src : Lit}
    (hex : ex = (IDX src).toNat) (hsv : SameVal Φ src dst) (hdv : dst.toNat < 2 * s.vars.toNat)
    (hcl : SameCls c src dst) :
    RewriteItePre c s id dst src ∧ ∀ hp, RS ex Φ s0 id c (c.rewriteIteGate s id dst src hp).1
      (c.rewriteIteGate s id dst src hp).2 ∧
      (OccP (NOT src) src c → OccP (NOT src) src (c.rewriteIteGate s id dst src hp).1) := by
  by_cases hg : (c.gates[id]!).garbage = true
  · refine ⟨fun h1 => absurd hg h1, fun hp => ?_⟩
    unfold rewriteIteGate
    simp only [hg, ↓reduceDIte]
    exact ⟨RS.refl h, fun o => o⟩
  have hl : (c.gates[id]!).garbage = false := by simpa using hg
  have htag := ht hl
  by_cases hcn : (!gateContains c.gates[id]! src) = true
  · refine ⟨fun _ h2 => absurd hcn h2, fun hp => ?_⟩
    unfold rewriteIteGate
    simp only [hg, hcn, ↓reduceDIte]
    exact ⟨RS.refl h, fun o => o⟩
  have hc := h.inv.inv.core
  have hcont := mem_of_contains hcn
  have h3 := ite_size h hid hl htag
  have hL := h.lits id hid hl
  have hdst : ActW s dst := actW_dst h (hL.2 src hcont) hdv hcl
  have IC := iteCases c.gates[id]! dst src h3 hcont
  have SEM := fun β (hβ : Φ β) => iteRewriteCases_sem β c.gates[id]! dst src h3 ((h.ci.gates id hid hl).1 β hβ) htag
    hcont (hsv β hβ)
  have hnin : OccP (NOT src) src c → id ∉ (c.occurrences[(NOT src).toNat]!).toList :=
    fun hO hm => (hO id hm hid hl htag).2 hcont
  have MG := fun other (hm : (iteRewriteCases c.gates[id]! dst src).2.2.2.2.2 = some other) =>
    mergeFinE h id (iteRewriteCases c.gates[id]! dst src).2.2.2.1 hL.1 (hL.2 other (IC.1 other hm)) (fun β hβ => (SEM β hβ).1 other hm)
  have SP := fun (hm : (iteRewriteCases c.gates[id]! dst src).2.2.2.2.2 = none) (hs : (iteRewriteCases c.gates[id]! dst src).2.2.2.2.1 = true) =>
    shrinkPre h hid hl htag hdv hcl hcont (cases_tag c.gates[id]! dst src)
      (fun β hβ => ((SEM β hβ).2.1 hm hs).2.2) (IC.2.1 hm hs).1 (IC.2.1 hm hs).2.1 (IC.2.1 hm hs).2.2.1
      (IC.2.1 hm hs).2.2.2
  have SH := fun (hm : (iteRewriteCases c.gates[id]! dst src).2.2.2.2.2 = none) (hs : (iteRewriteCases c.gates[id]! dst src).2.2.2.2.1 = true) =>
    iteShrinkE h hid hl (cases_tag c.gates[id]! dst src) (SP hm hs).1 (SP hm hs).2 dst (c.gates[id]!).rhs[0]! (c.gates[id]!).rhs[1]!
      (c.gates[id]!).rhs[2]!
  have KF : ∀ (hm : (iteRewriteCases c.gates[id]! dst src).2.2.2.2.2 = none) (hs : ¬ (iteRewriteCases c.gates[id]! dst src).2.2.2.2.1 = true), (iteRewriteCases c.gates[id]! dst src).2.2.2.2.1 = false :=
    fun _ hs => by simpa using hs
  have KE := fun (hm : (iteRewriteCases c.gates[id]! dst src).2.2.2.2.2 = none) (hs : ¬ (iteRewriteCases c.gates[id]! dst src).2.2.2.2.1 = true) =>
    iteKeepE h hid hl htag hex hdst hcl (IC.2.2 hm (KF hm hs)).1 (IC.2.2 hm (KF hm hs)).2.1
      (fun β hβ => ((SEM β hβ).2.2 hm (KF hm hs)).2.2) (c.gates[id]!).rhs[0]! (c.gates[id]!).rhs[1]! (c.gates[id]!).rhs[2]!
  refine ⟨fun _ _ => ⟨fun other hm => (MG other hm).1, fun hm hs => (SH hm hs).1, fun hm hs => (KE hm hs).1⟩,
    fun hp => ?_⟩
  unfold rewriteIteGate
  have hcn' : (!gateContains c.gates[id]! src) = false := Bool.eq_false_iff.mpr hcn
  simp only [hl, hcn', Bool.false_eq_true, ↓reduceDIte]
  split
  · rename_i other hm
    have R := (MG other hm).2 ((hp hg hcn).1 other hm)
    have ms := ((mergeW h hL.1 (hL.2 other (IC.1 other hm)) (fun β hβ => (SEM β hβ).1 other hm)).2
      ((hp hg hcn).1 other hm)).2.2.1
    have eF : ((c.mergeLiterals s (c.gates[id]!).lhs other ((hp hg hcn).1 other hm)).2.1.finishGate
        (c.mergeLiterals s (c.gates[id]!).lhs other ((hp hg hcn).1 other hm)).2.2 id (iteRewriteCases c.gates[id]! dst src).2.2.2.1).occurrences =
        c.occurrences := by
      unfold finishGate
      split
      · exact ms.occ
      · exact ms.occ
    refine ⟨R, fun hO => OccP.step hO R.gf R.sz (fun _ _ hmem => absurd ?_ (hnin hO))⟩
    rw [eF] at hmem; exact hmem
  · rename_i hm
    split
    · rename_i hs
      have S := (SH hm hs).2 ((hp hg hcn).2.1 hm hs)
      have hT := cases_tag c.gates[id]! dst src
      have hx1 : ((c.iteShrinkSet id (iteRewriteCases c.gates[id]! dst src).1 (iteRewriteCases c.gates[id]! dst src).2.1 (iteRewriteCases c.gates[id]! dst src).2.2.1).1.gates[id]!).tag = (iteRewriteCases c.gates[id]! dst src).2.2.1 :=
        congrArg Gate.tag (gates_put_self c id (shrinkGate c.gates[id]! (iteRewriteCases c.gates[id]! dst src).1 (iteRewriteCases c.gates[id]! dst src).2.1 (iteRewriteCases c.gates[id]! dst src).2.2.1) rfl hid)
      have hTn : (iteRewriteCases c.gates[id]! dst src).2.2.1 ≠ ITE_GATE := by
        rcases hT with e | e <;> rw [e]
        · exact and_ne_ite
        · exact xor_ne_ite
      have RS0 := RS.pre_c (CFr.put c id (shrinkGate c.gates[id]! (iteRewriteCases c.gates[id]! dst src).1 (iteRewriteCases c.gates[id]! dst src).2.1 (iteRewriteCases c.gates[id]! dst src).2.2.1) rfl)
        (putGate_size c id (shrinkGate c.gates[id]! (iteRewriteCases c.gates[id]! dst src).1 (iteRewriteCases c.gates[id]! dst src).2.1 (iteRewriteCases c.gates[id]! dst src).2.2.1) rfl)
        (GF.put c id (shrinkGate c.gates[id]! (iteRewriteCases c.gates[id]! dst src).1 (iteRewriteCases c.gates[id]! dst src).2.1 (iteRewriteCases c.gates[id]! dst src).2.2.1) rfl) (fun e => absurd htag e) S
      exact ⟨RS0, fun hO => OccP.step hO RS0.gf RS0.sz (fun _ htg _ => absurd htg (S.tg (by rw [hx1]; exact hTn)))⟩
    · rename_i hs
      have KP := (KE hm hs).2 ((hp hg hcn).2.2 hm hs)
      refine ⟨KP.1, fun hO => OccP.step hO KP.1.gf KP.1.sz (fun _ _ hmem => ?_)⟩
      rcases KP.2 (NOT src) id hmem with h' | ⟨-, b, c1, c2, c3, c4, c5⟩
      · exact absurd h' (hnin hO)
      · obtain ⟨hK, hpos, K3⟩ := IC.2.2 hm (KF hm hs)
        have hnk : NOT src ∉ (iteRewriteCases c.gates[id]! dst src).2.1.toList := by
          intro hmK
          have hi : ∃ i < 3, NOT src = (iteRewriteCases c.gates[id]! dst src).2.1[i]! := by
            rcases mem3 hK hmK with e | e | e
            · exact ⟨0, by omega, e⟩
            · exact ⟨1, by omega, e⟩
            · exact ⟨2, by omega, e⟩
          obtain ⟨i, hi, e⟩ := hi
          rcases hpos i hi with e' | ⟨-, e'⟩
          · rw [e'] at e
            have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
            rcases this with rfl | rfl | rfl
            · exact c2 e
            · exact c3 e
            · exact c4 e
          · rw [e'] at e; exact c1 e
        rw [c5]
        exact ⟨b, norm_occ _ hK b hnk K3⟩


/-! ### Rewriting the gates of a literal -/

/-- `rewrite_gate`. -/
theorem rewriteGateE {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {id : Nat}
    (hid : id < c.gates.size) {dst src : Lit} (hex : ex = (IDX src).toNat) (hsv : SameVal Φ src dst)
    (hdv : dst.toNat < 2 * s.vars.toNat) (hcl : SameCls c src dst) :
    RewriteGatePre c s id dst src ∧ ∀ hp, RS ex Φ s0 id c (c.rewriteGate s id dst src hp).2.1
      (c.rewriteGate s id dst src hp).2.2 ∧
      (OccP (NOT src) src c → OccP (NOT src) src (c.rewriteGate s id dst src hp).2.1) := by
  have hite : ¬ ((c.gates[id]!).tag == AND_GATE) = true → ¬ ((c.gates[id]!).tag == XOR_GATE) = true →
      (c.gates[id]!).garbage = false → (c.gates[id]!).tag = ITE_GATE := by
    intro h1 h2 hl
    rcases h.shape id hid hl with e | e | ⟨e, -⟩
    · exact absurd (by rw [e]; rfl) h1
    · exact absurd (by rw [e]; rfl) h2
    · exact e
  have key : ∀ (c' : Closure) (s' : Solver), RS ex Φ s0 id c c' s' → (c.gates[id]!).tag ≠ ITE_GATE →
      OccP (NOT src) src c → OccP (NOT src) src c' :=
    fun c' s' R hn hP => OccP.step hP R.gf R.sz (fun _ e => absurd e (R.tg hn))
  refine ⟨⟨fun h1 => (rewriteAndE h hid (by simpa using h1) hsv hdv hcl).1,
    fun _ h2 => (rewriteXorE h hid (fun _ => by simpa using h2) hsv hdv hcl).1,
    fun h1 h2 => (rewriteIteE h hid (hite h1 h2) hex hsv hdv hcl).1⟩, fun hp => ?_⟩
  unfold rewriteGate
  dsimp only
  split
  · rename_i h1
    have ht : (c.gates[id]!).tag = AND_GATE := by simpa using h1
    have R := (rewriteAndE h hid ht hsv hdv hcl).2 (hp.1 h1)
    exact ⟨R, key _ _ R (by rw [ht]; exact and_ne_ite)⟩
  split
  · rename_i h1 h2
    have ht : (c.gates[id]!).tag = XOR_GATE := by simpa using h2
    have R := (rewriteXorE h hid (fun _ => ht) hsv hdv hcl).2 (hp.2.1 h1 h2)
    exact ⟨R, key _ _ R (by rw [ht]; exact xor_ne_ite)⟩
  · rename_i h1 h2
    exact (rewriteIteE h hid (hite h1 h2) hex hsv hdv hcl).2 (hp.2.2 h1 h2)

/-- A rewriting of several gates from `c` to `(c', s')`. -/
structure LS (ex : Nat) (Φ : (Nat → Bool) → Prop) (s0 : Solver) (c c' : Closure) (s' : Solver) : Prop where
  wo : WOE ex Φ s0 c' s'
  ss : SStep c c'
  sz : c'.gates.size = c.gates.size
  rsz : c'.repr.size = c.repr.size
  cls : ∀ x y, SameCls c x y → SameCls c' x y

theorem LS.refl {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) : LS ex Φ s0 c c s :=
  ⟨⟨fun e => (by rw [h.inc] at e; cases e), fun _ => h⟩, SStep.refl c, rfl, rfl, fun _ _ e => e⟩

theorem LS.rs {ex : Nat} {s0 : Solver} {id : Nat} {c c1 c2 : Closure} {s1 s2 : Solver} (h1 : LS ex Φ s0 c c1 s1)
    (h2 : RS ex Φ s0 id c1 c2 s2) : LS ex Φ s0 c c2 s2 :=
  ⟨h2.wo, SStep.trans h1.ss h2.ss, h2.sz.trans h1.sz, h2.rsz.trans h1.rsz, fun x y e => h2.cls x y (h1.cls x y e)⟩

theorem LS.cfr {ex : Nat} {s0 : Solver} {c c1 c2 : Closure} {s1 : Solver} (h1 : LS ex Φ s0 c c1 s1)
    (hw : WIE ex Φ s0 c2 s1) (hf : CFr c1 c2) (hsz : c2.gates.size = c1.gates.size) : LS ex Φ s0 c c2 s1 :=
  ⟨⟨fun e => (by rw [hw.inc] at e; cases e), fun _ => hw⟩, SStep.trans h1.ss hf.sstep, hsz.trans h1.sz,
    by rw [hf.repr]; exact h1.rsz, fun x y e => by rw [sameCls_eq hf.repr]; exact h1.cls x y e⟩

theorem lt_of_rsz {ex : Nat} {s0 : Solver} {c c' : Closure} {s s' : Solver} (h : WIE ex Φ s0 c s)
    (h' : WIE ex Φ s0 c' s') (hr : c'.repr.size = c.repr.size) {x : Lit} (hx : x.toNat < 2 * s.vars.toNat) :
    x.toNat < 2 * s'.vars.toNat := by
  have e1 := h.ci.rsize; have e2 := h'.ci.rsize; omega

theorem toNat_ne {a b : Lit} (h : a ≠ b) : a.toNat ≠ b.toNat := fun e => h (UInt32.toNat_inj.mp e)

/-- The gate loop of `rewrite_gates`. -/
theorem rgLoop_spec {ex : Nat} {s0 : Solver} (occs : Array Nat) {dst src : Lit} (hex : ex = (IDX src).toNat)
    (hsv : SameVal Φ src dst) (hnd : dst ≠ NOT src) (cS : Closure) (sS : Solver) (hwS : WIE ex Φ s0 cS sS)
    (hdv : dst.toNat < 2 * sS.vars.toNat) (hocc : ∀ j ∈ occs.toList, j < cS.gates.size) (hcl : SameCls cS src dst)
    (i : Nat) (c : Closure) (s : Solver) (L : LS ex Φ s0 cS c s) (hi : s.inconsistent = false)
    (hP : OccP (NOT src) src cS → OccP (NOT src) src c) :
    RgPre occs dst src i c s ∧ ∀ hp, LS ex Φ s0 cS (rgLoop occs dst src i c s hp).2.1 (rgLoop occs dst src i c s hp).2.2 ∧
      (rgLoop occs dst src i c s hp).1 = !(rgLoop occs dst src i c s hp).2.2.inconsistent ∧
      (OccP (NOT src) src cS → OccP (NOT src) src (rgLoop occs dst src i c s hp).2.1) := by
  have hw : WIE ex Φ s0 c s := L.wo.2 hi
  have hdv' : dst.toNat < 2 * s.vars.toNat := lt_of_rsz hwS hw L.rsz hdv
  have hcl' := L.cls src dst hcl
  by_cases hlt : i < occs.size
  · have hmem : occs[i]! ∈ occs.toList := by
      rw [getElem!_pos occs i hlt]; exact Array.getElem_mem_toList hlt
    have hid : occs[i]! < c.gates.size := by rw [L.sz]; exact hocc _ hmem
    obtain ⟨pre, post⟩ := rewriteGateE hw hid hex hsv hdv' hcl'
    -- the step to the next index
    have nxt : ∀ hp, ¬ (!(c.rewriteGate s occs[i]! dst src hp).1) = true →
        LS ex Φ s0 cS ((c.rewriteGate s occs[i]! dst src hp).2.1.rgConnect occs[i]! dst)
          (c.rewriteGate s occs[i]! dst src hp).2.2 ∧
        (c.rewriteGate s occs[i]! dst src hp).2.2.inconsistent = false ∧
        (OccP (NOT src) src cS → OccP (NOT src) src ((c.rewriteGate s occs[i]! dst src hp).2.1.rgConnect occs[i]! dst)) := by
      intro hp hok
      obtain ⟨R, RP⟩ := post hp
      have hi1 : (c.rewriteGate s occs[i]! dst src hp).2.2.inconsistent = false := by
        have e : (c.rewriteGate s occs[i]! dst src hp).1 = !(c.rewriteGate s occs[i]! dst src hp).2.2.inconsistent := rfl
        revert hok; rw [e]; cases (c.rewriteGate s occs[i]! dst src hp).2.2.inconsistent <;> simp
      have L1 := LS.rs L R
      have w1 := R.wo.2 hi1
      have hid1 : occs[i]! < (c.rewriteGate s occs[i]! dst src hp).2.1.gates.size := by rw [R.sz]; exact hid
      generalize (c.rewriteGate s occs[i]! dst src hp).2.2 = t at L1 w1 hi1 ⊢
      generalize (c.rewriteGate s occs[i]! dst src hp).2.1 = c1 at L1 w1 hid1 RP ⊢
      unfold rgConnect
      dsimp only
      split
      · rename_i hc
        have hd : dst ∈ (c1.gates[occs[i]!]!).rhs.toList := by
          have : gateContains c1.gates[occs[i]!]! dst = true := by simp at hc; exact hc.2
          unfold gateContains at this; simpa using this
        exact ⟨LS.cfr L1 (wie_conn w1 dst occs[i]! hid1 (fun _ _ _ => ⟨dst, hd, rfl⟩)) (cfr_conn _ _ _) rfl, hi1,
          fun hS => OccP.conn (RP (hP hS)) dst occs[i]! (toNat_ne (Ne.symm hnd))⟩
      · exact ⟨L1, hi1, fun hS => RP (hP hS)⟩
    refine ⟨(RgPre.eq_1 _ _ _ _ _ _).mpr fun _ => ⟨pre, fun hp hok => ?_⟩, fun hp => ?_⟩
    · obtain ⟨L2, hi2, hP2⟩ := nxt hp hok
      exact (rgLoop_spec occs hex hsv hnd cS sS hwS hdv hocc hcl (i + 1) _ _ L2 hi2 hP2).1
    · rw [rgLoop]
      simp only [hlt, ↓reduceDIte]
      split
      · rename_i hok
        obtain ⟨R, RP⟩ := post pre
        refine ⟨LS.rs L R, ?_, fun hS => RP (hP hS)⟩
        have e : (c.rewriteGate s occs[i]! dst src pre).1 =
          !(c.rewriteGate s occs[i]! dst src pre).2.2.inconsistent := rfl
        revert hok; rw [e]; cases (c.rewriteGate s occs[i]! dst src pre).2.2.inconsistent <;> simp
      · rename_i hok
        obtain ⟨L2, hi2, hP2⟩ := nxt _ hok
        exact (rgLoop_spec occs hex hsv hnd cS sS hwS hdv hocc hcl (i + 1) _ _ L2 hi2 hP2).2 _
  · refine ⟨(RgPre.eq_1 _ _ _ _ _ _).mpr fun h' => absurd h' hlt, fun hp => ?_⟩
    rw [rgLoop]
    simp only [hlt, ↓reduceDIte]
    exact ⟨L, by rw [hi]; rfl, hP⟩
termination_by occs.size - i

/-- `rewrite_gates`. -/
theorem rewriteGates_spec {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {dst src : Lit}
    (hex : ex = (IDX src).toNat) (hsv : SameVal Φ src dst) (hnd : dst ≠ NOT src) (hdv : dst.toNat < 2 * s.vars.toNat)
    (hcl : SameCls c src dst) :
    c.RewriteGatesPre s dst src ∧ ∀ hp, LS ex Φ s0 c (c.rewriteGates s dst src hp).2.1 (c.rewriteGates s dst src hp).2.2 ∧
      (c.rewriteGates s dst src hp).1 = !(c.rewriteGates s dst src hp).2.2.inconsistent ∧
      (OccP (NOT src) src c → OccP (NOT src) src (c.rewriteGates s dst src hp).2.1) ∧
      ((c.rewriteGates s dst src hp).1 = true → ∀ y, OccP src y (c.rewriteGates s dst src hp).2.1) := by
  have H := rgLoop_spec (c.occurrences[src.toNat]!) hex hsv hnd c s h hdv (fun j hj => h.occb _ j hj) hcl 0 c s
    (LS.refl h) h.inc (fun e => e)
  refine ⟨H.1, fun hp => ?_⟩
  obtain ⟨L, hf, hP⟩ := H.2 hp
  unfold rewriteGates
  dsimp only
  split
  · rename_i hr
    have hi : (rgLoop c.occurrences[src.toNat]! dst src 0 c s hp).2.2.inconsistent = false := by
      revert hr; rw [hf]; cases (rgLoop c.occurrences[src.toNat]! dst src 0 c s hp).2.2.inconsistent <;> simp
    refine ⟨LS.cfr L (wie_clear (L.wo.2 hi) _) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl, by rw [hi]; rfl,
      fun hS => OccP.clear (hP hS) _, fun _ y => OccP.cleared src y _⟩
  · rename_i hr
    exact ⟨L, hf, hP, fun e => absurd e hr⟩

/-- `OccITE NOEX` gives `OccITE ex`. -/
theorem wie_ex {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) (ex : Nat) : WIE ex Φ s0 c s :=
  { h with occ := fun x _ => h.occ x (by unfold NOEX; have := (IDX x).toNat_lt; omega) }

/-- The invariant after rewriting the gates of `lit` and `NOT lit`. -/
theorem wie_noex {s0 : Solver} {c : Closure} {s : Solver} {lit : Lit} (h : WIE (IDX lit).toNat Φ s0 c s)
    (h1 : OccP lit (NOT lit) c) (h2 : OccP (NOT lit) lit c) : WI Φ s0 c s := by
  have ho : OccITE NOEX c := by
    intro x _ j hj hjs hgb htag
    by_cases hx : (IDX x).toNat = (IDX lit).toNat
    · rcases (IDX_eq_iff x lit).mp (UInt32.toNat_inj.mp hx) with e | e <;> subst e
      · exact ⟨x, (h1 j hj hjs hgb htag).1, rfl⟩
      · exact ⟨NOT lit, (h2 j hj hjs hgb htag).1, rfl⟩
    · exact h.occ x hx j hj hjs hgb htag
  exact { h with occ := ho }

theorem woe_inc {ex ex' : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WOE ex Φ s0 c s)
    (hi : s.inconsistent = true) : WOE ex' Φ s0 c s :=
  ⟨fun _ => h.1 hi, fun e => by rw [hi] at e; cases e⟩

theorem findRepr_ne_not {c : Closure} {n : Nat} (hrn : ReprNeg n c) {x : Lit} (hx : x.toNat < n) :
    c.findRepr x ≠ NOT x := by
  intro e
  have e1 := findRepr_idem c x
  rw [e, findRepr_NOT hrn hx, e, NOT_NOT] at e1
  exact NOT_ne' x e1.symm

theorem not_lt {x : Lit} {n : Nat} (hx : x.toNat < 2 * n) : (NOT x).toNat < 2 * n := by
  rw [lit_not_toNat]; split <;> omega

/-- `propagate_equivalence`. -/
theorem propEquiv_spec {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) {lit : Lit}
    (hl : lit.toNat < 2 * s.vars.toNat) :
    c.PropagateEquivPre s lit ∧ ∀ hp, WO Φ s0 (c.propagateEquivalence s lit hp).2.1 (c.propagateEquivalence s lit hp).2.2 ∧
      SStep c (c.propagateEquivalence s lit hp).2.1 ∧
      ((c.propagateEquivalence s lit hp).1 = true → (c.propagateEquivalence s lit hp).2.2.inconsistent = false) := by
  have hw := wie_ex h (IDX lit).toNat
  have hsv : SameVal Φ lit (c.findRepr lit) := findRepr_val h.ci.repr hl
  have hnd := findRepr_ne_not h.rneg hl
  have hdv : (c.findRepr lit).toNat < 2 * s.vars.toNat := Nat.lt_of_le_of_lt (findRepr_le c lit) hl
  have H1 := rewriteGates_spec hw rfl hsv hnd hdv (sameCls_repr c lit)
  have H2 : ∀ hp, (c.rewriteGates s (c.findRepr lit) lit hp).1 = true →
      (c.rewriteGates s (c.findRepr lit) lit hp).2.1.RewriteGatesPre (c.rewriteGates s (c.findRepr lit) lit hp).2.2
        (NOT (c.findRepr lit)) (NOT lit) ∧ ∀ hp',
      let r := (c.rewriteGates s (c.findRepr lit) lit hp).2.1.rewriteGates (c.rewriteGates s (c.findRepr lit) lit hp).2.2
        (NOT (c.findRepr lit)) (NOT lit) hp'
      WO Φ s0 r.2.1 r.2.2 ∧ SStep c r.2.1 ∧ (r.1 = true → r.2.2.inconsistent = false) := by
    intro hp hr
    obtain ⟨L, hf, -, hP⟩ := H1.2 hp
    have hi : (c.rewriteGates s (c.findRepr lit) lit hp).2.2.inconsistent = false := by
      revert hr; rw [hf]; cases (c.rewriteGates s (c.findRepr lit) lit hp).2.2.inconsistent <;> simp
    have hP1 := hP hr (NOT lit)
    generalize (c.rewriteGates s (c.findRepr lit) lit hp).2.2 = t at L hi ⊢
    generalize (c.rewriteGates s (c.findRepr lit) lit hp).2.1 = c1 at L hP1 ⊢
    have w1 := L.wo.2 hi
    have hdv1 := lt_of_rsz hw w1 L.rsz hdv
    have hl1 := lt_of_rsz hw w1 L.rsz hl
    have hcl1 : SameCls c1 (NOT lit) (NOT (c.findRepr lit)) :=
      sameCls_NOT w1.rneg hl1 hdv1 (L.cls _ _ (sameCls_repr c lit))
    have hsv1 : SameVal Φ (NOT lit) (NOT (c.findRepr lit)) := fun β hβ => by rw [litVal_NOT, litVal_NOT, hsv β hβ]
    have hnd1 : NOT (c.findRepr lit) ≠ NOT (NOT lit) := fun e => hnd (NOT_inj e)
    have H := rewriteGates_spec w1 (by rw [IDX_NOT]) hsv1 hnd1 (not_lt hdv1) hcl1
    refine ⟨H.1, fun hp' => ?_⟩
    obtain ⟨L2, hf2, hP2, hP3⟩ := H.2 hp'
    rw [NOT_NOT] at hP2
    refine ⟨⟨fun e => (L2.wo.1 e), fun e => wie_noex (L2.wo.2 e) (hP2 hP1) (hP3 (by rw [hf2, e]; rfl) lit)⟩,
      SStep.trans L.ss L2.ss, fun e => by revert e; rw [hf2]; cases (rewriteGates _ _ _ _ _).2.2.inconsistent <;> simp⟩
  refine ⟨fun _ _ => ⟨H1.1, fun hp hr => (H2 hp hr).1⟩, fun hp => ?_⟩
  unfold propagateEquivalence
  dsimp only
  split
  · exact ⟨⟨fun e => (by rw [h.inc] at e; cases e), fun _ => h⟩, SStep.refl c, fun _ => h.inc⟩
  split
  · rename_i h2; rw [h.inc] at h2; cases h2
  split
  · rename_i h1 h2 hr; exact (H2 _ hr).2 _
  · rename_i h1 h2 hr
    obtain ⟨L, hf, -, -⟩ := H1.2 (hp h1 h2).1
    have hinc : (c.rewriteGates s (c.findRepr lit) lit (hp h1 h2).1).2.2.inconsistent = true := by
      revert hr; rw [hf]; cases (c.rewriteGates s (c.findRepr lit) lit (hp h1 h2).1).2.2.inconsistent <;> simp
    exact ⟨woe_inc L.wo hinc, L.ss, fun e => absurd e hr⟩

/-! ### Propagating units -/

theorem sgLoop_flag (occs : Array Nat) (i : Nat) (c : Closure) (s : Solver) (hi : s.inconsistent = false)
    (hp : SgPre occs i c s) : (sgLoop occs i c s hp).1 = !(sgLoop occs i c s hp).2.2.inconsistent := by
  rw [sgLoop]
  by_cases hlt : i < occs.size
  · simp only [hlt, ↓reduceDIte]
    split
    · rename_i hok
      revert hok
      generalize hr : c.simplifyGate s occs[i]! _ = r
      have e : r.1 = !r.2.2.inconsistent := by rw [← hr]; rfl
      rw [e]; cases r.2.2.inconsistent <;> simp
    · rename_i hok
      have hi' : (c.simplifyGate s occs[i]! ((SgPre.eq_1 _ _ _ _).mp hp hlt).1).2.2.inconsistent = false := by
        revert hok
        generalize hr : c.simplifyGate s occs[i]! _ = r
        have e : r.1 = !r.2.2.inconsistent := by rw [← hr]; rfl
        rw [e]; cases r.2.2.inconsistent <;> simp
      exact sgLoop_flag occs (i + 1) _ _ hi' _
  · simp only [hlt, ↓reduceDIte, hi]; rfl
termination_by occs.size - i

theorem simplifyGates_flag (c : Closure) (s : Solver) (lit : Lit) (hi : s.inconsistent = false)
    (hp : c.SimplifyGatesPre s lit) : (c.simplifyGates s lit hp).1 = !(c.simplifyGates s lit hp).2.2.inconsistent := by
  have e := sgLoop_flag c.occurrences[lit.toNat]! 0 c s hi hp
  unfold simplifyGates
  dsimp only
  split
  · rename_i hr
    show true = !(sgLoop c.occurrences[lit.toNat]! 0 c s hp).2.2.inconsistent
    rw [e] at hr; exact hr.symm
  · exact e

theorem validLit_of_true {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {x : Lit}
    (hx : s.IsTrue x) : s.ValidLit x := by
  have := validLit_of_false h.inv.inv.rsizes (isFalse_not h.inv.inv.core hx)
  unfold ValidLit at *; rw [IDX_NOT] at this; exact this

/-- `propagate_unit`. -/
theorem propUnit_spec {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) (hb : LB c s) {lit : Lit}
    (hl : s.ValidLit lit) (hv : s.value lit ≠ 0) :
    c.PropagateUnitPre s lit ∧ ∀ hp, WO Φ s0 (c.propagateUnit s lit hp).2.1 (c.propagateUnit s lit hp).2.2 ∧
      ((c.propagateUnit s lit hp).2.2.inconsistent = false →
        LB (c.propagateUnit s lit hp).2.1 (c.propagateUnit s lit hp).2.2) ∧
      SStep c (c.propagateUnit s lit hp).2.1 ∧ WStep s (c.propagateUnit s lit hp).2.2 ∧
      (c.propagateUnit s lit hp).1 = !(c.propagateUnit s lit hp).2.2.inconsistent := by
  have H1 := simplifyGates_spec h hb hl hv
  have H2 : ∀ hp, (c.simplifyGates s lit hp).1 = true →
      let r := c.simplifyGates s lit hp
      r.2.1.SimplifyGatesPre r.2.2 (NOT lit) ∧ ∀ hp', WO Φ s0 (r.2.1.simplifyGates r.2.2 (NOT lit) hp').2.1
        (r.2.1.simplifyGates r.2.2 (NOT lit) hp').2.2 ∧
      ((r.2.1.simplifyGates r.2.2 (NOT lit) hp').2.2.inconsistent = false →
        LB (r.2.1.simplifyGates r.2.2 (NOT lit) hp').2.1 (r.2.1.simplifyGates r.2.2 (NOT lit) hp').2.2) ∧
      SStep c (r.2.1.simplifyGates r.2.2 (NOT lit) hp').2.1 ∧ WStep s (r.2.1.simplifyGates r.2.2 (NOT lit) hp').2.2 ∧
      (r.2.1.simplifyGates r.2.2 (NOT lit) hp').1 = !(r.2.1.simplifyGates r.2.2 (NOT lit) hp').2.2.inconsistent := by
    intro hp hr
    obtain ⟨wo, lb, ss, ws⟩ := H1.2 hp
    have hi : (c.simplifyGates s lit hp).2.2.inconsistent = false := by
      revert hr; rw [simplifyGates_flag c s lit h.inc hp]
      cases (c.simplifyGates s lit hp).2.2.inconsistent <;> simp
    generalize c.simplifyGates s lit hp = r at wo lb ss ws hi ⊢
    have w1 := wo.2 hi
    have hl1 : r.2.2.ValidLit (NOT lit) := by
      unfold ValidLit at *; rw [IDX_NOT, ws.vars]; exact hl
    have hv1 : r.2.2.value (NOT lit) ≠ 0 := by
      have hn : s.value (NOT lit) ≠ 0 := fun e => hv ((val_not0 h.inv.inv.core lit).mp e)
      rw [ws.mono _ hn]; exact hn
    have H := simplifyGates_spec w1 (lb hi) hl1 hv1
    refine ⟨H.1, fun hp' => ?_⟩
    obtain ⟨wo2, lb2, ss2, ws2⟩ := H.2 hp'
    exact ⟨wo2, lb2, SStep.trans ss ss2, CSimp.WStep.trans ws ws2 hi, simplifyGates_flag _ _ _ hi hp'⟩
  refine ⟨⟨H1.1, fun hp hr => (H2 hp hr).1⟩, fun hp => ?_⟩
  unfold propagateUnit
  dsimp only
  split
  · rename_i hr; exact (H2 _ hr).2 _
  · obtain ⟨wo, lb, ss, ws⟩ := H1.2 hp.1
    exact ⟨wo, lb, ss, ws, simplifyGates_flag c s lit h.inc hp.1⟩

/-- `propagate_units`. -/
theorem propUnits_spec {s0 : Solver} (c : Closure) (s : Solver) (h : WI Φ s0 c s) (hb : LB c s) :
    c.PropagateUnitsPre s ∧ ∀ hp, WO Φ s0 (c.propagateUnits s hp).2.1 (c.propagateUnits s hp).2.2 ∧
      ((c.propagateUnits s hp).2.2.inconsistent = false →
        LB (c.propagateUnits s hp).2.1 (c.propagateUnits s hp).2.2) ∧
      (c.propagateUnits s hp).2.1.head = c.head ∧
      (c.propagateUnits s hp).2.1.roots + (c.propagateUnits s hp).2.1.schedule.size ≤ c.roots + c.schedule.size ∧
      (c.propagateUnits s hp).1 = !(c.propagateUnits s hp).2.2.inconsistent := by
  by_cases hu : c.units < s.asg.trail.size
  · have hmem : s.asg.trail.get! c.units ∈ s.trailL := get!_mem_view _ _ hu
    have htr : s.IsTrue (s.asg.trail.get! c.units) := h.inv.inv.core.trailTrue _ hmem
    have hval := validLit_of_true h htr
    have hv : s.value (s.asg.trail.get! c.units) ≠ 0 := by rw [val_true.mp htr]; decide
    have h1 : WI Φ s0 { c with units := c.units + 1 } s :=
      wie_gen h rfl rfl rfl rfl h.ci.tab rfl (fun j _ hgb => Or.inl ⟨hgb, rfl, rfl, rfl⟩) h.occb
        (fun _ _ hj => Or.inl hj)
    have hb1 : LB { c with units := c.units + 1 } s := hb
    obtain ⟨pre, post⟩ := propUnit_spec h1 hb1 hval hv
    have dec : ∀ hp, (({ c with units := c.units + 1 } : Closure).propagateUnit s (s.asg.trail.get! c.units) hp).1 = true →
        let r := ({ c with units := c.units + 1 } : Closure).propagateUnit s (s.asg.trail.get! c.units) hp
        r.2.2.asg.unassigned.toNat + (r.2.2.asg.trail.size - r.2.1.units) <
          s.asg.unassigned.toNat + (s.asg.trail.size - c.units) := by
      intro hp hr
      obtain ⟨-, -, ss, ws, hf⟩ := post hp
      have hi : (({ c with units := c.units + 1 } : Closure).propagateUnit s (s.asg.trail.get! c.units) hp).2.2.inconsistent
          = false := by
        revert hr; rw [hf]; cases (Closure.propagateUnit _ _ _ _).2.2.inconsistent <;> simp
      have e1 := ws.cnt hi
      have e2 := ws.trail.length_le
      rw [show ∀ t : Solver, t.trailL.length = t.asg.trail.size from fun t => U32Vec.length_view _,
        show ∀ t : Solver, t.trailL.length = t.asg.trail.size from fun t => U32Vec.length_view _] at e2
      have e3 := ss.units
      dsimp only at e3 ⊢
      omega
    refine ⟨(PropagateUnitsPre.eq_1 _ _).mpr fun _ => ⟨pre, fun hp hr => ⟨dec hp hr, fun hd => ?_⟩⟩, fun hp => ?_⟩
    · obtain ⟨wo, lb, -, -, hf⟩ := post hp
      have hi : (({ c with units := c.units + 1 } : Closure).propagateUnit s (s.asg.trail.get! c.units) hp).2.2.inconsistent
          = false := by
        revert hr; rw [hf]; cases (Closure.propagateUnit _ _ _ _).2.2.inconsistent <;> simp
      exact (propUnits_spec _ _ (wo.2 hi) (lb hi)).1
    · rw [propagateUnits]
      simp only [hu, ↓reduceDIte]
      split
      · rename_i hr
        obtain ⟨wo, lb, ss, -, hf⟩ := post pre
        have hi : (({ c with units := c.units + 1 } : Closure).propagateUnit s (s.asg.trail.get! c.units) pre).2.2.inconsistent
            = false := by
          revert hr; rw [hf]; cases (Closure.propagateUnit _ _ _ _).2.2.inconsistent <;> simp
        have hd := dec pre hr
        obtain ⟨a1, a2, a3, a4, a5⟩ := (propUnits_spec _ _ (wo.2 hi) (lb hi)).2 _
        exact ⟨a1, a2, a3.trans ss.head, Nat.le_trans a4 ss.meas, a5⟩
      · obtain ⟨wo, lb, ss, -, hf⟩ := post pre
        exact ⟨wo, lb, ss.head, ss.meas, hf⟩
  · refine ⟨(PropagateUnitsPre.eq_1 _ _).mpr fun h' => absurd h' hu, fun hp => ?_⟩
    rw [propagateUnits]
    simp only [hu, ↓reduceDIte]
    refine ⟨⟨fun e => (by rw [h.inc] at e; cases e), fun _ => h⟩, fun _ => hb, ?_⟩
    simp [h.inc]
termination_by s.asg.unassigned.toNat + (s.asg.trail.size - c.units)
decreasing_by all_goals exact hd

/-! ### The loop -/

/-- `dequeue_next_scheduled_literal`. -/
theorem dequeue_wi {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) (hh : c.head < c.schedule.size) :
    WI Φ s0 c.dequeue.2 s ∧ c.dequeue.1.toNat < 2 * s.vars.toNat := by
  have hmem : c.schedule[c.head]! ∈ c.schedule.toList := by
    rw [getElem!_pos c.schedule c.head hh]; exact Array.getElem_mem_toList hh
  refine ⟨{
    inv := h.inv, lvl := h.lvl, prop := h.prop, inc := h.inc, cont := h.cont, term := h.term,
    ci := ⟨h.ci.rsize, h.ci.repr, h.ci.tab, h.ci.gates⟩, lits := h.lits, shape := h.shape, links := h.links,
    rneg := h.rneg, itec := h.itec, occ := h.occ, xnd := h.xnd, occb := h.occb, sch := h.sch,
    hdl := by show c.head + 1 ≤ c.schedule.size; omega,
    sched := by show (c.scheduled.set! _ false).size = _; rw [Array.size_set!]; exact h.sched,
    schd := fun _ _ => by show 0 < c.schedule.size; omega }, h.sch _ hmem⟩

/-- The loop of `propagate_units_and_equivalences`. -/
theorem propLoop_spec {s0 : Solver} (n : Nat) (c : Closure) (s : Solver) (h : WI Φ s0 c s) (hb : LB c s) :
    c.PropagateLoopPre s ∧ ∀ hp, WO Φ s0 (propagateLoop n c s hp).2.1 (propagateLoop n c s hp).2.2 ∧
      n ≤ (propagateLoop n c s hp).1 ∧
      ((propagateLoop n c s hp).2.2.inconsistent = false → (propagateLoop n c s hp).1 = n → c.head = 0 →
        LcwOK (propagateLoop n c s hp).2.2) := by
  have hU := propUnits_spec c s h hb
  -- after the units, with a scheduled literal
  have step : ∀ hu, (c.propagateUnits s hu).1 = true →
      ¬ (c.propagateUnits s hu).2.1.head ≥ (c.propagateUnits s hu).2.1.schedule.size →
      PropagateEquivPre (c.propagateUnits s hu).2.1.dequeue.2 (c.propagateUnits s hu).2.2
        (c.propagateUnits s hu).2.1.dequeue.1 ∧ ∀ h',
      ((c.propagateUnits s hu).2.1.dequeue.2.propagateEquivalence (c.propagateUnits s hu).2.2
        (c.propagateUnits s hu).2.1.dequeue.1 h').1 = true →
      ((c.propagateUnits s hu).2.1.dequeue.2.propagateEquivalence (c.propagateUnits s hu).2.2
        (c.propagateUnits s hu).2.1.dequeue.1 h').2.1.plMeasure < c.plMeasure ∧
      WI Φ s0 ((c.propagateUnits s hu).2.1.dequeue.2.propagateEquivalence (c.propagateUnits s hu).2.2
        (c.propagateUnits s hu).2.1.dequeue.1 h').2.1
        ((c.propagateUnits s hu).2.1.dequeue.2.propagateEquivalence (c.propagateUnits s hu).2.2
        (c.propagateUnits s hu).2.1.dequeue.1 h').2.2 ∧
      LB ((c.propagateUnits s hu).2.1.dequeue.2.propagateEquivalence (c.propagateUnits s hu).2.2
        (c.propagateUnits s hu).2.1.dequeue.1 h').2.1
        ((c.propagateUnits s hu).2.1.dequeue.2.propagateEquivalence (c.propagateUnits s hu).2.2
        (c.propagateUnits s hu).2.1.dequeue.1 h').2.2 := by
    intro hu hr hh
    obtain ⟨wo, lb, hd, hm, hf⟩ := hU.2 hu
    have hi : (c.propagateUnits s hu).2.2.inconsistent = false := by
      revert hr; rw [hf]; cases (c.propagateUnits s hu).2.2.inconsistent <;> simp
    have w := wo.2 hi
    have hh' : (c.propagateUnits s hu).2.1.head < (c.propagateUnits s hu).2.1.schedule.size := by omega
    obtain ⟨wd, hl⟩ := dequeue_wi w hh'
    have E := propEquiv_spec wd hl
    refine ⟨E.1, fun h' he => ?_⟩
    obtain ⟨wo2, ss2, hf2⟩ := E.2 h'
    have hi2 := hf2 he
    have w2 := wo2.2 hi2
    have hdl0 := h.hdl
    have hdl2 := w2.hdl
    have e1 : (c.propagateUnits s hu).2.1.dequeue.2.roots = (c.propagateUnits s hu).2.1.roots := roots_eq rfl
    have e2 : (c.propagateUnits s hu).2.1.dequeue.2.schedule = (c.propagateUnits s hu).2.1.schedule := rfl
    have e3 : (c.propagateUnits s hu).2.1.dequeue.2.head = (c.propagateUnits s hu).2.1.head + 1 := rfl
    have m2 := ss2.meas
    have h2 := ss2.head
    rw [e1, e2] at m2
    rw [e3] at h2
    refine ⟨?_, w2, fun e => absurd e (by rw [h2]; omega)⟩
    unfold plMeasure
    omega
  refine ⟨(PropagateLoopPre.eq_1 _ _).mpr fun _ => ⟨hU.1, fun hu hr hh => ⟨(step hu hr hh).1, fun h' he =>
    ⟨((step hu hr hh).2 h' he).1, fun hd => (propLoop_spec (n + 1) _ _ ((step hu hr hh).2 h' he).2.1
      ((step hu hr hh).2 h' he).2.2).1⟩⟩⟩, fun hp => ?_⟩
  rw [propagateLoop]
  have ht : s.terminationFlagged = false := h.term
  simp only [ht, Bool.false_eq_true, ↓reduceDIte]
  obtain ⟨wo, lb, hd, -, hf⟩ := hU.2 hU.1
  split
  · rename_i hr
    split
    · rename_i hh
      refine ⟨wo, Nat.le_refl _, fun hi _ h0 => ?_⟩
      rcases lb hi (by rw [hd]; exact h0) with e | e
      · exact e
      · rw [hd, h0] at hh; omega
    · rename_i hh
      split
      · rename_i he
        obtain ⟨hd', w2, lb2⟩ := (step hU.1 hr hh).2 _ he
        have R := propLoop_spec (n + 1) _ _ w2 lb2
        obtain ⟨a1, a2, -⟩ := R.2 R.1
        exact ⟨a1, by omega, fun _ e => by omega⟩
      · rename_i he
        have hr' := hr
        rw [hf] at hr'
        obtain ⟨wd, hl⟩ := dequeue_wi (wo.2 (by simpa using hr')) (by omega)
        exact ⟨((propEquiv_spec wd hl).2 _).1, by omega, fun _ e => by omega⟩
  · rename_i hr
    refine ⟨wo, Nat.le_refl _, fun hi _ _ => ?_⟩
    rw [hf, hi] at hr; exact absurd rfl hr
termination_by c.plMeasure
decreasing_by all_goals first | exact hd | exact hd'

end CProp

/-- `propagate_units_and_equivalences` started before any scheduled literal is propagated
  (`c.head = 0`). -/
theorem propagateLoop_spec_head {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) (hb : LB c s)
    (hh : c.head = 0) :
    c.PropagateLoopPre s ∧ ∀ hp, WO Φ s0 (propagateLoop 0 c s hp).2.1 (propagateLoop 0 c s hp).2.2 ∧
      ((propagateLoop 0 c s hp).2.2.inconsistent = false → (propagateLoop 0 c s hp).1 = 0 →
        LcwOK (propagateLoop 0 c s hp).2.2) :=
  ⟨(CProp.propLoop_spec 0 c s h hb).1, fun hp => ⟨((CProp.propLoop_spec 0 c s h hb).2 hp).1,
    fun hi he => ((CProp.propLoop_spec 0 c s h hb).2 hp).2.2 hi he hh⟩⟩

end Closure
end LeanKissat
