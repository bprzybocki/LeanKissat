import LeanKissat.Proofs.CongPrimW

/-!
# Congruence closure: `simplify_gates`

The gates in the occurrences of an assigned literal are simplified (`simplify_and_gate`,
`simplify_xor_gate`, `simplify_ite_gate`): the assigned literals are removed from the right-hand
side, which may give a unit, an equivalence or a smaller gate congruent to another one.

The proof (namespace `CSimp`): every step of a gate keeps the invariant `WI` on the closure where
the gate is replaced by a valid new gate (`GNew`: an AND or XOR gate holding under the models of
the formula, with active literals) or marked as garbage (`wie_gates`). The learned units and
merges come from `learnUnitW_spec` and `mergeW_spec`. The live ITE gates of the occurrences of
`lit` keep the variable of `lit` (`OccL`), so a branch of an ITE gate with an unassigned
condition is assigned, as `iteToAnd` assumes.
-/

namespace LeanKissat
namespace Closure
open Solver

variable {Φ : (Nat → Bool) → Prop}

/-- The closure facts kept by `simplify_gates`. -/
structure SStep (c c' : Closure) : Prop where
  units : c'.units = c.units
  head : c'.head = c.head
  meas : c'.roots + c'.schedule.size ≤ c.roots + c.schedule.size

namespace CSimp

/-! ### Solver frames -/

theorem eta_ma (t : Solver) {M : ByteArray} {A : U32Vec} (h1 : t.marks = M) (h2 : t.analyzed = A) :
    ({ t with marks := M, analyzed := A } : Solver) = t := by
  subst h1; subst h2; rfl


theorem WStep.refl (s : Solver) : WStep s s where
  vars := rfl
  options := rfl
  level := rfl
  term := rfl
  probing := rfl
  mono := fun _ _ => rfl
  trail := List.prefix_refl _
  cnt := fun _ => rfl
  bins := fun _ _ h => h

theorem WStep.trans {a b c : Solver} (h1 : WStep a b) (h2 : WStep b c) (hb : b.inconsistent = false) :
    WStep a c where
  vars := h2.vars.trans h1.vars
  options := h2.options.trans h1.options
  level := h2.level.trans h1.level
  term := h2.term.trans h1.term
  probing := h2.probing.trans h1.probing
  mono := fun l hl => by rw [h2.mono l (by rw [h1.mono l hl]; exact hl), h1.mono l hl]
  trail := h1.trail.trans h2.trail
  cnt := fun hc => (h2.cnt hc).trans (h1.cnt hb)
  bins := fun x y h => h2.bins x y (h1.bins x y h)

theorem WStep.stats (s : Solver) (st : Counters) : WStep s { s with stats := st } where
  vars := rfl
  options := rfl
  level := rfl
  term := rfl
  probing := rfl
  mono := fun _ _ => rfl
  trail := List.prefix_refl _
  cnt := fun _ => rfl
  bins := fun _ _ h => h

theorem WStep.oor (s : Solver) (b : Bool) : WStep s { s with outOfResources := b } where
  vars := rfl
  options := rfl
  level := rfl
  term := rfl
  probing := rfl
  mono := fun _ _ => rfl
  trail := List.prefix_refl _
  cnt := fun _ => rfl
  bins := fun _ _ h => h


/-! ### Statistics and `outOfResources` -/

/-- `WIE` does not depend on the statistics. -/
theorem wie_stats {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) (st : Counters) :
    WIE ex Φ s0 c { s with stats := st } := by
  have hf : SFr { s with stats := st } s := by sf_rfl
  have hi := hf.searchInv h.inv
  exact {
    inv := hi, lvl := h.lvl, prop := h.prop, inc := h.inc, cont := h.cont.trans (hf.imono.cont hi.inv.core),
    ci := h.ci, lits := h.lits, shape := h.shape, links := h.links, rneg := h.rneg, itec := h.itec, occ := h.occ,
    xnd := h.xnd, term := h.term, occb := h.occb, sch := h.sch, hdl := h.hdl, sched := h.sched, schd := h.schd }

/-- `WIE` does not depend on `outOfResources`. -/
theorem wie_oor {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) (b : Bool) :
    WIE ex Φ s0 c { s with outOfResources := b } := by
  have hf : SFr { s with outOfResources := b } s := by sf_rfl
  have hi := hf.searchInv h.inv
  exact {
    inv := hi, lvl := h.lvl, prop := h.prop, inc := h.inc, cont := h.cont.trans (hf.imono.cont hi.inv.core),
    ci := h.ci, lits := h.lits, shape := h.shape, links := h.links, rneg := h.rneg, itec := h.itec, occ := h.occ,
    xnd := h.xnd, term := h.term, occb := h.occb, sch := h.sch, hdl := h.hdl, sched := h.sched, schd := h.schd }

theorem lb_stats {c : Closure} {s : Solver} (h : LB c s) (st : Counters) : LB c { s with stats := st } := h

theorem lb_oor {c : Closure} {s : Solver} (h : LB c s) (b : Bool) : LB c { s with outOfResources := b } := h

/-! ### The representatives -/

theorem findRepr_eq {c c' : Closure} (h : c'.repr = c.repr) (x : Lit) : c'.findRepr x = c.findRepr x := by
  unfold findRepr
  have : ∀ (r1 r2 : Array Lit) (h1 : ∀ i : Nat, (r1[i]!).toNat ≤ i) (h2 : ∀ i : Nat, (r2[i]!).toNat ≤ i),
      r1 = r2 → reprLoop r1 h1 x = reprLoop r2 h2 x := by
    intro r1 r2 h1 h2 e; subst e; rfl
  exact this _ _ _ _ h

theorem sameCls_eq {c c' : Closure} (h : c'.repr = c.repr) : SameCls c' = SameCls c := by
  funext x y; unfold SameCls; rw [findRepr_eq h, findRepr_eq h]

theorem links_of_repr {P : Lit → Lit → Prop} {n : Nat} {c c' : Closure} (h : Links P n c) (hr : c'.repr = c.repr) :
    Links P n c' := by
  unfold Links at *; rw [hr]; exact h

theorem rneg_of_repr {n : Nat} {c c' : Closure} (h : ReprNeg n c) (hr : c'.repr = c.repr) : ReprNeg n c' := by
  unfold ReprNeg at *; rw [hr]; exact h

theorem roots_eq {c c' : Closure} (h : c'.repr = c.repr) : c'.roots = c.roots := by
  unfold roots; rw [h]

/-! ### Replacing gates -/

/-- Every live ITE gate of `gs'` is a live ITE gate of `gs` with the same literals. -/
def IteKeep (gs gs' : Array Gate) : Prop :=
  ∀ j : Nat, (gs'[j]!).garbage = false → (gs'[j]!).tag = ITE_GATE →
    (gs[j]!).garbage = false ∧ (gs[j]!).tag = ITE_GATE ∧ (gs'[j]!).lhs = (gs[j]!).lhs ∧
      (gs'[j]!).rhs = (gs[j]!).rhs

theorem IteKeep.refl (gs : Array Gate) : IteKeep gs gs := fun _ h1 h2 => ⟨h1, h2, rfl, rfl⟩

theorem IteKeep.trans {a b c : Array Gate} (h1 : IteKeep a b) (h2 : IteKeep b c) : IteKeep a c := by
  intro j g1 g2
  obtain ⟨b1, b2, b3, b4⟩ := h2 j g1 g2
  obtain ⟨a1, a2, a3, a4⟩ := h1 j b1 b2
  exact ⟨a1, a2, b3.trans a3, b4.trans a4⟩

theorem IteKeep.of_keep {a b : Array Gate} (h : GKeep a b) : IteKeep a b := by
  intro j g1 g2
  rw [h.garbage] at g1; rw [h.tag] at g2
  exact ⟨g1, g2, h.lhs j, h.rhs j⟩

/-- Setting a gate that is garbage or not an ITE gate. -/
theorem IteKeep.set (gs : Array Gate) (id : Nat) (g : Gate) (hg : g.garbage = false → g.tag ≠ ITE_GATE) :
    IteKeep gs (gs.set! id g) := by
  intro j g1 g2
  rw [getElem!_set!_ite] at g1 g2 ⊢
  split at g1
  · rename_i e; rw [ite_eq_left e] at g2; exact absurd g2 (hg g1)
  · rename_i e; rw [ite_eq_right e] at g2 ⊢; exact ⟨g1, g2, rfl, rfl⟩

theorem and_ne_ite : AND_GATE ≠ ITE_GATE := by unfold AND_GATE ITE_GATE; decide
theorem xor_ne_ite : XOR_GATE ≠ ITE_GATE := by unfold XOR_GATE ITE_GATE; decide
theorem and_ne_xor : AND_GATE ≠ XOR_GATE := by unfold AND_GATE XOR_GATE; decide

/-- A valid new live gate: an AND or XOR gate that holds under the models, with active literals. -/
structure GNew (Φ : (Nat → Bool) → Prop) (s : Solver) (g : Gate) : Prop where
  sem : ∀ β, Φ β → GateSem β g
  lhs : ActW s g.lhs
  rhs : ∀ x ∈ g.rhs.toList, ActW s x
  tag : g.tag = AND_GATE ∨ g.tag = XOR_GATE
  xnd : g.tag = XOR_GATE → g.rhs.toList.Nodup

theorem GNew.ne_ite {s : Solver} {g : Gate} (h : GNew Φ s g) : g.tag ≠ ITE_GATE := by
  rcases h.tag with e | e <;> rw [e]
  · exact and_ne_ite
  · exact xor_ne_ite

/-- Gate `g'` replaces gate `g`: garbage, the same live gate, or a valid new gate. -/
def GRep (Φ : (Nat → Bool) → Prop) (s : Solver) (g g' : Gate) : Prop :=
  g'.garbage = false → (g.garbage = false ∧ g'.lhs = g.lhs ∧ g'.tag = g.tag ∧ g'.rhs = g.rhs) ∨ GNew Φ s g'

theorem actW_lt {s : Solver} {x : Lit} (h : ActW s x) : x.toNat < 2 * s.vars.toNat := by
  have := h.1; unfold ValidLit at this; rw [IDX_toNat] at this; omega

theorem GNew.gok {s : Solver} {g : Gate} (h : GNew Φ s g) : GOK Φ (2 * s.vars.toNat) g :=
  ⟨h.sem, actW_lt h.lhs, fun x hx => actW_lt (h.rhs x hx)⟩

/-- The invariant after replacing gates (`GRep`), with new occurrences only of gates that are not
  live ITE gates. -/
theorem wie_gates {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {c' : Closure}
    (hr : c'.repr = c.repr) (hsch : c'.schedule = c.schedule) (hhd : c'.head = c.head)
    (hsd : c'.scheduled = c.scheduled) (ht : TableOK c') (hsz : c'.gates.size = c.gates.size)
    (hg : ∀ j, j < c.gates.size → GRep Φ s c.gates[j]! c'.gates[j]!)
    (hocc : ∀ (l j : Nat), j ∈ (c'.occurrences[l]!).toList → j < c'.gates.size ∧
      (j ∈ (c.occurrences[l]!).toList ∨ ((c'.gates[j]!).garbage = false → (c'.gates[j]!).tag ≠ ITE_GATE))) :
    WIE ex Φ s0 c' s := by
  have hg' : ∀ j, j < c'.gates.size → (c'.gates[j]!).garbage = false →
      ((c.gates[j]!).garbage = false ∧ (c'.gates[j]!).lhs = (c.gates[j]!).lhs ∧
        (c'.gates[j]!).tag = (c.gates[j]!).tag ∧ (c'.gates[j]!).rhs = (c.gates[j]!).rhs) ∨
      GNew Φ s c'.gates[j]! := fun j hj hgb => hg j (by rw [← hsz]; exact hj) hgb
  refine {
    inv := h.inv, lvl := h.lvl, prop := h.prop, inc := h.inc, cont := h.cont, term := h.term,
    ci := ?_, lits := ?_, shape := ?_, links := links_of_repr h.links hr, rneg := rneg_of_repr h.rneg hr,
    itec := ?_, occ := ?_, xnd := ?_, occb := fun l j hj => (hocc l j hj).1,
    sch := by rw [hsch]; exact h.sch, hdl := by rw [hhd, hsch]; exact h.hdl,
    sched := by rw [hsd]; exact h.sched, schd := by rw [hsd, hsch]; exact h.schd }
  · refine ⟨by rw [hr]; exact h.ci.rsize, by rw [hr]; exact h.ci.repr, ht, fun j hj hgb => ?_⟩
    rcases hg' j hj hgb with ⟨g1, e1, e2, e3⟩ | hn
    · have := h.ci.gates j (by rw [← hsz]; exact hj) g1
      unfold GOK GateSem at *; rw [e1, e2, e3]; exact this
    · exact hn.gok
  · intro j hj hgb
    rcases hg' j hj hgb with ⟨g1, e1, e2, e3⟩ | hn
    · rw [e1, e3]; exact h.lits j (by rw [← hsz]; exact hj) g1
    · exact ⟨hn.lhs, hn.rhs⟩
  · intro j hj hgb
    rcases hg' j hj hgb with ⟨g1, e1, e2, e3⟩ | hn
    · have := h.shape j (by rw [← hsz]; exact hj) g1
      unfold Shape at *; rw [e2, e3]; exact this
    · unfold Shape; rcases hn.tag with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
  · intro j hj hgb htag C hC
    rcases hg' j hj hgb with ⟨g1, e1, e2, e3⟩ | hn
    · have hC' : C ∈ iteCl c.gates[j]! := by unfold iteCl at *; rw [← e1, ← e3]; exact hC
      obtain ⟨C0, hs, hf⟩ := h.itec j (by rw [← hsz]; exact hj) g1 (by rw [← e2]; exact htag) C hC'
      exact ⟨C0, hs, by rw [sameCls_eq hr]; exact hf⟩
    · exact absurd htag hn.ne_ite
  · intro x hx j hj hjs hgb htag
    rcases (hocc _ _ hj).2 with hm | hn
    · rcases hg' j hjs hgb with ⟨g1, e1, e2, e3⟩ | hn'
      · obtain ⟨y, hy, e⟩ := h.occ x hx j hm (by rw [← hsz]; exact hjs) g1 (by rw [← e2]; exact htag)
        exact ⟨y, by rw [e3]; exact hy, e⟩
      · exact absurd htag hn'.ne_ite
    · exact absurd htag (hn hgb)
  · intro j hj hgb htag
    rcases hg' j hj hgb with ⟨g1, e1, e2, e3⟩ | hn
    · rw [e3]; exact h.xnd j (by rw [← hsz]; exact hj) g1 (by rw [← e2]; exact htag)
    · exact hn.xnd htag

/-- The invariant after a step keeping the gates, occurrences and representatives. -/
theorem wie_keep {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {c' : Closure}
    (hr : c'.repr = c.repr) (hsch : c'.schedule = c.schedule) (hhd : c'.head = c.head)
    (hsd : c'.scheduled = c.scheduled) (ht : TableOK c') (hk : GKeep c.gates c'.gates)
    (ho : c'.occurrences = c.occurrences) : WIE ex Φ s0 c' s := by
  refine wie_gates h hr hsch hhd hsd ht hk.size (fun j _ hgb => Or.inl ⟨by rw [← hk.garbage]; exact hgb,
    hk.lhs j, hk.tag j, hk.rhs j⟩) (fun l j hj => ?_)
  rw [ho] at hj
  exact ⟨by rw [hk.size]; exact h.occb l j hj, Or.inl hj⟩

/-- The invariant after replacing gate `id`. -/
theorem wie_put {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) (id : Nat) (g : Gate)
    (hx : g.indexed = (c.gates[id]!).indexed) (hg : GRep Φ s c.gates[id]! g) : WIE ex Φ s0 (c.putGate id g hx) s := by
  refine wie_gates h rfl rfl rfl rfl ?_ (putGate_size _ _ _ _) (fun j hj => ?_) (fun l j hj => ?_)
  · intro p hp h2; rw [putGate_size]; exact h.ci.tab p hp h2
  · rw [putGate_gates, getElem!_set!_ite]
    split
    · rename_i e; rw [← e.1]; exact hg
    · intro hgb; exact Or.inl ⟨hgb, rfl, rfl, rfl⟩
  · exact ⟨by rw [putGate_size]; exact h.occb l j hj, Or.inl hj⟩

theorem wie_garbage {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) (id : Nat) :
    WIE ex Φ s0 (c.markGateGarbage id) s :=
  wie_put h id { c.gates[id]! with garbage := true } rfl (fun e => absurd e (by simp))


/-! ### Values at the root -/

theorem isTrue_iff (s : Solver) (x : Lit) : s.IsTrue x ↔ vTrue (s.value x) = true := by
  unfold IsTrue Solver.value vTrue VAL_TRUE; simp

theorem isFalse_iff (s : Solver) (x : Lit) : s.IsFalse x ↔ vFalse (s.value x) = true := by
  unfold IsFalse Solver.value vFalse VAL_FALSE; simp

theorem vTrue_not {s : Solver} (hc : s.Core) (x : Lit) : vTrue (s.value (NOT x)) = vFalse (s.value x) := by
  have e := (hc.valCons (NOT x)).1
  rw [NOT_NOT, isTrue_iff, isFalse_iff] at e
  cases h1 : vTrue (s.value (NOT x)) <;> cases h2 : vFalse (s.value x) <;> simp_all

theorem vFalse_not {s : Solver} (hc : s.Core) (x : Lit) : vFalse (s.value (NOT x)) = vTrue (s.value x) := by
  have e := (hc.valCons x).1
  rw [isTrue_iff, isFalse_iff] at e
  cases h1 : vFalse (s.value (NOT x)) <;> cases h2 : vTrue (s.value x) <;> simp_all

theorem val_zero {s : Solver} (hc : s.Core) (x : Lit) :
    s.value x = 0 ↔ vTrue (s.value x) = false ∧ vFalse (s.value x) = false := by
  rcases hc.domain x.toNat with h | h | h <;> simp [Solver.value, h, vTrue, vFalse, VAL_TRUE, VAL_FALSE]

theorem val_not_zero {s : Solver} (hc : s.Core) (x : Lit) : s.value (NOT x) = 0 ↔ s.value x = 0 := by
  rw [val_zero hc, val_zero hc, vTrue_not hc, vFalse_not hc]; exact And.comm

theorem actW_not {s : Solver} (hc : s.Core) {x : Lit} (h : ActW s x) : ActW s (NOT x) :=
  ⟨validLit_not h.1, fun hv => by rw [IDX_NOT]; exact h.2 ((val_not_zero hc x).mp hv)⟩

theorem actW_small {s : Solver} (hb : s.vars.toNat < 2 ^ 30) {x : Lit} (h : ActW s x) : Small x := by
  have := actW_lt h; unfold Small; omega

/-- A model of the formula agrees with the root assignment. -/
theorem agree {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {β : Nat → Bool}
    (hβ : Φ β) : Agree s β := by
  have hc := h.inv.inv.core
  have root : ∀ l, vTrue (s.value l) = true → litVal β l = true := by
    intro l hl
    have hr := rootTrue_of_true h.inv.inv.levelOK h.lvl ((isTrue_iff s l).mpr hl)
    obtain ⟨y, hy, hv⟩ := h.inv.inv.roots l hr.1 hr.2 β hβ
    simp at hy; subst hy; exact hv
  intro l
  refine ⟨root l, fun hf => ?_⟩
  have := root (NOT l) (by rw [vTrue_not hc]; exact hf)
  rw [litVal_NOT] at this; simpa using this

theorem implied_of {x : Lit} (h : ∀ β, Φ β → litVal β x = true) : Implied Φ [x] :=
  fun β hβ => ⟨x, List.mem_singleton_self _, h β hβ⟩

/-! ### The primitives on the solver itself -/

/-- `learn_congruence_unit` without replacing `marks` and `analyzed`. -/
theorem learnW {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {x : Lit}
    (hx : ActW s x) (himp : Implied Φ [x]) :
    s.LearnPre x ∧ ∀ hp, WOE ex Φ s0 c (s.learnCongruenceUnit x hp).2 ∧ WStep s (s.learnCongruenceUnit x hp).2 ∧
      ((s.learnCongruenceUnit x hp).2.inconsistent = false → LcwOK s → LcwOK (s.learnCongruenceUnit x hp).2) := by
  have H := learnUnitW_spec h s.marks s.analyzed hx himp
  rw [eta_ma s (M := s.marks) (A := s.analyzed) rfl rfl] at H
  refine ⟨H.1, fun hp => ?_⟩
  obtain ⟨m1, m2, wo, ws, -, -, lc⟩ := H.2 hp
  rw [eta_ma _ m1 m2] at wo
  exact ⟨wo, ws, lc⟩

/-- `merge_literals` without replacing `marks` and `analyzed`. -/
theorem mergeW {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {a b : Lit}
    (ha : ActW s a) (hb : ActW s b) (hs : SameVal Φ a b) :
    c.MergePre s a b ∧ ∀ hm, WOE ex Φ s0 (c.mergeLiterals s a b hm).2.1 (c.mergeLiterals s a b hm).2.2 ∧
      WStep s (c.mergeLiterals s a b hm).2.2 ∧ MStepW c (c.mergeLiterals s a b hm).2.1 ∧
      ((c.mergeLiterals s a b hm).2.2.inconsistent = false → LB c s →
        LB (c.mergeLiterals s a b hm).2.1 (c.mergeLiterals s a b hm).2.2) := by
  have H := mergeW_spec h s.marks s.analyzed ha hb hs
  rw [eta_ma s (M := s.marks) (A := s.analyzed) rfl rfl] at H
  refine ⟨H.1, fun hm => ?_⟩
  obtain ⟨m1, m2, wo, ws, ms, lb, -, -⟩ := H.2 hm
  rw [eta_ma _ m1 m2] at wo
  exact ⟨wo, ws, ms, lb⟩

/-! ### Closure frames -/

/-- The closure fields that the gate operations keep. -/
structure CFr (c c' : Closure) : Prop where
  repr : c'.repr = c.repr
  schedule : c'.schedule = c.schedule
  head : c'.head = c.head
  scheduled : c'.scheduled = c.scheduled
  units : c'.units = c.units

theorem CFr.refl (c : Closure) : CFr c c := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem CFr.trans {a b c : Closure} (h1 : CFr a b) (h2 : CFr b c) : CFr a c :=
  ⟨h2.repr.trans h1.repr, h2.schedule.trans h1.schedule, h2.head.trans h1.head, h2.scheduled.trans h1.scheduled,
    h2.units.trans h1.units⟩

theorem CFr.put (c : Closure) (id : Nat) (g : Gate) (h : g.indexed = (c.gates[id]!).indexed) :
    CFr c (c.putGate id g h) := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem CFr.lb {c c' : Closure} {s : Solver} (h : CFr c c') (hb : LB c s) : LB c' s := by
  unfold LB at *; rw [h.head, h.schedule]; exact hb

theorem SStep.refl (c : Closure) : SStep c c := ⟨rfl, rfl, Nat.le_refl _⟩

theorem SStep.trans {a b c : Closure} (h1 : SStep a b) (h2 : SStep b c) : SStep a c :=
  ⟨h2.units.trans h1.units, h2.head.trans h1.head, Nat.le_trans h2.meas h1.meas⟩

theorem CFr.sstep {c c' : Closure} (h : CFr c c') : SStep c c' :=
  ⟨h.units, h.head, by rw [roots_eq h.repr, h.schedule]; exact Nat.le_refl _⟩

theorem wie_cfr {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {c' : Closure}
    (hf : CFr c c') (ht : TableOK c') (hk : GKeep c.gates c'.gates) (ho : c'.occurrences = c.occurrences) :
    WIE ex Φ s0 c' s :=
  wie_keep h hf.repr hf.schedule hf.head hf.scheduled ht hk ho

/-! ### One gate step -/

/-- The facts of one gate step from `(c, s)` to `(c', s')`. -/
structure GS (Φ : (Nat → Bool) → Prop) (s0 : Solver) (c : Closure) (s : Solver) (c' : Closure) (s' : Solver) :
    Prop where
  wo : WO Φ s0 c' s'
  lb : s'.inconsistent = false → LB c' s'
  ss : SStep c c'
  ws : WStep s s'
  sz : c'.gates.size = c.gates.size
  ik : IteKeep c.gates c'.gates

theorem GS.refl {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) (hb : LB c s) : GS Φ s0 c s c s :=
  ⟨⟨fun e => (by rw [h.inc] at e; cases e), fun _ => h⟩, fun _ => hb, SStep.refl c, WStep.refl s, rfl,
    IteKeep.refl _⟩

/-- A closure step in front of a gate step. -/
theorem GS.pre_c {s0 : Solver} {c c1 c' : Closure} {s s' : Solver} (hf : CFr c c1)
    (hsz : c1.gates.size = c.gates.size) (hik : IteKeep c.gates c1.gates) (h : GS Φ s0 c1 s c' s') :
    GS Φ s0 c s c' s' :=
  ⟨h.wo, h.lb, SStep.trans hf.sstep h.ss, h.ws, h.sz.trans hsz, IteKeep.trans hik h.ik⟩

/-- A solver step in front of a gate step. -/
theorem GS.pre_s {s0 : Solver} {c c' : Closure} {s s1 s' : Solver} (hw : WStep s s1) (hc : s1.inconsistent = false)
    (h : GS Φ s0 c s1 c' s') : GS Φ s0 c s c' s' :=
  ⟨h.wo, h.lb, h.ss, WStep.trans hw h.ws hc, h.sz, h.ik⟩

/-- Learning an implied unit, then marking gate `id` as garbage. -/
theorem learnFin {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) (hb : LB c s) (id : Nat) {x : Lit}
    (hx : ActW s x) (himp : Implied Φ [x]) :
    s.LearnPre x ∧ ∀ hp, GS Φ s0 c s (c.finishGate (s.learnCongruenceUnit x hp).2 id true)
      (s.learnCongruenceUnit x hp).2 := by
  obtain ⟨pre, post⟩ := learnW h hx himp
  refine ⟨pre, fun hp => ?_⟩
  obtain ⟨wo, ws, lc⟩ := post hp
  generalize (s.learnCongruenceUnit x hp).2 = t at wo ws lc ⊢
  unfold finishGate
  cases ht : t.inconsistent
  · simp only [Bool.not_false, Bool.and_self, ite_true]
    refine ⟨⟨fun e => (by rw [ht] at e; cases e), fun _ => wie_garbage (wo.2 ht) id⟩, fun _ => ?_,
      (CFr.put _ _ _ _).sstep, ws, putGate_size _ _ _ _, IteKeep.set _ _ _ (fun e => absurd e (by simp))⟩
    have hl : LB c t := fun e => (hb e).imp_left (lc ht)
    exact (CFr.put _ _ _ _).lb hl
  · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
    exact ⟨wo, fun e => (by rw [ht] at e; cases e), SStep.refl c, ws, rfl, IteKeep.refl _⟩

/-- Merging two equivalent literals, then marking gate `id` as garbage. -/
theorem mergeFin {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) (hb : LB c s) (id : Nat) {a b : Lit}
    (ha : ActW s a) (hb' : ActW s b) (hs : SameVal Φ a b) :
    c.MergePre s a b ∧ ∀ hm, GS Φ s0 c s ((c.mergeLiterals s a b hm).2.1.finishGate (c.mergeLiterals s a b hm).2.2 id true)
      (c.mergeLiterals s a b hm).2.2 := by
  obtain ⟨pre, post⟩ := mergeW h ha hb' hs
  refine ⟨pre, fun hm => ?_⟩
  obtain ⟨wo, ws, ms, lb⟩ := post hm
  generalize (c.mergeLiterals s a b hm).2.2 = t at wo ws lb ⊢
  generalize (c.mergeLiterals s a b hm).2.1 = c1 at wo ms lb ⊢
  have hss : SStep c c1 := ⟨ms.units, ms.head, ms.meas⟩
  unfold finishGate
  cases ht : t.inconsistent
  · simp only [Bool.not_false, Bool.and_self, ite_true]
    refine ⟨⟨fun e => (by rw [ht] at e; cases e), fun _ => wie_garbage (wo.2 ht) id⟩, fun _ => ?_,
      SStep.trans hss (CFr.put _ _ _ _).sstep, ws, by rw [markGateGarbage_gates, Array.size_set!, ms.gates], ?_⟩
    · exact (CFr.put _ _ _ _).lb (lb ht hb)
    · rw [markGateGarbage_gates, ms.gates]; exact IteKeep.set _ _ _ (fun e => absurd e (by simp))
  · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
    exact ⟨wo, fun e => (by rw [ht] at e; cases e), hss, ws, by rw [ms.gates], by rw [ms.gates]; exact IteKeep.refl _⟩


/-- The update of a gate with one literal on the right-hand side. -/
theorem updateUnary_spec {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) (hb : LB c s) (id : Nat)
    (hsv : SameVal Φ (c.gates[id]!).lhs (c.gates[id]!).rhs[0]!) (hl : ActW s (c.gates[id]!).lhs)
    (hr : ActW s (c.gates[id]!).rhs[0]!) :
    UnaryPre c s id ∧ ∀ hu, GS Φ s0 c s (c.updateUnary s id hu).1 (c.updateUnary s id hu).2 := by
  have hc := h.inv.inv.core
  have i1 : vTrue (s.value (c.gates[id]!).lhs) = true → Implied Φ [(c.gates[id]!).rhs[0]!] := fun ht =>
    implied_of (fun β hβ => by rw [← hsv β hβ]; exact ((agree h hβ) _).1 ht)
  have i2 : vFalse (s.value (c.gates[id]!).lhs) = true → Implied Φ [NOT (c.gates[id]!).rhs[0]!] := fun hf =>
    implied_of (fun β hβ => by rw [litVal_NOT, ← hsv β hβ, ((agree h hβ) _).2 hf]; rfl)
  refine ⟨⟨fun h1 => (learnFin h hb id hr (i1 h1)).1, fun _ h2 => (learnFin h hb id (actW_not hc hr) (i2 h2)).1,
    fun _ _ => (mergeFin h hb id hl hr hsv).1⟩, fun hu => ?_⟩
  unfold updateUnary
  dsimp only
  split
  · rename_i h1; exact (learnFin h hb id hr (i1 h1)).2 _
  · split
    · rename_i h1 h2; exact (learnFin h hb id (actW_not hc hr) (i2 h2)).2 _
    · exact (mergeFin h hb id hl hr hsv).2 _

/-! ### Lookups -/

theorem lazyRemove_cfr (c : Closure) (pos id : Nat) (h : c.table[pos]! = id + 2) : CFr c (c.lazyRemove pos id h) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem findLoop_cfr (tag : Nat) (hash : UInt32) (lits : Array Lit) (except : Option Nat) (start : Nat)
    (c : Closure) (k : Nat) : CFr c (findLoop tag hash lits except start c k).2 := by
  rw [findLoop]
  split
  · dsimp only
    split
    · exact CFr.refl c
    split
    · split
      · exact findLoop_cfr tag hash lits except start c (k + 1)
      · exact CFr.refl c
    split
    · split
      · exact CFr.trans (lazyRemove_cfr _ _ _ _) (findLoop_cfr tag hash lits except start _ (k + 1))
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    split
    · exact CFr.refl c
    · split
      · exact findLoop_cfr tag hash lits except start c (k + 1)
      · exact CFr.refl c
  · exact CFr.refl c
termination_by c.table.size - k
decreasing_by
  all_goals first
    | omega
    | (simp only [lazyRemove_size] at *; omega)

theorem findGate_cfr (c : Closure) (s : Solver) (tag : Nat) (hash : UInt32) (lits : Array Lit)
    (except : Option Nat) : CFr c (c.findGate s tag hash lits except).2.1 := by
  unfold findGate
  split
  · exact CFr.refl c
  · dsimp only
    have h := findLoop_cfr tag hash lits except (reduceHash hash c.table.size) c 0
    generalize findLoop tag hash lits except (reduceHash hash c.table.size) c 0 = r at h ⊢
    obtain ⟨o, c'⟩ := r
    cases o <;> exact h

/-- The facts of the lookup of gate `id` with tag `T`. -/
structure FindR (T : Nat) (c : Closure) (s : Solver) (id : Nat)
    (r : Array Lit × UInt32 × Option Nat × Closure × Solver) : Prop where
  perm : r.1.toList.Perm (c.gates[id]!).rhs.toList
  find : FindOK T r.1 (some id) c (r.2.2.1, r.2.2.2.1)
  cfr : CFr c r.2.2.2.1
  st : ∃ st, r.2.2.2.2 = { s with stats := st }

theorem findAndLits_spec (c : Closure) (s : Solver) (id : Nat) (ht : TableOK c) :
    FindR AND_GATE c s id (c.findAndLits s (c.gates[id]!).rhs (some id)) := by
  have hf := findGate_spec c s AND_GATE (c.hashLits AND_GATE (sortLits (c.gates[id]!).rhs))
    (sortLits (c.gates[id]!).rhs) (some id) ht
  have hc := findGate_cfr c s AND_GATE (c.hashLits AND_GATE (sortLits (c.gates[id]!).rhs))
    (sortLits (c.gates[id]!).rhs) (some id)
  unfold findAndLits
  dsimp only
  generalize c.findGate s AND_GATE (c.hashLits AND_GATE (sortLits (c.gates[id]!).rhs))
    (sortLits (c.gates[id]!).rhs) (some id) = x at hf hc ⊢
  obtain ⟨g, c', s'⟩ := x
  refine ⟨sortLits_perm _, hf.1, hc, ?_⟩
  rcases hf.2 with e | e <;> (dsimp only at e; subst e) <;> cases g
  all_goals exact ⟨_, rfl⟩

theorem findXorLits_spec (c : Closure) (s : Solver) (id : Nat) (ht : TableOK c) :
    FindR XOR_GATE c s id (c.findXorLits s (c.gates[id]!).rhs (some id)) := by
  have hf := findGate_spec c s XOR_GATE (c.hashLits XOR_GATE (sortLits (c.gates[id]!).rhs))
    (sortLits (c.gates[id]!).rhs) (some id) ht
  have hc := findGate_cfr c s XOR_GATE (c.hashLits XOR_GATE (sortLits (c.gates[id]!).rhs))
    (sortLits (c.gates[id]!).rhs) (some id)
  unfold findXorLits
  dsimp only
  generalize c.findGate s XOR_GATE (c.hashLits XOR_GATE (sortLits (c.gates[id]!).rhs))
    (sortLits (c.gates[id]!).rhs) (some id) = x at hf hc ⊢
  obtain ⟨g, c', s'⟩ := x
  refine ⟨sortLits_perm _, hf.1, hc, ?_⟩
  rcases hf.2 with e | e <;> (dsimp only at e; subst e) <;> cases g
  all_goals exact ⟨_, rfl⟩

theorem removeGate_cfr (c : Closure) (id : Nat) : CFr c (c.removeGate id) := by
  unfold removeGate; dsimp only; split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact CFr.refl c

theorem indexGate_cfr (c : Closure) (s : Solver) (id : Nat) : CFr c (c.indexGate s id).1 := by
  have h0 : CFr c (if c.isFull then c.resize else c) := by
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact CFr.refl c
  unfold indexGate; dsimp only; split
  · exact CFr.trans h0 ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact h0

theorem reindexGate_cfr (c : Closure) (s : Solver) (id : Nat) (hash : UInt32) : CFr c (c.reindexGate s id hash).1 := by
  unfold reindexGate; dsimp only
  exact CFr.trans (removeGate_cfr c id) (CFr.trans (CFr.put _ _ _ _) (indexGate_cfr _ _ _))


/-! ### The gate after a lookup -/

/-- A live AND or XOR gate of a closure with the invariant is a valid new gate. -/
theorem gnew_of {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {id : Nat}
    (hid : id < c.gates.size) (hl : (c.gates[id]!).garbage = false)
    (ht : (c.gates[id]!).tag = AND_GATE ∨ (c.gates[id]!).tag = XOR_GATE) : GNew Φ s c.gates[id]! :=
  ⟨(h.ci.gates id hid hl).1, (h.lits id hid hl).1, (h.lits id hid hl).2, ht, fun e => h.xnd id hid hl e⟩

/-- A gate with the same fields and a permuted right-hand side. -/
theorem GNew.perm {s : Solver} {g g' : Gate} (h : GNew Φ s g) (hl : g'.lhs = g.lhs) (ht : g'.tag = g.tag)
    (hp : g'.rhs.toList.Perm g.rhs.toList) : GNew Φ s g' := by
  refine ⟨fun β hβ => ?_, by rw [hl]; exact h.lhs, fun x hx => h.rhs x (hp.mem_iff.mp hx), by rw [ht]; exact h.tag,
    fun e => hp.nodup_iff.mpr (h.xnd (by rw [← ht]; exact e))⟩
  have := h.sem β hβ
  unfold GateSem at *
  rw [hl, ht, this]
  rcases h.tag with e | e <;> rw [e]
  · exact (gateOut_and_perm β hp).symm
  · exact (gateOut_xor_perm β hp).symm

/-- The facts of the closure after storing the sorted literals of a lookup in gate `id`. -/
structure MSet (Φ : (Nat → Bool) → Prop) (s0 : Solver) (c : Closure) (s : Solver) (T id : Nat) (c2 : Closure)
    (s1 : Solver) : Prop where
  wi : WI Φ s0 c2 s1
  lb : LB c2 s1
  cfr : CFr c c2
  sz : c2.gates.size = c.gates.size
  ik : IteKeep c.gates c2.gates
  tag : (c2.gates[id]!).tag = T
  live : (c2.gates[id]!).garbage = false
  inc : s1.inconsistent = false
  ws : WStep s s1

theorem matchSet {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) (hb : LB c s) {T id : Nat}
    {r : Array Lit × UInt32 × Option Nat × Closure × Solver} (hid : id < c.gates.size)
    (hl : (c.gates[id]!).garbage = false) (ht : (c.gates[id]!).tag = T) (hT : T = AND_GATE ∨ T = XOR_GATE)
    (hr : FindR T c s id r) :
    MSet Φ s0 c s T id (r.2.2.2.1.setGateRhs id r.1) r.2.2.2.2 ∧
      (r.2.2.2.1.setGateRhs id r.1).gates[id]!.rhs = r.1 ∧
      ∀ j, j ≠ id → (r.2.2.2.1.setGateRhs id r.1).gates[j]! = r.2.2.2.1.gates[j]! := by
  obtain ⟨st, est⟩ := hr.st
  obtain ⟨f1, f2, f3, f4, -⟩ := hr.find
  have h1 : WI Φ s0 c r.2.2.2.2 := by rw [est]; exact wie_stats h st
  have h2 : WI Φ s0 r.2.2.2.1 r.2.2.2.2 := wie_cfr h1 hr.cfr f3 f2 f4
  have hid' : id < r.2.2.2.1.gates.size := by rw [f2.size]; exact hid
  have hg : GNew Φ r.2.2.2.2 { r.2.2.2.1.gates[id]! with rhs := r.1 } :=
    (gnew_of h1 hid hl (by rw [ht]; exact hT)).perm (f2.lhs id) (f2.tag id) hr.perm
  have e2 : r.2.2.2.1.setGateRhs id r.1 = r.2.2.2.1.putGate id { r.2.2.2.1.gates[id]! with rhs := r.1 } rfl := rfl
  have hg2 : (r.2.2.2.1.setGateRhs id r.1).gates[id]! = { r.2.2.2.1.gates[id]! with rhs := r.1 } := by
    rw [e2]; exact gates_put_self _ _ _ _ hid'
  have hcf : CFr c (r.2.2.2.1.setGateRhs id r.1) := by rw [e2]; exact CFr.trans hr.cfr (CFr.put _ _ _ _)
  have hw : WStep s r.2.2.2.2 := by rw [est]; exact WStep.stats s st
  refine ⟨⟨by rw [e2]; exact wie_put h2 id { r.2.2.2.1.gates[id]! with rhs := r.1 } rfl (fun _ => Or.inr hg),
    by rw [est]; exact lb_stats (hcf.lb hb) st, hcf,
    by rw [e2, putGate_size, f2.size], ?_, by rw [hg2]; exact (f2.tag id).trans ht,
    by rw [hg2]; exact (f2.garbage id).trans hl, by rw [est]; exact h.inc, hw⟩, by rw [hg2], fun j hj => ?_⟩
  · rw [e2, putGate_gates]
    exact IteKeep.trans (IteKeep.of_keep f2) (IteKeep.set _ _ _ (fun _ => hg.ne_ite))
  · rw [e2]; exact gates_put_ne _ _ _ _ _ (Ne.symm hj)

/-- A lookup that found a gate: the left-hand sides are merged and gate `id` becomes garbage. -/
theorem matchSome {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) (hb : LB c s) {T id : Nat}
    {r : Array Lit × UInt32 × Option Nat × Closure × Solver} (hid : id < c.gates.size)
    (hl : (c.gates[id]!).garbage = false) (ht : (c.gates[id]!).tag = T) (hT : T = AND_GATE ∨ T = XOR_GATE)
    (hr : FindR T c s id r) {k : Nat} (hh : r.2.2.1 = some k) :
    (r.2.2.2.1.setGateRhs id r.1).MergePre r.2.2.2.2 (r.2.2.2.1.setGateRhs id r.1).gates[id]!.lhs
      (r.2.2.2.1.setGateRhs id r.1).gates[k]!.lhs ∧ ∀ hm,
      GS Φ s0 c s (((r.2.2.2.1.setGateRhs id r.1).mergeLiterals r.2.2.2.2 (r.2.2.2.1.setGateRhs id r.1).gates[id]!.lhs
          (r.2.2.2.1.setGateRhs id r.1).gates[k]!.lhs hm).2.1.finishGate
          ((r.2.2.2.1.setGateRhs id r.1).mergeLiterals r.2.2.2.2 (r.2.2.2.1.setGateRhs id r.1).gates[id]!.lhs
            (r.2.2.2.1.setGateRhs id r.1).gates[k]!.lhs hm).2.2 id true)
        ((r.2.2.2.1.setGateRhs id r.1).mergeLiterals r.2.2.2.2 (r.2.2.2.1.setGateRhs id r.1).gates[id]!.lhs
          (r.2.2.2.1.setGateRhs id r.1).gates[k]!.lhs hm).2.2 := by
  obtain ⟨M, hrhs, hne⟩ := matchSet h hb hid hl ht hT hr
  obtain ⟨k1, k2, k3, k4, k5⟩ := hr.find.2.2.2.2 k hh
  have hki : k ≠ id := fun e => k5 (by rw [e])
  have ek := hne k hki
  have hk' : k < (r.2.2.2.1.setGateRhs id r.1).gates.size := by rw [M.sz, ← hr.find.2.1.size]; exact k1
  have hid2 : id < (r.2.2.2.1.setGateRhs id r.1).gates.size := by rw [M.sz]; exact hid
  have hkl : ((r.2.2.2.1.setGateRhs id r.1).gates[k]!).garbage = false := by rw [ek]; exact k2
  have hsv : SameVal Φ (r.2.2.2.1.setGateRhs id r.1).gates[id]!.lhs (r.2.2.2.1.setGateRhs id r.1).gates[k]!.lhs :=
    fun β hβ => gateSem_congr ((M.wi.ci.gates id hid2 M.live).1 β hβ) ((M.wi.ci.gates k hk' hkl).1 β hβ)
      (by rw [M.tag, ek, k3]) (by rw [hrhs, ek, k4])
  obtain ⟨pre, post⟩ := mergeFin M.wi M.lb id (M.wi.lits id hid2 M.live).1 (M.wi.lits k hk' hkl).1 hsv
  exact ⟨pre, fun hm => GS.pre_s M.ws M.inc (GS.pre_c M.cfr M.sz M.ik (post hm))⟩

/-- A lookup that found no gate: gate `id` is indexed again. -/
theorem matchNone {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) (hb : LB c s) {T id : Nat}
    {r : Array Lit × UInt32 × Option Nat × Closure × Solver} (hid : id < c.gates.size)
    (hl : (c.gates[id]!).garbage = false) (ht : (c.gates[id]!).tag = T) (hT : T = AND_GATE ∨ T = XOR_GATE)
    (hr : FindR T c s id r) (hash : UInt32) :
    GS Φ s0 c s ((r.2.2.2.1.setGateRhs id r.1).reindexGate r.2.2.2.2 id hash).1
        ((r.2.2.2.1.setGateRhs id r.1).reindexGate r.2.2.2.2 id hash).2 ∧
      ((r.2.2.2.1.setGateRhs id r.1).reindexGate r.2.2.2.2 id hash).2.inconsistent = false ∧
      (((r.2.2.2.1.setGateRhs id r.1).reindexGate r.2.2.2.2 id hash).1.gates[id]!).tag = T ∧
      (((r.2.2.2.1.setGateRhs id r.1).reindexGate r.2.2.2.2 id hash).1.gates[id]!).garbage = false := by
  obtain ⟨M, -, -⟩ := matchSet h hb hid hl ht hT hr
  have hid2 : id < (r.2.2.2.1.setGateRhs id r.1).gates.size := by rw [M.sz]; exact hid
  obtain ⟨g1, g2, g3, g4, g5⟩ := reindexGate_fields (r.2.2.2.1.setGateRhs id r.1) r.2.2.2.2 id hash
  have hcf := reindexGate_cfr (r.2.2.2.1.setGateRhs id r.1) r.2.2.2.2 id hash
  generalize (r.2.2.2.1.setGateRhs id r.1).reindexGate r.2.2.2.2 id hash = x at g1 g2 g3 g4 g5 hcf ⊢
  obtain ⟨c3, s3⟩ := x
  dsimp only at g1 g2 g3 g4 g5 hcf ⊢
  have w3 : WI Φ s0 c3 r.2.2.2.2 := wie_cfr M.wi hcf (g3 hid2 M.wi.ci.tab) g2 g4
  have hw : WStep r.2.2.2.2 s3 ∧ WI Φ s0 c3 s3 ∧ s3.inconsistent = false ∧ LB c3 s3 := by
    rcases g5 with e | e <;> subst e
    · exact ⟨WStep.refl _, w3, M.inc, hcf.lb M.lb⟩
    · exact ⟨WStep.oor _ _, wie_oor w3 _, M.inc, lb_oor (hcf.lb M.lb) _⟩
  obtain ⟨hw, w4, hi, hl4⟩ := hw
  refine ⟨⟨⟨fun e => (by rw [hi] at e; cases e), fun _ => w4⟩, fun _ => hl4, SStep.trans M.cfr.sstep hcf.sstep,
    WStep.trans M.ws hw M.inc, by rw [g2.size, M.sz], IteKeep.trans M.ik (IteKeep.of_keep g2)⟩, hi,
    by rw [g2.tag]; exact M.tag, by rw [g2.garbage]; exact M.live⟩


/-! ### Updating AND and XOR gates -/

theorem toList_one {a : Array Lit} (h : a.size = 1) : a.toList = [a[0]!] := by
  obtain ⟨l⟩ := a
  rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp at h
  · rfl
  · simp at h

theorem toList_zero {a : Array Lit} (h : a.size = 0) : a.toList = [] := by
  obtain ⟨l⟩ := a
  rcases l with _ | ⟨x, t⟩
  · rfl
  · simp at h

/-- The output of an AND or XOR gate with one input is that input. -/
theorem unary_sem {β : Nat → Bool} {g : Gate} (ht : g.tag = AND_GATE ∨ g.tag = XOR_GATE) (hs : g.rhs.size = 1)
    (hg : GateSem β g) : litVal β g.lhs = litVal β g.rhs[0]! := by
  unfold GateSem at hg
  rw [hg]
  rcases ht with e | e <;> rw [e]
  · rw [GateSemProof.gateOut_and, toList_one hs]; simp
  · rw [GateSemProof.gateOut_xor, toList_one hs]; simp [parity]

theorem unary_facts {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {id : Nat}
    (hid : id < c.gates.size) (hl : (c.gates[id]!).garbage = false)
    (ht : (c.gates[id]!).tag = AND_GATE ∨ (c.gates[id]!).tag = XOR_GATE) (hs : (c.gates[id]!.rhs.size == 1) = true) :
    SameVal Φ (c.gates[id]!).lhs (c.gates[id]!).rhs[0]! ∧ ActW s (c.gates[id]!).rhs[0]! := by
  have hs' : (c.gates[id]!).rhs.size = 1 := by simpa using hs
  refine ⟨fun β hβ => unary_sem ht hs' ((h.ci.gates id hid hl).1 β hβ), (h.lits id hid hl).2 _ ?_⟩
  rw [toList_one hs']; exact List.mem_singleton_self _

theorem GS.garbage {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) (hb : LB c s) (id : Nat) :
    GS Φ s0 c s (c.markGateGarbage id) s :=
  ⟨⟨fun e => (by rw [h.inc] at e; cases e), fun _ => wie_garbage h id⟩, fun _ => (CFr.put _ _ _ _).lb hb,
    (CFr.put _ _ _ _).sstep, WStep.refl s, putGate_size _ _ _ _, IteKeep.set _ _ _ (fun e => absurd e (by simp))⟩

/-- `update_and_gate` on a live AND gate (no clashing literal). -/
theorem updateAnd_spec {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) (hb : LB c s) {id : Nat}
    (hid : id < c.gates.size) (hl : (c.gates[id]!).garbage = false) (ht : (c.gates[id]!).tag = AND_GATE) {f : Lit}
    (hf : f ≠ INVALID_LIT → Implied Φ [NOT (c.gates[id]!).lhs]) :
    UpdateAndPre c s id f INVALID_LIT ∧
      ∀ hp, GS Φ s0 c s (c.updateAndGate s id f INVALID_LIT hp).1 (c.updateAndGate s id f INVALID_LIT hp).2 := by
  have hc := h.inv.inv.core
  have hL := h.lits id hid hl
  have hfa : (f != INVALID_LIT || INVALID_LIT != INVALID_LIT) = true → f ≠ INVALID_LIT := by
    intro e; simpa using e
  have hfr := findAndLits_spec c s id h.ci.tab
  refine ⟨⟨fun h1 => (learnFin h hb id (actW_not hc hL.1) (hf (hfa h1))).1,
    fun _ h2 => (updateUnary_spec h hb id (unary_facts h hid hl (Or.inl ht) h2).1 hL.1
      (unary_facts h hid hl (Or.inl ht) h2).2).1,
    fun _ _ k hh => (matchSome h hb hid hl ht (Or.inl rfl) hfr hh).1⟩, fun hp => ?_⟩
  unfold updateAndGate
  dsimp only
  split
  · rename_i h1; exact (learnFin h hb id (actW_not hc hL.1) (hf (hfa h1))).2 _
  split
  · rename_i h1 h2
    exact (updateUnary_spec h hb id (unary_facts h hid hl (Or.inl ht) h2).1 hL.1
      (unary_facts h hid hl (Or.inl ht) h2).2).2 _
  split
  · rename_i k hh; exact (matchSome h hb hid hl ht (Or.inl rfl) hfr hh).2 _
  · exact (matchNone h hb hid hl ht (Or.inl rfl) hfr _).1

/-- `update_xor_gate` on a live XOR gate. -/
theorem updateXor_spec {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) (hb : LB c s) {id : Nat}
    (hid : id < c.gates.size) (hl : (c.gates[id]!).garbage = false) (ht : (c.gates[id]!).tag = XOR_GATE) :
    UpdateXorPre c s id ∧ ∀ hp, GS Φ s0 c s (c.updateXorGate s id hp).1 (c.updateXorGate s id hp).2 := by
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
  refine ⟨⟨fun h1 => (learnFin h hb id (actW_not hc hL.1) (i0 h1)).1,
    fun _ h2 => (updateUnary_spec h hb id (unary_facts h hid hl (Or.inr ht) h2).1 hL.1
      (unary_facts h hid hl (Or.inr ht) h2).2).1,
    fun _ _ k hh => (matchSome h hb hid hl ht (Or.inr rfl) hfr hh).1⟩, fun hp => ?_⟩
  unfold updateXorGate
  dsimp only
  split
  · rename_i h1; exact (learnFin h hb id (actW_not hc hL.1) (i0 h1)).2 _
  split
  · rename_i h1 h2
    exact (updateUnary_spec h hb id (unary_facts h hid hl (Or.inr ht) h2).1 hL.1
      (unary_facts h hid hl (Or.inr ht) h2).2).2 _
  split
  · rename_i k hh; exact (matchSome h hb hid hl ht (Or.inr rfl) hfr hh).2 _
  · exact (matchNone h hb hid hl ht (Or.inr rfl) hfr _).1


/-! ### Simplifying AND gates -/

/-- `simplify_and_gate` after `skip_and_gate`, on a live AND gate. -/
theorem simplifyAnd_core {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) (hb : LB c s) {id : Nat}
    (hid : id < c.gates.size) (hl : (c.gates[id]!).garbage = false) (ht : (c.gates[id]!).tag = AND_GATE) :
    UpdateAndPre (c.setGateLits id (c.gates[id]!).lhs (c.gates[id]!).tag
        (shrinkAndRhs (simplifyAndLoop s (c.gates[id]!).rhs 0 #[] INVALID_LIT).1
          (simplifyAndLoop s (c.gates[id]!).rhs 0 #[] INVALID_LIT).2 INVALID_LIT)) s id
        (simplifyAndLoop s (c.gates[id]!).rhs 0 #[] INVALID_LIT).2 INVALID_LIT ∧ ∀ hp,
      GS Φ s0 c s ((c.setGateLits id (c.gates[id]!).lhs (c.gates[id]!).tag
        (shrinkAndRhs (simplifyAndLoop s (c.gates[id]!).rhs 0 #[] INVALID_LIT).1
          (simplifyAndLoop s (c.gates[id]!).rhs 0 #[] INVALID_LIT).2 INVALID_LIT)).updateAndGate s id
          (simplifyAndLoop s (c.gates[id]!).rhs 0 #[] INVALID_LIT).2 INVALID_LIT hp).1
        ((c.setGateLits id (c.gates[id]!).lhs (c.gates[id]!).tag
          (shrinkAndRhs (simplifyAndLoop s (c.gates[id]!).rhs 0 #[] INVALID_LIT).1
            (simplifyAndLoop s (c.gates[id]!).rhs 0 #[] INVALID_LIT).2 INVALID_LIT)).updateAndGate s id
          (simplifyAndLoop s (c.gates[id]!).rhs 0 #[] INVALID_LIT).2 INVALID_LIT hp).2 := by
  have hL := h.lits id hid hl
  have hsm : ∀ x ∈ (c.gates[id]!).rhs.toList, Small x := fun x hx => actW_small h.inv.inv.ws.varsBound (hL.2 x hx)
  obtain ⟨k1, k2, -⟩ := simplifyAndLoop_lits s h.inv.inv.core.domain (c.gates[id]!).rhs hsm
  generalize hK : shrinkAndRhs (simplifyAndLoop s (c.gates[id]!).rhs 0 #[] INVALID_LIT).1
    (simplifyAndLoop s (c.gates[id]!).rhs 0 #[] INVALID_LIT).2 INVALID_LIT = K at k1 ⊢
  have hsem : ∀ β, Φ β → gateOut β AND_GATE K = gateOut β AND_GATE (c.gates[id]!).rhs := fun β hβ => by
    rw [← hK]; exact simplifyAndLoop_sem s β (agree h hβ) _ hsm
  generalize (simplifyAndLoop s (c.gates[id]!).rhs 0 #[] INVALID_LIT).2 = F at k2 ⊢
  have hnew : GNew Φ s { c.gates[id]! with lhs := (c.gates[id]!).lhs, tag := (c.gates[id]!).tag, rhs := K } := by
    refine ⟨fun β hβ => ?_, hL.1, fun x hx => hL.2 x (k1 x hx), Or.inl ht,
      fun e => absurd (ht.symm.trans e) and_ne_xor⟩
    have := (h.ci.gates id hid hl).1 β hβ
    unfold GateSem at *
    show litVal β (c.gates[id]!).lhs = gateOut β (c.gates[id]!).tag K
    rw [this, ht, hsem β hβ]
  have hid' : id < c.gates.size := hid
  have hg1 : (c.setGateLits id (c.gates[id]!).lhs (c.gates[id]!).tag K).gates[id]! =
      { c.gates[id]! with lhs := (c.gates[id]!).lhs, tag := (c.gates[id]!).tag, rhs := K } :=
    gates_put_self _ _ _ _ hid'
  have w1 : WI Φ s0 (c.setGateLits id (c.gates[id]!).lhs (c.gates[id]!).tag K) s :=
    wie_put h id { c.gates[id]! with lhs := (c.gates[id]!).lhs, tag := (c.gates[id]!).tag, rhs := K } rfl
      (fun _ => Or.inr hnew)
  have hcf : CFr c (c.setGateLits id (c.gates[id]!).lhs (c.gates[id]!).tag K) := CFr.put _ _ _ _
  have hik : IteKeep c.gates (c.setGateLits id (c.gates[id]!).lhs (c.gates[id]!).tag K).gates :=
    IteKeep.set _ _ _ (fun _ => hnew.ne_ite)
  have hsz : (c.setGateLits id (c.gates[id]!).lhs (c.gates[id]!).tag K).gates.size = c.gates.size :=
    putGate_size _ _ _ _
  have hf : F ≠ INVALID_LIT → Implied Φ [NOT (c.setGateLits id (c.gates[id]!).lhs (c.gates[id]!).tag K).gates[id]!.lhs] :=
    fun hne => implied_of fun β hβ => by
      rw [hg1, litVal_NOT]
      obtain ⟨hv, hm⟩ := k2 hne
      have := (h.ci.gates id hid hl).1 β hβ
      unfold GateSem at this
      show (!litVal β (c.gates[id]!).lhs) = true
      rw [this, ht, GateSemProof.gateOut_and, GateSemProof.all_false_of_mem hm ((agree h hβ _).2 hv)]; rfl
  obtain ⟨pre, post⟩ := updateAnd_spec w1 (hcf.lb hb) (by rw [hsz]; exact hid) (by rw [hg1]; exact hl)
    (by rw [hg1]; exact ht) hf
  exact ⟨pre, fun hp => GS.pre_c hcf hsz hik (post hp)⟩

/-- `simplify_and_gate`. -/
theorem simplifyAnd_spec {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) (hb : LB c s) {id : Nat}
    (hid : id < c.gates.size) (ht : (c.gates[id]!).tag = AND_GATE) :
    SimplifyAndPre c s id ∧ ∀ hp, GS Φ s0 c s (c.simplifyAndGate s id hp).1 (c.simplifyAndGate s id hp).2 := by
  by_cases hg : (c.gates[id]!).garbage = true
  · have e : c.skipAndGate s id = (true, c) := by unfold skipAndGate; dsimp only; rw [ite_eq_left hg]
    refine ⟨fun hs => absurd (by rw [e]) hs, fun hp => ?_⟩
    unfold simplifyAndGate
    dsimp only
    split
    · rw [e]; exact GS.refl h hb
    · rename_i hs; rw [e] at hs; exact absurd rfl hs
  have hl : (c.gates[id]!).garbage = false := by simpa using hg
  by_cases hv : vTrue (s.value (c.gates[id]!).lhs) = true
  · have e : c.skipAndGate s id = (true, c.markGateGarbage id) := by
      unfold skipAndGate; dsimp only; rw [ite_eq_right hg, ite_eq_left hv]
    refine ⟨fun hs => absurd (by rw [e]) hs, fun hp => ?_⟩
    unfold simplifyAndGate
    dsimp only
    split
    · rw [e]; exact GS.garbage h hb id
    · rename_i hs; rw [e] at hs; exact absurd rfl hs
  have e : c.skipAndGate s id = (false, c) := by
    unfold skipAndGate; dsimp only; rw [ite_eq_right hg, ite_eq_right hv]
  have key : ∀ X : Closure, X = c →
      UpdateAndPre (X.setGateLits id (X.gates[id]!).lhs (X.gates[id]!).tag
        (shrinkAndRhs (simplifyAndLoop s (X.gates[id]!).rhs 0 #[] INVALID_LIT).1
          (simplifyAndLoop s (X.gates[id]!).rhs 0 #[] INVALID_LIT).2 INVALID_LIT)) s id
        (simplifyAndLoop s (X.gates[id]!).rhs 0 #[] INVALID_LIT).2 INVALID_LIT ∧ ∀ hp,
      GS Φ s0 c s ((X.setGateLits id (X.gates[id]!).lhs (X.gates[id]!).tag
        (shrinkAndRhs (simplifyAndLoop s (X.gates[id]!).rhs 0 #[] INVALID_LIT).1
          (simplifyAndLoop s (X.gates[id]!).rhs 0 #[] INVALID_LIT).2 INVALID_LIT)).updateAndGate s id
          (simplifyAndLoop s (X.gates[id]!).rhs 0 #[] INVALID_LIT).2 INVALID_LIT hp).1
        ((X.setGateLits id (X.gates[id]!).lhs (X.gates[id]!).tag
          (shrinkAndRhs (simplifyAndLoop s (X.gates[id]!).rhs 0 #[] INVALID_LIT).1
            (simplifyAndLoop s (X.gates[id]!).rhs 0 #[] INVALID_LIT).2 INVALID_LIT)).updateAndGate s id
          (simplifyAndLoop s (X.gates[id]!).rhs 0 #[] INVALID_LIT).2 INVALID_LIT hp).2 := by
    intro X eX; subst eX; exact simplifyAnd_core h hb hid hl ht
  have e2 : (c.skipAndGate s id).2 = c := by rw [e]
  refine ⟨fun _ => (key _ e2).1, fun hp => ?_⟩
  unfold simplifyAndGate
  dsimp only
  split
  · rename_i hs; rw [e] at hs; cases hs
  · exact (key _ e2).2 _

/-! ### Simplifying XOR gates -/

theorem sXor_list (s : Solver) (rhs : Array Lit) (i : Nat) (kept : Array Lit) (neg : Bool) :
    (simplifyXorLoop s rhs i kept neg).1.toList =
      kept.toList ++ (rhs.toList.drop i).filter (fun x => s.value x == 0) := by
  fun_induction simplifyXorLoop s rhs i kept neg with
  | case1 i kept neg hi lit v neg' ih =>
    simp only [dite_eq_ite] at ih
    rw [ih, GateSemProof.drop_cons rhs i hi]
    by_cases e : (s.value rhs[i]! == 0) = true
    · simp only [v, lit, e, ite_true, Array.toList_push, List.filter_cons, List.append_assoc, List.singleton_append]
    · simp only [v, lit, e, Bool.false_eq_true, ite_false, List.filter_cons]
  | case2 i kept neg hi => rw [GateSemProof.drop_size rhs i hi]; simp

theorem simplifyXorLoop_sub (s : Solver) (rhs : Array Lit) :
    (simplifyXorLoop s rhs 0 #[] false).1.toList.Sublist rhs.toList := by
  rw [sXor_list]; simp only [List.drop_zero, List.nil_append]; exact List.filter_sublist

/-- `simplify_xor_gate` on a live XOR gate. -/
theorem simplifyXor_core {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) (hb : LB c s) {id : Nat}
    (hid : id < c.gates.size) (hl : (c.gates[id]!).garbage = false) (ht : (c.gates[id]!).tag = XOR_GATE) :
    UpdateXorPre (c.setGateLits id (if (simplifyXorLoop s (c.gates[id]!).rhs 0 #[] false).2 then
        NOT (c.gates[id]!).lhs else (c.gates[id]!).lhs) (c.gates[id]!).tag
        (simplifyXorLoop s (c.gates[id]!).rhs 0 #[] false).1) s id ∧ ∀ hp,
      GS Φ s0 c s ((c.setGateLits id (if (simplifyXorLoop s (c.gates[id]!).rhs 0 #[] false).2 then
        NOT (c.gates[id]!).lhs else (c.gates[id]!).lhs) (c.gates[id]!).tag
        (simplifyXorLoop s (c.gates[id]!).rhs 0 #[] false).1).updateXorGate s id hp).1
        ((c.setGateLits id (if (simplifyXorLoop s (c.gates[id]!).rhs 0 #[] false).2 then
        NOT (c.gates[id]!).lhs else (c.gates[id]!).lhs) (c.gates[id]!).tag
        (simplifyXorLoop s (c.gates[id]!).rhs 0 #[] false).1).updateXorGate s id hp).2 := by
  have hc := h.inv.inv.core
  have hL := h.lits id hid hl
  have hsub := simplifyXorLoop_sub s (c.gates[id]!).rhs
  have hk := simplifyXorLoop_lits s (c.gates[id]!).rhs
  have hsem : ∀ β, Φ β → gateOut β XOR_GATE (c.gates[id]!).rhs =
      (gateOut β XOR_GATE (simplifyXorLoop s (c.gates[id]!).rhs 0 #[] false).1 ^^
        (simplifyXorLoop s (c.gates[id]!).rhs 0 #[] false).2) := fun β hβ =>
    simplifyXorLoop_sem s β (agree h hβ) hc.domain _
  generalize simplifyXorLoop s (c.gates[id]!).rhs 0 #[] false = kn at hsub hk hsem ⊢
  obtain ⟨K, N⟩ := kn
  dsimp only at hsub hk hsem ⊢
  generalize hLd : (if N = true then NOT (c.gates[id]!).lhs else (c.gates[id]!).lhs) = L
  have hnew : GNew Φ s { c.gates[id]! with lhs := L, tag := (c.gates[id]!).tag, rhs := K } := by
    refine ⟨fun β hβ => ?_, ?_, fun x hx => hL.2 x (hk x hx).1, Or.inr ht,
      fun _ => hsub.nodup (h.xnd id hid hl ht)⟩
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
  have hg1 : (c.setGateLits id L (c.gates[id]!).tag K).gates[id]! =
      { c.gates[id]! with lhs := L, tag := (c.gates[id]!).tag, rhs := K } :=
    gates_put_self _ _ _ _ hid
  have w1 : WI Φ s0 (c.setGateLits id L (c.gates[id]!).tag K) s :=
    wie_put h id { c.gates[id]! with lhs := L, tag := (c.gates[id]!).tag, rhs := K } rfl (fun _ => Or.inr hnew)
  have hcf : CFr c (c.setGateLits id L (c.gates[id]!).tag K) := CFr.put _ _ _ _
  have hsz : (c.setGateLits id L (c.gates[id]!).tag K).gates.size = c.gates.size := putGate_size _ _ _ _
  obtain ⟨pre, post⟩ := updateXor_spec w1 (hcf.lb hb) (by rw [hsz]; exact hid) (by rw [hg1]; exact hl)
    (by rw [hg1]; exact ht)
  exact ⟨pre, fun hp => GS.pre_c hcf hsz (IteKeep.set _ _ _ (fun _ => hnew.ne_ite)) (post hp)⟩

/-- `simplify_xor_gate`. -/
theorem simplifyXor_spec {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) (hb : LB c s) {id : Nat}
    (hid : id < c.gates.size) (ht : (c.gates[id]!).garbage = false → (c.gates[id]!).tag = XOR_GATE) :
    SimplifyXorPre c s id ∧ ∀ hp, GS Φ s0 c s (c.simplifyXorGate s id hp).1 (c.simplifyXorGate s id hp).2 := by
  refine ⟨fun hg => (simplifyXor_core h hb hid (by simpa using hg) (ht (by simpa using hg))).1, fun hp => ?_⟩
  unfold simplifyXorGate
  dsimp only
  split
  · exact GS.refl h hb
  · rename_i hg
    exact (simplifyXor_core h hb hid (by simpa using hg) (ht (by simpa using hg))).2 _


/-! ### Simplifying ITE gates -/

theorem toList_three {a : Array Lit} (h : a.size = 3) : a.toList = [a[0]!, a[1]!, a[2]!] := by
  obtain ⟨l⟩ := a
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, t⟩⟩⟩⟩
  all_goals first | rfl | simp at h

theorem iteToAnd_P (P : Lit → Prop) (hN : ∀ x, P x → P (NOT x)) (g : Gate) (tv ev : Value)
    (h0 : P g.lhs) (h1 : P g.rhs[0]!) (h2 : P g.rhs[1]!) (h3 : P g.rhs[2]!) :
    P (iteToAnd g tv ev).1 ∧ P (iteToAnd g tv ev).2.1 ∧ P (iteToAnd g tv ev).2.2 := by
  unfold iteToAnd; dsimp only
  split
  · exact ⟨hN _ h0, hN _ h1, hN _ h3⟩
  split
  · exact ⟨h0, hN _ h1, h3⟩
  split
  · exact ⟨hN _ h0, hN _ h2, h1⟩
  · exact ⟨h0, h1, h2⟩

theorem and2_sorted (β : Nat → Bool) (a b : Lit) :
    gateOut β AND_GATE #[if a > b then b else a, if a > b then a else b] = (litVal β a && litVal β b) := by
  rw [GateSemProof.gateOut_and]
  by_cases e : a > b
  · simp only [e, ite_true]; simp [Bool.and_comm]
  · simp only [e, ite_false]; simp

/-- `simplify_ite_gate` turns gate `id` into an AND gate when exactly one branch is assigned. -/
theorem iteAndSet_spec {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) (hb : LB c s) {id : Nat}
    (hid : id < c.gates.size) (hl : (c.gates[id]!).garbage = false) (hti : (c.gates[id]!).tag = ITE_GATE)
    (h3 : (c.gates[id]!).rhs.size = 3)
    (hone : ((s.value (c.gates[id]!).rhs[1]! != 0) != (s.value (c.gates[id]!).rhs[2]! != 0)) = true) :
    MSet Φ s0 c s AND_GATE id (c.iteAndSet s id).1 s ∧
      #[(c.iteAndSet s id).2.1, (c.iteAndSet s id).2.2] = ((c.iteAndSet s id).1.gates[id]!).rhs := by
  have hc := h.inv.inv.core
  have hL := h.lits id hid hl
  have hr3 := toList_three h3
  rw [hr3] at hL
  have hsem : ∀ β, Φ β → litVal β (iteToAnd c.gates[id]! (s.value (c.gates[id]!).rhs[1]!) (s.value (c.gates[id]!).rhs[2]!)).1 =
      (litVal β (iteToAnd c.gates[id]! (s.value (c.gates[id]!).rhs[1]!) (s.value (c.gates[id]!).rhs[2]!)).2.1 &&
        litVal β (iteToAnd c.gates[id]! (s.value (c.gates[id]!).rhs[1]!) (s.value (c.gates[id]!).rhs[2]!)).2.2) :=
    fun β hβ => iteToAnd_sem s β (agree h hβ) hc.domain _ ((h.ci.gates id hid hl).1 β hβ) hti hone
  have hP := iteToAnd_P (ActW s) (fun x hx => actW_not hc hx) c.gates[id]! (s.value (c.gates[id]!).rhs[1]!)
    (s.value (c.gates[id]!).rhs[2]!) hL.1 (hL.2 _ (by simp)) (hL.2 _ (by simp)) (hL.2 _ (by simp))
  unfold iteAndSet
  dsimp only
  generalize iteToAnd c.gates[id]! (s.value (c.gates[id]!).rhs[1]!) (s.value (c.gates[id]!).rhs[2]!) = t at hsem hP ⊢
  generalize hR : (#[if t.2.1 > t.2.2 then t.2.2 else t.2.1, if t.2.1 > t.2.2 then t.2.1 else t.2.2] : Array Lit) = R
  have hnew : GNew Φ s { c.gates[id]! with lhs := t.1, tag := AND_GATE, rhs := R } := by
    refine ⟨fun β hβ => ?_, hP.1, fun x hx => ?_, Or.inl rfl, fun e => absurd e and_ne_xor⟩
    · unfold GateSem
      show litVal β t.1 = gateOut β AND_GATE R
      rw [← hR, and2_sorted, hsem β hβ]
    · show ActW s x
      rw [← hR] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · split
        · exact hP.2.2
        · exact hP.2.1
      · split
        · exact hP.2.1
        · exact hP.2.2
  have hg1 : (c.setGateLits id t.1 AND_GATE R).gates[id]! = { c.gates[id]! with lhs := t.1, tag := AND_GATE, rhs := R } :=
    gates_put_self _ _ _ _ hid
  have hcf : CFr c (c.setGateLits id t.1 AND_GATE R) := CFr.put _ _ _ _
  refine ⟨⟨wie_put h id { c.gates[id]! with lhs := t.1, tag := AND_GATE, rhs := R } rfl (fun _ => Or.inr hnew),
    hcf.lb hb, hcf, putGate_size _ _ _ _, IteKeep.set _ _ _ (fun _ => hnew.ne_ite), by rw [hg1],
    by rw [hg1]; exact hl, h.inc, WStep.refl s⟩, ?_⟩
  rw [hg1]

theorem findAndLits_spec' (c : Closure) (s : Solver) (id : Nat) (lits : Array Lit)
    (hl : lits = (c.gates[id]!).rhs) (ht : TableOK c) :
    FindR AND_GATE c s id (c.findAndLits s lits (some id)) := by
  subst hl; exact findAndLits_spec c s id ht

theorem modify_push_mem {a : Array (Array Nat)} {k l j id : Nat}
    (h : j ∈ ((a.modify k (·.push id))[l]!).toList) : j ∈ (a[l]!).toList ∨ j = id := by
  by_cases hl : l < a.size
  · rw [getElem!_pos _ l (by rw [Array.size_modify]; exact hl), Array.getElem_modify] at h
    rw [getElem!_pos a l hl]
    split at h
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h
      exact h
    · exact Or.inl h
  · rw [getElem!_neg _ l (by rw [Array.size_modify]; exact hl)] at h
    exact absurd h (by intro h'; cases h')

/-- Connecting occurrences of gate `id` keeps everything but the occurrences. -/
theorem connFold (id : Nat) (f : Closure → Lit → Closure)
    (hf : ∀ d lit, f d lit = d ∨ f d lit = d.connectOccurrence lit id) :
    ∀ (L : List Lit) (d : Closure), CFr d (L.foldl f d) ∧ (L.foldl f d).gates = d.gates ∧
      (L.foldl f d).table = d.table ∧
      ∀ (l j : Nat), j ∈ ((L.foldl f d).occurrences[l]!).toList → j ∈ (d.occurrences[l]!).toList ∨ j = id
  | [], d => ⟨CFr.refl d, rfl, rfl, fun _ _ h => Or.inl h⟩
  | x :: L, d => by
    obtain ⟨a1, a2, a3, a4⟩ := connFold id f hf L (f d x)
    have hx : CFr d (f d x) ∧ (f d x).gates = d.gates ∧ (f d x).table = d.table ∧
        ∀ (l j : Nat), j ∈ ((f d x).occurrences[l]!).toList → j ∈ (d.occurrences[l]!).toList ∨ j = id := by
      rcases hf d x with e | e <;> rw [e]
      · exact ⟨CFr.refl d, rfl, rfl, fun _ _ h => Or.inl h⟩
      · exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, fun l j hj => modify_push_mem hj⟩
    refine ⟨CFr.trans hx.1 a1, a2.trans hx.2.1, a3.trans hx.2.2.1, fun l j hj => ?_⟩
    rcases a4 l j hj with h' | h'
    · exact hx.2.2.2 l j h'
    · exact Or.inr h'

theorem GS.fold {s0 : Solver} {c c3 : Closure} {s s3 : Solver} (h : GS Φ s0 c s c3 s3)
    (hi : s3.inconsistent = false) {id : Nat} (hid : id < c3.gates.size) (hnot : (c3.gates[id]!).tag ≠ ITE_GATE)
    (f : Closure → Lit → Closure) (hf : ∀ d lit, f d lit = d ∨ f d lit = d.connectOccurrence lit id)
    (L : List Lit) : GS Φ s0 c s (L.foldl f c3) s3 := by
  obtain ⟨a1, a2, a3, a4⟩ := connFold id f hf L c3
  have w3 := h.wo.2 hi
  refine ⟨⟨fun e => (by rw [hi] at e; cases e), fun _ => ?_⟩, fun _ => a1.lb (h.lb hi), SStep.trans h.ss a1.sstep,
    h.ws, by rw [a2]; exact h.sz, by rw [a2]; exact h.ik⟩
  refine wie_gates w3 a1.repr a1.schedule a1.head a1.scheduled ?_ (by rw [a2]) (fun j _ hgb => ?_)
    (fun l j hj => ?_)
  · intro p hp h2; rw [a3] at hp h2 ⊢; rw [a2]; exact w3.ci.tab p hp h2
  · rw [a2] at hgb ⊢; exact Or.inl ⟨hgb, rfl, rfl, rfl⟩
  · rcases a4 l j hj with h' | h'
    · exact ⟨by rw [a2]; exact w3.occb l j h', Or.inl h'⟩
    · subst h'; exact ⟨by rw [a2]; exact hid, Or.inr (fun _ => by rw [a2]; exact hnot)⟩


/-- `simplify_ite_gate`, when a literal of the live ITE gate `id` is assigned. -/
theorem simplifyIte_spec {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) (hb : LB c s) {id : Nat}
    (hid : id < c.gates.size)
    (ht : (c.gates[id]!).garbage = false → (c.gates[id]!).tag = ITE_GATE ∧ (c.gates[id]!).rhs.size = 3)
    (hocc : (c.gates[id]!).garbage = false → ∃ y ∈ (c.gates[id]!).rhs.toList, s.value y ≠ 0) :
    SimplifyItePre c s id ∧ ∀ hp, GS Φ s0 c s (c.simplifyIteGate s id hp).1 (c.simplifyIteGate s id hp).2 := by
  by_cases hg : (c.gates[id]!).garbage = true
  · refine ⟨fun h' => absurd hg h', fun hp => ?_⟩
    unfold simplifyIteGate; dsimp only; rw [dite_eq_left hg]; exact GS.refl h hb
  have hl : (c.gates[id]!).garbage = false := by simpa using hg
  obtain ⟨hti, h3⟩ := ht hl
  have hc := h.inv.inv.core
  have hL := h.lits id hid hl
  rw [toList_three h3] at hL
  have aL : ActW s (c.gates[id]!).lhs := hL.1
  have a0 : ActW s (c.gates[id]!).rhs[0]! := hL.2 _ (by simp)
  have a1 : ActW s (c.gates[id]!).rhs[1]! := hL.2 _ (by simp)
  have a2 : ActW s (c.gates[id]!).rhs[2]! := hL.2 _ (by simp)
  have hGS : ∀ β, Φ β → litVal β (c.gates[id]!).lhs = if litVal β (c.gates[id]!).rhs[0]! then
      litVal β (c.gates[id]!).rhs[1]! else litVal β (c.gates[id]!).rhs[2]! := fun β hβ => by
    have := (h.ci.gates id hid hl).1 β hβ; unfold GateSem at this; rw [this, hti, GateSemProof.gateOut_ite]
  have m1 : vTrue (s.value (c.gates[id]!).rhs[0]!) = true →
      SameVal Φ (c.gates[id]!).lhs (c.gates[id]!).rhs[1]! := fun hv β hβ => by
    rw [hGS β hβ, (agree h hβ _).1 hv]; rfl
  have m2 : vFalse (s.value (c.gates[id]!).rhs[0]!) = true →
      SameVal Φ (c.gates[id]!).lhs (c.gates[id]!).rhs[2]! := fun hv β hβ => by
    rw [hGS β hβ, (agree h hβ _).2 hv]; rfl
  have l3 : (vTrue (s.value (c.gates[id]!).rhs[1]!) && vTrue (s.value (c.gates[id]!).rhs[2]!)) = true →
      Implied Φ [(c.gates[id]!).lhs] := fun hv => by
    obtain ⟨x1, x2⟩ := (Bool.and_eq_true _ _).mp hv
    exact implied_of fun β hβ => by rw [hGS β hβ, (agree h hβ _).1 x1, (agree h hβ _).1 x2]; simp
  have l4 : (vFalse (s.value (c.gates[id]!).rhs[1]!) && vFalse (s.value (c.gates[id]!).rhs[2]!)) = true →
      Implied Φ [NOT (c.gates[id]!).lhs] := fun hv => by
    obtain ⟨x1, x2⟩ := (Bool.and_eq_true _ _).mp hv
    exact implied_of fun β hβ => by rw [litVal_NOT, hGS β hβ, (agree h hβ _).2 x1, (agree h hβ _).2 x2]; simp
  have m5 : (vTrue (s.value (c.gates[id]!).rhs[1]!) && vFalse (s.value (c.gates[id]!).rhs[2]!)) = true →
      SameVal Φ (c.gates[id]!).lhs (c.gates[id]!).rhs[0]! := fun hv β hβ => by
    obtain ⟨x1, x2⟩ := (Bool.and_eq_true _ _).mp hv
    rw [hGS β hβ, (agree h hβ _).1 x1, (agree h hβ _).2 x2]; cases litVal β (c.gates[id]!).rhs[0]! <;> rfl
  have m6 : (vFalse (s.value (c.gates[id]!).rhs[1]!) && vTrue (s.value (c.gates[id]!).rhs[2]!)) = true →
      SameVal Φ (c.gates[id]!).lhs (NOT (c.gates[id]!).rhs[0]!) := fun hv β hβ => by
    obtain ⟨x1, x2⟩ := (Bool.and_eq_true _ _).mp hv
    rw [litVal_NOT, hGS β hβ, (agree h hβ _).2 x1, (agree h hβ _).1 x2]; cases litVal β (c.gates[id]!).rhs[0]! <;> rfl
  have hone : ¬ vTrue (s.value (c.gates[id]!).rhs[0]!) = true → ¬ vFalse (s.value (c.gates[id]!).rhs[0]!) = true →
      ¬ (vTrue (s.value (c.gates[id]!).rhs[1]!) && vTrue (s.value (c.gates[id]!).rhs[2]!)) = true →
      ¬ (vFalse (s.value (c.gates[id]!).rhs[1]!) && vFalse (s.value (c.gates[id]!).rhs[2]!)) = true →
      ¬ (vTrue (s.value (c.gates[id]!).rhs[1]!) && vFalse (s.value (c.gates[id]!).rhs[2]!)) = true →
      ¬ (vFalse (s.value (c.gates[id]!).rhs[1]!) && vTrue (s.value (c.gates[id]!).rhs[2]!)) = true →
      ((s.value (c.gates[id]!).rhs[1]! != 0) != (s.value (c.gates[id]!).rhs[2]! != 0)) = true := by
    intro n1 n2 n3 n4 n5 n6
    obtain ⟨y, hy, hyv⟩ := hocc hl
    rw [toList_three h3] at hy
    have c0 : s.value (c.gates[id]!).rhs[0]! = 0 := (val_zero hc _).mpr ⟨by simpa using n1, by simpa using n2⟩
    rcases GateSemProof.valDom_lit hc.domain (c.gates[id]!).rhs[1]! with t0 | tT | tF <;>
      rcases GateSemProof.valDom_lit hc.domain (c.gates[id]!).rhs[2]! with e0 | eT | eF
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact absurd c0 hyv
      · exact absurd t0 hyv
      · exact absurd e0 hyv
    · simp [t0, GateSemProof.vTrue_ne0 eT]
    · simp [t0, GateSemProof.vFalse_ne0 eF]
    · simp [e0, GateSemProof.vTrue_ne0 tT]
    · exact absurd (by simp [tT, eT]) n3
    · exact absurd (by simp [tT, eF]) n5
    · simp [e0, GateSemProof.vFalse_ne0 tF]
    · exact absurd (by simp [tF, eT]) n6
    · exact absurd (by simp [tF, eF]) n4
  refine ⟨fun _ => ⟨fun h1 => (mergeFin h hb id aL a1 (m1 h1)).1, fun _ h2 => (mergeFin h hb id aL a2 (m2 h2)).1,
    fun n1 n2 => ⟨fun h3' => (learnFin h hb id aL (l3 h3')).1,
      fun _ h4 => (learnFin h hb id (actW_not hc aL) (l4 h4)).1,
      fun _ _ h5 => (mergeFin h hb id aL a0 (m5 h5)).1,
      fun _ _ _ h6 => (mergeFin h hb id aL (actW_not hc a0) (m6 h6)).1,
      fun n3 n4 n5 n6 => ?_⟩⟩, fun hp => ?_⟩
  · obtain ⟨Ma, hrhs⟩ := iteAndSet_spec h hb hid hl hti h3 (hone n1 n2 n3 n4 n5 n6)
    have hidA : id < (c.iteAndSet s id).1.gates.size := by rw [Ma.sz]; exact hid
    have hfr := findAndLits_spec' (c.iteAndSet s id).1 s id _ hrhs Ma.wi.ci.tab
    exact fun k hh => (matchSome Ma.wi Ma.lb hidA Ma.live Ma.tag (Or.inl rfl) hfr hh).1
  unfold simplifyIteGate; dsimp only; rw [dite_eq_right hg]
  split
  · rename_i h1; exact (mergeFin h hb id aL a1 (m1 h1)).2 _
  split
  · rename_i h1 h2; exact (mergeFin h hb id aL a2 (m2 h2)).2 _
  split
  · rename_i h1 h2 h3'; exact (learnFin h hb id aL (l3 h3')).2 _
  split
  · rename_i h1 h2 h3' h4; exact (learnFin h hb id (actW_not hc aL) (l4 h4)).2 _
  split
  · rename_i h1 h2 h3' h4 h5; exact (mergeFin h hb id aL a0 (m5 h5)).2 _
  split
  · rename_i h1 h2 h3' h4 h5 h6; exact (mergeFin h hb id aL (actW_not hc a0) (m6 h6)).2 _
  rename_i n1 n2 n3 n4 n5 n6
  obtain ⟨Ma, hrhs⟩ := iteAndSet_spec h hb hid hl hti h3 (hone n1 n2 n3 n4 n5 n6)
  have hidA : id < (c.iteAndSet s id).1.gates.size := by rw [Ma.sz]; exact hid
  have hfr := findAndLits_spec' (c.iteAndSet s id).1 s id _ hrhs Ma.wi.ci.tab
  split
  · rename_i k hh
    exact GS.pre_c Ma.cfr Ma.sz Ma.ik ((matchSome Ma.wi Ma.lb hidA Ma.live Ma.tag (Or.inl rfl) hfr hh).2 _)
  · rename_i hh
    generalize (c.iteAndSet s id).1.findAndLits s #[(c.iteAndSet s id).2.1, (c.iteAndSet s id).2.2] (some id) = R
      at hfr hh ⊢
    have G := matchNone Ma.wi Ma.lb hidA Ma.live Ma.tag (Or.inl rfl) hfr R.2.1
    generalize (R.2.2.2.1.setGateRhs id R.1).reindexGate R.2.2.2.2 id R.2.1 = x at G ⊢
    obtain ⟨c3, s3⟩ := x
    obtain ⟨G1, G2, G3, -⟩ := G
    dsimp only at G1 G2 G3 ⊢
    rw [← Array.foldl_toList]
    refine GS.pre_c Ma.cfr Ma.sz Ma.ik (GS.fold G1 G2 (by rw [G1.sz]; exact hidA) (by rw [G3]; exact and_ne_ite) _
      (fun d lit => ?_) _)
    split
    · exact Or.inr rfl
    · exact Or.inl rfl


/-! ### One gate and the gate loop -/

theorem ite_shape {g : Gate} (hs : g.garbage = false → Shape g) (h1 : ¬ (g.tag == AND_GATE) = true)
    (h2 : ¬ (g.tag == XOR_GATE) = true) : g.garbage = false → g.tag = ITE_GATE ∧ g.rhs.size = 3 := by
  intro hl
  rcases hs hl with e | e | e
  · exact absurd (by rw [e]; rfl) h1
  · exact absurd (by rw [e]; rfl) h2
  · exact e

/-- `simplify_gate`. -/
theorem simplifyGate_spec {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) (hb : LB c s) {id : Nat}
    (hid : id < c.gates.size)
    (hocc : (c.gates[id]!).garbage = false → (c.gates[id]!).tag = ITE_GATE →
      ∃ y ∈ (c.gates[id]!).rhs.toList, s.value y ≠ 0) :
    SimplifyGatePre c s id ∧ ∀ hp, (c.simplifyGate s id hp).1 = !(c.simplifyGate s id hp).2.2.inconsistent ∧
      GS Φ s0 c s (c.simplifyGate s id hp).2.1 (c.simplifyGate s id hp).2.2 := by
  have hs := h.shape id hid
  refine ⟨⟨fun h1 => (simplifyAnd_spec h hb hid (beq_iff_eq.mp h1)).1,
    fun _ h2 => (simplifyXor_spec h hb hid (fun _ => beq_iff_eq.mp h2)).1,
    fun h1 h2 => (simplifyIte_spec h hb hid (ite_shape hs h1 h2)
      (fun hl => hocc hl (ite_shape hs h1 h2 hl).1)).1⟩, fun hp => ?_⟩
  unfold simplifyGate
  dsimp only
  refine ⟨rfl, ?_⟩
  split
  · rename_i h1; exact (simplifyAnd_spec h hb hid (beq_iff_eq.mp h1)).2 _
  split
  · rename_i h1 h2; exact (simplifyXor_spec h hb hid (fun _ => beq_iff_eq.mp h2)).2 _
  · rename_i h1 h2
    exact (simplifyIte_spec h hb hid (ite_shape hs h1 h2) (fun hl => hocc hl (ite_shape hs h1 h2 hl).1)).2 _

/-- Every live ITE gate of `occs` has the variable of `lit` on its right-hand side. -/
def OccL (lit : Lit) (occs : Array Nat) (c : Closure) : Prop :=
  ∀ id ∈ occs.toList, (c.gates[id]!).garbage = false → (c.gates[id]!).tag = ITE_GATE →
    ∃ y ∈ (c.gates[id]!).rhs.toList, IDX y = IDX lit

theorem OccL.keep {lit : Lit} {occs : Array Nat} {c c' : Closure} (h : OccL lit occs c)
    (hk : IteKeep c.gates c'.gates) : OccL lit occs c' := by
  intro id hid hg ht
  obtain ⟨g1, g2, -, g4⟩ := hk id hg ht
  obtain ⟨y, hy, e⟩ := h id hid g1 g2
  exact ⟨y, by rw [g4]; exact hy, e⟩

/-- The gate loop of `simplify_gates`. -/
theorem sgLoop_spec (occs : Array Nat) (lit : Lit) {s0 : Solver} (c0 : Closure) (sI : Solver) (i : Nat)
    (c : Closure) (s : Solver) (h : WI Φ s0 c s) (hb : LB c s) (hss : SStep c0 c) (hws : WStep sI s)
    (hv : s.value lit ≠ 0) (hbd : ∀ id ∈ occs.toList, id < c.gates.size) (hoc : OccL lit occs c) :
    SgPre occs i c s ∧ ∀ hp, WO Φ s0 (sgLoop occs i c s hp).2.1 (sgLoop occs i c s hp).2.2 ∧
      ((sgLoop occs i c s hp).2.2.inconsistent = false →
        LB (sgLoop occs i c s hp).2.1 (sgLoop occs i c s hp).2.2) ∧
      SStep c0 (sgLoop occs i c s hp).2.1 ∧ WStep sI (sgLoop occs i c s hp).2.2 := by
  have hc := h.inv.inv.core
  have hite : ∀ id ∈ occs.toList, (c.gates[id]!).garbage = false → (c.gates[id]!).tag = ITE_GATE →
      ∃ y ∈ (c.gates[id]!).rhs.toList, s.value y ≠ 0 := by
    intro id hm hg ht
    obtain ⟨y, hy, e⟩ := hoc id hm hg ht
    refine ⟨y, hy, ?_⟩
    rcases (IDX_eq_iff y lit).mp e with rfl | rfl
    · exact hv
    · exact fun e' => hv ((val_not_zero hc lit).mp e')
  refine ⟨(SgPre.eq_1 _ _ _ _).mpr (fun hi => ?_), fun hp => ?_⟩
  · have hm : occs[i]! ∈ occs.toList := GateSemProof.getElem!_mem occs i hi
    have G := simplifyGate_spec h hb (hbd _ hm) (hite _ hm)
    refine ⟨G.1, fun hg hok => ?_⟩
    obtain ⟨e1, gs⟩ := G.2 hg
    have hcons : (c.simplifyGate s occs[i]! hg).2.2.inconsistent = false := by rw [e1] at hok; simpa using hok
    exact (sgLoop_spec occs lit c0 sI (i + 1) _ _ (gs.wo.2 hcons) (gs.lb hcons) (SStep.trans hss gs.ss)
      (WStep.trans hws gs.ws h.inc) (by rw [gs.ws.mono lit hv]; exact hv)
      (fun id hid => by rw [gs.sz]; exact hbd id hid) (hoc.keep gs.ik)).1
  · rw [sgLoop]
    dsimp only
    split
    · rename_i hi
      have hm : occs[i]! ∈ occs.toList := GateSemProof.getElem!_mem occs i hi
      have G := simplifyGate_spec h hb (hbd _ hm) (hite _ hm)
      split
      · obtain ⟨-, gs⟩ := G.2 G.1
        exact ⟨gs.wo, gs.lb, SStep.trans hss gs.ss, WStep.trans hws gs.ws h.inc⟩
      · rename_i hok
        obtain ⟨e1, gs⟩ := G.2 G.1
        have hcons : (c.simplifyGate s occs[i]! G.1).2.2.inconsistent = false := by rw [e1] at hok; simpa using hok
        exact (sgLoop_spec occs lit c0 sI (i + 1) _ _ (gs.wo.2 hcons) (gs.lb hcons) (SStep.trans hss gs.ss)
          (WStep.trans hws gs.ws h.inc) (by rw [gs.ws.mono lit hv]; exact hv)
          (fun id hid => by rw [gs.sz]; exact hbd id hid) (hoc.keep gs.ik)).2 _
    · exact ⟨⟨fun e => (by rw [h.inc] at e; cases e), fun _ => h⟩, fun _ => hb, hss, hws⟩
termination_by occs.size - i

/-- Clearing the occurrences of a literal keeps the invariant. -/
theorem wie_clear {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) (k : Nat) :
    WIE ex Φ s0 { c with occurrences := c.occurrences.set! k #[] } s := by
  refine wie_gates h rfl rfl rfl rfl h.ci.tab rfl (fun j _ hgb => Or.inl ⟨hgb, rfl, rfl, rfl⟩) (fun l j hj => ?_)
  have hj' : j ∈ (c.occurrences[l]!).toList := by
    have : j ∈ ((c.occurrences.set! k #[])[l]!).toList := hj
    rw [getElem!_set!_ite] at this
    split at this
    · exact absurd this (by intro h'; cases h')
    · exact this
  exact ⟨h.occb l j hj', Or.inl hj'⟩

end CSimp

/-- `simplify_gates` for an assigned literal. -/
theorem simplifyGates_spec {s0 : Solver} {c : Closure} {s : Solver} {lit : Lit} (h : WI Φ s0 c s)
    (hb : LB c s) (_hl : s.ValidLit lit) (hv : s.value lit ≠ 0) :
    c.SimplifyGatesPre s lit ∧ ∀ hp,
      WO Φ s0 (c.simplifyGates s lit hp).2.1 (c.simplifyGates s lit hp).2.2 ∧
      ((c.simplifyGates s lit hp).2.2.inconsistent = false →
        LB (c.simplifyGates s lit hp).2.1 (c.simplifyGates s lit hp).2.2) ∧
      SStep c (c.simplifyGates s lit hp).2.1 ∧ WStep s (c.simplifyGates s lit hp).2.2 := by
  have hoc : CSimp.OccL lit c.occurrences[lit.toNat]! c := fun id hid hg ht =>
    h.occ lit (by unfold NOEX; have := (IDX lit).toNat_lt; omega) id hid (h.occb _ _ hid) hg ht
  have L := CSimp.sgLoop_spec c.occurrences[lit.toNat]! lit c s 0 c s h hb (CSimp.SStep.refl c) (CSimp.WStep.refl s) hv
    (fun id hid => h.occb _ _ hid) hoc
  refine ⟨L.1, fun hp => ?_⟩
  obtain ⟨wo, lb, ss, ws⟩ := L.2 hp
  unfold simplifyGates
  dsimp only
  split
  · dsimp only
    exact ⟨⟨wo.1, fun hc => CSimp.wie_clear (wo.2 hc) _⟩, fun hc => lb hc, ⟨ss.units, ss.head, ss.meas⟩, ws⟩
  · exact ⟨wo, lb, ss, ws⟩

end Closure
end LeanKissat
