import LeanKissat.Proofs.CongSub
import LeanKissat.Proofs.CongGateSem
import LeanKissat.Proofs.Walk
import LeanKissat.Proofs.ProbeInv
import LeanKissat.Proofs.ProbeBF

/-!
# Congruence closure: the invariants of the phases

Congruence closure runs in three phases:

* **extraction** (`extract_gates`, dense mode): the solver `v` differs from the root state `u`
  before entering dense mode only in the fields of `stripE`, and in irredundant clauses satisfied at
  the root that became garbage (`EF u v`). New binary clauses go to `closure->binaries`. The
  invariant `EI Φ u c v` states this frame, the closure invariant `CI`, and facts on the literals,
  the saved binary clauses, the representative links and the ITE gates;
* **propagation** (`find_units`, `find_equivalences`, `propagate_units_and_equivalences`, sparse
  mode at the root): the invariant `WI Φ s0 c s` states the search invariant of `s`, the
  continuation of `s0`, `CI` and the facts on the literals, links and ITE gates, where clauses are
  now in the database up to root literals (`Sub`; the binary clauses of the links are watched
  binary clauses, `SubB`, which forward subsumption never deletes);
* **forward subsumption** (`forward_subsume_matching_clauses`, dense mode again).

The facts:
* `GLits P c`: every literal of a live gate satisfies `P` (valid, and active when unassigned);
* `Links P n c`: every representative link `i ↦ repr[i]` satisfies `P` (its two binary clauses
  are saved, or in the database up to root literals);
* `ReprNeg`: `repr[NOT i] = NOT repr[i]`, so that merging two classes merges their negations
  (`find_repr` classes only grow);
* `ITEC Q c`: the four clauses of every live ITE gate correspond, literal by literal and up to the
  classes of the representatives, to clauses with `Q` (needed for the assertion of
  `add_binary_clause` when `rewrite_ite_gate` turns an ITE gate into an AND gate);
* `OccITE ex c`: a live ITE gate in the occurrences of a literal has its variable on the
  right-hand side (needed for the assertion of `simplify_ite_gate` that a branch is assigned);
* `XorND c`: the right-hand side of a live XOR gate has no duplicate literals;
* `schd`: a scheduled variable was pushed on the schedule, which only grows (so binary clauses
  added by merges before the first equivalence is propagated come with a scheduled literal);
* `GShape c`: the tags of the live gates, three literals for an ITE gate.

The root state `Root Φ u` may have units on the trail (all propagated and flushed).
-/

namespace LeanKissat
namespace Closure
open Solver

/-! ### Facts on the closure -/

/-- The literal with index `i`. -/
abbrev litOf (i : Nat) : Lit := UInt32.ofNat i

/-- The order of the pairs of `closure->binaries` (`a < b`). -/
def sp (a b : Lit) : Lit × Lit := if a < b then (a, b) else (b, a)

/-- Every literal of a live gate satisfies `P`. -/
def GLits (P : Lit → Prop) (c : Closure) : Prop :=
  ∀ id, id < c.gates.size → (c.gates[id]!).garbage = false →
    P (c.gates[id]!).lhs ∧ ∀ x ∈ (c.gates[id]!).rhs.toList, P x

/-- The tag of a gate, with three literals for an ITE gate. -/
def Shape (g : Gate) : Prop := g.tag = AND_GATE ∨ g.tag = XOR_GATE ∨ (g.tag = ITE_GATE ∧ g.rhs.size = 3)

/-- Every live gate has a shape. -/
def GShape (c : Closure) : Prop :=
  ∀ id, id < c.gates.size → (c.gates[id]!).garbage = false → Shape c.gates[id]!

/-- Every representative link `i ↦ repr[i]` with `repr[i] ≠ i` (below `n`) satisfies `P`. -/
def Links (P : Lit → Lit → Prop) (n : Nat) (c : Closure) : Prop :=
  ∀ i, i < n → c.repr[i]! ≠ litOf i → P (litOf i) c.repr[i]!

/-- The representatives commute with the negation. -/
def ReprNeg (n : Nat) (c : Closure) : Prop :=
  ∀ i, i < n → c.repr[(NOT (litOf i)).toNat]! = NOT c.repr[i]!

/-- The four clauses of the ITE gate `lhs = cond ? then : else`. -/
def iteCl (g : Gate) : List (List Lit) :=
  [[NOT g.rhs[0]!, NOT g.rhs[1]!, g.lhs], [NOT g.rhs[0]!, g.rhs[1]!, NOT g.lhs],
   [g.rhs[0]!, NOT g.rhs[2]!, g.lhs], [g.rhs[0]!, g.rhs[2]!, NOT g.lhs]]

/-- Two literals with the same representative. -/
def SameCls (c : Closure) (x y : Lit) : Prop := c.findRepr x = c.findRepr y

/-- Every clause of a live ITE gate corresponds, literal by literal and up to the classes, to a
  clause with `Q`. -/
def ITEC (Q : List Lit → Prop) (c : Closure) : Prop :=
  ∀ id, id < c.gates.size → (c.gates[id]!).garbage = false → (c.gates[id]!).tag = ITE_GATE →
    ∀ C ∈ iteCl c.gates[id]!, ∃ C0, Q C0 ∧ List.Forall₂ (SameCls c) C0 C

/-- No variable is excepted in `OccITE`. -/
def NOEX : Nat := 2 ^ 32

/-- A live ITE gate in the occurrences of a literal `x` (whose variable is not `ex`) has the
  variable of `x` on its right-hand side. -/
def OccITE (ex : Nat) (c : Closure) : Prop :=
  ∀ x : Lit, (IDX x).toNat ≠ ex → ∀ id ∈ (c.occurrences[x.toNat]!).toList, id < c.gates.size →
    (c.gates[id]!).garbage = false → (c.gates[id]!).tag = ITE_GATE →
    ∃ y ∈ (c.gates[id]!).rhs.toList, IDX y = IDX x

/-- The right-hand side of a live XOR gate has no duplicate literals. -/
def XorND (c : Closure) : Prop :=
  ∀ id, id < c.gates.size → (c.gates[id]!).garbage = false → (c.gates[id]!).tag = XOR_GATE →
    (c.gates[id]!).rhs.toList.Nodup

/-- `d` is satisfied at the root of `t` or subsumed, up to root-false literals, by a watched binary
  clause of `t`. Unlike `Sub`, it survives the deletion of large clauses (forward subsumption
  modulo the representatives deletes large clauses that are tautologies modulo the links). -/
def SubB (t : Solver) (d : List Lit) : Prop :=
  (∃ x, t.RootTrue x ∧ t.InR d x) ∨ ∃ a b, t.BinWatched a b ∧ t.InR d a ∧ t.InR d b

theorem SubB.sub {t : Solver} {d : List Lit} (h : SubB t d) : Sub t d := by
  rcases h with h | ⟨a, b, hab, ha, hb⟩
  · exact Or.inl h
  · refine Or.inr ⟨[a, b], Or.inr ⟨a, b, hab, rfl⟩, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb

theorem SubB.mono {s t : Solver} (hb : ∀ a b, s.BinWatched a b → t.BinWatched a b)
    (hr : ∀ l, s.RootTrue l → t.RootTrue l) {d : List Lit} (h : SubB s d) : SubB t d := by
  rcases h with ⟨x, hx, hi⟩ | ⟨a, b, hab, ha, hb'⟩
  · exact Or.inl ⟨x, hr x hx, hi.mono hr⟩
  · exact Or.inr ⟨a, b, hb a b hab, ha.mono hr, hb'.mono hr⟩

/-! ### The extraction phase -/

/-- The fields of the solver that gate extraction does not change. -/
def stripE (s : Solver) : Solver :=
  { stripX s with outOfResources := false, marks := .empty, analyzed := .empty, watching := false }

/-- The solver `v` during extraction from the root state `u`: only the fields of `stripE` and the
  garbage bits of root-satisfied irredundant clauses change. -/
structure EF (u v : Solver) : Prop where
  st : stripE v = stripE u
  gset : GSet u.arena v.arena
  gsat : ∀ x ∈ u.arena.chain 0 u.arena.sizeWards, v.arena.garbage x = true → u.arena.garbage x = false →
    u.arena.redundant x = false ∧ ∃ l ∈ u.arena.litsL x, u.IsTrue l
  act : actF v.flags = actF u.flags
  fx : fxS v.flags = fxS u.flags

/-- A literal of the closure during extraction: valid, unassigned and active at the root. -/
structure LitE (u : Solver) (x : Lit) : Prop where
  valid : u.ValidLit x
  unas : u.value x = 0
  act : actF u.flags (IDX x).toNat = true

/-- A saved binary clause during extraction. -/
structure BinE (Φ : (Nat → Bool) → Prop) (u : Solver) (p : Lit × Lit) : Prop where
  imp : Implied Φ [p.1, p.2]
  l1 : LitE u p.1
  l2 : LitE u p.2
  lt : p.1 < p.2
  nt : p.2 ≠ NOT p.1

/-- The root state before gate extraction. -/
structure Root (Φ : (Nat → Bool) → Prop) (u : Solver) : Prop where
  inv : SearchInv Φ u
  inc : u.inconsistent = false
  lvl : u.level = 0
  prop : u.propagate = u.trailL.length
  unfl : u.asg.unflushed = 0
  term : u.terminationFlagged = false

/-- The invariant of gate extraction on a consistent state, without the scratch fields (marks,
  analyzed literals, watches of the literals), which are in use inside the extraction loops. -/
structure EC (Φ : (Nat → Bool) → Prop) (u : Solver) (c : Closure) (v : Solver) : Prop where
  root : Root Φ u
  fr : EF u v
  ci : CI Φ (2 * u.vars.toNat) c
  bins : ∀ p ∈ c.binaries.toList, BinE Φ u p
  bcomp : ∀ a b, u.BinWatched a b → u.value a = 0 → u.value b = 0 → a < b → (a, b) ∈ c.binaries.toList
  lits : GLits (LitE u) c
  shape : GShape c
  links : Links (fun l r => LitE u l ∧ LitE u r ∧ sp (NOT l) r ∈ c.binaries.toList ∧
    sp l (NOT r) ∈ c.binaries.toList) (2 * u.vars.toNat) c
  rneg : ReprNeg (2 * u.vars.toNat) c
  itec : ITEC (Sub u) c
  occ : OccITE NOEX c
  xnd : XorND c
  wsz : v.watches.size = u.watches.size
  whigh : ∀ l, 2 * u.vars.toNat ≤ l → v.watches[l]! = u.watches[l]!
  occb : ∀ (l : Nat) (id : Nat), id ∈ (c.occurrences[l]!).toList → id < c.gates.size
  sch : ∀ l ∈ c.schedule.toList, l.toNat < 2 * u.vars.toNat
  hd : c.head = 0
  sched : c.scheduled.size = u.vars.toNat
  watching : v.watching = false
  schd : ∀ i : Nat, c.scheduled[i]! = true → 0 < c.schedule.size

/-- The invariant of gate extraction between the extraction loops: `EC`, clean marks (of the size
  of the marks of `u`), no analyzed literals and empty watch lists of the literals. -/
structure EI (Φ : (Nat → Bool) → Prop) (u : Solver) (c : Closure) (v : Solver) : Prop
    extends EC Φ u c v where
  marks : MarksClean v
  ana : v.analyzed.size = 0
  wlow : ∀ l, l < 2 * u.vars.toNat → (v.watches[l]!).data.size = 0
  msz : v.marks.size = u.marks.size

/-- `EC` or a refutation. -/
def EOC (Φ : (Nat → Bool) → Prop) (u : Solver) (c : Closure) (v : Solver) : Prop :=
  (v.inconsistent = true → (¬ ∃ β, Φ β) ∧ v.level = 0 ∧ v.terminationFlagged = false) ∧
  (v.inconsistent = false → EC Φ u c v)

/-- The invariant of gate extraction: a consistent state with `EI`, or a refutation. -/
def EO (Φ : (Nat → Bool) → Prop) (u : Solver) (c : Closure) (v : Solver) : Prop :=
  (v.inconsistent = true → (¬ ∃ β, Φ β) ∧ v.level = 0 ∧ v.terminationFlagged = false) ∧
  (v.inconsistent = false → EI Φ u c v)

/-! ### The propagation phase -/

/-- A literal of the closure during propagation: valid, and active if unassigned. -/
def ActW (s : Solver) (x : Lit) : Prop :=
  s.ValidLit x ∧ (s.value x = 0 → actF s.flags (IDX x).toNat = true)

/-- The invariant of the propagation phase on a consistent state, continuing `s0`, where live ITE
  gates in the occurrences of the literals of variable `ex` may miss that variable (while
  `rewrite_gates` rewrites the gates of a literal). -/
structure WIE (ex : Nat) (Φ : (Nat → Bool) → Prop) (s0 : Solver) (c : Closure) (s : Solver) : Prop where
  inv : SearchInv Φ s
  lvl : s.level = 0
  prop : s.propagate = s.trailL.length
  inc : s.inconsistent = false
  cont : Cont Φ s0 Φ s
  ci : CI Φ (2 * s.vars.toNat) c
  lits : GLits (ActW s) c
  shape : GShape c
  links : Links (fun l r => ActW s l ∧ ActW s r ∧ SubB s [NOT l, r] ∧ SubB s [l, NOT r]) (2 * s.vars.toNat) c
  rneg : ReprNeg (2 * s.vars.toNat) c
  itec : ITEC (Sub s) c
  occ : OccITE ex c
  xnd : XorND c
  term : s.terminationFlagged = false
  occb : ∀ (l : Nat) (id : Nat), id ∈ (c.occurrences[l]!).toList → id < c.gates.size
  sch : ∀ l ∈ c.schedule.toList, l.toNat < 2 * s.vars.toNat
  hdl : c.head ≤ c.schedule.size
  sched : c.scheduled.size = s.vars.toNat
  schd : ∀ i : Nat, c.scheduled[i]! = true → 0 < c.schedule.size

/-- The invariant of the propagation phase on a consistent state, continuing `s0`. -/
abbrev WI (Φ : (Nat → Bool) → Prop) (s0 : Solver) (c : Closure) (s : Solver) : Prop := WIE NOEX Φ s0 c s

/-- Binary watches before large watches as long as no scheduled literal was propagated, unless a
  literal is scheduled (only merges add binary clauses before the first equivalence is
  propagated, and they schedule a literal). -/
def LB (c : Closure) (s : Solver) : Prop := c.head = 0 → LcwOK s ∨ 0 < c.schedule.size

/-- `WIE` or a refutation. -/
def WOE (ex : Nat) (Φ : (Nat → Bool) → Prop) (s0 : Solver) (c : Closure) (s : Solver) : Prop :=
  (s.inconsistent = true → (¬ ∃ β, Φ β) ∧ s.level = 0 ∧ s.terminationFlagged = false) ∧
  (s.inconsistent = false → WIE ex Φ s0 c s)

/-- The invariant of the propagation phase: a consistent state with `WI`, or a refutation. -/
abbrev WO (Φ : (Nat → Bool) → Prop) (s0 : Solver) (c : Closure) (s : Solver) : Prop := WOE NOEX Φ s0 c s

/-- `WO` with `LB` on a consistent state. -/
def WOB (Φ : (Nat → Bool) → Prop) (s0 : Solver) (c : Closure) (s : Solver) : Prop :=
  WO Φ s0 c s ∧ (s.inconsistent = false → LB c s)

/-! ### The extraction frame -/

theorem stripE_asg {u v : Solver} (h : stripE v = stripE u) : v.asg = u.asg := by
  have := congrArg Solver.asg h; exact this
theorem stripE_vars {u v : Solver} (h : stripE v = stripE u) : v.vars = u.vars := by
  have := congrArg Solver.vars h; exact this
theorem stripE_level {u v : Solver} (h : stripE v = stripE u) : v.level = u.level := by
  have := congrArg Solver.level h; exact this
theorem stripE_inconsistent {u v : Solver} (h : stripE v = stripE u) : v.inconsistent = u.inconsistent :=
  by
  have := congrArg Solver.inconsistent h; exact this
theorem stripE_term {u v : Solver} (h : stripE v = stripE u) : v.terminationFlagged = u.terminationFlagged :=
  by
  have := congrArg Solver.terminationFlagged h; exact this
theorem stripE_options {u v : Solver} (h : stripE v = stripE u) : v.options = u.options :=
  by
  have := congrArg Solver.options h; exact this

theorem stripE_value {u v : Solver} (h : stripE v = stripE u) (l : Lit) : v.value l = u.value l := by
  unfold Solver.value; rw [stripE_asg h]

theorem stripE_isTrue {u v : Solver} (h : stripE v = stripE u) (l : Lit) : v.IsTrue l ↔ u.IsTrue l := by
  unfold IsTrue; rw [stripE_asg h]

theorem stripE_of_strip {s t : Solver} (h : strip t = strip s) : stripE t = stripE s := by
  unfold stripE; rw [stripX_of_strip h]

theorem EF.refl (u : Solver) : EF u u :=
  ⟨rfl, GSet.refl _, fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by simp), rfl, rfl⟩

theorem EF.trans {u v w : Solver} (hl : u.arena.Layout) (h1 : EF u v) (h2 : EF v w) : EF u w := by
  have hch := h1.gset.chain hl
  refine ⟨h2.st.trans h1.st, h1.gset.trans hl h2.gset, fun x hx hg hgu => ?_, h2.act.trans h1.act,
    h2.fx.trans h1.fx⟩
  cases hgv : v.arena.garbage x
  · have hxv : x ∈ v.arena.chain 0 v.arena.sizeWards := by rw [hch]; exact hx
    obtain ⟨r1, l1⟩ := h2.gsat x hxv hg hgv
    obtain ⟨f1, -, -⟩ := h1.gset.flags hx
    obtain ⟨-, -, f3⟩ := h1.gset.size hl hx
    refine ⟨by rw [← f1]; exact r1, ?_⟩
    obtain ⟨l, hl', ht⟩ := l1
    exact ⟨l, by rw [← f3]; exact hl', (stripE_isTrue h1.st l).mp ht⟩
  · exact h1.gsat x hx hgv hgu

/-- A step that keeps the fields of `stripE`, the arena and the activity flags. -/
theorem EF.of_strip {u v w : Solver} (h : EF u v) (hs : stripE w = stripE v) (ha : w.arena = v.arena)
    (hf : actF w.flags = actF v.flags) (hx : fxS w.flags = fxS v.flags) : EF u w :=
  ⟨hs.trans h.st, by rw [ha]; exact h.gset, fun x hx' hg hgu => h.gsat x hx' (by rw [← ha]; exact hg) hgu,
    hf.trans h.act, hx.trans h.fx⟩

/-- Marking a live irredundant clause with a true literal as garbage. -/
theorem EF.garbage {u v : Solver} (hl : u.arena.Layout) (h : EF u v) {d : Ref}
    (hd : d ∈ u.arena.chain 0 u.arena.sizeWards) (hg : v.arena.garbage d = false)
    (hr : v.arena.redundant d = false) {i : Nat} (hi : i < (v.arena.size d).toNat)
    (ht : vTrue (v.value (v.arena.lit d i)) = true) : EF u (v.markClauseAsGarbage d) := by
  have hc : CLFr v (v.markClauseAsGarbage d) := by
    have hlv : v.arena.Layout := h.gset.layout hl
    have hdv : d ∈ v.arena.chain 0 v.arena.sizeWards := by rw [h.gset.chain hl]; exact hd
    exact (CLFr.refl v).step hlv hdv hg hr hi ht
  refine ⟨?_, h.gset.trans hl hc.gset, fun x hx hgx hgu => ?_,
    (actF_markClauseAsGarbage v d).trans h.act, ?_⟩
  · have e1 : stripE (v.markClauseAsGarbage d) = stripE { v with arena := (v.markClauseAsGarbage d).arena } :=
      stripE_of_strip hc.strip
    rw [e1]; exact h.st
  · cases hgv : v.arena.garbage x
    · have hch := h.gset.chain hl
      have hxv : x ∈ v.arena.chain 0 v.arena.sizeWards := by rw [hch]; exact hx
      obtain ⟨r1, l1⟩ := hc.gsat x hxv hgx hgv
      obtain ⟨f1, -, -⟩ := h.gset.flags hx
      obtain ⟨-, -, f3⟩ := h.gset.size hl hx
      refine ⟨by rw [← f1]; exact r1, ?_⟩
      obtain ⟨l, hl', ht'⟩ := l1
      exact ⟨l, by rw [← f3]; exact hl', (stripE_isTrue h.st l).mp ht'⟩
    · exact h.gsat x hx hgv hgu
  · rw [markClauseAsGarbage_fxS]; exact h.fx

end Closure
end LeanKissat
