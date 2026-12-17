import LeanKissat.Proofs.CongInv

/-!
# Congruence closure: merging and new gates during extraction

During gate extraction (dense mode, `EI`) the gate literals are unassigned. `merge_literals`
merges the classes of two equivalent literals and saves the two binary clauses of the link in
`closure->binaries`, or finds the formula unsatisfiable when the classes are complementary;
`new_and_gate`, `new_xor_gate` and `new_ite_gate` add a gate or merge its output with the one of a
congruent gate.

The solver fields that the gate loops of the extraction rely on are kept (`EStep`), and so are the
scratch fields of the closure (`MStep`, `GStep`).

The specifications work on `EC`, the invariant of extraction without the scratch fields
`marks`, `ana` and `wlow`, which are in use inside the extraction loops. In dense mode
(`v.watching = false`) `add_binary_clause` saves the clause instead of watching it. `EI.of_ec`
transfers the scratch fields through `EStep`.

* `mergeE_spec`: the values of the merged literals are zero, so only the representative cases
  remain. Complementary classes refute the formula (`incons_branch`); otherwise the two `repr`
  updates only change roots, so the classes only grow (`reprLoop_coarse`) and the ITE clauses
  keep their correspondence (`EC.merge`).
* `find_merge`: a gate found by `find_gate` is live, with the same tag and right-hand side, so its
  output has the value of `lhs` (`GateSem`).
* `find_new`/`EC.newGate`: the new gate holds, and it is only connected to the occurrences of its
  right-hand side literals (`newGate_frame`). The clauses of a normalized ITE gate are clauses of
  the original one (`normIte_cl`).
-/

namespace LeanKissat
namespace Closure
open Solver

variable {Φ : (Nat → Bool) → Prop}

/-- The solver fields kept by merging and by new gates during extraction. -/
structure EStep (v v' : Solver) : Prop where
  marks : v'.marks = v.marks
  ana : v'.analyzed = v.analyzed
  watches : v'.watches = v.watches
  arena : v'.arena = v.arena
  vars : v'.vars = v.vars
  options : v'.options = v.options
  last : v'.lastIrredundant = v.lastIrredundant
  level : v'.level = v.level
  term : v'.terminationFlagged = v.terminationFlagged
  asg : v'.inconsistent = false → v'.asg = v.asg

/-- The closure fields kept by merging. -/
structure MStep (c c' : Closure) : Prop where
  gates : c'.gates = c.gates
  occ : c'.occurrences = c.occurrences
  table : c'.table = c.table
  lits : c'.lits = c.lits
  neg : c'.negbincount = c.negbincount
  large : c'.largecount = c.largecount
  units : c'.units = c.units
  head : c'.head = c.head

/-- The closure fields kept by new gates. -/
structure GStep (c c' : Closure) : Prop where
  lits : c'.lits = c.lits
  neg : c'.negbincount = c.negbincount
  large : c'.largecount = c.largecount
  units : c'.units = c.units
  head : c'.head = c.head
  size : c.gates.size ≤ c'.gates.size

/-- The four clauses of the ITE gate `lhs = cond ? thenLit : elseLit`. -/
def iteClL (lhs cond thenLit elseLit : Lit) : List (List Lit) :=
  [[NOT cond, NOT thenLit, lhs], [NOT cond, thenLit, NOT lhs],
   [cond, NOT elseLit, lhs], [cond, elseLit, NOT lhs]]

theorem iteCl_eq (g : Gate) : iteCl g = iteClL g.lhs g.rhs[0]! g.rhs[1]! g.rhs[2]! := rfl

private theorem dv_term (s : Solver) (i : UInt32) : (s.deactivateVariable i).terminationFlagged = s.terminationFlagged := by
  unfold deactivateVariable; dsimp only; split <;> rfl

private theorem mfl_term (s : Solver) (x : Lit) : (s.markFixedLiteral x).terminationFlagged = s.terminationFlagged := by
  show ((s.setVarFlag (IDX x) VarFlags.fixed true).deactivateVariable (IDX x)).terminationFlagged = _
  rw [dv_term]; rfl

private theorem learnedUnit_term (s : Solver) (x : Lit) :
    (s.learnedUnit x).terminationFlagged = s.terminationFlagged := by
  show (s.assign s.probing 0 false x UNIT_REASON).terminationFlagged = _
  unfold Solver.assign
  split
  · exact mfl_term s x
  · rfl

private theorem litOf_toNat (x : Lit) : litOf x.toNat = x := UInt32.ofNat_toNat

private theorem toNat_litOf {i : Nat} (hi : i < 2 ^ 32) : (litOf i).toNat = i := by
  unfold litOf; simp [Nat.mod_eq_of_lt hi]

private theorem forall₂_imp {R S : Lit → Lit → Prop} (H : ∀ a b, R a b → S a b) :
    ∀ {l1 l2 : List Lit}, List.Forall₂ R l1 l2 → List.Forall₂ S l1 l2
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (H _ _ h) (forall₂_imp H t)

private theorem forall₂_refl {R : Lit → Lit → Prop} (H : ∀ a, R a a) : ∀ l : List Lit, List.Forall₂ R l l
  | [] => .nil
  | _ :: l => .cons (H _) (forall₂_refl H l)

private theorem modify_push_mem {a : Array (Array Nat)} {k l j id : Nat}
    (h : j ∈ ((a.modify k (·.push id))[l]!).toList) : j ∈ (a[l]!).toList ∨ (k = l ∧ j = id) := by
  by_cases hl : l < a.size
  · rw [getElem!_pos _ l (by rw [Array.size_modify]; exact hl), Array.getElem_modify] at h
    rw [getElem!_pos a l hl]
    split at h
    · rename_i e
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨e, h⟩
    · exact Or.inl h
  · rw [getElem!_neg _ l (by rw [Array.size_modify]; exact hl)] at h
    exact absurd h (by intro h'; cases h')

private theorem foldl_push_mem (p : Lit → Bool) (f : Lit → Lit) (x : Lit) :
    ∀ (L : List Lit) (acc : Array Lit),
      x ∈ (L.foldl (fun acc lit => if p lit then acc.push (f lit) else acc) acc).toList →
      x ∈ acc.toList ∨ ∃ y ∈ L, x = f y
  | [], acc, h => Or.inl h
  | y :: L, acc, h => by
    rw [List.foldl_cons] at h
    rcases foldl_push_mem p f x L _ h with h | ⟨z, hz, e⟩
    · split at h
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨y, List.mem_cons_self .., h⟩
      · exact Or.inl h
    · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, e⟩

private theorem newAndRhs_mem {c : Closure} {lhs x : Lit} (h : x ∈ (newAndRhs c lhs).toList) :
    ∃ y ∈ c.lits.toList, x = NOT y := by
  unfold newAndRhs at h
  rw [← Array.foldl_toList] at h
  rcases foldl_push_mem (fun lit => lhs != lit) NOT x _ _ h with h | h
  · simp at h
  · exact h

private theorem newXorRhs_mem {c : Closure} {lhs x : Lit} (h : x ∈ (newXorRhs c lhs).toList) : x ∈ c.lits.toList := by
  unfold newXorRhs at h
  rw [← Array.foldl_toList] at h
  rcases foldl_push_mem (fun lit => lit != lhs && lit != NOT lhs) id x _ _ h with h | ⟨y, hy, e⟩
  · simp at h
  · rw [e]; exact hy

/-! ### Literals of the extraction -/

private theorem LitE.lt {u : Solver} {x : Lit} (h : LitE u x) : x.toNat < 2 * u.vars.toNat := validLit_lt h.valid

private theorem LitE.not {u : Solver} (hc : u.Core) {x : Lit} (h : LitE u x) : LitE u (NOT x) := by
  refine ⟨validLit_not h.valid, ?_, by rw [IDX_NOT]; exact h.act⟩
  have := unassigned_of_value hc h.unas false
  simp only [Bool.false_eq_true, ite_false] at this
  exact (value_zero hc _).mpr this

private theorem NOT_eq_comm {a b : Lit} (h : NOT a = b) : a = NOT b := by rw [← h, NOT_NOT]

private theorem NOT_ne_NOT {a b : Lit} (h : a ≠ b) : NOT a ≠ NOT b := fun e => h (NOT_inj e)

private theorem toNat_ne {a b : Lit} (h : a ≠ b) : a.toNat ≠ b.toNat := fun e => h (UInt32.toNat_inj.mp e)

private theorem binE_sp {u : Solver} {a b : Lit} (ha : LitE u a) (hb : LitE u b) (hne : a ≠ b) (hnt : b ≠ NOT a)
    (hi : Implied Φ [a, b]) : BinE Φ u (sp a b) := by
  unfold sp; split
  · rename_i hab; exact ⟨hi, ha, hb, hab, hnt⟩
  · rename_i hab
    refine ⟨hi.perm (fun x hx => ?_), hb, ha, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; exact hx.symm
    · show b < a
      have h1 : ¬ a.toNat < b.toNat := hab
      have h2 := toNat_ne hne
      exact UInt32.lt_iff_toNat_lt.mpr (by omega)
    · show a ≠ NOT b
      exact fun e => hnt (by rw [e, NOT_NOT])

/-! ### Solver frames -/

/-- The solver fields kept by the closure operations during extraction. -/
private structure VFr (v v' : Solver) : Prop where
  st : stripE v' = stripE v
  arena : v'.arena = v.arena
  watches : v'.watches = v.watches
  marks : v'.marks = v.marks
  ana : v'.analyzed = v.analyzed
  act : actF v'.flags = actF v.flags
  fx : fxS v'.flags = fxS v.flags
  watching : v'.watching = v.watching

private theorem VFr.refl (v : Solver) : VFr v v := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem VFr.trans {a b c : Solver} (h1 : VFr a b) (h2 : VFr b c) : VFr a c :=
  ⟨h2.st.trans h1.st, h2.arena.trans h1.arena, h2.watches.trans h1.watches, h2.marks.trans h1.marks,
    h2.ana.trans h1.ana, h2.act.trans h1.act, h2.fx.trans h1.fx, h2.watching.trans h1.watching⟩

private theorem VFr.stats (v : Solver) (st : Counters) : VFr v { v with stats := st } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem VFr.oor (v : Solver) : VFr v { v with outOfResources := true } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem strip_nub (s : Solver) (a b : Lit) : strip (s.newUnwatchedBinaryClause a b) = strip s := by
  show strip (((s.markAddedLiteral a).markAddedLiteral b).incClause false false true) = strip s
  have e1 : strip (s.markAddedLiteral a) = strip s := rfl
  have e2 : strip ((s.markAddedLiteral a).markAddedLiteral b) = strip (s.markAddedLiteral a) := rfl
  have e3 : strip (((s.markAddedLiteral a).markAddedLiteral b).incClause false false true) =
      strip ((s.markAddedLiteral a).markAddedLiteral b) := rfl
  rw [e3, e2, e1]

private theorem VFr.nub (v : Solver) (a b : Lit) : VFr v (v.newUnwatchedBinaryClause a b) := by
  have e := strip_nub v a b
  exact ⟨stripE_of_strip e, by have := congrArg Solver.arena e; exact this,
    by have := congrArg Solver.watches e; exact this,
    (newBinaryClauseAux_aux v false false a b).1, by have := congrArg Solver.analyzed e; exact this,
    actF_newBinaryClauseAux v false false a b, fxS_newBinaryClauseAux v false false a b,
    by have := congrArg Solver.watching e; exact this⟩

private theorem EStep.of_vfr {v v' : Solver} (h : VFr v v') : EStep v v' :=
  ⟨h.marks, h.ana, h.watches, h.arena, stripE_vars h.st, stripE_options h.st,
    by have := congrArg Solver.lastIrredundant h.st; exact this, stripE_level h.st, stripE_term h.st,
    fun _ => stripE_asg h.st⟩

private theorem EStep.of_vfr_trans {v v1 v2 : Solver} (h1 : VFr v v1) (h2 : EStep v1 v2) : EStep v v2 :=
  ⟨h2.marks.trans h1.marks, h2.ana.trans h1.ana, h2.watches.trans h1.watches, h2.arena.trans h1.arena,
    h2.vars.trans (stripE_vars h1.st), h2.options.trans (stripE_options h1.st),
    h2.last.trans (by have := congrArg Solver.lastIrredundant h1.st; exact this),
    h2.level.trans (stripE_level h1.st), h2.term.trans (stripE_term h1.st),
    fun e => (h2.asg e).trans (stripE_asg h1.st)⟩

/-! ### Closure frames -/

/-- The closure fields kept by finding and creating gates. -/
private structure KFr (c c' : Closure) : Prop where
  bin : c'.binaries = c.binaries
  sch : c'.schedule = c.schedule
  sched : c'.scheduled = c.scheduled
  head : c'.head = c.head
  lits : c'.lits = c.lits
  neg : c'.negbincount = c.negbincount
  large : c'.largecount = c.largecount
  units : c'.units = c.units

private theorem KFr.refl (c : Closure) : KFr c c := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem KFr.trans {a b c : Closure} (h1 : KFr a b) (h2 : KFr b c) : KFr a c :=
  ⟨h2.bin.trans h1.bin, h2.sch.trans h1.sch, h2.sched.trans h1.sched, h2.head.trans h1.head,
    h2.lits.trans h1.lits, h2.neg.trans h1.neg, h2.large.trans h1.large, h2.units.trans h1.units⟩

private theorem MStep.refl (c : Closure) : MStep c c := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem GStep.refl (c : Closure) : GStep c c := ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩

private theorem GStep.of_m {c c' : Closure} (h : MStep c c') : GStep c c' :=
  ⟨h.lits, h.neg, h.large, h.units, h.head, by rw [h.gates]; exact Nat.le_refl _⟩

private theorem GStep.trans {a b c : Closure} (h1 : GStep a b) (h2 : GStep b c) : GStep a c :=
  ⟨h2.lits.trans h1.lits, h2.neg.trans h1.neg, h2.large.trans h1.large, h2.units.trans h1.units,
    h2.head.trans h1.head, Nat.le_trans h1.size h2.size⟩

private theorem GStep.of_k {c c' : Closure} (h : KFr c c') (hs : c.gates.size ≤ c'.gates.size) : GStep c c' :=
  ⟨h.lits, h.neg, h.large, h.units, h.head, hs⟩

private theorem findLoop_kfr (tag : Nat) (hash : UInt32) (lits : Array Lit) (except : Option Nat) (start : Nat)
    (c : Closure) (k : Nat) : KFr c (findLoop tag hash lits except start c k).2 := by
  rw [findLoop]
  split
  · dsimp only
    split
    · exact KFr.refl c
    split
    · split
      · exact findLoop_kfr tag hash lits except start c (k + 1)
      · exact KFr.refl c
    rename_i he0 he1
    split
    · split
      · exact (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : KFr c (c.lazyRemove _ _ _)).trans
          (findLoop_kfr tag hash lits except start _ (k + 1))
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    split
    · exact KFr.refl c
    · split
      · exact findLoop_kfr tag hash lits except start c (k + 1)
      · exact KFr.refl c
  · exact KFr.refl c
termination_by c.table.size - k
decreasing_by
  all_goals first
    | omega
    | (simp only [lazyRemove_size] at *; omega)

private theorem findGate_kfr (c : Closure) (s : Solver) (tag : Nat) (hash : UInt32) (lits : Array Lit)
    (except : Option Nat) : KFr c (c.findGate s tag hash lits except).2.1 := by
  unfold findGate
  split
  · exact KFr.refl c
  · dsimp only
    have h := findLoop_kfr tag hash lits except (reduceHash hash c.table.size) c 0
    generalize findLoop tag hash lits except (reduceHash hash c.table.size) c 0 = r at h ⊢
    obtain ⟨o, c'⟩ := r
    cases o with
    | some g => exact h
    | none => exact h

private theorem vfr_find (c : Closure) (v : Solver) (tag : Nat) (hash : UInt32) (lits : Array Lit)
    (except : Option Nat) (ht : TableOK c) : VFr v (c.findGate v tag hash lits except).2.2 := by
  rcases (findGate_spec c v tag hash lits except ht).2 with e | e <;> rw [e]
  · exact VFr.refl v
  · exact VFr.stats v _

private theorem indexGate_kfr (c : Closure) (s : Solver) (id : Nat) : KFr c (c.indexGate s id).1 := by
  have hk : KFr c (if c.isFull then c.resize else c) := by
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact KFr.refl c
  unfold indexGate
  dsimp only
  split
  · exact ⟨hk.bin, hk.sch, hk.sched, hk.head, hk.lits, hk.neg, hk.large, hk.units⟩
  · exact hk

private theorem connectFold_occ (id : Nat) : ∀ (rhs : List Lit) (c : Closure),
    KFr c (rhs.foldl (fun c lit => c.connectOccurrence lit id) c) ∧
    ∀ (l j : Nat), j ∈ ((rhs.foldl (fun c lit => c.connectOccurrence lit id) c).occurrences[l]!).toList →
      j ∈ (c.occurrences[l]!).toList ∨ (j = id ∧ ∃ x ∈ rhs, x.toNat = l)
  | [], c => ⟨KFr.refl c, fun _ _ h => Or.inl h⟩
  | x :: xs, c => by
    obtain ⟨k1, o1⟩ := connectFold_occ id xs (c.connectOccurrence x id)
    refine ⟨(⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : KFr c (c.connectOccurrence x id)).trans k1,
      fun l j hj => ?_⟩
    rcases o1 l j hj with h | ⟨e, y, hy, ey⟩
    · rcases modify_push_mem h with h | ⟨e1, e2⟩
      · exact Or.inl h
      · exact Or.inr ⟨e2, x, List.mem_cons_self .., e1⟩
    · exact Or.inr ⟨e, y, List.mem_cons_of_mem _ hy, ey⟩

private theorem newGate_aux2 {c c1 : Closure} (e2 : c1.repr = c.repr) (hk : KFr c c1)
    (ho : c1.occurrences = c.occurrences) (rhs : Array Lit) (s : Solver) (id : Nat) :
    ((rhs.foldl (fun d lit => d.connectOccurrence lit id) c1).indexGate s id).1.repr = c.repr ∧
    KFr c ((rhs.foldl (fun d lit => d.connectOccurrence lit id) c1).indexGate s id).1 ∧
    ∀ l j, j ∈ (((rhs.foldl (fun d lit => d.connectOccurrence lit id) c1).indexGate s id).1.occurrences[l]!).toList →
      j ∈ (c.occurrences[l]!).toList ∨ (j = id ∧ ∃ x ∈ rhs.toList, x.toNat = l) := by
  rw [← Array.foldl_toList]
  obtain ⟨f1, -, -, -⟩ := connectFold_fields rhs.toList id c1
  obtain ⟨k1, o1⟩ := connectFold_occ id rhs.toList c1
  generalize rhs.toList.foldl (fun d lit => d.connectOccurrence lit id) c1 = c2 at f1 k1 o1 ⊢
  obtain ⟨i1, -, -⟩ := indexGate_fields c2 s id
  obtain ⟨io, -⟩ := indexGate_occ c2 s id
  refine ⟨i1.trans (f1.trans e2), (hk.trans k1).trans (indexGate_kfr c2 s id), fun l j hj => ?_⟩
  rw [io] at hj
  rcases o1 l j hj with h | h
  · rw [ho] at h; exact Or.inl h
  · exact Or.inr h

/-- The frame of `new_gate`: the representatives are kept, and the new gate is only connected to
  the occurrences of its literals. -/
private theorem newGate_frame (c : Closure) (s : Solver) (tag : Nat) (hash : UInt32) (lhs : Lit) (rhs : Array Lit) :
    (c.newGate s tag hash lhs rhs).2.1.repr = c.repr ∧ KFr c (c.newGate s tag hash lhs rhs).2.1 ∧
    ∀ l j, j ∈ ((c.newGate s tag hash lhs rhs).2.1.occurrences[l]!).toList →
      j ∈ (c.occurrences[l]!).toList ∨ (j = c.gates.size ∧ ∃ x ∈ rhs.toList, x.toNat = l) := by
  unfold newGate
  dsimp only
  refine newGate_aux2 (c := c) ?_ ?_ ?_ rhs s c.gates.size
  · rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rfl

/-! ### The extraction invariant without the scratch fields -/

/-- The scratch fields of `EI` through a step that keeps `marks`, `analyzed` and the watches. -/
theorem EI.of_ec {u v v' : Solver} {c c' : Closure} (h : EI Φ u c v) (hs : EStep v v') (h' : EC Φ u c' v') :
    EI Φ u c' v' := by
  have hm : MarksClean v' := by unfold MarksClean; rw [hs.marks, hs.vars]; exact h.marks
  have ha : v'.analyzed.size = 0 := by rw [hs.ana]; exact h.ana
  have hwl : ∀ l, l < 2 * u.vars.toNat → (v'.watches[l]!).data.size = 0 := by
    rw [hs.watches]; exact h.wlow
  exact { toEC := h', marks := hm, ana := ha, wlow := hwl, msz := by rw [hs.marks]; exact h.msz }

theorem EO.of_eoc {u v v' : Solver} {c c' : Closure} (h : EI Φ u c v) (hs : EStep v v') (h' : EOC Φ u c' v') :
    EO Φ u c' v' :=
  ⟨h'.1, fun e => h.of_ec hs (h'.2 e)⟩

theorem EC.inc {u v : Solver} {c : Closure} (h : EC Φ u c v) : v.inconsistent = false := by
  rw [stripE_inconsistent h.fr.st]; exact h.root.inc

theorem EC.eoc {u v : Solver} {c : Closure} (h : EC Φ u c v) : EOC Φ u c v :=
  ⟨fun e => (by rw [h.inc] at e; cases e), fun _ => h⟩

private theorem EC.core {u v : Solver} {c : Closure} (h : EC Φ u c v) : u.Core := h.root.inv.inv.core

private theorem EC.n32 {u v : Solver} {c : Closure} (h : EC Φ u c v) : 2 * u.vars.toNat < 2 ^ 32 := by
  have := h.root.inv.inv.ws.varsBound; omega

private theorem EC.val {u v : Solver} {c : Closure} (h : EC Φ u c v) {x : Lit} (hx : LitE u x) : v.value x = 0 := by
  rw [stripE_value h.fr.st]; exact hx.unas

private theorem EC.vfr {u v v' : Solver} {c : Closure} (h : EC Φ u c v) (hv : VFr v v') : EC Φ u c v' :=
  { h with
    fr := h.fr.of_strip hv.st hv.arena hv.act hv.fx
    wsz := by rw [hv.watches]; exact h.wsz
    whigh := by rw [hv.watches]; exact h.whigh
    watching := by rw [hv.watching]; exact h.watching }

/-! ### Gates and representatives under closure steps -/

private theorem findRepr_congr {c c' : Closure} (e : c'.repr = c.repr) (x : Lit) : c'.findRepr x = c.findRepr x := by
  unfold findRepr
  have : ∀ (r : Array Lit) (h1 : ∀ i : Nat, (r[i]!).toNat ≤ i), r = c.repr →
      reprLoop r h1 x = reprLoop c.repr c.hrepr x := by
    intro r h1 e; subst e; rfl
  exact this _ _ e

private theorem iteCl_congr {a b : Gate} (h1 : a.lhs = b.lhs) (h2 : a.rhs = b.rhs) : iteCl a = iteCl b := by
  unfold iteCl; rw [h1, h2]

private theorem GLits.keep {P : Lit → Prop} {c c' : Closure} (hk : GKeep c.gates c'.gates) (h : GLits P c) :
    GLits P c' := by
  intro id hid hg
  rw [hk.size] at hid; rw [hk.garbage] at hg
  rw [hk.lhs, hk.rhs]; exact h id hid hg

private theorem GShape.keep {c c' : Closure} (hk : GKeep c.gates c'.gates) (h : GShape c) : GShape c' := by
  intro id hid hg
  rw [hk.size] at hid; rw [hk.garbage] at hg
  unfold Shape; rw [hk.tag, hk.rhs]; exact h id hid hg

private theorem ITEC.keep {Q : List Lit → Prop} {c c' : Closure} (hk : GKeep c.gates c'.gates)
    (hcls : ∀ x y, SameCls c x y → SameCls c' x y) (h : ITEC Q c) : ITEC Q c' := by
  intro id hid hg ht C hC
  rw [hk.size] at hid; rw [hk.garbage] at hg; rw [hk.tag] at ht
  rw [iteCl_congr (hk.lhs id) (hk.rhs id)] at hC
  obtain ⟨C0, hq, hf⟩ := h id hid hg ht C hC
  exact ⟨C0, hq, forall₂_imp hcls hf⟩

private theorem OccITE.keep {ex : Nat} {c c' : Closure} (hk : GKeep c.gates c'.gates)
    (ho : c'.occurrences = c.occurrences) (h : OccITE ex c) : OccITE ex c' := by
  intro x hx id hm hid hg ht
  rw [ho] at hm; rw [hk.size] at hid; rw [hk.garbage] at hg; rw [hk.tag] at ht
  rw [hk.rhs]; exact h x hx id hm hid hg ht

private theorem XorND.keep {c c' : Closure} (hk : GKeep c.gates c'.gates) (h : XorND c) : XorND c' := by
  intro id hid hg ht
  rw [hk.size] at hid; rw [hk.garbage] at hg; rw [hk.tag] at ht
  rw [hk.rhs]; exact h id hid hg ht

private theorem sameCls_congr {c c' : Closure} (e : c'.repr = c.repr) {x y : Lit} (h : SameCls c x y) :
    SameCls c' x y := by
  unfold SameCls at *; rw [findRepr_congr e, findRepr_congr e]; exact h

/-- A closure step that keeps the representatives, the semantic fields of the gates and the
  occurrences (looking up gates). -/
private theorem EC.ckeep {u v : Solver} {c c' : Closure} (h : EC Φ u c v) (hr : c'.repr = c.repr)
    (hk : GKeep c.gates c'.gates) (ht : TableOK c') (ho : c'.occurrences = c.occurrences) (hf : KFr c c') :
    EC Φ u c' v :=
  { h with
    ci := ⟨by rw [hr]; exact h.ci.rsize, by rw [hr]; exact h.ci.repr, ht, hk.gatesOK h.ci.gates⟩
    bins := by rw [hf.bin]; exact h.bins
    bcomp := by rw [hf.bin]; exact h.bcomp
    lits := h.lits.keep hk
    shape := h.shape.keep hk
    links := by unfold Links; rw [hr, hf.bin]; exact h.links
    rneg := by unfold ReprNeg; rw [hr]; exact h.rneg
    itec := h.itec.keep hk (fun _ _ e => sameCls_congr hr e)
    occ := h.occ.keep hk ho
    xnd := h.xnd.keep hk
    occb := by rw [ho, hk.size]; exact h.occb
    sch := by rw [hf.sch]; exact h.sch
    hd := by rw [hf.head]; exact h.hd
    sched := by rw [hf.sched]; exact h.sched
    schd := by rw [hf.sched, hf.sch]; exact h.schd }

private theorem reprLoop_litE {u : Solver} {r : Array Lit} (hr : ∀ i : Nat, (r[i]!).toNat ≤ i) {n : Nat}
    (hlk : ∀ i, i < n → r[i]! ≠ litOf i → LitE u r[i]!) (hn : ∀ x, LitE u x → x.toNat < n) :
    ∀ x, LitE u x → LitE u (reprLoop r hr x) := by
  intro x
  induction x using reprLoop.induct r hr with
  | case1 res next hne => intro hx; rw [reprLoop_eq, ite_eq_left hne]; exact hx
  | case2 res next hne ih =>
    intro hx
    rw [reprLoop_eq, ite_eq_right hne]
    exact ih (hlk res.toNat (hn res hx) (fun e => hne (e.trans (litOf_toNat res)).symm))

private theorem EC.reprLitE {u v : Solver} {c : Closure} (h : EC Φ u c v) {x : Lit} (hx : LitE u x) :
    LitE u (c.findRepr x) :=
  reprLoop_litE c.hrepr (fun i hi hne => (h.links i hi hne).2.1) (fun _ hy => hy.lt) x hx

/-- Changing only roots of the representatives keeps the classes. -/
private theorem reprLoop_coarse (r r' : Array Lit) (h : ∀ i : Nat, (r[i]!).toNat ≤ i) (h' : ∀ i : Nat, (r'[i]!).toNat ≤ i)
    (hag : ∀ y : Lit, r[y.toNat]! ≠ y → r'[y.toNat]! = r[y.toNat]!) (x : Lit) :
    reprLoop r' h' x = reprLoop r' h' (reprLoop r h x) := by
  induction x using reprLoop.induct r h with
  | case1 res next hn => rw [reprLoop_eq r h res, ite_eq_left hn]
  | case2 res next hn ih =>
    rw [reprLoop_eq r h res, ite_eq_right hn, ← ih]
    have e : r'[res.toNat]! = r[res.toNat]! := hag res (fun e => hn e.symm)
    rw [reprLoop_eq r' h' res, ite_eq_right (by rw [e]; exact hn), e]

/-! ### Binary clauses in dense mode -/

private theorem abcUnit_inv {s : Solver} {a b : Lit} (hne : a ≠ b) (ha : s.value a = 0) (hb : s.value b = 0) :
    abcUnit s a b = INVALID_LIT := by
  unfold abcUnit
  simp only [ha, hb]
  have : (a == b) = false := by simpa using hne
  rw [this]
  have e : vFalse 0 = false := by decide
  simp [e]

/-- `add_binary_clause` in dense mode on two unassigned literals saves the clause. -/
private theorem abc_dense (c : Closure) {s : Solver} {a b : Lit} (hi : s.inconsistent = false) (hw : s.watching = false)
    (hn : a ≠ NOT b) (hne : a ≠ b) (ha : s.value a = 0) (hb : s.value b = 0) (h : AbcPre s a b) :
    c.addBinaryClause s a b h = ({ c with binaries := c.binaries.push (sp a b) }, s.newUnwatchedBinaryClause a b) := by
  unfold addBinaryClause
  have e2 : (a == NOT b) = false := by simpa using hn
  have e3 : vTrue (s.value a) = false := by rw [ha]; decide
  have e4 : vTrue (s.value b) = false := by rw [hb]; decide
  have e5 : (abcUnit s a b != INVALID_LIT) = false := by rw [abcUnit_inv hne ha hb]; decide
  simp only [hi, e2, e3, e4, e5, hw, Bool.false_eq_true, dite_false, ite_false]
  rfl

/-! ### Merging -/

/-- The facts on the larger representative `L` and the smaller one `S` of a merge. -/
private structure LSF (Φ : (Nat → Bool) → Prop) (u : Solver) (c : Closure) (L S : Lit) : Prop where
  hL : LitE u L
  hS : LitE u S
  ne : L ≠ S
  nn : L ≠ NOT S
  sv : SameVal Φ L S
  rL : c.repr[L.toNat]! = L

private theorem ls_of {u v : Solver} {c : Closure} (h : EC Φ u c v) {lit other : Lit} (hl : LitE u lit)
    (ho : LitE u other) (hr : ¬ c.findRepr lit = c.findRepr other)
    (hn : ¬ c.findRepr lit = NOT (c.findRepr other)) (hs : SameVal Φ (c.findRepr lit) (c.findRepr other)) :
    LSF Φ u c (if c.findRepr lit < c.findRepr other then c.findRepr other else c.findRepr lit)
      (if c.findRepr lit < c.findRepr other then c.findRepr lit else c.findRepr other) := by
  have hrl := h.reprLitE hl
  have hro := h.reprLitE ho
  split
  · exact ⟨hro, hrl, Ne.symm hr, fun e => hn (by rw [e, NOT_NOT]), hs.symm, findRepr_fix c other⟩
  · exact ⟨hrl, hro, hr, hn, hs, findRepr_fix c lit⟩

private theorem abcPre_pair {u v : Solver} {c : Closure} (h : EC Φ u c v) {L S : Lit} (F : LSF Φ u c L S) :
    AbcPre v (NOT L) S ∧
      ∀ (c1 : Closure) (h1 : AbcPre v (NOT L) S), AbcPre (c1.addBinaryClause v (NOT L) S h1).2 L (NOT S) := by
  have hc := h.core
  have hNL := F.hL.not hc
  have hNS := F.hS.not hc
  have hne1 : NOT L ≠ S := fun e => F.nn (NOT_eq_comm e)
  refine ⟨fun _ _ _ _ h5 => ?_, fun c1 h1 => ?_⟩
  · rw [abcUnit_inv hne1 (h.val hNL) (h.val F.hS)] at h5; exact absurd h5 (by decide)
  · rw [abc_dense c1 h.inc h.watching (NOT_ne_NOT F.ne) hne1 (h.val hNL) (h.val F.hS) h1]
    have h' := h.vfr (VFr.nub v (NOT L) S)
    intro _ _ _ _ h5
    dsimp only at h5
    rw [abcUnit_inv F.nn (h'.val F.hL) (h'.val hNS)] at h5; exact absurd h5 (by decide)

private theorem scheduleLiteral_schd (c : Closure) (L : Lit)
    (h : ∀ i : Nat, c.scheduled[i]! = true → 0 < c.schedule.size) :
    ∀ i : Nat, (c.scheduleLiteral L).scheduled[i]! = true → 0 < (c.scheduleLiteral L).schedule.size := by
  unfold scheduleLiteral; dsimp only; split
  · exact h
  · intro _ _; rw [Array.size_push]; omega

private theorem scheduleLiteral_fields (c : Closure) (L : Lit) :
    (c.scheduleLiteral L).repr = c.repr ∧ (c.scheduleLiteral L).gates = c.gates ∧
    (c.scheduleLiteral L).binaries = c.binaries ∧ (c.scheduleLiteral L).occurrences = c.occurrences ∧
    (c.scheduleLiteral L).table = c.table ∧ (c.scheduleLiteral L).lits = c.lits ∧
    (c.scheduleLiteral L).negbincount = c.negbincount ∧ (c.scheduleLiteral L).largecount = c.largecount ∧
    (c.scheduleLiteral L).units = c.units ∧ (c.scheduleLiteral L).head = c.head ∧
    (c.scheduleLiteral L).scheduled.size = c.scheduled.size ∧
    ∀ l ∈ (c.scheduleLiteral L).schedule.toList, l ∈ c.schedule.toList ∨ l = L := by
  unfold scheduleLiteral; dsimp only; split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun l h => Or.inl h⟩
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Array.size_set! _ _ _, fun l h => ?_⟩
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h
    exact h

private theorem set2_get {a : Array Lit} {i j : Nat} {x y : Lit} (hi : i < a.size) (hj : j < a.size) (k : Nat) :
    ((a.set! i x).set! j y)[k]! = if k = j then y else if k = i then x else a[k]! := by
  rw [getElem!_set!_ite, getElem!_set!_ite, Array.size_set!]
  by_cases e1 : j = k
  · rw [ite_eq_left ⟨e1, hj⟩, ite_eq_left e1.symm]
  · rw [ite_eq_right (fun h => e1 h.1), ite_eq_right (Ne.symm e1)]
    by_cases e2 : i = k
    · rw [ite_eq_left ⟨e2, hi⟩, ite_eq_left e2.symm]
    · rw [ite_eq_right (fun h => e2 h.1), ite_eq_right (Ne.symm e2)]

/-- The invariant after the two `repr` updates, the two saved binary clauses and the scheduling
  of a merge. -/
private theorem EC.merge {u v v' : Solver} {c : Closure} (h : EC Φ u c v) {L S : Lit} (F : LSF Φ u c L S)
    (C : Closure) (hr : C.repr = (c.repr.set! L.toNat S).set! (NOT L).toNat (NOT S)) (hg : C.gates = c.gates)
    (hb : C.binaries = (c.binaries.push (sp (NOT L) S)).push (sp L (NOT S)))
    (ho : C.occurrences = c.occurrences) (ht : C.table = c.table) (hs : C.schedule = c.schedule)
    (hhd : C.head = c.head) (hsz : C.scheduled = c.scheduled) (hv : VFr v v') :
    EC Φ u (C.scheduleLiteral L) v' := by
  obtain ⟨s1, s2, s3, s4, s5, -, -, -, -, s10, s11, s12⟩ := scheduleLiteral_fields C L
  have s13 := scheduleLiteral_schd C L (by rw [hsz, hs]; exact h.schd)
  generalize C.scheduleLiteral L = c' at s1 s2 s3 s4 s5 s10 s11 s12 s13
  rw [hr] at s1; rw [hg] at s2; rw [hb] at s3; rw [ho] at s4; rw [ht] at s5; rw [hhd] at s10
  rw [hsz] at s11; rw [hs] at s12
  have hc := h.core
  have hn := h.n32
  have hNL := F.hL.not hc
  have hNS := F.hS.not hc
  have hsize := h.ci.rsize
  have hLn := F.hL.lt
  have hNLn := hNL.lt
  have hNLr : c.repr[(NOT L).toNat]! = NOT L := by
    have := h.rneg L.toNat hLn; rw [litOf_toNat, F.rL] at this; exact this
  have hne := toNat_ne (NOT_ne L)
  have hget : ∀ k, c'.repr[k]! = if k = (NOT L).toNat then NOT S else if k = L.toNat then S else c.repr[k]! := by
    intro k; rw [s1]; exact set2_get (by omega) (by omega) k
  have hgL : c'.repr[L.toNat]! = S := by rw [hget, ite_eq_right (Ne.symm hne), ite_eq_left rfl]
  have hgNL : c'.repr[(NOT L).toNat]! = NOT S := by rw [hget, ite_eq_left rfl]
  have hgO : ∀ k, k ≠ L.toNat → k ≠ (NOT L).toNat → c'.repr[k]! = c.repr[k]! := by
    intro k h1 h2; rw [hget, ite_eq_right h2, ite_eq_right h1]
  have hmem : ∀ p, p ∈ c'.binaries.toList → p ∈ c.binaries.toList ∨ p = sp (NOT L) S ∨ p = sp L (NOT S) := by
    intro p hp; rw [s3] at hp
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hp
    rcases hp with (hp | hp) | hp
    · exact Or.inl hp
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr hp)
  have hmem' : ∀ p, (p ∈ c.binaries.toList ∨ p = sp (NOT L) S ∨ p = sp L (NOT S)) → p ∈ c'.binaries.toList := by
    intro p hp; rw [s3]
    simp only [Array.toList_push, List.mem_append, List.mem_singleton]
    rcases hp with hp | hp | hp
    · exact Or.inl (Or.inl hp)
    · exact Or.inl (Or.inr hp)
    · exact Or.inr hp
  have hag : ∀ y : Lit, c.repr[y.toNat]! ≠ y → c'.repr[y.toNat]! = c.repr[y.toNat]! := by
    intro y hy
    refine hgO _ (fun e => hy ?_) (fun e => hy ?_)
    · rw [UInt32.toNat_inj.mp e]; exact F.rL
    · rw [UInt32.toNat_inj.mp e]; exact hNLr
  have hcls : ∀ x y, SameCls c x y → SameCls c' x y := by
    intro x y e
    unfold SameCls findRepr at *
    rw [reprLoop_coarse c.repr c'.repr c.hrepr c'.hrepr hag x,
      reprLoop_coarse c.repr c'.repr c.hrepr c'.hrepr hag y, e]
  have hgk : GKeep c.gates c'.gates := by rw [s2]; exact GKeep.refl _
  refine ⟨h.root, h.fr.of_strip hv.st hv.arena hv.act hv.fx, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    h.itec.keep hgk hcls, h.occ.keep hgk s4, h.xnd.keep hgk, by rw [hv.watches]; exact h.wsz,
    by rw [hv.watches]; exact h.whigh, by rw [s4, s2]; exact h.occb, ?_, by rw [s10]; exact h.hd,
    by rw [s11]; exact h.sched, by rw [hv.watching]; exact h.watching, s13⟩
  · rw [s1, Array.size_set!, Array.size_set!]; exact hsize
  · rw [s1]; exact (h.ci.repr.set F.sv).set F.sv.not
  · unfold TableOK; rw [s5, s2]; exact h.ci.tab
  · rw [s2]; exact h.ci.gates
  · intro p hp
    rcases hmem p hp with hp | rfl | rfl
    · exact h.bins p hp
    · exact binE_sp hNL F.hS (fun e => F.nn (NOT_eq_comm e)) (fun e => F.ne (by rw [NOT_NOT] at e; exact e.symm))
        F.sv.implied1
    · exact binE_sp F.hL hNS F.nn (NOT_ne_NOT (Ne.symm F.ne)) F.sv.implied2
  · intro a b h1 h2 h3 h4; exact hmem' _ (Or.inl (h.bcomp a b h1 h2 h3 h4))
  · unfold GLits; rw [s2]; exact h.lits
  · unfold GShape; rw [s2]; exact h.shape
  · intro i hi hne'
    by_cases e1 : i = (NOT L).toNat
    · subst e1
      rw [hgNL, litOf_toNat, NOT_NOT]
      exact ⟨hNL, hNS, hmem' _ (Or.inr (Or.inr rfl)), hmem' _ (Or.inr (Or.inl (by rw [NOT_NOT])))⟩
    · by_cases e2 : i = L.toNat
      · subst e2
        rw [hgL, litOf_toNat]
        exact ⟨F.hL, F.hS, hmem' _ (Or.inr (Or.inl rfl)), hmem' _ (Or.inr (Or.inr rfl))⟩
      · rw [hgO i e2 e1] at hne' ⊢
        obtain ⟨a1, a2, a3, a4⟩ := h.links i hi hne'
        exact ⟨a1, a2, hmem' _ (Or.inl a3), hmem' _ (Or.inl a4)⟩
  · intro i hi
    have hx : (litOf i).toNat = i := toNat_litOf (by omega)
    by_cases e1 : litOf i = L
    · have ei : i = L.toNat := by rw [← hx, e1]
      rw [e1, hgNL, ei, hgL]
    · by_cases e2 : litOf i = NOT L
      · have ei : i = (NOT L).toNat := by rw [← hx, e2]
        rw [e2, NOT_NOT, hgL, ei, hgNL, NOT_NOT]
      · have h1 : (NOT (litOf i)).toNat ≠ L.toNat := fun e => e2 (by rw [← UInt32.toNat_inj.mp e, NOT_NOT])
        have h2 : (NOT (litOf i)).toNat ≠ (NOT L).toNat := fun e => e1 (NOT_inj (UInt32.toNat_inj.mp e))
        have h3 : i ≠ L.toNat := fun e => e1 (by rw [e, litOf_toNat])
        have h4 : i ≠ (NOT L).toNat := fun e => e2 (by rw [e, litOf_toNat])
        rw [hgO _ h1 h2, hgO i h3 h4]; exact h.rneg i hi
  · intro l hl
    rcases s12 l hl with h1 | h1
    · exact h.sch l h1
    · rw [h1]; exact hLn

private theorem mstep_merge {c : Closure} (C : Closure) (L : Lit) (hg : C.gates = c.gates) (ho : C.occurrences = c.occurrences)
    (ht : C.table = c.table) (hl : C.lits = c.lits) (hn : C.negbincount = c.negbincount)
    (hla : C.largecount = c.largecount) (hu : C.units = c.units) (hh : C.head = c.head) :
    MStep c (C.scheduleLiteral L) := by
  obtain ⟨-, s2, -, s4, s5, s6, s7, s8, s9, s10, -, -⟩ := scheduleLiteral_fields C L
  exact ⟨s2.trans hg, s4.trans ho, s5.trans ht, s6.trans hl, s7.trans hn, s8.trans hla, s9.trans hu, s10.trans hh⟩

/-- The merge branch of `merge_literals`. -/
private theorem merge_branch {u v : Solver} {c : Closure} (h : EC Φ u c v) {L S : Lit} (F : LSF Φ u c L S)
    {c2 : Closure} (e2r : c2.repr = (c.repr.set! L.toNat S).set! (NOT L).toNat (NOT S)) (e2g : c2.gates = c.gates)
    (e2o : c2.occurrences = c.occurrences) (e2t : c2.table = c.table) (e2k : KFr c c2)
    (q1 : AbcPre v (NOT L) S) (q2 : AbcPre (c2.addBinaryClause v (NOT L) S q1).2 L (NOT S)) :
    EOC Φ u (((c2.addBinaryClause v (NOT L) S q1).1.addBinaryClause (c2.addBinaryClause v (NOT L) S q1).2 L
        (NOT S) q2).1.scheduleLiteral L)
      (INC! ((c2.addBinaryClause v (NOT L) S q1).1.addBinaryClause (c2.addBinaryClause v (NOT L) S q1).2 L
        (NOT S) q2).2 congruent) ∧
    EStep v (INC! ((c2.addBinaryClause v (NOT L) S q1).1.addBinaryClause (c2.addBinaryClause v (NOT L) S q1).2 L
        (NOT S) q2).2 congruent) ∧
    MStep c (((c2.addBinaryClause v (NOT L) S q1).1.addBinaryClause (c2.addBinaryClause v (NOT L) S q1).2 L
        (NOT S) q2).1.scheduleLiteral L) := by
  have hc := h.core
  have hNL := F.hL.not hc
  have hNS := F.hS.not hc
  have hne1 : NOT L ≠ S := fun e => F.nn (NOT_eq_comm e)
  have e1 := abc_dense c2 h.inc h.watching (NOT_ne_NOT F.ne) hne1 (h.val hNL) (h.val F.hS) q1
  have hv1 := VFr.nub v (NOT L) S
  have h1 := h.vfr hv1
  have eX2 : (c2.addBinaryClause v (NOT L) S q1).2 = v.newUnwatchedBinaryClause (NOT L) S := by rw [e1]
  have e2 := abc_dense (c2.addBinaryClause v (NOT L) S q1).1 (s := (c2.addBinaryClause v (NOT L) S q1).2)
    (by rw [eX2]; exact h1.inc) (by rw [eX2]; exact h1.watching) (by rw [NOT_NOT]; exact F.ne) F.nn
    (by rw [eX2]; exact h1.val F.hL) (by rw [eX2]; exact h1.val hNS) q2
  rw [e2, e1]
  have hv : VFr v (INC! ((v.newUnwatchedBinaryClause (NOT L) S).newUnwatchedBinaryClause L (NOT S)) congruent) :=
    hv1.trans ((VFr.nub _ L (NOT S)).trans (VFr.stats _ _))
  have hb : (c2.binaries.push (sp (NOT L) S)).push (sp L (NOT S)) =
      (c.binaries.push (sp (NOT L) S)).push (sp L (NOT S)) := by rw [e2k.bin]
  exact ⟨(h.merge F { c2 with binaries := (c2.binaries.push (sp (NOT L) S)).push (sp L (NOT S)) } e2r e2g hb e2o
      e2t e2k.sch e2k.head e2k.sched hv).eoc, EStep.of_vfr hv,
    mstep_merge { c2 with binaries := (c2.binaries.push (sp (NOT L) S)).push (sp L (NOT S)) } L e2g e2o e2t
      e2k.lits e2k.neg e2k.large e2k.units e2k.head⟩

private theorem assign_options (s : Solver) (probing : Bool) (k : UInt32) (bb : Bool) (x : Lit) (rr : UInt32) :
    (s.assign probing k bb x rr).options = s.options := by
  have := congrArg (fun y => y.2.2.2.2.2.2.2.1) (assign_anaSide s probing k bb x rr)
  exact this

/-- The refutation branch of `merge_literals` (complementary classes). -/
private theorem incons_branch {u v : Solver} {c : Closure} (h : EC Φ u c v) (hu : ¬ ∃ β, Φ β) (x : Lit) :
    EOC Φ u c { v.learnedUnit x with inconsistent := true } ∧
      EStep v { v.learnedUnit x with inconsistent := true } := by
  have hlv := learnedUnit_frame (s := v) x
  refine ⟨⟨fun _ => ⟨hu, ?_, ?_⟩, fun e => (by cases e)⟩, ⟨?_, ?_, ?_, ?_, hlv.2.1, ?_, ?_, hlv.1, ?_,
    fun e => (by cases e)⟩⟩
  · show (v.learnedUnit x).level = 0
    rw [hlv.1, stripE_level h.fr.st, h.root.lvl]
  · show (v.learnedUnit x).terminationFlagged = false
    rw [learnedUnit_term, stripE_term h.fr.st, h.root.term]
  · exact assign_marks v v.probing 0 false x UNIT_REASON
  · exact assign_analyzed v v.probing 0 false x UNIT_REASON
  · exact assign_watches v v.probing 0 false x UNIT_REASON
  · exact assign_arena v v.probing 0 false x UNIT_REASON
  · exact assign_options v v.probing 0 false x UNIT_REASON
  · exact assign_lastIrredundant v v.probing 0 false x UNIT_REASON
  · exact learnedUnit_term v x

/-- `merge_literals` during extraction, on the invariant without the scratch fields. -/
theorem mergeE_spec {u v : Solver} {c : Closure} {lit other : Lit} (h : EC Φ u c v)
    (hl : LitE u lit) (ho : LitE u other) (hs : SameVal Φ lit other) :
    c.MergePre v lit other ∧ ∀ hm, EOC Φ u (c.mergeLiterals v lit other hm).2.1 (c.mergeLiterals v lit other hm).2.2 ∧
      EStep v (c.mergeLiterals v lit other hm).2.2 ∧ MStep c (c.mergeLiterals v lit other hm).2.1 := by
  have hvl := h.val hl
  have hvo := h.val ho
  have hsr : SameVal Φ (c.findRepr lit) (c.findRepr other) :=
    (findRepr_val h.ci.repr hl.lt).symm.trans (hs.trans (findRepr_val h.ci.repr ho.lt))
  refine ⟨?_, fun hm => ?_⟩
  · unfold MergePre
    dsimp only
    intro hr
    refine ⟨fun h1 => absurd h1 (by rw [hvl]; decide), fun h1 h4 => absurd h4 (by rw [hvo]; decide),
      fun _ _ hn => ?_⟩
    exact abcPre_pair h (ls_of h hl ho hr hn hsr)
  · unfold mergeLiterals
    dsimp only
    split
    · exact ⟨h.eoc, EStep.of_vfr (VFr.refl v), MStep.refl c⟩
    · rename_i hr
      split
      · rename_i h1; rw [hvl] at h1; exact absurd h1 (by decide)
      · split
        · rename_i h4; rw [hvo] at h4; exact absurd h4 (by decide)
        · split
          · rename_i hn
            have hu : ¬ ∃ β, Φ β := by
              rintro ⟨β, hβ⟩
              have e1 := findRepr_val h.ci.repr hl.lt β hβ
              have e2 := findRepr_val h.ci.repr ho.lt β hβ
              rw [hn, litVal_NOT, ← e2, ← hs β hβ] at e1
              cases hb : litVal β lit <;> rw [hb] at e1 <;> simp at e1
            obtain ⟨i1, i2⟩ := incons_branch h hu
              (if c.findRepr lit < c.findRepr other then c.findRepr lit else c.findRepr other)
            exact ⟨i1, i2, MStep.refl c⟩
          · rename_i hn
            refine merge_branch h (ls_of h hl ho hr hn hsr) ?_ ?_ ?_ ?_ ?_ _ _
            · rfl
            · rfl
            · rfl
            · rfl
            · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### New gates -/

private theorem gkeep_push {gs gs' : Array Gate} {g : Gate} (hk : GKeep (gs.push g) gs') (id : Nat) :
    (id < gs.size → (gs'[id]!).lhs = (gs[id]!).lhs ∧ (gs'[id]!).tag = (gs[id]!).tag ∧
      (gs'[id]!).rhs = (gs[id]!).rhs ∧ (gs'[id]!).garbage = (gs[id]!).garbage) ∧
    (id = gs.size → (gs'[id]!).lhs = g.lhs ∧ (gs'[id]!).tag = g.tag ∧ (gs'[id]!).rhs = g.rhs ∧
      (gs'[id]!).garbage = g.garbage) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hk.lhs, hk.tag, hk.rhs, hk.garbage, getElem!_push_ite, ite_eq_left h]; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [hk.lhs, hk.tag, hk.rhs, hk.garbage, getElem!_push_ite, ite_eq_right (by omega), ite_eq_left h]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- `new_gate` during extraction for a gate that holds, with literals of the extraction. -/
private theorem EC.newGate {u v : Solver} {c : Closure} (h : EC Φ u c v) (tag : Nat) (hash : UInt32) (lhs : Lit)
    (rhs : Array Lit) (hsem : ∀ β, Φ β → litVal β lhs = gateOut β tag rhs) (hlhs : LitE u lhs)
    (hrhs : ∀ x ∈ rhs.toList, LitE u x)
    (hsh : tag = AND_GATE ∨ tag = XOR_GATE ∨ (tag = ITE_GATE ∧ rhs.size = 3))
    (hite : tag = ITE_GATE → ∀ C ∈ iteClL lhs rhs[0]! rhs[1]! rhs[2]!, Sub u C)
    (hxor : tag = XOR_GATE → rhs.toList.Nodup) :
    EC Φ u (c.newGate v tag hash lhs rhs).2.1 (c.newGate v tag hash lhs rhs).2.2 ∧
      VFr v (c.newGate v tag hash lhs rhs).2.2 ∧ GStep c (c.newGate v tag hash lhs rhs).2.1 := by
  have hgok : GOK Φ (2 * u.vars.toNat) { lhs, hash, tag, garbage := false, indexed := false, rhs } :=
    ⟨hsem, hlhs.lt, fun x hx => (hrhs x hx).lt⟩
  obtain ⟨-, hci, hk, hs⟩ := newGate_spec h.ci v tag hash lhs rhs hgok
  obtain ⟨hr, hkf, hocc⟩ := newGate_frame c v tag hash lhs rhs
  have hvf : VFr v (c.newGate v tag hash lhs rhs).2.2 := by
    rcases hs with e | e <;> rw [e]
    · exact VFr.stats v _
    · exact (VFr.oor v).trans (VFr.stats _ _)
  generalize (c.newGate v tag hash lhs rhs).2.1 = c' at hci hk hr hkf hocc ⊢
  generalize (c.newGate v tag hash lhs rhs).2.2 = v' at hvf ⊢
  have gp := gkeep_push hk
  have hsz : c'.gates.size = c.gates.size + 1 := by rw [hk.size, Array.size_push]
  have h0 : EC Φ u c' v :=
    { h with
      ci := hci
      bins := by rw [hkf.bin]; exact h.bins
      bcomp := by rw [hkf.bin]; exact h.bcomp
      lits := by
        intro id hid hgb
        by_cases hlt : id < c.gates.size
        · obtain ⟨a1, -, a3, a4⟩ := (gp id).1 hlt
          rw [a4] at hgb; rw [a1, a3]; exact h.lits id hlt hgb
        · obtain ⟨a1, -, a3, -⟩ := (gp id).2 (by omega)
          rw [a1, a3]; exact ⟨hlhs, hrhs⟩
      shape := by
        intro id hid hgb
        unfold Shape
        by_cases hlt : id < c.gates.size
        · obtain ⟨-, a2, a3, a4⟩ := (gp id).1 hlt
          rw [a4] at hgb; rw [a2, a3]; exact h.shape id hlt hgb
        · obtain ⟨-, a2, a3, -⟩ := (gp id).2 (by omega)
          rw [a2, a3]; exact hsh
      links := by unfold Links; rw [hr, hkf.bin]; exact h.links
      rneg := by unfold ReprNeg; rw [hr]; exact h.rneg
      schd := by rw [hkf.sched, hkf.sch]; exact h.schd
      itec := by
        intro id hid hgb ht C hC
        by_cases hlt : id < c.gates.size
        · obtain ⟨a1, a2, a3, a4⟩ := (gp id).1 hlt
          rw [a4] at hgb; rw [a2] at ht; rw [iteCl_congr a1 a3] at hC
          obtain ⟨C0, hq, hf⟩ := h.itec id hlt hgb ht C hC
          exact ⟨C0, hq, forall₂_imp (fun _ _ e => sameCls_congr hr e) hf⟩
        · obtain ⟨a1, a2, a3, -⟩ := (gp id).2 (by omega)
          rw [a2] at ht; rw [iteCl_congr a1 a3] at hC
          exact ⟨C, hite ht C hC, forall₂_refl (R := SameCls c') (fun _ => rfl) C⟩
      occ := by
        intro x hx id hm hid hgb ht
        rcases hocc _ _ hm with hm | ⟨e, y, hy, ey⟩
        · have hlt := h.occb _ _ hm
          obtain ⟨-, a2, a3, a4⟩ := (gp id).1 hlt
          rw [a4] at hgb; rw [a2] at ht; rw [a3]; exact h.occ x hx id hm hlt hgb ht
        · obtain ⟨-, -, a3, -⟩ := (gp id).2 e
          rw [a3]; exact ⟨y, hy, by rw [UInt32.toNat_inj.mp ey]⟩
      xnd := by
        intro id hid hgb ht
        by_cases hlt : id < c.gates.size
        · obtain ⟨-, a2, a3, a4⟩ := (gp id).1 hlt
          rw [a4] at hgb; rw [a2] at ht; rw [a3]; exact h.xnd id hlt hgb ht
        · obtain ⟨-, a2, a3, -⟩ := (gp id).2 (by omega)
          rw [a2] at ht; rw [a3]; exact hxor ht
      occb := by
        intro l j hj
        rw [hsz]
        rcases hocc l j hj with h1 | ⟨h1, -⟩
        · have := h.occb l j h1; omega
        · omega
      sch := by rw [hkf.sch]; exact h.sch
      hd := by rw [hkf.head]; exact h.hd
      sched := by rw [hkf.sched]; exact h.sched }
  exact ⟨h0.vfr hvf, hvf, GStep.of_k hkf (by omega)⟩

private theorem vfr_ite (b : Bool) (s : Solver) (st : Counters) : VFr s (if b then { s with stats := st } else s) := by
  cases b
  · exact VFr.refl s
  · exact VFr.stats s st

/-- A gate found by `find_gate` during extraction: its output and `lhs` are merged. -/
private theorem find_merge {u v : Solver} {c : Closure} (h : EC Φ u c v) (tag : Nat) (hash : UInt32) (lits : Array Lit)
    {s1 : Solver} (hs1 : VFr (c.findGate v tag hash lits none).2.2 s1) {lhs : Lit} (hlhs : LitE u lhs)
    (hsem : ∀ β, Φ β → litVal β lhs = gateOut β tag lits) (g : Nat)
    (hg : (c.findGate v tag hash lits none).1 = some g) :
    (c.findGate v tag hash lits none).2.1.MergePre s1 ((c.findGate v tag hash lits none).2.1.gates[g]!.lhs) lhs ∧
    ∀ hm, EOC Φ u ((c.findGate v tag hash lits none).2.1.mergeLiterals s1
        ((c.findGate v tag hash lits none).2.1.gates[g]!.lhs) lhs hm).2.1
      ((c.findGate v tag hash lits none).2.1.mergeLiterals s1
        ((c.findGate v tag hash lits none).2.1.gates[g]!.lhs) lhs hm).2.2 ∧
      EStep v ((c.findGate v tag hash lits none).2.1.mergeLiterals s1
        ((c.findGate v tag hash lits none).2.1.gates[g]!.lhs) lhs hm).2.2 ∧
      GStep c ((c.findGate v tag hash lits none).2.1.mergeLiterals s1
        ((c.findGate v tag hash lits none).2.1.gates[g]!.lhs) lhs hm).2.1 := by
  have ht := h.ci.tab
  obtain ⟨⟨f1, f2, f3, f4, f5⟩, -⟩ := findGate_spec c v tag hash lits none ht
  have hk := findGate_kfr c v tag hash lits none
  have hv1 : VFr v s1 := (vfr_find c v tag hash lits none ht).trans hs1
  generalize c.findGate v tag hash lits none = F at f1 f2 f3 f4 f5 hk hs1 hg ⊢
  have hE1 : EC Φ u F.2.1 s1 := (h.ckeep f1 f2 f3 f4 hk).vfr hv1
  obtain ⟨g1, g2, g3, g4, -⟩ := f5 g hg
  have hlg : LitE u (F.2.1.gates[g]!).lhs := (hE1.lits g g1 g2).1
  have hsv : SameVal Φ (F.2.1.gates[g]!).lhs lhs := fun β hβ => by
    have e := (hE1.ci.gates g g1 g2).1 β hβ
    unfold GateSem at e
    rw [e, g3, g4, hsem β hβ]
  obtain ⟨m1, m2⟩ := mergeE_spec hE1 hlg hlhs hsv
  refine ⟨m1, fun hm => ?_⟩
  obtain ⟨e1, e2, e3⟩ := m2 hm
  exact ⟨e1, EStep.of_vfr_trans hv1 e2, (GStep.of_k hk (by rw [f2.size]; exact Nat.le_refl _)).trans (GStep.of_m e3)⟩

/-- No gate found by `find_gate` during extraction: a new gate is added. -/
private theorem find_new {u v : Solver} {c : Closure} (h : EC Φ u c v) (tag : Nat) (hash : UInt32) (lits : Array Lit)
    {s1 : Solver} (hs1 : VFr (c.findGate v tag hash lits none).2.2 s1) {lhs : Lit} (hlhs : LitE u lhs)
    (hrhs : ∀ x ∈ lits.toList, LitE u x) (hsem : ∀ β, Φ β → litVal β lhs = gateOut β tag lits)
    (hsh : tag = AND_GATE ∨ tag = XOR_GATE ∨ (tag = ITE_GATE ∧ lits.size = 3))
    (hite : tag = ITE_GATE → ∀ C ∈ iteClL lhs lits[0]! lits[1]! lits[2]!, Sub u C)
    (hxor : tag = XOR_GATE → lits.toList.Nodup) (hash' : UInt32) :
    EC Φ u ((c.findGate v tag hash lits none).2.1.newGate s1 tag hash' lhs lits).2.1
        ((c.findGate v tag hash lits none).2.1.newGate s1 tag hash' lhs lits).2.2 ∧
      VFr v ((c.findGate v tag hash lits none).2.1.newGate s1 tag hash' lhs lits).2.2 ∧
      GStep c ((c.findGate v tag hash lits none).2.1.newGate s1 tag hash' lhs lits).2.1 := by
  have ht := h.ci.tab
  obtain ⟨⟨f1, f2, f3, f4, -⟩, -⟩ := findGate_spec c v tag hash lits none ht
  have hk := findGate_kfr c v tag hash lits none
  have hv1 : VFr v s1 := (vfr_find c v tag hash lits none ht).trans hs1
  generalize c.findGate v tag hash lits none = F at f1 f2 f3 f4 hk hs1 ⊢
  have hE1 : EC Φ u F.2.1 s1 := (h.ckeep f1 f2 f3 f4 hk).vfr hv1
  obtain ⟨e1, e2, e3⟩ := hE1.newGate tag hash' lhs lits hsem hlhs hrhs hsh hite hxor
  exact ⟨e1, hv1.trans e2, (GStep.of_k hk (by rw [f2.size]; exact Nat.le_refl _)).trans e3⟩

/-! ### AND, XOR and ITE gates -/

private theorem normIte_cl (lhs a b c : Lit) :
    ∀ C ∈ iteClL (if (normalizeIteLits #[a, b, c]).2 then NOT lhs else lhs) (normalizeIteLits #[a, b, c]).1[0]!
      (normalizeIteLits #[a, b, c]).1[1]! (normalizeIteLits #[a, b, c]).1[2]!, C ∈ iteClL lhs a b c := by
  unfold normalizeIteLits
  cases h0 : NEGATED a
  · cases h1 : NEGATED b
    · simp [h0, h1, iteClL]
    · simp [h0, h1, iteClL, NOT_NOT]
  · cases h1 : NEGATED c
    · simp [h0, h1, iteClL, NOT_NOT]
    · simp [h0, h1, iteClL, NOT_NOT]

private theorem findAndLits_eq (c : Closure) (s : Solver) (lits : Array Lit) (except : Option Nat) :
    c.findAndLits s lits except =
      (sortLits lits, c.hashLits AND_GATE (sortLits lits),
        (c.findGate s AND_GATE (c.hashLits AND_GATE (sortLits lits)) (sortLits lits) except).1,
        (c.findGate s AND_GATE (c.hashLits AND_GATE (sortLits lits)) (sortLits lits) except).2.1,
        if (c.findGate s AND_GATE (c.hashLits AND_GATE (sortLits lits)) (sortLits lits) except).1.isSome then
          INC! (c.findGate s AND_GATE (c.hashLits AND_GATE (sortLits lits)) (sortLits lits) except).2.2
            congruent_matched_ands
        else (c.findGate s AND_GATE (c.hashLits AND_GATE (sortLits lits)) (sortLits lits) except).2.2) := by
  unfold findAndLits
  dsimp only

private theorem findIteLits_eq (c : Closure) (s : Solver) (lits : Array Lit) (except : Option Nat) :
    c.findIteLits s lits except =
      ((normalizeIteLits lits).1, (normalizeIteLits lits).2, c.hashLits ITE_GATE (normalizeIteLits lits).1,
        (c.findGate s ITE_GATE (c.hashLits ITE_GATE (normalizeIteLits lits).1) (normalizeIteLits lits).1 except).1,
        (c.findGate s ITE_GATE (c.hashLits ITE_GATE (normalizeIteLits lits).1) (normalizeIteLits lits).1 except).2.1,
        if (c.findGate s ITE_GATE (c.hashLits ITE_GATE (normalizeIteLits lits).1) (normalizeIteLits lits).1
            except).1.isSome then
          INC! (c.findGate s ITE_GATE (c.hashLits ITE_GATE (normalizeIteLits lits).1) (normalizeIteLits lits).1
            except).2.2 congruent_matched_ites
        else (c.findGate s ITE_GATE (c.hashLits ITE_GATE (normalizeIteLits lits).1) (normalizeIteLits lits).1
            except).2.2) := by
  unfold findIteLits
  dsimp only

private theorem findXorLits_eq (c : Closure) (s : Solver) (lits : Array Lit) (except : Option Nat) :
    c.findXorLits s lits except =
      (sortLits lits, c.hashLits XOR_GATE (sortLits lits),
        (c.findGate s XOR_GATE (c.hashLits XOR_GATE (sortLits lits)) (sortLits lits) except).1,
        (c.findGate s XOR_GATE (c.hashLits XOR_GATE (sortLits lits)) (sortLits lits) except).2.1,
        if (c.findGate s XOR_GATE (c.hashLits XOR_GATE (sortLits lits)) (sortLits lits) except).1.isSome then
          INC! (c.findGate s XOR_GATE (c.hashLits XOR_GATE (sortLits lits)) (sortLits lits) except).2.2
            congruent_matched_xors
        else (c.findGate s XOR_GATE (c.hashLits XOR_GATE (sortLits lits)) (sortLits lits) except).2.2) := by
  unfold findXorLits
  dsimp only

theorem newAndE_spec {u v : Solver} {c : Closure} {lhs : Lit} (h : EC Φ u c v) (hlhs : LitE u lhs)
    (hl : ∀ x ∈ c.lits.toList, LitE u x)
    (hsem : ∀ β, Φ β → litVal β lhs = gateOut β AND_GATE (newAndRhs c lhs)) :
    c.NewAndPre v lhs ∧ ∀ hn, EOC Φ u (c.newAndGate v lhs hn).2.1 (c.newAndGate v lhs hn).2.2 ∧
      EStep v (c.newAndGate v lhs hn).2.2 ∧ GStep c (c.newAndGate v lhs hn).2.1 := by
  have hperm := sortLits_perm (newAndRhs c lhs)
  have hsem' : ∀ β, Φ β → litVal β lhs = gateOut β AND_GATE (sortLits (newAndRhs c lhs)) :=
    fun β hβ => (hsem β hβ).trans (gateOut_and_perm β hperm.symm)
  have hrhs : ∀ x ∈ (sortLits (newAndRhs c lhs)).toList, LitE u x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := newAndRhs_mem (hperm.mem_iff.mp hx)
    exact (hl y hy).not h.core
  have hs1 := vfr_ite ((c.findGate v AND_GATE (c.hashLits AND_GATE (sortLits (newAndRhs c lhs)))
    (sortLits (newAndRhs c lhs)) none).1.isSome) (c.findGate v AND_GATE
    (c.hashLits AND_GATE (sortLits (newAndRhs c lhs))) (sortLits (newAndRhs c lhs)) none).2.2
    ((c.findGate v AND_GATE (c.hashLits AND_GATE (sortLits (newAndRhs c lhs)))
    (sortLits (newAndRhs c lhs)) none).2.2.stats.add Counters.idx_congruent_matched_ands 1)
  refine ⟨?_, fun hn => ?_⟩
  · unfold NewAndPre; intro _ g hg
    exact (find_merge h AND_GATE _ _ hs1 hlhs hsem' g hg).1
  · unfold newAndGate
    dsimp only
    split
    · rename_i g hg
      exact (find_merge h AND_GATE _ _ hs1 hlhs hsem' g hg).2 _
    · obtain ⟨e1, e2, e3⟩ := find_new h AND_GATE _ _ hs1 hlhs hrhs hsem' (Or.inl rfl)
        (fun e => absurd e (by decide)) (fun e => absurd e (by decide))
        (c.hashLits AND_GATE (sortLits (newAndRhs c lhs)))
      rw [findAndLits_eq]
      dsimp only
      exact ⟨(e1.vfr (VFr.stats _ _)).eoc, EStep.of_vfr (e2.trans (VFr.stats _ _)), e3⟩

theorem newXorE_spec {u v : Solver} {c : Closure} {lhs : Lit} (h : EC Φ u c v) (hlhs : LitE u lhs)
    (hl : ∀ x ∈ c.lits.toList, LitE u x) (hnd : (newXorRhs c lhs).toList.Nodup)
    (hsem : ∀ β, Φ β → litVal β lhs = gateOut β XOR_GATE (newXorRhs c lhs)) :
    c.NewXorPre v lhs ∧ ∀ hn, EOC Φ u (c.newXorGate v lhs hn).2.1 (c.newXorGate v lhs hn).2.2 ∧
      EStep v (c.newXorGate v lhs hn).2.2 ∧ GStep c (c.newXorGate v lhs hn).2.1 := by
  have hperm := sortLits_perm (newXorRhs c lhs)
  have hsem' : ∀ β, Φ β → litVal β lhs = gateOut β XOR_GATE (sortLits (newXorRhs c lhs)) :=
    fun β hβ => (hsem β hβ).trans (gateOut_xor_perm β hperm.symm)
  have hrhs : ∀ x ∈ (sortLits (newXorRhs c lhs)).toList, LitE u x :=
    fun x hx => hl x (newXorRhs_mem (hperm.mem_iff.mp hx))
  have hs1 := vfr_ite ((c.findGate v XOR_GATE (c.hashLits XOR_GATE (sortLits (newXorRhs c lhs)))
    (sortLits (newXorRhs c lhs)) none).1.isSome) (c.findGate v XOR_GATE
    (c.hashLits XOR_GATE (sortLits (newXorRhs c lhs))) (sortLits (newXorRhs c lhs)) none).2.2
    ((c.findGate v XOR_GATE (c.hashLits XOR_GATE (sortLits (newXorRhs c lhs)))
    (sortLits (newXorRhs c lhs)) none).2.2.stats.add Counters.idx_congruent_matched_xors 1)
  refine ⟨?_, fun hn => ?_⟩
  · unfold NewXorPre; intro _ g hg
    exact (find_merge h XOR_GATE _ _ hs1 hlhs hsem' g hg).1
  · unfold newXorGate
    dsimp only
    split
    · rename_i g hg
      exact (find_merge h XOR_GATE _ _ hs1 hlhs hsem' g hg).2 _
    · obtain ⟨e1, e2, e3⟩ := find_new h XOR_GATE _ _ hs1 hlhs hrhs hsem' (Or.inr (Or.inl rfl))
        (fun e => absurd e (by decide)) (fun _ => hperm.nodup_iff.mpr hnd)
        (c.hashLits XOR_GATE (sortLits (newXorRhs c lhs)))
      rw [findXorLits_eq]
      dsimp only
      exact ⟨(e1.vfr (VFr.stats _ _)).eoc, EStep.of_vfr (e2.trans (VFr.stats _ _)), e3⟩

theorem newIteE_spec {u v : Solver} {c : Closure} {lhs cond thenLit elseLit : Lit} (h : EC Φ u c v)
    (hlhs : LitE u lhs) (hc : LitE u cond) (ht : LitE u thenLit) (he : LitE u elseLit)
    (hsem : ∀ β, Φ β → litVal β lhs = if litVal β cond then litVal β thenLit else litVal β elseLit)
    (hcl : ∀ C ∈ iteClL lhs cond thenLit elseLit, Sub u C) :
    c.NewItePre v lhs cond thenLit elseLit ∧
      ∀ hn, EOC Φ u (c.newIteGate v lhs cond thenLit elseLit hn).2.1 (c.newIteGate v lhs cond thenLit elseLit hn).2.2 ∧
        EStep v (c.newIteGate v lhs cond thenLit elseLit hn).2.2 ∧
        GStep c (c.newIteGate v lhs cond thenLit elseLit hn).2.1 := by
  have hco := h.core
  obtain ⟨hsz, -, hmem⟩ := normalizeIteLits_sem (fun _ => false) #[cond, thenLit, elseLit] rfl
  have hlhs' : LitE u (if (normalizeIteLits #[cond, thenLit, elseLit]).2 then NOT lhs else lhs) := by
    split
    · exact hlhs.not hco
    · exact hlhs
  have hsem' : ∀ β, Φ β → litVal β (if (normalizeIteLits #[cond, thenLit, elseLit]).2 then NOT lhs else lhs) =
      gateOut β ITE_GATE (normalizeIteLits #[cond, thenLit, elseLit]).1 := by
    intro β hβ
    have e := (normalizeIteLits_sem β #[cond, thenLit, elseLit] rfl).2.1
    have e0 : gateOut β ITE_GATE #[cond, thenLit, elseLit] =
        if litVal β cond then litVal β thenLit else litVal β elseLit := by
      rw [GateSemProof.gateOut_ite]; rfl
    rw [e0, ← hsem β hβ] at e
    revert e
    cases (normalizeIteLits #[cond, thenLit, elseLit]).2 <;> intro e
    · simp only [Bool.false_eq_true, ite_false]; rw [e]; simp
    · simp only [ite_true, litVal_NOT]; rw [e]; simp
  have hrhs : ∀ x ∈ (normalizeIteLits #[cond, thenLit, elseLit]).1.toList, LitE u x := by
    have h3 : ∀ y ∈ (#[cond, thenLit, elseLit] : Array Lit).toList, LitE u y := by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact hc
      · exact ht
      · exact he
    intro x hx
    rcases hmem x hx with hx | hx
    · exact h3 x hx
    · have := (h3 _ hx).not hco; rw [NOT_NOT] at this; exact this
  have hsv : (elseLit == thenLit) = true → SameVal Φ lhs thenLit := by
    intro h2 β hβ
    rw [hsem β hβ, beq_iff_eq.mp h2]
    cases litVal β cond <;> rfl
  have hs1 := vfr_ite ((c.findGate v ITE_GATE (c.hashLits ITE_GATE (normalizeIteLits #[cond, thenLit, elseLit]).1)
    (normalizeIteLits #[cond, thenLit, elseLit]).1 none).1.isSome) (c.findGate v ITE_GATE
    (c.hashLits ITE_GATE (normalizeIteLits #[cond, thenLit, elseLit]).1)
    (normalizeIteLits #[cond, thenLit, elseLit]).1 none).2.2
    ((c.findGate v ITE_GATE (c.hashLits ITE_GATE (normalizeIteLits #[cond, thenLit, elseLit]).1)
    (normalizeIteLits #[cond, thenLit, elseLit]).1 none).2.2.stats.add Counters.idx_congruent_matched_ites 1)
  refine ⟨?_, fun hn => ?_⟩
  · unfold NewItePre
    intro _
    refine ⟨fun h2 => (mergeE_spec h hlhs ht (hsv h2)).1, fun _ => ?_⟩
    intro _ g hg
    exact (find_merge h ITE_GATE _ _ hs1 hlhs' hsem' g hg).1
  · unfold newIteGate
    dsimp only
    split
    · exact ⟨h.eoc, EStep.of_vfr (VFr.refl v), GStep.refl c⟩
    · split
      · rename_i h2
        obtain ⟨a, b, d⟩ := (mergeE_spec h hlhs ht (hsv h2)).2 _
        exact ⟨a, b, GStep.of_m d⟩
      · split
        · rename_i g hg
          exact (find_merge h ITE_GATE _ _ hs1 hlhs' hsem' g hg).2 _
        · obtain ⟨e1, e2, e3⟩ := find_new h ITE_GATE _ _ hs1 hlhs' hrhs hsem' (Or.inr (Or.inr ⟨rfl, hsz⟩))
            (fun _ C hC => hcl C (normIte_cl lhs cond thenLit elseLit C hC)) (fun e => absurd e (by decide))
            (c.hashLits ITE_GATE (normalizeIteLits #[cond, thenLit, elseLit]).1)
          rw [findIteLits_eq]
          dsimp only
          exact ⟨(e1.vfr (VFr.stats _ _)).eoc, EStep.of_vfr (e2.trans (VFr.stats _ _)), e3⟩

end Closure
end LeanKissat
