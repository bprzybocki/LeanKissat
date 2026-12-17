import LeanKissat.Search.ElimDense
import LeanKissat.Proofs.KittenLim

/-!
SAT sweeping (`sweep.c`): the sweeper and the steps of `sweep_variable` (the loops and
`kissat_sweep` are in `Sweep.lean`).

For every scheduled variable, `sweep_variable` copies the clauses around it (its environment, up
to a depth, a number of clauses and a number of variables) into kitten and solves them. The
literals true in kitten's model are backbone candidates: a candidate whose negation kitten refutes
is a unit (`sweep_backbone_candidate`). Literals with equal values form the classes of
equivalence candidates: two candidates whose two implications kitten proves are equivalent
(`sweep_equivalence_candidates`). The units found in the clausal cores (`add_core`) and the two
binary clauses of an equivalence are added to the solver, and the larger literal of an
equivalence is replaced by the smaller one in its connected irredundant clauses
(`substitute_connected_clauses`). `kissat_substitute`, which runs after sweeping, substitutes the
equivalent literals everywhere and eliminates their variables.

The solver is in dense mode during sweeping, with the irredundant large clauses connected. The
kitten counters (`kitten_ticks`, `kitten_propagations`, `kitten_solved`) are counters of the
solver which kitten updates (C: `kitten->kissat`). During sweeping the kitten embedding holds
them (with the termination flag): the sweeper reads `kitten_ticks` there, and `release_sweeper`
copies them back into the solver.

Counters of kind `METRIC` and `STATISTIC` are not kept. Messages, `REPORT`, `kissat_phase` and
`START`/`STOP` are output only and not ported, and neither are the proof and checker lines
(`CHECK_AND_ADD_*`, `*_TO_PROOF`, the code under `CHECKING_OR_PROVING`). The stacks
`sweeper->clause`, `solver->clause` and `solver->delayed`, which are empty between the calls that
use them, are local arrays here.
-/

namespace LeanKissat

/-! ### The representatives -/

namespace Sweep

/-- The representatives of the sweeper (`sweeper->reprs`, indexed by literals): every literal is
  its own representative or points to a literal of a smaller variable, and the negation of a
  literal has the negated representative. -/
def ReprOK (r : Array UInt32) : Prop :=
  r.size % 2 = 0 ∧
  (∀ x, x < r.size → r[x]!.toNat = x ∨ r[x]!.toNat / 2 < x / 2) ∧
  (∀ x, x < r.size → r[x ^^^ 1]! = r[x]! ^^^ 1)

/-- The chain of representatives from `x` ends at the representative `y` (`r[y] = y`). -/
inductive Reach (r : Array UInt32) : UInt32 → UInt32 → Prop
  | root {x : UInt32} : r[x.toNat]! = x → Reach r x x
  | step {x y : UInt32} : r[x.toNat]! ≠ x → Reach r r[x.toNat]! y → Reach r x y

/-- A representative array with its invariant. -/
abbrev Reprs := {r : Array UInt32 // ReprOK r}

theorem reprOK_le {r : Array UInt32} (h : ReprOK r) (x : UInt32) :
    r[x.toNat]! = x ∨ r[x.toNat]!.toNat < x.toNat := by
  by_cases hx : x.toNat < r.size
  · rcases h.2.1 x.toNat hx with e | e
    · exact Or.inl (UInt32.toNat_inj.mp e)
    · exact Or.inr (by omega)
  · rw [getElem!_neg r x.toNat hx]
    by_cases h0 : x = 0
    · exact Or.inl (by subst h0; rfl)
    · exact Or.inr (by
        have : x.toNat ≠ 0 := fun e => h0 (UInt32.toNat_inj.mp (by rw [e]; rfl))
        show (0 : UInt32).toNat < x.toNat
        simp only [UInt32.toNat_zero]; omega)

theorem get!_set! (r : Array UInt32) (i j : Nat) (v : UInt32) :
    (r.set! i v)[j]! = if i = j ∧ i < r.size then v else r[j]! := by
  by_cases hj : j < r.size
  · rw [getElem!_pos (r.set! i v) j (by simp; exact hj), getElem!_pos r j hj]
    by_cases hij : i = j
    · subst hij; simp [hj]
    · simp only [hij, false_and, ite_false]
      exact Array.getElem_setIfInBounds_ne _ hij
  · rw [getElem!_neg (r.set! i v) j (by simp; omega), getElem!_neg r j (by omega)]
    split
    · rename_i h; omega
    · rfl

/-- A step of the representatives lowers the variable (or leaves the array). -/
theorem reprOK_step {r : Array UInt32} (h : ReprOK r) {x : UInt32} (hx : r[x.toNat]! ≠ x) :
    r[x.toNat]!.toNat / 2 < x.toNat / 2 ∨ (r.size ≤ x.toNat ∧ r[x.toNat]! = 0) := by
  by_cases hs : x.toNat < r.size
  · rcases h.2.1 x.toNat hs with e | e
    · exact absurd (UInt32.toNat_inj.mp e) hx
    · exact Or.inl e
  · exact Or.inr ⟨by omega, getElem!_neg r x.toNat hs⟩

theorem reach_root {r : Array UInt32} {x y : UInt32} (h : Reach r x y) : r[y.toNat]! = y := by
  induction h with
  | root e => exact e
  | step _ _ ih => exact ih

/-- The fresh representatives of `init_sweeper` (every literal its own representative). -/
theorem reprOK_id (n : Nat) :
    ReprOK (Array.ofFn (n := 2 * n) (fun i => UInt32.ofNat i.val)) := by
  refine ⟨by simp, fun x hx => ?_, fun x hx => ?_⟩
  · rw [getElem!_pos _ x hx]
    simp only [Array.getElem_ofFn, UInt32.toNat_ofNat']
    by_cases hb : x < 2 ^ 32
    · left; exact Nat.mod_eq_of_lt hb
    · right
      have h1 : 1 ≤ x / 2 ^ 32 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
      have := Nat.mod_add_div x (2 ^ 32)
      have : x % 2 ^ 32 + 2 ^ 32 ≤ x := by
        have : 2 ^ 32 ≤ 2 ^ 32 * (x / 2 ^ 32) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      omega
  · have hx' : x < 2 * n := by simpa using hx
    have hx1 : x ^^^ 1 < 2 * n := Kitten.xor_one_lt (by omega) hx'
    rw [getElem!_pos _ x hx, getElem!_pos _ (x ^^^ 1) (by simpa using hx1)]
    simp only [Array.getElem_ofFn]
    apply UInt32.toNat_inj.mp
    rw [Kitten.toNat_xor_one, UInt32.toNat_ofNat', UInt32.toNat_ofNat', Kitten.xor_one, Kitten.xor_one]
    have := Nat.mod_add_div x (2 ^ 32)
    have := Nat.mod_add_div (x + 1) (2 ^ 32)
    have := Nat.mod_add_div (x - 1) (2 ^ 32)
    split <;> split <;> omega

theorem reprOK_set2 {r : Array UInt32} (h : ReprOK r) (b : Nat) (v : UInt32)
    (h2 : b < r.size → v.toNat / 2 < b / 2) :
    ReprOK ((r.set! b v).set! (b ^^^ 1) (v ^^^ 1)) := by
  have hs : ((r.set! b v).set! (b ^^^ 1) (v ^^^ 1)).size = r.size := by simp
  have hb1 : b ^^^ 1 ≠ b := Kitten.xor_one_ne b
  have hbx : b ^^^ 1 ^^^ 1 = b := Kitten.xor_one_xor b
  have hlt : b < r.size ↔ b ^^^ 1 < r.size := by
    have := h.1
    constructor
    · intro hb; exact Kitten.xor_one_lt this hb
    · intro hb; have := Kitten.xor_one_lt this hb; rwa [hbx] at this
  have hget : ∀ x, ((r.set! b v).set! (b ^^^ 1) (v ^^^ 1))[x]! =
      if x = b ∧ b < r.size then v else if x = b ^^^ 1 ∧ b < r.size then v ^^^ 1 else r[x]! := by
    intro x
    rw [get!_set!, get!_set!]
    simp only [Array.size_set!]
    by_cases e1 : x = b
    · subst e1
      have c1 : ¬ (x ^^^ 1 = x ∧ x ^^^ 1 < r.size) := fun e => hb1 e.1
      rw [ite_eq_right c1]
      by_cases hb : x < r.size
      · rw [ite_eq_left ⟨rfl, hb⟩, ite_eq_left ⟨rfl, hb⟩]
      · rw [ite_eq_right (fun e => hb e.2), ite_eq_right (fun e => hb e.2),
          ite_eq_right (fun e => hb e.2)]
    · by_cases e2 : x = b ^^^ 1
      · subst e2
        have c1 : ¬ (b = b ^^^ 1 ∧ b < r.size) := fun e => hb1 e.1.symm
        have c2 : ¬ (b ^^^ 1 = b ∧ b < r.size) := fun e => hb1 e.1
        rw [ite_eq_right c2]
        by_cases hb : b < r.size
        · rw [ite_eq_left ⟨rfl, hlt.mp hb⟩, ite_eq_left ⟨rfl, hb⟩]
        · rw [ite_eq_right (fun e => hb (hlt.mpr e.2)), ite_eq_right c1, ite_eq_right (fun e => hb e.2)]
      · rw [ite_eq_right (fun e => e2 e.1.symm), ite_eq_right (fun e => e1 e.1.symm),
          ite_eq_right (fun e => e1 e.1), ite_eq_right (fun e => e2 e.1)]
  refine ⟨by rw [hs]; exact h.1, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hs] at hx
    rw [hget x]
    by_cases e1 : x = b ∧ b < r.size
    · rw [ite_eq_left e1]; right; rw [e1.1]; exact h2 e1.2
    rw [ite_eq_right e1]
    by_cases e2 : x = b ^^^ 1 ∧ b < r.size
    · rw [ite_eq_left e2]; right
      rw [Kitten.toNat_xor_one, Kitten.xor_one_div, e2.1, Kitten.xor_one_div]; exact h2 e2.2
    rw [ite_eq_right e2]
    exact h.2.1 x hx
  · rw [hs] at hx
    rw [hget x, hget (x ^^^ 1)]
    by_cases e1 : x = b ∧ b < r.size
    · obtain ⟨rfl, hb⟩ := e1
      have c2 : ¬ (x ^^^ 1 = x ∧ x < r.size) := fun e => hb1 e.1
      rw [ite_eq_right c2, ite_eq_left ⟨rfl, hb⟩, ite_eq_left ⟨rfl, hb⟩]
    by_cases e2 : x = b ^^^ 1 ∧ b < r.size
    · obtain ⟨rfl, hb⟩ := e2
      have c2 : ¬ (b ^^^ 1 = b ∧ b < r.size) := fun e => hb1 e.1
      rw [hbx, ite_eq_right c2, ite_eq_left ⟨rfl, hb⟩, ite_eq_left ⟨rfl, hb⟩]
      apply UInt32.toNat_inj.mp; rw [Kitten.toNat_xor_one, Kitten.toNat_xor_one, Kitten.xor_one_xor]
    have f1 : ¬ (x ^^^ 1 = b ∧ b < r.size) := by
      rintro ⟨e, hb⟩; apply e2; refine ⟨?_, hb⟩; rw [← e, Kitten.xor_one_xor]
    have f2 : ¬ (x ^^^ 1 = b ^^^ 1 ∧ b < r.size) := by
      rintro ⟨e, hb⟩; apply e1; refine ⟨?_, hb⟩
      have := congrArg (· ^^^ 1) e; simp only [Kitten.xor_one_xor] at this; exact this
    rw [ite_eq_right e1, ite_eq_right e2, ite_eq_right f1, ite_eq_right f2]
    exact h.2.2 x hx

theorem reach_le {r : Array UInt32} (h : ReprOK r) {x y : UInt32} (hr : Reach r x y) :
    y.toNat / 2 ≤ x.toNat / 2 := by
  induction hr with
  | root _ => exact Nat.le_refl _
  | step hx _ ih =>
    rcases reprOK_step h hx with e | ⟨-, e⟩
    · omega
    · rw [e] at ih; simp at ih; omega

theorem reach_congr {r r' : Array UInt32} (h : ReprOK r) {x y : UInt32} (hr : Reach r x y)
    (he : ∀ z : UInt32, z.toNat / 2 ≤ x.toNat / 2 → r'[z.toNat]! = r[z.toNat]!) : Reach r' x y := by
  induction hr with
  | root e => exact Reach.root (by rw [he _ (Nat.le_refl _)]; exact e)
  | @step x' y' hx _ ih =>
    have hle : r[x'.toNat]!.toNat / 2 ≤ x'.toNat / 2 := by
      rcases reprOK_step h hx with e | ⟨-, e⟩
      · omega
      · rw [e]; simp
    refine Reach.step (by rw [he _ (Nat.le_refl _)]; exact hx) ?_
    rw [he _ (Nat.le_refl _)]
    exact ih (fun z hz => he z (Nat.le_trans hz hle))

end Sweep

open Sweep

/-- `struct sweeper` (sweep.c) without the solver, the kitten (passed along) and the local
  stacks (see the module documentation). -/
structure Sweeper where
  /-- `depths[idx]`: 0, or one more than the depth at which the variable entered the
    environment. -/
  depths : Array UInt32
  /-- `reprs[lit]`. -/
  reprs : Reprs
  next : Array UInt32
  prev : Array UInt32
  first : UInt32
  last : UInt32
  encoded : UInt32
  vars : Array UInt32
  refs : Array Ref
  backbone : Array Lit
  partition : Array Lit
  core0 : Array Lit
  core1 : Array Lit
  limTicks : UInt64
  limClauses : UInt32
  limDepth : UInt32
  limVars : UInt32

namespace Sweeper

/-- `sweeper->core[i]`. -/
def core (sw : Sweeper) (i : Nat) : Array Lit := if i == 0 then sw.core0 else sw.core1

/-- `sweeper->core[i] = c`. -/
def setCore (sw : Sweeper) (i : Nat) (c : Array Lit) : Sweeper :=
  if i == 0 then { sw with core0 := c } else { sw with core1 := c }

end Sweeper

/-- The kitten of the sweeper with its invariant. -/
abbrev SKit := {k : Kitten // Kitten.SKn 0 k}

namespace Solver

/-! ### `sweep_repr` -/

/-- The first loop of `sweep_repr` (sweep.c): the representative at the end of the chain of
  `prev`. -/
def reprRoot (r : Array UInt32) (h : ReprOK r) (prev : UInt32) : {res : UInt32 // Reach r prev res} :=
  let res := r[prev.toNat]!
  if hr : res = prev then ⟨res, by rw [hr]; exact Reach.root hr⟩
  else
    have hlt : res.toNat < prev.toNat := (reprOK_le h prev).resolve_left hr
    let r' := reprRoot r h res
    ⟨r'.1, Reach.step hr r'.2⟩
termination_by prev.toNat

/-- The second loop of `sweep_repr` (sweep.c): the literals on the chain from `prev` up to the
  representative `res` point to `res` (and their negations to `NOT res`). -/
def reprCompress (r : Array UInt32) (res : UInt32) (prev : UInt32) (h : ReprOK r) (hc : Reach r prev res) :
    Reprs :=
  let next := r[prev.toNat]!
  if hn : next = res then ⟨r, h⟩
  else
    have hp : r[prev.toNat]! ≠ prev := by
      intro e; cases hc with
      | root _ => exact hn e
      | step hx _ => exact hx e
    have hnx : Reach r r[prev.toNat]! res := by
      cases hc with
      | root e => exact absurd e hp
      | step _ hr => exact hr
    have hres : prev.toNat < r.size → res.toNat / 2 < prev.toNat / 2 := by
      intro hs
      have h1 := reach_le h hnx
      rcases reprOK_step h hp with e | ⟨e, -⟩
      · omega
      · omega
    let r1 := (r.set! (NOT prev).toNat (NOT res)).set! prev.toNat res
    have e1 : r1 = (r.set! prev.toNat res).set! (prev ^^^ 1).toNat (res ^^^ 1) :=
      Array.setIfInBounds_comm _ _ (by
        show (prev ^^^ 1).toNat ≠ prev.toNat
        rw [Kitten.toNat_xor_one]; exact Kitten.xor_one_ne _)
    have h1 : ReprOK r1 := by
      rw [e1, Kitten.toNat_xor_one]
      exact reprOK_set2 h prev.toNat res hres
    have h2 : Reach r1 r[prev.toNat]! res := by
      refine reach_congr h hnx (fun z hz => ?_)
      rw [e1, get!_set!, get!_set!, Kitten.toNat_xor_one]
      by_cases hs : prev.toNat < r.size
      · have hlt : r[prev.toNat]!.toNat / 2 < prev.toNat / 2 := by
          rcases reprOK_step h hp with e | ⟨e, -⟩
          · exact e
          · omega
        have n1 : ¬ (prev.toNat ^^^ 1 = z.toNat ∧ prev.toNat ^^^ 1 < (r.set! prev.toNat res).size) := by
          rintro ⟨e, -⟩; have := Kitten.xor_one_div prev.toNat; rw [e] at this; omega
        have n2 : ¬ (prev.toNat = z.toNat ∧ prev.toNat < r.size) := by
          rintro ⟨e, -⟩; rw [← e] at hz; omega
        rw [ite_eq_right n1, ite_eq_right n2]
      · have n1 : ¬ (prev.toNat ^^^ 1 = z.toNat ∧ prev.toNat ^^^ 1 < (r.set! prev.toNat res).size) := by
          rintro ⟨-, e⟩; simp only [Array.size_set!] at e
          have := Kitten.xor_one_lt h.1 e; rw [Kitten.xor_one_xor] at this; exact hs this
        have n2 : ¬ (prev.toNat = z.toNat ∧ prev.toNat < r.size) := fun e => hs e.2
        rw [ite_eq_right n1, ite_eq_right n2]
    reprCompress r1 res next h1 h2
termination_by prev.toNat
decreasing_by
  rcases reprOK_le h prev with e | e
  · exact absurd e hp
  · exact e

/-- Port of `sweep_repr` (sweep.c). -/
def sweepRepr (r : Reprs) (lit : UInt32) : UInt32 × Reprs :=
  let res := reprRoot r.1 r.2 lit
  if res.1 == lit then (res.1, r)
  else (res.1, reprCompress r.1 res.1 lit r.2 res.2)

theorem sweepRepr_self (r : Reprs) (lit : UInt32) (h : r.1[lit.toNat]! = lit) :
    sweepRepr r lit = (lit, r) := by
  have e : (reprRoot r.1 r.2 lit).1 = lit := by
    rw [reprRoot]; dsimp only; split
    · exact h
    · contradiction
  unfold sweepRepr
  simp [e]

/-! ### The schedule -/

/-- Port of `scheduled_variable` (sweep.c). -/
def scheduledVariable (sw : Sweeper) (idx : UInt32) : Bool :=
  sw.prev[idx.toNat]! != INVALID_IDX || sw.first == idx

/-- Port of `schedule_inner` (sweep.c). -/
def scheduleInner (s : Solver) (sw : Sweeper) (idx : UInt32) : Sweeper :=
  if !s.isActive idx then sw else
  let next := sw.next[idx.toNat]!
  if next != INVALID_IDX then
    let prev := sw.prev[idx.toNat]!
    let sw := { sw with prev := sw.prev.set! next.toNat prev }
    let sw := if prev == INVALID_IDX then { sw with first := next }
      else { sw with next := sw.next.set! prev.toNat next }
    let last := sw.last
    let sw := if last == INVALID_IDX then { sw with first := idx }
      else { sw with next := sw.next.set! last.toNat idx }
    let sw := { sw with prev := sw.prev.set! idx.toNat last }
    let sw := { sw with next := sw.next.set! idx.toNat INVALID_IDX }
    { sw with last := idx }
  else if sw.last != idx then
    let last := sw.last
    let sw := if last == INVALID_IDX then { sw with first := idx }
      else { sw with next := sw.next.set! last.toNat idx }
    let sw := { sw with prev := sw.prev.set! idx.toNat last }
    { sw with last := idx }
  else sw

/-- Port of `schedule_outer` (sweep.c). -/
def scheduleOuter (sw : Sweeper) (idx : UInt32) : Sweeper :=
  let first := sw.first
  let sw := if first == INVALID_IDX then { sw with last := idx }
    else { sw with prev := sw.prev.set! first.toNat idx }
  let sw := { sw with next := sw.next.set! idx.toNat first }
  { sw with first := idx }

/-- Port of `next_scheduled` (sweep.c). -/
def nextScheduled (sw : Sweeper) : UInt32 × Sweeper :=
  let res := sw.last
  if res == INVALID_IDX then (INVALID_IDX, sw) else
  let prev := sw.prev[res.toNat]!
  let sw := { sw with prev := sw.prev.set! res.toNat INVALID_IDX }
  let sw := if prev == INVALID_IDX then { sw with first := INVALID_IDX }
    else { sw with next := sw.next.set! prev.toNat INVALID_IDX }
  (res, { sw with last := prev })

/-! ### The ticks limit -/

/-- Port of `set_kitten_ticks_limit` (sweep.c). -/
def setKittenTicksLimit (sw : Sweeper) (k : SKit) : SKit :=
  let ticks := k.1.kissat.kitten_ticks
  let remaining : UInt64 := if ticks < sw.limTicks then sw.limTicks - ticks else 0
  ⟨k.1.kittenSetTicksLimit remaining, (k.2.setTicks remaining).1⟩

/-- Port of `kitten_ticks_limit_hit` (sweep.c). DEVIATION: a kitten out of resources
  (`Kitten.outOfResources`, where C truncates watch references or breaks its queue order) counts
  as hitting the limit: kitten answers 0 to every call then, and the partition loop of
  `sweep_variable` would try the same two candidates without end. -/
def kittenTicksLimitHit (sw : Sweeper) (k : SKit) : Bool :=
  k.1.kissat.kitten_ticks ≥ sw.limTicks || k.1.outOfResources

/-! ### `init_sweeper`, `release_sweeper`, `clear_sweeper` -/

/-- The data of a fresh sweeper for `V` variables (`init_sweeper`): no depths, every literal its
  own representative, nothing scheduled. -/
def freshSweeper (V : Nat) : Sweeper :=
  { depths := Array.replicate V 0
    reprs := ⟨Array.ofFn (n := 2 * V) (fun i => UInt32.ofNat i.val), reprOK_id V⟩
    prev := Array.replicate V INVALID_IDX
    next := Array.replicate V INVALID_IDX
    first := INVALID_IDX, last := INVALID_IDX, encoded := 0
    vars := #[], refs := #[], backbone := #[], partition := #[], core0 := #[], core1 := #[]
    limTicks := 0, limClauses := 0, limDepth := 0, limVars := 0 }

/-- The limits of `init_sweeper` (sweep.c). -/
def sweeperLimits (s : Solver) (sw : Sweeper) : Sweeper :=
  let completed : UInt64 := min (UInt64.ofNat (GET! s sweep_completed).toUInt32.toNat) 32
  let varsLimit : UInt64 := UInt64.ofNat s.options.sweepvars <<< completed
  let maxVarsLimit : UInt64 := UInt64.ofNat s.options.sweepmaxvars
  let varsLimit := if varsLimit > maxVarsLimit then maxVarsLimit else varsLimit
  let depthLimit : UInt64 := GET! s sweep_completed + UInt64.ofNat s.options.sweepdepth
  let maxDepth : UInt64 := UInt64.ofNat s.options.sweepmaxdepth
  let depthLimit := if depthLimit > maxDepth then maxDepth else depthLimit
  let clauseLimit : UInt64 := UInt64.ofNat s.options.sweepclauses <<< completed
  let maxClauseLimit : UInt64 := UInt64.ofNat s.options.sweepmaxclauses
  let clauseLimit := if clauseLimit > maxClauseLimit then maxClauseLimit else clauseLimit
  let ticks : UInt64 := if s.options.sweepcomplete != 0 then 0xFFFFFFFFFFFFFFFF
    else s.effortLimit (GET! s kitten_ticks) s.options.sweepeffort
  { sw with limVars := varsLimit.toUInt32, limDepth := depthLimit.toUInt32,
            limClauses := clauseLimit.toUInt32, limTicks := ticks }

/-- The solver at the start of sweeping (`init_sweeper`): dense mode with the irredundant large
  clauses connected (`kissat_enter_dense_mode (solver, 0)`,
  `kissat_connect_irredundant_large_clauses`). -/
def sweepStart (s : Solver) : Solver :=
  ({ s.flushLargeWatches with watching := false } : Solver).connectIrredundantLargeClauses

/-- The embedding of the kitten (`kitten->kissat`): the kitten counters of the solver and its
  termination flag. -/
def kittenEmbedding (s : Solver) : Kitten.Embedding :=
  { kitten_ticks := GET! s kitten_ticks, kitten_propagations := GET! s kitten_propagations,
    kitten_solved := GET! s kitten_solved, terminated := s.terminationFlagged }

/-- The kitten of `init_sweeper` (sweep.c): `kitten_embedded` (with the kitten counters of the
  solver and its termination flag) and `kitten_track_antecedents`. -/
def sweepKitten (s : Solver) : SKit :=
  ⟨(Kitten.kittenEmbedded s.kittenEmbedding).kittenTrackAntecedents (Kitten.kittenEmbedded_track _),
    (Kitten.SKn.embedded _).1⟩

/-- Port of `init_sweeper` (sweep.c). -/
def initSweeper (s : Solver) : Solver × Sweeper × SKit :=
  let k := sweepKitten s
  let s := s.sweepStart
  let sw := sweeperLimits s (freshSweeper s.vars.toNat)
  (s, sw, setKittenTicksLimit sw k)

/-- `release_sweeper` (sweep.c) up to `kissat_resume_sparse_mode`: the counters of the kitten go
  back into the solver and the kitten is released (`solver->kitten = 0`; here a fresh kitten
  replaces it). The number of merged variables it returns is for `REPORT` only. A kitten out of
  resources makes the solver out of resources, as in `reset_map_and_kitten` (eliminate.c). -/
def releaseKitten (s : Solver) (k : SKit) : Solver :=
  let s := { s with
    stats := ((s.stats.set Counters.idx_kitten_ticks k.1.kissat.kitten_ticks).set
      Counters.idx_kitten_propagations k.1.kissat.kitten_propagations).set Counters.idx_kitten_solved
      k.1.kissat.kitten_solved }
  let s := if k.1.outOfResources then { s with outOfResources := true } else s
  { s with kitten := default }

/-- Unset the `swept` flags of the clauses `refs` from position `i` (`clear_sweeper`). -/
def clearSwept (refs : Array Ref) (i : Nat) (s : Solver) : Solver :=
  if h : i < refs.size then clearSwept refs (i + 1) { s with arena := s.arena.setSwept refs[i] false }
  else s
termination_by refs.size - i

/-- Port of `clear_sweeper` (sweep.c). -/
def clearSweeper (s : Solver) (sw : Sweeper) (k : SKit) : Solver × Sweeper × SKit :=
  let k : SKit := ⟨k.1.kittenClear.kittenTrackAntecedents (Kitten.kittenClear_track _),
    (Kitten.SKn.clearTrack k.2.inv).1⟩
  let depths := sw.vars.foldl (fun (d : Array UInt32) idx => d.set! idx.toNat 0) sw.depths
  let s := clearSwept sw.refs 0 s
  let sw := { sw with
    depths := depths, vars := #[], refs := #[], backbone := #[], partition := #[], encoded := 0 }
  (s, sw, setKittenTicksLimit sw k)

/-! ### The environment -/

theorem sw_IDX_toNat (l : Lit) : (IDX l).toNat = l.toNat / 2 := by
  simp [IDX, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

theorem sw_LIT_toNat (idx : UInt32) (h : idx.toNat < 2 ^ 31) : (LIT idx).toNat = 2 * idx.toNat := by
  unfold LIT; rw [UInt32.toNat_shiftLeft]; simp; omega

theorem sw_div2_toNat (l : Lit) : (l / 2).toNat = l.toNat / 2 := by
  rw [UInt32.toNat_div]; rfl

/-- The large clause `c` is watched by a literal below `LITS` (`all_binary_large_watches`). -/
def EnvWatched (s : Solver) (c : Ref) : Prop :=
  ∃ l : Lit, l.toNat < 2 * s.vars.toNat ∧ ∃ w ∈ (s.watchesOf l).data.toList,
    watchIsBinary w = false ∧ watchRef w = c

/-- The clauses in the watch lists can be exported to kitten (erased certificate of the
  environment of `sweep_variable`): their literals are below `LITS` and have distinct variables,
  and the literals of a watched large clause do not overlap the header of a watched large clause
  (the layout of the arena). -/
structure EnvOK (s : Solver) : Prop where
  vars : s.vars.toNat < 2 ^ 30
  bin : ∀ (l : Lit), l.toNat < 2 * s.vars.toNat → ∀ w ∈ (s.watchesOf l).data.toList,
    watchIsBinary w = true → (watchLit w).toNat < 2 * s.vars.toNat ∧ watchLit w / 2 ≠ l / 2
  lits : ∀ c, EnvWatched s c → ∀ i, i < (s.arena.size c).toNat →
    (s.arena.lit c i).toNat < 2 * s.vars.toNat
  dist : ∀ c, EnvWatched s c →
    ((List.range (s.arena.size c).toNat).map (s.arena.lit c)).Pairwise (fun a b => a / 2 ≠ b / 2)
  sep : ∀ c r, EnvWatched s c → EnvWatched s r → ∀ i, i < (s.arena.size c).toNat →
    Arena.litPos c i ≠ Arena.base r

theorem EnvOK.frame {s t : Solver} (h : EnvOK s) (hv : t.vars = s.vars) (hw : t.watches = s.watches)
    (hsz : ∀ c, EnvWatched s c → t.arena.size c = s.arena.size c)
    (hl : ∀ c, EnvWatched s c → ∀ i, i < (s.arena.size c).toNat → t.arena.lit c i = s.arena.lit c i) :
    EnvOK t := by
  have hW : ∀ c, EnvWatched t c ↔ EnvWatched s c := by
    intro c; unfold EnvWatched watchesOf; rw [hv, hw]
  refine ⟨hv ▸ h.vars, ?_, ?_, ?_, ?_⟩
  · intro l hl' w hw'
    unfold watchesOf at hw'; rw [hw] at hw'; rw [hv] at hl' ⊢
    exact h.bin l hl' w hw'
  · intro c hc i hi
    have hc' := (hW c).mp hc
    rw [hsz c hc'] at hi
    rw [hl c hc' i hi, hv]; exact h.lits c hc' i hi
  · intro c hc
    have hc' := (hW c).mp hc
    rw [hsz c hc']
    have e : (List.range (s.arena.size c).toNat).map (t.arena.lit c) =
        (List.range (s.arena.size c).toNat).map (s.arena.lit c) :=
      List.map_congr_left (fun i hi => hl c hc' i (List.mem_range.mp hi))
    rw [e]; exact h.dist c hc'
  · intro c r hc hr i hi
    have hc' := (hW c).mp hc
    rw [hsz c hc'] at hi
    exact h.sep c r hc' ((hW r).mp hr) i hi

theorem EnvOK.setWord0 {s : Solver} (h : EnvOK s) {r : Ref} (hr : EnvWatched s r) (w : UInt32) :
    EnvOK { s with arena := s.arena.setWord0 r w } := by
  refine h.frame rfl rfl (fun c _ => ?_) (fun c hc i hi => ?_)
  · show (s.arena.words.set! (Arena.base r) w).get! (Arena.base c + 2) =
      s.arena.words.get! (Arena.base c + 2)
    exact U32Vec.get!_set!_ne _ _ _ _ (by unfold Arena.base; omega)
  · show (s.arena.words.set! (Arena.base r) w).get! (Arena.litPos c i) =
      s.arena.words.get! (Arena.litPos c i)
    exact U32Vec.get!_set!_ne _ _ _ _ (fun e => h.sep c r hc hr i hi e.symm)

theorem EnvOK.swept {s : Solver} (h : EnvOK s) {r : Ref} (hr : EnvWatched s r) (b : Bool) :
    EnvOK { s with arena := s.arena.setSwept r b } :=
  h.setWord0 hr _

theorem markRemovedLiterals_fields (s : Solver) (lits : Array Lit) :
    (s.markRemovedLiterals lits).vars = s.vars ∧ (s.markRemovedLiterals lits).watches = s.watches ∧
      (s.markRemovedLiterals lits).arena = s.arena := by
  unfold markRemovedLiterals
  rw [← Array.foldl_toList]
  generalize lits.toList = L
  induction L generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x L ih =>
    simp only [List.foldl_cons]
    obtain ⟨a, b, c⟩ := ih (s.markRemovedLiteral x)
    have e : (s.markRemovedLiteral x).vars = s.vars ∧ (s.markRemovedLiteral x).watches = s.watches ∧
        (s.markRemovedLiteral x).arena = s.arena := by
      unfold markRemovedLiteral; dsimp only; split
      · exact ⟨rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl⟩
    exact ⟨a.trans e.1, b.trans e.2.1, c.trans e.2.2⟩

theorem mcg_fields (s : Solver) (r : Ref) :
    (s.markClauseAsGarbage r).vars = s.vars ∧ (s.markClauseAsGarbage r).watches = s.watches ∧
      (s.markClauseAsGarbage r).arena = s.arena.setGarbage r true := by
  have hd : ∀ (t : Solver) (a b : Bool), (t.decClause a b).vars = t.vars ∧
      (t.decClause a b).watches = t.watches ∧ (t.decClause a b).arena = t.arena := by
    intro t a b; unfold decClause; split
    · exact ⟨rfl, rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl, rfl⟩
  unfold markClauseAsGarbage
  dsimp only
  split
  · obtain ⟨a1, b1, c1⟩ := markRemovedLiterals_fields s (s.arena.lits r)
    obtain ⟨a2, b2, c2⟩ := hd (s.markRemovedLiterals (s.arena.lits r)) (s.arena.redundant r) false
    exact ⟨a2.trans a1, b2.trans b1, by rw [c2, c1]⟩
  · obtain ⟨a2, b2, c2⟩ := hd s (s.arena.redundant r) false
    exact ⟨a2, b2, by rw [c2]⟩

theorem EnvOK.garbage {s : Solver} (h : EnvOK s) {r : Ref} (hr : EnvWatched s r) :
    EnvOK (s.markClauseAsGarbage r) := by
  obtain ⟨e1, e2, e3⟩ := mcg_fields s r
  have h2 := h.setWord0 hr (s.arena.word0 r ||| ClauseHeader.garbageBit)
  exact h2.frame e1 e2 (fun c _ => by rw [e3]; rfl) (fun c _ i _ => by rw [e3]; rfl)

/-- The state while building the environment: the solver with `EnvOK`, the sweeper with its
  distinct variables below `V`, each with a nonzero depth (`sweeper->depths` has an entry for
  every variable), the depth limit below `2 ^ 31`, and the kitten in status 0. -/
structure EnvSt (V : Nat) where
  s : Solver
  sw : Sweeper
  k : SKit
  env : EnvOK s
  vars : s.vars.toNat = V
  vlt : ∀ x ∈ sw.vars.toList, x.toNat < V
  k0 : k.1.status = 0
  nodup : sw.vars.toList.Nodup
  dep : ∀ x ∈ sw.vars.toList, sw.depths[x.toNat]! ≠ 0
  dsz : V ≤ sw.depths.size
  dlim : sw.limDepth.toNat < 2 ^ 31

/-- The environment of `sweep_variable` grows: the variables of the sweeper only grow; the
  depth limit, the watch lists, the backbone candidates, the partition, the ticks limit and the
  variable limit stay; and kitten keeps its ticks limit and termination flag. -/
def EnvLe {V : Nat} (e e' : EnvSt V) : Prop :=
  e.sw.vars.size ≤ e'.sw.vars.size ∧ e'.sw.limDepth = e.sw.limDepth ∧ e'.s.watches = e.s.watches ∧
    e'.sw.backbone = e.sw.backbone ∧ e'.sw.partition = e.sw.partition ∧
    e'.sw.limTicks = e.sw.limTicks ∧ e'.sw.limVars = e.sw.limVars ∧ Kitten.LFr e.k.1 e'.k.1

theorem EnvLe.refl {V : Nat} (e : EnvSt V) : EnvLe e e :=
  ⟨Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, Kitten.LFr.refl _⟩

theorem EnvLe.trans {V : Nat} {a b c : EnvSt V} (h1 : EnvLe a b) (h2 : EnvLe b c) : EnvLe a c :=
  ⟨Nat.le_trans h1.1 h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2⟩

theorem EnvLe.backbone {V : Nat} {e e' : EnvSt V} (h : EnvLe e e') : e'.sw.backbone = e.sw.backbone :=
  h.2.2.2.1

theorem EnvLe.limDepth {V : Nat} {e e' : EnvSt V} (h : EnvLe e e') : e'.sw.limDepth = e.sw.limDepth :=
  h.2.1

theorem EnvLe.watches {V : Nat} {e e' : EnvSt V} (h : EnvLe e e') : e'.s.watches = e.s.watches :=
  h.2.2.1

theorem EnvLe.limVars {V : Nat} {e e' : EnvSt V} (h : EnvLe e e') : e'.sw.limVars = e.sw.limVars :=
  h.2.2.2.2.2.2.1

/-- Port of `add_literal_to_environment` (sweep.c). -/
def addLiteralToEnvironment (sw : Sweeper) (depth : UInt32) (lit : Lit) : Sweeper :=
  let r := sweepRepr sw.reprs lit
  let sw := { sw with reprs := r.2 }
  if r.1 != lit then sw else
  let idx := IDX lit
  if sw.depths[idx.toNat]! != 0 then sw else
  { sw with depths := sw.depths.set! idx.toNat (depth + 1), vars := sw.vars.push idx }

theorem addLits_fields (d : UInt32) (clause : Array Lit) (sw : Sweeper) :
    (clause.foldl (fun sw lit => addLiteralToEnvironment sw d lit) sw).backbone = sw.backbone ∧
    (clause.foldl (fun sw lit => addLiteralToEnvironment sw d lit) sw).limDepth = sw.limDepth ∧
    sw.vars.size ≤ (clause.foldl (fun sw lit => addLiteralToEnvironment sw d lit) sw).vars.size ∧
    ∀ x ∈ (clause.foldl (fun sw lit => addLiteralToEnvironment sw d lit) sw).vars.toList,
      x ∈ sw.vars.toList ∨ ∃ l ∈ clause.toList, x = IDX l := by
  rw [← Array.foldl_toList]
  generalize clause.toList = L
  induction L generalizing sw with
  | nil => exact ⟨rfl, rfl, Nat.le_refl _, fun x hx => Or.inl hx⟩
  | cons y L ih =>
    simp only [List.foldl_cons]
    obtain ⟨a0, a, b, c⟩ := ih (addLiteralToEnvironment sw d y)
    have e0 : (addLiteralToEnvironment sw d y).backbone = sw.backbone := by
      unfold addLiteralToEnvironment; dsimp only; split
      · rfl
      · split <;> rfl
    have e : (addLiteralToEnvironment sw d y).limDepth = sw.limDepth ∧
        sw.vars.size ≤ (addLiteralToEnvironment sw d y).vars.size ∧
        ∀ x ∈ (addLiteralToEnvironment sw d y).vars.toList, x ∈ sw.vars.toList ∨ x = IDX y := by
      unfold addLiteralToEnvironment
      dsimp only
      split
      · exact ⟨rfl, Nat.le_refl _, fun x hx => Or.inl hx⟩
      · split
        · exact ⟨rfl, Nat.le_refl _, fun x hx => Or.inl hx⟩
        · refine ⟨rfl, by simp, fun x hx => ?_⟩
          simpa only [Array.toList_push, List.mem_append, List.mem_singleton] using hx
    refine ⟨a0.trans e0, a.trans e.1, Nat.le_trans e.2.1 b, fun x hx => ?_⟩
    rcases c x hx with h1 | ⟨l, hl, el⟩
    · rcases e.2.2 x h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨y, List.mem_cons_self .., h2⟩
    · exact Or.inr ⟨l, List.mem_cons_of_mem _ hl, el⟩

theorem addLits_limVars (d : UInt32) (clause : Array Lit) (sw : Sweeper) :
    (clause.foldl (fun sw lit => addLiteralToEnvironment sw d lit) sw).limVars = sw.limVars := by
  rw [← Array.foldl_toList]
  generalize clause.toList = L
  induction L generalizing sw with
  | nil => rfl
  | cons y L ih =>
    rw [List.foldl_cons, ih]
    unfold addLiteralToEnvironment; dsimp only; split
    · rfl
    · split <;> rfl

/-- `add_literal_to_environment` keeps the variables distinct with nonzero depths (C asserts
  `depth < UINT_MAX`), and the size of the depths, the partition and the ticks limit. -/
theorem addLit_inv (sw : Sweeper) (d : UInt32) (l : Lit) (hd : d.toNat < 2 ^ 31)
    (hl : (IDX l).toNat < sw.depths.size) (hn : sw.vars.toList.Nodup)
    (hdep : ∀ x ∈ sw.vars.toList, sw.depths[x.toNat]! ≠ 0) :
    (addLiteralToEnvironment sw d l).vars.toList.Nodup ∧
      (∀ x ∈ (addLiteralToEnvironment sw d l).vars.toList,
        (addLiteralToEnvironment sw d l).depths[x.toNat]! ≠ 0) ∧
      (addLiteralToEnvironment sw d l).depths.size = sw.depths.size ∧
      (addLiteralToEnvironment sw d l).partition = sw.partition ∧
      (addLiteralToEnvironment sw d l).limTicks = sw.limTicks := by
  unfold addLiteralToEnvironment
  dsimp only
  split
  · exact ⟨hn, hdep, rfl, rfl, rfl⟩
  · split
    · exact ⟨hn, hdep, rfl, rfl, rfl⟩
    · rename_i h0
      have h0' : sw.depths[(IDX l).toNat]! = 0 := by simpa using h0
      have hnot : IDX l ∉ sw.vars.toList := fun hm => hdep _ hm h0'
      have hd1 : d + 1 ≠ 0 := by
        intro e
        have := congrArg UInt32.toNat e
        rw [UInt32.toNat_add, UInt32.toNat_one] at this
        simp at this; omega
      refine ⟨?_, ?_, by simp, rfl, rfl⟩
      · simp only [Array.toList_push]
        exact List.nodup_append.mpr ⟨hn, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩,
          fun a ha b hb => by simp at hb; subst hb; exact fun e => hnot (e ▸ ha)⟩
      · intro x hx
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
        rw [get!_set!]
        by_cases hx' : x = IDX l
        · subst hx'; simp only [hl, and_self, ite_true]; exact hd1
        · have : ¬ ((IDX l).toNat = x.toNat ∧ (IDX l).toNat < sw.depths.size) := fun ⟨e, _⟩ =>
            hx' (UInt32.toNat_inj.mp e).symm
          rw [ite_eq_right this]
          rcases hx with hx | hx
          · exact hdep x hx
          · exact absurd hx hx'

theorem addLits_inv (d : UInt32) (hd : d.toNat < 2 ^ 31) (clause : Array Lit) (V : Nat)
    (hl : ∀ l ∈ clause.toList, l.toNat < 2 * V) :
    ∀ sw : Sweeper, V ≤ sw.depths.size → sw.vars.toList.Nodup →
      (∀ x ∈ sw.vars.toList, sw.depths[x.toNat]! ≠ 0) →
      (clause.foldl (fun sw lit => addLiteralToEnvironment sw d lit) sw).vars.toList.Nodup ∧
      (∀ x ∈ (clause.foldl (fun sw lit => addLiteralToEnvironment sw d lit) sw).vars.toList,
        (clause.foldl (fun sw lit => addLiteralToEnvironment sw d lit) sw).depths[x.toNat]! ≠ 0) ∧
      (clause.foldl (fun sw lit => addLiteralToEnvironment sw d lit) sw).depths.size = sw.depths.size ∧
      (clause.foldl (fun sw lit => addLiteralToEnvironment sw d lit) sw).partition = sw.partition ∧
      (clause.foldl (fun sw lit => addLiteralToEnvironment sw d lit) sw).limTicks = sw.limTicks := by
  intro sw hsz hn hdep
  rw [← Array.foldl_toList]
  generalize clause.toList = L at hl
  induction L generalizing sw with
  | nil => exact ⟨hn, hdep, rfl, rfl, rfl⟩
  | cons y L ih =>
    simp only [List.foldl_cons]
    have hy : (IDX y).toNat < sw.depths.size := by
      have := hl y (List.mem_cons_self ..); rw [sw_IDX_toNat]; omega
    obtain ⟨a1, a2, a3, a4, a5⟩ := addLit_inv sw d y hd hy hn hdep
    obtain ⟨b1, b2, b3, b4, b5⟩ := ih (addLiteralToEnvironment sw d y) (by rw [a3]; exact hsz) a1 a2
      (fun l hm => hl l (List.mem_cons_of_mem _ hm))
    exact ⟨b1, b2, b3.trans a3, b4.trans a4, b5.trans a5⟩

theorem addLit_start (sw : Sweeper) (idx : UInt32) (hi : idx.toNat < 2 ^ 30)
    (hr : sw.reprs.1[(LIT idx).toNat]! = LIT idx) (hd : sw.depths[idx.toNat]! = 0) :
    (addLiteralToEnvironment sw 0 (LIT idx)).vars = sw.vars.push idx := by
  have hx : IDX (LIT idx) = idx := by
    apply UInt32.toNat_inj.mp
    rw [sw_IDX_toNat, sw_LIT_toNat idx (by omega)]; omega
  unfold addLiteralToEnvironment
  rw [sweepRepr_self _ _ hr]
  simp [hx, hd]

/-- Port of `sweep_clause` (sweep.c): the clause goes to kitten. -/
def sweepEnvClause {V : Nat} (e : EnvSt V) (depth : UInt32) (hdp : depth.toNat < 2 ^ 31)
    (clause : Array Lit) (hl : ∀ l ∈ clause.toList, l.toNat < 2 * V)
    (hd : Kitten.DistinctVars clause Kitten.INVALID) (hb : Kitten.ExtLitsOK clause Kitten.INVALID) :
    {e' : EnvSt V // EnvLe e e'} :=
  let sw := clause.foldl (fun sw lit => addLiteralToEnvironment sw depth lit) e.sw
  have hf := addLits_fields depth clause e.sw
  have hi := addLits_inv depth hdp clause V hl e.sw e.dsz e.nodup e.dep
  have hk := e.k.2.clause e.k0 clause hd hb
  let k' : SKit := ⟨e.k.1.kittenClause clause hd hb, hk.1⟩
  ⟨{ s := e.s, sw := { sw with encoded := sw.encoded + 1 }, k := k', env := e.env, vars := e.vars,
     vlt := fun x hx => by
       rcases hf.2.2.2 x hx with h1 | ⟨l, hl', el⟩
       · exact e.vlt x h1
       · rw [el, sw_IDX_toNat]; have := hl l hl'; omega
     k0 := hk.2
     nodup := hi.1
     dep := hi.2.1
     dsz := by show V ≤ sw.depths.size; rw [hi.2.2.1]; exact e.dsz
     dlim := by show sw.limDepth.toNat < 2 ^ 31; rw [hf.2.1]; exact e.dlim },
    ⟨hf.2.2.1, hf.2.1, rfl, hf.1, hi.2.2.2.1, hi.2.2.2.2, addLits_limVars depth clause e.sw,
      Kitten.kittenClause_ltk e.k.1 clause hd hb⟩⟩

theorem extLitsOK_of_lt {clause : Array Lit} {V : Nat} (hV : V < 2 ^ 30)
    (hl : ∀ l ∈ clause.toList, l.toNat < 2 * V) : Kitten.ExtLitsOK clause Kitten.INVALID := by
  intro i hi _
  rw [getElem!_pos clause i hi]
  have := hl clause[i] (Array.getElem_mem_toList hi)
  unfold Kitten.ExtLitOK; omega

theorem distinct_of_pairwise {a : Array Lit} (h : a.toList.Pairwise (fun x y => x / 2 ≠ y / 2))
    (x : UInt32) : Kitten.DistinctVars a x := by
  intro i hi j hj hij _ _
  rw [getElem!_pos a i hi, getElem!_pos a j hj]
  have hp := List.pairwise_iff_getElem.mp h
  rcases Nat.lt_or_gt_of_ne hij with lt | gt
  · have := hp i j (by simpa using hi) (by simpa using hj) lt
    simp only [Array.getElem_toList] at this; exact this
  · have := hp j i (by simpa using hj) (by simpa using hi) gt
    simp only [Array.getElem_toList] at this; exact Ne.symm this

/-- Port of `sweep_binary` (sweep.c). -/
def sweepEnvBinary {V : Nat} (e : EnvSt V) (depth : UInt32) (hdp : depth.toNat < 2 ^ 31) (lit other : Lit)
    (hl : lit.toNat < 2 * V)
    (ho : other.toNat < 2 * V) (hv : other / 2 ≠ lit / 2) :
    {e' : EnvSt V // EnvLe e e'} :=
  let r1 := sweepRepr e.sw.reprs lit
  let e1 : EnvSt V := { e with sw := { e.sw with reprs := r1.2 } }
  if r1.1 != lit then ⟨e1, EnvLe.refl e⟩ else
  let r2 := sweepRepr e1.sw.reprs other
  let e2 : EnvSt V := { e1 with sw := { e1.sw with reprs := r2.2 } }
  if r2.1 != other then ⟨e2, EnvLe.refl e⟩ else
  let otherValue := e2.s.value other
  if vPos otherValue then ⟨e2, EnvLe.refl e⟩ else
  let otherDepth := e2.sw.depths[(IDX other).toNat]!
  let litDepth := e2.sw.depths[(IDX lit).toNat]!
  if otherDepth != 0 && otherDepth < litDepth then ⟨e2, EnvLe.refl e⟩ else
  have hV : V < 2 ^ 30 := e.vars ▸ e.env.vars
  have hl2 : ∀ l ∈ (#[lit, other] : Array Lit).toList, l.toNat < 2 * V := by
    intro l hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact hl
    · exact ho
  have hd : (#[lit, other] : Array Lit).toList.Pairwise (fun x y => x / 2 ≠ y / 2) :=
    List.pairwise_pair.mpr (Ne.symm hv)
  let r := sweepEnvClause e2 depth hdp #[lit, other] hl2 (distinct_of_pairwise hd _) (extLitsOK_of_lt hV hl2)
  ⟨r.1, r.2⟩

/-- The literal loop of `sweep_reference` (sweep.c) from position `i`: `none` if the clause is
  satisfied, otherwise its unassigned literals. -/
def sweepEnvReferenceLits (s : Solver) (c : Ref) (i : Nat) (clause : Array Lit) : Option (Array Lit) :=
  if i < (s.arena.size c).toNat then
    let lit := s.arena.lit c i
    let value := s.value lit
    if vPos value then none
    else if vNeg value then sweepEnvReferenceLits s c (i + 1) clause
    else sweepEnvReferenceLits s c (i + 1) (clause.push lit)
  else some clause
termination_by (s.arena.size c).toNat - i

theorem refLits_sub (s : Solver) (c : Ref) : ∀ (i : Nat) (clause out : Array Lit),
    sweepEnvReferenceLits s c i clause = some out →
    ∃ L : List Lit, L.Sublist ((List.range' i ((s.arena.size c).toNat - i)).map (s.arena.lit c)) ∧
      out.toList = clause.toList ++ L := by
  intro i
  induction h : (s.arena.size c).toNat - i generalizing i with
  | zero =>
    intro clause out e
    rw [sweepEnvReferenceLits, ite_eq_right (by omega)] at e
    cases e
    exact ⟨[], List.nil_sublist _, by simp⟩
  | succ n ih =>
    intro clause out e
    rw [sweepEnvReferenceLits, ite_eq_left (by omega)] at e
    have hr : List.range' i (n + 1) = i :: List.range' (i + 1) n := List.range'_succ ..
    rw [hr, List.map_cons]
    dsimp only at e
    split at e
    · cases e
    · split at e
      · obtain ⟨L, hL, eL⟩ := ih (i + 1) (by omega) clause out e
        exact ⟨L, hL.cons _, eL⟩
      · obtain ⟨L, hL, eL⟩ := ih (i + 1) (by omega) _ out e
        refine ⟨s.arena.lit c i :: L, hL.cons_cons _, ?_⟩
        rw [eL]; simp

/-- Port of `sweep_reference` (sweep.c). -/
def sweepEnvReference {V : Nat} (e : EnvSt V) (depth : UInt32) (hdp : depth.toNat < 2 ^ 31) (ref : Ref)
    (hw : EnvWatched e.s ref) :
    {e' : EnvSt V // EnvLe e e'} :=
  if e.s.arena.swept ref then ⟨e, EnvLe.refl e⟩ else
  if e.s.arena.garbage ref then ⟨e, EnvLe.refl e⟩ else
  match hm : sweepEnvReferenceLits e.s ref 0 #[] with
  | none =>
    let e' : EnvSt V := { e with
      s := e.s.markClauseAsGarbage ref
      env := e.env.garbage hw
      vars := by rw [(mcg_fields e.s ref).1]; exact e.vars }
    ⟨e', ⟨Nat.le_refl _, rfl, (mcg_fields e.s ref).2.1, rfl, rfl, rfl, rfl, Kitten.LFr.refl _⟩⟩
  | some clause =>
    have hV : V < 2 ^ 30 := e.vars ▸ e.env.vars
    have hsub := refLits_sub e.s ref 0 #[] clause hm
    have hl : ∀ l ∈ clause.toList, l.toNat < 2 * V := by
      obtain ⟨L, hL, eL⟩ := hsub
      intro l hm'
      rw [eL] at hm'
      simp only [List.nil_append] at hm'
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (hL.subset hm')
      have := e.env.lits ref hw j (by simpa using List.mem_range'.mp hj)
      rw [e.vars] at this; exact this
    have hd : clause.toList.Pairwise (fun x y => x / 2 ≠ y / 2) := by
      obtain ⟨L, hL, eL⟩ := hsub
      rw [eL]
      simp only [List.nil_append, Nat.sub_zero] at hL ⊢
      rw [← List.range_eq_range'] at hL
      exact (e.env.dist ref hw).sublist hL
    let e1 : EnvSt V := { e with
      s := { e.s with arena := e.s.arena.setSwept ref true }
      sw := { e.sw with refs := e.sw.refs.push ref }
      env := e.env.swept hw true
      vars := e.vars }
    let r := sweepEnvClause e1 depth hdp clause hl (distinct_of_pairwise hd _) (extLitsOK_of_lt hV hl)
    ⟨r.1, EnvLe.trans ⟨Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, Kitten.LFr.refl _⟩ r.2⟩

/-- The watch loop of `sweep_variable` (sweep.c) for `lit` from position `i`
  (`all_binary_large_watches`): `true` when the variable limit is reached. PERF: the limit is
  read from the new state `r.1` (it stays, `EnvLe`): reading it from `e` after the call would
  keep `e` alive and copy its arrays. -/
def envWatchLoop {V : Nat} (depth : UInt32) (hdp : depth.toNat < 2 ^ 31) (lit : Lit) (hl : lit.toNat < 2 * V)
    (ws : WVec)
    (i : Nat) (e : EnvSt V) (hws : ws = e.s.watchesOf lit) :
    {r : Bool × EnvSt V // EnvLe e r.2} :=
  if h : i < ws.size then
    let w := ws[i]
    have hmem : w ∈ (e.s.watchesOf lit).data.toList := by
      rw [← hws]; exact Array.getElem_mem_toList h
    have hl' : lit.toNat < 2 * e.s.vars.toNat := by rw [e.vars]; exact hl
    let r := if hb : watchIsBinary w then
        have hb' := e.env.bin lit hl' w hmem hb
        sweepEnvBinary e depth hdp lit (watchLit w) hl (e.vars ▸ hb'.1) hb'.2
      else sweepEnvReference e depth hdp (watchRef w) ⟨lit, hl', w, hmem, by simpa using hb, rfl⟩
    if r.1.sw.vars.size ≥ r.1.sw.limVars.toNat then ⟨(true, r.1), r.2⟩ else
    let r2 := envWatchLoop depth hdp lit hl ws (i + 1) r.1
      (hws.trans (by unfold watchesOf; rw [r.2.2.2.1]))
    ⟨r2.1, EnvLe.trans r.2 r2.2⟩
  else ⟨(false, e), EnvLe.refl e⟩
termination_by ws.size - i

/-- The loop over the two literals of `idx` in `sweep_variable` (sweep.c): `true` when the
  variable limit is reached. -/
def envVariable {V : Nat} (depth : UInt32) (hdp : depth.toNat < 2 ^ 31) (idx : UInt32) (hi : idx.toNat < V)
    (e : EnvSt V) :
    {r : Bool × EnvSt V // EnvLe e r.2} :=
  have hV : V < 2 ^ 30 := e.vars ▸ e.env.vars
  let lit := LIT idx
  have hl : lit.toNat < 2 * V := by
    show (LIT idx).toNat < 2 * V
    rw [sw_LIT_toNat idx (by omega)]; omega
  let r := envWatchLoop depth hdp lit hl (e.s.watchesOf lit) 0 e rfl
  if r.1.1 then r else
  let lit1 := LIT idx + 1
  have hl1 : lit1.toNat < 2 * V := by
    show (LIT idx + 1).toNat < 2 * V
    rw [UInt32.toNat_add, sw_LIT_toNat idx (by omega)]
    simp only [UInt32.toNat_one]
    omega
  let r2 := envWatchLoop depth hdp lit1 hl1 (r.1.2.s.watchesOf lit1) 0 r.1.2 rfl
  ⟨r2.1, EnvLe.trans r.2 r2.2⟩

/-! ### Solving -/

/-- The result of `sweep_solve`: kitten's answer, the solver and the kitten, whose status is the
  answer. -/
structure SolveR where
  res : Int
  s : Solver
  k : SKit
  hs : k.1.status = res

/-- Port of `sweep_solve` (sweep.c) with at most two assumptions. -/
def sweepSolve (s : Solver) (k : {k : Kitten // Kitten.SKn 2 k ∧ k.status = 0}) : SolveR :=
  let k1 := k.1.kittenRandomizePhases
  have h1 := k.2.1.randomize
  have h0 : k1.status = 0 := h1.2.trans k.2.2
  let s := INC! s sweep_solved
  let r := k1.kittenSolve h1.1.inv
  -- sweep_sat, sweep_unsat: STATISTIC
  ⟨r.1, s, ⟨r.2, (h1.1.solve h0).1⟩, (h1.1.solve h0).2⟩

/-- `kitten_assume` on the kitten of the sweeper. -/
def sweepAssume {n : Nat} (k : {k : Kitten // Kitten.SKn n k}) (hn : n ≤ 1) (lit : Lit)
    (hb : Kitten.ExtLitOK lit) : {k : Kitten // Kitten.SKn (n + 1) k ∧ k.status = 0} :=
  ⟨k.1.kittenAssume lit (k.2.assumePre hn) hb, k.2.assume hn lit hb⟩

/-! ### The cores -/

/-- The literal loop of `save_core_clause` (sweep.c) from position `i`: `none` if the clause is
  dropped, otherwise the saved literals. -/
def saveCoreLits (s : Solver) (learned : Bool) (lits : Array UInt32) (i : Nat) (nonFalse : Nat)
    (core : Array Lit) : Option (Array Lit) :=
  if i < lits.size then
    let lit := lits[i]!
    let value := s.value lit
    if vPos value then none else
    let core := core.push lit
    if vNeg value then saveCoreLits s learned lits (i + 1) nonFalse core
    else if !learned && nonFalse + 1 > 1 then none
    else saveCoreLits s learned lits (i + 1) (nonFalse + 1) core
  else some core
termination_by lits.size - i

/-- Port of `save_core_clause` (sweep.c), the callback of `kitten_traverse_core_clauses`. -/
def saveCoreClause (s : Solver) (core : Array Lit) (learned : Bool) (lits : Array UInt32) : Array Lit :=
  if s.inconsistent then core else
  match saveCoreLits s learned lits 0 0 core with
  | none => core
  | some core => core.push INVALID_LIT

/-- Port of `save_core` (sweep.c), after `kitten_solve` answered 20. -/
def saveCore (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 20) (i : Nat) : Sweeper × SKit :=
  let c := k.1.kittenComputeClausalCore k.2.inv ⟨hs, k.2.ant⟩
  have hc := k.2.core hs
  let core := c.2.2.kittenTraverseCoreClauses (sw.core i) (saveCoreClause s) hc.2
  (sw.setCore i core, ⟨c.2.2, hc.1⟩)

/-- The literal loop of `add_core` (sweep.c) for the lemma ending at `p`, from position `l`:
  `true` if the lemma is satisfied, with the unassigned literals compacted to `q` and the last
  of them. -/
def addCoreLits (s : Solver) (core : Array Lit) (l p : Nat) (q : Nat) (unit : Lit) :
    Bool × Array Lit × Nat × Lit :=
  if l < p then
    let lit := core[l]!
    let value := s.value lit
    if vPos value then (true, core, q, unit)
    else if value == 0 then addCoreLits s (core.set! q lit) (l + 1) p (q + 1) lit
    else addCoreLits s core (l + 1) p q unit
  else (false, core, q, unit)
termination_by p - l

/-- The end of the lemma starting at `p` (`while (*p != INVALID_LIT) p++`). C reads past the
  end of the stack if the last lemma is not terminated; the saved lemmas always are, and the loop
  stops at the end. -/
def coreLemmaEnd (core : Array Lit) (p : Nat) : Nat :=
  if p < core.size then
    if core[p]! != INVALID_LIT then coreLemmaEnd core (p + 1) else p
  else p
termination_by core.size - p

theorem coreLemmaEnd_ge (core : Array Lit) (p : Nat) : p ≤ coreLemmaEnd core p := by
  induction h : core.size - p generalizing p with
  | zero => rw [coreLemmaEnd, ite_eq_right (by omega)]; exact Nat.le_refl _
  | succ n ih =>
    rw [coreLemmaEnd, ite_eq_left (by omega)]
    split
    · have := ih (p + 1) (by omega); omega
    · exact Nat.le_refl _

theorem addCoreLits_size (s : Solver) (p : Nat) : ∀ (core : Array Lit) (l q : Nat) (unit : Lit),
    (addCoreLits s core l p q unit).2.1.size = core.size := by
  intro core l
  induction h : p - l generalizing core l with
  | zero => intro q unit; rw [addCoreLits, ite_eq_right (by omega)]
  | succ n ih =>
    intro q unit
    rw [addCoreLits, ite_eq_left (by omega)]
    dsimp only
    split
    · rfl
    · split
      · rw [ih _ (l + 1) (by omega)]; simp
      · exact ih _ (l + 1) (by omega) _ _

/-- The lemma loop of `add_core` (sweep.c) from position `p` with write position `q`. -/
def addCoreLoop (core : Array Lit) (p q : Nat) (s : Solver) : Array Lit × Nat × Solver :=
  if h : p < core.size then
    let c := p
    let e := coreLemmaEnd core p
    let r := addCoreLits s core c e q INVALID_LIT
    let core := r.2.1
    let d := q
    let q := r.2.2.1
    let newSize := q - d
    if r.1 then addCoreLoop core (e + 1) d s
    else if newSize == 0 then
      (#[], 0, { s with inconsistent := true })
    else if newSize == 1 then
      let s := s.assignUnit r.2.2.2
      let s := INC! s sweep_units
      addCoreLoop core (e + 1) d s
    else addCoreLoop (core.set! q INVALID_LIT) (e + 1) (q + 1) s
  else (core, q, s)
termination_by core.size - p
decreasing_by
  all_goals
    simp only [Array.size_set!, addCoreLits_size]
    exact Nat.sub_lt_sub_left h (Nat.lt_succ_of_le (coreLemmaEnd_ge _ _))

/-- Port of `add_core` (sweep.c): the core lemmas are simplified with the root values; units are
  assigned, an empty lemma makes the solver inconsistent. -/
def addCore (s : Solver) (sw : Sweeper) (i : Nat) : Solver × Sweeper :=
  if s.inconsistent then (s, sw) else
  let r := addCoreLoop (sw.core i) 0 0 s
  if r.2.2.inconsistent then (r.2.2, sw.setCore i r.1)
  else (r.2.2, sw.setCore i (r.1.shrink r.2.1))

/-- Port of `clear_core` (sweep.c). -/
def clearCore (s : Solver) (sw : Sweeper) (i : Nat) : Sweeper :=
  if s.inconsistent then sw else sw.setCore i #[]

/-- Port of `save_add_clear_core` (sweep.c). -/
def saveAddClearCore (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 20) : Solver × Sweeper × SKit :=
  let (sw, k) := saveCore s sw k hs 0
  let (s, sw) := addCore s sw 0
  (s, clearCore s sw 0, k)

/-! ### Backbone and partition -/

/-- One variable of `init_backbone_and_partition` (sweep.c): the literal of an active variable
  true in kitten's model is a backbone and an equivalence candidate. -/
def initCandidate (s : Solver) (k : SKit) (hs : k.1.status = 10) (sw : Sweeper) (idx : UInt32) : Sweeper :=
  if !s.isActive idx then sw else
  let lit := LIT idx
  let notLit := NOT lit
  let tmp := k.1.kittenValue lit hs
  let candidate := if tmp < 0 then notLit else lit
  { sw with backbone := sw.backbone.push candidate, partition := sw.partition.push candidate }

/-- Port of `init_backbone_and_partition` (sweep.c), after `kitten_solve` answered 10. -/
def initBackboneAndPartition (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 10) : Sweeper :=
  let sw := sw.vars.foldl (initCandidate s k hs) sw
  { sw with partition := sw.partition.push INVALID_LIT }

/-- The end of the class starting at `q` (`for (q = p; (other = *q) != INVALID_LIT; q++)`): C
  reads past the end of the stack if the last class is not terminated; it always is, and the loop
  stops at the end. -/
def classEnd (part : Array Lit) (q : Nat) : Nat :=
  if q < part.size then
    if part[q]! != INVALID_LIT then classEnd part (q + 1) else q
  else q
termination_by part.size - q

theorem classEnd_ge (part : Array Lit) (q : Nat) : q ≤ classEnd part q := by
  induction h : part.size - q generalizing q with
  | zero => rw [classEnd, ite_eq_right (by omega)]; exact Nat.le_refl _
  | succ n ih =>
    rw [classEnd, ite_eq_left (by omega)]
    split
    · have := ih (q + 1) (by omega); omega
    · exact Nat.le_refl _

/-- The literals of the class `[q, e)` with sign `pos` in kitten's model (`sweep_refine_partition`):
  representatives, unassigned in the solver, and with kitten value positive (`pos`) or negative. -/
def refineClassLits (s : Solver) (k : SKit) (hs : k.1.status = 10) (old : Array Lit) (pos : Bool)
    (e : Nat) (q : Nat) (r : Reprs) (out : Array Lit) (cnt : Nat) : Reprs × Array Lit × Nat :=
  if q < e then
    let other := old[q]!
    let rr := sweepRepr r other
    if rr.1 != other then refineClassLits s k hs old pos e (q + 1) rr.2 out cnt
    else if s.value other != 0 then refineClassLits s k hs old pos e (q + 1) rr.2 out cnt
    else
      let value := k.1.kittenValue other hs
      if (pos && value > 0) || (!pos && value < 0) then
        refineClassLits s k hs old pos e (q + 1) rr.2 (out.push other) (cnt + 1)
      else refineClassLits s k hs old pos e (q + 1) rr.2 out cnt
  else (r, out, cnt)
termination_by e - q

/-- The end of a refined class: a singleton is dropped, a larger class is terminated. -/
def closeClass (out : Array Lit) (cnt : Nat) : Array Lit :=
  if cnt == 0 then out else if cnt == 1 then out.pop else out.push INVALID_LIT

/-- The class loop of `sweep_refine_partition` (sweep.c) from position `p`. -/
def refinePartitionLoop (s : Solver) (k : SKit) (hs : k.1.status = 10) (old : Array Lit) (p : Nat)
    (r : Reprs) (out : Array Lit) : Reprs × Array Lit :=
  if p < old.size then
    let e := classEnd old p
    let (r, out, cnt) := refineClassLits s k hs old true e p r out 0
    let out := closeClass out cnt
    let (r, out, cnt) := refineClassLits s k hs old false e p r out 0
    let out := closeClass out cnt
    refinePartitionLoop s k hs old (e + 1) r out
  else (r, out)
termination_by old.size - p
decreasing_by
  have := classEnd_ge old p
  omega

/-- Port of `sweep_refine_partition` (sweep.c). -/
def sweepRefinePartition (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 10) : Sweeper :=
  let (r, out) := refinePartitionLoop s k hs sw.partition 0 sw.reprs #[]
  { sw with reprs := r, partition := out }

/-- Port of `sweep_refine_backbone` (sweep.c). -/
def sweepRefineBackbone (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 10) : Sweeper :=
  let bb := sw.backbone.filter (fun lit =>
    if s.value lit != 0 then false else
    let value := k.1.kittenValue lit hs
    value != 0 && value ≥ 0)
  { sw with backbone := bb }

/-- Port of `sweep_refine` (sweep.c). -/
def sweepRefine (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 10) : Sweeper :=
  let sw := if sw.backbone.isEmpty then sw else sweepRefineBackbone s sw k hs
  if sw.partition.isEmpty then sw else sweepRefinePartition s sw k hs

/-! ### Flipping -/

/-- The flip loop of one round of `flip_backbone_literals` (sweep.c) from position `p`: the
  candidates that cannot be flipped stay, compacted to `q`. -/
def flipBackboneRound (bb : Array Lit) (p q : Nat) (flipped : Nat) (k : SKit) (hs : k.1.status = 10) :
    Array Lit × Nat × Nat × {k : SKit // k.1.status = 10} :=
  if p < bb.size then
    let lit := bb[p]!
    -- sweep_flip_backbone: STATISTIC
    let f := k.1.kittenFlipLiteral lit hs
    have hf := k.2.flip hs lit
    let k' : SKit := ⟨f.2, hf.1⟩
    if f.1 then flipBackboneRound bb (p + 1) q (flipped + 1) k' hf.2
    else flipBackboneRound (bb.set! q lit) (p + 1) (q + 1) flipped k' hf.2
  else (bb, q, flipped, ⟨k, hs⟩)
termination_by bb.size - p
decreasing_by
  all_goals (try simp only [Array.size_set!]); omega

/-- The rounds of `flip_backbone_literals` (sweep.c) from round `round`. -/
def flipBackboneRounds (s : Solver) (maxRounds : Nat) (round : Nat) (sw : Sweeper) (k : SKit)
    (hs : k.1.status = 10) : Sweeper × SKit :=
  let round := round + 1
  let (bb, q, flipped, k) := flipBackboneRound sw.backbone 0 0 0 k hs
  let sw := { sw with backbone := bb.shrink q }
  if s.terminationFlagged then (sw, k.1)
  else if k.1.1.kissat.kitten_ticks > sw.limTicks then (sw, k.1)
  else if flipped != 0 && round < maxRounds then flipBackboneRounds s maxRounds round sw k.1 k.2
  else (sw, k.1)
termination_by maxRounds - round
decreasing_by
  rename_i hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  omega

/-- Port of `flip_backbone_literals` (sweep.c). -/
def flipBackboneLiterals (s : Solver) (sw : Sweeper) (k : SKit) : Sweeper × SKit :=
  let maxRounds := s.options.sweepfliprounds
  if maxRounds == 0 then (sw, k) else
  if hs : k.1.kittenStatus = 10 then flipBackboneRounds s maxRounds 0 sw k hs
  else (sw, k)

/-- The flip loop over the class `[p, e)` in one round of `flip_partition_literals` (sweep.c): the
  candidates that cannot be flipped stay, compacted to `q`, until fewer than two are left. -/
def flipClass (part : Array Lit) (e : Nat) (p q : Nat) (size flipped : Nat) (k : SKit) (hs : k.1.status = 10) :
    Array Lit × Nat × Nat × Nat × {k : SKit // k.1.status = 10} :=
  if p < e then
    let lit := part[p]!
    let f := k.1.kittenFlipLiteral lit hs
    have hf := k.2.flip hs lit
    let k' : SKit := ⟨f.2, hf.1⟩
    if f.1 then
      let size := size - 1
      if size < 2 then (part, q, size, flipped + 1, ⟨k', hf.2⟩)
      else flipClass part e (p + 1) q size (flipped + 1) k' hf.2
    else flipClass (part.set! q lit) e (p + 1) (q + 1) size flipped k' hf.2
  else (part, q, size, flipped, ⟨k, hs⟩)
termination_by e - p

theorem flipClass_size (e : Nat) : ∀ (part : Array Lit) (p q size flipped : Nat) (k : SKit)
    (hs : k.1.status = 10), (flipClass part e p q size flipped k hs).1.size = part.size := by
  intro part p
  induction h : e - p generalizing part p with
  | zero => intro q size flipped k hs; rw [flipClass, ite_eq_right (by omega)]
  | succ n ih =>
    intro q size flipped k hs
    rw [flipClass, ite_eq_left (by omega)]
    dsimp only
    split
    · split
      · rfl
      · exact ih _ (p + 1) (by omega) _ _ _ _ _
    · rw [ih _ (p + 1) (by omega)]; simp

/-- The class loop of one round of `flip_partition_literals` (sweep.c) from the source position
  `src` with the destination `dst`. -/
def flipPartitionRound (part : Array Lit) (src dst : Nat) (flipped : Nat) (k : SKit) (hs : k.1.status = 10) :
    Array Lit × Nat × Nat × {k : SKit // k.1.status = 10} :=
  if src < part.size then
    let endSrc := classEnd part src
    let size := endSrc - src
    let f := flipClass part endSrc src dst size flipped k hs
    -- `if (size > 1) { *q++ = INVALID_LIT; dst = q; }`
    let part' := if f.2.2.1 > 1 then f.1.set! f.2.1 INVALID_LIT else f.1
    let dst := if f.2.2.1 > 1 then f.2.1 + 1 else dst
    flipPartitionRound part' (endSrc + 1) dst f.2.2.2.1 f.2.2.2.2.1 f.2.2.2.2.2
  else (part, dst, flipped, ⟨k, hs⟩)
termination_by part.size - src
decreasing_by
  have := classEnd_ge part src
  split <;> simp only [Array.size_set!, flipClass_size] <;> omega

/-- The rounds of `flip_partition_literals` (sweep.c) from round `round`. -/
def flipPartitionRounds (s : Solver) (maxRounds : Nat) (round : Nat) (sw : Sweeper) (k : SKit)
    (hs : k.1.status = 10) : Sweeper × SKit :=
  let round := round + 1
  let (part, dst, flipped, k) := flipPartitionRound sw.partition 0 0 0 k hs
  let sw := { sw with partition := part.shrink dst }
  if s.terminationFlagged then (sw, k.1)
  else if k.1.1.kissat.kitten_ticks > sw.limTicks then (sw, k.1)
  else if flipped != 0 && round < maxRounds then flipPartitionRounds s maxRounds round sw k.1 k.2
  else (sw, k.1)
termination_by maxRounds - round
decreasing_by
  rename_i hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  omega

/-- Port of `flip_partition_literals` (sweep.c). C asserts that every class has at least two
  literals; the loop does not rely on it (a smaller class is dropped, as in C). -/
def flipPartitionLiterals (s : Solver) (sw : Sweeper) (k : SKit) : Sweeper × SKit :=
  let maxRounds := s.options.sweepfliprounds
  if maxRounds == 0 then (sw, k) else
  if hs : k.1.kittenStatus = 10 then flipPartitionRounds s maxRounds 0 sw k hs
  else (sw, k)

/-! ### Backbone candidates -/

/-- `kitten_status (kitten) == 10 && kitten_flip_literal (kitten, lit)` (`sweep_backbone_candidate`). -/
def sweepFlip1 (k : SKit) (lit : Lit) : Bool × SKit :=
  if hs : k.1.kittenStatus = 10 then
    let f := k.1.kittenFlipLiteral lit hs
    (f.1, ⟨f.2, (k.2.flip hs lit).1⟩)
  else (false, k)

/-- The end of `sweep_backbone_candidate` (sweep.c), after kitten answered `r`. -/
def sweepBackboneSolved (sw : Sweeper) (r : SolveR) : Bool × Solver × Sweeper × SKit :=
  if hr : r.res = 10 then
    -- sweep_sat_backbone: STATISTIC
    (false, r.s, sweepRefine r.s sw r.k (r.hs.trans hr), r.k)
  else if hr2 : r.res = 20 then
    let (s, sw, k) := saveAddClearCore r.s sw r.k (r.hs.trans hr2)
    -- sweep_unsat_backbone: STATISTIC
    (true, s, sw, k)
  else
    -- sweep_unknown_backbone: STATISTIC
    (false, r.s, sw, r.k)

/-- `sweep_backbone_candidate` (sweep.c) after flipping: `flip` is the result of `sweepFlip1`. -/
def sweepBackboneFlipped (s : Solver) (sw : Sweeper) (lit : Lit) (hb : Kitten.ExtLitOK (NOT lit))
    (flip : Bool × SKit) : Bool × Solver × Sweeper × SKit :=
  let k := flip.2
  if flip.1 then
    -- sweep_flipped_backbone: STATISTIC
    (false, s, sw, k)
  else
  let notLit := NOT lit
  -- sweep_solved_backbone: STATISTIC
  let k1 := sweepAssume ⟨k.1, k.2⟩ (Nat.zero_le _) notLit hb
  sweepBackboneSolved sw (sweepSolve s ⟨k1.1, k1.2.1.mono (by omega), k1.2.2⟩)

/-- Port of `sweep_backbone_candidate` (sweep.c). -/
def sweepBackboneCandidate (s : Solver) (sw : Sweeper) (k : SKit) (lit : Lit) (hb : Kitten.ExtLitOK (NOT lit)) :
    Bool × Solver × Sweeper × SKit :=
  let value := k.1.kittenFixed lit
  -- sweep_fixed_backbone: STATISTIC
  if value != 0 then (false, s, sw, k) else
  -- sweep_flip_backbone: STATISTIC
  sweepBackboneFlipped s sw lit hb (sweepFlip1 k lit)

/-! ### Equivalences -/

/-- Port of `add_binary` (sweep.c). -/
def addBinary (s : Solver) (lit other : Lit) : Solver := s.newBinaryClause lit other

/-- The loop of `kissat_substitute_large_watch` (watch.c) from position `i`: the first watch
  `src` becomes `dst`. -/
def substituteLargeWatch (ws : WVec) (src dst : UInt32) (i : Nat) : WVec :=
  if h : i < ws.size then
    if ws[i] != src then substituteLargeWatch ws src dst (i + 1) else ws.set! i dst
  else ws
termination_by ws.size - i

/-- The literal loop of the large clause case of `substitute_connected_clauses` (sweep.c):
  `none` if the clause is satisfied (by `NOT repr` or a true literal), otherwise the new
  literals (`lit` replaced by `repr`, `repr` and false literals dropped) and whether `repr` was
  in the clause. -/
def substClauseLits (s : Solver) (c : Ref) (lit repr : Lit) (i : Nat) (clause : Array Lit) (already : Bool) :
    Option (Array Lit × Bool) :=
  if i < (s.arena.size c).toNat then
    let other := s.arena.lit c i
    if other == lit then substClauseLits s c lit repr (i + 1) (clause.push repr) already
    else if other == repr then substClauseLits s c lit repr (i + 1) clause true
    else if other == NOT repr then none
    else
      let tmp := s.value other
      if vNeg tmp then substClauseLits s c lit repr (i + 1) clause already
      else if vPos tmp then none
      else substClauseLits s c lit repr (i + 1) (clause.push other) already
  else some (clause, already)
termination_by (s.arena.size c).toNat - i

/-- Overwrite the literals of clause `c` with `lits` from position `i` (`*q++ = other`). -/
def writeClauseLits (a : Arena) (c : Ref) (lits : Array Lit) (i : Nat) : Arena :=
  if h : i < lits.size then writeClauseLits (a.setLit c i lits[i]) c lits (i + 1) else a
termination_by lits.size - i

/-- The end of a large clause that keeps more than two literals in
  `substitute_connected_clauses` (sweep.c): the new literals, size, `searched`, glue (promotion of
  a redundant clause) and the `shrunken` marker. -/
def substShrink (s : Solver) (c : Ref) (clause : Array Lit) : Solver :=
  let newSize := clause.size
  let oldSize := (s.arena.size c).toNat
  let s := { s with arena := writeClauseLits s.arena c clause 0 }
  if newSize < oldSize then
    let s := { s with arena := (s.arena.setSize c (UInt32.ofNat newSize)).setSearched c 2 }
    let s := if s.arena.redundant c && (s.arena.glue c).toNat ≥ newSize then
        s.promoteClause c (UInt32.ofNat (newSize - 1))
      else s
    if !s.arena.shrunken c then
      { s with arena := (s.arena.setShrunken c true).setLit c (oldSize - 1) INVALID_LIT }
    else s
  else s

/-- The result of one watch of `substitute_connected_clauses`: keep the watch and continue, drop
  it and continue, or stop (keeping it). -/
inductive SubstW where
  | keep
  | drop
  | stop

/-- One watch `head` of `substitute_connected_clauses` (sweep.c) for `lit` and `repr`: the new
  solver, the watches delayed for `repr`, and what happens to the watch. -/
def substWatch (s : Solver) (lit repr : Lit) (head : UInt32) (delayed : Array UInt32) :
    Solver × Array UInt32 × SubstW :=
  if watchIsBinary head then
    let other := watchLit head
    let otherValue := s.value other
    if other == NOT repr then (s, delayed, .keep)
    else if vNeg otherValue then (s, delayed, .stop)
    else if vPos otherValue then (s, delayed, .keep)
    else if other == repr then
      let s := s.assignUnit lit
      let s := INC! s sweep_units
      (s, delayed, .stop)
    else
      let delayed := delayed.push head
      let src := binaryWatch lit
      let dst := binaryWatch repr
      let s := s.modifyWatches other (fun ws => substituteLargeWatch ws src dst 0)
      (s, delayed, .drop)
  else
    let ref := watchRef head
    if s.arena.garbage ref then (s, delayed, .keep) else
    match substClauseLits s ref lit repr 0 #[] false with
    | none => (s.markClauseAsGarbage ref, delayed, .keep)
    | some (clause, alreadyWatched) =>
      let newSize := clause.size
      if newSize == 0 then ({ s with inconsistent := true }, delayed, .stop)
      else if newSize == 1 then
        let unit := clause[0]!
        let s := s.assignUnit unit
        let s := INC! s sweep_units
        (s, delayed, .stop)
      else
        let s := if !s.arena.redundant ref then s.markAddedLiterals clause else s
        if newSize == 2 then
          let second := clause[1]!
          let first := clause[0]!
          let other := first ^^^ second ^^^ repr
          let src := head
          let dst := binaryWatch repr
          let s := s.modifyWatches other (fun ws => substituteLargeWatch ws src dst 0)
          let s := DEC! s clauses_irredundant
          let s := INC! s clauses_binary
          let delayed := delayed.push (binaryWatch other)
          -- ADD (arena_garbage, bytes): METRIC
          ({ s with arena := s.arena.setGarbage ref true }, delayed, .drop)
        else
          let s := substShrink s ref clause
          let delayed := if !alreadyWatched then delayed.push head else delayed
          -- the final `q--` of this case in C decrements the literal pointer `unsigned *q = lits`
          -- declared in the same block, which shadows the watch pointer: the watch stays
          (s, delayed, .keep)

/-- The watch loop of `substitute_connected_clauses` (sweep.c) over the watches `ws` of `lit`
  from position `p`; `out` holds the kept watches. -/
def substLoop (lit repr : Lit) (ws : WVec) (p : Nat) (out : Array UInt32) (delayed : Array UInt32)
    (s : Solver) : Solver × Array UInt32 × Array UInt32 :=
  if h : p < ws.size then
    let head := ws[p]
    let (s, delayed, r) := substWatch s lit repr head delayed
    match r with
    | .keep => substLoop lit repr ws (p + 1) (out.push head) delayed s
    | .drop => substLoop lit repr ws (p + 1) out delayed s
    | .stop => (s, out.push head ++ ws.data.extract (p + 1) ws.size, delayed)
  else (s, out, delayed)
termination_by ws.size - p

/-- Port of `substitute_connected_clauses` (sweep.c): `lit` is replaced by `repr` in the binary
  and large clauses connected to `lit`. The watch list of `lit` is taken out while it is
  traversed (C compacts it in place; the other lists changed are those of other literals). -/
def substituteConnectedClauses (s : Solver) (lit repr : Lit) : Solver :=
  if s.inconsistent then s else
  if s.value lit != 0 then s else
  if s.value repr != 0 then s else
  let ws := s.watchesOf lit
  let (s, out, delayed) := substLoop lit repr ws 0 #[] #[] s
  let s := s.modifyWatches lit (fun _ => ⟨out⟩)
  delayed.foldl (fun s w => s.modifyWatches repr (·.push w)) s

/-- The position of `lit` in the partition from `p` (`for (p = begin; *p != lit; p++)`); C
  asserts that it is found. -/
def findInPartition (part : Array Lit) (lit : Lit) (p : Nat) : Nat :=
  if p < part.size then
    if part[p]! != lit then findInPartition part lit (p + 1) else p
  else p
termination_by part.size - p

/-- The start of the class of position `b` (`while (begin_class != begin_partition &&
  begin_class[-1] != INVALID_LIT) begin_class--`). -/
def classBegin (part : Array Lit) (b : Nat) : Nat :=
  if b > 0 then
    if part[b - 1]! != INVALID_LIT then classBegin part (b - 1) else b
  else b

/-- Port of `sweep_remove` (sweep.c): `lit` is removed from its class, a class of two literals
  is removed. -/
def sweepRemove (sw : Sweeper) (lit : Lit) : Sweeper :=
  let part := sw.partition
  let p := findInPartition part lit 0
  let beginClass := classBegin part p
  let endClass := classEnd part p
  let size := endClass - beginClass
  let part := if size == 2 then
      part.extract 0 beginClass ++ part.extract (endClass + 1) part.size
    else part.extract 0 p ++ part.extract (p + 1) part.size
  { sw with partition := part }

/-- The two solver calls of `sweep_equivalence_candidates` (sweep.c), after the flips failed:
  `kitten_assume` of `a` and `b`, and `sweep_solve`. -/
def sweepSolve2 (s : Solver) (k : SKit) (a b : Lit) (ha : Kitten.ExtLitOK a) (hb : Kitten.ExtLitOK b) : SolveR :=
  let k1 := sweepAssume ⟨k.1, k.2⟩ (Nat.zero_le _) a ha
  let k2 := sweepAssume ⟨k1.1, k1.2.1⟩ (Nat.le_refl _) b hb
  sweepSolve s k2

theorem reprOK_link {r : Array UInt32} (h : ReprOK r) (a b : Lit) (hab : a.toNat / 2 < b.toNat / 2) :
    ReprOK ((r.set! b.toNat a).set! (NOT b).toNat (NOT a)) := by
  show ReprOK ((r.set! b.toNat a).set! (b ^^^ 1).toNat (a ^^^ 1))
  rw [Kitten.toNat_xor_one]
  exact reprOK_set2 h b.toNat a (fun _ => hab)

/-- `INC (sweep_equivalences)`. -/
def incSweepEquivalences (s : Solver) : Solver := INC! s sweep_equivalences

/-- The cores and binary clauses at the end of `sweep_equivalence_candidates` (sweep.c), after both
  implications were proven. -/
def sweepEquivalenceCores (s : Solver) (sw : Sweeper) (lit other : Lit) : Solver × Sweeper :=
  let s := s.incSweepEquivalences
  let r0 := addCore s sw 0
  let s := addBinary r0.1 lit (NOT other)
  let sw := clearCore s r0.2 0
  let r1 := addCore s sw 1
  let s := addBinary r1.1 (NOT lit) other
  (s, clearCore s r1.2 1)

/-- The representative `smaller` of `larger` (`sweep_equivalence_candidates`): the
  representatives, the substitution and the rescheduling of the representative. -/
def sweepEquivalenceRepr (s : Solver) (sw : Sweeper) (smaller larger : Lit)
    (hlt : smaller.toNat / 2 < larger.toNat / 2) : Solver × Sweeper :=
  let sw := { sw with reprs := ⟨_, reprOK_link sw.reprs.2 smaller larger hlt⟩ }
  let s := substituteConnectedClauses s larger smaller
  let s := substituteConnectedClauses s (NOT larger) (NOT smaller)
  let sw := sweepRemove sw larger
  (s, scheduleInner s sw (IDX smaller))

/-- The end of `sweep_equivalence_candidates` (sweep.c) after both implications were proven:
  the cores, the binary clauses, the representative and the substitution. -/
def sweepEquivalence (s : Solver) (sw : Sweeper) (lit other : Lit) (hv : lit.toNat / 2 ≠ other.toNat / 2) :
    Solver × Sweeper :=
  let r := sweepEquivalenceCores s sw lit other
  if hlt : lit < other then
    sweepEquivalenceRepr r.1 r.2 lit other (by have := UInt32.lt_iff_toNat_lt.mp hlt; omega)
  else
    sweepEquivalenceRepr r.1 r.2 other lit (by
      have := UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp hlt); omega)

/-- The flips of `sweep_equivalence_candidates` (sweep.c): `status == 10 && kitten_flip_literal
  (kitten, lit)`, then the same for `other`; 1 if `lit` was flipped, 2 if `other` was flipped, 0
  otherwise. -/
def sweepFlipPair (k : SKit) (lit other : Lit) : Nat × SKit :=
  if hs : k.1.kittenStatus = 10 then
    let f := k.1.kittenFlipLiteral lit hs
    have hf := k.2.flip hs lit
    if f.1 then (1, ⟨f.2, hf.1⟩)
    else
      let g := f.2.kittenFlipLiteral other hf.2
      have hg := hf.1.flip hf.2 other
      if g.1 then (2, ⟨g.2, hg.1⟩) else (0, ⟨g.2, hg.1⟩)
  else (0, k)

/-- The end of `sweep_equivalence_candidates` (sweep.c), after kitten answered `r2` under the
  assumptions `lit` and `not_other`. -/
def secSolved2 (sw : Sweeper) (lit other : Lit) (hv : lit.toNat / 2 ≠ other.toNat / 2) (r2 : SolveR) :
    Bool × Solver × Sweeper × SKit :=
  if hr : r2.res = 10 then (false, r2.s, { sweepRefine r2.s sw r2.k (r2.hs.trans hr) with core0 := #[] }, r2.k)
  else if hr0 : r2.res ≠ 20 then (false, r2.s, { sw with core0 := #[] }, r2.k)
  else
  let c2 := saveCore r2.s sw r2.k (r2.hs.trans (Classical.not_not.mp hr0)) 1
  -- sweep_equivalences: COUNTER (in `sweepEquivalence`)
  let e := sweepEquivalence r2.s c2.1 lit other hv
  (true, e.1, e.2, c2.2)

/-- `sweep_equivalence_candidates` (sweep.c) after kitten answered `r` under the assumptions
  `not_lit` and `other`. -/
def secSolved1 (sw : Sweeper) (lit other : Lit) (hl : Kitten.ExtLitOK lit) (ho' : Kitten.ExtLitOK (NOT other))
    (hv : lit.toNat / 2 ≠ other.toNat / 2) (r : SolveR) : Bool × Solver × Sweeper × SKit :=
  if hr : r.res = 10 then (false, r.s, sweepRefine r.s sw r.k (r.hs.trans hr), r.k)
  else if hr0 : r.res ≠ 20 then (false, r.s, sw, r.k)
  else
  -- sweep_unsat_equivalences: STATISTIC
  let c := saveCore r.s sw r.k (r.hs.trans (Classical.not_not.mp hr0)) 0
  secSolved2 c.1 lit other hv (sweepSolve2 r.s c.2 lit (NOT other) hl ho')

/-- `sweep_equivalence_candidates` (sweep.c) after flipping: `flip` is the result of
  `sweepFlipPair`. -/
def secFlipped (s : Solver) (sw : Sweeper) (lit other : Lit)
    (hl : Kitten.ExtLitOK lit) (hl' : Kitten.ExtLitOK (NOT lit)) (ho : Kitten.ExtLitOK other)
    (ho' : Kitten.ExtLitOK (NOT other)) (hv : lit.toNat / 2 ≠ other.toNat / 2) (flip : Nat × SKit) :
    Bool × Solver × Sweeper × SKit :=
  let part := sw.partition
  let size := part.size
  let third := if size == 3 then INVALID_LIT else part[size - 4]!
  let k := flip.2
  if flip.1 == 1 then
    -- sweep_flip_equivalences, sweep_flipped_equivalences: STATISTIC
    let part := if third == INVALID_LIT then part.shrink (size - 3)
      else ((part.set! (size - 3) other).set! (size - 2) INVALID_LIT).shrink (size - 1)
    (false, s, { sw with partition := part }, k)
  else if flip.1 == 2 then
    let part := if third == INVALID_LIT then part.shrink (size - 3)
      else (part.set! (size - 2) INVALID_LIT).shrink (size - 1)
    (false, s, { sw with partition := part }, k)
  else
  -- `kitten_assume (kitten, not_lit)`, `kitten_assume (kitten, other)`
  -- sweep_solved_equivalences, sweep_sat_equivalences, sweep_unknown_equivalences: STATISTIC
  secSolved1 sw lit other hl ho' hv (sweepSolve2 s k (NOT lit) other hl' ho)

/-- Port of `sweep_equivalence_candidates` (sweep.c) for the last two literals of the partition. -/
def sweepEquivalenceCandidates (s : Solver) (sw : Sweeper) (k : SKit) (lit other : Lit)
    (hl : Kitten.ExtLitOK lit) (hl' : Kitten.ExtLitOK (NOT lit)) (ho : Kitten.ExtLitOK other)
    (ho' : Kitten.ExtLitOK (NOT other)) (hv : lit.toNat / 2 ≠ other.toNat / 2) : Bool × Solver × Sweeper × SKit :=
  secFlipped s sw lit other hl hl' ho ho' hv (sweepFlipPair k lit other)

end Solver
end LeanKissat
