import LeanKissat.Proofs.SweepCI
import LeanKissat.Proofs.SweepSubst
import LeanKissat.Proofs.SweepBin

/-!
# An equivalence found by `sweep_equivalence_candidates`

After kitten proved both implications `lit → other` and `other → lit` (the clauses `lit ∨ ¬other`
and `¬lit ∨ other` are implied), `sweepEquivalence` adds the units of both cores, the two binary
clauses, makes the smaller literal the representative of the larger one and substitutes the
larger literal (and its negation) in the clauses connected to it. The round invariant is kept with
the larger literal and its negation as new non-representative literals (`sweepEquivalence_rs`).
-/

namespace LeanKissat
namespace Solver

open Kitten Sweep

variable {Φ : (Nat → Bool) → Prop}

/-- A candidate of the partition at an equivalence: kitten may see its variable, it is unassigned
  at the start of the round, and it is a representative. -/
structure EqLit (t0 : Solver) (sw : Sweeper) (x : Lit) : Prop where
  pv : PV t0 (x.toNat / 2)
  u0 : U0 t0 x
  root : sw.reprs.1[x.toNat]! = x

/-! ### Adding the binary clauses of an equivalence -/

/-- `add_binary` (sweep.c) only watches the binary clause and marks its literals as added. -/
theorem seqv_addBinary_eq (t : Solver) (a b : Lit) :
    addBinary t a b = { t with
      watches := (t.watchBinary a b).watches, flags := (addBinary t a b).flags,
      stats := (addBinary t a b).stats } := by
  have e1 : addBinary t a b = t.newBinaryClauseAux false true a b := rfl
  have e2 : t.newBinaryClauseAux false true a b = { t.watchBinary a b with
      flags := (t.newBinaryClauseAux false true a b).flags, stats := (t.newBinaryClauseAux false true a b).stats } := by
    unfold newBinaryClauseAux; rfl
  rw [e1, e2]; rfl

/-- Adding a binary clause of two literals of distinct variables that kitten may see and that are
  unassigned at the start of the round keeps the round invariant; the clause is watched in both
  directions. -/
theorem SwRI.addBinaryEqv {S : Solver → Prop} {t0 : Solver} {N : Lit → Prop} {t : Solver}
    (h : SwRI Φ S t0 N t) (p0 : t0.propagate = t0.trailL.length) (c0 : t0.Core)
    {a b : Lit} (hpa : PV t0 (a.toNat / 2)) (hpb : PV t0 (b.toNat / 2)) (hua : U0 t0 a) (hub : U0 t0 b)
    (hv : a.toNat / 2 ≠ b.toNat / 2) (himp : Implied Φ [a, b]) :
    SwRI Φ S t0 N (addBinary t a b) ∧
      (∀ x y, DBin (addBinary t a b) x y ↔ DBin t x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
  have hva : t.ValidLit a := by unfold ValidLit; rw [IDX_toNat, h.vars]; exact hpa.1
  have hvb : t.ValidLit b := by unfold ValidLit; rw [IDX_toNat, h.vars]; exact hpb.1
  obtain ⟨hab, hnab⟩ := ss_ne_of_var hv
  have hnt : b ≠ NOT a := fun e => hnab (by rw [e, NOT_NOT])
  have hna : nvF t.flags t.asg (IDX a).toNat = false := by rw [IDX_toNat, h.nsame _ hpa.1]; exact hpa.2
  have hnb : nvF t.flags t.asg (IDX b).toNat = false := by rw [IDX_toNat, h.nsame _ hpb.1]; exact hpb.2
  obtain ⟨D, -, hDB, -⟩ := h.di.addBinP hva hvb hab hnt himp (h.nfa p0 c0 hua) (h.nfa p0 c0 hub) hna hnb
  have D' : DI Φ S t.propagate true (addBinary t a b) false := D
  have hDB' : ∀ x y, DBin (addBinary t a b) x y ↔ DBin t x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := hDB
  have fa : actF (addBinary t a b).flags = actF t.flags := actF_newBinaryClauseAux t false true a b
  have hWs := h.di.watchesSize
  have hv30 : t.vars.toNat < 2 ^ 30 := h.env.vars
  have la := validLit_lt hva
  have lb := validLit_lt hvb
  have hL := watchBinary_lists (t := t) (a := a) (b := b) (by omega) (by omega) hab
  have e := seqv_addBinary_eq t a b
  generalize addBinary t a b = U at D' hDB' fa e ⊢
  refine ⟨?_, hDB'⟩
  have eV : U.vars = t.vars := by rw [e]
  have eA : U.arena = t.arena := by rw [e]
  have eAsg : U.asg = t.asg := by rw [e]
  have eP : U.propagate = t.propagate := by rw [e]
  have hnvU : ∀ v, nvF U.flags U.asg v = nvF t.flags t.asg v := fun v => by unfold nvF; rw [fa, eAsg]
  have hlist : ∀ l, (U.watchesOf l).data.toList = (t.watchesOf l).data.toList ++
      (if l = a then [binaryWatch b] else []) ++ (if l = b then [binaryWatch a] else []) := by
    intro l; rw [e]; exact hL l
  have ba := binary_is_binary a (by omega)
  have bb := binary_is_binary b (by omega)
  have hold : ∀ l w, w ∈ (U.watchesOf l).data.toList → watchIsBinary w = false →
      w ∈ (t.watchesOf l).data.toList := by
    intro l w hw hb
    rw [hlist] at hw
    simp only [List.mem_append] at hw
    rcases hw with (hw | hw) | hw
    · exact hw
    · split at hw
      · simp only [List.mem_singleton] at hw; subst hw; rw [bb] at hb; cases hb
      · simp at hw
    · split at hw
      · simp only [List.mem_singleton] at hw; subst hw; rw [ba] at hb; cases hb
      · simp at hw
  have hnew : ∀ l w, w ∈ (U.watchesOf l).data.toList → watchIsBinary w = true →
      w ∈ (t.watchesOf l).data.toList ∨ (l = a ∧ watchLit w = b) ∨ (l = b ∧ watchLit w = a) := by
    intro l w hw _
    rw [hlist] at hw
    simp only [List.mem_append] at hw
    rcases hw with (hw | hw) | hw
    · exact Or.inl hw
    · split at hw
      · rename_i el
        simp only [List.mem_singleton] at hw; subst hw
        exact Or.inr (Or.inl ⟨el, watchLit_binary b (by omega)⟩)
      · simp at hw
    · split at hw
      · rename_i el
        simp only [List.mem_singleton] at hw; subst hw
        exact Or.inr (Or.inr ⟨el, watchLit_binary a (by omega)⟩)
      · simp at hw
  have hEW : ∀ c, EnvWatched U c → EnvWatched t c := by
    rintro c ⟨l, hl, w, hw, hb, hc⟩
    exact ⟨l, by rw [← eV]; exact hl, w, hold l w hw hb, hb, hc⟩
  have hE : EnvOK U := by
    refine h.env.transfer eV hEW (fun l _ w hw hb => ?_) 0 (fun c _ _ => by rw [eA]; exact ⟨rfl, fun _ _ => rfl⟩)
      (fun hc => by rw [eA]; exact ⟨Nat.le_refl _, fun i hi => h.env.lits 0 hc i hi, h.env.dist 0 hc⟩)
    rcases hnew l w hw hb with h1 | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
    · exact Or.inl h1
    · rw [h1]; exact Or.inr ⟨lb, (ss_div_iff b l).mpr (Ne.symm hv)⟩
    · rw [h1]; exact Or.inr ⟨la, (ss_div_iff a l).mpr hv⟩
  have hfilt : ∀ l, (U.watchesOf l).data.toList.filter (fun w => !watchIsBinary w && !U.arena.garbage (watchRef w)) =
      (t.watchesOf l).data.toList.filter (fun w => !watchIsBinary w && !t.arena.garbage (watchRef w)) := by
    intro l
    rw [hlist, eA, List.filter_append, List.filter_append]
    have e1 : (if l = a then [binaryWatch b] else []).filter
        (fun w => !watchIsBinary w && !t.arena.garbage (watchRef w)) = [] := by
      split <;> simp [bb]
    have e2 : (if l = b then [binaryWatch a] else []).filter
        (fun w => !watchIsBinary w && !t.arena.garbage (watchRef w)) = [] := by
      split <;> simp [ba]
    rw [e1, e2, List.append_nil, List.append_nil]
  refine ⟨by rw [eP]; exact D', hE, fun r hr x hx => ?_, fun j => by rw [e]; exact h.marks j,
    fun l hl w hw hb hg => ?_, fun l hl hf hn => ?_, by rw [eP]; exact h.prop, by rw [e]; exact h.trail,
    fun x hx => by rw [e] at hx ⊢; exact h.tnew x hx, fun x hx => by rw [e]; exact h.tmono x hx,
    fun v hv => by rw [hnvU]; exact h.nsame v hv, eV.trans h.vars⟩
  · rw [hnvU]; rw [e] at hr hx; exact h.nv r hr x hx
  · have := h.stale l (by rw [← eV]; exact hl) w (hold l w hw hb) hb (by rw [← eA]; exact hg)
    rw [e]; exact this
  · rw [hfilt]
    exact h.uniq l (by rw [← eV]; exact hl) (fun e' => hf (by rw [e]; exact e')) hn

/-- `add_binary` keeps the round invariant, the inconsistency and the arena; in the consistent
  case the clause is watched in both directions. -/
theorem SwRS.addBinaryEqv {S : Solver → Prop} {t0 : Solver} {N : Lit → Prop} {t : Solver}
    (h : SwRS Φ S t0 N t) (p0 : t0.propagate = t0.trailL.length) (c0 : t0.Core)
    {a b : Lit} (hpa : PV t0 (a.toNat / 2)) (hpb : PV t0 (b.toNat / 2)) (hua : U0 t0 a) (hub : U0 t0 b)
    (hv : a.toNat / 2 ≠ b.toNat / 2) (himp : Implied Φ [a, b]) :
    SwRS Φ S t0 N (addBinary t a b) ∧ (addBinary t a b).inconsistent = t.inconsistent ∧
      (addBinary t a b).arena = t.arena ∧
      (t.inconsistent = false →
        ∀ x y, DBin (addBinary t a b) x y ↔ DBin t x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
  have e := seqv_addBinary_eq t a b
  have ei : (addBinary t a b).inconsistent = t.inconsistent := by rw [e]
  have el : (addBinary t a b).level = t.level := by rw [e]
  have ea : (addBinary t a b).arena = t.arena := by rw [e]
  cases hi : t.inconsistent
  · obtain ⟨R, hD⟩ := (h.2 hi).addBinaryEqv p0 c0 hpa hpb hua hub hv himp
    exact ⟨R.rs, ei.trans hi, ea, fun _ => hD⟩
  · refine ⟨⟨fun _ => ⟨(h.1 hi).1, el.trans (h.1 hi).2⟩, fun hc => ?_⟩, ei.trans hi, ea,
      fun hc => absurd hc (by simp)⟩
    rw [ei, hi] at hc; cases hc

/-! ### The cores -/

/-- The negation of a literal unassigned at the start of the round is unassigned. -/
theorem seqv_U0_not {t0 : Solver} (c0 : t0.Core) {x : Lit} (h : U0 t0 x) : U0 t0 (NOT x) :=
  ⟨fun h1 => h.2 (by have := (c0.valCons (NOT x)).1.mp h1; rwa [NOT_NOT] at this),
   fun h1 => h.1 ((c0.valCons x).1.mpr h1)⟩

theorem seqv_core0 (sw : Sweeper) : sw.core 0 = sw.core0 := rfl

theorem seqv_setCore_reprs (sw : Sweeper) (i : Nat) (c : Array Lit) : (sw.setCore i c).reprs = sw.reprs := by
  unfold Sweeper.setCore; split <;> rfl

theorem seqv_addCore_reprs (s : Solver) (sw : Sweeper) (i : Nat) : (addCore s sw i).2.reprs = sw.reprs := by
  unfold addCore; dsimp only
  split
  · rfl
  · split <;> exact seqv_setCore_reprs _ _ _

theorem seqv_clearCore_reprs (s : Solver) (sw : Sweeper) (i : Nat) : (clearCore s sw i).reprs = sw.reprs := by
  unfold clearCore; split
  · rfl
  · exact seqv_setCore_reprs _ _ _

/-- `clear_core` keeps the other core. -/
theorem seqv_clearCore_core (s : Solver) (sw : Sweeper) (i j : Nat) (hj : (j == 0) = !(i == 0)) :
    (clearCore s sw i).core j = sw.core j := by
  unfold clearCore; split
  · rfl
  · exact setCore_core_other sw i #[] j hj

/-- `clear_core` empties the core on a consistent solver. -/
theorem seqv_clearCore_self (s : Solver) (sw : Sweeper) (i : Nat) (hs : s.inconsistent = false) :
    (clearCore s sw i).core i = #[] := by
  unfold clearCore; rw [ite_eq_right (by rw [hs]; decide)]; exact setCore_core_eq sw i #[]

/-- `add_core` keeps the round invariant, the other core, the arena and the binary clauses, and it
  returns a consistent solver only on a consistent solver. -/
theorem seqv_addCore {S : Solver → Prop} {t0 : Solver} {N : Lit → Prop} (s : Solver) (sw : Sweeper) (i : Nat)
    (hs : SwRS Φ S t0 N s) (hc : CoreOK Φ (PV t0) (sw.core i)) :
    SwRS Φ S t0 N (addCore s sw i).1 ∧ (∀ j, (j == 0) = !(i == 0) → (addCore s sw i).2.core j = sw.core j) ∧
      (addCore s sw i).1.arena = s.arena ∧ (∀ x y, DBin (addCore s sw i).1 x y ↔ DBin s x y) ∧
      ((addCore s sw i).1.inconsistent = false → s.inconsistent = false) := by
  obtain ⟨A1, -, A3, -, A5, A6, A7⟩ := addCore_rs s sw i hs hc
  refine ⟨A1, A3, A6, fun x y => by unfold DBin watchesOf; rw [A5], fun hc => ?_⟩
  cases hi : s.inconsistent
  · rfl
  · rw [A7 hi, hi] at hc; cases hc

/-- The cores and the binary clauses of an equivalence (`sweepEquivalenceCores`): the round
  invariant holds and the arena is kept; in the consistent case both cores are empty and both
  binary clauses are watched in both directions. -/
theorem sweepEquivalenceCores_rs {S : Solver → Prop} {t0 s : Solver} {sw : Sweeper}
    (hri : SwRI Φ S t0 (NR sw) s) (p0 : t0.propagate = t0.trailL.length) (c0 : t0.Core)
    (lit other : Lit) (hv : lit.toNat / 2 ≠ other.toNat / 2)
    (hpl : PV t0 (lit.toNat / 2)) (hpo : PV t0 (other.toNat / 2)) (hul : U0 t0 lit) (huo : U0 t0 other)
    (h1 : Implied Φ [lit, NOT other]) (h2 : Implied Φ [NOT lit, other])
    (hc0 : CoreOK Φ (PV t0) sw.core0) (hc1 : CoreOK Φ (PV t0) sw.core1) :
    SwRS Φ S t0 (NR sw) (sweepEquivalenceCores s sw lit other).1 ∧
      (sweepEquivalenceCores s sw lit other).1.refsL = s.refsL ∧
      ((sweepEquivalenceCores s sw lit other).1.inconsistent = false →
        (sweepEquivalenceCores s sw lit other).2.core0 = #[] ∧ (sweepEquivalenceCores s sw lit other).2.core1 = #[] ∧
        DBin (sweepEquivalenceCores s sw lit other).1 lit (NOT other) ∧
        DBin (sweepEquivalenceCores s sw lit other).1 (NOT other) lit ∧
        DBin (sweepEquivalenceCores s sw lit other).1 (NOT lit) other ∧
        DBin (sweepEquivalenceCores s sw lit other).1 other (NOT lit)) := by
  have hpo' : PV t0 ((NOT other).toNat / 2) := by rw [ss_var_NOT]; exact hpo
  have hpl' : PV t0 ((NOT lit).toNat / 2) := by rw [ss_var_NOT]; exact hpl
  have huo' := seqv_U0_not c0 huo
  have hul' := seqv_U0_not c0 hul
  have hv1 : lit.toNat / 2 ≠ (NOT other).toNat / 2 := by rw [ss_var_NOT]; exact hv
  have hv2 : (NOT lit).toNat / 2 ≠ other.toNat / 2 := by rw [ss_var_NOT]; exact hv
  unfold sweepEquivalenceCores
  dsimp only
  have hri1 : SwRI Φ S t0 (NR sw) s.incSweepEquivalences := hri.stats _
  have er1 : s.incSweepEquivalences.arena = s.arena := rfl
  obtain ⟨A1, A2, A3, -, A5⟩ := seqv_addCore s.incSweepEquivalences sw 0 hri1.rs hc0
  generalize addCore s.incSweepEquivalences sw 0 = r0 at A1 A2 A3 A5
  obtain ⟨B1, B2, B3, B4⟩ := A1.addBinaryEqv p0 c0 hpl hpo' hul huo' hv1 h1
  generalize addBinary r0.1 lit (NOT other) = s2 at B1 B2 B3 B4
  have C1 : (clearCore s2 r0.2 0).core 1 = sw.core 1 :=
    (seqv_clearCore_core s2 r0.2 0 1 rfl).trans (A2 1 rfl)
  have C2 : s2.inconsistent = false → (clearCore s2 r0.2 0).core0 = #[] :=
    fun hc => seqv_clearCore_self s2 r0.2 0 hc
  generalize clearCore s2 r0.2 0 = sw2 at C1 C2
  obtain ⟨D1, D2, D3, D4, D5⟩ := seqv_addCore s2 sw2 1 B1 (by rw [C1]; exact hc1)
  generalize addCore s2 sw2 1 = r1 at D1 D2 D3 D4 D5
  obtain ⟨E1, E2, E3, E4⟩ := D1.addBinaryEqv p0 c0 hpl' hpo hul' huo hv2 h2
  generalize addBinary r1.1 (NOT lit) other = s3 at E1 E2 E3 E4
  refine ⟨E1, ?_, fun hc => ?_⟩
  · unfold refsL; rw [E3, D3, B3, A3, er1]
  · have hc1 : r1.1.inconsistent = false := E2 ▸ hc
    have hc2 : s2.inconsistent = false := D5 hc1
    have hc0 : r0.1.inconsistent = false := B2 ▸ hc2
    have dbE := E4 hc1
    have dbB := B4 hc0
    refine ⟨?_, seqv_clearCore_self s3 r1.2 1 hc, (dbE _ _).mpr (Or.inl ((D4 _ _).mpr
      ((dbB _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))))), (dbE _ _).mpr (Or.inl ((D4 _ _).mpr
      ((dbB _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))))), (dbE _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      (dbE _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    rw [← seqv_core0, seqv_clearCore_core s3 r1.2 1 0 rfl, D2 0 rfl]
    exact C2 hc2

/-- The cores and binary clauses of an equivalence keep the representatives. -/
theorem sweepEquivalenceCores_reprs (s : Solver) (sw : Sweeper) (lit other : Lit) :
    (sweepEquivalenceCores s sw lit other).2.reprs = sw.reprs := by
  unfold sweepEquivalenceCores; dsimp only
  rw [seqv_clearCore_reprs, seqv_addCore_reprs, seqv_clearCore_reprs, seqv_addCore_reprs]

/-! ### The representative and the substitution -/

theorem seqv_scheduleInner (s : Solver) (sw : Sweeper) (idx : UInt32) :
    (scheduleInner s sw idx).reprs = sw.reprs ∧ (scheduleInner s sw idx).core0 = sw.core0 ∧
      (scheduleInner s sw idx).core1 = sw.core1 := by
  unfold scheduleInner
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl⟩

/-- `sweep_remove` and `schedule_inner` keep the representatives and the cores. -/
theorem seqv_sched_remove (u : Solver) (sw : Sweeper) (x : Lit) (i : UInt32) :
    NR (scheduleInner u (sweepRemove sw x) i) = NR sw ∧ (scheduleInner u (sweepRemove sw x) i).core0 = sw.core0 ∧
      (scheduleInner u (sweepRemove sw x) i).core1 = sw.core1 := by
  obtain ⟨e1, e2, e3⟩ := seqv_scheduleInner u (sweepRemove sw x) i
  refine ⟨?_, e2, e3⟩
  funext l; unfold NR; rw [e1]; rfl

/-- `substitute_connected_clauses` returns at once on an inconsistent solver. -/
theorem seqv_subst_incons {s : Solver} (h : s.inconsistent = true) (lit repr : Lit) :
    substituteConnectedClauses s lit repr = s := by
  unfold substituteConnectedClauses; rw [ite_eq_left h]

/-- The round invariant after a step with the solver invariants of the new state that keeps the
  propagation position and the variables, extends the trail, only makes literals of the trail true,
  and keeps the never-activated variables. -/
theorem SwRI.ofSubstEqv {S : Solver → Prop} {t0 : Solver} {N N' : Lit → Prop} {t u : Solver}
    (h : SwRI Φ S t0 N t)
    (hD : DI Φ S u.propagate true u false) (hE : EnvOK u) (hnv : NV u) (hm : ∀ j, u.marks.get! j = 0)
    (hst : Stale u N') (hu : Uniq u N') (hp : u.propagate = t.propagate) (htr : ∃ L, u.trailL = t.trailL ++ L)
    (hns : NSame t.flags t.asg u.flags u.asg t.vars.toNat) (hv : u.vars = t.vars)
    (htn : ∀ x, u.IsTrue x → t.IsTrue x ∨ x ∈ u.trailL) (htm : ∀ x, t.IsTrue x → u.IsTrue x) :
    SwRI Φ S t0 N' u where
  di := hD
  env := hE
  nv := hnv
  marks := hm
  stale := hst
  uniq := hu
  prop := hp.trans h.prop
  trail := by
    obtain ⟨L, hL⟩ := htr; obtain ⟨L0, hL0⟩ := h.trail
    exact ⟨L0 ++ L, by rw [hL, hL0, List.append_assoc]⟩
  tnew := fun x hx => by
    rcases htn x hx with h1 | h1
    · rcases h.tnew x h1 with h2 | h2
      · exact Or.inl h2
      · obtain ⟨L, hL⟩ := htr; exact Or.inr (by rw [hL]; exact List.mem_append_left _ h2)
    · exact Or.inr h1
  tmono := fun x hx => htm x (h.tmono x hx)
  nsame := h.nsame.trans (by rw [← h.vars]; exact hns)
  vars := hv.trans h.vars

/-- The representative `smaller` of `larger` and the substitution of `larger` and its negation
  (`sweepEquivalenceRepr`): the round invariant holds with `larger` and `NOT larger` as new
  non-representative literals; the inconsistency, the cores and the arena clauses are kept. -/
theorem sweepEquivalenceRepr_rs {S : Solver → Prop} {t0 s : Solver} {sw : Sweeper} (smaller larger : Lit)
    (hlt : smaller.toNat / 2 < larger.toNat / 2) (hrs : SwRS Φ S t0 (NR sw) s)
    (hdb : s.inconsistent = false → DBin s larger (NOT smaller) ∧ DBin s (NOT larger) smaller)
    (hs : ¬ NR sw smaller) (hl : ¬ NR sw larger) (hnl : ¬ NR sw (NOT larger)) (hns : ¬ NR sw (NOT smaller))
    (hsz : larger.toNat < sw.reprs.1.size) (hsz' : (NOT larger).toNat < sw.reprs.1.size) :
    SwRS Φ S t0 (NR (sweepEquivalenceRepr s sw smaller larger hlt).2) (sweepEquivalenceRepr s sw smaller larger hlt).1 ∧
      (sweepEquivalenceRepr s sw smaller larger hlt).1.inconsistent = s.inconsistent ∧
      (sweepEquivalenceRepr s sw smaller larger hlt).2.core0 = sw.core0 ∧
      (sweepEquivalenceRepr s sw smaller larger hlt).2.core1 = sw.core1 ∧
      (sweepEquivalenceRepr s sw smaller larger hlt).1.refsL = s.refsL := by
  have hv : larger.toNat / 2 ≠ smaller.toNat / 2 := by omega
  obtain ⟨hne1, hne2⟩ := ss_ne_of_var hv
  have hNR : ∀ (sw' : Sweeper),
      sw'.reprs.1 = (sw.reprs.1.set! larger.toNat smaller).set! (NOT larger).toNat (NOT smaller) →
      ∀ l, ((NR sw l ∨ l = larger) ∨ l = NOT larger) → NR sw' l := by
    intro sw' e l hl
    unfold NR; rw [e, Sweep.get!_set!, Sweep.get!_set!]
    by_cases e1 : l = NOT larger
    · subst e1
      rw [ite_eq_left ⟨rfl, by rw [Array.size_set!]; exact hsz'⟩]
      intro e2
      have := congrArg (fun x : Lit => x.toNat / 2) e2
      simp only [ss_var_NOT] at this
      exact hv this.symm
    · have e1' : (NOT larger).toNat ≠ l.toNat := fun e => e1 (UInt32.toNat_inj.mp e).symm
      rw [ite_eq_right (fun h => e1' h.1)]
      by_cases e2 : l = larger
      · subst e2; rw [ite_eq_left ⟨rfl, hsz⟩]; exact fun e => hne1 e.symm
      · have e2' : larger.toNat ≠ l.toNat := fun e => e2 (UInt32.toNat_inj.mp e).symm
        rw [ite_eq_right (fun h => e2' h.1)]
        rcases hl with (hl | hl) | hl
        · exact hl
        · exact absurd hl e2
        · exact absurd hl e1
  unfold sweepEquivalenceRepr
  dsimp only
  rw [(seqv_sched_remove _ _ _ _).1, (seqv_sched_remove _ _ _ _).2.1, (seqv_sched_remove _ _ _ _).2.2]
  cases hi : s.inconsistent
  · obtain ⟨hb1, hb2⟩ := hdb hi
    have R := hrs.2 hi
    obtain ⟨-, ⟨D1, E1, V1, M1, St1, U1, P1, B1⟩, p1, tr1, ns1, v1, -, -, tn1, tm1, rf1⟩ :=
      substituteConnectedClauses_spec (Φ := Φ) (S := S) (N := NR sw) larger smaller R.di R.env R.nv R.marks
        R.stale R.uniq hl hs hv hb1 hb2
    generalize substituteConnectedClauses s larger smaller = u1 at D1 E1 V1 M1 St1 U1 P1 B1 p1 tr1 ns1 v1 tn1 tm1 rf1
    have R1 : SwRI Φ S t0 (fun l => NR sw l ∨ l = larger) u1 :=
      R.ofSubstEqv D1 E1 V1 M1 St1 U1 p1 tr1 ns1 v1 tn1 tm1
    have hN1 : ¬ (NR sw (NOT larger) ∨ NOT larger = larger) := fun h => h.elim hnl (NOT_ne larger)
    have hN1r : ¬ (NR sw (NOT smaller) ∨ NOT smaller = larger) := fun h => h.elim hns (fun e => hne2 e.symm)
    have hv' : (NOT larger).toNat / 2 ≠ (NOT smaller).toNat / 2 := by rw [ss_var_NOT, ss_var_NOT]; exact hv
    have hb1' : DBin u1 (NOT larger) (NOT (NOT smaller)) := by
      rw [NOT_NOT]; exact P1 _ _ (NOT_ne larger) (fun e => hne1 e.symm) hb2
    have hb2' : DBin u1 (NOT (NOT larger)) (NOT smaller) := by rw [NOT_NOT]; exact B1
    obtain ⟨i2, ⟨D2, E2, V2, M2, St2, U2, -, -⟩, p2, tr2, ns2, v2, -, -, tn2, tm2, rf2⟩ :=
      substituteConnectedClauses_spec (Φ := Φ) (S := S) (N := fun l => NR sw l ∨ l = larger) (NOT larger)
        (NOT smaller) R1.di R1.env R1.nv R1.marks R1.stale R1.uniq hN1 hN1r hv' hb1' hb2'
    have R2 : SwRI Φ S t0 (fun l => (NR sw l ∨ l = larger) ∨ l = NOT larger)
        (substituteConnectedClauses u1 (NOT larger) (NOT smaller)) :=
      R1.ofSubstEqv D2 E2 V2 M2 St2 U2 p2 tr2 ns2 v2 tn2 tm2
    exact ⟨R2.rs.mono (hNR _ rfl), i2, rfl, rfl, rf2.trans rf1⟩
  · rw [seqv_subst_incons hi, seqv_subst_incons hi]
    refine ⟨⟨hrs.1, fun hc => ?_⟩, hi, rfl, rfl, rfl⟩
    rw [hi] at hc; cases hc

/-- The literals of an equivalence and their negations are representatives with an entry in the
  representatives. -/
theorem seqv_root {t0 : Solver} {sw : Sweeper} (rsz : sw.reprs.1.size = 2 * t0.vars.toNat) {x : Lit}
    (h : EqLit t0 sw x) :
    ¬ NR sw x ∧ ¬ NR sw (NOT x) ∧ x.toNat < sw.reprs.1.size ∧ (NOT x).toNat < sw.reprs.1.size := by
  have h1 : x.toNat < sw.reprs.1.size := by have := h.pv.1; omega
  have h2 : (NOT x).toNat < sw.reprs.1.size := by have := h.pv.1; have := ss_var_NOT x; omega
  refine ⟨fun e => e h.root, fun e => e ?_, h1, h2⟩
  show sw.reprs.1[(x ^^^ 1).toNat]! = x ^^^ 1
  rw [Kitten.toNat_xor_one, sw.reprs.2.2.2 x.toNat h1, h.root]

/-- The end of `sweep_equivalence_candidates` (sweep.c) after both implications were proven. -/
theorem sweepEquivalence_rs {S : Solver → Prop} {t0 s : Solver} {sw : Sweeper}
    (hri : SwRI Φ S t0 (NR sw) s) (p0 : t0.propagate = t0.trailL.length) (c0 : t0.Core)
    (rsz : sw.reprs.1.size = 2 * t0.vars.toNat)
    (lit other : Lit) (hv : lit.toNat / 2 ≠ other.toNat / 2) (hl : EqLit t0 sw lit) (ho : EqLit t0 sw other)
    (h1 : Implied Φ [lit, NOT other]) (h2 : Implied Φ [NOT lit, other])
    (hc0 : CoreOK Φ (PV t0) sw.core0) (hc1 : CoreOK Φ (PV t0) sw.core1) :
    SwRS Φ S t0 (NR (sweepEquivalence s sw lit other hv).2) (sweepEquivalence s sw lit other hv).1 ∧
      ((sweepEquivalence s sw lit other hv).1.inconsistent = false →
        (sweepEquivalence s sw lit other hv).2.core0 = #[] ∧ (sweepEquivalence s sw lit other hv).2.core1 = #[]) ∧
      (sweepEquivalence s sw lit other hv).1.refsL = s.refsL := by
  obtain ⟨C1, C2, C3⟩ := sweepEquivalenceCores_rs hri p0 c0 lit other hv hl.pv ho.pv hl.u0 ho.u0 h1 h2 hc0 hc1
  have C4 := sweepEquivalenceCores_reprs s sw lit other
  obtain ⟨l1, l2, l3, l4⟩ := seqv_root rsz hl
  obtain ⟨o1, o2, o3, o4⟩ := seqv_root rsz ho
  unfold sweepEquivalence
  generalize sweepEquivalenceCores s sw lit other = r at C1 C2 C3 C4
  have eNR : NR r.2 = NR sw := by funext l; unfold NR; rw [C4]
  have eSz : r.2.reprs.1.size = sw.reprs.1.size := by rw [C4]
  rw [← eNR] at C1 l1 l2 o1 o2
  rw [← eSz] at l3 l4 o3 o4
  dsimp only
  split
  · obtain ⟨R1, R2, R3, R4, R5⟩ := sweepEquivalenceRepr_rs lit other _ C1
      (fun hc => ⟨(C3 hc).2.2.2.2.2, (C3 hc).2.2.2.1⟩) l1 o1 o2 l2 o3 o4
    exact ⟨R1, fun hc => ⟨R3.trans (C3 (R2 ▸ hc)).1, R4.trans (C3 (R2 ▸ hc)).2.1⟩, R5.trans C2⟩
  · obtain ⟨R1, R2, R3, R4, R5⟩ := sweepEquivalenceRepr_rs other lit _ C1
      (fun hc => ⟨(C3 hc).2.2.1, (C3 hc).2.2.2.2.1⟩) o1 l1 l2 o2 l3 l4
    exact ⟨R1, fun hc => ⟨R3.trans (C3 (R2 ▸ hc)).1, R4.trans (C3 (R2 ▸ hc)).2.1⟩, R5.trans C2⟩

end Solver
end LeanKissat
