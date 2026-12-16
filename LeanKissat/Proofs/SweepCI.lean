import LeanKissat.Proofs.SweepCore
import LeanKissat.Proofs.KittenSweepSem
import LeanKissat.Proofs.SweepSched

/-!
# The invariant of the candidates of a round of `kissat_sweep`

Along `sweep_variable` after the environment, `CI Φ S t0 s sw k` holds for the solver `s`, the
sweeper `sw` and the kitten `k` of a round that started at `t0`:

* the solver invariant of the round (`SwRS`), where the non-representative literals of the sweeper
  (`NR sw`) may keep stale large watches;
* the kitten invariant (`KSS`) for the variables of `t0` that are active or assigned (`PV t0`);
* the cores are empty (they are filled and cleared within one step);
* the backbone and the partition candidates have `PV` variables, and the partition candidates
  are unassigned at the start of the round (`U0`) and representatives (`PartRoots`);
* the representatives have one entry for each literal of `t0`;
* the clauses of the environment are clauses of the arena;
* the start of the round is propagated, and its assignment is consistent.
-/

namespace LeanKissat
namespace Solver

open Kitten Sweep

variable {Φ : (Nat → Bool) → Prop}

/-- The literals that are not their own representative in the sweeper. -/
def NR (sw : Sweeper) (l : Lit) : Prop := sw.reprs.1[l.toNat]! ≠ l

/-- `x` is unassigned at `t0`. -/
def U0 (t0 : Solver) (x : Lit) : Prop := ¬ t0.IsTrue x ∧ ¬ t0.IsFalse x

/-- The invariant of the candidates of a round starting at `t0`. -/
structure CI (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (t0 : Solver) (s : Solver) (sw : Sweeper)
    (k : SKit) : Prop where
  rs : SwRS Φ S t0 (NR sw) s
  ks : KSS Φ (PV t0) k.1
  core : s.inconsistent = false → sw.core0 = #[] ∧ sw.core1 = #[]
  bb : ∀ x ∈ sw.backbone.toList, PV t0 (x.toNat / 2)
  part : ∀ x ∈ sw.partition.toList, x ≠ INVALID_LIT → PV t0 (x.toNat / 2) ∧ U0 t0 x
  roots : PartRoots sw
  rsz : sw.reprs.1.size = 2 * t0.vars.toNat
  refs : s.inconsistent = false → ∀ r ∈ sw.refs.toList, r ∈ s.refsL
  p0 : t0.propagate = t0.trailL.length
  c0 : t0.Core

/-- Losing representatives only adds non-representative literals. -/
theorem NR_mono {sw sw' : Sweeper} (h : ∀ x : UInt32, sw'.reprs.1[x.toNat]! = x → sw.reprs.1[x.toNat]! = x) :
    ∀ l, NR sw l → NR sw' l := fun l hl e => hl (h l e)

section Frames

variable {S : Solver → Prop} {t0 : Solver}

/-- A new sweeper that only lost representatives and candidates, with the same environment
  clauses and cores. -/
theorem CI.frameSw {s : Solver} {sw : Sweeper} {k : SKit} (h : CI Φ S t0 s sw k) (sw' : Sweeper)
    (hr : ∀ x : UInt32, sw'.reprs.1[x.toNat]! = x → sw.reprs.1[x.toNat]! = x)
    (hsz : sw'.reprs.1.size = sw.reprs.1.size)
    (hrefs : sw'.refs = sw.refs) (hc0 : sw'.core0 = sw.core0) (hc1 : sw'.core1 = sw.core1)
    (hbb : ∀ x ∈ sw'.backbone.toList, x ∈ sw.backbone.toList)
    (hpart : ∀ x ∈ sw'.partition.toList, x ≠ INVALID_LIT → x ∈ sw.partition.toList)
    (hroots : PartRoots sw') : CI Φ S t0 s sw' k where
  rs := h.rs.mono (NR_mono hr)
  ks := h.ks
  core := fun hc => by rw [hc0, hc1]; exact h.core hc
  bb := fun x hx => h.bb x (hbb x hx)
  part := fun x hx hn => h.part x (hpart x hx hn) hn
  roots := hroots
  rsz := by rw [hsz]; exact h.rsz
  refs := fun hc => by rw [hrefs]; exact h.refs hc
  p0 := h.p0
  c0 := h.c0

/-- A new kitten with the kitten invariant. -/
theorem CI.frameK {s : Solver} {sw : Sweeper} {k : SKit} (h : CI Φ S t0 s sw k) (k' : SKit)
    (hk : KSS Φ (PV t0) k'.1) : CI Φ S t0 s sw k' :=
  { h with ks := hk }

/-- A statistics update of the solver. -/
theorem CI.stats {s : Solver} {sw : Sweeper} {k : SKit} (h : CI Φ S t0 s sw k) (st : Counters) :
    CI Φ S t0 { s with stats := st } sw k :=
  { h with
    rs := ⟨fun e => h.rs.1 e, fun e => (h.rs.2 e).stats st⟩
    core := fun e => h.core e
    refs := fun e => h.refs e }

/-- The candidates of the partition are not false when the binary clauses of an equivalence are
  added: they were unassigned at the start of the round, which is propagated. -/
theorem SwRI.nfa {N : Lit → Prop} {t : Solver} (h : SwRI Φ S t0 N t) (p0 : t0.propagate = t0.trailL.length)
    (c0 : t0.Core) {x : Lit} (hu : U0 t0 x) : ∀ k, ¬ t.PropFalseAt t.propagate x k := by
  intro k ⟨hf, hor⟩
  have hc := h.di.core
  have hT : t.IsTrue (NOT x) := (hc.valCons (NOT x)).1.mpr (by rw [NOT_NOT]; exact hf)
  have hF0 : t0.IsTrue (NOT x) → False := fun h0 =>
    hu.2 (by have := (c0.valCons (NOT x)).1.mp h0; rwa [NOT_NOT] at this)
  rcases hor with ⟨p, hp, hpP, -⟩ | ⟨hn, -, -⟩
  · obtain ⟨L, hL⟩ := h.trail
    rw [hL] at hp
    rw [h.prop, p0] at hpP
    rw [List.getElem?_append_left hpP] at hp
    exact hF0 (c0.trailTrue _ (List.mem_of_getElem? hp))
  · rcases h.tnew _ hT with h0 | h0
    · exact hF0 h0
    · exact hn h0

/-- The solver at the start of a round has the invariant of the round. -/
theorem SwB.ri {N : Lit → Prop} {t : Solver} (h : SwB Φ S N t) : SwRI Φ S t N t where
  di := h.di
  env := h.env
  nv := h.nv
  marks := h.marks
  stale := h.stale
  uniq := h.uniq
  prop := rfl
  trail := ⟨[], (List.append_nil _).symm⟩
  tnew := fun _ hx => Or.inl hx
  tmono := fun _ hx => hx
  nsame := fun _ _ => rfl
  vars := rfl

end Frames

/-! ### The shape of the sweeper updates -/

theorem sweepRefine_shape (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 10) :
    ∃ bb r part, sweepRefine s sw k hs = { sw with backbone := bb, reprs := r, partition := part } := by
  unfold sweepRefine sweepRefinePartition sweepRefineBackbone
  dsimp only
  split <;> split <;> exact ⟨_, _, _, rfl⟩

theorem flipBackboneRounds_shape (s : Solver) (maxRounds : Nat) : ∀ (n round : Nat), maxRounds - round ≤ n →
    ∀ (sw : Sweeper) (k : SKit) (hs : k.1.status = 10),
    ∃ bb, (flipBackboneRounds s maxRounds round sw k hs).1 = { sw with backbone := bb } := by
  intro n
  induction n with
  | zero =>
    intro round hn sw k hs
    rw [flipBackboneRounds]
    generalize flipBackboneRound sw.backbone 0 0 0 k hs = F
    obtain ⟨bb, q, flipped, k'⟩ := F
    dsimp only
    have hnr : ¬ (flipped != 0 && round + 1 < maxRounds) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · first
          | exact ⟨_, rfl⟩
          | (rw [if_neg hnr]; exact ⟨_, rfl⟩)
  | succ n ih =>
    intro round hn sw k hs
    rw [flipBackboneRounds]
    generalize flipBackboneRound sw.backbone 0 0 0 k hs = F
    obtain ⟨bb, q, flipped, k'⟩ := F
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · split
        · rename_i hr
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
          obtain ⟨bb2, e⟩ := ih (round + 1) (by omega) { sw with backbone := bb.shrink q } k'.1 k'.2
          exact ⟨bb2, e⟩
        · exact ⟨_, rfl⟩

theorem flipBackboneLiterals_shape (s : Solver) (sw : Sweeper) (k : SKit) :
    ∃ bb, (flipBackboneLiterals s sw k).1 = { sw with backbone := bb } := by
  unfold flipBackboneLiterals
  dsimp only
  split
  · exact ⟨sw.backbone, rfl⟩
  · split
    · exact flipBackboneRounds_shape s _ _ 0 (Nat.le_refl _) sw k _
    · exact ⟨sw.backbone, rfl⟩

theorem flipPartitionRounds_shape (s : Solver) (maxRounds : Nat) : ∀ (n round : Nat), maxRounds - round ≤ n →
    ∀ (sw : Sweeper) (k : SKit) (hs : k.1.status = 10),
    ∃ part, (flipPartitionRounds s maxRounds round sw k hs).1 = { sw with partition := part } := by
  intro n
  induction n with
  | zero =>
    intro round hn sw k hs
    rw [flipPartitionRounds]
    generalize flipPartitionRound sw.partition 0 0 0 k hs = F
    obtain ⟨part, q, flipped, k'⟩ := F
    dsimp only
    have hnr : ¬ (flipped != 0 && round + 1 < maxRounds) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · first
          | exact ⟨_, rfl⟩
          | (rw [ite_eq_right hnr]; exact ⟨_, rfl⟩)
  | succ n ih =>
    intro round hn sw k hs
    rw [flipPartitionRounds]
    generalize flipPartitionRound sw.partition 0 0 0 k hs = F
    obtain ⟨part, q, flipped, k'⟩ := F
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · split
        · rename_i hr
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
          obtain ⟨p2, e⟩ := ih (round + 1) (by omega) { sw with partition := part.shrink q } k'.1 k'.2
          exact ⟨p2, e⟩
        · exact ⟨_, rfl⟩

theorem flipPartitionLiterals_shape (s : Solver) (sw : Sweeper) (k : SKit) :
    ∃ part, (flipPartitionLiterals s sw k).1 = { sw with partition := part } := by
  unfold flipPartitionLiterals
  dsimp only
  split
  · exact ⟨sw.partition, rfl⟩
  · split
    · exact flipPartitionRounds_shape s _ _ 0 (Nat.le_refl _) sw k _
    · exact ⟨sw.partition, rfl⟩

/-! ### Sweepers that only lose representatives and candidates -/

/-- The sweeper `sw'` only lost representatives and candidates of `sw`, with the same clauses of
  the environment. -/
structure SwSub (sw sw' : Sweeper) : Prop where
  roots : ∀ x : UInt32, sw'.reprs.1[x.toNat]! = x → sw.reprs.1[x.toNat]! = x
  rsz : sw'.reprs.1.size = sw.reprs.1.size
  refs : sw'.refs = sw.refs
  bb : ∀ x ∈ sw'.backbone.toList, x ∈ sw.backbone.toList
  part : ∀ x ∈ sw'.partition.toList, x ≠ INVALID_LIT → x ∈ sw.partition.toList

theorem SwSub.refl (sw : Sweeper) : SwSub sw sw :=
  ⟨fun _ h => h, rfl, rfl, fun _ h => h, fun _ h _ => h⟩

theorem SwSub.trans {a b c : Sweeper} (h1 : SwSub a b) (h2 : SwSub b c) : SwSub a c :=
  ⟨fun x h => h1.roots x (h2.roots x h), h2.rsz.trans h1.rsz, h2.refs.trans h1.refs,
    fun x h => h1.bb x (h2.bb x h), fun x h hn => h1.part x (h2.part x h hn) hn⟩

/-- A step of a round only loses representatives and candidates. -/
theorem SwSub.of_step {sw sw' : Sweeper} (h : SwStep sw sw') : SwSub sw sw' :=
  ⟨h.roots.2, h.roots.1, h.refs, h.bsub, h.psub⟩

section Frames2

variable {S : Solver → Prop} {t0 : Solver}

/-- The invariant of the candidates for a new state: the sweeper only lost representatives and
  candidates, and the solver, kitten, cores and environment clauses have their parts. -/
theorem CI.of_sub {s s' : Solver} {sw sw' : Sweeper} {k k' : SKit} (h : CI Φ S t0 s sw k)
    (hsub : SwSub sw sw') (hroots : PartRoots sw') (hrs : SwRS Φ S t0 (NR sw') s')
    (hks : KSS Φ (PV t0) k'.1) (hcore : s'.inconsistent = false → sw'.core0 = #[] ∧ sw'.core1 = #[])
    (hrefs : s'.inconsistent = false → ∀ r ∈ sw'.refs.toList, r ∈ s'.refsL) : CI Φ S t0 s' sw' k' where
  rs := hrs
  ks := hks
  core := hcore
  bb := fun x hx => h.bb x (hsub.bb x hx)
  part := fun x hx hn => h.part x (hsub.part x hx hn) hn
  roots := hroots
  rsz := by rw [hsub.rsz]; exact h.rsz
  refs := hrefs
  p0 := h.p0
  c0 := h.c0

/-- The environment clauses stay clauses of the arena when the arena keeps its clauses. -/
theorem CI.refs_of {s s' : Solver} {sw sw' : Sweeper} {k : SKit} (h : CI Φ S t0 s sw k)
    (hc : s.inconsistent = false) (hsub : SwSub sw sw') (hR : ∀ r ∈ s.refsL, r ∈ s'.refsL) :
    ∀ r ∈ sw'.refs.toList, r ∈ s'.refsL := fun r hr => hR r (h.refs hc r (by rw [← hsub.refs]; exact hr))

end Frames2

/-! ### The sweeper parts of refining and flipping -/

theorem sweepRefine_sw (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 10) :
    SwSub sw (sweepRefine s sw k hs) ∧ (PartRoots sw → PartRoots (sweepRefine s sw k hs)) ∧
      (sweepRefine s sw k hs).core0 = sw.core0 ∧ (sweepRefine s sw k hs).core1 = sw.core1 := by
  obtain ⟨st, hp⟩ := sweepRefine_step s sw k hs
  obtain ⟨bb, r, part, e⟩ := sweepRefine_shape s sw k hs
  exact ⟨SwSub.of_step st, hp, by rw [e], by rw [e]⟩

theorem flipBackboneLiterals_sw (s : Solver) (sw : Sweeper) (k : SKit) :
    SwSub sw (flipBackboneLiterals s sw k).1 ∧ (PartRoots sw → PartRoots (flipBackboneLiterals s sw k).1) ∧
      (flipBackboneLiterals s sw k).1.core0 = sw.core0 ∧ (flipBackboneLiterals s sw k).1.core1 = sw.core1 := by
  obtain ⟨st, hp⟩ := flipBackboneLiterals_step s sw k
  obtain ⟨bb, e⟩ := flipBackboneLiterals_shape s sw k
  exact ⟨SwSub.of_step st, hp, by rw [e], by rw [e]⟩

theorem flipPartitionLiterals_sw (s : Solver) (sw : Sweeper) (k : SKit) :
    SwSub sw (flipPartitionLiterals s sw k).1 ∧ (PartRoots sw → PartRoots (flipPartitionLiterals s sw k).1) ∧
      (flipPartitionLiterals s sw k).1.core0 = sw.core0 ∧ (flipPartitionLiterals s sw k).1.core1 = sw.core1 := by
  obtain ⟨st, hp⟩ := flipPartitionLiterals_step s sw k
  obtain ⟨part, e⟩ := flipPartitionLiterals_shape s sw k
  exact ⟨SwSub.of_step st, hp, by rw [e], by rw [e]⟩

/-- The sweeper part of `sweep_equivalence_candidates`: representatives and candidates are only
  lost, and the partition keeps only representatives. -/
theorem sweepEquivalenceCandidates_sw (s : Solver) (sw : Sweeper) (k : SKit) (lit other : Lit)
    (hl : Kitten.ExtLitOK lit) (hl' : Kitten.ExtLitOK (NOT lit)) (ho : Kitten.ExtLitOK other)
    (ho' : Kitten.ExtLitOK (NOT other)) (hv : lit.toNat / 2 ≠ other.toNat / 2)
    (hpo : PartOK sw.partition) (h3 : sw.partition.size > 2)
    (hlit : lit = sw.partition[sw.partition.size - 3]!) (hother : other = sw.partition[sw.partition.size - 2]!)
    (hp : PartRoots sw) :
    SwSub sw (sweepEquivalenceCandidates s sw k lit other hl hl' ho ho' hv).2.2.1 ∧
      PartRoots (sweepEquivalenceCandidates s sw k lit other hl hl' ho ho' hv).2.2.1 := by
  have h := sweepEquivalenceCandidates_step s sw k lit other hl hl' ho ho' hv hpo h3 hlit hother hp
  exact ⟨SwSub.of_step h.1, h.2.1⟩

end Solver
end LeanKissat
