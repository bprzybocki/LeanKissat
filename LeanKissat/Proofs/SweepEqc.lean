import LeanKissat.Proofs.SweepEqv

/-!
# The partition of `sweep_variable`

`sweep_equivalence_candidates` keeps the invariant of the candidates (`CI`): an unsatisfiable answer
under the assumptions `¬lit, other` implies `lit ∨ ¬other`, under `lit, ¬other` it implies
`¬lit ∨ other` (`sweepSolve2_unsat`), and the cores saved on the way are implied
(`saveCore_coreL`). The partition loop keeps `CI` (`sweepPartitionLoop_ci`).
-/

namespace LeanKissat
namespace Solver

open Kitten Sweep

variable {Φ : (Nat → Bool) → Prop}

/-! ### Helpers -/

/-- `sweepSolve2` only counts the call in the solver (`INC (sweep_solved)`). -/
theorem sweepSolve2_solver_eq (s : Solver) (k : SKit) (a b : Lit) (ha : Kitten.ExtLitOK a)
    (hb : Kitten.ExtLitOK b) :
    (sweepSolve2 s k a b ha hb).s = { s with stats := s.stats.add Counters.idx_sweep_solved 1 } := rfl

/-- `save_core` into `sweeper->core[0]` only changes that core. -/
theorem saveCore_zero_eq (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 20) :
    ∃ C, (saveCore s sw k hs 0).1 = { sw with core0 := C } := ⟨_, rfl⟩

/-- `save_core` into `sweeper->core[1]` only changes that core. -/
theorem saveCore_one_eq (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 20) :
    ∃ C, (saveCore s sw k hs 1).1 = { sw with core1 := C } := ⟨_, rfl⟩

section SecHelpers

variable {S : Solver → Prop} {t0 : Solver}

/-- The invariant of the candidates after the two assumptions and the call of kitten. -/
theorem CI.solve2 {s : Solver} {sw : Sweeper} {k : SKit} (h : CI Φ S t0 s sw k)
    (a b : Lit) (ha : Kitten.ExtLitOK a) (hb : Kitten.ExtLitOK b) (hpa : PV t0 (a.toNat / 2))
    (hpb : PV t0 (b.toNat / 2)) :
    CI Φ S t0 (sweepSolve2 s k a b ha hb).s sw (sweepSolve2 s k a b ha hb).k := by
  rw [sweepSolve2_solver_eq]
  exact (h.stats _).frameK _ (sweepSolve2_ksw s k a b ha hb h.ks hpa hpb)

/-- The parts of `CI` for a result `R` of `sweep_equivalence_candidates` (or of its tails) from
  the sweeper `sw0`: the kitten invariant, the environment clauses of `sw0` in the arena, empty
  cores, and the solver invariant with the non-representative literals of `sw0` or of the new
  sweeper. -/
def SecCI (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (t0 : Solver) (sw0 : Sweeper)
    (R : Bool × Solver × Sweeper × SKit) : Prop :=
  KSS Φ (PV t0) R.2.2.2.1 ∧ (∀ r ∈ sw0.refs.toList, r ∈ R.2.1.refsL) ∧
    (R.2.1.inconsistent = false → R.2.2.1.core0 = #[] ∧ R.2.2.1.core1 = #[]) ∧
    (SwRS Φ S t0 (NR sw0) R.2.1 ∨ SwRS Φ S t0 (NR R.2.2.1) R.2.1)

/-- A result keeping a consistent solver and kitten with `CI`, and a sweeper with empty cores. -/
theorem SecCI.of_ci {s : Solver} {sw0 : Sweeper} {k : SKit} (h : CI Φ S t0 s sw0 k)
    (hc : s.inconsistent = false) (b : Bool) (sw' : Sweeper) (h0 : sw'.core0 = #[]) (h1 : sw'.core1 = #[]) :
    SecCI Φ S t0 sw0 (b, s, sw', k) :=
  ⟨h.ks, h.refs hc, fun _ => ⟨h0, h1⟩, Or.inl h.rs⟩

/-- The end of `sweep_equivalence_candidates` after the second call of kitten (`secSolved2`),
  from the sweeper `sw0` with the core 0 saved (`C`). -/
theorem secSolved2_ci {sw0 : Sweeper} (C : Array Lit) (lit other : Lit)
    (hv : lit.toNat / 2 ≠ other.toNat / 2) (r2 : SolveR) (h : CI Φ S t0 r2.s sw0 r2.k)
    (hc : r2.s.inconsistent = false) (hC : CoreL Φ (PV t0) C) (hl : EqLit t0 sw0 lit)
    (ho : EqLit t0 sw0 other) (h1 : Implied Φ [lit, NOT other])
    (h2 : r2.res = 20 → Implied Φ [NOT lit, other]) :
    SecCI Φ S t0 sw0 (secSolved2 { sw0 with core0 := C } lit other hv r2) := by
  have hcore := h.core hc
  unfold secSolved2
  split
  · rename_i hr
    obtain ⟨-, -, -, h1'⟩ := sweepRefine_sw r2.s { sw0 with core0 := C } r2.k (r2.hs.trans hr)
    exact SecCI.of_ci h hc _ _ rfl (h1'.trans hcore.2)
  split
  · exact SecCI.of_ci h hc _ _ rfl hcore.2
  rename_i hr0
  have h20 : r2.res = 20 := Classical.not_not.mp hr0
  dsimp only
  have hk2 := saveCore_ksw r2.s { sw0 with core0 := C } r2.k (r2.hs.trans h20) 1 h.ks
  have hcl := saveCore_coreL r2.s { sw0 with core0 := C } r2.k (r2.hs.trans h20) 1 h.ks
    (by show CoreL Φ (PV t0) sw0.core1; rw [hcore.2]; exact CoreL.empty)
  obtain ⟨C', he⟩ := saveCore_one_eq r2.s { sw0 with core0 := C } r2.k (r2.hs.trans h20)
  generalize saveCore r2.s { sw0 with core0 := C } r2.k (r2.hs.trans h20) 1 = c2 at hk2 hcl he ⊢
  obtain ⟨sw2, k2⟩ := c2
  dsimp only at hk2 hcl he ⊢
  subst he
  have hcl' : CoreL Φ (PV t0) C' := hcl
  have hri : SwRI Φ S t0 (NR { { sw0 with core0 := C } with core1 := C' }) r2.s := h.rs.2 hc
  obtain ⟨hrs, hco, hrf⟩ := sweepEquivalence_rs hri h.p0 h.c0 h.rsz lit other hv
    ⟨hl.pv, hl.u0, hl.root⟩ ⟨ho.pv, ho.u0, ho.root⟩ h1 (h2 h20) hC hcl'
  exact ⟨hk2, by rw [hrf]; exact h.refs hc, hco, Or.inr hrs⟩

/-- `sweep_equivalence_candidates` after the first call of kitten (`secSolved1`). -/
theorem secSolved1_ci {sw0 : Sweeper} (lit other : Lit) (hl0 : Kitten.ExtLitOK lit)
    (ho' : Kitten.ExtLitOK (NOT other)) (hv : lit.toNat / 2 ≠ other.toNat / 2) (r : SolveR)
    (h : CI Φ S t0 r.s sw0 r.k) (hc : r.s.inconsistent = false) (hl : EqLit t0 sw0 lit)
    (ho : EqLit t0 sw0 other) (h1 : r.res = 20 → Implied Φ [lit, NOT other]) :
    SecCI Φ S t0 sw0 (secSolved1 sw0 lit other hl0 ho' hv r) := by
  have hcore := h.core hc
  unfold secSolved1
  split
  · rename_i hr
    obtain ⟨-, -, h0', h1'⟩ := sweepRefine_sw r.s sw0 r.k (r.hs.trans hr)
    exact SecCI.of_ci h hc _ _ (h0'.trans hcore.1) (h1'.trans hcore.2)
  split
  · exact SecCI.of_ci h hc _ _ hcore.1 hcore.2
  rename_i hr0
  have h20 : r.res = 20 := Classical.not_not.mp hr0
  dsimp only
  have hk1 := saveCore_ksw r.s sw0 r.k (r.hs.trans h20) 0 h.ks
  have hcl := saveCore_coreL r.s sw0 r.k (r.hs.trans h20) 0 h.ks
    (by show CoreL Φ (PV t0) sw0.core0; rw [hcore.1]; exact CoreL.empty)
  obtain ⟨C, he⟩ := saveCore_zero_eq r.s sw0 r.k (r.hs.trans h20)
  generalize saveCore r.s sw0 r.k (r.hs.trans h20) 0 = c at hk1 hcl he ⊢
  obtain ⟨sw1, k1⟩ := c
  dsimp only at hk1 hcl he ⊢
  subst he
  have hci : CI Φ S t0 r.s sw0 k1 := h.frameK k1 hk1
  have hci2 := hci.solve2 lit (NOT other) hl0 ho' hl.pv (by rw [ss_var_NOT]; exact ho.pv)
  refine secSolved2_ci C lit other hv _ hci2 (by rw [sweepSolve2_solver_eq]; exact hc) hcl hl ho
    (h1 h20) (fun h20' => ?_)
  have := sweepSolve2_unsat r.s k1 lit (NOT other) hl0 ho' hk1 h20'
  rwa [NOT_NOT] at this

/-- The parts of `CI` for the result of `sweep_equivalence_candidates`. -/
theorem sweepEquivalenceCandidates_sec {s : Solver} {sw : Sweeper} {k : SKit}
    (h : CI Φ S t0 s sw k) (hc : s.inconsistent = false) (lit other : Lit)
    (hl : Kitten.ExtLitOK lit) (hl' : Kitten.ExtLitOK (NOT lit)) (ho : Kitten.ExtLitOK other)
    (ho' : Kitten.ExtLitOK (NOT other)) (hv : lit.toNat / 2 ≠ other.toNat / 2)
    (hle : EqLit t0 sw lit) (hoe : EqLit t0 sw other) :
    SecCI Φ S t0 sw (sweepEquivalenceCandidates s sw k lit other hl hl' ho ho' hv) := by
  have hcore := h.core hc
  have hkf : KSS Φ (PV t0) (sweepFlipPair k lit other).2.1 := sweepFlipPair_ksw k lit other h.ks
  unfold sweepEquivalenceCandidates secFlipped
  generalize sweepFlipPair k lit other = F at hkf ⊢
  obtain ⟨f, kf⟩ := F
  dsimp only at hkf ⊢
  have hci : CI Φ S t0 s sw kf := h.frameK kf hkf
  split
  · exact SecCI.of_ci hci hc _ _ hcore.1 hcore.2
  split
  · exact SecCI.of_ci hci hc _ _ hcore.1 hcore.2
  have hci2 := hci.solve2 (NOT lit) other hl' ho (by rw [ss_var_NOT]; exact hle.pv) hoe.pv
  refine secSolved1_ci lit other hl ho' hv _ hci2 (by rw [sweepSolve2_solver_eq]; exact hc) hle hoe
    (fun h20 => ?_)
  have := sweepSolve2_unsat s kf (NOT lit) other hl' ho hkf h20
  rwa [NOT_NOT] at this

/-- The invariant of the candidates after `flip_partition_literals`. -/
theorem CI.flipPart {s : Solver} {sw : Sweeper} {k : SKit} (h : CI Φ S t0 s sw k) :
    CI Φ S t0 s (flipPartitionLiterals s sw k).1 (flipPartitionLiterals s sw k).2 :=
  have H := flipPartitionLiterals_sw s sw k
  (h.frameSw _ H.1.roots H.1.rsz H.1.refs H.2.2.1 H.2.2.2 H.1.bb H.1.part (H.2.1 h.roots)).frameK _
    (flipPartitionLiterals_ksw s sw k h.ks)

end SecHelpers

/-! ### The targets -/

/-- `sweep_equivalence_candidates` (sweep.c) for the last two literals of the partition. -/
theorem sweepEquivalenceCandidates_ci {S : Solver → Prop} {t0 s : Solver} {sw : Sweeper} {k : SKit}
    (h : CI Φ S t0 s sw k) (hc : s.inconsistent = false) (lit other : Lit)
    (hl : Kitten.ExtLitOK lit) (hl' : Kitten.ExtLitOK (NOT lit)) (ho : Kitten.ExtLitOK other)
    (ho' : Kitten.ExtLitOK (NOT other)) (hv : lit.toNat / 2 ≠ other.toNat / 2)
    (hpo : PartOK sw.partition) (h3 : sw.partition.size > 2)
    (hlit : lit = sw.partition[sw.partition.size - 3]!) (hother : other = sw.partition[sw.partition.size - 2]!) :
    CI Φ S t0 (sweepEquivalenceCandidates s sw k lit other hl hl' ho ho' hv).2.1
      (sweepEquivalenceCandidates s sw k lit other hl hl' ho ho' hv).2.2.1
      (sweepEquivalenceCandidates s sw k lit other hl hl' ho ho' hv).2.2.2 := by
  have hne : ∀ x : Lit, Kitten.ExtLitOK x → x ≠ INVALID_LIT := fun x hx e => by
    rw [e] at hx; unfold Kitten.ExtLitOK at hx; rw [invalid_toNat] at hx; omega
  have hm3 : lit ∈ sw.partition.toList := by rw [hlit]; exact arr_get!_mem (by omega)
  have hm2 : other ∈ sw.partition.toList := by rw [hother]; exact arr_get!_mem (by omega)
  have eq_of : ∀ x, x ∈ sw.partition.toList → Kitten.ExtLitOK x → EqLit t0 sw x := fun x hx hk =>
    ⟨(h.part x hx (hne x hk)).1, (h.part x hx (hne x hk)).2, h.roots x hx (hne x hk)⟩
  obtain ⟨hsub, hroots⟩ :=
    sweepEquivalenceCandidates_sw s sw k lit other hl hl' ho ho' hv hpo h3 hlit hother h.roots
  obtain ⟨hk, hr, hco, hrs⟩ := sweepEquivalenceCandidates_sec h hc lit other hl hl' ho ho' hv
    (eq_of lit hm3 hl) (eq_of other hm2 ho)
  refine CI.of_sub h hsub hroots ?_ hk hco (fun _ => by rw [hsub.refs]; exact hr)
  rcases hrs with hrs | hrs
  · exact hrs.mono (NR_mono hsub.roots)
  · exact hrs

/-- The partition loop of `sweep_variable` (sweep.c). -/
theorem sweepPartitionLoop_ci {S : Solver → Prop} {t0 s : Solver} {sw : Sweeper} {k : SKit}
    (hp : PartPre sw k) (h : CI Φ S t0 s sw k) :
    CI Φ S t0 (sweepPartitionLoop s sw k hp).1 (sweepPartitionLoop s sw k hp).2.1
      (sweepPartitionLoop s sw k hp).2.2 := by
  fun_induction sweepPartitionLoop s sw k hp
  case case1 => exact h
  case case2 => exact h
  case case3 => exact h.flipPart
  case case4 => exact h.flipPart
  case case5 s sw k hp hne hc f hf sw1 k1 ht hem h3 size lit other hl r hr ih =>
    have hc' : s.inconsistent = false := by
      simp only [Bool.or_eq_true, not_or] at hc; simpa using hc.1.1
    exact ih (sweepEquivalenceCandidates_ci h.flipPart hc' _ _ _ _ _ _ _ hf.1.part h3 rfl rfl)
  case case6 s sw k hp hne hc f hf sw1 k1 ht hem h3 ih =>
    exact ih (h.flipPart.frameSw _ (fun _ e => e) rfl rfl rfl rfl (fun _ e => e)
      (fun x hx _ => absurd hx (by simp)) (fun x hx _ => absurd hx (by simp)))

end Solver
end LeanKissat
