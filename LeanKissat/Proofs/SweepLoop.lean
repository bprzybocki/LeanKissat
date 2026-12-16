import LeanKissat.Proofs.SweepRound
import LeanKissat.Proofs.SweepResume

/-!
# The main loop of `kissat_sweep`

`SwLJ`: the invariant of the main loop of `kissat_sweep` for the input `E` with `V` variables:
the invariant of the sweeper and its schedule (`SwJ`), a cleared kitten, and the dense state with
everything propagated (`SwB`) and empty cores, or a refuted state at the root. A round keeps it
(`sweepVariableCore_rs`, `sweepDense_b`), which gives the hooks of the loop (`swHooks`), and at the
end it gives the certificate of `unschedule_sweeping`, `release_sweeper` and the final propagation
(`swLJ_fin`) and the invariant of probing after them (`swFinish_pgood`).
-/

namespace LeanKissat
namespace Solver

open Kitten Sweep

variable {Φ : (Nat → Bool) → Prop}

/-! ### Frames -/

theorem SwB.mono {S : Solver → Prop} {N N' : Lit → Prop} {t : Solver} (h : SwB Φ S N t)
    (hN : ∀ l, N l → N' l) : SwB Φ S N' t :=
  { h with stale := h.stale.mono hN, uniq := h.uniq.mono hN }

theorem releaseKitten_incons (t : Solver) (k : SKit) :
    (t.releaseKitten k).inconsistent = t.inconsistent ∧ (t.releaseKitten k).level = t.level ∧
    (t.releaseKitten k).notPorted = t.notPorted := by
  unfold releaseKitten; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩

/-- The certificate of the end of sweeping holds for a refuted state. -/
theorem sweepFinPre_incons {t : Solver} (k : SKit) (hi : t.inconsistent = true) : SweepFinPre t k := by
  have e := (releaseKitten_incons t k).1
  refine ⟨fun h => absurd (e.symm.trans h) (by rw [hi]; decide), fun h => ?_⟩
  exfalso
  unfold resumeSparseMode at h
  rw [dite_eq_left (by rw [e]; exact hi)] at h
  rw [e, hi] at h; exact absurd h (by decide)

/-- The end of sweeping from a refuted state only releases the kitten. -/
theorem sweepFinish_incons {t : Solver} (k : SKit) (h : SweepFinPre t k) (hi : t.inconsistent = true) :
    sweepFinish t k h = t.releaseKitten k := by
  have e := (releaseKitten_incons t k).1
  unfold sweepFinish
  have e2 : (t.releaseKitten k).resumeSparseMode .empty h.resume = t.releaseKitten k := by
    unfold resumeSparseMode; rw [dite_eq_left (by rw [e]; exact hi)]
  simp only [e2]
  rw [dite_eq_left (by rw [e]; exact hi)]

theorem sweepDense_incons {t : Solver} (hk : t.inconsistent = false → t.propagated = false → KAt SDK t)
    (hi : t.inconsistent = true) : sweepDense t hk = t := by
  unfold sweepDense; rw [dite_eq_left hi]

theorem sweepDelay_sfr (t : Solver) (e n : Nat) : SFr (sweepDelay t e n) t := by
  unfold sweepDelay; split <;> sf_rfl

/-! ### The invariant of the main loop -/

/-- The invariant of the main loop of `kissat_sweep` (sweep.c) for the input `E` with `V`
  variables. -/
def SwLJ (Φ : (Nat → Bool) → Prop) (E : Solver) (V : Nat) (s : Solver) (sw : Sweeper) (k : SKit) : Prop :=
  SwJ V sw k ∧ (∀ P, KSS Φ P k.1) ∧
  (s.inconsistent = true → (¬ ∃ β, Φ β) ∧ s.level = 0) ∧
  (s.inconsistent = false → s.vars.toNat = V ∧ SwB Φ (CovRel E) (NR sw) s ∧ sw.core0 = #[] ∧ sw.core1 = #[])

/-- A round of the main loop from a consistent state keeps the round invariant. -/
theorem swLJ_round {E : Solver} {V : Nat} {s : Solver} {sw : Sweeper} {k : SKit} (h : SwLJ Φ E V s sw k)
    (hi : s.inconsistent = false)
    (hp : VarPre (s.setVarFlag (nextScheduled sw).1 VarFlags.sweep false) (nextScheduled sw).2 k) :
    SwRS Φ (CovRel E) (s.setVarFlag (nextScheduled sw).1 VarFlags.sweep false)
        (NR (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 hp).2.1)
        (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 hp).1 ∧
      ((sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 hp).1.inconsistent = false →
        (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 hp).2.1.core0 = #[] ∧
        (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1 hp).2.1.core1 = #[]) := by
  obtain ⟨hJ, hK, -, hC⟩ := h
  obtain ⟨hV, hB, hc0, hc1⟩ := hC hi
  obtain ⟨f1, f2, f3, f4⟩ := nextScheduled_fields sw
  have e : NR (nextScheduled sw).2 = NR sw := by funext l; unfold NR; rw [f1]
  have hB' : SwB Φ (CovRel E) (NR (nextScheduled sw).2) (s.setVarFlag (nextScheduled sw).1 VarFlags.sweep false) := by
    rw [e]; exact hB.setSweep _ false
  exact sweepVariableCore_rs hB' hi hp (hK _) (by rw [f2]; exact hJ.refs0)
    (by rw [nextScheduled_bb]; exact hJ.bb0) ⟨by rw [f3]; exact hc0, by rw [f4]; exact hc1⟩
    (by rw [f1]; show sw.reprs.1.size = 2 * s.vars.toNat; rw [hV]; exact hJ.reprsSize)

/-- The certificate of `sweep_variable` from the invariant of the main loop. -/
theorem swLJ_pre {E : Solver} {V : Nat} {s : Solver} {sw : Sweeper} {k : SKit} (h : SwLJ Φ E V s sw k)
    (hi : s.inconsistent = false) (hn : (nextScheduled sw).1 ≠ INVALID_IDX) :
    VarPre (s.setVarFlag (nextScheduled sw).1 VarFlags.sweep false) (nextScheduled sw).2 k := by
  obtain ⟨hJ, -, -, hC⟩ := h
  obtain ⟨hV, hB, -, -⟩ := hC hi
  obtain ⟨P, -⟩ := SwJ.pre hJ hn
  have hB' := hB.setSweep (nextScheduled sw).1 false
  exact { env := hB'.env, k0 := P.k0, vars0 := P.vars0, depth0 := P.depth0, act := hB'.di.activeLt,
          bb := P.bb, part0 := P.part0, lim := P.lim, term := P.term,
          dsz := by show s.vars.toNat ≤ _; rw [hV]; exact P.dsz, dlim := P.dlim }

/-- The hooks of the main loop of `kissat_sweep` (sweep.c). -/
theorem swHooks (E : Solver) (V : Nat) : SweepHooks (SwLJ Φ E V) where
  pre s sw k h hi hn := swLJ_pre h hi hn
  dense s sw k h hi hn hc _ := sdk_of ((swLJ_round h hi (swLJ_pre h hi hn)).1.2 hc).di
  step s sw k h hi hn := by
    have R := swLJ_round h hi (swLJ_pre h hi hn)
    obtain ⟨hV, -, -, -⟩ := h.2.2.2 hi
    have hu := R.1.1
    have hd := fun hc => let I := R.1.2 hc; And.intro I.di (And.intro I.env (And.intro I.nv
      (And.intro I.marks (And.intro I.stale I.uniq))))
    obtain ⟨D1, D2, D3, -⟩ := sweepDense_b _ hu hd
    refine ⟨(SwJ.round h.1 hn hV (swLJ_pre h hi hn)).1, sweepVariableCore_k _ h.2.1, D1, fun hc => ?_⟩
    have hc' : (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1
        (swLJ_pre h hi hn)).1.inconsistent = false := by
      by_cases e : (sweepRoundCore s (nextScheduled sw).2 k (nextScheduled sw).1
          (swLJ_pre h hi hn)).1.inconsistent = true
      · rw [sweepDense_incons _ e, e] at hc; exact absurd hc (by decide)
      · simpa using e
    refine ⟨?_, D2 hc, R.2 hc'⟩
    rw [D3, (R.1.2 hc').vars]
    exact hV
  dec s sw k h hi hn := (SwJ.round h.1 hn (h.2.2.2 hi).1 (swLJ_pre h hi hn)).2.1

/-- The invariant of the main loop at its start. -/
theorem swLJ_begin {s0 t : Solver} (h : PGood Φ s0 t) (hc : t.inconsistent = false)
    (ht : t.terminationFlagged = false) (ch : SchedChain (sweepSched t).2 (sweepSched t).2.first) :
    SwLJ Φ t t.vars.toNat (sweepBegin t ch).1 (sweepBegin t ch).2.1 (sweepBegin t ch).2.2 := by
  obtain ⟨hS, -, -, -, -⟩ := h.2 hc
  obtain ⟨B, hv, -, hc'⟩ := sweepBegin_b h hc ch
  refine ⟨(sweepBegin_swJ t hS.inv.ws.varsBound hS.imp.2.2.2.2 (fun i hi => hS.act.core.bound i.toNat hi)
    ht ch).1, fun P => ?_, fun e => absurd (hc'.symm.trans e) (by decide),
    fun _ => ⟨by rw [hv], B.mono (fun _ f => f.elim), sweepBegin_cores t ch⟩⟩
  unfold sweepBegin initSweeper sweepKitten
  exact setKittenTicksLimit_ksw _ _ (KSS.embedded _)

/-- The invariant at the end of the main loop gives the certificate of the end of sweeping. -/
theorem swLJ_fin {E : Solver} {V : Nat} {t : Solver} {sw : Sweeper} {k : SKit} (h : SwLJ Φ E V t sw k) :
    SweepFin t sw k := by
  refine ⟨SwJ.chain h.1, ?_⟩
  obtain ⟨u1, -, -, -, u5⟩ := unscheduleSweeping_b (Φ := Φ) (S := CovRel E) (N := NR sw) (t := t) sw (SwJ.chain h.1)
  by_cases hi : t.inconsistent = true
  · exact sweepFinPre_incons k (by rw [u1]; exact hi)
  · obtain ⟨-, hB, -, -⟩ := h.2.2.2 (by simpa using hi)
    have hB' := u5 hB
    exact (sweepFinish_spec k (by rw [← hB'.plen]; exact hB'.di.forget) hB'.plen hB'.marks hB'.nv).1

/-- The state after `unschedule_sweeping`, `release_sweeper` and the final propagation keeps the
  invariant of probing. -/
theorem swFinish_pgood {s0 t : Solver} (h : PGood Φ s0 t) (hi : t.inconsistent = false) {V : Nat} {u : Solver}
    {sw : Sweeper} {k : SKit} (hJ : SwLJ Φ t V u sw k) (ch : SchedChain sw sw.first)
    (hf : SweepFinPre (unscheduleSweeping u sw ch) k) :
    PGood Φ s0 (sweepFinish (unscheduleSweeping u sw ch) k hf) := by
  obtain ⟨u1, -, -, -, u5⟩ := unscheduleSweeping_b (Φ := Φ) (S := CovRel t) (N := NR sw) (t := u) sw ch
  by_cases hu : u.inconsistent = true
  · rw [sweepFinish_incons k hf (by rw [u1]; exact hu)]
    obtain ⟨r1, r2, -⟩ := releaseKitten_incons (unscheduleSweeping u sw ch) k
    obtain ⟨hu1, hu2⟩ := hJ.2.2.1 hu
    have hl : (unscheduleSweeping u sw ch).level = u.level := by
      obtain ⟨f, st, A, b, e, -, -⟩ := unscheduleSweeping_schF u sw ch
      rw [e]
    refine ⟨fun _ => ⟨hu1, by rw [r2, hl]; exact hu2⟩, fun e' => ?_⟩
    rw [r1, u1, hu] at e'; exact absurd e' (by decide)
  · obtain ⟨-, hB, -, -⟩ := hJ.2.2.2 (by simpa using hu)
    have hB' := u5 hB
    obtain ⟨-, F⟩ := sweepFinish_spec k (by rw [← hB'.plen]; exact hB'.di.forget) hB'.plen hB'.marks hB'.nv
    obtain ⟨F1, F2, F3, -, -⟩ := F hf
    refine ⟨fun e => ⟨F1 e, F3⟩, fun e => ?_⟩
    obtain ⟨g1, g2, g3, g4, -⟩ := F2 e
    obtain ⟨-, hC, -, -, -⟩ := h.2 hi
    exact ⟨g1, hC.trans ⟨id, hB'.di.cov.covRel.trans g4⟩, F3, g2, g3⟩

end Solver
end LeanKissat
