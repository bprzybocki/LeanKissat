import LeanKissat.Proofs.ElimVarSpec
import LeanKissat.Proofs.ElimG

/-!
# The elimination loop of a round (`elimLoopG`)

The loop pops the candidates from the schedule, eliminates the eliminable ones and flushes the
units in between; it keeps the invariant `ELInv`: either the formula is refuted, or the invariant of
dense mode holds, with the coverage of the start unless the arena was exhausted.
-/

namespace LeanKissat
namespace Solver

section Loop
variable {Φ : (Nat → Bool) → Prop}

/-- The invariant of the elimination loop from the state `s0` with coverage from `S0`. -/
structure ELInv (Φ : (Nat → Bool) → Prop) (S0 s0 t : Solver) : Prop where
  unsat : t.inconsistent = true → ¬ ∃ β, Φ β
  di : t.inconsistent = false → DI Φ (fun _ => True) t.propagate true t
  cov : t.inconsistent = false → t.outOfResources = false → CovRel S0 (bv t)
  clean : t.inconsistent = false → ∀ j, t.marks.get! j = 0
  vars : t.inconsistent = false → t.vars = s0.vars
  opts : t.inconsistent = false → t.options = s0.options
  oor : t.inconsistent = false → s0.outOfResources = true → t.outOfResources = true

theorem ELInv.incons {S0 s0 t : Solver} (h : ¬ ∃ β, Φ β) (ht : t.inconsistent = true) : ELInv Φ S0 s0 t :=
  ⟨fun _ => h, fun e => by rw [ht] at e; simp at e, fun e => by rw [ht] at e; simp at e,
    fun e => by rw [ht] at e; simp at e, fun e => by rw [ht] at e; simp at e, fun e => by rw [ht] at e; simp at e,
    fun e => by rw [ht] at e; simp at e⟩

/-- Changing the schedule or the `notPorted` flag keeps the invariant. -/
theorem ELInv.schedule {S0 s0 t : Solver} (h : ELInv Φ S0 s0 t) (hp : Heap) :
    ELInv Φ S0 s0 { t with schedule := hp } :=
  ⟨h.unsat, fun e => (h.di e).schedule hp, fun e o => (h.cov e o).trans (CovRel.of_tau (fun _ hτ =>
    ⟨hτ.neg, fun d hd => hτ.irr d hd, fun y hy => hτ.roots y hy⟩) rfl rfl rfl), h.clean, h.vars, h.opts, h.oor⟩

theorem ELInv.notPorted {S0 s0 t : Solver} (h : ELInv Φ S0 s0 t) :
    ELInv Φ S0 s0 { t with notPorted := true } :=
  ⟨h.unsat, fun e => (h.di e).notPorted true, fun e o => (h.cov e o).trans (CovRel.of_tau (fun _ hτ =>
    ⟨hτ.neg, fun d hd => hτ.irr d hd, fun y hy => hτ.roots y hy⟩) rfl rfl rfl), h.clean, h.vars, h.opts, h.oor⟩

/-- Flushing the units keeps the invariant. -/
theorem ELInv.flush {S0 s0 t : Solver} (h : ELInv Φ S0 s0 t) (hc : t.inconsistent = false) :
    ELInv Φ S0 s0 t.flushUnitsWhileConnectedG := by
  have D := h.di hc
  obtain ⟨FL, FU⟩ := flushUnits_spec D
  have hk := flush_fkey t
  simp only [FKey, Prod.mk.injEq] at hk
  obtain ⟨-, -, -, kopt, kmarks, koor, -, kvars, -⟩ := hk
  cases hF : t.flushUnitsWhileConnectedG.inconsistent
  · obtain ⟨⟨P', DF, -⟩, -, -⟩ := FL hF
    have DF' : DI Φ (fun _ => True) t.flushUnitsWhileConnectedG.propagate true t.flushUnitsWhileConnectedG := by
      rw [← DF.pconn rfl]; exact DF
    refine ⟨fun e => by rw [hF] at e; simp at e, fun _ => DF', fun _ ho => ?_, fun _ => by rw [kmarks]; exact h.clean hc,
      fun _ => by rw [kvars]; exact h.vars hc, fun _ => by rw [kopt]; exact h.opts hc,
      fun _ e => by rw [koor]; exact h.oor hc e⟩
    have ho' : t.outOfResources = false := by rw [← koor]; exact ho
    have Dc := D.recov (S' := CovRel S0) (CovP.of (h.cov hc ho'))
    obtain ⟨⟨P'', DF2, -⟩, -, -⟩ := (flushUnits_spec Dc).1 hF
    exact DF2.cov.covRel
  · exact ELInv.incons (FU hF) hF

theorem canEliminate_act {t : Solver} {idx : UInt32} (h : t.canEliminateVariable idx = true) :
    actF t.flags idx.toNat = true := by
  unfold canEliminateVariable at h
  unfold actF
  simp only [Bool.and_eq_true] at h
  exact h.1

/-- A consistent `eliminate_variable` keeps the invariant. -/
theorem ELInv.elim {S0 s0 t : Solver} (hocc : s0.options.eliminateocclim < 2 ^ 31) (h : ELInv Φ S0 s0 t)
    (hc : t.inconsistent = false) {idx : UInt32} (hce : t.canEliminateVariable idx = true) :
    ELInv Φ S0 s0 (t.eliminateVariableG idx).2 := by
  have D2 := h.di hc
  have hact := canEliminate_act hce
  have hidx : idx.toNat < t.vars.toNat := D2.shd.act.core.bound _ hact
  have E := eliminateVariable_spec (S0 := S0) D2 (h.cov hc) (h.clean hc) (by rw [h.opts hc]; exact hocc) hidx hact
  exact ⟨E.unsat, E.di, E.cov, E.clean, fun e => (E.vars e).trans (h.vars hc),
    fun e => (E.opts e).trans (h.opts hc), fun e o => E.oor e (h.oor hc o)⟩

theorem elimLoop_spec {S0 s0 : Solver} (hocc : s0.options.eliminateocclim < 2 ^ 31) (limit : UInt64)
    (complete : Bool) (eliminated : Nat) (t : Solver) (h : ELInv Φ S0 s0 t) :
    ELInv Φ S0 s0 (elimLoopG limit complete eliminated t).2.2 := by
  fun_induction elimLoopG limit complete eliminated t
  · exact h
  · exact h
  · rename_i h1 h2 p idx s1 hce ih; exact ih (h.schedule _)
  · exact h.schedule _
  · rename_i h1 h2 p idx s1 hce hlim R e hi2
    have hR : s1.eliminateVariableG idx = R := rfl
    have hs1 : ELInv Φ S0 s0 s1 := h.schedule _
    have hc1 : s1.inconsistent = false := Bool.eq_false_iff.mpr (not_left_of_or h1)
    have hce1 : s1.canEliminateVariable idx = true := bool_of_not_not hce
    have I2 : ELInv Φ S0 s0 (s1.eliminateVariableG idx).2 := hs1.elim hocc hc1 hce1
    rw [hR] at I2; exact I2
  · rename_i h1 h2 p idx s1 hce hlim R e hi2 t hd ih
    have hR : s1.eliminateVariableG idx = R := rfl
    have hs1 : ELInv Φ S0 s0 s1 := h.schedule _
    have hc1 : s1.inconsistent = false := Bool.eq_false_iff.mpr (not_left_of_or h1)
    have hce1 : s1.canEliminateVariable idx = true := bool_of_not_not hce
    have I2 : ELInv Φ S0 s0 (s1.eliminateVariableG idx).2 := hs1.elim hocc hc1 hce1
    rw [hR] at I2
    exact ih (I2.flush (Bool.eq_false_iff.mpr hi2))
  · rename_i h1 h2 p idx s1 hce hlim R e hi2 t hd
    have hR : s1.eliminateVariableG idx = R := rfl
    have hs1 : ELInv Φ S0 s0 s1 := h.schedule _
    have hc1 : s1.inconsistent = false := Bool.eq_false_iff.mpr (not_left_of_or h1)
    have hce1 : s1.canEliminateVariable idx = true := bool_of_not_not hce
    have I2 : ELInv Φ S0 s0 (s1.eliminateVariableG idx).2 := hs1.elim hocc hc1 hce1
    rw [hR] at I2
    exact (I2.flush (Bool.eq_false_iff.mpr hi2)).notPorted


/-- The options are clamped: the occurrence limit fits into an `int`. -/
theorem OptsOK.eliminateocclim {s : Solver} (h : OptsOK s) : s.options.eliminateocclim < 2 ^ 31 := by
  obtain ⟨o, ho⟩ := h
  rw [ho]
  show clampOpt o.eliminateocclim 0 2147483647 < 2 ^ 31
  unfold clampOpt
  split
  · omega
  · split <;> omega

end Loop


end Solver
end LeanKissat
