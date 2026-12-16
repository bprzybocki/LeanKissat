import LeanKissat.Proofs.SweepCI

/-!
# The backbone of `sweep_variable`

`sweep_backbone_candidate` keeps the invariant of the candidates (`CI`): when kitten answers 20
under the assumption `¬lit`, the lemmas of the clausal core are implied, and `add_core` assigns
their units (`saveAddClearCore_ci`). The backbone loop keeps `CI` (`sweepBackboneLoop_ci`).
-/

namespace LeanKissat
namespace Solver

open Kitten Sweep

variable {Φ : (Nat → Bool) → Prop}

/-- `save_add_clear_core` (sweep.c) after kitten answered 20. -/
theorem saveAddClearCore_ci {S : Solver → Prop} {t0 s : Solver} {sw : Sweeper} {k : SKit}
    (h : CI Φ S t0 s sw k) (hc : s.inconsistent = false) (hs : k.1.status = 20) :
    CI Φ S t0 (saveAddClearCore s sw k hs).1 (saveAddClearCore s sw k hs).2.1
      (saveAddClearCore s sw k hs).2.2 := by
  have hc0 := h.core hc
  have hcore0 : sw.core 0 = #[] := by simp [Sweeper.core, hc0.1]
  have hL : CoreL Φ (PV t0) ((saveCore s sw k hs 0).1.core 0) :=
    saveCore_coreL s sw k hs 0 h.ks (by rw [hcore0]; exact CoreL.empty)
  have hK : KSS Φ (PV t0) (saveCore s sw k hs 0).2.1 := saveCore_ksw s sw k hs 0 h.ks
  have hsh : ∃ c, (saveCore s sw k hs 0).1 = sw.setCore 0 c := ⟨_, rfl⟩
  unfold saveAddClearCore
  generalize saveCore s sw k hs 0 = A at hL hK hsh
  obtain ⟨sw1, k1⟩ := A
  obtain ⟨c, hsw1⟩ := hsh
  dsimp only at hsw1 hL hK ⊢
  subst hsw1
  have R := addCore_rs (N := NR sw) s (sw.setCore 0 c) 0 h.rs hL
  generalize addCore s (sw.setCore 0 c) 0 = B at R ⊢
  obtain ⟨s1, sw2⟩ := B
  obtain ⟨R1, -, -, R4, -, R6, -⟩ := R
  dsimp only at R1 R4 R6 ⊢
  generalize sw2.core 0 = d at R4
  subst R4
  have hR : s1.refsL = s.refsL := by unfold refsL; rw [R6]
  unfold clearCore
  split
  · rename_i hi
    have e : ((sw.setCore 0 c).setCore 0 d) = { sw with core0 := d } := rfl
    rw [e]
    exact ⟨R1, hK, fun e => absurd (hi.symm.trans e) (by decide), h.bb, h.part, h.roots, h.rsz,
      fun e => absurd (hi.symm.trans e) (by decide), h.p0, h.c0⟩
  · rename_i hi
    have e : (((sw.setCore 0 c).setCore 0 d).setCore 0 #[]) = { sw with core0 := #[] } := rfl
    rw [e]
    exact ⟨R1, hK, fun _ => ⟨rfl, hc0.2⟩, h.bb, h.part, h.roots, h.rsz, fun _ => hR ▸ h.refs hc,
      h.p0, h.c0⟩

/-- `sweep_solve` under the assumption of a backbone candidate keeps `CI` (only the statistics of
  the solver change) and the solver consistent. -/
theorem sweepBackboneSolve_ci {S : Solver → Prop} {t0 s : Solver} {sw : Sweeper} {k : SKit}
    (h : CI Φ S t0 s sw k) (hc : s.inconsistent = false)
    (K : {k : Kitten // Kitten.SKn 2 k ∧ k.status = 0}) (hK : KSS Φ (PV t0) K.1) :
    CI Φ S t0 (sweepSolve s K).s sw (sweepSolve s K).k ∧ (sweepSolve s K).s.inconsistent = false := by
  have e : (sweepSolve s K).s = { s with stats := (sweepSolve s K).s.stats } := rfl
  rw [e]
  exact ⟨(h.stats _).frameK _ (sweepSolve_ksw s K hK), hc⟩

/-- The end of `sweep_backbone_candidate` (sweep.c) after kitten answered: refining for 10,
  `save_add_clear_core` for 20. -/
theorem sweepBackboneSolved_ci {S : Solver → Prop} {t0 : Solver} {sw : Sweeper} {r : SolveR}
    (h : CI Φ S t0 r.s sw r.k) (hc : r.s.inconsistent = false) :
    CI Φ S t0 (sweepBackboneSolved sw r).2.1 (sweepBackboneSolved sw r).2.2.1
      (sweepBackboneSolved sw r).2.2.2 := by
  unfold sweepBackboneSolved
  split
  · rename_i hr
    obtain ⟨h1, h2, h3, h4⟩ := sweepRefine_sw r.s sw r.k (r.hs.trans hr)
    exact h.frameSw _ h1.roots h1.rsz h1.refs h3 h4 h1.bb h1.part (h2 h.roots)
  · split
    · rename_i hr
      have := saveAddClearCore_ci h hc (r.hs.trans hr)
      generalize saveAddClearCore r.s sw r.k (r.hs.trans hr) = X at this ⊢
      obtain ⟨s1, sw1, k1⟩ := X
      exact this
    · exact h

/-- `sweep_backbone_candidate` (sweep.c). -/
theorem sweepBackboneCandidate_ci {S : Solver → Prop} {t0 s : Solver} {sw : Sweeper} {k : SKit}
    (h : CI Φ S t0 s sw k) (hc : s.inconsistent = false) (lit : Lit) (hb : Kitten.ExtLitOK (NOT lit))
    (hp : PV t0 (lit.toNat / 2)) :
    CI Φ S t0 (sweepBackboneCandidate s sw k lit hb).2.1 (sweepBackboneCandidate s sw k lit hb).2.2.1
      (sweepBackboneCandidate s sw k lit hb).2.2.2 := by
  unfold sweepBackboneCandidate
  dsimp only
  split
  · exact h
  · have hk1 := sweepFlip1_ksw k lit h.ks
    generalize sweepFlip1 k lit = F at hk1 ⊢
    obtain ⟨b, k1⟩ := F
    unfold sweepBackboneFlipped
    dsimp only at hk1 ⊢
    split
    · exact h.frameK k1 hk1
    · have hpn : PV t0 ((NOT lit).toNat / 2) := by
        show PV t0 ((lit ^^^ 1).toNat / 2)
        rw [Kitten.toNat_xor_one, Kitten.xor_one_div]; exact hp
      have hk2 := sweepAssume_ksw ⟨k1.1, k1.2⟩ (Nat.zero_le _) (NOT lit) hb hk1 hpn
      refine sweepBackboneSolved_ci (sweepBackboneSolve_ci (h.frameK k1 hk1) hc _ ?_).1
        (sweepBackboneSolve_ci (h.frameK k1 hk1) hc _ ?_).2 <;> exact hk2

/-- `flip_backbone_literals` (sweep.c) keeps `CI`. -/
theorem CI.flipBackbone {S : Solver → Prop} {t0 s : Solver} {sw : Sweeper} {k : SKit} (h : CI Φ S t0 s sw k) :
    CI Φ S t0 s (flipBackboneLiterals s sw k).1 (flipBackboneLiterals s sw k).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := flipBackboneLiterals_sw s sw k
  exact (h.frameSw _ h1.roots h1.rsz h1.refs h3 h4 h1.bb h1.part (h2 h.roots)).frameK _
    (flipBackboneLiterals_ksw s sw k h.ks)

/-- Popping the backbone candidate keeps `CI`. -/
theorem CI.popBackbone {S : Solver → Prop} {t0 s : Solver} {sw : Sweeper} {k : SKit} (h : CI Φ S t0 s sw k) :
    CI Φ S t0 s { sw with backbone := sw.backbone.pop } k :=
  h.frameSw _ (fun _ e => e) rfl rfl rfl rfl
    (fun x hx => by rw [Array.toList_pop] at hx; exact List.dropLast_subset _ hx) (fun _ hx _ => hx) h.roots

/-- The last backbone candidate has a variable that kitten may see. -/
theorem CI.back_pv {S : Solver → Prop} {t0 s : Solver} {sw : Sweeper} {k : SKit} (h : CI Φ S t0 s sw k)
    (hne : 0 < sw.backbone.size) : PV t0 (sw.backbone.back!.toNat / 2) := by
  apply h.bb
  unfold Array.back!
  rw [getElem!_pos sw.backbone _ (by omega)]
  exact Array.getElem_mem_toList _

/-- The backbone loop of `sweep_variable` (sweep.c). -/
theorem sweepBackboneLoop_ci {S : Solver → Prop} {t0 s : Solver} {sw : Sweeper} {k : SKit}
    (hb : BbLt sw.backbone) (h : CI Φ S t0 s sw k) :
    CI Φ S t0 (sweepBackboneLoop s sw k hb).2.1 (sweepBackboneLoop s sw k hb).2.2.1
      (sweepBackboneLoop s sw k hb).2.2.2 := by
  fun_induction sweepBackboneLoop s sw k hb
  · exact h
  · exact h
  · exact h.flipBackbone
  · exact h.flipBackbone
  · rename_i ih; exact ih h.flipBackbone.popBackbone
  · rename_i s _ _ _ _ hg _ _ _ _ _ _ _ _ hne _ _ _ _ _ ih
    have hc : s.inconsistent = false := by
      simp only [Bool.or_eq_true, not_or] at hg; simpa using hg.1.1
    exact ih (sweepBackboneCandidate_ci h.flipBackbone.popBackbone hc _ _ (h.flipBackbone.back_pv hne))

end Solver
end LeanKissat
