import LeanKissat.Proofs.KittenSemSolve
import LeanKissat.Proofs.KittenSemFail
import LeanKissat.Search.KittenApi

/-!
# Kitten proofs: the results of `kitten_solve`

`kitten_solve` keeps the semantic invariant and the original clauses. Its result 20 shows that
the original clauses have no model in which all assumptions are true (some failed assumption is
false in every model of the original clauses), and its result 10 comes with values that satisfy
all clauses and all assumptions.
-/

namespace LeanKissat
namespace Kitten

/-! ### `failing` and `inconsistent` -/

/-- `analyze_failing` (kitten.c) does not clear `outOfResources`. -/
theorem failingFlag : FailingFlag := fun k _ hf => analyzeFailing_flag k hf

/-- The decisions of a search state below the first unassigned assumption level are
  assumptions. -/
theorem decAssm_mem {k : Kitten} (hkt : KT k) (hd : DecAssm k)
    (hL : k.level.toNat < k.assumptions.size) :
    ∀ i, i < k.trail.size → k.levels[k.trail[i]!.toNat / 2]! ≠ 0 →
      k.reasons[k.trail[i]!.toNat / 2]! = INVALID → k.trail[i]! ∈ k.assumptions := by
  intro i hi hl hr
  have hle := hkt.level_le i hi
  rw [UInt32.le_iff_toNat_le] at hle
  have hl0 : (k.levels[k.trail[i]!.toNat / 2]!).toNat ≠ 0 := fun e =>
    hl (UInt32.toNat_inj.mp (by rw [e]; rfl))
  rw [hd i hi hl hr (by omega)]
  have hlt : (k.levels[k.trail[i]!.toNat / 2]!).toNat - 1 < k.assumptions.size := by omega
  rw [getElem!_pos k.assumptions _ hlt]
  exact Array.getElem_mem hlt

/-- `analyze_failing` (kitten.c) keeps the semantic invariant and the original clauses, and its
  failed assumptions explain the conflict. -/
theorem failingSem : FailingSem := by
  intro k2 h hs hkt hp hin hfi hsem hS hL hneg hf
  have hf2 := analyzeFailing_flag k2 hf
  obtain ⟨a1, a2, a3⟩ := analyzeFailing_sem h hs hfi hin hp hL hneg (KS.assumptions_ne h) hkt hf2
    hsem (decAssm_mem hkt hS.dec hL) hf
  obtain ⟨_, b2, _, _⟩ := KS.analyzeFailing h hs hfi hin (fun _ => hkt) hp hL hneg
    (fun e => by rw [hf2] at e; cases e) (KS.assumptions_ne h)
  exact ⟨a1, a2, a3, b2⟩

/-- `analyze_inconsistent` (kitten.c) keeps the semantic invariant and the original clauses, and
  records the inconsistency. -/
theorem incSem : IncSem := fun _ _ hacc h hs hfi hin href hkt h0 hc hsem =>
  analyzeInconsistent_sem h hs hfi hin href hkt h0 hc hsem hacc

/-- The end of `kitten_solve` (kitten.c) after the search loop. -/
theorem solveEnd_sem {k1 : Kitten} (s : Int × Kitten) (hI : SInv s) (hs : StepSem k1 s) :
    (solveEnd s).2.outOfResources = false →
      KSemU (solveEnd s).2 ∧ OrigEq k1 (solveEnd s).2 ∧
      ((solveEnd s).1 = 10 → ModelP (solveEnd s).2) ∧ ((solveEnd s).1 = 20 → FailP (solveEnd s).2) := by
  intro hff
  unfold solveEnd at hff ⊢
  dsimp only at hff ⊢
  -- the result of the loop is not flagged
  have hf : s.2.outOfResources = false := by
    by_cases ha : ((if s.1 < 0 || s.2.outOfResources then 0 else s.1) == 0 &&
        s.2.assumptions.size != 0) = true
    · rw [ite_eq_left ha] at hff
      obtain ⟨F, e, _⟩ := resetAssumptions_eq s.2
      rw [e] at hff; exact hff
    · rw [ite_eq_right ha] at hff; exact hff
  obtain ⟨a1, a2, _, a4, a5, a6⟩ := hs hf
  have h21 : s.2.status ≠ 21 := by rw [a6]; decide
  have hres : (if s.1 < 0 || s.2.outOfResources then 0 else s.1) = 0 ∨
      ((if s.1 < 0 || s.2.outOfResources then 0 else s.1) = s.1 ∧ (s.1 = 10 ∨ s.1 = 20)) := by
    rcases hI.2.2.1 with e | e | e | e
    · left; rw [e]; simp
    · right; rw [e, hf]; simp
    · right; rw [e, hf]; simp
    · left; rw [e]; simp
  rcases hres with e0 | ⟨e1, e2⟩
  · rw [e0] at hff ⊢
    refine ⟨?_, ?_, fun e => by simp at e, fun e => by simp at e⟩
    · by_cases ha : ((0 : Int) == 0 && s.2.assumptions.size != 0) = true
      · rw [ite_eq_left ha]
        obtain ⟨F, e, _⟩ := resetAssumptions_eq s.2
        rw [e]
        exact a1.setStatus h21 rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
          (fun e' => by simp at e')
      · rw [ite_eq_right ha]
        exact a1.setStatus h21 rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp)
          (fun e' => by simp at e')
    · by_cases ha : ((0 : Int) == 0 && s.2.assumptions.size != 0) = true
      · rw [ite_eq_left ha]
        obtain ⟨F, e, _⟩ := resetAssumptions_eq s.2
        rw [e]; exact a2
      · rw [ite_eq_right ha]; exact a2
  · rw [e1] at hff ⊢
    have hne : (s.1 == 0 && s.2.assumptions.size != 0) = false := by
      rcases e2 with e | e <;> simp [e]
    rw [ite_eq_right (by rw [hne]; decide)]
    refine ⟨a1.setStatus h21 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by rcases e2 with e | e <;> (dsimp only; rw [e]; decide)) (fun hst => ?_), a2, a4, a5⟩
    dsimp only at hst
    rcases e2 with e | e
    · rw [e] at hst; rcases hst with h' | h' <;> simp at h'
    · exact a5 e

/-! ### The start of `kitten_solve` -/

/-- `reset_incremental` (kitten.c) keeps the values and `outOfResources` of
  `completely_backtrack_to_root_level`. -/
theorem resetIncremental_vals (k : Kitten) (h : KS k) :
    k.resetIncremental.values = k.completelyBacktrackToRootLevel.values ∧
      k.resetIncremental.outOfResources = k.completelyBacktrackToRootLevel.outOfResources := by
  have h1 := KS.cb h
  unfold resetIncremental
  dsimp only
  generalize k.completelyBacktrackToRootLevel = k1 at h1 ⊢
  have h2 : KS (if k1.assumptions.size != 0 then k1.resetAssumptions else k1) ∧
      (if k1.assumptions.size != 0 then k1.resetAssumptions else k1).values = k1.values ∧
      (if k1.assumptions.size != 0 then k1.resetAssumptions else k1).outOfResources =
        k1.outOfResources := by
    split
    · obtain ⟨F, e, _⟩ := resetAssumptions_eq k1
      refine ⟨KS.resetAssumptions h1, ?_, ?_⟩ <;> rw [e]
    · exact ⟨h1, rfl, rfl⟩
  generalize (if k1.assumptions.size != 0 then k1.resetAssumptions else k1) = k2 at h2 ⊢
  obtain ⟨h2s, h2v, h2f⟩ := h2
  split
  · obtain ⟨B, e, _⟩ := resetCore_eq k2 h2s.arena.parse
    rw [e]; exact ⟨h2v, h2f⟩
  · exact ⟨h2v, h2f⟩

/-- At the start of the search of `kitten_solve` (kitten.c) all variables are unassigned. -/
theorem solveStart_vals (k : Kitten) (h : KInv k) :
    k.solveStart.outOfResources = false → ∀ x : Nat, k.solveStart.values[x]! = 0 := by
  obtain ⟨V, u, s, e, _, _, hz⟩ := cb_spec k h.1
  have hcbf : k.completelyBacktrackToRootLevel.outOfResources = k.outOfResources := by rw [e]
  have hcbv : k.completelyBacktrackToRootLevel.values = V := by rw [e]
  have hv : k.outOfResources = false → ∀ x : Nat, k.completelyBacktrackToRootLevel.values[x]! = 0 :=
    fun hf x => by rw [hcbv]; exact (hz hf (h.2.2 hf)).1 x
  unfold solveStart
  split
  · obtain ⟨e1, e2⟩ := resetIncremental_vals k h.1
    rw [e1, e2, hcbf]; exact hv
  · rw [hcbf]; exact hv

/-- With all variables unassigned, the watch invariant holds. -/
theorem wi_of_unassigned {k : Kitten} (hz : ∀ x : Nat, k.values[x]! = 0) (P E : Nat → Prop) :
    WIcx k P E := by
  intro c _ _ _ j _ hv
  rw [hz] at hv; exact absurd hv (by decide)

end Kitten
end LeanKissat
