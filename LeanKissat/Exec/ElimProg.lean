import LeanKissat.Exec.FrameElim

/-!
# Progress of `eliminate`
-/

namespace LeanKissat
namespace Solver

theorem eliminate_prog (s : Solver) (h : LoopInv s)
    (hr : s.eliminating = true) (_h0 : s.eliminateG.1 = 0) (hf : ¬ Flagged s.eliminateG.2)
    (hc : s.eliminateG.2.inconsistent = false) : Prog s s.eliminateG.2 := by
  obtain ⟨_, _, o, ho⟩ := h
  have hle : s.limits.eliminateConflicts ≤ s.nConflicts := by
    unfold eliminating at hr
    split at hr
    · simp at hr
    split at hr
    · simp at hr
    split at hr
    · simp at hr
    split at hr
    · simp at hr
    rename_i h4
    simpa using h4
  by_cases hx : (s.options.extract != 0 && s.options.definitions != 0) = true
  · unfold eliminateG at hf; rw [ite_eq_left hx] at hf; exact absurd (Or.inr (Or.inr rfl)) hf
  rw [eliminate_eq s hx] at hf hc ⊢
  unfold elimTail at hf hc ⊢
  have h2 : SKey (INC! s eliminations).eliminateCoreG = SKey s := (eliminateCore_sk _).trans rfl
  generalize (INC! s eliminations).eliminateCoreG = s2 at h2 hf hc ⊢
  have h3 : SKey s2.classify = SKey s := by unfold classify; dsimp only; split <;> exact h2
  generalize s2.classify = s3 at h3 hf hc ⊢
  dsimp only at hf hc ⊢
  generalize hX : s3.updateEliminateLimit = X at hf hc ⊢
  have hf' : ¬ Flagged X := hf
  have hP : Prog s X → Prog s { X with last := { X.last with ticksEliminate := X.stats.search_ticks } } := id
  apply hP
  clear hP hf
  have hi3 : s3.inconsistent = false := by
    cases hi : s3.inconsistent
    · rfl
    · unfold updateEliminateLimit at hX; rw [hi] at hX; simp only [↓reduceIte] at hX; rw [← hX, hi] at hc
      exact hc
  subst hX
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := SKey.fields h3
  have hm1 : 1 ≤ (UInt64.ofNat s3.options.eliminateint).toNat := by
    rw [e1, ho, ofNat_toNat_of_lt _ (by have := clampOpt_le o.eliminateint 10 2147483647 (by omega); simp [Options.clamp]; omega)]
    have := clampOpt_ge o.eliminateint 10 2147483647 (by omega); simp [Options.clamp]; omega
  unfold updateEliminateLimit at hf' ⊢
  rw [hi3] at hf' ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hf' ⊢
  have hd := updateConflictLimitDelta_ge s3 s3.options.eliminateint s3.stats.eliminations (kNlogpown · 2) true
    (UInt64.ofNat s3.options.eliminateint)
  generalize s3.updateConflictLimitDelta s3.options.eliminateint s3.stats.eliminations (kNlogpown · 2) true
    (UInt64.ofNat s3.options.eliminateint) = d at hd hf' ⊢
  have hno : (s3.conflictsPlus d).2.overflowed = false := by
    cases hov : (s3.conflictsPlus d).2.overflowed
    · rfl
    · exact absurd (Or.inl hov) hf'
  obtain ⟨c1, c2⟩ := limit_update hm1 hd hno
  generalize s3.conflictsPlus d = R at c1 c2 ⊢
  obtain ⟨lim, s4⟩ := R
  dsimp only at c1 c2 ⊢
  subst c1
  refine ⟨e1, fun hcc => budget_lt_of_rest ?_⟩
  change s4.nConflicts = s.nConflicts at hcc
  unfold budgetRest budgetOther modeTerm restartTerm
  simp only
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, hcc]
  have h1 : Decidable.decide (lim ≤ s.nConflicts) = false := by
    simp only [decide_eq_false_iff_not, UInt64.le_iff_toNat_le, Nat.not_le]
    simp only [UInt64.lt_iff_toNat_lt] at c2; rw [← hcc]; omega
  have h2 : Decidable.decide (s.limits.eliminateConflicts ≤ s.nConflicts) = true := by simpa using hle
  simp only [h1, h2, ind, Bool.false_eq_true, ↓reduceIte]
  omega

end Solver
end LeanKissat
