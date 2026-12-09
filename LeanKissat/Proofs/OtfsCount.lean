import LeanKissat.Proofs.Deduce

/-!
# The counters of on-the-fly strengthening

`analyze_literal` counts the non-root literals of the antecedent (`antecedent_size`) and the
literals of the resolvent (`resolvent_size`). During the deduction the resolvent consists of the
clause tail (literals below the conflict level) and the unresolved conflict-level literals, so
`resolvent_size` is the length of the tail plus the number of unresolved literals (`DCnt`).
-/

namespace LeanKissat
namespace Solver

theorem u32_ofNat_succ (n : Nat) : UInt32.ofNat n + 1 = UInt32.ofNat (n + 1) := by
  rw [UInt32.ofNat_add]; rfl

theorem analyzeLiteral_counters (s : Solver) (lit : Lit) :
    (s.analyzeLiteral lit).2.antecedentSize = s.antecedentSize + (if s.lvl lit ≠ 0 then 1 else 0) ∧
    (s.analyzeLiteral lit).2.resolventSize =
      s.resolventSize + (if s.lvl lit ≠ 0 ∧ s.isAnalyzed (IDX lit) = false then 1 else 0) := by
  unfold analyzeLiteral
  simp only
  by_cases h0 : (s.levelIdx (IDX lit) == 0) = true
  · rw [ite_eq_left h0]
    have h0' := (levelIdx_eq_zero s lit).mp h0
    simp [h0']
  rw [ite_eq_right h0]
  have h0' : s.lvl lit ≠ 0 := fun h => h0 ((levelIdx_eq_zero s lit).mpr h)
  generalize hs1 : ({ s with antecedentSize := s.antecedentSize + 1 } : Solver) = s1
  have a1 : s1.antecedentSize = s.antecedentSize + 1 := by rw [← hs1]
  have r1 : s1.resolventSize = s.resolventSize := by rw [← hs1]
  have i1 : s1.isAnalyzed (IDX lit) = s.isAnalyzed (IDX lit) := by rw [← hs1]; rfl
  by_cases ha : s1.isAnalyzed (IDX lit) = true
  · rw [ite_eq_left ha]
    rw [i1] at ha
    refine ⟨by rw [a1, ite_eq_left h0'], by rw [r1, ite_eq_right (fun h => by rw [ha] at h; exact absurd h.2 (by simp))]; simp⟩
  rw [ite_eq_right ha]
  have ha' : s.isAnalyzed (IDX lit) = false := by rw [← i1]; simpa using ha
  generalize hs2 : s1.pushAnalyzed (IDX lit) = s2
  have a2 : s2.antecedentSize = s.antecedentSize + 1 := by rw [← hs2, ← a1]; rfl
  have r2 : s2.resolventSize = s.resolventSize := by rw [← hs2, ← r1]; rfl
  generalize hs3 : ({ s2 with resolventSize := s2.resolventSize + 1 } : Solver) = s3
  have a3 : s3.antecedentSize = s.antecedentSize + 1 := by rw [← hs3, ← a2]
  have r3 : s3.resolventSize = s.resolventSize + 1 := by rw [← hs3, ← r2]
  have hc : (s.antecedentSize + (if s.lvl lit ≠ 0 then 1 else 0)) = s.antecedentSize + 1 := by
    rw [ite_eq_left h0']
  have hr : (s.resolventSize + (if s.lvl lit ≠ 0 ∧ s.isAnalyzed (IDX lit) = false then 1 else 0)) =
      s.resolventSize + 1 := by rw [ite_eq_left ⟨h0', ha'⟩]
  rw [hc, hr]
  split
  · exact ⟨a3, r3⟩
  · split
    · exact ⟨by rw [← a2], by rw [← r2]⟩
    · exact ⟨by rw [← a2], by rw [← r2]⟩

/-- The resolvent counter: the clause tail and the unresolved conflict-level literals. -/
def DCnt (s : Solver) (unres : Nat) : Prop :=
  s.resolventSize = UInt32.ofNat ((s.clause.view.drop 1).length + unres) ∧ (s.clause.view.drop 1).Nodup

theorem DCnt.analyze {Φ : (Nat → Bool) → Prop} {s0 : Solver} {L : Nat} (hb : DBase Φ s0 L)
    {s : Solver} {t unres : Nat} (h : DInv s0 L s t unres) (hc : DCnt s unres) {x : Lit} (hx : s0.IsFalse x) :
    DCnt (s.analyzeLiteral x).2 (unres + if (s.analyzeLiteral x).1 then 1 else 0) ∧
    (s.analyzeLiteral x).2.antecedentSize = s.antecedentSize + (if s0.lvl x ≠ 0 then 1 else 0) := by
  have hv := hb.valid_false hx
  have hsz : (IDX x).toNat < s.asg.aBits.size := by
    rw [h.af.bitsSize]; have := hb.inv.rsizes.2.1; unfold ValidLit at hv; omega
  obtain ⟨sp1, sp2, sp3, sp4, sp5, -, -⟩ := analyzeLiteral_spec s x hsz
  obtain ⟨c1, c2⟩ := analyzeLiteral_counters s x
  have el : s.lvl x = s0.lvl x := by rw [h.af.lvl]
  have elv : s.level = s0.level := h.af.level
  rw [el] at c1 c2 sp2 sp3
  rw [elv, hb.level] at sp2 sp3
  have hcs := h.csize
  have hdrop : ∀ y, ((s.clause.push y).view.drop 1) = s.clause.view.drop 1 ++ [y] := by
    intro y; rw [U32Vec.view_push, List.drop_append_of_le_length (by simp; omega)]
  refine ⟨⟨?_, ?_⟩, c1⟩
  · rw [c2, hc.1, sp3]
    by_cases hnew : s0.lvl x ≠ 0 ∧ s.isAnalyzed (IDX x) = false
    · rw [ite_eq_left hnew]
      by_cases hL : s0.lvl x = L
      · have hbt : (s.analyzeLiteral x).1 = true := sp2.mpr ⟨hnew.1, hnew.2, hL⟩
        rw [ite_eq_right (fun h' => h'.2.2 hL), hbt, ite_eq_left rfl, u32_ofNat_succ, Nat.add_assoc]
      · have hbf : (s.analyzeLiteral x).1 = false := by
          cases hbv : (s.analyzeLiteral x).1
          · rfl
          · exact absurd (sp2.mp hbv).2.2 hL
        rw [ite_eq_left ⟨hnew.1, hnew.2, hL⟩, hbf, ite_eq_right (by simp), hdrop, u32_ofNat_succ]
        congr 1; simp; omega
    · rw [ite_eq_right hnew]
      have hbf : (s.analyzeLiteral x).1 = false := by
        cases hbv : (s.analyzeLiteral x).1
        · rfl
        · exact absurd ⟨(sp2.mp hbv).1, (sp2.mp hbv).2.1⟩ hnew
      rw [ite_eq_right (fun h' => hnew ⟨h'.1, h'.2.1⟩), hbf, ite_eq_right (by simp)]
      simp
  · rw [sp3]
    split
    · rename_i hcnd
      rw [hdrop]
      apply List.nodup_append.mpr
      refine ⟨hc.2, by simp, fun a ha b hb' e => ?_⟩
      simp at hb'; subst hb'; subst e
      have := (h.tail a ha).2.2.2
      rw [hcnd.2.1] at this; exact absurd this (by simp)
    · exact hc.2

end Solver
end LeanKissat
