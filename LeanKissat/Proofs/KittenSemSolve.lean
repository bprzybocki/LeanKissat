import LeanKissat.Proofs.KittenSemProp
import LeanKissat.Proofs.KittenSemAna
import LeanKissat.Proofs.KittenSemDecide

/-!
# Kitten proofs: the search loop and the semantic invariants

Every step of the search loop of `kitten_solve` keeps the semantic invariant and the original
clauses; without a result it keeps the invariant of the search, the result 10 comes with a model
in the values, and the result 20 with an inconsistent clause or failed assumptions.
-/

namespace LeanKissat
namespace Kitten

/-- The hypothesis on `inconsistent` (kitten.c) used by the search. -/
def IncSem : Prop :=
  ∀ (k : Kitten) (ref : UInt32) (hacc : Acc (WhileR incCont incBody) (k.incMark ref, 0)),
    KS k → k.status = 0 → k.failing = INVALID → k.inconsistent = INVALID → IsClK k ref.toNat →
    KT k → k.level = 0 → RootConf k ref.toNat → KSemU k →
    (k.analyzeInconsistent ref hacc).outOfResources = false →
      KSemU (k.analyzeInconsistent ref hacc) ∧ OrigEq k (k.analyzeInconsistent ref hacc) ∧
        (k.analyzeInconsistent ref hacc).inconsistent ≠ INVALID

theorem StepSem.of_origEq {k0 k : Kitten} {r : Int × Kitten}
    (h1 : k.outOfResources = false → OrigEq k0 k) (hf : r.2.outOfResources = false →
      k.outOfResources = false) (h2 : StepSem k r) : StepSem k0 r := by
  intro hff
  obtain ⟨a1, a2, a3⟩ := h2 hff
  exact ⟨a1, (h1 (hf hff)).trans a2, a3⟩

/-- `inconsistent` (kitten.c) at the root level: the result 20. -/
theorem inc_step (hinc : IncSem) {k : Kitten} {ref : UInt32}
    (hacc : Acc (WhileR incCont incBody) (k.incMark ref, 0)) (h : KS k) (hs : k.status = 0)
    (hfi : k.failing = INVALID) (hin : k.inconsistent = INVALID) (href : IsClK k ref.toNat)
    (hT : k.outOfResources = false → KT k ∧ RootConf k ref.toNat) (h0 : k.level = 0)
    (hsem : k.outOfResources = false → KSemU k)
    (hA : k.outOfResources = true → MAX_REF ≤ k.klauses.size) :
    StepSem k ((20 : Int), k.analyzeInconsistent ref hacc) := by
  intro hff
  obtain ⟨-, -, A, I, L, E, F, e, hFf⟩ := KS.analyzeInconsistent h hs hfi href
    (fun hf => ⟨(hT hf).1, h0, (hT hf).2⟩) hA hacc
  have hf : k.outOfResources = false := hFf (by
    have : (k.analyzeInconsistent ref hacc).outOfResources = F := by rw [e]
    rw [← this]; exact hff)
  obtain ⟨b1, b2, b3⟩ := hinc k ref hacc h hs hfi hin href (hT hf).1 h0 (hT hf).2 (hsem hf) hff
  have hst : (k.analyzeInconsistent ref hacc).status = 0 := by rw [e]; exact hs
  exact ⟨b1, b2, fun e' => by simp at e', fun e' => by simp at e', fun _ hi => absurd hi b3, hst⟩

theorem solveTail_sem (hinc : IncSem) (hfail : FailingSem) (hfl : FailingFlag)
    (k : Kitten) (p : UInt32 × Kitten) (hst : k.status = 0)
    (hfi : k.failing = INVALID) (hin : k.inconsistent = INVALID) (hfk : k.outOfResources = false)
    (hP : KS p.2) (hF : QFrame k p.2) (hcl : p.1 = INVALID ∨ IsClK p.2 p.1.toNat)
    (hpr : p.1 = INVALID → p.2.propagated.toNat = p.2.trail.size)
    (hT : p.2.outOfResources = false → KT p.2 ∧ (p.1 = INVALID ∨ ConflictOK p.2 p.1.toNat))
    (hS : p.2.outOfResources = false →
      KSemU p.2 ∧ OrigEq k p.2 ∧ UnitsTrue p.2 ∧ DecAssm p.2 ∧ AssumeOK p.2 ∧
        (p.1 = INVALID → WI p.2) ∧
        (p.1 ≠ INVALID → WIx p.2 (fun y => p.2.levels[y / 2]! = p.2.level)))
    (hacc : Acc (WhileR incCont incBody) (p.2.incMark p.1, 0))
    (hq : QOK p.2) (hc : p.2.unassigned.toNat = countU p.2.values (p.2.lits / 2))
    (ha : p.2.assumptions.size < 2 ^ 31) (hv : p.2.lits / 2 ≤ 2 ^ 31) :
    StepSem k (if p.1 != INVALID then
        (if p.2.level != 0 then ((0 : Int), p.2.analyze p.1)
          else (20, p.2.analyzeInconsistent p.1 hacc))
      else p.2.decide hq hc ha hv) := by
  have hs2 : p.2.status = 0 := hF.status.trans hst
  have hfi2 : p.2.failing = INVALID := by rw [hF.failing, hfi]
  have hin2 : p.2.inconsistent = INVALID := by rw [hF.inconsistent, hin]
  have hfl0 : k.level ≠ 0 → p.2.outOfResources = false := fun h0 => (hF.flag0 h0).trans hfk
  by_cases hc1 : (p.1 != INVALID) = true
  · rw [ite_eq_left hc1]
    have hp1 : p.1 ≠ INVALID := by simpa using hc1
    by_cases hc2 : (p.2.level != 0) = true
    · rw [ite_eq_left hc2]
      have hl0 : p.2.level ≠ 0 := by simpa using hc2
      have hf2 := hfl0 (by rw [← hF.level]; exact hl0)
      obtain ⟨hkt2, hcf⟩ := hT hf2
      have hcf' : ConflictOK p.2 p.1.toNat := by
        rcases hcf with e | e
        · exact absurd e hp1
        · exact e
      obtain ⟨s1, s2, s3, s4, s5, _, s7⟩ := hS hf2
      intro hff
      obtain ⟨a1, a2, a3⟩ := analyze_sem hP hs2 hkt2 hl0 hcf' s1 (s7 hp1) s3 s4 s5 hff
      exact ⟨a1, s2.trans a2, fun _ => a3, fun e => by simp at e, fun e => by simp at e,
        (KS.analyze hP hs2 hkt2 hl0 hcf').2.1⟩
    · rw [ite_eq_right hc2]
      have hl0 : p.2.level = 0 := by simpa using hc2
      have href : IsClK p.2 p.1.toNat := by
        rcases hcl with e | e
        · exact absurd e hp1
        · exact e
      have hrc : p.2.outOfResources = false → KT p.2 ∧ RootConf p.2 p.1.toNat := fun hf => by
        obtain ⟨hkt2, hcf⟩ := hT hf
        rcases hcf with e | e
        · exact absurd e hp1
        · exact ⟨hkt2, e.1, e.2.1⟩
      refine StepSem.of_origEq (fun hf => (hS hf).2.1) ?_ (inc_step hinc hacc hP hs2 hfi2 hin2 href
        hrc hl0 (fun hf => (hS hf).1) (fun hf => hF.flagA hfk hf))
      intro hff
      obtain ⟨-, -, A, I, L, E, F, e, hFf⟩ := KS.analyzeInconsistent hP hs2 hfi2 href
        (fun hf => ⟨(hrc hf).1, hl0, (hrc hf).2⟩) (fun hf => hF.flagA hfk hf) hacc
      apply hFf
      have : (p.2.analyzeInconsistent p.1 hacc).outOfResources = F := by rw [e]
      rw [← this]; exact hff
  · rw [ite_eq_right hc1]
    have hp1 : p.1 = INVALID := by simpa using hc1
    refine StepSem.of_origEq (fun hf => (hS hf).2.1) (decide_flag hfl p.2 hq hc ha hv hP)
      (decide_sem hfail hfl p.2 hq hc ha hv hP hs2 (fun hf => (hT hf).1) (hpr hp1) hin2 hfi2
        (fun hf => (hS hf).1) (fun hf => ?_))
    obtain ⟨_, _, s3, s4, s5, s6, _⟩ := hS hf
    exact ⟨s6 hp1, s4, s5, s3⟩

/-- A step of the search loop of `kitten_solve` (kitten.c) from a search state with the semantic
  invariant. -/
theorem solveStep_sem (hinc : IncSem) (hfail : FailingSem) (hfl : FailingFlag)
    (s : Int × Kitten) (hc : solveCont s = true) (h : SInv s) (hsem : KSemU s.2)
    (hS : SearchSem s.2) : StepSem s.2 (solveStep s hc h) := by
  have h0 := solveCont_true hc
  have hI := h.2.2.2.2 h0.1
  have hp := KS.accProp h.1 hI.1
  have hP := KS.propagate h.1 hI.1 hp
  have hkt := (hI.2.2 h0.2).2
  have hT := KT.propagate h.1 hI.1 (fun hf => (hI.2.2 hf).2) hp
  have hPS := propagate_sem h.1 hI.1 hkt hsem hp hS.wi hS.units hS.dec hS.assume
  exact solveTail_sem hinc hfail hfl s.2 (s.2.propagate hp) hI.1 hI.2.1 (hI.2.2 h0.2).1 h0.2
    hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.2 hT hPS (KS.accInc hP.1 (s.2.propagate hp).1)
    (hP.2.1.qok hkt.qok) (hP.2.1.counter hkt.counter) hP.1.assumptions_size
    (Nat.le_trans (Nat.div_le_div_right hP.1.lits_le_pow) (by decide))

/-! ### The start of the search -/

/-- At the root level, the trail decisions condition and the assumptions condition hold. -/
theorem decAssm_root {k : Kitten} (hkt : KT k) (h0 : k.level = 0) : DecAssm k := by
  intro i hi hl
  have := hkt.level_le i hi
  rw [h0] at this
  exact absurd (UInt32.le_zero_iff.mp this) hl

theorem assumeOK_root {k : Kitten} (h0 : k.level = 0) : AssumeOK k := by
  intro i _ hl
  rw [h0] at hl
  exact absurd hl (by simp)

/-- `propagate_units` (kitten.c) at the start of the search, with all values unassigned. -/
theorem propagateUnits_sem (hinc : IncSem) (k : Kitten) (h : KS k) (hs : k.status = 0)
    (hfi : k.failing = INVALID) (hfk : k.outOfResources = false) (hkt : KT k) (h0 : k.level = 0)
    (hsem : KSemU k) (hwi : WI k) : StepSem k (k.propagateUnits h hs) := by
  unfold propagateUnits
  by_cases hi : (k.inconsistent != INVALID) = true
  · rw [ite_eq_left hi]
    have hi' : k.inconsistent ≠ INVALID := by simpa using hi
    exact fun _ => ⟨hsem, OrigEq.refl _, fun e => by simp at e, fun e => by simp at e,
      fun _ e => absurd e hi', hs⟩
  rw [ite_eq_right hi]
  have hin : k.inconsistent = INVALID := by simpa using hi
  by_cases hu : (k.units.size == 0) = true
  · rw [ite_eq_left hu]
    have hu0 : k.units.size = 0 := by simpa using hu
    refine fun _ => ⟨hsem, OrigEq.refl _, fun _ => ⟨hwi, decAssm_root hkt h0, assumeOK_root h0,
      fun u hu' => ?_⟩, fun e => by simp at e, fun e => by simp at e, hs⟩
    obtain ⟨i, hi, _⟩ := Array.getElem_of_mem hu'
    dsimp only at hi; omega
  rw [ite_eq_right hu]
  obtain ⟨r1, r2, r3⟩ := KS.unitsLoop k 0 h hs
  have rT := KT.unitsLoop k 0 h hs h0 (fun _ => hkt)
  have hs1 : (k.unitsLoop 0).1.status = 0 := r2.status.trans hs
  have hfi1 : (k.unitsLoop 0).1.failing = INVALID := by rw [r2.failing, hfi]
  have hin1 : (k.unitsLoop 0).1.inconsistent = INVALID := by rw [r2.inconsistent, hin]
  have hl1 : (k.unitsLoop 0).1.level = 0 := by rw [r2.level, h0]
  have rS := unitsLoop_sem k 0 h hs h0 hkt hsem hwi (fun i hi => absurd hi (Nat.not_lt_zero _))
  by_cases hr : ((k.unitsLoop 0).2 != INVALID) = true
  · rw [ite_eq_left hr]
    have hr' : (k.unitsLoop 0).2 ≠ INVALID := by simpa using hr
    have href : IsClK (k.unitsLoop 0).1 (k.unitsLoop 0).2.toNat := by
      rcases r3 with e | e
      · exact absurd e hr'
      · exact e
    have hrc : (k.unitsLoop 0).1.outOfResources = false →
        KT (k.unitsLoop 0).1 ∧ RootConf (k.unitsLoop 0).1 (k.unitsLoop 0).2.toNat := fun hf => by
      rcases (rT hf).2 with e | e
      · exact absurd e hr'
      · exact ⟨(rT hf).1, e⟩
    refine StepSem.of_origEq (fun hf => (rS hf).2.1) ?_ (inc_step hinc _ r1 hs1 hfi1 hin1 href
      hrc hl1 (fun hf => (rS hf).1) (fun hf => r2.flagA hfk hf))
    intro hff
    obtain ⟨-, -, A, I, L, E, F, e, hFf⟩ := KS.analyzeInconsistent r1 hs1 hfi1 href
      (fun hf => ⟨(hrc hf).1, hl1, (hrc hf).2⟩) (fun hf => r2.flagA hfk hf) (KS.accInc r1 _)
    apply hFf
    have : ((k.unitsLoop 0).1.analyzeInconsistent (k.unitsLoop 0).2
        (KS.accInc r1 _)).outOfResources = F := by rw [e]
    rw [← this]; exact hff
  rw [ite_eq_right hr]
  have hr' : (k.unitsLoop 0).2 = INVALID := by simpa using hr
  have hp := KS.accProp r1 hs1
  obtain ⟨p1, p2, p3, _, p5⟩ := KS.propagate r1 hs1 hp
  have pT := KT.propagate r1 hs1 (fun hf => (rT hf).1) hp
  have hq : QFrame k ((k.unitsLoop 0).1.propagate hp).2 := r2.toQFrame.trans p2
  have hf1 : ((k.unitsLoop 0).1.propagate hp).2.outOfResources = false →
      (k.unitsLoop 0).1.outOfResources = false := flag_of_frame p2
  have pS : ((k.unitsLoop 0).1.propagate hp).2.outOfResources = false →
      OrigEq k (k.unitsLoop 0).1 ∧
      (KSemU ((k.unitsLoop 0).1.propagate hp).2 ∧
        OrigEq (k.unitsLoop 0).1 ((k.unitsLoop 0).1.propagate hp).2 ∧
        UnitsTrue ((k.unitsLoop 0).1.propagate hp).2 ∧ DecAssm ((k.unitsLoop 0).1.propagate hp).2 ∧
        AssumeOK ((k.unitsLoop 0).1.propagate hp).2 ∧
        (((k.unitsLoop 0).1.propagate hp).1 = INVALID → WI ((k.unitsLoop 0).1.propagate hp).2) ∧
        (((k.unitsLoop 0).1.propagate hp).1 ≠ INVALID →
          WIx ((k.unitsLoop 0).1.propagate hp).2 (fun y => ((k.unitsLoop 0).1.propagate hp).2.levels[y / 2]! =
            ((k.unitsLoop 0).1.propagate hp).2.level))) := fun hf => by
    obtain ⟨u1, u2, u3, u4⟩ := rS (hf1 hf)
    have hkt1 := (rT (hf1 hf)).1
    exact ⟨u2, propagate_sem r1 hs1 hkt1 u1 hp u3 (u4 hr') (decAssm_root hkt1 hl1)
      (assumeOK_root hl1) hf⟩
  by_cases hp0 : (((k.unitsLoop 0).1.propagate hp).1 == INVALID) = true
  · rw [ite_eq_left hp0]
    have hp0' : ((k.unitsLoop 0).1.propagate hp).1 = INVALID := by simpa using hp0
    intro hff
    obtain ⟨o, s1, s2, s3, s4, s5, s6, _⟩ := pS hff
    exact ⟨s1, o.trans s2, fun _ => ⟨s6 hp0', s4, s5, s3⟩, fun e => by simp at e,
      fun e => by simp at e, hq.status.trans hs⟩
  · rw [ite_eq_right hp0]
    have hp0' : ((k.unitsLoop 0).1.propagate hp).1 ≠ INVALID := by simpa using hp0
    have href : IsClK ((k.unitsLoop 0).1.propagate hp).2
        ((k.unitsLoop 0).1.propagate hp).1.toNat := by
      rcases p3 with e | e
      · exact absurd e hp0'
      · exact e
    have hrc : ((k.unitsLoop 0).1.propagate hp).2.outOfResources = false →
        KT ((k.unitsLoop 0).1.propagate hp).2 ∧
          RootConf ((k.unitsLoop 0).1.propagate hp).2 ((k.unitsLoop 0).1.propagate hp).1.toNat :=
      fun hf => by
        obtain ⟨t1, t2⟩ := pT hf
        rcases t2 with e | e
        · exact absurd e hp0'
        · exact ⟨t1, e.1, e.2.1⟩
    have hl2 : ((k.unitsLoop 0).1.propagate hp).2.level = 0 := by rw [hq.level, h0]
    refine StepSem.of_origEq (fun hf => (pS hf).1.trans (pS hf).2.2.1) ?_
      (inc_step hinc _ p1 (hq.status.trans hs) (by rw [hq.failing, hfi])
        (by rw [hq.inconsistent, hin]) href hrc hl2 (fun hf => (pS hf).2.1)
        (fun hf => hq.flagA hfk hf))
    intro hff
    obtain ⟨-, -, A, I, L, E, F, e, hFf⟩ := KS.analyzeInconsistent p1 (hq.status.trans hs)
      (by rw [hq.failing, hfi]) href (fun hf => ⟨(hrc hf).1, hl2, (hrc hf).2⟩)
      (fun hf => hq.flagA hfk hf) (KS.accInc p1 _)
    apply hFf
    have : (((k.unitsLoop 0).1.propagate hp).2.analyzeInconsistent
        ((k.unitsLoop 0).1.propagate hp).1 (KS.accInc p1 _)).outOfResources = F := by rw [e]
    rw [← this]; exact hff

/-! ### The search loop -/

/-- The search loop of `kitten_solve` (kitten.c) keeps the semantic facts of its results. -/
theorem solveLoop_sem (hinc : IncSem) (hfail : FailingSem) (hfl : FailingFlag) (k1 : Kitten)
    (r : Int × Kitten) (hr : SInv r) (hs : StepSem k1 r) :
    StepSem k1 (kwhileI solveCont SInv solveStep solveStep_inv r hr (solveAcc r)) :=
  (kwhileI_inv solveCont SInv solveStep solveStep_inv (StepSem k1)
    (fun s hc hp hI => by
      have h0 := solveCont_true hc
      obtain ⟨a1, a2, a3, -⟩ := hI h0.2
      exact StepSem.of_origEq (fun _ => a2) (fun _ => h0.2)
        (solveStep_sem hinc hfail hfl s hc hp a1 (a3 h0.1)))
    r hr (solveAcc r) hs).1

/-! ### The end of `kitten_solve` -/

/-- The semantic invariant carries over to a state with a status other than 21 that reads the
  same clauses, values, units and inconsistent clause, from a state with a status other than 21,
  if in status 20 the failed assumptions are as in `FailP`. -/
theorem KSemU.setStatus {k k' : Kitten} (h : KSemU k) (hs : k.status ≠ 21)
    (ha : k'.antecedents = k.antecedents) (hkl : k'.klauses = k.klauses)
    (hv : k'.values = k.values) (hl : k'.levels = k.levels) (hr : k'.reasons = k.reasons)
    (hu : k'.units = k.units) (hi : k'.inconsistent = k.inconsistent)
    (he : k'.endOriginalRef = k.endOriginalRef) (hlits : k'.lits = k.lits)
    (hs' : k'.status ≠ 21) (hf : (k'.status = 20 ∨ k'.status = 21) → FailP k') : KSemU k' := by
  have hroot : ∀ v, v < k'.lits / 2 → k'.values[2 * v]! ≠ 0 → k'.levels[v]! = 0 →
      RootOK k' v := by
    intro v h1 h2 h3
    rw [hlits] at h1; rw [hv] at h2; rw [hl] at h3
    obtain ⟨o1, o2, o3, o4, o5⟩ := h.root v h1 h2 h3
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hr]
    · rw [hu]; exact o1
    · show IsCl k'.antecedents k'.klauses _; rw [ha, hkl]; exact o2
    · rw [hkl]; exact o3
    · rw [hkl]; exact o4
    · rw [hkl, hv]; exact o5
  refine ⟨?_, ?_, ?_, hroot, ?_, ?_, ?_, ?_, ?_, fun hs2 hin => hf hs2 hin, fun e => absurd e hs'⟩
  · rw [ha, hkl]; exact h.sound
  · rw [ha, hkl]; exact h.antSound
  · rw [ha, hkl]; exact h.antNE
  · rw [hi, ha, hkl]; exact h.inc
  · rw [ha, hi, hkl]; exact h.incAnt
  · intro c hc; rw [hi, hkl]
    have : IsClK k c := by
      have h' : IsCl k'.antecedents k'.klauses c := hc
      rw [ha, hkl] at h'; exact h'
    exact h.empty c this
  · intro c hc; rw [he, hkl]
    have : IsClK k c := by
      have h' : IsCl k'.antecedents k'.klauses c := hc
      rw [ha, hkl] at h'; exact h'
    exact h.origLt c this
  · intro _ c hc
    have : IsClK k c := by
      have h' : IsCl k'.antecedents k'.klauses c := hc
      rw [ha, hkl] at h'; exact h'
    show (k'.klauses[c + 2]! &&& CORE_FLAG != 0) = false
    rw [hkl]; exact h.noCore hs c this

end Kitten
end LeanKissat
