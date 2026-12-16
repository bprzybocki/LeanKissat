import LeanKissat.Proofs.CompactP
import LeanKissat.Proofs.CompactSweepLoop

/-!
# `kissat_finalize_compacting`

Specifications of the parts of `finalizeCompactingP`.
-/

namespace LeanKissat
namespace Solver
open Arena

/-- The export map after the first loop of `finalizeCompactingP`. -/
def clearExport (s : Solver) : U32Vec := Id.run do
  let mut ex := s.exportMap
  let mut first := true
  for i in [0:s.vars.toNat] do
    let f := s.varFlags (UInt32.ofNat i)
    if f &&& VarFlags.fixed != 0 && first then first := false
    else if f &&& VarFlags.active == 0 then
      ex := ex.set! i 0
  return ex

/-- `finalizeCompactingP` after the first loop. -/
noncomputable def finTail (s : Solver) (vars : UInt32) (mfixed : Lit) : Solver :=
  let s := s.compactTrail
  let s := s.compactLiteralsLoop
  let s := if mfixed != INVALID_LIT then s.compactUnits mfixed else s
  let s := s.compactQueueP
  let s := s.compactSweepSchedule
  let s := s.compactScores vars
  let s := s.compactFrames
  let s := s.compactExport vars
  let s := s.compactBestAndTargetValues vars
  let s := { s with vars := vars }
  s.decreaseSize

theorem finalize_eq (s : Solver) (vars : UInt32) (mfixed : Lit) (h : vars ≠ s.vars) :
    s.finalizeCompactingP vars mfixed = finTail { s with exportMap := clearExport s } vars mfixed := by
  unfold finalizeCompactingP finTail clearExport
  simp only [beq_iff_eq, h, ite_false, Id.run]
  split <;> rfl

theorem finalize_eq_self (s : Solver) (mfixed : Lit) : s.finalizeCompactingP s.vars mfixed = s := by
  unfold finalizeCompactingP; simp [Id.run]; rfl


/-! ### The first loop: clearing the exports of the dropped variables -/

theorem clearExport_spec (s : Solver) (hn : s.vars.toNat < 2 ^ 30) :
    ∀ j, (clearExport s).get! j =
      if j < s.vars.toNat ∧ firstF s.flags j = false ∧ actF s.flags j = false then 0 else s.exportMap.get! j := by
  unfold clearExport
  dsimp only [Id.run]
  have key := forIn_range_yield (fun i (st : U32Vec × Bool) => st.2 = !anyFixed s.flags i ∧
      ∀ j, st.1.get! j = if j < i ∧ firstF s.flags j = false ∧ actF s.flags j = false then 0 else s.exportMap.get! j)
    s.vars.toNat (fun i (__s : U32Vec × Bool) =>
          if (s.varFlags (UInt32.ofNat i) &&& VarFlags.fixed != 0 && __s.snd) = true then
            pure (ForInStep.yield (__s.fst, false))
          else
            if (s.varFlags (UInt32.ofNat i) &&& VarFlags.active == 0) = true then
              pure (ForInStep.yield (__s.fst.set! i 0, __s.snd))
            else pure (ForInStep.yield (__s.fst, __s.snd)))
    (fun i st hi hst => by
      obtain ⟨ex, first⟩ := st
      obtain ⟨h1, h2⟩ := hst
      dsimp only at h1 h2 ⊢
      have hjn : (UInt32.ofNat i).toNat = i := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
      have hfx : (s.varFlags (UInt32.ofNat i) &&& VarFlags.fixed != 0) = fixF s.flags i := by
        simp only [varFlags, hjn]; rfl
      have hac : (s.varFlags (UInt32.ofNat i) &&& VarFlags.active == 0) = !actF s.flags i := by
        simp only [varFlags, hjn, actF, bne, Bool.not_not]
      rw [hfx, hac, h1]
      by_cases hf : (fixF s.flags i && !anyFixed s.flags i) = true
      · rw [ite_eq_left hf]
        refine ⟨_, rfl, by rw [anyFixed_succ]; simp at hf; simp [hf.1], fun j => ?_⟩
        rw [h2 j]
        have hfi : firstF s.flags i = true := hf
        by_cases e : j = i
        · subst e; rw [ite_eq_right (by omega), ite_eq_right (by rw [hfi]; simp)]
        · by_cases e2 : j < i
          · simp only [e2, true_and, show j < i + 1 by omega]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right hf]
        have hfi : firstF s.flags i = false := by simpa [firstF] using hf
        have hany : (!anyFixed s.flags (i + 1)) = !anyFixed s.flags i := by
          rw [anyFixed_succ]; cases ha : anyFixed s.flags i <;> simp_all
        by_cases ha : (!actF s.flags i) = true
        · rw [ite_eq_left ha]
          refine ⟨_, rfl, hany.symm, fun j => ?_⟩
          rw [U32Vec.get!_set!]
          have hai : actF s.flags i = false := by simpa using ha
          by_cases e : j = i
          · subst e
            have hR : (if j < j + 1 ∧ firstF s.flags j = false ∧ actF s.flags j = false then (0 : UInt32)
                else s.exportMap.get! j) = 0 := ite_eq_left ⟨by omega, hfi, hai⟩
            rw [hR]
            by_cases hsz : j < ex.size
            · rw [ite_eq_left ⟨rfl, hsz⟩]
            · rw [ite_eq_right (fun h => hsz h.2), U32Vec.get!_eq, dite_eq_right hsz]
          · rw [ite_eq_right (fun h => e h.1.symm), h2 j]
            by_cases e2 : j < i
            · simp only [e2, true_and, show j < i + 1 by omega]
            · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        · rw [ite_eq_right ha]
          refine ⟨_, rfl, hany.symm, fun j => ?_⟩
          rw [h2 j]
          have hai : actF s.flags i = true := by simpa using ha
          by_cases e : j = i
          · subst e; rw [ite_eq_right (by omega), ite_eq_right (by rw [hai]; simp)]
          · by_cases e2 : j < i
            · simp only [e2, true_and, show j < i + 1 by omega]
            · rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    (s.exportMap, true) ⟨by simp [anyFixed], fun j => by simp⟩
  intro j
  exact key.2 j


/-! ### `compact_trail` -/

theorem mapLiteral_asg (s : Solver) (a : Asg) : ({ s with asg := a } : Solver).mapLiteral = s.mapLiteral := rfl

theorem get!_eq_view_getElem (T : U32Vec) {j : Nat} (hj : j < T.size) :
    T.get! j = T.view[j]'(by simpa using hj) := by
  rw [U32Vec.get!_eq_view, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj)]; rfl

theorem idx_inj_of_nodup (T : U32Vec) (h : (T.view.map IDX).Nodup) {j j' : Nat} (hj : j < T.size) (hj' : j' < T.size)
    (e : IDX (T.get! j) = IDX (T.get! j')) : j = j' := by
  have hp := List.pairwise_iff_getElem.mp h
  have g : ∀ k (hk : k < T.size), (T.view.map IDX)[k]'(by simpa using hk) = IDX (T.get! k) := by
    intro k hk; rw [List.getElem_map, get!_eq_view_getElem T hk]
  rcases Nat.lt_trichotomy j j' with h1 | h1 | h1
  · exfalso; exact hp j j' (by simpa using hj) (by simpa using hj') h1 (by rw [g j hj, g j' hj', e])
  · exact h1
  · exfalso; exact hp j' j (by simpa using hj') (by simpa using hj) h1 (by rw [g j hj, g j' hj', e])

open Classical in
/-- The result of `compactTrail`. -/
def CTOut (s : Solver) (t : Solver) : Prop :=
  ∃ T R : U32Vec, t = { s with asg := { s.asg with trail := T, aReason := R } } ∧
      T.size = s.asg.trail.size ∧ (∀ i < s.asg.trail.size, T.get! i = s.mapLiteral (s.asg.trail.get! i)) ∧
      R.size = s.asg.aReason.size ∧
      ∀ v, R.get! v = if (∃ i < s.asg.trail.size, (IDX (s.asg.trail.get! i)).toNat = v) ∧
          (s.asg.aBits.get! v &&& ABits.binary != 0) then s.mapLiteral (s.asg.aReason.get! v)
        else s.asg.aReason.get! v

open Classical in
/-- `compactTrail`: the trail literals and the binary reasons of the trail variables are mapped. -/
theorem compactTrail_spec (s : Solver) (hnd : (s.asg.trail.view.map IDX).Nodup)
    (hrs : ∀ i < s.asg.trail.size, (IDX (s.asg.trail.get! i)).toNat < s.asg.aReason.size) :
    CTOut s s.compactTrail := by
  unfold compactTrail
  simp only [mapLiteral_asg]
  dsimp only [Id.run]
  let n := s.asg.trail.size
  refine id_bind_inv (Q := fun a : Asg => ∃ T R : U32Vec, a = { s.asg with trail := T, aReason := R } ∧
      T.size = n ∧ (∀ i < n, T.get! i = s.mapLiteral (s.asg.trail.get! i)) ∧ R.size = s.asg.aReason.size ∧
      ∀ v, R.get! v = if (∃ i < n, (IDX (s.asg.trail.get! i)).toNat = v) ∧
          (s.asg.aBits.get! v &&& ABits.binary != 0) then s.mapLiteral (s.asg.aReason.get! v)
        else s.asg.aReason.get! v) (P := CTOut s) ?_ (fun a ⟨T, R, e, h⟩ => ⟨T, R, by subst e; rfl, h⟩)
  have key := forIn_range_yield (fun i (a : Asg) => ∃ T R : U32Vec, a = { s.asg with trail := T, aReason := R } ∧
      T.size = n ∧ (∀ j < n, T.get! j = if j < i then s.mapLiteral (s.asg.trail.get! j) else s.asg.trail.get! j) ∧
      R.size = s.asg.aReason.size ∧
      ∀ v, R.get! v = if (∃ j < i, j < n ∧ (IDX (s.asg.trail.get! j)).toNat = v) ∧
          (s.asg.aBits.get! v &&& ABits.binary != 0) then s.mapLiteral (s.asg.aReason.get! v)
        else s.asg.aReason.get! v) n
    (fun i (__s : Asg) =>
          if (__s.aBits.get! (IDX (__s.trail.get! i)).toNat &&& ABits.binary == 0) = true then
            pure (ForInStep.yield { __s with trail := __s.trail.set! i (s.mapLiteral (__s.trail.get! i)) })
          else
            pure (ForInStep.yield { __s with trail := __s.trail.set! i (s.mapLiteral (__s.trail.get! i)), aReason := __s.aReason.set! (IDX (__s.trail.get! i)).toNat (s.mapLiteral (__s.aReason.get! (IDX (__s.trail.get! i)).toNat)) }))
    (fun i a hi ⟨T, R, ea, hT1, hT2, hR1, hR2⟩ => by
      subst ea
      dsimp only
      have hti : T.get! i = s.asg.trail.get! i := by rw [hT2 i hi, ite_eq_right (by omega)]
      rw [hti]
      have hnew : ∀ j < n, (T.set! i (s.mapLiteral (s.asg.trail.get! i))).get! j =
          if j < i + 1 then s.mapLiteral (s.asg.trail.get! j) else s.asg.trail.get! j := by
        intro j hj
        rw [U32Vec.get!_set!]
        by_cases e : i = j
        · subst e; rw [ite_eq_left ⟨rfl, by rw [hT1]; exact hj⟩, ite_eq_left (by omega)]
        · rw [ite_eq_right (fun h => e h.1), hT2 j hj]
          by_cases e2 : j < i
          · rw [ite_eq_left e2, ite_eq_left (by omega)]
          · rw [ite_eq_right e2, ite_eq_right (by omega)]
      split
      · rename_i hb
        refine ⟨_, rfl, _, R, rfl, by rw [U32Vec.size_set!, hT1], hnew, hR1, fun v => ?_⟩
        rw [hR2 v]
        by_cases e : (IDX (s.asg.trail.get! i)).toNat = v
        · subst e
          have hb' : (s.asg.aBits.get! (IDX (s.asg.trail.get! i)).toNat &&& ABits.binary != 0) = false := by
            simpa using hb
          rw [ite_eq_right (by rw [hb']; simp), ite_eq_right (by rw [hb']; simp)]
        · have : (∃ j < i, j < n ∧ (IDX (s.asg.trail.get! j)).toNat = v) ↔
              (∃ j < i + 1, j < n ∧ (IDX (s.asg.trail.get! j)).toNat = v) := by
            constructor
            · rintro ⟨j, h1, h2, h3⟩; exact ⟨j, by omega, h2, h3⟩
            · rintro ⟨j, h1, h2, h3⟩
              refine ⟨j, ?_, h2, h3⟩
              rcases Nat.lt_or_ge j i with h | h
              · exact h
              · have : j = i := by omega
                subst this; exact absurd h3 e
          simp only [this]
      · rename_i hb
        refine ⟨_, rfl, _, _, rfl, by rw [U32Vec.size_set!, hT1], hnew, by rw [U32Vec.size_set!, hR1], fun v => ?_⟩
        have hb' : (s.asg.aBits.get! (IDX (s.asg.trail.get! i)).toNat &&& ABits.binary != 0) = true := by
          simpa using hb
        -- the reason of the variable of `trail[i]` was not mapped before
        have hfresh : ¬ ∃ j < i, j < n ∧ (IDX (s.asg.trail.get! j)).toNat = (IDX (s.asg.trail.get! i)).toNat := by
          rintro ⟨j, h1, h2, h3⟩
          have := idx_inj_of_nodup s.asg.trail hnd h2 hi (UInt32.toNat_inj.mp h3); omega
        have hRi : R.get! (IDX (s.asg.trail.get! i)).toNat = s.asg.aReason.get! (IDX (s.asg.trail.get! i)).toNat := by
          rw [hR2, ite_eq_right (fun h => hfresh h.1)]
        rw [hRi, U32Vec.get!_set!]
        by_cases e : (IDX (s.asg.trail.get! i)).toNat = v
        · subst e
          by_cases hsz : (IDX (s.asg.trail.get! i)).toNat < R.size
          · rw [ite_eq_left ⟨rfl, hsz⟩, ite_eq_left ⟨⟨i, by omega, hi, rfl⟩, hb'⟩]
          · exfalso; exact hsz (by rw [hR1]; exact hrs i hi)
        · rw [ite_eq_right (fun h => e h.1), hR2 v]
          have : (∃ j < i, j < n ∧ (IDX (s.asg.trail.get! j)).toNat = v) ↔
              (∃ j < i + 1, j < n ∧ (IDX (s.asg.trail.get! j)).toNat = v) := by
            constructor
            · rintro ⟨j, h1, h2, h3⟩; exact ⟨j, by omega, h2, h3⟩
            · rintro ⟨j, h1, h2, h3⟩
              refine ⟨j, ?_, h2, h3⟩
              rcases Nat.lt_or_ge j i with h | h
              · exact h
              · have : j = i := by omega
                subst this; exact absurd h3 e
          simp only [this])
    s.asg ⟨s.asg.trail, s.asg.aReason, rfl, rfl, fun j _ => by simp, rfl, fun v => by simp⟩
  obtain ⟨T, R, ea, hT1, hT2, hR1, hR2⟩ := key
  refine ⟨T, R, ea, hT1, fun i hi => by rw [hT2 i hi, ite_eq_left hi], hR1, fun v => by
    rw [hR2 v]; congr 1; apply propext; constructor
    · rintro ⟨⟨j, h1, h2, h3⟩, h4⟩; exact ⟨⟨j, h2, h3⟩, h4⟩
    · rintro ⟨⟨j, h2, h3⟩, h4⟩; exact ⟨⟨j, h2, h2, h3⟩, h4⟩⟩


/-! ### The `compact_literal` loop -/

/-- The loop of `compactLiteralsLoop` with the literal map `M`. -/
def cllLoop (M : Lit → Lit) (n : Nat) (a0 : Asg) (flags0 : U32Vec) (best0 target0 : ByteArray) :
    Asg × U32Vec × ByteArray × ByteArray := Id.run do
  let mut a := a0
  let mut flags := flags0
  let mut best := best0
  let mut target := target0
  for i in [0:n] do
    let srcLit := LIT (UInt32.ofNat i)
    let dstLit := M srcLit
    if dstLit == INVALID_LIT || srcLit == dstLit then continue
    let dst := (IDX dstLit).toNat
    let src := i
    a := { a with
      aLevel := a.aLevel.set! dst (a.aLevel.get! src)
      aTrail := a.aTrail.set! dst (a.aTrail.get! src)
      aReason := a.aReason.set! dst (a.aReason.get! src)
      aBits := a.aBits.set! dst (a.aBits.get! src)
      phaseSaved := a.phaseSaved.set! dst (a.phaseSaved.get! src)
      values := (a.values.set! dstLit.toNat (a.values.get! srcLit.toNat)).set!
        (NOT dstLit).toNat (a.values.get! (NOT srcLit).toNat) }
    flags := flags.set! dst (flags.get! src)
    best := best.set! dst (best.get! src)
    target := target.set! dst (target.get! src)
  return (a, flags, best, target)

theorem compactLiteralsLoop_eq (s : Solver) :
    s.compactLiteralsLoop =
      { s with asg := (cllLoop s.mapLiteral s.vars.toNat s.asg s.flags s.phaseBest s.phaseTarget).1,
               flags := (cllLoop s.mapLiteral s.vars.toNat s.asg s.flags s.phaseBest s.phaseTarget).2.1,
               phaseBest := (cllLoop s.mapLiteral s.vars.toNat s.asg s.flags s.phaseBest s.phaseTarget).2.2.1,
               phaseTarget := (cllLoop s.mapLiteral s.vars.toNat s.asg s.flags s.phaseBest s.phaseTarget).2.2.2 } := rfl


/-- A per-variable array after copying the moved variables `[0, k)` to their targets. -/
def CopyU (V : Nat → Prop) (t : Nat → Nat) (A0 A : U32Vec) (k : Nat) : Prop :=
  A.size = A0.size ∧ (∀ i < k, V i → A.get! (t i) = A0.get! i) ∧ ∀ y, k ≤ y → A.get! y = A0.get! y

def CopyB (V : Nat → Prop) (t : Nat → Nat) (A0 A : ByteArray) (k : Nat) : Prop :=
  A.size = A0.size ∧ (∀ i < k, V i → A.get! (t i) = A0.get! i) ∧ ∀ y, k ≤ y → A.get! y = A0.get! y

/-- The literal-indexed values after copying. -/
def CopyL (V : Nat → Prop) (t : Nat → Nat) (A0 A : ByteArray) (k : Nat) : Prop :=
  A.size = A0.size ∧ (∀ i < k, V i → A.get! (2 * t i) = A0.get! (2 * i) ∧ A.get! (2 * t i + 1) = A0.get! (2 * i + 1)) ∧
    ∀ y, 2 * k ≤ y → A.get! y = A0.get! y

/-- The facts about the targets used by the copy loop. -/
structure CopyT (V : Nat → Prop) (t : Nat → Nat) : Prop where
  le : ∀ i, V i → t i ≤ i
  mono : ∀ i i', V i → V i' → i < i' → t i < t i'

theorem CopyU.step {V : Nat → Prop} {t : Nat → Nat} {A0 A : U32Vec} {k : Nat} (hT : CopyT V t) (h : CopyU V t A0 A k)
    (hk : V k) : CopyU V t A0 (A.set! (t k) (A.get! k)) (k + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hlt := hT.le k hk
  refine ⟨by rw [U32Vec.size_set!, h1], fun i hi hv => ?_, fun y hy => ?_⟩
  · rw [U32Vec.get!_set!]
    by_cases e : i = k
    · subst e
      split
      · exact h3 i (Nat.le_refl _)
      · rename_i hc
        have hsz : ¬ t i < A.size := fun h' => hc ⟨rfl, h'⟩
        rw [U32Vec.get!_eq, dite_eq_right hsz, U32Vec.get!_eq A0, dite_eq_right (by rw [← h1]; omega)]
    · have hik : i < k := by omega
      have := hT.mono i k hv hk hik
      rw [ite_eq_right (fun h' => by omega)]; exact h2 i hik hv
  · rw [U32Vec.get!_set!, ite_eq_right (fun h' => by omega)]; exact h3 y (by omega)

theorem CopyB.step {V : Nat → Prop} {t : Nat → Nat} {A0 A : ByteArray} {k : Nat} (hT : CopyT V t) (h : CopyB V t A0 A k)
    (hk : V k) : CopyB V t A0 (A.set! (t k) (A.get! k)) (k + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hlt := hT.le k hk
  refine ⟨by rw [ByteArray.size_set!', h1], fun i hi hv => ?_, fun y hy => ?_⟩
  · rw [ByteArray.get!_set!]
    by_cases e : i = k
    · subst e
      split
      · exact h3 i (Nat.le_refl _)
      · rename_i hc
        have hsz : ¬ t i < A.size := fun h' => hc ⟨rfl, h'⟩
        rw [ByteArray.get!_oob _ _ hsz, ByteArray.get!_oob _ _ (by rw [← h1]; omega)]
    · have hik : i < k := by omega
      have := hT.mono i k hv hk hik
      rw [ite_eq_right (fun h' => by omega)]; exact h2 i hik hv
  · rw [ByteArray.get!_set!, ite_eq_right (fun h' => by omega)]; exact h3 y (by omega)


theorem CopyU.skip {V : Nat → Prop} {t : Nat → Nat} {A0 A : U32Vec} {k : Nat} (h : CopyU V t A0 A k)
    (hk : V k → t k = k) : CopyU V t A0 A (k + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun i hi hv => ?_, fun y hy => h3 y (by omega)⟩
  by_cases e : i = k
  · subst e; rw [hk hv]; exact h3 i (Nat.le_refl _)
  · exact h2 i (by omega) hv

theorem CopyB.skip {V : Nat → Prop} {t : Nat → Nat} {A0 A : ByteArray} {k : Nat} (h : CopyB V t A0 A k)
    (hk : V k → t k = k) : CopyB V t A0 A (k + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun i hi hv => ?_, fun y hy => h3 y (by omega)⟩
  by_cases e : i = k
  · subst e; rw [hk hv]; exact h3 i (Nat.le_refl _)
  · exact h2 i (by omega) hv

theorem CopyL.skip {V : Nat → Prop} {t : Nat → Nat} {A0 A : ByteArray} {k : Nat} (h : CopyL V t A0 A k)
    (hk : V k → t k = k) : CopyL V t A0 A (k + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun i hi hv => ?_, fun y hy => h3 y (by omega)⟩
  by_cases e : i = k
  · subst e; rw [hk hv]; exact ⟨h3 _ (by omega), h3 _ (by omega)⟩
  · exact h2 i (by omega) hv

theorem CopyL.step {V : Nat → Prop} {t : Nat → Nat} {A0 A : ByteArray} {k : Nat} (hT : CopyT V t) (h : CopyL V t A0 A k)
    (hk : V k) :
    CopyL V t A0 ((A.set! (2 * t k) (A.get! (2 * k))).set! (2 * t k + 1) (A.get! (2 * k + 1))) (k + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hlt := hT.le k hk
  have hsz : (A.set! (2 * t k) (A.get! (2 * k))).size = A.size := ByteArray.size_set!' _ _ _
  refine ⟨by rw [ByteArray.size_set!', hsz, h1], fun i hi hv => ?_, fun y hy => ?_⟩
  · by_cases e : i = k
    · subst e
      constructor
      · rw [ByteArray.get!_set!, ite_eq_right (by omega), ByteArray.get!_set!]
        split
        · exact h3 _ (by omega)
        · rename_i hc
          rw [ByteArray.get!_oob _ _ (fun h' => hc ⟨rfl, h'⟩), ByteArray.get!_oob _ _ (by rw [← h1]; omega)]
      · rw [ByteArray.get!_set!]
        split
        · exact h3 _ (by omega)
        · rename_i hc
          rw [hsz] at hc
          rw [ByteArray.get!_set!, ite_eq_right (by omega), ByteArray.get!_oob _ _ (fun h' => hc ⟨rfl, h'⟩),
            ByteArray.get!_oob _ _ (by rw [← h1]; omega)]
    · have hik : i < k := by omega
      have := hT.mono i k hv hk hik
      obtain ⟨e1, e2⟩ := h2 i hik hv
      refine ⟨?_, ?_⟩
      · rw [ByteArray.get!_set!, ite_eq_right (by omega), ByteArray.get!_set!, ite_eq_right (by omega)]; exact e1
      · rw [ByteArray.get!_set!, ite_eq_right (by omega), ByteArray.get!_set!, ite_eq_right (by omega)]; exact e2
  · rw [ByteArray.get!_set!, ite_eq_right (by omega), ByteArray.get!_set!, ite_eq_right (by omega)]; exact h3 y (by omega)


/-- The invariant of the copy loop. -/
def CLLInv (V : Nat → Prop) (t : Nat → Nat) (a0 : Asg) (f0 : U32Vec) (k : Nat)
    (st : Asg × U32Vec × ByteArray × ByteArray) : Prop :=
  CopyU V t a0.aLevel st.1.aLevel k ∧ CopyU V t a0.aTrail st.1.aTrail k ∧ CopyU V t a0.aReason st.1.aReason k ∧
  CopyB V t a0.aBits st.1.aBits k ∧ CopyL V t a0.values st.1.values k ∧ CopyU V t f0 st.2.1 k ∧
  st.1.trail = a0.trail ∧ st.1.unassigned = a0.unassigned ∧ st.1.unflushed = a0.unflushed

/-- The copy loop of `compactLiteralsLoop`: every mapped variable is copied to its target. -/
theorem cllLoop_spec (M : Lit → Lit) (n : Nat) (a0 : Asg) (f0 : U32Vec) (b0 t0 : ByteArray) (t : Nat → Nat)
    (hn : n < 2 ^ 30)
    (hM : ∀ i < n, M (LIT (UInt32.ofNat i)) ≠ INVALID_LIT → M (LIT (UInt32.ofNat i)) = LIT (UInt32.ofNat (t i)))
    (hT : CopyT (fun i => i < n ∧ M (LIT (UInt32.ofNat i)) ≠ INVALID_LIT) t) :
    CLLInv (fun i => i < n ∧ M (LIT (UInt32.ofNat i)) ≠ INVALID_LIT) t a0 f0 n (cllLoop M n a0 f0 b0 t0) := by
  let V := fun i => i < n ∧ M (LIT (UInt32.ofNat i)) ≠ INVALID_LIT
  unfold cllLoop
  dsimp only [Id.run]
  refine id_bind_inv (Q := CLLInv V t a0 f0 n) ?_ (fun _ h => h)
  refine forIn_range_yield (CLLInv V t a0 f0) _ _ (fun k st hk hst => ?_) _ ?_
  · obtain ⟨a, f, b, tg⟩ := st
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hst
    dsimp only at c1 c2 c3 c4 c5 c6 c7 c8 c9 ⊢
    have hkn : k < 2 ^ 30 := by omega
    by_cases hv : M (LIT (UInt32.ofNat k)) = INVALID_LIT
    · have hV : ¬ V k := fun h => h.2 hv
      rw [ite_eq_left (by simp [hv])]
      exact ⟨_, rfl, c1.skip (fun h => absurd h hV), c2.skip (fun h => absurd h hV), c3.skip (fun h => absurd h hV),
        c4.skip (fun h => absurd h hV), c5.skip (fun h => absurd h hV), c6.skip (fun h => absurd h hV), c7, c8, c9⟩
    have hV : V k := ⟨hk, hv⟩
    have hMk := hM k hk hv
    have htk := hT.le k hV
    by_cases hid : LIT (UInt32.ofNat k) = M (LIT (UInt32.ofNat k))
    · have hkk : t k = k := by
        rw [hMk] at hid
        exact (LIT_ofNat_inj (by omega) (by omega) hid).symm
      rw [ite_eq_left (by simp only [Bool.or_eq_true, beq_iff_eq]; exact Or.inr hid)]
      exact ⟨_, rfl, c1.skip (fun _ => hkk), c2.skip (fun _ => hkk), c3.skip (fun _ => hkk),
        c4.skip (fun _ => hkk), c5.skip (fun _ => hkk), c6.skip (fun _ => hkk), c7, c8, c9⟩
    · rw [ite_eq_right (by simp only [Bool.or_eq_true, beq_iff_eq, not_or]; exact ⟨hv, hid⟩)]
      have hd : (IDX (M (LIT (UInt32.ofNat k)))).toNat = t k := by
        rw [hMk, IDX_LIT_toNat _ (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega),
          UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]
      have hd2 : (M (LIT (UInt32.ofNat k))).toNat = 2 * t k := by rw [hMk, LIT_ofNat_toNat _ (by omega)]
      have hd3 : (NOT (M (LIT (UInt32.ofNat k)))).toNat = 2 * t k + 1 := by
        rw [hMk, NOT_LIT_ofNat_toNat _ (by omega)]
      have hs2 : (LIT (UInt32.ofNat k)).toNat = 2 * k := LIT_ofNat_toNat _ (by omega)
      have hs3 : (NOT (LIT (UInt32.ofNat k))).toNat = 2 * k + 1 := NOT_LIT_ofNat_toNat _ (by omega)
      refine ⟨_, rfl, ?_⟩
      rw [hd, hd2, hd3, hs2, hs3]
      exact ⟨c1.step hT hV, c2.step hT hV, c3.step hT hV, c4.step hT hV, c5.step hT hV, c6.step hT hV, c7, c8, c9⟩
  · exact ⟨⟨rfl, fun i hi => by omega, fun _ _ => rfl⟩, ⟨rfl, fun i hi => by omega, fun _ _ => rfl⟩,
      ⟨rfl, fun i hi => by omega, fun _ _ => rfl⟩, ⟨rfl, fun i hi => by omega, fun _ _ => rfl⟩,
      ⟨rfl, fun i hi => by omega, fun _ _ => rfl⟩, ⟨rfl, fun i hi => by omega, fun _ _ => rfl⟩, rfl, rfl, rfl⟩

end Solver
end LeanKissat
