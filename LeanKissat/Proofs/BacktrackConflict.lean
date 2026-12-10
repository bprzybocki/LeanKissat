import LeanKissat.Proofs.AssignSInv

/-!
# `backtrackAfterConflict`
-/

namespace LeanKissat
namespace Solver

/-- The analysis-side fields untouched by backtracking. -/
def anaSide (s : Solver) := (s.clause, s.analyzed, s.removable, s.poisoned, s.shrinkable, s.minimize,
  s.levels, s.options, s.inconsistent, s.overflowed, s.watching, s.probing, s.outOfResources,
  s.conflictLit0, s.conflictLit1, s.importLit, s.importBits, s.vars, s.notPorted, s.exportMap, s.extend, s.extended,
  s.eliminated, s.etrail, LKey s)

theorem anaSide_levels {s t : Solver} (h : anaSide t = anaSide s) : t.levels = s.levels :=
  congrArg (fun x => x.2.2.2.2.2.2.1) h
theorem anaSide_analyzed {s t : Solver} (h : anaSide t = anaSide s) : t.analyzed = s.analyzed :=
  congrArg (fun x => x.2.1) h
theorem anaSide_shrinkable {s t : Solver} (h : anaSide t = anaSide s) : t.shrinkable = s.shrinkable :=
  congrArg (fun x => x.2.2.2.2.1) h

theorem anaSide_li {s t : Solver} (h : anaSide t = anaSide s) : LKey t = LKey s :=
  congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) h

theorem backtrackLoop_anaSide (a : Asg) (newLevel : UInt32) (stop : Nat) :
    ∀ (s : Solver) (p q : Nat), anaSide (backtrackLoop a s newLevel p q stop).2.1 = anaSide s := by
  intro s p q
  fun_induction backtrackLoop a s newLevel p q stop with
  | case1 a s p q h lit idx level hl a' ih => exact ih
  | case2 a s p q h lit idx level hl notLit a' s' ih =>
    rw [ih]
    simp only [s']
    split
    · split <;> rfl
    · rfl
  | case3 => rfl

theorem backtrack_anaSide (s : Solver) (newLevel : UInt32) :
    anaSide (s.backtrackWithoutUpdatingPhases newLevel) = anaSide s := by
  by_cases h : s.level = newLevel
  · unfold backtrackWithoutUpdatingPhases; rw [ite_eq_left (by simp [h])]
  · rw [backtrack_eq s newLevel h]
    unfold btFinish
    generalize hr : backtrackLoop s.asg ({ s.shrinkFrames (newLevel.toNat + 1) with asg := {} }) newLevel
      (s.frameTrailAt (UInt32.ofNat (newLevel.toNat + 1))).toNat
      (s.frameTrailAt (UInt32.ofNat (newLevel.toNat + 1))).toNat s.asg.trail.size = r
    have := backtrackLoop_anaSide s.asg newLevel s.asg.trail.size
      ({ s.shrinkFrames (newLevel.toNat + 1) with asg := {} }) (s.frameTrailAt (UInt32.ofNat (newLevel.toNat + 1))).toNat
      (s.frameTrailAt (UInt32.ofNat (newLevel.toNat + 1))).toNat
    rw [hr] at this
    obtain ⟨a, t, q⟩ := r
    exact this

/-- Fields besides the assignment that backtracking keeps. -/
def auxSide (s : Solver) := (s.marks, s.lastLearned, s.arena, s.units)

theorem backtrackLoop_auxSide (a : Asg) (newLevel : UInt32) (stop : Nat) :
    ∀ (s : Solver) (p q : Nat), auxSide (backtrackLoop a s newLevel p q stop).2.1 = auxSide s := by
  intro s p q
  fun_induction backtrackLoop a s newLevel p q stop with
  | case1 a s p q h lit idx level hl a' ih => exact ih
  | case2 a s p q h lit idx level hl notLit a' s' ih =>
    rw [ih]
    simp only [s']
    split
    · split <;> rfl
    · rfl
  | case3 => rfl

theorem backtrack_auxSide (s : Solver) (newLevel : UInt32) :
    auxSide (s.backtrackWithoutUpdatingPhases newLevel) = auxSide s := by
  by_cases h : s.level = newLevel
  · unfold backtrackWithoutUpdatingPhases; rw [ite_eq_left (by simp [h])]
  · rw [backtrack_eq s newLevel h]
    unfold btFinish
    generalize hr : backtrackLoop s.asg ({ s.shrinkFrames (newLevel.toNat + 1) with asg := {} }) newLevel
      (s.frameTrailAt (UInt32.ofNat (newLevel.toNat + 1))).toNat
      (s.frameTrailAt (UInt32.ofNat (newLevel.toNat + 1))).toNat s.asg.trail.size = r
    have := backtrackLoop_auxSide s.asg newLevel s.asg.trail.size
      ({ s.shrinkFrames (newLevel.toNat + 1) with asg := {} }) (s.frameTrailAt (UInt32.ofNat (newLevel.toNat + 1))).toNat
      (s.frameTrailAt (UInt32.ofNat (newLevel.toNat + 1))).toNat
    rw [hr] at this
    obtain ⟨a, t, q⟩ := r
    exact this

/-- The watches and the arena bounds. -/
def xSide (s : Solver) := (s.watches, LKey s)

theorem backtrackLoop_xSide (a : Asg) (newLevel : UInt32) (stop : Nat) :
    ∀ (s : Solver) (p q : Nat), xSide (backtrackLoop a s newLevel p q stop).2.1 = xSide s := by
  intro s p q
  fun_induction backtrackLoop a s newLevel p q stop with
  | case1 a s p q h lit idx level hl a' ih => exact ih
  | case2 a s p q h lit idx level hl notLit a' s' ih =>
    rw [ih]
    simp only [s']
    split
    · split <;> rfl
    · rfl
  | case3 => rfl

theorem backtrack_xSide (s : Solver) (newLevel : UInt32) :
    xSide (s.backtrackWithoutUpdatingPhases newLevel) = xSide s := by
  by_cases h : s.level = newLevel
  · unfold backtrackWithoutUpdatingPhases; rw [ite_eq_left (by simp [h])]
  · rw [backtrack_eq s newLevel h]
    unfold btFinish
    generalize hr : backtrackLoop s.asg ({ s.shrinkFrames (newLevel.toNat + 1) with asg := {} }) newLevel
      (s.frameTrailAt (UInt32.ofNat (newLevel.toNat + 1))).toNat
      (s.frameTrailAt (UInt32.ofNat (newLevel.toNat + 1))).toNat s.asg.trail.size = r
    have := backtrackLoop_xSide s.asg newLevel s.asg.trail.size
      ({ s.shrinkFrames (newLevel.toNat + 1) with asg := {} }) (s.frameTrailAt (UInt32.ofNat (newLevel.toNat + 1))).toNat
      (s.frameTrailAt (UInt32.ofNat (newLevel.toNat + 1))).toNat
    rw [hr] at this
    obtain ⟨a, t, q⟩ := r
    exact this

theorem xSide_watches {s t : Solver} (h : xSide t = xSide s) : t.watches = s.watches := by
  simp only [xSide, Prod.mk.injEq] at h; exact h.1
theorem xSide_li {s t : Solver} (h : xSide t = xSide s) : LKey t = LKey s :=
  congrArg (fun x => x.2) h

theorem auxSide_marks {s t : Solver} (h : auxSide t = auxSide s) : t.marks = s.marks := by
  simp only [auxSide, Prod.mk.injEq] at h; exact h.1
theorem auxSide_ll {s t : Solver} (h : auxSide t = auxSide s) : t.lastLearned = s.lastLearned := by
  simp only [auxSide, Prod.mk.injEq] at h; exact h.2.1
theorem auxSide_arena {s t : Solver} (h : auxSide t = auxSide s) : t.arena = s.arena := by
  simp only [auxSide, Prod.mk.injEq] at h; exact h.2.2.1
theorem auxSide_units {s t : Solver} (h : auxSide t = auxSide s) : t.units = s.units := by
  simp only [auxSide, Prod.mk.injEq] at h; exact h.2.2.2

theorem ukey_of_ana {s t : Solver} (ha : anaSide t = anaSide s) (hu : t.units = s.units) :
    unitsKey t = unitsKey s := by
  simp only [anaSide, Prod.mk.injEq] at ha
  exact unitsKey_eq hu ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ukey_of_sides {s t : Solver} (ha : anaSide t = anaSide s) (hx : auxSide t = auxSide s) :
    unitsKey t = unitsKey s := ukey_of_ana ha (auxSide_units hx)

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

theorem updateTargetAndBestPhases_same (s : Solver) : Same s.updateTargetAndBestPhases s := by
  have h : ∀ f : Solver → Prop, (∀ t : Solver, Same t s → f t) → f s.updateTargetAndBestPhases := by
    intro f hf
    unfold updateTargetAndBestPhases saveTargetPhases saveBestPhases
    split
    · exact hf s ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · dsimp only
      split <;> split <;> exact hf _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact h (fun t => Same t s) (fun t ht => ht)

theorem updateTargetAndBestPhases_flags (s : Solver) : s.updateTargetAndBestPhases.flags = s.flags := by
  unfold updateTargetAndBestPhases saveTargetPhases saveBestPhases
  split
  · rfl
  · dsimp only
    split <;> split <;> rfl

theorem updateTargetAndBestPhases_key (s : Solver) : actKey s.updateTargetAndBestPhases = actKey s := by
  unfold updateTargetAndBestPhases saveTargetPhases saveBestPhases
  split
  · rfl
  · dsimp only
    split <;> split <;> rfl

theorem updateTargetAndBestPhases_anaSide (s : Solver) : anaSide s.updateTargetAndBestPhases = anaSide s := by
  unfold updateTargetAndBestPhases saveTargetPhases saveBestPhases
  split
  · rfl
  · dsimp only
    split <;> split <;> rfl

theorem updateTargetAndBestPhases_auxSide (s : Solver) : auxSide s.updateTargetAndBestPhases = auxSide s := by
  unfold updateTargetAndBestPhases saveTargetPhases saveBestPhases
  split
  · rfl
  · dsimp only
    split <;> split <;> rfl

theorem backtrackAfterConflict_auxSide (s : Solver) (newLevel : UInt32) :
    auxSide (s.backtrackAfterConflict newLevel) = auxSide s := by
  unfold backtrackAfterConflict
  rw [backtrack_auxSide, updateTargetAndBestPhases_auxSide]
  split
  · exact backtrack_auxSide _ _
  · rfl

theorem SInv.framesL_lt {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) {k : UInt32} (hk : k < s.level) :
    k.toNat < s.framesL.length := by
  rw [hs.levelOK.len]; exact UInt32.lt_iff_toNat_lt.mp hk

theorem SInvA.framesL_lt {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInvA Φ s) {k : UInt32} (hk : k < s.level) :
    k.toNat < s.framesL.length := by
  rw [hs.levelOK.len]; exact UInt32.lt_iff_toNat_lt.mp hk

/-- Backtracking after a conflict to `newLevel < level`, for the clauses satisfying `Q`. -/
theorem backtrackAfterConflict_specQ {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInvA Φ s) (hst : StaleOK s)
    (hl0 : s.level ≠ 0) {newLevel : UInt32} (hnl : newLevel < s.level) {P : Nat} {Q : List Lit → Prop}
    (hP : ∀ c, s.InDB c → Q c → s.InvSAt P c) (hPle : ∀ f ∈ s.framesL, f ≤ P) :
    SInv Φ (s.backtrackAfterConflict newLevel) ∧ (s.backtrackAfterConflict newLevel).level = newLevel ∧
    (∀ c, (s.backtrackAfterConflict newLevel).InDB c → Q c → (s.backtrackAfterConflict newLevel).InvS c) ∧
    anaSide (s.backtrackAfterConflict newLevel) = anaSide s ∧
    (∀ c, (s.backtrackAfterConflict newLevel).InDB c ↔ s.InDB c) ∧
    (s.backtrackAfterConflict newLevel).arena = s.arena ∧
    (s.backtrackAfterConflict newLevel).watches = s.watches ∧
    (s.backtrackAfterConflict newLevel).vars = s.vars ∧
    (s.backtrackAfterConflict newLevel).asg.aBits = s.asg.aBits ∧
    (s.backtrackAfterConflict newLevel).asg.aLevel = s.asg.aLevel ∧
    (∀ l, s.IsTrue l → s.lvl l ≤ newLevel.toNat → (s.backtrackAfterConflict newLevel).IsTrue l) ∧
    (∀ l, (s.backtrackAfterConflict newLevel).IsTrue l → s.IsTrue l) ∧
    (ActInv s → ActInv (s.backtrackAfterConflict newLevel)) ∧
    (s.backtrackAfterConflict newLevel).flags = s.flags := by
  unfold backtrackAfterConflict
  have hne : (s.level != 0) = true := by simpa using hl0
  have hpos : 0 < s.level.toNat := by
    have : s.level.toNat ≠ 0 := fun e => hl0 (UInt32.toNat_inj.mp (by simpa using e))
    omega
  rw [ite_eq_left hne]
  have hlt1 : s.level - 1 < s.level := by
    have : 0 < s.level.toNat := by
      have : s.level.toNat ≠ 0 := fun e => hl0 (UInt32.toNat_inj.mp (by simpa using e))
      omega
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]
    simp; omega
  obtain ⟨b1, b2, _, b4, b5⟩ := backtrack_specQ hs hst hlt1 hP
    (hPle _ (List.getElem_mem (hs.framesL_lt hlt1)))
  have a1 := backtrack_anaSide s (s.level - 1)
  have x1 := backtrack_auxSide s (s.level - 1)
  generalize s.backtrackWithoutUpdatingPhases (s.level - 1) = s1 at b1 b2 b4 b5 a1 x1
  dsimp only
  have hU := updateTargetAndBestPhases_same s1
  have aU := updateTargetAndBestPhases_anaSide s1
  have fU := updateTargetAndBestPhases_flags s1
  have kU := updateTargetAndBestPhases_key s1
  generalize s1.updateTargetAndBestPhases = s2 at hU aU fU kU ⊢
  have hact2 : ActInv s → ActInv s2 := fun ha => (b5.actInv (ukey_of_sides a1 x1) ha).of_key kU
  have hs2 : SInv Φ s2 := hU.sinv b1
  have hinv2 : ∀ c, s2.InDB c → Q c → s2.InvS c := by
    intro c hc hq
    unfold InvS; rw [invSAt_congr hU.asg hU.frameTrail, hU.propagate]
    exact b4 c ((hU.inDB c).mp hc) hq
  have hdb2 : ∀ c, s2.InDB c ↔ s.InDB c := by
    intro c; rw [hU.inDB c, inDB_congr b5.watches b5.arena c]
  by_cases heq : s2.level = newLevel
  · have : s2.backtrackWithoutUpdatingPhases newLevel = s2 := by
      unfold backtrackWithoutUpdatingPhases; rw [ite_eq_left (by simp [heq])]
    rw [this]
    have eT2 : ∀ l, s2.IsTrue l ↔ s1.IsTrue l := by intro l; unfold IsTrue; rw [hU.asg]
    have hlt1' : (s.level - 1).toNat = s.level.toNat - 1 := by
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]; simp
    refine ⟨hs2, heq, hinv2, by rw [aU, a1], hdb2, by rw [hU.arena, b5.arena], by rw [hU.watches, b5.watches],
      by rw [hU.vars, b5.vars], by rw [hU.asg, b5.aBits], by rw [hU.asg, b5.aLevel], fun l hl hlv => ?_,
      fun l hl => b5.trueTo l ((eT2 l).mp hl), hact2, by rw [fU, b5.flags]⟩
    apply (eT2 l).mpr
    apply b5.keep l hl
    have := UInt32.lt_iff_toNat_lt.mp hnl
    rw [hlt1']; rw [← hU.level, heq] at *; omega
  · have hlt2 : newLevel < s2.level := by
      rw [hU.level, b2]
      rw [hU.level, b2] at heq
      have h1 := UInt32.lt_iff_toNat_lt.mp hnl
      have h2 : newLevel.toNat ≠ (s.level - 1).toNat := fun e => heq (UInt32.toNat_inj.mp e).symm
      rw [UInt32.lt_iff_toNat_lt]
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)] at h2 ⊢
      simp at h2 ⊢; omega
    obtain ⟨c1, c2, _, c4, c5⟩ := backtrack_specQ hs2.toA (StaleOK.of_sinv hs2) hlt2 hinv2
      (hs2.levelOK.framesLe _ (List.getElem_mem (hs2.framesL_lt hlt2)))
    have a2 := backtrack_anaSide s2 newLevel
    have x2 := backtrack_auxSide s2 newLevel
    have eT2 : ∀ l, s2.IsTrue l ↔ s1.IsTrue l := by intro l; unfold IsTrue; rw [hU.asg]
    have eL2 : ∀ l, s2.lvl l = s1.lvl l := by intro l; unfold lvl; rw [hU.asg]
    have eL1 : ∀ l, s1.lvl l = s.lvl l := by intro l; unfold lvl; rw [b5.aLevel]
    have hlt1' : (s.level - 1).toNat = s.level.toNat - 1 := by
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]; simp
    refine ⟨c1, c2, c4, by rw [a2, aU, a1], fun c => (inDB_congr c5.watches c5.arena c).trans (hdb2 c),
      by rw [c5.arena, hU.arena, b5.arena], by rw [c5.watches, hU.watches, b5.watches],
      by rw [c5.vars, hU.vars, b5.vars], by rw [c5.aBits, hU.asg, b5.aBits], by rw [c5.aLevel, hU.asg, b5.aLevel],
      fun l hl hlv => ?_, fun l hl => b5.trueTo l ((eT2 l).mp (c5.trueTo l hl)), fun ha => c5.actInv (ukey_of_sides a2 x2) (hact2 ha),
      by rw [c5.flags, fU, b5.flags]⟩
    have hnl' := UInt32.lt_iff_toNat_lt.mp hnl
    apply c5.keep l
    · apply (eT2 l).mpr
      apply b5.keep l hl
      rw [hlt1']; omega
    · rw [eL2, eL1]; exact hlv


/-- Backtracking after a conflict to `newLevel < level`. -/
theorem backtrackAfterConflict_specA {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInvA Φ s) (hst : StaleOK s)
    (hl0 : s.level ≠ 0) {newLevel : UInt32} (hnl : newLevel < s.level) {P : Nat}
    (hP : ∀ c, s.InDB c → s.InvSAt P c) (hPle : ∀ f ∈ s.framesL, f ≤ P) :
    SInv Φ (s.backtrackAfterConflict newLevel) ∧ (s.backtrackAfterConflict newLevel).level = newLevel ∧
    (∀ c, (s.backtrackAfterConflict newLevel).InDB c → (s.backtrackAfterConflict newLevel).InvS c) ∧
    anaSide (s.backtrackAfterConflict newLevel) = anaSide s ∧
    (∀ c, (s.backtrackAfterConflict newLevel).InDB c ↔ s.InDB c) ∧
    (s.backtrackAfterConflict newLevel).arena = s.arena ∧
    (s.backtrackAfterConflict newLevel).watches = s.watches ∧
    (s.backtrackAfterConflict newLevel).vars = s.vars ∧
    (s.backtrackAfterConflict newLevel).asg.aBits = s.asg.aBits ∧
    (s.backtrackAfterConflict newLevel).asg.aLevel = s.asg.aLevel ∧
    (∀ l, s.IsTrue l → s.lvl l ≤ newLevel.toNat → (s.backtrackAfterConflict newLevel).IsTrue l) ∧
    (∀ l, (s.backtrackAfterConflict newLevel).IsTrue l → s.IsTrue l) ∧
    (ActInv s → ActInv (s.backtrackAfterConflict newLevel)) ∧
    (s.backtrackAfterConflict newLevel).flags = s.flags := by
  obtain ⟨a1, a2, a3, a4⟩ := backtrackAfterConflict_specQ (Q := fun _ => True) hs hst hl0 hnl (fun c hc _ => hP c hc) hPle
  exact ⟨a1, a2, fun c hc => a3 c hc trivial, a4⟩

theorem backtrackAfterConflict_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s)
    (hl0 : s.level ≠ 0) {newLevel : UInt32} (hnl : newLevel < s.level) {P : Nat}
    (hP : ∀ c, s.InDB c → s.InvSAt P c) (hPle : ∀ f ∈ s.framesL, f ≤ P) :
    SInv Φ (s.backtrackAfterConflict newLevel) ∧ (s.backtrackAfterConflict newLevel).level = newLevel ∧
    (∀ c, (s.backtrackAfterConflict newLevel).InDB c → (s.backtrackAfterConflict newLevel).InvS c) ∧
    anaSide (s.backtrackAfterConflict newLevel) = anaSide s ∧
    (∀ c, (s.backtrackAfterConflict newLevel).InDB c ↔ s.InDB c) ∧
    (s.backtrackAfterConflict newLevel).arena = s.arena ∧
    (s.backtrackAfterConflict newLevel).watches = s.watches ∧
    (s.backtrackAfterConflict newLevel).vars = s.vars ∧
    (s.backtrackAfterConflict newLevel).asg.aBits = s.asg.aBits ∧
    (s.backtrackAfterConflict newLevel).asg.aLevel = s.asg.aLevel ∧
    (∀ l, s.IsTrue l → s.lvl l ≤ newLevel.toNat → (s.backtrackAfterConflict newLevel).IsTrue l) ∧
    (∀ l, (s.backtrackAfterConflict newLevel).IsTrue l → s.IsTrue l) ∧
    (ActInv s → ActInv (s.backtrackAfterConflict newLevel)) ∧
    (s.backtrackAfterConflict newLevel).flags = s.flags :=
  backtrackAfterConflict_specA hs.toA (StaleOK.of_sinv hs) hl0 hnl hP hPle

end Solver
end LeanKissat
