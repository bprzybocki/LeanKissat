import LeanKissat.Proofs.Soundness
import LeanKissat.Proofs.ImportPKey

/-!
# The scheduling fields along the search steps

`SKey` collects what the search-loop measure reads besides `CONFLICTS` and `iterating`: the
options, the mode, the reluctant trigger and the limits of the scheduled procedures. Every
search step keeps `SKey` except for the limit of the procedure that runs (which moves past the
current conflict count).
-/

namespace LeanKissat
namespace Solver

/-- The fields read by the search-loop measure besides `CONFLICTS` and `iterating`. -/
def SKey (s : Solver) :=
  (s.options, s.stable, s.reluctant.trigger, s.limits.reduceConflicts, s.limits.modeCount,
    s.limits.modeConflicts, s.limits.restartConflicts, s.limits.reorderConflicts,
    s.limits.rephaseConflicts, s.limits.probeConflicts, s.limits.eliminateConflicts)

theorem PKey.sk {s t : Solver} (h : PKey t = PKey s) : SKey t = SKey s := by
  simp only [PKey, Prod.mk.injEq] at h
  obtain ⟨h1, h2, _, h4, h5, _⟩ := h
  simp only [SKey, h1, h2, h4, h5]

/-! ### Decisions -/

theorem conflictsPlus_sk (s : Solver) (d : UInt64) : SKey (s.conflictsPlus d).2 = SKey s := by
  unfold conflictsPlus; dsimp only; split <;> rfl

theorem startRandomSequence_sk (s : Solver) : SKey s.startRandomSequence = SKey s := by
  unfold startRandomSequence
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  dsimp only
  split
  · rfl
  · exact conflictsPlus_sk _ _

theorem largestScoreLoop_sk (s : Solver) : SKey s.largestScoreLoop.2 = SKey s := by
  rw [largestScoreLoop_eq]; rfl

theorem sk_random (t : Solver) (g : Generator) : SKey { t with random := g } = SKey t := by simp only [SKey]
theorem sk_queue (t : Solver) (q : Queue) : SKey { t with queue := q } = SKey t := by simp only [SKey]

theorem nextDecisionVariable_sk (s : Solver) (h : DecPre s) : SKey (s.nextDecisionVariable h).2 = SKey s :=
  nextDecisionVariable_key SKey sk_random startRandomSequence_sk largestScoreLoop_sk sk_queue s h

theorem decide_sk (s : Solver) (h : DecPre s) : SKey (s.decide h) = SKey s := by
  rw [decide_eq]
  have h1 : SKey (s.decideStart.nextDecisionVariable (decPre_decideStart h)).2 = SKey s := by
    rw [nextDecisionVariable_sk]
    unfold decideStart; split <;> rfl
  generalize s.decideStart.nextDecisionVariable (decPre_decideStart h) = R at h1
  obtain ⟨idx, u⟩ := R
  dsimp only at h1 ⊢
  unfold decideOn
  split
  · exact h1
  · dsimp only
    unfold assignDecision
    exact (PKey.sk (assign_pk _ _ _ _ _ _)).trans h1

/-! ### `CONFLICTS` along propagation -/

theorem markFixedLiteral_nc (s : Solver) (lit : Lit) : (s.markFixedLiteral lit).nConflicts = s.nConflicts := by
  have h : ∀ (t : Solver) (idx : UInt32), (t.deactivateVariable idx).nConflicts = t.nConflicts := by
    intro t idx; unfold deactivateVariable; dsimp only; split <;> rfl
  exact h (s.setVarFlag (IDX lit) VarFlags.fixed true) (IDX lit)

theorem propLoop_nc (ignore : Option Ref) (beyond probing jump : Bool) (level : UInt32) (notLit : Lit) :
    ∀ (ws : WVec) (p q : Nat) (a : Asg) (arena : Arena) (delayed : U32Vec) (s : Solver) (ticks : UInt64)
      (res : Option CRef),
    (propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res).s.nConflicts =
      s.nConflicts := by
  intro ws p q a arena delayed s ticks res
  fun_induction propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res
  all_goals first
    | rfl
    | (rename_i ih; rw [ih]; done)
    | (rename_i ih; rw [ih]; rfl)
    | (rename_i ih; rw [ih]; dsimp (config := {zetaDelta := true}) only; split <;> simp only [markFixedLiteral_nc])

theorem propagateLiteral_nc (s : Solver) (ig : Option Ref) (b : Bool) (lit : Lit) :
    (s.propagateLiteral ig b lit).1.nConflicts = s.nConflicts := by
  unfold propagateLiteral
  dsimp only
  exact propLoop_nc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem searchPropagateLoop_nc (bound : Nat) : ∀ (s : Solver) (i : Nat),
    (searchPropagateLoop bound s i).1.nConflicts = s.nConflicts := by
  intro s i
  fun_induction searchPropagateLoop bound s i with
  | case1 s i h lit s' res hp hr => rw [← propagateLiteral_nc s none false lit, hp]
  | case2 s i h lit s' res hp hr ih => rw [ih, ← propagateLiteral_nc s none false lit, hp]
  | case3 s i h => rfl

/-- `search_propagate` counts a conflict exactly once. -/
theorem searchPropagate_nc (s : Solver) :
    s.searchPropagate.1.nConflicts = if s.searchPropagate.2.isSome then s.nConflicts + 1 else s.nConflicts := by
  rw [searchPropagate_eq]
  have h := searchPropagateLoop_nc s.vars.toNat { s with ticks := 0 } s.propagate
  generalize searchPropagateLoop s.vars.toNat { s with ticks := 0 } s.propagate = R at h ⊢
  obtain ⟨u, c, i⟩ := R
  rw [searchPropFinish_eq]
  unfold spTail updateConflictsAndTrail
  dsimp only at h ⊢
  cases c with
  | none => simp only [Option.isSome_none]; split <;> exact h
  | some c =>
    simp only [Option.isSome_some, ite_true]
    split <;> (split <;> (try split) <;> simp [h, updateSearchPropagationStatistics])

/-! ### Propagation only assigns -/

/-- Assigned values stay assigned. -/
def VMono (a b : ByteArray) : Prop := ∀ j, a.get! j ≠ 0 → b.get! j ≠ 0

theorem VMono.refl (a : ByteArray) : VMono a a := fun _ h => h
theorem VMono.trans {a b c : ByteArray} (h1 : VMono a b) (h2 : VMono b c) : VMono a c :=
  fun j h => h2 j (h1 j h)

theorem set!_vmono (b : ByteArray) (i : Nat) (v : UInt8) (hv : v ≠ 0) : VMono b (b.set! i v) := by
  intro j h
  rw [ByteArray.get!_set!]
  split
  · exact hv
  · exact h

theorem Asg.assign_vmono (a : Asg) (probing : Bool) (level : UInt32) (binary : Bool) (lit : Lit)
    (reason : UInt32) : VMono a.values (a.assign probing level binary lit reason).values := by
  unfold Asg.assign
  exact (set!_vmono _ _ _ (by decide)).trans (set!_vmono _ _ _ (by decide))

theorem propLoop_vmono (ignore : Option Ref) (beyond probing jump : Bool) (level : UInt32) (notLit : Lit) :
    ∀ (ws : WVec) (p q : Nat) (a : Asg) (arena : Arena) (delayed : U32Vec) (s : Solver) (ticks : UInt64)
      (res : Option CRef),
    VMono a.values (propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res).a.values := by
  intro ws p q a arena delayed s ticks res
  fun_induction propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res
  all_goals first
    | exact VMono.refl _
    | (rename_i ih; exact ih)
    | (rename_i ih; exact (Asg.assign_vmono _ _ _ _ _ _).trans ih)

theorem propagateLiteral_vmono (s : Solver) (ig : Option Ref) (b : Bool) (lit : Lit) :
    VMono s.asg.values (s.propagateLiteral ig b lit).1.asg.values := by
  unfold propagateLiteral
  dsimp only
  exact propLoop_vmono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem searchPropagateLoop_vmono (bound : Nat) : ∀ (s : Solver) (i : Nat),
    VMono s.asg.values (searchPropagateLoop bound s i).1.asg.values := by
  intro s i
  fun_induction searchPropagateLoop bound s i with
  | case1 s i h lit s' res hp hr =>
    have := propagateLiteral_vmono s none false lit; rw [hp] at this; exact this
  | case2 s i h lit s' res hp hr ih =>
    have := propagateLiteral_vmono s none false lit; rw [hp] at this; exact this.trans ih
  | case3 s i h => exact VMono.refl _

theorem searchPropagate_vmono (s : Solver) : VMono s.asg.values s.searchPropagate.1.asg.values := by
  rw [searchPropagate_eq]
  have h := searchPropagateLoop_vmono s.vars.toNat { s with ticks := 0 } s.propagate
  generalize searchPropagateLoop s.vars.toNat { s with ticks := 0 } s.propagate = R at h ⊢
  obtain ⟨u, c, i⟩ := R
  rw [searchPropFinish_eq]
  unfold spTail updateConflictsAndTrail updateSearchPropagationStatistics
  dsimp only at h ⊢
  cases c with
  | none => simp only; split <;> (split <;> (try split) <;> exact h)
  | some c => simp only; split <;> (split <;> (try split) <;> exact h)

/-! ### The decision variable choice keeps the assignment -/

/-- What `next_decision_variable` keeps (besides `SKey`). -/
def DKey (s : Solver) := (s.iterating, s.nConflicts, s.asg, s.vars, s.notPorted, s.overflowed, s.outOfResources)

theorem startRandomSequence_dk (s : Solver) :
    DKey s.startRandomSequence = DKey s ∨ s.startRandomSequence.overflowed = true := by
  unfold startRandomSequence
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  dsimp only
  split
  · exact Or.inl rfl
  · unfold conflictsPlus; dsimp only
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem dk_random (t : Solver) (g : Generator) : DKey { t with random := g } = DKey t := by simp only [DKey]

theorem nextDecisionVariable_dk (s : Solver) (h : DecPre s) :
    DKey (s.nextDecisionVariable h).2 = DKey s ∨ (s.nextDecisionVariable h).2.overflowed = true := by
  unfold nextDecisionVariable
  split
  rename_i res t hn
  have hr : DKey (s.nextRandomDecision h.random).2 = DKey s ∨ (s.nextRandomDecision h.random).2.overflowed = true := by
    unfold nextRandomDecision
    repeat' split
    all_goals first
      | exact Or.inl rfl
      | skip
    rename_i heq
    rw [randomPickLoop_key DKey dk_random]
    unfold randomStart at heq
    split at heq
    · split at heq
      · cases heq
      · split at heq
        · cases heq
        · cases heq
          rcases startRandomSequence_dk s with e | e
          · exact Or.inl e
          · right
            have := randomPickLoop_key (fun t => t.overflowed) (fun _ _ => rfl) s.startRandomSequence
            exact (this _).trans e
    · cases heq; exact Or.inl rfl
  rw [hn] at hr
  dsimp only at hr ⊢
  split
  · split
    · unfold largestScoreUnassignedVariable; rw [largestScoreLoop_eq]; exact hr
    · exact hr
  · exact hr

theorem filter_len_lt (p q : Nat → Bool) (h : ∀ x, p x = true → q x = true) :
    ∀ (L : List Nat) (x : Nat), x ∈ L → L.Nodup → q x = true → p x = false →
      (L.filter p).length < (L.filter q).length := by
  intro L
  induction L with
  | nil => intro x hx; simp at hx
  | cons y L ih =>
    intro x hx hnd hq hp
    have hmono : ∀ M : List Nat, (M.filter p).length ≤ (M.filter q).length := by
      intro M
      induction M with
      | nil => simp
      | cons z M ihM =>
        simp only [List.filter_cons]
        by_cases hz : p z = true
        · simp [hz, h z hz]; omega
        · by_cases hz' : q z = true
          · simp [hz, hz']; omega
          · simp [hz, hz']; omega
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp only [List.filter_cons, hp, hq]; simp; have := hmono L; omega
    · have hl := ih x hx' (List.nodup_cons.mp hnd).2 hq hp
      simp only [List.filter_cons]
      by_cases hy : p y = true
      · simp [hy, h y hy]; omega
      · by_cases hy' : q y = true
        · simp [hy, hy']; omega
        · simp [hy, hy']; omega

/-- `iterating` and `CONFLICTS`. -/
def IKey (s : Solver) := (s.iterating, s.nConflicts)

theorem conflictsPlus_ik (s : Solver) (d : UInt64) : IKey (s.conflictsPlus d).2 = IKey s := by
  unfold conflictsPlus; dsimp only; split <;> rfl

theorem startRandomSequence_ik (s : Solver) : IKey s.startRandomSequence = IKey s := by
  unfold startRandomSequence
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  dsimp only
  split
  · rfl
  · exact conflictsPlus_ik _ _

theorem largestScoreLoop_ik (s : Solver) : IKey s.largestScoreLoop.2 = IKey s := by
  rw [largestScoreLoop_eq]; rfl

theorem nextDecisionVariable_ik (s : Solver) (h : DecPre s) : IKey (s.nextDecisionVariable h).2 = IKey s :=
  nextDecisionVariable_key IKey (fun _ _ => rfl) startRandomSequence_ik largestScoreLoop_ik (fun _ _ => rfl) s h

/-! ### Restarts and mode switches: what they keep -/

/-- What the search-loop measure reads. -/
def MKey (s : Solver) := (SKey s, s.iterating, s.nConflicts)

theorem PKey.mk_of {s t : Solver} (h : PKey t = PKey s) (hc : t.nConflicts = s.nConflicts) : MKey t = MKey s := by
  have h2 := PKey.sk h
  simp only [PKey, Prod.mk.injEq] at h
  simp only [MKey, h2, h.2.2.1, hc]

theorem backtrackLoop_nc (newLevel : UInt32) : ∀ (a : Asg) (s : Solver) (p q stop : Nat),
    (backtrackLoop a s newLevel p q stop).2.1.nConflicts = s.nConflicts := by
  intro a s p q stop
  fun_induction backtrackLoop a s newLevel p q stop
  all_goals first
    | rfl
    | (rename_i ih; rw [ih]; done)
    | (rename_i ih; rw [ih]; dsimp (config := {zetaDelta := true}) only; split <;> (try split) <;> rfl)

theorem backtrackWithoutUpdatingPhases_mk (s : Solver) (l : UInt32) :
    MKey (s.backtrackWithoutUpdatingPhases l) = MKey s := by
  apply PKey.mk_of (backtrackWithoutUpdatingPhases_pk s l)
  unfold backtrackWithoutUpdatingPhases
  split
  · rfl
  · dsimp only
    have h := backtrackLoop_nc l (s.shrinkFrames ((l.toNat + 1))).asg
      { s.shrinkFrames (l.toNat + 1) with asg := {} } ((s.frameTrailAt (UInt32.ofNat (l.toNat + 1))).toNat)
      ((s.frameTrailAt (UInt32.ofNat (l.toNat + 1))).toNat) (s.shrinkFrames (l.toNat + 1)).asg.trail.size
    generalize backtrackLoop _ _ _ _ _ _ = R at h ⊢
    obtain ⟨a, t, q⟩ := R
    exact h

theorem updateTargetAndBestPhases_mk (s : Solver) : MKey s.updateTargetAndBestPhases = MKey s := by
  unfold updateTargetAndBestPhases
  split
  · rfl
  · dsimp only; split <;> (try split) <;> rfl

theorem backtrackInConsistentState_mk (s : Solver) (l : UInt32) :
    MKey (s.backtrackInConsistentState l) = MKey s := by
  unfold backtrackInConsistentState
  rw [backtrackWithoutUpdatingPhases_mk, updateTargetAndBestPhases_mk]

theorem nextDecisionVariable_mk (s : Solver) (h : DecPre s) : MKey (s.nextDecisionVariable h).2 = MKey s := by
  have h1 := nextDecisionVariable_sk s h
  have h2 : (s.nextDecisionVariable h).2.iterating = s.iterating ∧
      (s.nextDecisionVariable h).2.nConflicts = s.nConflicts := by
    have := nextDecisionVariable_ik s h
    simp only [IKey, Prod.mk.injEq] at this; exact this
  simp only [MKey, h1, h2.1, h2.2]

theorem updateScoresLoop_mk (n : Nat) : ∀ (s : Solver) (i : Nat), MKey (updateScoresLoop n s i) = MKey s := by
  intro s i
  fun_induction updateScoresLoop n s i with
  | case1 s i h idx s' ih => rw [ih]; dsimp only [s']; split <;> rfl
  | case2 => rfl

end Solver
end LeanKissat
