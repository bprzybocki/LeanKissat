import LeanKissat.Proofs.ImportLit

/-!
# Array capacities during clause addition

`kissat_reserve` sizes the per-variable arrays for the declared number of variables. No later
operation of the add phase shrinks them (`SzMono`), so importing a new variable never needs to
enlarge them (`CapOK`).
-/

namespace LeanKissat
namespace Solver

theorem CapOK.room {N : Nat} {s : Solver} (h : CapOK N s) (hv : s.vars.toNat + 1 ≤ N) : Room s :=
  ⟨by have := h.small; omega, by have := h.values; omega, by have := h.aLevel; omega,
    by have := h.aReason; omega, by have := h.aBits; omega, by have := h.watches; omega,
    by have := h.qprev; omega, by have := h.qnext; omega, by have := h.hpos; omega, by have := h.flags; omega⟩

/-! ### Operations of the add phase keep the array sizes -/

theorem activateLiterals_sz (L : List Lit) : ∀ s : Solver, SzMono (L.foldl activateLiteralP s) s := by
  induction L with
  | nil => intro s; exact SzMono.refl _
  | cons x xs ih => intro s; exact (ih _).trans (activateLiteral_sz _ _)

theorem markAddedLiterals_sz (L : List Lit) : ∀ s : Solver, SzMono (L.foldl markAddedLiteral s) s := by
  induction L with
  | nil => intro s; exact SzMono.refl _
  | cons x xs ih => intro s; exact (ih _).trans (markAddedLiteral_sz _ _)

theorem clearClauseMarks_sz : ∀ (s : Solver) (i : Nat), SzMono (s.clearClauseMarks i) s := by
  intro s i
  fun_induction clearClauseMarks s i with
  | case1 s i hi lit ih => exact ih.trans (SzMono.of_eq rfl rfl rfl rfl rfl rfl (by simp) rfl rfl rfl rfl)
  | case2 => exact SzMono.refl _

/-! ### Search propagation keeps the array sizes -/

theorem searchPropagateLoop_sz {Φ : (Nat → Bool) → Prop} (bound : Nat) (s : Solver) (i : Nat) :
    SInv Φ s → bound = s.vars.toNat → s.propagate ≤ i → i ≤ s.trailL.length →
    (∀ c, s.InDB c → s.InvSAt i c) → SzMono (searchPropagateLoopG bound s i).1 s := by
  fun_induction searchPropagateLoopG bound s i with
  | case1 s i hi lit s' res hpl hres =>
    intro hs hb hp hil hinv
    obtain ⟨po, _⟩ := propLit_step hs hi.1 hp hinv
    simp only [lit, hpl] at po
    exact po.sz
  | case2 s i hi lit s' res hpl hres ih =>
    intro hs hb hp hil hinv
    obtain ⟨po, hs'⟩ := propLit_step hs hi.1 hp hinv
    simp only [lit, hpl] at po hs'
    have hres' : res = none := by simpa using hres
    obtain ⟨ext, hext⟩ := po.trail
    exact (ih hs' (by rw [po.frame.vars]; exact hb) (by rw [po.frame.propagate]; omega)
      (by rw [hext]; simp; have := length_trailL s; omega) (po.invN hres')).trans po.sz
  | case3 s i hi => intro _ _ _ _ _; exact SzMono.refl _

theorem spTail_sz (saved : Nat) (c : Option CRef) (s : Solver) : SzMono (spTail saved c s).1 s := by
  unfold spTail updateConflictsAndTrail updateSearchPropagationStatistics
  cases c <;> dsimp only <;> repeat' split
  all_goals sz_rfl

theorem searchPropagate_sz {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s)
    (hinv : ∀ c, s.InDB c → s.InvS c) : SzMono s.searchPropagateG.1 s := by
  rw [searchPropagate_eq]
  have hs1 : SInv Φ { s with ticks := 0 } :=
    Same.sinv (t := { s with ticks := 0 }) (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hs
  have L := searchPropagateLoop_sz (Φ := Φ) s.vars.toNat { s with ticks := 0 } s.propagate hs1 rfl
    (Nat.le_refl _) hs.levelOK.propLe hinv
  have hT : SzMono ({ s with ticks := 0 } : Solver) s := by sz_rfl
  generalize searchPropagateLoopG s.vars.toNat { s with ticks := 0 } s.propagate = r at L ⊢
  obtain ⟨s2, conflict, i⟩ := r
  rw [searchPropFinish_eq]
  refine (spTail_sz _ _ _).trans (SzMono.trans (b := s2) ?_ (L.trans hT))
  sz_rfl

/-! ### Clause addition keeps the array sizes -/

theorem markAddedLiteralsA_sz (s : Solver) (lits : Array Lit) : SzMono (s.markAddedLiterals lits) s := by
  have := markAddedLiterals_sz lits.toList s
  unfold markAddedLiterals; rw [Array.foldl_toList] at this; exact this

theorem activateLiteralsA_sz (s : Solver) (lits : Array Lit) : SzMono (s.activateLiteralsP lits) s := by
  have := activateLiterals_sz lits.toList s
  unfold activateLiteralsP; rw [Array.foldl_toList] at this; exact this

theorem modifyWatches_sz (s : Solver) (lit : Lit) (f : WVec → WVec) : SzMono (s.modifyWatches lit f) s :=
  SzMono.of_eq rfl rfl rfl rfl rfl (by simp [modifyWatches]) rfl rfl rfl rfl rfl

theorem watchBinary_sz (s : Solver) (a b : Lit) : SzMono (s.watchBinary a b) s :=
  (modifyWatches_sz _ _ _).trans (modifyWatches_sz _ _ _)

theorem watchBlocking_sz (s : Solver) (lit b : Lit) (r : Ref) : SzMono (s.watchBlocking lit b r) s :=
  modifyWatches_sz _ _ _

theorem newBinaryClauseAux_sz (s : Solver) (o w : Bool) (a b : Lit) : SzMono (s.newBinaryClauseAux o w a b) s := by
  unfold newBinaryClauseAux
  dsimp only
  have h1 : SzMono (if w then s.watchBinary a b else s) s := by
    split
    · exact watchBinary_sz _ _ _
    · exact SzMono.refl _
  generalize (if w then s.watchBinary a b else s) = s1 at h1
  refine SzMono.trans (b := (s1.markAddedLiteral a).markAddedLiteral b) ?_
    ((markAddedLiteral_sz _ _).trans ((markAddedLiteral_sz _ _).trans h1))
  sz_rfl

theorem nlcTailG_sz (t : Solver) (orig red : Bool) (res : Ref) (lits : U32Vec) : SzMono (nlcTailG t orig red res lits) t := by
  unfold nlcTailG
  have h1 : SzMono (if red then (if t.firstReducible == INVALID_REF then { t with firstReducible := res } else t)
      else { t.markAddedLiterals lits.toArray with lastIrredundant := res }) t := by
    split
    · split
      · sz_rfl
      · exact SzMono.refl _
    · exact SzMono.trans (b := t.markAddedLiterals lits.toArray) (by sz_rfl) (markAddedLiteralsA_sz _ _)
  generalize (if red then (if t.firstReducible == INVALID_REF then { t with firstReducible := res } else t)
      else { t.markAddedLiterals lits.toArray with lastIrredundant := res }) = t1 at h1
  exact SzMono.trans (b := t1) (by sz_rfl) h1

theorem newLargeClause_sz (s : Solver) (hw : s.watching = true) (orig red : Bool) (glue : UInt32) (lits : U32Vec) :
    SzMono (s.newLargeClause orig red glue lits).2 s := by
  generalize hal : s.arena.allocate red glue lits = R
  obtain ⟨o, b⟩ := R
  cases o with
  | none =>
    unfold newLargeClause; simp only [hal]; sz_rfl
  | some res =>
    rw [newLargeClause_eqG s orig red glue lits b res hal hw]
    refine (nlcTailG_sz _ _ _ _ _).trans ((watchBlocking_sz _ _ _ _).trans ((watchBlocking_sz _ _ _ _).trans ?_))
    sz_rfl

theorem newClause_sz (s : Solver) (hw : s.watching = true) (orig red : Bool) (glue : UInt32) (lits : U32Vec) :
    SzMono (s.newClause orig red glue lits).2 s := by
  unfold newClause
  split
  · exact newBinaryClauseAux_sz _ _ _ _ _
  · exact newLargeClause_sz s hw orig red glue lits

theorem newOriginalClause_sz (s : Solver) (hw : s.watching = true) : SzMono s.newOriginalClause.2 s := by
  unfold newOriginalClause
  dsimp only
  generalize sortLiterals s.asg.values (fun idx => s.asg.aLevel.get! idx.toNat) s.clause 0 s.clause.size = L
  generalize hs1 : ({ s with clause := L } : Solver) = s1
  have hw1 : s1.watching = true := by rw [← hs1]; exact hw
  have h1 : SzMono s1 s := by rw [← hs1]; sz_rfl
  exact (newClause_sz s1 hw1 _ _ _ _).trans h1

theorem backtrackLoop_sz (a : Asg) (s : Solver) (newLevel : UInt32) (p q stop : Nat) :
    ASz (backtrackLoop a s newLevel p q stop).1 a ∧ SzMono (backtrackLoop a s newLevel p q stop).2.1 s := by
  fun_induction backtrackLoop a s newLevel p q stop with
  | case1 a s p q hp lit idx level hkeep a' ih => exact ⟨ih.1.trans ⟨rfl, rfl, rfl, rfl⟩, ih.2⟩
  | case2 a s p q hp lit idx level hkeep notLit a' s' ih =>
    refine ⟨ih.1.trans ⟨by simp [a'], rfl, rfl, rfl⟩, ih.2.trans ?_⟩
    simp only [s']
    split
    · split
      · exact SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (Heap.push_pos_size _ _)
      · exact SzMono.refl _
    · have e : ∀ q : Queue, (q.addUnassignedBack idx).prev = q.prev ∧ (q.addUnassignedBack idx).next = q.next := by
        intro q; unfold Queue.addUnassignedBack; split <;> exact ⟨rfl, rfl⟩
      exact SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl (by rw [(e _).1]) (by rw [(e _).2]) rfl
  | case3 => exact ⟨ASz.refl _, SzMono.refl _⟩

theorem backtrackWUP_sz (s : Solver) (k : UInt32) : SzMono (s.backtrackWithoutUpdatingPhases k) s := by
  unfold backtrackWithoutUpdatingPhases
  split
  · exact SzMono.refl _
  · dsimp only
    have := backtrackLoop_sz (s.shrinkFrames (k.toNat + 1)).asg { s.shrinkFrames (k.toNat + 1) with asg := {} } k
      (s.frameTrailAt (UInt32.ofNat (k.toNat + 1))).toNat (s.frameTrailAt (UInt32.ofNat (k.toNat + 1))).toNat
      (s.shrinkFrames (k.toNat + 1)).asg.trail.size
    generalize backtrackLoop (s.shrinkFrames (k.toNat + 1)).asg { s.shrinkFrames (k.toNat + 1) with asg := {} } k
      (s.frameTrailAt (UInt32.ofNat (k.toNat + 1))).toNat (s.frameTrailAt (UInt32.ofNat (k.toNat + 1))).toNat
      (s.shrinkFrames (k.toNat + 1)).asg.trail.size = r at this
    obtain ⟨a, s', q⟩ := r
    obtain ⟨⟨a1, a2, a3, a4⟩, h2⟩ := this
    exact ⟨h2.size, Nat.le_of_eq a1.symm, Nat.le_of_eq a2.symm, Nat.le_of_eq a3.symm, Nat.le_of_eq a4.symm,
      h2.watches, h2.marks, h2.flags, h2.qprev, h2.qnext, h2.hpos⟩

theorem assignBinary_sz (s : Solver) (lit other : Lit) : SzMono (s.assignBinary lit other) s := by
  unfold assignBinary
  dsimp only
  split <;> exact assign_sz _ _ _ _ _ _

theorem assignReference_sz (s : Solver) (lit : Lit) (r : Ref) : SzMono (s.assignReference lit r) s := by
  unfold assignReference; exact assign_sz _ _ _ _ _ _

theorem addAssign_sz (s : Solver) (n : Nat) (a b : Lit) (r : Ref) : SzMono (s.addAssign n a b r) s := by
  unfold addAssign; split
  · exact assignBinary_sz _ _ _
  · exact assignReference_sz _ _ _

theorem addTail_sz (s : Solver) (n : Nat) (r : Ref) : SzMono (s.addTail n r) s := by
  unfold addTail
  dsimp only
  repeat' split
  all_goals first | exact addAssign_sz _ _ _ _ _ | exact backtrackWUP_sz _ _ | exact SzMono.refl _

end Solver
end LeanKissat
