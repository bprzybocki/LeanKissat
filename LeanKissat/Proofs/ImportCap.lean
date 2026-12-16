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

/-- Importing a new variable within `size` keeps the capacity invariant. -/
theorem CapS.newVar {s : Solver} (h : CapS s) (IL : U32Vec) (IB : ByteArray) (ST : Counters) (EM : U32Vec)
    (hv : s.vars.toNat + 1 ≤ s.size.toNat) (hsm : s.vars.toNat + 1 < 2 ^ 32) : CapS (newVar s IL IB ST EM) := by
  have e := newVar_vars s IL IB ST EM hsm
  unfold CapS at *
  exact ⟨by rw [e]; show _ ≤ s.size.toNat; omega, h.values, h.aLevel, h.aReason, h.aBits, h.watches, h.marks,
    h.flags, h.qprev, h.qnext, h.hpos, h.heap⟩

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

/-! ### Clause addition keeps the array sizes -/

theorem markAddedLiteralsA_sz (s : Solver) (lits : Array Lit) : SzMono (s.markAddedLiterals lits) s := by
  have := markAddedLiterals_sz lits.toList s
  unfold markAddedLiterals; rw [Array.foldl_toList] at this; exact this

theorem activateLiteralsA_sz (s : Solver) (lits : Array Lit) : SzMono (s.activateLiteralsP lits) s := by
  have := activateLiterals_sz lits.toList s
  unfold activateLiteralsP; rw [Array.foldl_toList] at this; exact this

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
  generalize sortLiterals s.asg.values (fun idx => s.asg.aLevel.get! idx.toNat) (fun idx => s.asg.aTrail.get! idx.toNat) s.clause 0 s.clause.size = L
  generalize hs1 : ({ s with clause := L } : Solver) = s1
  have hw1 : s1.watching = true := by rw [← hs1]; exact hw
  have h1 : SzMono s1 s := by rw [← hs1]; sz_rfl
  exact (newClause_sz s1 hw1 _ _ _ _).trans h1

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
