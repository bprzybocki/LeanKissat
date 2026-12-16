import LeanKissat.Search.ElimDense

/-!
# The certificate of dense propagation during sweeping

`kissat_sweep` propagates in dense mode after every swept variable (`kissat_dense_propagate`).
Its certificate is `SDK`: the certificate of some hooks of dense propagation (`DenseHooks`) holds.
`SDK` itself is a certificate of dense propagation (`sdkHooks`), so that the sweeping code needs
no hooks as parameters; the dense propagation of one literal keeps the number of variables.
-/

namespace LeanKissat
namespace Solver

theorem sd_markFixedLiteral_vars (s : Solver) (lit : Lit) : (s.markFixedLiteral lit).vars = s.vars := by
  simp [markFixedLiteral, deactivateVariable, setVarFlag]
  split <;> rfl

theorem sd_assign_vars (s : Solver) (probing : Bool) (level : UInt32) (binary : Bool) (lit : Lit)
    (reason : UInt32) : (s.assign probing level binary lit reason).vars = s.vars := by
  unfold Solver.assign
  split <;> simp [sd_markFixedLiteral_vars]

theorem sd_markRemovedLiteral_vars (s : Solver) (lit : Lit) : (s.markRemovedLiteral lit).vars = s.vars := by
  unfold markRemovedLiteral
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem sd_markRemovedLiterals_vars (s : Solver) (lits : Array Lit) :
    (s.markRemovedLiterals lits).vars = s.vars := by
  unfold markRemovedLiterals
  rw [← Array.foldl_toList]
  generalize lits.toList = l
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => simp only [List.foldl_cons]; rw [ih, sd_markRemovedLiteral_vars]

theorem sd_markClauseAsGarbage_vars (s : Solver) (ref : Ref) : (s.markClauseAsGarbage ref).vars = s.vars := by
  unfold markClauseAsGarbage
  dsimp only
  have h : ∀ t : Solver, (t.decClause (s.arena.redundant ref) false).vars = t.vars := by
    intro t; unfold decClause; split
    · rfl
    · split <;> rfl
  split
  · rw [h, sd_markRemovedLiterals_vars]
  · rw [h]

theorem sd_denseWatchLoop_vars (n : Lit) (ws : WVec) (j : Nat) (t : Solver) :
    (denseWatchLoop n ws j t).2.vars = t.vars := by
  fun_induction denseWatchLoop n ws j t
  all_goals first | rfl | skip
  all_goals rename_i ih
  · exact ih
  · exact ih
  · rw [ih]; unfold fastBinaryAssign; split <;> exact sd_assign_vars _ _ _ _ _ _
  · exact ih
  · rw [ih, sd_markClauseAsGarbage_vars]
  · rw [ih]; unfold assignReference; exact sd_assign_vars _ _ _ _ _ _
  · exact ih

/-- The certificate of dense propagation during sweeping (erased): the certificate of some hooks
  of dense propagation. -/
def SDK (s : Solver) (i : Nat) : Prop := ∃ K : Solver → Nat → Prop, DenseHooks K ∧ K s i

theorem sdkHooks : DenseHooks SDK where
  cap s i := by
    rintro ⟨K, H, hK⟩
    exact H.cap s i hK
  step s i := by
    rintro ⟨K, H, hK⟩ hc hr
    exact ⟨K, H, H.step s i hK hc hr⟩
  vars s lit := sd_denseWatchLoop_vars (NOT lit) (s.watchesOf (NOT lit)) 0 s

end Solver
end LeanKissat
