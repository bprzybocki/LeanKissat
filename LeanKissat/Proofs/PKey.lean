import LeanKissat.Proofs.SearchProp

/-!
# Fields changed only by the search scheduling and the API

`PKey` collects the fields that propagation and clause addition never change: the options, the
mode, the `iterating` flag, the reluctant doubling state, the scheduling limits, the number of
searches (used for the API checks of `kissat_add` and for the search-loop measure), the flag
`large_clauses_watched_after_binary_clauses` (set only by substitution) and the counters
`reductions` and `reordered` (read by the search-loop measure).
-/

namespace LeanKissat
namespace Solver

/-- The fields that only the search scheduling, the API and substitution change. -/
def PKey (s : Solver) := (s.options, s.stable, s.iterating, s.reluctant, s.limits, s.nSearches,
  s.largeClausesWatchedAfterBinaryClauses, s.nReductions, s.nReordered)

theorem PKey.searches {s t : Solver} (h : PKey t = PKey s) : t.nSearches = s.nSearches := by
  simp only [PKey, Prod.mk.injEq] at h; exact h.2.2.2.2.2.1

theorem PKey.lcw {s t : Solver} (h : PKey t = PKey s) :
    t.largeClausesWatchedAfterBinaryClauses = s.largeClausesWatchedAfterBinaryClauses := by
  simp only [PKey, Prod.mk.injEq] at h; exact h.2.2.2.2.2.2.1

theorem markFixedLiteral_pk (s : Solver) (lit : Lit) : PKey (s.markFixedLiteral lit) = PKey s := by
  have h : ∀ (t : Solver) (idx : UInt32), PKey (t.deactivateVariable idx) = PKey t := by
    intro t idx; unfold deactivateVariable; dsimp only; split <;> rfl
  exact h (s.setVarFlag (IDX lit) VarFlags.fixed true) (IDX lit)

theorem propLoop_pk (ignore : Option Ref) (beyond probing jump : Bool) (level : UInt32) (notLit : Lit) :
    ∀ (ws : WVec) (p q : Nat) (a : Asg) (arena : Arena) (delayed : U32Vec) (s : Solver) (ticks : UInt64)
      (res : Option CRef),
    PKey (propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res).s = PKey s := by
  intro ws p q a arena delayed s ticks res
  fun_induction propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res
  all_goals first
    | rfl
    | (rename_i ih; rw [ih]; done)
    | (rename_i ih; rw [ih]; rfl)
    | (rename_i ih; rw [ih]; dsimp (config := {zetaDelta := true}) only; split <;> simp only [markFixedLiteral_pk])

theorem propagateLiteral_pk (s : Solver) (ig : Option Ref) (b : Bool) (lit : Lit) :
    PKey (s.propagateLiteral ig b lit).1 = PKey s := by
  unfold propagateLiteral
  dsimp only
  exact propLoop_pk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem searchPropagateLoop_pk (bound : Nat) : ∀ (s : Solver) (i : Nat),
    PKey (searchPropagateLoopG bound s i).1 = PKey s := by
  intro s i
  fun_induction searchPropagateLoopG bound s i with
  | case1 s i h lit s' res hp hr => rw [← propagateLiteral_pk s none false lit, hp]
  | case2 s i h lit s' res hp hr ih => rw [ih, ← propagateLiteral_pk s none false lit, hp]
  | case3 s i h => rfl

theorem updateConflictsAndTrail_pk (s : Solver) (c : Option CRef) (f cc : Bool) :
    PKey (s.updateConflictsAndTrail c f cc) = PKey s := by
  unfold updateConflictsAndTrail
  split
  · dsimp only; split <;> (try split) <;> (try split) <;> rfl
  · split <;> rfl

theorem searchPropagate_pk (s : Solver) : PKey s.searchPropagateG.1 = PKey s := by
  rw [searchPropagate_eq]
  have h := searchPropagateLoop_pk s.vars.toNat { s with ticks := 0 } s.propagate
  generalize searchPropagateLoopG s.vars.toNat { s with ticks := 0 } s.propagate = R at h
  obtain ⟨u, c, i⟩ := R
  rw [searchPropFinish_eq]
  unfold spTail
  dsimp only
  have e := updateConflictsAndTrail_pk ({ u with propagate := i }.updateSearchPropagationStatistics s.propagate) c
    true true
  split
  · exact e.trans h
  · exact e.trans h

theorem propagateTrailLoop_pk (bound : Nat) (ig : Option Ref) : ∀ (s : Solver) (i : Nat),
    PKey (propagateTrailLoopG bound ig s i).1 = PKey s := by
  intro s i
  fun_induction propagateTrailLoopG bound ig s i with
  | case1 s i h lit s' res hp hr => rw [← propagateLiteral_pk s ig false lit, hp]
  | case2 s i h lit s' res hp hr ih => rw [ih, ← propagateLiteral_pk s ig false lit, hp]
  | case3 s i h => rfl

theorem probingPropagate_pk (s : Solver) (ig : Option Ref) (f : Bool) :
    PKey (s.probingPropagateG ig f).1 = PKey s := by
  unfold probingPropagateG
  dsimp only
  have h := propagateTrailLoop_pk s.vars.toNat ig { s with ticks := 0 } s.propagate
  generalize propagateTrailLoopG s.vars.toNat ig { s with ticks := 0 } s.propagate = R at h ⊢
  obtain ⟨u, c, i⟩ := R
  dsimp only at h ⊢
  rw [updateConflictsAndTrail_pk]; exact h

end Solver
end LeanKissat
