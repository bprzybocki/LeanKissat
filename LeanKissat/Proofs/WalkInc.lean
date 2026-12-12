import LeanKissat.Proofs.Walk

/-!
# The warm-up and the walk never clear `inconsistent` (B13)

Copies of the `notPorted` lemmas of `Proofs/Walk.lean` for `inconsistent`, needing no invariants.
They make the certificate of `kissat_walk` hold vacuously after a conflict of
`kissat_backtrack_propagate_and_flush_trail`, which sets `inconsistent` (`updateConflictsAndTrail`
on the root level).
-/

namespace LeanKissat
namespace Solver

theorem markFixedLiteral_inc (s : Solver) (lit : Lit) : (s.markFixedLiteral lit).inconsistent = s.inconsistent :=
  Flg.inconsistent (flg_of_anaSide (markFixedLiteral_anaSide s lit))

theorem propLoop_inc (ignore : Option Ref) (beyond probing jump : Bool) (level : UInt32) (notLit : Lit) :
    ∀ (ws : WVec) (p q : Nat) (a : Asg) (arena : Arena) (delayed : U32Vec) (s : Solver) (ticks : UInt64)
      (res : Option CRef),
    (propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res).s.inconsistent = s.inconsistent := by
  intro ws p q a arena delayed s ticks res
  fun_induction propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res
  all_goals first
    | rfl
    | (rename_i ih; rw [ih]; done)
    | (rename_i ih; rw [ih]; dsimp (config := {zetaDelta := true}) only; split <;> simp only [markFixedLiteral_inc])

theorem propLoop_inc' (ignore : Option Ref) (beyond probing jump : Bool) (level : UInt32) (notLit : Lit)
    (ws : WVec) (p q : Nat) (a : Asg) (arena : Arena) (delayed : U32Vec) (s : Solver) (ticks : UInt64)
    (res : Option CRef) (r : PropResult)
    (h : propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res = r) :
    r.s.inconsistent = s.inconsistent := h ▸ propLoop_inc ignore beyond probing jump level notLit ws p q a arena delayed s ticks res

theorem propagateLiteral_inc (s : Solver) (ig : Option Ref) (b : Bool) (lit : Lit) :
    (s.propagateLiteral ig b lit).1.inconsistent = s.inconsistent := by
  unfold propagateLiteral
  dsimp only
  exact propLoop_inc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem propagateBeyondLoop_inc {K : Solver → Prop} (hb : BeyondHooks K) : ∀ (s : Solver) (hs : K s) (i : Nat),
    (propagateBeyondLoop hb s hs i).1.inconsistent = s.inconsistent := by
  intro s hs i
  fun_induction propagateBeyondLoop hb s hs i with
  | case1 s hs i h lit ih => rw [ih, propagateLiteral_inc s none true lit]
  | case2 s hs i h => rfl

theorem propagateBeyondConflicts_inc {K : Solver → Prop} (hb : BeyondHooks K) (s : Solver) (hs : K s) :
    (s.propagateBeyondConflicts hb hs).inconsistent = s.inconsistent := by
  unfold propagateBeyondConflicts
  dsimp only
  exact propagateBeyondLoop_inc hb _ _ _

theorem backtrack_inc (s : Solver) (L : UInt32) : (s.backtrackWithoutUpdatingPhases L).inconsistent = s.inconsistent :=
  Flg.inconsistent (flg_of_anaSide (backtrack_anaSide s L))

theorem largestScoreLoop_inc (s : Solver) : s.largestScoreLoop.2.inconsistent = s.inconsistent := by
  rw [largestScoreLoop_eq]

theorem startRandomSequence_inc (s : Solver) : s.startRandomSequence.inconsistent = s.inconsistent := by
  unfold startRandomSequence
  repeat' split
  all_goals first
    | rfl
    | skip
  dsimp only
  split
  · rfl
  · unfold conflictsPlus; dsimp only; split <;> rfl

theorem nextDecisionVariable_inc (s : Solver) (h : DecPre s) :
    (s.nextDecisionVariable h).2.inconsistent = s.inconsistent :=
  nextDecisionVariable_key (fun t => t.inconsistent) (fun _ _ => rfl) startRandomSequence_inc largestScoreLoop_inc
    (fun _ _ => rfl) s h

theorem decide_inc (s : Solver) (hd : DecPre s) (h : s.inconsistent = true) : (s.decide hd).inconsistent = true := by
  rw [decide_eq]
  have h1 : (s.decideStart.nextDecisionVariable (decPre_decideStart hd)).2.inconsistent = true := by
    rw [nextDecisionVariable_inc]
    unfold decideStart; split <;> exact h
  generalize s.decideStart.nextDecisionVariable (decPre_decideStart hd) = R at h1
  obtain ⟨idx, u⟩ := R
  dsimp only at h1 ⊢
  unfold decideOn
  dsimp only
  unfold assignDecision
  rw [Flg.inconsistent (flg_of_anaSide (assign_anaSide _ _ _ _ _ _))]
  exact h1

theorem warmupLoop_inc {K W : Solver → Prop} (hk : WarmHooks K W) : ∀ (fuel : Nat) (s : Solver) (hW : W s)
    (hw : s.warming = true) (hs : s.stable = true),
    s.inconsistent = true → (warmupLoop hk s hW hw hs fuel).inconsistent = true := by
  intro fuel
  induction fuel with
  | zero => intro s _ _ _ h; exact h
  | succ n ih =>
    intro s hW hw hs h
    unfold warmupLoop
    split
    · exact h
    · exact ih _ _ _ _ (by rw [propagateBeyondConflicts_inc]; exact decide_inc s _ h)

theorem warmup_inc {K W : Solver → Prop} (hk : WarmHooks K W) (s : Solver) (hs : s.stable = true) (hW : W s)
    (h : s.inconsistent = true) : (s.warmup hk hs hW).inconsistent = true := by
  unfold warmup
  dsimp only
  rw [backtrack_inc]
  exact warmupLoop_inc hk _ _ _ _ _ h

theorem deleteBinary_inc (s : Solver) (a b : Lit) : (s.deleteBinary a b).inconsistent = s.inconsistent := by
  have := congrArg Solver.inconsistent (strip_deleteBinary s a b); exact this

theorem flushLargeWatchesIrredundant_inc (s : Solver) :
    s.flushLargeWatchesIrredundant.2.inconsistent = s.inconsistent := by
  unfold flushLargeWatchesIrredundant
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun st : U32Vec × ByteArray × Array WVec × Solver => st.2.2.2.inconsistent = s.inconsistent)
    (P := fun r : U32Vec × Solver => r.2.inconsistent = s.inconsistent) ?_ (fun st h => h)
  apply forIn_range_inv (fun st : U32Vec × ByteArray × Array WVec × Solver => st.2.2.2.inconsistent = s.inconsistent) _ _ ?_ _ rfl
  intro l st hst
  refine id_bind_inv (Q := fun _ => True)
    (P := fun r : ForInStep (U32Vec × ByteArray × Array WVec × Solver) => r.value.2.2.2.inconsistent = s.inconsistent)
    trivial ?_
  intro m _
  exact flwLoop_gen (fun t => t.inconsistent = s.inconsistent) (fun t a b h => (deleteBinary_inc t a b).trans h) _ _ _ _ _ _ _ _ hst

theorem decClause_inc (s : Solver) (r b : Bool) : (s.decClause r b).inconsistent = s.inconsistent := by
  unfold decClause; split
  · rfl
  · split <;> rfl

theorem markClauseAsGarbage_inc (s : Solver) (c : Ref) : (s.markClauseAsGarbage c).inconsistent = s.inconsistent := by
  unfold markClauseAsGarbage
  dsimp only
  show (decClause _ _ _).inconsistent = _
  rw [decClause_inc]
  split
  · have := congrArg Solver.inconsistent (strip_markRemovedLiterals s (s.arena.lits c)); exact this
  · rfl

theorem connectLargeCounters_inc (values : ByteArray) (s : Solver) (refs : U32Vec) (wss : Array WVec)
    (counts poss unsat : Array UInt32) (cref : Nat) (wsize : Float) :
    (connectLargeCounters values s refs wss counts poss unsat cref wsize).1.inconsistent = s.inconsistent := by
  unfold connectLargeCounters
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun st : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 ×
    Nat × Float => st.1.inconsistent = s.inconsistent)
    (P := fun r : Solver × WConn => r.1.inconsistent = s.inconsistent) ?_ (fun st h => h)
  rw [← Array.forIn_toList]
  apply forIn_list_inv (fun st : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 ×
    Nat × Float => st.1.inconsistent = s.inconsistent) _ ?_ _ _ rfl
  intro c st hst
  split
  · exact hst
  split
  · exact hst
  split
  · exact hst
  show (fun st' : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 × Nat × Float =>
    st'.1.inconsistent = s.inconsistent) (ForInStep.value (if _ = true then _ else _))
  split
  · show (st.1.markClauseAsGarbage c).inconsistent = _
    rw [markClauseAsGarbage_inc]; exact hst
  · show (fun st' : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 × Nat × Float =>
      st'.1.inconsistent = s.inconsistent) (ForInStep.value (if _ = true then _ else _))
    split <;> exact hst

theorem walkSearch_inc (u : Solver) (irr : U32Vec) (clauses random : UInt64) (vars : Nat)
    (values bestValues : ByteArray) (lc : WConn) :
    (walkSearch u irr clauses random vars values bestValues lc).inconsistent = u.inconsistent := by
  obtain ⟨p, ov, st, _, h2⟩ := walkSearch_spec u irr clauses random vars values bestValues lc
  rw [h2]

theorem walkMid_inc (irr : U32Vec) (s : Solver) : (walkMid irr s).inconsistent = s.inconsistent := by
  unfold walkMid
  dsimp only
  rw [walkSearch_inc, connectLargeCounters_inc]

/-- The certificate of `walking_phase` holds vacuously on an inconsistent state. -/
theorem walkingPre_incons (s : Solver) (h : s.inconsistent = true) : WalkingPre s := by
  intro hc
  rw [walkMid_inc, flushLargeWatchesIrredundant_inc] at hc
  exact absurd (show s.inconsistent = false from hc) (by simp [h])

end Solver
end LeanKissat
