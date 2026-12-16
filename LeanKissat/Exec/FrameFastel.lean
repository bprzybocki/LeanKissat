import LeanKissat.Exec.FrameFactor
import LeanKissat.Proofs.ElimGEq
import LeanKissat.Search.Preprocess
import LeanKissat.Proofs.FastelCountLL

/-!
# The scheduling fields along fast elimination (`SKey` and `first_reducible`)

Fast variable elimination (`kissat_fast_variable_elimination`, fastel.c) keeps the scheduling
fields of the search loop (`SKey`) and `first_reducible` (`FacKey`): it adds irredundant clauses
only, learns units and deletes clauses.
-/

namespace LeanKissat
namespace Solver

theorem FacKey.mk {s t : Solver} (h1 : SKey t = SKey s) (h2 : t.firstReducible = s.firstReducible) :
    FacKey t = FacKey s := by
  unfold FacKey; rw [h1, h2]

theorem fk_stats (t : Solver) (st : Counters) : FacKey { t with stats := st } = FacKey t := rfl
theorem fk_clause (t : Solver) (c : U32Vec) : FacKey { t with clause := c } = FacKey t := rfl
theorem fk_marks (t : Solver) (m : ByteArray) : FacKey { t with marks := m } = FacKey t := rfl
theorem fk_incons (t : Solver) (b : Bool) : FacKey { t with inconsistent := b } = FacKey t := rfl
theorem fk_np (t : Solver) (b : Bool) : FacKey { t with notPorted := b } = FacKey t := rfl
theorem fk_modifyWatches (t : Solver) (l : Lit) (f : WVec → WVec) : FacKey (t.modifyWatches l f) = FacKey t := rfl
theorem fk_setVarFlag (t : Solver) (i b : UInt32) (on : Bool) : FacKey (t.setVarFlag i b on) = FacKey t := rfl
theorem fk_watchBlocking (t : Solver) (l b : Lit) (r : Ref) : FacKey (t.watchBlocking l b r) = FacKey t := rfl

/-! ### Assignments, weakening and the dense propagation -/

theorem assign_fk (s : Solver) (p : Bool) (k : UInt32) (b : Bool) (l : Lit) (r : UInt32) :
    FacKey (s.assign p k b l r) = FacKey s :=
  FacKey.mk (assign_sk _ _ _ _ _ _) (LKey.fr (assign_lkey _ _ _ _ _ _))

theorem learnedUnit_fk (s : Solver) (l : Lit) : FacKey (s.learnedUnit l) = FacKey s := assign_fk _ _ _ _ _ _

theorem fastBinaryAssign_fk (s : Solver) (p : Bool) (k : UInt32) (l o : Lit) :
    FacKey (s.fastBinaryAssign p k l o) = FacKey s := by
  unfold fastBinaryAssign; split <;> exact assign_fk _ _ _ _ _ _

theorem assignReference_fk (s : Solver) (l : Lit) (r : Ref) : FacKey (s.assignReference l r) = FacKey s := by
  unfold assignReference; exact assign_fk _ _ _ _ _ _

theorem deactivateVariable_fr (s : Solver) (idx : UInt32) :
    (s.deactivateVariable idx).firstReducible = s.firstReducible := by
  unfold deactivateVariable; dsimp only; split <;> rfl

theorem markEliminatedVariable_fk (s : Solver) (idx : UInt32) :
    FacKey (s.markEliminatedVariable idx) = FacKey s :=
  FacKey.mk (markEliminatedVariable_sk s idx) (deactivateVariable_fr (s.setVarFlag idx VarFlags.eliminated true) idx)

theorem pushClauseLiteral_fk (s : Solver) (l : Lit) : FacKey (s.pushClauseLiteral l) = FacKey s := by
  unfold pushClauseLiteral; split <;> rfl

theorem weakenBinary_fk (s : Solver) (a b : Lit) : FacKey (s.weakenBinary a b) = FacKey s :=
  pushClauseLiteral_fk _ _

theorem weakenClause_fk (s : Solver) (l : Lit) (c : Ref) : FacKey (s.weakenClause l c) = FacKey s := by
  unfold weakenClause
  rw [fk_afoldl _ (fun t o => by split; exact pushClauseLiteral_fk _ _; rfl)]; rfl

theorem updateAfterRemovingVariable_fk (s : Solver) (idx : UInt32) :
    FacKey (s.updateAfterRemovingVariable idx) = FacKey s := by
  unfold updateAfterRemovingVariable
  split
  · rfl
  split
  · rfl
  dsimp only; split <;> rfl

theorem updateAfterRemovingClause_fk (s : Solver) (c : Ref) (e : Lit) :
    FacKey (s.updateAfterRemovingClause c e) = FacKey s := by
  unfold updateAfterRemovingClause
  split
  · rfl
  · exact fk_afoldl _ (fun t l => by split; exact updateAfterRemovingVariable_fk _ _; rfl) _ _

theorem eliminateClause_fk (s : Solver) (c : Ref) (l : Lit) : FacKey (s.eliminateClause c l) = FacKey s := by
  unfold eliminateClause; rw [updateAfterRemovingClause_fk, markClauseAsGarbage_fk]

theorem denseWatchLoop_fk (n : Lit) (ws : WVec) : ∀ (i : Nat) (s : Solver),
    FacKey (denseWatchLoop n ws i s).2 = FacKey s := by
  intro i s
  fun_induction denseWatchLoop n ws i s
  all_goals first
    | rfl
    | (rename_i ih; exact ih)
    | (rename_i ih; exact ih.trans (fastBinaryAssign_fk _ _ _ _ _))
    | (rename_i ih; exact ih.trans (markClauseAsGarbage_fk _ _))
    | (rename_i ih; exact ih.trans (assignReference_fk _ _ _))

theorem densePropagateLiteral_fk (s : Solver) (l : Lit) : FacKey (s.densePropagateLiteral l).2 = FacKey s := by
  unfold densePropagateLiteral; exact denseWatchLoop_fk _ _ _ _

theorem densePropagateLoop_fk (bound : Nat) : ∀ (s : Solver) (i : Nat),
    FacKey (densePropagateLoopG bound s i).2.1 = FacKey s := by
  intro s i
  fun_induction densePropagateLoopG bound s i
  · rename_i t _ _ lit res t' he _
    have := densePropagateLiteral_fk t lit
    rw [he] at this; exact this
  · rename_i t _ _ lit res t' he _ ih
    rw [ih]
    have := densePropagateLiteral_fk t lit
    rw [he] at this; exact this
  · rfl

theorem densePropagate_fk (s : Solver) : FacKey s.densePropagateG.2 = FacKey s := by
  unfold densePropagateG
  dsimp only
  have := densePropagateLoop_fk s.vars.toNat s s.propagate
  generalize densePropagateLoopG s.vars.toNat s s.propagate = r at this ⊢
  obtain ⟨res, t1, i⟩ := r
  split
  · exact this
  · exact this

theorem flushUnitWatches_fk (unit : Lit) (ws : WVec) : ∀ (p : Nat) (out : Array UInt32) (s : Solver),
    FacKey (flushUnitWatches unit ws p out s).2 = FacKey s := by
  intro p out s
  fun_induction flushUnitWatches unit ws p out s
  · rename_i t _ _ _ _ t' ih
    rw [ih]
    show FacKey (if _ then _ else t) = FacKey t
    split
    · exact updateAfterRemovingVariable_fk _ _
    · rfl
  · rename_i t _ _ _ _ t' ih
    rw [ih]
    show FacKey (if _ then t.eliminateClause _ unit else t) = FacKey t
    split
    · exact eliminateClause_fk _ _ _
    · rfl
  · rfl

theorem flushUnitsLoop_fk (e : Nat) : ∀ (i : Nat) (s : Solver), FacKey (flushUnitsLoop e i s) = FacKey s := by
  intro i s
  fun_induction flushUnitsLoop e i s
  · rename_i ih; exact ih
  · rename_i i t hi u ws hz out t1 hfu t2 ih
    rw [ih]
    have h1 := flushUnitWatches_fk u ws 0 #[] t
    rw [hfu] at h1
    show FacKey (if out.size == ws.size then t1 else t1.modifyWatches u (fun _ => ⟨out⟩)) = _
    split
    · exact h1
    · exact h1
  · rfl

theorem flushUnitsWhileConnectedG_fk (s : Solver) : FacKey s.flushUnitsWhileConnectedG = FacKey s := by
  unfold flushUnitsWhileConnectedG
  dsimp only
  split
  · rfl
  · have h1 := densePropagate_fk s
    generalize s.densePropagateG = r at h1 ⊢
    obtain ⟨res, t⟩ := r
    cases res
    · exact h1
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      rw [flushUnitsLoop_fk]; exact h1

/-! ### Dense mode -/

theorem connectIrrLoop_fk (last : Ref) : ∀ (cs : List Ref) (s : Solver), FacKey (connectIrrLoop last cs s) = FacKey s := by
  intro cs
  induction cs with
  | nil => intro t; rfl
  | cons c cs ih =>
    intro t
    unfold connectIrrLoop
    split
    · rfl
    split
    · exact ih t
    split
    · exact ih t
    split
    · exact (ih _).trans (markClauseAsGarbage_fk t c)
    · exact (ih _).trans (connectClause_fk t c)

theorem fastelStart_fk (s : Solver) : FacKey s.fastelStart = FacKey s := by
  unfold fastelStart connectIrredundantLargeClauses
  rw [connectIrrLoop_fk]
  exact flushLargeWatches_fk s

theorem flushLargeConnected_fr (s : Solver) : s.flushLargeConnected.firstReducible = s.firstReducible := by
  unfold flushLargeConnected
  dsimp only [Id.run]
  exact id_bind_inv (Q := fun _ => True) (P := fun r : Solver => r.firstReducible = s.firstReducible)
    trivial (fun _ _ => rfl)

theorem resumeWatchStep_fk (s : Solver) (r : Ref) : FacKey (s.resumeWatchStep r) = FacKey s := by
  unfold resumeWatchStep
  split
  · rfl
  split
  · exact markClauseAsGarbage_fk _ _
  · dsimp only
    rw [fk_watchBlocking, fk_watchBlocking]
    simp only [FacKey, SKey]

theorem resumeSparseModeElimG_fr (s : Solver) : s.resumeSparseModeElimG.firstReducible = s.firstReducible := by
  unfold resumeSparseModeElimG
  split
  · rfl
  dsimp only
  have base : ({ ({ s.flushLargeConnected with watching := true } : Solver).resumeWatchingAfterElim with
      propagate := 0 } : Solver).firstReducible = s.firstReducible := by
    show ({ s.flushLargeConnected with watching := true } : Solver).resumeWatchingAfterElim.firstReducible = _
    have h := congrArg Prod.snd (fk_afoldl _ resumeWatchStep_fk
      (({ s.flushLargeConnected with watching := true } : Solver).arena.clauseRefsFrom 0)
      ({ s.flushLargeConnected with watching := true } : Solver))
    unfold resumeWatchingAfterElim
    exact h.trans (flushLargeConnected_fr s)
  split
  · exact (LKey.fr (probingPropagate_lkey _ _ _)).trans base
  · exact (LKey.fr (searchPropagate_li _)).trans base

theorem resumeSparseModeElim_fk (s : Solver) (h : ResumeElimPre s) :
    FacKey (s.resumeSparseModeElim h) = FacKey s := by
  rw [resumeSparseModeElim_eqG]
  exact FacKey.mk (resumeSparseModeElim_sk s) (resumeSparseModeElimG_fr s)

theorem resumeSparseModeElimG_fk (s : Solver) : FacKey s.resumeSparseModeElimG = FacKey s :=
  FacKey.mk (resumeSparseModeElim_sk s) (resumeSparseModeElimG_fr s)

/-! ### Flushing occurrences (`flush_occurrences`) -/

theorem flushOccSatLoop_fk (c : Ref) (n : Nat) : ∀ (i q : Nat) (s : Solver),
    FacKey (flushOccSatLoop c n i q s).2 = FacKey s := by
  intro i q s
  fun_induction flushOccSatLoop c n i q s
  · rename_i ih; exact ih.trans (markClauseAsGarbage_fk _ _)
  · rename_i ih; exact ih
  · rfl

theorem fastForwardSubsumed_fk (s : Solver) (c : Ref) : FacKey (s.fastForwardSubsumed c).2 = FacKey s := by
  unfold fastForwardSubsumed
  dsimp only
  generalize Solver.ffsMaxLoop _ _ _ _ _ _ _ = R
  obtain ⟨mo, m⟩ := R
  dsimp only
  split
  · rw [fk_stats, fk_stats, markClauseAsGarbage_fk, fk_marks, fk_marks]
  · rw [fk_marks, fk_marks]

theorem flushOccLoop_fk (lit : Lit) (e : Nat) (p q res : Nat) (s : Solver) :
    FacKey (flushOccLoop lit e p q res s).2.2.2 = FacKey s := by
  rw [flushOccLoop]
  split
  · dsimp only
    generalize (s.watchesOf lit).get! p = w
    have h0 : FacKey (s.modifyWatches lit (·.set! q w)) = FacKey s := rfl
    generalize s.modifyWatches lit (·.set! q w) = X at h0 ⊢
    split
    · split
      · rw [flushOccLoop_fk lit e (p + 1)]; exact h0
      split
      · rw [flushOccLoop_fk lit e (p + 1)]; exact h0
      split
      · exact h0
      · rw [flushOccLoop_fk lit e (p + 1)]; exact h0
    · split
      · rw [flushOccLoop_fk lit e (p + 1)]; exact h0
      split
      · exact h0
      · have h1 := flushOccSatLoop_fk (watchRef w) (X.arena.size (watchRef w)).toNat 0 (q + 1) X
        generalize flushOccSatLoop (watchRef w) (X.arena.size (watchRef w)).toNat 0 (q + 1) X = R1 at h1 ⊢
        obtain ⟨q1, X1⟩ := R1
        dsimp only at h1 ⊢
        have h2 : FacKey (if X1.options.fastelsub != 0 then X1.fastForwardSubsumed (watchRef w)
            else (false, X1)).2 = FacKey X1 := by
          split
          · exact fastForwardSubsumed_fk _ _
          · rfl
        generalize (if X1.options.fastelsub != 0 then X1.fastForwardSubsumed (watchRef w)
          else (false, X1)) = R2 at h2 ⊢
        obtain ⟨sub, X2⟩ := R2
        dsimp only at h2 ⊢
        split
        · rw [flushOccLoop_fk lit e (p + 1)]; exact h2.trans (h1.trans h0)
        split
        · exact h2.trans (h1.trans h0)
        · rw [flushOccLoop_fk lit e (p + 1)]; exact h2.trans (h1.trans h0)
  · rfl
termination_by e - p

theorem flushOccurrences_fk (s : Solver) (lit : Lit) : FacKey (s.flushOccurrences lit).2 = FacKey s := by
  unfold flushOccurrences
  dsimp only
  have h := flushOccLoop_fk lit (s.watchesOf lit).size 0 0 0 s
  generalize flushOccLoop lit (s.watchesOf lit).size 0 0 0 s = R at h ⊢
  obtain ⟨p, q, res, t⟩ := R
  dsimp only at h ⊢
  split
  · rw [fk_modifyWatches]; exact h
  · exact h

/-! ### Adding resolvents (`do_fast_resolve`) -/

theorem doFastResolveBinaryBinary_fk (s : Solver) (a b : Lit) :
    FacKey (s.doFastResolveBinaryBinary a b) = FacKey s := by
  unfold doFastResolveBinaryBinary
  split
  · rfl
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · exact learnedUnit_fk _ _
  split
  · exact learnedUnit_fk _ _
  split
  · exact learnedUnit_fk _ _
  refine Eq.trans ?_ ((newIrredundantClause_fk ({ s with clause := (s.clause.push a).push b } : Solver)).trans ?_)
  · simp only [FacKey, SKey]
  · rfl

theorem dfrBinLargeLoop_fk (pivot : UInt32) (lit : Lit) (c : Ref) (n : Nat) : ∀ (i : Nat) (s : Solver),
    FacKey (dfrBinLargeLoop pivot lit c n i s).2 = FacKey s := by
  intro i s
  fun_induction dfrBinLargeLoop pivot lit c n i s
  · rename_i ih; exact ih
  · rename_i ih; exact ih
  · rfl
  · rename_i ih; exact ih
  · exact markClauseAsGarbage_fk _ _
  · rename_i ih; exact ih
  · rfl

theorem doFastResolveBinaryLarge_fk (s : Solver) (pivot : UInt32) (lit : Lit) (c : Ref) :
    FacKey (s.doFastResolveBinaryLarge pivot lit c) = FacKey s := by
  unfold doFastResolveBinaryLarge
  split
  · rfl
  dsimp only
  split
  · rfl
  have h0 : FacKey (if s.value lit == 0 then ({ s with clause := s.clause.push lit } : Solver) else s) =
      FacKey s := by
    split <;> rfl
  generalize (if s.value lit == 0 then ({ s with clause := s.clause.push lit } : Solver) else s) = s0 at h0 ⊢
  have h1 := dfrBinLargeLoop_fk pivot lit c (s0.arena.size c).toNat 0 s0
  generalize dfrBinLargeLoop pivot lit c (s0.arena.size c).toNat 0 s0 = R at h1 ⊢
  obtain ⟨ok, t⟩ := R
  dsimp only at h1 ⊢
  split
  · rw [fk_clause]; exact h1.trans h0
  split
  · rw [fk_incons]; exact h1.trans h0
  split
  · rw [learnedUnit_fk, fk_clause]; exact h1.trans h0
  refine Eq.trans ?_ ((newIrredundantClause_fk t).trans (h1.trans h0))
  simp only [FacKey, SKey]

theorem doFastResolveLargeLarge_fk (s : Solver) (pivot : UInt32) (c d : Ref) :
    FacKey (s.doFastResolveLargeLarge pivot c d) = FacKey s := by
  unfold doFastResolveLargeLarge
  split
  · rfl
  split
  · rfl
  dsimp only
  generalize Solver.dfrLargeFirstLoop _ _ _ _ _ _ _ = R1
  obtain ⟨ok1, cl1, m1⟩ := R1
  dsimp only
  split
  · simp only [FacKey, SKey]
  generalize Solver.dfrLargeSecondLoop _ _ _ _ _ _ _ = R2
  obtain ⟨ok2, cl2⟩ := R2
  dsimp only
  split
  · simp only [FacKey, SKey]
  split
  · simp only [FacKey, SKey]
  split
  · rw [learnedUnit_fk]; simp only [FacKey, SKey]
  generalize hN : Solver.newIrredundantClause _ = N
  have hu : FacKey N.2 = FacKey s := by
    rw [← hN, newIrredundantClause_fk]; simp only [FacKey, SKey]
  refine Eq.trans ?_ hu
  simp only [FacKey, SKey]

theorem doFastResolve_fk (s : Solver) (pivot : UInt32) (cw dw : UInt32) :
    FacKey (s.doFastResolve pivot cw dw) = FacKey s := by
  unfold doFastResolve
  dsimp only
  split
  · exact doFastResolveBinaryBinary_fk _ _ _
  split
  · exact doFastResolveBinaryLarge_fk _ _ _ _
  split
  · exact doFastResolveBinaryLarge_fk _ _ _ _
  · exact doFastResolveLargeLarge_fk _ _ _ _

/-! ### Eliminating the pivot (`do_fast_eliminate`) -/

theorem fastDeleteAndWeakenLoop_fk (lit : Lit) (ws : WVec) (p : Nat) (s : Solver) :
    FacKey (fastDeleteAndWeakenLoop lit ws p s) = FacKey s := by
  rw [fastDeleteAndWeakenLoop]
  split
  · dsimp only
    split
    · rw [fastDeleteAndWeakenLoop_fk, deleteBinary_fk]
      split
      · exact weakenBinary_fk _ _ _
      · rfl
    · split
      · exact fastDeleteAndWeakenLoop_fk lit ws (p + 1) s
      · rw [fastDeleteAndWeakenLoop_fk, markClauseAsGarbage_fk]
        split
        · exact weakenClause_fk _ _ _
        · rfl
  · rfl
termination_by ws.size - p

theorem fastDeleteAndWeakenClauses_fk (s : Solver) (lit : Lit) :
    FacKey (s.fastDeleteAndWeakenClauses lit) = FacKey s := by
  unfold fastDeleteAndWeakenClauses
  dsimp only
  rw [fk_modifyWatches]
  exact fastDeleteAndWeakenLoop_fk _ _ _ _

theorem doFastEliminateInner_fk (pivot cw : UInt32) (qs : WVec) : ∀ (j : Nat) (s : Solver),
    FacKey (doFastEliminateInner pivot cw qs j s).2 = FacKey s := by
  intro j s
  fun_induction doFastEliminateInner pivot cw qs j s
  · exact doFastResolve_fk _ _ _ _
  · rename_i ih; exact ih.trans (doFastResolve_fk _ _ _ _)
  · rfl

theorem doFastEliminateOuter_fk (pivot : UInt32) (ps qs : WVec) (i : Nat) (s : Solver) :
    FacKey (doFastEliminateOuter pivot ps qs i s).2 = FacKey s := by
  rw [doFastEliminateOuter]
  split
  · rename_i hi
    have h1 := doFastEliminateInner_fk pivot ps[i] qs 0 s
    generalize doFastEliminateInner pivot ps[i] qs 0 s = R at h1 ⊢
    obtain ⟨ok, t⟩ := R
    dsimp only at h1 ⊢
    split
    · exact h1
    · rw [doFastEliminateOuter_fk]; exact h1
  · rfl
termination_by ps.size - i

theorem doFastEliminate_fk (s : Solver) (pivot : UInt32) : FacKey (s.doFastEliminate pivot) = FacKey s := by
  unfold doFastEliminate
  dsimp only
  have h1 := doFastEliminateOuter_fk pivot (s.watchesOf (LIT pivot)) (s.watchesOf (NOT (LIT pivot))) 0 s
  generalize doFastEliminateOuter pivot (s.watchesOf (LIT pivot)) (s.watchesOf (NOT (LIT pivot))) 0 s = R at h1 ⊢
  obtain ⟨ok, t⟩ := R
  dsimp only at h1 ⊢
  split
  · exact h1
  · rw [fastDeleteAndWeakenClauses_fk, fastDeleteAndWeakenClauses_fk, markEliminatedVariable_fk, fk_stats, fk_stats]
    exact h1

/-! ### Counting resolvents (`can_fast_resolve`) -/

theorem canFastResolveBinaryBinary_fk (s : Solver) (a b : Lit) :
    FacKey (s.canFastResolveBinaryBinary a b).2 = FacKey s := by
  unfold canFastResolveBinaryBinary
  split
  · rfl
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · exact learnedUnit_fk _ _
  split
  · exact learnedUnit_fk _ _
  split
  · exact learnedUnit_fk _ _
  · rfl

theorem cfrBinLargeScan_fk (lit : Lit) (c : Ref) (n : Nat) : ∀ (i : Nat) (f : Bool) (s : Solver),
    FacKey (cfrBinLargeScan lit c n i f s).2 = FacKey s := by
  intro i f s
  fun_induction cfrBinLargeScan lit c n i f s
  · rfl
  · exact markClauseAsGarbage_fk _ _
  · rename_i ih; exact ih
  · rfl

theorem canFastResolveBinaryLarge_fk (s : Solver) (pivot : UInt32) (lit : Lit) (c : Ref) :
    FacKey (s.canFastResolveBinaryLarge pivot lit c).2 = FacKey s := by
  unfold canFastResolveBinaryLarge
  split
  · rfl
  split
  · rfl
  have h1 := cfrBinLargeScan_fk lit c (s.arena.size c).toNat 0 false s
  generalize cfrBinLargeScan lit c (s.arena.size c).toNat 0 false s = R at h1 ⊢
  obtain ⟨o, t⟩ := R
  rcases o with _ | b
  · exact h1
  cases b
  · exact h1
  dsimp only
  rw [markClauseAsGarbage_fk, fk_clause]
  refine Eq.trans ?_ h1
  split
  · simp only [FacKey, SKey]
  split
  · rw [learnedUnit_fk]; simp only [FacKey, SKey]
  · rw [newIrredundantClause_fk]; simp only [FacKey, SKey]

theorem cfrLargeFirstLoop_fk (pivot : UInt32) (c : Ref) (n : Nat) : ∀ (i : Nat) (s : Solver),
    FacKey (cfrLargeFirstLoop pivot c n i s).2 = FacKey s := by
  intro i s
  fun_induction cfrLargeFirstLoop pivot c n i s
  · rename_i ih; exact ih
  · rename_i ih; exact ih
  · exact markClauseAsGarbage_fk _ _
  · rename_i ih; exact ih
  · rfl

theorem cfrLargeSecondLoop_fk (pivot : UInt32) (d : Ref) (n : Nat) : ∀ (i : Nat) (s : Solver),
    FacKey (cfrLargeSecondLoop pivot d n i s).2 = FacKey s := by
  intro i s
  fun_induction cfrLargeSecondLoop pivot d n i s
  · rename_i ih; exact ih
  · rename_i ih; exact ih
  · exact markClauseAsGarbage_fk _ _
  · rfl
  · rename_i ih; exact ih
  · rename_i ih; exact ih
  · rfl

theorem llSub_fk (s : Solver) (cS dS : Bool) (c d : Ref) : FacKey (llSub s cS dS c d).2 = FacKey s := by
  unfold llSub
  split
  · dsimp only
    rw [fk_clause]
    generalize hN : Solver.newIrredundantClause _ = N
    have hu : FacKey N.2 = FacKey s := by rw [← hN, newIrredundantClause_fk]; rfl
    generalize N.2 = u at hu ⊢
    have k1 : FacKey (if cS = true then u.markClauseAsGarbage c else u) = FacKey s := by
      split
      · rw [markClauseAsGarbage_fk]; exact hu
      · exact hu
    generalize (if cS = true then u.markClauseAsGarbage c else u) = u1 at k1 ⊢
    have k2 : FacKey (if dS = true then u1.markClauseAsGarbage d else u1) = FacKey s := by
      split
      · rw [markClauseAsGarbage_fk]; exact k1
      · exact k1
    generalize (if dS = true then u1.markClauseAsGarbage d else u1) = u2 at k2 ⊢
    split
    · rw [fk_stats]; exact k2
    · exact k2
  · rfl

theorem llDone_fk (s : Solver) (c d : Ref) : FacKey (llDone s c d).2 = FacKey s := by
  unfold llDone
  dsimp only
  split
  · rfl
  split
  · rw [fk_clause, learnedUnit_fk]
  · rw [llSub_fk, fk_marks, fk_marks]

theorem llAfter_fk (r : CfrScan) (s : Solver) (c d : Ref) : FacKey (llAfter r s c d).2 = FacKey s := by
  cases r
  · rw [llAfter_sat]; rfl
  · rw [llAfter_taut]; rfl
  · rw [llAfter_done, llDone_fk, fk_marks]

theorem canFastResolveLargeLarge_fk (s : Solver) (pivot : UInt32) (c d : Ref) :
    FacKey (s.canFastResolveLargeLarge pivot c d).2 = FacKey s := by
  cases hg : s.arena.garbage c
  · cases hg2 : s.arena.garbage d
    · rw [cfrLL_eq s pivot c d hg hg2]
      have h1 := cfrLargeFirstLoop_fk pivot c (s.arena.size c).toNat 0 s
      generalize cfrLargeFirstLoop pivot c (s.arena.size c).toNat 0 s = R1 at h1 ⊢
      obtain ⟨ok, t1⟩ := R1
      have key : ∀ q : CfrScan × Solver, FacKey q.2 = FacKey t1 → FacKey (llAfter q.1 q.2 c d).2 = FacKey s :=
        fun q hq => (llAfter_fk _ _ _ _).trans (hq.trans h1)
      apply key
      cases ok
      · rw [llq_false]
      · rw [llq_true]; exact cfrLargeSecondLoop_fk _ _ _ _ _
    · rw [cfrLL_gd hg hg2]
  · rw [cfrLL_gc hg]

theorem canFastResolve_fk (s : Solver) (pivot : UInt32) (cw dw : UInt32) :
    FacKey (s.canFastResolve pivot cw dw).2 = FacKey s := by
  unfold canFastResolve
  dsimp only
  split
  · exact canFastResolveBinaryBinary_fk _ _ _
  split
  · exact canFastResolveBinaryLarge_fk _ _ _ _
  split
  · exact canFastResolveBinaryLarge_fk _ _ _ _
  · exact canFastResolveLargeLarge_fk _ _ _ _

theorem resolventsLimitedInner_fk (pivot : UInt32) (limit : Nat) (cw : UInt32) (qs : WVec) (j resolved : Nat)
    (s : Solver) : FacKey (resolventsLimitedInner pivot limit cw qs j resolved s).2 = FacKey s := by
  rw [resolventsLimitedInner]
  split
  · rename_i hj
    have h1 := canFastResolve_fk s pivot cw qs[j]
    generalize s.canFastResolve pivot cw qs[j] = R at h1 ⊢
    obtain ⟨b, t⟩ := R
    dsimp only at h1 ⊢
    generalize (if b = true then resolved + 1 else resolved) = r'
    split
    · exact h1
    split
    · exact h1
    · rw [resolventsLimitedInner_fk]; exact h1
  · rfl
termination_by qs.size - j

theorem resolventsLimitedOuter_fk (pivot : UInt32) (limit : Nat) (ps qs : WVec) (i resolved : Nat) (s : Solver) :
    FacKey (resolventsLimitedOuter pivot limit ps qs i resolved s).2 = FacKey s := by
  rw [resolventsLimitedOuter]
  split
  · rename_i hi
    have h1 := resolventsLimitedInner_fk pivot limit ps[i] qs 0 resolved s
    generalize resolventsLimitedInner pivot limit ps[i] qs 0 resolved s = R at h1 ⊢
    obtain ⟨o, t⟩ := R
    cases o
    · dsimp only; exact h1
    · dsimp only; rw [resolventsLimitedOuter_fk]; exact h1
  · rfl
termination_by ps.size - i

theorem resolventsLimited_fk (s : Solver) (pivot : UInt32) (limit : Nat) :
    FacKey (s.resolventsLimited pivot limit).2 = FacKey s := by
  unfold resolventsLimited
  exact resolventsLimitedOuter_fk _ _ _ _ _ _ _

theorem tryToFastEliminate_fk (s : Solver) (p : UInt32) : FacKey (s.tryToFastEliminate p).2 = FacKey s := by
  unfold tryToFastEliminate
  split
  · rfl
  dsimp only
  have h1 := flushOccurrences_fk s (LIT p)
  generalize s.flushOccurrences (LIT p) = R1 at h1 ⊢
  obtain ⟨pos, s1⟩ := R1
  dsimp only at h1 ⊢
  split
  · exact h1
  have h2 := flushOccurrences_fk s1 (NOT (LIT p))
  generalize s1.flushOccurrences (NOT (LIT p)) = R2 at h2 ⊢
  obtain ⟨neg, s2⟩ := R2
  dsimp only at h2 ⊢
  split
  · exact h2.trans h1
  split
  · exact h2.trans h1
  split
  · exact (doFastEliminate_fk s2 p).trans (h2.trans h1)
  have h3 := resolventsLimited_fk s2 p s2.options.fastelim
  generalize s2.resolventsLimited p s2.options.fastelim = R3 at h3 ⊢
  obtain ⟨b, s3⟩ := R3
  dsimp only at h3 ⊢
  split
  · exact (doFastEliminate_fk s3 p).trans (h3.trans (h2.trans h1))
  · exact h3.trans (h2.trans h1)

/-! ### The rounds -/

theorem gatherLoop_fk (n pivot : Nat) (cands : Array FastelCandidate) (s : Solver) :
    FacKey (gatherLoop n pivot cands s).2 = FacKey s := by
  rw [gatherLoop]
  split
  · dsimp only
    split
    · exact gatherLoop_fk n (pivot + 1) cands s
    split
    · exact gatherLoop_fk n (pivot + 1) cands s
    have h1 := flushOccurrences_fk s (LIT (UInt32.ofNat pivot))
    generalize s.flushOccurrences (LIT (UInt32.ofNat pivot)) = R1 at h1 ⊢
    obtain ⟨pos, t1⟩ := R1
    dsimp only at h1 ⊢
    split
    · rw [gatherLoop_fk]; exact h1
    have h2 := flushOccurrences_fk t1 (LIT (UInt32.ofNat pivot))
    generalize t1.flushOccurrences (LIT (UInt32.ofNat pivot)) = R2 at h2 ⊢
    obtain ⟨neg, t2⟩ := R2
    dsimp only at h2 ⊢
    split
    · rw [gatherLoop_fk]; exact h2.trans h1
    split
    · rw [gatherLoop_fk]; exact h2.trans h1
    · rw [gatherLoop_fk]; exact h2.trans h1
  · rfl
termination_by n - pivot

theorem gatherCandidates_fk (s : Solver) : FacKey s.gatherCandidates.2 = FacKey s := by
  unfold gatherCandidates
  dsimp only
  have h := gatherLoop_fk s.vars.toNat 0 #[] s
  generalize gatherLoop s.vars.toNat 0 #[] s = R at h ⊢
  obtain ⟨c, t⟩ := R
  exact h

theorem fastelCandLoop_fk (cands : Array FastelCandidate) (i eliminated : Nat) (s : Solver) (h : FLoopOK s) :
    FacKey (fastelCandLoop cands i eliminated s h).2.2 = FacKey s := by
  rw [fastelCandLoop]
  by_cases hi : i < cands.size
  · rw [dite_eq_left hi]
    dsimp only
    by_cases c1 : (!s.isActive cands[i].pivot) = true
    · rw [ite_eq_left c1]; exact fastelCandLoop_fk cands (i + 1) eliminated s h
    rw [ite_eq_right c1]
    by_cases c2 : (s.varFlags cands[i].pivot &&& VarFlags.eliminate == 0) = true
    · rw [ite_eq_left c2]; exact fastelCandLoop_fk cands (i + 1) eliminated s h
    rw [ite_eq_right c2]
    by_cases c3 : s.terminationFlagged = true
    · rw [ite_eq_left c3]
    rw [ite_eq_right c3]
    by_cases c4 : (s.tryToFastEliminate cands[i].pivot).2.inconsistent = true
    · rw [dite_eq_left c4]; exact tryToFastEliminate_fk _ _
    rw [dite_eq_right c4]
    have e1 : FacKey ((s.tryToFastEliminate cands[i].pivot).2.setVarFlag cands[i].pivot VarFlags.eliminate false) =
        FacKey s := (fk_setVarFlag _ _ _ _).trans (tryToFastEliminate_fk _ _)
    split
    · rw [flush_eqG]; exact (flushUnitsWhileConnectedG_fk _).trans e1
    · rw [fastelCandLoop_fk, flush_eqG]; exact (flushUnitsWhileConnectedG_fk _).trans e1
  · rw [dite_eq_right hi]
termination_by cands.size - i

theorem fastelRounds_fk (rounds round : Nat) (s : Solver) (h : FLoopOK s) :
    FacKey (fastelRounds rounds round s h) = FacKey s := by
  rw [fastelRounds]
  by_cases hr : round ≥ rounds
  · rw [ite_eq_left hr]
  rw [ite_eq_right hr]
  dsimp only
  split
  · exact (fastelCandLoop_fk _ _ _ _ _).trans (gatherCandidates_fk s)
  · rw [fastelRounds_fk]; exact (fastelCandLoop_fk _ _ _ _ _).trans (gatherCandidates_fk s)
termination_by rounds - round

theorem fastelEnd_fk (s : Solver) : FacKey s.fastelEnd = FacKey s := by
  unfold fastelEnd flushEliminatedBinaryClauses
  dsimp only
  refine (fk_foldl _ ?_ _ _).trans (fk_foldl _ ?_ _ _)
  · intro t a; rfl
  · intro t a; rfl

/-- Fast variable elimination keeps the scheduling fields and `first_reducible`. -/
theorem fastVariableElimination_fk (s : Solver) (h : FastelPre s) :
    FacKey (s.fastVariableElimination h) = FacKey s := by
  unfold fastVariableElimination
  split
  · rfl
  split
  · rfl
  dsimp only
  rw [resumeSparseModeElim_eqG]
  split
  · rw [fk_np, resumeSparseModeElimG_fk, fastelEnd_fk, fastelRounds_fk, fastelStart_fk]
  · rw [resumeSparseModeElimG_fk, fastelEnd_fk, fastelRounds_fk, fastelStart_fk]

theorem fastelIf_fk (t : Solver) (hc : t.notPorted = false → FastelPre t) : FacKey (fastelIf t hc) = FacKey t := by
  unfold fastelIf
  split
  · split
    · rfl
    · exact fastVariableElimination_fk _ _
  · rfl

theorem fastelIf_sk (t : Solver) (hc : t.notPorted = false → FastelPre t) : SKey (fastelIf t hc) = SKey t :=
  congrArg Prod.fst (fastelIf_fk t hc)

theorem fastelIf_fr (t : Solver) (hc : t.notPorted = false → FastelPre t) :
    (fastelIf t hc).firstReducible = t.firstReducible :=
  congrArg Prod.snd (fastelIf_fk t hc)

end Solver
end LeanKissat
