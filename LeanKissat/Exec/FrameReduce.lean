import LeanKissat.Proofs.CompactP
import LeanKissat.Exec.Progress

/-!
# The scheduling fields along `kissat_reduce` (`SKey` frames)
-/

namespace LeanKissat
namespace Solver

theorem SKey.of_strip {s t : Solver} (h : strip t = strip s) : SKey t = SKey s := by
  have := congrArg SKey h; exact this

theorem deleteBinary_sk (s : Solver) (a b : Lit) : SKey (s.deleteBinary a b) = SKey s :=
  SKey.of_strip (strip_deleteBinary s a b)

theorem markRemovedLiteral_sk (s : Solver) (l : Lit) : SKey (s.markRemovedLiteral l) = SKey s :=
  SKey.of_strip (strip_markRemovedLiteral s l)

theorem markRemovedLiterals_sk (s : Solver) (lits : Array Lit) : SKey (s.markRemovedLiterals lits) = SKey s :=
  SKey.of_strip (strip_markRemovedLiterals s lits)

theorem markClauseAsGarbage_sk (s : Solver) (c : Ref) : SKey (s.markClauseAsGarbage c) = SKey s := by
  have := markClauseAsGarbage_tk s c
  simp only [TKey, Prod.mk.injEq] at this; exact this.1

theorem flushLoop_sk (lit : Lit) (lf : Value) (st : Ref) (ws : WVec) : ∀ (s : Solver) (out : WVec) (p : Nat),
    SKey (flushLoop lit lf st ws s out p).1 = SKey s := by
  intro s out p
  fun_induction flushLoop lit lf st ws s out p
  all_goals first
    | rfl
    | (rename_i ih; exact ih)
    | (rename_i ih; exact ih.trans (by split <;> first | rfl | exact deleteBinary_sk _ _ _))

theorem flushWatchedClausesByLiteral_sk (s : Solver) (lit : Lit) (st : Ref) :
    SKey (s.flushWatchedClausesByLiteral lit st) = SKey s := by
  unfold flushWatchedClausesByLiteral
  exact flushLoop_sk _ _ _ _ _ _ _

theorem flushAllLoop_sk (st : Ref) (n : Nat) : ∀ (s : Solver) (i : Nat), SKey (flushAllLoop st n s i) = SKey s := by
  intro s i
  fun_induction flushAllLoop st n s i with
  | case1 s i h lit ih => rw [ih, flushWatchedClausesByLiteral_sk, flushWatchedClausesByLiteral_sk]
  | case2 => rfl

theorem updateLargeReason_sk (s : Solver) (f : Lit) (d : Ref) :
    SKey (s.updateLargeReason f d) = SKey s := by
  unfold updateLargeReason; dsimp only; split <;> rfl

theorem sweepBinary_sk (s : Solver) (d src : Ref) (L : SweepLits) : SKey (s.sweepBinary d src L) = SKey s := by
  unfold sweepBinary; dsimp only
  by_cases h1 : (INC! s clauses_binary).arena.redundant d = true
  · rw [ite_eq_left h1]; split <;> rfl
  · rw [ite_eq_right h1]; split <;> rfl

theorem sweepLarge_sk (s : Solver) (d src : Ref) (n : Nat) (L : SweepLits) (st : SweepState) :
    SKey (s.sweepLarge d src n L st).1 = SKey s := by
  simp only [sweepLarge, updateLargeReason, SKey]
  split <;> (try split) <;> (try split) <;> (try split) <;> simp

theorem sweepClause_sk (s : Solver) (m : Lit → Lit) (f : Ref) (st : SweepState) (src : Ref) :
    SKey (s.sweepClause m f st src).1 = SKey s := by
  simp only [sweepClause]
  split
  · rfl
  · split
    · split <;> rfl
    · split
      · exact sweepBinary_sk _ _ src _
      · exact sweepLarge_sk _ _ src _ _ _

theorem sweepLoop_sk (m : Lit → Lit) (f endRef : Ref) : ∀ (s : Solver) (st : SweepState) (src : Ref),
    SKey (sweepLoop s m f endRef st src).1 = SKey s := by
  intro s st src
  fun_induction sweepLoop s m f endRef st src
  all_goals first
    | rfl
    | (rename_i ih; exact ih.trans (sweepClause_sk _ _ _ _ _))
    | exact sweepClause_sk _ _ _ _ _

theorem updateFirstReducibleEnd_sk (s : Solver) (e : Ref) (f : Option Ref) :
    SKey (s.updateFirstReducibleEnd e f) = SKey s := by
  unfold updateFirstReducibleEnd; split
  · rfl
  · split <;> rfl

theorem updateLastIrredundantEnd_sk (s : Solver) (e : Ref) (f : Option Ref) :
    SKey (s.updateLastIrredundantEnd e f) = SKey s := by
  unfold updateLastIrredundantEnd; split
  · rfl
  · split <;> rfl

theorem sparseSweepGarbageClauses_sk (s : Solver) (st : Ref) (m : Lit → Lit) :
    SKey (s.sparseSweepGarbageClauses st m).2 = SKey s := by
  unfold sparseSweepGarbageClauses
  dsimp only
  exact (updateLastIrredundantEnd_sk _ _ _).trans ((updateFirstReducibleEnd_sk _ _ _).trans
    (sweepLoop_sk _ _ _ _ _ _))

theorem markReasonLoop_sk (st : Ref) (mk : Bool) (n : Nat) : ∀ (s : Solver) (i : Nat),
    SKey (markReasonLoop st mk n s i) = SKey s := by
  intro s i
  fun_induction markReasonLoop st mk n s i with
  | case1 s i h idx ref s' ih => rw [ih]; dsimp only [s']; split <;> (try split) <;> rfl
  | case2 => rfl

theorem markReasonClauses_sk (s : Solver) (st : Ref) (mk : Bool) : SKey (s.markReasonClauses st mk) = SKey s := by
  unfold markReasonClauses; exact markReasonLoop_sk _ _ _ _ _

theorem moveClause_sk (old : U32Vec) (s : Solver) (p q w : Nat) : SKey (moveClause old s p q w) = SKey s := by
  unfold moveClause updateLargeReason
  dsimp only
  repeat' split
  all_goals rfl

theorem moveIrrLoop_sk (old : U32Vec) (e : Nat) : ∀ (s : Solver) (l : Option Ref) (reds : Array Nat) (p q : Nat),
    SKey (moveIrrLoop old e s l reds p q).1 = SKey s := by
  intro s l reds p q
  fun_induction moveIrrLoop old e s l reds p q
  all_goals first
    | rfl
    | (rename_i ih; exact ih)
    | (rename_i ih; exact ih.trans (moveClause_sk _ _ _ _ _))

theorem moveRedLoop_sk (old : U32Vec) : ∀ (L : List Nat) (s : Solver) (f : Option Ref) (q : Nat),
    SKey (moveRedLoop old s f q L).1 = SKey s := by
  intro L
  induction L with
  | nil => intro s f q; rfl
  | cons r rs ih => intro s f q; unfold moveRedLoop; exact (ih _ _ _).trans (moveClause_sk _ _ _ _ _)

theorem moveRedundantClausesToTheEnd_sk (s : Solver) (r : Ref) :
    SKey (s.moveRedundantClausesToTheEnd r) = SKey s := by
  unfold moveRedundantClausesToTheEnd
  dsimp only
  exact (updateLastIrredundantEnd_sk _ _ _).trans ((updateFirstReducibleEnd_sk _ _ _).trans
    ((moveRedLoop_sk _ _ _ _ _).trans ((moveIrrLoop_sk _ _ _ _ _ _ _).trans (markReasonClauses_sk _ _ _))))

theorem rewatchClause_sk (s : Solver) (r : Ref) : SKey (s.rewatchClause r) = SKey s := by
  simp only [rewatchClause, watchBlocking, modifyWatches, SKey]

theorem rewatchClauses_sk (s : Solver) (st : Ref) : SKey (s.rewatchClauses st) = SKey s := by
  rw [rewatchClauses_list]
  generalize (s.arena.clauseRefsFrom st).toList = L
  induction L generalizing s with
  | nil => rfl
  | cons r L ih => rw [List.foldl_cons, ih]; exact rewatchClause_sk s r

/-! ### Compaction -/

theorem compactTrail_sk (s : Solver) : SKey s.compactTrail = SKey s := by unfold compactTrail; rfl
theorem compactLiteralsLoop_sk (s : Solver) : SKey s.compactLiteralsLoop = SKey s := by
  unfold compactLiteralsLoop; rfl
theorem compactQueue_sk (s : Solver) : SKey s.compactQueueP = SKey s := by rw [compactQueueP_with]; rfl
theorem compactSweepSchedule_sk (s : Solver) : SKey s.compactSweepSchedule = SKey s := rfl
theorem compactScores_sk (s : Solver) (v : UInt32) : SKey (s.compactScores v) = SKey s := by
  unfold compactScores; simp only [Id.run, bind, pure]; split <;> rfl
theorem compactFrames_sk (s : Solver) : SKey s.compactFrames = SKey s := by unfold compactFrames; rfl
theorem compactExport_sk (s : Solver) (v : UInt32) : SKey (s.compactExport v) = SKey s := by
  unfold compactExport; rfl
theorem compactUnits_sk (s : Solver) (m : Lit) : SKey (s.compactUnits m) = SKey s := by unfold compactUnits; rfl
theorem compactBestAndTargetValues_sk (s : Solver) (v : UInt32) :
    SKey (s.compactBestAndTargetValues v) = SKey s := by unfold compactBestAndTargetValues; rfl
theorem decreaseSize_sk (s : Solver) : SKey s.decreaseSize = SKey s := by unfold decreaseSize; rfl
theorem compactLiterals_sk (s : Solver) : SKey s.compactLiterals.2.2 = SKey s := by unfold compactLiterals; rfl

theorem finalizeCompacting_sk (s : Solver) (v : UInt32) (m : Lit) :
    SKey (s.finalizeCompactingP v m) = SKey s := by
  cases h : (v == s.vars)
  · unfold finalizeCompactingP
    rw [ite_eq_right (by simp [h])]
    dsimp only
    refine id_bind_inv (Q := fun _ => True) (P := fun r => SKey (Id.run r) = SKey s) trivial ?_
    intro R _
    have hv : ∀ t : Solver, SKey { t with vars := v } = SKey t := fun _ => rfl
    split
    · show SKey (decreaseSize _) = _
      rw [decreaseSize_sk, hv, compactBestAndTargetValues_sk, compactExport_sk, compactFrames_sk,
        compactScores_sk, compactSweepSchedule_sk, compactQueue_sk, compactUnits_sk, compactLiteralsLoop_sk, compactTrail_sk]; rfl
    · show SKey (decreaseSize _) = _
      rw [decreaseSize_sk, hv, compactBestAndTargetValues_sk, compactExport_sk, compactFrames_sk,
        compactScores_sk, compactSweepSchedule_sk, compactQueue_sk, compactLiteralsLoop_sk, compactTrail_sk]; rfl
  · unfold finalizeCompactingP; rw [ite_eq_left h]; rfl

theorem fwmLoop_sk (lit : Lit) (lf : Value) (st : Ref) (ws : WVec) : ∀ (p : Nat) (s : Solver) (out : WVec),
    SKey (fwmLoop lit lf st ws p s out).1 = SKey s := by
  intro p s out
  fun_induction fwmLoop lit lf st ws p s out
  all_goals first
    | rfl
    | (rename_i ih; exact ih)
    | (rename_i ih; exact ih.trans (by split <;> first | rfl | exact deleteBinary_sk _ _ _))

theorem flushWatchedClausesByLiteralMap_sk (s : Solver) (lit : Lit) (st : Ref) :
    SKey (s.flushWatchedClausesByLiteralMap lit st) = SKey s := by
  unfold flushWatchedClausesByLiteralMap
  dsimp only
  have h := fwmLoop_sk lit (if s.value lit != 0 && s.level' lit == 0 then s.value lit else 0) st
    (s.watchesOf lit) 0 (s.modifyWatches lit (fun _ => WVec.empty)) WVec.empty
  generalize fwmLoop _ _ _ _ _ _ _ = R at h ⊢
  repeat' split
  all_goals exact h

theorem flushAllWatchedClausesMap_sk (s : Solver) (st : Ref) :
    SKey (s.flushAllWatchedClausesMap st) = SKey s := by
  unfold flushAllWatchedClausesMap
  dsimp only [Id.run]
  apply forIn_range_inv (fun t => SKey t = SKey s) _ _ ?_ _ rfl
  intro i t ht
  show SKey (flushWatchedClausesByLiteralMap (flushWatchedClausesByLiteralMap t _ st) _ st) = _
  rw [flushWatchedClausesByLiteralMap_sk, flushWatchedClausesByLiteralMap_sk]; exact ht

theorem sparseCollect_sk (s : Solver) (c : Bool) (st : Ref) : SKey (s.sparseCollectP c st) = SKey s := by
  unfold sparseCollectP
  split
  · unfold sparseCollectCompactP
    have h0 := compactLiterals_sk s
    generalize s.compactLiterals = C at h0 ⊢
    obtain ⟨vars, mfixed, u⟩ := C
    dsimp only at h0 ⊢
    have h1 : SKey (u.flushAllWatchedClausesMap st) = SKey s := by rw [flushAllWatchedClausesMap_sk, h0]
    generalize u.flushAllWatchedClausesMap st = u1 at h1 ⊢
    have h2 := sparseSweepGarbageClauses_sk u1 st u1.mapLiteral
    generalize u1.sparseSweepGarbageClauses st u1.mapLiteral = R at h2 ⊢
    obtain ⟨mv, u2⟩ := R
    dsimp only at h2 ⊢
    rw [rewatchClauses_sk]
    split
    · rw [moveRedundantClausesToTheEnd_sk, finalizeCompacting_sk, h2, h1]
    · rw [finalizeCompacting_sk, h2, h1]
  · rw [rewatchClauses_sk]
    split
    · rw [moveRedundantClausesToTheEnd_sk, sparseSweepGarbageClauses_sk]; exact flushAllLoop_sk _ _ _ _
    · rw [sparseSweepGarbageClauses_sk]; exact flushAllLoop_sk _ _ _ _

/-! ### `reduce` -/

theorem collectLoop_sk (refs : Array Ref) (t1 t2 : UInt32) : ∀ (s : Solver) (reds : Array Reducible) (i : Nat),
    SKey (collectLoop refs t1 t2 s reds i).1 = SKey s := by
  intro s reds i
  fun_induction collectLoop refs t1 t2 s reds i
  all_goals first
    | rfl
    | (rename_i ih; exact ih)
    | (rename_i ih; exact ih.trans (by dsimp (config := {zetaDelta := true}) only; split <;> rfl))

theorem collectReducibles_sk (s : Solver) (st : Ref) : SKey (s.collectReducibles st).2 = SKey s := by
  unfold collectReducibles collectFrom
  dsimp only
  split
  · rfl
  · split <;> exact collectLoop_sk _ _ _ _ _ _

theorem markGarbageLoop_sk (reds : Array Reducible) (n : Nat) : ∀ (s : Solver) (i : Nat),
    SKey (markGarbageLoop reds n s i) = SKey s := by
  intro s i
  fun_induction markGarbageLoop reds n s i with
  | case1 s i h ih => rw [ih, markClauseAsGarbage_sk]
  | case2 => rfl

theorem reduceFrom_sk (s : Solver) (c : Bool) (st : Ref) : SKey (s.reduceFromP c st) = SKey s := by
  unfold reduceFromP flushAndMarkReasonClausesG
  have h1 : SKey (if s.asg.unflushed != 0 then (true, s.backtrackPropagateAndFlushTrailG)
      else (true, s.markReasonClauses st true)).2 = SKey s := by
    split
    · have := bpft_tk s; simp only [TKey, Prod.mk.injEq] at this; exact this.1
    · exact markReasonClauses_sk _ _ _
  generalize (if s.asg.unflushed != 0 then (true, s.backtrackPropagateAndFlushTrailG)
      else (true, s.markReasonClauses st true)) = R at h1 ⊢
  obtain ⟨b, u⟩ := R
  dsimp only at h1 ⊢
  split
  · exact h1
  have h2 := collectReducibles_sk u st
  generalize u.collectReducibles st = Q at h2 ⊢
  obtain ⟨o, v⟩ := Q
  dsimp only at h2 ⊢
  split
  · unfold markLessUsefulClausesAsGarbage
    rw [sparseCollect_sk, markGarbageLoop_sk, h2, h1]
  · split
    · rw [sparseCollect_sk, h2, h1]
    · rw [markReasonClauses_sk, h2, h1]

/-! ### Progress of `reduce` -/

theorem SKey.fields {s t : Solver} (h : SKey t = SKey s) :
    t.options = s.options ∧ t.stable = s.stable ∧ t.reluctant.trigger = s.reluctant.trigger ∧
    t.limits.reduceConflicts = s.limits.reduceConflicts ∧ t.limits.modeCount = s.limits.modeCount ∧
    t.limits.modeConflicts = s.limits.modeConflicts ∧ t.limits.restartConflicts = s.limits.restartConflicts ∧
    t.limits.reorderConflicts = s.limits.reorderConflicts ∧ t.limits.rephaseConflicts = s.limits.rephaseConflicts ∧
    t.limits.probeConflicts = s.limits.probeConflicts ∧ t.limits.eliminateConflicts = s.limits.eliminateConflicts ∧
    t.nReductions = s.nReductions ∧ t.nReordered = s.nReordered := by
  simp only [SKey, Prod.mk.injEq] at h
  exact h

/-- The budget drops when its part `budgetRest` drops (whatever `iterating` becomes). -/
theorem budget_lt_of_rest {s t : Solver} (h : budgetRest t < budgetRest s) : budget t < budget s := by
  unfold budget ind; split <;> split <;> omega

theorem reduce_prog (s : Solver) (h : LoopInv s) (hr : s.reducing = true) (_h0 : s.reduceP.1 = 0)
    (hf : ¬ Flagged s.reduceP.2) (hc : s.reduceP.2.inconsistent = false) : Prog s s.reduceP.2 := by
  obtain ⟨_, _, o, ho⟩ := h
  have hle : s.limits.reduceConflicts ≤ s.nConflicts := by
    unfold reducing at hr; simp only [Bool.and_eq_true, decide_eq_true_eq] at hr; exact hr.2
  rw [reduce_eq_tail] at hf hc ⊢
  have h2 : SKey (let s1 := (INC! s reductions).computeAndSetTierLimits
      if (if s1.compacting then (0 : Ref) else s1.firstReducible) != INVALID_REF then
        s1.reduceFromP s1.compacting (if s1.compacting then 0 else s1.firstReducible) else s1) =
      SKey (INC! s reductions) := by
    have key : ∀ s1 : Solver, SKey (if (if s1.compacting then (0 : Ref) else s1.firstReducible) != INVALID_REF then
        s1.reduceFromP s1.compacting (if s1.compacting then 0 else s1.firstReducible) else s1) = SKey s1 := by
      intro s1
      generalize (if s1.compacting then (0 : Ref) else s1.firstReducible) = st
      split
      · exact reduceFrom_sk _ _ _
      · rfl
    exact (key _).trans rfl
  generalize (let s1 := (INC! s reductions).computeAndSetTierLimits
      if (if s1.compacting then (0 : Ref) else s1.firstReducible) != INVALID_REF then
        s1.reduceFromP s1.compacting (if s1.compacting then 0 else s1.firstReducible) else s1) = s2 at h2 hf hc ⊢
  have h3 : SKey s2.classify = SKey (INC! s reductions) := by unfold classify; dsimp only; split <;> exact h2
  unfold reduceTail at hf hc ⊢
  generalize s2.classify = s3 at h3 hf hc ⊢
  dsimp only at hf hc ⊢
  generalize hX : (if !s3.inconsistent then s3.updateReduceLimit else s3) = X at hf hc ⊢
  have hf' : ¬ Flagged X := hf
  have hP : Prog s X → Prog s { X with last := { X.last with conflictsReduce := X.nConflicts } } := id
  apply hP
  clear hP hf
  have hi3 : s3.inconsistent = false := by
    cases hi : s3.inconsistent
    · rfl
    · rw [hi] at hX; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hX; rw [← hX, hi] at hc
      exact hc
  rw [hi3] at hX; simp only [Bool.not_false, ↓reduceIte] at hX
  subst hX
  obtain ⟨e1, e2, e3, _, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := SKey.fields h3
  dsimp only at e1 e2 e3 e5 e6 e7 e8 e9 e10 e11 e12 e13
  have hint : 1 ≤ s3.options.reduceint ∧ s3.options.reduceint < 2 ^ 53 := by
    rw [e1, ho]
    have := clampOpt_ge o.reduceint 2 100000 (by omega)
    have := clampOpt_le o.reduceint 2 100000 (by omega)
    simp only [Options.clamp]; omega
  unfold updateReduceLimit at hf' ⊢
  have hd : s.nReductions.toNat + 1 < 2 ^ 64 →
      1 ≤ (s3.conflictLimitDelta s3.options.reduceint s3.nReductions kSqrt false).toNat := by
    intro hw
    have := conflictLimitDelta_sqrt_ge s3 _ hint.1 hint.2 s3.nReductions (by rw [e12]; exact count_succ_pos hw)
    omega
  generalize s3.conflictLimitDelta s3.options.reduceint s3.nReductions kSqrt false = d at hd hf' ⊢
  have hno : (s3.conflictsPlus d).2.overflowed = false := by
    cases hov : (s3.conflictsPlus d).2.overflowed
    · rfl
    · exact absurd (Or.inl hov) hf'
  rcases conflictsPlus_cases s3 d with c | ⟨c1, c2⟩
  · rw [c] at hno; simp at hno
  dsimp only
  generalize s3.conflictsPlus d = R at c1 c2 ⊢
  obtain ⟨lim, s4⟩ := R
  dsimp only at c1 c2 ⊢
  subst c1
  refine ⟨e1, fun hcc => budget_lt_of_rest ?_⟩
  change s4.nConflicts = s.nConflicts at hcc
  rw [hcc] at c2
  have hfire := countedTerm_fire (lim' := lim) hle (fun hw => by
    rw [UInt64.lt_iff_toNat_lt, c2]; have := hd hw; omega)
  unfold budgetRest budgetOther modeTerm restartTerm
  simp only
  rw [e1, e2, e3, e5, e6, e7, e8, e9, e10, e11, e12, e13, hcc]
  omega
end Solver
end LeanKissat
