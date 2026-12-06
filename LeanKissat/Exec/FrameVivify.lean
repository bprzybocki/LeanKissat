import LeanKissat.Exec.FrameReduce

/-!
# The scheduling fields along `vivify` (`SKey` frames)
-/

namespace LeanKissat
namespace Solver

/-! ### Shared helpers -/

theorem SKey.arena_eq (t : Solver) (a : Arena) : SKey { t with arena := a } = SKey t := rfl
theorem SKey.notPorted_eq (t : Solver) (b : Bool) : SKey { t with notPorted := b } = SKey t := rfl
theorem SKey.iterating_eq (t : Solver) (b : Bool) : SKey { t with iterating := b } = SKey t := rfl
theorem SKey.stats_eq (t : Solver) (x : Counters) : SKey { t with stats := x } = SKey t := rfl
theorem SKey.clause_eq (t : Solver) (x : U32Vec) : SKey { t with clause := x } = SKey t := rfl
theorem SKey.marks_eq (t : Solver) (x : ByteArray) : SKey { t with marks := x } = SKey t := rfl
theorem SKey.delays_eq (t : Solver) (d : Delays) : SKey { t with delays := d } = SKey t := rfl
theorem SKey.arena_stats_eq (t : Solver) (a : Arena) (x : Counters) :
    SKey { t with arena := a, stats := x } = SKey t := rfl

theorem backtrackWithoutUpdatingPhases_sk (s : Solver) (l : UInt32) :
    SKey (s.backtrackWithoutUpdatingPhases l) = SKey s :=
  PKey.sk (backtrackWithoutUpdatingPhases_pk s l)

theorem newClause_sk (s : Solver) (o r : Bool) (g : UInt32) (lits : U32Vec) :
    SKey (s.newClause o r g lits).2 = SKey s :=
  PKey.sk (newClause_pk s o r g lits)

theorem newBinaryClauseAux_sk (s : Solver) (o w : Bool) (a b : Lit) :
    SKey (s.newBinaryClauseAux o w a b) = SKey s :=
  PKey.sk (newBinaryClauseAux_pk s o w a b)

theorem markAddedLiterals_sk (s : Solver) (lits : Array Lit) : SKey (s.markAddedLiterals lits) = SKey s :=
  PKey.sk (markAddedLiterals_pk lits s)

theorem promoteClause_sk (s : Solver) (r : Ref) (g : UInt32) : SKey (s.promoteClause r g) = SKey s := by
  unfold promoteClause; split <;> rfl

open Std.Do in
set_option linter.deprecated.syntax false in
theorem recomputeGlue_sk (s : Solver) (r : Ref) (limit : UInt32) :
    SKey (s.recomputeGlue r limit).2 = SKey s := by
  generalize h : s.recomputeGlue r limit = R
  apply Id.of_wp_run_eq h
  mvcgen invariants
  · ⇓⟨_, st⟩ => ⌜SKey st.1 = SKey s⌝
  · ⇓⟨_, st⟩ => ⌜SKey st = SKey s⌝

theorem recomputeAndPromote_sk (s : Solver) (r : Ref) : SKey (s.recomputeAndPromote r) = SKey s := by
  have h := recomputeGlue_sk s r (s.arena.glue r)
  unfold recomputeAndPromote
  dsimp only
  split
  · rw [promoteClause_sk, h]
  · exact h

theorem internalAssume_sk (s : Solver) (l : Lit) : SKey (s.internalAssume l) = SKey s :=
  PKey.sk (assign_pk _ _ _ _ _ _)

theorem watchBlocking_sk (s : Solver) (l b : Lit) (r : Ref) : SKey (s.watchBlocking l b r) = SKey s := rfl

theorem unwatchBlocking_sk (s : Solver) (l : Lit) (r : Ref) : SKey (s.unwatchBlocking l r) = SKey s := rfl

theorem updateLastIrredundant_sk (s : Solver) (r : Ref) : SKey (s.updateLastIrredundant r) = SKey s := by
  unfold updateLastIrredundant; split
  · rfl
  · split <;> rfl

theorem watchLargeClauses_sk (s : Solver) : SKey s.watchLargeClauses = SKey s :=
  congrArg Prod.fst (watchLargeClauses_tk s)

/-! ### Flushing large watches and scheduling -/

theorem flvLoop_sk (lit : Lit) (ws : WVec) : ∀ (p : Nat) (out : Array UInt32) (s : Solver) (marks : ByteArray),
    SKey (flvLoop lit ws p out s marks).2.1 = SKey s := by
  intro p out s marks
  fun_induction flvLoop lit ws p out s marks
  all_goals first
    | rfl
    | (rename_i ih; exact ih)
    | (rename_i ih; exact ih.trans (by split <;> first | rfl | exact deleteBinary_sk _ _ _))

theorem flushLargeWatchList_sk (lit : Lit) (ws : WVec) (s : Solver) (marks : ByteArray) :
    SKey (flushLargeWatchList lit ws s marks).2.1 = SKey s := by
  have h := flvLoop_sk lit ws 0 #[] s marks
  unfold flushLargeWatchList
  generalize flvLoop lit ws 0 #[] s marks = R at h ⊢
  obtain ⟨out, u, m⟩ := R
  exact h

theorem flushLargeWatches_sk (s : Solver) : SKey s.flushLargeWatches = SKey s := by
  unfold flushLargeWatches
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun st : Array WVec × ByteArray × Solver => SKey st.2.2 = SKey s)
    (P := fun r : Solver => SKey r = SKey s) ?_ (fun st h => h)
  apply forIn_range_inv (fun st : Array WVec × ByteArray × Solver => SKey st.2.2 = SKey s) _ _ ?_ _ rfl
  intro l st hst
  exact (flushLargeWatchList_sk _ _ _ _).trans hst

theorem scArena_sk (s : Solver) (c : Ref) (kept : Array Lit) (n : Nat) :
    SKey (scArena s c kept n) = SKey s := by
  have h1 : ∀ t : Solver, SKey (lgS6 t c n) = SKey t := fun t => by
    unfold lgS6; split
    · exact SKey.arena_eq _ _
    · rfl
  have h2 : ∀ t : Solver, SKey (scProm t c kept.size) = SKey t := fun t => by
    unfold scProm; split
    · exact promoteClause_sk _ _ _
    · rfl
  have h3 : ∀ t : Solver, SKey (vlS8 (vlS6 t c kept.size) c) = SKey t := fun t => by
    unfold vlS8 vlS6; exact (SKey.arena_eq _ _).trans (SKey.arena_eq _ _)
  unfold scArena
  exact (h1 _).trans ((h2 _).trans ((h3 _).trans (SKey.arena_eq _ _)))

theorem simplifyVivificationCandidate_sk (s : Solver) (c : Ref) :
    SKey (s.simplifyVivificationCandidate c).2 = SKey s := by
  rw [simplify_eq]
  split
  · exact markClauseAsGarbage_sk _ _
  split
  · rfl
  split
  · exact (markClauseAsGarbage_sk _ _).trans (newBinaryClauseAux_sk _ _ _ _ _)
  split
  · rfl
  · exact scArena_sk _ _ _ _

theorem sortVivificationCandidates_sk (s : Solver) (v : Vivifier) :
    SKey (s.sortVivificationCandidates v).1 = SKey s := by
  unfold sortVivificationCandidates; split <;> rfl

open Std.Do in
set_option linter.deprecated.syntax false in
theorem scheduleVivificationCandidates_sk (s : Solver) (v : Vivifier) :
    SKey (s.scheduleVivificationCandidates v).1 = SKey s := by
  generalize h : s.scheduleVivificationCandidates v = R
  apply Id.of_wp_run_eq h
  mvcgen invariants
  · ⇓⟨_, st⟩ => ⌜SKey st.1 = SKey s⌝
  · ⇓⟨_, st⟩ => ⌜SKey st.1 = SKey s⌝
  · ⇓⟨_, st⟩ => ⌜SKey st = SKey s⌝
  all_goals (rename_i hb; exact (simplifyVivificationCandidate_sk _ _).trans hb)

/-! ### Deduction -/

theorem vivifyAnalyze_sk (s : Solver) (l : Lit) : SKey (s.vivifyAnalyze l) = SKey s := rfl

theorem vivifyDeduceReason_sk (lit : Lit) (lits : Array Lit) : ∀ (i : Nat) (sub : Bool) (s : Solver),
    SKey (vivifyDeduceReason lit lits i sub s).1 = SKey s := by
  intro i sub s
  fun_induction vivifyDeduceReason lit lits i sub s
  all_goals first
    | rfl
    | (rename_i ih; exact ih)

theorem vivifyDeduceStart_sk (lits : Array Lit) : ∀ (i : Nat) (sub : Bool) (s : Solver),
    SKey (vivifyDeduceStart lits i sub s).1 = SKey s := by
  intro i sub s
  fun_induction vivifyDeduceStart lits i sub s
  all_goals first
    | rfl
    | (rename_i ih; exact ih)

theorem vivifyDeduceLoop_sk (cand : Ref) : ∀ (fuel : Nat) (red : Bool) (i : Nat) (s : Solver),
    SKey (vivifyDeduceLoop cand red i s fuel).1 = SKey s := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro red i s
    unfold vivifyDeduceLoop
    split
    · dsimp only
      split
      · exact ih _ _ _
      split
      · split
        · rfl
        split
        · exact ih _ _ _
        · exact (ih _ _ _).trans (vivifyAnalyze_sk _ _)
      split
      · rfl
      have h := vivifyDeduceReason_sk (NOT (s.analyzed.get! i))
        (s.arena.lits (s.reasonIdx (IDX (NOT (s.analyzed.get! i))))) 0 true s
      generalize vivifyDeduceReason _ _ 0 true s = R at h ⊢
      obtain ⟨u, sub⟩ := R
      dsimp only at h ⊢
      have h2 : SKey (if s.arena.redundant (s.reasonIdx (IDX (NOT (s.analyzed.get! i)))) = true then
          u.recomputeAndPromote (s.reasonIdx (IDX (NOT (s.analyzed.get! i)))) else u) = SKey s := by
        split
        · rw [recomputeAndPromote_sk, h]
        · exact h
      generalize (if s.arena.redundant _ = true then _ else u) = u2 at h2 ⊢
      split
      · exact h2
      · exact (ih _ _ _).trans h2
    · rfl

theorem vivifyDeduce_sk (s : Solver) (cand : Ref) (c : Option CRef) (implied : Lit) :
    SKey (s.vivifyDeduce cand c implied).1 = SKey s := by
  unfold vivifyDeduce
  split
  · rfl
  split
  · exact vivifyDeduceLoop_sk _ _ _ _ _
  dsimp only
  have h := vivifyDeduceStart_sk (s.crefLits (c.getD (.large cand))) 0 true s
  generalize vivifyDeduceStart _ 0 true s = R at h ⊢
  obtain ⟨u, am⟩ := R
  dsimp only at h ⊢
  split
  · dsimp only
    split
    · split
      · rw [recomputeAndPromote_sk, h]
      · exact h
    · exact h
  · rw [vivifyDeduceLoop_sk]
    split
    · split
      · rw [recomputeAndPromote_sk, h]
      · exact h
    · exact h

theorem resetVivifyAnalyzed_sk (s : Solver) : SKey s.resetVivifyAnalyzed = SKey s := by
  have key : ∀ (an : U32Vec) (L : List Nat) (t : Solver),
      SKey (L.foldl (fun s i => s.setABit (IDX (an.get! i)) ABits.analyzed false) t) = SKey t := by
    intro an L
    induction L with
    | nil => intro t; rfl
    | cons x L ih => intro t; rw [List.foldl_cons, ih]; rfl
  have hc : ∀ (t : Solver) (a c : U32Vec), SKey { t with analyzed := a, clause := c } = SKey t := fun _ _ _ => rfl
  unfold resetVivifyAnalyzed
  dsimp only
  rw [hc]
  exact key _ _ _

/-! ### Learning -/

theorem vivifyLearnUnit_sk (s : Solver) (c : Ref) : SKey (s.vivifyLearnUnit c) = SKey s := by
  unfold vivifyLearnUnit
  dsimp only
  split
  · exact (SKey.notPorted_eq _ _).trans (backtrackWithoutUpdatingPhases_sk _ _)
  · exact (PKey.sk (probingPropagate_pk _ _ _)).trans ((markClauseAsGarbage_sk _ _).trans
      ((SKey.iterating_eq _ _).trans ((PKey.sk (assign_pk _ _ _ _ _ _)).trans
        (backtrackWithoutUpdatingPhases_sk _ _))))

theorem vivifyLearnBinary_sk (s : Solver) (c : Ref) : SKey (s.vivifyLearnBinary c) = SKey s := by
  unfold vivifyLearnBinary
  dsimp only
  rw [markClauseAsGarbage_sk]
  split
  · exact (newClause_sk _ _ _ _ _).trans (backtrackWithoutUpdatingPhases_sk _ _)
  · exact (newClause_sk _ _ _ _ _).trans (backtrackWithoutUpdatingPhases_sk _ _)

theorem swapFirstWithBestWatch_sk (s : Solver) (c : Ref) (off size : Nat) :
    SKey (s.swapFirstWithBestWatch c off size) = SKey s := by
  unfold swapFirstWithBestWatch
  dsimp only [Id.run]
  split
  · refine id_bind_inv (Q := fun _ => True) (P := fun r => SKey (Id.run r) = SKey s) trivial ?_
    intro R _
    split
    · rfl
    · exact SKey.arena_eq _ _
  · split
    · rfl
    · exact SKey.arena_eq _ _

theorem vivifyUnwatchClause_sk (s : Solver) (c : Ref) : SKey (s.vivifyUnwatchClause c) = SKey s := rfl

theorem vivifyWatchClause_sk (s : Solver) (c : Ref) : SKey (s.vivifyWatchClause c) = SKey s := by
  unfold vivifyWatchClause
  dsimp only
  rw [watchBlocking_sk, watchBlocking_sk, swapFirstWithBestWatch_sk, swapFirstWithBestWatch_sk]

theorem lgS6_sk (t : Solver) (c : Ref) (n : Nat) : SKey (lgS6 t c n) = SKey t := by
  unfold lgS6; split
  · exact SKey.arena_eq _ _
  · rfl

theorem vlTail_sk (s : Solver) (c : Ref) (irr : Bool) (o n : Nat) : SKey (vlTail s c irr o n) = SKey s := by
  have h7 : ∀ t : Solver, SKey (vlS7 t c irr n) = SKey t := fun t => by
    unfold vlS7; split
    · exact promoteClause_sk _ _ _
    · rfl
  unfold vlTail vlS8 vlS6
  exact (SKey.arena_eq _ _).trans ((h7 _).trans ((SKey.arena_eq _ _).trans (lgS6_sk _ _ _)))

theorem vlMR_sk (s : Solver) (c : Ref) : SKey (vlMR s c) = SKey s := by
  unfold vlMR vlS2; split
  · exact markRemovedLiterals_sk _ _
  · rfl

theorem vlPre_sk (s : Solver) (c : Ref) : SKey (vlPre s c) = SKey s := by
  have h4 : ∀ (t : Solver) (irr : Bool), SKey (vlS4 t c irr) = SKey t := fun t irr => by
    unfold vlS4; split
    · exact markAddedLiterals_sk _ _
    · rfl
  unfold vlPre vlS3
  exact (vlTail_sk _ _ _ _ _).trans ((h4 _ _).trans ((SKey.arena_eq _ _).trans (vlMR_sk _ _)))

theorem vivifyLearnLarge_sk (s : Solver) (c : Ref) (implied : Lit) :
    SKey (s.vivifyLearnLarge c implied) = SKey s := by
  rw [learnLarge_eq]
  split
  · exact (SKey.notPorted_eq _ _).trans (vlPre_sk _ _)
  · rw [vivifyWatchClause_sk]
    split
    · exact (backtrackWithoutUpdatingPhases_sk _ _).trans (vlPre_sk _ _)
    · exact vlPre_sk _ _

theorem vivifyLearn_sk (s : Solver) (c : Ref) (implied : Lit) : SKey (s.vivifyLearn c implied) = SKey s := by
  unfold vivifyLearn
  split
  · exact vivifyLearnUnit_sk _ _
  split
  · exact vivifyLearnBinary_sk _ _
  · exact vivifyLearnLarge_sk _ _ _

/-! ### Instantiation -/

theorem binaryStrengthenAfterInstantiation_sk (s : Solver) (c : Ref) (remove : Lit) :
    SKey (s.binaryStrengthenAfterInstantiation c remove) = SKey s := by
  unfold binaryStrengthenAfterInstantiation
  dsimp only
  split
  · exact SKey.notPorted_eq _ _
  · rw [backtrackWithoutUpdatingPhases_sk, markClauseAsGarbage_sk]
    split
    · exact (newClause_sk _ _ _ _ _).trans (SKey.clause_eq _ _)
    · exact (newClause_sk _ _ _ _ _).trans (SKey.clause_eq _ _)

theorem instFilter_sk (c : Ref) (remove : Lit) (irr : Bool) : ∀ (s : Solver) (i n k : Nat),
    SKey (s.instFilter c remove irr i n k).1 = SKey s := by
  intro s i n k
  fun_induction instFilter s c remove irr i n k
  all_goals first
    | rfl
    | (rename_i ih; exact ih)
    | (rename_i ih; exact ih.trans (by split <;> first | rfl | exact markRemovedLiteral_sk _ _))
    | (rename_i ih; exact ih.trans (by
        dsimp (config := {zetaDelta := true}) only
        split
        · exact (PKey.sk (markAddedLiteral_pk _ _)).trans (SKey.arena_eq _ _)
        · exact SKey.arena_eq _ _))

theorem largeStrengthenAfterInstantiation_sk (s : Solver) (c : Ref) (remove : Lit) :
    SKey (s.largeStrengthenAfterInstantiation c remove) = SKey s := by
  have h : SKey (ilR s c remove).1 = SKey s := by
    unfold ilR; exact (instFilter_sk _ _ _ _ _ _ _).trans (vivifyUnwatchClause_sk _ _)
  rw [largeStrengthen_eq]
  split
  · exact (SKey.notPorted_eq _ _).trans h
  · rw [vivifyWatchClause_sk, backtrackWithoutUpdatingPhases_sk]
    unfold ilP
    exact (vlTail_sk _ _ _ _ _).trans h

theorem vivifyStrengthenAfterInstantiation_sk (s : Solver) (c : Ref) (remove : Lit) :
    SKey (s.vivifyStrengthenAfterInstantiation c remove) = SKey s := by
  unfold vivifyStrengthenAfterInstantiation
  split
  · exact binaryStrengthenAfterInstantiation_sk _ _ _
  · exact largeStrengthenAfterInstantiation_sk _ _ _

theorem vivifyInstantiate_sk (s : Solver) (cand : Ref) (sorted : Array Lit) :
    SKey (s.vivifyInstantiate cand sorted).1 = SKey s := by
  unfold vivifyInstantiate
  split
  · exact SKey.notPorted_eq _ _
  dsimp only
  split
  · exact SKey.notPorted_eq _ _
  split
  · exact (SKey.notPorted_eq _ _).trans (backtrackWithoutUpdatingPhases_sk _ _)
  have h := PKey.sk (probingPropagate_pk (((s.backtrackWithoutUpdatingPhases (s.level - 1)).internalAssume
    sorted.back!)) (some cand) true)
  generalize ((s.backtrackWithoutUpdatingPhases (s.level - 1)).internalAssume sorted.back!).probingPropagate
    (some cand) true = R at h ⊢
  obtain ⟨u, conf⟩ := R
  dsimp only at h ⊢
  have h' : SKey u = SKey s := by rw [h, internalAssume_sk, backtrackWithoutUpdatingPhases_sk]
  split
  · exact (vivifyStrengthenAfterInstantiation_sk _ _ _).trans h'
  · exact (backtrackWithoutUpdatingPhases_sk _ _).trans h'

/-! ### Vivifying one clause -/

theorem vivifyMarkSorted_sk (s : Solver) (sorted : Array Lit) : SKey (s.vivifyMarkSorted sorted) = SKey s :=
  SKey.marks_eq _ _

theorem vivifyUnmarkSorted_sk (s : Solver) (sorted : Array Lit) :
    SKey (s.vivifyUnmarkSorted sorted) = SKey s :=
  SKey.marks_eq _ _

theorem reestablishWatchInvariant_sk (s : Solver) (c : Ref) :
    SKey (s.reestablishWatchInvariant c) = SKey s := by
  unfold reestablishWatchInvariant
  split
  · rfl
  split
  · rfl
  dsimp only
  split
  · rfl
  split
  · rfl
  · split
    · exact SKey.notPorted_eq _ _
    · exact backtrackWithoutUpdatingPhases_sk _ _

theorem vivifyReasonBacktrack_sk (s : Solver) (c : Ref) (lits : Array Lit) :
    SKey (s.vivifyReasonBacktrack c lits) = SKey s := by
  unfold vivifyReasonBacktrack
  split
  · exact backtrackWithoutUpdatingPhases_sk _ _
  · rfl

theorem vivifyAssumeLoop_sk (cand : Ref) (sorted : Array Lit) : ∀ (i : Nat) (level : UInt32) (s : Solver),
    SKey (vivifyAssumeLoop cand sorted i level s).s = SKey s := by
  have hpre : ∀ (t : Solver) (o l : UInt32),
      SKey (if _h : o < t.level then t.backtrackWithoutUpdatingPhases l else t) = SKey t := by
    intro t o l; split
    · exact backtrackWithoutUpdatingPhases_sk _ _
    · rfl
  have hmid : ∀ (s3 : Solver) (u : Solver × Option CRef), s3.probingPropagate (some cand) true = u →
      SKey u.1 = SKey s3 := by
    intro s3 u hu; rw [← hu]; exact PKey.sk (probingPropagate_pk _ _ _)
  intro i level s
  fun_induction vivifyAssumeLoop cand sorted i level s
  case case1 =>
    rename_i ih; rw [ih]; exact (SKey.stats_eq _ _).trans (SKey.stats_eq _ _)
  case case2 =>
    rename_i ih; rw [ih]; exact hpre _ _ _
  case case3 => exact hpre _ _ _
  case case4 =>
    rename_i s3 s4 _ hpp
    exact (hmid s3 _ hpp).trans ((internalAssume_sk _ _).trans ((SKey.stats_eq _ _).trans (hpre _ _ _)))
  case case5 =>
    rename_i s3 _ s4 _ _ hpp
    exact (hmid s3 _ hpp).trans ((internalAssume_sk _ _).trans ((SKey.stats_eq _ _).trans (hpre _ _ _)))
  case case6 =>
    rename_i s3 _ s4 _ _ hpp ih
    rw [ih]
    exact (hmid s3 _ hpp).trans ((internalAssume_sk _ _).trans ((SKey.stats_eq _ _).trans (hpre _ _ _)))
  case case7 => rfl

theorem vivifySubsumed_sk (s : Solver) (cand : Ref) (sub : CRef) :
    SKey (s.vivifySubsumed cand sub) = SKey s := by
  unfold vivifySubsumed
  dsimp only
  split
  · split
    · split
      · rw [promoteClause_sk, markClauseAsGarbage_sk]
      · exact markClauseAsGarbage_sk _ _
    · exact markClauseAsGarbage_sk _ _
  split
  · exact markClauseAsGarbage_sk _ _
  split
  · rw [markAddedLiterals_sk, updateLastIrredundant_sk]
    exact (SKey.arena_stats_eq _ _ _).trans (markClauseAsGarbage_sk _ _)
  · exact markClauseAsGarbage_sk _ _

theorem vivifyOutcome_sk (s : Solver) (cand : Ref) (sorted : Array Lit) (implied : Lit) (c sub : Option CRef)
    (red : Bool) : SKey (s.vivifyOutcome cand sorted implied c sub red).1 = SKey s := by
  unfold vivifyOutcome
  split
  · exact vivifySubsumed_sk _ _ _
  split
  · exact vivifyLearn_sk _ _ _
  split
  · exact markClauseAsGarbage_sk _ _
  split
  · exact markClauseAsGarbage_sk _ _
  split
  · rfl
  · exact vivifyInstantiate_sk _ _ _

theorem vivifyClause_sk (s : Solver) (counts : Array UInt32) (cand : Ref) :
    SKey (s.vivifyClause counts cand).1 = SKey s := by
  unfold vivifyClause
  dsimp only
  split
  · exact markClauseAsGarbage_sk _ _
  split
  · exact SKey.notPorted_eq _ _
  split
  · rfl
  generalize hA : vivifyAssumeLoop cand _ 0 0 _ = A
  have h1 : SKey A.s = SKey s := by
    rw [← hA, vivifyAssumeLoop_sk, vivifyMarkSorted_sk, vivifyReasonBacktrack_sk]; exact SKey.stats_eq _ _
  generalize hD : A.s.vivifyDeduce cand A.conflict _ = D
  have h2 : SKey D.1 = SKey s := by rw [← hD, vivifyDeduce_sk]; exact h1
  obtain ⟨s5, sub, red⟩ := D
  dsimp only at h2 ⊢
  split
  · exact h2
  generalize hO : vivifyOutcome _ _ _ _ _ _ _ = O
  have h3 : SKey O.1 = SKey s := by rw [← hO, vivifyOutcome_sk, vivifyUnmarkSorted_sk]; exact h2
  obtain ⟨s7, res, conf⟩ := O
  dsimp only at h3 ⊢
  have h4 : SKey ((if (conf.isSome && s7.resetVivifyAnalyzed.level == A.s.level) = true then
      s7.resetVivifyAnalyzed.backtrackWithoutUpdatingPhases (s7.resetVivifyAnalyzed.level - 1)
      else s7.resetVivifyAnalyzed).reestablishWatchInvariant cand) = SKey s := by
    rw [reestablishWatchInvariant_sk]
    split
    · rw [backtrackWithoutUpdatingPhases_sk, resetVivifyAnalyzed_sk]; exact h3
    · rw [resetVivifyAnalyzed_sk]; exact h3
  generalize ((if (conf.isSome && s7.resetVivifyAnalyzed.level == A.s.level) = true then
      s7.resetVivifyAnalyzed.backtrackWithoutUpdatingPhases (s7.resetVivifyAnalyzed.level - 1)
      else s7.resetVivifyAnalyzed).reestablishWatchInvariant cand) = s8 at h4 ⊢
  split
  · exact (SKey.stats_eq _ _).trans h4
  · exact h4

theorem vivifyClause_sk_of {s u : Solver} {counts : Array UInt32} {cand : Ref} {b : Bool}
    (h : s.vivifyClause counts cand = (u, b)) : SKey u = SKey s := by
  have := vivifyClause_sk s counts cand
  rw [h] at this; exact this

/-! ### Rounds -/

theorem vivifyRoundLoop_sk (limit : UInt64) (counts : Array UInt32) :
    ∀ (schedule : Array Ref) (tried vivified : Nat) (s : Solver),
    SKey (vivifyRoundLoop limit counts schedule tried vivified s).1 = SKey s := by
  intro schedule tried vivified s
  fun_induction vivifyRoundLoop limit counts schedule tried vivified s
  case case5 =>
    rename_i hv _ _
    exact vivifyClause_sk_of hv
  case case6 =>
    rename_i hv _ _ _ ih
    rw [ih]
    exact (SKey.arena_eq _ _).trans (vivifyClause_sk_of hv)
  all_goals rfl

theorem roundSetup_sk (s : Solver) (v : Vivifier) : SKey (roundSetup s v).1 = SKey s := by
  unfold roundSetup
  dsimp only
  have h1 := scheduleVivificationCandidates_sk s.flushLargeWatches v
  rw [flushLargeWatches_sk] at h1
  generalize s.flushLargeWatches.scheduleVivificationCandidates v = R at h1 ⊢
  obtain ⟨u, w⟩ := R
  dsimp only at h1 ⊢
  have h2 : SKey (if u.options.vivifysort != 0 then
      if w.tier != 0 || u.stats.clauses_irredundant / 10 ≤ u.stats.clauses_redundant then
        u.sortVivificationCandidates w
      else (u, w)
    else (u, w)).1 = SKey s := by
    split
    · split
      · rw [sortVivificationCandidates_sk]; exact h1
      · exact h1
    · exact h1
  generalize (if u.options.vivifysort != 0 then
      if w.tier != 0 || u.stats.clauses_irredundant / 10 ≤ u.stats.clauses_redundant then
        u.sortVivificationCandidates w
      else (u, w)
    else (u, w)) = R at h2 ⊢
  obtain ⟨u2, w2⟩ := R
  exact (watchLargeClauses_sk _).trans h2

theorem vivifyRound_sk (s : Solver) (v : Vivifier) (limit : UInt64) :
    SKey (s.vivifyRound v limit).1 = SKey s := by
  rw [vivifyRound_eq]
  split
  · rfl
  split
  · exact roundSetup_sk _ _
  dsimp only
  split
  · rw [backtrackWithoutUpdatingPhases_sk, vivifyRoundLoop_sk, roundSetup_sk]
  · rw [vivifyRoundLoop_sk, roundSetup_sk]

theorem vivifyBudgetRound_sk (s : Solver) (v : Vivifier) (limit total : UInt64) (sum b : Float) (run : Bool)
    (v' : Vivifier) : SKey (s.vivifyBudgetRound v limit total sum b run v').1 = SKey s := by
  unfold vivifyBudgetRound
  split
  · exact vivifyRound_sk _ _ _
  · rfl

theorem vivifyRoundsIrr_sk (r : Solver × Vivifier × UInt64) (total : UInt64) (sum irr : Float) :
    SKey (vivifyRoundsIrr r total sum irr) = SKey r.1 := by
  unfold vivifyRoundsIrr
  split
  · rfl
  split
  · dsimp only
    have h := vivifyBudgetRound_sk r.1 r.2.1 r.2.2 total sum irr true { clearVivifier r.2.1 with tier := 0 }
    generalize r.1.vivifyBudgetRound r.2.1 r.2.2 total sum irr true { clearVivifier r.2.1 with tier := 0 } = R at h ⊢
    split
    · exact h
    · exact (SKey.delays_eq _ _).trans h
  · rfl

theorem vivifyRounds3_sk (r : Solver × Vivifier × UInt64) (total : UInt64) (sum t3 irr : Float) :
    SKey (vivifyRounds3 r total sum t3 irr) = SKey r.1 := by
  unfold vivifyRounds3
  split
  · rfl
  · rw [vivifyRoundsIrr_sk, vivifyBudgetRound_sk]

theorem vivifyRounds2_sk (r : Solver × Vivifier × UInt64) (total : UInt64) (sum t2 t3 irr : Float) :
    SKey (vivifyRounds2 r total sum t2 t3 irr) = SKey r.1 := by
  unfold vivifyRounds2
  split
  · rfl
  · rw [vivifyRounds3_sk, vivifyBudgetRound_sk]

theorem vivifyRounds_sk (s : Solver) (total limit : UInt64) (sum t1 t2 t3 irr : Float) :
    SKey (s.vivifyRounds total limit sum t1 t2 t3 irr) = SKey s := by
  unfold vivifyRounds
  rw [vivifyRounds2_sk, vivifyBudgetRound_sk]

/-! ### `vivify` -/

theorem vivify_sk (s : Solver) : SKey s.vivify = SKey s := by
  unfold vivify
  split
  · rfl
  split
  · rfl
  split
  · rfl
  dsimp only
  generalize hS : (if (s.delays.vivifyirr.count != 0) = true then _ else s : Solver) = S
  have h1 : SKey S = SKey s := by
    rw [← hS]; split
    · exact SKey.delays_eq _ _
    · rfl
  rw [apply_ite SKey, vivifyRounds_sk]
  have key : ∀ {α : Type} (c : Prop) [Decidable c] (a b x : α), a = x → b = x → (if c then a else b) = x := by
    intro _ c _ a b x ha hb; split
    · exact ha
    · exact hb
  exact key _ _ _ _ h1 ((SKey.stats_eq _ _).trans h1)

end Solver
end LeanKissat
