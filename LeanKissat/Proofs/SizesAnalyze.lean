import LeanKissat.Proofs.OtfsStep
import LeanKissat.Proofs.Eager
import LeanKissat.Proofs.FailedLit
import LeanKissat.Proofs.SizesSearch
import LeanKissat.Proofs.Loop

/-!
# Array sizes during conflict analysis

Conflict analysis changes the per-variable arrays only in place (`SzMono`): the analysis bits,
the bump of the queue or of the scores, backtracking and assigning, learning the clause
(`kissat_learn_clause`), analyzing a failed literal and on-the-fly strengthening.
-/

namespace LeanKissat
namespace Solver
open Arena

/-! ### Record updates -/

theorem sz_lastLearned (X : Solver) (v : type_of% X.lastLearned) : SzMono { X with lastLearned := v } X := by
  sz_rfl

theorem sz_marksSet (X : Solver) (i : Nat) (v : UInt8) : SzMono { X with marks := X.marks.set! i v } X :=
  SzMono.of_eq rfl rfl rfl rfl rfl rfl (ByteArray.size_set!' _ _ _) rfl rfl rfl rfl

theorem modifyAverages_sz (s : Solver) (f : Averages → Averages) : SzMono (s.modifyAverages f) s :=
  SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-! ### Analysis bits and the bump -/

theorem setABit_sz (s : Solver) (idx : UInt32) (b : UInt8) (on : Bool) : SzMono (s.setABit idx b on) s :=
  SzMono.of_eq rfl rfl rfl rfl (by simp [setABit]) rfl rfl rfl rfl rfl rfl

theorem pushAnalyzed_sz (s : Solver) (idx : UInt32) : SzMono (s.pushAnalyzed idx) s :=
  SzMono.trans (b := s.setABit idx ABits.analyzed true) (by sz_rfl) (setABit_sz _ _ _ _)

theorem clearBitsUp_sz (v : U32Vec) (b : UInt8) (n : Nat) : ∀ (s : Solver) (i : Nat),
    SzMono (s.clearBitsUp v b i n) s := by
  intro s i
  fun_induction s.clearBitsUp v b i n with
  | case1 s i h ih => exact ih.trans (setABit_sz _ _ _ _)
  | case2 s i h => exact SzMono.refl _

theorem resetOnlyAnalyzedLiterals_sz (s : Solver) : SzMono s.resetOnlyAnalyzedLiterals s :=
  SzMono.trans (b := s.clearBitsUp s.analyzed ABits.analyzed 0 s.analyzed.size) (by sz_rfl)
    (clearBitsUp_sz _ _ _ _ _)

theorem rescalePair_sizes (h : Heap) (f : Float) :
    (rescalePair h f).1.size = h.size ∧ (rescalePair h f).1.pos.size = h.pos.size := by
  unfold rescalePair
  dsimp only
  exact ⟨Heap.rescale_hsize _ _, by rw [(Heap.rescale_eq _ _).2.1]⟩

theorem bumpVarPair_sizes (h : Heap) (f : Float) (idx : UInt32) :
    (bumpVarPair h f idx).1.size = h.size ∧ (bumpVarPair h f idx).1.pos.size = h.pos.size := by
  unfold bumpVarPair
  dsimp only
  split
  · obtain ⟨a, b⟩ := rescalePair_sizes (h.update idx (h.getScore idx + f)) f
    exact ⟨a.trans (Heap.update_hsize _ _ _), b.trans (Heap.update_pos_size _ _ _)⟩
  · exact ⟨Heap.update_hsize _ _ _, Heap.update_pos_size _ _ _⟩

theorem bumpScoresLoop_sizes (s : Solver) (m : Nat) : ∀ k i (h : Heap) (f : Float), m - i = k →
    (s.bumpScoresLoop h f i m).1.size = h.size ∧ (s.bumpScoresLoop h f i m).1.pos.size = h.pos.size := by
  intro k
  induction k with
  | zero =>
    intro i h f hk
    unfold bumpScoresLoop
    rw [dite_eq_right (by omega)]; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro i h f hk
    unfold bumpScoresLoop
    rw [dite_eq_left (by omega)]
    dsimp only
    have key : ∀ p : Heap × Float, p.1.size = h.size → p.1.pos.size = h.pos.size →
        (s.bumpScoresLoop p.1 p.2 (i + 1) m).1.size = h.size ∧
        (s.bumpScoresLoop p.1 p.2 (i + 1) m).1.pos.size = h.pos.size := by
      intro p e1 e2
      obtain ⟨a, b⟩ := ih (i + 1) p.1 p.2 (by omega)
      exact ⟨a.trans e1, b.trans e2⟩
    apply key
    · split
      · exact (bumpVarPair_sizes _ _ _).1
      · rfl
    · split
      · exact (bumpVarPair_sizes _ _ _).2
      · rfl

theorem bumpIncPair_sizes (d : Nat) (h : Heap) (f : Float) :
    (bumpIncPair d h f).1.size = h.size ∧ (bumpIncPair d h f).1.pos.size = h.pos.size := by
  unfold bumpIncPair
  dsimp only
  split
  · exact rescalePair_sizes _ _
  · exact ⟨rfl, rfl⟩

theorem foldl_mtf_sizes (act : UInt32 → Bool) (val : UInt32 → Bool) : ∀ (L : List (UInt32 × UInt32)) (q : Queue),
    (L.foldl (fun q (x : UInt32 × UInt32) => if act x.1 then q.moveToFrontP x.1 (val x.1) else q) q).prev.size =
      q.prev.size ∧
    (L.foldl (fun q (x : UInt32 × UInt32) => if act x.1 then q.moveToFrontP x.1 (val x.1) else q) q).next.size =
      q.next.size := by
  intro L
  induction L with
  | nil => intro q; exact ⟨rfl, rfl⟩
  | cons x L ih =>
    intro q
    simp only [List.foldl_cons]
    obtain ⟨a, b⟩ := ih (if act x.1 then q.moveToFrontP x.1 (val x.1) else q)
    rw [a, b]
    split
    · exact Queue.moveToFrontP_sizes _ _ _
    · exact ⟨rfl, rfl⟩

theorem bumpAnalyzedP_sz (s : Solver) : SzMono s.bumpAnalyzedP s := by
  unfold bumpAnalyzedP
  split
  · unfold moveAnalyzedToFrontP
    dsimp only
    rw [← Array.foldl_toList]
    obtain ⟨a, b⟩ := foldl_mtf_sizes s.isActive (fun i => s.value (LIT i) != 0) _ s.queue
    exact SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl a b rfl
  · unfold bumpAnalyzedVariableScores
    dsimp only
    obtain ⟨a1, b1⟩ := bumpScoresLoop_sizes { s with scores := {} } s.analyzed.size _ 0 s.scores s.scinc rfl
    generalize { s with scores := {} }.bumpScoresLoop s.scores s.scinc 0 s.analyzed.size = p at a1 b1
    obtain ⟨h1, f1⟩ := p
    obtain ⟨a2, b2⟩ := bumpIncPair_sizes s.options.decay h1 f1
    generalize bumpIncPair s.options.decay h1 f1 = q at a2 b2
    obtain ⟨h2, f2⟩ := q
    exact SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (b2.trans b1) (a2.trans a1)

theorem finishAnalysisP_sz (s : Solver) : SzMono s.finishAnalysisP s := by
  unfold finishAnalysisP
  split
  · refine (resetOnlyAnalyzedLiterals_sz _).trans ?_
    split
    · exact bumpAnalyzedP_sz s
    · exact SzMono.refl _
  · exact SzMono.refl _

theorem updateAnalysisAverages_sz (s : Solver) : SzMono s.updateAnalysisAverages s := by
  unfold updateAnalysisAverages updateDecisionRateAverage updateTrailAverage
  exact (modifyAverages_sz _ _).trans ((modifyAverages_sz _ _).trans (modifyAverages_sz _ _))

/-! ### Backtracking and the conflict level -/

theorem updateTargetAndBestPhases_sz (s : Solver) : SzMono s.updateTargetAndBestPhases s := by
  unfold updateTargetAndBestPhases saveTargetPhases saveBestPhases
  dsimp only
  split
  · exact SzMono.refl _
  · repeat' split
    all_goals sz_rfl

theorem backtrackAfterConflict_sz (s : Solver) (nl : UInt32) : SzMono (s.backtrackAfterConflict nl) s := by
  unfold backtrackAfterConflict
  dsimp only
  refine (backtrackWUP_sz _ _).trans ((updateTargetAndBestPhases_sz _).trans ?_)
  split
  · exact backtrackWUP_sz _ _
  · exact SzMono.refl _

theorem determineNewLevel_sz (s : Solver) (j : UInt32) : SzMono (s.determineNewLevel j).2 s := by
  unfold determineNewLevel
  dsimp only
  repeat' split
  all_goals first | exact SzMono.refl _ | sz_rfl

theorem setCrefLit_sz (s : Solver) (c : CRef) (i : Nat) (l : Lit) : SzMono (s.setCrefLit c i l) s := by
  unfold setCrefLit
  cases c with
  | binConflict => dsimp only; split <;> sz_rfl
  | large r => sz_rfl

theorem unwatchBlocking_sz (s : Solver) (lit : Lit) (r : Ref) : SzMono (s.unwatchBlocking lit r) s :=
  modifyWatches_sz _ _ _

theorem moveHighest_sz (s : Solver) (c : CRef) (n : Nat) (cl : UInt32) (i : Nat) :
    SzMono (s.moveHighest c n cl i) s := by
  unfold moveHighest
  extract_lets lit ref
  generalize s.highestLoop c n cl (i + 1) i lit (s.level' lit) = H
  obtain ⟨hp, hl⟩ := H
  dsimp (config := { zeta := false }) only
  split
  · exact SzMono.refl _
  · extract_lets s1 s2 s3
    have h1 : SzMono s1 s := by
      show SzMono (ite _ _ _) s
      split
      · exact unwatchBlocking_sz _ _ _
      · exact SzMono.refl _
    have h3 : SzMono s3 s := (setCrefLit_sz s2 c i hl).trans ((setCrefLit_sz s1 c hp lit).trans h1)
    clear_value s3
    split
    · exact (watchBlocking_sz _ _ _ _).trans h3
    · exact h3

theorem oneLiteralOnConflictLevel_sz (s : Solver) (c : CRef) : SzMono (s.oneLiteralOnConflictLevel c).2.2 s := by
  unfold oneLiteralOnConflictLevel
  dsimp only
  generalize s.conflictLevelLoop c (s.crefSize c) 0 INVALID_LEVEL INVALID_LEVEL 0 INVALID_LIT = R
  obtain ⟨jl, cl, ol, fl⟩ := R
  dsimp only
  split
  · sz_rfl
  have h1 : SzMono (if cl < s.level then s.backtrackAfterConflict cl else s) s := by
    split
    · exact backtrackAfterConflict_sz _ _
    · exact SzMono.refl _
  generalize (if cl < s.level then s.backtrackAfterConflict cl else s) = s1 at h1
  have h2 : SzMono (if s.crefSize c > 2 then (s1.moveHighest c (s.crefSize c) cl 0).moveHighest c (s.crefSize c) cl 1
      else s1) s := by
    split
    · exact ((moveHighest_sz _ _ _ _ _).trans (moveHighest_sz _ _ _ _ _)).trans h1
    · exact h1
  generalize (if s.crefSize c > 2 then (s1.moveHighest c (s.crefSize c) cl 0).moveHighest c (s.crefSize c) cl 1
      else s1) = s2 at h2
  split
  · exact h2
  have h3 := determineNewLevel_sz s2 jl
  generalize s2.determineNewLevel jl = D at h3
  obtain ⟨nl, s3⟩ := D
  have h4 := (backtrackAfterConflict_sz s3 nl).trans (h3.trans h2)
  generalize s3.backtrackAfterConflict nl = s4 at h4
  cases c with
  | binConflict => exact (assignBinary_sz _ _ _).trans h4
  | large r => exact (assignReference_sz _ _ _).trans h4

/-! ### Analyzing a failed literal -/

theorem failedInit_sz (c : CRef) (nf : Lit) (size : Nat) : ∀ (s : Solver) (i u : Nat),
    SzMono (s.failedInit c nf size i u).2.2 s := by
  intro s i u
  fun_induction s.failedInit c nf size i u
  all_goals first
    | exact SzMono.refl _
    | exact ‹SzMono _ _›
    | exact (‹SzMono _ _›).trans (pushAnalyzed_sz _ _)

theorem failedLarge_sz (lit unit nf : Lit) (ref : Ref) (n : Nat) : ∀ (s : Solver) (j u : Nat),
    SzMono (s.failedLarge lit unit nf ref j n u).2.2 s := by
  intro s j u
  fun_induction s.failedLarge lit unit nf ref j n u
  all_goals first
    | exact SzMono.refl _
    | exact ‹SzMono _ _›
    | exact (‹SzMono _ _›).trans (pushAnalyzed_sz _ _)

/-- The state of a `failedResolve` result keeps the array sizes of `s`. -/
def SumSz (s : Solver) : Solver ⊕ (Solver × Nat × Lit) → Prop
  | .inl t => SzMono t s
  | .inr p => SzMono p.1 s

theorem SumSz.trans {s t : Solver} {r : Solver ⊕ (Solver × Nat × Lit)} (h : SumSz t r) (h2 : SzMono t s) :
    SumSz s r := by
  cases r with
  | inl x => exact SzMono.trans h h2
  | inr p => exact SzMono.trans h h2

theorem failedResolve_sz (s : Solver) (nf lit : Lit) (u : Nat) (unit : Lit) :
    SumSz s (s.failedResolve nf lit u unit) := by
  unfold failedResolve
  dsimp only
  split
  · split
    · exact SzMono.refl _
    · split
      · exact pushAnalyzed_sz _ _
      · exact SzMono.refl _
  · have h := failedLarge_sz lit unit nf (s.reasonIdx (IDX lit)) (s.arena.size (s.reasonIdx (IDX lit))).toNat s 0 u
    generalize s.failedLarge lit unit nf (s.reasonIdx (IDX lit)) 0 (s.arena.size (s.reasonIdx (IDX lit))).toNat u = R at h
    obtain ⟨stop, u', t⟩ := R
    dsimp only at h ⊢
    split
    · exact h
    · exact h

theorem failedStep_sz (s : Solver) (nf : Lit) (p u : Nat) (unit : Lit) : SumSz s (s.failedStep nf p u unit) := by
  unfold failedStep
  dsimp only
  split
  · exact (failedResolve_sz _ _ _ _ _).trans (by sz_rfl)
  · exact failedResolve_sz _ _ _ _ _

theorem failedWalk_sz (nf : Lit) : ∀ (s : Solver) (t u : Nat) (unit : Lit), SzMono (s.failedWalk nf t u unit) s := by
  intro s t u unit
  induction t using Nat.strongRecOn generalizing s u unit with
  | _ t ih =>
    rw [failedWalk]
    split
    · exact SzMono.refl _
    · rename_i p hp
      have hs := failedStep_sz s nf p u unit
      split
      · rename_i x hx; rw [hx] at hs; exact hs
      · rename_i s' u' unit' hx
        rw [hx] at hs
        exact (ih p (prevAnalyzed_lt s t p hp) s' u' unit').trans hs

theorem learnUnits_sz (n : Nat) : ∀ (s : Solver) (i : Nat), SzMono (s.learnUnits i n) s := by
  intro s i
  fun_induction s.learnUnits i n with
  | case1 s i _ ih => exact ih.trans (assign_sz _ _ _ _ _ _)
  | case2 => exact SzMono.refl _

theorem updateLearned_sz (s : Solver) (g n : UInt32) : SzMono (s.updateLearned g n) s := by
  unfold updateLearned modifyAverages
  dsimp only
  split <;> sz_rfl

theorem failedLearn_sz (s : Solver) : SzMono s.failedLearn s := by
  unfold failedLearn
  dsimp only
  have h1 : SzMono (if !s.probing then s.updateLearned 0 1 else s) s := by
    split
    · exact updateLearned_sz _ _ _
    · exact SzMono.refl _
  generalize (if !s.probing then s.updateLearned 0 1 else s) = s1 at h1
  have h2 := (learnUnits_sz (s1.backtrackWithoutUpdatingPhases 0).clause.size (s1.backtrackWithoutUpdatingPhases 0)
    0).trans ((backtrackWUP_sz s1 0).trans h1)
  generalize (s1.backtrackWithoutUpdatingPhases 0).learnUnits 0 (s1.backtrackWithoutUpdatingPhases 0).clause.size
    = s2 at h2
  split
  · exact SzMono.trans (b := s2) (by sz_rfl) h2
  · exact SzMono.trans (b := s2) (by sz_rfl) h2

theorem analyzeFailedLiteral_sz (s : Solver) (c : CRef) : SzMono (s.analyzeFailedLiteral c) s := by
  unfold analyzeFailedLiteral failedFinish failedCollect
  dsimp only
  have h1 := failedInit_sz c (NOT (s.frameDecisionAt 1)) (s.crefSize c) s 0 0
  generalize s.failedInit c (NOT (s.frameDecisionAt 1)) (s.crefSize c) 0 0 = R at h1
  obtain ⟨done, u, t⟩ := R
  dsimp only at h1 ⊢
  have h2 : SzMono (if done = true then t else t.failedWalk (NOT (s.frameDecisionAt 1)) t.asg.trail.size u INVALID_LIT) s := by
    split
    · exact h1
    · exact (failedWalk_sz _ _ _ _ _).trans h1
  generalize (if done = true then t else t.failedWalk (NOT (s.frameDecisionAt 1)) t.asg.trail.size u INVALID_LIT) = t2 at h2
  exact (failedLearn_sz _).trans (SzMono.trans (b := t2) (by sz_rfl) h2)

/-! ### Learning the clause -/

theorem markAddedLiteralsL_sz (L : List Lit) : ∀ s : Solver, SzMono (L.foldl markAddedLiteral s) s := by
  induction L with
  | nil => intro s; exact SzMono.refl _
  | cons x xs ih => intro s; exact (ih _).trans (markAddedLiteral_sz _ _)

theorem connectClause_sz (s : Solver) (ref : Ref) : SzMono (s.connectClause ref) s := by
  unfold connectClause
  simp only [Id.run, bind_pure]
  refine forIn_range_inv (fun x => SzMono x s) _ _ (fun _ b hb => ?_) s (SzMono.refl _)
  exact (modifyWatches_sz _ _ _).trans hb

theorem nlcEnd_sz (t : Solver) (orig red : Bool) (res : Ref) (lits : U32Vec) :
    SzMono ((if red then (if t.firstReducible == INVALID_REF then { t with firstReducible := res } else t)
      else { t.markAddedLiterals lits.toArray with lastIrredundant := res }).incClause orig red false) t := by
  refine SzMono.trans (b := if red then (if t.firstReducible == INVALID_REF then { t with firstReducible := res } else t)
      else { t.markAddedLiterals lits.toArray with lastIrredundant := res }) (by sz_rfl) ?_
  split
  · split
    · sz_rfl
    · exact SzMono.refl _
  · refine SzMono.trans (b := t.markAddedLiterals lits.toArray) (by sz_rfl) ?_
    unfold markAddedLiterals; rw [← Array.foldl_toList]; exact markAddedLiteralsL_sz _ _

/-- `new_large_clause` keeps the array sizes, watching or connecting the clause. -/
theorem newLargeClause_szA (s : Solver) (orig red : Bool) (glue : UInt32) (lits : U32Vec) :
    SzMono (s.newLargeClause orig red glue lits).2 s := by
  unfold newLargeClause
  dsimp only
  split
  · sz_rfl
  · rename_i res b _
    have h0 : SzMono ({ ({ s with arena := {} } : Solver) with arena := b } : Solver) s := by sz_rfl
    refine (nlcEnd_sz _ orig red res lits).trans ?_
    split
    · exact (watchBlocking_sz _ _ _ _).trans ((watchBlocking_sz _ _ _ _).trans h0)
    · exact (connectClause_sz _ _).trans h0

theorem newBinaryClauseAux_szA (s : Solver) (o w : Bool) (a b : Lit) : SzMono (s.newBinaryClauseAux o w a b) s := by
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

theorem newClause_szA (s : Solver) (orig red : Bool) (glue : UInt32) (lits : U32Vec) :
    SzMono (s.newClause orig red glue lits).2 s := by
  unfold newClause
  split
  · exact newBinaryClauseAux_szA _ _ _ _ _
  · exact newLargeClause_szA _ _ _ _ _

theorem learnUnit_sz (s : Solver) (notUip : Lit) : SzMono (s.learnUnit notUip) s := by
  unfold learnUnit learnPrefix learnUnitTail
  dsimp only
  have h0 := determineNewLevel_sz s 0
  generalize s.determineNewLevel 0 = D at h0
  obtain ⟨nl, s0⟩ := D
  dsimp only at h0 ⊢
  have h1 := (backtrackAfterConflict_sz s0 nl).trans h0
  generalize s0.backtrackAfterConflict nl = s1 at h1
  have h2 : SzMono (s1.learnedUnit notUip) s := (assign_sz _ _ _ _ _ _).trans h1
  generalize s1.learnedUnit notUip = s2 at h2
  split
  · exact SzMono.trans (b := s2) (by sz_rfl) h2
  · exact h2

theorem learnBinary_sz (s : Solver) (notUip : Lit) : SzMono (s.learnBinary notUip) s := by
  unfold learnBinary learnPrefix learnBinaryTail newRedundantClause
  dsimp only
  have h0 := determineNewLevel_sz s (s.level' (s.clause.get! 1))
  generalize s.determineNewLevel (s.level' (s.clause.get! 1)) = D at h0
  obtain ⟨nl, s0⟩ := D
  dsimp only at h0 ⊢
  have h1 := (backtrackAfterConflict_sz s0 nl).trans h0
  generalize s0.backtrackAfterConflict nl = s1 at h1
  have h2 := (newClause_szA s1 false true 1 s1.clause).trans h1
  generalize s1.newClause false true 1 s1.clause = N at h2
  obtain ⟨r, s2⟩ := N
  dsimp only at h2 ⊢
  exact (assignBinary_sz _ _ _).trans h2

theorem learnReference_sz (s : Solver) (notUip : Lit) (glue : UInt32) : SzMono (s.learnReference notUip glue).2 s := by
  unfold learnReference newRedundantClause
  dsimp only
  generalize s.selectJump (s.level - 1) 2 s.clause.size (s.clause.get! 1) (s.level' (s.clause.get! 1)) 1 = J
  obtain ⟨jl, jv, qpos⟩ := J
  dsimp only
  generalize hs1 : ({ s with clause := (s.clause.set! qpos (s.clause.get! 1)).set! 1 jl } : Solver) = s1
  have h1 : SzMono s1 s := by rw [← hs1]; sz_rfl
  have h0 := (determineNewLevel_sz s1 jv).trans h1
  generalize s1.determineNewLevel jv = D at h0
  obtain ⟨nl, s1'⟩ := D
  dsimp only at h0 ⊢
  have h2 := (backtrackAfterConflict_sz s1' nl).trans h0
  generalize s1'.backtrackAfterConflict nl = s2 at h2
  have h3 := (newClause_szA s2 false true glue s2.clause).trans h2
  generalize s2.newClause false true glue s2.clause = N at h3
  obtain ⟨ref, s3⟩ := N
  dsimp only at h3 ⊢
  split
  · exact h3
  · exact (assignReference_sz _ _ _).trans (SzMono.trans (b := s3) (by sz_rfl) h3)

theorem promoteClause_sz (s : Solver) (r : Ref) (g : UInt32) : SzMono (s.promoteClause r g) s := by
  unfold promoteClause
  split
  · exact SzMono.refl _
  · sz_rfl

theorem eager_sz (t0 : Solver) : SzMono t0.eagerlySubsumeLastLearned t0 := by
  let F : Solver → Prop := fun y => SzMono y t0
  suffices h : F t0.eagerlySubsumeLastLearned by exact h
  unfold eagerlySubsumeLastLearned
  dsimp only [Id.run]
  refine id_bind_inv (P := F) (Q := F) ?_ ?_
  · apply forIn_range_inv F _ _ ?_ _ (SzMono.refl _)
    intro _ u hu
    exact (sz_marksSet _ _ _).trans hu
  intro x hx
  refine id_bind_inv (P := F) (Q := fun r : Solver × Nat => F r.1) ?_ ?_
  · apply forIn_range_inv (fun r : Solver × Nat => F r.1) _ _ ?_ _ (by exact hx)
    intro i ⟨t, k⟩ ht
    dsimp only
    split
    · exact ht
    split
    · exact ht
    split
    · exact ht
    split
    · exact ht
    refine id_bind_inv (P := fun (y : ForInStep (Solver × Nat)) => F (ForInStep.value y).1)
      (Q := fun _ => True) trivial ?_
    intro _ _
    split
    · exact ht
    · exact (sz_lastLearned _ _).trans ((markClauseAsGarbage_sz _ _).trans ht)
  intro r hr
  obtain ⟨t2, k⟩ := r
  dsimp only at hr ⊢
  refine id_bind_inv (P := F) (Q := F) ?_ ?_
  · apply forIn_range_inv F _ _ ?_ _ (by exact hr)
    intro _ u hu
    exact (sz_marksSet _ _ _).trans hu
  intro y hy
  split
  · rw [flushLastLearned_eq]; exact (sz_lastLearned _ _).trans hy
  · exact hy

theorem learnClause_sz (s : Solver) : SzMono s.learnClause s := by
  unfold learnClause
  dsimp only
  have h1 : SzMono (if !s.probing then s.updateLearned (UInt32.ofNat s.levels.size) (UInt32.ofNat s.clause.size)
      else s) s := by
    split
    · exact updateLearned_sz _ _ _
    · exact SzMono.refl _
  generalize (if !s.probing then s.updateLearned (UInt32.ofNat s.levels.size) (UInt32.ofNat s.clause.size)
      else s) = s1 at h1
  have h2 : SzMono (if s.clause.size == 1 then (INVALID_REF, s1.learnUnit (s.clause.get! 0))
      else if s.clause.size == 2 then (INVALID_REF, s1.learnBinary (s.clause.get! 0))
      else s1.learnReference (s.clause.get! 0) (UInt32.ofNat s.levels.size)).2 s := by
    split
    · exact (learnUnit_sz _ _).trans h1
    · split
      · exact (learnBinary_sz _ _).trans h1
      · exact (learnReference_sz _ _ _).trans h1
  generalize (if s.clause.size == 1 then (INVALID_REF, s1.learnUnit (s.clause.get! 0))
      else if s.clause.size == 2 then (INVALID_REF, s1.learnBinary (s.clause.get! 0))
      else s1.learnReference (s.clause.get! 0) (UInt32.ofNat s.levels.size)) = R at h2
  obtain ⟨ref, s2⟩ := R
  dsimp only at h2 ⊢
  split
  · have h3 := (eager_sz s2).trans h2
    split
    · rw [insertLastLearned_eq]; exact (sz_lastLearned _ _).trans h3
    · exact h3
  · exact h2

/-! ### On-the-fly strengthening -/

theorem otfsFilter_sz (ref : Ref) (irr : Bool) (n : Nat) : ∀ (s : Solver) (i m : Nat),
    SzMono (s.otfsFilter ref irr i n m).1 s := by
  intro s i m
  fun_induction s.otfsFilter ref irr i n m with
  | case1 s i m _ _ _ ih => exact ih
  | case2 s i m _ _ _ s1 s2 ih =>
    refine ih.trans ?_
    simp only [s2, s1]
    split
    · exact SzMono.trans (b := { s with arena := s.arena.setLit ref m (s.arena.lit ref i) })
        (markAddedLiteral_sz _ _) (by sz_rfl)
    · sz_rfl
  | case3 => exact SzMono.refl _

theorem largeOnTheFlyStrengthen_sz (s : Solver) (ref : Ref) (lit : Lit) :
    SzMono (s.largeOnTheFlyStrengthen ref lit) s := by
  unfold largeOnTheFlyStrengthen
  extract_lets l0 l1 s1 s2 oldSize irr
  have h1 : SzMono s1 s := by
    show SzMono (ite _ _ _) s
    split
    · sz_rfl
    · exact SzMono.refl _
  clear_value s1
  have h2 : SzMono s2 s := (unwatchBlocking_sz s1 lit ref).trans h1
  clear_value s2
  have h3 := (otfsFilter_sz ref irr oldSize s2 2 1).trans h2
  generalize s2.otfsFilter ref irr 2 oldSize 1 = R at h3
  obtain ⟨s3, ns⟩ := R
  dsimp (config := { zeta := false }) only at h3 ⊢
  extract_lets s4 s5 s6 hp a b s7 m0 m1 s8 ws pos
  have h4 : SzMono s4 s := SzMono.trans (b := s3) (by sz_rfl) h3
  clear_value s4
  have h5 : SzMono s5 s := by
    show SzMono (ite _ _ _) s
    split
    · exact (promoteClause_sz _ _ _).trans h4
    · exact h4
  clear_value s5
  have h6 : SzMono s6 s := by
    show SzMono (ite _ _ _) s
    split
    · exact SzMono.trans (b := s5) (by sz_rfl) h5
    · exact h5
  clear_value s6
  have h7 : SzMono s7 s := by
    show SzMono (ite _ _ _) s
    split
    · exact SzMono.trans (b := s6) (by sz_rfl) h6
    · exact h6
  clear_value s7
  have h8 : SzMono s8 s := (watchBlocking_sz _ _ _ _).trans h7
  clear_value s8
  split
  · exact (modifyWatches_sz _ _ _).trans h8
  · exact h8

theorem binaryOnTheFlyStrengthen_sz (s : Solver) (ref : Ref) (lit : Lit) :
    SzMono (s.binaryOnTheFlyStrengthen ref lit) s := by
  unfold binaryOnTheFlyStrengthen
  dsimp only [Id.run]
  refine id_bind_inv (P := fun y : Solver => SzMono y s) (Q := fun _ => True) trivial ?_
  intro x _
  obtain ⟨a, b⟩ := x
  dsimp only
  have h1 : SzMono (s.newBinaryClause a b) s := newBinaryClauseAux_szA s false true a b
  generalize s.newBinaryClause a b = s1 at h1
  have h2 := (unwatchBlocking_sz s1 (s1.arena.lit ref 0) ref).trans h1
  generalize s1.unwatchBlocking (s1.arena.lit ref 0) ref = s2 at h2
  have h3 := (unwatchBlocking_sz s2 (s2.arena.lit ref 1) ref).trans h2
  generalize s2.unwatchBlocking (s2.arena.lit ref 1) ref = s3 at h3
  have h4 := (markClauseAsGarbage_sz s3 ref).trans h3
  generalize s3.markClauseAsGarbage ref = s4 at h4
  exact SzMono.trans (b := s4) (by sz_rfl) h4

theorem onTheFlyStrengthen_sz (s : Solver) (ref : Ref) (lit : Lit) : SzMono (s.onTheFlyStrengthen ref lit).2 s := by
  unfold onTheFlyStrengthen
  dsimp only
  have h1 : SzMono (if !s.arena.redundant ref then s.markRemovedLiteral lit else s) s := by
    split
    · exact markRemovedLiteral_sz _ _
    · exact SzMono.refl _
  generalize (if !s.arena.redundant ref then s.markRemovedLiteral lit else s) = s1 at h1
  split
  · exact (binaryOnTheFlyStrengthen_sz _ _ _).trans h1
  · exact (largeOnTheFlyStrengthen_sz _ _ _).trans h1

theorem updateLastIrredundant_sz (s : Solver) (r : Ref) : SzMono (s.updateLastIrredundant r) s := by
  unfold updateLastIrredundant
  split
  · exact SzMono.refl _
  · split <;> sz_rfl

theorem onTheFlySubsume_sz (s : Solver) (c : CRef) (d : Ref) : SzMono (s.onTheFlySubsume c d) s := by
  unfold onTheFlySubsume
  extract_lets s1 cRed
  have h1 : SzMono s1 s := markClauseAsGarbage_sz s d
  clear_value s1 cRed
  split
  · cases c with
    | large r =>
      dsimp (config := { zeta := false }) only
      split
      · exact (promoteClause_sz _ _ _).trans h1
      · exact h1
    | binConflict => exact h1
  · split
    · exact h1
    · cases c with
      | binConflict => exact h1
      | large r =>
        dsimp (config := { zeta := false }) only
        extract_lets size s2 s3
        have h2 : SzMono s2 s := by
          show SzMono (ite _ _ _) s
          split
          · exact (updateLastIrredundant_sz _ _).trans (SzMono.trans (b := s1) (by sz_rfl) h1)
          · exact h1
        clear_value s2
        have h3 : SzMono s3 s := by
          show SzMono (ite _ _ _) s
          split
          · exact SzMono.trans (b := s2) (by sz_rfl) h2
          · exact SzMono.trans (b := s2) (by sz_rfl) h2
        clear_value s3
        exact SzMono.trans (b := s3) (by sz_rfl) h3

theorem otfsTail_sz (s : Solver) (c : CRef) (cs rr : Nat) (uip : Lit) : SzMono (otfsTail s c cs rr uip).2 s := by
  unfold otfsTail
  dsimp only
  have h1 := onTheFlyStrengthen_sz s (s.reasonIdx (IDX uip)) uip
  generalize s.onTheFlyStrengthen (s.reasonIdx (IDX uip)) uip = R at h1
  obtain ⟨res, s1⟩ := R
  dsimp only at h1 ⊢
  split
  · cases c with
    | large d => exact (onTheFlySubsume_sz _ _ _).trans h1
    | binConflict => exact h1
  · exact h1

end Solver
end LeanKissat
