import LeanKissat.Exec.Search

/-!
# The specification of `kissat_preprocess` (`PreAt`)

The scheduling fields (`SKey`) and `first_reducible` (`LKey`) are kept by every step of the
preprocessing rounds (`preprocessRounds_prk`); substitution and the backbone computation only
rewrite clauses in place, add binary clauses and learn units. Together with the invariant of the
rounds (`PQ`) and the entry (`preEntry_spec`) this gives `preprocess_spec`.
-/

namespace LeanKissat
namespace Solver

/-! ## `first_reducible` along substitution and the backbone computation (`LKey` frames) -/

/-! ### Shared helpers -/

theorem LKey.of_strip {s t : Solver} (h : strip t = strip s) : LKey t = LKey s := by
  have := congrArg LKey h; exact this

theorem deactivateVariable_lk (s : Solver) (idx : UInt32) : LKey (s.deactivateVariable idx) = LKey s := by
  unfold deactivateVariable; dsimp only; split <;> rfl

theorem markEliminatedVariable_lk (s : Solver) (idx : UInt32) :
    LKey (s.markEliminatedVariable idx) = LKey s := by
  have h := deactivateVariable_lk (s.setVarFlag idx VarFlags.eliminated true) idx
  unfold markEliminatedVariable
  exact h

theorem weakenBinary_lk (s : Solver) (a b : Lit) : LKey (s.weakenBinary a b) = LKey s := by
  unfold weakenBinary pushClauseLiteral; split <;> rfl

theorem weakenUnit_lk (s : Solver) (a : Lit) : LKey (s.weakenUnit a) = LKey s := rfl

theorem newBinaryClause_lk (s : Solver) (a b : Lit) : LKey (s.newBinaryClause a b) = LKey s := by
  unfold newBinaryClause newBinaryClauseAux
  dsimp only
  have hi : ∀ (t : Solver) (o r b : Bool), LKey (t.incClause o r b) = LKey t := fun _ _ _ _ => rfl
  rw [hi, markAddedLiteral_lkey, markAddedLiteral_lkey]
  split <;> rfl

theorem deleteBinary_lk (s : Solver) (a b : Lit) : LKey (s.deleteBinary a b) = LKey s :=
  LKey.of_strip (strip_deleteBinary s a b)

theorem markClauseAsGarbage_lk (s : Solver) (c : Ref) : LKey (s.markClauseAsGarbage c) = LKey s := by
  unfold markClauseAsGarbage
  dsimp only
  have hd : ∀ (t : Solver) (r b : Bool), LKey (t.decClause r b) = LKey t := by
    intro t r b; unfold decClause; split
    · rfl
    · split <;> rfl
  show LKey { (decClause _ _ _) with arena := _ } = _
  rw [show ∀ (u : Solver) (A : Arena), LKey { u with arena := A } = LKey u from fun _ _ => rfl, hd]
  split
  · exact LKey.of_strip (strip_markRemovedLiterals s (s.arena.lits c))
  · rfl

theorem watchLargeClauses_lk (s : Solver) : LKey s.watchLargeClauses = LKey s := by
  unfold watchLargeClauses
  dsimp only [Id.run]
  exact id_bind_inv (Q := fun _ => True) (P := fun r : Solver => LKey r = LKey s) trivial (fun _ _ => rfl)

/-! ### `assign_and_propagate_units` -/

theorem substituteUnitsLoop_lk (units : Array Lit) : ∀ (i : Nat) (s : Solver),
    LKey (substituteUnitsLoopG units i s) = LKey s := by
  intro i
  induction i with
  | zero => intro s; rfl
  | succ i ih =>
    intro s
    unfold substituteUnitsLoopG
    split
    · rfl
    dsimp only
    split
    · exact ih s
    split
    · rfl
    rw [ih]
    exact (probingPropagate_lkey _ _ _).trans (assign_lkey _ _ _ _ _ _)

theorem substituteUnits_lk (s : Solver) (units : Array Lit) : LKey (s.substituteUnitsG units) = LKey s :=
  substituteUnitsLoop_lk _ _ _

/-! ### `determine_representatives` -/

theorem determineRepresentatives_lk (s : Solver) : LKey s.determineRepresentativesG.2 = LKey s := by
  unfold determineRepresentativesG
  dsimp only
  exact substituteUnits_lk _ _

/-! ### `substitute_binaries` -/

theorem sbLoop_lk (repr : Array UInt32) (n : Nat) : ∀ (i : Nat) (s : Solver) (units : Array Lit)
    (deleted : Array (Lit × Lit)), LKey (sbLoop repr n i s units deleted).1 = LKey s := by
  intro i s units deleted
  fun_induction sbLoop repr n i s units deleted
  all_goals first
    | rfl
    | (rename_i ih; exact ih.trans (by dsimp (config := {zetaDelta := true}) only; split <;> rfl))

theorem substituteBinaries_lk (s : Solver) (repr : Array UInt32) :
    LKey (s.substituteBinariesG repr) = LKey s := by
  unfold substituteBinariesG
  split
  · rfl
  dsimp only
  have h := sbLoop_lk repr (2 * s.vars.toNat) 0 s #[] #[]
  generalize sbLoop repr (2 * s.vars.toNat) 0 s #[] #[] = R at h ⊢
  obtain ⟨u, units, deleted⟩ := R
  dsimp only at h ⊢
  have h1 : LKey (u.substituteUnitsG units) = LKey s := (substituteUnits_lk _ _).trans h
  generalize u.substituteUnitsG units = v at h1 ⊢
  rw [← Array.foldl_toList]
  induction deleted.toList generalizing v with
  | nil => exact h1
  | cons x L ih => rw [List.foldl_cons]; exact ih _ ((deleteBinary_lk _ _ _).trans h1)

/-! ### `substitute_clauses` -/

theorem scRewrite_lk (s : Solver) (c : Ref) (lits : Array Lit) : LKey (s.scRewrite c lits) = LKey s := by
  unfold scRewrite; dsimp only; split <;> rfl

theorem scLoop_lk (repr : Array UInt32) : ∀ (L : List Ref) (s : Solver) (units : Array Lit) (garbage : Array Ref),
    LKey (scLoop repr L s units garbage).1 = LKey s := by
  intro L s units garbage
  fun_induction scLoop repr L s units garbage with
  | case1 => rfl
  | case2 _ _ _ _ _ _ ih => exact ih
  | case3 c _ s _ _ _ _ clear _ ih =>
    have hc : ∀ t, LKey (clear t) = LKey t := fun _ => rfl
    rw [hc, markClauseAsGarbage_lk] at ih; exact ih
  | case4 => rfl
  | case5 _ _ _ _ _ _ _ clear _ _ _ _ _ ih =>
    have hc : ∀ t, LKey (clear t) = LKey t := fun _ => rfl
    rw [hc] at ih; exact ih
  | case6 _ _ _ _ _ _ _ clear _ _ _ _ _ _ ih =>
    have hc : ∀ t, LKey (clear t) = LKey t := fun _ => rfl
    rw [hc, markClauseAsGarbage_lk, newBinaryClause_lk] at ih; exact ih
  | case7 _ _ _ _ _ _ _ clear _ _ _ _ _ _ ih =>
    have hc : ∀ t, LKey (clear t) = LKey t := fun _ => rfl
    rw [hc, scRewrite_lk] at ih; exact ih
  | case8 _ _ _ _ _ _ _ clear _ _ ih =>
    have hc : ∀ t, LKey (clear t) = LKey t := fun _ => rfl
    rw [hc] at ih; exact ih

theorem substituteClauses_lk (s : Solver) (repr : Array UInt32) :
    LKey (s.substituteClausesG repr) = LKey s := by
  unfold substituteClausesG
  split
  · rfl
  dsimp only
  have h := scLoop_lk repr (s.arena.clauseRefsFrom 0).toList s #[] #[]
  generalize scLoop repr (s.arena.clauseRefsFrom 0).toList s #[] #[] = R at h ⊢
  obtain ⟨u, units, garbage⟩ := R
  dsimp only at h ⊢
  have h1 : LKey (u.substituteUnitsG units) = LKey s := (substituteUnits_lk _ _).trans h
  generalize u.substituteUnitsG units = v at h1 ⊢
  rw [← Array.foldl_toList]
  induction garbage.toList generalizing v with
  | nil => exact h1
  | cons x L ih => rw [List.foldl_cons]; exact ih _ ((markClauseAsGarbage_lk _ _).trans h1)

/-! ### The equivalences -/

theorem removeEquivalences_lk (repr : Array UInt32) (e : Array Bool) : ∀ (idx : Nat) (s : Solver),
    LKey (removeEquivalences repr e idx s) = LKey s := by
  intro idx s
  fun_induction removeEquivalences repr e idx s with
  | case1 _ _ _ _ ih => exact ih
  | case2 _ s _ _ _ _ s1 s2 _ s3 ih =>
    refine ih.trans ?_
    have e2 : LKey s2 = LKey s := markEliminatedVariable_lk s1 _
    simp only [s3]
    repeat' split
    all_goals simp only [weakenBinary_lk, weakenUnit_lk, e2]
  | case3 => rfl

theorem removeRepresentativeEquivalences_lk (s : Solver) (repr : Array UInt32) (e : Option (Array Bool)) :
    LKey (s.removeRepresentativeEquivalences repr e) = LKey s := by
  unfold removeRepresentativeEquivalences
  split
  · rfl
  split
  · exact removeEquivalences_lk _ _ _ _
  · rfl

/-! ### Rounds -/

theorem substituteRound_lk (s : Solver) : LKey s.substituteRoundG.2 = LKey s := by
  unfold substituteRoundG
  dsimp only
  have h := determineRepresentatives_lk s
  generalize s.determineRepresentativesG = R at h ⊢
  obtain ⟨repr, u⟩ := R
  dsimp only at h ⊢
  rw [removeRepresentativeEquivalences_lk, substituteClauses_lk, substituteBinaries_lk, h]

theorem substituteRoundsLoop_lk (complete : Bool) (maxRounds : Nat) : ∀ (round : Nat) (s : Solver),
    LKey (substituteRoundsLoopG complete round maxRounds s) = LKey s := by
  intro round s
  fun_induction substituteRoundsLoopG complete round maxRounds s with
  | case1 _ s _ _ _ hx _ =>
    have h := substituteRound_lk s; rw [hx] at h; exact h
  | case2 _ s _ _ _ _ hx _ _ _ _ =>
    have h := substituteRound_lk s; rw [hx] at h; exact h
  | case3 _ s _ _ _ _ hx _ _ _ _ ih =>
    have h := substituteRound_lk s; rw [hx] at h; exact ih.trans h
  | case4 => rfl

theorem substituteRounds_lk (s : Solver) (complete : Bool) : LKey (s.substituteRoundsG complete) = LKey s := by
  unfold substituteRoundsG
  dsimp only
  have h := substituteRoundsLoop_lk complete s.options.substituterounds 1 s
  generalize substituteRoundsLoopG complete 1 s.options.substituterounds s = u at h ⊢
  split
  · exact h
  · refine (probingPropagate_lkey _ _ _).trans ?_
    show LKey u.watchLargeClauses = _
    exact (watchLargeClauses_lk u).trans h

/-! ### `substitute` -/

theorem substitute_lk (complete : Bool) (s : Solver) : LKey (substituteG complete s) = LKey s := by
  unfold substituteG
  split
  · rfl
  dsimp only
  split
  · rfl
  split
  · rfl
  · exact substituteRounds_lk _ _

theorem learnedUnit_lk (s : Solver) (l : Lit) : LKey (s.learnedUnit l) = LKey s :=
  assign_lkey _ _ _ _ _ _

theorem setVarFlag_lk (s : Solver) (i b : UInt32) (on : Bool) : LKey (s.setVarFlag i b on) = LKey s := rfl

theorem probingPropagate_lk (s : Solver) (ig : Option Ref) (f : Bool) :
    LKey (s.probingPropagateG ig f).1 = LKey s := probingPropagate_lkey s ig f

theorem clearBitsUp_lk (v : U32Vec) (b : UInt8) (n : Nat) : ∀ (s : Solver) (i : Nat),
    LKey (s.clearBitsUp v b i n) = LKey s := by
  intro s i
  fun_induction clearBitsUp s v b i n with
  | case1 s i h ih => exact ih
  | case2 => rfl

theorem resetOnlyAnalyzedLiterals_lk (s : Solver) : LKey s.resetOnlyAnalyzedLiterals = LKey s := by
  unfold resetOnlyAnalyzedLiterals; exact clearBitsUp_lk _ _ _ _ _

/-! ### `backbone.c` -/

theorem keepBackboneCandidates_lk (s : Solver) (c : Array Lit) : LKey (s.keepBackboneCandidates c) = LKey s := by
  unfold keepBackboneCandidates
  refine id_bind_inv (Q := fun _ => True) (P := fun r => LKey r = LKey s) trivial ?_
  intro R _
  dsimp only
  split
  · rfl
  split
  · rfl
  refine id_bind_inv (Q := fun t => LKey t = LKey s) (P := fun r => LKey r = LKey s) ?_ (fun _ h => h)
  apply forIn_array_inv (fun t => LKey t = LKey s) _ ?_ _ _ rfl
  intro a b hb
  split
  · exact hb
  · exact hb

theorem backboneAssign_lk (s : Solver) (l : Lit) (r : UInt32) : LKey (s.backboneAssign l r) = LKey s := rfl

theorem backbonePropLoop_lk (se : Bool) (ws : WVec) (lit : Lit) : ∀ (p : Nat) (s : Solver),
    LKey (backbonePropLoop se ws lit p s).1 = LKey s := by
  intro p s
  fun_induction backbonePropLoop se ws lit p s
  all_goals first
    | rfl
    | (rename_i ih; exact ih)

theorem backbonePropagateLiteral_lk (s : Solver) (se : Bool) (lit : Lit) :
    LKey (s.backbonePropagateLiteral se lit).1 = LKey s := by
  unfold backbonePropagateLiteral
  have h := backbonePropLoop_lk se (s.watchesOf (NOT lit)) lit 0 s
  generalize backbonePropLoop se (s.watchesOf (NOT lit)) lit 0 s = R at h ⊢
  obtain ⟨u, c, t⟩ := R
  dsimp only at h ⊢
  cases c with
  | none => exact h
  | some p => obtain ⟨a, b⟩ := p; exact h

theorem backbonePropagateLoop_lk (se : Bool) (i : Nat) (s : Solver) (h : BinOK s) :
    LKey (backbonePropagateLoop se i s h).1 = LKey s := by
  rw [backbonePropagateLoop]
  split
  · dsimp only
    split
    · exact backbonePropagateLiteral_lk s se _
    · exact (backbonePropagateLoop_lk se (i + 1) _ _).trans (backbonePropagateLiteral_lk s se _)
  · rfl
termination_by s.freeSlots + (s.asg.trail.size - i)
decreasing_by
  have := backbonePropagateLiteral_meas s h se (s.asg.trail.get! i)
  unfold PMeas at this
  omega

theorem backbonePropagate_lk (s : Solver) (h : BinOK s) : LKey (s.backbonePropagate h).1 = LKey s := by
  unfold backbonePropagate
  have hk := backbonePropagateLoop_lk s.largeClausesWatchedAfterBinaryClauses s.propagate
    { s with ticks := 0 } (h.of_frame ⟨rfl, rfl, rfl⟩)
  dsimp only
  generalize backbonePropagateLoop _ _ _ _ = R at hk ⊢
  obtain ⟨u, c, i⟩ := R
  exact hk

theorem backboneBacktrack_lk (s : Solver) (sv : Nat) (l : UInt32) : LKey (s.backboneBacktrack sv l) = LKey s := rfl

theorem backboneAnalyzeLoop_lk (t : Nat) (s : Solver) (h : BBAnaAt s t) :
    LKey (s.backboneAnalyzeLoop t h).1 = LKey s := by
  rw [backboneAnalyzeLoop]
  dsimp only
  split
  · exact backboneAnalyzeLoop_lk _ _ _
  · split
    · exact backboneAnalyzeLoop_lk _ _ _
    · exact resetOnlyAnalyzedLiterals_lk _
termination_by t
decreasing_by all_goals (have := h.pos; omega)

theorem backboneAnalyze_lk (s : Solver) (h : BBAnaStart s) : LKey (s.backboneAnalyze h).1 = LKey s := by
  unfold backboneAnalyze; exact backboneAnalyzeLoop_lk _ _ _

theorem bbDecide_lk (s : Solver) (probe : Lit) (h : BinOK s) : LKey (bbDecide s probe h).1 = LKey s := by
  unfold bbDecide
  have hv : ∀ (t : Solver) (l : UInt32), LKey { t with level := l } = LKey t := fun _ _ => rfl
  simp only [backbonePropagate_lk, backboneAssign_lk, hv]

theorem bbForced_lk (s : Solver) (saved : Nat) (level : UInt32) (h : BinOK s) (ha : BBAnaStart s) :
    LKey (bbForced s saved level h ha).2.1 = LKey s := by
  unfold bbForced
  simp only [backbonePropagate_lk, backboneAssign_lk, backboneBacktrack_lk, backboneAnalyze_lk]

theorem backboneCandLoop_lk (cands : Array Lit) (tl : UInt64) (i : Nat) (kept : Array Lit) (failed : Nat)
    (units : Array Lit) (s : Solver) (h : BinOK s) (hc : BBCandPre cands s) :
    LKey (backboneCandLoop cands tl i kept failed units s h hc).s = LKey s := by
  unfold backboneCandLoop
  split
  · dsimp only
    split
    · exact backboneCandLoop_lk cands tl _ _ _ _ _ _ _
    split
    · split
      · exact backboneCandLoop_lk cands tl _ _ _ _ _ _ _
      · exact backboneCandLoop_lk cands tl _ _ _ _ _ _ _
    split
    · rfl
    split
    · exact (backboneCandLoop_lk cands tl _ _ _ _ _ _ _).trans (bbDecide_lk _ _ _)
    · split
      · simp only [bbForced_lk, bbDecide_lk]
      · rw [backboneCandLoop_lk]; simp only [bbForced_lk, bbDecide_lk]
  · rfl
termination_by cands.size - i

theorem flushBackboneCandidates_lk (s : Solver) (c : Array Lit) :
    LKey (s.flushBackboneCandidates c).1 = LKey s := by
  unfold flushBackboneCandidates
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun r : Solver × Array Lit => LKey r.1 = LKey s)
    (P := fun r : Solver × Array Lit => LKey r.1 = LKey s) ?_ ?_
  · apply forIn_array_inv (fun r : Solver × Array Lit => LKey r.1 = LKey s) _ ?_ _ _ rfl
    intro a b hb
    split
    · exact hb
    · exact hb
  intro r h; exact h

theorem learnBackboneUnits_lk (units : Array Lit) (n : Nat) : ∀ (s : Solver) (i : Nat),
    LKey (learnBackboneUnits units s i n) = LKey s := by
  intro s i
  fun_induction learnBackboneUnits units s i n with
  | case1 s i h ih => rw [ih, learnedUnit_lk]
  | case2 => rfl

theorem backboneRoundEnd_lk (failed : Nat) (r : BBRound) : LKey (backboneRoundEndG failed r).1 = LKey r.s := by
  unfold backboneRoundEndG
  have h2 : LKey (if r.inconsistent == INVALID_LIT then flushBackboneCandidates r.s r.cands
      else (r.s, r.cands)).1 = LKey r.s := by
    split
    · rw [flushBackboneCandidates_lk]
    · rfl
  generalize (if r.inconsistent == INVALID_LIT then flushBackboneCandidates r.s r.cands
      else (r.s, r.cands)) = Q at h2 ⊢
  obtain ⟨u, cs⟩ := Q
  dsimp only at h2 ⊢
  have h3 : LKey (if u.asg.trail.size != 0 then u.backboneBacktrack 0 0 else u) = LKey r.s := by
    split
    · exact h2
    · exact h2
  generalize (if u.asg.trail.size != 0 then u.backboneBacktrack 0 0 else u) = v at h3 ⊢
  repeat' split
  all_goals first
    | (simp only [probingPropagate_lk, learnBackboneUnits_lk, h3]; done)

theorem backboneRounds_lk {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooksG K) (tl : UInt64)
    (rl : Nat) (round : Nat) (cands : Array Lit) (failed : Nat) (units : Array Lit) (s : Solver)
    (h : K s cands failed units) : LKey (backboneRoundsG hK tl rl round cands failed units s h).1 = LKey s := by
  rw [backboneRoundsG]
  by_cases c1 : round ≥ rl
  · rw [ite_eq_left c1]
  rw [ite_eq_right c1]
  by_cases c2 : s.stats.backbone_ticks > tl
  · rw [ite_eq_left c2]
  rw [ite_eq_right c2]
  by_cases c3 : s.terminationFlagged = true
  · rw [ite_eq_left c3]
  rw [ite_eq_right c3]
  dsimp only
  have h1 := backboneCandLoop_lk cands tl 0 #[] failed units s (hK.bin h) (hK.ana h)
  have hE := (backboneRoundEnd_lk failed (backboneCandLoop cands tl 0 #[] failed units s (hK.bin h) (hK.ana h))).trans h1
  by_cases hs : (backboneRoundEndG failed (backboneCandLoop cands tl 0 #[] failed units s (hK.bin h)
      (hK.ana h))).2.2 = true
  · rw [dite_eq_left hs]; exact hE
  rw [dite_eq_right hs]
  by_cases hi : ((backboneCandLoop cands tl 0 #[] failed units s (hK.bin h) (hK.ana h)).inconsistent
      != INVALID_LIT) = true
  · rw [dite_eq_left hi]; exact hE
  rw [dite_eq_right hi]
  by_cases he : (backboneRoundEndG failed (backboneCandLoop cands tl 0 #[] failed units s (hK.bin h)
      (hK.ana h))).2.1.isEmpty = true
  · rw [ite_eq_left he]; exact hE
  rw [ite_eq_right he]
  exact (backboneRounds_lk hK tl rl _ _ _ _ _ _).trans hE
termination_by rl - round

theorem computeBackbone_lk {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooksG K) (s : Solver)
    (h : BBStart K s) : LKey (computeBackboneG hK s h) = LKey s := by
  unfold computeBackboneG
  dsimp only
  have h1 := backboneRounds_lk hK (s.effortLimit s.stats.backbone_ticks s.options.backboneeffort)
    (min (UInt64.ofNat s.options.backbonerounds * s.stats.backbone_computations).toNat s.options.backbonemaxrounds) 0
    s.scheduleBackboneCandidates 0 #[] s h
  generalize backboneRoundsG _ _ _ _ _ _ _ _ _ = R at h1 ⊢
  obtain ⟨u, cs, inc⟩ := R
  dsimp only at h1 ⊢
  have h2 : LKey (if inc != INVALID_LIT && !u.inconsistent then
      ((u.learnedUnit inc).probingPropagateG none true).1 else u) = LKey s := by
    split
    · rw [probingPropagate_lk, learnedUnit_lk]; exact h1
    · exact h1
  generalize (if inc != INVALID_LIT && !u.inconsistent then
      ((u.learnedUnit inc).probingPropagateG none true).1 else u) = v at h2 ⊢
  split
  · exact h2
  · rw [keepBackboneCandidates_lk]; exact h2

theorem binaryClausesBackbone_lk {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooksG K) (s : Solver)
    (h : s.inconsistent = false → BBStart K (INC! s backbone_computations)) :
    LKey (binaryClausesBackboneG hK s h) = LKey s := by
  unfold binaryClausesBackboneG
  split
  · rfl
  split
  · rfl
  split
  · rfl
  · exact computeBackbone_lk hK _ _

theorem bbStep_lk {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooksG K) (s : Solver)
    (h : s.notPorted = false → s.inconsistent = false → BBStart K (INC! s backbone_computations)) :
    LKey (bbStepG hK s h) = LKey s := by
  unfold bbStepG
  split
  · rfl
  · exact binaryClausesBackbone_lk hK _ _


/-! ## The preprocessing rounds -/

theorem congruenceEntry_lk (s : Solver) : LKey s.congruenceEntry.2 = LKey s := by
  unfold congruenceEntry; dsimp only
  repeat' split
  all_goals rfl

theorem sweepEntry_lk (s : Solver) : LKey s.sweepEntry.2 = LKey s := by
  unfold sweepEntry; dsimp only
  repeat' split
  all_goals rfl

theorem factorEntry_lk (s : Solver) : LKey s.factorEntry = LKey s := by
  unfold factorEntry
  repeat' split
  all_goals rfl

theorem fastVariableElimination_sk (s : Solver) : SKey s.fastVariableElimination = SKey s := by
  unfold fastVariableElimination
  repeat' split
  all_goals rfl

theorem fastVariableElimination_lk (s : Solver) : LKey s.fastVariableElimination = LKey s := by
  unfold fastVariableElimination
  repeat' split
  all_goals rfl

/-- The scheduling fields and `first_reducible`. -/
def PreKey (s : Solver) := (SKey s, LKey s)

theorem PreKey.mk' {s t : Solver} (h1 : SKey t = SKey s) (h2 : LKey t = LKey s) : PreKey t = PreKey s := by
  unfold PreKey; rw [h1, h2]

theorem PreKey.options {s t : Solver} (h : PreKey t = PreKey s) : t.options = s.options := by
  simp only [PreKey, SKey, Prod.mk.injEq] at h; exact h.1.1

theorem PreKey.stable {s t : Solver} (h : PreKey t = PreKey s) : t.stable = s.stable := by
  simp only [PreKey, SKey, Prod.mk.injEq] at h; exact h.1.2.1

theorem PreKey.fr {s t : Solver} (h : PreKey t = PreKey s) : t.firstReducible = s.firstReducible := by
  simp only [PreKey, Prod.mk.injEq] at h; exact h.2.2

theorem unlessNP_prk {f : Solver → Solver} (hf : ∀ t, PreKey (f t) = PreKey t) (s : Solver) :
    PreKey (Solver.unlessNP f s) = PreKey s := by
  unfold Solver.unlessNP; split
  · rfl
  · exact hf s

variable {J0 J : Solver → Prop} {Kb : Solver → Array Lit → Nat → Array Lit → Prop} {Ks Kr Ke : Solver → Prop}

theorem congIf_prk (t : Solver) : PreKey (congIf t).2 = PreKey t := by
  unfold congIf
  split
  · rw [unlessNPB_snd]
    exact unlessNP_prk (fun u => PreKey.mk' (congruenceEntry_sk u) (congruenceEntry_lk u)) t
  · rfl

theorem sweepIf_prk (t : Solver) : PreKey (sweepIf t).2 = PreKey t := by
  unfold sweepIf
  split
  · rw [unlessNPB_snd]
    exact unlessNP_prk (fun u => PreKey.mk' (sweepEntry_sk u) (sweepEntry_lk u)) t
  · rfl

theorem factorIf_prk (t : Solver) : PreKey (factorIf t) = PreKey t := by
  unfold factorIf
  split
  · exact unlessNP_prk (fun u => PreKey.mk' (factorEntry_sk u) (factorEntry_lk u)) t
  · rfl

theorem fastelIf_prk (t : Solver) : PreKey (fastelIf t) = PreKey t := by
  unfold fastelIf
  split
  · exact unlessNP_prk (fun u => PreKey.mk' (fastVariableElimination_sk u) (fastVariableElimination_lk u)) t
  · rfl

theorem substIf_prk (H : PreHooks J0 J Kb Ks Kr Ke) (b complete : Bool) (t : Solver) (ht : J t) :
    PreKey (substIf H b complete t ht) = PreKey t := by
  unfold substIf
  split
  · rw [substStep_eqG]
    exact unlessNP_prk (fun u => PreKey.mk' (substitute_sk complete u) (substitute_lk complete u)) t
  · rfl

theorem bbIf_prk (H : PreHooks J0 J KbI Ks Kr Ke) (t : Solver) (ht : J t) : PreKey (bbIf H t ht) = PreKey t := by
  unfold bbIf
  split
  · rw [bbStep_eqG H.hbb bbHooks]
    exact PreKey.mk' (bbStep_sk bbHooks _ _) (bbStep_lk bbHooks _ _)
  · rfl

/-- The preprocessing rounds keep the scheduling fields and `first_reducible`. -/
theorem preprocessRounds_prk (H : PreHooks J0 J KbI Ks Kr Ke) (t : Solver) (ht : J t) (r m : Nat) (hrm : r ≤ m) :
    PreKey (preprocessRounds H t ht r m hrm) = PreKey t :=
  preprocessRounds_inv H (fun u => PreKey u = PreKey t)
    (preprocessRound_inv H _
      (probeInitially_inv H _ (fun u q => (show PreKey u.probeStart = PreKey u from rfl).trans q)
        (fun u q => (congIf_prk u).trans q) (fun b c u hu q => (substIf_prk H b c u hu).trans q)
        (fun u hu q => (bbIf_prk H u hu).trans q) (fun u q => (sweepIf_prk u).trans q)
        (fun u q => (factorIf_prk u).trans q)
        (fun u q => (show PreKey u.probeInitiallyFinish = PreKey u from rfl).trans q))
      (fun u q => (fastelIf_prk u).trans q)) t ht r m hrm rfl

/-! ## `kissat_preprocess` -/

/-- The end of preprocessing from the state `R` after the rounds, which continue the state `t1` after
  the initial propagation with the formula `Φ'`. -/
theorem preprocessFinish_at {Φ Φ' : (Nat → Bool) → Prop} {s t1 R : Solver}
    (hlink : (¬ ∃ β, Φ' β) → ¬ ∃ β, Φ β) (hcov : CovRel s t1) (hQ : PRes Φ' t1 R)
    (hk : R.notPorted = false → R.firstReducible = INVALID_REF ∧ R.options = s.options ∧ R.stable = s.stable) :
    (R.preprocessFinish.1 = 20 → ¬ ∃ β, Φ β) ∧ (R.preprocessFinish.1 = 0 ∨ R.preprocessFinish.1 = 20) ∧
    (R.preprocessFinish.1 = 0 → Flagged R.preprocessFinish.2 ∨ ∃ Φ'', SearchInv Φ'' R.preprocessFinish.2 ∧
      Cont Φ s Φ'' R.preprocessFinish.2 ∧ R.preprocessFinish.2.inconsistent = false ∧
      R.preprocessFinish.2.options = s.options ∧ R.preprocessFinish.2.stable = s.stable ∧
      R.preprocessFinish.2.level = 0 ∧ R.preprocessFinish.2.propagate = R.preprocessFinish.2.trailL.length ∧
      R.preprocessFinish.2.firstReducible = INVALID_REF) := by
  have e : R.preprocessFinish =
      (if R.inconsistent && !R.notPorted then 20 else 0, ({ R with preprocessing := false } : Solver)) := rfl
  rw [e]
  have hsf : SFr ({ R with preprocessing := false } : Solver) R := by sf_rfl
  have f1 : ({ R with preprocessing := false } : Solver).notPorted = R.notPorted := rfl
  have f2 : ({ R with preprocessing := false } : Solver).stable = R.stable := rfl
  have f3 : ({ R with preprocessing := false } : Solver).firstReducible = R.firstReducible := rfl
  have f4 : ({ R with preprocessing := false } : Solver).trailL = R.trailL := rfl
  generalize ({ R with preprocessing := false } : Solver) = R' at hsf f1 f2 f3 f4
  dsimp only
  cases hn : R.notPorted
  · rcases hQ with hQ | hQ
    · rw [hn] at hQ; exact absurd hQ (by simp)
    obtain ⟨k1, k2, k3⟩ := hk hn
    cases hi : R.inconsistent
    · obtain ⟨a, c, l, p, -⟩ := hQ.2 hi
      have hS := hsf.searchInv a
      refine ⟨fun e => by simp at e, Or.inl rfl, fun _ => Or.inr ⟨Φ', hS,
        ⟨hlink, hcov.trans (c.cov.trans (hsf.imono.cov hS.inv.core))⟩, by rw [Flg.inconsistent hsf.flg, hi],
        by rw [hsf.same.options, k2], by rw [f2, k3], by rw [hsf.same.level, l],
        by rw [hsf.same.propagate, f4, p], by rw [f3, k1]⟩⟩
    · exact ⟨fun _ => hlink (hQ.1 hi).1, Or.inr rfl, fun e => by simp at e⟩
  · exact ⟨fun e => by simp at e, Or.inl (by simp), fun _ => Or.inl (Or.inr (Or.inr (f1.trans hn)))⟩

theorem preprocess_flagged (H : PreHooks J0 J Kb Ks Kr Ke) (s : Solver) (h : J0 s) (hf : Flagged s) :
    s.preprocess H h = (0, s) := by
  unfold preprocess
  rw [dite_eq_left (by rcases hf with e | e | e <;> simp [e])]

/-- `kissat_preprocess` meets the specification needed by `kissat_search`. -/
theorem preprocess_spec (H : PreHooks PreState PJC KbI Ks Kr Ke) (Φ : (Nat → Bool) → Prop) (s : Solver)
    (h : PreState s) : PreAt Φ s (s.preprocess H h) := by
  intro hS hi h0 hp hfr hl
  by_cases hf : Flagged s
  · rw [preprocess_flagged H s h hf]
    exact ⟨fun e => by simp at e, Or.inl rfl, fun _ => Or.inl hf⟩
  have hb : ¬ (s.overflowed || s.outOfResources || s.notPorted) = true := by
    intro e; apply hf; unfold Flagged; simp only [Bool.or_eq_true] at e
    rcases e with (e | e) | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  unfold preprocess
  rw [dite_eq_right hb]
  dsimp (config := { etaStruct := .none }) only
  have he := H.entry s h (by simpa using hb)
  obtain ⟨g1, g2, g3, g4, g5⟩ := preEntry_spec hS hi h0 hp hfr hl hf he.prop
  have hq := initiallyPropagate_true s he.prop he.ana g1
  split
  · rename_i t e; rw [hq] at e; cases e
  rename_i t e
  have et : t = (s.initialPropagation he.prop).1 := by rw [hq] at e; cases e; rfl
  subst et
  have hsf : SFr ({ (s.initialPropagation he.prop).1 with preprocessing := true } : Solver)
      (s.initialPropagation he.prop).1 := by sf_rfl
  have hcov : CovRel s { (s.initialPropagation he.prop).1 with preprocessing := true } :=
    (g2.trans hsf.imono).cov (hsf.searchInv g3).inv.core
  rcases g5 H.hk (he.coll (s.initialPropagation he.prop).1 e) with hs | ⟨Φ', q1, q2, q3, q4, q5⟩
  · exact preprocessFinish_at (Φ' := Φ) id hcov (Or.inl (preprocessRounds_np H _ _ _ _ _ hs))
      (fun e => by rw [preprocessRounds_np H _ _ _ _ _ hs] at e; cases e)
  · have hR := preprocessRounds_prk H _ (he.start (s.initialPropagation he.prop).1 e H.hk
      (he.coll (s.initialPropagation he.prop).1 e)) 1 _ (he.rounds (s.initialPropagation he.prop).1 e)
    exact preprocessFinish_at q1 hcov (q2.preprocessRounds H _ _ _ _ _).1
      (fun _ => ⟨(PreKey.fr hR).trans q3, (PreKey.options hR).trans q4, (PreKey.stable hR).trans q5⟩)

end Solver
end LeanKissat
