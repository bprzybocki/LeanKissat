import LeanKissat.Search.Api
import LeanKissat.Proofs.CallG
import LeanKissat.Proofs.QueueVA
import LeanKissat.Proofs.Loop
import LeanKissat.Proofs.MinimizeP

/-!
# Non-dependent forms of the procedures that enqueue or move variables

C relies on the decision queue being a list of the active variables (`Queue.QL`) when it
enqueues (`kissat_enqueue` in `activate_literal`) or moves variables to the front
(`kissat_move_to_front` in the bump and in `reorder_focused`), so these procedures and their
callers take the fact as erased arguments (`ActPre`, `FinPre`, `AnaPre`, `LuckyPre`,
`ReorderAt`, ...). The proofs use non-dependent forms (`…P`): the code with `Queue.enqueueP` and
`Queue.moveToFrontP`, which make the call when the fact holds (classically). They agree with the
code for every proof of the preconditions (the `…_eqP` lemmas), so a proof can rewrite the code
into them first.
-/

namespace LeanKissat
namespace Solver

/-! ### Activation (`flags.c`, `internal.c`) -/

/-- `activateCore` with the enqueued queue `q`. -/
def activateCoreQ (s : Solver) (idx : UInt32) (q : Queue) : Solver :=
  let s := s.setVarFlag idx VarFlags.active true
  let s := { s with active := s.active + 1 }
  let s := INC! s variables_activated
  let s := { s with queue := q }
  let score : Float := 1.0 - 1.0 / s.stats.variables_activated.toFloat
  let s := { s with scores := s.scores.update idx score }
  let s := { s with scores := if s.stable && s.value (LIT idx) == 0 then s.scores.push idx else s.scores }
  { s with asg := { s.asg with unassigned := s.asg.unassigned + 1 } }

/-- `activateCore` with `Queue.enqueueP`. -/
noncomputable def activateCoreP (s : Solver) (idx : UInt32) : Solver :=
  s.activateCoreQ idx (s.queue.enqueueP idx (s.value (LIT idx) != 0))

theorem activateCore_eqQ (s : Solver) (idx : UInt32) (h : Queue.EnqueuePre (s.queue.detach idx) idx) :
    s.activateCore idx h = s.activateCoreQ idx (s.queue.enqueue idx (s.value (LIT idx) != 0) h) := rfl

theorem activateCore_eqP (s : Solver) (idx : UInt32) (h : Queue.EnqueuePre (s.queue.detach idx) idx) :
    s.activateCore idx h = s.activateCoreP idx := by
  rw [activateCore_eqQ, Queue.enqueue_eqP]; rfl

/-- `activate_literal` with `activateCoreP`. -/
noncomputable def activateLiteralP (s : Solver) (lit : Lit) : Solver :=
  let idx := IDX lit
  if s.isActive idx then s else
  ((s.activateCoreP idx).markRemovedLiteral (STRIP lit)).markAddedLiteral (STRIP lit)

theorem activateLiteral_eqP (s : Solver) (lit : Lit) (h : ActPre s) (hl : (IDX lit).toNat < s.vars.toNat) :
    s.activateLiteral lit h hl = s.activateLiteralP lit := by
  unfold activateLiteral activateLiteralP
  dsimp only
  by_cases ha : s.isActive (IDX lit) = true
  · rw [dite_eq_left ha, ite_eq_left ha]
  · rw [dite_eq_right ha, ite_eq_right ha, activateCore_eqP]

/-- `activate_literals` with `activateLiteralP`. -/
noncomputable def activateLiteralsP (s : Solver) (lits : Array Lit) : Solver :=
  lits.foldl activateLiteralP s

theorem activateLits_eqP (lits : Array Lit) (i : Nat) (s : Solver) (h : ActPre s)
    (hl : ∀ x ∈ lits, (IDX x).toNat < s.vars.toNat) :
    s.activateLits lits i h hl = (lits.toList.drop i).foldl activateLiteralP s := by
  rw [activateLits]
  by_cases hi : i < lits.size
  · conv => rhs; rw [List.drop_eq_getElem_cons (by simpa using hi)]
    rw [dite_eq_left hi, activateLits_eqP, activateLiteral_eqP]
    simp
  · rw [dite_eq_right hi, List.drop_of_length_le (by simp; omega)]; rfl
termination_by lits.size - i

theorem activateLiterals_eqP (s : Solver) (lits : Array Lit) (h : ActPre s)
    (hl : ∀ x ∈ lits, (IDX x).toNat < s.vars.toNat) :
    s.activateLiterals lits h hl = s.activateLiteralsP lits := by
  unfold activateLiterals activateLiteralsP
  rw [activateLits_eqP, List.drop_zero, Array.foldl_toList]

/-- The activation loop of `kissat_reserve` with `activateLiteralP`. -/
noncomputable def reserveActivateP (s : Solver) (idx n : Nat) : Solver :=
  if idx < n then reserveActivateP (s.activateLiteralP (LIT (UInt32.ofNat idx))) (idx + 1) n else s
termination_by n - idx

theorem reserveActivate_eqP (s : Solver) (idx n : Nat) (h : ActPre s) (hn : n ≤ s.vars.toNat) :
    s.reserveActivate idx n h hn = s.reserveActivateP idx n := by
  rw [reserveActivate, reserveActivateP]
  by_cases hi : idx < n
  · rw [dite_eq_left hi, ite_eq_left hi, reserveActivate_eqP, activateLiteral_eqP]
  · rw [dite_eq_right hi, ite_eq_right hi]
termination_by n - idx

/-- `kissat_reserve` with `reserveActivateP`. -/
noncomputable def reserveP (s : Solver) (maxVar : Nat) : Solver :=
  if maxVar > EXTERNAL_MAX_VAR then { s with outOfResources := true } else
  let s := s.increaseSize (UInt32.ofNat maxVar)
  if s.options.tumble == 0 then (s.reserveImport 1 maxVar).reserveActivateP 0 maxVar else s

theorem reserve_eqP (s : Solver) (maxVar : Nat) (h : ReservePre s maxVar) :
    s.reserve maxVar h = s.reserveP maxVar := by
  unfold reserve reserveP
  by_cases hm : maxVar > EXTERNAL_MAX_VAR
  · rw [dite_eq_left hm, ite_eq_left hm]
  · rw [dite_eq_right hm, ite_eq_right hm]
    dsimp only
    by_cases ht : ((s.increaseSize (UInt32.ofNat maxVar)).options.tumble == 0) = true
    · rw [dite_eq_left ht, ite_eq_left ht, reserveActivate_eqP]
    · rw [dite_eq_right ht, ite_eq_right ht]

/-! ### Clause addition (`internal.c`) -/

/-- The clause-end part of `kissat_add` with `activateLiteralsP`. -/
noncomputable def addClauseBodyP (s : Solver) : Solver :=
  if s.inconsistent then s
  else if s.overflowed || s.outOfResources then s
  else if s.clauseSatisfied then s
  else if s.clauseTrivial then s
  else
    let s := s.activateLiteralsP s.clause.toArray
    let isize := s.clause.size
    if isize == 0 then { s with inconsistent := true }
    else if isize == 1 then
      let unit := s.clause.back!
      let s := s.originalUnit unit
      if s.level == 0 then s.searchPropagateG.1 else s
    else
      match s.newOriginalClause with
      | (res, s) => s.addTail isize res

theorem addClauseBody_eqP (s : Solver) (h : BodyPre s) : s.addClauseBody h = s.addClauseBodyP := by
  unfold addClauseBody addClauseBodyP
  by_cases h1 : s.inconsistent = true
  · rw [dite_eq_left h1, ite_eq_left h1]
  rw [dite_eq_right h1, ite_eq_right h1]
  by_cases h2 : (s.overflowed || s.outOfResources) = true
  · rw [dite_eq_left h2, ite_eq_left h2]
  rw [dite_eq_right h2, ite_eq_right h2]
  by_cases h3 : s.clauseSatisfied = true
  · rw [dite_eq_left h3, ite_eq_left h3]
  rw [dite_eq_right h3, ite_eq_right h3]
  by_cases h4 : s.clauseTrivial = true
  · rw [dite_eq_left h4, ite_eq_left h4]
  rw [dite_eq_right h4, ite_eq_right h4]
  dsimp only
  simp only [activateLiterals_eqP, searchPropagate_eqG, dite_eq_ite]

/-- The clause-end part of `kissat_add` with `addClauseBodyP`. -/
noncomputable def addClauseEndP (s : Solver) : Solver :=
  let s := s.addClauseBodyP.clearClauseMarks 0
  { s with clause := s.clause.clear, clauseSatisfied := false, clauseTrivial := false, clauseShrink := false }

theorem addClauseEnd_eqP (s : Solver) (h : BodyPre s) : s.addClauseEnd h = s.addClauseEndP := by
  unfold addClauseEnd addClauseEndP; rw [addClauseBody_eqP]

/-- `kissat_add` with `addClauseEndP`. -/
noncomputable def addP (s : Solver) (elit : Int) : Solver :=
  if s.nSearches != 0 then { s with outOfResources := true } else
  if elit == 0 then s.addClauseEndP else
  if elit.natAbs > EXTERNAL_MAX_VAR then { s with outOfResources := true } else
  let (ilit, s) := s.importLiteral elit
  let mark := s.mark ilit
  if mark == 0 then
    let value := s.fixedValue ilit
    if vTrue value then { s with clauseSatisfied := true }
    else if vFalse value then { s with clauseShrink := true }
    else
      { s with
        marks := (s.marks.set! ilit.toNat 1).set! (NOT ilit).toNat 0xFF
        clause := s.clause.push ilit }
  else if vFalse mark then { s with clauseTrivial := true }
  else { s with clauseShrink := true }

theorem add_eqP (s : Solver) (elit : Int) (h : elit = 0 → s.nSearches = 0 → BodyPre s) :
    s.add elit h = s.addP elit := by
  unfold add addP
  by_cases hs : (s.nSearches != 0) = true
  · rw [dite_eq_left hs, ite_eq_left hs]
  rw [dite_eq_right hs, ite_eq_right hs]
  by_cases he : (elit == 0) = true
  · rw [dite_eq_left he, ite_eq_left he, addClauseEnd_eqP]
  · rw [dite_eq_right he, ite_eq_right he]

/-! ### The bump (`bump.c`) -/

/-- `move_analyzed_variables_to_front_of_queue` with `Queue.moveToFrontP`. -/
noncomputable def moveAnalyzedToFrontP (s : Solver) : Solver :=
  let ranks := (Array.range s.analyzed.size).map (fun i =>
    let idx := s.analyzed.get! i
    (idx, s.queue.linkStamp idx))
  let sorted := ranks.qsort (fun a b => a.2 < b.2)
  let q := sorted.foldl (fun q (x : UInt32 × UInt32) =>
    if s.isActive x.1 then q.moveToFrontP x.1 (s.value (LIT x.1) != 0) else q) s.queue
  { s with queue := q }

theorem mtfLoop_eqP (s : Solver) (hb : ∀ v, ((s.flags.get! v &&& VarFlags.active) != 0) = true → v < s.vars.toNat)
    (sorted : Array (UInt32 × UInt32)) (i : Nat) (q : Queue)
    (hq : Queue.QL (fun v => (s.flags.get! v &&& VarFlags.active) != 0) s.vars.toNat q) :
    s.mtfLoop hb sorted i q hq = (sorted.toList.drop i).foldl (fun q (x : UInt32 × UInt32) =>
      if s.isActive x.1 then q.moveToFrontP x.1 (s.value (LIT x.1) != 0) else q) q := by
  rw [mtfLoop]
  by_cases hi : i < sorted.size
  · conv => rhs; rw [List.drop_eq_getElem_cons (by simpa using hi)]
    rw [dite_eq_left hi]
    dsimp only
    by_cases ha : s.isActive sorted[i].1 = true
    · rw [dite_eq_left ha, mtfLoop_eqP, Queue.moveToFront_eqP]; simp [ha]
    · rw [dite_eq_right ha, mtfLoop_eqP]; simp [ha]
  · rw [dite_eq_right hi, List.drop_of_length_le (by simp; omega)]; rfl
termination_by sorted.size - i

theorem moveAnalyzedToFront_eqP (s : Solver) (h : QueueOK s) :
    s.moveAnalyzedToFront h = s.moveAnalyzedToFrontP := by
  unfold moveAnalyzedToFront moveAnalyzedToFrontP withQueue
  dsimp only
  rw [mtfLoop_eqP, List.drop_zero, Array.foldl_toList]
  rfl

/-- `kissat_bump_analyzed` with `moveAnalyzedToFrontP`. -/
noncomputable def bumpAnalyzedP (s : Solver) : Solver :=
  if !s.stable then s.moveAnalyzedToFrontP else s.bumpAnalyzedVariableScores

theorem bumpAnalyzed_eqP (s : Solver) (h : (!s.stable) = true → QueueOK s) :
    s.bumpAnalyzed h = s.bumpAnalyzedP := by
  unfold bumpAnalyzed bumpAnalyzedP
  by_cases hs : (!s.stable) = true
  · rw [dite_eq_left hs, ite_eq_left hs, moveAnalyzedToFront_eqP]
  · rw [dite_eq_right hs, ite_eq_right hs]

/-! ### Reordering (`reorder.c`) -/

/-- The moves of `reorder_focused` with `Queue.moveToFrontP`. -/
noncomputable def reorderMovesP (s : Solver) (sorted : U32Vec) (i : Nat) (q : Queue) : Queue :=
  if i < sorted.size then
    let idx := sorted.get! i
    let assigned := s.value (LIT idx) != 0
    s.reorderMovesP sorted (i + 1) (q.moveToFrontP idx assigned)
  else q
termination_by sorted.size - i

theorem reorderMoves_eqP (s : Solver) (hb) (sorted : U32Vec) (hs) (i : Nat) (q : Queue) (hq) :
    s.reorderMoves hb sorted hs i q hq = s.reorderMovesP sorted i q := by
  rw [reorderMoves, reorderMovesP]
  by_cases hi : i < sorted.size
  · rw [dite_eq_left hi, ite_eq_left hi]
    dsimp only
    rw [reorderMoves_eqP, Queue.moveToFront_eqP]
  · rw [dite_eq_right hi, ite_eq_right hi]
termination_by sorted.size - i

/-- `reorder_focused` with `reorderMovesP`. -/
noncomputable def reorderFocusedP (s : Solver) : Solver :=
  let weights := s.computeWeights
  let sorted := s.sortActiveVariablesByWeight weights
  let q := s.queue
  let s' := { s with queue := {} }
  { s' with queue := s'.reorderMovesP sorted 0 q }

theorem reorderFocused_eqP (s : Solver) (h : ReorderPre s) : s.reorderFocused h = s.reorderFocusedP := by
  unfold reorderFocused reorderFocusedP
  exact congrArg (fun Q => { ({ s with queue := {} } : Solver) with queue := Q }) (reorderMoves_eqP _ _ _ _ _ _ _)

/-- `kissat_reorder` with `reorderFocusedP`. -/
noncomputable def reorderP (s : Solver) : Solver :=
  let s := INC! s reordered
  let s := if s.stable then s.reorderStable else s.reorderFocusedP
  if s.inconsistent then s else
  let delta := s.updateConflictLimitDelta s.options.reorderint s.stats.reordered kLinear false
    (UInt64.ofNat s.options.reorderint)
  let (lim, s) := s.conflictsPlus delta
  { s with limits := { s.limits with reorderConflicts := lim } }

theorem reorder_eqP (s : Solver) (h : ReorderAt s) : s.reorder h = s.reorderP := by
  unfold reorder reorderP
  dsimp only
  by_cases hs : (INC! s reordered).stable = true
  · rw [dite_eq_left hs, ite_eq_left hs]
  · rw [dite_eq_right hs, ite_eq_right hs, reorderFocused_eqP]

/-! ### Analysis (`analyze.c`) -/

/-- The bump and reset at the end of an analysis round with `bumpAnalyzedP`. -/
noncomputable def finishAnalysisP (s : Solver) : Solver :=
  if s.analyzed.size != 0 then
    let s := if !s.probing && s.options.bump != 0 then s.bumpAnalyzedP else s
    s.resetOnlyAnalyzedLiterals
  else s

theorem finishAnalysis_eqP (s : Solver) (h : FinPre s) : s.finishAnalysis h = s.finishAnalysisP := by
  unfold finishAnalysis finishAnalysisP
  by_cases h1 : (s.analyzed.size != 0) = true
  · rw [dite_eq_left h1, ite_eq_left h1]
    dsimp only
    by_cases h2 : (!s.probing && s.options.bump != 0) = true
    · rw [dite_eq_left h2, ite_eq_left h2, bumpAnalyzed_eqP]
    · rw [dite_eq_right h2, ite_eq_right h2]
  · rw [dite_eq_right h1, ite_eq_right h1]

/-- One analysis round with `finishAnalysisP`. -/
noncomputable def analyzeStepP (s : Solver) (conflict : CRef) : (Int ⊕ CRef) × Solver :=
  let (forced, conflictLevel, s) := s.oneLiteralOnConflictLevel conflict
  if forced then (.inl 1, s.finishAnalysisP)
  else if conflictLevel == 0 then (.inl (-1), s.finishAnalysisP)
  else if conflictLevel == 1 then (.inl 1, (s.analyzeFailedLiteral conflict).finishAnalysisP)
  else
    match s.deduceFirstUipClause conflict with
    | (some c, s) =>
      let s := s.resetAnalysisButNotAnalyzedLiterals
      let s := INC! s conflicts
      let s := if s.nConflicts > s.limits.glueConflicts then s.updateTierLimits else s
      (.inr c, s.finishAnalysisP)
    | (none, s) => (.inl 1, s.learnDeducedP.finishAnalysisP)

theorem analyzeStepP_core (s : Solver) (c : CRef) :
    s.analyzeStepP c = ((s.analyzeStepCoreP c).1, (s.analyzeStepCoreP c).2.finishAnalysisP) := by
  unfold analyzeStepP analyzeStepCoreP
  generalize s.oneLiteralOnConflictLevel c = R
  obtain ⟨forced, lvl, t⟩ := R
  dsimp only
  by_cases h1 : forced = true
  · simp only [h1, ↓reduceIte]
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : (lvl == 0) = true
  · simp only [h2, ↓reduceIte]
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : (lvl == 1) = true
  · simp only [h3, ↓reduceIte]
  simp only [h3, Bool.false_eq_true, ↓reduceIte]
  generalize t.deduceFirstUipClause c = D
  obtain ⟨o, u⟩ := D
  cases o <;> rfl

theorem analyzeStep_eqP (s : Solver) (c : CRef) (hm : CorePre s c)
    (h : FinPre (s.analyzeStepCore c hm).2) : s.analyzeStep c hm h = s.analyzeStepP c := by
  unfold analyzeStep
  dsimp only
  rw [finishAnalysis_eqP, analyzeStepP_core, analyzeStepCore_eqP]

/-- The analysis loop with `analyzeStepP`. -/
noncomputable def analyzeLoopP (s : Solver) (conflict : CRef) : Int × Solver :=
  match _h : s.analyzeStepP conflict with
  | (.inl r, s') => (r, s')
  | (.inr c, s') =>
    if _hw : s'.nConflicts ≤ s.nConflicts then (1, { s' with overflowed := true })
    else analyzeLoopP s' c
termination_by 2 ^ 64 - s.nConflicts.toNat
decreasing_by
  simp only [UInt64.le_iff_toNat_le, Nat.not_le] at _hw
  have := UInt64.toNat_lt s'.nConflicts
  omega

theorem analyzeLoop_eqP_aux : ∀ (m : Nat) (s : Solver) (c : CRef)
    (h : ∀ u d, AnaReach s c u d → AnaRoundPre u d),
    2 ^ 64 - s.nConflicts.toNat = m → s.analyzeLoop c s.nConflicts h = s.analyzeLoopP c := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro s c h hm
    rw [analyzeLoop, analyzeLoopP]; dsimp only
    split
    · rename_i r s' he
      conv => rhs; rw [← analyzeStep_eqP s c (h s c (.here s c)).1 ((h s c (.here s c)).2 _), he]
    · rename_i c' s' he
      conv => rhs; rw [← analyzeStep_eqP s c (h s c (.here s c)).1 ((h s c (.here s c)).2 _), he]
      dsimp only
      by_cases hw : s'.nConflicts ≤ s.nConflicts
      · rw [dite_eq_left hw, dite_eq_left hw]
      · rw [dite_eq_right hw, dite_eq_right hw]
        have hlt : s.nConflicts.toNat < s'.nConflicts.toNat := by
          simp only [UInt64.le_iff_toNat_le, Nat.not_le] at hw; exact hw
        exact ih _ (by have := UInt64.toNat_lt s'.nConflicts; omega) s' c' _ rfl

theorem analyzeLoop_eqP (s : Solver) (c : CRef) (h : ∀ u d, AnaReach s c u d → AnaRoundPre u d) :
    s.analyzeLoop c s.nConflicts h = s.analyzeLoopP c := analyzeLoop_eqP_aux _ s c h rfl

/-- `kissat_analyze` with `analyzeLoopP`. -/
noncomputable def analyzeP (s : Solver) (conflict : CRef) : UInt32 × Solver :=
  if s.inconsistent then (20, s) else
  let s := if !s.probing then s.updateAnalysisAverages else s
  let (res, s) := s.analyzeLoopP conflict
  (if res > 0 then 0 else 20, s)

theorem analyze_eqP (s : Solver) (c : CRef) (h : AnaPre s c) : s.analyze c h = s.analyzeP c := by
  unfold analyze analyzeP
  by_cases hi : s.inconsistent = true
  · rw [dite_eq_left hi, ite_eq_left hi]
  · rw [dite_eq_right hi, ite_eq_right hi]
    dsimp only
    rw [analyzeLoop_eqP]
    rfl

/-! ### Lucky (`lucky.c`) -/

/-- `luckyFailedRoot` with `analyzeP`. -/
noncomputable def luckyFailedRootP (s : Solver) : Option UInt32 × Solver :=
  match s.probingPropagateG none true with
  | (s, some d) => (some 20, (s.analyzeP d).2)
  | (s, none) => (none, s)

theorem luckyFailedRoot_eqP (s : Solver) (h : LuckyRootPre s) : s.luckyFailedRoot h = s.luckyFailedRootP := by
  unfold luckyFailedRoot luckyFailedRootP
  conv => rhs; rw [← probingPropagate_eqG s none true h.1]
  split
  · rename_i t d hp
    conv => rhs; rw [hp]
    dsimp only; rw [analyze_eqP]
  · rename_i t hp
    conv => rhs; rw [hp]

/-- `luckyFailed` with `analyzeP`. -/
noncomputable def luckyFailedP (s : Solver) (c : CRef) : Option UInt32 × Solver :=
  (s.analyzeP c).2.luckyFailedRootP

theorem luckyFailed_eqP (s : Solver) (c : CRef) (h : LuckyFailedPre s c) :
    s.luckyFailed c h = s.luckyFailedP c := by
  unfold luckyFailed luckyFailedP
  rw [luckyFailedRoot_eqP, analyze_eqP]

/-- `luckyFlip` with `probingPropagateG`. -/
def luckyFlipP (s : Solver) (first : Lit) : Option UInt32 × Solver :=
  let s := s.backtrackWithoutUpdatingPhases (s.level - 1)
  let s := s.internalAssume (NOT first)
  match s.probingPropagateG none true with
  | (s, none) => (none, s)
  | (s, some _) => (some 0, s.backtrackWithoutUpdatingPhases 0)

theorem luckyFlip_eqP (s : Solver) (first : Lit) (h : FlipPre s first) : s.luckyFlip first h = s.luckyFlipP first := by
  unfold luckyFlip luckyFlipP
  simp only [probingPropagate_eqG]
  rfl

/-- `luckyConflict` with `luckyFailedP`. -/
noncomputable def luckyConflictP (s : Solver) (first : Lit) (c : CRef) : Option UInt32 × Solver :=
  if s.level > 1 then s.luckyFlipP first else s.luckyFailedP c

theorem luckyConflict_eqP (s : Solver) (first : Lit) (c : CRef) (h : LuckyConflictPre s first c) :
    s.luckyConflict first c h = s.luckyConflictP first c := by
  unfold luckyConflict luckyConflictP
  by_cases hl : s.level > 1
  · rw [dite_eq_left hl, ite_eq_left hl, luckyFlip_eqP]
  · rw [dite_eq_right hl, ite_eq_right hl, luckyFailed_eqP]

/-- `luckyStep` with `luckyConflictP`. -/
noncomputable def luckyStepP (s : Solver) (eidx : Nat) (firstPositive : Bool) : Option UInt32 × Solver :=
  let bits := s.importBits.get! eidx
  if bits &&& ImportBits.imported == 0 then (none, s)
  else if bits &&& ImportBits.eliminated != 0 then (none, s)
  else
  let lit := s.importLit.get! eidx
  let idx := IDX lit
  if !s.isActive idx then (none, s)
  else if s.value lit != 0 then (none, s)
  else
  let first := if firstPositive then lit else NOT lit
  let s := s.internalAssume first
  match s.probingPropagateG none true with
  | (s, none) => (none, s)
  | (s, some c) => s.luckyConflictP first c

theorem luckyStep_eqP (s : Solver) (eidx : Nat) (fp : Bool) (h : LuckyStepPre s eidx fp) :
    s.luckyStep eidx fp h = s.luckyStepP eidx fp := by
  unfold luckyStep luckyStepP
  dsimp only
  by_cases h1 : (s.importBits.get! eidx &&& ImportBits.imported == 0) = true
  · rw [dite_eq_left h1, ite_eq_left h1]
  rw [dite_eq_right h1, ite_eq_right h1]
  by_cases h2 : (s.importBits.get! eidx &&& ImportBits.eliminated != 0) = true
  · rw [dite_eq_left h2, ite_eq_left h2]
  rw [dite_eq_right h2, ite_eq_right h2]
  by_cases h3 : (!s.isActive (IDX (s.importLit.get! eidx))) = true
  · rw [dite_eq_left h3, ite_eq_left h3]
  rw [dite_eq_right h3, ite_eq_right h3]
  by_cases h4 : (s.value (s.importLit.get! eidx) != 0) = true
  · rw [dite_eq_left h4, ite_eq_left h4]
  rw [dite_eq_right h4, ite_eq_right h4]
  conv => rhs; rw [← probingPropagate_eqG _ none true (h (by simpa using h1) (by simpa using h2) (by simpa using h3)
    (by simpa using h4)).1]
  split
  · rename_i t hp
    conv => rhs; rw [hp]
  · rename_i t c hp
    conv => rhs; rw [hp]
    dsimp only; rw [luckyConflict_eqP]

/-- The loop of the lucky phases with `luckyStepP`. -/
noncomputable def luckySatLoopP (forward firstPositive : Bool) (n : Nat) (s : Solver) (k : Nat) : UInt32 × Solver :=
  if k < n then
    let eidx := if forward then k else n - 1 - k
    match s.luckyStepP eidx firstPositive with
    | (some r, s) => (r, s)
    | (none, s) => luckySatLoopP forward firstPositive n s (k + 1)
  else (10, s)
termination_by n - k

theorem luckySatLoop_eqP (fw fp : Bool) (n : Nat) (s : Solver) (k : Nat) (h : SatPre fw fp n s k) :
    luckySatLoop fw fp n s k h = luckySatLoopP fw fp n s k := by
  rw [luckySatLoop, luckySatLoopP]
  by_cases hk : k < n
  · rw [dite_eq_left hk, ite_eq_left hk]
    dsimp only
    split
    · rename_i r t he
      conv => rhs; rw [← luckyStep_eqP _ _ _ (h s k (.here s k) hk), he]
    · rename_i t he
      conv => rhs; rw [← luckyStep_eqP _ _ _ (h s k (.here s k) hk), he]
      dsimp only
      rw [luckySatLoop_eqP]
  · rw [dite_eq_right hk, ite_eq_right hk]
termination_by n - k

/-- `luckySatisfiable` with `luckySatLoopP`. -/
noncomputable def luckySatisfiableP (s : Solver) (forward firstPositive : Bool) : UInt32 × Solver :=
  luckySatLoopP forward firstPositive s.importLit.size s 0

theorem luckySatisfiable_eqP (s : Solver) (fw fp : Bool) (h : SatisfiablePre fw fp s) :
    s.luckySatisfiable fw fp h = s.luckySatisfiableP fw fp := by
  unfold luckySatisfiable luckySatisfiableP; rw [luckySatLoop_eqP]

/-- `luckySatPhases` with `luckySatisfiableP`. -/
noncomputable def luckySatPhasesP (s : Solver) : UInt32 × Solver :=
  match s.luckySatisfiableP true false with
  | (0, s) =>
    match s.luckySatisfiableP true true with
    | (0, s) =>
      match s.luckySatisfiableP false false with
      | (0, s) => s.luckySatisfiableP false true
      | r => r
    | r => r
  | r => r

theorem luckySatPhases_eqP (s : Solver) (h : PhasesPre s) : s.luckySatPhases h = s.luckySatPhasesP := by
  unfold luckySatPhases luckySatPhasesP
  split
  · rename_i s1 e1
    have e1P : s.luckySatisfiableP true false = (0, s1) := by rw [← luckySatisfiable_eqP s true false h.1]; exact e1
    simp only [e1P]
    split
    · rename_i s2 e2
      have e2P : s1.luckySatisfiableP true true = (0, s2) := by
        rw [← luckySatisfiable_eqP _ _ _ (h.next e1).1]; exact e2
      simp only [e2P]
      split
      · rename_i s3 e3
        have e3P : s2.luckySatisfiableP false false = (0, s3) := by
          rw [← luckySatisfiable_eqP _ _ _ ((h.next e1).next e2).1]; exact e3
        simp only [e3P]
        rw [luckySatisfiable_eqP]
      · rename_i hr
        rw [luckySatisfiable_eqP] at hr ⊢
        split
        · rename_i t heq; exact absurd heq (hr t)
        · rfl
    · rename_i hr
      rw [luckySatisfiable_eqP] at hr ⊢
      split
      · rename_i t heq; exact absurd heq (hr t)
      · rfl
  · rename_i hr
    rw [luckySatisfiable_eqP] at hr ⊢
    split
    · rename_i t heq; exact absurd heq (hr t)
    · rfl

/-- `luckyAssignLoop` with `probingPropagateG`. -/
def luckyAssignLoopP (positive : Bool) (n : Nat) (s : Solver) (i : Nat) : Solver :=
  if i < n then
    let idx := UInt32.ofNat i
    if !s.isActive idx then luckyAssignLoopP positive n s (i + 1)
    else if s.value (LIT idx) != 0 then luckyAssignLoopP positive n s (i + 1)
    else
      let s := s.internalAssume (if positive then LIT idx else NOT (LIT idx))
      luckyAssignLoopP positive n (s.probingPropagateG none true).1 (i + 1)
  else s
termination_by n - i

theorem luckyAssignLoop_eqP (positive : Bool) (n : Nat) (s : Solver) (i : Nat) (h : AssignPre positive n s i) :
    luckyAssignLoop positive n s i h = luckyAssignLoopP positive n s i := by
  rw [luckyAssignLoop, luckyAssignLoopP]
  by_cases hi : i < n
  · rw [dite_eq_left hi, ite_eq_left hi]
    dsimp only
    by_cases ha : (!s.isActive (UInt32.ofNat i)) = true
    · rw [dite_eq_left ha, ite_eq_left ha, luckyAssignLoop_eqP]
    rw [dite_eq_right ha, ite_eq_right ha]
    by_cases hv : (s.value (LIT (UInt32.ofNat i)) != 0) = true
    · rw [dite_eq_left hv, ite_eq_left hv, luckyAssignLoop_eqP]
    rw [dite_eq_right hv, ite_eq_right hv, luckyAssignLoop_eqP, probingPropagate_eqG]
    rfl
  · rw [dite_eq_right hi, ite_eq_right hi]
termination_by n - i

/-- `luckyAssignAll` with `luckyAssignLoopP`. -/
def luckyAssignAllP (s : Solver) (positive : Bool) : Solver :=
  luckyAssignLoopP positive s.vars.toNat s 0

theorem luckyAssignAll_eqP (s : Solver) (positive : Bool) (h : AssignPre positive s.vars.toNat s 0) :
    s.luckyAssignAll positive h = s.luckyAssignAllP positive := by
  unfold luckyAssignAll luckyAssignAllP; rw [luckyAssignLoop_eqP]

/-- `luckyAssignPhase` with `luckyAssignAllP`. -/
def luckyAssignPhaseP (s : Solver) : UInt32 × Solver :=
  if s.noAllNegativeClauses then (10, s.luckyAssignAllP true)
  else if s.noAllPositiveClauses then (10, s.luckyAssignAllP false)
  else (0, s)

theorem luckyAssignPhase_eqP (s : Solver) (h : AssignPhasePre s) : s.luckyAssignPhase h = s.luckyAssignPhaseP := by
  unfold luckyAssignPhase luckyAssignPhaseP
  by_cases hn : s.noAllNegativeClauses = true
  · rw [dite_eq_left hn, ite_eq_left hn, luckyAssignAll_eqP]
  rw [dite_eq_right hn, ite_eq_right hn]
  by_cases hp : s.noAllPositiveClauses = true
  · rw [dite_eq_left hp, ite_eq_left hp, luckyAssignAll_eqP]
  · rw [dite_eq_right hp, ite_eq_right hp]

/-- `kissat_lucky` with `luckySatPhasesP`. -/
noncomputable def luckyP (s : Solver) : UInt32 × Solver :=
  if s.inconsistent then (0, s)
  else if s.overflowed || s.outOfResources then (0, s)
  else if s.options.lucky == 0 then (0, s)
  else
  let s := { s with probing := true }
  match s.luckyAssignPhaseP with
  | (res, s) =>
    match (if res == 0 then s.luckySatPhasesP else (res, s)) with
    | (res, s) => (res, { s with probing := false })

theorem lucky_eqP (s : Solver) (h : LuckyPre s) : s.lucky h = s.luckyP := by
  unfold lucky luckyP
  by_cases h1 : s.inconsistent = true
  · rw [dite_eq_left h1, ite_eq_left h1]
  rw [dite_eq_right h1, ite_eq_right h1]
  by_cases h2 : (s.overflowed || s.outOfResources) = true
  · rw [dite_eq_left h2, ite_eq_left h2]
  rw [dite_eq_right h2, ite_eq_right h2]
  by_cases h3 : (s.options.lucky == 0) = true
  · rw [dite_eq_left h3, ite_eq_left h3]
  rw [dite_eq_right h3, ite_eq_right h3]
  dsimp only
  simp only [luckyAssignPhase_eqP]
  by_cases hr : (({ s with probing := true } : Solver).luckyAssignPhaseP.1 == 0) = true
  · rw [dite_eq_left hr, ite_eq_left hr, luckySatPhases_eqP]
  · rw [dite_eq_right hr, ite_eq_right hr]

end Solver
end LeanKissat
