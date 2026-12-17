import LeanKissat.Proofs.CallG

/-!
# The callers of the propagation equal their models

For all certificates, the code of `Search/` computes the same as its models in
`Proofs/CallG.lean`; the models of the propagation are those of `Proofs/PropG.lean`.
-/

namespace LeanKissat
namespace Solver

theorem propEither_eqG (x : Solver) (h : PropPre none x) :
    (if x.probing then (x.probingPropagate none true h).1 else (x.searchPropagate h).1) =
      (if x.probing then (x.probingPropagateG none true).1 else x.searchPropagateG.1) := by
  simp only [probingPropagate_eqG, searchPropagate_eqG]

theorem backtrackPropagateAndFlushTrail_eqG (s : Solver) (h : BpftPre s) :
    s.backtrackPropagateAndFlushTrail h = s.backtrackPropagateAndFlushTrailG := by
  unfold backtrackPropagateAndFlushTrail backtrackPropagateAndFlushTrailG
  split
  · simp only [probingPropagate_eqG, searchPropagate_eqG]
  · rfl

theorem flushAndMarkReasonClauses_eqG (s : Solver) (start : Ref) (h : BpftPre s) :
    s.flushAndMarkReasonClauses start h = s.flushAndMarkReasonClausesG start := by
  unfold flushAndMarkReasonClauses flushAndMarkReasonClausesG
  simp only [backtrackPropagateAndFlushTrail_eqG]

theorem resumeSparseMode_eqG (s : Solver) (irr : U32Vec) (h : ResumePre s irr) :
    s.resumeSparseMode irr h = s.resumeSparseModeG irr := by
  unfold resumeSparseMode resumeSparseModeG
  split
  · rfl
  · exact propEither_eqG _ _

theorem walkingPhase_eqG (s : Solver) (h : WalkingPre s) : s.walkingPhase h = s.walkingPhaseG := by
  unfold walkingPhase walkingPhaseG
  simp only [resumeSparseMode_eqG]

theorem walk_eqG {K W : Solver → Prop} (hk : WarmHooks K W) (s : Solver) (hs : s.stable = true)
    (hW : W s) (hP : WalkingPre (if s.options.warmup != 0 then s.warmup hk hs hW else s)) :
    s.walk hk hs hW hP = s.walkG hk hs hW := by
  unfold walk walkG
  simp only [walkingPhase_eqG]

theorem resetPhases_eqG {K W : Solver → Prop} (hk : WarmHooks K W) (s : Solver)
    (hs : s.stable = true) (hW : W s) (hP : WalkingPre (if s.options.warmup != 0 then s.warmup hk hs hW else s)) :
    s.resetPhases hk hs hW hP = s.resetPhasesG hk hs hW := by
  unfold resetPhases resetPhasesG
  simp only [walk_eqG]

theorem resetPhasesG_congr {K W : Solver → Prop} (hk : WarmHooks K W) {s t : Solver} (e : s = t)
    (hs : s.stable = true) (ht : t.stable = true) (hW : W s) (hW' : W t) :
    s.resetPhasesG hk hs hW = t.resetPhasesG hk ht hW' := by
  subst e; rfl

theorem rephase_eqG {I K W : Solver → Prop} (hk : RephaseHooks I K W) (hkG : RephaseHooksG I K W) (s : Solver)
    (hs : s.stable = true) (h : I s) : s.rephase hk hs h = s.rephaseG hkG hs h := by
  unfold rephase rephaseG
  simp only [resetPhases_eqG]
  have e := backtrackPropagateAndFlushTrail_eqG s (hk.bpre s h)
  exact resetPhasesG_congr _ (by rw [e]) _ _ _ _

theorem resumeSparseModeElim_eqG (s : Solver) (h : ResumeElimPre s) :
    s.resumeSparseModeElim h = s.resumeSparseModeElimG := by
  unfold resumeSparseModeElim resumeSparseModeElimG resumeElimState
  split
  · rfl
  · exact propEither_eqG _ _

/-! ### Substitution -/

theorem substituteUnitsLoop_eqG (units : Array Lit) : ∀ (i : Nat) (s : Solver) (h : UnitsPre units i s),
    substituteUnitsLoop units i s h = substituteUnitsLoopG units i s
  | 0, s, h => rfl
  | i + 1, s, h => by
    rw [substituteUnitsLoop, substituteUnitsLoopG]
    by_cases hc : s.inconsistent = true
    · rw [dite_eq_left_of_eq_true (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]
    · rw [dite_eq_right_of_eq_false (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]
      dsimp only
      by_cases hp : vPos (s.value units[i]!) = true
      · rw [dite_eq_left_of_eq_true (eq_true hp), ite_eq_left_of_eq_true _ _ (eq_true hp)]
        exact substituteUnitsLoop_eqG units i s _
      · rw [dite_eq_right_of_eq_false (eq_false hp), ite_eq_right_of_eq_false _ _ (eq_false hp)]
        by_cases hn : vNeg (s.value units[i]!) = true
        · rw [dite_eq_left_of_eq_true (eq_true hn), ite_eq_left_of_eq_true _ _ (eq_true hn)]
        · rw [dite_eq_right_of_eq_false (eq_false hn), ite_eq_right_of_eq_false _ _ (eq_false hn)]
          rw [substituteUnitsLoop_eqG units i, probingPropagate_eqG]

theorem substituteUnits_eqG (s : Solver) (units : Array Lit) (h : UnitsPre units units.size s) :
    s.substituteUnits units h = s.substituteUnitsG units :=
  substituteUnitsLoop_eqG units units.size s h

theorem determineRepresentatives_eqG (s : Solver) (h : DRPre s) :
    s.determineRepresentatives h = s.determineRepresentativesG := by
  unfold determineRepresentatives determineRepresentativesG
  simp only [drSearchG_eq s h.1, substituteUnits_eqG]

theorem substituteBinaries_eqG (s : Solver) (repr : Array UInt32) (h : SBPre s repr) :
    s.substituteBinaries repr h = s.substituteBinariesG repr := by
  unfold substituteBinaries substituteBinariesG
  simp only [substituteUnits_eqG, dite_eq_ite]

theorem substituteClauses_eqG (s : Solver) (repr : Array UInt32) (h : SCPre s repr) :
    s.substituteClauses repr h = s.substituteClausesG repr := by
  unfold substituteClauses substituteClausesG
  simp only [substituteUnits_eqG, dite_eq_ite]

theorem substituteRound_eqG (s : Solver) (h : RoundPre s) : s.substituteRound h = s.substituteRoundG := by
  unfold substituteRound substituteRoundG
  simp only [determineRepresentatives_eqG, substituteBinaries_eqG, substituteClauses_eqG]

theorem substituteRoundsLoop_eqG {Ks Kr Ke : Solver → Prop} (hk : SubstHooks Ks Kr Ke) (complete : Bool)
    (round maxRounds : Nat) (s : Solver) (h : Kr s ∧ (¬ round ≤ maxRounds → Ke s)) :
    substituteRoundsLoop hk complete round maxRounds s h = substituteRoundsLoopG complete round maxRounds s := by
  rw [substituteRoundsLoop, substituteRoundsLoopG]
  by_cases hr : round ≤ maxRounds
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hr), ite_eq_left_of_eq_true _ _ (eq_true hr)]
    have ih := fun t ht => substituteRoundsLoop_eqG hk complete (round + 1) maxRounds t ht
    simp only [substituteRound_eqG, ih, dite_eq_ite]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hr), ite_eq_right_of_eq_false _ _ (eq_false hr)]
termination_by maxRounds + 1 - round

theorem substituteRounds_eqG {Ks Kr Ke : Solver → Prop} (hk : SubstHooks Ks Kr Ke) (s : Solver) (complete : Bool)
    (h : Kr s ∧ (¬ 1 ≤ s.options.substituterounds → Ke s)) :
    s.substituteRounds hk complete h = s.substituteRoundsG complete := by
  unfold substituteRounds substituteRoundsG substPropState
  simp only [substituteRoundsLoop_eqG, probingPropagate_eqG, dite_eq_ite]

theorem substitute_eqG {Ks Kr Ke : Solver → Prop} (hk : SubstHooks Ks Kr Ke) (complete : Bool) (s : Solver)
    (h : Ks s) : substitute hk complete s h = substituteG complete s := by
  unfold substitute substituteG
  simp only [substituteRounds_eqG, dite_eq_ite]

/-! ### Vivification -/

theorem vivifyLearnUnit_eqG (s : Solver) (c : Ref) (h : LearnUnitPre s c) :
    s.vivifyLearnUnit c h = s.vivifyLearnUnitG c := by
  unfold vivifyLearnUnit vivifyLearnUnitG
  exact congrArg Prod.fst (probingPropagate_eqG _ _ _ _)

theorem vivifyLearn_eqG (s : Solver) (c : Ref) (implied : Lit) (h : s.clause.size = 1 → LearnUnitPre s c) :
    s.vivifyLearn c implied h = s.vivifyLearnG c implied := by
  unfold vivifyLearn vivifyLearnG
  simp only [vivifyLearnUnit_eqG, dite_eq_ite]

theorem vivifyAssumeLoop_eqG (cand : Ref) (sorted : Array Lit) (i : Nat) (level : UInt32) (s : Solver)
    (h : AssumePre cand sorted i level s) :
    vivifyAssumeLoop cand sorted i level s h = vivifyAssumeLoopG cand sorted i level s := by
  rw [vivifyAssumeLoop, vivifyAssumeLoopG]
  by_cases hi : i < sorted.size
  · rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hi)]
    dsimp only
    by_cases hr : (level < s.level && s.frameDecisionAt (level + 1) == NOT sorted[i]) = true
    · rw [dite_eq_left_of_eq_true (eq_true hr), ite_eq_left_of_eq_true _ _ (eq_true hr)]
      exact vivifyAssumeLoop_eqG cand sorted (i + 1) (level + 1) _ _
    · rw [dite_eq_right_of_eq_false (eq_false hr), ite_eq_right_of_eq_false _ _ (eq_false hr)]
      by_cases hn : vNeg ((assumeBt s level).value sorted[i]) = true
      · rw [dite_eq_left_of_eq_true (eq_true hn), ite_eq_left_of_eq_true _ _ (eq_true hn)]
        exact vivifyAssumeLoop_eqG cand sorted (i + 1) (level + 1) _ _
      · rw [dite_eq_right_of_eq_false (eq_false hn), ite_eq_right_of_eq_false _ _ (eq_false hn)]
        by_cases hp : vPos ((assumeBt s level).value sorted[i]) = true
        · rw [dite_eq_left_of_eq_true (eq_true hp), ite_eq_left_of_eq_true _ _ (eq_true hp)]
        · rw [dite_eq_right_of_eq_false (eq_false hp), ite_eq_right_of_eq_false _ _ (eq_false hp)]
          have ih := fun t ht => vivifyAssumeLoop_eqG cand sorted (i + 1) (level + 1) t ht
          simp only [ih]
          split
          · rename_i c hc
            rw [probingPropagate_eqG] at hc
            rw [probingPropagate_eqG]
            generalize (if level < s.level then s.backtrackWithoutUpdatingPhases (level + 1 - 1) else s) = Y at hc ⊢
            split
            · rename_i cf heq; rw [heq] at hc; cases hc; rfl
            · rename_i heq; rw [heq] at hc; cases hc
          · rename_i hc
            rw [probingPropagate_eqG] at hc
            rw [probingPropagate_eqG]
            generalize (if level < s.level then s.backtrackWithoutUpdatingPhases (level + 1 - 1) else s) = Y at hc ⊢
            rw [hc]
            exact dite_eq_ite
  · rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_right_of_eq_false (eq_false hi)]
termination_by sorted.size - i

theorem vivifyInstantiate_eqG (s : Solver) (cand : Ref) (sorted : Array Lit) (h : InstPre s cand sorted) :
    s.vivifyInstantiate cand sorted h = s.vivifyInstantiateG cand sorted := by
  unfold vivifyInstantiate vivifyInstantiateG
  dsimp only
  rw [probingPropagate_eqG]
  rfl

theorem vivifyOutcome_eqG (s : Solver) (cand : Ref) (sorted : Array Lit) (implied : Lit) (conflict : Option CRef)
    (subsuming : Option CRef) (redundant : Bool) (h : OutPre s cand sorted implied conflict subsuming) :
    s.vivifyOutcome cand sorted implied conflict subsuming redundant h =
      s.vivifyOutcomeG cand sorted implied conflict subsuming redundant := by
  unfold vivifyOutcome vivifyOutcomeG
  cases subsuming with
  | some sub => rfl
  | none =>
    dsimp only
    split
    · rw [vivifyLearn_eqG]
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · rw [vivifyInstantiate_eqG]

theorem vivifyDeduce_eqG (s : Solver) (cand : Ref) (conflict : Option CRef) (implied : Lit)
    (h : VDPre s cand conflict implied) :
    s.vivifyDeduce cand conflict implied h = s.vivifyDeduceG cand conflict implied := by
  unfold vivifyDeduceG
  rw [dite_eq_left h]

theorem vivifyClauseEnd_eqG (s : Solver) (cand : Ref) (sorted : Array Lit) (implied : Lit) (conflict : Option CRef)
    (levelAfter : UInt32) (subsuming : Option CRef) (redundant : Bool)
    (h : OutPre (s.vivifyUnmarkSorted sorted) cand sorted implied conflict subsuming) :
    vivifyClauseEnd s cand sorted implied conflict levelAfter subsuming redundant h =
      let s := s.vivifyUnmarkSorted sorted
      let (s, res, conflict) := s.vivifyOutcomeG cand sorted implied conflict subsuming redundant
      let s := s.resetVivifyAnalyzed
      let s := if conflict.isSome && s.level == levelAfter then
        s.backtrackWithoutUpdatingPhases (s.level - 1) else s
      let s := s.reestablishWatchInvariant cand
      let s := if res then INC! s vivified else s
      (s, res) := by
  unfold vivifyClauseEnd
  dsimp only
  rw [vivifyOutcome_eqG]

theorem vivifySortStackByCounts_eqG (counts : Array UInt32) (hc : CountsLt counts) (lits : Array Lit)
    (h : ∀ x ∈ lits, x.toNat < 2 ^ 31) :
    vivifySortStackByCounts counts hc lits h =
      Sorting.sortArrayG (moreOccurrences counts) (moreOccurrences_irrefl counts) lits :=
  Sorting.sortArrayOn_eqG ..

theorem vivifyClause_eqG {Kc : Ref → Solver → Prop} (hk : ClauseHooks Kc) (s : Solver) (counts : Array UInt32)
    (hcnt : CountsLt counts) (cand : Ref) (h : Kc cand s) :
    s.vivifyClause hk counts hcnt cand h = s.vivifyClauseG counts cand := by
  unfold vivifyClause vivifyClauseG
  dsimp only
  split
  · rename_i hr; rw [hr]
  · rename_i sorted hr
    conv => rhs; rw [hr]
    dsimp only
    by_cases h2 : (sorted.size == 2) = true
    · rw [dite_eq_left_of_eq_true (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true h2)]
    · rw [dite_eq_right_of_eq_false (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h2)]
      conv => rhs; rw [← vivifySortStackByCounts_eqG counts hcnt sorted (hk.lits s cand sorted h hr)]
      rw [← vivifyAssumeLoop_eqG _ _ _ _ _
          (hk.start s counts hcnt cand sorted (hk.lits s cand sorted h hr) h hr (by simpa using h2)),
        ← vivifyDeduce_eqG _ _ _ _
          (hk.deduce s counts hcnt cand sorted (hk.lits s cand sorted h hr) h hr (by simpa using h2)),
        vivifyClauseEnd_eqG]

theorem vivifyRoundLoop_eqG {Kl : Array Ref → Solver → Prop} {Kc : Ref → Solver → Prop} {hc : ClauseHooks Kc}
    (hl : RoundLoopHooks Kl hc) (limit : UInt64) (counts : Array UInt32) (hcnt : CountsLt counts)
    (schedule : Array Ref) (tried vivified : Nat) (s : Solver) (h : Kl schedule s) :
    vivifyRoundLoop hl limit counts hcnt schedule tried vivified s h =
      vivifyRoundLoopG limit counts schedule tried vivified s := by
  rw [vivifyRoundLoop, vivifyRoundLoopG]
  by_cases h0 : schedule.size = 0
  · rw [dite_eq_left_of_eq_true (eq_true h0), dite_eq_left_of_eq_true (eq_true h0)]
  · rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h0)]
    by_cases ht : s.stats.probing_ticks > limit
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ht), ite_eq_left_of_eq_true _ _ (eq_true ht)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ht), ite_eq_right_of_eq_false _ _ (eq_false ht)]
      by_cases hf : s.terminationFlagged = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hf), ite_eq_left_of_eq_true _ _ (eq_true hf)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hf), ite_eq_right_of_eq_false _ _ (eq_false hf)]
        have ih := fun t ht => vivifyRoundLoop_eqG hl limit counts hcnt schedule.pop (tried + 1) t ht
        simp only [ih, dite_eq_ite]
        rw [vivifyClause_eqG]
termination_by schedule.size
decreasing_by all_goals (simp [Array.size_pop]; omega)

theorem sortClauseByCounts_eqG (a : Arena) (counts : Array UInt32) (c : Ref) (h : SortClausePre a counts c) :
    sortClauseByCounts a counts c h = sortClauseByCountsG a counts c := by
  unfold sortClauseByCounts sortClauseByCountsG
  simp only [Sorting.sortU32Range_eqG]

theorem sortScheduledCandidateLiterals_eqG (counts : Array UInt32) (sch : Array Ref) :
    ∀ n (a : Arena) (i : Nat) (h : SortFoldPre counts a (sch.toList.drop i)), sch.size - i = n →
      sortScheduledCandidateLiterals counts sch a i h =
        (sch.toList.drop i).foldl (fun a c => sortClauseByCountsG a counts c) a := by
  intro n
  induction n with
  | zero =>
    intro a i h hn
    rw [sortScheduledCandidateLiterals, dite_eq_right_of_eq_false (eq_false (by omega)),
      List.drop_of_length_le (by simp; omega)]
    rfl
  | succ n ih =>
    intro a i h hn
    have hi : i < sch.size := by omega
    rw [sortScheduledCandidateLiterals, dite_eq_left_of_eq_true (eq_true hi)]
    rw [ih _ _ _ (by omega), sortClauseByCounts_eqG]
    conv => rhs; rw [List.drop_eq_getElem_cons (by simpa using hi)]
    simp only [List.foldl_cons, Array.getElem_toList]

theorem sortScheduledCandidateLiterals_eq0 (counts : Array UInt32) (sch : Array Ref) (a : Arena)
    (h : SortFoldPre counts a (sch.toList.drop 0)) :
    sortScheduledCandidateLiterals counts sch a 0 h = sch.foldl (fun a c => sortClauseByCountsG a counts c) a := by
  rw [sortScheduledCandidateLiterals_eqG counts sch (sch.size - 0) a 0 h rfl, List.drop_zero, Array.foldl_toList]

theorem sortVivificationCandidates_eqG (s : Solver) (v : Vivifier)
    (h : SortFoldPre v.counts s.arena v.schedule.toList) :
    s.sortVivificationCandidates v h = s.sortVivificationCandidatesG v := by
  unfold sortVivificationCandidates sortVivificationCandidatesG
  simp only [sortScheduledCandidateLiterals_eq0]

theorem roundSetup_eqG (s : Solver) (v : Vivifier) (h : SetupPre s v) : s.roundSetup v h = s.roundSetupG v := by
  unfold roundSetup roundSetupG
  split
  next s1 v1 hr =>
    simp only [hr, sortVivificationCandidates_eqG]

theorem vivifyRoundG_setup (s : Solver) (v : Vivifier) (limit : UInt64) :
    s.vivifyRoundG v limit =
      if v.tier != 0 && s.stats.clauses_redundant == 0 then (s, v) else
      let r := vivifyRoundLoopG limit (roundSetupG s v).2.counts (roundSetupG s v).2.schedule 0 0 (roundSetupG s v).1
      (if r.1.level != 0 then r.1.backtrackWithoutUpdatingPhases 0 else r.1,
        { (roundSetupG s v).2 with schedule := r.2.1, tried := r.2.2.1, vivified := r.2.2.2 }) := by
  unfold vivifyRoundG roundSetupG
  rfl

theorem vivifyRound_eqG {Kl : Array Ref → Solver → Prop} {Kc : Ref → Solver → Prop} {hc : ClauseHooks Kc}
    (hl : RoundLoopHooks Kl hc) (s : Solver) (v : Vivifier) (limit : UInt64) (h : RoundSetupPre Kl s v) :
    s.vivifyRound hl v limit h = s.vivifyRoundG v limit := by
  rw [vivifyRoundG_setup]
  unfold vivifyRound
  by_cases hb : (v.tier != 0 && s.stats.clauses_redundant == 0) = true
  · rw [dite_eq_left_of_eq_true (eq_true hb), ite_eq_left_of_eq_true _ _ (eq_true hb)]
  · rw [dite_eq_right_of_eq_false (eq_false hb), ite_eq_right_of_eq_false _ _ (eq_false hb)]
    dsimp only
    rw [vivifyRoundLoop_eqG]
    simp only [roundSetup_eqG]

theorem vivifyBudgetRound_eqG {Kv : Solver → Prop} {Kl : Array Ref → Solver → Prop} {Kc : Ref → Solver → Prop}
    (hk : VivHooks Kv Kl Kc) (s : Solver) (v : Vivifier) (limit total : UInt64) (sum b : Float) (run : Bool)
    (v' : Vivifier) (hv : CountsLt v'.counts) (h : run = true → Kv s ∧ s.inconsistent = false) :
    s.vivifyBudgetRound hk v limit total sum b run v' hv h = s.vivifyBudgetRoundG v limit total sum b run v' := by
  unfold vivifyBudgetRound vivifyBudgetRoundG
  simp only [vivifyRound_eqG, dite_eq_ite]

theorem vivifyRoundsIrr_eqG {Kv : Solver → Prop} {Kl : Array Ref → Solver → Prop} {Kc : Ref → Solver → Prop}
    (hk : VivHooks Kv Kl Kc) (r : Solver × Vivifier × UInt64) (total : UInt64) (sum irrBudget : Float)
    (h : Kv r.1) : vivifyRoundsIrr hk r total sum irrBudget h = vivifyRoundsIrrG r total sum irrBudget := by
  unfold vivifyRoundsIrr vivifyRoundsIrrG
  simp only [vivifyBudgetRound_eqG, dite_eq_ite]

theorem vivifyRounds3_eqG {Kv : Solver → Prop} {Kl : Array Ref → Solver → Prop} {Kc : Ref → Solver → Prop}
    (hk : VivHooks Kv Kl Kc) (r : Solver × Vivifier × UInt64) (total : UInt64) (sum tier3Budget irrBudget : Float)
    (h : Kv r.1) :
    vivifyRounds3 hk r total sum tier3Budget irrBudget h = vivifyRounds3G r total sum tier3Budget irrBudget := by
  unfold vivifyRounds3 vivifyRounds3G
  simp only [vivifyRoundsIrr_eqG, vivifyBudgetRound_eqG]

theorem vivifyRounds2_eqG {Kv : Solver → Prop} {Kl : Array Ref → Solver → Prop} {Kc : Ref → Solver → Prop}
    (hk : VivHooks Kv Kl Kc) (r : Solver × Vivifier × UInt64) (total : UInt64)
    (sum tier2Budget tier3Budget irrBudget : Float) (h : Kv r.1) :
    vivifyRounds2 hk r total sum tier2Budget tier3Budget irrBudget h =
      vivifyRounds2G r total sum tier2Budget tier3Budget irrBudget := by
  unfold vivifyRounds2 vivifyRounds2G
  simp only [vivifyRounds3_eqG, vivifyBudgetRound_eqG]

theorem vivifyRounds_eqG {Kv : Solver → Prop} {Kl : Array Ref → Solver → Prop} {Kc : Ref → Solver → Prop}
    (hk : VivHooks Kv Kl Kc) (s : Solver) (total limit : UInt64)
    (sum tier1Budget tier2Budget tier3Budget irrBudget : Float)
    (h : Kv s ∧ s.inconsistent = false) :
    s.vivifyRounds hk total limit sum tier1Budget tier2Budget tier3Budget irrBudget h =
      s.vivifyRoundsG total limit sum tier1Budget tier2Budget tier3Budget irrBudget := by
  unfold vivifyRounds vivifyRoundsG initVivifier
  simp only [vivifyRounds2_eqG, vivifyBudgetRound_eqG]

theorem vivify_eqG {Kv : Solver → Prop} {Kl : Array Ref → Solver → Prop} {Kc : Ref → Solver → Prop}
    (hk : VivHooks Kv Kl Kc) (s : Solver) (h : Kv s) : s.vivify hk h = s.vivifyG := by
  unfold vivify vivifyG
  simp only [vivifyRounds_eqG, dite_eq_ite]

/-! ### Probing -/

theorem backboneRoundEnd_eqG (previous : Nat) (r : BBRound) (h : BBEndPre previous r) :
    backboneRoundEnd previous r h = backboneRoundEndG previous r := by
  unfold backboneRoundEnd backboneRoundEndG
  by_cases hc : (r.inconsistent == INVALID_LIT && Decidable.decide (previous < r.failed)) = true
  · rw [dite_eq_left_of_eq_true (eq_true hc)]
    dsimp only
    rw [probingPropagate_eqG]
    unfold bbFlush bbEndBt
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
  · rw [dite_eq_right_of_eq_false (eq_false hc)]
    unfold bbFlush bbEndBt
    dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]

theorem backboneRounds_eqG {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooks K) (hKG : BBHooksG K)
    (ticksLimit : UInt64) (roundLimit : Nat) (round : Nat) (cands : Array Lit) (failed : Nat) (units : Array Lit)
    (s : Solver) (h : K s cands failed units) (cands' : Array Lit) (s' : Solver) (h' : K s' cands' failed units)
    (ec : cands = cands') (es : s = s') :
    backboneRounds hK ticksLimit roundLimit round cands failed units s h =
      backboneRoundsG hKG ticksLimit roundLimit round cands' failed units s' h' := by
  subst ec es
  rw [backboneRounds, backboneRoundsG]
  by_cases h1 : round ≥ roundLimit
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h1)]
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h1)]
  by_cases h2 : s.stats.backbone_ticks > ticksLimit
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true h2)]
  rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h2)]
  by_cases h3 : s.terminationFlagged = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h3), ite_eq_left_of_eq_true _ _ (eq_true h3)]
  rw [ite_eq_right_of_eq_false _ _ (eq_false h3), ite_eq_right_of_eq_false _ _ (eq_false h3)]
  dsimp only
  have ee := backboneRoundEnd_eqG failed (backboneCandLoop cands ticksLimit 0 #[] failed units s (hK.bin h) (hK.ana h))
    (hK.endPre s cands failed units ticksLimit (hK.bin h) h)
  by_cases hs : (backboneRoundEnd failed (backboneCandLoop cands ticksLimit 0 #[] failed units s (hK.bin h) (hK.ana h))
    (hK.endPre s cands failed units ticksLimit (hK.bin h) h)).2.2 = true
  · have hsG := ee ▸ hs
    rw [dite_eq_left_of_eq_true (eq_true hs), dite_eq_left_of_eq_true (eq_true hsG), ee]
  have hsG := ee ▸ hs
  rw [dite_eq_right_of_eq_false (eq_false hs), dite_eq_right_of_eq_false (eq_false hsG)]
  by_cases hi : ((backboneCandLoop cands ticksLimit 0 #[] failed units s (hK.bin h) (hK.ana h)).inconsistent
    != INVALID_LIT) = true
  · rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hi), ee]
  rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_right_of_eq_false (eq_false hi)]
  by_cases he : (backboneRoundEnd failed (backboneCandLoop cands ticksLimit 0 #[] failed units s (hK.bin h) (hK.ana h))
    (hK.endPre s cands failed units ticksLimit (hK.bin h) h)).2.1.isEmpty = true
  · have heG := ee ▸ he
    rw [ite_eq_left_of_eq_true _ _ (eq_true he), ite_eq_left_of_eq_true _ _ (eq_true heG), ee]
  have heG := ee ▸ he
  rw [ite_eq_right_of_eq_false _ _ (eq_false he), ite_eq_right_of_eq_false _ _ (eq_false heG)]
  exact backboneRounds_eqG hK hKG ticksLimit roundLimit (round + 1) _ _ _ _ _ _ _ _
    (congrArg (fun e => e.2.1) ee) (congrArg (fun e => e.1) ee)
termination_by roundLimit - round

theorem computeBackbone_eqG {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooks K) (hKG : BBHooksG K)
    (s : Solver) (h : BBStart K s) : computeBackbone hK s h = computeBackboneG hKG s h := by
  unfold computeBackbone computeBackboneG
  dsimp (config := { etaStruct := .none }) only
  rw [← backboneRounds_eqG hK hKG _ _ 0 _ 0 #[] s h _ s h rfl rfl]
  split
  rename_i t rest inc heq
  conv => rhs; rw [heq]
  dsimp only
  by_cases hc : (inc != INVALID_LIT && !t.inconsistent) = true
  · rw [dite_eq_left_of_eq_true (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc), probingPropagate_eqG]
  · rw [dite_eq_right_of_eq_false (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]

theorem binaryClausesBackbone_eqG {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooks K)
    (hKG : BBHooksG K) (s : Solver) (h : s.inconsistent = false → BBStart K (INC! s backbone_computations)) :
    binaryClausesBackbone hK s h = binaryClausesBackboneG hKG s h := by
  unfold binaryClausesBackbone binaryClausesBackboneG
  simp only [computeBackbone_eqG hK hKG]

theorem bbStep_eqG {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooks K) (hKG : BBHooksG K)
    (s : Solver) (h : BBPre K s) :
    bbStep hK s h = bbStepG hKG s h := by
  unfold bbStep bbStepG
  simp only [binaryClausesBackbone_eqG hK hKG]

theorem transitiveReduce_eqG (s : Solver) (src : Lit) (limit : UInt64) (h : BinOK s) (h2 : TRPre s src limit h) :
    s.transitiveReduce src limit h h2 = s.transitiveReduceG src limit h := by
  unfold transitiveReduce transitiveReduceG
  dsimp only
  by_cases hf : (trLoop s src limit h).failed = true
  · have hf2 := hf
    unfold trLoop at hf2
    rw [dite_eq_left_of_eq_true (eq_true hf), probingPropagate_eqG]
    unfold trLoop trDrop
    rw [ite_eq_left_of_eq_true _ _ (eq_true hf2)]
  · have hf2 := hf
    unfold trLoop at hf2
    rw [dite_eq_right_of_eq_false (eq_false hf)]
    unfold trLoop trDrop
    rw [ite_eq_right_of_eq_false _ _ (eq_false hf2)]

theorem transitiveSign_eqG {K : Solver → Prop} {KS : UInt32 → Solver → Prop} (hT : TRHooks K KS)
    (hTG : TRHooksG K KS) (limit : UInt64) (idx : UInt32) (sign : Nat) (s : Solver) (h : KS idx s)
    (s' : Solver) (h' : KS idx s') (es : s = s') :
    transitiveProbeLoop.transitiveSign hT limit idx sign s h =
      transitiveProbeLoopG.transitiveSign hTG limit idx sign s' h' := by
  subst es
  rw [transitiveProbeLoop.transitiveSign, transitiveProbeLoopG.transitiveSign]
  by_cases hs : sign < 2
  · rw [dite_eq_left_of_eq_true (eq_true hs), dite_eq_left_of_eq_true (eq_true hs)]
    dsimp only
    by_cases hv : (s.value (2 * idx + UInt32.ofNat sign) != 0) = true
    · rw [dite_eq_left_of_eq_true (eq_true hv), dite_eq_left_of_eq_true (eq_true hv)]
      exact transitiveSign_eqG hT hTG limit idx (sign + 1) s h s h rfl
    · rw [dite_eq_right_of_eq_false (eq_false hv), dite_eq_right_of_eq_false (eq_false hv)]
      have ee := transitiveReduce_eqG s (2 * idx + UInt32.ofNat sign) limit (hT.bin idx s h)
        (hT.pre idx sign s limit (hT.bin idx s h) h hs (by simpa using hv))
      by_cases hc : ((s.transitiveReduce (2 * idx + UInt32.ofNat sign) limit (hT.bin idx s h)
          (hT.pre idx sign s limit (hT.bin idx s h) h hs (by simpa using hv))).1.inconsistent ||
          (s.transitiveReduce (2 * idx + UInt32.ofNat sign) limit (hT.bin idx s h)
          (hT.pre idx sign s limit (hT.bin idx s h) h hs (by simpa using hv))).1.stats.transitive_ticks > limit ||
          (s.transitiveReduce (2 * idx + UInt32.ofNat sign) limit (hT.bin idx s h)
          (hT.pre idx sign s limit (hT.bin idx s h) h hs (by simpa using hv))).1.terminationFlagged) = true
      · have hcG := ee ▸ hc
        rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true hcG), ee]
      · have hcG := ee ▸ hc
        rw [dite_eq_right_of_eq_false (eq_false hc), dite_eq_right_of_eq_false (eq_false hcG)]
        exact transitiveSign_eqG hT hTG limit idx (sign + 1) _ _ _ _ (congrArg (fun e => e.1) ee)
  · rw [dite_eq_right_of_eq_false (eq_false hs), dite_eq_right_of_eq_false (eq_false hs)]
termination_by 2 - sign

theorem transitiveProbeLoop_eqG' {K : Solver → Prop} {KS : UInt32 → Solver → Prop} (hT : TRHooks K KS)
    (hTG : TRHooksG K KS) (limit : UInt64) (probes : Array UInt32) (s : Solver) (h : K s) (s' : Solver)
    (h' : K s') (es : s = s') :
    transitiveProbeLoop hT limit probes s h = transitiveProbeLoopG hTG limit probes s' h' := by
  subst es
  rw [transitiveProbeLoop, transitiveProbeLoopG]
  by_cases hp : probes.size = 0
  · rw [dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hp)]
  rw [dite_eq_right_of_eq_false (eq_false hp), dite_eq_right_of_eq_false (eq_false hp)]
  dsimp only
  by_cases ha : (!(s.setVarFlag probes.back! VarFlags.transitive false).isActive probes.back!) = true
  · rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true ha)]
    exact transitiveProbeLoop_eqG' hT hTG limit probes.pop _ _ _ _ rfl
  rw [dite_eq_right_of_eq_false (eq_false ha), dite_eq_right_of_eq_false (eq_false ha)]
  have ee := transitiveSign_eqG hT hTG limit probes.back! 0 (s.setVarFlag probes.back! VarFlags.transitive false)
    (hT.start _ probes.back! (hT.flag _ probes.back! h) (by simpa using ha))
    (s.setVarFlag probes.back! VarFlags.transitive false)
    (hTG.start _ probes.back! (hTG.flag _ probes.back! h) (by simpa using ha)) rfl
  by_cases hr : (transitiveProbeLoop.transitiveSign hT limit probes.back! 0
      (s.setVarFlag probes.back! VarFlags.transitive false)
      (hT.start _ probes.back! (hT.flag _ probes.back! h) (by simpa using ha))).2 = true
  · have hrG := ee ▸ hr
    rw [dite_eq_left_of_eq_true (eq_true hr), dite_eq_left_of_eq_true (eq_true hrG), ee]
  · have hrG := ee ▸ hr
    rw [dite_eq_right_of_eq_false (eq_false hr), dite_eq_right_of_eq_false (eq_false hrG)]
    exact transitiveProbeLoop_eqG' hT hTG limit probes.pop _ _ _ _ (congrArg (fun e => e.1) ee)
termination_by probes.size
decreasing_by all_goals (simp [Array.size_pop]; omega)

theorem transitiveProbeLoop_eqG {K : Solver → Prop} {KS : UInt32 → Solver → Prop} (hT : TRHooks K KS)
    (hTG : TRHooksG K KS) (limit : UInt64) (probes : Array UInt32) (s : Solver) (h : K s) :
    transitiveProbeLoop hT limit probes s h = transitiveProbeLoopG hTG limit probes s h :=
  transitiveProbeLoop_eqG' hT hTG limit probes s h s h rfl

theorem transitiveReduction_eqG {K : Solver → Prop} {KS : UInt32 → Solver → Prop} (hT : TRHooks K KS)
    (hTG : TRHooksG K KS) (s : Solver) (h : s.inconsistent = false → K s.prioritizeBinaries) :
    transitiveReduction hT s h = transitiveReductionG hTG s h := by
  unfold transitiveReduction transitiveReductionG
  simp only [transitiveProbeLoop_eqG hT hTG]

theorem trStep_eqG {K : Solver → Prop} {KS : UInt32 → Solver → Prop} (hT : TRHooks K KS)
    (hTG : TRHooksG K KS) (s : Solver) (h : s.outOfResources = false → s.inconsistent = false → K s.prioritizeBinaries) :
    trStep hT s h = trStepG hTG s h := by
  unfold trStep trStepG
  simp only [transitiveReduction_eqG hT hTG]

theorem bpftStep_eqG (s : Solver) (h : s.outOfResources = false → BpftPre s) :
    bpftStep s h = unlessOOR backtrackPropagateAndFlushTrailG s := by
  unfold bpftStep unlessOOR
  simp only [backtrackPropagateAndFlushTrail_eqG, dite_eq_ite]

theorem substStep_eqG {Ks Kr Ke : Solver → Prop} (hk : SubstHooks Ks Kr Ke) (complete : Bool) (s : Solver)
    (h : s.outOfResources = false → Ks s) : substStep hk complete s h = unlessOOR (substituteG complete) s := by
  unfold substStep unlessOOR
  simp only [substitute_eqG, dite_eq_ite]

theorem vivStep_eqG {Kv : Solver → Prop} {Kl : Array Ref → Solver → Prop} {Kc : Ref → Solver → Prop}
    (hk : VivHooks Kv Kl Kc) (s : Solver) (h : s.outOfResources = false → Kv s) :
    vivStep hk s h = unlessOOR vivifyG s := by
  unfold vivStep unlessOOR
  simp only [vivify_eqG, dite_eq_ite]

variable {J0 J : Solver → Prop} {Kb : Solver → Array Lit → Nat → Array Lit → Prop} {Kt : Solver → Prop}
  {KSt : UInt32 → Solver → Prop} {Ks Kr Ke Kv : Solver → Prop} {Kl : Array Ref → Solver → Prop}
  {Kc : Ref → Solver → Prop}

theorem probeRound_eqG (H : ProbeHooks J0 J Kb Kt KSt Ks Kr Ke Kv Kl Kc) (HG : ProbeHooksG J0 J Kb Kt KSt)
    (s : Solver) (h : J0 s) : probeRound H s h = probeRoundG HG s h := by
  unfold probeRound probeRoundG
  simp only [bpftStep_eqG, substStep_eqG, vivStep_eqG, bbStep_eqG H.hbb HG.hbb, trStep_eqG H.htr HG.htr]

theorem probeRounds_eqG (H : ProbeHooks J0 J Kb Kt KSt Ks Kr Ke Kv Kl Kc) (HG : ProbeHooksG J0 J Kb Kt KSt)
    (s : Solver) (h : J0 s) (round maxRounds : Nat) :
    probeRounds H s h round maxRounds = probeRoundsG HG s h round maxRounds := by
  rw [probeRounds, probeRoundsG]
  by_cases hr : round < maxRounds
  · have ih := fun t ht => probeRounds_eqG H HG t ht (round + 1) maxRounds
    simp only [hr, ite_true, probeRound_eqG H HG, ih]
  · simp only [hr, ite_false]
termination_by maxRounds - round

theorem probe_eqG (H : ProbeHooks J0 J Kb Kt KSt Ks Kr Ke Kv Kl Kc) (HG : ProbeHooksG J0 J Kb Kt KSt)
    (s : Solver) (h : J0 s.probeStart) : probe H s h = probeG HG s h := by
  unfold probe probeG
  rw [probeRounds_eqG H HG]

end Solver
end LeanKissat
