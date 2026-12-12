import LeanKissat.Exec.FrameReduce

/-!
# The scheduling fields along `substitute` (`SKey` frames)
-/

namespace LeanKissat
namespace Solver

/-! ### Shared helpers -/

theorem markEliminatedVariable_sk (s : Solver) (idx : UInt32) :
    SKey (s.markEliminatedVariable idx) = SKey s :=
  PKey.sk (deactivateVariable_pk _ _)

theorem weakenBinary_sk (s : Solver) (a b : Lit) : SKey (s.weakenBinary a b) = SKey s := by
  unfold weakenBinary pushClauseLiteral; split <;> rfl

theorem weakenUnit_sk (s : Solver) (a : Lit) : SKey (s.weakenUnit a) = SKey s := rfl

theorem newBinaryClause_sk (s : Solver) (a b : Lit) : SKey (s.newBinaryClause a b) = SKey s :=
  PKey.sk (newBinaryClauseAux_pk _ _ _ _ _)

/-! ### `assign_and_propagate_units` -/

theorem substituteUnitsLoop_sk (units : Array Lit) : ∀ (i : Nat) (s : Solver),
    SKey (substituteUnitsLoopG units i s) = SKey s := by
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
    exact (PKey.sk (probingPropagate_pk _ _ _)).trans (PKey.sk (assign_pk _ _ _ _ _ _))

theorem substituteUnits_sk (s : Solver) (units : Array Lit) : SKey (s.substituteUnitsG units) = SKey s :=
  substituteUnitsLoop_sk _ _ _

/-! ### `determine_representatives` -/

theorem determineRepresentatives_sk (s : Solver) : SKey s.determineRepresentativesG.2 = SKey s := by
  unfold determineRepresentativesG
  dsimp only
  split
  · rfl
  split
  · exact substituteUnits_sk _ _
  · exact substituteUnits_sk _ _

/-! ### `substitute_binaries` -/

theorem sbLoop_sk (repr : Array UInt32) (n : Nat) : ∀ (i : Nat) (s : Solver) (units : Array Lit)
    (deleted : Array (Lit × Lit)), SKey (sbLoop repr n i s units deleted).1 = SKey s := by
  intro i s units deleted
  fun_induction sbLoop repr n i s units deleted
  all_goals first
    | rfl
    | (rename_i ih; exact ih.trans (by dsimp (config := {zetaDelta := true}) only; split <;> rfl))

theorem substituteBinaries_sk (s : Solver) (repr : Array UInt32) :
    SKey (s.substituteBinariesG repr) = SKey s := by
  unfold substituteBinariesG
  split
  · rfl
  dsimp only
  have h := sbLoop_sk repr (2 * s.vars.toNat) 0 s #[] #[]
  generalize sbLoop repr (2 * s.vars.toNat) 0 s #[] #[] = R at h ⊢
  obtain ⟨u, units, deleted⟩ := R
  dsimp only at h ⊢
  have h1 : SKey (u.substituteUnitsG units) = SKey s := (substituteUnits_sk _ _).trans h
  generalize u.substituteUnitsG units = v at h1 ⊢
  rw [← Array.foldl_toList]
  induction deleted.toList generalizing v with
  | nil => exact h1
  | cons x L ih => rw [List.foldl_cons]; exact ih _ ((deleteBinary_sk _ _ _).trans h1)

/-! ### `substitute_clauses` -/

theorem scRewrite_sk (s : Solver) (c : Ref) (lits : Array Lit) : SKey (s.scRewrite c lits) = SKey s := by
  unfold scRewrite; dsimp only; split <;> rfl

theorem scLoop_sk (repr : Array UInt32) : ∀ (L : List Ref) (s : Solver) (units : Array Lit) (garbage : Array Ref),
    SKey (scLoop repr L s units garbage).1 = SKey s := by
  intro L s units garbage
  fun_induction scLoop repr L s units garbage with
  | case1 => rfl
  | case2 _ _ _ _ _ _ ih => exact ih
  | case3 c _ s _ _ _ _ clear _ ih =>
    have hc : ∀ t, SKey (clear t) = SKey t := fun _ => rfl
    rw [hc, markClauseAsGarbage_sk] at ih; exact ih
  | case4 => rfl
  | case5 _ _ _ _ _ _ _ clear _ _ _ _ _ ih =>
    have hc : ∀ t, SKey (clear t) = SKey t := fun _ => rfl
    rw [hc] at ih; exact ih
  | case6 _ _ _ _ _ _ _ clear _ _ _ _ _ _ ih =>
    have hc : ∀ t, SKey (clear t) = SKey t := fun _ => rfl
    rw [hc, markClauseAsGarbage_sk, newBinaryClause_sk] at ih; exact ih
  | case7 _ _ _ _ _ _ _ clear _ _ _ _ _ _ ih =>
    have hc : ∀ t, SKey (clear t) = SKey t := fun _ => rfl
    rw [hc, scRewrite_sk] at ih; exact ih
  | case8 _ _ _ _ _ _ _ clear _ _ ih =>
    have hc : ∀ t, SKey (clear t) = SKey t := fun _ => rfl
    rw [hc] at ih; exact ih

theorem substituteClauses_sk (s : Solver) (repr : Array UInt32) :
    SKey (s.substituteClausesG repr) = SKey s := by
  unfold substituteClausesG
  split
  · rfl
  dsimp only
  have h := scLoop_sk repr (s.arena.clauseRefsFrom 0).toList s #[] #[]
  generalize scLoop repr (s.arena.clauseRefsFrom 0).toList s #[] #[] = R at h ⊢
  obtain ⟨u, units, garbage⟩ := R
  dsimp only at h ⊢
  have h1 : SKey (u.substituteUnitsG units) = SKey s := (substituteUnits_sk _ _).trans h
  generalize u.substituteUnitsG units = v at h1 ⊢
  rw [← Array.foldl_toList]
  induction garbage.toList generalizing v with
  | nil => exact h1
  | cons x L ih => rw [List.foldl_cons]; exact ih _ ((markClauseAsGarbage_sk _ _).trans h1)

/-! ### The equivalences -/

theorem removeEquivalences_sk (repr : Array UInt32) (e : Array Bool) : ∀ (idx : Nat) (s : Solver),
    SKey (removeEquivalences repr e idx s) = SKey s := by
  intro idx s
  fun_induction removeEquivalences repr e idx s with
  | case1 _ _ _ _ ih => exact ih
  | case2 _ s _ _ _ _ s1 s2 _ s3 ih =>
    refine ih.trans ?_
    have e2 : SKey s2 = SKey s := markEliminatedVariable_sk s1 _
    simp only [s3]
    repeat' split
    all_goals simp only [weakenBinary_sk, weakenUnit_sk, e2]
  | case3 => rfl

theorem removeRepresentativeEquivalences_sk (s : Solver) (repr : Array UInt32) (e : Option (Array Bool)) :
    SKey (s.removeRepresentativeEquivalences repr e) = SKey s := by
  unfold removeRepresentativeEquivalences
  split
  · rfl
  split
  · exact removeEquivalences_sk _ _ _ _
  · rfl

/-! ### Rounds -/

theorem substituteRound_sk (s : Solver) : SKey s.substituteRoundG.2 = SKey s := by
  unfold substituteRoundG
  dsimp only
  have h := determineRepresentatives_sk s
  generalize s.determineRepresentativesG = R at h ⊢
  obtain ⟨repr, u⟩ := R
  dsimp only at h ⊢
  split
  · exact h
  · dsimp only
    rw [removeRepresentativeEquivalences_sk, substituteClauses_sk, substituteBinaries_sk, h]

theorem substituteRoundsLoop_sk (complete : Bool) (maxRounds : Nat) : ∀ (round : Nat) (s : Solver),
    SKey (substituteRoundsLoopG complete round maxRounds s) = SKey s := by
  intro round s
  fun_induction substituteRoundsLoopG complete round maxRounds s with
  | case1 _ s _ _ _ hx _ =>
    have h := substituteRound_sk s; rw [hx] at h; exact h
  | case2 _ s _ _ _ _ hx _ _ _ _ =>
    have h := substituteRound_sk s; rw [hx] at h; exact h
  | case3 _ s _ _ _ _ hx _ _ _ _ ih =>
    have h := substituteRound_sk s; rw [hx] at h; exact ih.trans h
  | case4 => rfl

theorem substituteRounds_sk (s : Solver) (complete : Bool) : SKey (s.substituteRoundsG complete) = SKey s := by
  unfold substituteRoundsG
  dsimp only
  have h := substituteRoundsLoop_sk complete s.options.substituterounds 1 s
  generalize substituteRoundsLoopG complete 1 s.options.substituterounds s = u at h ⊢
  split
  · exact h
  · refine (PKey.sk (probingPropagate_pk _ _ _)).trans ?_
    show SKey u.watchLargeClauses = _
    exact (congrArg Prod.fst (watchLargeClauses_tk u)).trans h

/-! ### `substitute` -/

theorem substitute_sk (complete : Bool) (s : Solver) : SKey (substituteG complete s) = SKey s := by
  unfold substituteG
  split
  · rfl
  dsimp only
  split
  · rfl
  split
  · rfl
  · exact substituteRounds_sk _ _

end Solver
end LeanKissat
