import LeanKissat.Proofs.PKey
import LeanKissat.Proofs.Loop
import LeanKissat.Search.Init

/-!
# `PKey` along clause addition (`kissat_reserve`, `kissat_add`)
-/

namespace LeanKissat
namespace Solver

theorem increaseSize_pk (s : Solver) (n : UInt32) : PKey (s.increaseSize n) = PKey s := by
  unfold increaseSize; dsimp only; split <;> rfl

theorem enlargeVariables_pk (s : Solver) (n : UInt32) : PKey (s.enlargeVariables n) = PKey s := by
  unfold enlargeVariables; split
  · rfl
  · dsimp only; split
    · exact increaseSize_pk _ _
    · rfl

theorem adjustExports_pk (s : Solver) (e : Nat) (x : Bool) : PKey (s.adjustExports e x) = PKey s := by
  unfold adjustExports; dsimp only
  have h1 := enlargeVariables_pk s (s.vars + 1)
  generalize s.enlargeVariables (s.vars + 1) = s1 at h1
  split <;> exact h1

theorem importLiteralAux_pk (s : Solver) (e : Int) (x : Bool) : PKey (s.importLiteralAux e x).2 = PKey s := by
  have hA : PKey (s.adjustImports e.natAbs) = PKey s := by unfold adjustImports; split <;> rfl
  unfold importLiteralAux; dsimp only
  generalize s.adjustImports e.natAbs = s1 at hA
  split
  · exact hA
  · have h2 : PKey (if (s1.importBitsAt e.natAbs &&& ImportBits.imported == 0) = true then s1.adjustExports e.natAbs x
        else s1) = PKey s := by
      split
      · exact (adjustExports_pk _ _ _).trans hA
      · exact hA
    exact h2

theorem importUpTo_pk (e : Nat) : ∀ (k o : Nat) (s : Solver) (l : Lit), e + 1 - o = k →
    PKey (importUpTo s o e l).2 = PKey s := by
  intro k
  induction k with
  | zero =>
    intro o s l hk
    rw [importUpTo, dite_eq_right (by omega)]
  | succ k ih =>
    intro o s l hk
    rw [importUpTo, dite_eq_left (by omega)]
    dsimp only
    exact (ih (o + 1) _ _ (by omega)).trans (importLiteralAux_pk _ _ _)

theorem importLiteral_pk (s : Solver) (e : Int) : PKey (s.importLiteral e).2 = PKey s := by
  unfold importLiteral
  split
  · exact importLiteralAux_pk _ _ _
  · dsimp only
    split
    · exact importLiteralAux_pk _ _ _
    · have h0 : PKey (if s.importLit.size == 0 then (s.adjustImports 0, 1) else (s, s.importLit.size)).1 = PKey s := by
        split
        · unfold adjustImports; split <;> rfl
        · rfl
      generalize (if s.importLit.size == 0 then (s.adjustImports 0, 1) else (s, s.importLit.size)) = P at h0
      obtain ⟨u, o⟩ := P
      exact (importUpTo_pk _ _ _ _ _ rfl).trans h0

theorem deactivateVariable_pk (s : Solver) (idx : UInt32) : PKey (s.deactivateVariable idx) = PKey s := by
  unfold deactivateVariable; dsimp only; split <;> rfl

theorem markRemovedLiteral_pk (s : Solver) (lit : Lit) : PKey (s.markRemovedLiteral lit) = PKey s := by
  unfold markRemovedLiteral; dsimp only; split
  · rfl
  · split <;> rfl

theorem markAddedLiteral_pk (s : Solver) (lit : Lit) : PKey (s.markAddedLiteral lit) = PKey s := rfl

theorem markAddedLiterals_pk (lits : Array Lit) (s : Solver) : PKey (s.markAddedLiterals lits) = PKey s := by
  unfold markAddedLiterals
  rw [← Array.foldl_toList]
  generalize lits.toList = L
  induction L generalizing s with
  | nil => rfl
  | cons x L ih => rw [List.foldl_cons, ih]; exact markAddedLiteral_pk s x

theorem activateLiteral_pk (s : Solver) (lit : Lit) : PKey (s.activateLiteralP lit) = PKey s := by
  unfold activateLiteralP; dsimp only; split
  · rfl
  · rw [markAddedLiteral_pk, markRemovedLiteral_pk]; rfl

theorem activateLiterals_pk (lits : Array Lit) (s : Solver) : PKey (s.activateLiteralsP lits) = PKey s := by
  unfold activateLiteralsP
  rw [← Array.foldl_toList]
  generalize lits.toList = L
  induction L generalizing s with
  | nil => rfl
  | cons x L ih => rw [List.foldl_cons, ih]; exact activateLiteral_pk s x

theorem assign_pk (s : Solver) (probing : Bool) (k : UInt32) (b : Bool) (lit : Lit) (r : UInt32) :
    PKey (s.assign probing k b lit r) = PKey s := by
  unfold assign; dsimp only
  have : PKey (if k == 0 then s.markFixedLiteral lit else s) = PKey s := by
    split
    · exact markFixedLiteral_pk s lit
    · rfl
  generalize (if k == 0 then s.markFixedLiteral lit else s) = t at this
  exact this

theorem connectClause_pk (s : Solver) (ref : Ref) : PKey (s.connectClause ref) = PKey s := by
  unfold connectClause
  dsimp only [Id.run]
  apply forIn_range_all (fun _ t => PKey t = PKey s) _ _ ?_ _ rfl
  intro j t _ ht
  exact ⟨_, rfl, ht⟩

theorem newLargeClause_pk (s : Solver) (o r : Bool) (g : UInt32) (lits : U32Vec) :
    PKey (s.newLargeClause o r g lits).2 = PKey s := by
  unfold newLargeClause
  dsimp only
  generalize s.arena.allocate r g lits = A
  obtain ⟨res, b⟩ := A
  cases res with
  | none => rfl
  | some res =>
    dsimp only
    have h1 : PKey (if ({ s with arena := b } : Solver).watching then
        ({ s with arena := b } : Solver).watchReference (lits.get! 0) (lits.get! 1) res
        else ({ s with arena := b } : Solver).connectClause res) = PKey s := by
      split
      · rfl
      · exact connectClause_pk _ _
    generalize (if ({ s with arena := b } : Solver).watching then
        ({ s with arena := b } : Solver).watchReference (lits.get! 0) (lits.get! 1) res
        else ({ s with arena := b } : Solver).connectClause res) = t at h1
    show PKey ((if r then (if t.firstReducible == INVALID_REF then { t with firstReducible := res } else t)
      else { t.markAddedLiterals lits.toArray with lastIrredundant := res }).incClause o r false) = PKey s
    split
    · split
      · exact h1
      · exact h1
    · exact (markAddedLiterals_pk _ _).trans h1

theorem incClause_pk (s : Solver) (o r b : Bool) : PKey (s.incClause o r b) = PKey s := rfl

theorem newBinaryClauseAux_pk (s : Solver) (o w : Bool) (a b : Lit) :
    PKey (s.newBinaryClauseAux o w a b) = PKey s := by
  unfold newBinaryClauseAux
  dsimp only
  rw [incClause_pk, markAddedLiteral_pk, markAddedLiteral_pk]
  split <;> rfl

theorem newClause_pk (s : Solver) (o r : Bool) (g : UInt32) (lits : U32Vec) :
    PKey (s.newClause o r g lits).2 = PKey s := by
  unfold newClause
  split
  · exact newBinaryClauseAux_pk _ _ _ _ _
  · exact newLargeClause_pk _ _ _ _ _

theorem backtrackLoop_pk (newLevel : UInt32) : ∀ (a : Asg) (s : Solver) (p q stop : Nat),
    PKey (backtrackLoop a s newLevel p q stop).2.1 = PKey s := by
  intro a s p q stop
  fun_induction backtrackLoop a s newLevel p q stop
  all_goals first
    | rfl
    | (rename_i ih; rw [ih]; done)
    | (rename_i ih; rw [ih]; dsimp (config := {zetaDelta := true}) only; split <;> (try split) <;> rfl)

theorem backtrackWithoutUpdatingPhases_pk (s : Solver) (l : UInt32) :
    PKey (s.backtrackWithoutUpdatingPhases l) = PKey s := by
  unfold backtrackWithoutUpdatingPhases
  split
  · rfl
  · dsimp only
    have h := backtrackLoop_pk l (s.shrinkFrames ((l.toNat + 1))).asg
      { s.shrinkFrames (l.toNat + 1) with asg := {} } ((s.frameTrailAt (UInt32.ofNat (l.toNat + 1))).toNat)
      ((s.frameTrailAt (UInt32.ofNat (l.toNat + 1))).toNat) (s.shrinkFrames (l.toNat + 1)).asg.trail.size
    generalize backtrackLoop _ _ _ _ _ _ = R at h ⊢
    obtain ⟨a, t, q⟩ := R
    exact h

theorem addTail_pk (s : Solver) (n : Nat) (r : Ref) : PKey (s.addTail n r) = PKey s := by
  have hA : ∀ (t : Solver) (a b : Lit), PKey (t.addAssign n a b r) = PKey t := by
    intro t a b; unfold addAssign; split
    · unfold assignBinary; dsimp only; split <;> exact assign_pk _ _ _ _ _ _
    · unfold assignReference; exact assign_pk _ _ _ _ _ _
  unfold addTail
  dsimp only
  repeat' split
  all_goals first | rfl | exact hA _ _ _ | exact backtrackWithoutUpdatingPhases_pk _ _

theorem clearClauseMarks_pk (s : Solver) (i : Nat) : PKey (s.clearClauseMarks i) = PKey s := by
  fun_induction clearClauseMarks s i with
  | case1 s i hi lit ih => exact ih
  | case2 => rfl

theorem addClauseBody_pk (s : Solver) : PKey s.addClauseBodyP = PKey s := by
  unfold addClauseBodyP
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  dsimp only
  have h1 := activateLiterals_pk s.clause.toArray s
  generalize s.activateLiteralsP s.clause.toArray = t at h1 ⊢
  split
  · exact h1
  split
  · have h2 : PKey (t.originalUnit t.clause.back!) = PKey t := assign_pk _ _ _ _ _ _
    generalize t.originalUnit t.clause.back! = u at h2 ⊢
    split
    · exact (searchPropagate_pk u).trans (h2.trans h1)
    · exact h2.trans h1
  · unfold newOriginalClause
    dsimp only
    generalize sortLiterals t.asg.values (fun idx => t.asg.aLevel.get! idx.toNat) (fun idx => t.asg.aTrail.get! idx.toNat) t.clause 0 t.clause.size = L
    have h3 := newClause_pk { t with clause := L } true false 0 L
    generalize Solver.newClause _ _ _ _ _ = R at h3 ⊢
    obtain ⟨res, u⟩ := R
    exact (addTail_pk _ _ _).trans (h3.trans h1)

theorem addClauseEnd_pk (s : Solver) : PKey s.addClauseEndP = PKey s := by
  unfold addClauseEndP
  dsimp only
  exact (clearClauseMarks_pk _ _).trans (addClauseBody_pk s)

/-- `kissat_add` changes none of the `PKey` fields. -/
theorem add_pk (s : Solver) (e : Int) : PKey (s.addP e) = PKey s := by
  unfold addP
  split
  · rfl
  split
  · exact addClauseEnd_pk s
  split
  · rfl
  dsimp only
  have h := importLiteral_pk s e
  generalize s.importLiteral e = R at h ⊢
  obtain ⟨il, u⟩ := R
  dsimp only at h ⊢
  repeat' split
  all_goals exact h

theorem reserveImport_pk (s : Solver) (idx n : Nat) : PKey (s.reserveImport idx n) = PKey s := by
  fun_induction reserveImport s idx n with
  | case1 s idx n ih => exact ih.trans (importLiteral_pk _ _)
  | case2 => rfl

theorem reserveActivate_pk (s : Solver) (idx n : Nat) : PKey (s.reserveActivateP idx n) = PKey s := by
  fun_induction reserveActivateP s idx n with
  | case1 s idx n ih => exact ih.trans (activateLiteral_pk _ _)
  | case2 => rfl

theorem reserve_pk (s : Solver) (n : Nat) : PKey (s.reserveP n) = PKey s := by
  unfold reserveP
  split
  · rfl
  · dsimp only
    split
    · exact (reserveActivate_pk _ _ _).trans ((reserveImport_pk _ _ _).trans (increaseSize_pk _ _))
    · exact increaseSize_pk _ _

end Solver
end LeanKissat
