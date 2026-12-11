import LeanKissat.Proofs.ElimConnRes
import LeanKissat.Proofs.ElimG

/-!
# The dense-mode operations do not read the extension stack

`weaken_clauses` pushes the clauses of the eliminated variable on the extension stack before the
variable is marked eliminated, so the intermediate states break the invariant on the witnesses. The
operations of dense mode commute with replacing the extension stack (`setE`), so the invariant of
dense mode is used on the states without the pushes.
-/

namespace LeanKissat
namespace Solver

section ExtC

/-- The state with another extension stack. -/
def setE (s : Solver) (E : Array Extension) : Solver := { s with extend := E }

theorem setE_extend (s : Solver) (E : Array Extension) : (setE s E).extend = E := rfl

theorem deactivate_ext (s : Solver) (idx : UInt32) (E : Array Extension) :
    (setE s E).deactivateVariable idx = setE (s.deactivateVariable idx) E := by
  unfold setE deactivateVariable
  dsimp only
  split <;> rename_i h1 <;> split <;> rename_i h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1

theorem markFixed_ext (s : Solver) (x : Lit) (E : Array Extension) :
    (setE s E).markFixedLiteral x = setE (s.markFixedLiteral x) E := by
  have := deactivate_ext (s.setVarFlag (IDX x) VarFlags.fixed true) (IDX x) E
  unfold setE at this ⊢
  unfold markFixedLiteral
  dsimp only
  rw [show (({ s with extend := E } : Solver).setVarFlag (IDX x) VarFlags.fixed true) =
    { s.setVarFlag (IDX x) VarFlags.fixed true with extend := E } from rfl, this]
  rfl

theorem assign_ext (s : Solver) (p : Bool) (k : UInt32) (b : Bool) (x : Lit) (r : UInt32) (E : Array Extension) :
    (setE s E).assign p k b x r = setE (s.assign p k b x r) E := by
  unfold assign
  by_cases hk : (k == 0) = true
  · simp only [hk, ite_true]
    rw [markFixed_ext]; rfl
  · simp only [hk, Bool.false_eq_true, ite_false]; rfl

theorem fastBinaryAssign_ext (s : Solver) (p : Bool) (k : UInt32) (x o : Lit) (E : Array Extension) :
    (setE s E).fastBinaryAssign p k x o = setE (s.fastBinaryAssign p k x o) E := by
  have e : ∀ t : Solver, t.fastBinaryAssign p k x o =
      if (t.options.jumpreasons != 0 && k != 0 && t.classification.bigbig && t.isBinaryReason (IDX o)) = true
      then t.assign p k true x (t.reasonIdx (IDX o)) else t.assign p k true x o := fun t => rfl
  rw [e, e]
  have hc : ((setE s E).options.jumpreasons != 0 && k != 0 && (setE s E).classification.bigbig &&
      (setE s E).isBinaryReason (IDX o)) =
      (s.options.jumpreasons != 0 && k != 0 && s.classification.bigbig && s.isBinaryReason (IDX o)) := rfl
  rw [hc]
  split
  · rw [assign_ext]; rfl
  · rw [assign_ext]

theorem assignReference_ext (s : Solver) (x : Lit) (r : Ref) (E : Array Extension) :
    (setE s E).assignReference x r = setE (s.assignReference x r) E := by
  show (setE s E).assign (setE s E).probing ((setE s E).assignmentLevel x r) false x r = _
  rw [assign_ext]; rfl

theorem markRemovedLiteral_ext (s : Solver) (l : Lit) (E : Array Extension) :
    (setE s E).markRemovedLiteral l = setE (s.markRemovedLiteral l) E := by
  unfold setE markRemovedLiteral
  dsimp only [varFlags]
  by_cases h1 : (s.flags.get! (IDX l).toNat &&& VarFlags.fixed != 0) = true
  · simp only [h1, ite_true]
  · simp only [h1, Bool.false_eq_true, ite_false]
    by_cases h2 : (s.flags.get! (IDX l).toNat &&& VarFlags.eliminate == 0) = true
    · simp only [h2, ite_true]; rfl
    · simp only [h2, Bool.false_eq_true, ite_false]

theorem foldl_markRemoved_ext (E : Array Extension) : ∀ (L : List Lit) (s : Solver),
    L.foldl markRemovedLiteral (setE s E) = setE (L.foldl markRemovedLiteral s) E := by
  intro L
  induction L with
  | nil => intro s; rfl
  | cons x L ih => intro s; simp only [List.foldl_cons]; rw [markRemovedLiteral_ext, ih]

theorem decClause_ext (s : Solver) (r b : Bool) (E : Array Extension) :
    (setE s E).decClause r b = setE (s.decClause r b) E := by
  unfold setE decClause; split
  · rfl
  · split <;> rfl

theorem markClauseAsGarbage_ext (s : Solver) (r : Ref) (E : Array Extension) :
    (setE s E).markClauseAsGarbage r = setE (s.markClauseAsGarbage r) E := by
  have e : ∀ t : Solver, t.markClauseAsGarbage r =
      let t1 := if !t.arena.redundant r then t.markRemovedLiterals (t.arena.lits r) else t
      let t2 := t1.decClause (t.arena.redundant r) false
      { t2 with arena := t2.arena.setGarbage r true } := fun t => rfl
  rw [e, e]
  show (let t1 := if !s.arena.redundant r then (setE s E).markRemovedLiterals (s.arena.lits r) else setE s E
      let t2 := t1.decClause (s.arena.redundant r) false
      ({ t2 with arena := t2.arena.setGarbage r true } : Solver)) = _
  dsimp only
  have hm : (setE s E).markRemovedLiterals (s.arena.lits r) = setE (s.markRemovedLiterals (s.arena.lits r)) E := by
    unfold markRemovedLiterals; rw [← Array.foldl_toList, ← Array.foldl_toList, foldl_markRemoved_ext]
  split
  · rw [hm, decClause_ext]; rfl
  · rw [decClause_ext]; rfl

theorem deleteBinary_ext (s : Solver) (a b : Lit) (E : Array Extension) :
    (setE s E).deleteBinary a b = setE (s.deleteBinary a b) E := by
  show (((setE s E).markRemovedLiteral a).markRemovedLiteral b).decClause false true = _
  rw [markRemovedLiteral_ext, markRemovedLiteral_ext, decClause_ext]; rfl

theorem updateAfterRemovingVariable_ext (s : Solver) (idx : UInt32) (E : Array Extension) :
    (setE s E).updateAfterRemovingVariable idx = setE (s.updateAfterRemovingVariable idx) E := by
  have e : ∀ t : Solver, t.updateAfterRemovingVariable idx =
      if (t.schedule.size == 0) = true then t else
      if (t.varFlags idx &&& VarFlags.fixed != 0) = true then t else
      let t := { t with schedule := t.schedule.update idx (-t.variableScore idx) }
      if (!t.schedule.contains idx) = true then { t with schedule := t.schedule.push idx } else t := fun t => rfl
  rw [e, e]
  have h1 : (setE s E).schedule = s.schedule := rfl
  have h2 : (setE s E).varFlags idx = s.varFlags idx := rfl
  have h3 : (setE s E).variableScore idx = s.variableScore idx := rfl
  rw [h1, h2, h3]
  split
  · rfl
  · split
    · rfl
    · dsimp only
      split <;> rfl

theorem foldl_uarv_ext (x : Lit) (E : Array Extension) : ∀ (L : List Lit) (s : Solver),
    L.foldl (fun s lit => if lit != x then s.updateAfterRemovingVariable (IDX lit) else s) (setE s E) =
      setE (L.foldl (fun s lit => if lit != x then s.updateAfterRemovingVariable (IDX lit) else s) s) E := by
  intro L
  induction L with
  | nil => intro s; rfl
  | cons y L ih =>
    intro s
    simp only [List.foldl_cons]
    split
    · rw [updateAfterRemovingVariable_ext, ih]
    · exact ih s

theorem updateAfterRemovingClause_ext (s : Solver) (c : Ref) (x : Lit) (E : Array Extension) :
    (setE s E).updateAfterRemovingClause c x = setE (s.updateAfterRemovingClause c x) E := by
  have e : ∀ t : Solver, t.updateAfterRemovingClause c x =
      if (t.schedule.size == 0) = true then t else
      (t.arena.lits c).toList.foldl (fun s lit => if lit != x then s.updateAfterRemovingVariable (IDX lit) else s) t :=
    fun t => by unfold updateAfterRemovingClause; rw [Array.foldl_toList]
  rw [e, e]
  have h1 : (setE s E).schedule = s.schedule := rfl
  have h2 : (setE s E).arena = s.arena := rfl
  rw [h1, h2]
  split
  · rfl
  · exact foldl_uarv_ext x E _ s

theorem eliminateClause_ext (s : Solver) (c : Ref) (x : Lit) (E : Array Extension) :
    (setE s E).eliminateClause c x = setE (s.eliminateClause c x) E := by
  show ((setE s E).markClauseAsGarbage c).updateAfterRemovingClause c x = _
  rw [markClauseAsGarbage_ext, updateAfterRemovingClause_ext]
  rfl

theorem eliminateBinary_ext (s : Solver) (a b : Lit) (E : Array Extension) :
    (setE s E).eliminateBinary a b = setE (s.eliminateBinary a b) E := by
  show (((setE s E).disconnectBinary b a).deleteBinary a b).updateAfterRemovingVariable (IDX b) = _
  rw [show ((setE s E).disconnectBinary b a) = setE (s.disconnectBinary b a) E from rfl,
    deleteBinary_ext, updateAfterRemovingVariable_ext]
  rfl

theorem denseScan_setE (s : Solver) (E : Array Extension) (c : Ref) (n : Lit) (i nf : Nat) (u : Lit) :
    (setE s E).denseScan c n i nf u = s.denseScan c n i nf u := by
  have ha : (setE s E).arena = s.arena := rfl
  have hv : ∀ y, (setE s E).value y = s.value y := fun _ => rfl
  fun_induction s.denseScan c n i nf u
  all_goals (rw [denseScan]; simp only [ha, hv]; simp_all +zetaDelta)
  all_goals (intro h; omega)
theorem hasTrueLit_setE (s : Solver) (E : Array Extension) (c : Ref) (i : Nat) :
    (setE s E).hasTrueLit c i = s.hasTrueLit c i := by
  have ha : (setE s E).arena = s.arena := rfl
  have hv : ∀ y, (setE s E).value y = s.value y := fun _ => rfl
  fun_induction s.hasTrueLit c i
  all_goals (rw [hasTrueLit]; simp only [ha, hv]; simp_all +zetaDelta)
  all_goals (intro h; omega)
theorem denseWatchLoop_setE (n : Lit) (ws : WVec) (E : Array Extension) (i : Nat) (s : Solver) :
    denseWatchLoop n ws i (setE s E) = ((denseWatchLoop n ws i s).1, setE (denseWatchLoop n ws i s).2 E) := by
  have hv : ∀ (t : Solver) y, (setE t E).value y = t.value y := fun _ _ => rfl
  have hf : ∀ (t : Solver) y, (setE t E).varFlags y = t.varFlags y := fun _ _ => rfl
  have ha : ∀ (t : Solver), (setE t E).arena = t.arena := fun _ => rfl
  have hp : ∀ (t : Solver), (setE t E).probing = t.probing := fun _ => rfl
  fun_induction denseWatchLoop n ws i s
  all_goals (rw [denseWatchLoop]; simp only [hv, hf, ha, hp, denseScan_setE, fastBinaryAssign_ext,
    markClauseAsGarbage_ext, assignReference_ext]; simp_all +zetaDelta)
  all_goals (intro h; omega)

theorem densePropagateLiteral_setE (s : Solver) (E : Array Extension) (lit : Lit) :
    (setE s E).densePropagateLiteral lit = ((s.densePropagateLiteral lit).1, setE (s.densePropagateLiteral lit).2 E) := by
  unfold densePropagateLiteral
  exact denseWatchLoop_setE _ _ E 0 s

theorem densePropagateLoop_setE (bound : Nat) (E : Array Extension) (s : Solver) (i : Nat) :
    densePropagateLoopG bound (setE s E) i =
      ((densePropagateLoopG bound s i).1, setE (densePropagateLoopG bound s i).2.1 E, (densePropagateLoopG bound s i).2.2) := by
  have ht : ∀ (t : Solver), (setE t E).asg = t.asg := fun _ => rfl
  fun_induction densePropagateLoopG bound s i
  all_goals (rw [densePropagateLoopG]; simp only [ht, densePropagateLiteral_setE]; simp_all +zetaDelta)
  all_goals (intro h; omega)

theorem densePropagate_setE (s : Solver) (E : Array Extension) :
    (setE s E).densePropagateG = (s.densePropagateG.1, setE s.densePropagateG.2 E) := by
  unfold densePropagateG
  have hv : (setE s E).vars = s.vars := rfl
  have hp : (setE s E).propagate = s.propagate := rfl
  simp only [hv, hp, densePropagateLoop_setE]
  split <;> rfl

theorem flushUnitWatches_setE (unit : Lit) (ws : WVec) (E : Array Extension) (p : Nat) (out : Array UInt32) (s : Solver) :
    flushUnitWatches unit ws p out (setE s E) =
      ((flushUnitWatches unit ws p out s).1, setE (flushUnitWatches unit ws p out s).2 E) := by
  have hv : ∀ (t : Solver) y, (setE t E).value y = t.value y := fun _ _ => rfl
  have ha : ∀ (t : Solver), (setE t E).arena = t.arena := fun _ => rfl
  fun_induction flushUnitWatches unit ws p out s
  all_goals (rw [flushUnitWatches]; simp only [hv, ha, updateAfterRemovingVariable_ext, eliminateClause_ext]; simp_all +zetaDelta)
  all_goals first | (intro h; omega) | (split <;> simp_all +zetaDelta)

theorem flushUnitsLoop_setE (e : Nat) (E : Array Extension) (i : Nat) (s : Solver) :
    flushUnitsLoop e i (setE s E) = setE (flushUnitsLoop e i s) E := by
  have ht : ∀ (t : Solver), (setE t E).asg = t.asg := fun _ => rfl
  have hw : ∀ (t : Solver) l, (setE t E).watchesOf l = t.watchesOf l := fun _ _ => rfl
  have hm : ∀ (t : Solver) l f, (setE t E).modifyWatches l f = setE (t.modifyWatches l f) E := fun _ _ _ => rfl
  fun_induction flushUnitsLoop e i s
  all_goals (rw [flushUnitsLoop]; simp only [ht, hw, flushUnitWatches_setE]; simp_all +zetaDelta)
  all_goals first | (intro h; omega) | (split <;> simp_all +zetaDelta)

theorem flushUnitsWhileConnected_setE (s : Solver) (E : Array Extension) :
    (setE s E).flushUnitsWhileConnectedG = setE s.flushUnitsWhileConnectedG E := by
  unfold flushUnitsWhileConnectedG
  have ht : (setE s E).asg = s.asg := rfl
  have hp : (setE s E).propagate = s.propagate := rfl
  simp only [ht, hp, densePropagate_setE]
  split
  · rfl
  · split
    · rfl
    · have ht' : (setE s.densePropagateG.2 E).asg = s.densePropagateG.2.asg := rfl
      rw [ht', flushUnitsLoop_setE]

end ExtC

end Solver
end LeanKissat
