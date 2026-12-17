import LeanKissat.Proofs.ElimHooks
import LeanKissat.Search.Fastel

/-!
# The view of fast elimination without the dangling binary watches

`kissat_delete_binary` does not remove the watch of a deleted binary clause from the watch list of
its other literal, so after fast elimination eliminated a variable the watch lists of other
literals keep binary watches whose other literal is of an eliminated variable (until
`flush_occurrences` or `flush_eliminated_binary_clauses` drops them). The view `fv` drops these
watches: on the view, the invariant of dense mode (`DI`) holds.

The operations that neither read nor write the watch lists commute with replacing them (`setW`);
those that keep the `eliminated` flags commute with the view (`fv_comm`).
-/

namespace LeanKissat
namespace Solver

section View

/-- The state with other watch lists. -/
def setW (s : Solver) (W : Array WVec) : Solver := { s with watches := W }

theorem setW_self (s : Solver) : setW s s.watches = s := rfl

theorem setW_setW (s : Solver) (W W' : Array WVec) : setW (setW s W) W' = setW s W' := rfl

/-- A watch that the view keeps: not a binary watch whose other literal is of an eliminated
  variable. -/
def keepW (fl : U32Vec) (w : UInt32) : Bool := !(watchIsBinary w && elimF fl (IDX (watchLit w)).toNat)

/-- The watch list of the view. -/
def fvL (fl : U32Vec) (ws : WVec) : WVec := ⟨ws.data.filter (keepW fl)⟩

/-- The watch lists of the view: the lists of the literals without the binary watches of eliminated
  variables (the lists beyond the literals are kept). -/
def fvW (s : Solver) : Array WVec :=
  s.watches.mapIdx (fun i ws => if i < 2 * s.vars.toNat then fvL s.flags ws else ws)

/-- The view: the watch lists without the binary watches of eliminated variables. -/
def fv (s : Solver) : Solver := setW s (fvW s)

theorem fvL_empty (fl : U32Vec) : fvL fl WVec.empty = WVec.empty := rfl

theorem fvW_size (s : Solver) : (fvW s).size = s.watches.size := by unfold fvW; simp

theorem fvW_get (s : Solver) (i : Nat) :
    (fvW s)[i]! = if i < 2 * s.vars.toNat then fvL s.flags s.watches[i]! else s.watches[i]! := by
  by_cases h : i < s.watches.size
  · rw [getElem!_pos (fvW s) i (by rw [fvW_size]; exact h), getElem!_pos s.watches i h]
    unfold fvW; rw [Array.getElem_mapIdx]
  · rw [getElem!_neg (fvW s) i (by rw [fvW_size]; exact h), getElem!_neg s.watches i h]
    split <;> rfl

theorem fv_watchesOf (s : Solver) (l : Lit) :
    (fv s).watchesOf l = if l.toNat < 2 * s.vars.toNat then fvL s.flags (s.watchesOf l) else s.watchesOf l := by
  unfold watchesOf fv setW; exact fvW_get s l.toNat

theorem fv_watchesOf_lo (s : Solver) {l : Lit} (hl : l.toNat < 2 * s.vars.toNat) :
    (fv s).watchesOf l = fvL s.flags (s.watchesOf l) := by rw [fv_watchesOf, ite_eq_left hl]

theorem fv_watchesOf_hi (s : Solver) {l : Lit} (hl : 2 * s.vars.toNat ≤ l.toNat) :
    (fv s).watchesOf l = s.watchesOf l := by rw [fv_watchesOf, ite_eq_right (by omega)]

theorem fvL_data (fl : U32Vec) (ws : WVec) : (fvL fl ws).data.toList = ws.data.toList.filter (keepW fl) := by
  unfold fvL; simp

theorem keepW_congr {f g : U32Vec} (h : ∀ v, elimF f v = elimF g v) : keepW f = keepW g := by
  funext w; unfold keepW; rw [h]

theorem fvL_congr {f g : U32Vec} (h : ∀ v, elimF f v = elimF g v) : fvL f = fvL g := by
  funext ws; unfold fvL; rw [keepW_congr h]

theorem fv_flags (s : Solver) : (fv s).flags = s.flags := rfl

theorem fv_vars (s : Solver) : (fv s).vars = s.vars := rfl

theorem fvL_fvL (fl : U32Vec) (ws : WVec) : fvL fl (fvL fl ws) = fvL fl ws := by
  unfold fvL
  congr 1
  rw [Array.filter_filter]
  congr 1
  funext w
  simp

theorem fv_fv (s : Solver) : fv (fv s) = fv s := by
  unfold fv setW
  dsimp only
  congr 1
  apply Array.ext
  · simp [fvW_size]
  · intro i h1 h2
    have e1 := fvW_get { s with watches := fvW s } i
    have e2 := fvW_get s i
    rw [getElem!_pos _ i h1] at e1
    rw [getElem!_pos _ i h2] at e2
    rw [e1, e2]
    show (if i < 2 * s.vars.toNat then fvL s.flags (fvW s)[i]! else (fvW s)[i]!) = _
    rw [fvW_get]
    split
    · rw [fvL_fvL]
    · rfl

/-- An operation that does not touch the watch lists and keeps the variables and the `eliminated`
  flags commutes with the view. -/
theorem fv_comm {f : Solver → Solver} {s : Solver} (hwi : ∀ W, f (setW s W) = setW (f s) W)
    (he : ∀ v, elimF (f s).flags v = elimF s.flags v) (hv : (f s).vars = s.vars) : fv (f s) = f (fv s) := by
  have hw : (f s).watches = s.watches := by
    have := hwi s.watches; rw [setW_self] at this; rw [this]; rfl
  unfold fv
  rw [hwi]
  unfold fvW
  rw [hw, hv, fvL_congr he]

/-! ### Operations that do not touch the watch lists -/

theorem deactivate_w (s : Solver) (idx : UInt32) (W : Array WVec) :
    (setW s W).deactivateVariable idx = setW (s.deactivateVariable idx) W := by
  unfold setW deactivateVariable
  dsimp only
  split <;> rename_i h1 <;> split <;> rename_i h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1

theorem markFixed_w (s : Solver) (x : Lit) (W : Array WVec) :
    (setW s W).markFixedLiteral x = setW (s.markFixedLiteral x) W := by
  have := deactivate_w (s.setVarFlag (IDX x) VarFlags.fixed true) (IDX x) W
  unfold setW at this ⊢
  unfold markFixedLiteral
  dsimp only
  rw [show (({ s with watches := W } : Solver).setVarFlag (IDX x) VarFlags.fixed true) =
    { s.setVarFlag (IDX x) VarFlags.fixed true with watches := W } from rfl, this]
  rfl

theorem assign_w (s : Solver) (p : Bool) (k : UInt32) (b : Bool) (x : Lit) (r : UInt32) (W : Array WVec) :
    (setW s W).assign p k b x r = setW (s.assign p k b x r) W := by
  unfold assign
  by_cases hk : (k == 0) = true
  · simp only [hk, ite_true]
    rw [markFixed_w]; rfl
  · simp only [hk, Bool.false_eq_true, ite_false]; rfl

theorem fastBinaryAssign_w (s : Solver) (p : Bool) (k : UInt32) (x o : Lit) (W : Array WVec) :
    (setW s W).fastBinaryAssign p k x o = setW (s.fastBinaryAssign p k x o) W := by
  have e : ∀ t : Solver, t.fastBinaryAssign p k x o =
      if (t.options.jumpreasons != 0 && k != 0 && t.classification.bigbig && t.isBinaryReason (IDX o)) = true
      then t.assign p k true x (t.reasonIdx (IDX o)) else t.assign p k true x o := fun t => rfl
  rw [e, e]
  have hc : ((setW s W).options.jumpreasons != 0 && k != 0 && (setW s W).classification.bigbig &&
      (setW s W).isBinaryReason (IDX o)) =
      (s.options.jumpreasons != 0 && k != 0 && s.classification.bigbig && s.isBinaryReason (IDX o)) := rfl
  rw [hc]
  split
  · rw [assign_w]; rfl
  · rw [assign_w]

theorem assignReference_w (s : Solver) (x : Lit) (r : Ref) (W : Array WVec) :
    (setW s W).assignReference x r = setW (s.assignReference x r) W := by
  show (setW s W).assign (setW s W).probing ((setW s W).assignmentLevel x r) false x r = _
  rw [assign_w]; rfl

theorem learnedUnit_w (s : Solver) (x : Lit) (W : Array WVec) :
    (setW s W).learnedUnit x = setW (s.learnedUnit x) W := by
  show (setW s W).assign (setW s W).probing 0 false x UNIT_REASON = _
  rw [assign_w]; rfl

theorem markRemovedLiteral_w (s : Solver) (l : Lit) (W : Array WVec) :
    (setW s W).markRemovedLiteral l = setW (s.markRemovedLiteral l) W := by
  unfold setW markRemovedLiteral
  dsimp only [varFlags]
  by_cases h1 : (s.flags.get! (IDX l).toNat &&& VarFlags.fixed != 0) = true
  · simp only [h1, ite_true]
  · simp only [h1, Bool.false_eq_true, ite_false]
    by_cases h2 : (s.flags.get! (IDX l).toNat &&& VarFlags.eliminate == 0) = true
    · simp only [h2, ite_true]; rfl
    · simp only [h2, Bool.false_eq_true, ite_false]

theorem foldl_markRemoved_w (W : Array WVec) : ∀ (L : List Lit) (s : Solver),
    L.foldl markRemovedLiteral (setW s W) = setW (L.foldl markRemovedLiteral s) W := by
  intro L
  induction L with
  | nil => intro s; rfl
  | cons x L ih => intro s; simp only [List.foldl_cons]; rw [markRemovedLiteral_w, ih]

theorem decClause_w (s : Solver) (r b : Bool) (W : Array WVec) :
    (setW s W).decClause r b = setW (s.decClause r b) W := by
  unfold setW decClause; split
  · rfl
  · split <;> rfl

theorem markClauseAsGarbage_w (s : Solver) (r : Ref) (W : Array WVec) :
    (setW s W).markClauseAsGarbage r = setW (s.markClauseAsGarbage r) W := by
  have e : ∀ t : Solver, t.markClauseAsGarbage r =
      let t1 := if !t.arena.redundant r then t.markRemovedLiterals (t.arena.lits r) else t
      let t2 := t1.decClause (t.arena.redundant r) false
      { t2 with arena := t2.arena.setGarbage r true } := fun t => rfl
  rw [e, e]
  show (let t1 := if !s.arena.redundant r then (setW s W).markRemovedLiterals (s.arena.lits r) else setW s W
      let t2 := t1.decClause (s.arena.redundant r) false
      ({ t2 with arena := t2.arena.setGarbage r true } : Solver)) = _
  dsimp only
  have hm : (setW s W).markRemovedLiterals (s.arena.lits r) = setW (s.markRemovedLiterals (s.arena.lits r)) W := by
    unfold markRemovedLiterals; rw [← Array.foldl_toList, ← Array.foldl_toList, foldl_markRemoved_w]
  split
  · rw [hm, decClause_w]; rfl
  · rw [decClause_w]; rfl

theorem deleteBinary_w (s : Solver) (a b : Lit) (W : Array WVec) :
    (setW s W).deleteBinary a b = setW (s.deleteBinary a b) W := by
  show (((setW s W).markRemovedLiteral a).markRemovedLiteral b).decClause false true = _
  rw [markRemovedLiteral_w, markRemovedLiteral_w, decClause_w]; rfl

theorem pushClauseLiteral_w (s : Solver) (x : Lit) (W : Array WVec) :
    (setW s W).pushClauseLiteral x = setW (s.pushClauseLiteral x) W := by
  unfold pushClauseLiteral
  rw [show (setW s W).value x = s.value x from rfl]
  by_cases h : vNeg (s.value x) = true
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]; rfl

theorem pushWitnessLiteral_w (s : Solver) (x : Lit) (W : Array WVec) :
    (setW s W).pushWitnessLiteral x = setW (s.pushWitnessLiteral x) W := rfl

theorem weakenBinary_w (s : Solver) (a b : Lit) (W : Array WVec) :
    (setW s W).weakenBinary a b = setW (s.weakenBinary a b) W := by
  show ((setW s W).pushWitnessLiteral a).pushClauseLiteral b = _
  rw [pushWitnessLiteral_w, pushClauseLiteral_w]; rfl

theorem weakenClause_foldl_w (lit : Lit) (W : Array WVec) : ∀ (L : List Lit) (s : Solver),
    L.foldl (fun s other => if lit != other then s.pushClauseLiteral other else s) (setW s W) =
      setW (L.foldl (fun s other => if lit != other then s.pushClauseLiteral other else s) s) W := by
  intro L
  induction L with
  | nil => intro s; rfl
  | cons y L ih =>
    intro s
    simp only [List.foldl_cons]
    split
    · rw [pushClauseLiteral_w, ih]
    · exact ih s

theorem weakenClause_w (s : Solver) (lit : Lit) (c : Ref) (W : Array WVec) :
    (setW s W).weakenClause lit c = setW (s.weakenClause lit c) W := by
  unfold weakenClause
  rw [← Array.foldl_toList, ← Array.foldl_toList, pushWitnessLiteral_w]
  exact weakenClause_foldl_w lit W _ _

theorem markEliminated_w (s : Solver) (x : UInt32) (W : Array WVec) :
    (setW s W).markEliminatedVariable x = setW (s.markEliminatedVariable x) W := by
  have := deactivate_w (s.setVarFlag x VarFlags.eliminated true) x W
  unfold setW at this ⊢
  unfold markEliminatedVariable
  dsimp only
  rw [show (({ s with watches := W } : Solver).setVarFlag x VarFlags.eliminated true) =
    { s.setVarFlag x VarFlags.eliminated true with watches := W } from rfl, this]
  rfl

theorem setVarFlag_w (s : Solver) (x : UInt32) (b : UInt32) (on : Bool) (W : Array WVec) :
    (setW s W).setVarFlag x b on = setW (s.setVarFlag x b on) W := rfl

theorem denseScan_w (s : Solver) (W : Array WVec) (c : Ref) (n : Lit) (i nf : Nat) (u : Lit) :
    (setW s W).denseScan c n i nf u = s.denseScan c n i nf u := by
  have ha : (setW s W).arena = s.arena := rfl
  have hv : ∀ y, (setW s W).value y = s.value y := fun _ => rfl
  fun_induction s.denseScan c n i nf u
  all_goals (rw [denseScan]; simp only [ha, hv]; simp_all +zetaDelta)
  all_goals (intro h; omega)

theorem hasTrueLit_w (s : Solver) (W : Array WVec) (c : Ref) (i : Nat) :
    (setW s W).hasTrueLit c i = s.hasTrueLit c i := by
  have ha : (setW s W).arena = s.arena := rfl
  have hv : ∀ y, (setW s W).value y = s.value y := fun _ => rfl
  fun_induction s.hasTrueLit c i
  all_goals (rw [hasTrueLit]; simp only [ha, hv]; simp_all +zetaDelta)
  all_goals (intro h; omega)

theorem denseWatchLoop_w (n : Lit) (ws : WVec) (W : Array WVec) (i : Nat) (s : Solver) :
    denseWatchLoop n ws i (setW s W) = ((denseWatchLoop n ws i s).1, setW (denseWatchLoop n ws i s).2 W) := by
  have hv : ∀ (t : Solver) y, (setW t W).value y = t.value y := fun _ _ => rfl
  have hf : ∀ (t : Solver) y, (setW t W).varFlags y = t.varFlags y := fun _ _ => rfl
  have ha : ∀ (t : Solver), (setW t W).arena = t.arena := fun _ => rfl
  have hp : ∀ (t : Solver), (setW t W).probing = t.probing := fun _ => rfl
  fun_induction denseWatchLoop n ws i s
  all_goals (rw [denseWatchLoop]; simp only [hv, hf, ha, hp, denseScan_w, fastBinaryAssign_w,
    markClauseAsGarbage_w, assignReference_w]; simp_all +zetaDelta)
  all_goals (intro h; omega)

/-! ### The `eliminated` flags -/

theorem elimF_markRemovedLiteral (s : Solver) (l : Lit) (v : Nat) :
    elimF (s.markRemovedLiteral l).flags v = elimF s.flags v :=
  elimF_of_fxS (fxS_markRemovedLiteral s l) v

theorem elimF_mcg (s : Solver) (r : Ref) (v : Nat) : elimF (s.markClauseAsGarbage r).flags v = elimF s.flags v :=
  elimF_of_fxS (markClauseAsGarbage_fxS s r) v

theorem elimF_assign (s : Solver) (p : Bool) (k : UInt32) (b : Bool) (u : Lit) (r : UInt32) (v : Nat) :
    elimF (s.assign p k b u r).flags v = elimF s.flags v := by
  rw [assign_flags_eq]
  split
  · exact elimF_markFixed s u v
  · rfl

theorem elimF_learnedUnit (s : Solver) (u : Lit) (v : Nat) : elimF (s.learnedUnit u).flags v = elimF s.flags v :=
  elimF_assign _ _ _ _ _ _ v

theorem elimF_fastBinaryAssign (s : Solver) (p : Bool) (k : UInt32) (u o : Lit) (v : Nat) :
    elimF (s.fastBinaryAssign p k u o).flags v = elimF s.flags v := by
  unfold Solver.fastBinaryAssign; split <;> exact elimF_assign _ _ _ _ _ _ v

theorem elimF_assignReference (s : Solver) (u : Lit) (r : Ref) (v : Nat) :
    elimF (s.assignReference u r).flags v = elimF s.flags v := by
  unfold Solver.assignReference; exact elimF_assign _ _ _ _ _ _ v

theorem elimF_deleteBinary (s : Solver) (a b : Lit) (v : Nat) : elimF (s.deleteBinary a b).flags v = elimF s.flags v := by
  show elimF (((s.markRemovedLiteral a).markRemovedLiteral b).decClause false true).flags v = _
  have : ∀ t : Solver, (t.decClause false true).flags = t.flags := fun t => by unfold decClause; rfl
  rw [this, elimF_markRemovedLiteral, elimF_markRemovedLiteral]

theorem learnedUnit_vars (s : Solver) (u : Lit) : (s.learnedUnit u).vars = s.vars :=
  (learnedUnit_side s u).2.2.2.2.2.2

theorem markRemovedLiteral_vars (s : Solver) (l : Lit) : (s.markRemovedLiteral l).vars = s.vars := by
  rw [markRemovedLiteral_shape]

theorem decClause_vars (s : Solver) (r b : Bool) : (s.decClause r b).vars = s.vars := by
  unfold decClause; split
  · rfl
  · split <;> rfl

theorem deleteBinary_vars (s : Solver) (a b : Lit) : (s.deleteBinary a b).vars = s.vars := by
  show (((s.markRemovedLiteral a).markRemovedLiteral b).decClause false true).vars = _
  rw [decClause_vars, markRemovedLiteral_vars, markRemovedLiteral_vars]

theorem fv_learnedUnit (s : Solver) (u : Lit) : fv (s.learnedUnit u) = (fv s).learnedUnit u :=
  fv_comm (f := fun t => t.learnedUnit u) (fun W => learnedUnit_w s u W) (elimF_learnedUnit s u) (learnedUnit_vars s u)

theorem fv_mcg (s : Solver) (r : Ref) : fv (s.markClauseAsGarbage r) = (fv s).markClauseAsGarbage r :=
  fv_comm (f := fun t => t.markClauseAsGarbage r) (fun W => markClauseAsGarbage_w s r W) (elimF_mcg s r) (mcg_vars s r)

theorem fv_deleteBinary (s : Solver) (a b : Lit) : fv (s.deleteBinary a b) = (fv s).deleteBinary a b :=
  fv_comm (f := fun t => t.deleteBinary a b) (fun W => deleteBinary_w s a b W) (elimF_deleteBinary s a b)
    (deleteBinary_vars s a b)

theorem fv_setVarFlag (s : Solver) (x : UInt32) (b : UInt32) (on : Bool) (hb : b &&& VarFlags.eliminated = 0) :
    fv (s.setVarFlag x b on) = (fv s).setVarFlag x b on :=
  fv_comm (f := fun t => t.setVarFlag x b on) (fun W => setVarFlag_w s x b on W) (elimF_setVarFlag s x b on hb) rfl

/-- Every field but the watch lists and the flags is a field of the view. -/
theorem fv_with (s : Solver) : fv s = { s with watches := (fv s).watches } := rfl

end View

end Solver
end LeanKissat
