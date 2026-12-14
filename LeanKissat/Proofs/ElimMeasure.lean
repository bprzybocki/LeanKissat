import LeanKissat.Proofs.ElimVarSpec

/-!
# The measure of the elimination loop

The elimination loop of a round (`elimLoop`) recurses on `elimMeasure`, ordered
lexicographically: the free trail slots plus the variables that are not eliminated
(`elimSlots`), the live large clauses (`liveClauses`), the size of the schedule. Every iteration
pops a variable from the schedule, which decreases the last component. An eliminating iteration
then

* eliminates the pivot, which decreases the first component (`SlotFr`: the trail and the eliminated
  variables only grow, the number of variables is kept), or
* fails and assigns a unit, which takes a trail slot (the trail stays below the number of
  variables), or
* fails without a unit. Then the flush of the units does nothing, and the attempt removes a
  clause that was live before it, or pushes no variable on the schedule (`KFr`): a variable is
  pushed only when a large clause with it is removed (`eliminate_clause`). The satisfied binary
  clauses removed by `occurrences_literal` push no variable, since their true literal is fixed.

The tests of C stay as they are; this file proves `elim_dec`, the fact of `LoopHooks.dec`.
-/

namespace LeanKissat
namespace Solver

/-! ### Counting -/

theorem countP_le_of {α : Type} (l : List α) (p q : α → Bool) (h : ∀ x ∈ l, p x = true → q x = true) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.countP_cons]
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x List.mem_cons_self
    cases hp : p x <;> cases hq : q x <;> simp_all
    omega

theorem countP_lt_of {α : Type} (l : List α) (p q : α → Bool) (h : ∀ x ∈ l, p x = true → q x = true)
    {y : α} (hy : y ∈ l) (hq : q y = true) (hp : p y = false) : l.countP p < l.countP q := by
  induction l with
  | nil => simp at hy
  | cons x l ih =>
    simp only [List.countP_cons]
    have hle := countP_le_of l p q (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have hx := h x List.mem_cons_self
    rcases List.mem_cons.mp hy with rfl | hy'
    · rw [hp, hq]; simp; omega
    · have := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) hy'
      cases hpx : p x <;> cases hqx : q x <;> simp_all
      omega

theorem nonElim_eq (f : U32Vec) (v : Nat) : (f.get! v &&& VarFlags.eliminated == 0) = !elimF f v := by
  unfold elimF; simp only [bne, Bool.not_not]

/-! ### The frame of the first component -/

/-- `b` keeps the number of variables, the trail and the eliminated variables of `a`. -/
structure SlotFr (a b : Solver) : Prop where
  vars : b.vars = a.vars
  trail : a.asg.trail.size ≤ b.asg.trail.size
  elim : ∀ v, elimF a.flags v = true → elimF b.flags v = true
  fsize : b.flags.size = a.flags.size

theorem SlotFr.refl (a : Solver) : SlotFr a a := ⟨rfl, Nat.le_refl _, fun _ h => h, rfl⟩

theorem SlotFr.trans {a b c : Solver} (h1 : SlotFr a b) (h2 : SlotFr b c) : SlotFr a c :=
  ⟨h2.vars.trans h1.vars, Nat.le_trans h1.trail h2.trail, fun v h => h2.elim v (h1.elim v h),
    h2.fsize.trans h1.fsize⟩

theorem SlotFr.of_eq {a b : Solver} (hv : b.vars = a.vars) (ha : b.asg = a.asg)
    (hf : ∀ v, elimF b.flags v = elimF a.flags v) (hs : b.flags.size = a.flags.size) : SlotFr a b :=
  ⟨hv, by rw [ha]; exact Nat.le_refl _, fun v h => by rw [hf]; exact h, hs⟩

theorem SlotFr.same {a b : Solver} (hv : b.vars = a.vars) (ha : b.asg = a.asg) (hf : b.flags = a.flags) : SlotFr a b :=
  SlotFr.of_eq hv ha (fun v => by rw [hf]) (by rw [hf])

theorem SlotFr.of_fxS {a b : Solver} (hv : b.vars = a.vars) (ha : b.asg = a.asg) (hf : fxS b.flags = fxS a.flags) :
    SlotFr a b :=
  SlotFr.of_eq hv ha (elimF_of_fxS hf) (congrArg Prod.snd hf)

theorem SlotFr.sched {a b : Solver} (h : SchedOnly b a) : SlotFr a b := by
  obtain ⟨hp, rfl⟩ := h; exact ⟨rfl, Nat.le_refl _, fun _ h => h, rfl⟩

theorem SlotFr.slots {a b : Solver} (h : SlotFr a b) : b.elimSlots ≤ a.elimSlots := by
  unfold elimSlots
  rw [h.vars]
  have h1 := h.trail
  have h2 := countP_le_of (List.range a.vars.toNat) (fun v => b.flags.get! v &&& VarFlags.eliminated == 0)
    (fun v => a.flags.get! v &&& VarFlags.eliminated == 0) (fun v _ hv => by
      rw [nonElim_eq] at hv ⊢
      cases e : elimF a.flags v
      · rfl
      · rw [h.elim v e] at hv; simp at hv)
  omega

/-- A new unit (with the trail below the number of variables) decreases the first component. -/
theorem SlotFr.slots_trail {a b : Solver} (h : SlotFr a b) (ht : a.asg.trail.size < b.asg.trail.size)
    (hb : b.asg.trail.size ≤ b.vars.toNat) : b.elimSlots < a.elimSlots := by
  unfold elimSlots
  rw [h.vars] at hb ⊢
  have h2 := countP_le_of (List.range a.vars.toNat) (fun v => b.flags.get! v &&& VarFlags.eliminated == 0)
    (fun v => a.flags.get! v &&& VarFlags.eliminated == 0) (fun v _ hv => by
      rw [nonElim_eq] at hv ⊢
      cases e : elimF a.flags v
      · rfl
      · rw [h.elim v e] at hv; simp at hv)
  omega

/-- A newly eliminated variable decreases the first component. -/
theorem SlotFr.slots_elim {a b : Solver} (h : SlotFr a b) {v : Nat} (hv : v < a.vars.toNat) (ha : elimF a.flags v = false)
    (hb : elimF b.flags v = true) : b.elimSlots < a.elimSlots := by
  unfold elimSlots
  rw [h.vars]
  have h1 := h.trail
  have h2 := countP_lt_of (List.range a.vars.toNat) (fun v => b.flags.get! v &&& VarFlags.eliminated == 0)
    (fun v => a.flags.get! v &&& VarFlags.eliminated == 0) (fun v _ hv => by
      rw [nonElim_eq] at hv ⊢
      cases e : elimF a.flags v
      · rfl
      · rw [h.elim v e] at hv; simp at hv) (List.mem_range.mpr hv)
    (by rw [nonElim_eq, ha]; rfl) (by rw [nonElim_eq, hb]; rfl)
  omega

/-! ### Flag updates -/

theorem elimF_set (f : U32Vec) (i : Nat) (x : UInt32)
    (hx : x &&& VarFlags.eliminated = f.get! i &&& VarFlags.eliminated) (v : Nat) :
    elimF (f.set! i x) v = elimF f v := by
  unfold elimF
  rw [U32Vec.get!_set!]
  split
  · rename_i h; rw [← h.1, hx]
  · rfl

theorem elimF_setVarFlag (s : Solver) (idx : UInt32) (b : UInt32) (on : Bool)
    (hb : b &&& VarFlags.eliminated = 0) (v : Nat) :
    elimF (s.setVarFlag idx b on).flags v = elimF s.flags v := by
  unfold setVarFlag
  apply elimF_set
  unfold varFlags
  generalize s.flags.get! idx.toNat = w
  revert hb; unfold VarFlags.eliminated; intro hb
  cases on
  · show (w &&& ~~~b) &&& 16 = w &&& 16; bv_k
  · show (w ||| b) &&& 16 = w &&& 16; bv_k

theorem slotFr_setVarFlag (s : Solver) (idx : UInt32) (b : UInt32) (on : Bool) (hb : b &&& VarFlags.eliminated = 0) :
    SlotFr s (s.setVarFlag idx b on) :=
  SlotFr.of_eq rfl rfl (elimF_setVarFlag s idx b on hb) rfl

theorem deactivate_flags (t : Solver) (i : UInt32) :
    (t.deactivateVariable i).flags = (t.setVarFlag i VarFlags.active false).flags := by
  unfold deactivateVariable; dsimp only; split <;> rfl

theorem deactivate_asg (t : Solver) (i : UInt32) : (t.deactivateVariable i).asg = t.asg := by
  unfold deactivateVariable; dsimp only; split <;> rfl

theorem elimF_markFixed (s : Solver) (lit : Lit) (v : Nat) :
    elimF (s.markFixedLiteral lit).flags v = elimF s.flags v := by
  have e := fun t => deactivate_flags t (IDX lit)
  have e2 : (s.markFixedLiteral lit).flags = ((s.setVarFlag (IDX lit) VarFlags.fixed true).deactivateVariable (IDX lit)).flags := rfl
  rw [e2, e, elimF_setVarFlag _ _ _ _ (by decide), elimF_setVarFlag _ _ _ _ (by decide)]

theorem deactivate_vars (t : Solver) (i : UInt32) : (t.deactivateVariable i).vars = t.vars := by
  unfold deactivateVariable; dsimp only; split <;> rfl

theorem markFixed_vars (s : Solver) (lit : Lit) : (s.markFixedLiteral lit).vars = s.vars :=
  deactivate_vars _ _

theorem setVarFlag_fsize (s : Solver) (idx : UInt32) (b : UInt32) (on : Bool) :
    (s.setVarFlag idx b on).flags.size = s.flags.size := U32Vec.size_set! _ _ _

theorem markFixed_fsize (s : Solver) (lit : Lit) : (s.markFixedLiteral lit).flags.size = s.flags.size := by
  have e2 : (s.markFixedLiteral lit).flags = ((s.setVarFlag (IDX lit) VarFlags.fixed true).deactivateVariable (IDX lit)).flags := rfl
  rw [e2, deactivate_flags, setVarFlag_fsize, setVarFlag_fsize]

theorem slotFr_assign (s : Solver) (p : Bool) (k : UInt32) (b : Bool) (u : Lit) (r : UInt32) :
    SlotFr s (s.assign p k b u r) := by
  refine ⟨?_, ?_, fun v h => ?_, ?_⟩
  · unfold Solver.assign; split
    · exact markFixed_vars s u
    · rfl
  · rw [assign_asg_eq]
    show s.asg.trail.size ≤ (s.asg.trail.push u).size
    simp
  · rw [assign_flags_eq]
    split
    · rw [elimF_markFixed]; exact h
    · exact h
  · rw [assign_flags_eq]
    split
    · exact markFixed_fsize s u
    · rfl

theorem slotFr_fastBinaryAssign (s : Solver) (p : Bool) (k : UInt32) (u o : Lit) :
    SlotFr s (s.fastBinaryAssign p k u o) := by
  unfold Solver.fastBinaryAssign; split <;> exact slotFr_assign _ _ _ _ _ _

theorem slotFr_assignReference (s : Solver) (u : Lit) (r : Ref) : SlotFr s (s.assignReference u r) := by
  unfold Solver.assignReference; exact slotFr_assign _ _ _ _ _ _

theorem slotFr_learnedUnit (s : Solver) (u : Lit) : SlotFr s (s.learnedUnit u) := by
  unfold Solver.learnedUnit Solver.assignUnit; exact slotFr_assign _ _ _ _ _ _

theorem slotFr_markRemovedLiteral (s : Solver) (l : Lit) : SlotFr s (s.markRemovedLiteral l) := by
  refine SlotFr.of_fxS ?_ ?_ (fxS_markRemovedLiteral s l)
  · unfold Solver.markRemovedLiteral Solver.setVarFlag; dsimp only; split
    · rfl
    · split <;> rfl
  · unfold Solver.markRemovedLiteral Solver.setVarFlag; dsimp only; split
    · rfl
    · split <;> rfl

theorem slotFr_markRemovedLiterals (L : List Lit) : ∀ s : Solver, SlotFr s (L.foldl Solver.markRemovedLiteral s) := by
  induction L with
  | nil => intro s; exact SlotFr.refl s
  | cons x xs ih => intro s; exact (slotFr_markRemovedLiteral s x).trans (ih _)

theorem slotFr_markAddedLiteral (s : Solver) (l : Lit) : SlotFr s (s.markAddedLiteral l) :=
  SlotFr.of_fxS rfl rfl (fxS_markAddedLiteral s l)

theorem slotFr_markAddedLiterals (L : List Lit) : ∀ s : Solver, SlotFr s (L.foldl Solver.markAddedLiteral s) := by
  induction L with
  | nil => intro s; exact SlotFr.refl s
  | cons x xs ih => intro s; exact (slotFr_markAddedLiteral s x).trans (ih _)

theorem slotFr_markClauseAsGarbage (s : Solver) (r : Ref) : SlotFr s (s.markClauseAsGarbage r) :=
  SlotFr.of_fxS (mcg_vars s r) (mcg_asg s r) (markClauseAsGarbage_fxS s r)

theorem slotFr_eliminateClause (s : Solver) (r : Ref) (l : Lit) : SlotFr s (s.eliminateClause r l) :=
  (slotFr_markClauseAsGarbage s r).trans (SlotFr.sched (updateAfterRemovingClause_sched _ r l))

theorem slotFr_decClause (s : Solver) (r b : Bool) : SlotFr s (s.decClause r b) := by
  unfold decClause; split
  · exact SlotFr.same rfl rfl rfl
  · split <;> exact SlotFr.same rfl rfl rfl

theorem slotFr_deleteBinary (s : Solver) (a b : Lit) : SlotFr s (s.deleteBinary a b) := by
  have e : s.deleteBinary a b = ((s.markRemovedLiteral a).markRemovedLiteral b).decClause false true := rfl
  rw [e]
  exact ((slotFr_markRemovedLiteral s a).trans (slotFr_markRemovedLiteral _ b)).trans (slotFr_decClause _ _ _)

theorem slotFr_eliminateBinary (s : Solver) (a b : Lit) : SlotFr s (s.eliminateBinary a b) := by
  have e : s.eliminateBinary a b = ((s.disconnectBinary b a).deleteBinary a b).updateAfterRemovingVariable (IDX b) := rfl
  rw [e]
  exact (SlotFr.same rfl rfl rfl : SlotFr s (s.disconnectBinary b a)).trans
    ((slotFr_deleteBinary (s.disconnectBinary b a) a b).trans (SlotFr.sched (updateAfterRemovingVariable_sched _ _)))

theorem slotFr_modifyWatches (s : Solver) (l : Lit) (f : WVec → WVec) : SlotFr s (s.modifyWatches l f) :=
  SlotFr.same rfl rfl rfl

theorem slotFr_markEliminated (s : Solver) (idx : UInt32) :
    SlotFr s (s.markEliminatedVariable idx) ∧
      (idx.toNat < s.flags.size → elimF (s.markEliminatedVariable idx).flags idx.toNat = true) := by
  have e : (s.markEliminatedVariable idx).flags =
      ((s.setVarFlag idx VarFlags.eliminated true).setVarFlag idx VarFlags.active false).flags := by
    rw [← deactivate_flags]; rfl
  have hf : ∀ v, elimF (s.markEliminatedVariable idx).flags v = elimF (s.setVarFlag idx VarFlags.eliminated true).flags v := by
    intro v; rw [e, elimF_setVarFlag _ _ _ _ (by decide)]
  have hs : ∀ v, elimF (s.setVarFlag idx VarFlags.eliminated true).flags v =
      if idx.toNat = v ∧ v < s.flags.size then true else elimF s.flags v := by
    intro v
    unfold setVarFlag elimF
    simp only [ite_true]
    rw [U32Vec.get!_set!]
    split
    · unfold varFlags; generalize s.flags.get! idx.toNat = w; unfold VarFlags.eliminated
      have : (w ||| 16) &&& 16 = 16 := by bv_k
      rw [this]; rfl
    · rfl
  refine ⟨⟨deactivate_vars _ _, ?_, fun v h => ?_, by rw [e, setVarFlag_fsize, setVarFlag_fsize]⟩, fun hl => ?_⟩
  · show s.asg.trail.size ≤ ((s.setVarFlag idx VarFlags.eliminated true).deactivateVariable idx).asg.trail.size
    rw [deactivate_asg]; exact Nat.le_refl _
  · rw [hf, hs]; split
    · rfl
    · exact h
  · rw [hf, hs, ite_eq_left ⟨rfl, hl⟩]

/-! ### Dense propagation and the flush of the units -/

theorem slotFr_dwl (n : Lit) (ws : WVec) (j : Nat) (t : Solver) : SlotFr t (denseWatchLoop n ws j t).2 := by
  fun_induction denseWatchLoop n ws j t
  all_goals first
    | exact SlotFr.refl _
    | (rename_i ih; first
        | exact ih
        | exact (slotFr_fastBinaryAssign _ _ _ _ _).trans ih
        | exact (slotFr_markClauseAsGarbage _ _).trans ih
        | exact (slotFr_assignReference _ _ _).trans ih)

theorem slotFr_dpl (bound : Nat) (t : Solver) (i : Nat) : SlotFr t (densePropagateLoopG bound t i).2.1 := by
  fun_induction densePropagateLoopG bound t i
  · rename_i t _ _ lit res t' he _
    have := slotFr_dwl (NOT lit) (t.watchesOf (NOT lit)) 0 t
    unfold densePropagateLiteral at he; rw [he] at this; exact this
  · rename_i t _ _ lit res t' he _ ih
    have := slotFr_dwl (NOT lit) (t.watchesOf (NOT lit)) 0 t
    unfold densePropagateLiteral at he; rw [he] at this; exact this.trans ih
  · exact SlotFr.refl _

theorem slotFr_densePropagate (t : Solver) : SlotFr t t.densePropagateG.2 := by
  unfold densePropagateG
  dsimp only
  have := slotFr_dpl t.vars.toNat t t.propagate
  generalize densePropagateLoopG t.vars.toNat t t.propagate = r at this ⊢
  obtain ⟨res, t1, i⟩ := r
  have h2 : SlotFr t1 (ADD! ({ t1 with propagate := i } : Solver) propagations (UInt64.ofNat (i - t.propagate))) :=
    SlotFr.same rfl rfl rfl
  split
  · exact (this.trans h2).trans (SlotFr.same rfl rfl rfl)
  · exact this.trans h2

theorem slotFr_fuw (unit : Lit) (ws : WVec) (p : Nat) (out : Array UInt32) (s : Solver) :
    SlotFr s (flushUnitWatches unit ws p out s).2 := by
  fun_induction flushUnitWatches unit ws p out s
  · rename_i t _ _ _ _ t' ih
    refine SlotFr.trans ?_ ih
    show SlotFr t (if _ then _ else t)
    split
    · exact SlotFr.sched (updateAfterRemovingVariable_sched t _)
    · exact SlotFr.refl t
  · rename_i t _ _ _ _ t' ih
    refine SlotFr.trans ?_ ih
    show SlotFr t (if _ then t.eliminateClause _ unit else t)
    split
    · exact slotFr_eliminateClause _ _ _
    · exact SlotFr.refl t
  · exact SlotFr.refl _

theorem slotFr_ful (e : Nat) (i : Nat) (t : Solver) : SlotFr t (flushUnitsLoop e i t) := by
  fun_induction flushUnitsLoop e i t
  · rename_i ih; exact ih
  · rename_i i t hi u ws hz out t1 hfu t2 ih
    refine SlotFr.trans ?_ ih
    have h1 := slotFr_fuw u ws 0 #[] t
    rw [hfu] at h1
    show SlotFr t (if out.size == ws.size then t1 else t1.modifyWatches u (fun _ => ⟨out⟩))
    split
    · exact h1
    · exact h1.trans (slotFr_modifyWatches _ _ _)
  · exact SlotFr.refl _

theorem slotFr_flush (W : Solver) : SlotFr W W.flushUnitsWhileConnectedG := by
  unfold flushUnitsWhileConnectedG
  dsimp only
  split
  · exact SlotFr.refl W
  · have h1 := slotFr_densePropagate W
    generalize W.densePropagateG = r at h1 ⊢
    obtain ⟨res, t⟩ := r
    cases res
    · exact h1
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      exact h1.trans (slotFr_ful _ _ _)

/-! ### Connecting the resolvents and weakening -/

theorem SlotFr.upd {a b c : Solver} (h : SlotFr a b) (hv : c.vars = b.vars) (ha : c.asg = b.asg)
    (hf : c.flags = b.flags) : SlotFr a c :=
  h.trans (SlotFr.same hv ha hf)

theorem slotFr_newLargeClause (s : Solver) (o r : Bool) (g : UInt32) (lits : U32Vec) :
    SlotFr s (s.newLargeClause o r g lits).2 := by
  unfold newLargeClause
  dsimp only
  split
  · exact SlotFr.same rfl rfl rfl
  · rename_i res b _
    dsimp only
    have hX : SlotFr s (if ({ s with arena := b } : Solver).watching = true then
        ({ s with arena := b } : Solver).watchReference (lits.get! 0) (lits.get! 1) res
        else ({ s with arena := b } : Solver).connectClause res) := by
      split
      · exact SlotFr.same rfl rfl rfl
      · rw [connectClause_eq]; exact SlotFr.same rfl rfl rfl
    generalize (if ({ s with arena := b } : Solver).watching = true then
        ({ s with arena := b } : Solver).watchReference (lits.get! 0) (lits.get! 1) res
        else ({ s with arena := b } : Solver).connectClause res) = X at hX ⊢
    split
    · split
      · exact hX.upd rfl rfl rfl
      · exact hX.upd rfl rfl rfl
    · have := slotFr_markAddedLiterals lits.toArray.toList X
      unfold markAddedLiterals
      rw [← Array.foldl_toList]
      exact (hX.trans this).upd rfl rfl rfl

theorem slotFr_newBinaryClauseAux (s : Solver) (o w : Bool) (a b : Lit) :
    SlotFr s (s.newBinaryClauseAux o w a b) := by
  unfold newBinaryClauseAux
  split
  · exact ((SlotFr.same rfl rfl rfl : SlotFr s (s.watchBinary a b)).trans
      ((slotFr_markAddedLiteral _ a).trans (slotFr_markAddedLiteral _ b))).upd rfl rfl rfl
  · exact ((slotFr_markAddedLiteral _ a).trans (slotFr_markAddedLiteral _ b)).upd rfl rfl rfl

theorem slotFr_newClause (s : Solver) (o r : Bool) (g : UInt32) (lits : U32Vec) :
    SlotFr s (s.newClause o r g lits).2 := by
  unfold newClause
  split
  · exact slotFr_newBinaryClauseAux _ _ _ _ _
  · exact slotFr_newLargeClause _ _ _ _ _

theorem slotFr_crl (res : Array Lit) (i : Nat) (sat : Bool) (s : Solver) :
    SlotFr s (connectResolventsLoop res i sat s) := by
  fun_induction connectResolventsLoop res i sat s
  all_goals first
    | exact SlotFr.refl _
    | exact SlotFr.same rfl rfl rfl
    | (rename_i ih; refine SlotFr.trans ?_ ih; first
        | exact SlotFr.refl _
        | exact SlotFr.same rfl rfl rfl
        | exact (slotFr_learnedUnit _ _).upd rfl rfl rfl
        | (rename_i s0 _ _ _ _ _ _ _ _ s1 hn s2
           have h1 := slotFr_newClause s0 false false 0 s0.clause
           unfold newIrredundantClause at hn
           rw [hn] at h1
           exact (h1.trans (SlotFr.sched (updateAfterAddingStack_sched s1 _))).upd rfl rfl rfl))

theorem slotFr_connectResolvents (s : Solver) (res : Array Lit) : SlotFr s (s.connectResolvents res) :=
  slotFr_crl res 0 false s

theorem slotFr_foldl {α : Type} (f : Solver → α → Solver) (hf : ∀ t a, SlotFr t (f t a)) :
    ∀ (L : List α) (t : Solver), SlotFr t (L.foldl f t) := by
  intro L
  induction L with
  | nil => intro t; exact SlotFr.refl t
  | cons a L ih => intro t; exact (hf t a).trans (ih (f t a))

theorem slotFr_pushClauseLiteral (s : Solver) (l : Lit) : SlotFr s (s.pushClauseLiteral l) := by
  unfold pushClauseLiteral; split
  · exact SlotFr.refl s
  · exact SlotFr.same rfl rfl rfl

theorem slotFr_weakenBinary (s : Solver) (a b : Lit) : SlotFr s (s.weakenBinary a b) :=
  (SlotFr.same rfl rfl rfl : SlotFr s (s.pushWitnessLiteral a)).trans (slotFr_pushClauseLiteral _ b)

theorem slotFr_weakenClause (s : Solver) (l : Lit) (c : Ref) : SlotFr s (s.weakenClause l c) := by
  unfold weakenClause
  rw [← Array.foldl_toList]
  refine (SlotFr.same rfl rfl rfl : SlotFr s (s.pushWitnessLiteral l)).trans (slotFr_foldl _ ?_ _ _)
  intro t a; split
  · exact slotFr_pushClauseLiteral t a
  · exact SlotFr.refl t

theorem slotFr_weakenLoop (lit : Lit) (push : Bool) (ws : WVec) (p : Nat) (s : Solver) :
    SlotFr s (weakenLoop lit push ws p s) := by
  fun_induction weakenLoop lit push ws p s
  · rename_i _ t _ _ _ o t' ih
    refine SlotFr.trans ?_ ih
    refine SlotFr.trans (b := t') ?_ (slotFr_eliminateBinary _ _ _)
    show SlotFr t (if _ : _ then _ else t)
    split
    · exact slotFr_weakenBinary _ _ _
    · exact SlotFr.refl t
  · rename_i ih; exact ih
  · rename_i _ t _ _ _ c _ t' ih
    refine SlotFr.trans ?_ ih
    refine SlotFr.trans (b := t') ?_ (slotFr_eliminateClause _ _ _)
    show SlotFr t (if _ : _ then _ else t)
    split
    · exact slotFr_weakenClause _ _ _
    · exact SlotFr.refl t
  · exact SlotFr.refl _

theorem slotFr_weakenClausesG (s : Solver) (lit : Lit) : SlotFr s (s.weakenClausesG lit) := by
  unfold weakenClausesG
  dsimp only
  have h1 := (slotFr_weakenLoop lit true (s.watchesOf lit) 0 s).trans
    (slotFr_modifyWatches _ lit (fun _ => WVec.empty))
  generalize (weakenLoop lit true (s.watchesOf lit) 0 s).modifyWatches lit (fun _ => WVec.empty) = s1 at h1 ⊢
  have h2 := h1.trans (slotFr_weakenLoop (NOT lit) (!(s1.options.incremental == 0)) (s1.watchesOf (NOT lit)) 0 s1)
  generalize weakenLoop (NOT lit) (!(s1.options.incremental == 0)) (s1.watchesOf (NOT lit)) 0 s1 = s2 at h2 ⊢
  refine SlotFr.trans ?_ (slotFr_flush _)
  refine SlotFr.trans ?_ (slotFr_modifyWatches _ _ _)
  refine h2.trans ?_
  split
  · exact SlotFr.same rfl rfl rfl
  · exact SlotFr.refl _

/-! ### The frame of a failed elimination -/

theorem fixF_of_fxS {f f' : U32Vec} (h : fxS f' = fxS f) (v : Nat) : fixF f' v = fixF f v := by
  have := congrArg (fun p => (p.1 v).1) h; exact this

theorem live_le_of_gset {a b : Arena} (hl : a.Layout) (h : GSet a b) :
    (b.chain 0 b.sizeWards).countP (fun r => !b.garbage r) ≤ (a.chain 0 a.sizeWards).countP (fun r => !a.garbage r) := by
  rw [h.chain hl]
  apply countP_le_of
  intro x hx hb
  cases e : a.garbage x
  · rfl
  · rw [(h.flags hx).2.2 e] at hb; simp at hb

theorem live_lt_of_gset {a b : Arena} (hl : a.Layout) (h : GSet a b) {r : Ref} (hr : r ∈ a.chain 0 a.sizeWards)
    (ha : a.garbage r = false) (hb : b.garbage r = true) :
    (b.chain 0 b.sizeWards).countP (fun r => !b.garbage r) < (a.chain 0 a.sizeWards).countP (fun r => !a.garbage r) := by
  rw [h.chain hl]
  refine countP_lt_of _ _ _ (fun x hx hb' => ?_) hr (by rw [ha]; rfl) (by rw [hb]; rfl)
  cases e : a.garbage x
  · rfl
  · rw [(h.flags hx).2.2 e] at hb'; simp at hb'

/-- `s` keeps the slots and the propagation position of `b`, only sets garbage bits, and has fewer
  live clauses or no larger schedule. -/
structure KFr (b s : Solver) : Prop where
  slot : SlotFr b s
  gset : GSet b.arena s.arena
  prop : s.propagate = b.propagate
  dec : s.liveClauses < b.liveClauses ∨ s.schedule.sizeHeap ≤ b.schedule.sizeHeap

theorem KFr.refl (b : Solver) : KFr b b := ⟨SlotFr.refl b, GSet.refl _, rfl, Or.inr (Nat.le_refl _)⟩

theorem KFr.trans {a b c : Solver} (hl : a.arena.Layout) (h1 : KFr a b) (h2 : KFr b c) : KFr a c := by
  have l1 : b.liveClauses ≤ a.liveClauses := live_le_of_gset hl h1.gset
  have l2 : c.liveClauses ≤ b.liveClauses := live_le_of_gset (h1.gset.layout hl) h2.gset
  refine ⟨h1.slot.trans h2.slot, GSet.trans hl h1.gset h2.gset, h2.prop.trans h1.prop, ?_⟩
  rcases h2.dec with d2 | d2
  · exact Or.inl (by omega)
  rcases h1.dec with d1 | d1
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- A step that keeps the arena, the propagation position and does not grow the schedule. -/
theorem KFr.step {b t t' : Solver} (h : KFr b t) (h1 : SlotFr t t') (ha : t'.arena = t.arena)
    (hp : t'.propagate = t.propagate) (hs : t'.schedule.sizeHeap ≤ t.schedule.sizeHeap) : KFr b t' := by
  have hl : t'.liveClauses = t.liveClauses := by unfold liveClauses; rw [ha]
  refine ⟨h.slot.trans h1, by rw [ha]; exact h.gset, hp.trans h.prop, ?_⟩
  rcases h.dec with d | d
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem KFr.upd {b t t' : Solver} (h : KFr b t) (hv : t'.vars = t.vars) (hasg : t'.asg = t.asg)
    (hf : t'.flags = t.flags) (ha : t'.arena = t.arena) (hp : t'.propagate = t.propagate)
    (hs : t'.schedule = t.schedule) : KFr b t' :=
  h.step ((SlotFr.refl t).upd hv hasg hf) ha hp (by rw [hs]; exact Nat.le_refl _)

theorem eliminateClause_eq (t : Solver) (c : Ref) (l : Lit) :
    ∃ hp : Heap, t.eliminateClause c l =
      ({ t with
        flags := (t.markClauseAsGarbage c).flags, stats := (t.markClauseAsGarbage c).stats
        arena := t.arena.setGarbage c true, schedule := hp } : Solver) := by
  obtain ⟨hp, he⟩ := updateAfterRemovingClause_sched (t.markClauseAsGarbage c) c l
  refine ⟨hp, ?_⟩
  show (t.markClauseAsGarbage c).updateAfterRemovingClause c l = _
  rw [he, markClauseAsGarbage_shape t c]

/-- Removing a clause that was live at the base. -/
theorem KFr.kill {b t : Solver} (hl : b.arena.Layout) (h : KFr b t) {c : Ref} (hc : b.LiveRef c) (l : Lit) :
    KFr b (t.eliminateClause c l) := by
  have hlt := h.gset.layout hl
  have hct : c ∈ t.arena.chain 0 t.arena.sizeWards := by rw [h.gset.chain hl]; exact hc.1
  obtain ⟨G1, G2, -⟩ := setGarbage_gset hlt hct
  have hs := slotFr_eliminateClause t c l
  obtain ⟨hp, he⟩ := eliminateClause_eq t c l
  rw [he] at hs ⊢
  have G : GSet b.arena (t.arena.setGarbage c true) := GSet.trans hl h.gset G1
  exact ⟨h.slot.trans hs, G, h.prop, Or.inl (live_lt_of_gset hl G hc.1 hc.2 G2)⟩

/-- `KFr` with the watches of the base (the gates and the resolution do not change the watches). -/
def KW (b s : Solver) : Prop := KFr b s ∧ s.watches = b.watches

theorem KW.upd {b t t' : Solver} (h : KW b t) (hv : t'.vars = t.vars) (hasg : t'.asg = t.asg)
    (hf : t'.flags = t.flags) (ha : t'.arena = t.arena) (hp : t'.propagate = t.propagate)
    (hs : t'.schedule = t.schedule) (hw : t'.watches = t.watches) : KW b t' :=
  ⟨h.1.upd hv hasg hf ha hp hs, hw.trans h.2⟩

theorem KW.kill {b t : Solver} (hl : b.arena.Layout) (h : KW b t) {c : Ref} (hc : b.LiveRef c) (l : Lit) :
    KW b (t.eliminateClause c l) :=
  ⟨h.1.kill hl hc l, (eliminateClause_watches t c l).trans h.2⟩

theorem KW.wof {b t : Solver} (h : KW b t) (l : Lit) : t.watchesOf l = b.watchesOf l := by
  unfold Solver.watchesOf; rw [h.2]

/-- The large clauses of the watches of `l` are live at the base. -/
def LW (b : Solver) (l : Lit) : Prop :=
  ∀ w ∈ (b.watchesOf l).data.toList, watchIsBinary w = false → b.LiveRef (watchRef w)

/-! ### The occurrences schedule no variable -/

section Occ
variable {Φ : (Nat → Bool) → Prop}

/-- True literals are fixed (all assignments are at the root). -/
theorem DI.fix_of_true {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (D : DI Φ S P conn t) {x : Lit}
    (hx : vPos (t.value x) = true) : fixF t.flags (IDX x).toNat = true := by
  have ht : t.IsTrue x := (vpos_val D.core x).mp hx
  have hv : t.ValidLit x := ReasonSizes.valid (s := dsh t) D.shd.inv.rsizes ht
  have ha := asgF_of_true D.core ht
  have hl := D.lvl0 ht
  have hA : ActF t.flags t.asg t.vars.toNat := D.shd.act.core
  refine (hA.fixd _ hv).mpr ⟨ha, ?_⟩
  unfold lvl at hl
  exact UInt32.toNat_inj.mp (by rw [hl]; rfl)

theorem eliminateBinary_sched_fixed (s : Solver) (a b : Lit) (hf : fixF s.flags (IDX b).toNat = true) :
    (s.eliminateBinary a b).schedule = s.schedule := by
  have e : s.eliminateBinary a b = ((s.disconnectBinary b a).deleteBinary a b).updateAfterRemovingVariable (IDX b) := rfl
  rw [e]
  generalize hu : s.disconnectBinary b a = u
  have hu' : u = { s with watches := s.watches.modify b.toNat (removeFromVector · (binaryWatch a)) } := by
    rw [← hu]; rfl
  obtain ⟨f, st, d1, -, d3⟩ := deleteBinary_fs u a b
  have hsch : (u.deleteBinary a b).schedule = s.schedule := by rw [d1, hu']
  have hfx : fixF (u.deleteBinary a b).flags (IDX b).toNat = true := by
    rw [d1]; show fixF f _ = true; rw [fixF_of_fxS d3, hu']; exact hf
  unfold updateAfterRemovingVariable
  split
  · exact hsch
  split
  · exact hsch
  · rename_i h; exact absurd hfx h

theorem occLoop_sched (lit : Lit) (clslim : Nat) (ws : WVec) (p : Nat) (out : Array UInt32) (res : UInt32) (s : Solver)
    (hfx : ∀ x, vPos (s.value x) = true → fixF s.flags (IDX x).toNat = true) :
    (occLoop lit clslim ws p out res s).2.2.2.schedule = s.schedule := by
  fun_induction occLoop lit clslim ws p out res s
  · rename_i t _ _ _ o hv ih
    have hf := hfx o hv
    obtain ⟨F, St, H, hsh, -, hF⟩ := eliminateBinary_shape t lit o
    refine (ih (fun x hx => ?_)).trans (eliminateBinary_sched_fixed t lit o hf)
    rw [hsh] at hx ⊢; show fixF F _ = true; rw [fixF_of_fxS hF]; exact hfx x hx
  all_goals first | rfl | (rename_i ih; exact ih hfx)

theorem occurrencesLiteral_sched (s : Solver) (lit : Lit) (upd : Bool)
    (hfx : ∀ x, vPos (s.value x) = true → fixF s.flags (IDX x).toNat = true) :
    (s.occurrencesLiteral lit upd).2.2.schedule = s.schedule := by
  unfold occurrencesLiteral
  dsimp only
  split
  · rfl
  have := occLoop_sched lit s.options.eliminateclslim (s.watchesOf lit) 0 #[] 0 s hfx
  generalize occLoop lit s.options.eliminateclslim (s.watchesOf lit) 0 #[] 0 s = r at this ⊢
  obtain ⟨r1, p', out', s'⟩ := r
  dsimp only at this ⊢
  cases r1 <;> dsimp only <;> split <;> exact this

theorem kfr_occ {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} (D : DI Φ S P conn s) {lit : Lit}
    (hv : s.ValidLit lit) (upd : Bool) : KFr s (s.occurrencesLiteral lit upd).2.2 := by
  obtain ⟨-, O⟩ := occurrencesLiteral_spec D hv upd
  have hs := occurrencesLiteral_sched s lit upd (fun x hx => D.fix_of_true hx)
  exact ⟨SlotFr.of_fxS O.vars O.asg O.fx, by rw [O.arena]; exact GSet.refl _, O.prop,
    Or.inr (by unfold Heap.sizeHeap; rw [hs]; exact Nat.le_refl _)⟩

end Occ

/-! ### The gates -/

theorem markBinaries_marks (s : Solver) (lit : Lit) :
    (s.markBinaries lit).2 = { s with marks := (s.markBinaries lit).2.marks } := by
  unfold markBinaries; rfl

theorem unmarkBinaries_marks (s : Solver) (lit : Lit) :
    s.unmarkBinaries lit = { s with marks := (s.unmarkBinaries lit).marks } := by
  unfold unmarkBinaries; rfl

theorem KW.marks {B t : Solver} (h : KW B t) (m : ByteArray) : KW B { t with marks := m } :=
  h.upd rfl rfl rfl rfl rfl rfl rfl

theorem KW.mb {B t : Solver} (h : KW B t) (lit : Lit) : KW B (t.markBinaries lit).2 := by
  rw [markBinaries_marks]; exact h.marks _

theorem KW.umb {B t : Solver} (h : KW B t) (lit : Lit) : KW B (t.unmarkBinaries lit) := by
  rw [unmarkBinaries_marks]; exact h.marks _

theorem andBaseLoop_kw {B : Solver} (hl : B.arena.Layout) {notLit : Lit} {ws : WVec}
    (hws : ∀ w ∈ ws.data.toList, watchIsBinary w = false → B.LiveRef (watchRef w)) (p : Nat) (t : Solver)
    (h : KW B t) : KW B (andBaseLoop notLit ws p t).2 := by
  fun_induction andBaseLoop notLit ws p t
  · rename_i ih; exact ih h
  · rename_i q t hq w hb c _ ih
    exact ih (h.kill hl (hws _ (wvec_mem hq) (Bool.eq_false_iff.mpr hb)) _)
  · exact h
  · rename_i ih; exact ih h
  · exact h

theorem getTernaryClause_kw {B : Solver} (hl : B.arena.Layout) {ref : Ref} (hr : B.LiveRef ref) {t : Solver}
    (h : KW B t) : KW B (t.getTernaryClause ref).2 := by
  unfold getTernaryClause
  split
  · exact h
  split
  · exact h.kill hl hr _
  · exact h
  · split <;> exact h

theorem matchTernaryRef_kw {B : Solver} (hl : B.arena.Layout) {ref : Ref} (hr : B.LiveRef ref) {t : Solver}
    (h : KW B t) (a b c : Lit) (g : Gates) : KW B (t.matchTernaryRef ref a b c g).2.2 := by
  unfold matchTernaryRef
  split
  · exact h
  split
  · exact h.kill hl hr _
  · exact h
  · split <;> exact h

theorem matchTernaryWatch_kw {B : Solver} (hl : B.arena.Layout) {w : UInt32}
    (hw : watchIsBinary w = false → B.LiveRef (watchRef w)) {t : Solver} (h : KW B t) (a b c : Lit) (g : Gates) :
    KW B (t.matchTernaryWatch w a b c g).2.2 := by
  unfold matchTernaryWatch
  split
  · dsimp only; split <;> exact h
  · rename_i hb; exact matchTernaryRef_kw hl (hw (Bool.eq_false_iff.mpr hb)) h a b c g

theorem findTernaryLoop_kw {B : Solver} (hl : B.arena.Layout) {ws : WVec} {a b c : Lit}
    (hws : ∀ w ∈ ws.data.toList, watchIsBinary w = false → B.LiveRef (watchRef w)) (p : Nat) (steps : UInt64)
    (g : Gates) (t : Solver) (h : KW B t) : KW B (findTernaryLoop ws a b c p steps g t).2.2.2 := by
  fun_induction findTernaryLoop ws a b c p steps g t
  · rename_i q st g0 t0 hq st' g' t' hx
    have := matchTernaryWatch_kw hl (hws _ (wvec_mem hq)) h a b c g0
    rw [hx] at this; exact this
  · rename_i q st g0 t0 hq st' m g' t' hx hm ih
    have := matchTernaryWatch_kw hl (hws _ (wvec_mem hq)) h a b c g0
    rw [hx] at this; exact ih this
  · exact h

theorem findTernaryClause_kw {B : Solver} (hl : B.arena.Layout) {a : Lit} (hA : LW B a) {t : Solver} (h : KW B t)
    (steps : UInt64) (b c : Lit) (g : Gates) : KW B (t.findTernaryClause steps a b c g).2.2.2 := by
  unfold findTernaryClause
  exact findTernaryLoop_kw hl (by rw [h.wof]; exact hA) 0 steps g t h

theorem KW.of_eq2 {α : Type} {B : Solver} {p : α × Solver} {a : α} {t : Solver} (h : KW B p.2) (e : p = (a, t)) :
    KW B t := by rw [e] at h; exact h

theorem KW.of_eq3 {α β : Type} {B : Solver} {p : α × β × Solver} {a : α} {b : β} {t : Solver} (h : KW B p.2.2)
    (e : p = (a, b, t)) : KW B t := by rw [e] at h; exact h

theorem KW.of_eq4 {α β γ : Type} {B : Solver} {p : α × β × γ × Solver} {a : α} {b : β} {c : γ} {t : Solver}
    (h : KW B p.2.2.2) (e : p = (a, b, c, t)) : KW B t := by rw [e] at h; exact h

theorem wvec_get!_mem {ws : WVec} {q : Nat} (hq : q < ws.size) : ws.get! q ∈ ws.data.toList := by
  rw [wvec_get!_idx ws hq]; exact wvec_mem hq

theorem iteInner_kw {B : Solver} (hl : B.arena.Layout) {lit : Lit} {negative : Bool} {ws : WVec} {limit : UInt64}
    (hws : ∀ w ∈ ws.data.toList, watchIsBinary w = false → B.LiveRef (watchRef w)) (hN : LW B (NOT lit))
    (b1 c1 : Lit) (p2 : Nat) (steps : UInt64) (g : Gates) (t : Solver) (w1 : UInt32) (h : KW B t) :
    KW B (iteInner lit negative ws limit b1 c1 p2 steps g t w1).2.2.2 := by
  fun_induction iteInner lit negative ws limit b1 c1 p2 steps g t w1
  · exact h
  · rename_i ih; exact ih h
  · rename_i q _ _ t0 hq _ _ hb t' hx ih
    exact ih (KW.of_eq2 (getTernaryClause_kw hl (hws _ (wvec_mem hq) (Bool.eq_false_iff.mpr hb)) h) hx)
  · rename_i q _ _ t0 hq _ _ hb _ _ _ t' hx _ _ _ _ _ _ _ _ ih
    exact ih (KW.of_eq2 (getTernaryClause_kw hl (hws _ (wvec_mem hq) (Bool.eq_false_iff.mpr hb)) h) hx)
  · rename_i q _ _ t0 hq _ _ hb _ _ _ t' hx _ _ _ _ _ _ _ _ _ _ ih
    exact ih (KW.of_eq2 (getTernaryClause_kw hl (hws _ (wvec_mem hq) (Bool.eq_false_iff.mpr hb)) h) hx)
  · rename_i q _ _ t0 hq _ _ hb _ _ _ t1 hx1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t' hx ih
    exact ih (KW.of_eq4 (findTernaryClause_kw hl hN
      (KW.of_eq2 (getTernaryClause_kw hl (hws _ (wvec_mem hq) (Bool.eq_false_iff.mpr hb)) h) hx1) _ _ _ _) hx)
  · rename_i q _ _ t0 hq _ _ hb _ _ _ t1 hx1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t2 hx2 _ _ _ t' hx ih
    exact ih (KW.of_eq4 (findTernaryClause_kw hl hN (KW.of_eq4 (findTernaryClause_kw hl hN
      (KW.of_eq2 (getTernaryClause_kw hl (hws _ (wvec_mem hq) (Bool.eq_false_iff.mpr hb)) h) hx1) _ _ _ _) hx2)
      _ _ _ _) hx)
  · rename_i q _ _ t0 hq _ _ hb _ _ _ t1 hx1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t2 hx2 _ _ _ _ t' hx _ _ _ _ _ _ _
    exact KW.of_eq4 (findTernaryClause_kw hl hN (KW.of_eq4 (findTernaryClause_kw hl hN
      (KW.of_eq2 (getTernaryClause_kw hl (hws _ (wvec_mem hq) (Bool.eq_false_iff.mpr hb)) h) hx1) _ _ _ _) hx2)
      _ _ _ _) hx
  · exact h

theorem iteOuter_kw {B : Solver} (hl : B.arena.Layout) {lit : Lit} {negative : Bool} {ws : WVec} {limit : UInt64}
    (hws : ∀ w ∈ ws.data.toList, watchIsBinary w = false → B.LiveRef (watchRef w)) (hN : LW B (NOT lit)) (p1 : Nat)
    (steps : UInt64) (g : Gates) (t : Solver) (h : KW B t) : KW B (iteOuter lit negative ws limit p1 steps g t).2.2 := by
  fun_induction iteOuter lit negative ws limit p1 steps g t
  · exact h
  · rename_i ih; exact ih h
  · rename_i q _ _ t0 hq _ _ hb t' hx ih
    exact ih (KW.of_eq2 (getTernaryClause_kw hl (hws _ (wvec_get!_mem (by omega)) (Bool.eq_false_iff.mpr hb)) h) hx)
  · rename_i q _ _ t0 hq _ _ hb _ _ _ t1 hx1 _ _ _ _ _ _ t' hx
    exact KW.of_eq4 (iteInner_kw hl hws hN _ _ _ _ _ _ _
      (KW.of_eq2 (getTernaryClause_kw hl (hws _ (wvec_get!_mem (by omega)) (Bool.eq_false_iff.mpr hb)) h) hx1)) hx
  · rename_i q _ _ t0 hq _ _ hb _ _ _ t1 hx1 _ _ _ _ _ _ t' hx ih
    exact ih (KW.of_eq4 (iteInner_kw hl hws hN _ _ _ _ _ _ _
      (KW.of_eq2 (getTernaryClause_kw hl (hws _ (wvec_get!_mem (by omega)) (Bool.eq_false_iff.mpr hb)) h) hx1)) hx)
  · exact h

theorem findIfThenElseGate_kw {B : Solver} (hl : B.arena.Layout) {lit : Lit} (hL : LW B lit) (hN : LW B (NOT lit))
    {t : Solver} (h : KW B t) (negative : Bool) (g : Gates) : KW B (t.findIfThenElseGate lit negative g).2.2 := by
  unfold findIfThenElseGate
  split
  · exact h
  dsimp only
  split
  · exact h
  split
  · exact h
  exact iteOuter_kw hl (by rw [h.wof]; exact hL) hN 0 0 g t h

theorem findEquivalenceGate_kw {B t : Solver} (h : KW B t) (lit : Lit) (g : Gates) :
    KW B (t.findEquivalenceGate lit g).2.2 := by
  unfold findEquivalenceGate
  split
  · exact h
  have h1 := h.mb lit
  generalize t.markBinaries lit = mb at h1 ⊢
  obtain ⟨n, s1⟩ := mb
  dsimp only at h1 ⊢
  split
  · exact h1
  split
  · exact h1.umb lit
  · exact h1.umb lit

theorem findAndGate_kw {B : Solver} (hl : B.arena.Layout) {lit : Lit} (hN : LW B (NOT lit)) {t : Solver} (h : KW B t)
    (negative : Bool) (g : Gates) : KW B (t.findAndGate lit negative g).2.2 := by
  unfold findAndGate
  split
  · exact h
  have h1 := h.mb lit
  generalize t.markBinaries lit = mb at h1 ⊢
  obtain ⟨n, s1⟩ := mb
  dsimp only at h1 ⊢
  split
  · exact h1
  split
  · exact h1.umb lit
  have AB := andBaseLoop_kw hl (notLit := NOT lit) (ws := s1.watchesOf (NOT lit)) (by rw [h1.wof]; exact hN) 0 s1 h1
  generalize andBaseLoop (NOT lit) (s1.watchesOf (NOT lit)) 0 s1 = r at AB ⊢
  obtain ⟨ob, s2⟩ := r
  cases ob
  · exact AB.umb lit
  · exact (AB.marks _).marks _

theorem findGatesChain_kw {B : Solver} (hl : B.arena.Layout) {lit : Lit} (hL : LW B lit) (hN : LW B (NOT lit))
    {t : Solver} (h : KW B t) : KW B (t.findGatesChain lit).2.2 := by
  have hNN : LW B (NOT (NOT lit)) := by rw [NOT_NOT]; exact hL
  unfold findGatesChain
  dsimp only
  have e1 := findEquivalenceGate_kw h lit {}
  generalize t.findEquivalenceGate lit {} = r at e1 ⊢
  obtain ⟨r1, g1, t1⟩ := r
  dsimp only at e1 ⊢
  split
  · exact e1
  have e2 := findAndGate_kw hl hN e1 false g1
  generalize t1.findAndGate lit false g1 = r at e2 ⊢
  obtain ⟨r2, g2, t2⟩ := r
  dsimp only at e2 ⊢
  split
  · exact e2
  have e3 := findAndGate_kw hl hNN e2 true g2
  generalize t2.findAndGate (NOT lit) true g2 = r at e3 ⊢
  obtain ⟨r3, g3, t3⟩ := r
  dsimp only at e3 ⊢
  split
  · exact e3
  have e4 := findIfThenElseGate_kw hl hL hN e3 false g3
  generalize t3.findIfThenElseGate lit false g3 = r at e4 ⊢
  obtain ⟨r4, g4, t4⟩ := r
  dsimp only at e4 ⊢
  split
  · exact e4
  exact findIfThenElseGate_kw hl hN hNN e4 true g4

/-! ### The resolution -/

theorem learnedUnit_sched (s : Solver) (x : Lit) : (s.learnedUnit x).schedule = s.schedule := by
  have deact : ∀ (t : Solver) (i : UInt32), (t.deactivateVariable i).schedule = t.schedule := by
    intro t i; unfold deactivateVariable; dsimp only; split <;> rfl
  unfold Solver.learnedUnit Solver.assignUnit Solver.assign
  split
  · exact deact _ _
  · rfl

theorem KFr.unit {B t : Solver} (h : KFr B t) (u : Lit) : KFr B (t.learnedUnit u) :=
  h.step (slotFr_learnedUnit t u) (learnedUnit_fields t u).1 (learnedUnit_fields t u).2.2.2
    (by rw [learnedUnit_sched]; exact Nat.le_refl _)

theorem findGates_kw {B : Solver} (hl : B.arena.Layout) {lit : Lit} (hL : LW B lit) (hN : LW B (NOT lit))
    {t : Solver} (h : KW B t) : KW B (t.findGatesG lit).2.2 := by
  unfold findGatesG
  dsimp only
  split
  · exact h
  split
  · exact h
  have hc := findGatesChain_kw hl hL hN h
  split
  · rename_i g t' heq; rw [heq] at hc; exact hc
  · rename_i g t' heq
    rw [heq] at hc
    split
    · rename_i hd
      rcases findDefinition_shape t' lit g hd with e | ⟨b, u, k, e⟩
      · rw [e]; exact hc
      · rw [e]
        have hu : KW B (if b then t'.learnedUnit u else t') := by
          split
          · exact ⟨hc.1.unit u, (learnedUnit_fields t' u).2.1.trans hc.2⟩
          · exact hc
        exact hu.upd rfl rfl rfl rfl rfl rfl rfl
    · exact hc

theorem kfr_if {B t : Solver} (hl : B.arena.Layout) (h : KFr B t) {w : UInt32}
    (hw : watchIsBinary w = false → B.LiveRef (watchRef w)) (o : Lit) :
    KFr B (if _h : watchIsBinary w = true then t else t.eliminateClause (watchRef w) o) := by
  split
  · exact h
  · rename_i hb; exact h.kill hl (hw (Bool.eq_false_iff.mpr hb)) _

theorem kfr_sat {B t : Solver} (hl : B.arena.Layout) (h : KFr B t) {w : UInt32}
    (hw : watchIsBinary w = false → B.LiveRef (watchRef w)) (sat : Option Lit) :
    KFr B (match sat with
      | some other => if _h : watchIsBinary w = true then t else t.eliminateClause (watchRef w) other
      | none => t) := by
  cases sat with
  | none => exact h
  | some o => exact kfr_if hl h hw o

theorem genInner_kfr {B : Solver} (hl : B.arena.Layout) {lit : Lit} {cs : Array Lit} {w1s : Array UInt32}
    {limit : UInt64} {clslim : Nat}
    (hw1 : ∀ w ∈ w1s.toList, watchIsBinary w = false → B.LiveRef (watchRef w)) (j : Nat) (t : Solver)
    (res : Array Lit) (resolved : UInt64) (h : KFr B t) : KFr B (genInner lit cs w1s limit clslim j t res resolved).2.1 := by
  fun_induction genInner lit cs w1s limit clslim j t res resolved
  · rename_i ih; exact ih h
  · rename_i j t0 _ _ hj w1 _ hg _ t1 _ sat _ _ t2 ih
    exact ih (kfr_sat hl (h.upd (t' := t1) rfl rfl rfl rfl rfl rfl) (hw1 _ (arr_get!_mem hj)) sat)
  · exact h.upd rfl rfl rfl rfl rfl rfl
  · exact h.upd rfl rfl rfl rfl rfl rfl
  · rename_i _ _ _ _ _ _ _ _ _ t1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih
    exact ih ((h.upd (t' := t1) rfl rfl rfl rfl rfl rfl).unit _)
  · rename_i _ _ _ _ _ _ _ _ _ t1 _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact (h.upd (t' := t1) rfl rfl rfl rfl rfl rfl).unit _
  · exact h.upd rfl rfl rfl rfl rfl rfl
  · rename_i ih; exact ih (h.upd rfl rfl rfl rfl rfl rfl)
  · exact h

theorem genInner_kfr_eq {B : Solver} (hl : B.arena.Layout) {lit : Lit} {cs : Array Lit} {w1s : Array UInt32}
    {limit : UInt64} {clslim : Nat} (hw1 : ∀ w ∈ w1s.toList, watchIsBinary w = false → B.LiveRef (watchRef w))
    {j : Nat} {t : Solver} {res : Array Lit} {resolved : UInt64} {f : Bool} {t' : Solver} {res' : Array Lit}
    {resolved' : UInt64} (e : genInner lit cs w1s limit clslim j t res resolved = (f, t', res', resolved'))
    (h : KFr B t) : KFr B t' := by
  have := genInner_kfr hl hw1 j t res resolved h (lit := lit) (cs := cs) (limit := limit) (clslim := clslim)
  rw [e] at this; exact this

theorem genOuter_kfr {B : Solver} (hl : B.arena.Layout) {lit : Lit} {w0s w1s : Array UInt32}
    {limit : UInt64} {clslim : Nat} (hw0 : ∀ w ∈ w0s.toList, watchIsBinary w = false → B.LiveRef (watchRef w))
    (hw1 : ∀ w ∈ w1s.toList, watchIsBinary w = false → B.LiveRef (watchRef w)) (i : Nat) (t : Solver)
    (res : Array Lit) (resolved : UInt64) (h : KFr B t) : KFr B (genOuter lit w0s w1s limit clslim i t res resolved).2.1 := by
  fun_induction genOuter lit w0s w1s limit clslim i t res resolved
  · rename_i ih; exact ih h
  · rename_i i t0 _ _ hi w0 _ _ o _ t' ih
    exact ih (kfr_if hl h (hw0 _ (arr_get!_mem hi)) o)
  · rename_i hx
    exact (genInner_kfr_eq hl hw1 hx (h.upd rfl rfl rfl rfl rfl rfl)).upd rfl rfl rfl rfl rfl rfl
  · rename_i hx _ _ _ _ _ ih
    exact ih ((genInner_kfr_eq hl hw1 hx (h.upd rfl rfl rfl rfl rfl rfl)).upd rfl rfl rfl rfl rfl rfl)
  · exact h

theorem resolveAll_kfr {B : Solver} (hl : B.arena.Layout) {g : Gates} {a0 a1 : Array UInt32}
    (hg0 : ∀ w ∈ g.g0.toList, watchIsBinary w = false → B.LiveRef (watchRef w))
    (hg1 : ∀ w ∈ g.g1.toList, watchIsBinary w = false → B.LiveRef (watchRef w))
    (ha0 : ∀ w ∈ a0.toList, watchIsBinary w = false → B.LiveRef (watchRef w))
    (ha1 : ∀ w ∈ a1.toList, watchIsBinary w = false → B.LiveRef (watchRef w))
    (t : Solver) (lit : Lit) (gates : Bool) (limit : UInt64) (h : KFr B t) :
    KFr B (t.resolveAll lit gates g a0 a1 limit).2.1 := by
  unfold resolveAll generateResolventsWith
  split
  · have k1 := genOuter_kfr hl hg0 ha1 0 t #[] 0 (lit := lit) (limit := limit) (clslim := t.options.eliminateclslim) h
    generalize genOuter lit g.g0 a1 limit t.options.eliminateclslim 0 t #[] 0 = r at k1 ⊢
    obtain ⟨f1, t1, r1, x1⟩ := r
    dsimp only at k1 ⊢
    split
    · exact k1
    have k2 := genOuter_kfr hl hg1 ha0 0 t1 r1 x1 (lit := NOT lit) (limit := limit)
      (clslim := t1.options.eliminateclslim) k1
    generalize genOuter (NOT lit) g.g1 a0 limit t1.options.eliminateclslim 0 t1 r1 x1 = r at k2 ⊢
    obtain ⟨f2, t2, r2, x2⟩ := r
    dsimp only at k2 ⊢
    split
    · exact k2
    split
    · exact genOuter_kfr hl hg0 hg1 0 t2 r2 x2 k2
    · exact k2
  · exact genOuter_kfr hl ha0 ha1 0 t #[] 0 h

theorem Heap.size_update' (h : Heap) (idx : UInt32) (sc : Float) : (h.update idx sc).stack.size = h.stack.size := by
  unfold Heap.update
  dsimp only
  split
  · rfl
  · have e : (h.heapImport idx).stack = h.stack := by unfold Heap.heapImport; split <;> rfl
    generalize h.heapImport idx = h1 at e
    obtain ⟨t, v, sz, st, sc', ps⟩ := h1
    simp only at e ⊢
    split
    · simp [e]
    · split <;> simp [e]

theorem KFr.score {B t : Solver} (h : KFr B t) (idx : UInt32) : KFr B (t.updateVariableScore idx) :=
  h.step (SlotFr.sched (updateVariableScore_sched t idx)) rfl rfl
    (by show (t.schedule.update idx _).stack.size ≤ t.schedule.stack.size; rw [Heap.size_update']; exact Nat.le_refl _)

section Gen
variable {Φ : (Nat → Bool) → Prop}

/-- `kissat_generate_resolvents` only removes clauses that are live after counting the
  occurrences, and schedules no variable otherwise. -/
theorem generateResolvents_kfr {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} (D : DI Φ S P conn s)
    {idx : UInt32} (hidx : idx.toNat < s.vars.toNat) (hun : ¬ s.IsTrue (LIT idx) ∧ ¬ s.IsFalse (LIT idx))
    (h0 : ∀ j, s.marks.get! j = 0) (hocc : s.options.eliminateocclim < 2 ^ 31)
    (hact : actF s.flags idx.toNat = true) :
    KFr s (s.generateResolventsG idx).2 := by
  have hv30 : s.vars.toNat < 2 ^ 30 := D.shd.inv.ws.varsBound
  have hv : s.ValidLit (LIT idx) := by unfold ValidLit; rw [IDX_LIT_toNat idx (by omega)]; exact hidx
  have hvn : s.ValidLit (NOT (LIT idx)) := by unfold ValidLit at hv ⊢; rw [IDX_NOT]; exact hv
  obtain ⟨D1, O1⟩ := occurrencesLiteral_spec D hv false
  have K1 := kfr_occ D hv false
  obtain ⟨Q1, Q2⟩ := occurrencesLiteral_facts D hv false
  unfold generateResolventsG
  dsimp only
  generalize s.occurrencesLiteral (LIT idx) false = r1 at D1 O1 Q1 Q2 K1 ⊢
  obtain ⟨c1, u1, s1⟩ := r1
  dsimp only at D1 O1 Q1 Q2 K1
  have hvn1 : s1.ValidLit (NOT (LIT idx)) := by unfold ValidLit at hvn ⊢; rw [O1.vars]; exact hvn
  obtain ⟨D2, O2⟩ := occurrencesLiteral_spec D1 hvn1 u1
  have K2 := kfr_occ D1 hvn1 u1
  obtain ⟨Q3, Q4⟩ := occurrencesLiteral_facts D1 hvn1 u1
  generalize s1.occurrencesLiteral (NOT (LIT idx)) u1 = r2 at D2 O2 Q3 Q4 K2 ⊢
  obtain ⟨c2, u2, s2⟩ := r2
  dsimp only at D2 O2 Q3 Q4 K2 ⊢
  have K02 : KFr s s2 := K1.trans D.lay K2
  have F02 : OF s s2 := O1.trans O2
  have hl2 : s2.watchesOf (LIT idx) = s1.watchesOf (LIT idx) := by
    apply Q4 (LIT idx) (fun e => NOT_ne' _ e.symm)
    rintro ⟨w, hw, hb, he⟩
    exact D1.btaut _ _ ⟨w, hw, hb, he⟩ (by rw [NOT_NOT])
  have C1 : CntOK s2 (LIT idx) c1 := fun h => by
    obtain ⟨a, b⟩ := Q1 h
    rw [hl2, O2.arena]; exact ⟨a, b⟩
  have C2 : CntOK s2 (NOT (LIT idx)) c2 := Q3
  have hT : ∀ x, s2.IsTrue x ↔ s.IsTrue x := fun x => by unfold IsTrue; rw [F02.asg]
  have hF : ∀ x, s2.IsFalse x ↔ s.IsFalse x := fun x => by unfold IsFalse; rw [F02.asg]
  have hun2 : ¬ s2.IsTrue (LIT idx) ∧ ¬ s2.IsFalse (LIT idx) :=
    ⟨fun h => hun.1 ((hT _).mp h), fun h => hun.2 ((hF _).mp h)⟩
  have hunn2 : ¬ s2.IsTrue (NOT (LIT idx)) ∧ ¬ s2.IsFalse (NOT (LIT idx)) := by
    have hc := D2.core
    refine ⟨fun h => hun2.2 ?_, fun h => hun2.1 ?_⟩
    · have := (hc.valCons (NOT (LIT idx))).1.mp h; rwa [NOT_NOT] at this
    · exact (hc.valCons (LIT idx)).1.mpr h
  have h02 : ∀ j, s2.marks.get! j = 0 := fun j => by rw [F02.marks]; exact h0 j
  obtain ⟨L, pc, nc, hsw, hL, CL, CN, hunL⟩ : ∃ L pc nc,
      (if c1 > c2 then (NOT (LIT idx), c2, c1) else (LIT idx, c1, c2)) = (L, pc, nc) ∧
      (L = LIT idx ∨ L = NOT (LIT idx)) ∧ CntOK s2 L pc ∧ CntOK s2 (NOT L) nc ∧ (¬ s2.IsTrue L ∧ ¬ s2.IsFalse L) := by
    split
    · exact ⟨_, _, _, rfl, Or.inr rfl, C2, by rw [NOT_NOT]; exact C1, hunn2⟩
    · exact ⟨_, _, _, rfl, Or.inl rfl, C1, C2, hun2⟩
  rw [hsw]
  dsimp only
  have hvL : s2.ValidLit L := by
    rcases hL with rfl | rfl
    · unfold ValidLit at hv ⊢; rw [F02.vars]; exact hv
    · unfold ValidLit at hvn ⊢; rw [F02.vars]; exact hvn
  split
  · exact K02
  rename_i hlim
  split
  · exact K02
  rename_i hp
  have hp' : pc ≠ 0 := by simpa using hp
  have hle : pc.toNat + nc.toNat ≤ s2.options.eliminateocclim := by
    have h1 := pc.toNat_lt; have h2 := nc.toNat_lt
    have hocc2 : s2.options.eliminateocclim < 2 ^ 31 := by rw [F02.opts]; exact hocc
    have hlim' : ¬ (UInt64.ofNat s2.options.eliminateocclim < pc.toUInt64 + nc.toUInt64) := by
      intro h; apply hlim; simp [hp', h]
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64,
      UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega), Nat.mod_eq_of_lt (by omega)] at hlim'
    omega
  have hocc2 : s2.options.eliminateocclim < 2 ^ 31 := by rw [F02.opts]; exact hocc
  have hum : ∀ c : UInt32, c.toNat < 2 ^ 31 → c ≠ UINT_MAX := fun c hc e => by
    rw [e] at hc; exact absurd hc (by decide)
  obtain ⟨gL, -⟩ := CL (hum pc (by omega))
  obtain ⟨gN, -⟩ := CN (hum nc (by omega))
  have hvNL : s2.ValidLit (NOT L) := by unfold ValidLit at hvL ⊢; rw [IDX_NOT]; exact hvL
  have hliv : ∀ l, s2.ValidLit l → (∀ w ∈ (s2.watchesOf l).data.toList, watchIsBinary w = false →
      s2.arena.garbage (watchRef w) = false) → LW s2 l :=
    fun l hl hg w hw hb => ⟨(D2.occ l (validLit_lt hl) w hw hb).1, hg w hw hb⟩
  have LWL : LW s2 L := hliv L hvL gL
  have LWN : LW s2 (NOT L) := hliv _ hvNL gN
  have hlay : s2.arena.Layout := D2.lay
  -- the gates
  have hIL : IDX L = idx := by
    rcases hL with rfl | rfl
    · exact IDX_LIT' idx (by omega)
    · rw [IDX_NOT]; exact IDX_LIT' idx (by omega)
  have hnvL : nvF s2.flags s2.asg (IDX L).toNat = false := by
    rw [F02.nvv, hIL]; unfold nvF; rw [hact]; rfl
  have FG := findGates_spec D2 hvL hunL h02 hnvL LWL LWN
  have KG := findGates_kw hlay LWL LWN (⟨KFr.refl s2, rfl⟩ : KW s2 s2)
  generalize s2.findGatesG L = r at FG KG ⊢
  obtain ⟨gates, g, s3⟩ := r
  obtain ⟨-, -, G4, G5⟩ := FG
  dsimp only at G4 G5 KG ⊢
  refine K02.trans D.lay ?_
  split
  · exact KG.1
  have hw3 := KG.wof
  obtain ⟨am0, am1⟩ := getAntecedents_mem s3 L g
  have ha0 : ∀ w ∈ (s3.getAntecedents L g).1.toList, watchIsBinary w = false → s2.LiveRef (watchRef w) :=
    fun w hw hb => LWL w (by rw [← hw3]; exact am0 w hw) hb
  have ha1 : ∀ w ∈ (s3.getAntecedents L g).2.toList, watchIsBinary w = false → s2.LiveRef (watchRef w) :=
    fun w hw hb => LWN w (by rw [← hw3]; exact am1 w hw) hb
  have hg0 : ∀ w ∈ g.g0.toList, watchIsBinary w = false → s2.LiveRef (watchRef w) := by
    intro w hw hb
    cases gates
    · rw [(G5 rfl).1] at hw; simp at hw
    · obtain ⟨k, hk, rfl⟩ := arr_index_of_mem hw
      exact LWL _ (by rw [← hw3]; exact ((G4 rfl).wof0 k hk).2) hb
  have hg1 : ∀ w ∈ g.g1.toList, watchIsBinary w = false → s2.LiveRef (watchRef w) := by
    intro w hw hb
    cases gates
    · rw [(G5 rfl).2] at hw; simp at hw
    · obtain ⟨k, hk, rfl⟩ := arr_index_of_mem hw
      exact LWN _ (by rw [← hw3]; exact ((G4 rfl).wof1 k hk).2) hb
  have RA := resolveAll_kfr hlay hg0 hg1 ha0 ha1 s3 L gates
    (pc.toUInt64 + nc.toUInt64 + UInt64.ofNat s2.bounds.eliminateAdditionalClauses.toNat) KG.1
  generalize s3.resolveAll L gates g (s3.getAntecedents L g).1 (s3.getAntecedents L g).2
    (pc.toUInt64 + nc.toUInt64 + UInt64.ofNat s2.bounds.eliminateAdditionalClauses.toNat) = r at RA ⊢
  obtain ⟨failed, s4, res, rs⟩ := r
  dsimp only at RA ⊢
  cases failed
  · exact RA
  · simp only [ite_true]
    split
    · exact RA.score idx
    · exact RA

end Gen

/-! ### The decrease of an eliminating iteration -/

section Dec
variable {Φ : (Nat → Bool) → Prop}

/-- The frame of `eliminate_variable`: the slots only decrease; a failed attempt is a `KFr` step,
  a successful one eliminates the pivot. -/
theorem ev_frame {s : Solver} (D : DI Φ (fun _ => True) s.propagate true s) (h0 : ∀ j, s.marks.get! j = 0)
    (hocc : s.options.eliminateocclim < 2 ^ 31) {idx : UInt32} (hidx : idx.toNat < s.vars.toNat)
    (hact : actF s.flags idx.toNat = true) :
    SlotFr s (s.eliminateVariableG idx).2 ∧
    ((s.eliminateVariableG idx).1 = false → KFr s (s.eliminateVariableG idx).2) ∧
    ((s.eliminateVariableG idx).1 = true → elimF (s.eliminateVariableG idx).2.flags idx.toNat = true) := by
  have hun := D.unassigned_of_active hidx hact
  have hfs : s.vars.toNat ≤ s.flags.size := (D.shd.act.core : ActF s.flags s.asg s.vars.toNat).fsize
  generalize hs1 : s.setVarFlag idx VarFlags.eliminate false = s1
  have e1 : s1 =
      { s with
        flags := s.flags.set! idx.toNat (s.flags.get! idx.toNat &&& ~~~VarFlags.eliminate), stats := s.stats } := by
    rw [← hs1]; rfl
  have D1 : DI Φ (fun _ => True) s1.propagate true s1 := by rw [← hs1]; exact D.clearEliminate idx
  have K0 : KFr s s1 := by
    rw [← hs1]; exact (KFr.refl s).step (slotFr_setVarFlag s idx _ false (by decide)) rfl rfl (Nat.le_refl _)
  have hact1 : actF s1.flags idx.toNat = true := by
    rw [e1]
    show actF (s.flags.set! idx.toNat (s.flags.get! idx.toNat &&& ~~~VarFlags.eliminate)) idx.toNat = true
    rw [actF_set_and _ _ _ (by decide)]; exact hact
  have K := generateResolvents_kfr D1 (by rw [e1]; exact hidx) (by rw [e1]; exact hun) (by rw [e1]; exact h0)
    (by rw [e1]; exact hocc) hact1
  unfold eliminateVariableG
  dsimp only
  rw [hs1]
  generalize s1.generateResolventsG idx = r at K ⊢
  obtain ⟨o, t⟩ := r
  have K' := K0.trans D.lay K
  cases o with
  | none => exact ⟨K'.slot, fun _ => K', fun h => absurd h (by simp)⟩
  | some p =>
    obtain ⟨L, res⟩ := p
    dsimp only
    have h1 := K'.slot.trans (slotFr_connectResolvents t res)
    have h2 : SlotFr s (if !(t.connectResolvents res).inconsistent then (t.connectResolvents res).weakenClausesG L
        else t.connectResolvents res) := by
      split
      · exact h1.trans (slotFr_weakenClausesG _ _)
      · exact h1
    generalize (if !(t.connectResolvents res).inconsistent then (t.connectResolvents res).weakenClausesG L
        else t.connectResolvents res) = u at h2 ⊢
    have h3 : SlotFr s (INC! u eliminated) := h2.upd rfl rfl rfl
    obtain ⟨m1, m2⟩ := slotFr_markEliminated (INC! u eliminated) idx
    refine ⟨h3.trans m1, fun h => absurd h (by simp), fun _ => m2 ?_⟩
    rw [h3.fsize]; omega

theorem elimSlots_pos {s : Solver} {v : Nat} (hv : v < s.vars.toNat) (he : elimF s.flags v = false) :
    0 < s.elimSlots := by
  unfold elimSlots
  have : 0 < (List.range s.vars.toNat).countP (fun v => s.flags.get! v &&& VarFlags.eliminated == 0) :=
    List.countP_pos_iff.mpr ⟨v, List.mem_range.mpr hv, by rw [nonElim_eq, he]; rfl⟩
  omega

/-- An eliminating iteration of the loop (`eliminate_variable` and the flush of the units) does
  not increase the measure: it decreases the slots, or keeps them and removes a live clause, or
  keeps the slots and the live clauses and does not grow the schedule. -/
theorem elim_dec {s : Solver} (D : DI Φ (fun _ => True) s.propagate true s) (hp : s.propagate = s.trailL.length)
    (h0 : ∀ j, s.marks.get! j = 0) (hocc : s.options.eliminateocclim < 2 ^ 31) {idx : UInt32}
    (hidx : idx.toNat < s.vars.toNat) (hact : actF s.flags idx.toNat = true)
    {Φ2 : (Nat → Bool) → Prop} {S2 : Solver → Prop} {P2 : Nat} {conn2 : Bool}
    (D2 : DI Φ2 S2 P2 conn2 (s.eliminateVariableG idx).2) :
    ElimLe (elimMeasure (s.eliminateVariableG idx).2.flushUnitsWhileConnectedG) (elimMeasure s) := by
  have hc : s.inconsistent = false := D.incons
  have hA : ActF s.flags s.asg s.vars.toNat := D.shd.act.core
  have hel : elimF s.flags idx.toNat = false := by
    cases e : elimF s.flags idx.toNat
    · rfl
    · have := (hA.elim _ hidx e).1; rw [hact] at this; simp at this
  obtain ⟨F1, F2, F3⟩ := ev_frame D h0 hocc hidx hact
  have FL := flushUnits_spec D2
  generalize s.eliminateVariableG idx = q at F1 F2 F3 D2 FL ⊢
  obtain ⟨r, E⟩ := q
  dsimp only at F1 F2 F3 D2 FL ⊢
  have SF : SlotFr s E.flushUnitsWhileConnectedG := F1.trans (slotFr_flush E)
  have hpos : 0 < s.elimSlots := elimSlots_pos hidx hel
  unfold ElimLe elimMeasure
  simp only [hc, Bool.false_eq_true, ite_false]
  cases hf : E.flushUnitsWhileConnectedG.inconsistent
  · simp only [Bool.false_eq_true, ite_false]
    cases r
    · have K := F2 rfl
      by_cases ht : s.asg.trail.size < E.flushUnitsWhileConnectedG.asg.trail.size
      · obtain ⟨⟨P', DF, -⟩, -, -⟩ := FL.1 hf
        have hb : E.flushUnitsWhileConnectedG.trailL.length ≤ E.flushUnitsWhileConnectedG.vars.toNat :=
          DF.shd.inv.trail_le
        rw [trailL_length] at hb
        exact Or.inl (SF.slots_trail ht hb)
      · have t1 := K.slot.trail
        have t2 := (slotFr_flush E).trail
        have hEt : E.asg.trail.size = s.asg.trail.size := by omega
        have hz : E.flushUnitsWhileConnectedG = E := by
          have : E.asg.trail.size - E.propagate = 0 := by rw [K.prop, hp, trailL_length, hEt]; simp
          unfold flushUnitsWhileConnectedG
          simp [this]
        rw [hz]
        have hle := K.slot.slots
        have hlive : E.liveClauses ≤ s.liveClauses := live_le_of_gset D.lay K.gset
        rcases Nat.lt_or_eq_of_le hle with h | h
        · exact Or.inl h
        · refine Or.inr ⟨h, ?_⟩
          rcases K.dec with d | d
          · exact Or.inl d
          · rcases Nat.lt_or_eq_of_le hlive with h' | h'
            · exact Or.inl h'
            · exact Or.inr ⟨h', d⟩
    · exact Or.inl (SF.slots_elim hidx hel ((slotFr_flush E).elim _ (F3 rfl)))
  · simp only [ite_true]
    exact Or.inl hpos

end Dec

end Solver
end LeanKissat
