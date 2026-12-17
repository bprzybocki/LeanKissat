import LeanKissat.Proofs.FastelProp

/-!
# Flushing the units commutes with the view up to the schedule

`kissat_flush_units_while_connected` keeps the binary watches of the units and removes the clauses
of their large watches. On a state with dangling binary watches it also keeps those (and may update
the schedule of their variables), so the view of the flushed state is the flushed view up to the
schedule (`flush_fv`).
-/

namespace LeanKissat
namespace Solver

section FlushView

/-! ### Replacing the schedule -/

theorem markRemovedLiteral_sc (s : Solver) (l : Lit) (hp : Heap) :
    ({ s with schedule := hp } : Solver).markRemovedLiteral l = { s.markRemovedLiteral l with schedule := hp } := by
  unfold markRemovedLiteral
  dsimp only [varFlags]
  by_cases h1 : (s.flags.get! (IDX l).toNat &&& VarFlags.fixed != 0) = true
  · simp only [h1, ite_true]
  · simp only [h1, Bool.false_eq_true, ite_false]
    by_cases h2 : (s.flags.get! (IDX l).toNat &&& VarFlags.eliminate == 0) = true
    · simp only [h2, ite_true]; rfl
    · simp only [h2, Bool.false_eq_true, ite_false]

theorem foldl_markRemoved_sc (hp : Heap) : ∀ (L : List Lit) (s : Solver),
    L.foldl markRemovedLiteral ({ s with schedule := hp } : Solver) =
      { L.foldl markRemovedLiteral s with schedule := hp } := by
  intro L
  induction L with
  | nil => intro s; rfl
  | cons x L ih => intro s; simp only [List.foldl_cons]; rw [markRemovedLiteral_sc, ih]

theorem decClause_sc (s : Solver) (r b : Bool) (hp : Heap) :
    ({ s with schedule := hp } : Solver).decClause r b = { s.decClause r b with schedule := hp } := by
  unfold decClause; split
  · rfl
  · split <;> rfl

theorem markClauseAsGarbage_sc (s : Solver) (r : Ref) (hp : Heap) :
    ({ s with schedule := hp } : Solver).markClauseAsGarbage r = { s.markClauseAsGarbage r with schedule := hp } := by
  have e : ∀ t : Solver, t.markClauseAsGarbage r =
      let t1 := if !t.arena.redundant r then t.markRemovedLiterals (t.arena.lits r) else t
      let t2 := t1.decClause (t.arena.redundant r) false
      { t2 with arena := t2.arena.setGarbage r true } := fun t => rfl
  rw [e, e]
  show (let t1 := if !s.arena.redundant r then ({ s with schedule := hp } : Solver).markRemovedLiterals (s.arena.lits r)
        else { s with schedule := hp }
      let t2 := t1.decClause (s.arena.redundant r) false
      ({ t2 with arena := t2.arena.setGarbage r true } : Solver)) = _
  dsimp only
  have hm : ({ s with schedule := hp } : Solver).markRemovedLiterals (s.arena.lits r) =
      { s.markRemovedLiterals (s.arena.lits r) with schedule := hp } := by
    unfold markRemovedLiterals; rw [← Array.foldl_toList, ← Array.foldl_toList, foldl_markRemoved_sc]
  split
  · rw [hm, decClause_sc]
  · rw [decClause_sc]

theorem SchedOnly.fv_step {R R1 V V1 : Solver} (h : SchedOnly (fv R) V) (h1 : SchedOnly R1 R) (h2 : SchedOnly V1 V) :
    SchedOnly (fv R1) V1 := by
  obtain ⟨a, e⟩ := h; obtain ⟨b, rfl⟩ := h1; obtain ⟨c, rfl⟩ := h2
  refine ⟨b, ?_⟩
  show { fv R with schedule := b } = _
  rw [e]

theorem SchedOnly.flags {a b : Solver} (h : SchedOnly a b) : a.flags = b.flags := by
  obtain ⟨_, rfl⟩ := h; rfl

theorem SchedOnly.asg {a b : Solver} (h : SchedOnly a b) : a.asg = b.asg := by
  obtain ⟨_, rfl⟩ := h; rfl

theorem SchedOnly.arena {a b : Solver} (h : SchedOnly a b) : a.arena = b.arena := by
  obtain ⟨_, rfl⟩ := h; rfl

theorem SchedOnly.watches {a b : Solver} (h : SchedOnly a b) : a.watches = b.watches := by
  obtain ⟨_, rfl⟩ := h; rfl

theorem SchedOnly.symm {a b : Solver} (h : SchedOnly a b) : SchedOnly b a := by
  obtain ⟨_, rfl⟩ := h; exact ⟨b.schedule, rfl⟩

/-! ### The watch loop of a unit -/

/-- `flushUnitWatches` on the list of the remaining watches. -/
def fuwL (unit : Lit) : List UInt32 → Array UInt32 → Solver → Array UInt32 × Solver
  | [], out, s => (out, s)
  | w :: L, out, s =>
    if watchIsBinary w then
      let other := watchLit w
      let s := if s.value other == 0 then s.updateAfterRemovingVariable (IDX other) else s
      fuwL unit L (out.push w) s
    else
      let ref := watchRef w
      let s := if !s.arena.garbage ref then s.eliminateClause ref unit else s
      fuwL unit L out s

theorem fuw_eq (unit : Lit) (ws : WVec) (p : Nat) (out : Array UInt32) (s : Solver) :
    flushUnitWatches unit ws p out s = fuwL unit (ws.data.toList.drop p) out s := by
  rw [flushUnitWatches]
  by_cases hi : p < ws.size
  · rw [dite_eq_left hi, wvec_drop_cons ws hi, fuwL]
    simp only [fuw_eq unit ws (p + 1)]
  · rw [dite_eq_right hi, List.drop_eq_nil_of_le (by simp only [Array.length_toList]; show ws.size ≤ p; omega), fuwL]
termination_by ws.size - p

theorem fuwL_out (unit : Lit) : ∀ (L : List UInt32) (out : Array UInt32) (s : Solver),
    (fuwL unit L out s).1.toList = out.toList ++ L.filter watchIsBinary := by
  intro L
  induction L with
  | nil => intro out s; simp [fuwL]
  | cons w L ih =>
    intro out s
    unfold fuwL
    split
    · rename_i hb; rw [ih, List.filter_cons_of_pos hb]; simp
    · rename_i hb; rw [ih, List.filter_cons_of_neg hb]

theorem fuwL_frame (unit : Lit) : ∀ (L : List UInt32) (out : Array UInt32) (s : Solver),
    (fuwL unit L out s).2.watches = s.watches ∧ (∀ v, elimF (fuwL unit L out s).2.flags v = elimF s.flags v) ∧
      (fuwL unit L out s).2.vars = s.vars := by
  intro L
  induction L with
  | nil => intro out s; exact ⟨rfl, fun _ => rfl, rfl⟩
  | cons w L ih =>
    intro out s
    unfold fuwL
    split
    · dsimp only
      have hs : SchedOnly (if s.value (watchLit w) == 0 then s.updateAfterRemovingVariable (IDX (watchLit w)) else s) s := by
        split
        · exact updateAfterRemovingVariable_sched s _
        · exact SchedOnly.refl s
      exact ⟨(ih _ _).1.trans hs.watches, fun v => ((ih _ _).2.1 v).trans (by rw [hs.flags]),
        (ih _ _).2.2.trans hs.fields.2.2.2.1⟩
    · dsimp only
      split
      · have h1 := updateAfterRemovingClause_sched (s.markClauseAsGarbage (watchRef w)) (watchRef w) unit
        have e : s.eliminateClause (watchRef w) unit =
            (s.markClauseAsGarbage (watchRef w)).updateAfterRemovingClause (watchRef w) unit := rfl
        obtain ⟨-, -, m3, -⟩ := markClauseAsGarbage_lf s (watchRef w)
        refine ⟨(ih _ _).1.trans ?_, fun v => ((ih _ _).2.1 v).trans ?_, (ih _ _).2.2.trans ?_⟩
        · rw [e, h1.watches, m3]
        · rw [e, h1.flags]; exact elimF_mcg _ _ v
        · rw [e, h1.fields.2.2.2.1]; exact mcg_vars _ _
      · exact ih _ _

/-- The watch loop of a unit on a list and on the list without some binary watches. -/
theorem fuwL_sim (unit : Lit) (p : UInt32 → Bool) (hp : ∀ w, watchIsBinary w = false → p w = true) :
    ∀ (L : List UInt32) (out out' : Array UInt32) (R V : Solver), SchedOnly (fv R) V →
      SchedOnly (fv (fuwL unit L out R).2) (fuwL unit (L.filter p) out' V).2 := by
  intro L
  induction L with
  | nil => intro out out' R V h; exact h
  | cons w L ih =>
    intro out out' R V h
    have hval : ∀ o, V.value o = R.value o := fun o => by
      show V.asg.values.get! _ = R.asg.values.get! _; rw [← h.asg]; rfl
    have har : V.arena = R.arena := by rw [← h.arena]; rfl
    by_cases hb : watchIsBinary w = true
    · have hs : SchedOnly (if R.value (watchLit w) == 0 then R.updateAfterRemovingVariable (IDX (watchLit w)) else R) R := by
        split
        · exact updateAfterRemovingVariable_sched R _
        · exact SchedOnly.refl R
      by_cases hk : p w = true
      · rw [List.filter_cons_of_pos hk]
        unfold fuwL
        rw [ite_eq_left hb, ite_eq_left hb]
        dsimp only
        have hsV : SchedOnly (if V.value (watchLit w) == 0 then V.updateAfterRemovingVariable (IDX (watchLit w)) else V) V := by
          split
          · exact updateAfterRemovingVariable_sched V _
          · exact SchedOnly.refl V
        exact ih (out.push w) (out'.push w) _ _ (h.fv_step hs hsV)
      · rw [List.filter_cons_of_neg hk]
        rw [fuwL.eq_2, ite_eq_left hb]
        dsimp only
        exact ih (out.push w) out' _ V (h.fv_step hs (SchedOnly.refl V))
    · have hk : p w = true := hp w (by simpa using hb)
      rw [List.filter_cons_of_pos hk]
      unfold fuwL
      rw [ite_eq_right hb, ite_eq_right hb]
      dsimp only
      rw [har]
      by_cases hg : (!R.arena.garbage (watchRef w)) = true
      · rw [ite_eq_left hg, ite_eq_left hg]
        obtain ⟨hp', e⟩ := h
        have h1 := updateAfterRemovingClause_sched (R.markClauseAsGarbage (watchRef w)) (watchRef w) unit
        have h2 := updateAfterRemovingClause_sched (V.markClauseAsGarbage (watchRef w)) (watchRef w) unit
        have h0 : SchedOnly (fv (R.markClauseAsGarbage (watchRef w))) (V.markClauseAsGarbage (watchRef w)) := by
          rw [fv_mcg, e, markClauseAsGarbage_sc]; exact ⟨hp', rfl⟩
        exact ih out out' _ _ (h0.fv_step h1 h2)
      · rw [ite_eq_right hg, ite_eq_right hg]
        exact ih out out' R V h

theorem fv_modifyWatches_const (s : Solver) (l : Lit) (X : WVec) :
    fv (s.modifyWatches l (fun _ => X)) =
      (fv s).modifyWatches l (fun _ => if l.toNat < 2 * s.vars.toNat then fvL s.flags X else X) := by
  unfold fv setW modifyWatches
  dsimp only
  congr 1
  apply Array.ext
  · simp [fvW_size]
  · intro j h1 h2
    have e1 : (fvW { s with watches := s.watches.modify l.toNat (fun _ => X) })[j]! =
        if j < 2 * s.vars.toNat then fvL s.flags ((s.watches.modify l.toNat (fun _ => X))[j]!)
        else ((s.watches.modify l.toNat (fun _ => X))[j]!) := fvW_get _ j
    rw [getElem!_pos _ j h1] at e1
    rw [e1, Array.getElem_modify]
    have h2' : j < (fvW s).size := by simpa using h2
    have e2 := fvW_get s j
    rw [getElem!_pos _ j h2'] at e2
    have hj : j < s.watches.size := by rw [← fvW_size]; exact h2'
    by_cases e : l.toNat = j
    · subst e
      rw [ite_eq_left rfl]
      have : (s.watches.modify l.toNat (fun _ => X))[l.toNat]! = X := by
        rw [getElem!_pos _ _ (by simpa using hj), Array.getElem_modify, ite_eq_left rfl]
      rw [this]
    · rw [ite_eq_right e]
      have : (s.watches.modify l.toNat (fun _ => X))[j]! = s.watches[j]! := by
        rw [getElem!_pos _ _ (by simpa using hj), Array.getElem_modify, ite_eq_right e, getElem!_pos s.watches j hj]
      rw [this, e2]

theorem filter_bin_keep (L : List UInt32) (p : UInt32 → Bool) (hp : ∀ w, watchIsBinary w = false → p w = true) :
    ((L.filter p).filter watchIsBinary).length = (L.filter p).length ↔
      (L.filter watchIsBinary).length = L.length := by
  rw [List.length_filter_eq_length_iff, List.length_filter_eq_length_iff]
  constructor
  · intro h w hw
    by_cases hb : watchIsBinary w = true
    · exact hb
    · exact h w (List.mem_filter.mpr ⟨hw, hp w (by simpa using hb)⟩)
  · intro h w hw; exact h w (List.mem_filter.mp hw).1

theorem filter_const_true (L : List UInt32) : L.filter (fun _ => true) = L :=
  List.filter_eq_self.mpr (fun _ _ => rfl)

theorem ful_sim (e : Nat) (i : Nat) (R V : Solver) (h : SchedOnly (fv R) V) :
    SchedOnly (fv (flushUnitsLoop e i R)) (flushUnitsLoop e i V) := by
  rw [flushUnitsLoop.eq_def e i R, flushUnitsLoop.eq_def e i V]
  by_cases hi : i < e
  · rw [ite_eq_left hi, ite_eq_left hi]
    dsimp only
    have hasg : V.asg = R.asg := by rw [← h.asg]; rfl
    rw [hasg]
    generalize R.asg.trail.get! i = unit
    -- the list of the unit in the view
    let P : UInt32 → Bool := if unit.toNat < 2 * R.vars.toNat then keepW R.flags else fun _ => true
    have hP : ∀ w, watchIsBinary w = false → P w = true := by
      intro w hw
      show (if unit.toNat < 2 * R.vars.toNat then keepW R.flags else fun _ => true) w = true
      split
      · unfold keepW; simp [hw]
      · rfl
    have hPd : P = if unit.toNat < 2 * R.vars.toNat then keepW R.flags else fun _ => true := rfl
    have hws : (V.watchesOf unit).data.toList = (R.watchesOf unit).data.toList.filter P := by
      unfold watchesOf; rw [← h.watches]
      show ((fv R).watchesOf unit).data.toList = _
      rw [fv_watchesOf, hPd]
      by_cases hl : unit.toNat < 2 * R.vars.toNat
      · rw [ite_eq_left hl, ite_eq_left hl, fvL_data]; rfl
      · rw [ite_eq_right hl, ite_eq_right hl, filter_const_true]; rfl
    generalize hW : R.watchesOf unit = ws at hws
    generalize hWV : V.watchesOf unit = vs at hws
    have hsz : vs.size = (ws.data.toList.filter P).length := by rw [← hws, Array.length_toList]; rfl
    by_cases hv0 : (vs.size == 0) = true
    · rw [ite_eq_left hv0]
      have hve : ws.data.toList.filter P = [] := by
        apply List.eq_nil_of_length_eq_zero; rw [← hsz]; simpa using hv0
      by_cases hr0 : (ws.size == 0) = true
      · rw [ite_eq_left hr0]; exact ful_sim e (i + 1) R V h
      · rw [ite_eq_right hr0]
        rw [fuw_eq]
        have hall : (ws.data.toList.filter watchIsBinary).length = ws.data.toList.length := by
          rw [List.length_filter_eq_length_iff]
          intro w hw
          by_cases hb : watchIsBinary w = true
          · exact hb
          · have : w ∈ ws.data.toList.filter P := List.mem_filter.mpr ⟨hw, hP w (by simpa using hb)⟩
            rw [hve] at this; simp at this
        have hout := fuwL_out unit (ws.data.toList.drop 0) #[] R
        have hS := fuwL_sim unit P hP (ws.data.toList.drop 0) #[] #[] R V h
        simp only [List.drop_zero] at hout hS ⊢
        rw [hve] at hS
        have hsz' : ((fuwL unit ws.data.toList #[] R).1.size == ws.size) = true := by
          have := congrArg List.length hout
          simp only [Array.length_toList, List.nil_append] at this
          rw [this, hall]; simp only [Array.length_toList, beq_iff_eq]; rfl
        rw [ite_eq_left hsz']
        exact ful_sim e (i + 1) _ V hS
    · rw [ite_eq_right hv0]
      have hr0 : ¬ (ws.size == 0) = true := by
        intro h0; apply hv0
        have : ws.size = 0 := by simpa using h0
        have hn : ws.data.toList = [] := List.eq_nil_of_length_eq_zero (by simp only [Array.length_toList]; exact this)
        rw [hsz, hn]; rfl
      rw [ite_eq_right hr0]
      rw [fuw_eq, fuw_eq]
      have hd : vs.data.toList.drop 0 = (ws.data.toList.drop 0).filter P := by
        simp only [List.drop_zero]; exact hws
      rw [hd]
      have hS := fuwL_sim unit P hP (ws.data.toList.drop 0) #[] #[] R V h
      obtain ⟨fw, fe, fvv⟩ := fuwL_frame unit (ws.data.toList.drop 0) #[] R
      have ho1 := fuwL_out unit (ws.data.toList.drop 0) #[] R
      have ho2 := fuwL_out unit ((ws.data.toList.drop 0).filter P) #[] V
      simp only [List.drop_zero, List.nil_append] at hS fw fe fvv ho1 ho2 ⊢
      generalize fuwL unit ws.data.toList #[] R = r1 at hS fw fe fvv ho1
      generalize fuwL unit (ws.data.toList.filter P) #[] V = r2 at hS ho2
      obtain ⟨o1, R1⟩ := r1
      obtain ⟨o2, V1⟩ := r2
      dsimp only at hS fw fe fvv ho1 ho2 ⊢
      have hc : (o1.size == ws.size) = (o2.size == vs.size) := by
        have l1 : o1.size = (ws.data.toList.filter watchIsBinary).length := by rw [← ho1, Array.length_toList]
        have l2 : o2.size = ((ws.data.toList.filter P).filter watchIsBinary).length := by
          rw [← ho2, Array.length_toList]
        have l4 : ws.size = ws.data.toList.length := by rw [Array.length_toList]; rfl
        rw [l1, l2, hsz, l4]
        have := filter_bin_keep ws.data.toList P hP
        by_cases q : (ws.data.toList.filter watchIsBinary).length = ws.data.toList.length
        · rw [q, this.mpr q]; simp
        · have q' : ¬ ((ws.data.toList.filter P).filter watchIsBinary).length =
              (ws.data.toList.filter P).length := fun e => q (this.mp e)
          rw [Bool.eq_false_iff.mpr (fun h => q (beq_iff_eq.mp h)), Bool.eq_false_iff.mpr (fun h => q' (beq_iff_eq.mp h))]
      rw [hc]
      split
      · exact ful_sim e (i + 1) R1 V1 hS
      · apply ful_sim e (i + 1)
        obtain ⟨hp, eq⟩ := hS
        refine ⟨hp, ?_⟩
        rw [fv_modifyWatches_const, eq]
        have hX : (if unit.toNat < 2 * R1.vars.toNat then fvL R1.flags ⟨o1⟩ else ⟨o1⟩) = (⟨o2⟩ : WVec) := by
          rw [fvv]
          rw [hPd] at ho2
          by_cases hl : unit.toNat < 2 * R.vars.toNat
          · rw [ite_eq_left hl]
            rw [ite_eq_left hl] at ho2
            rw [fvL_congr fe]
            apply congrArg WVec.mk
            apply Array.toList_inj.mp
            show (o1.filter (keepW R.flags)).toList = _
            rw [Array.toList_filter, ho1, ho2]
            rw [List.filter_filter, List.filter_filter]
            congr 1; funext w; rw [Bool.and_comm]
          · rw [ite_eq_right hl]
            rw [ite_eq_right hl, filter_const_true] at ho2
            apply congrArg WVec.mk
            apply Array.toList_inj.mp
            rw [ho1, ho2]
        rw [hX]
        rfl
  · rw [ite_eq_right hi, ite_eq_right hi]; exact h
termination_by e - i

theorem dplG_frame (bound : Nat) (s : Solver) (i : Nat) :
    (densePropagateLoopG bound s i).2.1.watches = s.watches ∧
      (∀ v, elimF (densePropagateLoopG bound s i).2.1.flags v = elimF s.flags v) ∧
      (densePropagateLoopG bound s i).2.1.vars = s.vars := by
  rw [densePropagateLoopG]
  split
  · dsimp only
    obtain ⟨f1, f2, f3⟩ := densePropagateLiteral_frame s (s.asg.trail.get! _)
    generalize s.densePropagateLiteral (s.asg.trail.get! _) = r at f1 f2 f3
    obtain ⟨res, X⟩ := r
    cases res
    · exact ⟨f1, f2, f3⟩
    · obtain ⟨g1, g2, g3⟩ := dplG_frame bound X (i + 1)
      exact ⟨g1.trans f1, fun v => (g2 v).trans (f2 v), g3.trans f3⟩
  · exact ⟨rfl, fun _ => rfl, rfl⟩
termination_by bound - i

theorem densePropagateG_frame (s : Solver) :
    s.densePropagateG.2.watches = s.watches ∧ (∀ v, elimF s.densePropagateG.2.flags v = elimF s.flags v) ∧
      s.densePropagateG.2.vars = s.vars := by
  unfold densePropagateG
  dsimp only
  have := dplG_frame s.vars.toNat s s.propagate
  generalize densePropagateLoopG s.vars.toNat s s.propagate = r at this
  obtain ⟨res, X, i⟩ := r
  cases res <;> exact this

/-- Flushing the units of a state whose view has the certificate of dense propagation: the view of
  the result is the result on the view, up to the schedule. -/
theorem flush_fv (R : Solver) (hK : KAt KD (fv R)) :
    SchedOnly (fv R.flushUnitsWhileConnectedG) (fv R).flushUnitsWhileConnectedG := by
  unfold flushUnitsWhileConnectedG
  dsimp only
  rw [show (fv R).asg = R.asg from rfl, show (fv R).propagate = R.propagate from rfl]
  split
  · exact SchedOnly.refl _
  · rw [densePropagateG_fv R hK]
    obtain ⟨f1, f2, f3⟩ := densePropagateG_frame (fv R)
    generalize (fv R).densePropagateG = r at f1 f2 f3
    obtain ⟨res, X⟩ := r
    dsimp only at f1 f2 f3 ⊢
    have hX : fv (setW X R.watches) = X := fv_setW f1 f2 f3
    cases res
    · show SchedOnly (fv (setW X R.watches)) X; rw [hX]; exact SchedOnly.refl X
    · show SchedOnly (fv (flushUnitsLoop (setW X R.watches).asg.trail.size R.propagate (setW X R.watches)))
        (flushUnitsLoop X.asg.trail.size R.propagate X)
      exact ful_sim _ _ _ _ (by rw [hX]; exact SchedOnly.refl X)

end FlushView

end Solver
end LeanKissat
