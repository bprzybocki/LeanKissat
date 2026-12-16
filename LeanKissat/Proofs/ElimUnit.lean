import LeanKissat.Proofs.ElimDI

/-!
# Units and satisfied clauses in dense mode

At the root every assignment of dense mode is a unit (`kissat_fast_binary_assign` and
`kissat_fast_assign_reference` at level 0 record the unit reason): `DI.unit` learns an implied
unit, `DI.garbage` removes a satisfied clause.
-/

namespace LeanKissat
namespace Solver

/-! ### Assignments ignore the arena, the watches and the mode -/

theorem deactivate_aww (s : Solver) (idx : UInt32) (A : Arena) (W : Array WVec) (b : Bool) (p : Nat) (m : ByteArray) :
    ({ s with arena := A, watches := W, watching := b, propagate := p, marks := m } : Solver).deactivateVariable idx =
      { s.deactivateVariable idx with arena := A, watches := W, watching := b, propagate := p, marks := m } := by
  unfold deactivateVariable
  dsimp only
  split <;> rename_i h1 <;> split <;> rename_i h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1

theorem markFixed_aww (s : Solver) (x : Lit) (A : Arena) (W : Array WVec) (b : Bool) (p : Nat) (m : ByteArray) :
    ({ s with arena := A, watches := W, watching := b, propagate := p, marks := m } : Solver).markFixedLiteral x =
      { s.markFixedLiteral x with arena := A, watches := W, watching := b, propagate := p, marks := m } := by
  unfold markFixedLiteral
  dsimp only
  have := deactivate_aww (s.setVarFlag (IDX x) VarFlags.fixed true) (IDX x) A W b p m
  rw [show (({ s with arena := A, watches := W, watching := b, propagate := p, marks := m } : Solver).setVarFlag (IDX x)
      VarFlags.fixed true) =
    { s.setVarFlag (IDX x) VarFlags.fixed true with arena := A, watches := W, watching := b, propagate := p, marks := m }
      from rfl, this]
  rfl

theorem learnedUnit_aww (s : Solver) (x : Lit) (A : Arena) (W : Array WVec) (b : Bool) (p : Nat) (m : ByteArray) :
    ({ s with arena := A, watches := W, watching := b, propagate := p, marks := m } : Solver).learnedUnit x =
      { s.learnedUnit x with arena := A, watches := W, watching := b, propagate := p, marks := m } := by
  unfold learnedUnit assignUnit assign
  dsimp only
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [markFixed_aww]

theorem learnedUnit_fields (s : Solver) (x : Lit) :
    (s.learnedUnit x).arena = s.arena ∧ (s.learnedUnit x).watches = s.watches ∧
    (s.learnedUnit x).watching = s.watching ∧ (s.learnedUnit x).propagate = s.propagate := by
  have h := learnedUnit_aww s x s.arena s.watches s.watching s.propagate s.marks
  have h1 := congrArg Solver.arena h
  have h2 := congrArg Solver.watches h
  have h3 := congrArg Solver.watching h
  have h4 := congrArg Solver.propagate h
  exact ⟨h1, h2, h3, h4⟩

theorem learnedUnit_marksEq (s : Solver) (x : Lit) : (s.learnedUnit x).marks = s.marks := by
  have h := learnedUnit_aww s x s.arena s.watches s.watching s.propagate s.marks
  have h5 := congrArg Solver.marks h
  exact h5

theorem learnedUnit_marks (s : Solver) (x : Lit) (m : ByteArray) :
    ({ s with marks := m } : Solver).learnedUnit x = { s.learnedUnit x with marks := m } := by
  obtain ⟨f1, f2, f3, f4⟩ := learnedUnit_fields s x
  calc ({ s with marks := m } : Solver).learnedUnit x
      = ({ s with arena := s.arena, watches := s.watches, watching := s.watching, propagate := s.propagate, marks := m } : Solver).learnedUnit x := rfl
    _ = { s.learnedUnit x with arena := s.arena, watches := s.watches, watching := s.watching, propagate := s.propagate, marks := m } :=
        learnedUnit_aww s x _ _ _ _ _
    _ = { s.learnedUnit x with marks := m } := by rw [← f1, ← f2, ← f3, ← f4]

theorem dsh_learnedUnit (t : Solver) (x : Lit) : dsh (t.learnedUnit x) = (dsh t).learnedUnit x := by
  obtain ⟨f1, f2, -, f4⟩ := learnedUnit_fields t x
  have f5 := learnedUnit_marksEq t x
  have e2 : (dsh t).learnedUnit x =
      { t.learnedUnit x with
        arena := gAll t.arena, watches := t.watches.map binOnly, watching := true, propagate := t.propagate, marks := zm t.marks } :=
    learnedUnit_aww t x _ _ _ _ _
  rw [e2]
  unfold dsh
  rw [f1, f2, ← f4, f5]

theorem bv_learnedUnit (t : Solver) (x : Lit) : bv (t.learnedUnit x) = (bv t).learnedUnit x := by
  obtain ⟨f1, f2, f3, f4⟩ := learnedUnit_fields t x
  have f5 := learnedUnit_marksEq t x
  have e2 : (bv t).learnedUnit x =
      { t.learnedUnit x with
        arena := t.arena, watches := t.watches.map binOnly, watching := t.watching, propagate := t.propagate, marks := t.marks } :=
    learnedUnit_aww t x _ _ _ _ _
  rw [e2]
  unfold bv
  rw [f2, ← f1, ← f3, ← f4, ← f5]

/-! ### Root assignments are units -/

theorem asg_assign_root (a : Asg) (probing : Bool) (b : Bool) (lit : Lit) (reason : UInt32) (hr : reason ≠ UNIT_REASON) :
    a.assign probing 0 b lit reason = a.assign probing 0 false lit UNIT_REASON := by
  unfold Asg.assign
  have hne : (reason == UNIT_REASON) = false := by simp [hr]
  simp only [hne, beq_self_eq_true, Bool.toUInt32, Bool.false_eq_true, ite_false, ite_true]
  have e1 : reason ^^^ ((reason ^^^ UNIT_REASON) &&& (0 - ((1 : UInt32) &&& ((0 : UInt32) ^^^ 1)))) =
      UNIT_REASON ^^^ ((UNIT_REASON ^^^ UNIT_REASON) &&& (0 - ((1 : UInt32) &&& ((1 : UInt32) ^^^ 1)))) := by
    generalize UNIT_REASON = u; bv_k
  have e2 : ((if b = true then (1 : UInt32) else 0) &&& (((1 : UInt32) &&& ((0 : UInt32) ^^^ 1)) ^^^ 1)) =
      ((0 : UInt32) &&& (((1 : UInt32) &&& ((1 : UInt32) ^^^ 1)) ^^^ 1)) := by
    cases b <;> decide
  rw [e1, e2]

theorem fastBinaryAssign_root (s : Solver) (other lit : Lit) (ho : other.toNat < 2 ^ 31) :
    s.fastBinaryAssign s.probing 0 lit other = s.learnedUnit lit := by
  unfold fastBinaryAssign
  simp only [bne_self_eq_false, Bool.false_and, Bool.and_false]
  show s.assign s.probing 0 true lit other = s.assign s.probing 0 false lit UNIT_REASON
  unfold assign
  dsimp only
  rw [asg_assign_root _ _ _ _ _ (by intro e; unfold UNIT_REASON at e; rw [e] at ho; simp at ho)]

theorem assignReference_root (s : Solver) (lit : Lit) (ref : Ref) (hl : s.assignmentLevel lit ref = 0)
    (hr : ref ≠ UNIT_REASON) : s.assignReference lit ref = s.learnedUnit lit := by
  unfold assignReference
  rw [hl]
  show s.assign s.probing 0 false lit ref = s.assign s.probing 0 false lit UNIT_REASON
  unfold assign
  dsimp only
  rw [asg_assign_root _ _ _ _ _ hr]

/-! ### Learning a unit -/

section Unit
variable {Φ : (Nat → Bool) → Prop}

theorem deactivate_li (s : Solver) (idx : UInt32) :
    (s.deactivateVariable idx).lastIrredundant = s.lastIrredundant := by
  unfold deactivateVariable
  dsimp only
  split <;> rfl

theorem learnedUnit_li (s : Solver) (x : Lit) : (s.learnedUnit x).lastIrredundant = s.lastIrredundant := by
  have e1 : (s.learnedUnit x).lastIrredundant = (s.markFixedLiteral x).lastIrredundant := by
    show (s.assign s.probing 0 false x UNIT_REASON).lastIrredundant = _
    unfold assign
    simp only [beq_self_eq_true, ↓reduceIte]
  have e2 : (s.markFixedLiteral x).lastIrredundant =
      ((s.setVarFlag (IDX x) VarFlags.fixed true).deactivateVariable (IDX x)).lastIrredundant := rfl
  rw [e1, e2, deactivate_li]
  rfl

theorem learnedUnit_trailL (s : Solver) (x : Lit) : (s.learnedUnit x).trailL = s.trailL ++ [x] := by
  show (s.assign s.probing 0 false x UNIT_REASON).trailL = _
  unfold trailL; rw [assign_asg_eq]; exact Asg.assign_trail_view _ _ _ _ _ _

theorem learnedUnit_elimF (s : Solver) (x : Lit) (v : Nat) (hv : v ≠ (IDX x).toNat) :
    elimF (s.learnedUnit x).flags v = elimF s.flags v := by
  have e : (s.learnedUnit x).flags = (s.markFixedLiteral x).flags := by
    show (s.assign s.probing 0 false x UNIT_REASON).flags = _
    rw [assign_flags_eq]; rfl
  have := congrArg Prod.snd (fxK_markFixed s x v hv)
  rw [e]; exact this

/-- Learning an implied unassigned unit keeps the invariant of dense mode. -/
theorem isTrue_learnedUnit {t : Solver} (hc : t.Core) {x : Lit} (hx : t.ValidLit x) (hun : ¬ t.IsFalse x)
    {y : Lit} (hy : t.IsTrue y) : (t.learnedUnit x).IsTrue y :=
  (learnedUnit_isTrue hc hx y).mpr (Or.inr ⟨fun e => by
    rw [e] at hy; exact hun ((hc.valCons (NOT x)).1.mp hy |> fun h' => by rw [NOT_NOT] at h'; exact h'), hy⟩)

/-- A learned unit keeps `DGood`: a non-false literal made false is on the trail at its end. -/
theorem dgood_learnedUnit {t : Solver} {P : Nat} {r : Ref} (hc : t.Core) {x : Lit} (hx : t.ValidLit x)
    (hun : ¬ t.IsTrue x ∧ ¬ t.IsFalse x) (hP : P ≤ t.trailL.length) (h : DGood t P r) :
    DGood (t.learnedUnit x) P r := by
  obtain ⟨f1, -, -, -⟩ := learnedUnit_fields t x
  have hF := learnedUnit_isFalse hc hx
  have hTr := learnedUnit_trailL t x
  have hcl : (t.learnedUnit x).clauseL r = t.clauseL r := by unfold clauseL; rw [f1]
  rcases h with ⟨y, hy, hyt⟩ | ⟨y, hy, z, hz, hyz, hny, hnz⟩ | ⟨y, hy, p, hp, hpe⟩
  · exact Or.inl ⟨y, by rw [hcl]; exact hy, isTrue_learnedUnit hc hx hun.2 hyt⟩
  · have pend : ∀ w ∈ t.clauseL r, ¬ t.IsFalse w → (t.learnedUnit x).IsFalse w →
        DGood (t.learnedUnit x) P r := by
      intro w hw hnw hf'
      rcases (hF w).mp hf' with e | ⟨_, hf⟩
      · exact Or.inr (Or.inr ⟨w, by rw [hcl]; exact hw, t.trailL.length, hP, by rw [hTr, e, NOT_NOT]; simp⟩)
      · exact absurd hf hnw
    by_cases fy : (t.learnedUnit x).IsFalse y
    · exact pend y hy hny fy
    by_cases fz : (t.learnedUnit x).IsFalse z
    · exact pend z hz hnz fz
    exact Or.inr (Or.inl ⟨y, by rw [hcl]; exact hy, z, by rw [hcl]; exact hz, hyz, fy, fz⟩)
  · refine Or.inr (Or.inr ⟨y, by rw [hcl]; exact hy, p, hp, ?_⟩)
    have hpl' : p < t.trailL.length := (List.getElem?_eq_some_iff.mp hpe).1
    rw [hTr, List.getElem?_append_left hpl']; exact hpe

theorem DI.unit {S : Solver → Prop} {P0 : Nat} {conn : Bool} {t : Solver} {sb : Bool} (h : DI Φ S P0 conn t sb) {x : Lit}
    (hx : t.ValidLit x) (hun : ¬ t.IsTrue x ∧ ¬ t.IsFalse x) (hnv : nvF t.flags t.asg (IDX x).toNat = false)
    (hi : Implied Φ [x]) : DI Φ S P0 conn (t.learnedUnit x) sb := by
  obtain ⟨f1, f2, f3, f4⟩ := learnedUnit_fields t x
  obtain ⟨g1, g2, -, g4⟩ := learnedUnit_frame (s := t) x
  have hY := h.shd
  have hc : t.Core := core_congr (t := t) (v := dsh t) rfl rfl hY.inv.core
  obtain ⟨hU, hM⟩ := learnedUnit_spec hY hx hun hnv hi
  have hA : ActF t.flags t.asg t.vars.toNat := hY.act.core
  have hN : NSame t.flags t.asg (t.learnedUnit x).flags (t.learnedUnit x).asg t.vars.toNat :=
    (actF_solverAssign (W := t) hA hc hx hun hnv t.probing 0 false UNIT_REASON).2
  have hTr := learnedUnit_trailL t x
  have hT := learnedUnit_isTrue hc hx
  have hF := learnedUnit_isFalse hc hx
  have hpl : t.propagate ≤ t.trailL.length := by
    have := hY.inv.levelOK.propLe; exact this
  have hlive : ∀ r, (t.learnedUnit x).LiveRef r ↔ t.LiveRef r := fun r => by unfold LiveRef refsL; rw [f1]
  have hcl : ∀ r, (t.learnedUnit x).clauseL r = t.clauseL r := fun r => by unfold clauseL; rw [f1]
  have hval : ∀ y, (t.learnedUnit x).ValidLit y ↔ t.ValidLit y := fun y => by unfold ValidLit; rw [g2]
  have hnvq : ∀ y : Lit, t.ValidLit y → nvF (t.learnedUnit x).flags (t.learnedUnit x).asg (IDX y).toNat =
      nvF t.flags t.asg (IDX y).toNat := fun y hy => hN _ hy
  refine ⟨by rw [dsh_learnedUnit]; exact hU, by rw [f1]; exact h.lay, by rw [g1]; exact h.level,
    by rw [g4]; exact h.incons, by rw [f3]; exact h.dense, by rw [f4]; exact h.p0,
    fun hc' => by rw [f4]; exact h.pconn hc', fun l hl w hw hb => ?_, fun l hl => ?_, fun r hr => ?_,
    fun r hr => ?_, fun r hr hred x' hx' => ?_, fun r hr x' hx' => ?_, fun hc' r hr hred x' hx' => ?_,
    fun r hr hred => ?_, fun r hr hred => ?_, ?_, h.li.congr f1 (learnedUnit_li t x),
    h.fr.congr f1 (LKey.fr (assign_lkey t t.probing 0 false x UNIT_REASON)),
    fun r hr => by rw [hcl]; exact h.taut r ((hlive r).mp hr),
    fun a b hab => h.btaut a b (by unfold DBin watchesOf at hab ⊢; rw [f2] at hab; exact hab), h.rclr.congr f1⟩
  · unfold watchesOf at hw; rw [f2] at hw
    rw [g2] at hl
    obtain ⟨o1, o2, o3⟩ := h.occ l hl w hw hb
    refine ⟨by unfold refsL; rw [f1]; exact o1, by rw [f1]; exact o2, o3.imp fun o3 hg => ?_⟩
    rw [hcl]; exact o3 (by rw [f1] at hg; exact hg)
  · unfold watchesOf; rw [f2]; rw [g2] at hl; exact h.hiw l hl
  · obtain ⟨a1, a2, a3⟩ := h.live r ((hlive r).mp hr)
    refine ⟨by rw [f1]; exact a1, by rw [hcl]; exact a2, fun y hy => ?_⟩
    rw [hcl] at hy; exact (hval y).mpr (a3 y hy)
  · rw [hcl]; exact h.db r ((hlive r).mp hr)
  · have hr' := (hlive r).mp hr
    rw [hcl] at hx'
    rw [f1] at hred
    rw [hnvq x' ((h.live r hr').2.2 x' hx')]; exact h.act r hr' hred x' hx'
  · have hr' := (hlive r).mp hr
    rw [hcl] at hx'
    have hv := (h.live r hr').2.2 x' hx'
    rw [hnvq x' hv]
    rcases h.ract r hr' x' hx' with e | e
    · exact Or.inl e
    · by_cases ev : (IDX x').toNat = (IDX x).toNat
      · exfalso
        have : elimF t.flags (IDX x).toNat = false := hA.elim_of_nv hx hnv
        rw [← ev, e] at this; simp at this
      · exact Or.inr (by rw [learnedUnit_elimF t x _ ev]; exact e)
  · rw [hcl] at hx'
    have := h.conn hc' r ((hlive r).mp hr) (by rw [f1] at hred; exact hred) x' hx'
    unfold watchesOf; rw [f2]; exact this
  · have hr' := (hlive r).mp hr
    rw [f1] at hred
    exact dgood_learnedUnit hc hx hun (by have := h.p0; omega) (h.good r hr' hred)
  · have hr' := (hlive r).mp hr
    rw [f1] at hred
    rcases h.red r hr' hred with ⟨y, hy, hyt⟩ | hnff
    · exact Or.inl ⟨y, by rw [hcl]; exact hy, (hT y).mpr (Or.inr ⟨fun e => by
        rw [e] at hyt; exact hun.2 ((hc.valCons (NOT x)).1.mp hyt |> fun h' => by rw [NOT_NOT] at h'; exact h'), hyt⟩)⟩
    · right
      have back : ∀ y, FF (t.learnedUnit x) y → FF t y := by
        intro y ⟨hy, hn⟩
        rcases (hF y).mp hy with e | ⟨_, hf⟩
        · exfalso; apply hn; rw [hTr, e, NOT_NOT]; simp
        · exact ⟨hf, fun hm => hn (by rw [hTr]; exact List.mem_append_left _ hm)⟩
      rw [f1]
      exact ⟨fun hf => hnff.1 (back _ hf), fun hf => hnff.2 (back _ hf)⟩
  · -- coverage: units only add root-true literals
    have hc2 : TRel (bv t) (bv (t.learnedUnit x)) := by
      have ea1 : ((dsh t).learnedUnit x).asg = (t.learnedUnit x).asg := by rw [← dsh_learnedUnit]; rfl
      have ea2 : ((bv t).learnedUnit x).asg = (t.learnedUnit x).asg := by rw [← bv_learnedUnit]; rfl
      have er : ∀ y, (dsh t).RootTrue y → ((bv t).learnedUnit x).RootTrue y := fun y hy => by
        have := hM.mono.roots y hy
        unfold RootTrue IsTrue lvl at this ⊢; rw [ea1] at this; rw [ea2]; exact this
      have i1 : ((dsh t).learnedUnit x).importLit = (t.learnedUnit x).importLit := by rw [← dsh_learnedUnit]; rfl
      have i2 : ((bv t).learnedUnit x).importLit = (t.learnedUnit x).importLit := by rw [← bv_learnedUnit]; rfl
      have j1 : ((dsh t).learnedUnit x).importBits = (t.learnedUnit x).importBits := by rw [← dsh_learnedUnit]; rfl
      have j2 : ((bv t).learnedUnit x).importBits = (t.learnedUnit x).importBits := by rw [← bv_learnedUnit]; rfl
      have k1 : ((dsh t).learnedUnit x).extend = (t.learnedUnit x).extend := by rw [← dsh_learnedUnit]; rfl
      have k2 : ((bv t).learnedUnit x).extend = (t.learnedUnit x).extend := by rw [← bv_learnedUnit]; rfl
      rw [bv_learnedUnit]
      refine TRel.of_tau (fun τ hτ => ⟨hτ.neg, fun d hd => hτ.irr d ?_, fun y hy => hτ.roots y (er y hy)⟩)
        (by rw [i2, ← i1]; exact hM.imap.1) (by rw [j2, ← j1]; exact hM.imap.2.1) (by rw [k2, ← k1]; exact hM.imap.2.2)
      have e := learnedUnit_fields (bv t) x
      rcases hd with ⟨r, hr, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
      · refine Or.inl ⟨r, ?_, ?_, ?_⟩
        · unfold LiveRef refsL at hr ⊢; rw [e.1]; exact hr
        · rw [e.1]; exact hred
        · unfold clauseL; rw [e.1]
      · refine Or.inr ⟨a, b, ?_, rfl⟩
        unfold BinWatched entries watchesOf at hab ⊢; rw [e.2.1]; exact hab
    exact h.cov.trans hc2

end Unit

/-! ### Removing a clause -/

section Garbage
variable {Φ : (Nat → Bool) → Prop}

theorem markClauseAsGarbage_shape (s : Solver) (r : Ref) :
    s.markClauseAsGarbage r =
      { s with
        flags := (s.markClauseAsGarbage r).flags, stats := (s.markClauseAsGarbage r).stats
        arena := s.arena.setGarbage r true } := by
  cases hred : s.arena.redundant r
  · have h1 := markClauseAsGarbage_irr_strip s r hred
    generalize s.markClauseAsGarbage r = u at h1 ⊢
    calc u = { strip u with flags := u.flags, stats := u.stats } := rfl
      _ = { strip ({ s with arena := s.arena.setGarbage r true } : Solver) with flags := u.flags, stats := u.stats } := by
          rw [h1]
      _ = _ := rfl
  · unfold markClauseAsGarbage
    simp only [hred, Bool.not_true, Bool.false_eq_true, ite_false]
    generalize (s.decClause true false).stats = st
    rfl

/-- Marking a live clause as garbage keeps the invariant of dense mode, given the coverage. -/
theorem DI.garbage {S : Solver → Prop} {P0 : Nat} {conn : Bool} {t : Solver} {sb : Bool} (h : DI Φ S P0 conn t sb)
    {r : Ref} (hr : r ∈ t.refsL) (hcov : CovP S (bv (t.markClauseAsGarbage r))) :
    DI Φ S P0 conn (t.markClauseAsGarbage r) sb := by
  have hsh := markClauseAsGarbage_shape t r
  obtain ⟨-, m2, m3, m4⟩ := markClauseAsGarbage_lf t r
  have m5 := markClauseAsGarbage_fxS t r
  generalize hu : t.markClauseAsGarbage r = u at hsh m2 m3 m4 m5 hcov ⊢
  have hlay := h.lay
  obtain ⟨G, hg, hother⟩ := setGarbage_gset hlay hr
  have hch : u.arena.chain 0 u.arena.sizeWards = t.arena.chain 0 t.arena.sizeWards := by rw [m2]; exact G.chain hlay
  have hrefs : u.refsL = t.refsL := hch
  have hsz : ∀ x ∈ t.refsL, u.arena.size x = t.arena.size x ∧ u.arena.litsL x = t.arena.litsL x := fun x hx => by
    rw [m2]; exact ⟨(G.size hlay hx).1, (G.size hlay hx).2.2⟩
  have hcl : ∀ x ∈ t.refsL, u.clauseL x = t.clauseL x := fun x hx => by
    rw [clauseL_eq_litsL, clauseL_eq_litsL]; exact (hsz x hx).2
  have hred : ∀ x ∈ t.refsL, u.arena.redundant x = t.arena.redundant x := fun x hx => by
    rw [m2]; exact (G.flags hx).1
  have hgar : ∀ x ∈ t.refsL, x ≠ r → u.arena.garbage x = t.arena.garbage x := fun x hx hne => by
    rw [m2]; exact garbage_of_word0 (hother x hx hne)
  have hgr : u.arena.garbage r = true := by rw [m2]; exact hg
  have hlive : ∀ x, u.LiveRef x → t.LiveRef x ∧ x ≠ r := by
    intro x ⟨h1, h2⟩
    rw [hrefs] at h1
    have hne : x ≠ r := fun e => by rw [e, hgr] at h2; simp at h2
    exact ⟨⟨h1, by rw [← hgar x h1 hne]; exact h2⟩, hne⟩
  have hasg : u.asg = t.asg := by rw [hsh]
  have hv : u.vars = t.vars := by rw [hsh]
  have hw : u.watches = t.watches := m3
  have hnvq : ∀ v, nvF u.flags u.asg v = nvF t.flags t.asg v := by
    intro v; unfold nvF actF; rw [hasg]
    have := congrFun m4 v; unfold actF at this; rw [this]
  have helim : ∀ v, elimF u.flags v = elimF t.flags v := fun v => by
    have := congrArg (fun p => (p.1 v).2) m5; exact this
  have hT : ∀ y, u.IsTrue y ↔ t.IsTrue y := fun y => by unfold IsTrue; rw [hasg]
  have hF : ∀ y, u.IsFalse y ↔ t.IsFalse y := fun y => by unfold IsFalse; rw [hasg]
  have hTr : u.trailL = t.trailL := by unfold trailL; rw [hasg]
  -- the shadow
  have hY : SearchInv Φ ({ dsh t with flags := u.flags, stats := u.stats } : Solver) :=
    (sfr_of_stripX (t := { dsh t with flags := u.flags, stats := u.stats }) (s := dsh t) rfl rfl rfl m4 m5).searchInv h.shd
  have hT' : dsh u = { ({ dsh t with flags := u.flags, stats := u.stats } : Solver) with arena := (dsh u).arena } := by
    unfold dsh
    rw [hsh]
  have hlu : u.arena.Layout := by rw [m2]; exact G.layout hlay
  have hshd : SearchInv Φ (dsh u) :=
    searchInv_sh_congr hY h.level hT' (gAll_spec _ hlu).2.1 (sh_noLive (s := u) hlu)
      (by show (gAll u.arena).chain 0 (gAll u.arena).sizeWards = (gAll t.arena).chain 0 (gAll t.arena).sizeWards
          rw [(gAll_spec _ hlu).2.2.1, (gAll_spec _ hlay).2.2.1, hch])
  have hval : ∀ y, u.ValidLit y ↔ t.ValidLit y := fun y => by unfold ValidLit; rw [hv]
  have hgood : ∀ x, t.LiveRef x → x ≠ r → ∀ P, DGood t P x → DGood u P x := by
    intro x hx hne P hg
    exact hg.transfer (hcl x hx.1) hT hF hTr
  refine ⟨hshd, hlu, by rw [hsh]; exact h.level, by rw [hsh]; exact h.incons, by rw [hsh]; exact h.dense,
    by rw [hsh]; exact h.p0, fun hc => by rw [hsh]; exact h.pconn hc, fun l hl w hw hb => ?_, fun l hl => ?_,
    fun x hx => ?_, fun x hx => ?_, fun x hx hrd y hy => ?_, fun x hx y hy => ?_, fun hc x hx hrd y hy => ?_,
    fun x hx hrd => ?_, fun x hx hrd => ?_, hcov, fun x hx hrd => ?_,
    h.fr.mono (by rw [hsh]) (fun r hr => ⟨(hlive r hr).1, hred r (hlive r hr).1.1⟩),
    fun x hx => by obtain ⟨hx', -⟩ := hlive x hx; rw [hcl x hx'.1]; exact h.taut x hx',
    fun a b hab => h.btaut a b (by unfold DBin watchesOf at hab ⊢; rw [m3] at hab; exact hab),
    h.rclr.mono (fun x hx => ⟨(hlive x hx).1, by rw [m2]; exact G.reason (hlive x hx).1.1⟩)⟩
  · rw [hv] at hl
    have hw' : w ∈ (t.watchesOf l).data.toList := by unfold watchesOf at hw ⊢; rw [← m3]; exact hw
    obtain ⟨o1, o2, o3⟩ := h.occ l hl w hw' hb
    refine ⟨by rw [hrefs]; exact o1, by rw [hred _ o1]; exact o2, o3.imp fun o3 hg => ?_⟩
    have hne : watchRef w ≠ r := fun e => by rw [e, hgr] at hg; simp at hg
    rw [hcl _ o1]; exact o3 (by rw [← hgar _ o1 hne]; exact hg)
  · unfold watchesOf; rw [m3]; rw [hv] at hl; exact h.hiw l hl
  · obtain ⟨hx', -⟩ := hlive x hx
    obtain ⟨a1, a2, a3⟩ := h.live x hx'
    refine ⟨by rw [(hsz x hx'.1).1]; exact a1, by rw [hcl x hx'.1]; exact a2, fun y hy => ?_⟩
    rw [hcl x hx'.1] at hy; exact (hval y).mpr (a3 y hy)
  · obtain ⟨hx', -⟩ := hlive x hx
    rw [hcl x hx'.1]; exact h.db x hx'
  · obtain ⟨hx', -⟩ := hlive x hx
    rw [hcl x hx'.1] at hy; rw [hred x hx'.1] at hrd
    rw [hnvq]; exact h.act x hx' hrd y hy
  · obtain ⟨hx', -⟩ := hlive x hx
    rw [hcl x hx'.1] at hy
    rw [hnvq, helim]; exact h.ract x hx' y hy
  · obtain ⟨hx', -⟩ := hlive x hx
    rw [hcl x hx'.1] at hy; rw [hred x hx'.1] at hrd
    unfold watchesOf; rw [m3]; exact h.conn hc x hx' hrd y hy
  · obtain ⟨hx', hne⟩ := hlive x hx
    rw [hred x hx'.1] at hrd
    exact hgood x hx' hne P0 (h.good x hx' hrd)
  · obtain ⟨hx', hne⟩ := hlive x hx
    rw [hred x hx'.1] at hrd
    have h3 := (h.live x hx').1
    have e0 : u.arena.lit x 0 = t.arena.lit x 0 := lit_eq_of_litsL_eq (hsz x hx'.1).2 (by rw [(hsz x hx'.1).1]; omega)
    have e1 : u.arena.lit x 1 = t.arena.lit x 1 := lit_eq_of_litsL_eq (hsz x hx'.1).2 (by rw [(hsz x hx'.1).1]; omega)
    rcases h.red x hx' hrd with ⟨y, hy, hyt⟩ | hnff
    · exact Or.inl ⟨y, by rw [hcl x hx'.1]; exact hy, (hT y).mpr hyt⟩
    · right
      rw [e0, e1]
      exact ⟨fun ⟨a1, a2⟩ => hnff.1 ⟨(hF _).mp a1, by rw [← hTr]; exact a2⟩,
        fun ⟨b1, b2⟩ => hnff.2 ⟨(hF _).mp b1, by rw [← hTr]; exact b2⟩⟩
  · have e : u.lastIrredundant = t.lastIrredundant := by rw [hsh]
    exact h.li.mono e (fun r hr => ⟨(hlive r hr).1, hred r (hlive r hr).1.1⟩) x hx hrd

/-- The coverage after removing a satisfied clause. -/
theorem DI.cov_sat {S : Solver → Prop} {P0 : Nat} {conn : Bool} {t : Solver} {sb : Bool} (h : DI Φ S P0 conn t sb) {r : Ref}
    (hr : r ∈ t.refsL) (hsat : ∃ y ∈ t.clauseL r, t.IsTrue y) : CovP S (bv (t.markClauseAsGarbage r)) := by
  have hsh := markClauseAsGarbage_shape t r
  obtain ⟨-, m2, m3, -⟩ := markClauseAsGarbage_lf t r
  have hlay := h.lay
  obtain ⟨G, hg, hother⟩ := setGarbage_gset hlay hr
  generalize hu : t.markClauseAsGarbage r = u at hsh m2 m3 ⊢
  have hch : u.arena.chain 0 u.arena.sizeWards = t.arena.chain 0 t.arena.sizeWards := by rw [m2]; exact G.chain hlay
  have hasg : u.asg = t.asg := by rw [hsh]
  have hlv0 : ∀ y, t.IsTrue y → t.lvl y = 0 := fun y hy => by
    have h' := h.shd.inv.levelOK.trueLe y hy; rw [show (dsh t).level = 0 from h.level] at h'
    show (dsh t).lvl y = 0
    simpa using h'
  refine h.cov.trans (TRel.of_tau (fun τ hτ => ⟨hτ.neg, fun d hd => ?_, fun y hy => hτ.roots y (by
      unfold RootTrue IsTrue lvl at hy ⊢; show _ ∧ _; rw [show (bv u).asg = t.asg from hasg]; exact hy)⟩)
    (by rw [hsh]; rfl) (by rw [hsh]; rfl) (by rw [hsh]; rfl))
  rcases hd with ⟨x, hx, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
  · by_cases e : x = r
    · subst e
      obtain ⟨y, hy, hyt⟩ := hsat
      refine ⟨y, hy, hτ.roots y ⟨?_, ?_⟩⟩
      · show u.IsTrue y; unfold IsTrue; rw [hasg]; exact hyt
      · show u.lvl y = 0; unfold lvl; rw [hasg]; exact hlv0 y hyt
    · have hx1 : x ∈ (bv u).refsL := by
        show x ∈ u.arena.chain 0 u.arena.sizeWards; rw [hch]; exact hx.1
      have hsz := G.size hlay hx.1
      apply hτ.irr
      refine Or.inl ⟨x, ⟨hx1, ?_⟩, ?_, ?_⟩
      · show u.arena.garbage x = false
        rw [m2, garbage_of_word0 (hother x hx.1 e)]; exact hx.2
      · show u.arena.redundant x = false; rw [m2, (G.flags hx.1).1]; exact hred
      · show t.clauseL x = u.clauseL x
        rw [clauseL_eq_litsL, clauseL_eq_litsL, m2, hsz.2.2]
  · apply hτ.irr
    refine Or.inr ⟨a, b, ?_, rfl⟩
    unfold BinWatched entries watchesOf at hab ⊢
    show WEntry.bin b ∈ parseWatches ((u.watches.map binOnly)[a.toNat]!).data.toList
    rw [m3]; exact hab

/-- Removing a satisfied clause keeps the invariant of dense mode. -/
theorem DI.garbageSat {S : Solver → Prop} {P0 : Nat} {conn : Bool} {t : Solver} {sb : Bool} (h : DI Φ S P0 conn t sb)
    {r : Ref} (hr : r ∈ t.refsL) (hsat : ∃ y ∈ t.clauseL r, t.IsTrue y) : DI Φ S P0 conn (t.markClauseAsGarbage r) sb :=
  h.garbage hr (h.cov_sat hr hsat)

/-- The schedule of the elimination candidates is not part of the invariant. -/
theorem DI.schedule {S : Solver → Prop} {P0 : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P0 conn t) (hp : Heap) :
    DI Φ S P0 conn { t with schedule := hp } := by
  have hf : SFr ({ dsh t with schedule := hp } : Solver) (dsh t) := by sf_rfl
  refine ⟨hf.searchInv h.shd, h.lay, h.level, h.incons, h.dense, h.p0, h.pconn, h.occ, h.hiw, h.live, h.db, h.act,
    h.ract, h.conn, h.good, h.red, h.cov.trans (TRel.of_tau (fun _ hτ => ⟨hτ.neg, fun d hd => hτ.irr d hd,
      fun y hy => hτ.roots y hy⟩) rfl rfl rfl), h.li, h.fr, h.taut, h.btaut, h.rclr⟩

end Garbage

/-! ### The schedule updates only change the schedule -/

/-- `t'` is `t` with another schedule. -/
def SchedOnly (t' t : Solver) : Prop := ∃ hp : Heap, t' = { t with schedule := hp }

theorem SchedOnly.refl (t : Solver) : SchedOnly t t := ⟨t.schedule, rfl⟩

theorem SchedOnly.trans {a b c : Solver} (h1 : SchedOnly a b) (h2 : SchedOnly b c) : SchedOnly a c := by
  obtain ⟨h, rfl⟩ := h1; obtain ⟨h', rfl⟩ := h2; exact ⟨h, rfl⟩

theorem updateVariableScore_sched (t : Solver) (idx : UInt32) : SchedOnly (t.updateVariableScore idx) t := ⟨_, rfl⟩

theorem updateAfterRemovingVariable_sched (t : Solver) (idx : UInt32) :
    SchedOnly (t.updateAfterRemovingVariable idx) t := by
  unfold updateAfterRemovingVariable
  split
  · exact SchedOnly.refl t
  split
  · exact SchedOnly.refl t
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · exact updateVariableScore_sched t idx

theorem foldl_sched {α : Type} (f : Solver → α → Solver) (hf : ∀ t a, SchedOnly (f t a) t) :
    ∀ (L : List α) (t : Solver), SchedOnly (L.foldl f t) t := by
  intro L
  induction L with
  | nil => intro t; exact SchedOnly.refl t
  | cons a L ih => intro t; exact (ih (f t a)).trans (hf t a)

theorem updateAfterRemovingClause_sched (t : Solver) (c : Ref) (except : Lit) :
    SchedOnly (t.updateAfterRemovingClause c except) t := by
  unfold updateAfterRemovingClause
  split
  · exact SchedOnly.refl t
  · rw [← Array.foldl_toList]
    exact foldl_sched _ (fun t lit => by
      split
      · exact updateAfterRemovingVariable_sched t _
      · exact SchedOnly.refl t) _ t

theorem updateAfterAddingStack_sched (t : Solver) (stack : Array Lit) :
    SchedOnly (t.updateAfterAddingStack stack) t := by
  unfold updateAfterAddingStack
  split
  · exact SchedOnly.refl t
  · rw [← Array.foldl_toList]
    exact foldl_sched _ (fun t lit => updateVariableScore_sched t _) _ t

theorem DI.sched {Φ : (Nat → Bool) → Prop} {S : Solver → Prop} {P0 : Nat} {conn : Bool} {t t' : Solver}
    (h : DI Φ S P0 conn t) (hs : SchedOnly t' t) : DI Φ S P0 conn t' := by
  obtain ⟨hp, rfl⟩ := hs; exact h.schedule hp

end Solver
end LeanKissat
