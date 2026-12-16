import LeanKissat.Proofs.ElimAdd

/-!
# Connecting the resolvents (`connect_resolvents`)

The resolvents are scanned one by one (`connectResolventsLoop`): satisfied resolvents are skipped,
false literals dropped, the empty resolvent makes the state inconsistent, a unit is learned and the
other resolvents are added as irredundant clauses (binary or large, connected in dense mode). If the
arena is exhausted (`outOfResources`, a fatal error in C) the clause is not added.
-/

namespace LeanKissat
namespace Solver

section Clause
variable {Φ : (Nat → Bool) → Prop}

/-! ### The collected clause is not part of the invariant -/

theorem SearchInv.setClause {s : Solver} (hs : SearchInv Φ s) (c : U32Vec) (hc : c.size = 0) :
    SearchInv Φ { s with clause := c } := by
  have hsame : Same ({ s with clause := c } : Solver) s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hflg : Flg ({ s with clause := c } : Solver) = Flg s := rfl
  refine ⟨hsame.sinv hs.inv, fun d hd => ?_, fun i b hb => hs.clean i b hb, hc,
    fun e => hs.incons e, hs.watching, hs.imp.flg hflg, hs.marks.congr rfl rfl,
    hs.ll.congr rfl rfl, hs.act.of_dec rfl rfl rfl hsame.inDB (fun _ h => h) rfl rfl,
    XInv.congr (s := s) rfl rfl rfl hs.x, hs.levelsEmpty, hs.shrinkEmpty, hs.anaEmpty, hs.cap⟩
  unfold InvS; rw [hsame.invSAt, hsame.propagate]; exact hs.invS d ((hsame.inDB d).mp hd)

theorem DI.setClause {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t)
    (c : U32Vec) (hc : c.size = 0) : DI Φ S P conn { t with clause := c } :=
  ⟨h.shd.setClause c hc, h.lay, h.level, h.incons, h.dense, h.p0, h.pconn, h.occ, h.hiw, h.live, h.db, h.act,
    h.ract, h.conn, h.good, h.red, h.cov.trans (TRel.of_tau (fun _ hτ => ⟨hτ.neg, fun d hd => hτ.irr d hd,
      fun y hy => hτ.roots y hy⟩) rfl rfl rfl), h.li, h.fr, h.taut, h.btaut, h.rclr⟩

theorem DI.setOOR {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} {sb : Bool} (h : DI Φ S P conn t sb) :
    DI Φ S P conn { t with outOfResources := true } sb := by
  have hf : SFr ({ dsh t with outOfResources := true } : Solver) (dsh t) := by sf_rfl
  exact ⟨hf.searchInv h.shd, h.lay, h.level, h.incons, h.dense, h.p0, h.pconn, h.occ, h.hiw, h.live, h.db, h.act,
    h.ract, h.conn, h.good, h.red, h.cov.trans (TRel.of_tau (fun _ hτ => ⟨hτ.neg, fun d hd => hτ.irr d hd,
      fun y hy => hτ.roots y hy⟩) rfl rfl rfl), h.li, h.fr, h.taut, h.btaut, h.rclr⟩

theorem deactivate_cl (s : Solver) (idx : UInt32) (C : U32Vec) :
    ({ s with clause := C } : Solver).deactivateVariable idx = { s.deactivateVariable idx with clause := C } := by
  unfold deactivateVariable
  dsimp only
  split <;> rename_i h1 <;> split <;> rename_i h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1

theorem markFixed_cl (s : Solver) (x : Lit) (C : U32Vec) :
    ({ s with clause := C } : Solver).markFixedLiteral x = { s.markFixedLiteral x with clause := C } := by
  unfold markFixedLiteral
  dsimp only
  have := deactivate_cl (s.setVarFlag (IDX x) VarFlags.fixed true) (IDX x) C
  rw [show (({ s with clause := C } : Solver).setVarFlag (IDX x) VarFlags.fixed true) =
    { s.setVarFlag (IDX x) VarFlags.fixed true with clause := C } from rfl, this]
  rfl

theorem learnedUnit_cl (s : Solver) (x : Lit) (C : U32Vec) :
    ({ s with clause := C } : Solver).learnedUnit x = { s.learnedUnit x with clause := C } := by
  unfold learnedUnit assignUnit assign
  dsimp only
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [markFixed_cl]

theorem newBinaryClauseAux_cl (s : Solver) (o w : Bool) (a b : Lit) (C : U32Vec) :
    ({ s with clause := C } : Solver).newBinaryClauseAux o w a b = { s.newBinaryClauseAux o w a b with clause := C } := by
  unfold newBinaryClauseAux; split <;> rfl

theorem markAddedLiterals_cl (C : U32Vec) : ∀ (L : List Lit) (s : Solver),
    L.foldl markAddedLiteral ({ s with clause := C } : Solver) = { L.foldl markAddedLiteral s with clause := C } := by
  intro L
  induction L with
  | nil => intro s; rfl
  | cons x L ih => intro s; simp only [List.foldl_cons]; rw [← ih]; rfl

theorem newLargeClause_cl (s : Solver) (lits : U32Vec) {b : Arena} {r : Ref}
    (h : s.arena.allocate false 0 lits = (some r, b)) (hw : s.watching = false) (C : U32Vec) :
    (({ s with clause := C } : Solver).newLargeClause false false 0 lits).2 =
      { (s.newLargeClause false false 0 lits).2 with clause := C } := by
  rw [newLargeClause_dense s lits h hw, newLargeClause_dense ({ s with clause := C } : Solver) lits h hw]
  dsimp only
  have e1 : ({ ({ s with clause := C } : Solver) with arena := b } : Solver).connectClause r =
      { ({ s with arena := b } : Solver).connectClause r with clause := C } := by
    rw [connectClause_eq, connectClause_eq]
  rw [e1]
  generalize ({ s with arena := b } : Solver).connectClause r = U
  have e2 : ({ U with clause := C } : Solver).markAddedLiterals lits.toArray =
      { U.markAddedLiterals lits.toArray with clause := C } := by
    unfold markAddedLiterals; rw [← Array.foldl_toList, ← Array.foldl_toList]; exact markAddedLiterals_cl C _ U
  rw [e2]
  rfl

theorem newLargeClause_none_dense (s : Solver) (lits : U32Vec) {b : Arena}
    (h : s.arena.allocate false 0 lits = (none, b)) :
    s.newLargeClause false false 0 lits = (INVALID_REF, { s with arena := b, outOfResources := true }) := by
  unfold newLargeClause; simp only [h]

theorem allocate_none_eq {a : Arena} {red : Bool} {glue : UInt32} {lits : U32Vec} {b : Arena}
    (h : a.allocate red glue lits = (none, b)) : b = a := by
  obtain ⟨words⟩ := a
  unfold Arena.allocate at h
  dsimp only at h
  by_cases hc : words.size / 4 + wardsOfClause lits.size > MAX_ARENA
  · rw [ite_eq_left hc] at h; simp only [Prod.mk.injEq] at h; exact h.2.symm
  · rw [ite_eq_right hc] at h; simp at h

end Clause


/-! ### The frame of adding clauses and units without the eliminated variable -/

section Frame
variable {Φ : (Nat → Bool) → Prop}

/-- `s` extends `s0` by clauses and units without the variable `x`. -/
structure XFr (x : UInt32) (s0 s : Solver) : Prop where
  live : ∀ y, s0.LiveRef y → s.LiveRef y ∧ s.clauseL y = s0.clauseL y ∧ s.arena.redundant y = s0.arena.redundant y
  liveb : ∀ y ∈ s0.refsL, s.LiveRef y → s0.LiveRef y
  refs : ∀ y ∈ s0.refsL, y ∈ s.refsL
  bin : ∀ a c, DBin s0 a c → DBin s a c
  tru : ∀ y, s0.IsTrue y → s.IsTrue y
  ux : ∀ l, IDX l = x → (s.IsTrue l ↔ s0.IsTrue l)
  nv : ∀ v, v < s0.vars.toNat → nvF s0.flags s0.asg v = false → nvF s.flags s.asg v = false
  actx : actF s.flags x.toNat = actF s0.flags x.toNat
  elimx : elimF s.flags x.toNat = elimF s0.flags x.toNat
  wx : ∀ l, IDX l = x → ∀ w, w ∈ (s.watchesOf l).data.toList ↔ w ∈ (s0.watchesOf l).data.toList
  vars : s.vars = s0.vars
  opts : s.options = s0.options
  il : s.importLit = s0.importLit
  ib : s.importBits = s0.importBits
  em : s.exportMap = s0.exportMap
  ext : s.extend = s0.extend
  oor : s0.outOfResources = true → s.outOfResources = true
  marks : s.marks = s0.marks
  np : s.notPorted = s0.notPorted

theorem XFr.refl (x : UInt32) (s : Solver) : XFr x s s :=
  ⟨fun _ h => ⟨h, rfl, rfl⟩, fun _ _ h => h, fun _ h => h, fun _ _ h => h, fun _ h => h, fun _ _ => Iff.rfl,
    fun _ _ h => h, rfl, rfl, fun _ _ _ => Iff.rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, rfl, rfl⟩

theorem XFr.trans {x : UInt32} {a b c : Solver} (h1 : XFr x a b) (h2 : XFr x b c) : XFr x a c := by
  refine ⟨fun y hy => ?_, fun y hy hc => h1.liveb y hy (h2.liveb y (h1.refs y hy) hc), fun y hy => h2.refs y (h1.refs y hy),
    fun p q h => h2.bin p q (h1.bin p q h), fun y h => h2.tru y (h1.tru y h), fun l hl => (h2.ux l hl).trans (h1.ux l hl),
    fun v hv h => h2.nv v (by rw [h1.vars]; exact hv) (h1.nv v hv h), h2.actx.trans h1.actx, h2.elimx.trans h1.elimx,
    fun l hl w => (h2.wx l hl w).trans (h1.wx l hl w), h2.vars.trans h1.vars, h2.opts.trans h1.opts,
    h2.il.trans h1.il, h2.ib.trans h1.ib, h2.em.trans h1.em, h2.ext.trans h1.ext, fun h => h2.oor (h1.oor h),
    h2.marks.trans h1.marks, h2.np.trans h1.np⟩
  obtain ⟨k1, k2, k3⟩ := h1.live y hy
  obtain ⟨m1, m2, m3⟩ := h2.live y k1
  exact ⟨m1, m2.trans k2, m3.trans k3⟩

theorem XFr.sched {x : UInt32} {s0 s s' : Solver} (h : XFr x s0 s) (hs : SchedOnly s' s) : XFr x s0 s' := by
  obtain ⟨hp, rfl⟩ := hs
  exact ⟨h.live, h.liveb, h.refs, h.bin, h.tru, h.ux, h.nv, h.actx, h.elimx, h.wx, h.vars, h.opts, h.il, h.ib, h.em,
    h.ext, h.oor, h.marks, h.np⟩

theorem XFr.setClause {x : UInt32} {s0 s : Solver} (h : XFr x s0 s) (c : U32Vec) : XFr x s0 { s with clause := c } :=
  ⟨h.live, h.liveb, h.refs, h.bin, h.tru, h.ux, h.nv, h.actx, h.elimx, h.wx, h.vars, h.opts, h.il, h.ib, h.em,
    h.ext, h.oor, h.marks, h.np⟩

theorem XFr.setOOR {x : UInt32} {s0 s : Solver} (h : XFr x s0 s) : XFr x s0 { s with outOfResources := true } :=
  ⟨h.live, h.liveb, h.refs, h.bin, h.tru, h.ux, h.nv, h.actx, h.elimx, h.wx, h.vars, h.opts, h.il, h.ib, h.em, h.ext,
    fun _ => rfl, h.marks, h.np⟩

/-- The resolvent `R` is satisfied by a true literal or contains an irredundant clause. -/
def Sub (s : Solver) (R : List Lit) : Prop :=
  (∃ y ∈ R, s.IsTrue y) ∨ ∃ d, (bv s).InIrrDB d ∧ ∀ y ∈ d, y ∈ R

theorem Sub.mono {x : UInt32} {s s' : Solver} {R : List Lit} (h : Sub s R) (hf : XFr x s s') : Sub s' R := by
  rcases h with ⟨y, hy, ht⟩ | ⟨d, hd, hsub⟩
  · exact Or.inl ⟨y, hy, hf.tru y ht⟩
  · refine Or.inr ⟨d, ?_, hsub⟩
    rcases hd with ⟨r, hr, hred, rfl⟩ | ⟨a, c, hac, rfl⟩
    · obtain ⟨k1, k2, k3⟩ := hf.live r hr
      exact Or.inl ⟨r, k1, by show s'.arena.redundant r = false; rw [k3]; exact hred, k2.symm⟩
    · rw [bv_bin] at hac
      exact Or.inr ⟨a, c, (bv_bin _ _ _).mpr (hf.bin a c hac), rfl⟩

/-- Dropping false literals keeps an implied clause implied. -/
theorem DI.implied_filter {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t)
    {R F : List Lit} (hR : Implied Φ R) (hF : ∀ y ∈ R, y ∈ F ∨ t.IsFalse y) : Implied Φ F := by
  intro β hβ
  obtain ⟨y, hy, hv⟩ := hR β hβ
  rcases hF y hy with h1 | h1
  · exact ⟨y, h1, hv⟩
  · exfalso
    have hc := h.core
    have hnt : t.IsTrue (NOT y) := (hc.valCons (NOT y)).1.mpr (by rw [NOT_NOT]; exact h1)
    have := h.shd.inv.roots (NOT y) hnt (h.lvl0 hnt) β hβ
    obtain ⟨z, hz, hzv⟩ := this
    simp at hz; subst hz
    rw [litVal_NOT, hv] at hzv; simp at hzv

/-! ### The actions on a resolvent -/

theorem learnedUnit_side (t : Solver) (y : Lit) :
    (t.learnedUnit y).options = t.options ∧ (t.learnedUnit y).outOfResources = t.outOfResources ∧
    (t.learnedUnit y).importLit = t.importLit ∧ (t.learnedUnit y).importBits = t.importBits ∧
    (t.learnedUnit y).exportMap = t.exportMap ∧ (t.learnedUnit y).extend = t.extend ∧
    (t.learnedUnit y).notPorted = t.notPorted ∧ (t.learnedUnit y).vars = t.vars := by
  have hana := assign_anaSide t t.probing 0 false y UNIT_REASON
  simp only [anaSide, Prod.mk.injEq] at hana
  obtain ⟨-, -, -, -, -, -, -, h8, -, -, -, -, h13, -, -, h16, h17, h18, h19, h20, h21, -, -, -⟩ := hana
  exact ⟨h8, h13, h16, h17, h20, h21, h19, h18⟩

theorem cr_unit {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) {y : Lit}
    {x : UInt32} (hx : IDX y ≠ x) (hv : t.ValidLit y) (hun : ¬ t.IsTrue y ∧ ¬ t.IsFalse y)
    (hnv : nvF t.flags t.asg (IDX y).toNat = false) (hi : Implied Φ [y]) :
    DI Φ S P conn (t.learnedUnit y) ∧ XFr x t (t.learnedUnit y) ∧ (t.learnedUnit y).IsTrue y := by
  have hc := h.core
  have hT := learnedUnit_isTrue hc hv
  have hxn : x.toNat ≠ (IDX y).toNat := fun e => hx (UInt32.toNat_inj.mp e).symm
  have hN := (actF_solverAssign (W := t) h.shd.act.core hc hv hun hnv t.probing 0 false UNIT_REASON).2
  have hfl : (t.learnedUnit y).flags = (t.markFixedLiteral y).flags := by
    show (t.assign t.probing 0 false y UNIT_REASON).flags = _
    rw [assign_flags_eq]; rfl
  obtain ⟨f1, f2, -, -⟩ := learnedUnit_fields t y
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := learnedUnit_side t y
  have hN' : NSame t.flags t.asg (t.learnedUnit y).flags (t.learnedUnit y).asg t.vars.toNat := hN
  have eL : ∀ z, (t.learnedUnit y).LiveRef z ↔ t.LiveRef z := fun z => by unfold LiveRef refsL; rw [f1]
  have eC : ∀ z, (t.learnedUnit y).clauseL z = t.clauseL z := fun z => by unfold clauseL; rw [f1]
  have eW : ∀ l, (t.learnedUnit y).watchesOf l = t.watchesOf l := fun l => by unfold watchesOf; rw [f2]
  refine ⟨h.unit hv hun hnv hi, ?_, (hT y).mpr (Or.inl rfl)⟩
  refine ⟨fun z hz => ⟨(eL z).mpr hz, eC z, by rw [f1]⟩, fun z _ hz => (eL z).mp hz,
    fun z hz => by unfold refsL; rw [f1]; exact hz, fun p q hpq => by unfold DBin; rw [eW]; exact hpq,
    fun z hz => (hT z).mpr (Or.inr ⟨fun en => ?_, hz⟩), fun l hl => ?_, fun v hv' hn => ?_, ?_,
    by rw [learnedUnit_elimF t y _ hxn], fun l _ w => by rw [eW], g8, g1, g3, g4, g5, g6, fun o => by rw [g2]; exact o,
    learnedUnit_marksEq t y, g7⟩
  · subst en
    exact hun.2 ((hc.valCons (NOT y)).1.mp hz |> fun h' => by rw [NOT_NOT] at h'; exact h')
  · rw [hT l]
    have e1 : l ≠ y := fun en => hx (by rw [← en]; exact hl)
    have e2 : l ≠ NOT y := fun en => hx (by rw [← IDX_NOT, ← en]; exact hl)
    constructor
    · rintro (h1 | ⟨-, h1⟩)
      · exact absurd h1 e1
      · exact h1
    · intro h1; exact Or.inr ⟨e2, h1⟩
  · rw [hN' v hv']; exact hn
  · rw [hfl, actF_markFixed t y _ hxn]


theorem nvF_of_actF {f f' : U32Vec} (h : actF f' = actF f) (a : Asg) (v : Nat) : nvF f' a v = nvF f a v := by
  unfold nvF; rw [h]

theorem elimF_of_fxS {f f' : U32Vec} (h : fxS f' = fxS f) (v : Nat) : elimF f' v = elimF f v := by
  have := congrArg (fun p => (p.1 v).2) h; exact this

theorem cr_bin {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) {a b : Lit}
    {x : UInt32} (hxa : IDX a ≠ x) (hxb : IDX b ≠ x)
    (hva : t.ValidLit a) (hvb : t.ValidLit b) (hab : a ≠ b) (hnt : b ≠ NOT a) (himp : Implied Φ [a, b])
    (hfa : ¬ t.IsFalse a) (hfb : ¬ t.IsFalse b)
    (hna : nvF t.flags t.asg (IDX a).toNat = false) (hnb : nvF t.flags t.asg (IDX b).toNat = false) :
    DI Φ S P conn (t.newBinaryClauseAux false true a b) ∧ XFr x t (t.newBinaryClauseAux false true a b) ∧
    DBin (t.newBinaryClauseAux false true a b) a b := by
  obtain ⟨D, ⟨W, F, St, e⟩, hB, hO⟩ := h.addBin hva hvb hab hnt himp hfa hfb hna hnb
  have fa := actF_newBinaryClauseAux t false true a b
  have fx := fxS_newBinaryClauseAux t false true a b
  refine ⟨D, ?_, (hB a b).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  generalize t.newBinaryClauseAux false true a b = N at e hB hO fa fx
  subst e
  refine ⟨fun z hz => ⟨hz, rfl, rfl⟩, fun z _ hz => hz, fun z hz => hz, fun p q hpq => (hB p q).mpr (Or.inl hpq),
    fun z hz => hz, fun l _ => Iff.rfl, fun v _ hn => by rw [nvF_of_actF fa]; exact hn, by rw [fa],
    elimF_of_fxS fx _, fun l hl w => ?_, rfl, rfl, rfl, rfl, rfl, rfl, id, rfl, rfl⟩
  have e1 : l ≠ a := fun en => hxa (by rw [← en]; exact hl)
  have e2 : l ≠ b := fun en => hxb (by rw [← en]; exact hl)
  rw [hO l e1 e2]

theorem cr_large {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t)
    {lits : U32Vec} {x : UInt32} (hx : ∀ y ∈ lits.view, IDX y ≠ x)
    (h3 : 3 ≤ lits.size) (hnd : lits.view.Nodup) (hv : ∀ y ∈ lits.view, t.ValidLit y)
    (himp : Implied Φ lits.view) (htaut : NoTaut lits.view)
    (hnf : ∀ y ∈ lits.view, ¬ t.IsFalse y)
    (hact : ∀ y ∈ lits.view, nvF t.flags t.asg (IDX y).toNat = false)
    {r : Ref} {b : Arena} (ha : t.arena.allocate false 0 lits = (some r, b)) :
    DI Φ S P conn (t.newLargeClause false false 0 lits).2 ∧ XFr x t (t.newLargeClause false false 0 lits).2 ∧
    (bv (t.newLargeClause false false 0 lits).2).InIrrDB lits.view := by
  obtain ⟨D, ⟨W, F, St, e⟩, hlr, hrr, hcl, hold, hch, hm, fa, fx⟩ :=
    h.addLarge h3 hnd hv himp htaut (dgoodL_of_nf hnd (by simp; omega) hnf) hact ha
  have hrr' : (t.newLargeClause false false 0 lits).2.arena.redundant r = false := by rw [e]; exact hrr
  refine ⟨D, ?_, Or.inl ⟨r, hlr, hrr', hcl.symm⟩⟩
  generalize (t.newLargeClause false false 0 lits).2 = N at e hlr hcl hm fa fx hrr'
  subst e
  have hrefs : ∀ z ∈ t.refsL, z ∈ ({ t with
      arena := b, watches := W, flags := F, stats := St, lastIrredundant := r } : Solver).refsL := fun z hz => by
    show z ∈ b.chain 0 b.sizeWards; rw [hch]; exact List.mem_append_left _ hz
  refine ⟨fun z hz => ⟨⟨hrefs z hz.1, by show b.garbage z = false; rw [(hold z hz.1).2.2]; exact hz.2⟩,
      by show b.litsL z = t.arena.litsL z; exact (hold z hz.1).1, (hold z hz.1).2.1⟩,
    fun z hz h' => ⟨hz, by rw [← (hold z hz).2.2]; exact h'.2⟩, hrefs, fun p q hpq => ?_,
    fun z hz => hz, fun l _ => Iff.rfl, fun v _ hn => by rw [nvF_of_actF fa]; exact hn, by rw [fa],
    elimF_of_fxS fx _, fun l hl w => ?_, rfl, rfl, rfl, rfl, rfl, rfl, id, rfl, rfl⟩
  · obtain ⟨w, hw, hwb, hwl⟩ := hpq
    exact ⟨w, (hm p w).mpr (Or.inl hw), hwb, hwl⟩
  · rw [hm l w]
    constructor
    · rintro (h1 | ⟨-, h1⟩)
      · exact h1
      · exact absurd hl (hx l h1)
    · exact Or.inl

theorem cr_fail {t : Solver} {lits : U32Vec} {b : Arena} (ha : t.arena.allocate false 0 lits = (none, b)) :
    (t.newLargeClause false false 0 lits).2 = { t with outOfResources := true } := by
  rw [newLargeClause_none_dense t lits ha, allocate_none_eq ha]

end Frame


/-! ### Scanning a resolvent -/

section Scan

theorem cr_skip (res : Array Lit) (X : Solver) : ∀ (Q : List Lit) (j : Nat),
    (∀ k (hk : k < Q.length), res[j + k]! = Q[k]) → j + Q.length ≤ res.size → (∀ y ∈ Q, y ≠ INVALID_LIT) →
    connectResolventsLoop res j true X = connectResolventsLoop res (j + Q.length) true X
  | [], j, _, _, _ => rfl
  | y :: Q, j, hr, hsz, hne => by
    have hy : res[j]! = y := by have := hr 0 (by simp); simpa using this
    have hlt : j < res.size := by simp at hsz; omega
    have hyI : (y == INVALID_LIT) = false := by simp [hne y (by simp)]
    rw [connectResolventsLoop]
    simp only [hlt, ite_true, hy, hyI, Bool.false_eq_true, ite_false, Bool.not_true]
    rw [cr_skip res X Q (j + 1) (fun k hk => by
        have := hr (k + 1) (by simp; omega); rw [show j + (k + 1) = j + 1 + k by omega] at this; simpa using this)
      (by simp at hsz; omega) (fun z hz => hne z (List.mem_cons_of_mem _ hz))]
    congr 1; simp; omega

theorem cr_scan (res : Array Lit) (s : Solver) (hc : s.Core) : ∀ (Q : List Lit) (j : Nat) (C : U32Vec),
    (∀ k (hk : k < Q.length), res[j + k]! = Q[k]) → j + Q.length ≤ res.size → (∀ y ∈ Q, y ≠ INVALID_LIT) →
    ((∃ y ∈ Q, s.IsTrue y) ∧ ∃ C', connectResolventsLoop res j false { s with clause := C } =
        connectResolventsLoop res (j + Q.length) true { s with clause := C' }) ∨
    ((∀ y ∈ Q, ¬ s.IsTrue y) ∧ ∃ C', C'.view = C.view ++ Q.filter (fun y => !vNeg (s.value y)) ∧
       connectResolventsLoop res j false { s with clause := C } =
        connectResolventsLoop res (j + Q.length) false { s with clause := C' })
  | [], j, C, _, _, _ => Or.inr ⟨by simp, C, by simp, rfl⟩
  | y :: Q, j, C, hr, hsz, hne => by
    have hy : res[j]! = y := by have := hr 0 (by simp); simpa using this
    have hlt : j < res.size := by simp at hsz; omega
    have hyI : (y == INVALID_LIT) = false := by simp [hne y (by simp)]
    have hr' : ∀ k (hk : k < Q.length), res[(j + 1) + k]! = Q[k] := fun k hk => by
      have := hr (k + 1) (by simp; omega); rw [show j + (k + 1) = j + 1 + k by omega] at this; simpa using this
    have hsz' : (j + 1) + Q.length ≤ res.size := by simp at hsz; omega
    have hne' : ∀ z ∈ Q, z ≠ INVALID_LIT := fun z hz => hne z (List.mem_cons_of_mem _ hz)
    have hlen : j + 1 + Q.length = j + (y :: Q).length := by simp; omega
    rw [connectResolventsLoop]
    simp only [hlt, ite_true, hy, hyI, Bool.false_eq_true, ite_false, Bool.not_false]
    have hval : ({ s with clause := C } : Solver).value y = s.value y := rfl
    rw [hval]
    by_cases hp : vPos (s.value y) = true
    · left
      rw [ite_eq_left hp, cr_skip res _ Q (j + 1) hr' hsz' hne', hlen]
      exact ⟨⟨y, by simp, (vPos_value hc y).mp hp⟩, C, rfl⟩
    · have hnt : ¬ s.IsTrue y := fun h' => hp ((vPos_value hc y).mpr h')
      rw [ite_eq_right hp]
      by_cases hn : vNeg (s.value y) = true
      · rw [ite_eq_left hn]
        rcases cr_scan res s hc Q (j + 1) C hr' hsz' hne' with ⟨⟨z, hz, ht⟩, C', e⟩ | ⟨hnt', C', hv, e⟩
        · left; exact ⟨⟨z, List.mem_cons_of_mem _ hz, ht⟩, C', by rw [e, hlen]⟩
        · right
          refine ⟨fun z hz => ?_, C', by rw [hv, List.filter_cons_of_neg (by simp [hn])], by rw [e, hlen]⟩
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hnt
          · exact hnt' z hz
      · rw [ite_eq_right hn]
        have e0 : ({ ({ s with clause := C } : Solver) with clause := ({ s with clause := C } : Solver).clause.push y } : Solver) =
            { s with clause := C.push y } := rfl
        rw [e0]
        rcases cr_scan res s hc Q (j + 1) (C.push y) hr' hsz' hne' with ⟨⟨z, hz, ht⟩, C', e⟩ | ⟨hnt', C', hv, e⟩
        · left; exact ⟨⟨z, List.mem_cons_of_mem _ hz, ht⟩, C', by rw [e, hlen]⟩
        · right
          refine ⟨fun z hz => ?_, C', ?_, by rw [e, hlen]⟩
          · rcases List.mem_cons.mp hz with rfl | hz
            · exact hnt
            · exact hnt' z hz
          · rw [hv, U32Vec.view_push, List.filter_cons_of_pos (by simp [hn])]; simp

end Scan


/-! ### One resolvent -/

section Step
variable {Φ : (Nat → Bool) → Prop}

theorem clear_size (C : U32Vec) : C.clear.size = 0 := by
  unfold U32Vec.clear; rw [U32Vec.size_shrink]; simp

theorem drop_get {res : Array Lit} {i : Nat} {M : List Lit} (h : res.toList.drop i = M) (k : Nat)
    (hk : k < M.length) : i + k < res.size ∧ res[i + k]! = M[k] := by
  have hlen : M.length = res.size - i := by rw [← h]; simp
  have hlt : i + k < res.size := by omega
  refine ⟨hlt, ?_⟩
  rw [getElem!_pos res (i + k) hlt]
  have e1 := List.getElem_of_eq h (i := k) (by rw [h]; exact hk)
  rw [List.getElem_drop, Array.getElem_toList] at e1
  exact e1

/-- The filtered resolvent: its non-false literals. -/
abbrev rfilt (s : Solver) (R : List Lit) : List Lit := R.filter (fun y => !vNeg (s.value y))

theorem mem_rfilt {s : Solver} (hc : s.Core) {R : List Lit} {y : Lit} :
    y ∈ rfilt s R ↔ y ∈ R ∧ ¬ s.IsFalse y := by
  unfold rfilt
  rw [List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun hf => by rw [(vNeg_value hc y).mpr hf] at h2; simp at h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    cases e : vNeg (s.value y)
    · rfl
    · exact absurd ((vNeg_value hc y).mp e) h2

theorem rfilt_or {s : Solver} (hc : s.Core) (R : List Lit) : ∀ y ∈ R, y ∈ rfilt s R ∨ s.IsFalse y := by
  intro y hy
  by_cases hf : s.IsFalse y
  · exact Or.inr hf
  · exact Or.inl ((mem_rfilt hc).mpr ⟨hy, hf⟩)

/-- Adding the filtered resolvent (at least two literals) as an irredundant clause. -/
theorem cr_clause {S : Solver → Prop} {P : Nat} {conn : Bool} {x : UInt32} {s0 s : Solver} {L : Lit}
    (hL : IDX L = x) {R : List Lit} (hRV : ResV Φ s0 L R) (h : DI Φ S P conn s) (hf : XFr x s0 s)
    {C : U32Vec} (hC : C.view = rfilt s R) (h2 : 2 ≤ C.size) :
    ∃ rr T, ({ s with clause := C } : Solver).newIrredundantClause = (rr, { T with clause := C }) ∧
      DI Φ S P conn T ∧ XFr x s T ∧ (T.outOfResources = false → Sub T R) := by
  have hc := h.core
  have hmem : ∀ y ∈ C.view, y ∈ R ∧ ¬ s.IsFalse y := fun y hy => by rw [hC] at hy; exact (mem_rfilt hc).mp hy
  have hval : ∀ y ∈ C.view, s.ValidLit y := fun y hy => by
    unfold ValidLit; rw [hf.vars]; exact hRV.valid y (hmem y hy).1
  have hnv : ∀ y ∈ C.view, nvF s.flags s.asg (IDX y).toNat = false := fun y hy =>
    hf.nv _ (hRV.valid y (hmem y hy).1) (hRV.act y (hmem y hy).1)
  have hvx : ∀ y ∈ C.view, IDX y ≠ x := fun y hy => by rw [← hL]; exact hRV.var y (hmem y hy).1
  have himp : Implied Φ C.view := by rw [hC]; exact h.implied_filter hRV.imp (rfilt_or hc R)
  have hnd : C.view.Nodup := by rw [hC]; exact hRV.nodup.filter _
  have htaut : NoTaut C.view := fun y hy hn => hRV.taut y (hmem y hy).1 (hmem _ hn).1
  have hsub : ∀ y ∈ C.view, y ∈ R := fun y hy => (hmem y hy).1
  unfold newIrredundantClause newClause
  by_cases e2 : C.size = 2
  · simp only [e2, beq_self_eq_true, ite_true]
    have hv2 := view_two C e2
    have ha : C.get! 0 ∈ C.view := by rw [hv2]; simp
    have hb : C.get! 1 ∈ C.view := by rw [hv2]; simp
    have hab : C.get! 0 ≠ C.get! 1 := by
      intro e; have := hnd; rw [hv2, e] at this; simp at this
    obtain ⟨D, F, B⟩ := cr_bin h (x := x) (hvx _ ha) (hvx _ hb) (hval _ ha) (hval _ hb) hab
      (fun e => htaut _ ha (by rw [← e]; exact hb)) (by rw [← hv2]; exact himp) (hmem _ ha).2 (hmem _ hb).2
      (hnv _ ha) (hnv _ hb)
    refine ⟨INVALID_REF, _, by rw [newBinaryClauseAux_cl], D, F, fun _ => Or.inr ⟨[C.get! 0, C.get! 1], ?_, ?_⟩⟩
    · exact Or.inr ⟨_, _, (bv_bin _ _ _).mpr B, rfl⟩
    · intro y hy; exact hsub y (by rw [hv2]; exact hy)
  · simp only [show (C.size == 2) = false by simp [e2], Bool.false_eq_true, ite_false]
    have h3 : 3 ≤ C.size := by omega
    have hw : s.watching = false := h.dense
    rcases ha : s.arena.allocate false 0 C with ⟨_ | r, b⟩
    · refine ⟨INVALID_REF, { s with outOfResources := true }, ?_, h.setOOR, (XFr.refl x s).setOOR, fun e => by simp at e⟩
      have ha' : ({ s with clause := C } : Solver).arena.allocate false 0 C = (none, b) := ha
      have := newLargeClause_none_dense ({ s with clause := C } : Solver) C ha'
      rw [this, allocate_none_eq ha]
    · obtain ⟨D, F, I⟩ := cr_large h (x := x) hvx h3 hnd hval himp htaut (fun y hy => (hmem y hy).2) hnv ha
      have ha' : ({ s with clause := C } : Solver).arena.allocate false 0 C = (some r, b) := ha
      have e := newLargeClause_cl s C ha hw C
      refine ⟨(({ s with clause := C } : Solver).newLargeClause false false 0 C).1, _, ?_, D, F,
        fun _ => Or.inr ⟨C.view, I, hsub⟩⟩
      rw [← e]


theorem lit_ne_invalid {s : Solver} (hv30 : s.vars.toNat < 2 ^ 30) {y : Lit} (hy : s.ValidLit y) : y ≠ INVALID_LIT := by
  intro e
  have := validLit_lt hy
  rw [e] at this
  unfold INVALID_LIT at this
  simp at this; omega

theorem cr_step {S : Solver → Prop} {P : Nat} {conn : Bool} {x : UInt32} {s0 : Solver} {L : Lit} (hL : IDX L = x)
    {res : Array Lit} {i : Nat} {R rest : List Lit}
    (hres : res.toList.drop i = R ++ INVALID_LIT :: rest) (hRV : ResV Φ s0 L R)
    {s : Solver} (h : DI Φ S P conn s) (hf : XFr x s0 s) (hcl : s.clause.size = 0) :
    ((connectResolventsLoop res i false s).inconsistent = true ∧ ¬ ∃ β, Φ β) ∨
    ∃ s', connectResolventsLoop res i false s = connectResolventsLoop res (i + R.length + 1) false s' ∧
      DI Φ S P conn s' ∧ XFr x s s' ∧ s'.clause.size = 0 ∧ (s'.outOfResources = false → Sub s' R) := by
  have hc := h.core
  have hidx : ∀ k (hk : k < R.length), res[i + k]! = R[k] := fun k hk => by
    have := (drop_get hres k (by simp; omega)).2
    rw [this, List.getElem_append_left hk]
  have hpI := drop_get hres R.length (by simp)
  rw [List.getElem_append_right (by simp)] at hpI
  simp only [Nat.sub_self, List.getElem_cons_zero] at hpI
  have hv30 : s.vars.toNat < 2 ^ 30 := h.shd.inv.ws.varsBound
  have hvalid : ∀ y ∈ R, s.ValidLit y := fun y hy => by unfold ValidLit; rw [hf.vars]; exact hRV.valid y hy
  have hne : ∀ y ∈ R, y ≠ INVALID_LIT := fun y hy => lit_ne_invalid hv30 (hvalid y hy)
  have hle : i + R.length ≤ res.size := by have := hpI.1; omega
  have hS := cr_scan res s hc R i s.clause hidx hle hne
  have hv0 : s.clause.view = [] := List.eq_nil_of_length_eq_zero (by rw [U32Vec.length_view]; exact hcl)
  rcases hS with ⟨⟨y, hy, hyt⟩, C', e⟩ | ⟨hnt, C', hv, e⟩
  · right
    refine ⟨{ s with clause := C'.clear }, ?_, h.setClause _ (clear_size _), (XFr.refl x s).setClause _, clear_size _,
      fun _ => Or.inl ⟨y, hy, hyt⟩⟩
    rw [show connectResolventsLoop res i false s = _ from e]
    rw [connectResolventsLoop]
    simp only [hpI.1, ite_true, hpI.2, beq_self_eq_true]
  · rw [hv0, List.nil_append] at hv
    have hsz : C'.size = (rfilt s R).length := by rw [← U32Vec.length_view, hv]
    rw [show connectResolventsLoop res i false s = _ from e]
    rw [connectResolventsLoop]
    simp only [hpI.1, ite_true, hpI.2, beq_self_eq_true, Bool.false_eq_true, ite_false]
    have hRF := rfilt_or hc R
    have hmem : ∀ y ∈ C'.view, y ∈ R ∧ ¬ s.IsFalse y := fun y hy => by rw [hv] at hy; exact (mem_rfilt hc).mp hy
    by_cases h0 : C'.size = 0
    · left
      simp only [h0, beq_self_eq_true, ite_true]
      refine ⟨trivial, ?_⟩
      have hnil : rfilt s R = [] := by
        unfold rfilt; rw [← hv]; exact List.eq_nil_of_length_eq_zero (by rw [U32Vec.length_view]; exact h0)
      have hI : Implied Φ [] := by rw [← hnil]; exact h.implied_filter hRV.imp hRF
      rintro ⟨β, hβ⟩; obtain ⟨z, hz, -⟩ := hI β hβ; simp at hz
    · right
      simp only [show (C'.size == 0) = false by simp [h0], Bool.false_eq_true, ite_false]
      by_cases h1 : C'.size = 1
      · simp only [h1, beq_self_eq_true, ite_true]
        have hv1 := view_one C' h1
        have hu : C'.get! 0 ∈ C'.view := by rw [hv1]; simp
        obtain ⟨huR, huF⟩ := hmem _ hu
        have hI : Implied Φ [C'.get! 0] := by rw [← hv1, hv]; exact h.implied_filter hRV.imp hRF
        obtain ⟨D, F, T⟩ := cr_unit h (x := x) (by rw [← hL]; exact hRV.var _ huR) (hvalid _ huR)
          ⟨hnt _ huR, huF⟩ (hf.nv _ (hRV.valid _ huR) (hRV.act _ huR)) hI
        refine ⟨{ s.learnedUnit (C'.get! 0) with clause := C'.clear }, ?_, D.setClause _ (clear_size _),
          F.setClause _, clear_size _, fun _ => Or.inl ⟨_, huR, T⟩⟩
        rw [learnedUnit_cl]
      · simp only [show (C'.size == 1) = false by simp [h1], Bool.false_eq_true, ite_false]
        obtain ⟨rr, T, hpair, D, F, hS⟩ := cr_clause hL hRV h hf hv (by omega)
        rw [hpair]
        dsimp only
        obtain ⟨hp, hsch⟩ := updateAfterAddingStack_sched ({ T with clause := C' } : Solver)
          ({ T with clause := C' } : Solver).clause.toArray
        rw [hsch]
        refine ⟨{ ({ T with schedule := hp } : Solver) with clause := C'.clear }, rfl,
          (D.schedule hp).setClause _ (clear_size _), (F.sched ⟨hp, rfl⟩).setClause _, clear_size _,
          fun ho => hS ho⟩


theorem connectResolventsLoop_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {x : UInt32} {s0 : Solver} {L : Lit}
    (hL : IDX L = x) (res : Array Lit) : ∀ (Rs : List (List Lit)) (i : Nat) (s : Solver),
    res.toList.drop i = (Rs.map (· ++ [INVALID_LIT])).flatten →
    (∀ R ∈ Rs, ResV Φ s0 L R) → DI Φ S P conn s → XFr x s0 s → s.clause.size = 0 →
    ((connectResolventsLoop res i false s).inconsistent = true → ¬ ∃ β, Φ β) ∧
    ((connectResolventsLoop res i false s).inconsistent = false →
      DI Φ S P conn (connectResolventsLoop res i false s) ∧ XFr x s (connectResolventsLoop res i false s) ∧
      ((connectResolventsLoop res i false s).outOfResources = false →
        ∀ R ∈ Rs, Sub (connectResolventsLoop res i false s) R))
  | [], i, s, hd, _, h, _, _ => by
    have hge : res.size ≤ i := by have := congrArg List.length hd; simp at this; omega
    have e : connectResolventsLoop res i false s = s := by
      rw [connectResolventsLoop]; simp [show ¬ i < res.size by omega]
    rw [e]
    exact ⟨fun hi => by rw [h.incons] at hi; simp at hi, fun _ => ⟨h, XFr.refl x s, fun _ R hR => by simp at hR⟩⟩
  | R :: Rs, i, s, hd, hRV, h, hf, hcl => by
    have hd' : res.toList.drop i = R ++ INVALID_LIT :: (Rs.map (· ++ [INVALID_LIT])).flatten := by rw [hd]; simp
    rcases cr_step hL hd' (hRV R (by simp)) h hf hcl with ⟨hi, hu⟩ | ⟨s', e, D, F, hcl', hsub⟩
    · exact ⟨fun _ => hu, fun e => by rw [hi] at e; simp at e⟩
    · rw [e]
      have hd2 : res.toList.drop (i + R.length + 1) = (Rs.map (· ++ [INVALID_LIT])).flatten := by
        have : res.toList.drop (i + R.length + 1) = (res.toList.drop i).drop (R.length + 1) := by
          rw [List.drop_drop]; congr 1
        rw [this, hd']; simp
      have hft : XFr x s0 s' := hf.trans F
      obtain ⟨I1, I2⟩ := connectResolventsLoop_spec hL res Rs (i + R.length + 1) s' hd2
        (fun R' hR' => hRV R' (List.mem_cons_of_mem _ hR')) D hft hcl'
      refine ⟨I1, fun hc => ?_⟩
      obtain ⟨J1, J2, J3⟩ := I2 hc
      refine ⟨J1, F.trans J2, fun ho R' hR' => ?_⟩
      rcases List.mem_cons.mp hR' with rfl | hR'
      · have ho' : s'.outOfResources = false := by
          cases e' : s'.outOfResources
          · rfl
          · rw [J2.oor e'] at ho; exact absurd ho (by simp)
        exact (hsub ho').mono J2
      · exact J3 ho R' hR'

/-- `connect_resolvents`: an inconsistent result refutes the formula; otherwise the invariant of
  dense mode holds, nothing changes on the variable of the pivot, and every resolvent is satisfied
  or contains a new clause (unless the arena was exhausted). -/
theorem connectResolvents_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} {L : Lit}
    {res : Array Lit} {Rs : List (List Lit)} (hRL : ResList res Rs) (hRV : ∀ R ∈ Rs, ResV Φ s L R)
    (h : DI Φ S P conn s) :
    ((s.connectResolvents res).inconsistent = true → ¬ ∃ β, Φ β) ∧
    ((s.connectResolvents res).inconsistent = false →
      DI Φ S P conn (s.connectResolvents res) ∧ XFr (IDX L) s (s.connectResolvents res) ∧
      ((s.connectResolvents res).outOfResources = false → ∀ R ∈ Rs, Sub (s.connectResolvents res) R)) := by
  have := connectResolventsLoop_spec (Φ := Φ) (S := S) (P := P) (conn := conn) (s0 := s) (rfl : IDX L = IDX L) res Rs 0 s
    (by rw [List.drop_zero]; exact hRL) hRV h (XFr.refl _ s) h.shd.clauseEmpty
  exact this

end Step

end Solver
end LeanKissat
