import LeanKissat.Proofs.AnalyzeSpec
import LeanKissat.Proofs.Units

/-!
# Search-level invariant, decisions

`SearchInv Φ s`: the invariants that hold between two steps of the search loop.
`pushAssign_spec`: pushing a decision frame and assigning the decision literal
(`kissat_decide`, `kissat_internal_assume`) preserves them.
-/

namespace LeanKissat
namespace Solver

/-- The import map is well formed: an imported external variable maps to the positive literal of
  an internal variable, is not eliminated, and different external variables map to different
  internal variables. -/
def ImportOKS (s : Solver) : Prop :=
  (∀ e, s.Imported e → e < s.importLit.size ∧ (IDX (s.importLit.get! e)).toNat < s.vars.toNat ∧
    s.importLit.get! e = LIT (IDX (s.importLit.get! e)) ∧ (s.importBits.get! e &&& ImportBits.eliminated) = 0) ∧
  (∀ e e', s.Imported e → s.Imported e' → s.importLit.get! e = s.importLit.get! e' → e = e')

theorem ImportOKS.congr {s t : Solver} (h1 : t.importLit = s.importLit) (h2 : t.importBits = s.importBits)
    (h3 : t.vars = s.vars) (h : ImportOKS s) : ImportOKS t := by
  unfold ImportOKS Imported at *; rw [h1, h2, h3]; exact h

/-- The extension stack: its literals are imported and non-zero, its witnesses eliminated, and
  the eliminated variables have distinct positions on the `eliminated` stack; different internal
  variables export different external variables, and the import bits and literals have the same
  size. -/
def ExtS (s : Solver) : Prop :=
  (∀ e, s.ImpBit e → e < s.importLit.size) ∧
  (∀ x ∈ s.extend.toList, x.lit ≠ 0 ∧ s.ImpBit x.lit.natAbs) ∧
  (∀ x ∈ s.extend.toList, x.blocking = true → s.ElimImp x.lit.natAbs) ∧
  (∀ e, s.ElimImp e → (s.importLit.get! e).toNat < s.eliminated.size) ∧
  (∀ e e', s.ElimImp e → s.ElimImp e' → s.importLit.get! e = s.importLit.get! e' → e = e') ∧
  (∀ i < s.eliminated.size, ∃ e, s.ElimImp e ∧ (s.importLit.get! e).toNat = i) ∧
  (∀ e, s.ElimImp e → e < 2 ^ 31) ∧
  (∀ v < s.vars.toNat, ∀ w < s.vars.toNat, s.exportMap.get! v = s.exportMap.get! w → v = w) ∧
  s.importBits.size = s.importLit.size

theorem ExtS.size {s : Solver} (h : ExtS s) : ∀ e, s.ImpBit e → e < s.importLit.size := h.1
theorem ExtS.lits {s : Solver} (h : ExtS s) : ∀ x ∈ s.extend.toList, x.lit ≠ 0 ∧ s.ImpBit x.lit.natAbs := h.2.1
theorem ExtS.wit {s : Solver} (h : ExtS s) : ∀ x ∈ s.extend.toList, x.blocking = true → s.ElimImp x.lit.natAbs :=
  h.2.2.1
theorem ExtS.pos {s : Solver} (h : ExtS s) : ∀ e, s.ElimImp e → (s.importLit.get! e).toNat < s.eliminated.size :=
  h.2.2.2.1
theorem ExtS.inj {s : Solver} (h : ExtS s) :
    ∀ e e', s.ElimImp e → s.ElimImp e' → s.importLit.get! e = s.importLit.get! e' → e = e' := h.2.2.2.2.1
theorem ExtS.surj {s : Solver} (h : ExtS s) :
    ∀ i < s.eliminated.size, ∃ e, s.ElimImp e ∧ (s.importLit.get! e).toNat = i := h.2.2.2.2.2.1
theorem ExtS.bnd {s : Solver} (h : ExtS s) : ∀ e, s.ElimImp e → e < 2 ^ 31 := h.2.2.2.2.2.2.1
theorem ExtS.einj {s : Solver} (h : ExtS s) :
    ∀ v < s.vars.toNat, ∀ w < s.vars.toNat, s.exportMap.get! v = s.exportMap.get! w → v = w := h.2.2.2.2.2.2.2.1
theorem ExtS.bsize {s : Solver} (h : ExtS s) : s.importBits.size = s.importLit.size := h.2.2.2.2.2.2.2.2

/-- No extension happened yet: the values of the eliminated variables are clear. -/
def EClean (s : Solver) : Prop := s.extended = false ∧ s.etrail.size = 0 ∧ ∀ i, s.eliminated.get! i = 0

theorem ExtS.congr {s t : Solver} (hS : ExtS s) (f1 : t.extend = s.extend) (f2 : t.importLit = s.importLit)
    (f3 : t.importBits = s.importBits) (f5 : t.eliminated.size = s.eliminated.size)
    (f6 : t.exportMap = s.exportMap := by first | rfl | assumption)
    (f7 : t.vars = s.vars := by first | rfl | assumption) : ExtS t := by
  have eI : ∀ e, t.ImpBit e ↔ s.ImpBit e := fun e => by unfold ImpBit; rw [f3]
  have eE : ∀ e, t.ElimImp e ↔ s.ElimImp e := fun e => by unfold ElimImp; rw [f3]
  refine ⟨fun e he => ?_, fun x hx => ?_, fun x hx hb => ?_, fun e he => ?_, fun e e' he he' hq => ?_,
    fun i hi => ?_, fun e he => hS.bnd e ((eE e).mp he), by rw [f6, f7]; exact hS.einj,
    by rw [f2, f3]; exact hS.bsize⟩
  · rw [f2]; exact hS.size e ((eI e).mp he)
  · rw [f1] at hx; obtain ⟨a, b⟩ := hS.lits x hx; exact ⟨a, (eI _).mpr b⟩
  · rw [f1] at hx; exact (eE _).mpr (hS.wit x hx hb)
  · rw [f2, f5]; exact hS.pos e ((eE e).mp he)
  · rw [f2] at hq; exact hS.inj e e' ((eE e).mp he) ((eE e').mp he') hq
  · rw [f5] at hi; obtain ⟨e, he, hq⟩ := hS.surj i hi; exact ⟨e, (eE e).mpr he, by rw [f2]; exact hq⟩

theorem EClean.congr {s t : Solver} (h : EClean s) (f1 : t.extended = s.extended) (f2 : t.etrail = s.etrail)
    (f3 : t.eliminated = s.eliminated) : EClean t := by
  unfold EClean at *; rw [f1, f2, f3]; exact h

/-- The options are within their ranges: they were set through `kissat_options_set_opt`
  (`solveCNF` clamps them). -/
def OptsOK (s : Solver) : Prop := ∃ o : Options, s.options = o.clamp

theorem OptsOK.congr {s t : Solver} (h : OptsOK s) (e : t.options = s.options) : OptsOK t := by
  obtain ⟨o, ho⟩ := h; exact ⟨o, e.trans ho⟩

theorem OptsOK.substituterounds {s : Solver} (h : OptsOK s) : 1 ≤ s.options.substituterounds := by
  obtain ⟨o, ho⟩ := h
  rw [ho]
  show 1 ≤ clampOpt o.substituterounds 1 100
  unfold clampOpt
  split
  · exact Nat.le_refl _
  · split <;> omega

/-- The import map during the search: imported external variables map to (possibly negated)
  internal literals that are not eliminated (compaction maps all fixed variables to one literal),
  the export map inverts it, the extension stack is well formed and unused (and the options are
  within their ranges). -/
def ImportOK (s : Solver) : Prop :=
  (∀ e, s.Imported e → e < s.importLit.size ∧ (IDX (s.importLit.get! e)).toNat < s.vars.toNat ∧
    (s.importBits.get! e &&& ImportBits.eliminated) = 0) ∧ ExportOK s ∧ ExtS s ∧ EClean s ∧ OptsOK s

theorem ImportOKS.weak {s : Solver} (h : ImportOKS s) (he : ExportOK s) (hx : ExtS s) (hc : EClean s)
    (ho : OptsOK s) : ImportOK s :=
  ⟨fun e hi => by obtain ⟨a, b, _, d⟩ := h.1 e hi; exact ⟨a, b, d⟩, he, hx, hc, ho⟩

theorem ImportOK.congr {s t : Solver} (h1 : t.importLit = s.importLit) (h2 : t.importBits = s.importBits)
    (h3 : t.vars = s.vars) (h4 : t.exportMap = s.exportMap) (h : ImportOK s)
    (h5 : t.extend = s.extend := by first | rfl | assumption)
    (h6 : t.extended = s.extended := by first | rfl | assumption)
    (h7 : t.eliminated = s.eliminated := by first | rfl | assumption)
    (h8 : t.etrail = s.etrail := by first | rfl | assumption)
    (h9 : t.options = s.options := by first | rfl | assumption) : ImportOK t := by
  obtain ⟨a, b, c, d, o⟩ := h
  refine ⟨?_, ?_, c.congr h5 h1 h2 (by rw [h7]) h4 h3, d.congr h6 h8 h7, o.congr h9⟩
  · unfold Imported at *; rw [h1, h2, h3]; exact a
  · exact b.congr h1 h2 h4 h3

theorem ImportOK.flg {s t : Solver} (hf : Flg t = Flg s) (h : ImportOK s) : ImportOK t :=
  h.congr (Flg.importLit hf) (Flg.importBits hf) (Flg.vars hf) (Flg.exportMap hf) (Flg.extend hf)
    (Flg.extended hf) (Flg.eliminated hf) (Flg.etrail hf) (Flg.options hf)

/-- The invariants between two search steps. -/
structure SearchInv (Φ : (Nat → Bool) → Prop) (s : Solver) : Prop where
  inv : SInv Φ s
  invS : ∀ c, s.InDB c → s.InvS c
  clean : ∀ i b, AnaBit b → s.abit i b = false
  clauseEmpty : s.clause.size = 0
  incons : s.inconsistent = true → ¬ ∃ β, Φ β
  watching : s.watching = true
  imp : ImportOK s
  marks : MarksClean s
  ll : LLOK s
  act : ActInv s
  x : XInv s
  /-- no level is listed outside conflict analysis (`reset_levels`), so all `used` counters
    are zero (`LevelOK.uin`) -/
  levelsEmpty : s.levels.size = 0
  shrinkEmpty : s.shrinkable.size = 0
  anaEmpty : s.analyzed.size = 0
  /-- the per-variable arrays have room for `size` variables -/
  cap : CapS s

/-- `SearchInv` with the database facts `XInv0` only: inside `kissat_reduce`, while the reason
  clauses are marked. -/
structure SearchInvW (Φ : (Nat → Bool) → Prop) (s : Solver) : Prop where
  inv : SInv Φ s
  invS : ∀ c, s.InDB c → s.InvS c
  clean : ∀ i b, AnaBit b → s.abit i b = false
  clauseEmpty : s.clause.size = 0
  incons : s.inconsistent = true → ¬ ∃ β, Φ β
  watching : s.watching = true
  imp : ImportOK s
  marks : MarksClean s
  ll : LLOK s
  act : ActInv s
  x : XInv0 s
  levelsEmpty : s.levels.size = 0
  shrinkEmpty : s.shrinkable.size = 0
  anaEmpty : s.analyzed.size = 0
  cap : CapS s

theorem SearchInv.w {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) : SearchInvW Φ s :=
  ⟨h.inv, h.invS, h.clean, h.clauseEmpty, h.incons, h.watching, h.imp, h.marks, h.ll, h.act, h.x.x0,
    h.levelsEmpty, h.shrinkEmpty, h.anaEmpty, h.cap⟩

theorem SearchInvW.full {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInvW Φ s) (hr : RClr s) :
    SearchInv Φ s :=
  ⟨h.inv, h.invS, h.clean, h.clauseEmpty, h.incons, h.watching, h.imp, h.marks, h.ll, h.act, h.x.x hr,
    h.levelsEmpty, h.shrinkEmpty, h.anaEmpty, h.cap⟩

theorem UnitsOK.of_flg {s t : Solver} (h : UnitsOK s) (hf : Flg t = Flg s) (hu : t.units = s.units)
    (hfl : t.flags = s.flags) (hr : ∀ l, s.RootTrue l → t.RootTrue l) : UnitsOK t :=
  h.mono hu (Flg.importLit hf) (Flg.importBits hf) (Flg.exportMap hf) (Flg.vars hf) (fun x => by rw [hfl]) hr

/-- A search frame: the invariant-relevant fields are unchanged. -/
structure SFr (t s : Solver) : Prop where
  same : Same t s
  clause : t.clause = s.clause
  flg : Flg t = Flg s
  bits : t.asg.aBits = s.asg.aBits
  marks : t.marks = s.marks
  ll : t.lastLearned = s.lastLearned
  act : actF t.flags = actF s.flags
  fx : fxS t.flags = fxS s.flags
  dec : DecStep t s
  units : t.units = s.units
  li : LKey t = LKey s
  sz : SzMono t s

theorem SFr.refl (s : Solver) : SFr s s :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, rfl, rfl,
    SzMono.refl s⟩

theorem SFr.trans {a b c : Solver} (h1 : SFr a b) (h2 : SFr b c) : SFr a c :=
  ⟨⟨h1.same.asg.trans h2.same.asg, h1.same.arena.trans h2.same.arena, h1.same.watches.trans h2.same.watches,
    h1.same.delayed.trans h2.same.delayed, h1.same.vars.trans h2.same.vars, h1.same.level.trans h2.same.level,
    h1.same.frameTrail.trans h2.same.frameTrail, h1.same.propagate.trans h2.same.propagate,
    h1.same.options.trans h2.same.options, h1.same.frameDecision.trans h2.same.frameDecision, h1.same.frameUsed.trans h2.same.frameUsed,
    h1.same.levels.trans h2.same.levels, h1.same.shrinkable.trans h2.same.shrinkable, h1.same.analyzed.trans h2.same.analyzed⟩, h1.clause.trans h2.clause, h1.flg.trans h2.flg,
    h1.bits.trans h2.bits, h1.marks.trans h2.marks, h1.ll.trans h2.ll, h1.act.trans h2.act, h1.fx.trans h2.fx,
    h1.dec.trans h2.dec h2.act h2.same.asg h2.same.vars h2.fx, h1.units.trans h2.units, h1.li.trans h2.li,
    h1.sz.trans h2.sz⟩

/-- The fields of a search frame, without the decision structures (for steps through states
  that only satisfy the decision invariant again at the end, such as mode switching). -/
structure SFrF (t s : Solver) : Prop where
  same : Same t s
  clause : t.clause = s.clause
  flg : Flg t = Flg s
  bits : t.asg.aBits = s.asg.aBits
  marks : t.marks = s.marks
  ll : t.lastLearned = s.lastLearned
  act : actF t.flags = actF s.flags
  fx : fxS t.flags = fxS s.flags
  units : t.units = s.units
  li : LKey t = LKey s
  sz : SzMono t s

theorem SFr.fields {s t : Solver} (h : SFr t s) : SFrF t s :=
  ⟨h.same, h.clause, h.flg, h.bits, h.marks, h.ll, h.act, h.fx, h.units, h.li, h.sz⟩

theorem SFrF.trans {a b c : Solver} (h1 : SFrF a b) (h2 : SFrF b c) : SFrF a c :=
  ⟨⟨h1.same.asg.trans h2.same.asg, h1.same.arena.trans h2.same.arena, h1.same.watches.trans h2.same.watches,
    h1.same.delayed.trans h2.same.delayed, h1.same.vars.trans h2.same.vars, h1.same.level.trans h2.same.level,
    h1.same.frameTrail.trans h2.same.frameTrail, h1.same.propagate.trans h2.same.propagate,
    h1.same.options.trans h2.same.options, h1.same.frameDecision.trans h2.same.frameDecision, h1.same.frameUsed.trans h2.same.frameUsed,
    h1.same.levels.trans h2.same.levels, h1.same.shrinkable.trans h2.same.shrinkable, h1.same.analyzed.trans h2.same.analyzed⟩, h1.clause.trans h2.clause, h1.flg.trans h2.flg,
    h1.bits.trans h2.bits, h1.marks.trans h2.marks, h1.ll.trans h2.ll, h1.act.trans h2.act, h1.fx.trans h2.fx,
    h1.units.trans h2.units, h1.li.trans h2.li, h1.sz.trans h2.sz⟩

theorem SFrF.sfr {s t : Solver} (h : SFrF t s) (hd : DecStep t s) : SFr t s :=
  ⟨h.same, h.clause, h.flg, h.bits, h.marks, h.ll, h.act, h.fx, hd, h.units, h.li, h.sz⟩

theorem SFr.ukey {s t : Solver} (h : SFr t s) : unitsKey t = unitsKey s :=
  unitsKey_eq h.units (Flg.importLit h.flg) (Flg.importBits h.flg) (Flg.exportMap h.flg) (Flg.extend h.flg)

theorem SFr.searchInv {Φ : (Nat → Bool) → Prop} {s t : Solver} (h : SFr t s) (hs : SearchInv Φ s) :
    SearchInv Φ t := by
  refine ⟨h.same.sinv hs.inv, fun c hc => ?_, fun i b hb => ?_, by rw [h.clause]; exact hs.clauseEmpty,
    fun e => hs.incons (by rw [← (Flg.inconsistent h.flg)]; exact e), by rw [(Flg.watching h.flg)]; exact hs.watching,
    hs.imp.flg h.flg, hs.marks.congr h.marks h.same.vars,
    hs.ll.congr h.ll (by unfold refsL; rw [h.same.arena]), hs.act.of_dec h.act h.same.asg h.same.vars h.same.inDB h.dec h.fx h.ukey,
    hs.x.congr h.same.arena h.same.watches h.li, by rw [h.same.levels]; exact hs.levelsEmpty, by rw [h.same.shrinkable]; exact hs.shrinkEmpty, by rw [h.same.analyzed]; exact hs.anaEmpty,
    hs.cap.mono h.sz h.same.vars⟩
  · unfold InvS; rw [h.same.invSAt, h.same.propagate]; exact hs.invS c ((h.same.inDB c).mp hc)
  · unfold abit abits; rw [h.bits]; exact hs.clean i b hb

/-- Setting `first_reducible` keeps the search invariants if the new value bounds the redundant
  clauses. -/
theorem SearchInv.setFr {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SearchInv Φ s) (v : Ref)
    (hfr : FROK { s with firstReducible := v }) : SearchInv Φ { s with firstReducible := v } := by
  have h : Same { s with firstReducible := v } s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hflg : Flg { s with firstReducible := v } = Flg s := rfl
  refine ⟨h.sinv hs.inv, fun c hc => ?_, fun i b hb => hs.clean i b hb, hs.clauseEmpty,
    fun e => hs.incons e, hs.watching, hs.imp.flg hflg, hs.marks.congr rfl h.vars,
    hs.ll.congr rfl (by unfold refsL; rw [h.arena]),
    hs.act.of_dec rfl h.asg h.vars h.inDB (fun _ h => h) rfl
      (unitsKey_eq rfl (Flg.importLit hflg) (Flg.importBits hflg) (Flg.exportMap hflg) (Flg.extend hflg)),
    ⟨hs.x.li, hfr, hs.x.taut, hs.x.btaut, hs.x.rclr⟩, hs.levelsEmpty, hs.shrinkEmpty, hs.anaEmpty, hs.cap⟩
  unfold InvS; rw [h.invSAt, h.propagate]; exact hs.invS c ((h.inDB c).mp hc)

theorem SearchInvW.setFr {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SearchInvW Φ s) (v : Ref)
    (hfr : FROK { s with firstReducible := v }) : SearchInvW Φ { s with firstReducible := v } := by
  have h : Same { s with firstReducible := v } s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hflg : Flg { s with firstReducible := v } = Flg s := rfl
  refine ⟨h.sinv hs.inv, fun c hc => ?_, fun i b hb => hs.clean i b hb, hs.clauseEmpty,
    fun e => hs.incons e, hs.watching, hs.imp.flg hflg, hs.marks.congr rfl h.vars,
    hs.ll.congr rfl (by unfold refsL; rw [h.arena]),
    hs.act.of_dec rfl h.asg h.vars h.inDB (fun _ h => h) rfl
      (unitsKey_eq rfl (Flg.importLit hflg) (Flg.importBits hflg) (Flg.exportMap hflg) (Flg.extend hflg)),
    ⟨hs.x.li, hfr, hs.x.taut, hs.x.btaut⟩, hs.levelsEmpty, hs.shrinkEmpty, hs.anaEmpty, hs.cap⟩
  unfold InvS; rw [h.invSAt, h.propagate]; exact hs.invS c ((h.inDB c).mp hc)

theorem SFr.irrMono {s t : Solver} (h : SFr t s) : IrrMono s t :=
  IrrMono.of_eq h.same.asg h.same.arena h.same.watches

/-- The import map is unchanged. -/
def IMap (t s : Solver) : Prop := t.importLit = s.importLit ∧ t.importBits = s.importBits ∧ t.extend = s.extend

theorem IMap.refl (s : Solver) : IMap s s := ⟨rfl, rfl, rfl⟩
theorem IMap.trans {a b c : Solver} (h1 : IMap a b) (h2 : IMap b c) : IMap a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
theorem IMap.of_flg {s t : Solver} (h : Flg t = Flg s) : IMap t s :=
  ⟨Flg.importLit h, Flg.importBits h, Flg.extend h⟩

/-- `IrrMono` with an unchanged import map (the search never imports). -/
structure IMono (s t : Solver) : Prop where
  mono : IrrMono s t
  imap : IMap t s

theorem IMono.refl (s : Solver) : IMono s s := ⟨IrrMono.refl s, IMap.refl s⟩
theorem IMono.trans {a b c : Solver} (h1 : IMono a b) (h2 : IMono b c) : IMono a c :=
  ⟨h1.mono.trans h2.mono, h2.imap.trans h1.imap⟩
theorem IMono.of {s t : Solver} (m : IrrMono s t) (h : Flg t = Flg s) : IMono s t := ⟨m, IMap.of_flg h⟩

theorem SFr.imono {s t : Solver} (h : SFr t s) : IMono s t := ⟨h.irrMono, IMap.of_flg h.flg⟩

theorem clean_of_bits {s t : Solver} (h : BitsShrink t.asg s.asg)
    (hc : ∀ i b, AnaBit b → s.abit i b = false) : ∀ i b, AnaBit b → t.abit i b = false := by
  intro i b hb
  have hc' := hc i b hb
  unfold abit abits at *
  rcases h i.toNat with e | e | e
  · rw [e]; exact hc'
  · rw [e]; simp
  · rw [e]; rcases hb with rfl | rfl | rfl | rfl <;> decide

/-- The decision level is bounded by the trail length. -/
theorem SInv.level_le {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) :
    s.level.toNat ≤ s.trailL.length := by
  have := nodup_length_le s.trailL.length s.framesL (hs.levelOK.strict.imp (fun h => Nat.ne_of_lt h))
    hs.levelOK.framesLt
  rw [hs.levelOK.len] at this; exact this

theorem SInv.level_small {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) :
    s.level.toNat < 2 ^ 30 := by
  have := hs.level_le; have := hs.trail_le; have := hs.ws.varsBound; omega

theorem SInv.levelLt {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) : s.level < INVALID_LEVEL := by
  have := hs.level_small
  rw [UInt32.lt_iff_toNat_lt]; unfold INVALID_LEVEL; simp; omega

/-- A conflict on the root level refutes `Φ`. -/
theorem root_conflict_unsat {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (hs : SInv Φ s)
    (hc : ConflictOK s s c) (h0 : s.level = 0) : ¬ ∃ β, Φ β := by
  apply unsat_of_root_false hs.toA (hc.implied hs.db)
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  refine ⟨ConflictOK.lit_false hc hk, ?_⟩
  have := isFalse_lvl_le hs.toA (ConflictOK.lit_false hc hk)
  rw [h0] at this; simp at this; omega

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

theorem framesL_pushFrame (s : Solver) (lit : Lit) (h : 1 ≤ s.frameTrail.size)
    (hT : s.asg.trail.size < 2 ^ 32) :
    (s.pushFrame lit).framesL = s.framesL ++ [s.asg.trail.size] := by
  unfold framesL pushFrame
  dsimp only
  rw [U32Vec.view_push, List.drop_append_of_le_length (by simp; omega)]
  simp only [List.map_append, List.map_cons, List.map_nil]
  congr 2
  simp; omega

/-- Pushing a decision frame and assigning the (unassigned) decision literal. -/
theorem pushAssign_spec {Φ : (Nat → Bool) → Prop} {s W : Solver} (hs : SInv Φ s) {P : Nat}
    (hPle : P ≤ s.propagate) (hinv : ∀ c, s.InDB c → s.InvSAt P c) (hp : s.propagate = s.trailL.length)
    (ha : W.asg = s.asg) (har : W.arena = s.arena) (hw : W.watches = s.watches)
    (hd : W.delayed = s.delayed) (hv : W.vars = s.vars) (ho : W.options = s.options)
    (hpr : W.propagate = s.propagate) (hft : W.frameTrail = s.frameTrail) (hl : W.level = s.level + 1)
    (hfd : W.frameDecision = s.frameDecision)
    {lit : Lit} (hx : s.ValidLit lit) (hun : ¬ s.IsTrue lit ∧ ¬ s.IsFalse lit) (probing : Bool)
    (hfu : W.frameUsed = s.frameUsed := by first | rfl | assumption)
    (hlvs : W.levels = s.levels := by first | rfl | assumption) :
    SInv Φ ((W.pushFrame lit).assign probing W.level false lit DECISION_REASON) ∧
    (∀ c, ((W.pushFrame lit).assign probing W.level false lit DECISION_REASON).InDB c →
      ((W.pushFrame lit).assign probing W.level false lit DECISION_REASON).InvSAt P c) ∧
    IrrMono s ((W.pushFrame lit).assign probing W.level false lit DECISION_REASON) ∧
    BitsShrink ((W.pushFrame lit).assign probing W.level false lit DECISION_REASON).asg s.asg ∧
    ((W.pushFrame lit).assign probing W.level false lit DECISION_REASON).level = s.level + 1 ∧
    ((W.pushFrame lit).assign probing W.level false lit DECISION_REASON).clause = W.clause ∧
    Flg ((W.pushFrame lit).assign probing W.level false lit DECISION_REASON) = Flg W ∧
    ((W.pushFrame lit).assign probing W.level false lit DECISION_REASON).vars = s.vars ∧
    ((W.pushFrame lit).assign probing W.level false lit DECISION_REASON).propagate = s.propagate ∧
    (ActF W.flags s.asg s.vars.toNat → nvF W.flags s.asg (IDX lit).toNat = false →
      ActF ((W.pushFrame lit).assign probing W.level false lit DECISION_REASON).flags
        ((W.pushFrame lit).assign probing W.level false lit DECISION_REASON).asg s.vars.toNat ∧
      NSame W.flags s.asg ((W.pushFrame lit).assign probing W.level false lit DECISION_REASON).flags
        ((W.pushFrame lit).assign probing W.level false lit DECISION_REASON).asg s.vars.toNat) := by
  have hsmall := hs.level_small
  have hL := hs.levelOK
  have hk0 : W.level ≠ 0 := by
    rw [hl]; intro e
    have := congrArg UInt32.toNat e
    rw [UInt32.toNat_add] at this; simp at this; omega
  have hkN : W.level.toNat = s.level.toNat + 1 := by
    rw [hl, UInt32.toNat_add]; simp; omega
  have heq : (W.pushFrame lit).assign probing W.level false lit DECISION_REASON =
      (W.pushFrame lit).withAssign probing W.level false lit DECISION_REASON := by
    rw [assign_eq]; rw [ite_eq_right (by simpa using hk0)]
  rw [heq]
  generalize hV : s.withAssign probing W.level false lit DECISION_REASON = V
  have hTA : ((W.pushFrame lit).withAssign probing W.level false lit DECISION_REASON).asg = V.asg := by
    rw [← hV]; simp [withAssign, pushFrame, ha]
  obtain ⟨c1, c2, c3⟩ := assign_core (probing := probing) (level := W.level) (binary := false)
    (reason := DECISION_REASON) hs.core hx hun
  rw [hV] at c1 c2 c3
  obtain ⟨j1, j2, j3, j4⟩ := just_withAssign hs.core hs.reasons hs.roots hs.rsizes hs.binImp (probing := probing)
    (k := W.level) (bb := false) (rr := DECISION_REASON) hx hun (fun _ => Or.inl ⟨rfl, rfl⟩) (fun h0 => absurd h0 hk0)
  rw [hV] at j1 j2 j3 j4
  generalize hT : (W.pushFrame lit).withAssign probing W.level false lit DECISION_REASON = t at hTA ⊢
  have hVs : V.arena = s.arena ∧ V.watches = s.watches ∧ V.delayed = s.delayed ∧ V.vars = s.vars ∧
      V.options = s.options ∧ V.propagate = s.propagate ∧ V.frameTrail = s.frameTrail ∧ V.level = s.level := by
    rw [← hV]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hts : t.arena = s.arena ∧ t.watches = s.watches ∧ t.delayed = s.delayed ∧ t.vars = s.vars ∧
      t.options = s.options ∧ t.propagate = s.propagate ∧ t.level = s.level + 1 ∧ t.clause = W.clause ∧
      Flg t = Flg W ∧ t.frameTrail = (W.pushFrame lit).frameTrail ∧
      t.frameDecision = (W.pushFrame lit).frameDecision := by
    rw [← hT]; exact ⟨har, hw, hd, hv, ho, hpr, hl, rfl, rfl, rfl, rfl⟩
  obtain ⟨tA, tW, tD, tVr, tO, tP, tLv, tC, tF, tFT, tFD⟩ := hts
  have hT32 : s.asg.trail.size < 2 ^ 32 := by
    have := hs.trail_le; have := hs.ws.varsBound; rw [length_trailL] at *; omega
  have hframes : t.framesL = s.framesL ++ [s.trailL.length] := by
    unfold framesL; rw [tFT]
    have := framesL_pushFrame W lit (by rw [hft]; exact hL.frames0) (by rw [ha]; exact hT32)
    unfold framesL at this; rw [this, hft, ha, length_trailL]
  have eT : ∀ l, t.IsTrue l ↔ V.IsTrue l := by intro l; simp [IsTrue, hTA]
  have eF : ∀ l, t.IsFalse l ↔ V.IsFalse l := by intro l; simp [IsFalse, hTA]
  have eL : ∀ l, t.lvl l = V.lvl l := by intro l; simp [lvl, hTA]
  have eTr : t.trailL = s.trailL ++ [lit] := by
    rw [show t.trailL = V.trailL by simp [trailL, hTA], ← hV, assign_trailL]
  have hsz := hs.core.sizes
  have hVT : ∀ l, V.IsTrue l ↔ (l = lit ∨ (l ≠ NOT lit ∧ s.IsTrue l)) := by
    intro l; rw [← hV]; exact assign_isTrue hsz hx l
  have hVL : ∀ l, V.lvl l = if IDX l = IDX lit then W.level.toNat else s.lvl l := by
    intro l; rw [← hV]; exact assign_lvl hsz hx l
  -- pushLevel on old positions
  have hpushOld : ∀ p, p < s.trailL.length → t.pushLevel p = s.pushLevel p := by
    intro p hp; unfold pushLevel; rw [hframes, List.countP_append]
    simp; omega
  have hpushNew : t.pushLevel s.trailL.length = s.level.toNat + 1 := by
    unfold pushLevel; rw [hframes, List.countP_append, ← hL.len, List.countP_eq_length.mpr]
    · simp
    · intro f hf; have := hL.framesLt f hf; simp; omega
  have hlevel : t.LevelOK := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l htl
      rw [eT, hVT] at htl; rw [eL, hVL, tLv]
      have : (s.level + 1).toNat = s.level.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
      rw [this]; split
      · omega
      · rcases htl with rfl | ⟨_, htl⟩
        · exact absurd rfl ‹_›
        · have := hL.trueLe l htl; omega
    · intro p l hpl
      rw [eTr] at hpl
      by_cases hp : p < s.trailL.length
      · rw [List.getElem?_append_left hp] at hpl
        have hlt : s.IsTrue l := hs.core.trailTrue l (List.mem_of_getElem? hpl)
        rw [hpushOld p hp, eL, hVL]
        have hne : IDX l ≠ IDX lit := by
          intro e
          rcases (IDX_eq_iff l lit).mp e with rfl | rfl
          · exact hun.1 hlt
          · have := (hs.core.valCons (NOT lit)).1.mp hlt; rw [NOT_NOT] at this; exact hun.2 this
        rw [ite_eq_right hne]; exact hL.pushLe p l hpl
      · rw [List.getElem?_append_right (by omega)] at hpl
        have hp' : p = s.trailL.length := by
          have := (List.getElem?_eq_some_iff.mp hpl).1; simp at this; omega
        subst hp'
        simp at hpl; subst hpl
        rw [hpushNew, eL, hVL, ite_eq_left rfl, hkN]; exact Nat.le_refl _
    · rw [hframes]; refine List.pairwise_append.mpr ⟨hL.sorted, by simp, ?_⟩
      intro a ha' b hb; simp at hb; subst hb; exact Nat.le_of_lt (hL.framesLt a ha')
    · rw [hframes, tLv]; simp [hL.len]; omega
    · intro f hf; rw [hframes] at hf; rw [tP, hp]
      rcases List.mem_append.mp hf with hf | hf
      · exact Nat.le_of_lt (hL.framesLt f hf)
      · simp at hf; omega
    · rw [tP, eTr, hp]; simp
    · rw [hframes]; refine List.pairwise_append.mpr ⟨hL.strict, by simp, ?_⟩
      intro a ha' b hb; simp at hb; subst hb; exact hL.framesLt a ha'
    · intro f hf; rw [hframes] at hf; rw [eTr]
      rcases List.mem_append.mp hf with hf | hf
      · have := hL.framesLt f hf; simp; omega
      · simp at hf; simp; omega
    · rw [tFT]; unfold pushFrame; simp [U32Vec.size_push]
    · rw [tFD, tFT]; unfold pushFrame; simp [U32Vec.size_push, hfd, hft, hL.fsz]
    · -- the new decision is the literal at the start of the new level
      have hlenF : s.framesL.length = s.level.toNat := hL.len
      have hfdsz : s.frameDecision.size = s.level.toNat + 1 := by
        rw [hL.fsz]; have h1 : s.framesL.length = s.frameTrail.size - 1 := by simp [framesL]
        have := hL.frames0; omega
      have hlvN : (s.level + 1).toNat = s.level.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
      have eFD : t.frameDecision = s.frameDecision.push lit := by rw [tFD]; unfold pushFrame; rw [hfd]
      have hne_var : ∀ l, s.IsTrue l → IDX l ≠ IDX lit := by
        intro l hlt e
        rcases (IDX_eq_iff l lit).mp e with rfl | rfl
        · exact hun.1 hlt
        · have := (hs.core.valCons (NOT lit)).1.mp hlt; rw [NOT_NOT] at this; exact hun.2 this
      have eB : ∀ l, t.isBinaryReason (IDX l) = V.isBinaryReason (IDX l) := by
        intro l; simp only [isBinaryReason, abit, abits, hTA]
      have eR : ∀ l, t.reasonIdx (IDX l) = V.reasonIdx (IDX l) := by intro l; simp only [reasonIdx, hTA]
      obtain ⟨D1, D2⟩ := hL.dec
      refine ⟨fun l htl hpos hb hr => ?_, fun L h0 hLn => ?_⟩
      · rw [eT, hVT] at htl
        rw [eL, hVL] at hpos ⊢
        rcases htl with rfl | ⟨_, htl⟩
        · rw [ite_eq_left rfl, hkN]
          refine ⟨s.trailL.length, ?_, ?_⟩
          · rw [hframes, show s.level.toNat + 1 - 1 = s.framesL.length by omega, List.getElem?_append_right
              (Nat.le_refl _)]; simp
          · rw [eTr, List.getElem?_append_right (Nat.le_refl _)]; simp
        · have hne := hne_var l htl
          have hb' : s.isBinaryReason (IDX l) = false := by
            have := assign_binOf_ne (s := s) (probing := probing) (level := W.level) (binary := false)
              (reason := DECISION_REASON) l hne
            rw [hV] at this; rw [eB] at hb; exact this.symm.trans hb
          have hr' : s.reasonIdx (IDX l) = DECISION_REASON := by
            have := assign_reasonOf_ne (s := s) (probing := probing) (level := W.level) (binary := false)
              (reason := DECISION_REASON) l hne
            rw [hV] at this; rw [eR] at hr; exact this.symm.trans hr
          rw [ite_eq_right hne] at hpos ⊢
          obtain ⟨f, hf1, hf2⟩ := D1 l htl hpos hb' hr'
          have hle := hL.trueLe l htl
          refine ⟨f, ?_, ?_⟩
          · rw [hframes, List.getElem?_append_left (by omega)]; exact hf1
          · rw [eTr, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf2).1]; exact hf2
      · rw [tLv, hlvN] at hLn
        by_cases hLe : L ≤ s.level.toNat
        · obtain ⟨f, hf1, hf2, hf3⟩ := D2 L h0 hLe
          have hd : t.frameDecision.get! L = s.frameDecision.get! L := by
            rw [eFD, U32Vec.get!_push, ite_eq_left (by omega)]
          have hdT : s.IsTrue (s.frameDecision.get! L) := hs.core.trailTrue _ (List.mem_of_getElem? hf2)
          refine ⟨f, ?_, ?_, ?_⟩
          · rw [hframes, List.getElem?_append_left (by omega)]; exact hf1
          · rw [hd, eTr, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf2).1]; exact hf2
          · rw [hd, eL, hVL, ite_eq_right (hne_var _ hdT)]; exact hf3
        · have hL1 : L = s.level.toNat + 1 := by omega
          subst hL1
          have hd : t.frameDecision.get! (s.level.toNat + 1) = lit := by
            rw [eFD, U32Vec.get!_push, ite_eq_right (by omega), ite_eq_left (by omega)]
          refine ⟨s.trailL.length, ?_, ?_, ?_⟩
          · rw [hframes, show s.level.toNat + 1 - 1 = s.framesL.length by omega, List.getElem?_append_right
              (Nat.le_refl _)]; simp
          · rw [hd, eTr, List.getElem?_append_right (Nat.le_refl _)]; simp
          · rw [hd, eL, hVL, ite_eq_left rfl, hkN]
    · have e : t.frameUsed = s.frameUsed.push 0 := by rw [← hT, ← hfu]; rfl
      rw [tFT, e]; unfold pushFrame; simp [U32Vec.size_push, hft, hL.usz]
    · have e : t.frameUsed = s.frameUsed.push 0 := by rw [← hT, ← hfu]; rfl
      have e2 : t.levels = s.levels := by rw [← hT, ← hlvs]; rfl
      intro v hv
      rw [e, U32Vec.get!_push] at hv
      rw [e2]
      split at hv
      · exact hL.uin v hv
      · split at hv <;> exact absurd rfl hv
    · exact TPos.congr hTA (by rw [← hV]; exact tpos_withAssign hs.core hL.tpos hx hun hT32)
  have eLive : ∀ r, t.LiveRef r ↔ V.LiveRef r := by intro r; simp [LiveRef, refsL, tA, hVs.1]
  have eCl : ∀ r, t.clauseL r = V.clauseL r := by intro r; simp [clauseL, tA, hVs.1]
  have eB : ∀ a b, t.BinWatched a b ↔ V.BinWatched a b := by
    intro a b; simp [BinWatched, entries, watchesOf, tW, hVs.2.1]
  have hdb : ∀ c, t.InDB c ↔ s.InDB c := inDB_congr tW tA
  have hsinv : SInv Φ t := by
    refine ⟨core_congr hTA (by rw [tVr, hVs.2.2.2.1]) c1, hlevel,
      WatchStruct.congr tW tA tD tVr hs.ws, by rw [tA]; exact hs.layout,
      reasonOK_transfer hTA eLive eCl eB j1, rootImplied_transfer hTA j2, ?_,
      fun c hc => hs.db c ((hdb c).mp hc), j4.congr hTA⟩
    have := j3; unfold ReasonSizes at *
    rw [hTA, tVr, ← hVs.2.2.2.1, show t.trailL = V.trailL by simp [trailL, hTA]]; exact this
  have tFl : t.flags = W.flags := by rw [← hT]; rfl
  have tAs : t.asg = s.asg.assign probing W.level false lit DECISION_REASON := by rw [hTA, ← hV]; rfl
  refine ⟨hsinv, fun c hc => ?_, ?_, ?_, tLv, tC, tF, tVr, tP, fun hA hN => ?_⟩
  · -- the watch invariant at the (unchanged) propagation pointer
    have hV' := c3 P c (Nat.le_trans hPle hL.propLe) (hinv c ((hdb c).mp hc))
    have conv : ∀ w k, t.PropFalseAt P w k → V.PropFalseAt P w k := by
      intro w k ⟨hf, hr⟩
      refine ⟨(eF w).mp hf, ?_⟩
      rcases hr with ⟨q, hq, hqP, rfl⟩ | ⟨hn, h0, rfl⟩
      · left
        have hqs : q < s.trailL.length := by omega
        refine ⟨q, ?_, hqP, ?_⟩
        · rw [show V.trailL = t.trailL by simp [trailL, hTA]]; exact hq
        · rw [hpushOld q hqs]; rw [← hV]; rfl
      · right
        exact ⟨by rw [show V.trailL = t.trailL by simp [trailL, hTA]]; exact hn, by rw [← eL]; exact h0, rfl⟩
    exact InvSAt.transport (fun _ => True) (fun _ _ _ _ => trivial)
      (fun w k hf => ⟨conv w k hf, trivial, by rw [eL]⟩) (fun x _ _ hx _ => ⟨(eT x).mpr hx, by rw [eL]⟩) hV'
  · apply IrrMono.of_large
    · intro r h1 h2
      refine ⟨by simpa [LiveRef, refsL, tA] using h1, by rw [tA]; exact h2,
        fun y hy => by simpa [clauseL, tA] using hy⟩
    · intro a b hab; simpa [BinWatched, entries, watchesOf, tW] using hab
    · intro l ⟨h1, h2⟩
      obtain ⟨g1, g2⟩ := withAssign_keep (probing := probing) (k := W.level) (binary := false)
        (reason := DECISION_REASON) hs.core hx hun h1
      rw [hV] at g1 g2
      exact ⟨(eT l).mpr g1, by rw [eL, g2, h2]⟩
  · intro j; rw [hTA, ← hV]; exact assign_bitsShrink _ _ _ _ _ _ j
  · rw [tFl, tAs]
    exact actF_assignS hA hs.core hx hun hN probing W.level false DECISION_REASON (fun _ _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) (fun h0 => absurd h0 hk0) (fun _ => rfl) rfl rfl (fun h0 => absurd h0 hk0)

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

macro "sf_rfl" : tactic => `(tactic| exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
  rfl, fun _ h => h, rfl, rfl, SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩)

theorem sfr_of_fields {t s : Solver} (h1 : t.asg = s.asg) (h2 : t.arena = s.arena) (h3 : t.watches = s.watches)
    (h4 : t.delayed = s.delayed) (h5 : t.vars = s.vars) (h6 : t.level = s.level)
    (h7 : t.frameTrail = s.frameTrail) (h8 : t.propagate = s.propagate) (h9 : t.options = s.options)
    (h10 : t.clause = s.clause) (h11 : t.inconsistent = s.inconsistent) (h12 : t.watching = s.watching)
    (h13 : t.probing = s.probing) (h14 : t.importLit = s.importLit) (h15 : t.importBits = s.importBits)
    (h16 : t.marks = s.marks) (h17 : t.lastLearned = s.lastLearned) (h18 : actF t.flags = actF s.flags)
    (h19 : DecStep t s) (h20 : t.exportMap = s.exportMap) (h21 : t.flags = s.flags)
    (h22 : t.units = s.units) (h23 : t.frameDecision = s.frameDecision := by first | rfl | assumption)
    (h24 : t.extend = s.extend := by first | rfl | assumption)
    (h25 : t.extended = s.extended := by first | rfl | assumption)
    (h26 : t.eliminated = s.eliminated := by first | rfl | assumption)
    (h27 : t.etrail = s.etrail := by first | rfl | assumption)
    (h28 : LKey t = LKey s := by first | rfl | assumption)
    (h29 : t.frameUsed = s.frameUsed := by first | rfl | assumption)
    (h30 : t.levels = s.levels := by first | rfl | assumption)
    (h31 : t.shrinkable = s.shrinkable := by first | rfl | assumption)
    (h32 : t.analyzed = s.analyzed := by first | rfl | assumption)
    (h33 : SzMono t s := by first | sz_rfl | assumption) : SFr t s :=
  ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h23, h29, h30, h31, congrArg U32Vec.size (h32)⟩, h10, by simp only [Flg, h5, h9, h11, h12, h13, h14, h15, h20, h24, h25,
    h26, h27], by rw [h1],
    h16, h17, h18, by rw [h21], h19, h22, h28, h33⟩

@[simp] theorem conflictsPlus_exportMap (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.exportMap = s.exportMap := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_asg (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.asg = s.asg := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_arena (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.arena = s.arena := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_watches (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.watches = s.watches := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_delayed (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.delayed = s.delayed := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_vars (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.vars = s.vars := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_level (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.level = s.level := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_frameTrail (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.frameTrail = s.frameTrail := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_propagate (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.propagate = s.propagate := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_options (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.options = s.options := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_clause (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.clause = s.clause := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_inconsistent (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.inconsistent = s.inconsistent := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_watching (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.watching = s.watching := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_probing (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.probing = s.probing := by
  unfold conflictsPlus; dsimp only; split <;> rfl

@[simp] theorem conflictsPlus_importLit (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.importLit = s.importLit := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_importBits (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.importBits = s.importBits := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_marks (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.marks = s.marks := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_flags (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.flags = s.flags := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_lastIrredundant (s : Solver) (d : UInt64) :
    (s.conflictsPlus d).2.lastIrredundant = s.lastIrredundant := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_firstReducible (s : Solver) (d : UInt64) :
    (s.conflictsPlus d).2.firstReducible = s.firstReducible := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_lkey (s : Solver) (d : UInt64) : LKey (s.conflictsPlus d).2 = LKey s := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_units (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.units = s.units := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_lastLearned (s : Solver) (d : UInt64) :
    (s.conflictsPlus d).2.lastLearned = s.lastLearned := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_queue (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.queue = s.queue := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_scores (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.scores = s.scores := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_stable (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.stable = s.stable := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_frameDecision (s : Solver) (d : UInt64) :
    (s.conflictsPlus d).2.frameDecision = s.frameDecision := by
  unfold conflictsPlus; dsimp only; split <;> rfl

@[simp] theorem conflictsPlus_extend (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.extend = s.extend := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_extended (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.extended = s.extended := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_eliminated (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.eliminated = s.eliminated := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_etrail (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.etrail = s.etrail := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_frameUsed (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.frameUsed = s.frameUsed := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_levels (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.levels = s.levels := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_shrinkable (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.shrinkable = s.shrinkable := by
  unfold conflictsPlus; dsimp only; split <;> rfl
@[simp] theorem conflictsPlus_analyzed (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.analyzed = s.analyzed := by
  unfold conflictsPlus; dsimp only; split <;> rfl

@[simp] theorem conflictsPlus_size (s : Solver) (d : UInt64) : (s.conflictsPlus d).2.size = s.size := by
  unfold conflictsPlus; dsimp only; split <;> rfl

macro "sf_fields" : tactic => `(tactic| (apply sfr_of_fields <;> ((try dsimp only) <;> (try simp only [conflictsPlus_asg,
  conflictsPlus_arena, conflictsPlus_watches, conflictsPlus_delayed, conflictsPlus_vars, conflictsPlus_level,
  conflictsPlus_frameTrail, conflictsPlus_propagate, conflictsPlus_options, conflictsPlus_clause,
  conflictsPlus_inconsistent, conflictsPlus_watching, conflictsPlus_probing, conflictsPlus_importLit,
  conflictsPlus_importBits, conflictsPlus_marks, conflictsPlus_lastLearned, conflictsPlus_flags,
  conflictsPlus_exportMap, conflictsPlus_units, conflictsPlus_frameDecision, conflictsPlus_extend,
  conflictsPlus_lastIrredundant, conflictsPlus_firstReducible, conflictsPlus_lkey,
  conflictsPlus_extended, conflictsPlus_eliminated, conflictsPlus_etrail, conflictsPlus_frameUsed,
  conflictsPlus_levels, conflictsPlus_shrinkable, conflictsPlus_analyzed]) <;>
  (try exact fun _ h => h) <;>
  (try (apply DecStep.of_eq <;> simp only [conflictsPlus_queue, conflictsPlus_scores, conflictsPlus_stable])) <;>
  (try (refine SzMono.of_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try dsimp only) <;>
    (try simp only [conflictsPlus_size, conflictsPlus_asg, conflictsPlus_watches, conflictsPlus_marks,
      conflictsPlus_flags, conflictsPlus_queue, conflictsPlus_scores]))))))

theorem startRandomSequence_sf (s : Solver) : SFr s.startRandomSequence s := by
  unfold startRandomSequence
  repeat' split
  all_goals first
    | sf_rfl
    | skip
  dsimp only
  split
  · sf_rfl
  · sf_rfl

theorem random_sf (s : Solver) (g : Generator) : SFr { s with random := g } s := by sf_rfl

theorem randomPickLoop_sf (s : Solver) (h : s.RandomPre) : SFr (s.randomPickLoop h).2 s := by
  fun_induction randomPickLoop s h with
  | case1 s h hg => exact random_sf s _
  | case2 s h hg ih => exact ih.trans (random_sf s _)

theorem LIT_toNat' (idx : UInt32) (h : idx.toNat < 2 ^ 31) : (LIT idx).toNat = 2 * idx.toNat := by
  unfold LIT; rw [UInt32.toNat_shiftLeft]; simp; omega

theorem largestScoreLoop_eq (t : Solver) :
    t.largestScoreLoop.2 = { t with scores := t.largestScoreLoop.2.scores } := by
  fun_induction largestScoreLoop t with
  | case1 => rfl
  | case2 t _ _ _ ih => rw [ih]
  | case3 => rfl

/-- The score-heap decision loop pops assigned variables only, so an unassigned contained
  variable stays contained and the result is contained. -/
theorem largestScoreLoop_spec {f : U32Vec} {n : Nat} (hn : n < 2 ^ 31) : ∀ (s : Solver),
    DecF f s.asg n s.queue s.scores s.stable → (∃ v, s.scores.cont v = true ∧ asgF s.asg v = false) →
    DecF f s.asg n s.queue s.largestScoreLoop.2.scores s.stable ∧
    s.largestScoreLoop.2.scores.cont s.largestScoreLoop.1.toNat = true ∧
    s.asg.values.get! (LIT s.largestScoreLoop.1).toNat = 0 := by
  intro s
  fun_induction largestScoreLoop s with
  | case1 s h0 =>
    intro hd hex
    obtain ⟨v, hv, _⟩ := hex
    have := Heap.stack_pos_of_cont hd.wf hv
    unfold Heap.sizeHeap at h0; omega
  | case2 s _ res hval ih =>
    intro hd hex
    change (s.value (LIT s.scores.maxHeap) != 0) = true at hval
    obtain ⟨v, hv, hva⟩ := hex
    have hne := Heap.stack_pos_of_cont hd.wf hv
    have hmc := Heap.maxHeap_mem _ hd.wf hne
    obtain ⟨p1, _, p3, p4, p5, _, p7⟩ := Heap.popMax_spec s.scores hd.wf hne
    have hlt : s.scores.maxHeap.toNat < n := (hd.sound _ (by rw [← Heap.contains_eq]; exact hmc)).1
    have hasg : asgF s.asg s.scores.maxHeap.toNat = true := by
      unfold asgF; unfold value at hval; rw [LIT_toNat' _ (by omega)] at hval; simpa using hval
    have hres : s.scores.popMax.1 = s.scores.maxHeap := p1
    generalize s.scores.popMax = P at p1 p3 p4 p5 p7 hres ih ⊢
    obtain ⟨px, ph⟩ := P
    dsimp only at p3 p4 p5 p7 hres ih ⊢
    have hd' : DecF f s.asg n s.queue ph s.stable :=
      ⟨hd.queue, hd.qsize, p3, by rw [p5]; exact hd.hsize, by rw [p4]; exact hd.hvars,
        fun w hw => hd.sound w (by rw [p7] at hw; simp at hw; exact hw.1),
        fun hst w hw h1 h2 => by
          rw [p7]; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
          refine ⟨hd.complete hst w hw h1 h2, fun e => ?_⟩
          rw [e, hres, hasg] at h2; exact absurd h2 (by decide), hd.vq, hd.ssize⟩
    have hex' : ∃ v, ph.cont v = true ∧ asgF s.asg v = false := ⟨v, by
      rw [p7]; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨hv, fun e => ?_⟩
      rw [e, hres, hasg] at hva; exact absurd hva (by decide), hva⟩
    exact ih hd' hex'
  | case3 s _ res hval =>
    intro hd hex
    obtain ⟨v, hv, _⟩ := hex
    have hmc := Heap.maxHeap_mem _ hd.wf (Heap.stack_pos_of_cont hd.wf hv)
    refine ⟨hd, ?_, ?_⟩
    · rw [← Heap.contains_eq]; exact hmc
    · unfold value at hval; simpa using hval

/-- In stable mode with unassigned variables left, an unassigned variable is on the heap. -/
theorem heap_exists {s : Solver} (hA : ActF s.flags s.asg s.vars.toNat)
    (hD : DecF s.flags s.asg s.vars.toNat s.queue s.scores s.stable) (hu : s.asg.unassigned ≠ 0)
    (hst : s.stable = true) : ∃ v, s.scores.cont v = true ∧ asgF s.asg v = false := by
  obtain ⟨v, hv, h1, h2⟩ := hA.exists_active hu
  exact ⟨v, hD.complete hst v hv h1 h2, h2⟩

theorem largestScoreLoop_pos (t : Solver) : t.largestScoreLoop.2.scores.pos.size = t.scores.pos.size := by
  fun_induction largestScoreLoop t with
  | case1 => rfl
  | case2 t _ _ _ ih => rw [ih]; exact Heap.popMax_pos_size _
  | case3 => rfl

theorem largestScoreLoop_hsize (t : Solver) : t.largestScoreLoop.2.scores.size = t.scores.size := by
  fun_induction largestScoreLoop t with
  | case1 => rfl
  | case2 t _ _ _ ih => rw [ih]; exact Heap.popMax_hsize _
  | case3 => rfl

theorem largestScore_sf (s : Solver) (hu : s.asg.unassigned ≠ 0) (hst : s.stable = true)
    (hsm : s.vars.toNat < 2 ^ 31) : SFr s.largestScoreUnassignedVariable.2 s := by
  unfold largestScoreUnassignedVariable
  rw [largestScoreLoop_eq]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hA hD => ?_, rfl, rfl,
    SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (largestScoreLoop_pos s) (largestScoreLoop_hsize s)⟩
  exact (largestScoreLoop_spec hsm s hD (heap_exists hA hD hu hst)).1

theorem randomStart_sf (s : Solver) : ∀ x, s.randomStart = some x → SFr x s := by
  intro x hx
  unfold randomStart at hx
  repeat' split at hx
  all_goals cases hx
  all_goals first | exact startRandomSequence_sf s | exact SFr.refl _

theorem nextRandomDecision_sf (s : Solver) (h : s.warming = false → s.RandomPre) :
    SFr (s.nextRandomDecision h).2 s := by
  unfold nextRandomDecision
  repeat' split
  all_goals first
    | exact SFr.refl _
    | (rename_i hs; exact (randomPickLoop_sf _ _).trans (randomStart_sf s _ hs))

/-- The focused-mode decision walk keeps the queue invariant. -/
theorem queueDecision_sf (s : Solver) (hv : s.asg.values.get! (LIT DISCONNECT).toNat = 0)
    (hst : s.stable = false) (hu : s.asg.unassigned ≠ 0) (hw) :
    SFr { s with queue := (s.queue.lastEnqueuedUnassigned s.asg.values hw).2 } s := by
  obtain ⟨e1, e2⟩ := Queue.lastEnqueued_links s.queue s.asg.values hw
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hA hD => ?_, rfl, rfl,
    SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl (by rw [e1]) (by rw [e2]) rfl⟩
  have hvq : Queue.QVA (actF s.flags) s.vars.toNat (asgF s.asg) false s.queue := by rw [← hst]; exact hD.vq
  obtain ⟨w, hw1, hw2, hw3⟩ := hA.exists_active hu
  have hl := Queue.QVA.lastEnqueued hvq ⟨w, hw1, hw2, by simpa [asgF] using hw3⟩ s.vars.toNat_lt hw
  exact ⟨(Queue.lastEnqueued_ok hD.queue s.asg.values hw hv).2, by rw [e1, e2]; exact hD.qsize, hD.wf, hD.hsize,
    hD.hvars, hD.sound, hD.complete, by rw [hst]; exact hl.2,
    by rw [Queue.lastEnqueued_stamps, e1]; exact hD.ssize⟩

theorem nextDecisionVariable_sf (s : Solver) (hd : DecPre s) (hu : s.asg.unassigned ≠ 0)
    (hsm : s.vars.toNat < 2 ^ 31) (hv : s.asg.values.get! (LIT DISCONNECT).toNat = 0) :
    SFr (s.nextDecisionVariable hd).2 s := by
  unfold nextDecisionVariable
  split
  rename_i res s1 hn
  have h1 := nextRandomDecision_sf s hd.random
  rw [hn] at h1
  dsimp only at h1 ⊢
  have hu1 : s1.asg.unassigned ≠ 0 := by rw [h1.same.asg]; exact hu
  have hsm1 : s1.vars.toNat < 2 ^ 31 := by rw [h1.same.vars]; exact hsm
  have hv1 : s1.asg.values.get! (LIT DISCONNECT).toNat = 0 := by rw [h1.same.asg]; exact hv
  split
  · split
    · rename_i hst; exact (largestScore_sf s1 hu1 hst hsm1).trans h1
    · rename_i hst; exact (queueDecision_sf s1 hv1 (by simpa using hst) hu1 _).trans h1
  · exact h1

/-! ### The decision variable is not never-activated -/

/-- The random decision loop returns an active unassigned variable. -/
theorem randomPickLoop_act (s : Solver) (h : s.RandomPre) :
    actF s.flags (s.randomPickLoop h).1.toNat = true ∧ s.asg.values.get! (LIT (s.randomPickLoop h).1).toNat = 0 := by
  fun_induction randomPickLoop s h with
  | case1 s h hg =>
    obtain ⟨g1, g2⟩ := hg
    exact ⟨by simpa [actF] using g1, g2⟩
  | case2 s h hg ih => exact ih

/-- The random decision loop draws below `vars`. -/
theorem randomPickLoop_lt (s : Solver) (h : s.RandomPre) :
    s.vars ≠ 0 → (s.randomPickLoop h).1.toNat < s.vars.toNat := by
  fun_induction randomPickLoop s h with
  | case1 s h hg =>
    intro hn
    have : s.vars.toNat ≠ 0 := fun e => hn (UInt32.toNat_inj.mp (by simpa using e))
    show (drawIdx s.vars s.random).toNat < s.vars.toNat
    unfold drawIdx; rw [UInt32.toNat_mod]; exact Nat.mod_lt _ (by omega)
  | case2 s h hg ih => exact ih

/-- A random decision (if any) is an active unassigned variable below `vars`. -/
theorem nextRandomDecision_valid (s : Solver) (h : s.warming = false → s.RandomPre) :
    (s.nextRandomDecision h).1 = INVALID_IDX ∨ (actF s.flags (s.nextRandomDecision h).1.toNat = true ∧
      (s.nextRandomDecision h).1.toNat < s.vars.toNat ∧
      s.asg.values.get! (LIT (s.nextRandomDecision h).1).toNat = 0) := by
  unfold nextRandomDecision
  split
  · exact Or.inl rfl
  rename_i hv0
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  · rename_i x hs
    right
    have hk := randomStart_rkey hs
    simp only [RKey, Prod.mk.injEq] at hk
    obtain ⟨k1, k2, k3, -⟩ := hk
    refine ⟨?_, ?_, ?_⟩
    · rw [← k1]; exact (randomPickLoop_act x _).1
    · rw [← k3]; exact randomPickLoop_lt x _ (by rw [k3]; simpa using hv0)
    · rw [← k2]; exact (randomPickLoop_act x _).2

/-- The focused-mode decision is an active unassigned variable below `vars`. -/
theorem lastEnqueued_valid {f : U32Vec} {a : Asg} {n : Nat} {q : Queue} {hp : Heap}
    (hD : DecF f a n q hp false) (hA : ActF f a n) (hu : a.unassigned ≠ 0) (hn : n < 2 ^ 31) (hw) :
    (q.lastEnqueuedUnassigned a.values hw).1.toNat < n ∧
      a.values.get! (LIT (q.lastEnqueuedUnassigned a.values hw).1).toNat = 0 ∧
      nvF f a (q.lastEnqueuedUnassigned a.values hw).1.toNat = false := by
  obtain ⟨w, hw1, hw2, hw3⟩ := hA.exists_active hu
  obtain ⟨⟨l1, l2, l3⟩, -⟩ := Queue.QVA.lastEnqueued (values := a.values) hD.vq
    ⟨w, hw1, hw2, by simpa [asgF] using hw3⟩ (by omega) hw
  refine ⟨l1, ?_, ?_⟩
  · rw [LIT_toNat' _ (by omega)]; exact l3
  · unfold nvF; rw [l2]; rfl

/-- The decision variable is an active unassigned variable below `vars` (C's assertion in
  `kissat_assign`): the random decision draws one, the score heap contains every unassigned
  active variable in stable mode (`DecF.complete`), and in focused mode the queue walk finds one
  (`QVA.lastEnqueued`). -/
theorem nextDecisionVariable_good (s : Solver) (hd : DecPre s) (hA : ActF s.flags s.asg s.vars.toNat)
    (hD : DecF s.flags s.asg s.vars.toNat s.queue s.scores s.stable) (hu : s.asg.unassigned ≠ 0)
    (hsm : s.vars.toNat < 2 ^ 31) :
    (s.nextDecisionVariable hd).1.toNat < s.vars.toNat ∧
      s.asg.values.get! (LIT (s.nextDecisionVariable hd).1).toNat = 0 ∧
      nvF s.flags s.asg (s.nextDecisionVariable hd).1.toNat = false := by
  unfold nextDecisionVariable
  split
  rename_i res s1 hn
  have h1 := nextRandomDecision_sf s hd.random
  have hr := nextRandomDecision_valid s hd.random
  rw [hn] at h1 hr
  dsimp only at h1 hr ⊢
  have hD1 : DecF s.flags s.asg s.vars.toNat s1.queue s1.scores s1.stable := h1.dec hA hD
  have ha1 : s1.asg = s.asg := h1.same.asg
  split
  · split
    · rename_i hst
      have hD1' : DecF s.flags s1.asg s.vars.toNat s1.queue s1.scores s1.stable := by rw [ha1]; exact hD1
      obtain ⟨w, hw, hw1, hw2⟩ := hA.exists_active hu
      have hex : ∃ v, s1.scores.cont v = true ∧ asgF s1.asg v = false :=
        ⟨w, hD1.complete hst w hw hw1 hw2, by rw [ha1]; exact hw2⟩
      obtain ⟨r1, r2, r3⟩ := largestScoreLoop_spec hsm s1 hD1' hex
      have h4 := r1.sound _ r2
      rw [ha1] at h4 r3
      exact ⟨h4.1, r3, h4.2⟩
    · rename_i hst
      have hst' : s1.stable = false := by simpa using hst
      have hD2 : DecF s.flags s1.asg s.vars.toNat s1.queue s1.scores false := by
        have := hD1; rw [hst'] at this; rw [ha1]; exact this
      have hA1 : ActF s.flags s1.asg s.vars.toNat := by rw [ha1]; exact hA
      have hu1 : s1.asg.unassigned ≠ 0 := by rw [ha1]; exact hu
      rw [← ha1]
      exact lastEnqueued_valid hD2 hA1 hu1 hsm _
  · rename_i hne
    rcases hr with e | ⟨e1, e2, e3⟩
    · exact absurd e (by simpa using hne)
    · exact ⟨e2, e3, by unfold nvF; rw [e1]; rfl⟩

theorem IDX_LIT_toNat (idx : UInt32) (h : idx.toNat < 2 ^ 31) : (IDX (LIT idx)).toNat = idx.toNat := by
  rw [IDX_toNat]; unfold LIT
  rw [UInt32.toNat_shiftLeft]; simp; omega

/-- An unassigned literal of an unassigned variable. -/
theorem unassigned_of_value {s : Solver} (hc : s.Core) {x : Lit} (hv : s.value x = 0) (b : Bool) :
    ¬ s.IsTrue (if b then x else NOT x) ∧ ¬ s.IsFalse (if b then x else NOT x) := by
  have hT : ¬ s.IsTrue x := by unfold IsTrue; unfold value at hv; rw [hv]; decide
  have hF : ¬ s.IsFalse x := by unfold IsFalse; unfold value at hv; rw [hv]; decide
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    constructor
    · intro h; have := (hc.valCons (NOT x)).1.mp h; rw [NOT_NOT] at this; exact hF this
    · intro h; exact hT ((hc.valCons x).1.mpr h)
  · simp only [ite_true]; exact ⟨hT, hF⟩

theorem decideOn_spec {Φ : (Nat → Bool) → Prop} {s W : Solver} (h : SearchInv Φ s)
    (hp : s.propagate = s.trailL.length) (hS : SFr W { s with level := s.level + 1 }) (idx : UInt32)
    (hg : idx.toNat < s.vars.toNat ∧ s.asg.values.get! (LIT idx).toNat = 0 ∧
      nvF s.flags s.asg idx.toNat = false) :
    SearchInv Φ (W.decideOn idx) ∧ IMono s (W.decideOn idx) ∧
      (W.decideOn idx).inconsistent = s.inconsistent := by
  obtain ⟨hidx', hval', hg⟩ := hg
  unfold decideOn
  show SearchInv Φ ((W.pushFrame (if W.decidePhase idx then LIT idx else NOT (LIT idx))).assign W.probing W.level
      false (if W.decidePhase idx then LIT idx else NOT (LIT idx)) DECISION_REASON) ∧
    IMono s ((W.pushFrame (if W.decidePhase idx then LIT idx else NOT (LIT idx))).assign W.probing W.level
      false (if W.decidePhase idx then LIT idx else NOT (LIT idx)) DECISION_REASON) ∧
    ((W.pushFrame (if W.decidePhase idx then LIT idx else NOT (LIT idx))).assign W.probing W.level
      false (if W.decidePhase idx then LIT idx else NOT (LIT idx)) DECISION_REASON).inconsistent = s.inconsistent
  have ha : W.asg = s.asg := hS.same.asg
  have hv : W.vars = s.vars := hS.same.vars
  have hsmall := h.inv.ws.varsBound
  have hvalid : ∀ b : Bool, s.ValidLit (if b then LIT idx else NOT (LIT idx)) := by
    intro b; unfold ValidLit; cases b
    · simp only [Bool.false_eq_true, ite_false]; rw [IDX_NOT, IDX_LIT_toNat _ (by omega)]; exact hidx'
    · simp only [ite_true]; rw [IDX_LIT_toNat _ (by omega)]; exact hidx'
  have hun := unassigned_of_value h.inv.core hval' (W.decidePhase idx)
  obtain ⟨p1, p2', p3, p4, _, p6, p7, p8, p9, p10⟩ := pushAssign_spec (W := W) h.inv (Nat.le_refl _) h.invS hp ha hS.same.arena
    hS.same.watches hS.same.delayed hv hS.same.options hS.same.propagate hS.same.frameTrail hS.same.level
    hS.same.frameDecision (hvalid (W.decidePhase idx)) hun W.probing hS.same.frameUsed hS.same.levels
  have p2 : ∀ c, ((W.pushFrame (if W.decidePhase idx then LIT idx else NOT (LIT idx))).assign W.probing W.level
      false (if W.decidePhase idx then LIT idx else NOT (LIT idx)) DECISION_REASON).InDB c →
      ((W.pushFrame (if W.decidePhase idx then LIT idx else NOT (LIT idx))).assign W.probing W.level
      false (if W.decidePhase idx then LIT idx else NOT (LIT idx)) DECISION_REASON).InvS c := by
    intro c hc; unfold InvS; rw [p9]; exact p2' c hc
  have hflg : Flg W = Flg s := hS.flg
  refine ⟨⟨p1, p2, clean_of_bits p4 h.clean, by rw [p6, hS.clause]; exact h.clauseEmpty,
    fun e => h.incons (by rw [← Flg.inconsistent (p7.trans hflg)]; exact e),
    by rw [Flg.watching (p7.trans hflg)]; exact h.watching,
    h.imp.flg (p7.trans hflg), h.marks.congr (by rw [assign_marks]; exact hS.marks) (Flg.vars (p7.trans hflg)),
    h.ll.congr (by rw [assign_lastLearned]; exact hS.ll)
      (by unfold refsL; rw [assign_arena]; show W.arena.chain 0 W.arena.sizeWards = _; rw [hS.same.arena]), ?_,
      h.x.congr (by rw [assign_arena]; exact hS.same.arena) (by rw [assign_watches]; exact hS.same.watches)
        (by rw [assign_lkey]; exact hS.li),
      by rw [assign_levels]; show W.levels.size = 0; rw [hS.same.levels]; exact h.levelsEmpty, by rw [assign_shrinkable]; show W.shrinkable.size = 0; rw [hS.same.shrinkable]; exact h.shrinkEmpty, by rw [assign_analyzed]; show W.analyzed.size = 0; rw [hS.same.analyzed]; exact h.anaEmpty,
      CapS.mono (s := W.pushFrame (if W.decidePhase idx then LIT idx else NOT (LIT idx)))
        (CapS.mono (s := { s with level := s.level + 1 }) (t := W) h.cap hS.sz hv) (assign_sz _ _ _ _ _ _)
        (assign_vars _ _ _ _ _ _)⟩,
    IMono.of p3 (p7.trans hflg), Flg.inconsistent (p7.trans hflg)⟩
  -- the activity invariant: the decision variable is not never-activated
  have hWf : actF W.flags = actF s.flags := hS.act
  have hs1 : ActInv ({ s with level := s.level + 1 } : Solver) :=
    ActInv.of_key (s := s) (actKey_eq rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) rfl rfl) h.act
  have hW : ActInv W := hs1.of_dec hS.act hS.same.asg hS.same.vars hS.same.inDB hS.dec hS.fx hS.ukey
  have hvL := hvalid (W.decidePhase idx)
  generalize hL : (if W.decidePhase idx then LIT idx else NOT (LIT idx)) = L at hun hvL ⊢
  have hP : ActInv (W.pushFrame L) :=
    ActInv.of_key (s := W) (actKey_eq rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) rfl rfl) hW
  have hIL : (IDX L).toNat = idx.toNat := by
    rw [← hL]; split
    · exact IDX_LIT_toNat _ (by omega)
    · rw [IDX_NOT]; exact IDX_LIT_toNat _ (by omega)
  have hPa : (W.pushFrame L).asg = s.asg := ha
  have hPv : (W.pushFrame L).vars = s.vars := hv
  have hN : nvF (W.pushFrame L).flags (W.pushFrame L).asg (IDX L).toNat = false := by
    rw [hIL, hPa]
    have := hg
    unfold nvF at this ⊢
    rw [show (W.pushFrame L).flags = W.flags from rfl, hWf]; exact this
  refine hP.assign (core_congr hPa hPv h.inv.core) (by unfold ValidLit; rw [hPv]; exact hvL)
    ⟨fun e => hun.1 (by unfold IsTrue at e ⊢; rw [hPa] at e; exact e),
     fun e => hun.2 (by unfold IsFalse at e ⊢; rw [hPa] at e; exact e)⟩ hN _ _ _ _

theorem decide_eq (s : Solver) (h : DecPre s) :
    s.decide h = (s.decideStart.nextDecisionVariable (decPre_decideStart h)).2.decideOn
      (s.decideStart.nextDecisionVariable (decPre_decideStart h)).1 := rfl

/-- `values` is zero at the literal of `DISCONNECT`. -/
theorem values_disconnect {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) :
    s.asg.values.get! (LIT DISCONNECT).toNat = 0 :=
  hs.rsizes.2.2.1 _ (by
    have := hs.ws.varsBound
    rw [show (LIT DISCONNECT).toNat = 4294967294 from rfl]; omega)

/-- The decision of `decide` (on the state after `decideStart`): its frame and its variable. -/
theorem decide_parts {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) (hact : ActInv s)
    (hu : s.asg.unassigned ≠ 0) {W : Solver} (hS0 : SFr W { s with level := s.level + 1 }) (hW' : DecPre W) :
    SFr (W.nextDecisionVariable hW').2 { s with level := s.level + 1 } ∧
    ((W.nextDecisionVariable hW').1.toNat < s.vars.toNat ∧
      s.asg.values.get! (LIT (W.nextDecisionVariable hW').1).toNat = 0 ∧
      nvF s.flags s.asg (W.nextDecisionVariable hW').1.toNat = false) := by
  have ha : W.asg = s.asg := hS0.same.asg
  have hv : W.vars = s.vars := hS0.same.vars
  have hsm : W.vars.toNat < 2 ^ 31 := by rw [hv]; have := hs.ws.varsBound; omega
  have hu0 : W.asg.unassigned ≠ 0 := by rw [ha]; exact hu
  have hv0 : W.asg.values.get! (LIT DISCONNECT).toNat = 0 := by rw [ha]; exact values_disconnect hs
  have hs1 : ActInv ({ s with level := s.level + 1 } : Solver) :=
    ActInv.of_key (s := s) (actKey_eq rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) rfl rfl) hact
  have hW : ActInv W := hs1.of_dec hS0.act hS0.same.asg hS0.same.vars hS0.same.inDB hS0.dec hS0.fx hS0.ukey
  refine ⟨(nextDecisionVariable_sf W hW' hu0 hsm hv0).trans hS0, ?_⟩
  obtain ⟨g1, g2, g3⟩ := nextDecisionVariable_good W hW' hW.core hW.dec hu0 hsm
  rw [hv] at g1; rw [ha] at g2
  refine ⟨g1, g2, ?_⟩
  unfold nvF at g3 ⊢
  rw [hS0.act, ha] at g3; exact g3

theorem decide_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s)
    (hp : s.propagate = s.trailL.length) (hu : s.asg.unassigned ≠ 0) (hd : DecPre s) :
    SearchInv Φ (s.decide hd) ∧ IMono s (s.decide hd) ∧ (s.decide hd).inconsistent = s.inconsistent := by
  rw [decide_eq]
  have hS0 : SFr s.decideStart { s with level := s.level + 1 } := by unfold decideStart; split <;> sf_rfl
  obtain ⟨d1, d2⟩ := decide_parts h.inv h.act hu hS0 (decPre_decideStart hd)
  exact decideOn_spec h hp d1 _ d2

/-! ### Frames of the decision -/

theorem randomPickLoop_key {α : Type} (K : Solver → α) (hK : ∀ (t : Solver) (g : Generator), K { t with random := g } = K t)
    (s : Solver) (h : s.RandomPre) : K (s.randomPickLoop h).2 = K s := by
  fun_induction randomPickLoop s h with
  | case1 s h hg => exact hK s _
  | case2 s h hg ih => exact ih.trans (hK s _)

theorem nextRandomDecision_key {α : Type} (K : Solver → α)
    (hK : ∀ (t : Solver) (g : Generator), K { t with random := g } = K t)
    (hS : ∀ t : Solver, K t.startRandomSequence = K t) (s : Solver) (h : s.warming = false → s.RandomPre) :
    K (s.nextRandomDecision h).2 = K s := by
  unfold nextRandomDecision
  repeat' split
  all_goals first
    | rfl
    | skip
  rename_i heq
  rw [randomPickLoop_key K hK]
  unfold randomStart at heq
  split at heq
  · split at heq
    · cases heq
    · split at heq
      · cases heq
      · cases heq; exact hS _
  · cases heq; rfl

theorem nextDecisionVariable_key {α : Type} (K : Solver → α)
    (hK : ∀ (t : Solver) (g : Generator), K { t with random := g } = K t)
    (hS : ∀ t : Solver, K t.startRandomSequence = K t) (hL : ∀ t : Solver, K t.largestScoreLoop.2 = K t)
    (hQ : ∀ (t : Solver) (q : Queue), K { t with queue := q } = K t) (s : Solver) (h : DecPre s) :
    K (s.nextDecisionVariable h).2 = K s := by
  unfold nextDecisionVariable
  split
  rename_i res t hn
  have hr := nextRandomDecision_key K hK hS s h.random
  rw [hn] at hr
  dsimp only at hr ⊢
  split
  · split
    · unfold largestScoreUnassignedVariable; rw [hL]; exact hr
    · exact (hQ _ _).trans hr
  · exact hr

end Solver
end LeanKissat
