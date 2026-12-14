import LeanKissat.Proofs.Derive
import LeanKissat.Proofs.ArenaSame

/-!
# Analysis frame: states differing only in analysis bookkeeping
-/

namespace LeanKissat
namespace Solver
open Arena

/-- `t` differs from `s` only in analysis bookkeeping (non-binary assignment bits,
  clause header bits other than garbage/redundant/shrunken, temporary stacks, statistics,
  heuristics). -/
structure AF0 (t s : Solver) : Prop where
  values : t.asg.values = s.asg.values
  trail : t.asg.trail = s.asg.trail
  aLevel : t.asg.aLevel = s.asg.aLevel
  aReason : t.asg.aReason = s.asg.aReason
  bitsSize : t.asg.aBits.size = s.asg.aBits.size
  binBit : ∀ i, (t.asg.aBits.get! i &&& ABits.binary) = (s.asg.aBits.get! i &&& ABits.binary)
  unassigned : t.asg.unassigned = s.asg.unassigned
  arena : Arena.Same s.arena t.arena
  watches : t.watches = s.watches
  delayed : t.delayed = s.delayed
  vars : t.vars = s.vars
  level : t.level = s.level
  frameTrail : t.frameTrail = s.frameTrail
  propagate : t.propagate = s.propagate
  options : t.options = s.options
  importLit : t.importLit = s.importLit
  inconsistent : t.inconsistent = s.inconsistent
  c0 : t.conflictLit0 = s.conflictLit0
  c1 : t.conflictLit1 = s.conflictLit1
  watching : t.watching = s.watching
  probing : t.probing = s.probing
  importBits : t.importBits = s.importBits
  marks : t.marks = s.marks
  ll : t.lastLearned = s.lastLearned
  unflushed : t.asg.unflushed = s.asg.unflushed
  act : actF t.flags = actF s.flags
  queue : t.queue = s.queue
  scores : t.scores = s.scores
  stable : t.stable = s.stable
  exportMap : t.exportMap = s.exportMap
  fx : fxS t.flags = fxS s.flags
  units : t.units = s.units
  frameDecision : t.frameDecision = s.frameDecision
  extend : t.extend = s.extend
  extended : t.extended = s.extended
  eliminated : t.eliminated = s.eliminated
  etrail : t.etrail = s.etrail
  li : LKey t = LKey s
  /-- analysis keeps the size of the `used` counters and lists every level it counts -/
  usz : t.frameUsed.size = s.frameUsed.size
  uin : s.UsedIn → t.UsedIn
  /-- analysis does not move trail literals -/
  atrail : t.asg.aTrail = s.asg.aTrail
  /-- analysis keeps the capacity -/
  size : t.size = s.size

/-- `AF0` that also keeps the reason bits of the clauses (only `kissat_mark_reason_clauses` writes
  them, `RClr`). -/
structure AF (t s : Solver) : Prop extends AF0 t s where
  rsn : ∀ x ∈ s.arena.chain 0 s.arena.sizeWards, t.arena.reason x = s.arena.reason x

theorem AF0.refl (s : Solver) : AF0 s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, Arena.Same.refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, fun h => h, rfl, rfl⟩

theorem AF0.trans {a b c : Solver} (h1 : AF0 a b) (h2 : AF0 b c) : AF0 a c :=
  ⟨h1.values.trans h2.values, h1.trail.trans h2.trail, h1.aLevel.trans h2.aLevel,
   h1.aReason.trans h2.aReason, h1.bitsSize.trans h2.bitsSize,
   fun i => (h1.binBit i).trans (h2.binBit i), h1.unassigned.trans h2.unassigned,
   h2.arena.trans h1.arena, h1.watches.trans h2.watches, h1.delayed.trans h2.delayed,
   h1.vars.trans h2.vars, h1.level.trans h2.level, h1.frameTrail.trans h2.frameTrail,
   h1.propagate.trans h2.propagate, h1.options.trans h2.options, h1.importLit.trans h2.importLit,
   h1.inconsistent.trans h2.inconsistent, h1.c0.trans h2.c0, h1.c1.trans h2.c1,
   h1.watching.trans h2.watching, h1.probing.trans h2.probing, h1.importBits.trans h2.importBits,
   h1.marks.trans h2.marks, h1.ll.trans h2.ll, h1.unflushed.trans h2.unflushed, h1.act.trans h2.act,
   h1.queue.trans h2.queue, h1.scores.trans h2.scores, h1.stable.trans h2.stable,
   h1.exportMap.trans h2.exportMap, h1.fx.trans h2.fx, h1.units.trans h2.units,
   h1.frameDecision.trans h2.frameDecision, h1.extend.trans h2.extend,
   h1.extended.trans h2.extended, h1.eliminated.trans h2.eliminated, h1.etrail.trans h2.etrail, h1.li.trans h2.li,
   h1.usz.trans h2.usz, fun h => h1.uin (h2.uin h), h1.atrail.trans h2.atrail, h1.size.trans h2.size⟩

theorem AF.refl (s : Solver) : AF s s := ⟨AF0.refl s, fun _ _ => rfl⟩

theorem AF.trans {a b c : Solver} (h1 : AF a b) (h2 : AF b c) : AF a c :=
  ⟨h1.toAF0.trans h2.toAF0, fun x hx => by
    rw [h1.rsn x (by rw [h2.arena.chain]; exact hx), h2.rsn x hx]⟩

/-- An analysis frame keeps the array sizes. -/
theorem AF0.sz {t s : Solver} (h : AF0 t s) : SzMono t s :=
  SzMono.of_eq h.size (by rw [h.values]) (by rw [h.aLevel]) (by rw [h.aReason]) h.bitsSize (by rw [h.watches])
    (by rw [h.marks]) (congrArg Prod.snd h.fx) (by rw [h.queue]) (by rw [h.queue]) (by rw [h.scores]) (by rw [h.scores])

/-- An `AF0` step that keeps the reason bits. -/
theorem AF0.af {t s : Solver} (h : AF0 t s)
    (hr : ∀ x ∈ s.arena.chain 0 s.arena.sizeWards, t.arena.reason x = s.arena.reason x) : AF t s := ⟨h, hr⟩

section
variable {t s : Solver} (h : AF0 t s)
include h

theorem AF0.isTrue : t.IsTrue = s.IsTrue := by funext l; simp [IsTrue, h.values]
theorem AF0.actKey' (hd : ∀ c, t.InDB c ↔ s.InDB c) : actKey t = actKey s :=
  actKey_eq h.act h.values h.unassigned h.aLevel h.vars h.queue h.scores h.stable hd h.fx
    (unitsKey_eq h.units h.importLit h.importBits h.exportMap h.extend)
theorem AF0.isFalse : t.IsFalse = s.IsFalse := by funext l; simp [IsFalse, h.values]
theorem AF0.lvl : t.lvl = s.lvl := by funext l; simp [Solver.lvl, h.aLevel]
theorem AF0.trailL : t.trailL = s.trailL := by simp [Solver.trailL, h.trail]
theorem AF0.reasonOf : t.reasonOf = s.reasonOf := by funext l; simp [Solver.reasonOf, reasonIdx, h.aReason]
theorem AF0.binOf : t.binOf = s.binOf := by
  funext l; simp only [Solver.binOf, isBinaryReason, abit, abits]; rw [h.binBit]
theorem AF0.entries : t.entries = s.entries := by funext l; simp [Solver.entries, watchesOf, h.watches]
theorem AF0.binWatched : t.BinWatched = s.BinWatched := by
  funext a b; simp [Solver.BinWatched, h.entries]
theorem AF0.refsL : t.refsL = s.refsL := by unfold Solver.refsL; exact h.arena.chain
theorem AF0.liveRef : ∀ r, t.LiveRef r ↔ s.LiveRef r := by
  intro r; unfold LiveRef; rw [h.refsL]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← (h.arena.flags h1).1]; exact h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [(h.arena.flags h1).1]; exact h2⟩
theorem AF0.clauseL : ∀ r, r ∈ s.refsL → t.clauseL r = s.clauseL r := by
  intro r hr; exact h.arena.lits r hr
theorem AF0.inDB : ∀ c, t.InDB c ↔ s.InDB c := by
  intro c
  rw [inDB_iff, inDB_iff, h.binWatched]
  constructor
  · rintro (⟨r, hl, rfl⟩ | hb)
    · have hl' := (h.liveRef r).mp hl
      exact Or.inl ⟨r, hl', h.arena.lits r hl'.1⟩
    · exact Or.inr hb
  · rintro (⟨r, hl, rfl⟩ | hb)
    · exact Or.inl ⟨r, (h.liveRef r).mpr hl, (h.arena.lits r hl.1).symm⟩
    · exact Or.inr hb
theorem AF0.actKey : actKey t = actKey s := h.actKey' h.inDB
theorem AF0.framesL : t.framesL = s.framesL := by simp [Solver.framesL, h.frameTrail]
theorem AF0.pushLevel : t.pushLevel = s.pushLevel := by funext p; simp [Solver.pushLevel, h.framesL]
theorem AF0.propFalseAt : t.PropFalseAt = s.PropFalseAt := by
  funext P w k; simp [PropFalseAt, h.isFalse, h.trailL, h.lvl, h.pushLevel]
theorem AF0.invSAt : ∀ P c, t.InvSAt P c ↔ s.InvSAt P c := by
  intro P c; simp only [InvSAt, h.propFalseAt, h.isTrue, h.lvl]
theorem AF0.ante : t.Ante = s.Ante := by
  funext l x; simp [Ante, Before, h.isFalse, h.lvl, h.trailL]

theorem AF0.sinv {Φ : (Nat → Bool) → Prop} (hs : SInv Φ s) : SInv Φ t := by
  have hc := hs.core
  have hL := hs.levelOK
  have hW := hs.ws
  have hcore : t.Core := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l; rw [h.isTrue, h.isFalse]; exact hc.valCons l
    · intro l hl; rw [h.isTrue] at hl; rw [h.trailL, h.lvl]; exact hc.trueOnTrail l hl
    · intro l hl; rw [h.trailL] at hl; rw [h.isTrue]; exact hc.trailTrue l hl
    · intro l; rw [h.lvl]; exact hc.lvlVar l
    · unfold Sizes; rw [h.values, h.aLevel, h.vars]; exact hc.sizes
    · intro j; rw [h.values]; exact hc.domain j
  have hlevel : t.LevelOK := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h.isTrue, h.lvl, h.level]; exact hL.trueLe
    · rw [h.trailL, h.lvl, h.pushLevel]; exact hL.pushLe
    · rw [h.framesL]; exact hL.sorted
    · rw [h.framesL, h.level]; exact hL.len
    · rw [h.framesL, h.propagate]; exact hL.framesLe
    · rw [h.trailL, h.propagate]; exact hL.propLe
    · rw [h.framesL]; exact hL.strict
    · rw [h.framesL, h.trailL]; exact hL.framesLt
    · rw [h.frameTrail]; exact hL.frames0
    · rw [h.frameDecision, h.frameTrail]; exact hL.fsz
    · exact DecOK.of_eq h.isTrue (fun l => congrFun h.binOf l) (fun l => congrFun h.reasonOf l) h.lvl h.trailL
        h.framesL h.frameDecision h.level hL.dec
    · rw [h.usz, h.frameTrail]; exact hL.usz
    · exact h.uin hL.uin
    · exact TPos.of_eq (by rw [h.aLevel, h.atrail]; exact hL.tpos.size) h.trailL (fun l _ => by rw [h.lvl])
        (fun l _ => by unfold trailIdx; rw [h.atrail]) hL.tpos
  have hws : t.WatchStruct := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [h.entries]; exact hW.binCnt,
      fun l hl => by rw [h.entries]; rw [h.vars] at hl; exact hW.high l hl⟩
    · intro l; simp only [watchesOf, h.watches]; exact hW.words l
    · intro l b r hm
      rw [h.entries] at hm
      obtain ⟨h1, h2⟩ := hW.refOK l b r hm
      refine ⟨by rw [h.refsL]; exact h1, fun hg => ?_⟩
      have hg' : s.arena.garbage r = false := by rw [← (h.arena.flags h1).1]; exact hg
      obtain ⟨h3, h4⟩ := h2 hg'
      have e := h.arena.lits r h1
      have hsz := h.arena.size r h1
      have h3sz := (hW.live r ⟨h1, hg'⟩).1
      unfold lit0 lit1 at *
      refine ⟨?_, by show b ∈ t.arena.litsL r; rw [e]; exact h4⟩
      have e0 := lit_eq_of_litsL_eq e (k := 0) (by rw [hsz]; omega)
      have e1 := lit_eq_of_litsL_eq e (k := 1) (by rw [hsz]; omega)
      rw [e0, e1]; exact h3
    · intro r hr
      have hr' := (h.liveRef r).mp hr
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hW.live r hr'
      have e := h.arena.lits r hr'.1
      have hsz := h.arena.size r hr'.1
      have hse := h.arena.searched r hr'.1
      have e0 := lit_eq_of_litsL_eq e (k := 0) (by rw [hsz]; omega)
      have e1 := lit_eq_of_litsL_eq e (k := 1) (by rw [hsz]; omega)
      have ec : t.clauseL r = s.clauseL r := h.clauseL r hr'.1
      have el0 : t.lit0 r = s.lit0 r := e0
      have el1 : t.lit1 r = s.lit1 r := e1
      refine ⟨by rw [hsz]; exact h1, by rw [ec]; exact h2, by rw [hse]; exact h3,
        by rw [hse, hsz]; exact h4, by rw [h.entries, el0]; exact h5, by rw [h.entries, el1]; exact h6,
        fun x hx => by rw [ec] at hx; unfold ValidLit; rw [h.vars]; exact h7 x hx⟩
    · intro a b hab
      rw [h.binWatched] at hab
      unfold ValidLit; rw [h.binWatched, h.vars]; exact hW.bin a b hab
    · rw [h.delayed]; exact hW.delayed
    · rw [h.watches, h.vars]; exact hW.watchesSize
    · rw [h.vars]; exact hW.varsBound
  have hreasons : t.ReasonOK := by
    intro l hl hlv
    rw [h.isTrue] at hl; rw [h.lvl] at hlv
    have := hs.reasons l hl hlv
    unfold ReasonAt at *
    rw [h.reasonOf, h.binOf, h.ante, h.lvl]
    rcases this with e | hb | ⟨b1, b2, b3, b4, b6⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr ⟨b1, (h.liveRef _).mpr b2, by rw [h.clauseL _ b2.1]; exact b3,
        fun x hx hne => b4 x (by rw [h.clauseL _ b2.1] at hx; exact hx) hne,
        tight_of_lvl (congrFun h.lvl) (fun x hx => by rw [h.clauseL _ b2.1]; exact hx) b6⟩)
  refine ⟨hcore, hlevel, hws, h.arena.layout hs.layout, hreasons, ?_, ?_, ?_,
    hs.binImp.of_eq h.isTrue h.lvl h.binOf h.reasonOf⟩
  · intro l hl hlv; rw [h.isTrue] at hl; rw [h.lvl] at hlv; exact hs.roots l hl hlv
  · have := hs.rsizes
    unfold ReasonSizes at *
    rw [h.vars, h.aReason, h.bitsSize, h.values, h.trailL,
      Asg.UFCount_eq h.trail h.aLevel h.unflushed]; exact this
  · intro c hc'; exact hs.db c ((h.inDB c).mp hc')

theorem AF0.sinvA {Φ : (Nat → Bool) → Prop} (hs : SInvA Φ s) : SInvA Φ t := by
  have hc := hs.core
  have hL := hs.levelOK
  have hW := hs.ws
  have hcore : t.Core := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l; rw [h.isTrue, h.isFalse]; exact hc.valCons l
    · intro l hl; rw [h.isTrue] at hl; rw [h.trailL, h.lvl]; exact hc.trueOnTrail l hl
    · intro l hl; rw [h.trailL] at hl; rw [h.isTrue]; exact hc.trailTrue l hl
    · intro l; rw [h.lvl]; exact hc.lvlVar l
    · unfold Sizes; rw [h.values, h.aLevel, h.vars]; exact hc.sizes
    · intro j; rw [h.values]; exact hc.domain j
  have hlevel : t.LevelOK := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h.isTrue, h.lvl, h.level]; exact hL.trueLe
    · rw [h.trailL, h.lvl, h.pushLevel]; exact hL.pushLe
    · rw [h.framesL]; exact hL.sorted
    · rw [h.framesL, h.level]; exact hL.len
    · rw [h.framesL, h.propagate]; exact hL.framesLe
    · rw [h.trailL, h.propagate]; exact hL.propLe
    · rw [h.framesL]; exact hL.strict
    · rw [h.framesL, h.trailL]; exact hL.framesLt
    · rw [h.frameTrail]; exact hL.frames0
    · rw [h.frameDecision, h.frameTrail]; exact hL.fsz
    · exact DecOK.of_eq h.isTrue (fun l => congrFun h.binOf l) (fun l => congrFun h.reasonOf l) h.lvl h.trailL
        h.framesL h.frameDecision h.level hL.dec
    · rw [h.usz, h.frameTrail]; exact hL.usz
    · exact h.uin hL.uin
    · exact TPos.of_eq (by rw [h.aLevel, h.atrail]; exact hL.tpos.size) h.trailL (fun l _ => by rw [h.lvl])
        (fun l _ => by unfold trailIdx; rw [h.atrail]) hL.tpos
  have hws : t.WatchStruct := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [h.entries]; exact hW.binCnt,
      fun l hl => by rw [h.entries]; rw [h.vars] at hl; exact hW.high l hl⟩
    · intro l; simp only [watchesOf, h.watches]; exact hW.words l
    · intro l b r hm
      rw [h.entries] at hm
      obtain ⟨h1, h2⟩ := hW.refOK l b r hm
      refine ⟨by rw [h.refsL]; exact h1, fun hg => ?_⟩
      have hg' : s.arena.garbage r = false := by rw [← (h.arena.flags h1).1]; exact hg
      obtain ⟨h3, h4⟩ := h2 hg'
      have e := h.arena.lits r h1
      have hsz := h.arena.size r h1
      have h3sz := (hW.live r ⟨h1, hg'⟩).1
      unfold lit0 lit1 at *
      refine ⟨?_, by show b ∈ t.arena.litsL r; rw [e]; exact h4⟩
      have e0 := lit_eq_of_litsL_eq e (k := 0) (by rw [hsz]; omega)
      have e1 := lit_eq_of_litsL_eq e (k := 1) (by rw [hsz]; omega)
      rw [e0, e1]; exact h3
    · intro r hr
      have hr' := (h.liveRef r).mp hr
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hW.live r hr'
      have e := h.arena.lits r hr'.1
      have hsz := h.arena.size r hr'.1
      have hse := h.arena.searched r hr'.1
      have e0 := lit_eq_of_litsL_eq e (k := 0) (by rw [hsz]; omega)
      have e1 := lit_eq_of_litsL_eq e (k := 1) (by rw [hsz]; omega)
      have ec : t.clauseL r = s.clauseL r := h.clauseL r hr'.1
      have el0 : t.lit0 r = s.lit0 r := e0
      have el1 : t.lit1 r = s.lit1 r := e1
      refine ⟨by rw [hsz]; exact h1, by rw [ec]; exact h2, by rw [hse]; exact h3,
        by rw [hse, hsz]; exact h4, by rw [h.entries, el0]; exact h5, by rw [h.entries, el1]; exact h6,
        fun x hx => by rw [ec] at hx; unfold ValidLit; rw [h.vars]; exact h7 x hx⟩
    · intro a b hab
      rw [h.binWatched] at hab
      unfold ValidLit; rw [h.binWatched, h.vars]; exact hW.bin a b hab
    · rw [h.delayed]; exact hW.delayed
    · rw [h.watches, h.vars]; exact hW.watchesSize
    · rw [h.vars]; exact hW.varsBound
  have hreasons : ∀ l, t.IsTrue l → 0 < t.lvl l → t.ReasonAtA l := by
    intro l hl hlv
    rw [h.isTrue] at hl; rw [h.lvl] at hlv
    have := hs.reasons l hl hlv
    unfold ReasonAtA at *
    rw [h.reasonOf, h.binOf, h.ante, h.lvl]
    rcases this with e | hb | ⟨b1, b2, ⟨d, hd, hds⟩, b4, b6⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr ⟨b1, by rw [h.refsL]; exact b2,
        ⟨d, (h.inDB d).mpr hd, by rw [h.clauseL _ b2, h.isFalse]; exact hds⟩,
        fun x hx hne => b4 x (by rw [h.clauseL _ b2] at hx; exact hx) hne,
        tight_of_lvl (congrFun h.lvl) (fun x hx => by rw [h.clauseL _ b2]; exact hx) b6⟩)
  refine ⟨hcore, hlevel, hws, h.arena.layout hs.layout, hreasons, ?_, ?_, ?_,
    hs.binImp.of_eq h.isTrue h.lvl h.binOf h.reasonOf⟩
  · intro l hl hlv; rw [h.isTrue] at hl; rw [h.lvl] at hlv; exact hs.roots l hl hlv
  · have := hs.rsizes
    unfold ReasonSizes at *
    rw [h.vars, h.aReason, h.bitsSize, h.values, h.trailL,
      Asg.UFCount_eq h.trail h.aLevel h.unflushed]; exact this
  · intro c hc'; exact hs.db c ((h.inDB c).mp hc')

theorem AF0.staleOK (hs : StaleOK s) : StaleOK t := by
  refine hs.of_reasons (by funext l; rw [h.isTrue]) (by funext l; rw [h.lvl]) h.level (fun l _ _ hr => ?_)
  unfold ReasonAt at *
  rw [h.reasonOf, h.binOf, h.ante, h.lvl]
  rcases hr with e | hb | ⟨b1, b2, b3, b4, b6⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr ⟨b1, (h.liveRef _).mpr b2, by rw [h.clauseL _ b2.1]; exact b3,
      fun x hx hne => b4 x (by rw [h.clauseL _ b2.1] at hx; exact hx) hne,
      tight_of_lvl (congrFun h.lvl) (fun x hx => by rw [h.clauseL _ b2.1]; exact hx) b6⟩)

theorem AF0.antecedents : t.Antecedents = s.Antecedents := by
  funext l A
  unfold Antecedents
  rw [h.isTrue, h.lvl, h.binOf, h.reasonOf]
  apply propext
  constructor
  · rintro ⟨a1, a2, hb | ⟨b1, b2, b3, ⟨d, hd, hds⟩, b5⟩⟩
    · exact ⟨a1, a2, Or.inl hb⟩
    · have b3' : s.reasonOf l ∈ s.refsL := by rw [← h.refsL]; exact b3
      rw [h.clauseL _ b3', h.isFalse] at hds; rw [h.clauseL _ b3'] at b5
      exact ⟨a1, a2, Or.inr ⟨b1, b2, b3', ⟨d, (h.inDB d).mp hd, hds⟩, b5⟩⟩
  · rintro ⟨a1, a2, hb | ⟨b1, b2, b3, ⟨d, hd, hds⟩, b5⟩⟩
    · exact ⟨a1, a2, Or.inl hb⟩
    · exact ⟨a1, a2, Or.inr ⟨b1, b2, by rw [h.refsL]; exact b3,
        ⟨d, (h.inDB d).mpr hd, by rw [h.clauseL _ b3, h.isFalse]; exact hds⟩, by rw [h.clauseL _ b3]; exact b5⟩⟩

theorem AF0.derFalse {K : List Lit} {y : Lit} : t.DerFalse K y ↔ s.DerFalse K y := by
  constructor
  · intro hd
    induction hd with
    | inK hy => exact .inK hy
    | root hf h0 => exact .root (by rw [← h.isFalse]; exact hf) (by rw [← h.lvl]; exact h0)
    | reason hA _ ih => exact .reason (by rw [← h.antecedents]; exact hA) ih
  · intro hd
    induction hd with
    | inK hy => exact .inK hy
    | root hf h0 => exact .root (by rw [h.isFalse]; exact hf) (by rw [h.lvl]; exact h0)
    | reason hA _ ih => exact .reason (by rw [h.antecedents]; exact hA) ih

end

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

theorem AF0.irrMono {t s : Solver} (h : AF0 t s) : IrrMono s t := by
  apply IrrMono.of_large
  · intro r h1 h2
    refine ⟨(h.liveRef r).mpr h1, ?_, fun x hx => by rw [h.clauseL r h1.1] at hx; exact hx⟩
    rw [(h.arena.flags h1.1).2.1]; exact h2
  · intro a b hab; rw [h.binWatched]; exact hab
  · intro l ⟨h1, h2⟩; exact ⟨by rw [h.isTrue]; exact h1, by rw [h.lvl]; exact h2⟩

theorem AF0.liveSub {t s : Solver} (h : AF0 t s) : LiveSub s t := fun r hr =>
  ⟨(h.liveRef r).mp hr, (h.arena.flags ((h.liveRef r).mp hr).1).2.1⟩

theorem XInv0.of_af0 {t s : Solver} (h : AF0 t s) (hx : XInv0 s) : XInv0 t := by
  refine ⟨hx.li.mono (LKey.li h.li) h.liveSub, hx.fr.mono (LKey.fr h.li) h.liveSub (fun x hx => by rw [h.refsL]; exact hx),
    fun r hr => ?_, fun a b hab => hx.btaut a b (by rw [← h.binWatched]; exact hab)⟩
  · have hr' := (h.liveRef r).mp hr
    rw [h.clauseL r hr'.1]; exact hx.taut r hr'

theorem RClr.of_af {t s : Solver} (h : AF t s) (hx : RClr s) : RClr t :=
  hx.mono (fun r hr => ⟨(h.liveRef r).mp hr, h.rsn r ((h.liveRef r).mp hr).1⟩)

theorem XInv.of_af {t s : Solver} (h : AF t s) (hx : XInv s) : XInv t :=
  (hx.x0.of_af0 h.toAF0).x (hx.rclr.of_af h)

end Solver
end LeanKissat
