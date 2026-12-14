import LeanKissat.Proofs.VivifyOIn

/-!
# Root-level steps of vivification

Learning a unit or a binary clause backtracks to the root level, where the analyzed literals and the
deduced clause are still recorded. `SearchInvX` is the search invariant without the requirements on
the analysis bits and the clause; propagation at the root and learning units keep it.
-/

namespace LeanKissat
namespace Solver
open Arena

/-- The search invariant without the analysis bits and the clause. -/
structure SearchInvX (Φ : (Nat → Bool) → Prop) (s : Solver) : Prop where
  inv : SInv Φ s
  invS : ∀ c, s.InDB c → s.InvS c
  incons : s.inconsistent = true → ¬ ∃ β, Φ β
  watching : s.watching = true
  imp : ImportOK s
  marks : MarksClean s
  ll : LLOK s
  act : ActInv s
  x : XInv s
  levelsEmpty : s.levels.size = 0
  shrinkEmpty : s.shrinkable.size = 0
  cap : CapS s

theorem trail_empty_root {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) (hu : s.asg.unflushed = 0)
    (hl : s.level = 0) : s.trailL = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro l hm
  have h1 := trail_lvl_pos hs hu hm
  have h2 := hs.levelOK.trueLe l (hs.core.trailTrue l hm)
  rw [hl] at h2; simp at h2; omega

/-- A root-level vivification state is a search state up to the analysis. -/
theorem VB.toX {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : VB Φ s0 t) (hl : t.level = 0)
    (hp : t.propagate = t.trailL.length) (hm : MarksClean t) : SearchInvX Φ t := by
  have ht := trail_empty_root h.inv h.unfl hl
  refine ⟨h.inv, fun c hc => ?_, fun e => by rw [h.incons] at e; simp at e, h.watching, h.imp, hm, h.ll, h.act, h.x, h.levelsEmpty, h.shrinkEmpty, h.cap⟩
  unfold InvS; rw [hp, ht]; exact h.r0 c hc

/-- A propagated and flushed root-level search state continuing `s0` is a vivification state. -/
theorem VB.ofX {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : SearchInvX Φ t) (hl : t.level = 0)
    (hp : t.propagate = t.trailL.length) (hu : t.asg.unflushed = 0) (hi : t.inconsistent = false)
    (hc : Cont Φ s0 Φ t) : VB Φ s0 t := by
  have hs := h.inv
  have ht := trail_empty_root hs hu hl
  have hlv : ∀ l, t.IsTrue l → t.lvl l = 0 := by
    intro l hl'; have := hs.levelOK.trueLe l hl'; rw [hl] at this; simp at this; omega
  refine ⟨hs, fun c hc' => ?_, hu, fun p l hp' => ?_, fun j hj1 hj2 => ?_, fun l hl1 hl0 _ _ => ?_,
    fun l hl1 hl0 _ => ?_, h.watching, hi, h.imp, h.ll, h.act, hc, h.x, h.levelsEmpty, h.shrinkEmpty, h.cap⟩
  · have := h.invS c hc'; unfold InvS at this; rw [hp, ht] at this; exact this
  · rw [ht] at hp'; simp at hp'
  · rw [hl] at hj2; simp at hj2; omega
  · rw [hlv l hl1] at hl0; omega
  · rw [hlv l hl1] at hl0; omega

theorem probingPropagate_analyzed {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s)
    (hinv : ∀ c, s.InDB c → s.InvS c) : (s.probingPropagateG none true).1.analyzed = s.analyzed := by
  have L := searchPropagateLoop_spec (Φ := Φ) s.vars.toNat { s with ticks := 0 } s.propagate
    (Same.sinv (t := { s with ticks := 0 }) (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hs) rfl
    (Nat.le_refl _) hs.levelOK.propLe hinv
  unfold probingPropagateG
  dsimp only
  rw [propagateTrailLoopG_none]
  generalize searchPropagateLoopG s.vars.toNat { s with ticks := 0 } s.propagate = R at L ⊢
  obtain ⟨t, c, i⟩ := R
  obtain ⟨-, hfr, -⟩ := L
  dsimp only
  have : ∀ (x : Solver) (f : Bool), (x.updateConflictsAndTrail c f false).analyzed = x.analyzed := by
    intro x f; unfold updateConflictsAndTrail; cases c <;> dsimp only <;> repeat' split
    all_goals rfl
  rw [this]; exact hfr.analyzed

/-- Probing propagation at the root level. -/
theorem probingPropRootX {Φ : (Nat → Bool) → Prop} {s : Solver} (hS : SearchInvX Φ s) (hl : s.level = 0) :
    IMono s (s.probingPropagateG none true).1 ∧ (s.probingPropagateG none true).1.level = 0 ∧
    ((s.probingPropagateG none true).2 = none → SearchInvX Φ (s.probingPropagateG none true).1 ∧
      (s.probingPropagateG none true).1.propagate = (s.probingPropagateG none true).1.trailL.length ∧
      (s.probingPropagateG none true).1.asg.unflushed = 0 ∧
      (s.probingPropagateG none true).1.inconsistent = s.inconsistent) ∧
    ((s.probingPropagateG none true).2 ≠ none → (s.probingPropagateG none true).1.inconsistent = true ∧ ¬ ∃ β, Φ β) ∧
    (s.probingPropagateG none true).1.clause = s.clause ∧ BitsShrink (s.probingPropagateG none true).1.asg s.asg ∧
    (s.probingPropagateG none true).1.notPorted = s.notPorted ∧
    (s.probingPropagateG none true).1.analyzed = s.analyzed ∧
    (s.probingPropagateG none true).1.refsL = s.refsL ∧
    (∀ r, (s.probingPropagateG none true).1.LiveRef r ↔ s.LiveRef r) := by
  obtain ⟨e1, e2, _, _⟩ := probingPropagate_sf s
  have sp := searchPropagate_spec hS.inv hS.invS
  have hib := searchPropagate_importBits hS.inv hS.invS
  have hex := searchPropagate_exportMap hS.inv hS.invS
  have hxt := searchPropagate_extend hS.inv hS.invS
  obtain ⟨hx1, hx2, hx3⟩ := searchPropagate_ext4 hS.inv hS.invS
  obtain ⟨q1, q2, _, q4, q5, q6⟩ := searchPropagate_side hS.inv hS.invS
  obtain ⟨_, _, nf3, nf4, nf5, nf6⟩ := searchPropagate_nf hS.inv hS.invS
  have hana := probingPropagate_analyzed hS.inv hS.invS
  have hlvs := searchPropagate_levels hS.inv hS.invS
  have hshv := searchPropagate_shrinkable hS.inv hS.invS
  have hsz := searchPropagate_sz hS.inv hS.invS
  have hnpP := probingPropagate_np s
  have hunf : (s.probingPropagateG none true).2 = none → (s.probingPropagateG none true).1.level = 0 →
      (s.probingPropagateG none true).1.asg.unflushed = 0 := probingPropagate_unflushed s none
  have hlev : (s.probingPropagateG none true).1.level = 0 := by rw [e2.same.level, sp.level, hl]
  generalize hR : s.searchPropagateG = R at sp hib hex hxt hx1 hx2 hx3 q1 q2 q4 q5 q6 nf3 nf4 nf5 nf6 e1 e2 hlvs hshv hsz
  obtain ⟨t, res⟩ := R
  dsimp only at sp hib hex hxt hx1 hx2 hx3 q1 q2 q4 q5 q6 nf3 nf4 nf5 nf6 e1 e2 hlvs hshv hsz
  have himp : ImportOK t := hS.imp.congr sp.importLit hib sp.vars hex (h9 := sp.options)
  have hmk : MarksClean t := hS.marks.congr nf4 sp.vars
  have hll : LLOK t := hS.ll.congr nf5 nf6
  have hact : ActInv t := hS.act.of_step sp.act sp.vars sp.db hxt sp.importLit hib
  have hm : IMono s t := ⟨sp.db.irrMono, ⟨sp.importLit, hib, hxt⟩⟩
  have hsf := e2
  generalize (s.probingPropagateG none true) = P at e1 hsf hlev hana hnpP hunf ⊢
  obtain ⟨u, c⟩ := P
  dsimp only at e1 hsf hlev hana hnpP hunf ⊢
  refine ⟨hm.trans hsf.imono, hlev, fun hn => ?_, fun hn => ?_, by rw [hsf.clause, q1],
    by rw [hsf.same.asg]; exact q4, ?_, ?_, ?_, fun r => (liveRef_congr hsf.same.arena r).trans (sp.db.live r)⟩
  · rw [e1] at hn
    obtain ⟨n1, n2⟩ := sp.none hn
    have hX : SearchInvX Φ t := ⟨sp.inv, n2, fun e => hS.incons (by rw [← q5 hn]; exact e),
      by rw [q2]; exact hS.watching, himp, hmk, hll, hact,
      hS.x.of_dbrel sp.db (by have := searchPropagate_li s; rw [hR] at this; exact this),
      by rw [hlvs]; exact hS.levelsEmpty, by rw [hshv]; exact hS.shrinkEmpty, hS.cap.mono hsz sp.vars⟩
    refine ⟨⟨hsf.same.sinv hX.inv, fun c hc => ?_, fun e => hX.incons (by rw [← Flg.inconsistent hsf.flg]; exact e),
      by rw [Flg.watching hsf.flg]; exact hX.watching, hX.imp.flg hsf.flg, hX.marks.congr hsf.marks hsf.same.vars,
      hX.ll.congr hsf.ll (by unfold refsL; rw [hsf.same.arena]),
      hX.act.of_dec hsf.act hsf.same.asg hsf.same.vars hsf.same.inDB hsf.dec hsf.fx hsf.ukey,
      hX.x.congr hsf.same.arena hsf.same.watches hsf.li, by rw [hsf.same.levels]; exact hX.levelsEmpty, by rw [hsf.same.shrinkable]; exact hX.shrinkEmpty,
      hX.cap.mono hsf.sz hsf.same.vars⟩,
      by rw [hsf.same.propagate, n1]; simp [trailL, hsf.same.asg],
      hunf (by rw [e1]; exact hn) hlev, by rw [Flg.inconsistent hsf.flg, q5 hn]⟩
    · unfold InvS; rw [hsf.same.invSAt, hsf.same.propagate]; exact n2 c ((hsf.same.inDB c).mp hc)
  · obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.mp hn
    rw [e1] at hc'
    obtain ⟨g1, _, _, _, g5, _⟩ := sp.some c' hc'
    have hi : u.inconsistent = true := by rw [Flg.inconsistent hsf.flg]; exact g5 (by rw [sp.level, hl])
    refine ⟨hi, fun e => ?_⟩
    rcases q6 (by rw [← Flg.inconsistent hsf.flg]; exact hi) with h' | h'
    · exact hS.incons h' e
    · exact root_conflict_unsat sp.inv g1 h' e
  · exact hnpP
  · exact hana
  · unfold refsL at *; rw [hsf.same.arena]; exact nf6

/-- `kissat_learned_unit` of an implied unassigned literal at the root. -/
theorem learnedUnitX {Φ : (Nat → Bool) → Prop} {s : Solver} (hS : SearchInvX Φ s) {x : Lit} (hx : s.ValidLit x)
    (hun : ¬ s.IsTrue x ∧ ¬ s.IsFalse x) (hnv : nvF s.flags s.asg (IDX x).toNat = false) (hi : Implied Φ [x]) :
    SearchInvX Φ (s.learnedUnit x) ∧ IMono s (s.learnedUnit x) ∧ anaSide (s.learnedUnit x) = anaSide s ∧
    BitsShrink (s.learnedUnit x).asg s.asg ∧ (s.learnedUnit x).level = s.level ∧
    (s.learnedUnit x).refsL = s.refsL ∧ (s.learnedUnit x).IsTrue x ∧ (s.learnedUnit x).lvl x = 0 := by
  have hc := hS.inv.core
  show SearchInvX Φ (s.assign s.probing 0 false x UNIT_REASON) ∧ IMono s (s.assign s.probing 0 false x UNIT_REASON) ∧
    anaSide (s.assign s.probing 0 false x UNIT_REASON) = anaSide s ∧
    BitsShrink (s.assign s.probing 0 false x UNIT_REASON).asg s.asg ∧
    (s.assign s.probing 0 false x UNIT_REASON).level = s.level ∧
    (s.assign s.probing 0 false x UNIT_REASON).refsL = s.refsL ∧
    (s.assign s.probing 0 false x UNIT_REASON).IsTrue x ∧ (s.assign s.probing 0 false x UNIT_REASON).lvl x = 0
  obtain ⟨a1, a2, a3, a4⟩ := assign_sinv hS.inv (probing := s.probing) (k := 0) (bb := false) (rr := UNIT_REASON)
    (hnd := fun h0 => absurd rfl h0)
    hx hun (by simp) (fun h0 => absurd rfl h0) (fun _ => hi)
  have hana := assign_anaSide s s.probing 0 false x UNIT_REASON
  have hflg : Flg (s.assign s.probing 0 false x UNIT_REASON) = Flg s := flg_of_anaSide hana
  have hasg : (s.assign s.probing 0 false x UNIT_REASON).asg = s.asg.assign s.probing 0 false x UNIT_REASON :=
    assign_asg_eq _ _ _ _ _ _
  have hwa : (s.withAssign s.probing 0 false x UNIT_REASON).IsTrue x ∧
      (s.withAssign s.probing 0 false x UNIT_REASON).lvl x = 0 := by
    refine ⟨(assign_isTrue hc.sizes hx x).mpr (Or.inl rfl), ?_⟩
    rw [assign_lvl hc.sizes hx]; simp
  refine ⟨⟨a1, fun c hc' => ?_, fun e => hS.incons (by rw [← Flg.inconsistent hflg]; exact e),
    by rw [Flg.watching hflg]; exact hS.watching,
    hS.imp.flg hflg, hS.marks.congr (assign_marks _ _ _ _ _ _) (Flg.vars hflg),
    hS.ll.congr (assign_lastLearned _ _ _ _ _ _) (by unfold refsL; rw [assign_arena]),
    hS.act.assign hc hx hun hnv _ _ _ _,
    hS.x.congr (assign_arena _ _ _ _ _ _) (assign_watches _ _ _ _ _ _) (assign_lkey _ _ _ _ _ _),
    by rw [anaSide_levels hana]; exact hS.levelsEmpty, by rw [anaSide_shrinkable hana]; exact hS.shrinkEmpty,
    hS.cap.mono (assign_sz _ _ _ _ _ _) (Flg.vars hflg)⟩,
    ⟨assign_irrMono hc hx hun, IMap.of_flg hflg⟩, hana,
    by rw [hasg]; exact assign_bitsShrink _ _ _ _ _ _, a3.level, by unfold refsL; rw [assign_arena],
    by unfold IsTrue; rw [a3.asg]; exact hwa.1, by unfold lvl; rw [a3.asg]; exact hwa.2⟩
  have hc'' : s.InDB c := (inDB_congr (assign_watches _ _ _ _ _ _) (assign_arena _ _ _ _ _ _) c).mp hc'
  unfold InvS; rw [a4]; exact a2 _ c hS.inv.levelOK.propLe (hS.invS c hc'')

/-- Marking a clause garbage at the root level. -/
theorem SearchInvX.garbage {Φ : (Nat → Bool) → Prop} {t : Solver} (h : SearchInvX Φ t) (hl0 : t.level = 0)
    {cand : Ref} (hc : t.LiveRef cand) :
    SearchInvX Φ (t.markClauseAsGarbage cand) ∧ GFacts t (t.markClauseAsGarbage cand) cand := by
  have hs := h.inv
  have G := garbage_facts hs.layout hc.1
  refine ⟨?_, G⟩
  have hz := markClauseAsGarbage_sz t cand
  generalize t.markClauseAsGarbage cand = u at G hz ⊢
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, _, _, _, _⟩ := lf_fields G.lf
  obtain ⟨hsu, hInDB⟩ := hs.arena_sub f1 G.watches f6 f12 f3 f4 f5 (lf_frameDecision G.lf) (lf_frameUsed G.lf)
    (lf_levels G.lf) G.layout G.refs G.arena
    (fun r hr => ((G.live r).mp hr).1) (fun l hl hl1 _ _ => by
      have := hs.levelOK.trueLe l hl; rw [hl0] at this; simp at this; omega)
  refine ⟨hsu, fun c hc' => ?_, fun e => h.incons (by rw [← Flg.inconsistent G.flg]; exact e),
    by rw [Flg.watching G.flg]; exact h.watching, h.imp.flg G.flg, h.marks.congr f7 f12, h.ll.congr f8 G.refs,
    h.act.of_db G.act f1 f12 f9 f10 f11 G.fx (lfTuple_ukey G.lf) (fun c hc' => Or.inl (hInDB c hc')),
    h.x.of_new (lfTuple_li G.lf) (fun r hr => ⟨((G.live r).mp hr).1, G.red r ((G.live r).mp hr).1.1⟩)
      (fun x hx => by rw [G.refs]; exact hx) (fun c hc => Or.inl (hInDB c hc)) G.rsn, by rw [lf_levels G.lf]; exact h.levelsEmpty, by rw [lf_shrinkable G.lf]; exact h.shrinkEmpty,
    h.cap.mono hz f12⟩
  unfold InvS; rw [invSAt_congr f1 f4, f5]; exact h.invS c (hInDB c hc')

/-! ### Adding a binary clause -/

theorem VB.of_quiet {Φ : (Nat → Bool) → Prop} {s0 t u : Solver} (h : VB Φ s0 t) (hq : Quiet u t)
    (hz : SzMono u t) : VB Φ s0 u :=
  h.of_same ⟨hq.same, flg_of_anaSide hq.ana, hq.ll, hq.act, hq.hq.2.2.2,
    DecStep.of_eq hq.hq.1 hq.hq.2.1 hq.hq.2.2.1, hq.units, anaSide_li hq.ana, hz⟩

/-- Adding a binary clause implied by the formula whose literals are not false at the root. -/
theorem VB.addBin {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : VB Φ s0 t) {a b : Lit}
    (ha : t.ValidLit a) (hb : t.ValidLit b) (hab : a ≠ b) (himp : Implied Φ [a, b])
    (hna : ¬ (t.IsFalse a ∧ t.lvl a = 0)) (hnb : ¬ (t.IsFalse b ∧ t.lvl b = 0))
    (hda : ∃ c, t.InDB c ∧ a ∈ c) (hdb : ∃ c, t.InDB c ∧ b ∈ c) (hnt : b ≠ NOT a) :
    VB Φ s0 (t.newBinaryClauseAux false true a b) ∧
    (∀ x y, (t.newBinaryClauseAux false true a b).BinWatched x y ↔ t.BinWatched x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧
    Quiet (t.newBinaryClauseAux false true a b) (t.watchBinary a b) := by
  have hs := h.inv
  have hq := newBinary_quiet t false a b
  obtain ⟨W1, W2, W3, W4⟩ := watchBinary_ws hs.ws ha hb hab
  have hzu := watchBinary_sz t a b
  have hzq : SzMono (t.newBinaryClauseAux false true a b) (t.watchBinary a b) :=
    (newBinaryClauseAux_szA t false true a b).trans
      (SzMono.of_eq rfl rfl rfl rfl rfl (by simp [watchBinary, watchOther, modifyWatches]) rfl rfl rfl rfl rfl)
  -- the state with the binary watched
  generalize hu : t.watchBinary a b = u at W1 W2 W3 W4 hq hzu hzq
  have eu : u.asg = t.asg ∧ u.arena = t.arena ∧ anaSide u = anaSide t ∧ u.level = t.level ∧ u.frameTrail = t.frameTrail ∧
      u.propagate = t.propagate ∧ u.delayed = t.delayed ∧ u.vars = t.vars ∧ u.frameDecision = t.frameDecision ∧
      u.lastLearned = t.lastLearned ∧ u.flags = t.flags ∧ u.queue = t.queue ∧ u.scores = t.scores ∧
      u.stable = t.stable ∧ u.units = t.units := by
    rw [← hu]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := eu
  have eT : u.IsTrue = t.IsTrue := by funext l; simp [IsTrue, e1]
  have eF : u.IsFalse = t.IsFalse := by funext l; simp [IsFalse, e1]
  have eL : u.lvl = t.lvl := by funext l; simp [lvl, e1]
  have eTr : u.trailL = t.trailL := by simp [trailL, e1]
  have eP : u.pushLevel = t.pushLevel := by funext p; simp [pushLevel, framesL, e5]
  have eB : u.binOf = t.binOf := by funext l; simp [binOf, isBinaryReason, abit, abits, e1]
  have eR : u.reasonOf = t.reasonOf := by funext l; simp [reasonOf, reasonIdx, e1]
  have eLive : ∀ r, u.LiveRef r ↔ t.LiveRef r := by intro r; unfold LiveRef refsL; rw [e2]
  have eCl : ∀ r, u.clauseL r = t.clauseL r := by intro r; unfold clauseL; rw [e2]
  have hInDB : ∀ c, u.InDB c → t.InDB c ∨ c = [a, b] ∨ c = [b, a] := by
    intro c hc
    rcases (inDB_iff _ _).mp hc with ⟨r, hr, rfl⟩ | ⟨x, y, hxy, rfl⟩
    · exact Or.inl ((inDB_iff _ _).mpr (Or.inl ⟨r, (eLive r).mp hr, by rw [← clauseL_eq_litsL, eCl]; rfl⟩))
    · rcases (W2 x y).mp hxy with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ((inDB_iff _ _).mpr (Or.inr ⟨x, y, h1, rfl⟩))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hRu : u.ReasonOK := by
    intro l hl hl0
    rw [eT] at hl; rw [eL] at hl0
    unfold ReasonAt; rw [eR, eB]
    rcases hs.reasons l hl hl0 with e | ⟨b1, b3, b5⟩ | ⟨b1, b2, b3, b4, b6⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl ⟨b1, (ante_congr e1).mpr b3, by rw [eL]; exact b5.1, by rw [eL]; exact b5.2⟩)
    · refine Or.inr (Or.inr ⟨b1, (eLive _).mpr b2, by rw [eCl]; exact b3, fun x hx hxl => ?_,
        tight_of_lvl (fun x => by rw [eL]) (fun x hx => by rw [eCl]; exact hx) b6⟩)
      rw [eCl] at hx; exact (ante_congr e1).mpr (b4 x hx hxl)
  have hsu : SInv Φ u := by
    refine ⟨core_congr e1 e8 hs.core, levelOK_congr e1 e4 e5 e6 hs.levelOK e9 (by rw [← hu]; rfl) (anaSide_levels e3), W1, by rw [e2]; exact hs.layout, hRu,
      rootImplied_transfer e1 hs.roots, ?_, fun c hc => ?_, hs.binImp.congr e1⟩
    · have := hs.rsizes; unfold ReasonSizes at *; rw [e8, e1, eTr]; exact this
    · rcases hInDB c hc with h1 | rfl | rfl
      · exact hs.db c h1
      · exact himp
      · exact himp.perm (fun x hx => by simp at hx ⊢; rcases hx with rfl | rfl <;> simp)
  have hxu : XInv u := h.x.of_new (anaSide_li e3) (LiveSub.of_arena e2)
    (fun x hx => by unfold refsL at *; rw [e2]; exact hx) (fun c hc => by
      rcases hInDB c hc with h1 | rfl | rfl
      · exact Or.inl h1
      · exact Or.inr (NoTaut.pair hnt)
      · exact Or.inr (NoTaut.pair (fun e => hnt (by rw [e, NOT_NOT])))) (rsn_of_arena e2)
  have hVu : VB Φ s0 u := by
    refine ⟨hsu, fun c hc => ?_, by rw [e1]; exact h.unfl, fun q l hq' => ?_, fun j hj1 hj2 => ?_,
      fun l hl hl0 hb' hr => ?_, fun l hl hl0 hb' => ?_, by rw [Flg.watching (flg_of_anaSide e3)]; exact h.watching,
      by rw [Flg.inconsistent (flg_of_anaSide e3)]; exact h.incons, h.imp.flg (flg_of_anaSide e3),
      h.ll.congr e10 (by unfold refsL; rw [e2]), ?_, h.cont.trans ⟨id, ?_⟩, hxu,
      by rw [anaSide_levels e3]; exact h.levelsEmpty, by rw [anaSide_shrinkable e3]; exact h.shrinkEmpty,
      h.cap.mono hzu e8⟩
    · rcases hInDB c hc with h1 | rfl | rfl
      · rw [invSAt_congr e1 e5]; exact h.r0 c h1
      · refine ⟨fun w0 w1 rest he k0 k1 h0 h1 => ?_, fun x y rest he k hy hyl => ?_,
          fun _ _ _ _ he => by simp at he⟩
        · simp at he; obtain ⟨rfl, rfl, -⟩ := he
          rcases h0.2 with ⟨p, _, hp, _⟩ | ⟨_, hl, _⟩
          · omega
          · exact absurd ⟨(congrFun eF a ▸ h0.1 : t.IsFalse a), by rw [← eL]; exact hl⟩ hna
        · simp at he; obtain ⟨rfl, rfl, -⟩ := he
          rcases hy.2 with ⟨p, _, hp, _⟩ | ⟨_, hl, _⟩
          · omega
          · exact absurd ⟨(congrFun eF b ▸ hy.1 : t.IsFalse b), by rw [← eL]; exact hl⟩ hnb
      · refine ⟨fun w0 w1 rest he k0 k1 h0 h1 => ?_, fun x y rest he k hy hyl => ?_,
          fun _ _ _ _ he => by simp at he⟩
        · simp at he; obtain ⟨rfl, rfl, -⟩ := he
          rcases h0.2 with ⟨p, _, hp, _⟩ | ⟨_, hl, _⟩
          · omega
          · exact absurd ⟨(congrFun eF b ▸ h0.1 : t.IsFalse b), by rw [← eL]; exact hl⟩ hnb
        · simp at he; obtain ⟨rfl, rfl, -⟩ := he
          rcases hy.2 with ⟨p, _, hp, _⟩ | ⟨_, hl, _⟩
          · omega
          · exact absurd ⟨(congrFun eF a ▸ hy.1 : t.IsFalse a), by rw [← eL]; exact hl⟩ hna
    · rw [eTr] at hq'; rw [eL, eP]; exact h.ord q l hq'
    · rw [e4] at hj2; rw [e9, eT, eL]; exact h.fd j hj1 hj2
    · rw [eT] at hl; rw [eL] at hl0 ⊢; rw [eB] at hb'; rw [eR] at hr; rw [e9]; exact h.dr l hl hl0 hb' hr
    · rw [eT] at hl; rw [eL] at hl0; rw [eB] at hb'; rw [eR]
      exact (h.bok l hl hl0 hb').mono (fun x y hxy => (W2 x y).mpr (Or.inl hxy))
    · refine h.act.of_mem (by rw [e11]) e1 e8 e12 e13 e14 (by rw [e11]) (unitsKey_eq e15
        (Flg.importLit (flg_of_anaSide e3)) (Flg.importBits (flg_of_anaSide e3)) (Flg.exportMap (flg_of_anaSide e3))
        (Flg.extend (flg_of_anaSide e3)))
        (fun c hc x hx => ?_)
      rcases hInDB c hc with h1 | rfl | rfl
      · exact Or.inl ⟨c, h1, hx⟩
      · simp at hx; rcases hx with rfl | rfl
        · exact Or.inl hda
        · exact Or.inl hdb
      · simp at hx; rcases hx with rfl | rfl
        · exact Or.inl hdb
        · exact Or.inl hda
    · refine IMono.cov ⟨IrrMono.mk' (fun d hd => Or.inr ⟨d, ?_, fun x hx => hx⟩) (fun l hl => ?_),
        IMap.of_flg (flg_of_anaSide e3)⟩ hsu.core
      · rcases hd with ⟨r, hr, hrr, rfl⟩ | ⟨x, y, hxy, rfl⟩
        · exact Or.inl ⟨r, (eLive r).mpr hr, by rw [e2]; exact hrr, (eCl r).symm⟩
        · exact Or.inr ⟨x, y, (W2 x y).mpr (Or.inl hxy), rfl⟩
      · unfold RootTrue IsTrue lvl at *; rw [e1]; exact hl
  refine ⟨hVu.of_quiet hq hzq, fun x y => ?_, hq⟩
  have : (t.newBinaryClauseAux false true a b).BinWatched x y ↔ u.BinWatched x y := by
    unfold BinWatched entries watchesOf; rw [hq.same.watches]
  rw [this]; exact W2 x y

end Solver
end LeanKissat
