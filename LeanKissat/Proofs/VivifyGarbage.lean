import LeanKissat.Proofs.VivifyAssume

/-!
# Database changes of vivification above the root level

`VB.arena_sub`: a change of the arena (header bits only) that keeps the assignment, the watches
and the literals of all clauses, makes no reason clause garbage and keeps the coverage relation
keeps `VB`. It covers marking the candidate as garbage, the promotion of a subsuming clause and
the glue updates.
-/

namespace LeanKissat
namespace Solver
open Arena

/-- The base invariant after a change of arena header bits. -/
theorem SInv.arena_sub {Φ : (Nat → Bool) → Prop} {t u : Solver} (hs : SInv Φ t)
    (ha : u.asg = t.asg) (hw : u.watches = t.watches) (hd : u.delayed = t.delayed) (hv : u.vars = t.vars)
    (hl : u.level = t.level) (hft : u.frameTrail = t.frameTrail) (hp : u.propagate = t.propagate)
    (hfd : u.frameDecision = t.frameDecision) (hfu : u.frameUsed = t.frameUsed) (hlvs : u.levels = t.levels)
    (hlay : u.arena.Layout) (hrefs : u.refsL = t.refsL)
    (hcl : ∀ r ∈ t.refsL, u.arena.size r = t.arena.size r ∧ u.arena.litsL r = t.arena.litsL r ∧
      u.arena.searched r = t.arena.searched r)
    (hlive : ∀ r, u.LiveRef r → t.LiveRef r)
    (hreason : ∀ l, t.IsTrue l → 0 < t.lvl l → t.binOf l = false → t.reasonOf l ≠ DECISION_REASON →
      u.LiveRef (t.reasonOf l))
    : SInv Φ u ∧ (∀ c, u.InDB c → t.InDB c) := by
  have hW := hs.ws
  have eT : u.IsTrue = t.IsTrue := by funext l; simp [IsTrue, ha]
  have eF : u.IsFalse = t.IsFalse := by funext l; simp [IsFalse, ha]
  have eL : u.lvl = t.lvl := by funext l; simp [lvl, ha]
  have eTr : u.trailL = t.trailL := by simp [trailL, ha]
  have eP : u.pushLevel = t.pushLevel := by funext p; simp [pushLevel, framesL, hft]
  have eB : u.binOf = t.binOf := by funext l; simp [binOf, isBinaryReason, abit, abits, ha]
  have eR : u.reasonOf = t.reasonOf := by funext l; simp [reasonOf, reasonIdx, ha]
  have hent : ∀ l, u.entries l = t.entries l := by intro l; unfold Solver.entries watchesOf; rw [hw]
  have hbin : ∀ a b, u.BinWatched a b ↔ t.BinWatched a b := by intro a b; unfold BinWatched; rw [hent]
  have eBW : u.BinWatched = t.BinWatched := by funext a b; exact propext (hbin a b)
  have hclL : ∀ r ∈ t.refsL, u.clauseL r = t.clauseL r := fun r hr => (hcl r hr).2.1
  have eA : ∀ l x, u.Ante l x ↔ t.Ante l x := fun l x => ante_congr ha
  have hInDB : ∀ c, u.InDB c → t.InDB c := by
    intro c hc
    rcases (inDB_iff _ _).mp hc with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact (inDB_iff _ _).mpr (Or.inl ⟨r, hlive r hr, hclL r (hlive r hr).1⟩)
    · exact (inDB_iff _ _).mpr (Or.inr ⟨a, b, (hbin a b).mp hab, rfl⟩)
  have hWu : u.WatchStruct := by
    refine ⟨fun l => by unfold watchesOf; rw [hw]; exact hW.words l, fun l b r he => ?_, fun r hr => ?_,
      fun a b hab => ?_, by rw [hd]; exact hW.delayed, by rw [hw, hv]; exact hW.watchesSize,
      by rw [hv]; exact hW.varsBound, fun a b => by rw [hent, hent]; exact hW.binCnt a b,
      fun l hl => by rw [hent]; rw [hv] at hl; exact hW.high l hl⟩
    · rw [hent] at he
      obtain ⟨g1, g2⟩ := hW.refOK l b r he
      refine ⟨by rw [hrefs]; exact g1, fun hg => ?_⟩
      obtain ⟨ht1, ht2⟩ := hlive r ⟨by rw [hrefs]; exact g1, hg⟩
      obtain ⟨g3, g4⟩ := g2 ht2
      have h3 := (hW.live r ⟨g1, ht2⟩).1
      have e0 : u.lit0 r = t.lit0 r := lit_eq_of_clauseL (hclL r g1) (by omega)
      have e1 : u.lit1 r = t.lit1 r := lit_eq_of_clauseL (hclL r g1) (by omega)
      exact ⟨by rw [e0, e1]; exact g3, by rw [hclL r g1]; exact g4⟩
    · have hrs := hlive r hr
      obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hW.live r hrs
      obtain ⟨z1, _, z3⟩ := hcl r hrs.1
      have e0 : u.lit0 r = t.lit0 r := lit_eq_of_clauseL (hclL r hrs.1) (by omega)
      have e1 : u.lit1 r = t.lit1 r := lit_eq_of_clauseL (hclL r hrs.1) (by omega)
      refine ⟨by rw [z1]; exact f1, by rw [hclL r hrs.1]; exact f2, by rw [z3]; exact f3, by rw [z3, z1]; exact f4,
        by rw [e0, hent]; exact f5, by rw [e1, hent]; exact f6, fun x hx => ?_⟩
      rw [hclL r hrs.1] at hx
      have := f7 x hx; unfold ValidLit at *; rw [hv]; exact this
    · obtain ⟨k1, k2, k3, k4⟩ := hW.bin a b ((hbin a b).mp hab)
      exact ⟨(hbin b a).mpr k1, by unfold ValidLit at *; rw [hv]; exact k2,
        by unfold ValidLit at *; rw [hv]; exact k3, k4⟩
  have hRu : u.ReasonOK := by
    intro l hl hl0
    rw [eT] at hl; rw [eL] at hl0
    unfold ReasonAt
    rw [eR, eB]
    rcases hs.reasons l hl hl0 with e1 | ⟨b1, b3, b5⟩ | ⟨b1, b2, b3, b4, b6⟩
    · exact Or.inl e1
    · exact Or.inr (Or.inl ⟨b1, (eA _ _).mpr b3, by rw [eL]; exact b5.1, by rw [eL]; exact b5.2⟩)
    · have hnd : t.reasonOf l ≠ DECISION_REASON := ref_ne_decision hs b2.1
      refine Or.inr (Or.inr ⟨b1, hreason l hl hl0 b1 hnd, by rw [hclL _ b2.1]; exact b3, fun x hx hxl => ?_,
        tight_of_lvl (fun x => by rw [eL]) (fun x hx => by rw [hclL _ b2.1]; exact hx) b6⟩)
      rw [hclL _ b2.1] at hx
      exact (eA _ _).mpr (b4 x hx hxl)
  have hsu : SInv Φ u := by
    refine ⟨core_congr ha hv hs.core, levelOK_congr ha hl hft hp hs.levelOK hfd hfu hlvs, hWu, hlay, hRu,
      rootImplied_transfer ha hs.roots, ?_, fun c hc => hs.db c (hInDB c hc), hs.binImp.congr ha⟩
    have := hs.rsizes
    unfold ReasonSizes at *; rw [hv, ha, eTr]; exact this
  exact ⟨hsu, hInDB⟩

/-- The invariant after a change of arena header bits. -/
theorem VB.arena_sub {Φ : (Nat → Bool) → Prop} {s0 t u : Solver} (h : VB Φ s0 t)
    (ha : u.asg = t.asg) (hw : u.watches = t.watches) (hd : u.delayed = t.delayed) (hv : u.vars = t.vars)
    (hl : u.level = t.level) (hft : u.frameTrail = t.frameTrail) (hp : u.propagate = t.propagate)
    (hfd : u.frameDecision = t.frameDecision) (hfu : u.frameUsed = t.frameUsed) (hlvs : u.levels = t.levels)
    (hshv : u.shrinkable = t.shrinkable) (hf : Flg u = Flg t)
    (hlay : u.arena.Layout) (hrefs : u.refsL = t.refsL)
    (hcl : ∀ r ∈ t.refsL, u.arena.size r = t.arena.size r ∧ u.arena.litsL r = t.arena.litsL r ∧
      u.arena.searched r = t.arena.searched r)
    (hlive : ∀ r, u.LiveRef r → t.LiveRef r)
    (hreason : ∀ l, t.IsTrue l → 0 < t.lvl l → t.binOf l = false → t.reasonOf l ≠ DECISION_REASON →
      u.LiveRef (t.reasonOf l))
    (hact : ActInv u) (hll : u.lastLearned = t.lastLearned) (hcov : Cont Φ t Φ u) (hx : XInv u) (hz : SzMono u t) :
    VB Φ s0 u := by
  have hs := h.inv
  obtain ⟨hsu, hInDB⟩ := hs.arena_sub ha hw hd hv hl hft hp hfd hfu hlvs hlay hrefs hcl hlive hreason
  have eT : u.IsTrue = t.IsTrue := by funext l; simp [IsTrue, ha]
  have eL : u.lvl = t.lvl := by funext l; simp [lvl, ha]
  have eTr : u.trailL = t.trailL := by simp [trailL, ha]
  have eP : u.pushLevel = t.pushLevel := by funext p; simp [pushLevel, framesL, hft]
  have eB : u.binOf = t.binOf := by funext l; simp [binOf, isBinaryReason, abit, abits, ha]
  have eR : u.reasonOf = t.reasonOf := by funext l; simp [reasonOf, reasonIdx, ha]
  have hent : ∀ l, u.entries l = t.entries l := by intro l; unfold Solver.entries watchesOf; rw [hw]
  have eBW : u.BinWatched = t.BinWatched := by funext a b; unfold BinWatched; rw [hent]
  refine ⟨hsu, fun c hc => ?_, by rw [ha]; exact h.unfl, fun q l hq => ?_, fun j hj1 hj2 => ?_,
    fun l hl hl0 hb hr => ?_, fun l hl hl0 hb => ?_, by rw [Flg.watching hf]; exact h.watching,
    by rw [Flg.inconsistent hf]; exact h.incons, h.imp.flg hf, h.ll.congr hll hrefs, hact, h.cont.trans hcov, hx,
    by rw [hlvs]; exact h.levelsEmpty, by rw [hshv]; exact h.shrinkEmpty, h.cap.mono hz hv⟩
  · rw [invSAt_congr ha hft]; exact h.r0 c (hInDB c hc)
  · rw [eTr] at hq; rw [eL, eP]; exact h.ord q l hq
  · rw [hl] at hj2; rw [hfd, eT, eL]; exact h.fd j hj1 hj2
  · rw [eT] at hl; rw [eL] at hl0 ⊢; rw [eB] at hb; rw [eR] at hr
    rw [hfd]; exact h.dr l hl hl0 hb hr
  · rw [eT] at hl; rw [eL] at hl0; rw [eB] at hb; rw [eBW, eR]
    exact h.bok l hl hl0 hb

/-- The database changes keep the assignment, the analysis side, the marks and the references. -/
theorem anaSide_setLi {a b : Solver} (h : anaSide a = anaSide b) (x : Ref) :
    anaSide { a with lastIrredundant := x } = anaSide { b with lastIrredundant := x } := by
  simp only [anaSide, Prod.mk.injEq] at h ⊢
  simp only [h, and_self]

/-- The analysis side up to `last_irredundant` (promotions update it). -/
theorem anaSide_keepLi {t u : Solver} (h : anaSide u = anaSide t) :
    anaSide u = anaSide { t with lastIrredundant := u.lastIrredundant } := by
  have := LKey.li (anaSide_li h)
  rw [this]; exact h

structure KeepA (t u : Solver) : Prop where
  asg : u.asg = t.asg
  ana : anaSide u = anaSide { t with lastIrredundant := u.lastIrredundant }
  marks : u.marks = t.marks
  level : u.level = t.level
  propagate : u.propagate = t.propagate
  frameTrail : u.frameTrail = t.frameTrail
  refs : u.refsL = t.refsL

theorem KeepA.refl (t : Solver) : KeepA t t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem KeepA.trans {a b c : Solver} (h1 : KeepA a b) (h2 : KeepA b c) : KeepA a c :=
  ⟨h2.asg.trans h1.asg, h2.ana.trans (anaSide_setLi h1.ana _), h2.marks.trans h1.marks, h2.level.trans h1.level,
   h2.propagate.trans h1.propagate, h2.frameTrail.trans h1.frameTrail, h2.refs.trans h1.refs⟩

theorem KeepA.of_af {t u : Solver} (h : AF u t) (ha : u.asg = t.asg) (hn : anaSide u = anaSide t) : KeepA t u :=
  ⟨ha, anaSide_keepLi hn, h.marks, h.level, h.propagate, h.frameTrail, h.refsL⟩

/-- The effect of marking a clause as garbage. -/
structure GFacts (t u : Solver) (cand : Ref) : Prop where
  refs : u.refsL = t.refsL
  live : ∀ r, u.LiveRef r ↔ t.LiveRef r ∧ r ≠ cand
  clauseL : ∀ r ∈ t.refsL, u.clauseL r = t.clauseL r
  arena : ∀ r ∈ t.refsL, u.arena.size r = t.arena.size r ∧ u.arena.litsL r = t.arena.litsL r ∧
    u.arena.searched r = t.arena.searched r
  red : ∀ r ∈ t.refsL, u.arena.redundant r = t.arena.redundant r
  word0 : ∀ r ∈ t.refsL, r ≠ cand → u.arena.word0 r = t.arena.word0 r
  layout : u.arena.Layout
  keep : KeepA t u
  watches : u.watches = t.watches
  flg : Flg u = Flg t
  lf : lfTuple u = lfTuple t
  act : actF u.flags = actF t.flags
  fx : fxS u.flags = fxS t.flags

/-- Marking a clause as garbage keeps the reason bits of the live clauses. -/
theorem GFacts.rsn {t u : Solver} {cand : Ref} (G : GFacts t u cand) :
    ∀ r, u.LiveRef r → u.arena.reason r = t.arena.reason r := fun r hr => by
  have h := (G.live r).mp hr
  unfold Arena.reason Arena.flag; rw [G.word0 r h.1.1 h.2]

theorem garbage_facts {t : Solver} (hl : t.arena.Layout) {cand : Ref} (hc : cand ∈ t.refsL) :
    GFacts t (t.markClauseAsGarbage cand) cand := by
  obtain ⟨m1, m2, m3, m4⟩ := markClauseAsGarbage_lf t cand
  have hfx := markClauseAsGarbage_fxS t cand
  generalize t.markClauseAsGarbage cand = u at m1 m2 m3 m4 hfx ⊢
  obtain ⟨f1, f2, f3, f4, f5, _, f7, _⟩ := lf_fields m1
  obtain ⟨G1, G2, G3⟩ := setGarbage_gset hl hc
  rw [← m2] at G1 G2 G3
  have hrefs : u.refsL = t.refsL := G1.chain hl
  have hgar : ∀ x ∈ t.refsL, x ≠ cand → u.arena.garbage x = t.arena.garbage x := by
    intro x hx hne; unfold Arena.garbage flag; rw [G3 x hx hne]
  have hcl : ∀ r ∈ t.refsL, u.arena.size r = t.arena.size r ∧ u.arena.litsL r = t.arena.litsL r ∧
      u.arena.searched r = t.arena.searched r := by
    intro r hr; obtain ⟨a, b, c⟩ := G1.size hl hr; exact ⟨a, c, b⟩
  refine ⟨hrefs, fun r => ?_, fun r hr => (hcl r hr).2.1, hcl, fun r hr => (G1.flags hr).1, G3, G1.layout hl,
    ⟨f1, anaSide_keepLi f2, f7, f3, f5, f4, hrefs⟩, m3, flg_of_anaSide f2, m1, m4, hfx⟩
  unfold LiveRef; rw [hrefs]
  constructor
  · rintro ⟨h1, h2⟩
    have hne : r ≠ cand := by intro e; subst e; rw [G2] at h2; exact absurd h2 (by simp)
    exact ⟨⟨h1, by rw [← hgar r h1 hne]; exact h2⟩, hne⟩
  · rintro ⟨⟨h1, h2⟩, hne⟩; exact ⟨h1, by rw [hgar r h1 hne]; exact h2⟩

/-- The candidate marked as garbage: it is redundant, or the coverage is kept. -/
theorem VB.garbage {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : VB Φ s0 t) {cand : Ref} (hc : t.LiveRef cand)
    (hnr : NRc cand t)
    (hcov : t.arena.redundant cand = true ∨ CovRel t (t.markClauseAsGarbage cand)) :
    VB Φ s0 (t.markClauseAsGarbage cand) := by
  have hs := h.inv
  have G := garbage_facts hs.layout hc.1
  have hz := markClauseAsGarbage_sz t cand
  generalize t.markClauseAsGarbage cand = u at G hcov hz ⊢
  obtain ⟨f1, f2, f3, f4, f5, f6, _, f8, f9, f10, f11, f12, _, _, _, _⟩ := lf_fields G.lf
  have hInDB : ∀ c, u.InDB c → t.InDB c := by
    intro c hc'
    rcases (inDB_iff _ _).mp hc' with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact (inDB_iff _ _).mpr (Or.inl ⟨r, ((G.live r).mp hr).1, (G.arena r ((G.live r).mp hr).1.1).2.1⟩)
    · refine (inDB_iff _ _).mpr (Or.inr ⟨a, b, ?_, rfl⟩)
      unfold BinWatched entries watchesOf at *; rw [G.watches] at hab; exact hab
  have hact : ActInv u := h.act.of_db G.act f1 f12 f9 f10 f11 G.fx (lfTuple_ukey G.lf)
    (fun c hc' => Or.inl (hInDB c hc'))
  have hcont : Cont Φ t Φ u := by
    refine ⟨id, ?_⟩
    rcases hcov with hred | hcov
    · have hcore : u.Core := core_congr f1 f12 hs.core
      refine IMono.cov ⟨⟨fun d hd => ?_, fun l hl => ?_⟩, IMap.of_flg G.flg⟩ hcore
      · right; refine ⟨d, ?_, fun x hx => Or.inl hx⟩
        rcases hd with ⟨r, hr, hrr, rfl⟩ | ⟨a, b, hab, rfl⟩
        · have hne : r ≠ cand := by intro e; subst e; rw [hred] at hrr; exact absurd hrr (by simp)
          refine Or.inl ⟨r, (G.live r).mpr ⟨hr, hne⟩, ?_, (G.clauseL r hr.1).symm⟩
          rw [G.red r hr.1]; exact hrr
        · refine Or.inr ⟨a, b, ?_, rfl⟩
          unfold BinWatched entries watchesOf at *; rw [G.watches]; exact hab
      · unfold RootTrue IsTrue lvl at *; rw [f1]; exact hl
    · exact hcov
  refine h.arena_sub f1 G.watches f6 f12 f3 f4 f5 (lf_frameDecision G.lf) (lf_frameUsed G.lf) (lf_levels G.lf) (lf_shrinkable G.lf) G.flg G.layout G.refs G.arena
    (fun r hr => ((G.live r).mp hr).1) (fun l hl hl0 hb hnd => ?_) hact f8 hcont
    (h.x.of_new (lfTuple_li G.lf) (fun r hr => ⟨((G.live r).mp hr).1, G.red r ((G.live r).mp hr).1.1⟩)
      (fun x hx => by rw [G.refs]; exact hx) (fun c hc => Or.inl (hInDB c hc)) G.rsn) hz
  obtain ⟨_, hlive, _⟩ : t.binOf l = false ∧ t.LiveRef (t.reasonOf l) ∧ _ := by
    rcases hs.reasons l hl hl0 with ⟨_, e⟩ | ⟨e, _⟩ | ⟨e, hlv, rest⟩
    · exact absurd e hnd
    · rw [hb] at e; simp at e
    · exact ⟨e, hlv, rest⟩
  exact (G.live _).mpr ⟨hlive, hnr l hl hl0 hb⟩

/-! ### Subsumed candidates -/

theorem strip_markAddedLiterals (s : Solver) (lits : Array Lit) :
    strip (s.markAddedLiterals lits) = strip s := by
  unfold markAddedLiterals
  rw [← Array.foldl_toList]
  suffices h : ∀ (L : List Lit) (u : Solver), strip (L.foldl markAddedLiteral u) = strip u from h _ _
  intro L
  induction L with
  | nil => intro u; rfl
  | cons x L ih => intro u; simp only [List.foldl_cons]; rw [ih]; rfl

/-- The subsuming clause found by the deduction: its literals are in the candidate or false at the
  root. -/
def SubOK (t : Solver) (cand : Ref) : CRef → Prop
  | .binConflict => BinDer t.BinWatched t.conflictLit0 t.conflictLit1 ∧
      ∀ y ∈ [t.conflictLit0, t.conflictLit1], y ∈ t.clauseL cand ∨ (t.IsFalse y ∧ t.lvl y = 0)
  | .large r => t.LiveRef r ∧ r ≠ cand ∧ ∀ y ∈ t.clauseL r, y ∈ t.clauseL cand ∨ (t.IsFalse y ∧ t.lvl y = 0)

theorem promoteClause_asg (t : Solver) (r : Ref) (g : UInt32) : (t.promoteClause r g).asg = t.asg := by
  unfold promoteClause; split <;> rfl
theorem promoteClause_ana (t : Solver) (r : Ref) (g : UInt32) : anaSide (t.promoteClause r g) = anaSide t := by
  unfold promoteClause; split <;> rfl

/-- The coverage when the irredundant candidate is removed and a subsuming clause is in the
  irredundant database or follows from the binary clauses. -/
theorem cov_of_sub {t u : Solver} {cand : Ref} {d : List Lit}
    (hirr : ∀ c, t.InIrrDB c → c ≠ t.clauseL cand → u.InIrrDB c)
    (hroots : ∀ l, t.RootTrue l → u.RootTrue l) (ht : t.Core)
    (hsub : ∀ τ, TauOK u τ → ∃ y ∈ d, τ y = true)
    (hd : ∀ y ∈ d, y ∈ t.clauseL cand ∨ (t.IsFalse y ∧ t.lvl y = 0)) (hf : Flg u = Flg t) : CovRel t u := by
  refine CovRel.of_tau (fun τ hτ => ⟨hτ.neg, fun c hc' => ?_, fun x hx => hτ.roots x (hroots x hx)⟩)
    (Flg.importLit hf) (Flg.importBits hf) (Flg.extend hf)
  by_cases e : c = t.clauseL cand
  · subst e
    obtain ⟨y, hy, hv⟩ := hsub τ hτ
    rcases hd y hy with h1 | ⟨h1, h2⟩
    · exact ⟨y, h1, hv⟩
    · exfalso
      have hrt : t.RootTrue (NOT y) := ⟨not_true_of_false ht h1, by rw [ht.lvlVar]; exact h2⟩
      have := hτ.roots _ (hroots _ hrt)
      rw [hτ.neg, hv] at this; simp at this
  · exact hτ.irr c (hirr c hc' e)

/-- The solver without flags, statistics and the last irredundant reference. -/
def stripL (s : Solver) : Solver := { s with flags := default, stats := default, lastIrredundant := default }

theorem stripL_markAddedLiterals (s : Solver) (lits : Array Lit) :
    stripL (s.markAddedLiterals lits) = stripL s := by
  have := congrArg (fun x : Solver => { x with lastIrredundant := default }) (strip_markAddedLiterals s lits)
  exact this

theorem stripL_updateLastIrredundant (s : Solver) (r : Ref) : stripL (s.updateLastIrredundant r) = stripL s := by
  unfold updateLastIrredundant; split
  · rfl
  · split <;> rfl

theorem markAddedLiterals_flags (s : Solver) (lits : Array Lit) :
    actF (s.markAddedLiterals lits).flags = actF s.flags ∧ fxS (s.markAddedLiterals lits).flags = fxS s.flags ∧
    unitsKey (s.markAddedLiterals lits) = unitsKey s := by
  unfold markAddedLiterals; rw [← Array.foldl_toList]
  exact ⟨actF_markAddedLiterals _ s, fxS_markAddedLiterals _ s, ukey_markAddedLiterals _ s⟩

/-- The promotion of a redundant subsuming clause to an irredundant one in `vivify_subsumed`. -/
def promIrr (x : Solver) (r : Ref) : Solver :=
  let x := DEC! x clauses_redundant
  let x := INC! x clauses_irredundant
  let x := x.updateLastIrredundant r
  x.markAddedLiterals (x.arena.lits r)

theorem promIrr_sz (x : Solver) (r : Ref) : SzMono (promIrr x r) x := by
  unfold promIrr
  extract_lets x1 x2 x3
  have h3 : SzMono x3 x := (updateLastIrredundant_sz x2 r).trans (SzMono.trans (b := x1) (by sz_rfl) (by sz_rfl))
  clear_value x3
  unfold markAddedLiterals
  rw [← Array.foldl_toList]
  exact (markAddedLiteralsL_sz _ _).trans h3

theorem promIrr_facts (x : Solver) (r : Ref) :
    stripL (promIrr x r) = stripL x ∧ actF (promIrr x r).flags = actF x.flags ∧
    fxS (promIrr x r).flags = fxS x.flags ∧ unitsKey (promIrr x r) = unitsKey x := by
  unfold promIrr
  dsimp only
  generalize hy : (INC! (DEC! x clauses_redundant) clauses_irredundant).updateLastIrredundant r = y
  have h1 : stripL y = stripL x := by rw [← hy, stripL_updateLastIrredundant]; rfl
  have h2 : y.flags = x.flags := by
    rw [← hy]; unfold updateLastIrredundant; split
    · rfl
    · split <;> rfl
  have h3 : unitsKey y = unitsKey x := by
    rw [← hy]; unfold updateLastIrredundant; split
    · rfl
    · split <;> rfl
  obtain ⟨a1, a2, a3⟩ := markAddedLiterals_flags y (y.arena.lits r)
  exact ⟨(stripL_markAddedLiterals _ _).trans h1, by rw [a1, h2], by rw [a2, h2], by rw [a3, h3]⟩

theorem promIrr_lkey (x : Solver) (r : Ref) :
    (promIrr x r).lastIrredundant = updLI x.lastIrredundant r x.arena.sizeWards ∧
    (promIrr x r).firstReducible = x.firstReducible := by
  unfold promIrr
  dsimp only
  generalize hy : (INC! (DEC! x clauses_redundant) clauses_irredundant).updateLastIrredundant r = y
  have h1 : y.lastIrredundant = updLI x.lastIrredundant r x.arena.sizeWards := by
    rw [← hy, updateLastIrredundant_li]
  have h2 : y.firstReducible = x.firstReducible := by
    rw [← hy]; unfold updateLastIrredundant; split
    · rfl
    · split <;> rfl
  have hq : LKey (y.markAddedLiterals (y.arena.lits r)) = LKey y := by
    unfold markAddedLiterals; rw [← Array.foldl_toList]; exact anaSide_li (markAddedLiterals_quiet _ _).ana
  exact ⟨(LKey.li hq).trans h1, (LKey.fr hq).trans h2⟩

/-- `last_irredundant` after the live redundant clause `r` becomes irredundant
  (`kissat_update_last_irredundant`). -/
theorem LIOK.promote {t w : Solver} {r : Ref} {n : Nat} (hx : LIOK t) (hrl : t.LiveRef r)
    (hrr : t.arena.redundant r = true) (hn : n ≤ 2 ^ 31) (hrn : r.toNat < n)
    (hli : w.lastIrredundant = updLI t.lastIrredundant r n)
    (hL : ∀ x, w.LiveRef x → w.arena.redundant x = false → x ≠ r → t.LiveRef x ∧ t.arena.redundant x = false) :
    LIOK w := by
  intro x hx2 hred2
  left
  rw [hli]
  by_cases hli0 : t.lastIrredundant = INVALID_REF
  · have hn' : ¬ UInt32.ofNat n ≤ r := by
      rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' (by show n < 4294967296; omega)]; omega
    have e : updLI t.lastIrredundant r n = r := by
      unfold updLI; rw [hli0]; simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ite_false]
      rw [ite_eq_right hn']
    rw [e]
    refine ⟨fun e' => ?_, ?_⟩
    · have : r.toNat = 4294967295 := by rw [e']; rfl
      omega
    · by_cases ex : x = r
      · rw [ex]; exact UInt32.le_refl _
      · obtain ⟨h1, h2⟩ := hL x hx2 hred2 ex
        rcases hx x h1 h2 with g | ⟨-, g2⟩
        · exact absurd hli0 g.1
        · exact UInt32.le_of_lt (g2 r hrl hrr)
  · obtain ⟨k1, k2, k3⟩ := updLI_spec t.lastIrredundant r n hn hrn hli0
    refine ⟨k1, ?_⟩
    by_cases e : x = r
    · rw [e]; exact k2
    · obtain ⟨h1, h2⟩ := hL x hx2 hred2 e
      rcases hx x h1 h2 with g | ⟨g1, -⟩
      · exact UInt32.le_trans g.2 k3
      · exact absurd g1 hli0

theorem anaSide_of_stripL {a b : Solver} (h : stripL a = stripL b) :
    anaSide a = anaSide { b with lastIrredundant := a.lastIrredundant } := by
  have := congrArg (fun x : Solver => anaSide { x with lastIrredundant := a.lastIrredundant }) h
  exact this

theorem garbage_keep {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : VB Φ s0 t) {cand : Ref} (hc : t.LiveRef cand) :
    KeepA t (t.markClauseAsGarbage cand) := (garbage_facts h.inv.layout hc.1).keep

/-- The literals of a subsuming clause. -/
def subLits (t : Solver) : CRef → List Lit
  | .binConflict => [t.conflictLit0, t.conflictLit1]
  | .large r => t.clauseL r

/-- The binary or large subsuming clause is satisfied by every assignment satisfying the irredundant
  clauses of the state after marking the candidate garbage (when it is irredundant). -/
theorem subOK_tau {t u : Solver} {cand : Ref} (G : GFacts t u cand) {sub : CRef} (hsub : SubOK t cand sub)
    (hirr : t.crefRedundant sub = false) (τ : Lit → Bool) (hτ : TauOK u τ) :
    ∃ y ∈ t.subLits sub, τ y = true := by
  cases sub with
  | binConflict =>
    obtain ⟨hb, _⟩ := hsub
    rcases hb τ hτ.neg (fun a b hab => by
      obtain ⟨y, hy, hv⟩ := hτ.irr [a, b] (Or.inr ⟨a, b, by
        unfold BinWatched entries watchesOf at *; rw [G.watches]; exact hab, rfl⟩)
      simp at hy; rcases hy with rfl | rfl
      · exact Or.inl hv
      · exact Or.inr hv) with e | e
    · exact ⟨_, by simp [subLits], e⟩
    · exact ⟨_, by simp [subLits], e⟩
  | large r =>
    obtain ⟨hl, hne, _⟩ := hsub
    obtain ⟨y, hy, hv⟩ := hτ.irr (u.clauseL r) (Or.inl ⟨r, (G.live r).mpr ⟨hl, hne⟩,
      by rw [G.red r hl.1]; exact hirr, rfl⟩)
    exact ⟨y, by show y ∈ t.clauseL r; rw [← G.clauseL r hl.1]; exact hy, hv⟩

theorem liveRef_congr {s t : Solver} (h : t.arena = s.arena) (r : Ref) : t.LiveRef r ↔ s.LiveRef r := by
  unfold LiveRef refsL; rw [h]

theorem vivifySubsumed_spec {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : VB Φ s0 t) {cand : Ref}
    (hc : t.LiveRef cand) (hnr : NRc cand t) {sub : CRef} (hsub : SubOK t cand sub) :
    VB Φ s0 (t.vivifySubsumed cand sub) ∧ KeepA t (t.vivifySubsumed cand sub) ∧
    (∀ r, t.LiveRef r → r ≠ cand → (t.vivifySubsumed cand sub).LiveRef r) ∧
    ¬ (t.vivifySubsumed cand sub).LiveRef cand ∧
    (∀ r ∈ t.refsL, (t.vivifySubsumed cand sub).clauseL r = t.clauseL r) := by
  have hs := h.inv
  have G := garbage_facts hs.layout hc.1
  unfold vivifySubsumed
  by_cases hred : t.arena.redundant cand = true
  · rw [ite_eq_left hred]
    have hV1 := h.garbage hc hnr (Or.inl hred)
    have hK1 := G.keep
    generalize t.markClauseAsGarbage cand = u at hV1 hK1 G
    have gL : ∀ r, t.LiveRef r → r ≠ cand → u.LiveRef r := fun r hr hne => (G.live r).mpr ⟨hr, hne⟩
    have gN : ¬ u.LiveRef cand := fun h => ((G.live cand).mp h).2 rfl
    have gC : ∀ r ∈ t.refsL, u.clauseL r = t.clauseL r := G.clauseL
    cases sub with
    | binConflict => exact ⟨hV1, hK1, gL, gN, gC⟩
    | large r =>
      dsimp only
      split
      · have hr1 : r ∈ u.arena.chain 0 u.arena.sizeWards := by
          show r ∈ u.refsL; rw [G.refs]; exact hsub.1.1
        have hA := promoteClause_af u r (u.arena.glue cand) G.layout hr1
        exact ⟨hV1.of_af hA (anaSide_levels (promoteClause_ana _ _ _)) (anaSide_shrinkable (promoteClause_ana _ _ _)), hK1.trans (KeepA.of_af hA (promoteClause_asg _ _ _) (promoteClause_ana _ _ _)),
          fun r' hr hne => (hA.liveRef r').mpr (gL r' hr hne), fun h => gN ((hA.liveRef cand).mp h),
          fun r' hr => (hA.clauseL r' (by rw [G.refs]; exact hr)).trans (gC r' hr)⟩
      · exact ⟨hV1, hK1, gL, gN, gC⟩
  rw [ite_eq_right hred]
  have hred' : t.arena.redundant cand = false := by simpa using hred
  by_cases hsr : t.crefRedundant sub = false
  · rw [ite_eq_left (by simp [hsr])]
    have hcov : CovRel t (t.markClauseAsGarbage cand) := by
      have G' := G
      generalize t.markClauseAsGarbage cand = u at G' ⊢
      refine cov_of_sub (cand := cand) (d := t.subLits sub)
        (fun c hc' hne => ?_) (fun l hl => ?_) hs.core (subOK_tau G' hsub hsr) ?_ G'.flg
      · rcases hc' with ⟨x, hx, hxr, rfl⟩ | ⟨a, b, hab, rfl⟩
        · have hxne : x ≠ cand := fun e => hne (by rw [e])
          exact Or.inl ⟨x, (G'.live x).mpr ⟨hx, hxne⟩, by rw [G'.red x hx.1]; exact hxr, (G'.clauseL x hx.1).symm⟩
        · refine Or.inr ⟨a, b, ?_, rfl⟩
          unfold BinWatched entries watchesOf at *; rw [G'.watches]; exact hab
      · unfold RootTrue IsTrue lvl at *; rw [G'.keep.asg]; exact hl
      · cases sub with
        | binConflict => exact hsub.2
        | large r => exact hsub.2.2
    exact ⟨h.garbage hc hnr (Or.inr hcov), G.keep, fun r hr hne => (G.live r).mpr ⟨hr, hne⟩,
      fun h => ((G.live cand).mp h).2 rfl, G.clauseL⟩
  rw [ite_eq_right (by simpa using hsr)]
  cases sub with
  | binConflict => simp [crefRedundant] at hsr
  | large r =>
  dsimp only
  have hrr : t.arena.redundant r = true := by simpa [crefRedundant] using hsr
  obtain ⟨hrl, hrne, hrsub⟩ := hsub
  show VB Φ s0 (promIrr { t.markClauseAsGarbage cand with
      arena := (t.markClauseAsGarbage cand).arena.setRedundant r false } r) ∧
    KeepA t (promIrr { t.markClauseAsGarbage cand with
      arena := (t.markClauseAsGarbage cand).arena.setRedundant r false } r) ∧
    (∀ x, t.LiveRef x → x ≠ cand → (promIrr { t.markClauseAsGarbage cand with
      arena := (t.markClauseAsGarbage cand).arena.setRedundant r false } r).LiveRef x) ∧
    ¬ (promIrr { t.markClauseAsGarbage cand with
      arena := (t.markClauseAsGarbage cand).arena.setRedundant r false } r).LiveRef cand ∧
    (∀ x ∈ t.refsL, (promIrr { t.markClauseAsGarbage cand with
      arena := (t.markClauseAsGarbage cand).arena.setRedundant r false } r).clauseL x = t.clauseL x)
  have hzm := markClauseAsGarbage_sz t cand
  generalize t.markClauseAsGarbage cand = u1 at G hzm ⊢
  have hr1 : r ∈ u1.arena.chain 0 u1.arena.sizeWards := by show r ∈ u1.refsL; rw [G.refs]; exact hrl.1
  -- the arena with the subsuming clause irredundant
  obtain ⟨H, H0⟩ := setWord0_hdr G.layout hr1 (w := u1.arena.word0 r &&& ~~~ClauseHeader.redundantBit)
    (gr_setRed _).1
  have eA2 : u1.arena.setRedundant r false = u1.arena.setWord0 r (u1.arena.word0 r &&& ~~~ClauseHeader.redundantBit) := rfl
  rw [← eA2] at H H0
  obtain ⟨P1, P2, P3, P4⟩ := promIrr_facts { u1 with arena := u1.arena.setRedundant r false } r
  obtain ⟨P5, P6⟩ := promIrr_lkey { u1 with arena := u1.arena.setRedundant r false } r
  have hzw : SzMono (promIrr { u1 with arena := u1.arena.setRedundant r false } r) t :=
    (promIrr_sz _ r).trans (SzMono.trans (b := u1) (by sz_rfl) hzm)
  generalize u1.arena.setRedundant r false = A2 at H H0 P1 P2 P3 P4 P5 P6 hzw ⊢
  generalize promIrr { u1 with arena := A2 } r = w at P1 P2 P3 P4 P5 P6 hzw ⊢
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, _, _, _, _⟩ := lf_fields G.lf
  have wa : w.asg = t.asg := (congrArg Solver.asg P1).trans f1
  have wA : w.arena = A2 := congrArg Solver.arena P1
  have ww : w.watches = t.watches := (congrArg Solver.watches P1).trans G.watches
  have wd : w.delayed = t.delayed := (congrArg Solver.delayed P1).trans f6
  have wv : w.vars = t.vars := (congrArg Solver.vars P1).trans f12
  have wl : w.level = t.level := (congrArg Solver.level P1).trans f3
  have wft : w.frameTrail = t.frameTrail := (congrArg Solver.frameTrail P1).trans f4
  have wp : w.propagate = t.propagate := (congrArg Solver.propagate P1).trans f5
  have wfd : w.frameDecision = t.frameDecision := by
    have e1 := congrArg Solver.frameDecision P1
    have e2 := lf_frameDecision G.lf
    exact e1.trans e2
  have wfu : w.frameUsed = t.frameUsed := by
    have e1 := congrArg Solver.frameUsed P1
    have e2 := lf_frameUsed G.lf
    exact e1.trans e2
  have wlv : w.levels = t.levels := by
    have e1 := congrArg Solver.levels P1
    have e2 := lf_levels G.lf
    exact e1.trans e2
  have wsh : w.shrinkable = t.shrinkable := by
    have e1 := congrArg Solver.shrinkable P1
    have e2 := lf_shrinkable G.lf
    exact e1.trans e2
  have wf : Flg w = Flg t := (congrArg Flg P1).trans G.flg
  have wan : anaSide w = anaSide { t with lastIrredundant := w.lastIrredundant } :=
    (anaSide_of_stripL P1).trans (anaSide_setLi f2 _)
  have wm : w.marks = t.marks := (congrArg Solver.marks P1).trans f7
  have wll : w.lastLearned = t.lastLearned := (congrArg Solver.lastLearned P1).trans f8
  have wq : w.queue = t.queue := (congrArg Solver.queue P1).trans f9
  have wsc : w.scores = t.scores := (congrArg Solver.scores P1).trans f10
  have wst : w.stable = t.stable := (congrArg Solver.stable P1).trans f11
  have hch : A2.chain 0 A2.sizeWards = t.refsL := H.chain.trans G.refs
  have wrefs : w.refsL = t.refsL := by unfold refsL; rw [wA]; exact hch
  have hu1r : ∀ x ∈ t.refsL, x ∈ u1.arena.chain 0 u1.arena.sizeWards := fun x hx => by
    show x ∈ u1.refsL; rw [G.refs]; exact hx
  have hgA : ∀ x ∈ t.refsL, A2.garbage x = u1.arena.garbage x := by
    intro x hx
    by_cases e : x = r
    · subst e; unfold Arena.garbage flag; rw [H0]; exact (gr_setRed _).2.1
    · unfold Arena.garbage flag; rw [H.word0 x (hu1r x hx) e]
  have hrA : ∀ x ∈ t.refsL, x ≠ r → A2.redundant x = t.arena.redundant x := by
    intro x hx e; unfold Arena.redundant flag; rw [H.word0 x (hu1r x hx) e]
    exact G.red x hx
  have hrA' : A2.redundant r = false := by unfold Arena.redundant flag; rw [H0]; exact (gr_setRed _).2.2
  have wlive : ∀ x, w.LiveRef x ↔ u1.LiveRef x := by
    intro x; unfold LiveRef; rw [wrefs, G.refs, wA]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← hgA x h1]; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [hgA x h1]; exact h2⟩
  have wcl : ∀ x ∈ t.refsL, w.arena.size x = t.arena.size x ∧ w.arena.litsL x = t.arena.litsL x ∧
      w.arena.searched x = t.arena.searched x := by
    intro x hx; rw [wA]
    obtain ⟨a1, a2, a3⟩ := G.arena x hx
    exact ⟨(H.size x (hu1r x hx)).trans a1, (H.lits x (hu1r x hx)).trans a2, (H.searched x (hu1r x hx)).trans a3⟩
  have wclL : ∀ x ∈ t.refsL, w.clauseL x = t.clauseL x := fun x hx => (wcl x hx).2.1
  have wbin : ∀ a b, w.BinWatched a b ↔ t.BinWatched a b := by
    intro a b; unfold BinWatched entries watchesOf; rw [ww]
  have hInDB : ∀ c, w.InDB c → t.InDB c := by
    intro c hc'
    rcases (inDB_iff _ _).mp hc' with ⟨x, hx, rfl⟩ | ⟨a, b, hab, rfl⟩
    · have hx' := ((G.live x).mp ((wlive x).mp hx)).1
      exact (inDB_iff _ _).mpr (Or.inl ⟨x, hx', (wcl x hx'.1).2.1⟩)
    · exact (inDB_iff _ _).mpr (Or.inr ⟨a, b, (wbin a b).mp hab, rfl⟩)
  have hact : ActInv w := h.act.of_db (P2.trans G.act) wa wv wq wsc wst (P3.trans G.fx)
    (P4.trans (lfTuple_ukey G.lf)) (fun c hc' => Or.inl (hInDB c hc'))
  have hcont : Cont Φ t Φ w := by
    refine ⟨id, IMono.cov ⟨⟨fun d hd => ?_, fun l hl => ?_⟩, IMap.of_flg wf⟩ (core_congr wa wv hs.core)⟩
    · rcases hd with ⟨x, hx, hxr, rfl⟩ | ⟨a, b, hab, rfl⟩
      · by_cases e : x = cand
        · subst e
          right
          refine ⟨t.clauseL r, Or.inl ⟨r, (wlive r).mpr ((G.live r).mpr ⟨hrl, hrne⟩), by rw [wA]; exact hrA',
            (wclL r hrl.1).symm⟩, fun y hy => ?_⟩
          rcases hrsub y hy with h1 | ⟨h1, h2⟩
          · exact Or.inl h1
          · right
            have e1 : w.lvl (NOT y) = t.lvl (NOT y) := by unfold lvl; rw [wa]
            refine ⟨?_, by rw [e1, hs.core.lvlVar]; exact h2⟩
            have := not_true_of_false hs.core h1; unfold IsTrue at *; rw [wa]; exact this
        · have hxne : x ≠ r := by intro e'; subst e'; rw [hrr] at hxr; exact absurd hxr (by simp)
          right
          exact ⟨t.clauseL x, Or.inl ⟨x, (wlive x).mpr ((G.live x).mpr ⟨hx, e⟩), by
            rw [wA, hrA x hx.1 hxne]; exact hxr, (wclL x hx.1).symm⟩, fun y hy => Or.inl hy⟩
      · exact Or.inr ⟨[a, b], Or.inr ⟨a, b, (wbin a b).mpr hab, rfl⟩, fun y hy => Or.inl hy⟩
    · unfold RootTrue IsTrue lvl at *; rw [wa]; exact hl
  have hxw : XInv w := by
    have hk1 := lfTuple_li G.lf
    have hrlA : r ∈ A2.chain 0 A2.sizeWards := by rw [hch]; exact hrl.1
    have hlay2 := H.layout
    have hrn : r.toNat < A2.sizeWards := by
      have h1 := hlay2.mem_bounds hrlA; have h2 := wardsOfClause_pos (A2.ext r); omega
    have hwl : ∀ x, w.LiveRef x → t.LiveRef x ∧ x ≠ cand := fun x hx => (G.live x).mp ((wlive x).mp hx)
    have hwr : ∀ x, w.LiveRef x → x ≠ r → w.arena.redundant x = t.arena.redundant x := fun x hx hne => by
      rw [wA]; exact hrA x (hwl x hx).1.1 hne
    refine XInv.of_li h.x (LIOK.promote h.x.li hrl hrr hlay2.bound hrn
      (by rw [P5]; show updLI u1.lastIrredundant r A2.sizeWards = _; rw [LKey.li hk1])
      (fun x hx hxr hne => ⟨(hwl x hx).1, by rw [← hwr x hx hne]; exact hxr⟩)) ⟨fun c hc hcr => ?_, ?_⟩
      (fun c hc => Or.inl (hInDB c hc)) (fun x hx => ?_)
    · have hne : c ≠ r := by intro e; subst e; rw [wA, hrA'] at hcr; exact absurd hcr (by simp)
      rw [P6]; show u1.firstReducible ≠ INVALID_REF ∧ u1.firstReducible ≤ c; rw [LKey.fr hk1]
      exact h.x.fr.le c (hwl c hc).1 (by rw [← hwr c hc hne]; exact hcr)
    · rw [P6]; show u1.firstReducible = INVALID_REF ∨ u1.firstReducible ∈ w.refsL
      rw [LKey.fr hk1, wrefs]; exact h.x.fr.bnd
    · have hu := (wlive x).mp hx
      have ht := ((G.live x).mp hu).1
      rw [← h.x.rclr x ht, ← G.rsn x hu, wA]
      by_cases e : x = r
      · subst e; unfold Arena.reason Arena.flag; rw [H0, rs_setRed]
      · unfold Arena.reason Arena.flag; rw [H.word0 x (hu1r x ht.1) e]
  refine ⟨h.arena_sub wa ww wd wv wl wft wp wfd wfu wlv wsh wf (by rw [wA]; exact H.layout) wrefs wcl
    (fun x hx => ((G.live x).mp ((wlive x).mp hx)).1) (fun l hl hl0 hb hnd => ?_) hact wll hcont hxw hzw,
    ⟨wa, wan, wm, wl, wp, wft, wrefs⟩, fun x hx hne => (wlive x).mpr ((G.live x).mpr ⟨hx, hne⟩),
    fun h => ((G.live cand).mp ((wlive cand).mp h)).2 rfl, wclL⟩
  obtain ⟨_, hlive, _⟩ : t.binOf l = false ∧ t.LiveRef (t.reasonOf l) ∧ _ := by
    rcases hs.reasons l hl hl0 with ⟨_, e⟩ | ⟨e, _⟩ | ⟨e, hlv, rest⟩
    · exact absurd e hnd
    · rw [hb] at e; simp at e
    · exact ⟨e, hlv, rest⟩
  exact (wlive _).mpr ((G.live _).mpr ⟨hlive, hnr l hl hl0 hb⟩)

end Solver
end LeanKissat
