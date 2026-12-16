import LeanKissat.Proofs.ImportAct

/-!
# Clause addition (`kissat_add`)

The literal phase (`LitPhase`, `ImportBase`) imports and marks the literals; `addClauseEnd_spec`
adds the clause for a model set `Φ` that implies it. `addClause_spec` combines both for every
map `ι` agreeing with the import map after the clause (`ImpGood`).
-/

namespace LeanKissat
namespace Solver
open Std.Sat

theorem bytes_set_zero (M : ByteArray) (i j : Nat) (h : (M.set! i 0).get! j ≠ 0) : j ≠ i ∧ M.get! j ≠ 0 := by
  rw [ByteArray.get!_set!] at h
  by_cases e : i = j
  · subst e
    by_cases hi : i < M.size
    · simp [hi] at h
    · simp [hi] at h; exact absurd (ByteArray.get!_oob M i hi) h
  · simp [e] at h; exact ⟨Ne.symm e, h⟩

theorem clearClauseMarks_zero : ∀ (s : Solver) (i : Nat),
    (∀ j, s.marks.get! j ≠ 0 → ∃ k, i ≤ k ∧ k < s.clause.size ∧
      (j = (s.clause.get! k).toNat ∨ j = (NOT (s.clause.get! k)).toNat)) →
    ∃ M : ByteArray, s.clearClauseMarks i = { s with marks := M } ∧ M.size = s.marks.size ∧ ∀ j, M.get! j = 0 := by
  intro s i
  fun_induction clearClauseMarks s i with
  | case1 s i hi lit ih =>
    intro h
    obtain ⟨M, e1, e2, e3⟩ := ih (fun j hj => by
      simp only at hj
      obtain ⟨n1, hj1⟩ := bytes_set_zero _ _ _ hj
      obtain ⟨n2, hj2⟩ := bytes_set_zero _ _ _ hj1
      obtain ⟨k, k1, k2, k3⟩ := h j hj2
      by_cases ek : k = i
      · subst ek; rcases k3 with e | e
        · exact absurd e n2
        · exact absurd e n1
      · exact ⟨k, by omega, k2, k3⟩)
    exact ⟨M, by rw [e1], by rw [e2]; simp, e3⟩
  | case2 s i hi =>
    intro h
    refine ⟨s.marks, rfl, rfl, fun j => ?_⟩
    exact Classical.byContradiction fun hj => by obtain ⟨k, k1, k2, _⟩ := h j hj; omega

theorem moveSmallest_unassigned (values : ByteArray) (level : UInt32 → UInt32) (sat : Bool) (lits : U32Vec)
    (off start size : Nat) (h : values.get! (lits.get! (off + start)).toNat = 0) :
    moveSmallestLiteralToFront values level sat lits off start size = (0, lits) := by
  unfold moveSmallestLiteralToFront
  simp [h]

theorem sortLiterals_unassigned (values : ByteArray) (level trail : UInt32 → UInt32) (lits : U32Vec)
    (off size : Nat) (h0 : values.get! (lits.get! off).toNat = 0)
    (h1 : values.get! (lits.get! (off + 1)).toNat = 0) :
    sortLiterals values level trail lits off size = lits := by
  unfold sortLiterals
  rw [moveSmallest_unassigned _ _ _ _ _ _ _ (by simpa using h0)]
  dsimp only
  split
  · rw [moveSmallest_unassigned _ _ _ _ _ _ _ h1]
    dsimp only
    rw [ite_eq_right (by decide)]
  · rfl
theorem cnfLit_congr {s t : Solver} (h : t.importLit = s.importLit) : t.cnfLit = s.cnfLit := by
  funext l; unfold cnfLit; rw [h]

/-- Coverage of one input clause (literals under the import map of `s`). -/
def CovC (s : Solver) (c : CNF.Clause Nat) : Prop :=
  (∃ v, (v, true) ∈ c.literals ∧ (v, false) ∈ c.literals) ∨
  (∃ l ∈ c.literals, s.RootTrue (s.cnfLit l)) ∨
  (∃ d, s.InIrrDB d ∧ ∀ x ∈ d, (∃ l ∈ c.literals, x = s.cnfLit l) ∨ s.RootFalse x)

theorem CovC.mono {s t : Solver} {c : CNF.Clause Nat} (h : CovC s c) (m : IrrMono s t) (hs : s.Core) (ht : t.Core)
    (hc : ∀ l ∈ c.literals, t.cnfLit l = s.cnfLit l) : CovC t c := by
  have rf : ∀ x, s.RootFalse x → t.RootFalse x := by
    intro x ⟨hf, hl⟩
    have hnt : s.IsTrue (NOT x) := by
      have := (hs.valCons (NOT x)).1; rw [NOT_NOT] at this; exact this.mpr hf
    have hr := m.roots _ ⟨hnt, by rw [hs.lvlVar]; exact hl⟩
    refine ⟨?_, by rw [← ht.lvlVar]; exact hr.2⟩
    have := (ht.valCons (NOT x)).1.mp hr.1; rwa [NOT_NOT] at this
  rcases h with h | ⟨l, hl, hr⟩ | ⟨d, hd, hsub⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨l, hl, by rw [hc l hl]; exact m.roots _ hr⟩)
  · have rt : ∀ x, t.RootTrue (NOT x) → t.RootFalse x := fun x hr =>
      ⟨by have := (ht.valCons (NOT x)).1.mp hr.1; rwa [NOT_NOT] at this, by rw [← ht.lvlVar]; exact hr.2⟩
    rcases m.irr d hd with ⟨x, hrx, hx⟩ | ⟨d', hd', hsub'⟩
    · rcases hx with hx | hx
      · rcases hsub x hx with ⟨l, hl, rfl⟩ | hrf
        · exact Or.inr (Or.inl ⟨l, hl, by rw [hc l hl]; exact hrx⟩)
        · exfalso
          have := rf x hrf
          exact (ht.valCons x).2 ⟨hrx.1, this.1⟩
      · exact absurd (rt x hx).1 (fun hf => (ht.valCons x).2 ⟨hrx.1, hf⟩)
    · refine Or.inr (Or.inr ⟨d', hd', fun x hx => ?_⟩)
      rcases hsub' x hx with h' | h'
      · rcases hsub x h' with ⟨l, hl, e⟩ | e
        · exact Or.inl ⟨l, hl, by rw [hc l hl]; exact e⟩
        · exact Or.inr (rf x e)
      · exact Or.inr (rt x h')

/-- The good outcome of adding one clause, before resetting the clause buffer. -/
structure BodyGood (Φ : (Nat → Bool) → Prop) (base u : Solver) (c : CNF.Clause Nat) : Prop where
  inv : SInv Φ u
  invS : ∀ d, u.InDB d → u.InvS d
  prop : u.propagate = u.trailL.length
  level : u.level = 0
  clean : ∀ i b, AnaBit b → u.abit i b = false
  flg : Flg u = Flg base
  notFlagged : ¬ Flagged u
  mono : IrrMono base u
  cov : CovC u c
  ll : u.lastLearned = base.lastLearned
  act : ActInv u
  x : XInv base → XInv u
  levelsEmpty : u.levels.size = 0
  shrinkEmpty : u.shrinkable.size = 0
  fr : u.firstReducible = base.firstReducible
  anaEmpty : u.analyzed.size = 0

theorem BodyGood.rebase {Φ : (Nat → Bool) → Prop} {base base1 u : Solver} {c : CNF.Clause Nat}
    (h : BodyGood Φ base1 u c) (hf : Flg base1 = Flg base) (hm : IrrMono base base1)
    (hl : base1.lastLearned = base.lastLearned) (hx1 : XInv base → XInv base1)
    (hfr : base1.firstReducible = base.firstReducible) : BodyGood Φ base u c :=
  ⟨h.inv, h.invS, h.prop, h.level, h.clean, h.flg.trans hf, h.notFlagged, hm.trans h.mono, h.cov, h.ll.trans hl, h.act,
    fun h0 => h.x (hx1 h0), h.levelsEmpty, h.shrinkEmpty, h.fr.trans hfr, h.anaEmpty⟩

theorem LitPhase.noTaut {base s : Solver} {P : List (Literal Nat)} (h : LitPhase base s P) :
    NoTaut s.clause.view := fun x hx hn => by
  have a := (h.m1 x hx).2
  have b := (h.m1 (NOT x) hn).1
  rw [a] at b; exact absurd b (by decide)

theorem LitPhase.xinv {base s : Solver} {P : List (Literal Nat)} (h : LitPhase base s P) (hx : XInv base) :
    XInv s := hx.congr (s := base) (by rw [h.cfr]) (by rw [h.cfr]) (by rw [h.cfr])

/-- The outcome of `addClauseBodyP`. -/
def BodyOut (Φ : (Nat → Bool) → Prop) (base s u : Solver) (c : CNF.Clause Nat) : Prop :=
  u.clause = s.clause ∧ u.marks = s.marks ∧ u.importLit = s.importLit ∧ u.importBits = s.importBits ∧
  ((u.inconsistent = true ∧ ¬ ∃ β, Φ β) ∨ (Flagged u ∧ u.inconsistent = false) ∨ (BodyGood Φ base u c ∧ SzMono u s))

theorem LitPhase.same {base s : Solver} {P : List (Literal Nat)} (h : LitPhase base s P) : Same s base := by
  have e := h.cfr
  exact ⟨by rw [e], by rw [e], by rw [e], by rw [e], by rw [e], by rw [e], by rw [e], by rw [e], by rw [e], by rw [e],
    by rw [e], by rw [e], by rw [e], by rw [e]⟩

theorem LitPhase.act {base s : Solver} {P : List (Literal Nat)} (h : LitPhase base s P) (ha : ActInv base) :
    ActInv s := ActInv.of_key (s := base) (by rw [h.cfr]; exact actKey_eq rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) rfl rfl) ha

theorem LitPhase.flg {base s : Solver} {P : List (Literal Nat)} (h : LitPhase base s P) : Flg s = Flg base := by
  have e := h.cfr; rw [e]; rfl

theorem LitPhase.flags {base s : Solver} {P : List (Literal Nat)} (h : LitPhase base s P) :
    s.flags = base.flags ∧ s.overflowed = base.overflowed ∧ s.outOfResources = base.outOfResources ∧
    s.notPorted = base.notPorted ∧ s.inconsistent = base.inconsistent := by
  have e := h.cfr; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [e])

/-- The base state seen through the literal phase is still good. -/
theorem LitPhase.good {Φ : (Nat → Bool) → Prop} {base s : Solver} {P : List (Literal Nat)} (hb : ImpBase Φ base)
    (h : LitPhase base s P) (c : CNF.Clause Nat) (hc : CovC s c) : BodyGood Φ base s c := by
  have hS := h.same
  obtain ⟨_, eo, eoor, enp, _⟩ := h.flags
  refine ⟨hS.sinv hb.search.inv, fun d hd => ?_, ?_, by rw [hS.level]; exact hb.level,
    fun i b hb' => by unfold abit abits; rw [hS.asg]; exact hb.search.clean i b hb', h.flg, ?_,
    IrrMono.of_eq hS.asg hS.arena hS.watches, hc, by rw [h.cfr], h.act hb.search.act, h.xinv,
    by rw [hS.levels]; exact hb.search.levelsEmpty, by rw [hS.shrinkable]; exact hb.search.shrinkEmpty, by rw [h.cfr],
    by rw [hS.analyzed]; exact hb.search.anaEmpty⟩
  · unfold InvS; rw [hS.invSAt, hS.propagate]; exact hb.search.invS d ((hS.inDB d).mp hd)
  · rw [hS.propagate, hb.prop]; simp [trailL, hS.asg]
  · intro hf; apply hb.flags; unfold Flagged at *; rw [← eo, ← eoor, ← enp]; exact hf

theorem LitPhase.sz {base s : Solver} {P : List (Literal Nat)} (h : LitPhase base s P) : SzMono s base := by
  have e := h.cfr
  exact SzMono.of_eq (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e]) h.msize (by rw [e])
    (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e])

/-- The clause buffer at the end of a clause that is neither satisfied nor trivial is implied by `F`
  through a map `ι` agreeing with the import map. -/
theorem LitPhase.implied {F : CNF Nat} {ι : Nat → Nat} {base s : Solver} {c : CNF.Clause Nat}
    (hb : ImpBase (PhiF ι F) base) (h : LitPhase base s c.literals.reverse) (hag : Agree ι base)
    (hcF : c ∈ F.clauses.toList) (hns : s.clauseSatisfied = false ∧ s.clauseTrivial = false) :
    Implied (PhiF ι F) s.clause.view := by
  intro β hβ
  obtain ⟨l, hl, hv⟩ := hβ c hcF
  have hl' := List.mem_reverse.mpr hl
  have e : base.cnfLit l = impLit ι l := cnfLit_of_agree hag (h.imp l hl')
  rcases h.cover l hl' with e' | ⟨hf, h0⟩ | e' | e'
  · exact ⟨_, e', by rw [e]; exact hv⟩
  · exfalso
    have hcore := hb.search.inv.core
    have hnt : base.IsTrue (NOT (base.cnfLit l)) := by
      have := (hcore.valCons (NOT (base.cnfLit l))).1; rw [NOT_NOT] at this; exact this.mpr hf
    obtain ⟨y, hy, hyv⟩ := hb.search.inv.roots _ hnt (by rw [hcore.lvlVar]; exact h0) β hβ
    simp at hy; subst hy
    rw [litVal_NOT, e, hv] at hyv; simp at hyv
  · rw [hns.1] at e'; simp at e'
  · rw [hns.2] at e'; simp at e'

theorem assign_nf (s : Solver) (p : Bool) (k : UInt32) (bb : Bool) (x : Lit) (rr : UInt32) :
    (s.assign p k bb x rr).overflowed = s.overflowed ∧ (s.assign p k bb x rr).outOfResources = s.outOfResources ∧
    (s.assign p k bb x rr).notPorted = s.notPorted := by
  have := assign_anaSide s p k bb x rr
  simp only [anaSide, Prod.mk.injEq] at this
  exact ⟨this.2.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Root-level propagation after adding a unit. -/
theorem body_propagate {Φ : (Nat → Bool) → Prop} {base s u : Solver} {c : CNF.Clause Nat} (hu : SInv Φ u)
    (hinv : ∀ d, u.InDB d → u.InvS d) (hlev : u.level = 0) (hclean : ∀ i b, AnaBit b → u.abit i b = false)
    (hflg : Flg u = Flg base) (hnf : ¬ Flagged u)
    (hmono : IrrMono base u) (hcov : CovC u c) (hcl : u.clause = s.clause) (hmk : u.marks = s.marks)
    (hil : u.importLit = s.importLit) (hib0 : u.importBits = s.importBits)
    (hll : u.lastLearned = base.lastLearned) (hact' : ActInv u) (hsz : SzMono u s) (hxu : XInv base → XInv u)
    (hlvu : u.levels.size = 0) (hshu : u.shrinkable.size = 0) (hfrU : u.firstReducible = base.firstReducible)
    (hanu : u.analyzed.size = 0) :
    BodyOut Φ base s u.searchPropagateG.1 c := by
  have sp := searchPropagate_spec hu hinv
  have hlvs := searchPropagate_levels hu hinv
  have hshv := searchPropagate_shrinkable hu hinv
  have hanv := searchPropagate_analyzed hu hinv
  have hliP := searchPropagate_li u
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := searchPropagate_side hu hinv
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := searchPropagate_nf hu hinv
  have hib := searchPropagate_importBits hu hinv
  have hex := searchPropagate_exportMap hu hinv
  have hxt := searchPropagate_extend hu hinv
  obtain ⟨hx1, hx2, hx3⟩ := searchPropagate_ext4 hu hinv
  have hsz' := searchPropagate_sz hu hinv
  have hcov' : CovC u.searchPropagateG.1 c :=
    hcov.mono sp.db.irrMono hu.core sp.inv.core (fun l _ => by rw [cnfLit_congr sp.importLit])
  generalize hR : u.searchPropagateG = R at sp q1 q2 q3 q4 q5 q6 n1 n2 n3 n4 n5 hib hex hxt hx1 hx2 hx3 hcov' hsz' hliP hlvs hshv hanv
  obtain ⟨w, res⟩ := R
  simp only at sp q1 q2 q3 q4 q5 q6 n1 n2 n3 n4 n5 hib hex hxt hx1 hx2 hx3 hcov' hsz' hliP hlvs hshv hanv ⊢
  refine ⟨by rw [q1, hcl], by rw [n4, hmk], by rw [sp.importLit, hil], by rw [hib, hib0], ?_⟩
  cases res with
  | some cr =>
    left
    obtain ⟨g1, -, -, -, g5, -⟩ := sp.some cr rfl
    have hl0 : w.level = 0 := by rw [sp.level, hlev]
    exact ⟨g5 hl0, root_conflict_unsat sp.inv g1 hl0⟩
  | none =>
    right; right
    obtain ⟨p1, p2⟩ := sp.none rfl
    have hflg' : Flg w = Flg u := by
      simp only [Flg, sp.options, q5 rfl, q2, q3, sp.importLit, hib, sp.vars, hex, hxt, hx1, hx2, hx3]
    refine ⟨⟨sp.inv, p2, p1, by rw [sp.level, hlev], clean_of_bits q4 hclean, hflg'.trans hflg, ?_,
      hmono.trans sp.db.irrMono, hcov', n5.trans hll, hact'.of_step sp.act sp.vars sp.db hxt sp.importLit hib,
      fun hx => (hxu hx).of_dbrel sp.db hliP, by rw [hlvs]; exact hlvu, by rw [hshv]; exact hshu,
      (congrArg Prod.snd hliP).trans hfrU, by rw [hanv]; exact hanu⟩, hsz'.trans hsz⟩
    intro hf; apply hnf; unfold Flagged at *; rw [n1, n2, n3] at hf; exact hf

theorem body_unit {Φ : (Nat → Bool) → Prop} {base s : Solver} {c : CNF.Clause Nat} (hb : ImpBase Φ base)
    (h : LitPhase base s c.literals.reverse) (himp0 : Implied Φ s.clause.view)
    (hactC : ∀ x ∈ s.clause.view, actF base.flags (IDX x).toNat = true) (h1 : s.clause.size = 1) :
    BodyOut Φ base s (if (s.originalUnit s.clause.back!).level == 0 then (s.originalUnit s.clause.back!).searchPropagateG.1
      else s.originalUnit s.clause.back!) c := by
  have hS := h.same
  have hs : SInv Φ s := hS.sinv hb.search.inv
  have hview : s.clause.view = [s.clause.back!] := by
    apply List.ext_getElem (by simp [h1])
    intro i h1' h2'; simp at h1' h2'; subst h2'
    simp [U32Vec.back!, h1, U32Vec.get!_eq_view]
  generalize hx : s.clause.back! = x at hview ⊢
  have hxm : x ∈ s.clause.view := by rw [hview]; simp
  obtain ⟨hxT, hxF⟩ := h.unas x hxm
  obtain ⟨l, hl, hxl⟩ := h.buf x hxm
  have hxv : base.ValidLit x := by rw [hxl]; exact cnfLit_valid hb.search.imp (h.imp l hl)
  have hxv' : s.ValidLit x := by unfold ValidLit at *; rw [hS.vars]; exact hxv
  have hun : ¬ s.IsTrue x ∧ ¬ s.IsFalse x := by unfold IsTrue IsFalse; rw [hS.asg]; exact ⟨hxT, hxF⟩
  have himp : Implied Φ [x] := by rw [← hview]; exact himp0
  have hu_eq : s.originalUnit x = s.assign s.probing 0 false x UNIT_REASON := rfl
  rw [hu_eq]
  obtain ⟨a1, a2, a3, a4⟩ := assign_sinv hs (probing := s.probing) (k := 0) (bb := false) (rr := UNIT_REASON)
    (hnd := fun h0 => absurd rfl h0)
    hxv' hun (by simp) (fun h0 => absurd rfl h0) (fun _ => himp)
  have hlev : (s.assign s.probing 0 false x UNIT_REASON).level = 0 := by rw [a3.level]; show s.level = 0; rw [hS.level, hb.level]
  rw [ite_eq_left (by simp [hlev])]
  have hsinvS : ∀ d, s.InDB d → s.InvS d := fun d hd => by
    unfold InvS; rw [hS.invSAt, hS.propagate]; exact hb.search.invS d ((hS.inDB d).mp hd)
  have hasg : (s.assign s.probing 0 false x UNIT_REASON).asg = s.asg.assign s.probing 0 false x UNIT_REASON := by
    rw [a3.asg]; rfl
  obtain ⟨nf1, nf2, nf3⟩ := assign_nf s s.probing 0 false x UNIT_REASON
  obtain ⟨ef, eo, eoor, enp, -⟩ := h.flags
  have hTx : (s.assign s.probing 0 false x UNIT_REASON).IsTrue x := by
    unfold IsTrue; rw [hasg]; exact (assign_isTrue (s := s) (probing := s.probing) (level := 0) (binary := false)
      (reason := UNIT_REASON) hs.core.sizes hxv' x).mpr (Or.inl rfl)
  have hLx : (s.assign s.probing 0 false x UNIT_REASON).lvl x = 0 := by
    have := assign_lvl (s := s) (probing := s.probing) (level := 0) (binary := false) (reason := UNIT_REASON)
      hs.core.sizes hxv' x
    rw [ite_eq_left rfl] at this
    show ((s.assign s.probing 0 false x UNIT_REASON).asg.aLevel.get! (IDX x).toNat).toNat = 0
    rw [hasg]; exact this
  have hflgA : Flg (s.assign s.probing 0 false x UNIT_REASON) = Flg s := flg_of_anaSide (assign_anaSide _ _ _ _ _ _)
  have hilA : (s.assign s.probing 0 false x UNIT_REASON).importLit = s.importLit := Flg.importLit hflgA
  have hibA : (s.assign s.probing 0 false x UNIT_REASON).importBits = s.importBits := Flg.importBits hflgA
  have hnv : nvF s.flags s.asg (IDX x).toNat = false := by
    unfold nvF; rw [show actF s.flags (IDX x).toNat = true by rw [ef]; exact hactC x hxm]; rfl
  apply body_propagate a1
  · intro d hd
    have hd' : s.InDB d := (inDB_congr (by rw [a3.watches]; rfl) (by rw [a3.arena]; rfl) d).mp hd
    unfold InvS; rw [a4]; exact a2 _ d hs.levelOK.propLe (hsinvS d hd')
  · exact hlev
  · intro i b hb'
    have := clean_of_bits (s := s) (t := s.assign s.probing 0 false x UNIT_REASON)
      (by rw [hasg]; exact assign_bitsShrink _ _ _ _ _ _)
      (fun i b hb' => by unfold abit abits; rw [hS.asg]; exact hb.search.clean i b hb')
    exact this i b hb'
  · exact hflgA.trans h.flg
  · intro hf; apply hb.flags; unfold Flagged at *; rw [nf1, nf2, nf3, eo, eoor, enp] at hf; exact hf
  · exact (IrrMono.of_eq hS.asg hS.arena hS.watches).trans (assign_irrMono hs.core hxv' hun)
  · exact Or.inr (Or.inl ⟨l, List.mem_reverse.mp hl, by
      rw [cnfLit_congr hilA, cnfLit_congr h.eqs.2.2.1, ← hxl]; exact ⟨hTx, hLx⟩⟩)
  · have := assign_anaSide s s.probing 0 false x UNIT_REASON
    simp only [anaSide, Prod.mk.injEq] at this; exact this.1
  · exact assign_marks _ _ _ _ _ _
  · exact hilA
  · exact hibA
  · rw [assign_lastLearned]; rw [h.cfr]
  · exact (h.act hb.search.act).assign hs.core hxv' hun hnv _ _ _ _
  · exact assign_sz _ _ _ _ _ _
  · exact fun hx => (h.xinv hx).congr (s := s) (assign_arena _ _ _ _ _ _) (assign_watches _ _ _ _ _ _)
      (assign_lkey _ _ _ _ _ _)
  · rw [assign_levels, hS.levels]; exact hb.search.levelsEmpty
  · rw [assign_shrinkable, hS.shrinkable]; exact hb.search.shrinkEmpty
  · rw [assign_firstReducible]; rw [h.cfr]
  · rw [assign_analyzed, hS.analyzed]; exact hb.search.anaEmpty

theorem newOriginalClause_eq (s : Solver) (h0 : s.asg.values.get! (s.clause.get! 0).toNat = 0)
    (h1 : s.asg.values.get! (s.clause.get! 1).toNat = 0) :
    s.newOriginalClause = s.newClause true false 0 s.clause := by
  unfold newOriginalClause
  dsimp only
  rw [sortLiterals_unassigned _ _ _ _ _ _ h0 (by simpa using h1)]

theorem newBinary_quiet (s : Solver) (o : Bool) (a b : Lit) :
    Quiet (s.newBinaryClauseAux o true a b) (s.watchBinary a b) := by
  unfold newBinaryClauseAux
  simp only [ite_true]
  exact (incClause_quiet _ _ _ _).trans ((markAddedLiteral_quiet _ _).trans (markAddedLiteral_quiet _ _))

theorem markAddedLiteral_marks (t : Solver) (lit : Lit) : (t.markAddedLiteral lit).marks = t.marks := rfl
theorem incClause_marks (t : Solver) (o r b : Bool) : (t.incClause o r b).marks = t.marks := rfl
theorem incClause_flags (t : Solver) (o r b : Bool) : (t.incClause o r b).flags = t.flags := rfl
theorem watchBinary_marks (t : Solver) (a b : Lit) : (t.watchBinary a b).marks = t.marks := rfl

theorem newBinary_marks (s : Solver) (o : Bool) (a b : Lit) : (s.newBinaryClauseAux o true a b).marks = s.marks := by
  unfold newBinaryClauseAux; simp only [ite_true]
  rw [incClause_marks, markAddedLiteral_marks, markAddedLiteral_marks, watchBinary_marks]

theorem newBinary_flags (s : Solver) (o : Bool) (a b : Lit) :
    (s.newBinaryClauseAux o true a b).flags = (((s.watchBinary a b).markAddedLiteral a).markAddedLiteral b).flags := by
  unfold newBinaryClauseAux; simp only [ite_true]; rw [incClause_flags]

theorem Quiet.symm' {t s : Solver} (h : Quiet t s) : Quiet s t :=
  ⟨⟨h.same.asg.symm, h.same.arena.symm, h.same.watches.symm, h.same.delayed.symm, h.same.vars.symm,
    h.same.level.symm, h.same.frameTrail.symm, h.same.propagate.symm, h.same.options.symm, h.same.frameDecision.symm,
    h.same.frameUsed.symm, h.same.levels.symm, h.same.shrinkable.symm, h.same.analyzed.symm⟩, h.ana.symm,
    h.marks.symm, h.ll.symm, h.act.symm, h.units.symm, ⟨h.hq.1.symm, h.hq.2.1.symm, h.hq.2.2.1.symm, h.hq.2.2.2.symm⟩⟩

theorem assigned_of_var {s : Solver} (hc : s.Core) (x : Lit) (h : s.asg.values.get! (2 * (IDX x).toNat) ≠ 0) :
    s.IsTrue x ∨ s.IsFalse x := by
  have key : IDX x * 2 = x ∨ IDX x * 2 = NOT x := by unfold IDX NOT; bv_k
  have hm : (IDX x * 2).toNat = 2 * (IDX x).toNat := by
    rw [UInt32.toNat_mul]; have := IDX_toNat x; have := x.toNat_lt; simp; omega
  rw [← hm] at h
  rcases key with e | e
  · rw [e] at h
    rcases hc.domain x.toNat with d | d | d
    · exact absurd d h
    · exact Or.inl d
    · exact Or.inr d
  · rw [e] at h
    rcases hc.domain (NOT x).toNat with d | d | d
    · exact absurd d h
    · right; have := (hc.valCons (NOT x)).1; rw [NOT_NOT] at this; exact this.mp d
    · left; exact (hc.valCons x).1.mpr d

/-- The assignment logic after adding a clause with two unassigned watches does nothing. -/
theorem addTail_unassigned (t : Solver) (isize : Nat) (res : Ref) (h0 : t.value (t.clause.get! 0) = 0)
    (h1 : t.value (t.clause.get! 1) = 0) : t.addTail isize res = t := by
  unfold addTail
  simp only [h0, h1]
  rfl

/-- The part of `addClauseBodyP` after activating the clause literals. -/
def bodyTail (s : Solver) : Solver :=
  if s.clause.size == 0 then { s with inconsistent := true }
  else if s.clause.size == 1 then
    if (s.originalUnit s.clause.back!).level == 0 then (s.originalUnit s.clause.back!).searchPropagateG.1
    else s.originalUnit s.clause.back!
  else s.newOriginalClause.2.addTail s.clause.size s.newOriginalClause.1

theorem addClauseBody_eq (s : Solver) (h1 : s.inconsistent = false) (h2 : ¬ Flagged s)
    (h3 : s.clauseSatisfied = false) (h4 : s.clauseTrivial = false) :
    s.addClauseBodyP = bodyTail (s.activateLiteralsP s.clause.toArray) := by
  unfold addClauseBodyP
  rw [ite_eq_right (by simp [h1]), ite_eq_right (by intro hf; apply h2; unfold Flagged; simpa [or_assoc] using hf),
    ite_eq_right (by simp [h3]), ite_eq_right (by simp [h4])]
  rfl

/-- Adding a clause of active, unassigned literals. -/
theorem body_main {Φ : (Nat → Bool) → Prop} {base s : Solver} {c : CNF.Clause Nat} (hb : ImpBase Φ base)
    (h : LitPhase base s c.literals.reverse) (himp : Implied Φ s.clause.view)
    (hactC : ∀ x ∈ s.clause.view, actF base.flags (IDX x).toNat = true) :
    BodyOut Φ base s (bodyTail s) c := by
  have hS := h.same
  obtain ⟨ef, eo, eoor, enp, ei⟩ := h.flags
  have hcore := hb.search.inv.core
  unfold bodyTail
  by_cases h0 : s.clause.size = 0
  · rw [ite_eq_left (by simp [h0])]
    refine ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, ?_⟩⟩
    rintro ⟨β, hβ⟩
    have hv : s.clause.view = [] := by apply List.eq_nil_of_length_eq_zero; simp [h0]
    obtain ⟨x, hx, _⟩ := himp β hβ
    rw [hv] at hx; simp at hx
  rw [ite_eq_right (by simpa using h0)]
  by_cases h1 : s.clause.size = 1
  · rw [ite_eq_left (by simp [h1])]
    exact body_unit hb h himp hactC h1
  rw [ite_eq_right (by simpa using h1)]
  have h2 : 2 ≤ s.clause.size := by omega
  -- the clause literals: valid, unassigned, distinct, active
  have hmem : ∀ i, i < s.clause.size → s.clause.get! i ∈ s.clause.view := fun i hi => U32Vec.get!_mem_view _ _ hi
  have hval : ∀ x ∈ s.clause.view, s.ValidLit x := by
    intro x hx
    obtain ⟨l, hl, hxl⟩ := h.buf x hx
    have := cnfLit_valid hb.search.imp (h.imp l hl)
    unfold ValidLit at *; rw [hS.vars, hxl]; exact this
  have hun : ∀ x ∈ s.clause.view, s.asg.values.get! x.toNat = 0 := by
    intro x hx
    obtain ⟨hT, hF⟩ := h.unas x hx
    rw [hS.asg]
    rcases hcore.domain x.toNat with d | d | d
    · exact d
    · exact absurd d hT
    · exact absurd d hF
  have hs : SInv Φ s := hS.sinv hb.search.inv
  have hsinvS : ∀ d, s.InDB d → s.InvS d := fun d hd => by
    unfold InvS; rw [hS.invSAt, hS.propagate]; exact hb.search.invS d ((hS.inDB d).mp hd)
  have hnotF : ∀ x ∈ s.clause.view, ¬ s.IsFalse x := fun x hx => by unfold IsFalse; rw [hun x hx]; decide
  have hactS' : ∀ x ∈ s.clause.view, actF s.flags (IDX x).toNat = true := fun x hx => by rw [ef]; exact hactC x hx
  have hcovL : ∀ (t : Solver), t.importLit = s.importLit → ∀ x ∈ s.clause.view,
      (∃ l ∈ c.literals, x = t.cnfLit l) ∨ False := by
    intro t ht x hx; obtain ⟨l, hl, e⟩ := h.buf x hx
    exact Or.inl ⟨l, List.mem_reverse.mp hl, by rw [cnfLit_congr ht, cnfLit_congr h.eqs.2.2.1]; exact e⟩
  rw [newOriginalClause_eq s (hun _ (hmem 0 (by omega))) (hun _ (hmem 1 (by omega)))]
  unfold newClause
  have hw : s.watching = true := by rw [Flg.watching h.flg]; exact hb.search.watching
  have hmono0 : IrrMono base s := IrrMono.of_eq hS.asg hS.arena hS.watches
  have hfl0 : Flg s = Flg base := h.flg
  by_cases hb2 : s.clause.size = 2
  · simp only [hb2, beq_self_eq_true, ite_true]
    have hv2 := view_two s.clause hb2
    generalize ha : s.clause.get! 0 = a at hv2 ⊢
    generalize hbb : s.clause.get! 1 = b at hv2 ⊢
    have hva : s.ValidLit a := hval a (by rw [hv2]; simp)
    have hvb : s.ValidLit b := hval b (by rw [hv2]; simp)
    have hab : a ≠ b := by have := h.nodup; rw [hv2] at this; simpa using this
    have himp2 : Implied Φ [a, b] := by rw [← hv2]; exact himp
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := newBinaryClause_spec hs hva hvb hab himp2
    have hq : Quiet (s.newBinaryClauseAux true true a b) (s.newBinaryClauseAux false true a b) :=
      (newBinary_quiet s true a b).trans (newBinary_quiet s false a b).symm'
    have hmk := newBinary_marks s true a b
    generalize s.newBinaryClauseAux false true a b = t0 at n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 hq
    have hfl := newBinary_flags s true a b
    have hszB := newBinaryClauseAux_sz s true true a b
    generalize hT : s.newBinaryClauseAux true true a b = t at hq hmk hfl hszB ⊢
    have hTS := hq.same
    have hcl : t.clause = s.clause := by
      have := hq.ana.trans n5; simp only [anaSide, Prod.mk.injEq] at this; exact this.1
    have hta : t.asg = s.asg := hTS.asg.trans n4
    have hu0 : t.value (t.clause.get! 0) = 0 := by unfold value; rw [hta, hcl, ha]; exact hun a (by rw [hv2]; simp)
    have hu1 : t.value (t.clause.get! 1) = 0 := by unfold value; rw [hta, hcl, hbb]; exact hun b (by rw [hv2]; simp)
    rw [addTail_unassigned t _ _ hu0 hu1]
    have hactT : ActInv t := by
      have e1 : actF t.flags = actF s.flags := by rw [← hT]; exact actF_newBinaryClauseAux s true true a b
      have e1x : fxS t.flags = fxS s.flags := by rw [← hT]; exact fxS_newBinaryClauseAux s true true a b
      obtain ⟨k1, k2, k3⟩ := hq_newBinaryClauseAux s true true a b
      rw [hT] at k1 k2 k3
      exact (h.act hb.search.act).of_db e1 hta (hTS.vars.trans n9) k1 k2 k3 e1x
        (by rw [← hT]; exact ukey_newBinaryClauseAux s true true a b) (fun d hd => by
        rcases (n2 d).mp ((hTS.inDB d).mp hd) with hold | rfl | rfl
        · exact Or.inl hold
        · right; intro x hx; simp at hx
          rcases hx with rfl | rfl
          · exact hactS' _ (by rw [hv2]; simp)
          · exact hactS' _ (by rw [hv2]; simp)
        · right; intro x hx; simp at hx
          rcases hx with rfl | rfl
          · exact hactS' _ (by rw [hv2]; simp)
          · exact hactS' _ (by rw [hv2]; simp))
    have hflT : Flg t = Flg s := (flg_of_anaSide hq.ana).trans (flg_of_anaSide n5)
    have hxT : XInv base → XInv t := fun hx => by
      have hxs := h.xinv hx
      have hnt : NoTaut [a, b] := by rw [← hv2]; exact h.noTaut
      have hta : t.arena = s.arena := by rw [← hT]; exact (newBinaryClauseAux_aux s true true a b).2.2
      refine hxs.of_new (anaSide_li (hq.ana.trans n5)) (LiveSub.of_arena hta)
        (fun x hx => by unfold refsL at *; rw [hta]; exact hx) (fun d hd => ?_) (rsn_of_arena hta)
      · rcases (n2 d).mp ((hTS.inDB d).mp hd) with hold | rfl | rfl
        · exact Or.inl hold
        · exact Or.inr hnt
        · exact Or.inr (hnt.perm (List.Perm.swap a b []))
    have hilT : t.importLit = s.importLit := Flg.importLit hflT
    have hibT : t.importBits = s.importBits := Flg.importBits hflT
    refine ⟨hcl, hmk, hilT, hibT, Or.inr (Or.inr ⟨⟨hTS.sinv n1, fun d hd => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      by rw [← hT, (newBinaryClauseAux_aux s true true a b).2.1]; rw [h.cfr], hactT, hxT,
      by rw [anaSide_levels (hq.ana.trans n5), h.same.levels]; exact hb.search.levelsEmpty, by rw [anaSide_shrinkable (hq.ana.trans n5), h.same.shrinkable]; exact hb.search.shrinkEmpty,
      (congrArg Prod.snd (anaSide_li (hq.ana.trans n5))).trans (by rw [h.cfr]),
      by rw [anaSide_analyzed (hq.ana.trans n5), h.same.analyzed]; exact hb.search.anaEmpty⟩, hszB⟩)⟩
    · have hd0 := (hTS.inDB d).mp hd
      unfold InvS; rw [invSAt_congr hta (hTS.frameTrail.trans n8), hTS.propagate, n7]
      rcases (n2 d).mp hd0 with hold | rfl | rfl
      · exact hsinvS d hold
      · exact invSAt_unassigned_second (hnotF b (by rw [hv2]; simp))
      · exact invSAt_unassigned_second (hnotF a (by rw [hv2]; simp))
    · rw [hTS.propagate, n7, hS.propagate, hb.prop]; simp [trailL, hta, hS.asg]
    · rw [hTS.level, n6, hS.level, hb.level]
    · intro i bb hbb'; unfold abit abits; rw [hta, hS.asg]; exact hb.search.clean i bb hbb'
    · exact ((flg_of_anaSide hq.ana).trans (flg_of_anaSide n5)).trans hfl0
    · intro hf; apply hb.flags
      have e := hq.ana.trans n5; simp only [anaSide, Prod.mk.injEq] at e
      unfold Flagged at *
      rw [e.2.2.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, eo, eoor, enp] at hf
      exact hf
    · exact (hmono0.trans n11).trans (IrrMono.of_eq hTS.asg hTS.arena hTS.watches)
    · refine Or.inr (Or.inr ⟨[a, b], Or.inr ⟨a, b, ?_, rfl⟩, fun x hx => ?_⟩)
      · unfold BinWatched entries watchesOf at *; rw [hTS.watches]; exact n3
      · exact Or.inl (by rcases hcovL t hilT x (by rw [hv2]; exact hx) with e | e; exact e; exact absurd e id)
  · simp only [show (s.clause.size == 2) = false by simpa using hb2, Bool.false_eq_true, ite_false]
    have h3 : 3 ≤ s.clause.size := by omega
    have hszL := newLargeClause_sz s hw true false 0 s.clause
    have hactF := actF_newLargeClause s true false 0 s.clause hw
    have hfxL := fxS_newLargeClause s true false 0 s.clause hw
    have hqL := hq_newLargeClause s true false 0 s.clause hw
    generalize hal : s.arena.allocate false 0 s.clause = A
    obtain ⟨o, ab⟩ := A
    cases o with
    | none =>
      have e : s.newLargeClause true false 0 s.clause = (INVALID_REF, { s with arena := ab, outOfResources := true }) := by
        unfold newLargeClause; simp only [hal]
      rw [e]
      dsimp only
      rw [addTail_unassigned _ _ _ (by unfold value; exact hun _ (hmem 0 (by omega)))
        (by unfold value; exact hun _ (hmem 1 (by omega)))]
      exact ⟨rfl, rfl, rfl, rfl, Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), by rw [ei, hb.incons]⟩)⟩
    | some res =>
      have hres : (s.newLargeClause true false 0 s.clause).1 = res := by
        rw [newLargeClause_eqG s true false 0 s.clause ab res hal hw]
      have hok : (s.newLargeClause true false 0 s.clause).1 ≠ INVALID_REF := by
        rw [hres]
        have hA := Arena.allocate_alloc hs.layout hal
        intro e
        have href := hA.ref
        have hbd := hs.layout.bound
        rw [e] at href; unfold INVALID_REF at href; simp at href; omega
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ :=
        newLargeClause_specG hs hw true false 0 s.clause h3 h.nodup hval himp hok
      have hllT : (s.newLargeClause true false 0 s.clause).2.lastLearned = s.lastLearned := by
        rw [newLargeClause_eqG s true false 0 s.clause ab res hal hw]
        exact (nlcTailG_quiet _ _ _ _ _).1.ll
      rw [hres] at g2 g3 g4
      have hkL := ukey_newLargeClause s true false 0 s.clause hw
      have gx := newLargeClause_xinv hs hw true false 0 s.clause h3 h.nodup hval hok
      generalize s.newLargeClause true false 0 s.clause = R at g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 hszL hres hllT hactF hfxL hqL hkL gx ⊢
      obtain ⟨r, t⟩ := R
      simp only at hres g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 hszL hllT hactF hfxL hqL hkL ⊢
      subst hres
      unfold nlcK at g7
      have hcl : t.clause = s.clause := by have := g7; simp only [anaSide, Prod.mk.injEq] at this; exact this.1
      have hu0 : t.value (t.clause.get! 0) = 0 := by unfold value; rw [g6, hcl]; exact hun _ (hmem 0 (by omega))
      have hu1 : t.value (t.clause.get! 1) = 0 := by unfold value; rw [g6, hcl]; exact hun _ (hmem 1 (by omega))
      rw [addTail_unassigned t _ _ hu0 hu1]
      have hFlL : Flg t = Flg s := (flg_of_anaSide g7).trans (by rw [ite_eq_right (by simp)]; rfl)
      have hvars : t.vars = s.vars := Flg.vars hFlL
      have hilL : t.importLit = s.importLit := Flg.importLit hFlL
      have hibL : t.importBits = s.importBits := Flg.importBits hFlL
      refine ⟨hcl, g12, hilL, hibL, Or.inr (Or.inr ⟨⟨g1, fun d hd => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        by rw [hllT]; rw [h.cfr], (h.act hb.search.act).of_db hactF g6 hvars hqL.1 hqL.2.1 hqL.2.2 hfxL hkL (fun d hd => by
          rcases (g5 d).mp hd with hold | rfl
          · exact Or.inl hold
          · right; intro x hx; exact hactS' x hx), fun hx => gx (h.xinv hx) h.noTaut,
        by rw [(anaSide_levels g7).trans (by rw [ite_eq_right (by simp)]), h.same.levels]
           exact hb.search.levelsEmpty, by rw [(anaSide_shrinkable g7).trans (by rw [ite_eq_right (by simp)]), h.same.shrinkable]; exact hb.search.shrinkEmpty,
        (congrArg Prod.snd (anaSide_li g7)).trans (by rw [ite_eq_right (by simp)]; show s.firstReducible = _; rw [h.cfr]),
        by rw [(anaSide_analyzed g7).trans (by rw [ite_eq_right (by simp)]), h.same.analyzed]; exact hb.search.anaEmpty⟩, hszL⟩)⟩
      · unfold InvS; rw [invSAt_congr g6 g10, g9]
        rcases (g5 d).mp hd with hold | rfl
        · exact hsinvS d hold
        · exact invSAt_of_watches fun w0 w1 rest hc =>
            ⟨hnotF w0 (by rw [hc]; simp), hnotF w1 (by rw [hc]; simp)⟩
      · rw [g9, hS.propagate, hb.prop]; simp [trailL, g6, hS.asg]
      · rw [g8, hS.level, hb.level]
      · intro i bb hbb'; unfold abit abits; rw [g6, hS.asg]; exact hb.search.clean i bb hbb'
      · exact (flg_of_anaSide g7).trans hfl0
      · intro hf; apply hb.flags
        have e := g7; simp only [anaSide, Prod.mk.injEq] at e
        unfold Flagged at *
        rw [e.2.2.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, eo, eoor, enp] at hf
        exact hf
      · exact hmono0.trans g13
      · refine Or.inr (Or.inr ⟨s.clause.view, Or.inl ⟨r, g2, g4, g3.symm⟩, fun x hx => ?_⟩)
        rcases hcovL t hilL x hx with e | e
        · exact Or.inl e
        · exact absurd e id

theorem addClauseBody_spec {Φ : (Nat → Bool) → Prop} {N : Nat} {base s : Solver} {c : CNF.Clause Nat}
    (hb : ImpBase Φ base) (hst : ImpStruct N base) (h : LitPhase base s c.literals.reverse)
    (himp : s.clauseSatisfied = false → s.clauseTrivial = false → Implied Φ s.clause.view) :
    BodyOut Φ base s s.addClauseBodyP c := by
  have hS := h.same
  obtain ⟨_, eo, eoor, enp, ei⟩ := h.flags
  have hnf : ¬ Flagged s := by intro hf; apply hb.flags; unfold Flagged at *; rw [← eo, ← eoor, ← enp]; exact hf
  have hi : s.inconsistent = false := by rw [ei, hb.incons]
  by_cases hsat : s.clauseSatisfied = true
  · unfold addClauseBodyP
    rw [ite_eq_right (by simp [hi]), ite_eq_right (by intro hf; apply hnf; unfold Flagged; simpa [or_assoc] using hf),
      ite_eq_left hsat]
    obtain ⟨l, hl, hr⟩ := h.sat hsat
    refine ⟨rfl, rfl, rfl, rfl, Or.inr (Or.inr ⟨h.good hb c (Or.inr (Or.inl ⟨l, List.mem_reverse.mp hl, ?_⟩)),
      SzMono.refl _⟩)⟩
    rw [cnfLit_congr h.eqs.2.2.1]; unfold RootTrue IsTrue lvl at *; rw [hS.asg]; exact hr
  by_cases htr : s.clauseTrivial = true
  · unfold addClauseBodyP
    rw [ite_eq_right (by simp [hi]), ite_eq_right (by intro hf; apply hnf; unfold Flagged; simpa [or_assoc] using hf),
      ite_eq_right hsat, ite_eq_left htr]
    obtain ⟨v, h1, h2⟩ := h.triv htr
    exact ⟨rfl, rfl, rfl, rfl, Or.inr (Or.inr ⟨h.good hb c (Or.inl ⟨v, List.mem_reverse.mp h1, List.mem_reverse.mp h2⟩),
      SzMono.refl _⟩)⟩
  have hns : s.clauseSatisfied = false ∧ s.clauseTrivial = false := ⟨by simpa using hsat, by simpa using htr⟩
  rw [addClauseBody_eq s hi hnf hns.1 hns.2]
  have himp' := himp hns.1 hns.2
  -- the clause literals are valid and unassigned
  have hL : ∀ x ∈ s.clause.toArray.toList, base.ValidLit x ∧ asgF base.asg (IDX x).toNat = false := by
    intro x hx
    have hxv : x ∈ s.clause.view := by
      have e : s.clause.toArray.toList = s.clause.view := by simp [U32Vec.toArray, U32Vec.view]
      rw [← e]; exact hx
    obtain ⟨hT, hF⟩ := h.unas x hxv
    obtain ⟨l, hl, hxl⟩ := h.buf x hxv
    exact ⟨by rw [hxl]; exact cnfLit_valid hb.search.imp (h.imp l hl), asgF_of_unassigned hb.search.inv.core ⟨hT, hF⟩⟩
  have hLv : ∀ x, x ∈ s.clause.toArray.toList ↔ x ∈ s.clause.view := by
    intro x
    have e : s.clause.toArray.toList = s.clause.view := by simp [U32Vec.toArray, U32Vec.view]
    rw [e]
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := activate_fold s.clause.toArray.toList base hb hst hL
  -- activation commutes with the clause buffer
  obtain ⟨M, C, a, b, cc, hsE⟩ : ∃ M C a b cc, s = cfrU base M C a b cc := ⟨_, _, _, _, _, h.cfr⟩
  unfold activateLiteralsP
  rw [← Array.foldl_toList]
  generalize s.clause.toArray.toList = LL at hL hLv k1 k2 k3 k4 k5 k6
  generalize hB1 : LL.foldl activateLiteralP base = base1 at k1 k2 k3 k4 k5 k6
  have e1 : LL.foldl activateLiteralP s = cfrU base1 M C a b cc := by rw [hsE, activateLiterals_cfr, hB1]
  rw [e1]
  have h1 : LitPhase base1 (cfrU base1 M C a b cc) c.literals.reverse :=
    h.rebase (MapExt.of_eq k3.importLit k3.importBits) k3.values k3.aLevel (by rw [k3.marks])
      (by rw [hsE])
  have hcl1 : (cfrU base1 M C a b cc).clause = s.clause := by rw [hsE]
  have himp1 : Implied Φ (cfrU base1 M C a b cc).clause.view := by rw [hcl1]; exact himp'
  have hactC1 : ∀ x ∈ (cfrU base1 M C a b cc).clause.view, actF base1.flags (IDX x).toNat = true := by
    intro x hx; rw [hcl1] at hx; exact k4 x ((hLv x).mpr hx)
  obtain ⟨o1, o2, o3, o4, o5⟩ := body_main k1 h1 himp1 hactC1
  have hflg1 : Flg base1 = Flg base := by
    simp only [Flg, k3.options, k3.inconsistent, k3.watching, k3.probing, k3.importLit, k3.importBits, k3.vars,
      k3.exportMap, k3.extend, k3.extended, k3.eliminated, k3.etrail]
  have hmono1 : IrrMono base base1 :=
    IrrMono.of_keep k3.arena k3.watches k3.aLevel (fun l hl _ => by unfold IsTrue at *; rw [k3.values]; exact hl)
  have hsz1 : SzMono (cfrU base1 M C a b cc) s := by
    have hz := activateLiterals_sz LL base
    rw [hB1] at hz
    rw [hsE]
    exact ⟨hz.size, hz.values, hz.aLevel, hz.aReason, hz.aBits, hz.watches, Nat.le_refl _, hz.flags, hz.qprev,
      hz.qnext, hz.hpos, hz.hsize⟩
  refine ⟨by rw [o1, hsE], by rw [o2, hsE], by rw [o3, hsE]; exact k3.importLit, by rw [o4, hsE]; exact k3.importBits, ?_⟩
  rcases o5 with o | o | ⟨g, gz⟩
  · exact Or.inl o
  · exact Or.inr (Or.inl o)
  · exact Or.inr (Or.inr ⟨g.rebase hflg1 hmono1 k3.ll (fun hx => hx.congr k3.arena k3.watches k3.li)
      (congrArg Prod.snd k3.li), gz.trans hsz1⟩)


/-- The outcome of `kissat_add (solver, 0)`. -/
def EndOut (Φ : (Nat → Bool) → Prop) (base s t : Solver) (c : CNF.Clause Nat) : Prop :=
  t.importLit = s.importLit ∧ t.importBits = s.importBits ∧
  ((t.inconsistent = true ∧ ¬ ∃ β, Φ β) ∨ (Flagged t ∧ t.inconsistent = false) ∨
   (ImpBase Φ t ∧ IrrMono base t ∧ CovC t c ∧ SzMono t s ∧ Flg t = Flg base))

theorem addClauseEnd_spec {Φ : (Nat → Bool) → Prop} {N : Nat} {base s : Solver} {c : CNF.Clause Nat}
    (hb : ImpBase Φ base) (hst : ImpStruct N base) (h : LitPhase base s c.literals.reverse)
    (himp : s.clauseSatisfied = false → s.clauseTrivial = false → Implied Φ s.clause.view) :
    EndOut Φ base s s.addClauseEndP c := by
  obtain ⟨o1, o2, o3, o4, o5⟩ := addClauseBody_spec hb hst h himp
  unfold addClauseEndP
  generalize s.addClauseBodyP = u at o1 o2 o3 o4 o5
  obtain ⟨M, e1, e2, e3⟩ := clearClauseMarks_zero u 0 (fun j hj => by
    rw [o2] at hj
    obtain ⟨x, hx, hjx⟩ := h.m2 j hj
    rw [← o1] at hx
    obtain ⟨q, hq, hqx⟩ := U32Vec.mem_view_pos _ _ hx
    exact ⟨q, Nat.zero_le _, hq, by rw [hqx]; exact hjx⟩)
  rw [e1]
  dsimp only
  generalize ht : ({ ({ u with marks := M } : Solver) with clause := u.clause.clear, clauseSatisfied := false, clauseTrivial := false, clauseShrink := false } : Solver) = t
  have hS : Same t u := by rw [← ht]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have tI : t.inconsistent = u.inconsistent := by rw [← ht]
  have tFl : (t.overflowed = u.overflowed ∧ t.outOfResources = u.outOfResources ∧ t.notPorted = u.notPorted) := by
    rw [← ht]; exact ⟨rfl, rfl, rfl⟩
  have tFlg : Flg t = Flg u := by rw [← ht]; rfl
  have til : t.importLit = u.importLit := by rw [← ht]
  have tib : t.importBits = u.importBits := by rw [← ht]
  refine ⟨by rw [til, o3], by rw [tib, o4], ?_⟩
  rcases o5 with hi | ⟨hf, hi⟩ | ⟨g, gz⟩
  · exact Or.inl ⟨by rw [tI]; exact hi.1, hi.2⟩
  · refine Or.inr (Or.inl ⟨?_, by rw [tI]; exact hi⟩)
    unfold Flagged at *; rw [tFl.1, tFl.2.1, tFl.2.2]; exact hf
  · right; right
    have hflg : Flg t = Flg base := tFlg.trans g.flg
    have hmono : IrrMono u t := IrrMono.of_eq hS.asg hS.arena hS.watches
    have hllt : ∀ i, i < t.lastLearned.size → t.lastLearned[i]! = INVALID_REF := by
      have e : t.lastLearned = base.lastLearned := by rw [← ht]; exact g.ll
      rw [e]; exact hb.llInv
    have hszT : SzMono t u := by rw [← ht]; exact SzMono.of_eq rfl rfl rfl rfl rfl rfl e2 rfl rfl rfl rfl
    refine ⟨⟨⟨hS.sinv g.inv, fun d hd => ?_, fun i b hb' => ?_, ?_, fun e => ?_, ?_, ?_,
        ⟨fun j => by rw [← ht]; exact e3 j, by
          rw [Flg.vars hflg, show t.marks = M by rw [← ht], e2, o2, h.msize]; exact hb.search.marks.2⟩,
        fun i hi hne => absurd (hllt i hi) hne,
        ActInv.of_key (s := u) (by rw [← ht]; exact actKey_eq rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) rfl rfl) g.act,
        (g.x hb.search.x).congr (s := u) (by rw [← ht]) (by rw [← ht]) (by rw [← ht]),
        by rw [← ht]; exact g.levelsEmpty, by rw [← ht]; exact g.shrinkEmpty, by rw [← ht]; exact g.anaEmpty,
        (h.cap hb).mono (hszT.trans gz) ((Flg.vars hflg).trans h.eqs.2.1.symm)⟩,
      by rw [hS.level]; exact g.level, by rw [hS.propagate, g.prop]; simp [trailL, hS.asg],
      fun j => by rw [← ht]; exact e3 j, by rw [← ht], by rw [← ht], by rw [← ht],
      by rw [tI]; exact Flg.inconsistent g.flg ▸ hb.incons, ?_, hllt, by rw [← ht]; exact g.fr.trans hb.fr⟩, g.mono.trans hmono,
      g.cov.mono hmono g.inv.core (hS.sinv g.inv).core (fun l _ => by rw [cnfLit_congr til]), hszT.trans gz, hflg⟩
    · unfold InvS; rw [hS.invSAt, hS.propagate]; exact g.invS d ((hS.inDB d).mp hd)
    · unfold abit abits; rw [hS.asg]; exact g.clean i b hb'
    · rw [← ht]; simp [U32Vec.clear, U32Vec.size_shrink]
    · rw [tI, Flg.inconsistent g.flg, hb.incons] at e; simp at e
    · rw [Flg.watching hflg]; exact hb.search.watching
    · exact hb.search.imp.flg hflg
    · intro hf; apply g.notFlagged; unfold Flagged at *; rw [tFl.1, tFl.2.1, tFl.2.2] at hf; exact hf

/-! ### One clause, for every map agreeing with the final import map -/

theorem ImpStruct.of_flg {N : Nat} {s t : Solver} (hs : ImpStruct N s) (hc : CapOK N t) (hf : Flg t = Flg s) :
    ImpStruct N t := by
  have e1 := Flg.importLit hf
  have e2 := Flg.importBits hf
  have e3 := Flg.vars hf
  have e4 := Flg.options hf
  have hI : ∀ e, t.Imported e ↔ s.Imported e := by intro e; unfold Imported; rw [e2]
  have hB : t.impB = s.impB := by funext e; unfold impB; rw [e2]
  exact ⟨hc, hs.imp.congr e1 e2 e3, by rw [e1, e2]; exact hs.bsize, fun e he => hs.range e ((hI e).mp he),
    fun e he => by rw [e2]; exact hs.bits e (fun h => he ((hI e).mpr h)), by unfold nImp; rw [e3, hB]; exact hs.count,
    fun ht e h1 h2 => (hI e).mpr (hs.tumble (by rw [← e4]; exact ht) e h1 h2)⟩

/-- The invariant between two clauses of `F` (`N` declared variables): for every map `ι` agreeing
  with the import map. -/
def ImpGood (F : CNF Nat) (N : Nat) (s : Solver) : Prop :=
  ImpStruct N s ∧ ∀ ι, Agree ι s → ImpBase (PhiF ι F) s

theorem ImpGood.base {F : CNF Nat} {N : Nat} {s : Solver} (h : ImpGood F N s) : ImpBase (PhiF s.extMap F) s :=
  h.2 _ (agree_extMap h.1.imp)

/-- The state after adding one clause. -/
def ImpStep (F : CNF Nat) (N : Nat) (s t : Solver) (c : CNF.Clause Nat) : Prop :=
  (t.inconsistent = true ∧ F.Unsat) ∨ (Flagged t ∧ t.inconsistent = false) ∨
  (ImpGood F N t ∧ IrrMono s t ∧ MapExt s t ∧ CovC t c ∧ ∀ l ∈ c.literals, t.Imported (l.1 + 1))

theorem foldAdd_pk (L : List (Literal Nat)) (s : Solver) :
    PKey (L.foldl (fun s l => s.addP (extLit l)) s) = PKey s := by
  induction L generalizing s with
  | nil => rfl
  | cons l L ih => rw [List.foldl_cons, ih]; exact add_pk s _

theorem addClause_pk (s : Solver) (c : CNF.Clause Nat) : PKey (addClause s c) = PKey s := by
  unfold addClause; rw [add_pk, foldAdd_pk]

theorem add_zero (s : Solver) (hs : s.nSearches = 0) : s.addP 0 = s.addClauseEndP := by
  unfold addP; rw [ite_eq_right (by simp [hs]), ite_eq_left (by rfl)]

theorem addClause_spec {F : CNF Nat} {N : Nat} {s : Solver} {c : CNF.Clause Nat} (hg : ImpGood F N s)
    (hcF : c ∈ F.clauses.toList) (hcN : ∀ l ∈ c.literals, l.1 + 1 ≤ N)
    (hF : ∀ c ∈ F.clauses.toList, ∀ l ∈ c.literals, l.1 < 2 ^ 30) (hs0 : s.nSearches = 0) :
    ImpStep F N s (addClause s c) c := by
  have hb0 := hg.base
  obtain ⟨bL, hP, hB, hSL, hM, ea, ear, ew⟩ := LitPhase.fold c.literals s s [] hb0 hg.1 (LitPhase.init hb0) hcN hs0
  simp only [List.append_nil] at hP
  have hsL : (c.literals.foldl (fun s l => s.addP (extLit l)) s).nSearches = 0 := by
    rw [(PKey.searches (foldAdd_pk _ _)), hs0]
  have e : addClause s c = (c.literals.foldl (fun s l => s.addP (extLit l)) s).addClauseEndP := by
    unfold addClause; exact add_zero _ hsL
  rw [e]
  generalize c.literals.foldl (fun s l => s.addP (extLit l)) s = sL at hP ⊢
  have hE : ∀ ι, Agree ι bL → EndOut (PhiF ι F) bL sL sL.addClauseEndP c := by
    intro ι hag
    have hb : ImpBase (PhiF ι F) bL := hB _ (hg.2 ι (Agree.of_ext hM hag))
    exact addClauseEnd_spec hb hSL hP (fun h1 h2 => LitPhase.implied hb hP hag hcF ⟨h1, h2⟩)
  generalize sL.addClauseEndP = t at hE
  obtain ⟨-, -, eil, eib, -, -⟩ := hP.eqs
  obtain ⟨til, tib, o⟩ := hE _ (agree_extMap hSL.imp)
  have hMt : MapExt bL t := MapExt.of_eq (til.trans eil) (tib.trans eib)
  rcases o with ⟨hi, hu⟩ | ⟨hf, hi⟩ | ⟨g1, g2, g3, g4, g5⟩
  · exact Or.inl ⟨hi, unsat_ext hSL.imp (by have := hSL.vars_le; have := hSL.cap.small; omega) hF hu⟩
  · exact Or.inr (Or.inl ⟨hf, hi⟩)
  · right; right
    have hst : ImpStruct N t := hSL.of_flg ((hSL.cap.mono hP.sz).mono g4) g5
    refine ⟨⟨hst, fun ι hι => ?_⟩, (IrrMono.of_eq ea ear ew).trans g2, hM.trans hMt, g3,
      fun l hl => (hMt _ (hP.imp l (List.mem_reverse.mpr hl))).1⟩
    obtain ⟨-, -, o'⟩ := hE ι (Agree.of_ext hMt hι)
    rcases o' with ⟨hi, _⟩ | ⟨hf, _⟩ | ⟨g, _⟩
    · rw [g1.incons] at hi; simp at hi
    · exact absurd hf g1.flags
    · exact g

/-- Fields untouched by importing literals. -/
def KF (t s : Solver) : Prop :=
  t.inconsistent = s.inconsistent ∧ t.overflowed = s.overflowed ∧ t.outOfResources = s.outOfResources ∧
  t.notPorted = s.notPorted

theorem KF.refl (s : Solver) : KF s s := ⟨rfl, rfl, rfl, rfl⟩
theorem KF.trans {a b c : Solver} (h1 : KF a b) (h2 : KF b c) : KF a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

macro "kf_rfl" : tactic => `(tactic| exact ⟨rfl, rfl, rfl, rfl⟩)

theorem increaseSize_kf (s : Solver) (n : UInt32) : KF (s.increaseSize n) s := by
  unfold increaseSize; dsimp only; split
  · kf_rfl
  · kf_rfl

theorem enlargeVariables_kf (s : Solver) (n : UInt32) : KF (s.enlargeVariables n) s := by
  unfold enlargeVariables; split
  · kf_rfl
  · dsimp only; split
    · exact (show KF _ _ by kf_rfl).trans (increaseSize_kf _ _)
    · kf_rfl

theorem adjustExports_kf (s : Solver) (e : Nat) (x : Bool) : KF (s.adjustExports e x) s := by
  unfold adjustExports; dsimp only
  have h1 := enlargeVariables_kf s (s.vars + 1)
  generalize s.enlargeVariables (s.vars + 1) = s1 at h1
  refine (show KF _ s1 by split <;> kf_rfl).trans h1

theorem importLiteralAux_kf (s : Solver) (e : Int) (x : Bool) : KF (s.importLiteralAux e x).2 s := by
  have hA : KF (s.adjustImports e.natAbs) s := by unfold adjustImports; split <;> kf_rfl
  unfold importLiteralAux; dsimp only
  generalize s.adjustImports e.natAbs = s1 at hA
  split
  · exact hA
  · have h2 : KF (if (s1.importBitsAt e.natAbs &&& ImportBits.imported == 0) = true then s1.adjustExports e.natAbs x
        else s1) s := by
      split
      · exact (adjustExports_kf _ _ _).trans hA
      · exact hA
    exact h2

theorem importUpTo_kf (e : Nat) : ∀ (k o : Nat) (s : Solver) (l : Lit), e + 1 - o = k → KF (importUpTo s o e l).2 s := by
  intro k
  induction k with
  | zero =>
    intro o s l hk
    rw [importUpTo, dite_eq_right (by omega)]; exact KF.refl _
  | succ k ih =>
    intro o s l hk
    rw [importUpTo, dite_eq_left (by omega)]
    dsimp only
    exact (ih (o + 1) _ _ (by omega)).trans (importLiteralAux_kf _ _ _)

theorem importLiteral_kf (s : Solver) (e : Int) : KF (s.importLiteral e).2 s := by
  unfold importLiteral
  split
  · exact importLiteralAux_kf _ _ _
  · dsimp only
    split
    · exact importLiteralAux_kf _ _ _
    · have h0 : KF (if s.importLit.size == 0 then (s.adjustImports 0, 1) else (s, s.importLit.size)).1 s := by
        split
        · unfold adjustImports; split <;> kf_rfl
        · exact KF.refl _
      generalize (if s.importLit.size == 0 then (s.adjustImports 0, 1) else (s, s.importLit.size)) = P at h0
      obtain ⟨u, o⟩ := P
      exact (importUpTo_kf _ _ _ _ _ rfl).trans h0

theorem clearClauseMarks_kf (s : Solver) (i : Nat) : KF (s.clearClauseMarks i) s := by
  fun_induction clearClauseMarks s i with
  | case1 s i hi lit ih => exact ih.trans (by kf_rfl)
  | case2 => exact KF.refl _

theorem KF.bad {s t : Solver} (h : KF t s) (hb : s.inconsistent = true ∨ Flagged s) :
    t.inconsistent = true ∨ Flagged t := by
  obtain ⟨e1, e2, e3, e4⟩ := h
  unfold Flagged at *; rw [e1, e2, e3, e4]; exact hb

/-- Bad states stay bad: `inconsistent` is kept and flags are only set. -/
def KFm (t s : Solver) : Prop := t.inconsistent = s.inconsistent ∧ (Flagged s → Flagged t)

theorem KF.w {s t : Solver} (h : KF t s) : KFm t s := by
  obtain ⟨e1, e2, e3, e4⟩ := h
  exact ⟨e1, fun hf => by unfold Flagged at *; rw [e2, e3, e4]; exact hf⟩

theorem KFm.trans {a b c : Solver} (h1 : KFm a b) (h2 : KFm b c) : KFm a c :=
  ⟨h1.1.trans h2.1, fun h => h1.2 (h2.2 h)⟩

theorem KFm.bad {s t : Solver} (h : KFm t s) (hb : s.inconsistent = true ∨ Flagged s) :
    t.inconsistent = true ∨ Flagged t := by
  rcases hb with hb | hb
  · exact Or.inl (h.1.trans hb)
  · exact Or.inr (h.2 hb)

theorem add_bad (s : Solver) (e : Int) (hb : s.inconsistent = true ∨ Flagged s) : KFm (s.addP e) s := by
  unfold addP
  split
  · exact ⟨rfl, fun _ => by unfold Flagged; simp⟩
  split
  · apply KF.w
    unfold addClauseEndP
    have hbody : s.addClauseBodyP = s := by
      unfold addClauseBodyP
      rcases hb with h | h
      · rw [ite_eq_left h]
      · by_cases hi : s.inconsistent = true
        · rw [ite_eq_left hi]
        · rw [ite_eq_right hi, ite_eq_left (by unfold Flagged at h; rcases h with h | h | h <;> simp [h])]
    rw [hbody]
    exact (show KF _ (s.clearClauseMarks 0) by kf_rfl).trans (clearClauseMarks_kf _ _)
  split
  · exact ⟨rfl, fun _ => by unfold Flagged; simp⟩
  · apply KF.w
    dsimp only
    have h1 := importLiteral_kf s e
    generalize s.importLiteral e = R at h1
    obtain ⟨il, u⟩ := R
    dsimp only at h1 ⊢
    have h2 : ∀ t : Solver, KF t u → KF t s := fun t ht => ht.trans h1
    apply h2
    repeat' split
    all_goals kf_rfl

theorem addClause_bad (s : Solver) (c : CNF.Clause Nat) (hb : s.inconsistent = true ∨ Flagged s) :
    KFm (addClause s c) s := by
  unfold addClause
  have : ∀ (L : List (Literal Nat)) (u : Solver), (u.inconsistent = true ∨ Flagged u) → KFm u s →
      KFm ((L.foldl (fun s l => s.addP (extLit l)) u).addP 0) s := by
    intro L
    induction L with
    | nil => intro u hu hk; exact (add_bad u 0 hu).trans hk
    | cons l L ih =>
      intro u hu hk
      have h1 := add_bad u (extLit l) hu
      exact ih _ (h1.bad hu) (h1.trans hk)
  exact this _ s hb (KF.refl _).w

end Solver
end LeanKissat
