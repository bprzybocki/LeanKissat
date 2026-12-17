import LeanKissat.Proofs.VivifySem

/-!
# `vivify_deduce`

The analysis of `vivify_deduce` starting from the implied literal, the conflict or the candidate:
the analyzed literals are closed under reasons, so the deduced clause (the decisions reached and
the implied literal) is implied by the formula (`ana_sem`), and with irredundant reasons only it
shows the candidate an asymmetric tautology.
-/

namespace LeanKissat
namespace Solver
open Arena

/-! ### Vivification deduction keeps the analysis levels -/

theorem recomputeAndPromote_levels (s : Solver) (r : Ref) : (s.recomputeAndPromote r).levels = s.levels := by
  unfold recomputeAndPromote promoteClause
  dsimp only
  split <;> (try split) <;> simp [recomputeGlue_levels]
theorem recomputeAndPromote_shrinkable (s : Solver) (r : Ref) : (s.recomputeAndPromote r).shrinkable = s.shrinkable := by
  unfold recomputeAndPromote promoteClause
  dsimp only
  split <;> (try split) <;> simp [recomputeGlue_shrinkable]

theorem vivifyDeduceReason_levels (lit : Lit) (lits : Array Lit) (i : Nat) (sub : Bool) (u : Solver) :
    (vivifyDeduceReason lit lits i sub u).1.levels = u.levels := by
  fun_induction vivifyDeduceReason lit lits i sub u <;> first | rfl | (rename_i ih; exact ih)
theorem vivifyDeduceReason_shrinkable (lit : Lit) (lits : Array Lit) (i : Nat) (sub : Bool) (u : Solver) :
    (vivifyDeduceReason lit lits i sub u).1.shrinkable = u.shrinkable := by
  fun_induction vivifyDeduceReason lit lits i sub u <;> first | rfl | (rename_i ih; exact ih)

theorem vivifyDeduceStart_levels (lits : Array Lit) (i : Nat) (sub : Bool) (u : Solver) :
    (vivifyDeduceStart lits i sub u).1.levels = u.levels := by
  fun_induction vivifyDeduceStart lits i sub u <;> first | rfl | (rename_i ih; exact ih)
theorem vivifyDeduceStart_shrinkable (lits : Array Lit) (i : Nat) (sub : Bool) (u : Solver) :
    (vivifyDeduceStart lits i sub u).1.shrinkable = u.shrinkable := by
  fun_induction vivifyDeduceStart lits i sub u <;> first | rfl | (rename_i ih; exact ih)

/-! ### Frames of the deduction -/

section Frames
variable (P : Solver → Prop)

theorem vivifyDeduceReason_induct (hana : ∀ (s : Solver) (l : Lit), P s → P (s.vivifyAnalyze l))
    (lit : Lit) (lits : Array Lit) (i : Nat) (sub : Bool) (u : Solver) (hu : P u) :
    P (vivifyDeduceReason lit lits i sub u).1 := by
  fun_induction vivifyDeduceReason lit lits i sub u with
  | case1 i sub u h other sub' he ih => exact ih hu
  | case2 i sub u h other sub' he h0 ih => exact ih hu
  | case3 i sub u h other sub' he h0 ha ih => exact ih hu
  | case4 i sub u h other sub' he h0 ha ih => exact ih (hana _ _ hu)
  | case5 i sub u h => exact hu

theorem vivifyDeduceStart_induct (hana : ∀ (s : Solver) (l : Lit), P s → P (s.vivifyAnalyze l))
    (lits : Array Lit) (i : Nat) (sub : Bool) (u : Solver) (hu : P u) : P (vivifyDeduceStart lits i sub u).1 := by
  fun_induction vivifyDeduceStart lits i sub u with
  | case1 i sub u h other hn ih => exact ih hu
  | case2 i sub u h other hn u' ih => exact ih (hana _ _ hu)
  | case3 i sub u h => exact hu

theorem vivifyDeduceLarge_induct (hana : ∀ (s : Solver) (l : Lit), P s → P (s.vivifyAnalyze l))
    (hprom : ∀ (s : Solver) (r : Ref), P s → P (s.recomputeAndPromote r))
    (u : Solver) (lit : Lit) (r : Ref) (hu : P u) : P (u.vivifyDeduceLarge lit r).1 := by
  unfold vivifyDeduceLarge
  dsimp only
  have h := vivifyDeduceReason_induct P hana lit (u.arena.lits r) 0 true u hu
  split
  · exact hprom _ _ h
  · exact h

theorem vivifyDeducePromote_induct (hprom : ∀ (s : Solver) (r : Ref), P s → P (s.recomputeAndPromote r))
    (u : Solver) (c : Option CRef) (r : CRef) (hu : P u) : P (u.vivifyDeducePromote c r) := by
  unfold vivifyDeducePromote
  split
  · split
    · exact hprom _ _ hu
    · exact hu
  · exact hu

/-- A property of the states kept by the steps of `vivify_deduce` holds at its end. -/
theorem vivifyDeduce_induct
    (hclause : ∀ (s : Solver) (l : Lit), P s → P { s with clause := s.clause.push l })
    (hana : ∀ (s : Solver) (l : Lit), P s → P (s.vivifyAnalyze l))
    (hbin : ∀ (s : Solver) (a b : Lit), P s → P { s with conflictLit0 := a, conflictLit1 := b })
    (hprom : ∀ (s : Solver) (r : Ref), P s → P (s.recomputeAndPromote r))
    (s : Solver) (cand : Ref) (c : Option CRef) (implied : Lit) (h : VDPre s cand c implied) (hs : P s) :
    P (s.vivifyDeduce cand c implied h).1 := by
  have hlarge := vivifyDeduceLarge_induct P hana hprom
  unfold vivifyDeduce
  split
  · exact vivifyDeduceLoop_induct P hclause hana hbin hlarge _ _ _ _ _ (hclause _ _ (hana _ _ hs))
  · dsimp only
    have h1 := vivifyDeducePromote_induct P hprom _ c (c.getD (.large cand))
      (vivifyDeduceStart_induct P hana (s.crefLits (c.getD (.large cand))) 0 true s hs)
    split
    · exact h1
    · exact vivifyDeduceLoop_induct P hclause hana hbin hlarge _ _ _ _ _ h1

end Frames

theorem vivifyDeduce_levels (s : Solver) (cand : Ref) (c : Option CRef) (implied : Lit) (h : VDPre s cand c implied) :
    (s.vivifyDeduce cand c implied h).1.levels = s.levels :=
  vivifyDeduce_induct (fun t => t.levels = s.levels) (fun _ _ e => e) (fun _ _ e => e) (fun _ _ _ e => e)
    (fun t r e => (recomputeAndPromote_levels t r).trans e) s cand c implied h rfl

theorem vivifyDeduce_shrinkable (s : Solver) (cand : Ref) (c : Option CRef) (implied : Lit)
    (h : VDPre s cand c implied) : (s.vivifyDeduce cand c implied h).1.shrinkable = s.shrinkable :=
  vivifyDeduce_induct (fun t => t.shrinkable = s.shrinkable) (fun _ _ e => e) (fun _ _ e => e) (fun _ _ _ e => e)
    (fun t r e => (recomputeAndPromote_shrinkable t r).trans e) s cand c implied h rfl

open Std.Do in
set_option linter.deprecated.syntax false in
theorem recomputeAndPromote_outOfResources (s : Solver) (r : Ref) :
    (s.recomputeAndPromote r).outOfResources = s.outOfResources := by
  have h : (s.recomputeGlue r (s.arena.glue r)).2.outOfResources = s.outOfResources := by
    generalize hR : s.recomputeGlue r (s.arena.glue r) = R
    apply Id.of_wp_run_eq hR
    mvcgen invariants
    · ⇓⟨_, st⟩ => ⌜st.1.outOfResources = s.outOfResources⌝
    · ⇓⟨_, st⟩ => ⌜st.outOfResources = s.outOfResources⌝
  unfold recomputeAndPromote
  dsimp only
  split
  · unfold promoteClause; split <;> exact h
  · exact h

/-- The deduction does not stop the solver. -/
theorem vivifyDeduce_outOfResources (s : Solver) (cand : Ref) (c : Option CRef) (implied : Lit)
    (h : VDPre s cand c implied) : (s.vivifyDeduce cand c implied h).1.outOfResources = s.outOfResources :=
  vivifyDeduce_induct (fun t => t.outOfResources = s.outOfResources) (fun _ _ e => e) (fun _ _ e => e) (fun _ _ _ e => e)
    (fun t r e => (recomputeAndPromote_outOfResources t r).trans e) s cand c implied h rfl

/-! ### Transfer of the invariant -/

theorem VB.of_af {Φ : (Nat → Bool) → Prop} {s0 t u : Solver} (h : VB Φ s0 t) (hA : AF u t) (hlv : u.levels = t.levels) (hshv : u.shrinkable = t.shrinkable) : VB Φ s0 u := by
  have hs := hA.sinv h.inv
  refine ⟨hs, fun c hc => ?_, by rw [hA.unflushed]; exact h.unfl, fun p l hp => ?_, fun j hj1 hj2 => ?_,
    fun l hl hl0 hb hr => ?_, fun l hl hl0 hb => ?_, by rw [hA.watching]; exact h.watching,
    by rw [hA.inconsistent]; exact h.incons, h.imp.flg hA.flg, h.ll.congr hA.ll hA.refsL,
    ActInv.of_key hA.actKey h.act, h.cont.trans (IMono.cont (IMono.of hA.irrMono hA.flg) hs.core), XInv.of_af hA h.x,
    by rw [hlv]; exact h.levelsEmpty, by rw [hshv]; exact h.shrinkEmpty, h.cap.mono hA.toAF0.sz hA.vars⟩
  · rw [(hA.invSAt 0 c)]; exact h.r0 c ((hA.inDB c).mp hc)
  · rw [hA.trailL] at hp; rw [hA.lvl, hA.pushLevel]; exact h.ord p l hp
  · rw [hA.level] at hj2; rw [hA.frameDecision, hA.isTrue, hA.lvl]; exact h.fd j hj1 hj2
  · rw [hA.isTrue] at hl; rw [hA.lvl] at hl0 ⊢; rw [hA.binOf] at hb; rw [hA.reasonOf] at hr
    rw [hA.frameDecision]; exact h.dr l hl hl0 hb hr
  · rw [hA.isTrue] at hl; rw [hA.lvl] at hl0; rw [hA.binOf] at hb; rw [hA.binWatched, hA.reasonOf]
    exact h.bok l hl hl0 hb

theorem VB.of_sfr {Φ : (Nat → Bool) → Prop} {s0 t u : Solver} (h : VB Φ s0 t) (hS : SFr u t) : VB Φ s0 u := by
  have hs := hS.same.sinv h.inv
  have eT : u.IsTrue = t.IsTrue := by funext l; simp [IsTrue, hS.same.asg]
  have eL : u.lvl = t.lvl := by funext l; simp [lvl, hS.same.asg]
  have eTr : u.trailL = t.trailL := by simp [trailL, hS.same.asg]
  have eP : u.pushLevel = t.pushLevel := by funext p; simp [pushLevel, framesL, hS.same.frameTrail]
  have eB : u.binOf = t.binOf := by funext l; simp [binOf, isBinaryReason, abit, abits, hS.same.asg]
  have eR : u.reasonOf = t.reasonOf := by funext l; simp [reasonOf, reasonIdx, hS.same.asg]
  have eW : u.BinWatched = t.BinWatched := by funext a b; simp [BinWatched, entries, watchesOf, hS.same.watches]
  refine ⟨hs, fun c hc => ?_, by rw [hS.same.asg]; exact h.unfl, fun p l hp => ?_, fun j hj1 hj2 => ?_,
    fun l hl hl0 hb hr => ?_, fun l hl hl0 hb => ?_, by rw [Flg.watching hS.flg]; exact h.watching,
    by rw [Flg.inconsistent hS.flg]; exact h.incons, h.imp.flg hS.flg,
    h.ll.congr hS.ll (by unfold refsL; rw [hS.same.arena]),
    h.act.of_dec hS.act hS.same.asg hS.same.vars hS.same.inDB hS.dec hS.fx hS.ukey,
    h.cont.trans (IMono.cont hS.imono hs.core), h.x.congr hS.same.arena hS.same.watches hS.li,
    by rw [hS.same.levels]; exact h.levelsEmpty, by rw [hS.same.shrinkable]; exact h.shrinkEmpty,
    h.cap.mono hS.sz hS.same.vars⟩
  · rw [hS.same.invSAt]; exact h.r0 c ((hS.same.inDB c).mp hc)
  · rw [eTr] at hp; rw [eL, eP]; exact h.ord p l hp
  · rw [hS.same.level] at hj2; rw [hS.same.frameDecision, eT, eL]; exact h.fd j hj1 hj2
  · rw [eT] at hl; rw [eL] at hl0 ⊢; rw [eB] at hb; rw [eR] at hr
    rw [hS.same.frameDecision]; exact h.dr l hl hl0 hb hr
  · rw [eT] at hl; rw [eL] at hl0; rw [eB] at hb; rw [eW, eR]
    exact h.bok l hl hl0 hb

theorem foldl_bytes_size {α : Type} (F : ByteArray → α → ByteArray) (hF : ∀ m x, (F m x).size = m.size) :
    ∀ (L : List α) (m : ByteArray), (L.foldl F m).size = m.size := by
  intro L
  induction L with
  | nil => intro m; rfl
  | cons x L ih => intro m; simp only [List.foldl_cons]; rw [ih, hF]

theorem vivifyUnmarkSorted_sz (r : Solver) (sorted : Array Lit) : SzMono (r.vivifyUnmarkSorted sorted) r := by
  refine SzMono.of_eq rfl rfl rfl rfl rfl rfl ?_ rfl rfl rfl rfl
  unfold vivifyUnmarkSorted
  dsimp only
  rw [← Array.foldl_toList]
  exact foldl_bytes_size _ (fun m x => by simp only [ByteArray.size_set!']) _ _

theorem vivifyMarkSorted_marks_size (r : Solver) (sorted : Array Lit) :
    (r.vivifyMarkSorted sorted).marks.size = r.marks.size := by
  unfold vivifyMarkSorted
  dsimp only
  rw [← Array.foldl_toList]
  exact foldl_bytes_size _ (fun m x => by simp only [ByteArray.size_set!']) _ _

/-- A search frame up to marks, clause and analysis bits. -/
structure SFrM (t s : Solver) : Prop where
  same : Same t s
  flg : Flg t = Flg s
  ll : t.lastLearned = s.lastLearned
  act : actF t.flags = actF s.flags
  fx : fxS t.flags = fxS s.flags
  dec : DecStep t s
  units : t.units = s.units
  li : LKey t = LKey s
  sz : SzMono t s

/-- The invariant only depends on the fields kept by a search frame up to marks, clause and analysis bits. -/
theorem VB.of_same {Φ : (Nat → Bool) → Prop} {s0 t u : Solver} (h : VB Φ s0 t) (hS : SFrM u t) : VB Φ s0 u := by
  have hs := hS.same.sinv h.inv
  have eT : u.IsTrue = t.IsTrue := by funext l; simp [IsTrue, hS.same.asg]
  have eL : u.lvl = t.lvl := by funext l; simp [lvl, hS.same.asg]
  have eTr : u.trailL = t.trailL := by simp [trailL, hS.same.asg]
  have eP : u.pushLevel = t.pushLevel := by funext p; simp [pushLevel, framesL, hS.same.frameTrail]
  have eB : u.binOf = t.binOf := by funext l; simp [binOf, isBinaryReason, abit, abits, hS.same.asg]
  have eR : u.reasonOf = t.reasonOf := by funext l; simp [reasonOf, reasonIdx, hS.same.asg]
  have eW : u.BinWatched = t.BinWatched := by funext a b; simp [BinWatched, entries, watchesOf, hS.same.watches]
  refine ⟨hs, fun c hc => ?_, by rw [hS.same.asg]; exact h.unfl, fun p l hp => ?_, fun j hj1 hj2 => ?_,
    fun l hl hl0 hb hr => ?_, fun l hl hl0 hb => ?_, by rw [Flg.watching hS.flg]; exact h.watching,
    by rw [Flg.inconsistent hS.flg]; exact h.incons, h.imp.flg hS.flg,
    h.ll.congr hS.ll (by unfold refsL; rw [hS.same.arena]),
    h.act.of_dec hS.act hS.same.asg hS.same.vars hS.same.inDB hS.dec hS.fx (unitsKey_eq hS.units (Flg.importLit hS.flg) (Flg.importBits hS.flg) (Flg.exportMap hS.flg) (Flg.extend hS.flg)),
    h.cont.trans (IMono.cont ⟨IrrMono.of_eq hS.same.asg hS.same.arena hS.same.watches, IMap.of_flg hS.flg⟩ hs.core),
    h.x.congr hS.same.arena hS.same.watches hS.li, by rw [hS.same.levels]; exact h.levelsEmpty, by rw [hS.same.shrinkable]; exact h.shrinkEmpty,
    h.cap.mono hS.sz hS.same.vars⟩
  · rw [hS.same.invSAt]; exact h.r0 c ((hS.same.inDB c).mp hc)
  · rw [eTr] at hp; rw [eL, eP]; exact h.ord p l hp
  · rw [hS.same.level] at hj2; rw [hS.same.frameDecision, eT, eL]; exact h.fd j hj1 hj2
  · rw [eT] at hl; rw [eL] at hl0 ⊢; rw [eB] at hb; rw [eR] at hr
    rw [hS.same.frameDecision]; exact h.dr l hl hl0 hb hr
  · rw [eT] at hl; rw [eL] at hl0; rw [eB] at hb; rw [eW, eR]
    exact h.bok l hl hl0 hb


theorem VB.of_marks {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : VB Φ s0 t) (m : ByteArray)
    (hm : t.marks.size ≤ m.size) : VB Φ s0 { t with marks := m } :=
  h.of_same ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, fun _ h => h, rfl, rfl,
    ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, hm, Nat.le_refl _, Nat.le_refl _,
      Nat.le_refl _, Nat.le_refl _, rfl⟩⟩

theorem vivifyAnalyze_af (s : Solver) (lit : Lit) : AF (s.vivifyAnalyze lit) s :=
  AF.trans_left (setABit_af s (IDX lit) ABits.analyzed true (by decide)) af_rfl

/-! ### Values -/

theorem lits_toList (a : Arena) (r : Ref) : (a.lits r).toList = a.litsL r := by
  unfold lits litsL
  simp only [Id.run]
  refine forIn_range_all (fun j (acc : Array Lit) => acc.toList = (List.range j).map (a.lit r)) _ _
    (fun j b _ h => ⟨b.push (a.lit r j), rfl, by simp [h, List.range_succ]⟩) _ (by simp)

theorem vNeg_value {s : Solver} (hc : s.Core) (l : Lit) : vNeg (s.value l) = true ↔ s.IsFalse l := by
  unfold value IsFalse
  rcases hc.domain l.toNat with e | e | e <;> rw [e] <;> decide

theorem vPos_value {s : Solver} (hc : s.Core) (l : Lit) : vPos (s.value l) = true ↔ s.IsTrue l := by
  unfold value IsTrue
  rcases hc.domain l.toNat with e | e | e <;> rw [e] <;> decide

theorem value_zero {s : Solver} (hc : s.Core) (l : Lit) : s.value l = 0 ↔ ¬ s.IsTrue l ∧ ¬ s.IsFalse l := by
  unfold value IsTrue IsFalse
  rcases hc.domain l.toNat with e | e | e <;> rw [e] <;> decide

theorem level'_zero (s : Solver) (l : Lit) : s.level' l = 0 ↔ s.lvl l = 0 := by
  unfold level' lvl
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact UInt32.toNat_inj.mp (by simpa using h)

theorem fixedNeg {s : Solver} (hc : s.Core) (l : Lit) :
    vNeg (s.fixedValue l) = true ↔ s.IsFalse l ∧ s.lvl l = 0 := by
  unfold fixedValue
  dsimp only
  by_cases h0 : s.value l = 0
  · rw [ite_eq_left (by simpa using h0)]
    have := (value_zero hc l).mp h0
    simp only [show vNeg 0 = false by decide, Bool.false_eq_true, false_iff]
    exact fun h => this.2 h.1
  · rw [ite_eq_right (by simpa using h0)]
    by_cases h1 : s.level' l = 0
    · rw [ite_eq_right (by simpa using h1), vNeg_value hc]
      exact ⟨fun h => ⟨h, (level'_zero s l).mp h1⟩, fun h => h.1⟩
    · rw [ite_eq_left (by simpa using h1)]
      simp only [show vNeg 0 = false by decide, Bool.false_eq_true, false_iff]
      exact fun h => h1 ((level'_zero s l).mpr h.2)

theorem validLit_of_false {s : Solver} (hrs : s.ReasonSizes) {x : Lit} (h : s.IsFalse x) : s.ValidLit x := by
  unfold ValidLit; rw [IDX_toNat]
  rcases Nat.lt_or_ge (x.toNat / 2) s.vars.toNat with h1 | h1
  · exact h1
  · exfalso
    have := hrs.2.2.1 x.toNat (by omega)
    unfold IsFalse at h; rw [h] at this; exact absurd this (by decide)

theorem dec_not_bin {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) {l : Lit} (hR : s.ReasonAt l)
    (hd : s.reasonOf l = DECISION_REASON) : s.binOf l = false := by
  rcases hR with ⟨hb, _⟩ | ⟨_, hante, _⟩ | ⟨hb, _⟩
  · exact hb
  · exfalso
    have hv := validLit_of_false hs.rsizes hante.1
    have := hs.ws.varsBound
    unfold ValidLit at hv; rw [IDX_toNat, hd] at hv
    unfold DECISION_REASON at hv; simp at hv; omega
  · exact hb

/-! ### Analyzed literals -/

/-- Analyzed variables are on `solver->analyzed`. -/
def ANA (u : Solver) : Prop := ∀ v, u.isAnalyzed v = true → ∃ z ∈ u.analyzed.view, IDX z = v

theorem vivifyAnalyze_ana {u : Solver} (h : ANA u) (lit : Lit) : ANA (u.vivifyAnalyze lit) := by
  intro v hv
  rcases setABit_analyzed_true u (IDX lit) v hv with e | e
  · exact ⟨lit, by simp [vivifyAnalyze, U32Vec.view_push], e⟩
  · obtain ⟨z, hz, hzv⟩ := h v e
    exact ⟨z, by simp [vivifyAnalyze, U32Vec.view_push, hz], hzv⟩

theorem vivifyAnalyze_analyzed (u : Solver) (lit : Lit) :
    (u.vivifyAnalyze lit).analyzed.view = u.analyzed.view ++ [lit] := by
  simp [vivifyAnalyze, U32Vec.view_push]

theorem vivifyAnalyze_oth (u : Solver) (lit : Lit) (v : UInt32) {b : UInt8} (hb : AnaBit b)
    (hne : b ≠ ABits.analyzed) : (u.vivifyAnalyze lit).abit v b = u.abit v b :=
  setABit_analyzed_other u (IDX lit) v true b hne hb

/-- The analyzed literals have their bits set and distinct variables. -/
def ANR (u : Solver) : Prop :=
  (∀ z ∈ u.analyzed.view, u.isAnalyzed (IDX z) = true) ∧ (u.analyzed.view.map IDX).Nodup

theorem vivifyAnalyze_isAnalyzed (u : Solver) (lit : Lit) (hsz : (IDX lit).toNat < u.asg.aBits.size) (v : UInt32) :
    (u.vivifyAnalyze lit).isAnalyzed v = if IDX lit = v then true else u.isAnalyzed v := by
  show (u.setABit (IDX lit) ABits.analyzed true).abit v ABits.analyzed = _
  rw [setABit_true_abit u (IDX lit) v _ _ hsz anaBit_analyzed anaBit_analyzed]
  simp [isAnalyzed]

theorem vivifyAnalyze_bitsSize (u : Solver) (lit : Lit) :
    (u.vivifyAnalyze lit).asg.aBits.size = u.asg.aBits.size := by
  simp [vivifyAnalyze, setABit]

theorem vivifyAnalyze_anaRev {u : Solver} (h : ∀ z ∈ u.analyzed.view, u.isAnalyzed (IDX z) = true) {lit : Lit}
    (hsz : (IDX lit).toNat < u.asg.aBits.size) :
    ∀ z ∈ (u.vivifyAnalyze lit).analyzed.view, (u.vivifyAnalyze lit).isAnalyzed (IDX z) = true := by
  intro z hz
  rw [vivifyAnalyze_isAnalyzed u lit hsz]
  rw [vivifyAnalyze_analyzed] at hz
  rcases List.mem_append.mp hz with hz | hz
  · split
    · rfl
    · exact h z hz
  · simp at hz; subst hz; simp

theorem vivifyAnalyze_anr {u : Solver} (h : ANR u) {lit : Lit} (hsz : (IDX lit).toNat < u.asg.aBits.size)
    (hna : u.isAnalyzed (IDX lit) = false) : ANR (u.vivifyAnalyze lit) := by
  refine ⟨vivifyAnalyze_anaRev h.1 hsz, ?_⟩
  rw [vivifyAnalyze_analyzed, List.map_append, List.nodup_append]
  refine ⟨h.2, by simp, fun a ha b hb => ?_⟩
  simp at hb; subst hb
  intro e
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
  have := h.1 z hz
  rw [e, hna] at this; simp at this

theorem drop_cons_mem {α : Type} {L : List α} {i : Nat} (hi : i < L.length) {y : α} :
    y ∈ L.drop i ↔ y = L[i] ∨ y ∈ L.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons hi, List.mem_cons]

/-- The specification of the large reason loop of `vivify_deduce` from position `i`. -/
def DRS (lit : Lit) (lits : Array Lit) (i : Nat) (sub : Bool) (u : Solver) (R : Solver × Bool) : Prop :=
  AF R.1 u ∧ R.1.clause = u.clause ∧ ANA R.1 ∧
    (∀ v b, AnaBit b → b ≠ ABits.analyzed → R.1.abit v b = u.abit v b) ∧
    (∃ ext, R.1.analyzed.view = u.analyzed.view ++ ext ∧ ∀ y ∈ ext, y ∈ lits.toList ∧ y ≠ lit ∧ u.lvl y ≠ 0) ∧
    (∀ y ∈ lits.toList.drop i, y ≠ lit → u.lvl y = 0 ∨ ∃ z ∈ R.1.analyzed.view, IDX z = IDX y) ∧
    (R.2 = true → sub = true ∧ ∀ y ∈ lits.toList.drop i, vPos (u.mark y) = true)

theorem drs_skip {lit : Lit} {lits : Array Lit} {i : Nat} {sub : Bool} {u : Solver} {R : Solver × Bool}
    (hi : i < lits.size) (h : DRS lit lits (i + 1) (sub && vPos (u.mark lits[i])) u R)
    (hsk : lits[i] = lit ∨ u.lvl lits[i] = 0 ∨ ∃ z ∈ u.analyzed.view, IDX z = IDX lits[i]) :
    DRS lit lits i sub u R := by
  obtain ⟨h1, h2, h3, h4, ⟨ext, he, hext⟩, h6, h7⟩ := h
  have hil : i < lits.toList.length := by simpa using hi
  refine ⟨h1, h2, h3, h4, ⟨ext, he, hext⟩, fun y hy hne => ?_, fun hr => ?_⟩
  · rcases (drop_cons_mem hil).mp hy with e | hy'
    · simp only [Array.getElem_toList] at e
      subst e
      rcases hsk with e | e | ⟨z, hz, hzi⟩
      · exact absurd e hne
      · exact Or.inl e
      · exact Or.inr ⟨z, by rw [he]; exact List.mem_append_left _ hz, hzi⟩
    · exact h6 y hy' hne
  · obtain ⟨a1, a2⟩ := h7 hr
    simp only [Bool.and_eq_true] at a1
    refine ⟨a1.1, fun y hy => ?_⟩
    rcases (drop_cons_mem hil).mp hy with e | hy'
    · simp only [Array.getElem_toList] at e; subst e; exact a1.2
    · exact a2 y hy'

theorem drs_analyze {lit : Lit} {lits : Array Lit} {i : Nat} {sub : Bool} {u : Solver} {R : Solver × Bool}
    (hi : i < lits.size)
    (h : DRS lit lits (i + 1) (sub && vPos (u.mark lits[i])) (u.vivifyAnalyze lits[i]) R)
    (hne : lits[i] ≠ lit) (h0 : u.lvl lits[i] ≠ 0) :
    DRS lit lits i sub u R := by
  obtain ⟨h1, h2, h3, h4, ⟨ext, he, hext⟩, h6, h7⟩ := h
  have hA := vivifyAnalyze_af u lits[i]
  have hil : i < lits.toList.length := by simpa using hi
  rw [hA.lvl] at hext h6
  refine ⟨h1.trans hA, by rw [h2]; rfl, h3, fun v b hb hb' => by rw [h4 v b hb hb', vivifyAnalyze_oth u _ v hb hb'],
    ⟨lits[i] :: ext, by rw [he, vivifyAnalyze_analyzed]; simp, fun y hy => ?_⟩, fun y hy hne' => ?_, fun hr => ?_⟩
  · rcases List.mem_cons.mp hy with e | hy'
    · subst e; exact ⟨by simp, hne, h0⟩
    · exact hext y hy'
  · rcases (drop_cons_mem hil).mp hy with e | hy'
    · simp only [Array.getElem_toList] at e
      subst e
      exact Or.inr ⟨lits[i], by rw [he, vivifyAnalyze_analyzed]; simp, rfl⟩
    · exact h6 y hy' hne'
  · obtain ⟨a1, a2⟩ := h7 hr
    simp only [Bool.and_eq_true] at a1
    rw [show (u.vivifyAnalyze lits[i]).mark = u.mark from rfl] at a2
    refine ⟨a1.1, fun y hy => ?_⟩
    rcases (drop_cons_mem hil).mp hy with e | hy'
    · simp only [Array.getElem_toList] at e; subst e; exact a1.2
    · exact a2 y hy'

/-- The large reason loop of `vivify_deduce`. -/
theorem deduceReason_spec (lit : Lit) (lits : Array Lit) (i : Nat) (sub : Bool) (u : Solver) (hA : ANA u) :
    DRS lit lits i sub u (vivifyDeduceReason lit lits i sub u) := by
  fun_induction vivifyDeduceReason lit lits i sub u with
  | case1 i sub u h other sub' he ih =>
    exact drs_skip h (ih hA) (Or.inl (by simpa using he))
  | case2 i sub u h other sub' he h0 ih =>
    exact drs_skip h (ih hA) (Or.inr (Or.inl ((level'_zero u _).mp (by simpa using h0))))
  | case3 i sub u h other sub' he h0 ha ih =>
    exact drs_skip h (ih hA) (Or.inr (Or.inr (hA _ ha)))
  | case4 i sub u h other sub' he h0 ha ih =>
    exact drs_analyze h (ih (vivifyAnalyze_ana hA _)) (by simpa using he)
      (fun e => h0 (by simpa using (level'_zero u _).mpr e))
  | case5 i sub u h =>
    refine ⟨AF.refl u, rfl, hA, fun _ _ _ _ => rfl, ⟨[], by simp, by simp⟩, fun y hy => ?_, fun hr => ⟨hr, fun y hy => ?_⟩⟩
    · rw [List.drop_eq_nil_of_le (by simp; omega)] at hy; simp at hy
    · rw [List.drop_eq_nil_of_le (by simp; omega)] at hy; simp at hy

theorem deduceReason_anr (lit : Lit) (lits : Array Lit) (i : Nat) (sub : Bool) (u : Solver) (hA : ANR u)
    (hsz : ∀ y ∈ lits.toList, (IDX y).toNat < u.asg.aBits.size) :
    ANR (vivifyDeduceReason lit lits i sub u).1 := by
  fun_induction vivifyDeduceReason lit lits i sub u with
  | case1 i sub u h other sub' he ih => exact ih hA hsz
  | case2 i sub u h other sub' he h0 ih => exact ih hA hsz
  | case3 i sub u h other sub' he h0 ha ih => exact ih hA hsz
  | case4 i sub u h other sub' he h0 ha ih =>
    refine ih (vivifyAnalyze_anr hA (hsz _ (Array.getElem_mem_toList h)) (by simpa using ha)) ?_
    intro y hy; rw [vivifyAnalyze_bitsSize]; exact hsz y hy
  | case5 i sub u h => exact hA

theorem deduceStart_anaRev (lits : Array Lit) (i : Nat) (sub : Bool) (u : Solver)
    (hA : ∀ z ∈ u.analyzed.view, u.isAnalyzed (IDX z) = true)
    (hsz : ∀ y ∈ lits.toList, (IDX y).toNat < u.asg.aBits.size) :
    ∀ z ∈ (vivifyDeduceStart lits i sub u).1.analyzed.view,
      (vivifyDeduceStart lits i sub u).1.isAnalyzed (IDX z) = true := by
  fun_induction vivifyDeduceStart lits i sub u with
  | case1 i sub u h other hn ih => exact ih hA hsz
  | case2 i sub u h other hn u' ih =>
    refine ih (vivifyAnalyze_anaRev hA (hsz _ (Array.getElem_mem_toList h))) ?_
    intro y hy; rw [vivifyAnalyze_bitsSize]; exact hsz y hy
  | case3 i sub u h => exact hA

theorem AF.fixedValue' {t s : Solver} (h : AF t s) : t.fixedValue = s.fixedValue := by
  funext l; unfold fixedValue value level'; rw [h.values, h.aLevel]

/-- The specification of the start loop of `vivify_deduce` from position `i`. -/
def DSS (lits : Array Lit) (i : Nat) (sub : Bool) (u : Solver) (R : Solver × Bool) : Prop :=
  AF R.1 u ∧ R.1.clause = u.clause ∧ ANA R.1 ∧
    (∀ v b, AnaBit b → b ≠ ABits.analyzed → R.1.abit v b = u.abit v b) ∧
    R.1.analyzed.view = u.analyzed.view ++ (lits.toList.drop i).filter (fun y => !vNeg (u.fixedValue y)) ∧
    (R.2 = true → sub = true ∧ ∀ y ∈ lits.toList.drop i, vNeg (u.fixedValue y) = false → vPos (u.mark y) = true)

theorem deduceStart_spec (lits : Array Lit) (i : Nat) (sub : Bool) (u : Solver) (hA : ANA u) :
    DSS lits i sub u (vivifyDeduceStart lits i sub u) := by
  fun_induction vivifyDeduceStart lits i sub u with
  | case1 i sub u h other hn ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih hA
    have hil : i < lits.toList.length := by simpa using h
    refine ⟨h1, h2, h3, h4, ?_, fun hr => ?_⟩
    · rw [h5, List.drop_eq_getElem_cons hil, List.filter_cons]; simp [hn, other]
    · obtain ⟨a1, a2⟩ := h6 hr
      refine ⟨a1, fun y hy hy' => ?_⟩
      rcases (drop_cons_mem hil).mp hy with e | hy''
      · simp only [Array.getElem_toList] at e; subst e; rw [hy'] at hn; exact absurd hn (by simp)
      · exact a2 y hy'' hy'
  | case2 i sub u h other hn u' ih =>
    have hA' := vivifyAnalyze_af u other
    have hil : i < lits.toList.length := by simpa using h
    have eF : u'.fixedValue = u.fixedValue := hA'.fixedValue'
    have eM : u'.mark = u.mark := rfl
    have ih' := ih (vivifyAnalyze_ana hA _)
    rw [eM] at ih'
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih'
    rw [eF] at h5 h6
    rw [eM] at h6 ⊢
    refine ⟨h1.trans hA', by rw [h2]; rfl, h3, fun v b hb hb' => by rw [h4 v b hb hb', vivifyAnalyze_oth u _ v hb hb'],
      ?_, fun hr => ?_⟩
    · rw [h5, vivifyAnalyze_analyzed, List.drop_eq_getElem_cons hil, List.filter_cons]
      simp only [Array.getElem_toList]
      rw [ite_eq_left (by simpa using hn)]; simp [other]
    · obtain ⟨a1, a2⟩ := h6 hr
      simp only [Bool.and_eq_true] at a1
      refine ⟨a1.1, fun y hy hy' => ?_⟩
      rcases (drop_cons_mem hil).mp hy with e | hy''
      · simp only [Array.getElem_toList] at e; subst e; exact a1.2
      · exact a2 y hy'' hy'
  | case3 i sub u h =>
    refine ⟨AF.refl u, rfl, hA, fun _ _ _ _ => rfl, ?_, fun hr => ⟨hr, fun y hy => ?_⟩⟩
    · rw [List.drop_eq_nil_of_le (by simp; omega)]; simp
    · rw [List.drop_eq_nil_of_le (by simp; omega)] at hy; simp at hy

/-! ### Promotion of reasons -/

theorem promoteClause_af (t : Solver) (r : Ref) (g : UInt32) (hl : t.arena.Layout)
    (hr : r ∈ t.arena.chain 0 t.arena.sizeWards) : AF (t.promoteClause r g) t := by
  unfold promoteClause
  split
  · exact AF.refl t
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, setGlue_same hl hr g, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => h, rfl, rfl⟩,
      fun x _ => Arena.setGlue_reason _ _ _ x⟩

theorem recomputeAndPromote_spec (s : Solver) (r : Ref) (hl : s.arena.Layout)
    (hr : r ∈ s.arena.chain 0 s.arena.sizeWards) :
    AF (s.recomputeAndPromote r) s ∧ (s.recomputeAndPromote r).clause = s.clause ∧
      (s.recomputeAndPromote r).analyzed = s.analyzed ∧ (s.recomputeAndPromote r).asg = s.asg := by
  have hG := AF.of_frame (recomputeGlue_frame s r (s.arena.glue r)) (recomputeGlue_size s r (s.arena.glue r))
  have ea : (s.recomputeGlue r (s.arena.glue r)).2.arena = s.arena := recomputeGlue_arena _ _ _
  have hP := promoteClause_af (s.recomputeGlue r (s.arena.glue r)).2 r
    (s.recomputeGlue r (s.arena.glue r)).1 (by rw [ea]; exact hl) (by rw [ea]; exact hr)
  unfold recomputeAndPromote
  dsimp only
  split
  · refine ⟨hP.trans hG, ?_, ?_, ?_⟩ <;> unfold promoteClause <;> split <;>
      simp [recomputeGlue_clause, recomputeGlue_analyzed, recomputeGlue_asg]
  · exact ⟨hG, recomputeGlue_clause _ _ _, recomputeGlue_analyzed _ _ _, recomputeGlue_asg _ _ _⟩

/-! ### The analysis loop -/

/-- The closure condition of the analysis for `x` relative to the analyzed literals `A`. -/
def Clo (s : Solver) (A : List Lit) (x : Lit) : Prop :=
  (s.binOf (NOT x) = true → ∃ z ∈ A, IDX z = IDX (s.reasonOf (NOT x))) ∧
  (s.binOf (NOT x) = false → s.reasonOf (NOT x) ≠ DECISION_REASON →
    ∀ y ∈ s.clauseL (s.reasonOf (NOT x)), y ≠ NOT x → s.lvl y = 0 ∨ ∃ z ∈ A, IDX z = IDX y)

theorem Clo.mono {s : Solver} {A B : List Lit} {x : Lit} (h : Clo s A x) (hAB : ∀ z ∈ A, z ∈ B) : Clo s B x := by
  refine ⟨fun hb => ?_, fun hb hd y hy hne => ?_⟩
  · obtain ⟨z, hz, e⟩ := h.1 hb; exact ⟨z, hAB z hz, e⟩
  · rcases h.2 hb hd y hy hne with e | ⟨z, hz, e⟩
    · exact Or.inl e
    · exact Or.inr ⟨z, hAB z hz, e⟩

/-- A large reason. -/
def LargeR (s : Solver) (x : Lit) : Prop := s.binOf (NOT x) = false ∧ s.reasonOf (NOT x) ≠ DECISION_REASON

/-- The invariant of the analysis loop of `vivify_deduce` at position `i` (relative to the state `s`
  at the start of the deduction): the analyzed literals are false between levels `1` and `V`, the
  processed ones are closed under reasons, and the deduced clause consists of `K` and the processed
  decisions. -/
structure DL (s : Solver) (V : Nat) (cand : Ref) (K B : List Lit) (i : Nat) (red : Bool) (u : Solver) : Prop where
  af : AF u s
  base : ∀ z ∈ B, z ∈ u.analyzed.view
  ana : ANA u
  oth : ∀ v b, AnaBit b → b ≠ ABits.analyzed → u.abit v b = s.abit v b
  afal : ∀ x ∈ u.analyzed.view, s.IsFalse x ∧ 0 < s.lvl x ∧ s.lvl x ≤ V
  iLe : i ≤ u.analyzed.size
  kc : ∀ y ∈ K, y ∈ u.clause.view
  cl1 : ∀ y ∈ u.clause.view, y ∈ K ∨ (y ∈ u.analyzed.view ∧ s.reasonOf (NOT y) = DECISION_REASON)
  cl2 : ∀ x ∈ u.analyzed.view.take i, s.reasonOf (NOT x) = DECISION_REASON → x ∈ u.clause.view
  clo : ∀ x ∈ u.analyzed.view.take i, Clo s u.analyzed.view x
  red : red = false → ∀ x ∈ u.analyzed.view.take i, LargeR s x → s.arena.redundant (s.reasonOf (NOT x)) = false
  ncand : ∀ x ∈ u.analyzed.view.take i, LargeR s x → s.reasonOf (NOT x) ≠ cand
  anr : ANR u
  kt : ∀ y ∈ K, s.IsTrue y
  cnd : u.clause.view.Nodup
  cl1t : ∀ y ∈ u.clause.view, y ∈ K ∨ y ∈ u.analyzed.view.take i

/-- The outcome of the analysis loop: stopped, done (with the loop invariant at the end), or a
  subsuming binary or large clause whose literals are all marked. -/
def DLR (s : Solver) (V : Nat) (cand : Ref) (K B : List Lit) (red0 : Bool) (R : Solver × Option CRef × Bool) : Prop :=
  R.1.outOfResources = true ∨
  (R.2.1 = none ∧ DL s V cand K B R.1.analyzed.size R.2.2 R.1 ∧ (R.2.2 = false → red0 = false)) ∨
  (R.2.1 = some .binConflict ∧ ∃ u, AF u s ∧ ANA u ∧ (∀ v b, AnaBit b → b ≠ ABits.analyzed → u.abit v b = s.abit v b) ∧
    R.1 = { u with conflictLit0 := R.1.conflictLit0, conflictLit1 := R.1.conflictLit1 } ∧
    BinDer s.BinWatched R.1.conflictLit0 R.1.conflictLit1 ∧
    vPos (s.mark R.1.conflictLit0) = true ∧ vPos (s.mark R.1.conflictLit1) = true) ∨
  (∃ r, R.2.1 = some (.large r) ∧ AF R.1 s ∧ ANA R.1 ∧
    (∀ v b, AnaBit b → b ≠ ABits.analyzed → R.1.abit v b = s.abit v b) ∧
    s.LiveRef r ∧ r ≠ cand ∧ ∀ y ∈ s.clauseL r, vPos (s.mark y) = true)

theorem af_with_clause (u : Solver) (c : U32Vec) : AF { u with clause := c } u :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, Arena.Same.refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => h, rfl, rfl⟩,
   fun _ _ => rfl⟩

theorem view_take_succ (A : U32Vec) {i : Nat} (hi : i < A.size) :
    A.view.take (i + 1) = A.view.take i ++ [A.get! i] := by
  rw [List.take_add_one, U32Vec.get!_eq_view, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa using hi)]
  simp

theorem take_append_le {α : Type} (A B : List α) {n : Nat} (h : n ≤ A.length) : (A ++ B).take n = A.take n :=
  List.take_append_of_le_length h

theorem not_mem_take_of_nodup {α : Type} {L : List α} (hnd : L.Nodup) {i : Nat} (hi : i < L.length) :
    L[i] ∉ L.take i := by
  intro hm
  have e := List.take_append_drop i L
  rw [List.drop_eq_getElem_cons hi] at e
  rw [← e] at hnd
  exact (List.nodup_append.mp hnd).2.2 _ hm _ (List.mem_cons_self) rfl

theorem take_mono {α : Type} {L : List α} {i j : Nat} (h : i ≤ j) {y : α} (hy : y ∈ L.take i) : y ∈ L.take j :=
  (List.take_prefix_take_left h).subset hy

theorem idx_lt_bits {Φ : (Nat → Bool) → Prop} {s u : Solver} (hs : SInv Φ s) (hA : AF u s) {y : Lit}
    (hv : s.ValidLit y) : (IDX y).toNat < u.asg.aBits.size := by
  rw [hA.bitsSize]; have := hs.rsizes.2.1; unfold ValidLit at hv; omega

section DLSteps
variable {s : Solver} {V : Nat} {cand : Ref} {K B : List Lit} {i : Nat} {red : Bool} {u : Solver} {x : Lit}

theorem DL.dec (hD : DL s V cand K B i red u) (hi : i < u.analyzed.size) (hx : u.analyzed.get! i = x)
    (hd : s.reasonOf (NOT x) = DECISION_REASON) (hb : s.binOf (NOT x) = false) :
    DL s V cand K B (i + 1) red { u with clause := u.clause.push x } := by
  have hxA : x ∈ u.analyzed.view := by rw [← hx]; exact U32Vec.get!_mem_view _ _ hi
  have hxt : u.analyzed.view.take (i + 1) = u.analyzed.view.take i ++ [x] := by rw [view_take_succ _ hi, hx]
  have hcnd : (u.clause.push x).view.Nodup := by
    rw [U32Vec.view_push, List.nodup_append]
    refine ⟨hD.cnd, by simp, fun a ha b hb => ?_⟩
    simp at hb; subst hb
    intro e; subst e
    rcases hD.cl1t a ha with h | h
    · exact (hD.afal a hxA).1 |> fun hf => by
        have := hD.kt a h; unfold IsTrue IsFalse at *; rw [this] at hf; exact absurd hf (by decide)
    · have hnd : u.analyzed.view.Nodup := (List.pairwise_map.mp hD.anr.2).imp (fun hne e => hne (congrArg IDX e))
      have hix : i < u.analyzed.view.length := by simp; omega
      have : u.analyzed.view[i] = a := by
        rw [← hx, U32Vec.get!_eq_view, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hix]; rfl
      rw [← this] at h
      exact not_mem_take_of_nodup hnd hix h
  have hcl1t : ∀ y ∈ (u.clause.push x).view, y ∈ K ∨ y ∈ u.analyzed.view.take (i + 1) := by
    intro y hy
    rw [U32Vec.view_push] at hy
    rcases List.mem_append.mp hy with h | h
    · rcases hD.cl1t y h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (take_mono (Nat.le_succ i) h')
    · simp at h; subst h; rw [hxt]; simp
  refine ⟨(af_with_clause u _).trans hD.af, hD.base, hD.ana, hD.oth, hD.afal, by show i + 1 ≤ u.analyzed.size; omega,
    fun y hy => ?_, fun y hy => ?_, fun y hy hy' => ?_, fun y hy => ?_, fun hr y hy hl => ?_, fun y hy hl => ?_,
    hD.anr, hD.kt, hcnd, hcl1t⟩
  · show y ∈ (u.clause.push x).view; rw [U32Vec.view_push]; exact List.mem_append_left _ (hD.kc y hy)
  · have hy' : y ∈ u.clause.view ++ [x] := by rw [← U32Vec.view_push]; exact hy
    rcases List.mem_append.mp hy' with h | h
    · exact hD.cl1 y h
    · simp at h; subst h; exact Or.inr ⟨hxA, hd⟩
  · show y ∈ (u.clause.push x).view
    have hy2 : y ∈ u.analyzed.view.take i ++ [x] := by rw [← hxt]; exact hy
    rw [U32Vec.view_push]
    rcases List.mem_append.mp hy2 with h | h
    · exact List.mem_append_left _ (hD.cl2 y h hy')
    · simp at h; subst h; simp
  · have hy2 : y ∈ u.analyzed.view.take i ++ [x] := by rw [← hxt]; exact hy
    rcases List.mem_append.mp hy2 with h | h
    · exact hD.clo y h
    · simp at h; subst h
      exact ⟨fun hb' => absurd (hb ▸ hb') (by simp), fun _ hnd => absurd hd hnd⟩
  · have hy2 : y ∈ u.analyzed.view.take i ++ [x] := by rw [← hxt]; exact hy
    rcases List.mem_append.mp hy2 with h | h
    · exact hD.red hr y h hl
    · simp at h; subst h; exact absurd hd hl.2
  · have hy2 : y ∈ u.analyzed.view.take i ++ [x] := by rw [← hxt]; exact hy
    rcases List.mem_append.mp hy2 with h | h
    · exact hD.ncand y h hl
    · simp at h; subst h; exact absurd hd hl.2

theorem DL.binSkip (hD : DL s V cand K B i red u) (hi : i < u.analyzed.size) (hx : u.analyzed.get! i = x)
    (hb : s.binOf (NOT x) = true) (hnd : s.reasonOf (NOT x) ≠ DECISION_REASON)
    (hz : ∃ z ∈ u.analyzed.view, IDX z = IDX (s.reasonOf (NOT x))) :
    DL s V cand K B (i + 1) red u := by
  have hxt : u.analyzed.view.take (i + 1) = u.analyzed.view.take i ++ [x] := by rw [view_take_succ _ hi, hx]
  refine ⟨hD.af, hD.base, hD.ana, hD.oth, hD.afal, by omega, hD.kc, hD.cl1, fun y hy hy' => ?_, fun y hy => ?_,
    fun hr y hy hl => ?_, fun y hy hl => ?_, hD.anr, hD.kt, hD.cnd,
    fun y hy => (hD.cl1t y hy).imp id (take_mono (Nat.le_succ i))⟩
  all_goals
    rw [hxt] at hy
    rcases List.mem_append.mp hy with h | h
  · exact hD.cl2 y h hy'
  · simp at h; subst h; exact absurd hy' hnd
  · exact hD.clo y h
  · simp at h; subst h; exact ⟨fun _ => hz, fun hb' => absurd (hb ▸ hb') (by simp)⟩
  · exact hD.red hr y h hl
  · simp at h; subst h; exact absurd (hb ▸ hl.1) (by simp)
  · exact hD.ncand y h hl
  · simp at h; subst h; exact absurd (hb ▸ hl.1) (by simp)

theorem DL.binAna (hD : DL s V cand K B i red u) (hc : s.Core) (hi : i < u.analyzed.size) (hx : u.analyzed.get! i = x)
    (hb : s.binOf (NOT x) = true) (hnd : s.reasonOf (NOT x) ≠ DECISION_REASON)
    (hante : s.Ante (NOT x) (s.reasonOf (NOT x))) (h0 : 0 < s.lvl (s.reasonOf (NOT x)))
    (hna : u.isAnalyzed (IDX (s.reasonOf (NOT x))) = false)
    (hbs : (IDX (s.reasonOf (NOT x))).toNat < u.asg.aBits.size) :
    DL s V cand K B (i + 1) red (u.vivifyAnalyze (s.reasonOf (NOT x))) := by
  have hxA : x ∈ u.analyzed.view := by rw [← hx]; exact U32Vec.get!_mem_view _ _ hi
  have hxt : u.analyzed.view.take (i + 1) = u.analyzed.view.take i ++ [x] := by rw [view_take_succ _ hi, hx]
  have eA := vivifyAnalyze_analyzed u (s.reasonOf (NOT x))
  have hle : i + 1 ≤ u.analyzed.view.length := by simp; omega
  have hxt' : (u.vivifyAnalyze (s.reasonOf (NOT x))).analyzed.view.take (i + 1) =
      u.analyzed.view.take i ++ [x] := by rw [eA, take_append_le _ _ hle, hxt]
  have hsub : ∀ z ∈ u.analyzed.view, z ∈ (u.vivifyAnalyze (s.reasonOf (NOT x))).analyzed.view := by
    intro z hz; rw [eA]; exact List.mem_append_left _ hz
  obtain ⟨_, _, hxV⟩ := hD.afal x hxA
  refine ⟨(vivifyAnalyze_af u _).trans hD.af, fun z hz => hsub z (hD.base z hz), vivifyAnalyze_ana hD.ana _,
    fun v b hb1 hb2 => by rw [vivifyAnalyze_oth u _ v hb1 hb2]; exact hD.oth v b hb1 hb2, fun y hy => ?_,
    by rw [show (u.vivifyAnalyze (s.reasonOf (NOT x))).analyzed.size = u.analyzed.size + 1 by
      simp [vivifyAnalyze]]; omega,
    hD.kc, fun y hy => ?_, fun y hy hy' => ?_, fun y hy => ?_, fun hr y hy hl => ?_, fun y hy hl => ?_,
    vivifyAnalyze_anr hD.anr hbs hna, hD.kt, hD.cnd,
    fun y hy => (hD.cl1t y hy).imp id (fun h => by rw [hxt']; exact List.mem_append_left _ h)⟩
  · rw [eA] at hy
    rcases List.mem_append.mp hy with h | h
    · exact hD.afal y h
    · simp at h; subst h
      refine ⟨hante.1, h0, ?_⟩
      have := hante.2.1; rw [hc.lvlVar] at this; omega
  · rcases hD.cl1 y hy with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨hsub y h1, h2⟩
  all_goals
    rw [hxt'] at hy
    rcases List.mem_append.mp hy with h | h
  · exact hD.cl2 y h hy'
  · simp at h; subst h; exact absurd hy' hnd
  · exact (hD.clo y h).mono hsub
  · simp at h; subst h
    exact ⟨fun _ => ⟨s.reasonOf (NOT y), by rw [eA]; simp, rfl⟩, fun hb' => absurd (hb ▸ hb') (by simp)⟩
  · exact hD.red hr y h hl
  · simp at h; subst h; exact absurd (hb ▸ hl.1) (by simp)
  · exact hD.ncand y h hl
  · simp at h; subst h; exact absurd (hb ▸ hl.1) (by simp)

theorem DL.large (hD : DL s V cand K B i red u) (hc : s.Core) (hi : i < u.analyzed.size) (hx : u.analyzed.get! i = x)
    (hb : s.binOf (NOT x) = false) (hnd : s.reasonOf (NOT x) ≠ DECISION_REASON) (hnc : s.reasonOf (NOT x) ≠ cand)
    (hall : ∀ y ∈ s.clauseL (s.reasonOf (NOT x)), y ≠ NOT x → s.Ante (NOT x) y)
    {lits : Array Lit} (hlits : lits.toList = s.clauseL (s.reasonOf (NOT x)))
    {R : Solver × Bool} (hR : DRS (NOT x) lits 0 true u R)
    {u2 : Solver} (hu2 : AF u2 R.1) (hcl : u2.clause = R.1.clause) (han : u2.analyzed = R.1.analyzed)
    (hasg : u2.asg = R.1.asg) (red' : Bool)
    (hred' : red' = false → s.arena.redundant (s.reasonOf (NOT x)) = false ∧ red = false) (hanr : ANR R.1) :
    DL s V cand K B (i + 1) red' u2 := by
  obtain ⟨r1, r2, r3, r4, ⟨ext, r5, r6⟩, r7, _⟩ := hR
  have hxA : x ∈ u.analyzed.view := by rw [← hx]; exact U32Vec.get!_mem_view _ _ hi
  have hxt : u.analyzed.view.take (i + 1) = u.analyzed.view.take i ++ [x] := by rw [view_take_succ _ hi, hx]
  have eA : u2.analyzed.view = u.analyzed.view ++ ext := by rw [han, r5]
  have hle : i + 1 ≤ u.analyzed.view.length := by simp; omega
  have hxt' : u2.analyzed.view.take (i + 1) = u.analyzed.view.take i ++ [x] := by
    rw [eA, take_append_le _ _ hle, hxt]
  have hsub : ∀ z ∈ u.analyzed.view, z ∈ u2.analyzed.view := by
    intro z hz; rw [eA]; exact List.mem_append_left _ hz
  have eL : u.lvl = s.lvl := hD.af.lvl
  have eAbit : ∀ v b, u2.abit v b = R.1.abit v b := by intro v b; unfold abit abits; rw [hasg]
  obtain ⟨_, _, hxV⟩ := hD.afal x hxA
  have hsz : u.analyzed.size ≤ u2.analyzed.size := by
    have := congrArg List.length eA; simp at this; omega
  refine ⟨hu2.trans (r1.trans hD.af), fun z hz => hsub z (hD.base z hz), fun v hv => ?_, fun v b hb1 hb2 => ?_,
    fun y hy => ?_, by omega,
    fun y hy => by rw [hcl, r2]; exact hD.kc y hy, fun y hy => ?_, fun y hy hy' => ?_, fun y hy => ?_,
    fun hr y hy hl => ?_, fun y hy hl => ?_,
    ⟨fun z hz => by
      have : u2.isAnalyzed (IDX z) = R.1.isAnalyzed (IDX z) := by unfold isAnalyzed; rw [eAbit]
      rw [this]; rw [han] at hz; exact hanr.1 z hz, by rw [han]; exact hanr.2⟩,
    hD.kt, by rw [hcl, r2]; exact hD.cnd,
    fun y hy => by
      rw [hcl, r2] at hy
      exact (hD.cl1t y hy).imp id (fun h => by rw [hxt']; exact List.mem_append_left _ h)⟩
  · have hv' : R.1.isAnalyzed v = true := by unfold isAnalyzed; rw [← eAbit]; exact hv
    rw [han]; exact r3 v hv'
  · rw [eAbit, r4 v b hb1 hb2]; exact hD.oth v b hb1 hb2
  · rw [eA] at hy
    rcases List.mem_append.mp hy with h | h
    · exact hD.afal y h
    · obtain ⟨h1, h2, h3⟩ := r6 y h
      rw [hlits] at h1
      have ha := hall y h1 h2
      rw [eL] at h3
      refine ⟨ha.1, Nat.pos_of_ne_zero h3, ?_⟩
      have := ha.2.1; rw [hc.lvlVar] at this; omega
  · rw [hcl, r2] at hy
    rcases hD.cl1 y hy with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨hsub y h1, h2⟩
  all_goals
    rw [hxt'] at hy
    rcases List.mem_append.mp hy with h | h
  · rw [hcl, r2]; exact hD.cl2 y h hy'
  · simp at h; subst h; exact absurd hy' hnd
  · exact (hD.clo y h).mono hsub
  · simp at h; subst h
    refine ⟨fun hb' => absurd (hb ▸ hb') (by simp), fun _ _ z hz hne => ?_⟩
    rw [← hlits] at hz
    rcases r7 z (by simpa using hz) hne with h0 | ⟨w, hw, e⟩
    · exact Or.inl (by rw [← eL]; exact h0)
    · exact Or.inr ⟨w, by rw [han]; exact hw, e⟩
  · exact hD.red (hred' hr).2 y h hl
  · simp at h; subst h; exact (hred' hr).1
  · exact hD.ncand y h hl
  · simp at h; subst h; exact hnc

end DLSteps

theorem DLR.mono {s : Solver} {V : Nat} {cand : Ref} {K B : List Lit} {r1 r2 : Bool} {R : Solver × Option CRef × Bool}
    (h : DLR s V cand K B r1 R) (hr : r1 = false → r2 = false) : DLR s V cand K B r2 R := by
  rcases h with h | ⟨a, b, c⟩ | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨a, b, fun e => hr (c e)⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-! ### Steps of the analysis loop -/

section DLSteps2
variable {Φ : (Nat → Bool) → Prop} {s0 s : Solver} {V : Nat} {cand : Ref} {K B : List Lit} {i : Nat}
  {red : Bool} {u : Solver}

/-- The literal the analysis loop processes at position `i`: its negation is assigned above the root
  with a reason, which the loop reads from the analysis state. -/
theorem DL.atLit (hV : VB Φ s0 s) (hD : DL s V cand K B i red u) (hi : i < u.analyzed.size) :
    s.IsTrue (NOT (u.analyzed.get! i)) ∧ 0 < s.lvl (NOT (u.analyzed.get! i)) ∧
    s.ReasonAt (NOT (u.analyzed.get! i)) ∧
    u.reasonIdx (IDX (NOT (u.analyzed.get! i))) = s.reasonOf (NOT (u.analyzed.get! i)) ∧
    u.isBinaryReason (IDX (NOT (u.analyzed.get! i))) = s.binOf (NOT (u.analyzed.get! i)) ∧ u.mark = s.mark := by
  have hs := hV.inv
  have hc := hs.core
  obtain ⟨hxf, hx0, -⟩ := hD.afal _ (U32Vec.get!_mem_view _ _ hi)
  have hnt : s.IsTrue (NOT (u.analyzed.get! i)) := by
    have := (hc.valCons (NOT (u.analyzed.get! i))).1; rw [NOT_NOT] at this; exact this.mpr hxf
  have hnl : 0 < s.lvl (NOT (u.analyzed.get! i)) := by rw [hc.lvlVar]; exact hx0
  refine ⟨hnt, hnl, hs.reasons _ hnt hnl, ?_, ?_, ?_⟩
  · show u.reasonOf _ = _; rw [hD.af.reasonOf]
  · show u.binOf _ = _; rw [hD.af.binOf]
  · funext l; unfold mark; rw [hD.af.marks]

theorem DL.stepDec (hV : VB Φ s0 s) (hD : DL s V cand K B i red u) (hi : i < u.analyzed.size)
    (hd : (u.reasonIdx (IDX (NOT (u.analyzed.get! i))) == DECISION_REASON) = true) :
    DL s V cand K B (i + 1) red { u with clause := u.clause.push (u.analyzed.get! i) } := by
  obtain ⟨-, -, hR, eR, -, -⟩ := hD.atLit hV hi
  have hd' : s.reasonOf (NOT (u.analyzed.get! i)) = DECISION_REASON := by rw [← eR]; simpa using hd
  exact hD.dec hi rfl hd' (dec_not_bin hV.inv hR hd')

theorem DL.stepBinSkip (hV : VB Φ s0 s) (hD : DL s V cand K B i red u) (hi : i < u.analyzed.size)
    (hd : (u.reasonIdx (IDX (NOT (u.analyzed.get! i))) == DECISION_REASON) = false)
    (hb : u.isBinaryReason (IDX (NOT (u.analyzed.get! i))) = true)
    (ha : u.isAnalyzed (IDX (u.reasonIdx (IDX (NOT (u.analyzed.get! i))))) = true) :
    DL s V cand K B (i + 1) red u := by
  obtain ⟨-, -, -, eR, eB, -⟩ := hD.atLit hV hi
  rw [eR] at hd ha; rw [eB] at hb
  exact hD.binSkip hi rfl hb (by simpa using hd) (hD.ana _ ha)

theorem DL.stepBinAna (hV : VB Φ s0 s) (hD : DL s V cand K B i red u) (hi : i < u.analyzed.size)
    (hd : (u.reasonIdx (IDX (NOT (u.analyzed.get! i))) == DECISION_REASON) = false)
    (hb : u.isBinaryReason (IDX (NOT (u.analyzed.get! i))) = true)
    (ha : u.isAnalyzed (IDX (u.reasonIdx (IDX (NOT (u.analyzed.get! i))))) = false) :
    DL s V cand K B (i + 1) red (u.vivifyAnalyze (u.reasonIdx (IDX (NOT (u.analyzed.get! i))))) := by
  have hs := hV.inv
  obtain ⟨-, -, hR, eR, eB, -⟩ := hD.atLit hV hi
  rw [eR] at hd ha ⊢; rw [eB] at hb
  have hante : s.Ante (NOT (u.analyzed.get! i)) (s.reasonOf (NOT (u.analyzed.get! i))) ∧
      0 < s.lvl (s.reasonOf (NOT (u.analyzed.get! i))) := by
    rcases hR with ⟨hb', _⟩ | ⟨_, h1, h2, _⟩ | ⟨hb', _⟩
    · rw [hb] at hb'; simp at hb'
    · exact ⟨h1, h2⟩
    · rw [hb] at hb'; simp at hb'
  exact hD.binAna hs.core hi rfl hb (by simpa using hd) hante.1 hante.2 ha
    (idx_lt_bits hs hD.af (validLit_of_false hs.rsizes hante.1.1))

theorem DL.stepBinSub (hV : VB Φ s0 s) (hD : DL s V cand K B i red u) (hi : i < u.analyzed.size)
    (hb : u.isBinaryReason (IDX (NOT (u.analyzed.get! i))) = true)
    (hm : (vPos (u.mark (NOT (u.analyzed.get! i))) &&
      vPos (u.mark (u.reasonIdx (IDX (NOT (u.analyzed.get! i)))))) = true) :
    DLR s V cand K B red
      ({ u with conflictLit0 := NOT (u.analyzed.get! i),
                conflictLit1 := u.reasonIdx (IDX (NOT (u.analyzed.get! i))) }, some .binConflict, false) := by
  obtain ⟨hnt, hnl, -, eR, eB, em⟩ := hD.atLit hV hi
  rw [eB] at hb
  rw [em] at hm
  simp only [Bool.and_eq_true] at hm
  refine Or.inr (Or.inr (Or.inl ⟨rfl, u, hD.af, hD.ana, hD.oth, rfl, ?_, hm.1, hm.2⟩))
  show BinDer s.BinWatched (NOT (u.analyzed.get! i)) (u.reasonIdx (IDX (NOT (u.analyzed.get! i))))
  rw [eR]; exact hV.bok _ hnt hnl hb

theorem DL.stepLarge (hV : VB Φ s0 s)
    (hnr : ∀ l, s.IsTrue l → 0 < s.lvl l → s.binOf l = false → s.reasonOf l ≠ cand)
    (hD : DL s V cand K B i red u) (hi : i < u.analyzed.size)
    (hd : (u.reasonIdx (IDX (NOT (u.analyzed.get! i))) == DECISION_REASON) = false)
    (hb : u.isBinaryReason (IDX (NOT (u.analyzed.get! i))) = false) :
    ((u.vivifyDeduceLarge (NOT (u.analyzed.get! i)) (u.reasonIdx (IDX (NOT (u.analyzed.get! i))))).2 = true →
      DLR s V cand K B red
        ((u.vivifyDeduceLarge (NOT (u.analyzed.get! i)) (u.reasonIdx (IDX (NOT (u.analyzed.get! i))))).1,
          some (.large (u.reasonIdx (IDX (NOT (u.analyzed.get! i))))), false)) ∧
    DL s V cand K B (i + 1) (red || u.arena.redundant (u.reasonIdx (IDX (NOT (u.analyzed.get! i)))))
      (u.vivifyDeduceLarge (NOT (u.analyzed.get! i)) (u.reasonIdx (IDX (NOT (u.analyzed.get! i))))).1 := by
  have hs := hV.inv
  have hc := hs.core
  obtain ⟨hnt, hnl, hR, eR, eB, em⟩ := hD.atLit hV hi
  rw [eR] at hd ⊢; rw [eB] at hb
  generalize hx : u.analyzed.get! i = x at hnt hnl hR hd hb ⊢
  have hd' : s.reasonOf (NOT x) ≠ DECISION_REASON := by simpa using hd
  obtain ⟨hlive, _, hall⟩ : s.LiveRef (s.reasonOf (NOT x)) ∧ NOT x ∈ (s.clauseL (s.reasonOf (NOT x))).take 2 ∧
      ∀ y ∈ s.clauseL (s.reasonOf (NOT x)), y ≠ NOT x → s.Ante (NOT x) y := by
    rcases hR with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h1, h2, h3, _⟩
    · exact absurd h hd'
    · rw [hb] at h; simp at h
    · exact ⟨h1, h2, h3⟩
  have hcand : s.reasonOf (NOT x) ≠ cand := hnr (NOT x) hnt hnl hb
  have hr : s.reasonOf (NOT x) ∈ s.arena.chain 0 s.arena.sizeWards := hlive.1
  have hlits : (u.arena.lits (s.reasonOf (NOT x))).toList = s.clauseL (s.reasonOf (NOT x)) := by
    rw [lits_toList, ← clauseL_eq_litsL, hD.af.clauseL _ hlive.1]
  have hDR := deduceReason_spec (NOT x) (u.arena.lits (s.reasonOf (NOT x))) 0 true u hD.ana
  have hANR := deduceReason_anr (NOT x) (u.arena.lits (s.reasonOf (NOT x))) 0 true u hD.anr (by
    intro y hy; rw [hlits] at hy
    exact idx_lt_bits hs hD.af ((hs.ws.live _ hlive).2.2.2.2.2.2 y hy))
  have hredu : u.arena.redundant (s.reasonOf (NOT x)) = s.arena.redundant (s.reasonOf (NOT x)) :=
    (hD.af.arena.flags hr).2.1
  unfold vivifyDeduceLarge
  dsimp only
  rw [hredu]
  generalize vivifyDeduceReason (NOT x) (u.arena.lits (s.reasonOf (NOT x))) 0 true u = R at hDR hANR
  obtain ⟨u1, sb⟩ := R
  dsimp only
  have hA1 : AF u1 s := hDR.1.trans hD.af
  -- the promotion of a redundant reason
  have hP : ∃ u2, (if s.arena.redundant (s.reasonOf (NOT x)) = true then u1.recomputeAndPromote (s.reasonOf (NOT x))
      else u1) = u2 ∧ AF u2 u1 ∧ u2.clause = u1.clause ∧ u2.analyzed = u1.analyzed ∧ u2.asg = u1.asg := by
    split
    · have hl1 : u1.arena.Layout := hA1.arena.layout hs.layout
      have hr1 : s.reasonOf (NOT x) ∈ u1.arena.chain 0 u1.arena.sizeWards := by rw [hA1.arena.chain]; exact hr
      exact ⟨_, rfl, recomputeAndPromote_spec u1 _ hl1 hr1⟩
    · exact ⟨u1, rfl, AF.refl u1, rfl, rfl, rfl⟩
  obtain ⟨u2, e2, hu2, hcl2, han2, hasg2⟩ := hP
  rw [e2]
  refine ⟨fun hsb => ?_, hD.large hc hi hx hb hd' hcand hall hlits hDR hu2 hcl2 han2 hasg2 _
    (fun h => by simp only [Bool.or_eq_false_iff] at h; exact ⟨h.2, h.1⟩) hANR⟩
  obtain ⟨_, hmk⟩ := hDR.2.2.2.2.2.2 hsb
  have hA2 : AF u2 s := hu2.trans hA1
  refine Or.inr (Or.inr (Or.inr ⟨_, rfl, hA2, fun v hv => ?_, fun v b hb1 hb2 => ?_, hlive, hcand,
    fun y hy => ?_⟩))
  · have hv' : u1.isAnalyzed v = true := by unfold isAnalyzed abit abits at hv ⊢; rw [← hasg2]; exact hv
    rw [han2]; exact hDR.2.2.1 v hv'
  · have : u2.abit v b = u1.abit v b := by unfold abit abits; rw [hasg2]
    rw [this, hDR.2.2.2.1 v b hb1 hb2]; exact hD.oth v b hb1 hb2
  · rw [← em]; rw [← hlits] at hy; exact hmk y (by simpa using hy)

end DLSteps2

theorem vDeduceLoop_spec {Φ : (Nat → Bool) → Prop} {s0 s : Solver} (hV : VB Φ s0 s) (V : Nat) (cand : Ref)
    (K B : List Lit) (hnr : ∀ l, s.IsTrue l → 0 < s.lvl l → s.binOf l = false → s.reasonOf l ≠ cand)
    (i : Nat) (red : Bool) (u : Solver) (h : VDOK i u) (hD : DL s V cand K B i red u) :
    DLR s V cand K B red (vivifyDeduceLoop cand red i u h) := by
  rw [vivifyDeduceLoop]
  by_cases hi : i < u.analyzed.size
  · rw [dite_eq_left hi]
    dsimp only
    by_cases hd : (u.reasonIdx (IDX (NOT (u.analyzed.get! i))) == DECISION_REASON) = true
    · rw [dite_eq_left hd]
      exact vDeduceLoop_spec hV V cand K B hnr _ _ _ _ (hD.stepDec hV hi hd)
    rw [dite_eq_right hd]
    have hd' := Bool.eq_false_iff.mpr hd
    by_cases hb : u.isBinaryReason (IDX (NOT (u.analyzed.get! i))) = true
    · rw [dite_eq_left hb]
      by_cases hm : (vPos (u.mark (NOT (u.analyzed.get! i))) &&
          vPos (u.mark (u.reasonIdx (IDX (NOT (u.analyzed.get! i)))))) = true
      · rw [ite_eq_left hm]; exact hD.stepBinSub hV hi hb hm
      rw [ite_eq_right hm]
      by_cases ha : u.isAnalyzed (IDX (u.reasonIdx (IDX (NOT (u.analyzed.get! i))))) = true
      · rw [dite_eq_left ha]
        exact vDeduceLoop_spec hV V cand K B hnr _ _ _ _ (hD.stepBinSkip hV hi hd' hb ha)
      · rw [dite_eq_right ha]
        exact vDeduceLoop_spec hV V cand K B hnr _ _ _ _ (hD.stepBinAna hV hi hd' hb (Bool.eq_false_iff.mpr ha))
    rw [dite_eq_right hb]
    obtain ⟨hsub, hD'⟩ := hD.stepLarge hV hnr hi hd' (Bool.eq_false_iff.mpr hb)
    by_cases hs : (u.vivifyDeduceLarge (NOT (u.analyzed.get! i)) (u.reasonIdx (IDX (NOT (u.analyzed.get! i))))).2 = true
    · rw [ite_eq_left hs]; exact hsub hs
    · rw [ite_eq_right hs]
      exact (vDeduceLoop_spec hV V cand K B hnr _ _ _ _ hD').mono
        (fun h => by simp only [Bool.or_eq_false_iff] at h; exact h.1)
  · rw [dite_eq_right hi]
    have e : i = u.analyzed.size := by have := hD.iLe; omega
    subst e
    exact Or.inr (Or.inl ⟨rfl, hD, id⟩)
termination_by u.vars.toNat - i
decreasing_by
  all_goals first
    | exact VDOK.lt h hi rfl
    | exact VDOK.lt h hi (vivifyDeduceLarge_vars _ _ _)

/-! ### The certificate of the analysis loop -/

/-- The analysis invariant holds on every state the analysis loop reaches. -/
theorem vdReach_dl {Φ : (Nat → Bool) → Prop} {s0 s : Solver} (hV : VB Φ s0 s) (V : Nat) (cand : Ref)
    (K B : List Lit) (hnr : ∀ l, s.IsTrue l → 0 < s.lvl l → s.binOf l = false → s.reasonOf l ≠ cand)
    {i : Nat} {u : Solver} {j : Nat} {t : Solver} (r : VDReach i u j t) :
    ∀ red, DL s V cand K B i red u → ∃ red', DL s V cand K B j red' t := by
  induction r with
  | here => exact fun red hD => ⟨red, hD⟩
  | dec hi hd _ ih => exact fun red hD => ih red (hD.stepDec hV hi hd)
  | binSkip hi hd hb ha _ ih => exact fun red hD => ih red (hD.stepBinSkip hV hi hd hb ha)
  | binAna hi hd hb ha _ ih => exact fun red hD => ih red (hD.stepBinAna hV hi hd hb ha)
  | large hi hd hb _ ih => exact fun red hD => ih _ (hD.stepLarge hV hnr hi hd hb).2

/-- At most `vars` literals are analyzed: their variables are distinct and valid. -/
theorem DL.size_le {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) {V : Nat} {cand : Ref} {K B : List Lit}
    {i : Nat} {red : Bool} {u : Solver} (hD : DL s V cand K B i red u) : u.analyzed.size ≤ u.vars.toNat := by
  have := nodup_length_le s.vars.toNat ((u.analyzed.view.map IDX).map UInt32.toNat)
    (List.Pairwise.map UInt32.toNat (fun a b hab e => hab (UInt32.toNat_inj.mp e)) hD.anr.2)
    (by
      intro x hx
      simp only [List.map_map, List.mem_map, Function.comp] at hx
      obtain ⟨l, hl, rfl⟩ := hx
      exact validLit_of_false hs.rsizes (hD.afal l hl).1)
  rw [hD.af.vars]
  simpa using this

/-- The certificate of the analysis loop from its invariant. -/
theorem vdok_of_dl {Φ : (Nat → Bool) → Prop} {s0 s : Solver} (hV : VB Φ s0 s) {V : Nat} {cand : Ref}
    {K B : List Lit} (hnr : ∀ l, s.IsTrue l → 0 < s.lvl l → s.binOf l = false → s.reasonOf l ≠ cand)
    {i : Nat} {red : Bool} {u : Solver} (hD : DL s V cand K B i red u) : VDOK i u := fun _ _ r => by
  obtain ⟨_, hD'⟩ := vdReach_dl hV V cand K B hnr r red hD
  exact hD'.size_le hV.inv

/-! ### `vivify_deduce` -/

/-- The outcome of `vivify_deduce`: stopped, done with the analysis invariant (from the implied
  literal `implied`, or from the conflict or candidate clause), or a subsuming clause whose literals
  are marked or false at the root. -/
def DOK (s : Solver) (V : Nat) (cand : Ref) (conflict : Option CRef) (implied : Lit)
    (R : Solver × Option CRef × Bool) : Prop :=
  R.1.outOfResources = true ∨
  (R.2.1 = none ∧ ∃ K B, DL s V cand K B R.1.analyzed.size R.2.2 R.1 ∧
    (implied ≠ INVALID_LIT → K = [implied] ∧ NOT implied ∈ R.1.analyzed.view) ∧
    (implied = INVALID_LIT → K = [] ∧
      (∀ y ∈ (s.crefLits (conflict.getD (.large cand))).toList, (s.IsFalse y ∧ s.lvl y = 0) ∨ y ∈ R.1.analyzed.view) ∧
      (R.2.2 = false → s.crefRedundant (conflict.getD (.large cand)) = false))) ∨
  (R.2.1 = some .binConflict ∧ ∃ u, AF u s ∧ ANA u ∧
    (∀ v b, AnaBit b → b ≠ ABits.analyzed → u.abit v b = s.abit v b) ∧
    R.1 = { u with conflictLit0 := R.1.conflictLit0, conflictLit1 := R.1.conflictLit1 } ∧
    BinDer s.BinWatched R.1.conflictLit0 R.1.conflictLit1 ∧
    ∀ y ∈ [R.1.conflictLit0, R.1.conflictLit1], vPos (s.mark y) = true ∨ (s.IsFalse y ∧ s.lvl y = 0)) ∨
  (∃ r, R.2.1 = some (.large r) ∧ AF R.1 s ∧ ANA R.1 ∧
    (∀ v b, AnaBit b → b ≠ ABits.analyzed → R.1.abit v b = s.abit v b) ∧
    s.LiveRef r ∧ r ≠ cand ∧ ∀ y ∈ s.clauseL r, vPos (s.mark y) = true ∨ (s.IsFalse y ∧ s.lvl y = 0))

/-- The invariant of the analysis loop at its start from the conflict or candidate clause. -/
theorem vdl_start {Φ : (Nat → Bool) → Prop} {s0 s : Solver} (hV : VB Φ s0 s) (V : Nat) (cand : Ref)
    (conflict : Option CRef) (hS : ∀ y ∈ (s.crefLits (conflict.getD (.large cand))).toList, s.IsFalse y ∧ s.lvl y ≤ V)
    {u : Solver} (hA : AF u s) (hana : ANA u) (hoth : ∀ v b, AnaBit b → b ≠ ABits.analyzed → u.abit v b = s.abit v b)
    (hview : u.analyzed.view = (s.crefLits (conflict.getD (.large cand))).toList.filter (fun y => !vNeg (s.fixedValue y)))
    (hcl : u.clause.view = []) (hanr : ANR u) :
    DL s V cand [] ((s.crefLits (conflict.getD (.large cand))).toList.filter (fun y => !vNeg (s.fixedValue y))) 0
      (s.crefRedundant (conflict.getD (.large cand))) u := by
  have hc := hV.inv.core
  refine ⟨hA, fun z hz => by rw [hview]; exact hz, hana, hoth, fun y hy => ?_, Nat.zero_le _,
    fun y hy => by simp at hy, fun y hy => by rw [hcl] at hy; simp at hy, fun y hy => by simp at hy,
    fun y hy => by simp at hy, fun _ y hy => by simp at hy, fun y hy => by simp at hy,
    hanr, fun y hy => by simp at hy, by rw [hcl]; exact List.nodup_nil, fun y hy => by rw [hcl] at hy; simp at hy⟩
  rw [hview] at hy
  obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
  obtain ⟨hf, hlv⟩ := hS y hy1
  have h0 : s.lvl y ≠ 0 := fun e => by
    have := (fixedNeg hc y).mpr ⟨hf, e⟩; rw [this] at hy2; exact absurd hy2 (by simp)
  exact ⟨hf, Nat.pos_of_ne_zero h0, hlv⟩

/-- The analysis loop after the start of `vivify_deduce` from the conflict or candidate clause. -/
theorem startLoop_dok {Φ : (Nat → Bool) → Prop} {s0 s : Solver} (hV : VB Φ s0 s) (V : Nat) (cand : Ref)
    (conflict : Option CRef) {u : Solver}
    (hD : DL s V cand [] ((s.crefLits (conflict.getD (.large cand))).toList.filter (fun y => !vNeg (s.fixedValue y))) 0
      (s.crefRedundant (conflict.getD (.large cand))) u)
    (hnr : ∀ l, s.IsTrue l → 0 < s.lvl l → s.binOf l = false → s.reasonOf l ≠ cand) (h : VDOK 0 u) :
    DOK s V cand conflict INVALID_LIT
      (vivifyDeduceLoop cand (s.crefRedundant (conflict.getD (.large cand))) 0 u h) := by
  have hc := hV.inv.core
  rcases vDeduceLoop_spec hV V cand [] _ hnr 0 _ u h hD with h | ⟨h1, h2, h3⟩ | h | h
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨h1, [], _, h2, fun h => absurd rfl h, fun _ => ⟨rfl, fun y hy => ?_, h3⟩⟩)
    by_cases hn : vNeg (s.fixedValue y) = true
    · exact Or.inl ((fixedNeg hc y).mp hn)
    · exact Or.inr (h2.base y (List.mem_filter.mpr ⟨hy, by simp only [Bool.not_eq_true'] ; simpa using hn⟩))
  · obtain ⟨h1, u', a1, a2, a3, a4, a5, a6, a7⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨h1, u', a1, a2, a3, a4, a5, fun y hy => by
      simp at hy; rcases hy with rfl | rfl
      · exact Or.inl a6
      · exact Or.inl a7⟩))
  · obtain ⟨r, h1, a1, a2, a3, a4, a5, a6⟩ := h
    exact Or.inr (Or.inr (Or.inr ⟨r, h1, a1, a2, a3, a4, a5, fun y hy => Or.inl (a6 y hy)⟩))

/-- The promotion of a redundant conflict at the start of `vivify_deduce` is an analysis frame. -/
theorem deducePromote_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) (cand : Ref)
    (conflict : Option CRef) (hconf : ∀ c, conflict = some c → ConflictOK s s c ∧ c ≠ .large cand)
    {u : Solver} (hA : AF u s) :
    AF (u.vivifyDeducePromote conflict (conflict.getD (.large cand))) u ∧
      (u.vivifyDeducePromote conflict (conflict.getD (.large cand))).clause = u.clause ∧
      (u.vivifyDeducePromote conflict (conflict.getD (.large cand))).analyzed = u.analyzed ∧
      (u.vivifyDeducePromote conflict (conflict.getD (.large cand))).asg = u.asg := by
  cases conflict with
  | none => exact ⟨AF.refl u, rfl, rfl, rfl⟩
  | some c =>
    cases c with
    | binConflict => exact ⟨AF.refl u, rfl, rfl, rfl⟩
    | large r =>
      have hr : r ∈ s.arena.chain 0 s.arena.sizeWards := (hconf _ rfl).1.1.1
      unfold vivifyDeducePromote
      simp only [Option.getD_some, Option.isSome_some, Bool.true_and]
      split
      · have hl1 := hA.arena.layout hs.layout
        have hr1 : r ∈ u.arena.chain 0 u.arena.sizeWards := by rw [hA.arena.chain]; exact hr
        exact recomputeAndPromote_spec u r hl1 hr1
      · exact ⟨AF.refl u, rfl, rfl, rfl⟩

/-- The invariant of the analysis loop at its start from the conflict or candidate clause, after
  the promotion. -/
theorem deduceStart_dl {Φ : (Nat → Bool) → Prop} {s0 s : Solver} (hV : VB Φ s0 s) (V : Nat) (cand : Ref)
    (conflict : Option CRef) (hcl : ∀ v, s.abit v ABits.analyzed = false)
    (hS : ∀ y ∈ (s.crefLits (conflict.getD (.large cand))).toList, s.IsFalse y ∧ s.lvl y ≤ V)
    (hconf : ∀ c, conflict = some c → ConflictOK s s c ∧ c ≠ .large cand)
    (hndS : ((s.crefLits (conflict.getD (.large cand))).toList.map IDX).Nodup)
    (hc0 : s.clause.size = 0) (ha0 : s.analyzed.size = 0) :
    DL s V cand [] ((s.crefLits (conflict.getD (.large cand))).toList.filter (fun y => !vNeg (s.fixedValue y))) 0
      (s.crefRedundant (conflict.getD (.large cand)))
      ((vivifyDeduceStart (s.crefLits (conflict.getD (.large cand))) 0 true s).1.vivifyDeducePromote conflict
        (conflict.getD (.large cand))) := by
  have hs := hV.inv
  have ev : s.analyzed.view = [] := List.eq_nil_of_length_eq_zero (by simp [ha0])
  have evc : s.clause.view = [] := List.eq_nil_of_length_eq_zero (by simp [hc0])
  have hA0 : ANA s := fun v hv => by unfold isAnalyzed at hv; rw [hcl v] at hv; exact absurd hv (by simp)
  obtain ⟨d1, d2, d3, d4, d5, -⟩ := deduceStart_spec (s.crefLits (conflict.getD (.large cand))) 0 true s hA0
  rw [ev, List.nil_append, List.drop_zero] at d5
  have hszL : ∀ y ∈ (s.crefLits (conflict.getD (.large cand))).toList, (IDX y).toNat < s.asg.aBits.size :=
    fun y hy => idx_lt_bits hs (AF.refl s) (validLit_of_false hs.rsizes (hS y hy).1)
  have hanr1 : ANR (vivifyDeduceStart (s.crefLits (conflict.getD (.large cand))) 0 true s).1 :=
    ⟨deduceStart_anaRev _ 0 true s (by rw [ev]; simp) hszL,
      by rw [d5]; exact hndS.sublist (List.filter_sublist.map IDX)⟩
  generalize vivifyDeduceStart (s.crefLits (conflict.getD (.large cand))) 0 true s = R at d1 d2 d3 d4 d5 hanr1 ⊢
  obtain ⟨u, am⟩ := R
  dsimp only at d1 d2 d3 d4 d5 hanr1 ⊢
  obtain ⟨p1, p2, p3, p4⟩ := deducePromote_spec hs cand conflict hconf d1
  generalize u.vivifyDeducePromote conflict (conflict.getD (.large cand)) = u2 at p1 p2 p3 p4 ⊢
  have eAbit : ∀ v b, u2.abit v b = u.abit v b := by intro v b; unfold abit abits; rw [p4]
  refine vdl_start hV V cand conflict hS (p1.trans d1) (fun v hv => ?_) (fun v b hb1 hb2 => ?_) (by rw [p3, d5])
    (by rw [p2, d2, evc]) ⟨fun z hz => ?_, by rw [p3]; exact hanr1.2⟩
  · have hv' : u.isAnalyzed v = true := by unfold isAnalyzed; rw [← eAbit]; exact hv
    rw [p3]; exact d3 v hv'
  · rw [eAbit]; exact d4 v b hb1 hb2
  · rw [p3] at hz; unfold isAnalyzed; rw [eAbit]; exact hanr1.1 z hz

/-- The invariant of the analysis loop at its start from the implied literal. -/
theorem dl_implied {Φ : (Nat → Bool) → Prop} {s0 s : Solver} (hV : VB Φ s0 s) (V : Nat) (cand : Ref)
    (implied : Lit) (hcl : ∀ v, s.abit v ABits.analyzed = false)
    (hit : s.IsTrue implied) (hi0 : 0 < s.lvl implied) (hiV : s.lvl implied ≤ V)
    (hc0 : s.clause.size = 0) (ha0 : s.analyzed.size = 0) :
    DL s V cand [implied] [NOT implied] 0 false
      { s.vivifyAnalyze (NOT implied) with clause := (s.vivifyAnalyze (NOT implied)).clause.push implied } := by
  have hs := hV.inv
  have hc := hs.core
  have ev : s.analyzed.view = [] := List.eq_nil_of_length_eq_zero (by simp [ha0])
  have evc : s.clause.view = [] := List.eq_nil_of_length_eq_zero (by simp [hc0])
  have hA0 : ANA s := fun v hv => by unfold isAnalyzed at hv; rw [hcl v] at hv; exact absurd hv (by simp)
  have eA : (s.vivifyAnalyze (NOT implied)).analyzed.view = [NOT implied] := by
    rw [vivifyAnalyze_analyzed, ev]; rfl
  refine ⟨(af_with_clause _ _).trans (vivifyAnalyze_af s _), fun z hz => by show z ∈ _; rw [eA]; exact hz,
    vivifyAnalyze_ana hA0 _, fun v b hb1 hb2 => vivifyAnalyze_oth s _ v hb1 hb2, fun y hy => ?_, Nat.zero_le _,
    fun y hy => ?_, fun y hy => ?_, fun y hy => by simp at hy, fun y hy => by simp at hy,
    fun _ y hy => by simp at hy, fun y hy => by simp at hy, ?_, fun y hy => by simp at hy; rw [hy]; exact hit,
    ?_, fun y hy => ?_⟩
  · have hy' : y ∈ [NOT implied] := by rw [← eA]; exact hy
    simp at hy'; rw [hy']
    refine ⟨(hc.valCons implied).1.mp hit, by rw [hc.lvlVar]; exact hi0, by rw [hc.lvlVar]; exact hiV⟩
  · simp at hy; rw [hy]
    show implied ∈ ((s.vivifyAnalyze (NOT implied)).clause.push implied).view
    rw [U32Vec.view_push]; simp
  · have hy' : y ∈ ((s.vivifyAnalyze (NOT implied)).clause.push implied).view := hy
    rw [U32Vec.view_push, show (s.vivifyAnalyze (NOT implied)).clause = s.clause from rfl, evc] at hy'
    exact Or.inl hy'
  · have hsz := idx_lt_bits hs (AF.refl s) (validLit_of_false hs.rsizes ((hc.valCons implied).1.mp hit))
    have hA0' : ANR s := ⟨fun z hz => by rw [ev] at hz; simp at hz, by rw [ev]; simp⟩
    exact vivifyAnalyze_anr hA0' hsz (hcl _)
  · show ((s.vivifyAnalyze (NOT implied)).clause.push implied).view.Nodup
    rw [U32Vec.view_push, show (s.vivifyAnalyze (NOT implied)).clause = s.clause from rfl, evc]; simp
  · have hy' : y ∈ ((s.vivifyAnalyze (NOT implied)).clause.push implied).view := hy
    rw [U32Vec.view_push, show (s.vivifyAnalyze (NOT implied)).clause = s.clause from rfl, evc] at hy'
    exact Or.inl hy'

/-- The certificate of `vivify_deduce` (`VDPre`) from the facts at its start (as `vivifyDeduce_spec`). -/
theorem vivifyDeduce_pre {Φ : (Nat → Bool) → Prop} {s0 s : Solver} (hV : VB Φ s0 s) (V : Nat) (cand : Ref)
    (conflict : Option CRef) (implied : Lit) (hcl : ∀ v, s.abit v ABits.analyzed = false)
    (hI : implied ≠ INVALID_LIT → s.IsTrue implied ∧ 0 < s.lvl implied ∧ s.lvl implied ≤ V)
    (hS : implied = INVALID_LIT →
      ∀ y ∈ (s.crefLits (conflict.getD (.large cand))).toList, s.IsFalse y ∧ s.lvl y ≤ V)
    (hconf : ∀ c, conflict = some c → ConflictOK s s c ∧ c ≠ .large cand)
    (hndS : implied = INVALID_LIT → ((s.crefLits (conflict.getD (.large cand))).toList.map IDX).Nodup)
    (hnr : ∀ l, s.IsTrue l → 0 < s.lvl l → s.binOf l = false → s.reasonOf l ≠ cand)
    (hc0 : s.clause.size = 0) (ha0 : s.analyzed.size = 0) : VDPre s cand conflict implied := by
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · obtain ⟨hit, hi0, hiV⟩ := hI (by simpa using hi)
    exact vdok_of_dl hV hnr (dl_implied hV V cand implied hcl hit hi0 hiV hc0 ha0)
  · have hi' : implied = INVALID_LIT := by simpa using hi
    exact vdok_of_dl hV hnr (deduceStart_dl hV V cand conflict hcl (hS hi') hconf (hndS hi') hc0 ha0)

theorem vivifyDeduce_spec {Φ : (Nat → Bool) → Prop} {s0 s : Solver} (hV : VB Φ s0 s) (V : Nat) (cand : Ref)
    (conflict : Option CRef) (implied : Lit) (hcl : ∀ v, s.abit v ABits.analyzed = false)
    (hI : implied ≠ INVALID_LIT → s.IsTrue implied ∧ 0 < s.lvl implied ∧ s.lvl implied ≤ V)
    (hS : implied = INVALID_LIT →
      ∀ y ∈ (s.crefLits (conflict.getD (.large cand))).toList, s.IsFalse y ∧ s.lvl y ≤ V)
    (hconf : ∀ c, conflict = some c → ConflictOK s s c ∧ c ≠ .large cand)
    (hndS : implied = INVALID_LIT → ((s.crefLits (conflict.getD (.large cand))).toList.map IDX).Nodup)
    (hnr : ∀ l, s.IsTrue l → 0 < s.lvl l → s.binOf l = false → s.reasonOf l ≠ cand)
    (hc0 : s.clause.size = 0) (ha0 : s.analyzed.size = 0) (h : VDPre s cand conflict implied) :
    DOK s V cand conflict implied (s.vivifyDeduce cand conflict implied h) := by
  have hs := hV.inv
  have hc := hs.core
  unfold vivifyDeduce
  by_cases hi : implied = INVALID_LIT
  · rw [dite_eq_right (by simp [hi])]
    subst hi
    dsimp only
    have hD := deduceStart_dl hV V cand conflict hcl (hS rfl) hconf (hndS rfl) hc0 ha0
    have hA0 : ANA s := fun v hv => by unfold isAnalyzed at hv; rw [hcl v] at hv; exact absurd hv (by simp)
    obtain ⟨d1, -, d3, d4, -, d6⟩ := deduceStart_spec (s.crefLits (conflict.getD (.large cand))) 0 true s hA0
    cases conflict with
    | none =>
      rw [ite_eq_right (by simp)]
      exact startLoop_dok hV V cand none hD hnr _
    | some c =>
      obtain ⟨hcok, hcne⟩ := hconf c rfl
      simp only [Option.getD_some, Option.isSome_some, Bool.true_and] at hD d1 d3 d4 d6 ⊢
      by_cases ham : (vivifyDeduceStart (s.crefLits c) 0 true s).2 = true
      · rw [ite_eq_left ham]
        obtain ⟨_, hmk⟩ := d6 ham
        cases c with
        | binConflict =>
          refine Or.inr (Or.inr (Or.inl ⟨rfl, _, d1, d3, d4, rfl, ?_, fun y hy => ?_⟩))
          · show BinDer s.BinWatched (vivifyDeduceStart _ 0 true s).1.conflictLit0
              (vivifyDeduceStart _ 0 true s).1.conflictLit1
            rw [d1.c0, d1.c1]; exact BinDer.of_bin hcok.1
          · show _ = true ∨ _
            have hy' : y ∈ (s.crefLits CRef.binConflict).toList := by
              have e0 : (vivifyDeduceStart (s.crefLits CRef.binConflict) 0 true s).1.vivifyDeducePromote
                  (some CRef.binConflict) CRef.binConflict = (vivifyDeduceStart (s.crefLits CRef.binConflict) 0 true s).1 := rfl
              rw [e0, d1.c0, d1.c1] at hy; simpa [crefLits] using hy
            by_cases hn : vNeg (s.fixedValue y) = true
            · exact Or.inr ((fixedNeg hc y).mp hn)
            · exact Or.inl (hmk y (by simpa using hy') (by simpa using hn))
        | large r =>
          refine Or.inr (Or.inr (Or.inr ⟨r, rfl, hD.af, hD.ana, hD.oth, hcok.1, fun e => hcne (by rw [e]),
            fun y hy => ?_⟩))
          have hy' : y ∈ (s.crefLits (CRef.large r)).toList := by
            simp only [crefLits]; rw [lits_toList, ← clauseL_eq_litsL]; exact hy
          by_cases hn : vNeg (s.fixedValue y) = true
          · exact Or.inr ((fixedNeg hc y).mp hn)
          · exact Or.inl (hmk y (by simpa using hy') (by simpa using hn))
      · rw [ite_eq_right ham]
        exact startLoop_dok hV V cand (some c) hD hnr _
  · rw [dite_eq_left (by simpa using hi)]
    obtain ⟨hit, hi0, hiV⟩ := hI hi
    have hD := dl_implied hV V cand implied hcl hit hi0 hiV hc0 ha0
    rcases vDeduceLoop_spec hV V cand [implied] [NOT implied] hnr 0 false _ _ hD with h | ⟨h1, h2, _⟩ | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, [implied], _, h2, fun _ => ⟨rfl, h2.base _ (by simp)⟩, fun h => absurd h hi⟩)
    · obtain ⟨h1, u', a1, a2, a3, a4, a5, a6, a7⟩ := h
      exact Or.inr (Or.inr (Or.inl ⟨h1, u', a1, a2, a3, a4, a5, fun y hy => by
        simp at hy; rcases hy with rfl | rfl
        · exact Or.inl a6
        · exact Or.inl a7⟩))
    · obtain ⟨r, h1, a1, a2, a3, a4, a5, a6⟩ := h
      exact Or.inr (Or.inr (Or.inr ⟨r, h1, a1, a2, a3, a4, a5, fun y hy => Or.inl (a6 y hy)⟩))

/-! ### The semantics of the deduction -/

section Sem
variable {s : Solver} {V : Nat} {cand : Ref} {K B : List Lit} {red : Bool} {u : Solver}

theorem take_size_mem {x : Lit} (hx : x ∈ u.analyzed.view) :
    x ∈ u.analyzed.view.take u.analyzed.size := by
  rw [List.take_of_length_le (by simp)]; exact hx

theorem DL.closed (h : DL s V cand K B u.analyzed.size red u) : AnaClosed s u.analyzed.view :=
  fun x hx => h.clo x (take_size_mem hx)

/-- The analyzed literals are false under every assignment falsifying the deduced clause and
  satisfying the reasons and the root-level units. -/
theorem DL.sem {Φ : (Nat → Bool) → Prop} (hs : SInv Φ s) (h : DL s V cand K B u.analyzed.size red u)
    (val : Lit → Bool) (hneg : ∀ y, val (NOT y) = !val y) (hcl : ∀ y ∈ u.clause.view, val y = false)
    (hbin : ∀ x ∈ u.analyzed.view, s.binOf (NOT x) = true → val (NOT x) = true ∨ val (s.reasonOf (NOT x)) = true)
    (hlarge : ∀ x ∈ u.analyzed.view, LargeR s x → ∃ y ∈ s.clauseL (s.reasonOf (NOT x)), val y = true)
    (hroot : ∀ y, s.IsFalse y → s.lvl y = 0 → val y = false) :
    ∀ x ∈ u.analyzed.view, val x = false :=
  ana_sem hs (fun x hx => ⟨(h.afal x hx).1, (h.afal x hx).2.1⟩) h.closed val hneg
    (fun x hx _ hd => hcl x (h.cl2 x (take_size_mem hx) hd)) hbin (fun x hx hb hd => hlarge x hx ⟨hb, hd⟩) hroot

theorem reason_true {Φ : (Nat → Bool) → Prop} (hs : SInv Φ s) {x : Lit} (hf : s.IsFalse x) (h0 : 0 < s.lvl x) :
    s.IsTrue (NOT x) ∧ 0 < s.lvl (NOT x) ∧ s.ReasonAt (NOT x) := by
  have hc := hs.core
  have hnt : s.IsTrue (NOT x) := by
    have := (hc.valCons (NOT x)).1; rw [NOT_NOT] at this; exact this.mpr hf
  have hnl : 0 < s.lvl (NOT x) := by rw [hc.lvlVar]; exact h0
  exact ⟨hnt, hnl, hs.reasons _ hnt hnl⟩

/-- Under an assignment satisfying the formula and falsifying the deduced clause, all analyzed
  literals are false. -/
theorem DL.beta {Φ : (Nat → Bool) → Prop} (hs : SInv Φ s) (h : DL s V cand K B u.analyzed.size red u)
    (β : Nat → Bool) (hβ : Φ β) (hcl : ∀ y ∈ u.clause.view, litVal β y = false) :
    ∀ x ∈ u.analyzed.view, litVal β x = false := by
  refine h.sem hs (litVal β) (litVal_NOT β) hcl (fun x hx hb => ?_) (fun x hx hl => ?_) (fun y hy h0 => ?_)
  · obtain ⟨hnt, hnl, _⟩ := reason_true hs (h.afal x hx).1 (h.afal x hx).2.1
    obtain ⟨y, hy, hv⟩ := hs.binImp _ hnt hnl hb β hβ
    simp at hy; rcases hy with rfl | rfl
    · exact Or.inl hv
    · exact Or.inr hv
  · obtain ⟨_, _, hR⟩ := reason_true hs (h.afal x hx).1 (h.afal x hx).2.1
    rcases hR with ⟨_, e⟩ | ⟨e, _⟩ | ⟨_, hlive, _⟩
    · exact absurd e hl.2
    · rw [hl.1] at e; simp at e
    · exact hs.db _ (Or.inl ⟨_, hlive, rfl⟩) β hβ
  · have hnt : s.IsTrue (NOT y) := by
      have := (hs.core.valCons (NOT y)).1; rw [NOT_NOT] at this; exact this.mpr hy
    obtain ⟨z, hz, hv⟩ := hs.roots _ hnt (by rw [hs.core.lvlVar]; exact h0) β hβ
    simp at hz; subst hz; rw [litVal_NOT] at hv; simpa using hv

/-- Under an assignment satisfying the irredundant clauses other than the candidate, the binary
  clauses and the root-level units, and falsifying the deduced clause, all analyzed literals are
  false (when only irredundant reasons are used). -/
theorem DL.tau {Φ : (Nat → Bool) → Prop} (hs : SInv Φ s) (hbok : BinRsnOK s s.BinWatched)
    (h : DL s V cand K B u.analyzed.size false u) (τ : Lit → Bool) (hneg : ∀ y, τ (NOT y) = !τ y)
    (hirr : ∀ r, s.LiveRef r → s.arena.redundant r = false → r ≠ cand → ∃ y ∈ s.clauseL r, τ y = true)
    (hbinW : ∀ a b, s.BinWatched a b → τ a = true ∨ τ b = true)
    (hroot : ∀ y, s.IsFalse y → s.lvl y = 0 → τ y = false) (hcl : ∀ y ∈ u.clause.view, τ y = false) :
    ∀ x ∈ u.analyzed.view, τ x = false := by
  refine h.sem hs τ hneg hcl (fun x hx hb => ?_) (fun x hx hl => ?_) hroot
  · obtain ⟨hnt, hnl, _⟩ := reason_true hs (h.afal x hx).1 (h.afal x hx).2.1
    exact hbok _ hnt hnl hb τ hneg hbinW
  · obtain ⟨_, _, hR⟩ := reason_true hs (h.afal x hx).1 (h.afal x hx).2.1
    rcases hR with ⟨_, e⟩ | ⟨e, _⟩ | ⟨_, hlive, _⟩
    · exact absurd e hl.2
    · rw [hl.1] at e; simp at e
    · exact hirr _ hlive (h.red rfl x (take_size_mem hx) hl) (h.ncand x (take_size_mem hx) hl)

end Sem

end Solver
end LeanKissat
