import LeanKissat.Proofs.VivifyOutcome

/-!
# `vivify_clause`

A candidate of a vivification round: a candidate satisfied at the root is removed; otherwise the
unit-reason check makes it no reason, the sorted literals are assumed, the deduction analyses the
outcome, and `vivify_outcome` vivifies the candidate. Every candidate keeps the round state `VC`
(`vivifyClause_spec`).
-/

namespace LeanKissat
namespace Solver
open Arena

theorem idx_nodup_of_false {s : Solver} (hc : s.Core) {L : List Lit} (hnd : L.Nodup)
    (hf : ∀ x ∈ L, s.IsFalse x) : (L.map IDX).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map]
  exact hnd.imp_of_mem (fun hx hy hne e => hne (false_eq_of_idx hc (hf _ hx) (hf _ hy) e))

/-- A candidate satisfied at the root is removed. -/
theorem garbage_sat {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (hC : VC Φ s0 t) (hoor : t.outOfResources = false)
    {cand : Ref} (hlive : t.LiveRef cand) {l : Lit} (hl : l ∈ t.clauseL cand) (hrt : t.RootTrue l) :
    CRes Φ s0 cand false t (t.markClauseAsGarbage cand) := by
  have hs := hC.vb.inv
  have hc := hs.core
  have G := garbage_facts hs.layout hlive.1
  -- the candidate is no reason: its root-true literal is not false
  have hnr : NRc cand t := by
    intro x hx hx0 hb hr
    rcases hs.reasons x hx hx0 with ⟨_, e⟩ | ⟨e, _⟩ | ⟨_, _, _, hall, _⟩
    · exact ref_ne_decision hs hlive.1 (hr ▸ e)
    · rw [hb] at e; simp at e
    · rw [hr] at hall
      by_cases e : l = x
      · subst e; rw [hrt.2] at hx0; omega
      · exact true_not_false hc hrt.1 (hall l hl e).1
  have hcov : CovRel t (t.markClauseAsGarbage cand) := by
    have G' := G
    generalize t.markClauseAsGarbage cand = u at G' ⊢
    refine cov_of_sub (cand := cand) (d := [l]) (fun c hc' hne => ?_) (fun x hx => ?_) hc
      (fun τ hτ => ⟨l, by simp, hτ.roots l ((rootTrue_congr G'.keep.asg l).mpr hrt)⟩)
      (fun y hy => by simp at hy; subst hy; exact Or.inl hl) G'.flg
    · rcases hc' with ⟨x, hx, hxr, rfl⟩ | ⟨a, b, hab, rfl⟩
      · have hxne : x ≠ cand := fun e => hne (by rw [e])
        exact Or.inl ⟨x, (G'.live x).mpr ⟨hx, hxne⟩, by rw [G'.red x hx.1]; exact hxr, (G'.clauseL x hx.1).symm⟩
      · refine Or.inr ⟨a, b, ?_, rfl⟩
        unfold BinWatched entries watchesOf at *; rw [G'.watches]; exact hab
    · exact (rootTrue_congr G'.keep.asg x).mpr hx
  have hV := hC.vb.garbage hlive hnr (Or.inr hcov)
  have hK := G.keep
  have hana := hK.ana
  simp only [anaSide, Prod.mk.injEq] at hana
  refine Or.inr ⟨⟨hV, by rw [hK.propagate]; unfold trailL; rw [hK.asg]; exact hC.prop,
    fun v b hb => by unfold abit abits; rw [hK.asg]; exact hC.clean v b hb, by rw [hana.1]; exact hC.clauseEmpty,
    hC.marks.congr hK.marks (by have := flg_of_anaSide hK.ana; exact Flg.vars this),
    by rw [anaSide_analyzed hK.ana]; exact hC.anaEmpty⟩,
    by rw [hana.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hoor, hK.refs, fun x hx hne => (G.live x).mpr ⟨hx, hne⟩,
    fun x hx _ hu => (OWB.of_bound hc hs.levelOK hu).congr hK.asg (G.clauseL x hx.1)⟩

/-- The facts kept from the state before the assumptions to the state `t2`. -/
structure PreOut (Φ : (Nat → Bool) → Prop) (s0 t : Solver) (cand : Ref) (t2 : Solver) : Prop where
  vc : VC Φ s0 t2
  nr : NRc cand t2
  live : t2.LiveRef cand
  cl : t2.clauseL cand = t.clauseL cand
  oor : t2.outOfResources = false
  refs : t2.refsL = t.refsL
  rootT : ∀ l, t2.RootTrue l → t.RootTrue l
  rootF : ∀ l, t.IsFalse l → t.lvl l = 0 → t2.IsFalse l ∧ t2.lvl l = 0
  arena : t2.arena = t.arena
  ow : ∀ r, t.OW r → t2.OW r

theorem lits_valid {Φ : (Nat → Bool) → Prop} {t : Solver} (hs : SInv Φ t) {cand : Ref} (hlive : t.LiveRef cand) :
    ∀ l ∈ t.clauseL cand, l ≠ INVALID_LIT := by
  intro l hl e
  have hv := (hs.ws.live cand hlive).2.2.2.2.2.2 l hl
  have := hs.ws.varsBound
  unfold ValidLit at hv; rw [IDX_toNat, e] at hv; unfold INVALID_LIT at hv
  have h2 : (UInt32.ofNat 0xFFFFFFFF).toNat = 4294967295 := rfl
  rw [h2] at hv; omega

/-- The unit-reason check: the candidate becomes no reason. -/
theorem pre_spec {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (hC : VC Φ s0 t) (hoor : t.outOfResources = false)
    {cand : Ref} (hlive : t.LiveRef cand) (hnroot : ∀ l ∈ t.clauseL cand, ¬ t.RootTrue l) :
    PreOut Φ s0 t cand ((INC! t vivify_checks).vivifyReasonBacktrack cand (t.arena.lits cand)) := by
  unfold vivifyReasonBacktrack
  have hs := hC.vb.inv
  have hc := hs.core
  have hC1 := hC.stats (t.stats.add Counters.idx_vivify_checks 1)
  have hlits : (t.arena.lits cand).toList = t.clauseL cand := by rw [lits_toList, ← clauseL_eq_litsL]
  have hnd : (t.arena.lits cand).toList.Nodup := by rw [hlits]; exact (hs.ws.live cand hlive).2.1
  have hinv : ∀ l ∈ (t.arena.lits cand).toList, l ≠ INVALID_LIT := by rw [hlits]; exact lits_valid hs hlive
  obtain ⟨R1, R2⟩ := reasonUnit_spec (INC! t vivify_checks) hC1.vb.inv.core cand (t.arena.lits cand) hnd hinv
  generalize hR : (INC! t vivify_checks).vivifyReasonUnit cand (t.arena.lits cand) = R at R1 R2
  generalize ht1 : (INC! t vivify_checks) = t1 at hC1 R1 R2
  have e1 : t1.asg = t.asg ∧ t1.arena = t.arena ∧ t1.outOfResources = t.outOfResources ∧ t1.level = t.level := by
    rw [← ht1]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hRA : ∀ l, t1.IsTrue l → 0 < t1.lvl l → t1.ReasonAt l := by
    have := hC1.vb.inv.reasons; exact this
  cases R with
  | none =>
    refine ⟨hC1, fun l hl hl0 hb hr => ?_, by unfold LiveRef refsL; rw [e1.2.1]; exact hlive,
      by unfold clauseL; rw [e1.2.1], by rw [e1.2.2.1]; exact hoor, by unfold refsL; rw [e1.2.1],
      fun l h => by unfold RootTrue IsTrue lvl at *; rw [← e1.1]; exact h,
      fun l h1 h2 => by unfold IsFalse lvl at *; rw [e1.1]; exact ⟨h1, h2⟩, e1.2.1,
      fun r h => h.congr e1.1 (by unfold clauseL; rw [e1.2.1])⟩
    rcases hRA l hl hl0 with ⟨_, e⟩ | ⟨e, _⟩ | ⟨_, _, hmem, hall, _⟩
    · exact ref_ne_decision hC1.vb.inv (by unfold refsL; rw [e1.2.1]; exact hlive.1) (hr ▸ e)
    · rw [hb] at e; simp at e
    · rw [hr] at hmem hall
      have hcl : t1.clauseL cand = (t.arena.lits cand).toList := by rw [hlits]; unfold clauseL; rw [e1.2.1]
      rw [hcl] at hmem hall
      rcases R2 rfl l (List.mem_of_mem_take hmem) hl (fun x hx hne => (hall x hx hne).1) with h | h
      · exact absurd h (by unfold binOf at hb; simpa using hb)
      · exact h hr
  | some unit =>
    show PreOut Φ s0 t cand (t1.backtrackWithoutUpdatingPhases (t1.level' unit - 1))
    obtain ⟨u1, u2, u3⟩ := R1 unit rfl
    have hlv0 : t1.lvl unit ≠ 0 := by
      intro e; apply hnroot unit (by rw [← hlits]; exact u1)
      unfold RootTrue IsTrue lvl at *; rw [← e1.1]; exact ⟨u2, e⟩
    have hle := hC1.vb.inv.levelOK.trueLe unit u2
    have eL : (t1.level' unit - 1).toNat = t1.lvl unit - 1 := by
      have e' : (t1.level' unit).toNat = t1.lvl unit := rfl
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]; simp [e']
    obtain ⟨hV2, hB⟩ := hC1.vb.backtrack_lt (L := t1.level' unit - 1) (by rw [eL]; omega)
    obtain ⟨n1, n2, _⟩ := backtrack_oor_refs t1 (t1.level' unit - 1)
    have hv2 := backtrack_vars t1 (t1.level' unit - 1)
    have ha2 : (t1.backtrackWithoutUpdatingPhases (t1.level' unit - 1)).analyzed = t1.analyzed :=
      anaSide_analyzed (backtrack_anaSide _ _)
    generalize ht2 : t1.backtrackWithoutUpdatingPhases (t1.level' unit - 1) = t2 at hV2 hB n1 n2 hv2 ha2
    have eL2 : t2.lvl = t1.lvl := by funext x; simp [lvl, hB.aLevel]
    have eB2 : t2.binOf = t1.binOf := by funext x; simp [binOf, isBinaryReason, abit, abits, hB.bits]
    have eR2 : t2.reasonOf = t1.reasonOf := by funext x; simp [reasonOf, reasonIdx, hB.aReason]
    have hc2 := hV2.inv.core
    refine ⟨⟨hV2, hB.prop, fun v b hb => by unfold abit abits; rw [hB.bits]; exact hC1.clean v b hb,
      by rw [n2]; exact hC1.clauseEmpty, hC1.marks.congr hB.marks hv2, by rw [ha2]; exact hC1.anaEmpty⟩,
      fun l hl hl0 hb hr => ?_,
      by unfold LiveRef refsL; rw [hB.arena, e1.2.1]; exact hlive, by unfold clauseL; rw [hB.arena, e1.2.1],
      by rw [n1, e1.2.2.1]; exact hoor, by unfold refsL; rw [hB.arena, e1.2.1], fun l h => ?_, fun l h1 h2 => ?_,
      by rw [hB.arena, e1.2.1], fun r h => (h.congr e1.1 (by unfold clauseL; rw [e1.2.1])).backtrack hB
        hC1.vb.inv.core hc2 hV2.inv.levelOK⟩
    · -- the only true literal of the candidate is unassigned now
      have hl1 := hB.trueTo l hl
      rw [eL2] at hl0; rw [eB2] at hb; rw [eR2] at hr
      rcases hRA l hl1 hl0 with ⟨_, e⟩ | ⟨e, _⟩ | ⟨_, _, hmem, hall, _⟩
      · exact ref_ne_decision hC1.vb.inv (by unfold refsL; rw [e1.2.1]; exact hlive.1) (hr ▸ e)
      · rw [hb] at e; simp at e
      · rw [hr] at hmem hall
        have hcl : t1.clauseL cand = (t.arena.lits cand).toList := by rw [hlits]; unfold clauseL; rw [e1.2.1]
        rw [hcl] at hmem hall
        have hlu : l = unit := Classical.byContradiction fun e =>
          true_not_false hC1.vb.inv.core u2 (hall unit u1 (Ne.symm e)).1
        subst hlu
        have := hV2.inv.levelOK.trueLe l hl
        rw [eL2, hB.level, eL] at this; omega
    · have hl1 := hB.trueTo l h.1
      have : t1.RootTrue l := ⟨hl1, by rw [← eL2]; exact h.2⟩
      unfold RootTrue IsTrue lvl at *; rw [← e1.1]; exact this
    · have h1' : t1.IsFalse l := by unfold IsFalse at *; rw [e1.1]; exact h1
      have h2' : t1.lvl l = 0 := by unfold lvl at *; rw [e1.1]; exact h2
      have hk := hB.keep (NOT l) (not_true_of_false hC1.vb.inv.core h1')
        (by rw [hC1.vb.inv.core.lvlVar, h2']; exact Nat.zero_le _)
      exact ⟨false_of_not_true hc2 hk, by rw [eL2]; exact h2'⟩

/-! ### The deduced clause -/

section Ded
variable {s : Solver} {V : Nat} {cand : Ref} {K B : List Lit} {red : Bool} {r : Solver}

/-- The deduced clause consists of `K` and negations of decisions among the first `V` levels. -/
theorem DL.clause_sub {Φ : (Nat → Bool) → Prop} {s0 : Solver} (hV : VB Φ s0 s)
    (h : DL s V cand K B r.analyzed.size red r) {L : List Lit} (hK : ∀ y ∈ K, y ∈ L)
    (hVT : ∀ j, 1 ≤ j → j ≤ V → NOT (s.frameDecision.get! j) ∈ L) :
    ∀ y ∈ r.clause.view, y ∈ L := by
  have hs := hV.inv
  have hc := hs.core
  intro y hy
  rcases h.cl1 y hy with h1 | ⟨h1, h2⟩
  · exact hK y h1
  · obtain ⟨hf, h0, hlv⟩ := h.afal y h1
    have hnt := not_true_of_false hc hf
    have hnl : 0 < s.lvl (NOT y) := by rw [hc.lvlVar]; exact h0
    have hb := dec_not_bin hs (hs.reasons _ hnt hnl) h2
    have hd := hV.dr _ hnt hnl hb h2
    have hle := hs.levelOK.trueLe _ hnt
    have := hVT (s.lvl (NOT y)) hnl (by rw [hc.lvlVar]; exact hlv)
    rw [hd, NOT_NOT] at this; exact this

/-- The deduced clause is implied by the formula. -/
theorem DL.implied {Φ : (Nat → Bool) → Prop} (hs : SInv Φ s) (h : DL s V cand K B r.analyzed.size red r)
    (hstart : ∀ β, Φ β → (∀ x ∈ r.analyzed.view, litVal β x = false) → (∀ y ∈ K, litVal β y = false) → False) :
    Implied Φ r.clause.view := by
  intro β hβ
  apply Classical.byContradiction
  intro hno
  have hcl : ∀ y ∈ r.clause.view, litVal β y = false := by
    intro y hy
    cases e : litVal β y with
    | false => rfl
    | true => exact absurd ⟨y, hy, e⟩ hno
  exact hstart β hβ (h.beta hs β hβ hcl) (fun y hy => hcl y (h.kc y hy))

end Ded

/-- The candidate is an asymmetric tautology with respect to the irredundant clauses when only
  irredundant reasons were used: removing it keeps the coverage. -/
theorem ded_cov {Φ : (Nat → Bool) → Prop} {s0 s : Solver} {V : Nat} {cand : Ref} {K B : List Lit} {r u : Solver}
    (hV : VB Φ s0 s) (h : DL s V cand K B r.analyzed.size false r) (hlu : u.arena.Layout) (hcu : u.LiveRef cand)
    (hval : u.asg.values = s.asg.values) (hlvl : u.asg.aLevel = s.asg.aLevel)
    (hlive : ∀ x, u.LiveRef x ↔ s.LiveRef x) (hclL : ∀ x ∈ s.refsL, u.clauseL x = s.clauseL x)
    (hred : ∀ x ∈ s.refsL, u.arena.redundant x = s.arena.redundant x) (hbin : ∀ a b, u.BinWatched a b ↔ s.BinWatched a b)
    (hK : ∀ y ∈ K, y ∈ u.clauseL cand) (hcc : ∀ y ∈ r.clause.view, y ∈ u.clauseL cand) (hcore : u.Core)
    (hstart : ∀ τ, TauOK (u.markClauseAsGarbage cand) τ → (∀ x ∈ r.analyzed.view, τ x = false) →
      (∀ y ∈ K, τ y = false) → False) :
    CovRel u (u.markClauseAsGarbage cand) := by
  have hs := hV.inv
  have G := garbage_facts hlu hcu.1
  have eT : ∀ l, u.IsTrue l ↔ s.IsTrue l := fun l => by unfold IsTrue; rw [hval]
  have eF : ∀ l, u.IsFalse l ↔ s.IsFalse l := fun l => by unfold IsFalse; rw [hval]
  have eL : ∀ l, u.lvl l = s.lvl l := fun l => by unfold lvl; rw [hlvl]
  refine cov_of_sub (cand := cand) (d := u.clauseL cand) (fun c hc' hne => ?_) (fun x hx => ?_) hcore
    (fun τ hτ => ?_) (fun y hy => Or.inl hy) G.flg
  · rcases hc' with ⟨x, hx, hxr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · have hxne : x ≠ cand := fun e => hne (by rw [e])
      exact Or.inl ⟨x, (G.live x).mpr ⟨hx, hxne⟩, by rw [G.red x hx.1]; exact hxr, (G.clauseL x hx.1).symm⟩
    · refine Or.inr ⟨a, b, ?_, rfl⟩
      unfold BinWatched entries watchesOf at *; rw [G.watches]; exact hab
  · exact (rootTrue_congr G.keep.asg x).mpr hx
  · apply Classical.byContradiction
    intro hno
    have hcf : ∀ y ∈ u.clauseL cand, τ y = false := by
      intro y hy
      cases e : τ y with
      | false => rfl
      | true => exact absurd ⟨y, hy, e⟩ hno
    have hirr : ∀ x, s.LiveRef x → s.arena.redundant x = false → x ≠ cand → ∃ y ∈ s.clauseL x, τ y = true := by
      intro x hx hxr hne
      have hxu := (hlive x).mpr hx
      obtain ⟨y, hy, hv⟩ := hτ.irr _ (Or.inl ⟨x, (G.live x).mpr ⟨hxu, hne⟩,
        by rw [G.red x hxu.1, hred x hx.1]; exact hxr, rfl⟩)
      exact ⟨y, by rw [G.clauseL x hxu.1, hclL x hx.1] at hy; exact hy, hv⟩
    have hbinW : ∀ a b, s.BinWatched a b → τ a = true ∨ τ b = true := by
      intro a b hab
      obtain ⟨y, hy, hv⟩ := hτ.irr [a, b] (Or.inr ⟨a, b, by
        have := (hbin a b).mpr hab
        unfold BinWatched entries watchesOf at *; rw [G.watches]; exact this, rfl⟩)
      simp at hy; rcases hy with rfl | rfl
      · exact Or.inl hv
      · exact Or.inr hv
    have hroot : ∀ y, s.IsFalse y → s.lvl y = 0 → τ y = false := by
      intro y hy h0
      have hrt : (u.markClauseAsGarbage cand).RootTrue (NOT y) := by
        rw [rootTrue_congr G.keep.asg]
        exact ⟨(eT _).mpr (not_true_of_false hs.core hy), by rw [eL, hs.core.lvlVar]; exact h0⟩
      have := hτ.roots _ hrt; rw [hτ.neg] at this; simpa using this
    have hA := h.tau hs hV.bok τ hτ.neg hirr hbinW hroot (fun y hy => hcf y (hcc y hy))
    exact hstart τ hτ hA (fun y hy => hcf y (hK y hy))

/-! ### From the assumptions to the outcome -/

theorem crefLits_toList_large (s : Solver) (r : Ref) : (s.crefLits (.large r)).toList = s.clauseL r := by
  simp only [crefLits]; rw [lits_toList, ← clauseL_eq_litsL]

theorem crefLits_toList_bin (s : Solver) : (s.crefLits .binConflict).toList = [s.conflictLit0, s.conflictLit1] := by
  simp [crefLits]

/-- The facts at the deduction of `vivify_clause`. -/
theorem ded_pre {Φ : (Nat → Bool) → Prop} {s0 S : Solver} {cand : Ref} {sorted : Array Lit} {A : VivifyAssume}
    (hA : VAOut Φ s0 S cand sorted.toList A) (hlive : S.LiveRef cand)
    (hcov : ∀ l ∈ S.clauseL cand, l ∈ sorted.toList ∨ (S.IsFalse l ∧ S.lvl l = 0))
    (hnroot : ∀ l ∈ sorted.toList, ¬ (S.IsFalse l ∧ S.lvl l = 0) ∧ ¬ (S.IsTrue l ∧ S.lvl l = 0))
    (hsub : ∀ l ∈ sorted.toList, l ∈ S.clauseL cand) :
    ∃ V, V ≤ A.s.level.toNat ∧ (∀ j, 1 ≤ j → j ≤ V → NOT (A.s.frameDecision.get! j) ∈ sorted.toList) ∧
    let implied := if A.implied != INVALID_LIT then A.s.vivifyBetterImplied sorted else INVALID_LIT
    (implied ≠ INVALID_LIT → implied ∈ sorted.toList ∧ A.s.IsTrue implied ∧ 0 < A.s.lvl implied ∧
      A.s.lvl implied ≤ V ∧ A.conflict = none ∧ A.s.propagate = A.s.trailL.length) ∧
    (implied = INVALID_LIT → ∀ y ∈ (A.s.crefLits (A.conflict.getD (.large cand))).toList,
      A.s.IsFalse y ∧ A.s.lvl y ≤ V) ∧
    (implied = INVALID_LIT → ((A.s.crefLits (A.conflict.getD (.large cand))).toList.map IDX).Nodup) ∧
    (∀ c, A.conflict = some c → ConflictOK A.s A.s c ∧ c ≠ .large cand ∧ V = A.s.level.toNat ∧
      A.s.level ≠ 0 ∧ implied = INVALID_LIT) ∧
    (A.conflict = none → implied = INVALID_LIT → (∀ l ∈ sorted.toList, A.s.IsFalse l ∧ A.s.lvl l ≤ V) ∧
      V = min sorted.size A.s.level.toNat ∧ A.s.propagate = A.s.trailL.length) ∧
    (implied = INVALID_LIT → A.implied = INVALID_LIT) := by
  obtain ⟨hV, hR, _, _, V, hVle, hVT, hcase⟩ := hA
  have hs := hV.inv
  have hc := hs.core
  have hliveA : A.s.LiveRef cand := (hR.db.live cand).mpr hlive
  have hpermA := hR.db.perm cand hlive
  have hvalid : ∀ l ∈ sorted.toList, l ≠ INVALID_LIT := by
    intro l hl
    exact lits_valid hs hliveA l (hpermA.mem_iff.mpr (hsub l hl))
  -- sorted literals are not true at the root of the state after the assumptions
  have hnrt : ∀ l ∈ sorted.toList, A.s.IsTrue l → 0 < A.s.lvl l := by
    intro l hl ht
    apply Nat.pos_of_ne_zero; intro h0
    exact (hnroot l hl).2 (hR.rootT l ht h0)
  -- the literals of the candidate are sorted or false at the root
  have hcandF : ∀ y ∈ A.s.clauseL cand, (∀ l ∈ sorted.toList, A.s.IsFalse l ∧ A.s.lvl l ≤ V) →
      A.s.IsFalse y ∧ A.s.lvl y ≤ V := by
    intro y hy hall
    rcases hcov y (hpermA.mem_iff.mp hy) with h1 | ⟨h1, h2⟩
    · exact hall y h1
    · obtain ⟨a1, a2⟩ := hR.rootF y h1 h2; exact ⟨a1, by rw [a2]; exact Nat.zero_le _⟩
  have hcandN : ((A.s.crefLits (.large cand)).toList).Nodup := by
    rw [crefLits_toList_large]; exact (hs.ws.live cand hliveA).2.1
  refine ⟨V, hVle, hVT, ?_⟩
  dsimp only
  rcases hcase with ⟨c, hc1, hc2, hc3, hc4, hc5, hc6⟩ | ⟨hc1, hc2, ⟨l, hl, ht⟩, hc4, hc5⟩ | ⟨hc1, hc2, hc3, hc4, hc5⟩
  · -- a conflict
    have hI : (if A.implied != INVALID_LIT then A.s.vivifyBetterImplied sorted else INVALID_LIT) = INVALID_LIT := by
      rw [ite_eq_right (by simp [hc2])]
    rw [hI]
    have hfal : ∀ y ∈ (A.s.crefLits c).toList, A.s.IsFalse y ∧ A.s.lvl y ≤ V := by
      intro y hy
      cases c with
      | binConflict =>
        rw [crefLits_toList_bin] at hy; simp at hy
        rcases hy with rfl | rfl
        · refine ⟨hc3.2.1, ?_⟩
          have := hs.levelOK.trueLe _ (not_true_of_false hc hc3.2.1); rw [hc.lvlVar] at this; omega
        · refine ⟨hc3.2.2, ?_⟩
          have := hs.levelOK.trueLe _ (not_true_of_false hc hc3.2.2); rw [hc.lvlVar] at this; omega
      | large r =>
        rw [crefLits_toList_large] at hy
        refine ⟨hc3.2 y hy, ?_⟩
        have := hs.levelOK.trueLe _ (not_true_of_false hc (hc3.2 y hy)); rw [hc.lvlVar] at this; omega
    refine ⟨fun h => absurd rfl h, fun _ => by rw [hc1]; exact hfal, fun _ => ?_, fun c' hc' => ?_,
      fun h => by rw [hc1] at h; simp at h, fun _ => hc2⟩
    · rw [hc1]
      show ((A.s.crefLits c).toList.map IDX).Nodup
      refine idx_nodup_of_false hc ?_ (fun y hy => (hfal y hy).1)
      cases c with
      | binConflict =>
        rw [crefLits_toList_bin]
        have := (hs.ws.bin _ _ hc3.1).2.2.2
        simp [this]
      | large r => rw [crefLits_toList_large]; exact (hs.ws.live r hc3.1).2.1
    · rw [hc1] at hc'; simp at hc'; subst hc'
      exact ⟨hc3, hc4, hc5, hc6, rfl⟩
  · -- an implied literal
    obtain ⟨b1, b2⟩ := betterImplied_spec A.s hc sorted ⟨l, hl, ht⟩
    have hne := hvalid _ b1
    have hI : (if A.implied != INVALID_LIT then A.s.vivifyBetterImplied sorted else INVALID_LIT) =
        A.s.vivifyBetterImplied sorted := by rw [ite_eq_left (by simpa using hc2)]
    rw [hI]
    refine ⟨fun _ => ⟨b1, b2, hnrt _ b1 b2, by rw [hc4]; exact hs.levelOK.trueLe _ b2, hc1, hc5⟩,
      fun h => absurd h hne, fun h => absurd h hne, fun c hc' => by rw [hc1] at hc'; simp at hc',
      fun _ h => absurd h hne, fun h => absurd h hne⟩
  · -- all sorted literals false
    have hI : (if A.implied != INVALID_LIT then A.s.vivifyBetterImplied sorted else INVALID_LIT) = INVALID_LIT := by
      rw [ite_eq_right (by simp [hc2])]
    rw [hI, hc1]
    have hfal : ∀ y ∈ (A.s.crefLits (.large cand)).toList, A.s.IsFalse y ∧ A.s.lvl y ≤ V := by
      intro y hy; rw [crefLits_toList_large] at hy; exact hcandF y hy hc3
    refine ⟨fun h => absurd rfl h, fun _ => hfal, fun _ => idx_nodup_of_false hc hcandN (fun y hy => (hfal y hy).1),
      fun c hc' => by simp at hc', fun _ _ => ⟨hc3, by rw [hc4]; simp, hc5⟩, fun _ => hc2⟩

/-- The state after the deduction and unmarking, relative to the state `A` after the assumptions:
  the analysis frame up to the conflict literals and the marks. -/
theorem oin_base {Φ : (Nat → Bool) → Prop} {s0 S t2 A r : Solver} {cand : Ref} {sorted : Array Lit}
    (hV : VB Φ s0 A) (hR : VR S A) (hNR : NRc cand A) (hlive : S.LiveRef cand)
    (hSm : S.marks = (t2.vivifyMarkSorted sorted).marks) (hSv : S.vars = t2.vars) (hm2 : MarksClean t2)
    (hAF : AF { r with conflictLit0 := A.conflictLit0, conflictLit1 := A.conflictLit1 } A) (hana : ANA r)
    (hoth : ∀ v b, AnaBit b → b ≠ ABits.analyzed → r.abit v b = A.abit v b) (hlv : r.levels = A.levels) (hshv : r.shrinkable = A.shrinkable) :
    let X := r.vivifyUnmarkSorted sorted
    VB Φ s0 X ∧ NRc cand X ∧ X.LiveRef cand ∧ MarksClean X ∧ ANA X ∧
    (∀ v b, AnaBit b → b ≠ ABits.analyzed → X.abit v b = false) ∧
    X.IsTrue = A.IsTrue ∧ X.IsFalse = A.IsFalse ∧ X.lvl = A.lvl ∧ X.binOf = A.binOf ∧ X.reasonOf = A.reasonOf ∧
    (∀ x, X.LiveRef x ↔ A.LiveRef x) ∧ (∀ x ∈ A.refsL, X.clauseL x = A.clauseL x) ∧
    X.BinWatched = A.BinWatched ∧ X.level = A.level ∧ X.propagate = A.propagate ∧ X.trailL = A.trailL ∧
    X.frameDecision = A.frameDecision ∧ X.refsL = A.refsL ∧ X.arena.Layout ∧ X.asg.values = A.asg.values ∧
    X.asg.aLevel = A.asg.aLevel ∧ (∀ x ∈ A.refsL, X.arena.redundant x = A.arena.redundant x) ∧ X.Core ∧
    X.clause = r.clause ∧ X.analyzed = r.analyzed ∧ X.conflictLit0 = r.conflictLit0 ∧ X.conflictLit1 = r.conflictLit1 ∧
    X.outOfResources = r.outOfResources := by
  intro X
  generalize hY : ({ r with conflictLit0 := A.conflictLit0, conflictLit1 := A.conflictLit1 } : Solver) = Y at hAF
  have hVY := hV.of_af hAF (by rw [← hY]; exact hlv) (by rw [← hY]; exact hshv)
  have eXY : X.asg = Y.asg ∧ X.arena = Y.arena ∧ X.watches = Y.watches ∧ X.level = Y.level ∧
      X.propagate = Y.propagate ∧ X.frameTrail = Y.frameTrail ∧ X.frameDecision = Y.frameDecision := by
    rw [← hY]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hSM : SFrM X Y := by
    rw [← hY]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, fun _ h => h, rfl, rfl,
      (vivifyUnmarkSorted_sz r sorted).trans (by sz_rfl)⟩
  have hVX := hVY.of_same hSM
  have eT : X.IsTrue = A.IsTrue := by funext l; unfold IsTrue; rw [eXY.1, hAF.values]
  have eF : X.IsFalse = A.IsFalse := by funext l; unfold IsFalse; rw [eXY.1, hAF.values]
  have eL : X.lvl = A.lvl := by funext l; unfold lvl; rw [eXY.1, hAF.aLevel]
  have eB : X.binOf = A.binOf := by
    have := hAF.binOf; funext l; unfold binOf isBinaryReason abit abits at *; rw [eXY.1]
    exact congrFun this l
  have eR : X.reasonOf = A.reasonOf := by
    have := hAF.reasonOf; funext l; unfold reasonOf reasonIdx at *; rw [eXY.1]; exact congrFun this l
  have eRefs : X.refsL = A.refsL := by unfold refsL; rw [eXY.2.1]; exact hAF.refsL
  have eLive : ∀ x, X.LiveRef x ↔ A.LiveRef x := by
    intro x; have := hAF.liveRef x; unfold LiveRef refsL at *; rw [eXY.2.1]; exact this
  have eCl : ∀ x ∈ A.refsL, X.clauseL x = A.clauseL x := by
    intro x hx; have := hAF.clauseL x hx; unfold clauseL at *; rw [eXY.2.1]; exact this
  have eBW : X.BinWatched = A.BinWatched := by
    have := hAF.binWatched; funext a b; unfold BinWatched entries watchesOf at *; rw [eXY.2.2.1]
    exact congrFun (congrFun this a) b
  have eRed : ∀ x ∈ A.refsL, X.arena.redundant x = A.arena.redundant x := by
    intro x hx; rw [eXY.2.1]; exact (hAF.arena.flags hx).2.1
  have hXm : r.marks = (t2.vivifyMarkSorted sorted).marks := by
    have := hAF.marks; rw [← hY] at this; exact this.trans (hR.marks.trans hSm)
  refine ⟨hVX, fun l hl h0 hb => ?_, (eLive cand).mpr ((hR.db.live cand).mpr hlive), unmark_clean t2 sorted hm2 hXm
    (by have := hAF.vars; rw [← hY] at this; exact this.trans ((Flg.vars hR.flg).trans hSv)),
    fun v hv => hana v hv, fun v b hb hb' => ?_, eT, eF, eL, eB, eR, eLive, eCl, eBW,
    by rw [eXY.2.2.2.1, hAF.level], by rw [eXY.2.2.2.2.1, hAF.propagate], by unfold trailL; rw [eXY.1, hAF.trail],
    by rw [eXY.2.2.2.2.2.2, hAF.frameDecision], eRefs, hVX.inv.layout, by rw [eXY.1, hAF.values],
    by rw [eXY.1, hAF.aLevel], eRed, hVX.inv.core, rfl, rfl, rfl, rfl, rfl⟩
  · rw [eT] at hl; rw [eL] at h0; rw [eB] at hb; rw [eR]; exact hNR l hl h0 hb
  · show r.abit v b = false
    rw [hoth v b hb hb']; exact hR.clean v b hb

theorem af_c01 {u A : Solver} (h : AF u A) :
    AF ({ u with conflictLit0 := A.conflictLit0, conflictLit1 := A.conflictLit1 } : Solver) A := by
  rw [← h.c0, ← h.c1]; exact h

/-- The conflict, or the candidate without a conflict, has a literal not false at the root: a
  conflict false at the root contradicts the root watches (`VB.r0`). -/
theorem ded_nonroot {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (hV : VB Φ s0 t) {cand : Ref}
    {sorted : Array Lit} (hsub : ∀ l ∈ sorted.toList, l ∈ t.clauseL cand)
    (hnr : ∀ l ∈ sorted.toList, ¬ (t.IsFalse l ∧ t.lvl l = 0) ∧ ¬ (t.IsTrue l ∧ t.lvl l = 0))
    (hssz : 3 ≤ sorted.size) {conflict : Option CRef} (hconf : ∀ c, conflict = some c → ConflictOK t t c) :
    ∃ y ∈ (t.crefLits (conflict.getD (.large cand))).toList, ¬ (t.IsFalse y ∧ t.lvl y = 0) := by
  have hs := hV.inv
  have hc := hs.core
  cases hcf : conflict with
  | none =>
    have hne : sorted.toList ≠ [] := by intro e; rw [← Array.length_toList, e] at hssz; simp at hssz
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨l, by show l ∈ (t.crefLits (.large cand)).toList; rw [crefLits_toList_large]; exact hsub l hl,
      (hnr l hl).1⟩
  | some c =>
    have h1 := hconf c hcf
    show ∃ y ∈ (t.crefLits c).toList, _
    refine Classical.byContradiction fun hall => ?_
    have hall' : ∀ y ∈ (t.crefLits c).toList, t.IsFalse y ∧ t.lvl y = 0 :=
      fun y hy => Classical.byContradiction fun h => hall ⟨y, hy, h⟩
    cases c with
    | binConflict =>
      have hrow := hV.r0 _ (Or.inr ⟨_, _, h1.1, rfl⟩)
      obtain ⟨a1, a2⟩ := hall' t.conflictLit1 (by rw [crefLits_toList_bin]; simp)
      obtain ⟨y, hy, hyt, _⟩ := hrow.binRoot rfl
        ⟨a1, Or.inr ⟨not_mem_trail_of_lvl0 hs hV.unfl a2, a2, rfl⟩⟩ a2
      simp at hy
      rcases hy with rfl | rfl
      · exact true_not_false hc hyt h1.2.1
      · exact true_not_false hc hyt h1.2.2
    | large x =>
      obtain ⟨h3, _, -⟩ := hs.ws.live x h1.1
      have h3' : 3 ≤ (t.clauseL x).length := by unfold clauseL; simp; omega
      obtain ⟨w0, w1, x', rest, hcl⟩ : ∃ w0 w1 x' rest, t.clauseL x = w0 :: w1 :: x' :: rest := by
        generalize t.clauseL x = L at h3'
        match L, h3' with
        | [], h => simp at h
        | [_], h => simp at h
        | [_, _], h => simp at h
        | w0 :: w1 :: x' :: rest, _ => exact ⟨w0, w1, x', rest, rfl⟩
      have hrow := hV.r0 _ (Or.inl ⟨x, h1.1, rfl⟩)
      obtain ⟨a1, a2⟩ := hall' w0 (by rw [crefLits_toList_large, hcl]; simp)
      obtain ⟨y, hy, hyt, _⟩ := hrow.rootWatch hcl (Or.inl rfl)
        ⟨a1, Or.inr ⟨not_mem_trail_of_lvl0 hs hV.unfl a2, a2, rfl⟩⟩ a2
      exact true_not_false hc hyt (h1.2 y hy)

/-- At the end of the analysis, an analyzed literal leads to a decision: following the reasons
  backwards on the trail, a reason of the same level is analyzed (`Tight`, `Clo`), so the earliest
  analyzed literal is a decision and is in the deduced clause. -/
theorem DL.clause_ne {Φ : (Nat → Bool) → Prop} {s0 s : Solver} (hV : VB Φ s0 s) {V : Nat} {cand : Ref}
    {K B : List Lit} {red : Bool} {u : Solver} (hD : DL s V cand K B u.analyzed.size red u)
    {x : Lit} (hx : x ∈ u.analyzed.view) : ∃ y, y ∈ u.clause.view := by
  have hs := hV.inv
  have hc := hs.core
  have htk : u.analyzed.view.take u.analyzed.size = u.analyzed.view := by
    apply List.take_of_length_le; rw [U32Vec.length_view]; exact Nat.le_refl _
  suffices H : ∀ n, ∀ x ∈ u.analyzed.view, s.trailL.idxOf (NOT x) = n → ∃ y, y ∈ u.clause.view from
    H _ x hx rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro x hx hn
  have hxt : x ∈ u.analyzed.view.take u.analyzed.size := by rw [htk]; exact hx
  obtain ⟨hf, hl0, _⟩ := hD.afal x hx
  have ht : s.IsTrue (NOT x) := not_true_of_false hc hf
  have hl0' : 0 < s.lvl (NOT x) := by rw [hc.lvlVar]; exact hl0
  -- an analyzed literal of the reason, earlier on the trail
  have step : ∀ y, s.IsFalse y → s.Before (NOT y) (NOT x) → (∃ z ∈ u.analyzed.view, IDX z = IDX y) →
      ∃ w, w ∈ u.clause.view := by
    intro y hyf hbef ⟨z, hz, hzi⟩
    have hzf := (hD.afal z hz).1
    have hzy : z = y := by
      rcases (IDX_eq_iff z y).mp hzi with e | e
      · exact e
      · exfalso; rw [e] at hzf; exact true_not_false hc (not_true_of_false hc hyf) hzf
    subst hzy
    exact ih _ (by rw [← hn]; exact Before.idx_lt hs hbef) z hz rfl
  rcases hs.reasons (NOT x) ht hl0' with ⟨_, hd⟩ | ⟨hb, hante, hrl, _⟩ | ⟨hb, hlive, _, hall, htight⟩
  · exact ⟨x, hD.cl2 x hxt hd⟩
  · obtain ⟨hrf, _, hbef⟩ := hante
    exact step _ hrf (hbef hrl) ((hD.clo x hxt).1 hb)
  · have hd := ref_ne_decision hs hlive.1
    obtain ⟨y, hy, hne, hyl⟩ := htight
    have hyl0 : 0 < s.lvl y := by rw [hyl]; exact hl0'
    obtain ⟨hyf, _, hbef⟩ := hall y hy hne
    rcases (hD.clo x hxt).2 hb hd y hy hne with h0 | hz
    · omega
    · exact step y hyf (hbef hyl0) hz

/-- The certificate of the deduction after the assumptions. -/
theorem ded_vdpre {Φ : (Nat → Bool) → Prop} {s0 S : Solver} {cand : Ref} {sorted : Array Lit} {A : VivifyAssume}
    (hA : VAOut Φ s0 S cand sorted.toList A) (hlive : S.LiveRef cand)
    (hcov : ∀ l ∈ S.clauseL cand, l ∈ sorted.toList ∨ (S.IsFalse l ∧ S.lvl l = 0))
    (hnroot : ∀ l ∈ sorted.toList, ¬ (S.IsFalse l ∧ S.lvl l = 0) ∧ ¬ (S.IsTrue l ∧ S.lvl l = 0))
    (hsub : ∀ l ∈ sorted.toList, l ∈ S.clauseL cand)
    (hcl0 : S.clause.size = 0) (han0 : S.analyzed.size = 0) :
    let implied := if A.implied != INVALID_LIT then A.s.vivifyBetterImplied sorted else INVALID_LIT
    VDPre A.s cand A.conflict implied := by
  intro implied
  obtain ⟨V, -, -, P1, P2, P3, P4, -, -⟩ := ded_pre hA hlive hcov hnroot hsub
  obtain ⟨hV, hR, hNR, -, -⟩ := hA
  exact vivifyDeduce_pre hV V cand A.conflict implied (fun v => hR.clean v _ anaBit_analyzed)
    (fun h => let p := P1 h; ⟨p.2.1, p.2.2.1, p.2.2.2.1⟩) P2 (fun c hc => ⟨(P4 c hc).1, (P4 c hc).2.1⟩) P3 hNR
    (by rw [hR.clause]; exact hcl0) (by rw [hR.analyzed]; exact han0)

/-- The outcome input from the deduction. -/
theorem ded_oin {Φ : (Nat → Bool) → Prop} {s0 S t2 : Solver} {cand : Ref} {sorted : Array Lit} {A : VivifyAssume}
    (hA : VAOut Φ s0 S cand sorted.toList A) (hcS : S.Core)
    (hSm : S.marks = (t2.vivifyMarkSorted sorted).marks) (hSv : S.vars = t2.vars) (hm2 : MarksClean t2)
    (hlive : S.LiveRef cand)
    (hsub : ∀ l ∈ sorted.toList, l ∈ S.clauseL cand)
    (hcov : ∀ l ∈ S.clauseL cand, l ∈ sorted.toList ∨ (S.IsFalse l ∧ S.lvl l = 0))
    (hsnd : sorted.toList.Nodup)
    (hnroot : ∀ l ∈ sorted.toList, ¬ (S.IsFalse l ∧ S.lvl l = 0) ∧ ¬ (S.IsTrue l ∧ S.lvl l = 0))
    (hssz : 3 ≤ sorted.size) (hMK : ∀ x, vPos (S.mark x) = true → x ∈ sorted.toList)
    (hcl0 : S.clause.size = 0) (han0 : S.analyzed.size = 0) (hoorS : S.outOfResources = false)
    (hAX : A.implied = INVALID_LIT → A.s.level.toNat ≤ sorted.size) :
    let implied := if A.implied != INVALID_LIT then A.s.vivifyBetterImplied sorted else INVALID_LIT
    ∀ hD : VDPre A.s cand A.conflict implied,
    OIn Φ s0 cand sorted implied A.conflict (A.s.vivifyDeduce cand A.conflict implied hD).2.1
      (A.s.vivifyDeduce cand A.conflict implied hD).2.2
      ((A.s.vivifyDeduce cand A.conflict implied hD).1.vivifyUnmarkSorted sorted) ∧
    ((A.s.vivifyDeduce cand A.conflict implied hD).1.vivifyUnmarkSorted sorted).level = A.s.level ∧
    ((A.s.vivifyDeduce cand A.conflict implied hD).1.vivifyUnmarkSorted sorted).refsL = S.refsL ∧
    (∀ x, ((A.s.vivifyDeduce cand A.conflict implied hD).1.vivifyUnmarkSorted sorted).LiveRef x ↔ S.LiveRef x) ∧
    (∀ r B, S.LiveRef r → A.s.OWB r B →
      ((A.s.vivifyDeduce cand A.conflict implied hD).1.vivifyUnmarkSorted sorted).OWB r B) := by
  intro implied hDp
  obtain ⟨V, hVle, hVT, P1, P2, P3, P4, P5, P6⟩ := ded_pre hA hlive hcov hnroot hsub
  obtain ⟨hV, hR, hNR, hPOS, -⟩ := hA
  have hs := hV.inv
  have hc := hs.core
  have D := vivifyDeduce_spec hV V cand A.conflict implied (fun v => hR.clean v _ anaBit_analyzed)
    (fun h => let p := P1 h; ⟨p.2.1, p.2.2.1, p.2.2.2.1⟩) P2 (fun c hc => ⟨(P4 c hc).1, (P4 c hc).2.1⟩) P3 hNR
    (by rw [hR.clause]; exact hcl0) (by rw [hR.analyzed]; exact han0) hDp
  have hLV := vivifyDeduce_levels A.s cand A.conflict implied hDp
  have hSHV := vivifyDeduce_shrinkable A.s cand A.conflict implied hDp
  have hoor : (A.s.vivifyDeduce cand A.conflict implied hDp).1.outOfResources = false := by
    rw [vivifyDeduce_outOfResources, hR.outOfResources]; exact hoorS
  generalize A.s.vivifyDeduce cand A.conflict implied hDp = R at D hoor hLV hSHV ⊢
  obtain ⟨r, sub, red⟩ := R
  dsimp only at D hoor hLV hSHV ⊢
  have hliveA : A.s.LiveRef cand := (hR.db.live cand).mpr hlive
  have hpermA := hR.db.perm cand hlive
  have hMKA : ∀ x, vPos (A.s.mark x) = true → x ∈ sorted.toList := fun x hx =>
    hMK x (by unfold mark at *; rw [← hR.marks]; exact hx)
  -- the sorted literals in the state after the assumptions
  have hnrA : ∀ l ∈ sorted.toList, ¬ (A.s.IsFalse l ∧ A.s.lvl l = 0) ∧ ¬ (A.s.IsTrue l ∧ A.s.lvl l = 0) := by
    intro l hl
    refine ⟨fun ⟨h1, h2⟩ => (hnroot l hl).1 ?_, fun ⟨h1, h2⟩ => (hnroot l hl).2 (hR.rootT l h1 h2)⟩
    obtain ⟨a1, a2⟩ := hR.rootT (NOT l) (not_true_of_false hc h1) (by rw [hc.lvlVar]; exact h2)
    exact ⟨false_of_not_true hcS a1, by rw [← hcS.lvlVar]; exact a2⟩
  have hsubA : ∀ l ∈ sorted.toList, l ∈ A.s.clauseL cand := fun l hl => hpermA.mem_iff.mpr (hsub l hl)
  have hcovA : ∀ l ∈ A.s.clauseL cand, l ∈ sorted.toList ∨ (A.s.IsFalse l ∧ A.s.lvl l = 0) := by
    intro l hl
    rcases hcov l (hpermA.mem_iff.mp hl) with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr (hR.rootF l h1 h2)
  -- the outcome input from the base facts and the case facts
  have mk : ∀ (Y : Solver), AF { Y with conflictLit0 := A.s.conflictLit0, conflictLit1 := A.s.conflictLit1 } A.s →
      ANA Y → (∀ v b, AnaBit b → b ≠ ABits.analyzed → Y.abit v b = A.s.abit v b) → Y.levels = A.s.levels → Y.shrinkable = A.s.shrinkable →
      Y.outOfResources = false →
      (∀ x, sub = some x → SubOK (Y.vivifyUnmarkSorted sorted) cand x) →
      (sub = none → ∀ c, A.conflict = some c → ConflictOK (Y.vivifyUnmarkSorted sorted) (Y.vivifyUnmarkSorted sorted) c) →
      (sub = none → ∀ z ∈ Y.clause.view, z ∈ sorted.toList) → (sub = none → Y.clause.view.Nodup) →
      (sub = none → Implied Φ Y.clause.view) →
      (sub = none → red = false → (A.conflict.isSome = true ∨ implied ≠ INVALID_LIT) →
        (Y.vivifyUnmarkSorted sorted).arena.redundant cand = false →
        CovRel (Y.vivifyUnmarkSorted sorted) ((Y.vivifyUnmarkSorted sorted).markClauseAsGarbage cand)) →
      (sub = none → implied ≠ INVALID_LIT → implied ∈ Y.clause.view) →
      (sub = none → implied = INVALID_LIT → 0 < Y.clause.size ∧ ∀ z ∈ Y.clause.view, A.s.IsFalse z ∧
        0 < A.s.lvl z ∧ A.s.lvl z ≤ A.s.level.toNat ∧ A.s.reasonOf (NOT z) = DECISION_REASON) →
      OIn Φ s0 cand sorted implied A.conflict sub red (Y.vivifyUnmarkSorted sorted) ∧
        (Y.vivifyUnmarkSorted sorted).level = A.s.level ∧ (Y.vivifyUnmarkSorted sorted).refsL = S.refsL ∧
        (∀ x, (Y.vivifyUnmarkSorted sorted).LiveRef x ↔ S.LiveRef x) ∧
        (∀ r B, S.LiveRef r → A.s.OWB r B → (Y.vivifyUnmarkSorted sorted).OWB r B) := by
    intro Y hAF hana hoth hlvY hshY hoorY q1 q2 q3 q4 q5 q6 q7 q8
    obtain ⟨b1, b2, b3, b4, b5, b6, eT, eF, eL, eB, eR, eLive, eCl, eBW, eLv, eP, eTr, eFd, eRf, _, _, _, _, _,
      eC, eA, _, _, eN⟩ := oin_base hV hR hNR hlive hSm hSv hm2 hAF hana hoth hlvY hshY
    have hclX : (Y.vivifyUnmarkSorted sorted).clauseL cand = A.s.clauseL cand := eCl cand hliveA.1
    refine ⟨⟨b1, b2, b3, by rw [eN]; exact hoorY, b4, b5, b6, fun l hl => by rw [hclX]; exact hsubA l hl,
      fun l hl => by rw [hclX] at hl; rw [eF, eL]; exact hcovA l hl, hsnd,
      fun l hl => by rw [eF, eT, eL]; exact hnrA l hl, hssz, q1,
      fun hc' => by
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hc'
        obtain ⟨_, _, _, h4, h5⟩ := P4 c hc
        exact ⟨by rw [eLv]; exact h4, h5⟩,
      fun hs' c hc' => ⟨q2 hs' c hc', (P4 c hc').2.1⟩,
      fun hc' => by
        rw [eP, eTr]
        by_cases hi : implied = INVALID_LIT
        · exact (P5 hc' hi).2.2
        · exact (P1 hi).2.2.2.2.2,
      fun hi => by rw [eT]; exact ⟨(P1 hi).1, (P1 hi).2.1⟩,
      fun hs' => by rw [eC]; exact q3 hs', fun hs' => by rw [eC]; exact q4 hs', fun hs' => by rw [eC]; exact q5 hs',
      q6, fun hs' hi => by rw [eC]; exact q7 hs' hi,
      fun hc' hi l hl => by
        obtain ⟨h1, h2, _⟩ := P5 hc' hi
        rw [eF, eL, eLv, ← h2]; exact h1 l hl,
      fun hi j hj1 hj2 => by
        rw [eFd]; rw [eLv] at hj2
        apply hVT j hj1
        cases hc' : A.conflict with
        | none => rw [(P5 hc' hi).2.1]; exact hj2
        | some c => rw [(P4 c hc').2.2.1]; exact Nat.le_trans hj2 (Nat.min_le_right _ _),
      fun hi => by rw [eLv]; exact hAX (P6 hi),
      fun hi hn l hl => by
        have := hPOS (P6 hi) (by rw [Array.length_toList, ← hn, eLv]) l hl
        rw [Array.length_toList] at this; rw [eL]; exact this,
      fun hs' hi => by rw [eC, eF, eL, eR, eLv]; exact q8 hs' hi⟩,
      eLv, by rw [eRf, hR.db.refs], fun x => (eLive x).trans (hR.db.live x),
      fun r B hr h => OWB.congr' eT eF eL (eCl r ((hR.db.live r).mpr hr).1) h⟩
  -- the database facts of the state after the assumptions
  have hInDBc : ∀ c, A.conflict = some c → A.s.InDB (A.s.crefLits c).toList := by
    intro c hc'
    obtain ⟨h1, _⟩ := P4 c hc'
    cases c with
    | binConflict => rw [crefLits_toList_bin]; exact Or.inr ⟨_, _, h1.1, rfl⟩
    | large x => rw [crefLits_toList_large]; exact Or.inl ⟨x, h1.1, rfl⟩
  rcases D with hoor' | ⟨hsb, K, B, hD, hK1, hK2⟩ | ⟨hsb, u, hAFu, hana, hoth, heq, hbd, hmk⟩ |
      ⟨r', hsb, hAF, hana, hoth, hl', hne', hmk⟩
  · simp only at hoor'; rw [hoor'] at hoor; simp at hoor
  · -- no subsuming clause
    simp only at hsb; subst hsb
    have hK : ∀ y ∈ K, y ∈ sorted.toList := by
      intro y hy
      by_cases hi : implied = INVALID_LIT
      · rw [(hK2 hi).1] at hy; simp at hy
      · rw [(hK1 hi).1] at hy; simp at hy; rw [hy]; exact (P1 hi).1
    have hcsub := hD.clause_sub hV hK hVT
    have hstart : ∀ β, Φ β → (∀ x ∈ r.analyzed.view, litVal β x = false) → (∀ y ∈ K, litVal β y = false) → False := by
      intro β hβ hA hKf
      by_cases hi : implied = INVALID_LIT
      · obtain ⟨_, hcover, _⟩ := hK2 hi
        have hdb : A.s.InDB (A.s.crefLits (A.conflict.getD (.large cand))).toList := by
          cases hc' : A.conflict with
          | none => show A.s.InDB (A.s.crefLits (.large cand)).toList
                    rw [crefLits_toList_large]; exact Or.inl ⟨cand, hliveA, rfl⟩
          | some c => exact hInDBc c hc'
        obtain ⟨y, hy, hv⟩ := hs.db _ hdb β hβ
        rcases hcover y hy with ⟨h1, h2⟩ | h1
        · have hnt := not_true_of_false hc h1
          obtain ⟨z, hz, hz'⟩ := hs.roots _ hnt (by rw [hc.lvlVar]; exact h2) β hβ
          simp at hz; subst hz; rw [litVal_NOT, hv] at hz'; simp at hz'
        · rw [hA y h1] at hv; simp at hv
      · obtain ⟨e, hm⟩ := hK1 hi
        have := hA _ hm; rw [litVal_NOT] at this
        have h2 := hKf implied (by rw [e]; simp)
        rw [h2] at this; simp at this
    -- without an implied literal, the deduced clause is a nonempty set of negated decisions
    have hcdec : implied = INVALID_LIT → 0 < r.clause.size ∧ ∀ z ∈ r.clause.view, A.s.IsFalse z ∧
        0 < A.s.lvl z ∧ A.s.lvl z ≤ A.s.level.toNat ∧ A.s.reasonOf (NOT z) = DECISION_REASON := by
      intro hi
      obtain ⟨hK0, hcover, _⟩ := hK2 hi
      refine ⟨?_, fun z hz => ?_⟩
      · obtain ⟨y, hy, hny⟩ := ded_nonroot hV hsubA hnrA hssz (fun c hc' => (P4 c hc').1)
        rcases hcover y hy with h | h
        · exact absurd h hny
        · obtain ⟨w, hw⟩ := DL.clause_ne hV hD h
          have := List.length_pos_of_mem hw; rw [U32Vec.length_view] at this; exact this
      · rcases hD.cl1 z hz with h | ⟨h1, h2⟩
        · rw [hK0] at h; simp at h
        · obtain ⟨a1, a2, a3⟩ := hD.afal z h1
          exact ⟨a1, a2, by omega, h2⟩
    refine mk r (af_c01 hD.af) hD.ana hD.oth hLV hSHV hoor (fun x hx => by simp at hx) (fun _ c hc' => ?_)
      (fun _ => hcsub) (fun _ => hD.cnd) (fun _ => hD.implied hs hstart) (fun _ hred hor hcr => ?_)
      (fun _ hi => hD.kc implied (by rw [(hK1 hi).1]; simp)) (fun _ hi => hcdec hi)
    · -- the conflict of the assumptions
      obtain ⟨b1, -, -, -, -, -, eT, eF, eL, eB, eR, eLive, eCl, eBW, -⟩ := oin_base hV hR hNR hlive hSm hSv hm2
        (af_c01 hD.af) hD.ana hD.oth hLV hSHV
      obtain ⟨h1, _⟩ := P4 c hc'
      cases c with
      | binConflict =>
        refine ⟨?_, ?_, ?_⟩
        · show (r.vivifyUnmarkSorted sorted).BinWatched r.conflictLit0 r.conflictLit1
          rw [eBW, hD.af.c0, hD.af.c1]; exact h1.1
        · show (r.vivifyUnmarkSorted sorted).IsFalse r.conflictLit0; rw [eF, hD.af.c0]; exact h1.2.1
        · show (r.vivifyUnmarkSorted sorted).IsFalse r.conflictLit1; rw [eF, hD.af.c1]; exact h1.2.2
      | large x =>
        refine ⟨(eLive x).mpr h1.1, fun z hz => ?_⟩
        rw [eCl x h1.1.1] at hz; rw [eF]; exact h1.2 z hz
    · -- an asymmetric tautology
      subst hred
      obtain ⟨b1, b2, b3, -, -, -, eT, eF, eL, eB, eR, eLive, eCl, eBW, -, -, -, -, -, eLay, eVal, eLvl, eRed, eCore,
        eC, -⟩ := oin_base hV hR hNR hlive hSm hSv hm2 (af_c01 hD.af) hD.ana hD.oth hLV hSHV
      have hclX : (r.vivifyUnmarkSorted sorted).clauseL cand = A.s.clauseL cand := eCl cand hliveA.1
      refine ded_cov hV hD eLay b3 eVal eLvl eLive eCl eRed (fun a b => by rw [eBW])
        (fun y hy => by rw [hclX]; exact hsubA y (hK y hy))
        (fun y hy => by rw [hclX]; exact hsubA y (hcsub y hy)) eCore (fun τ hτ hA hKf => ?_)
      have G := garbage_facts eLay b3.1
      by_cases hi : implied = INVALID_LIT
      · obtain ⟨_, hcover, hredc⟩ := hK2 hi
        have hcs : A.conflict.isSome = true := by
          rcases hor with h | h
          · exact h
          · exact absurd hi h
        obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.mp hcs
        rw [hc'] at hcover hredc
        have hredc' := hredc rfl
        obtain ⟨h1, h2⟩ := P4 c hc'
        -- the irredundant conflict is satisfied
        have hsat : ∃ y ∈ (A.s.crefLits c).toList, τ y = true := by
          cases c with
          | binConflict =>
            obtain ⟨y, hy, hv⟩ := hτ.irr [A.s.conflictLit0, A.s.conflictLit1] (Or.inr ⟨_, _, by
              have := h1.1; rw [← eBW] at this
              unfold BinWatched entries watchesOf at *; rw [G.watches]; exact this, rfl⟩)
            exact ⟨y, by rw [crefLits_toList_bin]; exact hy, hv⟩
          | large x =>
            have hxu := (eLive x).mpr h1.1
            have hne : x ≠ cand := fun e => h2.1 (by rw [e])
            obtain ⟨y, hy, hv⟩ := hτ.irr _ (Or.inl ⟨x, (G.live x).mpr ⟨hxu, hne⟩,
              by rw [G.red x hxu.1, eRed x h1.1.1]; exact hredc', rfl⟩)
            refine ⟨y, ?_, hv⟩
            rw [crefLits_toList_large, ← eCl x h1.1.1, ← G.clauseL x hxu.1]; exact hy
        obtain ⟨y, hy, hv⟩ := hsat
        rcases hcover y hy with ⟨h1, h2⟩ | h1
        · have hrt : (((r.vivifyUnmarkSorted sorted)).markClauseAsGarbage cand).RootTrue (NOT y) := by
            rw [rootTrue_congr G.keep.asg]
            exact ⟨by rw [eT]; exact not_true_of_false hc h1, by rw [eL, hc.lvlVar]; exact h2⟩
          have := hτ.roots _ hrt; rw [hτ.neg, hv] at this; simp at this
        · rw [hA y h1] at hv; simp at hv
      · obtain ⟨e, hm⟩ := hK1 hi
        have := hA _ hm; rw [hτ.neg] at this
        have h2 := hKf implied (by rw [e]; simp)
        rw [h2] at this; simp at this
  · -- a binary subsuming clause
    simp only at hsb; subst hsb
    dsimp only at heq hbd hmk
    have eY : ({ r with conflictLit0 := A.s.conflictLit0, conflictLit1 := A.s.conflictLit1 } : Solver) =
        ({ u with conflictLit0 := A.s.conflictLit0, conflictLit1 := A.s.conflictLit1 } : Solver) := by
      rw [heq]
    have hAF' := af_c01 hAFu
    rw [← eY] at hAF'
    have hanaR : ANA r := by rw [heq]; exact hana
    have hothR : ∀ v b, AnaBit b → b ≠ ABits.analyzed → r.abit v b = A.s.abit v b := by rw [heq]; exact hoth
    obtain ⟨-, -, -, -, -, -, eT, eF, eL, eB, eR, eLive, eCl, eBW, -⟩ := oin_base hV hR hNR hlive hSm hSv hm2 hAF' hanaR hothR hLV hSHV
    refine mk r hAF' hanaR hothR hLV hSHV hoor (fun x hx => ?_) (fun h => by simp at h) (fun h => by simp at h)
      (fun h => by simp at h) (fun h => by simp at h) (fun h => by simp at h) (fun h => by simp at h)
      (fun h => by simp at h)
    simp at hx; subst hx
    refine ⟨?_, fun y hy => ?_⟩
    · show BinDer (r.vivifyUnmarkSorted sorted).BinWatched r.conflictLit0 r.conflictLit1
      rw [eBW]; exact hbd
    · show y ∈ (r.vivifyUnmarkSorted sorted).clauseL cand ∨ _
      rw [eCl cand hliveA.1, eF, eL]
      rcases hmk y hy with h1 | h1
      · exact Or.inl (hsubA y (hMKA y h1))
      · exact Or.inr h1
  · -- a large subsuming clause
    simp only at hsb; subst hsb
    obtain ⟨-, -, -, -, -, -, eT, eF, eL, eB, eR, eLive, eCl, eBW, -⟩ := oin_base hV hR hNR hlive hSm hSv hm2
      (af_c01 hAF) hana hoth hLV hSHV
    refine mk r (af_c01 hAF) hana hoth hLV hSHV hoor (fun x hx => ?_) (fun h => by simp at h) (fun h => by simp at h)
      (fun h => by simp at h) (fun h => by simp at h) (fun h => by simp at h) (fun h => by simp at h)
      (fun h => by simp at h)
    simp at hx; subst hx
    refine ⟨(eLive _).mpr hl', hne', fun y hy => ?_⟩
    rw [eCl _ hl'.1] at hy
    rw [eCl cand hliveA.1, eF, eL]
    rcases hmk y hy with h1 | h1
    · exact Or.inl (hsubA y (hMKA y h1))
    · exact Or.inr h1

/-! ### `vivify_clause` -/

theorem two_le_length_of_ne {L : List Lit} {a b : Lit} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    2 ≤ L.length := by
  match L, ha, hb with
  | [], ha, _ => simp at ha
  | [_], ha, hb => simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | _ :: _ :: _, _, _ => simp

theorem vivifyClause_spec {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (hC : VC Φ s0 t) (hoor : t.outOfResources = false)
    {cand : Ref} (hlive : t.LiveRef cand) (hW : t.OW cand) (counts : Array UInt32) :
    CRes Φ s0 cand false t (t.vivifyClauseG counts cand).1 := by
  have hs := hC.vb.inv
  have hc := hs.core
  have hlits : (t.arena.lits cand).toList = t.clauseL cand := by rw [lits_toList, ← clauseL_eq_litsL]
  unfold vivifyClauseG
  dsimp only
  cases hrl : t.vivifyRootLits (t.arena.lits cand) with
  | none =>
    obtain ⟨l, hl, hrt⟩ := rootLits_none hc hrl
    exact garbage_sat hC hoor hlive (by rw [← hlits]; exact hl) hrt
  | some sorted0 =>
  obtain ⟨hf, hnrt⟩ := rootLits_some hc hrl
  dsimp only
  -- C asserts that at least two literals are not false at the root: else a watch is false at the
  -- root, and the root part of the watch invariant gives a true root literal
  have h1 : ¬ sorted0.size ≤ 1 := by
    obtain ⟨h3, hnd, -⟩ := hs.ws.live cand hlive
    have h3' : 3 ≤ (t.clauseL cand).length := by unfold clauseL; simp; omega
    obtain ⟨w0, w1, x, rest, hcl⟩ : ∃ w0 w1 x rest, t.clauseL cand = w0 :: w1 :: x :: rest := by
      generalize t.clauseL cand = L at h3'
      match L, h3' with
      | [], h => simp at h
      | [_], h => simp at h
      | [_, _], h => simp at h
      | w0 :: w1 :: x :: rest, _ => exact ⟨w0, w1, x, rest, rfl⟩
    have hrow := hC.vb.r0 _ (Or.inl ⟨cand, hlive, rfl⟩)
    have hin : ∀ w, (w = w0 ∨ w = w1) → w ∈ sorted0.toList := by
      intro w hw
      have hm : w ∈ (t.arena.lits cand).toList := by
        rw [hlits, hcl]; rcases hw with rfl | rfl <;> simp
      rw [hf, List.mem_filter]
      refine ⟨hm, ?_⟩
      cases hn : vNeg (t.fixedValue w)
      · rfl
      · exfalso
        obtain ⟨a1, a2⟩ := (fixedNeg hc w).mp hn
        have hpf : t.PropFalseAt 0 w 0 :=
          ⟨a1, Or.inr ⟨not_mem_trail_of_lvl0 hs hC.vb.unfl a2, a2, rfl⟩⟩
        obtain ⟨y, hy, hyt, hyl⟩ := hrow.rootWatch hcl hw hpf a2
        exact hnrt y (by rw [hlits]; exact hy) ⟨hyt, by omega⟩
    have h01 : w0 ≠ w1 := by
      rw [hcl] at hnd; intro e; rw [e] at hnd; simp at hnd
    have := two_le_length_of_ne (hin w0 (Or.inl rfl)) (hin w1 (Or.inr rfl)) h01
    rw [Array.length_toList] at this; omega
  by_cases h2 : (sorted0.size == 2) = true
  · rw [ite_eq_left h2]; exact Or.inr ⟨hC, hoor, rfl, fun _ h _ => h, fun _ _ _ hu => OWB.of_bound hc hs.levelOK hu⟩
  rw [ite_eq_right h2]
  have hssz0 : 3 ≤ sorted0.size := by simp at h2; omega
  have P := pre_spec hC hoor hlive (fun l hl => hnrt l (by rw [hlits]; exact hl))
  generalize (INC! t vivify_checks).vivifyReasonBacktrack cand (t.arena.lits cand) = t2 at P ⊢
  -- the sorted literals
  have hperm := Sorting.sortArrayG_perm (moreOccurrences counts) (moreOccurrences_irrefl counts) sorted0
  generalize hsrt : Sorting.sortArrayG (moreOccurrences counts) (moreOccurrences_irrefl counts) sorted0 = sorted
  rw [hsrt] at hperm
  have hmem : ∀ l, l ∈ sorted.toList ↔ l ∈ (t.arena.lits cand).toList ∧ vNeg (t.fixedValue l) = false := by
    intro l; rw [hperm.mem_iff, hf, List.mem_filter]; simp
  have hnd0 : (t.arena.lits cand).toList.Nodup := by rw [hlits]; exact (hs.ws.live cand hlive).2.1
  have hsnd : sorted.toList.Nodup := hperm.nodup_iff.mpr (by rw [hf]; exact hnd0.filter _)
  have hssz : 3 ≤ sorted.size := by
    have := hperm.length_eq; simp at this; omega
  have hsz : sorted.size < 2 ^ 32 := by
    have e1 := hperm.length_eq; simp at e1
    have e2 : sorted0.toList.length ≤ (t.arena.lits cand).toList.length := by rw [hf]; exact List.length_filter_le _ _
    rw [lits_toList] at e2; simp [litsL] at e2
    have := (t.arena.size cand).toNat_lt; simp at e2 this; omega
  -- the marked state
  have hC2 := P.vc
  have hcl2 : t2.clauseL cand = t.clauseL cand := P.cl
  generalize ht3 : t2.vivifyMarkSorted sorted = t3
  have e3 : t3.asg = t2.asg ∧ t3.arena = t2.arena ∧ t3.level = t2.level ∧ t3.outOfResources = t2.outOfResources := by
    rw [← ht3]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hV3 : VB Φ s0 t3 := by
    rw [← ht3]; exact hC2.vb.of_marks _ (Nat.le_of_eq (vivifyMarkSorted_marks_size t2 sorted).symm)
  have hc3 := hV3.inv.core
  have hlive3 : t3.LiveRef cand := by unfold LiveRef refsL; rw [e3.2.1]; exact P.live
  have hcl3 : t3.clauseL cand = t.clauseL cand := by unfold clauseL; rw [e3.2.1]; exact hcl2
  have hsub3 : ∀ l ∈ sorted.toList, l ∈ t3.clauseL cand := by
    intro l hl; rw [hcl3, ← hlits]; exact ((hmem l).mp hl).1
  have eT3 : ∀ l, t3.IsTrue l ↔ t2.IsTrue l := fun l => by unfold IsTrue; rw [e3.1]
  have eF3 : ∀ l, t3.IsFalse l ↔ t2.IsFalse l := fun l => by unfold IsFalse; rw [e3.1]
  have eL3 : ∀ l, t3.lvl l = t2.lvl l := fun l => by unfold lvl; rw [e3.1]
  have hcov3 : ∀ l ∈ t3.clauseL cand, l ∈ sorted.toList ∨ (t3.IsFalse l ∧ t3.lvl l = 0) := by
    intro l hl
    rw [hcl3, ← hlits] at hl
    by_cases hn : vNeg (t.fixedValue l) = true
    · obtain ⟨a1, a2⟩ := (fixedNeg hc l).mp hn
      obtain ⟨b1, b2⟩ := P.rootF l a1 a2
      exact Or.inr ⟨(eF3 l).mpr b1, by rw [eL3]; exact b2⟩
    · exact Or.inl ((hmem l).mpr ⟨hl, by simpa using hn⟩)
  have hnroot3 : ∀ l ∈ sorted.toList, ¬ (t3.IsFalse l ∧ t3.lvl l = 0) ∧ ¬ (t3.IsTrue l ∧ t3.lvl l = 0) := by
    intro l hl
    obtain ⟨hl1, hl2⟩ := (hmem l).mp hl
    refine ⟨fun ⟨a1, a2⟩ => ?_, fun ⟨a1, a2⟩ => hnrt l hl1 (P.rootT l ⟨(eT3 l).mp a1, by rw [← eL3]; exact a2⟩)⟩
    have hrt := P.rootT (NOT l) ⟨not_true_of_false hC2.vb.inv.core ((eF3 l).mp a1),
      by rw [hC2.vb.inv.core.lvlVar, ← eL3]; exact a2⟩
    have := (fixedNeg hc l).mpr ⟨false_of_not_true hc hrt.1, by rw [← hc.lvlVar]; exact hrt.2⟩
    rw [this] at hl2; simp at hl2
  have hMK : ∀ x, vPos (t3.mark x) = true → x ∈ sorted.toList := by
    rw [← ht3]; exact markSorted_mk t2 sorted hC2.marks
  have hclean3 : ∀ v b, AnaBit b → t3.abit v b = false := by
    intro v b hb; unfold abit abits; rw [e3.1]; exact hC2.clean v b hb
  have hAI : AI Φ s0 t3 sorted.toList 0 t3 :=
    ⟨hV3, by rw [← ht3]; exact hC2.prop, VR.refl t3 hclean3, fun j hj1 hj2 => by omega, fun l hl => by simp at hl,
      fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
  have hnr3 : NRc cand t3 := by
    intro l hl h0 hb; have := P.nr l
    unfold IsTrue lvl binOf isBinaryReason abit abits reasonOf reasonIdx at *; rw [e3.1] at *; exact this hl h0 hb
  -- the one-watch property at the marked state
  have hOW3 : ∀ r, t.OW r → t3.OW r := fun r h =>
    (P.ow r h).congr e3.1 (by unfold clauseL; rw [e3.2.1])
  -- the candidate is not falsified: one of the sorted literals is not false
  have hNF : ∃ l ∈ sorted.toList, ¬ t3.IsFalse l := by
    have h2l : 2 ≤ (t3.clauseL cand).length := by
      obtain ⟨h3, -, -⟩ := hs.ws.live cand hlive
      rw [hcl3]; unfold clauseL; simp; omega
    obtain ⟨x, hx, hxf⟩ := (hOW3 cand hW).nonFalse hc3 h2l
    rcases hcov3 x hx with h | ⟨h, _⟩
    · exact ⟨x, h, hxf⟩
    · exact absurd h hxf
  obtain ⟨hAout, hAX⟩ := assumeLoop_spec hlive3 hsub3 hMK hsz 0 0 t3 rfl (Nat.zero_le _) hAI hnr3 (Or.inr hNF)
    (fun _ _ _ h => h)
  generalize vivifyAssumeLoopG cand sorted 0 0 t3 = A at hAout hAX ⊢
  have hD := ded_vdpre hAout hlive3 hcov3 hnroot3 hsub3 (by rw [← ht3]; exact hC2.clauseEmpty)
    (by rw [← ht3]; exact hC2.anaEmpty)
  have hOI := ded_oin hAout hc3 (by rw [← ht3]) (by rw [← ht3]; rfl) hC2.marks hlive3 hsub3 hcov3 hsnd hnroot3 hssz hMK
    (by rw [← ht3]; exact hC2.clauseEmpty) (by rw [← ht3]; exact hC2.anaEmpty) (by rw [← ht3]; exact P.oor)
    (fun hi => by simpa using hAX.1 hi) hD
  dsimp only at hD hOI ⊢
  rw [← vivifyDeduce_eqG _ _ _ _ hD]
  generalize A.s.vivifyDeduce cand A.conflict
    (if (A.implied != INVALID_LIT) = true then A.s.vivifyBetterImplied sorted else INVALID_LIT) hD = R at hOI ⊢
  obtain ⟨r, subsuming, red⟩ := R
  dsimp only at hOI ⊢
  obtain ⟨hI, hlv, hrf, hlf, hwf⟩ := hOI
  have hO := vivifyOutcome_spec hI
  rw [hlv] at hO
  have hT := vivifyTail_spec (cand := cand) hO
  have hrefs : (r.vivifyUnmarkSorted sorted).refsL = t.refsL := by
    rw [hrf]; unfold refsL; rw [e3.2.1]; exact P.refs
  have hl3 : ∀ x, t.LiveRef x → t3.LiveRef x := fun x hx =>
    (liveRef_congr e3.2.1 x).mpr ((liveRef_congr P.arena x).mpr hx)
  rcases hT with h | ⟨h1, h2, h3, h4, h5⟩
  · exact Or.inl h
  · refine Or.inr ⟨h1, h2, h3.trans hrefs, fun x hx hne => h4 x ((hlf x).mpr (hl3 x hx)) hne, fun x hx hne hu => ?_⟩
    obtain ⟨a1, a2⟩ := hAX.2 x (hl3 x hx) hne (hOW3 x (OWB.of_bound hc hs.levelOK hu))
    apply h5 x ((hlf x).mpr (hl3 x hx)) hne
    have hb : (r.vivifyUnmarkSorted sorted).owBound A.conflict.isSome = A.s.owBound A.conflict.isSome := by
      unfold owBound; rw [hlv]
    rw [hb]
    apply hwf x _ (hl3 x hx)
    cases hcf : A.conflict with
    | none => exact a1 hcf _
    | some _ => unfold owBound; simpa using a2

end Solver
end LeanKissat
