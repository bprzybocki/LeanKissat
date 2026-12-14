import LeanKissat.Proofs.VivifyLarge

/-!
# Learning the deduced clause

`vivifyLearn_spec`: the deduced clause (a proper subset of the candidate implied by the formula)
replaces the candidate as a unit, a binary or a shrunken large clause.
-/

namespace LeanKissat
namespace Solver
open Arena

theorem ANA.shrink {u w : Solver} (h : ANA u) (hb : BitsShrink w.asg u.asg) (ha : w.analyzed = u.analyzed) :
    ANA w := by
  intro v hv
  rw [ha]; apply h v
  unfold isAnalyzed abit abits at *
  rcases hb v.toNat with e | e | e <;> rw [e] at hv
  · exact hv
  · simp at hv
  · simp [ABits.binary, ABits.analyzed] at hv

theorem oth_shrink {u w : Solver} (h : ∀ v b, AnaBit b → b ≠ ABits.analyzed → u.abit v b = false)
    (hb : BitsShrink w.asg u.asg) : ∀ v b, AnaBit b → b ≠ ABits.analyzed → w.abit v b = false := by
  intro v b hb1 hb2
  have := h v b hb1 hb2
  unfold abit abits at *
  rcases hb v.toNat with e | e | e <;> rw [e]
  · exact this
  · simp
  · rcases hb1 with rfl | rfl | rfl | rfl <;> decide

theorem SearchInvX.of_sfr {Φ : (Nat → Bool) → Prop} {s t : Solver} (h : SFr t s) (hs : SearchInvX Φ s) :
    SearchInvX Φ t := by
  refine ⟨h.same.sinv hs.inv, fun c hc => ?_, fun e => hs.incons (by rw [← (Flg.inconsistent h.flg)]; exact e),
    by rw [(Flg.watching h.flg)]; exact hs.watching, hs.imp.flg h.flg, hs.marks.congr h.marks h.same.vars,
    hs.ll.congr h.ll (by unfold refsL; rw [h.same.arena]), hs.act.of_dec h.act h.same.asg h.same.vars h.same.inDB h.dec h.fx h.ukey,
    hs.x.congr h.same.arena h.same.watches h.li, by rw [h.same.levels]; exact hs.levelsEmpty, by rw [h.same.shrinkable]; exact hs.shrinkEmpty,
    hs.cap.mono h.sz h.same.vars⟩
  unfold InvS; rw [h.same.invSAt, h.same.propagate]; exact hs.invS c ((h.same.inDB c).mp hc)

/-- The facts about the deduced clause and the candidate used for learning. -/
theorem OIn.lit_db {Φ : (Nat → Bool) → Prop} {s0 : Solver} {cand : Ref} {sorted : Array Lit} {implied : Lit}
    {conflict : Option CRef} {subsuming : Option CRef} {red : Bool} {u : Solver}
    (hI : OIn Φ s0 cand sorted implied conflict subsuming red u) {l : Lit} (hl : l ∈ sorted.toList) :
    l ∈ u.clauseL cand ∧ u.ValidLit l ∧ nvF u.flags u.asg (IDX l).toNat = false := by
  have hm := hI.sub l hl
  have hv := (hI.vb.inv.ws.live cand hI.live).2.2.2.2.2.2 l hm
  exact ⟨hm, hv, hI.vb.act.nv (Or.inl ⟨cand, hI.live, rfl⟩) hm hv⟩

/-- Learning a unit. -/
theorem vivifyLearnUnit_spec {Φ : (Nat → Bool) → Prop} {s0 : Solver} {cand : Ref} {sorted : Array Lit}
    {implied : Lit} {conflict : Option CRef} {red : Bool} {u : Solver}
    (hI : OIn Φ s0 cand sorted implied conflict none red u) (hsz : u.clause.size = 1) :
    OOut Φ s0 cand u.level conflict.isSome u (u.vivifyLearnUnitG cand, true, conflict) := by
  have hV := hI.vb
  have hs := hV.inv
  have hla : conflict.isSome = true → u.level ≠ 0 := fun h => (hI.confL h).1
  refine ⟨hla, ?_⟩
  -- the unit
  have hview : u.clause.view = [u.clause.get! 0] := by
    apply List.ext_getElem (by simp [hsz])
    intro i h1 h2
    simp at h2; subst h2
    rw [U32Vec.getElem_view]; simp [U32Vec.get!_eq]; rw [dite_eq_left (by omega)]
  have hus : u.clause.get! 0 ∈ sorted.toList := hI.csub rfl _ (by rw [hview]; simp)
  obtain ⟨hucl, huv, hunv⟩ := hI.lit_db hus
  have huimp : Implied Φ [u.clause.get! 0] := by rw [← hview]; exact hI.cimp rfl
  -- backtracking to the root
  obtain ⟨hVb, hB⟩ := hV.backtrack (L := 0) (Nat.zero_le _) (fun e => hI.prop (by
    cases hc : conflict with
    | none => rfl
    | some c => exact absurd e.symm (by rw [e] at hla; exact fun h => hla (by simp [hc]) (by rw [h]))))
  have hba := backtrack_anaSide u 0
  simp only [anaSide, Prod.mk.injEq] at hba
  unfold vivifyLearnUnitG
  dsimp only
  generalize hb : u.backtrackWithoutUpdatingPhases 0 = b at hVb hB hba
  have hcb : b.clause.get! 0 = u.clause.get! 0 := by rw [hba.1]
  rw [hcb]
  generalize hx : u.clause.get! 0 = x at hus hucl huv hunv huimp hcb
  -- the unit is a sorted literal, not assigned at the root; after backtracking to the root only
  -- root assignments remain
  have hun : ¬ b.IsTrue x ∧ ¬ b.IsFalse x := by
    have hnr := hI.nroot x hus
    have hlv : ∀ l, b.lvl l = u.lvl l := fun l => by unfold lvl; rw [hB.aLevel]
    have h0 : ∀ l, b.IsTrue l → b.lvl l = 0 := fun l ht => by
      have := hVb.inv.levelOK.trueLe l ht; rw [hB.level] at this; simpa using this
    refine ⟨fun ht => hnr.2 ⟨hB.trueTo x ht, by rw [← hlv]; exact h0 x ht⟩, fun hf => hnr.1 ⟨?_, ?_⟩⟩
    · exact false_of_not_true hs.core (hB.trueTo _ (not_true_of_false hVb.inv.core hf))
    · rw [← hlv, ← hVb.inv.core.lvlVar]; exact h0 _ (not_true_of_false hVb.inv.core hf)
  have hX := hVb.toX hB.level hB.prop (hI.marks.congr hB.marks hba.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hvars : b.vars = u.vars := hba.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hxv : b.ValidLit x := by unfold ValidLit at *; rw [hvars]; exact huv
  have hliveb : b.LiveRef cand := by unfold LiveRef refsL; rw [hB.arena]; exact hI.live
  have hxcb : x ∈ b.clauseL cand := by unfold clauseL; rw [hB.arena]; exact hucl
  have hnvb := hVb.act.nv (Or.inl ⟨cand, hliveb, rfl⟩) hxcb hxv
  obtain ⟨hXL, hIL, hanaL, hbitsL, hlvL, hrefL, hxt, hxl⟩ := learnedUnitX hX hxv hun hnvb huimp
  generalize hL : b.learnedUnit x = L at hXL hIL hanaL hbitsL hlvL hrefL hxt hxl
  have hSM : SFr ({ L with iterating := true } : Solver) L := by sf_rfl
  have hXM := hXL.of_sfr hSM
  generalize hM : ({ L with iterating := true } : Solver) = M at hSM hXM
  have hlvM : M.level = 0 := by rw [← hM]; exact hlvL.trans hB.level
  have eM : M.asg = L.asg ∧ M.arena = L.arena ∧ anaSide M = anaSide L := by rw [← hM]; exact ⟨rfl, rfl, rfl⟩
  have hliveM : M.LiveRef cand := by
    unfold LiveRef refsL at *; rw [eM.2.1]
    have : L.arena = b.arena := by rw [← hL]; unfold learnedUnit; exact assign_arena _ _ _ _ _ _
    rw [this]; exact hliveb
  have hxcM : x ∈ M.clauseL cand := by
    have : L.arena = b.arena := by rw [← hL]; unfold learnedUnit; exact assign_arena _ _ _ _ _ _
    unfold clauseL; rw [eM.2.1, this]; exact hxcb
  have hxrM : M.RootTrue x := by unfold RootTrue IsTrue lvl at *; rw [eM.1]; exact ⟨hxt, hxl⟩
  obtain ⟨hXG, G⟩ := hXM.garbage hlvM hliveM
  have hcov : CovRel M (M.markClauseAsGarbage cand) := by
    have G' := G
    generalize M.markClauseAsGarbage cand = g at G' ⊢
    refine cov_of_sub (cand := cand) (d := [x]) (fun c hc' hne => ?_) (fun y hy => ?_) hXM.inv.core
      (fun τ hτ => ⟨x, by simp, hτ.roots x ((rootTrue_congr G'.keep.asg x).mpr hxrM)⟩)
      (fun y hy => by simp at hy; subst hy; exact Or.inl hxcM) G'.flg
    · rcases hc' with ⟨z, hz, hzr, rfl⟩ | ⟨a, b', hab, rfl⟩
      · have hzne : z ≠ cand := fun e => hne (by rw [e])
        exact Or.inl ⟨z, (G'.live z).mpr ⟨hz, hzne⟩, by rw [G'.red z hz.1]; exact hzr, (G'.clauseL z hz.1).symm⟩
      · refine Or.inr ⟨a, b', ?_, rfl⟩
        unfold BinWatched entries watchesOf at *; rw [G'.watches]; exact hab
    · exact (rootTrue_congr G'.keep.asg y).mpr hy
  have hlvG : (M.markClauseAsGarbage cand).level = 0 := by rw [G.keep.level, hlvM]
  obtain ⟨hIW, hlvW, hnone, hsome, hclW, hbW, hnpW, hanW, hrfW, hlW⟩ := probingPropRootX hXG hlvG
  generalize hG : M.markClauseAsGarbage cand = g at hXG G hcov hlvG hIW hlvW hnone hsome hclW hbW hnpW hanW hrfW hlW
  have hGk := G.keep
  have hanaG := hGk.ana
  simp only [anaSide, Prod.mk.injEq] at hanaG hanaL
  have eMa := eM.2.2; simp only [anaSide, Prod.mk.injEq] at eMa
  have hnp : (g.probingPropagateG none true).1.notPorted = false := by
    rw [hnpW, hanaG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, eMa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hanaL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hba.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hI.np
  have hLa : L.arena = b.arena := by rw [← hL]; unfold learnedUnit; exact assign_arena _ _ _ _ _ _
  have hliveW : ∀ r, u.LiveRef r → r ≠ cand → (g.probingPropagateG none true).1.LiveRef r := by
    intro r hr hne
    refine (hlW r).mpr ((G.live r).mpr ⟨?_, hne⟩)
    unfold LiveRef refsL at hr ⊢; rw [eM.2.1, hLa, hB.arena]; exact hr
  by_cases hc : (g.probingPropagateG none true).2 = none
  · obtain ⟨hXW, hpW, huW, hiW⟩ := hnone hc
    have hinc : (g.probingPropagateG none true).1.inconsistent = false := by
      rw [hiW, hanaG.2.2.2.2.2.2.2.2.1, eMa.2.2.2.2.2.2.2.2.1, hanaL.2.2.2.2.2.2.2.2.1, hba.2.2.2.2.2.2.2.2.1]
      exact hV.incons
    have hcont : Cont Φ s0 Φ (g.probingPropagateG none true).1 :=
      ((((hVb.cont.trans (IMono.cont hIL hXL.inv.core)).trans (hSM.imono.cont hXM.inv.core)).trans ⟨id, hcov⟩).trans
        (IMono.cont hIW hXW.inv.core))
    have hbits : BitsShrink (g.probingPropagateG none true).1.asg u.asg := by
      have e1 : BitsShrink g.asg L.asg := by rw [hGk.asg, eM.1]; exact BitsShrink.refl _
      have e2 : BitsShrink b.asg u.asg := fun j => Or.inl (by rw [hB.bits])
      exact (e2.trans hbitsL).trans e1 |>.trans hbW
    have hanl : (g.probingPropagateG none true).1.analyzed = u.analyzed := by
      rw [hanW, hanaG.2.1, eMa.2.1, hanaL.2.1, hba.2.1]
    have hVW := VB.ofX hXW hlvW hpW huW hinc hcont
    refine Or.inr ⟨hVW, hI.ana.shrink hbits hanl, oth_shrink hI.oth hbits,
      hXW.marks, hnp, ?_, Or.inl hpW, ?_, fun r hr hne _ => VB.ow0 hVW hlvW (hliveW r hr hne) _⟩
    · rw [hrfW, hGk.refs]
      have : M.refsL = L.refsL := by unfold refsL; rw [eM.2.1]
      rw [this, hrefL]; unfold refsL; rw [hB.arena]
    · exact OFrame.garbage (by rw [hrfW, hGk.refs]; exact hliveM.1)
        hliveW (fun h => ((G.live cand).mp ((hlW cand).mp h)).2 rfl)
  · obtain ⟨h1, h2⟩ := hsome hc
    exact Or.inl ⟨h1, h2, hlvW, hnp⟩

/-- The root-level state after backtracking for learning. -/
theorem OIn.root {Φ : (Nat → Bool) → Prop} {s0 : Solver} {cand : Ref} {sorted : Array Lit} {implied : Lit}
    {conflict : Option CRef} {subsuming : Option CRef} {red : Bool} {u : Solver}
    (hI : OIn Φ s0 cand sorted implied conflict subsuming red u) :
    VB Φ s0 (u.backtrackWithoutUpdatingPhases 0) ∧ BR u (u.backtrackWithoutUpdatingPhases 0) 0 := by
  have hla : conflict.isSome = true → u.level ≠ 0 := fun h => (hI.confL h).1
  exact hI.vb.backtrack (L := 0) (Nat.zero_le _) (fun e => hI.prop (by
    cases hc : conflict with
    | none => rfl
    | some c => exact absurd e.symm (fun h => hla (by simp [hc]) (by rw [h]))))

/-- Learning a binary clause. -/
theorem vivifyLearnBinary_spec {Φ : (Nat → Bool) → Prop} {s0 : Solver} {cand : Ref} {sorted : Array Lit}
    {implied : Lit} {conflict : Option CRef} {red : Bool} {u : Solver}
    (hI : OIn Φ s0 cand sorted implied conflict none red u) (hsz : u.clause.size = 2) :
    OOut Φ s0 cand u.level conflict.isSome u (u.vivifyLearnBinary cand, true, conflict) := by
  have hV := hI.vb
  have hs := hV.inv
  refine ⟨fun h => (hI.confL h).1, ?_⟩
  have hview := view_two _ hsz
  have hx : u.clause.get! 0 ∈ sorted.toList := hI.csub rfl _ (by rw [hview]; simp)
  have hy : u.clause.get! 1 ∈ sorted.toList := hI.csub rfl _ (by rw [hview]; simp)
  have hxy : u.clause.get! 0 ≠ u.clause.get! 1 := by
    have := hI.cnd rfl; rw [hview] at this; simpa using this
  have himp : Implied Φ [u.clause.get! 0, u.clause.get! 1] := by rw [← hview]; exact hI.cimp rfl
  obtain ⟨hxc, hxv, _⟩ := hI.lit_db hx
  obtain ⟨hyc, hyv, _⟩ := hI.lit_db hy
  obtain ⟨hVb, hB⟩ := hI.root
  have hba := backtrack_anaSide u 0
  simp only [anaSide, Prod.mk.injEq] at hba
  unfold vivifyLearnBinary
  dsimp only
  generalize hb : u.backtrackWithoutUpdatingPhases 0 = b at hVb hB hba
  have hcb : b.clause = u.clause := hba.1
  have hnew : (if b.arena.redundant cand = true then (b.newRedundantClause 1).2 else b.newIrredundantClause.2) =
      b.newBinaryClauseAux false true (u.clause.get! 0) (u.clause.get! 1) := by
    split <;> simp [newRedundantClause, newIrredundantClause, newClause, hcb, hsz]
  rw [hnew]
  generalize hxe : u.clause.get! 0 = x at hx hxc hxv hxy himp
  generalize hye : u.clause.get! 1 = y at hy hyc hyv hxy himp
  have hvars : b.vars = u.vars := hba.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hliveb : b.LiveRef cand := by unfold LiveRef refsL; rw [hB.arena]; exact hI.live
  have hclb : b.clauseL cand = u.clauseL cand := by unfold clauseL; rw [hB.arena]
  have hnrb : ∀ l ∈ sorted.toList, ¬ (b.IsFalse l ∧ b.lvl l = 0) := by
    intro l hl ⟨h1, h2⟩
    have eL : b.lvl = u.lvl := by funext z; simp [lvl, hB.aLevel]
    have ht := hB.trueTo _ (not_true_of_false hVb.inv.core h1)
    exact (hI.nroot l hl).1 ⟨false_of_not_true hs.core ht, by rw [← eL]; exact h2⟩
  obtain ⟨hVN, hBN, hq⟩ := hVb.addBin (a := x) (b := y) (by unfold ValidLit at *; rw [hvars]; exact hxv)
    (by unfold ValidLit at *; rw [hvars]; exact hyv) hxy himp (hnrb x hx) (hnrb y hy)
    ⟨_, Or.inl ⟨cand, hliveb, rfl⟩, by rw [hclb]; exact hxc⟩ ⟨_, Or.inl ⟨cand, hliveb, rfl⟩, by rw [hclb]; exact hyc⟩
    (fun e => hVb.x.taut cand hliveb x (by rw [hclb]; exact hxc) (by rw [hclb, ← e]; exact hyc))
  generalize hN : b.newBinaryClauseAux false true x y = N at hVN hBN hq
  have eNw : N.arena = b.arena ∧ N.asg = b.asg ∧ anaSide N = anaSide b ∧ N.marks = b.marks ∧ N.level = b.level ∧
      N.propagate = b.propagate := by
    have : (b.watchBinary x y).arena = b.arena ∧ (b.watchBinary x y).asg = b.asg ∧
        anaSide (b.watchBinary x y) = anaSide b ∧ (b.watchBinary x y).marks = b.marks := ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨hq.same.arena.trans this.1, hq.same.asg.trans this.2.1, hq.ana.trans this.2.2.1,
      hq.marks.trans this.2.2.2, hq.same.level, hq.same.propagate⟩
  have hliveN : N.LiveRef cand := by unfold LiveRef refsL; rw [eNw.1]; exact hliveb
  have hlvN : N.level = 0 := by rw [eNw.2.2.2.2.1, hB.level]
  have hnrN : NRc cand N := by
    intro l hl h0 _ _
    have := hVN.inv.levelOK.trueLe l hl; rw [hlvN] at this; simp at this; omega
  have G := garbage_facts hVN.inv.layout hliveN.1
  have hcov : N.arena.redundant cand = true ∨ CovRel N (N.markClauseAsGarbage cand) := by
    by_cases hr : N.arena.redundant cand = true
    · exact Or.inl hr
    · right
      have G' := G
      generalize N.markClauseAsGarbage cand = g at G' ⊢
      refine cov_of_sub (cand := cand) (d := [x, y]) (fun c hc' hne => ?_) (fun z hz => ?_) hVN.inv.core
        (fun τ hτ => ?_) (fun z hz => ?_) G'.flg
      · rcases hc' with ⟨z, hz, hzr, rfl⟩ | ⟨a, b', hab, rfl⟩
        · have hzne : z ≠ cand := fun e => hne (by rw [e])
          exact Or.inl ⟨z, (G'.live z).mpr ⟨hz, hzne⟩, by rw [G'.red z hz.1]; exact hzr, (G'.clauseL z hz.1).symm⟩
        · refine Or.inr ⟨a, b', ?_, rfl⟩
          unfold BinWatched entries watchesOf at *; rw [G'.watches]; exact hab
      · exact (rootTrue_congr G'.keep.asg z).mpr hz
      · obtain ⟨z, hz, hv⟩ := hτ.irr [x, y] (Or.inr ⟨x, y, by
          have := (hBN x y).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          unfold BinWatched entries watchesOf at *; rw [G'.watches]; exact this, rfl⟩)
        exact ⟨z, hz, hv⟩
      · have hcN : N.clauseL cand = u.clauseL cand := by unfold clauseL; rw [eNw.1, hB.arena]
        simp at hz; rcases hz with rfl | rfl
        · exact Or.inl (by rw [hcN]; exact hxc)
        · exact Or.inl (by rw [hcN]; exact hyc)
  have hVG := hVN.garbage hliveN hnrN hcov
  have hK := G.keep
  have hanaN := eNw.2.2.1
  simp only [anaSide, Prod.mk.injEq] at hanaN
  have hanaK := hK.ana
  simp only [anaSide, Prod.mk.injEq] at hanaK
  have hbits : BitsShrink (N.markClauseAsGarbage cand).asg u.asg := by
    rw [hK.asg, eNw.2.1]; intro j; left; rw [hB.bits]
  have hlN : ∀ r, u.LiveRef r → r ≠ cand → N.LiveRef r := fun r hr _ => by
    unfold LiveRef refsL at hr ⊢; rw [eNw.1, hB.arena]; exact hr
  have hlvG : (N.markClauseAsGarbage cand).level = 0 := by rw [hK.level, hlvN]
  refine Or.inr ⟨hVG, hI.ana.shrink hbits (by rw [hanaK.2.1, hanaN.2.1, hba.2.1]), oth_shrink hI.oth hbits,
    hI.marks.congr (by rw [hK.marks, eNw.2.2.2.1, hB.marks])
      (by rw [hanaK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hanaN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hba.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]), ?_, ?_, Or.inl ?_,
      OFrame.of_gfacts' G hliveN.1 hlN,
      fun r hr hne _ => VB.ow0 hVG hlvG ((G.live r).mpr ⟨hlN r hr hne, hne⟩) _⟩
  · rw [hanaK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hanaN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hba.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hI.np
  · rw [hK.refs]; unfold refsL; rw [eNw.1, hB.arena]
  · rw [hK.propagate, eNw.2.2.2.2.2]; unfold trailL; rw [hK.asg, eNw.2.1]; exact hB.prop

theorem backtrack_flags (u : Solver) (L : UInt32) : (u.backtrackWithoutUpdatingPhases L).flags = u.flags := by
  have := congrArg Solver.flags (backtrack_comm u u.arena u.watches u.flags u.stats L)
  exact this

/-- Watching the shrunken candidate in a state with the arena, the watches and the flags of `u`. -/
theorem learnLarge_rewatch {Φ : (Nat → Bool) → Prop} {s0 : Solver} {cand : Ref} {sorted : Array Lit}
    {implied : Lit} {conflict : Option CRef} {red : Bool} {u : Solver}
    (hI : OIn Φ s0 cand sorted implied conflict none red u) (h3 : 3 ≤ u.clause.size)
    (hlt : u.clause.size < (u.arena.size cand).toNat) {b : Solver} (hVb : VB Φ s0 b) (hnr : NRc cand b)
    (hba : b.arena = u.arena) (hbw : b.watches = u.watches) (hbf : b.flags = u.flags)
    (hbF : ∀ y, b.IsFalse y → b.lvl y = 0 → u.IsFalse y ∧ u.lvl y = 0) (hbrt : ∀ y, b.RootTrue y → u.RootTrue y)
    (S : Counters) :
    VB Φ s0 (({ b with arena := (vlPre u cand).arena, watches := (vlPre u cand).watches, flags := (vlPre u cand).flags, stats := S } : Solver).vivifyWatchClause cand) ∧
    KeepA b (({ b with arena := (vlPre u cand).arena, watches := (vlPre u cand).watches, flags := (vlPre u cand).flags, stats := S } : Solver).vivifyWatchClause cand) ∧
    OFrame cand u (({ b with arena := (vlPre u cand).arena, watches := (vlPre u cand).watches, flags := (vlPre u cand).flags, stats := S } : Solver).vivifyWatchClause cand) ∧
    (∀ r, b.LiveRef r → r ≠ cand →
      (({ b with arena := (vlPre u cand).arena, watches := (vlPre u cand).watches, flags := (vlPre u cand).flags, stats := S } : Solver).vivifyWatchClause cand).clauseL r =
        b.clauseL r) := by
  obtain ⟨_, _, P2, P3, P4, P5, P6, P7, P8, P9, P10, P11, P12, P13, P14⟩ := vlPre_spec hI.vb.inv hI.live hlt rfl
  generalize vlPre u cand = P at P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 ⊢
  have hent : ∀ l, b.entries l = u.entries l := by intro l; unfold Solver.entries watchesOf; rw [hbw]
  have hrefs : b.refsL = u.refsL := by unfold refsL; rw [hba]
  have hcl : b.clauseL cand = u.clauseL cand := by unfold clauseL; rw [hba]
  have hlive : b.LiveRef cand := by unfold LiveRef refsL; rw [hba]; exact hI.live
  have eW : ∀ l, ({ b with watches := P.watches } : Solver).entries l = ({ u with watches := P.watches } : Solver).entries l :=
    fun l => rfl
  have eWw : ∀ l, ({ b with watches := P.watches } : Solver).watchesOf l = ({ u with watches := P.watches } : Solver).watchesOf l :=
    fun l => rfl
  obtain ⟨R1, R2, R3, R4, R5⟩ := VB.rewatch hVb hlive hnr (S := S) (N := u.clause.view) P7 (by rw [P8, hba])
    (fun x hx hne => by rw [hba]; rw [hrefs] at hx; exact P9 x hx hne) (by rw [P10, hba]) (by rw [P11, hba]) (by rw [P14, hba]) P12
    (by rw [U32Vec.length_view]; exact h3) P13 (hI.cnd rfl)
    (fun y hy => by rw [hcl]; exact hI.sub y (hI.csub rfl y hy))
    (fun y hy hf => (hI.nroot y (hI.csub rfl y hy)).1 (hbF y hf.1 hf.2))
    (hI.cimp rfl)
    (fun l => by rw [eW, hent]; exact P2 l) (fun l => by rw [eWw]; exact P3 l) (by rw [P4, hbw])
    (by rw [P5, hbf]) (by rw [P6, hbf])
  refine ⟨R1, R2, OFrame.of_live ((R4 cand).mpr hlive).1 (fun r hr _ => (R4 r).mpr ?_) (fun y hy => ?_)
    (fun y hy => hbrt y ((rootTrue_congr R2.asg y).mp hy)) hI.nrt, fun r hr hne => R5 r hr.1 hne⟩
  · unfold LiveRef refsL at hr ⊢; rw [hba]; exact hr
  · exact hI.sub y (hI.csub rfl y (R3.mem_iff.mp hy))

/-- Learning a large clause: the candidate is shrunken in place. -/
theorem vivifyLearnLarge_spec {Φ : (Nat → Bool) → Prop} {s0 : Solver} {cand : Ref} {sorted : Array Lit}
    {implied : Lit} {conflict : Option CRef} {red : Bool} {u : Solver}
    (hI : OIn Φ s0 cand sorted implied conflict none red u) (h1 : u.clause.size ≠ 1) (h2 : u.clause.size ≠ 2)
    (hlts : u.clause.size < sorted.size) :
    OOut Φ s0 cand u.level conflict.isSome u (u.vivifyLearnLarge cand implied, true, conflict) := by
  have hV := hI.vb
  have hs := hV.inv
  have hso : sorted.size ≤ (u.arena.size cand).toNat := by
    have := List.Nodup.length_le_of_subset hI.snd (fun y hy => hI.sub y hy)
    rw [clauseL_eq_litsL, length_litsL] at this; simpa using this
  have hlt : u.clause.size < (u.arena.size cand).toNat := by omega
  obtain ⟨P0, P1, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := vlPre_spec hs hI.live hlt rfl
  have hPl : (vlPre u cand).level = u.level := by rw [P0]
  have hsm := hs.level_small
  rw [learnLarge_eq, P1]
  by_cases hinv : implied = INVALID_LIT
  · subst hinv
    rw [ite_eq_left (by simp)]
    have hu32 : u.clause.size < 2 ^ 32 := by have := UInt32.toNat_lt (u.arena.size cand); omega
    -- the deduced clause is a nonempty set of negated decisions of distinct levels
    obtain ⟨hne0, hdec⟩ := hI.cdec rfl rfl
    have h3 : 3 ≤ u.clause.size := by omega
    have hle : u.clause.size ≤ u.level.toNat := by
      have hsub : ∀ y ∈ u.clause.view, y ∈ negDec u u.level.toNat := by
        intro y hy
        obtain ⟨a1, a2, a3, a4⟩ := hdec y hy
        have hfd := hV.dec_fd (not_true_of_false hs.core a1) (by rw [hs.core.lvlVar]; exact a2) a4
        rw [hs.core.lvlVar] at hfd
        exact List.mem_map.mpr ⟨u.lvl y - 1, List.mem_range.mpr (by omega), by
          rw [show u.lvl y - 1 + 1 = u.lvl y by omega, hfd, NOT_NOT]⟩
      have := (hI.cnd rfl).length_le_of_subset hsub
      rw [negDec_length, U32Vec.length_view] at this; exact this
    have hgt : ¬ (UInt32.ofNat u.clause.size - 2 > u.level) := by
      have e : (UInt32.ofNat u.clause.size).toNat = u.clause.size := UInt32.toNat_ofNat_of_lt hu32
      intro h
      have := UInt32.lt_iff_toNat_lt.mp h
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, e]; simp; omega), e] at this
      simp at this; omega
    generalize hL : UInt32.ofNat u.clause.size - 2 = L at hgt
    have hLv : L.toNat = u.clause.size - 2 := by
      have e : (UInt32.ofNat u.clause.size).toNat = u.clause.size := UInt32.toNat_ofNat_of_lt hu32
      rw [← hL, UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, e]; simp; omega), e]; simp
    have hLle : L.toNat ≤ u.level.toNat := by
      have := Nat.not_lt.mp (fun h => hgt (UInt32.lt_iff_toNat_lt.mpr h)); exact this
    rw [P0, backtrack_comm]
    by_cases hLe : u.level = L
    · have hbt : u.backtrackWithoutUpdatingPhases L = u := by
        unfold backtrackWithoutUpdatingPhases; rw [ite_eq_left (by simp [hLe])]
      rw [hbt]
      obtain ⟨R1, R2, R3, R4⟩ := learnLarge_rewatch hI h3 hlt hV hI.nr rfl rfl rfl (fun y k1 k2 => ⟨k1, k2⟩) (fun _ h => h) _
      exact hI.keep R1 R2 true R3 R4
    · have hLl : L.toNat < u.level.toNat := by
        have : L.toNat ≠ u.level.toNat := fun e => hLe (UInt32.toNat_inj.mp e.symm)
        omega
      obtain ⟨hVb, hB⟩ := hV.backtrack_lt hLl
      have eL : (u.backtrackWithoutUpdatingPhases L).lvl = u.lvl := by funext z; simp [lvl, hB.aLevel]
      have hbF : ∀ y, (u.backtrackWithoutUpdatingPhases L).IsFalse y → (u.backtrackWithoutUpdatingPhases L).lvl y = 0 →
          u.IsFalse y ∧ u.lvl y = 0 := fun y k1 k2 =>
        ⟨false_of_not_true hs.core (hB.trueTo _ (not_true_of_false hVb.inv.core k1)), by rw [← eL]; exact k2⟩
      obtain ⟨R1, R2, R3, R4⟩ := learnLarge_rewatch hI h3 hlt hVb (hI.nr.backtrack hB) hB.arena hB.watches
        (backtrack_flags u L) hbF (fun y hy => hB.rootTrue hy) (vlPre u cand).stats
      have hba := hB.ana
      simp only [anaSide, Prod.mk.injEq] at hba
      generalize ({ u.backtrackWithoutUpdatingPhases L with arena := (vlPre u cand).arena, watches := (vlPre u cand).watches, flags := (vlPre u cand).flags, stats := (vlPre u cand).stats } : Solver).vivifyWatchClause cand = w at R1 R2 R3 R4
      have hK := R2
      have hanaK := hK.ana
      simp only [anaSide, Prod.mk.injEq] at hanaK
      have hbits : BitsShrink w.asg u.asg := by rw [hK.asg]; intro j; left; rw [hB.bits]
      refine ⟨fun h => (hI.confL h).1, Or.inr ⟨R1, hI.ana.shrink hbits (by rw [hanaK.2.1, hba.2.1]),
        oth_shrink hI.oth hbits, hI.marks.congr (by rw [hK.marks, hB.marks]) (by rw [hanaK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hba.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]),
        ?_, ?_, Or.inl ?_, R3, fun r hr hne hu => ?_⟩⟩
      · rw [hanaK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hba.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hI.np
      · rw [hK.refs]; unfold refsL; rw [hB.arena]
      · rw [hK.propagate]; unfold trailL; rw [hK.asg]; exact hB.prop
      · have hrb : (u.backtrackWithoutUpdatingPhases L).LiveRef r := by unfold LiveRef refsL at hr ⊢; rw [hB.arena]; exact hr
        have hB' : L.toNat < u.owBound conflict.isSome := by unfold owBound; split <;> omega
        exact ((hu.backtrack hB hB' hs.core hVb.inv.core hVb.inv.levelOK).congr hK.asg (R4 r hrb hne)) _
  · rw [ite_eq_right (by simp [hinv])]
    have h3 : 3 ≤ u.clause.size := by
      have hm := hI.cimpl rfl hinv
      have : 0 < u.clause.view.length := List.length_pos_of_mem hm
      rw [U32Vec.length_view] at this; omega
    rw [P0]
    obtain ⟨R1, R2, R3, R4⟩ := learnLarge_rewatch hI h3 hlt hV hI.nr rfl rfl rfl (fun y k1 k2 => ⟨k1, k2⟩) (fun _ h => h) _
    exact hI.keep R1 R2 true R3 R4

/-- Learning the deduced clause. -/
theorem vivifyLearn_spec {Φ : (Nat → Bool) → Prop} {s0 : Solver} {cand : Ref} {sorted : Array Lit} {implied : Lit}
    {conflict : Option CRef} {red : Bool} {u : Solver}
    (hI : OIn Φ s0 cand sorted implied conflict none red u)
    (hshr : u.vivifyShrinkable sorted conflict.isSome = true) :
    OOut Φ s0 cand u.level conflict.isSome u (u.vivifyLearnG cand implied, true, conflict) := by
  have hne : u.clause.size ≠ sorted.size := by
    intro e
    unfold vivifyShrinkable at hshr
    simp [e] at hshr
  have hle : u.clause.size ≤ sorted.size := by
    have := List.Nodup.length_le_of_subset (hI.cnd rfl) (fun y hy => hI.csub rfl y hy)
    simpa using this
  unfold vivifyLearnG
  by_cases h1 : u.clause.size = 1
  · rw [ite_eq_left (by simp [h1])]; exact vivifyLearnUnit_spec hI h1
  rw [ite_eq_right (by simp [h1])]
  by_cases h2 : u.clause.size = 2
  · rw [ite_eq_left (by simp [h2])]; exact vivifyLearnBinary_spec hI h2
  rw [ite_eq_right (by simp [h2])]
  exact vivifyLearnLarge_spec hI h1 h2 (by omega)

end Solver
end LeanKissat
