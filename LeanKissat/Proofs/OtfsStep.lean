import LeanKissat.Proofs.OtfsSubsume

/-!
# A strengthening round

From the facts at the strengthening check (`OPoint`) to the invariants of the next analysis
round (`ONext`): the antecedents of the resolved literal are implied (they contain the
resolvent, which is derived from the conflict), and one of them is on the conflict level.
-/

namespace LeanKissat
namespace Solver
open Arena

section
variable {t s : Solver} (h : AF t s)
include h

theorem AF.reasonAt {l : Lit} (hr : s.ReasonAt l) : t.ReasonAt l := by
  unfold ReasonAt at *
  rw [h.reasonOf, h.binOf, h.ante, h.lvl]
  rcases hr with e | hb | ⟨b1, b2, b3, b4, b6⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr ⟨b1, (h.liveRef _).mpr b2, by rw [h.clauseL _ b2.1]; exact b3,
      fun x hx hne => b4 x (by rw [h.clauseL _ b2.1] at hx; exact hx) hne,
      tight_of_lvl (fun x => by rw [h.lvl]) (fun x hx => by rw [h.clauseL _ b2.1]; exact hx) b6⟩)

theorem AF.staleP {P : Nat} (hs : StaleP s P) : StaleP t P :=
  hs.of_reasons h.isTrue h.lvl h.trailL (fun _ _ _ hr => h.reasonAt hr)

end

theorem markRemovedLiteral_same' (s : Solver) (l : Lit) : Same' (s.markRemovedLiteral l) s := by
  obtain ⟨a1, a2, a3, _⟩ := markRemovedLiteral_lf s l
  have F := OFr.of_lf a1
  exact ⟨F.asg, a2, a3, F.delayed, F.vars, F.level, F.frameTrail, F.options⟩

theorem markRemovedLiteral_ante (s : Solver) (l : Lit) :
    (s.markRemovedLiteral l).antecedentSize = s.antecedentSize := by
  unfold markRemovedLiteral setVarFlag; dsimp only; split
  · rfl
  · split <;> rfl

/-- The antecedents are implied: they contain the resolvent, from which the conflict is derived. -/
theorem OPoint.implied {Φ : (Nat → Bool) → Prop} {s0 s3 : Solver} {L p u : Nat} {uip : Lit} {c : CRef}
    (hb : DBase Φ s0 L) (hconf : ConflictOK s0 s0 c) (O : OPoint s0 L s3 uip p u)
    (hcov : ∀ x ∈ confL s0 c, s0.lvl x = 0 ∨ s3.isAnalyzed (IDX x) = true) : Implied Φ (antL s0 uip) := by
  have hK : Implied Φ (resolventL s0 s3 L p) := by
    apply implied_of_derFalse hb.inv.db hb.inv.binImp hb.inv.roots hb.inv.core.valCons hb.inv.core.lvlVar
      (hconf.implied hb.inv.db)
    intro y hy
    simp only [List.mem_map, List.mem_range] at hy
    obtain ⟨k, hk, rfl⟩ := hy
    have hf := hconf.lit_false hk
    rcases hcov _ (mem_confL.mpr ⟨k, hk, rfl⟩) with h0 | ha
    · exact .root hf h0
    · have hl : 0 < s0.lvl (s0.crefLit c k) := by
        obtain ⟨y, hy, hfy, hly⟩ := O.dinv.anaAssigned _ ha
        have := hb.false_same_var hf hfy hy; rw [← this]; exact hly
      exact derive_mid hb O.dinv _ hf hl ha
  exact hK.perm (fun x hx => (O.eq x).mp hx)

/-- An antecedent is on the conflict level (the resolvent has an unresolved literal). -/
theorem OPoint.hasL {Φ : (Nat → Bool) → Prop} {s0 s3 : Solver} {L p u : Nat} {uip : Lit} (hb : DBase Φ s0 L)
    (O : OPoint s0 L s3 uip p u) : ∃ y ∈ antL s0 uip, s0.lvl y = L := by
  have hpc : 0 < (pendL s0 s3 L p).length := by rw [length_pendL, ← O.dinv.count]; exact O.upos
  obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos hpc
  obtain ⟨_, hy2⟩ := mem_pendL.mp hy
  unfold anaP at hy2
  simp only [Bool.and_eq_true, beq_iff_eq] at hy2
  refine ⟨y, (O.eq y).mp (List.mem_append_right _ hy), ?_⟩
  rw [← hb.inv.core.lvlVar]; exact hy2.2

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- The strengthening step proper (binary or large). -/
theorem strengthen_next {Φ : (Nat → Bool) → Prop} {s : Solver} {L P p : Nat} {uip : Lit}
    (hs : SInvA Φ s) (hst : StaleOK s) (hP : StaleP s P)
    (hinvP : ∀ d, s.InDB d → s.InvSAt (s.framesL[L - 1]!) d)
    (hlev : s.level.toNat = L) (hL2 : 2 ≤ L) (hp : s.trailL[p]? = some uip) (hpP : p < P)
    (hul : s.lvl uip = L) (hbin : s.binOf uip = false) (hlive : s.LiveRef (s.reasonOf uip))
    (hwatch : uip ∈ (s.clauseL (s.reasonOf uip)).take 2)
    (hante : ∀ x ∈ s.clauseL (s.reasonOf uip), x ≠ uip → s.Ante uip x)
    (himp : Implied Φ (antL s uip)) (hbig : 2 ≤ (antL s uip).length) (hhasL : ∃ y ∈ antL s uip, s.lvl y = L)
    (ha : s.antecedentSize.toNat = (antL s uip).length + 1) :
    ONext Φ s (if s.antecedentSize == 3 then (CRef.binConflict, s.binaryOnTheFlyStrengthen (s.reasonOf uip) uip)
        else (CRef.large (s.reasonOf uip), s.largeOnTheFlyStrengthen (s.reasonOf uip) uip)).2
      (if s.antecedentSize == 3 then (CRef.binConflict, s.binaryOnTheFlyStrengthen (s.reasonOf uip) uip)
        else (CRef.large (s.reasonOf uip), s.largeOnTheFlyStrengthen (s.reasonOf uip) uip)).1 L ∧
    (∀ x ∈ confL (if s.antecedentSize == 3 then (CRef.binConflict, s.binaryOnTheFlyStrengthen (s.reasonOf uip) uip)
        else (CRef.large (s.reasonOf uip), s.largeOnTheFlyStrengthen (s.reasonOf uip) uip)).2
        (if s.antecedentSize == 3 then (CRef.binConflict, s.binaryOnTheFlyStrengthen (s.reasonOf uip) uip)
        else (CRef.large (s.reasonOf uip), s.largeOnTheFlyStrengthen (s.reasonOf uip) uip)).1,
      x ∈ antL s uip ∨ (s.IsFalse x ∧ s.lvl x = 0)) ∧
    (∀ R', (if s.antecedentSize == 3 then (CRef.binConflict, s.binaryOnTheFlyStrengthen (s.reasonOf uip) uip)
        else (CRef.large (s.reasonOf uip), s.largeOnTheFlyStrengthen (s.reasonOf uip) uip)).1 = .large R' →
      R' = s.reasonOf uip) ∧
    (∀ x ∈ s.refsL, x ≠ s.reasonOf uip →
      ((if s.antecedentSize == 3 then (CRef.binConflict, s.binaryOnTheFlyStrengthen (s.reasonOf uip) uip)
        else (CRef.large (s.reasonOf uip), s.largeOnTheFlyStrengthen (s.reasonOf uip) uip)).2.LiveRef x ↔ s.LiveRef x) ∧
      (if s.antecedentSize == 3 then (CRef.binConflict, s.binaryOnTheFlyStrengthen (s.reasonOf uip) uip)
        else (CRef.large (s.reasonOf uip), s.largeOnTheFlyStrengthen (s.reasonOf uip) uip)).2.clauseL x = s.clauseL x) := by
  split
  · rename_i h3
    have h3' : s.antecedentSize = 3 := by simpa using h3
    have hlen : (antL s uip).length = 2 := by rw [h3'] at ha; simp at ha; omega
    obtain ⟨a, b, hab⟩ : ∃ a b, antL s uip = [a, b] := by
      match h : antL s uip, hlen with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    obtain ⟨B1, B2, B3, B4⟩ := bin_next hs hst hP hinvP hlev hL2 hp hpP hul hbin hlive hwatch hante himp hab hhasL
    refine ⟨B1, fun x hx => ?_, fun R' h => absurd h (by simp), B4⟩
    have hx' : x = a ∨ x = b := by
      unfold confL at hx; simp [crefSize] at hx
      rcases hx with ⟨k, hk, rfl⟩
      unfold crefLit
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · left; exact B2
      · right; exact B3
    left; rw [hab]; rcases hx' with rfl | rfl <;> simp
  · rename_i h3
    have h3' : s.antecedentSize ≠ 3 := by simpa using h3
    have hbig3 : 3 ≤ (antL s uip).length := by
      apply Classical.byContradiction; intro hn
      have : (antL s uip).length = 2 := by omega
      apply h3'; apply UInt32.toNat_inj.mp; rw [ha, this]; rfl
    obtain ⟨L1, L2, _, L4⟩ := large_next hs hst hP hinvP hlev hL2 hp hpP hul hbin hlive hwatch hante himp hbig3 hhasL
    exact ⟨L1, fun x hx => L2 x hx, fun R' h => by simp at h; exact h.symm, L4⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- `ONext` along a flags-only change at the start. -/
theorem ONext.pre {Φ : (Nat → Bool) → Prop} {s s' t : Solver} {c : CRef} {L : Nat} (h : ONext Φ s' t c L)
    (hF : OFr s' s) (ha : s'.arena = s.arena) (hw : s'.watches = s.watches) (hf : actF s'.flags = actF s.flags)
    (hx : fxS s'.flags = fxS s.flags) (hli : LKey s' = LKey s) : ONext Φ s t c L := by
  have hm : IrrMono s s' := IrrMono.of_eq hF.asg ha hw
  have hrefs : s'.refsL = s.refsL := by unfold refsL; rw [ha]
  exact ⟨h.inv, h.stale, h.stp, h.conflict, h.invP, h.fr.trans hF, h.refs.trans hrefs, hm.trans h.mono,
    fun hA => h.act (ActInv.of_eq hf hF.asg hF.vars hF.queue hF.scores hF.stable (inDB_of_eq hw ha) hx
      (unitsKey_eq hF.units hF.importLit hF.importBits hF.exportMap hF.extend) hA),
    fun hX => h.x (hX.congr ha hw hli)⟩

/-- The strengthening branch of a deduction round. -/
theorem otfs_tail_next {Φ : (Nat → Bool) → Prop} {s0 s3 : Solver} {L P p u rr cs : Nat} {uip : Lit} {c : CRef}
    (hb : DBase Φ s0 L) (hst : StaleOK s0) (hP : StaleP s0 P)
    (hinvP : ∀ d, s0.InDB d → s0.InvSAt (s0.framesL[L - 1]!) d) (hL2 : 2 ≤ L) (hconf : ConflictOK s0 s0 c)
    (O : OPoint s0 L s3 uip p u) (hpP : p < P)
    (hcov : ∀ x ∈ confL s0 c, s0.lvl x = 0 ∨ s3.isAnalyzed (IDX x) = true)
    (hsub : rr = 1 → s3.resolventSize.toNat < cs → ∀ x ∈ antL s0 uip, x ∈ confL s0 c) :
    ∃ c', (otfsTail s3 c cs rr uip).1 = some c' ∧ ONext Φ s3 (otfsTail s3 c cs rr uip).2 c' L := by
  have hAF := O.dinv.af
  have himp := O.implied hb hconf hcov
  have hhasL := O.hasL hb
  have hsz := O.aSize
  have hbig := O.big
  -- the facts in `s3`
  have eT := hAF.isTrue
  have eL := hAF.lvl
  have eTr := hAF.trailL
  have eRo := hAF.reasonOf
  have eB := hAF.binOf
  have eA := hAF.ante
  have hR3 : s3.reasonOf uip = s0.reasonOf uip := by rw [eRo]
  have hcl3 : s3.clauseL (s0.reasonOf uip) = s0.clauseL (s0.reasonOf uip) := hAF.clauseL _ O.live.1
  have hantL : antL s3 uip = antL s0 uip := by unfold antL; rw [hR3, hcl3, eL]
  -- the flags-only change before strengthening
  generalize hs' : (if !s3.arena.redundant (s3.reasonIdx (IDX uip)) then s3.markRemovedLiteral uip else s3) = s'
  have hS : Same' s' s3 ∧ OFr s' s3 ∧ actF s'.flags = actF s3.flags ∧ s'.antecedentSize = s3.antecedentSize ∧
      fxS s'.flags = fxS s3.flags := by
    rw [← hs']; split
    · obtain ⟨a1, _, _, a4⟩ := markRemovedLiteral_lf s3 uip
      exact ⟨markRemovedLiteral_same' s3 uip, OFr.of_lf a1, a4, markRemovedLiteral_ante s3 uip,
        fxS_markRemovedLiteral s3 uip⟩
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, OFr.of_lf rfl, rfl, rfl, rfl⟩
  obtain ⟨S, SF, Sf, Sa, Sx⟩ := hS
  have e'T : s'.IsTrue = s0.IsTrue := by rw [← eT]; funext l; simp [IsTrue, S.asg]
  have e'F : s'.IsFalse = s0.IsFalse := by rw [← hAF.isFalse]; funext l; simp [IsFalse, S.asg]
  have e'L : s'.lvl = s0.lvl := by rw [← eL]; funext l; simp [lvl, S.asg]
  have e'Tr : s'.trailL = s0.trailL := by rw [← eTr]; simp [trailL, S.asg]
  have e'Ro : s'.reasonOf = s0.reasonOf := by rw [← eRo]; funext l; simp [reasonOf, reasonIdx, S.asg]
  have e'B : s'.binOf = s0.binOf := by rw [← eB]; funext l; simp [binOf, isBinaryReason, abit, abits, S.asg]
  have e'A : s'.Ante = s0.Ante := by funext l x; rw [← eA]; exact propext (ante_congr S.asg)
  have e'cl : s'.clauseL (s0.reasonOf uip) = s0.clauseL (s0.reasonOf uip) := by
    rw [← hcl3]; simp [clauseL, S.arena]
  have hantL' : antL s' uip = antL s0 uip := by unfold antL; rw [e'Ro, e'cl, e'L]
  have hs'inv : SInvA Φ s' := S.sinvA (hAF.sinvA hb.inv) (levelOK_congr S.asg S.level S.frameTrail
    (by rw [SF.propagate]) (hAF.sinvA hb.inv).levelOK SF.frameDecision SF.frameUsed SF.levels)
  have hst' : StaleOK s' := S.staleOK (hAF.staleOK hst)
  have hP' : StaleP s' P := S.staleP (hAF.staleP hP)
  have hinvP' : ∀ d, s'.InDB d → s'.InvSAt (s'.framesL[L - 1]!) d := by
    intro d hd
    have hd3 : s3.InDB d := (inDB_of_eq S.watches S.arena d).mp hd
    rw [show s'.framesL = s0.framesL by unfold framesL; rw [S.frameTrail, hAF.frameTrail],
      invSAt_congr S.asg S.frameTrail, hAF.invSAt]
    exact hinvP d ((hAF.inDB d).mp hd3)
  have hlev' : s'.level.toNat = L := by rw [S.level, hAF.level, hb.level]
  have hlive' : s'.LiveRef (s'.reasonOf uip) := by
    rw [e'Ro]; unfold LiveRef refsL; rw [S.arena]; exact (hAF.liveRef _).mpr O.live
  obtain ⟨N1, N2, N3, N4⟩ := strengthen_next hs'inv hst' hP' hinvP' hlev' hL2 (by rw [e'Tr]; exact O.pos) hpP
    (by rw [e'L]; exact O.lvl) (by rw [e'B]; exact O.bin) hlive' (by rw [e'Ro, e'cl]; exact O.watch)
    (by rw [e'Ro, e'cl]; intro x hx hne; rw [e'A]; exact O.ante x hx hne) (by rw [hantL']; exact himp)
    (by rw [hantL']; exact hbig) (by rw [hantL', e'L]; exact hhasL) (by rw [Sa, hantL']; exact hsz)
  -- unfold the tail
  unfold otfsTail onTheFlyStrengthen
  simp only
  rw [hs']
  have hRidx : s'.reasonOf uip = s3.reasonIdx (IDX uip) := by rw [e'Ro]; exact hR3.symm
  rw [← hRidx]
  generalize hr : (if s'.antecedentSize == 3 then (CRef.binConflict, s'.binaryOnTheFlyStrengthen (s'.reasonOf uip) uip)
    else (CRef.large (s'.reasonOf uip), s'.largeOnTheFlyStrengthen (s'.reasonOf uip) uip)) = r at N1 N2 N3 N4
  obtain ⟨c', t⟩ := r
  simp only at N1 N2 N3 N4 ⊢
  have Sli : LKey s' = LKey s3 := by
    rw [← hs']; split
    · unfold markRemovedLiteral; dsimp only; split
      · rfl
      · split <;> rfl
    · rfl
  have N1' := N1.pre SF S.arena S.watches Sf Sx Sli
  refine ⟨c', rfl, ?_⟩
  split
  · rename_i hsubc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsubc
    cases c with
    | binConflict => exact N1'
    | large d =>
      simp only
      have hrs : t.resolventSize = s3.resolventSize := N1'.fr.resolventSize
      have hA := hsub hsubc.1 (by rw [← hrs]; exact hsubc.2)
      have hdl : s0.LiveRef d := hconf.1
      have hd3 : d ∈ s3.refsL := by rw [hAF.refsL]; exact hdl.1
      have hd' : d ∈ s'.refsL := by unfold refsL; rw [S.arena]; exact hd3
      have hRne : d ≠ s'.reasonOf uip := by
        intro e
        have hu := List.mem_of_mem_take O.watch
        rw [← e'Ro, ← e] at hu
        have huT : s0.IsTrue uip := hb.inv.core.trailTrue _ (List.mem_of_getElem? O.pos)
        exact (hb.inv.core.valCons uip).2 ⟨huT, hconf.2 uip hu⟩
      obtain ⟨hlv, hcld⟩ := N4 d hd' hRne
      have hcld0 : t.clauseL d = s0.clauseL d := by
        rw [hcld, show s'.clauseL d = s3.clauseL d by simp [clauseL, S.arena]]; exact hAF.clauseL _ hdl.1
      have htF : t.IsFalse = s0.IsFalse := by rw [← hAF.isFalse]; funext l; simp [IsFalse, N1'.fr.asg]
      have htL : t.lvl = s0.lvl := by rw [← eL]; funext l; simp [lvl, N1'.fr.asg]
      apply subsume_next N1' ((hlv).mpr ((by unfold LiveRef refsL; rw [S.arena]; exact (hAF.liveRef d).mpr hdl) : s'.LiveRef d))
      · intro x hx; rw [hcld0] at hx; rw [htF]; exact hconf.2 x hx
      · intro r hcr; rw [N3 r hcr]; exact Ne.symm hRne
      · intro x hx
        rw [hcld0, htF, htL]
        rcases N2 x hx with h1 | ⟨h1, h2⟩
        · left; rw [hantL'] at h1; exact hA x h1
        · right; rw [e'L] at h2; rw [e'F] at h1; exact ⟨h1, h2⟩
  · exact N1'

end Solver
end LeanKissat
