import LeanKissat.Proofs.CompactP
import LeanKissat.Proofs.RedMain
import LeanKissat.Proofs.CompactDec

/-!
# Compaction during `kissat_reduce`

`compact_out`: the compacting sparse collection (`kissat_sparse_collect` with `compact = true`,
`start = 0`) keeps the search invariants for the renamed formula `PhiR R Φ`, and the input coverage
carries over. `reduce_ok`: `kissat_reduce` meets `ReduceOK` (also when compacting).
-/

namespace LeanKissat
namespace Solver
open Arena

/-- The outcome of a reduction (compaction renames the formula). -/
def ROutC (Φ : (Nat → Bool) → Prop) (s t : Solver) : Prop :=
  (t.inconsistent = true → ¬ ∃ β, Φ β) ∧ (Flagged t ∨ ∃ Φ', SearchInv Φ' t ∧ Cont Φ s Φ' t)

theorem ROut.toC {Φ : (Nat → Bool) → Prop} {s t : Solver} (h : ROut Φ s t) : ROutC Φ s t :=
  ⟨h.1, h.2.imp id (fun ⟨a, b⟩ => ⟨Φ, a, b.cont a.inv.core⟩)⟩

theorem finalize_incons (X : Solver) (v : UInt32) (m : Lit) :
    (X.finalizeCompactingP v m).inconsistent = X.inconsistent := by
  by_cases hne : v = X.vars
  · rw [hne, finalize_eq_self]
  · rw [finalize_eq _ _ _ hne]
    have := congrArg Solver.inconsistent (finTail_fields { X with exportMap := clearExport X } v m).2.2.2.2.2.2
    exact this

theorem compact_incons {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u) :
    (u.sparseCollectP true 0).inconsistent = u.inconsistent := by
  obtain ⟨st, hI, hcl⟩ := compactLiterals_spec u h.em
  unfold sparseCollectP
  simp only [ite_true]
  rw [sparseCollectCompact_eq]
  have e1 : u.compactLiterals.2.2 = cu1 u st := by rw [hcl]
  rw [e1]
  obtain ⟨F1, _⟩ := flushAllMap_spec (h.faHyp hI id)
  have hq2 : ((cu1 u st).flushAllWatchedClausesMap 0).inconsistent = u.inconsistent := by
    have := congrArg Solver.inconsistent F1; exact this
  generalize (cu1 u st).flushAllWatchedClausesMap 0 = u2 at hq2 ⊢
  have hq3 := sweep_incons u2 0 u2.mapLiteral
  generalize u2.sparseSweepGarbageClauses 0 u2.mapLiteral = rb at hq3 ⊢
  obtain ⟨res, u3⟩ := rb
  simp only at hq3 ⊢
  rw [rewatch_incons]
  split
  · rw [move_incons, finalize_incons, hq3, hq2]
  · rw [finalize_incons, hq3, hq2]

theorem Ren.flagged {R : RenMap} {a b : Solver} (hR : Ren R a b) (h : Flagged a) : Flagged b := by
  have e1 : b.overflowed = a.overflowed := by have := congrArg Solver.overflowed hR.strip; exact this
  have e2 : b.outOfResources = a.outOfResources := by have := congrArg Solver.outOfResources hR.strip; exact this
  have e3 : b.notPorted = a.notPorted := by have := congrArg Solver.notPorted hR.strip; exact this
  unfold Flagged at *; rw [e1, e2, e3]; exact h

/-- The compacting collection. -/
theorem compact_out {Φ : (Nat → Bool) → Prop} {u : Solver} {Q : List Ref} (hS : SearchInv Φ u)
    (hC : ColPre Φ u 0 [] Q) (huf : u.asg.unflushed = 0) : ROutC Φ u (u.sparseCollectP true 0) := by
  have hP : CmpPre Φ u :=
    ⟨hS.inv, hS.invS, hS.act.core, fun v _ h => hS.act.core.fna v h, hS.act.db, hS.imp, huf, hC.empty,
      hS.act.units.2.2.2.2.2, hS.act.ext⟩
  have hinc : (u.sparseCollectP true 0).inconsistent = true → ¬ ∃ β, Φ β := by
    rw [compact_incons hP]; exact hS.incons
  refine ⟨hinc, ?_⟩
  rcases collect_ren hP hC (units_ne_export hP hS.act.units) with hnp | ⟨M, hM, hR⟩
  · exact Or.inl (Or.inr (Or.inr hnp))
  obtain ⟨_, a2⟩ := collect_false_out hS hC (fun c _ _ => UInt32.le_iff_toNat_le.mpr (Nat.zero_le _))
  rcases a2 with hfa | ⟨hSa, hma, hfa, hfx, hvA, haV, haQ, haH, haS, Na, hNa, hNs⟩
  · exact Or.inl (hR.flagged hfa)
  right
  have hshr : ∀ r ∈ (u.sparseCollectP false 0).refsL, (u.sparseCollectP false 0).arena.shrunken r = false := by
    intro r hr; rw [hNa, List.nil_append] at hr; exact hNs r hr
  have hKA : ∀ x, (u.sparseCollectP false 0).IsTrue x → 0 < (u.sparseCollectP false 0).lvl x →
      (compactRen u.flags u.vars.toNat hP.sinv.ws.varsBound M).KA x := by
    intro x ht hl
    have hc := hSa.inv.core
    have hxv : (IDX x).toNat < (u.sparseCollectP false 0).vars.toNat := by
      apply Classical.byContradiction; intro hge
      have h0 := hSa.inv.rsizes.2.2.1 x.toNat (by rw [IDX_toNat] at hge; omega)
      unfold IsTrue at ht; rw [h0] at ht; simp [VAL_TRUE] at ht
    have hasg := asgF_of_true hc ht
    have hact : actF (u.sparseCollectP false 0).flags (IDX x).toNat = true :=
      hSa.act.core.shape _ hxv hasg (fun e => by unfold lvl at hl; rw [e] at hl; simp at hl)
    have hfix : fixF (u.sparseCollectP false 0).flags (IDX x).toNat = false := by
      cases e : fixF (u.sparseCollectP false 0).flags (IDX x).toNat
      · rfl
      · have := hSa.act.core.fna _ e; rw [hact] at this; simp at this
    rw [ka_iff]
    refine ⟨by rw [hvA] at hxv; exact hxv, by rw [← hfa]; exact hact, ?_⟩
    rw [← fxK_fix (congrArg Prod.fst hfx)]; exact hfix
  have hMK : ∀ x, (compactRen u.flags u.vars.toNat hP.sinv.ws.varsBound M).KA x →
      (compactRen u.flags u.vars.toNat hP.sinv.ws.varsBound M).M x =
      (compactRen u.flags u.vars.toNat hP.sinv.ws.varsBound M).rL x := by
    intro x hx
    have hk := hx.1
    show M x = _
    rw [hM x hk.1, ite_eq_left hk.2, rL_compact _ _ _ _ hk.1]
  have H : CmpCtx Φ u (u.sparseCollectP false 0) (u.sparseCollectP true 0) M :=
    ⟨hP, hS.act.units, collect_bmaps hP hS.act.units, hR, hma.imap.1, hma.imap.2.1, hfx, hfa, hvA, hSa.inv.core,
      hma.mono.roots, hSa.act.core, hma.imap.2.2, hSa.imp.2.2.1, hSa.imp.2.2.2.1, hSa.imp.2.2.2.2⟩
  have himp : ImportOK (u.sparseCollectP true 0) := H.importOK
  have hvb : (u.sparseCollectP true 0).vars.toNat = cntK u.flags u.vars.toNat := hR.vars.2
  have hmk : MarksClean (u.sparseCollectP true 0) := by
    have := collect_marks hP hC hS.marks; exact ⟨this.1, by rw [hvb]; exact this.2⟩
  have hun : UnitsOK (u.sparseCollectP true 0) := H.unitsOK
  have hcore : ActF (u.sparseCollectP true 0).flags (u.sparseCollectP true 0).asg (u.sparseCollectP true 0).vars.toNat := by
    rw [hvb]
    have hA := hSa.act.core
    rw [hvA] at hA
    exact hR.actFInv hA hfa hfx
  have hdec : DecF (u.sparseCollectP true 0).flags (u.sparseCollectP true 0).asg (u.sparseCollectP true 0).vars.toNat
      (u.sparseCollectP true 0).queue (u.sparseCollectP true 0).scores (u.sparseCollectP true 0).stable :=
    compact_dec hP hS.act.dec hR himp H.maps hfa hfx haV haS hcore
  -- every variable of the compacted state is active or fixed
  have hnv : ∀ v < (u.sparseCollectP true 0).vars.toNat,
      nvF (u.sparseCollectP true 0).flags (u.sparseCollectP true 0).asg v = false := by
    intro v hv
    have hv' : v < (compactRen u.flags u.vars.toNat hP.sinv.ws.varsBound M).n' := by rw [← hR.vars.2]; exact hv
    unfold nvF
    rw [(hR.flags _ hv').1, hR.asgF_eq hv', compactRen_σ]
    rw [hvb] at hv
    obtain ⟨g1, g2, _⟩ := sigV_spec u.flags hv
    generalize sigV u.flags u.vars.toNat v = j at g1 g2
    unfold keepV at g2
    rcases Bool.or_eq_true_iff.mp g2 with h1 | h1
    · have hfj : fixF u.flags j = true := by unfold firstF at h1; simp at h1; exact h1.1
      have hfa' : fixF (u.sparseCollectP false 0).flags j = true := by
        rw [fxK_fix (congrArg Prod.fst hfx)]; exact hfj
      have := ((hSa.act.core.fixd j (by rw [hvA]; exact g1)).mp hfa').1
      rw [this]; simp
    · simp at h1; rw [hfa, h1.2]; rfl
  have hact : ActInv (u.sparseCollectP true 0) :=
    ⟨hcore, hR.dbAct hSa.act.db, hdec, hun, fun x _ _ hlt => hnv _ hlt⟩
  have hcov : CovRel u (u.sparseCollectP true 0) := fun F hF => H.cov hKA F ((hma.cov hSa.inv.core) F hF)
  exact ⟨_, hR.searchInv hSa hshr hKA hMK himp hmk hact, ⟨phiR_unsat, hcov⟩⟩

theorem fm_unflushed {Φ : (Nat → Bool) → Prop} {s : Solver} (hS : SearchInv Φ s) (hp : s.propagate = s.trailL.length)
    (huf : s.level = 0 → s.asg.unflushed = 0) (start : Ref) :
    (s.flushAndMarkReasonClauses start).2.notPorted = true ∨ (s.flushAndMarkReasonClauses start).2.asg.unflushed = 0 := by
  unfold flushAndMarkReasonClauses
  split
  · rcases bpft_unflushed s huf with h | h
    · exact Or.inl h
    obtain ⟨_, g2⟩ := bpft_spec hS hp
    rcases g2 with g | ⟨_, _, _, n4⟩
    · exact Or.inl g
    · exact Or.inr (h n4)
  · rename_i hu
    obtain ⟨m1, _⟩ := markReasonClauses_spec s start true hS.inv
    right; rw [m1.asg]; simpa using hu

theorem ROutC.pre {Φ : (Nat → Bool) → Prop} {s c t : Solver} (hm : IMono s c) (hc : c.Core) (h : ROutC Φ c t) :
    ROutC Φ s t :=
  ⟨h.1, h.2.imp id (fun ⟨Φ', a, b⟩ => ⟨Φ', a, (hm.cont hc).trans b⟩)⟩

/-- `kissat_reduce` from the start of the arena when compacting. -/
theorem reduceFrom_compact_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (hS : SearchInv Φ s)
    (hp : s.propagate = s.trailL.length) (huf : s.level = 0 → s.asg.unflushed = 0) :
    ROutC Φ s (s.reduceFromP true 0) := by
  obtain ⟨a1, a2, a3⟩ := flushAndMark_spec hS hp 0
  have a4 := fm_unflushed hS hp huf 0
  unfold reduceFromP
  dsimp only
  generalize s.flushAndMarkReasonClauses 0 = R at a1 a2 a3 a4 ⊢
  obtain ⟨ok, x⟩ := R
  dsimp only at a1 a2 a3 a4 ⊢
  subst a1
  rw [ite_eq_right (by simp)]
  by_cases hnp : x.notPorted = true
  · rw [ite_eq_left hnp]; exact ⟨a2, Or.inl (Or.inr (Or.inr hnp))⟩
  rw [ite_eq_right hnp]
  rcases a3 with h | ⟨hx, hmx, hpx, hrb⟩
  · exact absurd h hnp
  have hufx : x.asg.unflushed = 0 := a4.resolve_left hnp
  have hlx := hx.inv.layout
  obtain ⟨Q, hQ, hPQ⟩ : ∃ Q, LayoutTo x.arena 0 x.arena.sizeWards Q ∧
      x.arena.chain 0 x.arena.sizeWards = [] ++ Q := ⟨_, layoutFrom_iff.mp hlx.chain, rfl⟩
  have hP : LayoutTo x.arena 0 (0 : Ref).toNat [] := rfl
  have hpre : ColPre Φ x 0 [] Q :=
    ⟨hx.inv, hx.invS, hpx, hP, hPQ, hQ, fun l ht hl hb hd hst => hrb l ht ⟨hl, hb, hd, hst⟩,
      high_entries hx.inv⟩
  have hQc : x.arena.chain 0 x.arena.sizeWards = Q := hQ.chain_eq _ (by have := hQ.length_le; omega)
  have hQsub : ∀ y ∈ x.arena.chain 0 x.arena.sizeWards, y ∈ x.arena.chain 0 x.arena.sizeWards := fun y hy => hy
  have hfrx := cfr_frok hlx hP hPQ hQ (fun c _ _ => UInt32.le_iff_toNat_le.mpr (Nat.zero_le _))
  obtain ⟨c1, c2, c3⟩ := collectReducibles_spec x 0 hlx hQsub
  generalize x.collectReducibles 0 = C at c1 c2 c3 ⊢
  obtain ⟨ro, c⟩ := C
  dsimp only at c1 c2 c3 ⊢
  have hpc : ColPre Φ c 0 [] Q := colPre_rf (hpre.setFr _) c1 c2
  have hSc : SearchInv Φ c := c1.searchInv (hx.setFr _ hfrx)
  have hmc : IMono s c := (hmx.trans (IMono.setFr x _)).trans c1.imono
  have hufc : c.asg.unflushed = 0 := by rw [c1.fields.1]; exact hufx
  cases ro with
  | none =>
    dsimp only
    rw [ite_eq_left rfl]
    exact (compact_out hSc hpc hufc).pre hmc hSc.inv.core
  | some reds =>
    dsimp only
    obtain ⟨hne, hreds⟩ := c3 reds rfl
    have hlc : c.arena.Layout := c1.arena.layout hlx
    have hcch : c.arena.chain 0 c.arena.sizeWards = x.arena.chain 0 x.arena.sizeWards := c1.arena.chain
    unfold markLessUsefulClausesAsGarbage
    dsimp only
    generalize hn : (min _ _ : Nat) = n
    have hsorted := sorted_cands (x := x) (c := c) (start := 0) reds hQ hQc
      (fun y hy => by rw [hcch, hQc]; exact hy)
      hreds (fun y hy => (c1.arena.flags (show y ∈ x.arena.chain 0 x.arena.sizeWards by rw [hQc]; exact hy)).2.1)
      (fun y hy => c2 y (by rw [hQc]; exact hy)) n (by rw [← hn]; exact Nat.min_le_right _ _)
    obtain ⟨g1, g2⟩ := markGarbageLoop_spec 0 _ n c hlc hsorted c 0 rfl (GSame.refl _ _)
    generalize markGarbageLoop (Radix.radixSortArray64 (·.rank) reds) n c 0 = v at g1 g2 ⊢
    obtain ⟨hpv, hmv, hbv, hclv, hflv, hdbv⟩ := gsame_colPre hpc g1 g2
    have hSv := markGarbage_searchInv hSc g1 hpv hmv hbv hclv hflv hdbv (by unfold refsL; rw [g2.chain hlc]) g2.gset
    have hufv : v.asg.unflushed = 0 := by
      have : v.asg.unflushed = c.asg.unflushed := by
        have := congrArg (fun t : Solver => t.asg.unflushed) g1; exact this
      rw [this]; exact hufc
    exact (compact_out hSv hpv hufv).pre (hmc.trans (IMono.of hmv hflv)) hSv.inv.core

theorem ROutC.sff {Φ : (Nat → Bool) → Prop} {s0 t u : Solver} (h : ROutC Φ s0 t) (hf : SFF u t) : ROutC Φ s0 u := by
  refine ⟨fun e => h.1 (by rw [← Flg.inconsistent hf.sf.flg]; exact e), ?_⟩
  rcases h.2 with hfl | ⟨Φ', hS, hc⟩
  · exact Or.inl (hf.fl hfl)
  · have hS' := hf.sf.searchInv hS
    exact Or.inr ⟨Φ', hS', hc.trans (hf.sf.imono.cont hS'.inv.core)⟩

/-- The middle part of `reduce` (`reduceFromP`, compacting or not). -/
theorem reduce_mid {Φ : (Nat → Bool) → Prop} {s s1 : Solver} (hS1 : SearchInv Φ s1)
    (hp1 : s1.propagate = s1.trailL.length) (huf1 : s1.level = 0 → s1.asg.unflushed = 0) (hm1 : IMono s s1) :
    ROutC Φ s (if (if s1.compacting then (0 : Ref) else s1.firstReducible) != INVALID_REF then
      s1.reduceFromP s1.compacting (if s1.compacting then 0 else s1.firstReducible) else s1) := by
  cases hc : s1.compacting
  · simp only [Bool.false_eq_true, ite_false]
    split
    · rename_i hne
      have := reduceFrom_spec hS1 hp1 s1.firstReducible rfl (by simpa using hne)
      exact ⟨this.1, this.2.elim Or.inl (fun ⟨a, b⟩ => Or.inr ⟨Φ, a, (hm1.trans b).cont a.inv.core⟩)⟩
    · exact ⟨hS1.incons, Or.inr ⟨Φ, hS1, hm1.cont hS1.inv.core⟩⟩
  · simp only [ite_true]
    rw [ite_eq_left (by decide)]
    exact (reduceFrom_compact_spec hS1 hp1 huf1).pre hm1 hS1.inv.core

/-- The conclusion of `ReduceOK` for the result `r` of reducing `s`. -/
def RTail (Φ : (Nat → Bool) → Prop) (s : Solver) (r : UInt32 × Solver) : Prop :=
  (r.1 = 20 → ¬ ∃ β, Φ β) ∧ (r.1 = 0 ∨ r.1 = 20) ∧
    (r.1 = 0 → Flagged r.2 ∨ ∃ Φ', SearchInv Φ' r.2 ∧ Cont Φ s Φ' r.2 ∧ r.2.inconsistent = false)

/-- The last stages of `reduce`. -/
def reduceTail (s2 : Solver) : UInt32 × Solver :=
  let s := s2.classify
  let s := if !s.inconsistent then s.updateReduceLimit else s
  let s := { s with last := { s.last with conflictsReduce := s.nConflicts } }
  (if s.inconsistent then 20 else 0, s)

theorem reduce_eq_tail (s : Solver) :
    Solver.reduceP s = reduceTail (let s1 := (INC! s reductions).computeAndSetTierLimits
      if (if s1.compacting then (0 : Ref) else s1.firstReducible) != INVALID_REF then
        s1.reduceFromP s1.compacting (if s1.compacting then 0 else s1.firstReducible) else s1) := rfl

theorem reduceTail_spec {Φ : (Nat → Bool) → Prop} {s s2 : Solver} (h2 : ROutC Φ s s2) :
    RTail Φ s (reduceTail s2) := by
  unfold reduceTail RTail
  dsimp only
  have h3 := h2.sff (classify_sff s2)
  generalize s2.classify = s3 at h3 ⊢
  have h4 : ROutC Φ s (if !s3.inconsistent then s3.updateReduceLimit else s3) := by
    split
    · exact h3.sff (updateReduceLimit_sff s3)
    · exact h3
  generalize (if !s3.inconsistent then s3.updateReduceLimit else s3) = s4 at h4 ⊢
  have h5 := h4.sff (last_sff s4)
  refine ⟨fun e => h5.1 ?_, by split <;> simp, fun e0 => ?_⟩
  · show s4.inconsistent = true
    by_cases hi : s4.inconsistent = true
    · exact hi
    · rw [ite_eq_right hi] at e; simp at e
  · have hc : s4.inconsistent = false := by
      cases hi : s4.inconsistent
      · rfl
      · rw [ite_eq_left hi] at e0; simp at e0
    rcases h5.2 with hf | ⟨Φ', a, b⟩
    · exact Or.inl hf
    · exact Or.inr ⟨Φ', a, b, hc⟩

/-- `reduce` keeps the search invariants, up to renaming when compacting. -/
theorem reduce_ok (Φ : (Nat → Bool) → Prop) : ReduceOK Φ Solver.reduceP := by
  intro s hS hp huf _
  show RTail Φ s (Solver.reduceP s)
  rw [reduce_eq_tail]
  apply reduceTail_spec
  have h1 := reduce_prefix_sff s
  generalize (INC! s reductions).computeAndSetTierLimits = s1 at h1 ⊢
  have hS1 := h1.sf.searchInv hS
  have hp1 : s1.propagate = s1.trailL.length := by
    rw [h1.sf.same.propagate, hp]; simp [trailL, h1.sf.same.asg]
  have huf1 : s1.level = 0 → s1.asg.unflushed = 0 := by
    rw [h1.sf.same.level, h1.sf.same.asg]; exact huf
  exact reduce_mid hS1 hp1 huf1 h1.sf.imono

end Solver
end LeanKissat
