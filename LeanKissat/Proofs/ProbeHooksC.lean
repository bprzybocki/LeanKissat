import LeanKissat.Proofs.ProbeSpec
import LeanKissat.Proofs.PropCert

/-!
# The certificates of backbone computation and transitive reduction

The code hooks `BBHooks` and `TRHooks` of `Search/Probe.lean` for the invariants of the proofs on
the models (`KbI`, `KtI`, `KStI` of `Proofs/ProbeSpec.lean`). The propagations of learned units
run on states with the search invariant (`learnBB_spec`, `learnedUnit_spec`), which bounds the
trail by the number of variables (`propPre_of_sinv`).
-/

namespace LeanKissat
namespace Solver

variable {Φ : (Nat → Bool) → Prop}

/-- The certificate of the end of a backbone round: the learned units are propagated from a state
  with the search invariant (the first part of `roundEnd_spec`). -/
theorem roundEnd_pre {s0 s : Solver} (hR : RStart Φ s0 s) (failed : Nat) (r : BBRound)
    (hL : BBCRes Φ s failed r) : BBEndPre failed r := by
  intro _ _
  have hS := hR.inv
  have hST := trail_nil_of_unflushed hS.inv hR.level hR.unfl
  have hSp : s.propagate = 0 := by rw [hR.prop, hST]; rfl
  obtain ⟨l1, l2, l3, l4, -⟩ := hL
  have hq : BBI Φ s (bbFlush r).1 ∧ (bbFlush r).1.asg = r.s.asg ∧ (bbFlush r).1.level = r.s.level ∧
      CandOK s (bbFlush r).2 := by
    unfold bbFlush
    split
    · exact bbFlush_spec l1 r.cands l3
    · exact ⟨l1, rfl, rfl, l3⟩
  generalize bbFlush r = q at hq
  obtain ⟨z1, cands1⟩ := q
  obtain ⟨q1, q2, q3, -⟩ := hq
  dsimp only at q1 q2 q3 ⊢
  have eT1 : z1.trailL = r.s.trailL := by unfold trailL; rw [q2]
  have hz : BBI Φ s (bbEndBt z1) ∧ (bbEndBt z1).trailL = [] ∧ (bbEndBt z1).level = 0 := by
    unfold bbEndBt
    split
    · exact ⟨q1.backtrack hS (Nat.zero_le _) 0, by rw [backboneBacktrack_trailL]; simp, rfl⟩
    · rename_i h0
      have h0' : z1.trailL = [] := by
        have : z1.asg.trail.size = 0 := by simpa using h0
        unfold trailL; exact List.eq_nil_of_length_eq_zero (by rw [U32Vec.length_view]; exact this)
      exact ⟨q1, h0', by rw [q3]; exact l4 (by rw [← eT1]; exact h0')⟩
  generalize bbEndBt z1 = z2 at hz
  obtain ⟨hz1, hz2, hz3⟩ := hz
  obtain ⟨w1, -⟩ := hz1.root hS hz2 hz3 hST hR.level hSp
  have hv2 : ∀ j, z2.asg.values.get! j = s.asg.values.get! j := fun j => by
    rw [hz1.vals, hz2]; unfold ovl; simp
  have hT2 : ∀ l, z2.IsTrue l ↔ s.IsTrue l := fun l => by unfold IsTrue; rw [hv2]
  have hF2 : ∀ l, z2.IsFalse l ↔ s.IsFalse l := fun l => by unfold IsFalse; rw [hv2]
  have hN2 : NSame s.flags s.asg z2.flags z2.asg s.vars.toNat := fun v _ => by unfold nvF asgF; rw [hz1.act, hv2]
  have hV2 : z2.vars = s.vars := hz1.vars
  have hLU : LUnits Φ z2 r.units failed r.failed := by
    refine ⟨fun j hj1 hj2 => ?_, fun j k hj1 hj2 hk1 hk2 hjk => ?_⟩
    · have hjs : j < r.units.size := by rw [← l2.cnt]; exact hj2
      rw [getElem!_pos r.units j hjs]
      have hm : r.units[j] ∈ z1.trailL := by rw [eT1]; exact l2.cur j hjs hj1
      refine ⟨l2.imp _ (Array.getElem_mem_toList hjs), by unfold ValidLit; rw [hV2]; exact q1.valid _ hm, ?_, ?_⟩
      · rw [hT2, hF2]; exact q1.unas _ hm
      · rw [hN2 _ (q1.valid _ hm)]; exact q1.nv _ hm
    · have hjs : j < r.units.size := by rw [← l2.cnt]; exact hj2
      have hks : k < r.units.size := by rw [← l2.cnt]; exact hk2
      rw [getElem!_pos r.units j hjs, getElem!_pos r.units k hks]
      exact l2.nd j k hjs hks hj1 hk1 hjk
  obtain ⟨b1, -⟩ := learnBB_spec r.units r.failed z2 failed w1 hz3 hLU
  exact propPre_of_sinv b1.inv b1.invS

/-- The result of the candidate loop of a backbone round (as in `bbHooks.round`). -/
theorem bbCand_res {s : Solver} {c : Array Lit} {f : Nat} {u : Array Lit} (tl : UInt64) (hb : BinOK s)
    (hcp : BBCandPre c s) {s0 : Solver} (hR : RStart Φ s0 s) (hC : CandOK s c)
    (hu : ∀ x ∈ u.toList, Implied Φ [x]) (hf : f = u.size) (hl : LcwOK s) :
    BBCRes Φ s f (backboneCandLoop c tl 0 #[] f u s hb hcp) := by
  have hS := hR.inv
  have hST := trail_nil_of_unflushed hS.inv hR.level hR.unfl
  have hSp : s.propagate = 0 := by rw [hR.prop, hST]; rfl
  exact bbCandLoop_spec ⟨hS, hR.level, hST, hSp, hl⟩ c hC tl f (c.size + 1) 0 #[] f u s hb hcp
    (by omega) (BBH.init hST hSp hS.clean hS.anaEmpty) (fun _ h => by simp at h)
    ⟨hu, hf, by omega, fun k hk hk0 => by omega, fun j k hj hk hj0 _ _ => by omega⟩ (fun _ => hR.level)

theorem bbHooksC : BBHooks KbI where
  bin := fun ⟨_, _, hR, _⟩ => hR.inv.binOK
  ana := kbI_ana
  endPre := by
    intro s c f u tl hb hk
    obtain ⟨Φ, s0, hR, hC, hu, hf, hl⟩ := id hk
    exact roundEnd_pre hR f _ (bbCand_res tl hb _ hR hC hu hf hl)
  round := by
    intro s c f u tl hb hk hs hi
    rw [backboneRoundEnd_eqG] at hs ⊢
    exact bbHooks.round s c f u tl hb hk hs hi
  failed := by
    intro s c f u tl hb hk hs hi _
    rw [backboneRoundEnd_eqG] at hs ⊢
    obtain ⟨Φ, s0, hR, hC, hu, hf, hl⟩ := id hk
    obtain ⟨-, e2⟩ := roundEnd_spec hR f _ (bbCand_res tl hb _ hR hC hu hf hl)
    obtain ⟨t1, -, -, -, t5⟩ := e2 hs
    obtain ⟨-, k2, k3, k4, k5⟩ := t5 hi
    have := (learnedUnit_spec t1.inv k3 k4 k5 k2).1
    exact propPre_of_sinv this.inv this.invS

/-- The certificate of `transitive_reduce`: a failed literal is learned on a state with the
  search invariant (the first part of `transitiveReduce_spec`). -/
theorem trPre_of {s0 s : Solver} (hR : RStart Φ s0 s) (hb : BinOK s) {src : Lit}
    (hvs : s.ValidLit src) (hus : ¬ s.IsTrue src ∧ ¬ s.IsFalse src) (hnv : nvF s.flags s.asg (IDX src).toNat = false)
    (limit : UInt64) : TRPre s src limit hb := by
  intro hfl'
  have hF := transitiveReduceTicks_sfr s src
  have hRS : RStart Φ s0 (s.transitiveReduceTicks src) := hR.of_sfr hF
  have hb0 : TBinOK src (s.transitiveReduceTicks src) :=
    (BinOK.of_frame (t := s.transitiveReduceTicks src) hb ⟨rfl, rfl, rfl⟩).tbin src
  unfold trLoop at hfl' ⊢
  obtain ⟨S, hSd⟩ : ∃ S, s.transitiveReduceTicks src = S := ⟨_, rfl⟩
  rw [hSd] at hF hRS hb0
  have hS := hRS.inv
  have hW := hS.inv.ws
  have hST := trail_nil_of_unflushed hS.inv hRS.level hRS.unfl
  have hSp : S.propagate = 0 := by rw [hRS.prop, hST]; rfl
  have hvS : S.ValidLit src := by unfold ValidLit at *; rw [hF.same.vars]; exact hvs
  have husS : ¬ S.IsTrue src ∧ ¬ S.IsFalse src := by unfold IsTrue IsFalse at *; rw [hF.same.asg]; exact hus
  have hNs : NSame s.flags s.asg S.flags S.asg s.vars.toNat := fun v _ => by unfold nvF asgF; rw [hF.act, hF.same.asg]
  obtain ⟨pi', Del, hL, hred, hfail⟩ := tSrcLoop_spec hS hRS.level hvS husS limit ((S.watchesOf src).size + 1) 0 0 []
    S hb0 (by omega) (TL.init hS hST hSp hRS.level src) rfl
  subst hSd
  generalize transitiveSrcLoop src limit _ 0 0 _ _ = r at hL hred hfail hfl' ⊢
  clear hb0
  generalize s.transitiveReduceTicks src = S at hF hRS hS hW hST hSp hvS husS hNs hL hred hfail
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := tCompact_entries hW hL hvS r.reduced hred
  unfold trDrop
  generalize (if (r.reduced != 0) = true then r.s.modifyWatches src dropIllegalWatches else r.s) = f
    at c1 c2 c3 c4 c5 c6 c7 c8 ⊢
  have hfc : ∀ l y, y ≠ ILLEGAL_LIT → (f.entries l).count (.bin y) = (r.s.entries l).count (.bin y) := by
    intro l y hy; rw [c8]; split
    · rename_i hl; subst hl; exact List.count_filter (by simpa using hy)
    · rfl
  have hfi : ∀ l, (f.entries l).count (.bin ILLEGAL_LIT) = 0 := by
    intro l; rw [c8]; split
    · exact List.count_eq_zero.mpr (fun h => by simp at h)
    · rename_i hl; exact hL.ill l hl
  obtain ⟨hSf, -⟩ := tFinal_spec (Del := Del) (src := src) hS hST hSp hRS.level (by rw [c1]; exact hL.strip)
    (fun j => by rw [c2]; exact hL.vals j) (by rw [c2]; exact hL.vsize) (by unfold trailL; rw [c2]; exact hL.trail)
    (by rw [c3]; exact hL.level) (by rw [c4]; exact hL.prop) (by rw [c5]; exact hL.act) (by rw [c5]; exact hL.fx)
    (by rw [c6]; exact hL.wsize) c7
    (fun l => by
      rw [← hL.large l, c8]; split
      · rename_i hl; subst hl
        rw [List.filter_filter]; congr 1; funext e; cases e <;> simp [isBinE]
      · rfl)
    (fun l y hy => by rw [hfc l y hy]; exact hL.cnt l y hy) hfi
    (fun τ hneg hτ hroot => hL.sem τ hneg (fun a b hab hb => hτ a b (by
      apply List.count_pos_iff.mp; rw [hfc a b hb]; exact List.count_pos_iff.mpr hab)) hroot)
  have hfv : f.vars = s.vars := by
    have := congrArg Solver.vars c1; have h2 := congrArg Solver.vars hL.strip
    rw [← hF.same.vars]; exact this.trans h2
  have hfT : ∀ l, f.IsTrue l ↔ S.IsTrue l := fun l => by unfold IsTrue; rw [c2, hL.vals]
  have hfF : ∀ l, f.IsFalse l ↔ S.IsFalse l := fun l => by unfold IsFalse; rw [c2, hL.vals]
  have hNf : NSame S.flags S.asg f.flags f.asg S.vars.toNat := fun v _ => by
    unfold nvF asgF; rw [c5, hL.act, c2, hL.vals]
  have hNsf : NSame s.flags s.asg f.flags f.asg s.vars.toNat := fun v hv => by
    rw [hNf v (by rw [hF.same.vars]; exact hv), hNs v hv]
  have himp := hfail hfl'
  have hvf : f.ValidLit src := by unfold ValidLit; rw [hfv]; exact hvs
  have huf : ¬ f.IsTrue src ∧ ¬ f.IsFalse src := ⟨fun e => husS.1 ((hfT src).mp e), fun e => husS.2 ((hfF src).mp e)⟩
  have hnvf : nvF f.flags f.asg (IDX src).toNat = false := by rw [hNsf _ hvs]; exact hnv
  obtain ⟨u1, -⟩ := learnedUnit_spec hSf hvf huf hnvf himp
  exact propPre_of_sinv u1.inv u1.invS

theorem trHooksC : TRHooks KtI KStI where
  flag := trHooks.flag
  start := trHooks.start
  bin := trHooks.bin
  pre := by
    intro idx sign s limit hb ⟨Φ, s0, hR, hi, hn⟩ hs hv
    have hsm := hR.inv.inv.ws.varsBound
    have hidx : IDX (2 * idx + UInt32.ofNat sign) = idx := IDX_sign idx sign hs (by omega)
    have hval : s.ValidLit (2 * idx + UInt32.ofNat sign) := by unfold ValidLit; rw [hidx]; exact hi
    exact trPre_of hR hb hval (unas_of_value hv) (by rw [hidx]; exact hn) limit
  step := by
    intro idx sign s limit hb hk hs hv hinc
    rw [transitiveReduce_eqG] at hinc ⊢
    exact trHooks.step idx sign s limit hb hk hs hv hinc
  back := trHooks.back

theorem probe_bbKeepC (t : Solver) (hb : BBPre KbI t) (ht : JI t) : JI (bbStep bbHooksC t hb) := by
  rw [bbStep_eqG bbHooksC bbHooks]; exact probe_bbKeep t hb ht

theorem probe_bbSC {Ks Kr Ke : Solver → Prop} (hk : SubstHooks Ks Kr Ke) (t : Solver) (ht : JI t)
    (h : t.outOfResources = false → Ks t) : BBPre KbI (substStep hk false t h) := by
  rw [substStep_eqG]; exact probe_bbS t ht

theorem probe_bbTC {Ks Kr Ke : Solver → Prop} (hk : SubstHooks Ks Kr Ke) (t : Solver) (ht : JI t)
    (h : t.outOfResources = false → Ks t)
    (hc : (substStep hk false t h).outOfResources = false → (substStep hk false t h).inconsistent = false →
      KtI (substStep hk false t h).prioritizeBinaries) :
    BBPre KbI (trStep trHooksC (substStep hk false t h) hc) := by
  revert hc
  rw [substStep_eqG]
  intro hc
  rw [trStep_eqG trHooksC trHooks]
  exact probe_bbT t ht hc

theorem probe_trKeepC (t : Solver) (ht : JI t) : JI (trStep trHooksC t (probe_tr t ht)) := by
  rw [trStep_eqG trHooksC trHooks]; exact probe_trKeep t ht

end Solver
end LeanKissat
