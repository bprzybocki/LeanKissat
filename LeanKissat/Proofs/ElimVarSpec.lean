import LeanKissat.Proofs.ElimCov
import LeanKissat.Proofs.ElimG

/-!
# `eliminate_variable` keeps the invariant of dense mode and the coverage

`eliminateVariable_spec`: either the state becomes inconsistent (and the formula is refuted), or the
invariant of dense mode holds again, and the coverage of the start state carries over unless the
arena was exhausted.
-/

namespace LeanKissat
namespace Solver

section VarSpec
variable {Φ : (Nat → Bool) → Prop}

/-! ### Clearing the `eliminate` flag -/

theorem actF_set_and (f : U32Vec) (i : Nat) (b : UInt32) (hb : b &&& VarFlags.active = 0) :
    actF (f.set! i (f.get! i &&& ~~~b)) = actF f := by
  funext v
  unfold actF
  rw [U32Vec.get!_set!]
  split
  · rename_i h; rw [h.1]
    generalize f.get! v = w
    have e : (w &&& ~~~b) &&& VarFlags.active = w &&& VarFlags.active := by
      revert hb; unfold VarFlags.active; intro hb; bv_k
    rw [e]
  · rfl

theorem fxS_set_and (f : U32Vec) (i : Nat) (b : UInt32) (hb : b &&& (VarFlags.fixed ||| VarFlags.eliminated) = 0) :
    fxS (f.set! i (f.get! i &&& ~~~b)) = fxS f := by
  unfold fxS fxK fixF elimF
  simp only [U32Vec.size_set!, Prod.mk.injEq, and_true]
  funext v
  rw [U32Vec.get!_set!]
  split
  · rename_i h; rw [h.1]
    generalize f.get! v = w
    revert hb; simp only [VarFlags.fixed, VarFlags.eliminated]; intro hb
    have e1 : (w &&& ~~~b) &&& 128 = w &&& 128 := by bv_k
    have e2 : (w &&& ~~~b) &&& 16 = w &&& 16 := by bv_k
    rw [e1, e2]
  · rfl

theorem DI.clearEliminate {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t)
    (idx : UInt32) : DI Φ S P conn (t.setVarFlag idx VarFlags.eliminate false) := by
  have e : t.setVarFlag idx VarFlags.eliminate false =
      { t with flags := t.flags.set! idx.toNat (t.flags.get! idx.toNat &&& ~~~VarFlags.eliminate), stats := t.stats } := rfl
  rw [e]
  exact h.flagsStats _ _ (actF_set_and _ _ _ (by decide)) (fxS_set_and _ _ _ (by decide))


/-! ### The fields kept by flushing the units -/

/-- The fields not changed by the propagation and the flush of the units. -/
def FKey (s : Solver) := (s.exportMap, s.importLit, s.importBits, s.options, s.marks, s.outOfResources,
  s.vars, s.extend)

theorem fkey_of_ebkey {s t : Solver} (h : EBKey t = EBKey s) : FKey t = FKey s := by
  simp only [EBKey, Prod.mk.injEq] at h
  obtain ⟨a1, a2, a3, a4, -, a6, a7, -, -, a10, -, -, -, a14⟩ := h
  unfold FKey; rw [a1, a2, a3, a4, a6, a7, a10, a14]

theorem assign_fkey (s : Solver) (p : Bool) (k : UInt32) (b : Bool) (u : Lit) (r : UInt32) :
    FKey (s.assign p k b u r) = FKey s := by
  have hana := assign_anaSide s p k b u r
  simp only [anaSide, Prod.mk.injEq] at hana
  obtain ⟨-, -, -, -, -, -, -, h8, -, -, -, -, h13, -, -, h16, h17, h18, h19, h20, -, -, -, -⟩ := hana
  have hmf : (s.markFixedLiteral u).marks = s.marks := by
    have e := markFixed_aww s u s.arena s.watches s.watching s.propagate s.marks
    have := congrArg Solver.marks e
    exact this
  have hm : (s.assign p k b u r).marks = s.marks := by
    unfold assign
    split
    · exact hmf
    · rfl
  unfold FKey; rw [h8, h13, h16, h17, h18, h19, h20, hm]

theorem mcg_fkey (t : Solver) (r : Ref) : FKey (t.markClauseAsGarbage r) = FKey t := by
  have hsh := markClauseAsGarbage_shape t r
  generalize t.markClauseAsGarbage r = M at hsh ⊢
  rw [hsh]; rfl

theorem dwl_fkey (n : Lit) (ws : WVec) (j : Nat) (t : Solver) : FKey (denseWatchLoop n ws j t).2 = FKey t := by
  fun_induction denseWatchLoop n ws j t
  all_goals first | rfl | skip
  all_goals rename_i ih
  · exact ih
  · exact ih
  · rw [ih]; unfold fastBinaryAssign; split <;> exact assign_fkey _ _ _ _ _ _
  · exact ih
  · rw [ih, mcg_fkey]
  · rw [ih]; exact assign_fkey _ _ _ _ _ _
  · exact ih

theorem dpl_fkey (bound : Nat) (t : Solver) (i : Nat) : FKey (densePropagateLoopG bound t i).2.1 = FKey t := by
  fun_induction densePropagateLoopG bound t i
  · rename_i t _ _ lit res t' he _
    have := dwl_fkey (NOT lit) (t.watchesOf (NOT lit)) 0 t
    unfold densePropagateLiteral at he; rw [he] at this; exact this
  · rename_i t _ _ lit res t' he _ ih
    rw [ih]
    have := dwl_fkey (NOT lit) (t.watchesOf (NOT lit)) 0 t
    unfold densePropagateLiteral at he; rw [he] at this; exact this
  · rfl

theorem densePropagate_fkey (t : Solver) : FKey t.densePropagateG.2 = FKey t := by
  unfold densePropagateG
  dsimp only
  have := dpl_fkey t.vars.toNat t t.propagate
  generalize densePropagateLoopG t.vars.toNat t t.propagate = r at this ⊢
  obtain ⟨res, t1, i⟩ := r
  split
  · exact this
  · exact this

theorem fuw_fkey (unit : Lit) (ws : WVec) (p : Nat) (out : Array UInt32) (s : Solver) :
    FKey (flushUnitWatches unit ws p out s).2 = FKey s := by
  fun_induction flushUnitWatches unit ws p out s
  · rename_i t _ _ _ _ t' ih
    rw [ih]
    show FKey (if _ then _ else t) = FKey t
    split
    · obtain ⟨hp, e⟩ := updateAfterRemovingVariable_sched t _; rw [e]; rfl
    · rfl
  · rename_i t _ _ _ _ t' ih
    rw [ih]
    show FKey (if _ then t.eliminateClause _ unit else t) = FKey t
    split
    · exact fkey_of_ebkey (eliminateClause_key t _ unit)
    · rfl
  · rfl


theorem ful_fkey (e : Nat) (i : Nat) (t : Solver) : FKey (flushUnitsLoop e i t) = FKey t := by
  fun_induction flushUnitsLoop e i t
  · rename_i i t hi u ws hz ih; exact ih
  · rename_i i t hi u ws hz out t1 hfu t2 ih
    rw [ih]
    have h1 := fuw_fkey u ws 0 #[] t
    rw [hfu] at h1
    show FKey (if out.size == ws.size then t1 else t1.modifyWatches u (fun _ => ⟨out⟩)) = _
    split
    · exact h1
    · exact h1
  · rfl

theorem flush_fkey (W : Solver) : FKey W.flushUnitsWhileConnectedG = FKey W := by
  unfold flushUnitsWhileConnectedG
  dsimp only
  split
  · rfl
  · have h1 := densePropagate_fkey W
    generalize W.densePropagateG = r at h1 ⊢
    obtain ⟨res, t⟩ := r
    cases res
    · exact h1
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      rw [ful_fkey]; exact h1


/-! ### The state after the loop over the pivot -/

theorem weakenL_facts {S : Solver → Prop} {P : Nat} {s : Solver} (h : DI Φ S P true s) {L : Lit}
    (hvL : s.ValidLit L) :
    EBKey ((weakenLoop L false (s.watchesOf L) 0 s).modifyWatches L (fun _ => WVec.empty)) = EBKey s ∧
    GSet s.arena ((weakenLoop L false (s.watchesOf L) 0 s).modifyWatches L (fun _ => WVec.empty)).arena ∧
    ((weakenLoop L false (s.watchesOf L) 0 s).modifyWatches L (fun _ => WVec.empty)).watchesOf (NOT L) =
      s.watchesOf (NOT L) ∧
    (∀ r, s.LiveRef r → L ∉ s.clauseL r →
      ((weakenLoop L false (s.watchesOf L) 0 s).modifyWatches L (fun _ => WVec.empty)).LiveRef r) := by
  have hlay := h.lay
  have hl : L.toNat < s.watches.size := h.watchesSize' hvL
  have hLN : NOT L ≠ L := NOT_ne' L
  have D0 := (h.forget.recov (S' := fun _ => True) (CovP.of trivial)).vs_start hl
  obtain ⟨-, F1, -⟩ := weakLoop_spec _ 0 s rfl D0 rfl hl
  have hk := weakLoop_key L (s.watchesOf L) _ 0 s rfl
  generalize weakenLoop L false (s.watchesOf L) 0 s = s1 at F1 hk
  have hl1 : L.toNat < s1.watches.size := by rw [F1.wsize]; exact hl
  refine ⟨hk, F1.gset, ?_, fun r hr hnl => ?_⟩
  · show (VS s1 L #[]).watchesOf (NOT L) = _
    rw [VS_watchesOf _ hl1, ite_eq_right hLN, F1.wn]
  · have hr1 : r ∈ s1.refsL := by have := F1.gset.chain hlay; unfold refsL at hr ⊢; rw [this]; exact hr.1
    refine ⟨hr1, ?_⟩
    show s1.arena.garbage r = false
    cases e : s1.arena.garbage r
    · rfl
    · exact absurd (F1.gx r hr.1 e hr.2) hnl


/-! ### The state after `eliminate_variable` -/

theorem markElim_setE (X : Solver) (E : Array Extension) (x : UInt32) :
    (setE X E).markEliminatedVariable x = setE (X.markEliminatedVariable x) E := by
  rw [markElim_eq, markElim_eq]
  have h1 : meF (setE X E) x = setE (meF X x) E := by
    unfold meF deactivateVariable setE; simp only [setVarFlag]; split <;> rfl
  rw [h1]
  rfl

theorem ev_final_eq (s3 : Solver) (L : Lit) (x : UInt32) (h : s3.inconsistent = false) :
    (INC! (if !s3.inconsistent then s3.weakenClausesG L else s3) eliminated).markEliminatedVariable x =
      setE ((INC! (s3.weakenPF L).flushUnitsWhileConnectedG eliminated).markEliminatedVariable x)
        ⟨s3.extend.toList ++ s3.weakenPushes L⟩ := by
  rw [h]
  simp only [Bool.not_false, ite_true]
  rw [weakenClauses_eq, ← markElim_setE]
  rfl


/-! ### Removing the clauses of the pivot and marking it eliminated -/

/-- After `weaken_clauses` the clauses of the pivot are gone: its watch lists are empty. -/
theorem noX_of_empty {S : Solver → Prop} {P : Nat} {t : Solver} (D : DI Φ S P true t) {L : Lit}
    (h1 : (t.watchesOf L).data.toList = []) (h2 : (t.watchesOf (NOT L)).data.toList = []) :
    (∀ r, t.LiveRef r → t.arena.redundant r = false → ∀ y ∈ t.clauseL r, IDX y ≠ IDX L) ∧
    (∀ a b, DBin t a b → IDX a ≠ IDX L ∧ IDX b ≠ IDX L) := by
  have he : ∀ l, IDX l = IDX L → (t.watchesOf l).data.toList = [] := fun l hl => by
    rcases (IDX_eq_iff l L).mp hl with rfl | rfl
    · exact h1
    · exact h2
  refine ⟨fun r hr hred y hy e => ?_, fun a b hab => ⟨fun e => ?_, fun e => ?_⟩⟩
  · have := D.conn rfl r hr hred y hy; rw [he y e] at this; simp at this
  · obtain ⟨w, hw, -, -⟩ := hab; rw [he a e] at hw; simp at hw
  · obtain ⟨w, hw, -, -⟩ := (D.dbin hab).1; rw [he b e] at hw; simp at hw


theorem asgF_of_vals {s t : Solver} {x : UInt32} (hx : x.toNat < 2 ^ 31)
    (h : t.asg.values.get! (LIT x).toNat = s.asg.values.get! (LIT x).toNat) : asgF t.asg x.toNat = asgF s.asg x.toNat := by
  unfold asgF; rw [LIT_toNat' x hx] at h; rw [h]

/-- The weakening, the flush of the units and the marking of the pivot keep the invariant of dense
  mode (without coverage). -/
theorem ev_weakDI {s3 : Solver} (D3 : DI Φ (fun _ => True) s3.propagate true s3) {L : Lit} (hvL : s3.ValidLit L)
    (hun3 : asgF s3.asg (IDX L).toNat = false) (hnv3 : nvF s3.flags s3.asg (IDX L).toNat = false) :
    ((s3.weakenPF L).flushUnitsWhileConnectedG.inconsistent = true → ¬ ∃ β, Φ β) ∧
    ((s3.weakenPF L).flushUnitsWhileConnectedG.inconsistent = false →
      DI Φ (fun _ => True) (s3.weakenPF L).flushUnitsWhileConnectedG.propagate true
        ((INC! (s3.weakenPF L).flushUnitsWhileConnectedG eliminated).markEliminatedVariable (IDX L)) ∧
      DI Φ (TRel (bv (s3.weakenPF L))) (s3.weakenPF L).flushUnitsWhileConnectedG.propagate true
        (s3.weakenPF L).flushUnitsWhileConnectedG ∧
      asgF (s3.weakenPF L).flushUnitsWhileConnectedG.asg (IDX L).toNat = false ∧
      (∀ v, nvF s3.flags s3.asg v = false →
        nvF (s3.weakenPF L).flushUnitsWhileConnectedG.flags (s3.weakenPF L).flushUnitsWhileConnectedG.asg v = false)) := by
  obtain ⟨DW, kW, gW, aW, xW, eL, eN, gsrc, dbk, hN2⟩ := weakenPF_spec D3 hvL
  generalize hW : s3.weakenPF L = W at DW kW gW aW xW eL eN gsrc dbk
  have hv30 : s3.vars.toNat < 2 ^ 30 := D3.shd.inv.ws.varsBound
  have hx31 : (IDX L).toNat < 2 ^ 31 := by have := hvL; unfold ValidLit at this; omega
  simp only [EBKey, Prod.mk.injEq] at kW
  obtain ⟨-, -, -, -, kasg, kvars, -, kprop, -, -, -, -, -, -⟩ := kW
  have hnvW : ∀ v, nvF W.flags W.asg v = nvF s3.flags s3.asg v := fun v => by unfold nvF asgF; rw [aW, kasg]
  have DW' : DI Φ (TRel (bv W)) W.propagate true W := by
    have := DW.recov (S' := TRel (bv W)) (CovP.of (TRel.refl _)); rw [← kprop] at this; exact this
  obtain ⟨FL, FU⟩ := flushUnits_spec DW'
  obtain ⟨hxc, hxb⟩ := noX_of_empty DW eL eN
  have hcW : W.Core := DW.core
  have hunW : ∀ l, IDX l = IDX L → ¬ W.IsTrue l := by
    intro l hl ht
    have hf : W.IsFalse (NOT l) := (hcW.valCons l).1.mp ht
    have := asgF_of_false hcW hf
    rw [IDX_NOT, hl, kasg, hun3] at this; simp at this
  obtain ⟨nx1, nx2, nx3, nx4⟩ := flush_noX DW hxc (fun a b h => (hxb a b h).2) hunW
  generalize hF : W.flushUnitsWhileConnectedG = F at FL FU nx1 nx2 nx3 nx4
  refine ⟨FU, fun hFc => ?_⟩
  obtain ⟨⟨P', DF, -⟩, hprop, -⟩ := FL hFc
  have hP' : P' = F.propagate := DF.pconn rfl
  rw [hP'] at DF
  have hFk := flush_fkey W
  rw [hF] at hFk
  simp only [FKey, Prod.mk.injEq] at hFk
  obtain ⟨-, -, -, -, -, -, fvars, -⟩ := hFk
  have eLF : (F.watchesOf L).data.toList = [] := by rw [nx2 L rfl]; exact eL
  have eNF : (F.watchesOf (NOT L)).data.toList = [] := by rw [nx2 (NOT L) (IDX_NOT L)]; exact eN
  obtain ⟨hxcF, hxbF⟩ := noX_of_empty DF eLF eNF
  have hunF : asgF F.asg (IDX L).toNat = false := by
    rw [asgF_of_vals hx31 (nx1 (LIT (IDX L)) (IDX_LIT' _ hx31)), kasg]; exact hun3
  have hnvF : nvF F.flags F.asg (IDX L).toNat = false := nx3 _ (by rw [hnvW]; exact hnv3)
  have hactF : actF F.flags (IDX L).toNat = true := by
    unfold nvF at hnvF; rw [hunF] at hnvF; simpa using hnvF
  have DI1 := DF.stats (F.stats.add Counters.idx_eliminated 1)
  have hinc : (INC! F eliminated) = { F with stats := F.stats.add Counters.idx_eliminated 1 } := rfl
  rw [← hinc] at DI1
  have hxF : (IDX L).toNat < (INC! F eliminated).vars.toNat := by
    show (IDX L).toNat < F.vars.toNat; rw [fvars, kvars]; exact hvL
  have DM := DI1.markElim hxF hactF hunF (fun a b h => hxbF a b h) hxcF
  refine ⟨DM, DF, hunF, fun v hv => nx3 v (by rw [hnvW]; exact hv)⟩


/-! ### The pushed clauses -/

theorem occ_refs {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (D : DI Φ S P conn t) {l : Lit}
    (hl : t.ValidLit l) : ∀ k (hk : k < (t.watchesOf l).size), watchIsBinary (t.watchesOf l)[k] = false →
      watchRef (t.watchesOf l)[k] ∈ t.refsL := fun _ hk hb =>
  (D.occ l (validLit_lt hl) _ (wvec_mem hk) hb).1

/-- The clauses of the pivot pushed by `weaken_clauses`. -/
theorem cs_facts {S : Solver → Prop} {P : Nat} {s3 : Solver} (D3 : DI Φ S P true s3) {L : Lit} (hvL : s3.ValidLit L) :
    ∀ C ∈ wcs L (s3.watchesOf L) 0 s3, ∃ w0 ∈ (s3.watchesOf L).data.toList, wlive s3 w0 ∧ C = ecl s3 L w0 := by
  intro C hC
  obtain ⟨q, hq, -, hl, he⟩ := wcs_mem D3.lay (occ_refs D3 hvL) _ 0 s3 rfl rfl (GSet.refl' _) C hC
  exact ⟨_, wvec_mem hq, hl, he⟩

/-- The clauses of the negation of the pivot (computed after the loop over the pivot). -/
theorem ds_facts {S : Solver → Prop} {P : Nat} {s3 : Solver} (D3 : DI Φ S P true s3) {L : Lit} (hvL : s3.ValidLit L) :
    let s2 := (weakenLoop L false (s3.watchesOf L) 0 s3).modifyWatches L (fun _ => WVec.empty)
    ∀ D ∈ wcs (NOT L) (s2.watchesOf (NOT L)) 0 s2,
      ∃ w1 ∈ (s3.watchesOf (NOT L)).data.toList, wlive s3 w1 ∧ D = ecl s3 (NOT L) w1 := by
  intro s2 D hD
  obtain ⟨k2, g2, n2, l2⟩ := weakenL_facts D3 hvL
  have hlay := D3.lay
  have hvN : s3.ValidLit (NOT L) := by unfold ValidLit at *; rw [IDX_NOT]; exact hvL
  have hlay2 : s2.arena.Layout := g2.layout hlay
  have hch : s2.refsL = s3.refsL := g2.chain hlay
  have hocc2 : ∀ k (hk : k < (s2.watchesOf (NOT L)).size), watchIsBinary (s2.watchesOf (NOT L))[k] = false →
      watchRef (s2.watchesOf (NOT L))[k] ∈ s2.refsL := by
    rw [n2, hch]; exact occ_refs D3 hvN
  obtain ⟨q, hq, -, hl, he⟩ := wcs_mem hlay2 hocc2 _ 0 s2 rfl rfl (GSet.refl' _) D hD
  generalize hw : (s2.watchesOf (NOT L))[q] = w at hl he
  have hwm : w ∈ (s3.watchesOf (NOT L)).data.toList := by rw [← n2, ← hw]; exact wvec_mem hq
  have hwr : watchIsBinary w = false → watchRef w ∈ s3.refsL := fun hb => by
    rw [← hch, ← hw]; exact hocc2 q hq (by rw [hw]; exact hb)
  refine ⟨w, hwm, ?_, ?_⟩
  · rcases hl with h | h
    · exact Or.inl h
    · have hr : watchRef w ∈ s3.refsL := by rw [← hch]; exact h.1
      exact Or.inr ⟨hr, garbage_back g2 hr h.2⟩
  · rw [he]
    exact ecl_congr k2 g2 hlay _ _ hwr


theorem wfacts {S : Solver → Prop} {P : Nat} {s3 : Solver} (D3 : DI Φ S P true s3) {L : Lit} (hvL : s3.ValidLit L)
    (l : Lit) (hl : l = L ∨ l = NOT L) (w : UInt32) (hw : w ∈ (s3.watchesOf l).data.toList) (hlw : wlive s3 w) :
    (watchIsBinary w = true → watchLit w ≠ l) ∧ l ∈ wcl s3 l w ∧
      ∀ y ∈ wcl s3 l w, s3.ValidLit y ∧ nvF s3.flags s3.asg (IDX y).toNat = false ∧ (y ≠ l → IDX y ≠ IDX l) := by
  have hvl : s3.ValidLit l := by
    rcases hl with rfl | rfl
    · exact hvL
    · unfold ValidLit at *; rw [IDX_NOT]; exact hvL
  obtain ⟨h1, h2⟩ := D3.wclFacts (validLit_lt hvl) hw hlw
  refine ⟨fun hb e => ?_, h1, h2⟩
  have hD : DBin s3 l (watchLit w) := ⟨w, hw, hb, rfl⟩
  exact (D3.dbin hD).2.2.2.1 e.symm

/-- The entries pushed by `weaken_clauses`: the witnesses `±w` and literals of the removed clauses. -/
theorem pushes_cases {S : Solver → Prop} {P : Nat} {s3 : Solver} (D3 : DI Φ S P true s3) {L : Lit}
    (hvL : s3.ValidLit L) : ∀ e ∈ s3.weakenPushes L,
      e = ⟨true, s3.exportLiteral L⟩ ∨ e = ⟨true, s3.exportLiteral (NOT L)⟩ ∨
      ∃ y, e = ⟨false, s3.exportLiteral y⟩ ∧ s3.ValidLit y ∧ nvF s3.flags s3.asg (IDX y).toNat = false ∧
        IDX y ≠ IDX L := by
  intro e he
  obtain ⟨k2, -, -, -⟩ := weakenL_facts D3 hvL
  have hx2 : ∀ l, ((weakenLoop L false (s3.watchesOf L) 0 s3).modifyWatches L (fun _ => WVec.empty)).exportLiteral l =
      s3.exportLiteral l := fun l => by
    unfold exportLiteral; rw [show ((weakenLoop L false (s3.watchesOf L) 0 s3).modifyWatches L (fun _ => WVec.empty)).exportMap =
      s3.exportMap from congrArg (·.2.1) k2]
  have hblk : ∀ (l : Lit), (l = L ∨ l = NOT L) → ∀ C, (∃ w0 ∈ (s3.watchesOf l).data.toList, wlive s3 w0 ∧ C = ecl s3 l w0) →
      ∀ e ∈ eblock (s3.exportLiteral l) C, e = ⟨true, s3.exportLiteral l⟩ ∨
        ∃ y, e = ⟨false, s3.exportLiteral y⟩ ∧ s3.ValidLit y ∧ nvF s3.flags s3.asg (IDX y).toNat = false ∧
          IDX y ≠ IDX L := by
    intro l hl C ⟨w0, hw0, hlw, hC⟩ e he
    unfold eblock at he
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl rfl
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp he
      rw [hC] at hz
      obtain ⟨hb, -, hf⟩ := wfacts D3 hvL l hl w0 hw0 hlw
      obtain ⟨y, hy, hne, rfl⟩ := ecl_mem_inv hb hz
      obtain ⟨f1, f2, f3⟩ := hf y hy
      refine Or.inr ⟨y, rfl, f1, f2, ?_⟩
      rcases hl with rfl | rfl
      · exact f3 hne
      · have := f3 hne; rwa [IDX_NOT] at this
  unfold weakenPushes at he
  simp only [List.mem_append] at he
  rcases he with (he | he) | he
  · obtain ⟨C, hC, heC⟩ := List.mem_flatten.mp he
    obtain ⟨C', hC', rfl⟩ := List.mem_map.mp hC
    rcases hblk L (Or.inl rfl) C' (cs_facts D3 hvL C' hC') e heC with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · split at he
    · obtain ⟨C, hC, heC⟩ := List.mem_flatten.mp he
      obtain ⟨C', hC', rfl⟩ := List.mem_map.mp hC
      rw [hx2] at heC
      rcases hblk (NOT L) (Or.inr rfl) C' (ds_facts D3 hvL C' hC') e heC with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · simp at he
  · split at he
    · simp only [List.mem_singleton] at he
      rw [hx2] at he
      exact Or.inr (Or.inl he)
    · simp at he


theorem ev_keys {S : Solver → Prop} {P : Nat} {s3 : Solver} (D3 : DI Φ S P true s3) {L : Lit} (hvL : s3.ValidLit L) :
    FKey (s3.weakenPF L).flushUnitsWhileConnectedG = FKey s3 := by
  rw [flush_fkey]
  obtain ⟨-, kW, -⟩ := weakenPF_spec D3 hvL
  exact fkey_of_ebkey kW

theorem markElim_nv (t : Solver) (x : UInt32) (v : Nat) (hv : v ≠ x.toNat) :
    nvF (t.markEliminatedVariable x).flags (t.markEliminatedVariable x).asg v = nvF t.flags t.asg v := by
  have hfl : (t.markEliminatedVariable x).flags = (meF t x).flags := by rw [markElim_eq]
  unfold nvF asgF; rw [hfl, markElim_asg_values, (meF_ne t x v hv).1]

/-- The entries pushed by `weaken_clauses` are valid once the pivot is eliminated. -/
theorem ev_pushOK {s3 : Solver} (D3 : DI Φ (fun _ => True) s3.propagate true s3) {L : Lit} (hvL : s3.ValidLit L)
    (hun3 : asgF s3.asg (IDX L).toNat = false) (hnv3 : nvF s3.flags s3.asg (IDX L).toNat = false)
    (hF : (s3.weakenPF L).flushUnitsWhileConnectedG.inconsistent = false) :
    ∀ e ∈ s3.weakenPushes L,
      PushOK ((INC! (s3.weakenPF L).flushUnitsWhileConnectedG eliminated).markEliminatedVariable (IDX L)) e := by
  obtain ⟨-, hW⟩ := ev_weakDI D3 hvL hun3 hnv3
  obtain ⟨-, DF, hunF, hnvF⟩ := hW hF
  have hk := ev_keys D3 hvL
  generalize (s3.weakenPF L).flushUnitsWhileConnectedG = F at DF hunF hnvF hk
  simp only [FKey, Prod.mk.injEq] at hk
  obtain ⟨kx, -, -, -, -, -, kv, -⟩ := hk
  have hv30 : s3.vars.toNat < 2 ^ 30 := D3.shd.inv.ws.varsBound
  have hx31 : (IDX L).toNat < 2 ^ 31 := by have := hvL; unfold ValidLit at this; omega
  generalize hY : (INC! F eliminated) = Y
  have DY : DI Φ (TRel (bv (s3.weakenPF L))) F.propagate true Y := by
    rw [← hY]; exact DF.stats _
  have hYx : Y.exportMap = s3.exportMap := by rw [← hY]; exact kx
  have hYv : Y.vars = s3.vars := by rw [← hY]; exact kv
  have hYnv : ∀ v, nvF Y.flags Y.asg v = nvF F.flags F.asg v := fun v => by rw [← hY]
  have hunY : asgF Y.asg (IDX L).toNat = false := by rw [← hY]; exact hunF
  have hactY : actF Y.flags (IDX L).toNat = true := by
    have := hnvF _ hnv3; rw [← hYnv] at this; unfold nvF at this; rw [hunY] at this; simpa using this
  have hxY : (IDX L).toNat < Y.vars.toNat := by rw [hYv]; exact hvL
  have MI := markElim_imp (Y := Y) DY.shd.imp DY.shd.act.units DY.shd.act.core hxY hx31 hactY
  obtain ⟨-, -, -, -, -, -, -, hEl, -, -, -, -, -, -, hMx, hMv, -⟩ := MI
  have hMex : ∀ l, (Y.markEliminatedVariable (IDX L)).exportLiteral l = s3.exportLiteral l := fun l => by
    unfold exportLiteral; rw [hMx, hYx]
  have hwit : ∀ l, IDX l = IDX L → PushOK (Y.markEliminatedVariable (IDX L)) ⟨true, s3.exportLiteral l⟩ := by
    intro l hl
    refine ⟨l, by rw [hMex], by unfold ValidLit; rw [hMv, hYv, hl]; exact hvL, fun _ => ?_, fun hi => ?_⟩
    · rw [hMx, hl]; exact (hEl _).mpr (Or.inr rfl)
    · exfalso
      have := (hEl ((Y.markEliminatedVariable (IDX L)).exportMap.get! (IDX l).toNat).toNat).mpr
        (Or.inr (by rw [hMx, hl]))
      exact this.2 hi.2
  intro e he
  rcases pushes_cases D3 hvL e he with rfl | rfl | ⟨y, rfl, hy1, hy2, hy3⟩
  · exact hwit L rfl
  · exact hwit (NOT L) (IDX_NOT L)
  · refine ⟨y, by rw [hMex], by unfold ValidLit; rw [hMv, hYv]; exact hy1, fun h => absurd h (by simp), fun _ => ?_⟩
    rw [markElim_nv _ _ _ (fun e => hy3 (UInt32.toNat_inj.mp e)), hYnv]
    exact hnvF _ hy2


/-! ### The coverage after eliminating the pivot -/

theorem ev_cov {s2 s3 : Solver} (D2 : DI Φ (fun _ => True) s2.propagate true s2)
    (D3 : DI Φ (fun _ => True) s3.propagate true s3) {L : Lit} {Rs : List (List Lit)}
    (hvL : s3.ValidLit L) (hun3 : asgF s3.asg (IDX L).toNat = false) (hnv3 : nvF s3.flags s3.asg (IDX L).toNat = false)
    (hX : XFr (IDX L) s2 s3)
    (hCov : ∀ w0 ∈ (s2.watchesOf L).data.toList, ∀ w1 ∈ (s2.watchesOf (NOT L)).data.toList, wlive s2 w0 →
      wlive s2 w1 → Cov2 s2 Rs L (wcl s2 L w0) (wcl s2 (NOT L) w1))
    (hRvar : ∀ R ∈ Rs, ∀ y ∈ R, IDX y ≠ IDX L) (hSub : ∀ R ∈ Rs, Sub s3 R)
    (hF : (s3.weakenPF L).flushUnitsWhileConnectedG.inconsistent = false) :
    CovRel (bv s3) (bv (setE ((INC! (s3.weakenPF L).flushUnitsWhileConnectedG eliminated).markEliminatedVariable (IDX L))
      ⟨s3.extend.toList ++ s3.weakenPushes L⟩)) := by
  -- the states
  obtain ⟨DW, kW, gW, aW, xW, eL, eN, gsrc, dbk, hN2⟩ := weakenPF_spec D3 hvL
  obtain ⟨-, hWF⟩ := ev_weakDI D3 hvL hun3 hnv3
  obtain ⟨DM, DF, hunF, hnvF⟩ := hWF hF
  have hPO := ev_pushOK D3 hvL hun3 hnv3 hF
  have DZ := DM.pushes _ hPO
  have hkF := ev_keys D3 hvL
  have hkW := kW
  obtain ⟨k2, g2, n2, l2⟩ := weakenL_facts D3 hvL
  generalize hW : s3.weakenPF L = W at DW kW gW aW xW eL eN gsrc dbk hkF DF DM DZ hunF hnvF hPO
  generalize hF' : W.flushUnitsWhileConnectedG = F at DF DM DZ hunF hnvF hkF hPO
  have hv30 : s3.vars.toNat < 2 ^ 30 := D3.shd.inv.ws.varsBound
  have hx31 : (IDX L).toNat < 2 ^ 31 := by have := hvL; unfold ValidLit at this; omega
  have hc3 : s3.Core := D3.core
  have hU3 : UnitsOK s3 := D3.shd.act.units
  have hA3 : ActF s3.flags s3.asg s3.vars.toNat := D3.shd.act.core
  have hlay := D3.lay
  have hnE3 : elimF s3.flags (IDX L).toNat = false := hA3.elim_of_nv hvL hnv3
  simp only [EBKey, Prod.mk.injEq] at kW
  obtain ⟨kopt, kexp, kil, kib, kasg, kvars, -, -, -, -, -, -, -, kext⟩ := kW
  simp only [FKey, Prod.mk.injEq] at hkF
  obtain ⟨fexp, fil, fib, fopt, -, -, fvars, fext⟩ := hkF
  -- the state before marking the pivot
  generalize hY : (INC! F eliminated) = Y at DM DZ hPO
  have DY : DI Φ (TRel (bv W)) F.propagate true Y := by rw [← hY]; exact DF.stats _
  have hYx : Y.exportMap = s3.exportMap := by rw [← hY]; exact fexp
  have hYv : Y.vars = s3.vars := by rw [← hY]; exact fvars
  have hYil : Y.importLit = s3.importLit := by rw [← hY]; exact fil
  have hYib : Y.importBits = s3.importBits := by rw [← hY]; exact fib
  have hYe : Y.extend = s3.extend := by rw [← hY]; exact fext
  have hYnv : ∀ v, nvF Y.flags Y.asg v = nvF F.flags F.asg v := fun v => by rw [← hY]
  have hYa : Y.arena = F.arena := by rw [← hY]
  have hYw : Y.watches = F.watches := by rw [← hY]
  have hYasg : Y.asg = F.asg := by rw [← hY]
  have hunY : asgF Y.asg (IDX L).toNat = false := by rw [hYasg]; exact hunF
  have hactY : actF Y.flags (IDX L).toNat = true := by
    have := hnvF _ hnv3; rw [← hYnv] at this; unfold nvF at this; rw [hunY] at this; simpa using this
  have hxY : (IDX L).toNat < Y.vars.toNat := by rw [hYv]; exact hvL
  have MI := markElim_imp (Y := Y) DY.shd.imp DY.shd.act.units DY.shd.act.core hxY hx31 hactY
  obtain ⟨hx0, -, hYlx, -, -, -, hMimp, hMel, hMil, -, -, -, -, -, hMx, hMv, -⟩ := MI
  have hMsh := markElim_shape Y (IDX L)
  generalize hM : Y.markEliminatedVariable (IDX L) = M at DM DZ hPO hMimp hMel hMil hMx hMv hMsh
  have hMe : M.extend = s3.extend := by rw [hMsh]; exact hYe
  rw [hMe] at DZ
  generalize hZ : setE M ⟨s3.extend.toList ++ s3.weakenPushes L⟩ = Z at DZ
  have hZM : Z = setE M ⟨s3.extend.toList ++ s3.weakenPushes L⟩ := hZ.symm
  have hZx : Z.exportMap = s3.exportMap := by rw [hZM]; show M.exportMap = _; rw [hMx, hYx]
  have hZv : Z.vars = s3.vars := by rw [hZM]; show M.vars = _; rw [hMv, hYv]
  have hZa : Z.arena = F.arena := by rw [hZM]; show M.arena = _; rw [hMsh]; exact hYa
  have hZw : Z.watches = F.watches := by rw [hZM]; show M.watches = _; rw [hMsh]; exact hYw
  have hZval : Z.asg.values = F.asg.values := by
    rw [hZM]; show M.asg.values = _; rw [← hM, markElim_asg_values, hYasg]
  have hZlv : Z.asg.aLevel = F.asg.aLevel := by
    rw [hZM]; show M.asg.aLevel = _; rw [← hM, markElim_aLevel, hYasg]
  have hZnv : ∀ v, v ≠ (IDX L).toNat → nvF s3.flags s3.asg v = false → nvF Z.flags Z.asg v = false := by
    intro v hv h; rw [hZM]; show nvF M.flags M.asg v = false; rw [← hM, markElim_nv _ _ _ hv, hYnv]; exact hnvF v h
  have hZext : Z.extend.toList = s3.extend.toList ++ s3.weakenPushes L := by rw [hZM]; rfl
  have hZimp : ∀ e', Z.Imported e' ↔ Y.Imported e' ∧ e' ≠ eOf Y (IDX L) := fun e' => by
    rw [hZM]; exact hMimp e'
  have hZel : ∀ e', Z.ElimImp e' ↔ Y.ElimImp e' ∨ e' = eOf Y (IDX L) := fun e' => by rw [hZM]; exact hMel e'
  have hZil : ∀ e', e' ≠ eOf Y (IDX L) → Z.importLit.get! e' = Y.importLit.get! e' := fun e' h => by
    rw [hZM]; exact hMil e' h
  have hYeOf : eOf Y (IDX L) = eOf s3 (IDX L) := by unfold eOf; rw [hYx]
  have hYI : ∀ e', Y.Imported e' ↔ s3.Imported e' := fun e' => by unfold Imported; rw [hYib]
  -- the models carry over to the state before the flush
  have hTF : ∀ τ, TauOK (bv Z) τ → TauOK (bv F) τ := fun τ h =>
    tauOK_congr (t := bv Z) (s := bv F) hZa (by show Z.watches.map binOnly = F.watches.map binOnly; rw [hZw])
      hZval hZlv h
  have hTW : ∀ τ, TauOK (bv Z) τ → TauOK (bv W) τ := fun τ h => (DF.cov.tRel).1 τ (hTF τ h)
  have hRT : ∀ y, s3.RootTrue y → (bv W).RootTrue y := fun y hy => by
    unfold RootTrue IsTrue lvl at hy ⊢
    have e : (bv W).asg = s3.asg := kasg
    rw [e]; exact hy
  have hroot : ∀ τ, TauOK (bv W) τ → ∀ y, s3.RootTrue y → τ y = true := fun τ h y hy => h.roots y (hRT y hy)
  have hfree : ∀ d, (bv s3).InIrrDB d → (∀ y ∈ d, IDX y ≠ IDX L) → (bv W).InIrrDB d := by
    intro d hd hfr
    rcases hd with ⟨r, hr, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
    · have hr' : r ∈ W.refsL := by unfold refsL; rw [gW.chain hlay]; exact hr.1
      have hgW : W.arena.garbage r = false := by
        cases e : W.arena.garbage r
        · rfl
        · exfalso
          rcases gsrc r hr.1 e hr.2 with h | h
          · exact hfr L h rfl
          · exact hfr _ h (IDX_NOT L)
      refine Or.inl ⟨r, ⟨hr', hgW⟩, by show W.arena.redundant r = false; rw [(gW.flags hr.1).1]; exact hred, ?_⟩
      show s3.clauseL r = W.clauseL r
      rw [clauseL_eq_litsL, clauseL_eq_litsL]; exact (gW.size hlay hr.1).2.2.symm
    · rw [bv_bin] at hab
      have ha := hfr a (by simp); have hb := hfr b (by simp)
      have ne : ∀ y, IDX y ≠ IDX L → y ≠ L ∧ y ≠ NOT L := fun y hy =>
        ⟨fun e => hy (by rw [e]), fun e => hy (by rw [e, IDX_NOT])⟩
      exact Or.inr ⟨a, b, (bv_bin _ _ _).mpr (dbk a b hab (ne a ha).1 (ne a ha).2 (ne b hb).1 (ne b hb).2), rfl⟩
  -- the external literal of the pivot
  have hx0' : 0 < (s3.exportMap.get! (IDX L).toNat).toNat := (hU3.1 _ hvL).1
  have hw0 : s3.exportLiteral L ≠ 0 := exportLiteral_ne s3 L hx0'
  generalize hs2d : (weakenLoop L false (s3.watchesOf L) 0 s3).modifyWatches L (fun _ => WVec.empty) = s2' at k2 g2 n2 l2
  have hx2 : s2'.exportLiteral (NOT L) = -s3.exportLiteral L := by
    rw [← exportLiteral_NOT]; unfold exportLiteral; rw [show s2'.exportMap = s3.exportMap from congrArg (·.2.1) k2]
  have hpush : s3.weakenPushes L = ((wcs L (s3.watchesOf L) 0 s3).map (eblock (s3.exportLiteral L))).flatten ++
      (if !(s3.options.incremental == 0) then
        ((wcs (NOT L) (s2'.watchesOf (NOT L)) 0 s2').map (eblock (-s3.exportLiteral L))).flatten else []) ++
      (if (s3.options.incremental == 0) && (s2'.watchesOf (NOT L)).size != 0 then [⟨true, -s3.exportLiteral L⟩] else []) := by
    unfold weakenPushes; dsimp only; rw [hs2d, hx2]
  -- the clauses of the pivot and of its negation
  have hCs := cs_facts D3 hvL
  have hDs : ∀ D ∈ wcs (NOT L) (s2'.watchesOf (NOT L)) 0 s2',
      ∃ w1 ∈ (s3.watchesOf (NOT L)).data.toList, wlive s3 w1 ∧ D = ecl s3 (NOT L) w1 := by
    have := ds_facts D3 hvL; rw [hs2d] at this; exact this
  refine cov_elim (A := bv s3) (Z := bv Z) hw0 (wcs L (s3.watchesOf L) 0 s3) (wcs (NOT L) (s2'.watchesOf (NOT L)) 0 s2')
    (s3.options.incremental == 0) ((s2'.watchesOf (NOT L)).size != 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the extension stack
    show Z.extend.toList.reverse = _
    rw [hZext, hpush]
    show _ = (if _ then (if _ then _ :: Ext.blocks _ _ s3.extend.toList.reverse else Ext.blocks _ _ s3.extend.toList.reverse)
      else Ext.blocks _ _ (Ext.blocks _ _ s3.extend.toList.reverse))
    cases (s3.options.incremental == 0)
    · simp only [Bool.not_false, ite_true, Bool.false_and, Bool.false_eq_true, ite_false, List.append_nil,
        List.reverse_append, List.append_assoc]
      rw [blocks_flat, blocks_flat]
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, List.append_nil, Bool.true_and, ite_true]
      split
      · simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        rw [blocks_flat]
      · simp only [List.append_nil, List.reverse_append]
        rw [blocks_flat]
  · intro C hC l hl
    obtain ⟨w0, hw, hlw, rfl⟩ := hCs C hC
    obtain ⟨hb, -, hf⟩ := wfacts D3 hvL L (Or.inl rfl) w0 hw hlw
    obtain ⟨y, hy, -, rfl⟩ := ecl_mem_inv hb hl
    exact exportLiteral_ne s3 y (hU3.1 _ (hf y hy).1).1
  · intro D hD l hl
    obtain ⟨w1, hw, hlw, rfl⟩ := hDs D hD
    obtain ⟨hb, -, hf⟩ := wfacts D3 hvL (NOT L) (Or.inr rfl) w1 hw hlw
    obtain ⟨y, hy, -, rfl⟩ := ecl_mem_inv hb hl
    exact exportLiteral_ne s3 y (hU3.1 _ (hf y hy).1).1
  · intro D hD l hl
    obtain ⟨w1, hw, hlw, rfl⟩ := hDs D hD
    obtain ⟨hb, -, hf⟩ := wfacts D3 hvL (NOT L) (Or.inr rfl) w1 hw hlw
    obtain ⟨y, hy, hne, rfl⟩ := ecl_mem_inv hb hl
    obtain ⟨f1, f2, f3⟩ := hf y hy
    have hyx : IDX y ≠ IDX L := by have := f3 hne; rwa [IDX_NOT] at this
    have hy0 : 0 < (s3.exportMap.get! (IDX y).toNat).toNat := (hU3.1 _ f1).1
    rw [exportLiteral_natAbs s3 y hy0, exportLiteral_natAbs s3 L hx0']
    intro e
    apply hyx
    have := exp_inj hU3 hv30 f1 hvL (hA3.elim_of_nv f1 f2) hnE3 (UInt32.toNat_inj.mp e)
    exact UInt32.toNat_inj.mp this
  · intro α b ⟨τ, hτ, hag⟩
    refine ⟨τ, hτ, fun e he => ?_⟩
    have he' : Z.Imported e := he
    have hne : e ≠ (s3.exportLiteral L).natAbs := by
      rw [exportLiteral_natAbs s3 L hx0']
      intro e'; rw [e'] at he'
      exact ((hZimp _).mp he').2 (by rw [hYeOf])
    show (if e = (s3.exportLiteral L).natAbs then b else α e) = _
    rw [ite_eq_right hne]; exact hag e he
  · -- the resolvents
    have hvalid : ∀ l, (l = L ∨ l = NOT L) → s3.ValidLit l := fun l hl => by
      rcases hl with rfl | rfl
      · exact hvL
      · unfold ValidLit at *; rw [IDX_NOT]; exact hvL
    refine elim_hRC (Z := bv Z) (s2 := s2) (s3 := s3) (L := L) (Rs := Rs) DZ.shd.act.units DZ.shd.act.core hc3 hZv hZx
      hZnv (fun τ h => ?_) hCov (fun l w hl hw hlw => ?_) (fun l w hl hw hlw => (wfacts D3 hvL l hl w hw hlw).2.2)
      hCs hDs
    · have hW' := hTW τ h
      have hT : ∀ y, s3.IsTrue y → τ y = true := fun y hy => hroot τ hW' y ⟨hy, D3.lvl0 hy⟩
      refine ⟨fun y hy => hT y (hX.tru y hy), fun R hR => ?_, fun y hy => ?_⟩
      · rcases hSub R hR with ⟨y, hy, hyt⟩ | ⟨d, hd, hsub⟩
        · exact ⟨y, hy, hT y hyt⟩
        · obtain ⟨y, hy, hyt⟩ := hW'.irr d (hfree d hd (fun y hy => hRvar R hR y (hsub y hy)))
          exact ⟨y, hsub y hy, hyt⟩
      · have hn : s3.IsTrue (NOT y) := (hc3.valCons (NOT y)).1.mpr (by rw [NOT_NOT]; exact hy)
        have := hT _ hn; rw [hW'.neg] at this; simpa using this
    · have hl' : IDX l = IDX L := by rcases hl with rfl | rfl <;> simp [IDX_NOT]
      have hw2 : w ∈ (s2.watchesOf l).data.toList := (hX.wx l hl' w).mp hw
      have hv2 : s2.ValidLit l := by unfold ValidLit; rw [← hX.vars]; exact hvalid l hl
      by_cases hb : watchIsBinary w = true
      · refine ⟨hw2, Or.inl hb, ?_⟩
        unfold wcl; rw [ite_eq_left hb, ite_eq_left hb]
      · have hb' : watchIsBinary w = false := by simpa using hb
        have hr3 : s3.LiveRef (watchRef w) := by
          rcases hlw with h | h
          · exact absurd h hb
          · exact h
        have hr2 : watchRef w ∈ s2.refsL := (D2.occ l (validLit_lt hv2) w hw2 hb').1
        have hl2 : s2.LiveRef (watchRef w) := hX.liveb _ hr2 hr3
        refine ⟨hw2, Or.inr hl2, ?_⟩
        unfold wcl; rw [ite_eq_right hb, ite_eq_right hb, (hX.live _ hl2).2.1]
  · -- the removed clauses
    have hun3' : ¬ s3.IsTrue L := fun ht => by
      have := asgF_of_false hc3 ((hc3.valCons L).1.mp ht); rw [IDX_NOT, hun3] at this; simp at this
    have hvN : s3.ValidLit (NOT L) := by unfold ValidLit at *; rw [IDX_NOT]; exact hvL
    have hstruct : ∀ d, (bv s3).InIrrDB d → (∃ y ∈ d, IDX y = IDX L) → ∃ l, (l = L ∨ l = NOT L) ∧
        ∃ w0 ∈ (s3.watchesOf l).data.toList, wlive s3 w0 ∧ ∀ y ∈ wcl s3 l w0, y ∈ d := by
      intro d hd ⟨y, hy, hyx⟩
      have hyl := (IDX_eq_iff y L).mp hyx
      rcases hd with ⟨r, hr, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
      · have hr' : s3.LiveRef r := hr
        have hy' : y ∈ s3.clauseL r := hy
        have hm := D3.conn rfl r hr' hred y hy'
        have hr31 := ref_lt_of_mem hlay hr'.1
        refine ⟨y, hyl, largeWatch r, hm, Or.inr (by rw [watchRef_largeWatch r hr31]; exact hr'), fun z hz => ?_⟩
        unfold wcl at hz; rw [ite_eq_right (by rw [largeWatch_not_binary]; simp), watchRef_largeWatch r hr31] at hz
        exact hz
      · rw [bv_bin] at hab
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · obtain ⟨w, hw, hb, he⟩ := hab
          refine ⟨y, hyl, w, hw, Or.inl hb, fun z hz => ?_⟩
          unfold wcl at hz; rw [ite_eq_left hb, he] at hz; exact hz
        · obtain ⟨w, hw, hb, he⟩ := (D3.dbin hab).1
          refine ⟨y, hyl, w, hw, Or.inl hb, fun z hz => ?_⟩
          unfold wcl at hz; rw [ite_eq_left hb, he] at hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
          rcases hz with h | h
          · exact Or.inr h
          · exact Or.inl h
    have hcovL : ∀ w0 ∈ (s3.watchesOf L).data.toList, wlive s3 w0 →
        (∃ y ∈ wcl s3 L w0, y ≠ L ∧ s3.IsTrue y) ∨ ecl s3 L w0 ∈ wcs L (s3.watchesOf L) 0 s3 := by
      intro w0 hw0 hlw
      obtain ⟨k, hk, hkw⟩ := wvec_index hw0
      have := wcs_cover hc3 hlay hun3' (occ_refs D3 hvL) _ 0 s3 rfl rfl (GSet.refl' _) k hk (Nat.zero_le _)
        (by rw [hkw]; exact hlw)
      rw [hkw] at this; exact this
    have hcovN : ∀ w1 ∈ (s3.watchesOf (NOT L)).data.toList, wlive s3 w1 →
        (∃ y ∈ wcl s3 (NOT L) w1, y ≠ NOT L ∧ s3.IsTrue y) ∨
          ecl s3 (NOT L) w1 ∈ wcs (NOT L) (s2'.watchesOf (NOT L)) 0 s2' := by
      intro w1 hw1 hlw
      have hasg2 : s2'.asg = s3.asg := congrArg (·.2.2.2.2.1) k2
      have hvars2 : s2'.vars = s3.vars := congrArg (·.2.2.2.2.2.1) k2
      have hc2 : s2'.Core := core_congr hasg2 hvars2 hc3
      have hlay2 : s2'.arena.Layout := g2.layout hlay
      have hch : s2'.refsL = s3.refsL := g2.chain hlay
      have hT2 : ∀ y, s2'.IsTrue y ↔ s3.IsTrue y := fun y => by unfold IsTrue; rw [hasg2]
      have hun2 : ¬ s2'.IsTrue (NOT L) := fun h => by
        have h3 := (hT2 _).mp h
        have hf : s3.IsFalse L := by have := (hc3.valCons (NOT L)).1.mp h3; rwa [NOT_NOT] at this
        have := asgF_of_false hc3 hf; rw [hun3] at this; simp at this
      have hocc2 : ∀ k (hk : k < (s2'.watchesOf (NOT L)).size), watchIsBinary (s2'.watchesOf (NOT L))[k] = false →
          watchRef (s2'.watchesOf (NOT L))[k] ∈ s2'.refsL := by
        rw [n2, hch]; exact occ_refs D3 hvN
      have hw1' : w1 ∈ (s2'.watchesOf (NOT L)).data.toList := by rw [n2]; exact hw1
      obtain ⟨k, hk, hkw⟩ := wvec_index hw1'
      have hwr : watchIsBinary w1 = false → watchRef w1 ∈ s3.refsL := fun hb =>
        (D3.occ (NOT L) (validLit_lt hvN) w1 hw1 hb).1
      -- the clause stays in the loop over the pivot
      have hlw2 : wlive s2' w1 := by
        by_cases hb : watchIsBinary w1 = true
        · exact Or.inl hb
        · have hb' : watchIsBinary w1 = false := by simpa using hb
          rcases hlw with h | h
          · exact absurd h hb
          · right
            apply l2 _ h
            intro hL
            have hN := (D3.occ (NOT L) (validLit_lt hvN) w1 hw1 hb').2.2 h.2
            exact D3.taut _ h (NOT L) hN (by rw [NOT_NOT]; exact hL)
      have C := wcs_cover hc2 hlay2 hun2 hocc2 _ 0 s2' rfl rfl (GSet.refl' _) k hk (Nat.zero_le _)
        (by rw [hkw]; exact hlw2)
      rw [hkw] at C
      rcases C with ⟨y, hy, hne, hyt⟩ | h
      · left
        refine ⟨y, ?_, hne, (hT2 y).mp hyt⟩
        rw [wcl_congrG g2 hlay _ _ hwr] at hy; exact hy
      · right; rw [← ecl_congr k2 g2 hlay _ _ hwr]; exact h
    refine elim_hOld (Z := bv Z) (s3 := s3) (L := L) DZ.shd.act.units DZ.shd.act.core hc3 hU3 hv30 hvL hun3 hnE3
      hZv hZx hZnv (fun y hy => D3.lvl0 hy) (fun e he hne => ?_) (fun τ h d hd hfr => (hTW τ h).irr d (hfree d hd hfr))
      (fun τ h => hroot τ (hTW τ h)) hstruct (fun l w hl hw hlw => wfacts D3 hvL l hl w hw hlw) hcovL hcovN
    have hne' : e ≠ eOf Y (IDX L) := by rw [hYeOf]; exact hne
    exact ⟨(hZimp e).mpr ⟨(hYI e).mpr he, hne'⟩, by rw [show (bv Z).importLit = Z.importLit from rfl, hZil e hne', hYil]⟩
  · intro _ hu
    have : (s2'.watchesOf (NOT L)).size = 0 := by simpa using hu
    rw [wcs.eq_1, dite_eq_right (by omega)]


/-! ### `eliminate_variable` -/

theorem DI.unassigned_of_active {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} (D : DI Φ S P conn s)
    {v : UInt32} (hv : v.toNat < s.vars.toNat) (hact : actF s.flags v.toNat = true) :
    ¬ s.IsTrue (LIT v) ∧ ¬ s.IsFalse (LIT v) := by
  have hA : ActF s.flags s.asg s.vars.toNat := D.shd.act.core
  have hc := D.core
  have hv30 : s.vars.toNat < 2 ^ 30 := D.shd.inv.ws.varsBound
  have hv31 : v.toNat < 2 ^ 31 := by omega
  have hI : (IDX (LIT v)).toNat = v.toNat := IDX_LIT_toNat v hv31
  have key : asgF s.asg v.toNat = true → s.lvl (LIT v) = 0 → False := by
    intro ha hl
    have hl' : (s.asg.aLevel.get! v.toNat).toNat = 0 := by unfold lvl at hl; rw [hI] at hl; exact hl
    have hfx : fixF s.flags v.toNat = true :=
      (hA.fixd v.toNat hv).mpr ⟨ha, UInt32.toNat_inj.mp (by rw [hl']; rfl)⟩
    have := hA.fna _ hfx; rw [hact] at this; simp at this
  refine ⟨fun ht => key ?_ (D.lvl0 ht), fun hf => key ?_ (D.lvl0F hf)⟩
  · have := asgF_of_false hc ((hc.valCons _).1.mp ht); rwa [IDX_NOT, hI] at this
  · have := asgF_of_false hc hf; rwa [hI] at this


/-- The outcome of `eliminate_variable`. -/
structure EVOut (Φ : (Nat → Bool) → Prop) (S0 s : Solver) (t : Solver) : Prop where
  unsat : t.inconsistent = true → ¬ ∃ β, Φ β
  di : t.inconsistent = false → DI Φ (fun _ => True) t.propagate true t
  cov : t.inconsistent = false → t.outOfResources = false → CovRel S0 (bv t)
  clean : t.inconsistent = false → ∀ j, t.marks.get! j = 0
  vars : t.inconsistent = false → t.vars = s.vars
  opts : t.inconsistent = false → t.options = s.options
  oor : t.inconsistent = false → s.outOfResources = true → t.outOfResources = true

theorem eliminateVariable_spec {S0 : Solver} {s : Solver}
    (D : DI Φ (fun _ => True) s.propagate true s) (hC : s.outOfResources = false → CovRel S0 (bv s))
    (h0 : ∀ j, s.marks.get! j = 0) (hocc : s.options.eliminateocclim < 2 ^ 31)
    {idx : UInt32} (hidx : idx.toNat < s.vars.toNat) (hact : actF s.flags idx.toNat = true) :
    EVOut Φ S0 s (s.eliminateVariableG idx).2 := by
  have hv30 : s.vars.toNat < 2 ^ 30 := D.shd.inv.ws.varsBound
  have hx31 : idx.toNat < 2 ^ 31 := by omega
  have hun := D.unassigned_of_active hidx hact
  unfold eliminateVariableG
  dsimp only
  generalize hs1 : s.setVarFlag idx VarFlags.eliminate false = s1
  have e1 : s1 = { s with flags := s.flags.set! idx.toNat (s.flags.get! idx.toNat &&& ~~~VarFlags.eliminate) } := by
    rw [← hs1]; rfl
  have D1 : DI Φ (fun _ => True) s1.propagate true s1 := by rw [← hs1]; exact D.clearEliminate idx
  have D1c : s.outOfResources = false → DI Φ (CovRel S0) s1.propagate true s1 := fun h => by
    rw [← hs1]; exact (D.recov (CovP.of (hC h))).clearEliminate idx
  have hnv1 : ∀ v, nvF s1.flags s1.asg v = nvF s.flags s.asg v := fun v => by
    rw [e1]; unfold nvF; rw [show actF (s.flags.set! idx.toNat (s.flags.get! idx.toNat &&& ~~~VarFlags.eliminate)) =
      actF s.flags from actF_set_and _ _ _ (by decide)]
  have hact1 : actF s1.flags idx.toNat = true := by
    rw [e1]
    show actF (s.flags.set! idx.toNat (s.flags.get! idx.toNat &&& ~~~VarFlags.eliminate)) idx.toNat = true
    rw [actF_set_and _ _ _ (by decide)]; exact hact
  have GR := generateResolvents_spec D1 (by rw [e1]; exact hidx) (by rw [e1]; exact hun) (by rw [e1]; exact h0)
    (by rw [e1]; exact hocc) hact1
  have GRc : s.outOfResources = false → GROut Φ (CovRel S0) s1.propagate true s1 idx (s1.generateResolventsG idx) :=
    fun h => generateResolvents_spec (D1c h) (by rw [e1]; exact hidx) (by rw [e1]; exact hun) (by rw [e1]; exact h0)
      (by rw [e1]; exact hocc) hact1
  generalize s1.generateResolventsG idx = r at GR GRc ⊢
  obtain ⟨o, s2⟩ := r
  have hv1 : s1.vars = s.vars := by rw [e1]
  have ho1 : s1.options = s.options := by rw [e1]
  have hr1 : s1.outOfResources = s.outOfResources := by rw [e1]
  have hP2 : ∀ (S : Solver → Prop), DI Φ S s1.propagate true s2 → DI Φ S s2.propagate true s2 := fun S h => by
    rw [← h.pconn rfl]; exact h
  cases o with
  | none =>
    dsimp only
    refine ⟨GR.incons, fun h => hP2 _ (GR.di h), fun h ho => ?_, fun _ => GR.clean, fun _ => GR.vars.trans hv1, ?_,
      fun _ h => GR.oor (by rw [hr1]; exact h)⟩
    · have hs : s.outOfResources = false := by
        cases e : s.outOfResources
        · rfl
        · rw [GR.oor (by rw [hr1]; exact e)] at ho; simp at ho
      exact ((GRc hs).di h).cov.covRel
    · exact fun _ => GR.opts.trans ho1
  | some p =>
    obtain ⟨L, res⟩ := p
    dsimp only
    obtain ⟨hc2, hL, hT2, hF2, Rs, hRL, hRV, hCov⟩ := GR.ok L res rfl
    have D2 := hP2 _ (GR.di hc2)
    have hIL : IDX L = idx := by
      rcases hL with rfl | rfl
      · exact IDX_LIT' idx hx31
      · rw [IDX_NOT]; exact IDX_LIT' idx hx31
    obtain ⟨CR1, CR2⟩ := connectResolvents_spec (S := fun _ => True) hRL hRV D2
    have CRc : s.outOfResources = false → (s2.connectResolvents res).inconsistent = false →
        DI Φ (CovRel S0) s2.propagate true (s2.connectResolvents res) := fun hs hc =>
      ((connectResolvents_spec (S := CovRel S0) hRL hRV (hP2 _ ((GRc hs).di hc2))).2 hc).1
    generalize hs3 : s2.connectResolvents res = s3 at CR1 CR2 CRc ⊢
    rw [← hIL]
    cases hc3 : s3.inconsistent
    · -- the resolvents are connected
      obtain ⟨D3, hX, hSub⟩ := CR2 hc3
      suffices main : EVOut Φ S0 s (setE ((INC! (s3.weakenPF L).flushUnitsWhileConnectedG eliminated).markEliminatedVariable
          (IDX L)) ⟨s3.extend.toList ++ s3.weakenPushes L⟩) by
        rw [← ev_final_eq s3 L (IDX L) hc3, hc3] at main
        exact main
      have hc3c : s3.Core := D3.core
      have hvL3 : s3.ValidLit L := by unfold ValidLit; rw [hX.vars, GR.vars, hv1, hIL]; exact hidx
      have hunL3 : ¬ s3.IsTrue L ∧ ¬ s3.IsFalse L := by
        refine ⟨fun h => hT2 ((hX.ux L rfl).mp h), fun h => ?_⟩
        have hn : s3.IsTrue (NOT L) := (hc3c.valCons (NOT L)).1.mpr (by rw [NOT_NOT]; exact h)
        have := (hX.ux (NOT L) (IDX_NOT L)).mp hn
        exact hF2 (by have := (D2.core.valCons (NOT L)).1.mp this; rwa [NOT_NOT] at this)
      have hun3 : asgF s3.asg (IDX L).toNat = false := asgF_of_unassigned hc3c hunL3
      have hnv3 : nvF s3.flags s3.asg (IDX L).toNat = false := by
        apply hX.nv _ (by rw [GR.vars, hv1, hIL]; exact hidx)
        rw [GR.nv _ (by rw [hv1, hIL]; exact hidx), hnv1, hIL]
        unfold nvF; rw [hact]; rfl
      have D3' : DI Φ (fun _ => True) s3.propagate true s3 := by rw [← D3.pconn rfl]; exact D3
      obtain ⟨EW1, EW2⟩ := ev_weakDI D3' hvL3 hun3 hnv3
      have hk := ev_keys D3' hvL3
      have hPO := ev_pushOK D3' hvL3 hun3 hnv3
      have hRvar : ∀ R ∈ Rs, ∀ y ∈ R, IDX y ≠ IDX L := fun R hR y hy => (hRV R hR).var y hy
      have hcovE := fun (ho3 : s3.outOfResources = false) hFc =>
        ev_cov D2 D3' hvL3 hun3 hnv3 hX hCov hRvar (hSub ho3) hFc
      generalize hF : (s3.weakenPF L).flushUnitsWhileConnectedG = F at EW1 EW2 hk hPO hcovE ⊢
      have hFk := hk
      simp only [FKey, Prod.mk.injEq] at hFk
      obtain ⟨-, -, -, fopt, fmarks, foor, fvars, fext⟩ := hFk
      have hMsh := markElim_shape (INC! F eliminated) (IDX L)
      generalize hM : (INC! F eliminated).markEliminatedVariable (IDX L) = M at hMsh hPO hcovE EW2 ⊢
      have hMi : M.inconsistent = F.inconsistent := by rw [hMsh]
      have hMp : M.propagate = F.propagate := by rw [hMsh]
      have hMm : M.marks = s3.marks := by rw [hMsh]; exact fmarks
      have hMv : M.vars = s3.vars := by rw [hMsh]; exact fvars
      have hMo : M.options = s3.options := by rw [hMsh]; exact fopt
      have hMr : M.outOfResources = s3.outOfResources := by rw [hMsh]; exact foor
      have hMe : M.extend = s3.extend := by rw [hMsh]; exact fext
      have hZi : (setE M ⟨s3.extend.toList ++ s3.weakenPushes L⟩).inconsistent = F.inconsistent := hMi
      cases hFc : F.inconsistent
      · obtain ⟨DM, -, -, -⟩ := EW2 hFc
        have DZ := DM.pushes _ (hPO hFc)
        rw [hMe] at DZ
        have hZp : (setE M ⟨s3.extend.toList ++ s3.weakenPushes L⟩).propagate = F.propagate := hMp
        refine ⟨fun h => by rw [hZi, hFc] at h; simp at h, fun _ => by rw [hZp]; exact DZ, fun _ ho => ?_,
          fun _ => by show ∀ j, M.marks.get! j = 0; rw [hMm, hX.marks]; exact GR.clean,
          fun _ => by show M.vars = _; rw [hMv, hX.vars, GR.vars, hv1],
          fun _ => by show M.options = _; rw [hMo, hX.opts, GR.opts, ho1],
          fun _ h => by show M.outOfResources = true; rw [hMr]; exact hX.oor (GR.oor (by rw [hr1]; exact h))⟩
        have ho3 : s3.outOfResources = false := by rw [← hMr]; exact ho
        have hs : s.outOfResources = false := by
          cases e : s.outOfResources
          · rfl
          · rw [hX.oor (GR.oor (by rw [hr1]; exact e))] at ho3; simp at ho3
        exact (CRc hs hc3).cov.covRel.trans (hcovE ho3 hFc)
      · exact ⟨fun _ => EW1 hFc, fun h => by rw [hZi, hFc] at h; simp at h, fun h => by rw [hZi, hFc] at h; simp at h,
          fun h => by rw [hZi, hFc] at h; simp at h, fun h => by rw [hZi, hFc] at h; simp at h,
          fun h => by rw [hZi, hFc] at h; simp at h, fun h => by rw [hZi, hFc] at h; simp at h⟩
    · -- the empty resolvent
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      have hMsh := markElim_shape (INC! s3 eliminated) (IDX L)
      generalize hM : (INC! s3 eliminated).markEliminatedVariable (IDX L) = M at hMsh ⊢
      have hMi : M.inconsistent = true := by rw [hMsh]; exact hc3
      exact ⟨fun _ => CR1 hc3, fun h => by rw [hMi] at h; simp at h, fun h => by rw [hMi] at h; simp at h,
        fun h => by rw [hMi] at h; simp at h, fun h => by rw [hMi] at h; simp at h,
        fun h => by rw [hMi] at h; simp at h, fun h => by rw [hMi] at h; simp at h⟩

end VarSpec













end Solver
end LeanKissat
