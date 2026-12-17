import LeanKissat.Proofs.FastelTail

/-!
# The invariant after eliminating the pivot in fast elimination

The view of the state after `do_fast_eliminate` satisfies the dense-mode invariant: it is the state of
`weaken_clauses` with the pivot marked eliminated and its clauses pushed on the extension stack, with
the binary watches of eliminated literals dropped (`fdwTail_DI`).
-/

namespace LeanKissat
namespace Solver

section TailDI
variable {Φ : (Nat → Bool) → Prop}

theorem markElim_elimF (t : Solver) (x : UInt32) (hx : x.toNat < t.flags.size) (v : Nat) :
    elimF (t.markEliminatedVariable x).flags v = if v = x.toNat then true else elimF t.flags v := by
  have hf : (t.markEliminatedVariable x).flags = (meF t x).flags := by rw [markElim_eq]
  rw [hf]
  split
  · rename_i h; subst h; exact (meF_self t x hx).2.2
  · rename_i h; exact (meF_ne t x v h).2.2

/-- The view after `do_fast_eliminate` has the invariant of dense mode. -/
theorem fdwTail_DI {s3 : Solver} (DV : DI Φ (fun _ => True) s3.propagate true (fv s3)) {x : UInt32}
    (hx : x.toNat < s3.vars.toNat) (hact : actF s3.flags x.toNat = true)
    (hk : ∀ l, IDX l = x → ∀ w ∈ (s3.watchesOf l).data.toList, keepW s3.flags w = true) :
    DI Φ (fun _ => True) s3.propagate true (fv (fdwTail s3 x)) := by
  have hv30 : s3.vars.toNat < 2 ^ 30 := DV.shd.inv.ws.varsBound
  have hx31 : x.toNat < 2 ^ 31 := by omega
  have hIL : IDX (LIT x) = x := IDX_LIT' x hx31
  have hvL : (fv s3).ValidLit (LIT x) := by unfold ValidLit; rw [hIL]; exact hx
  have hvN : (fv s3).ValidLit (NOT (LIT x)) := by unfold ValidLit; rw [IDX_NOT, hIL]; exact hx
  have hLt : (LIT x).toNat < 2 * s3.vars.toNat := validLit_lt hvL
  have hNt : (NOT (LIT x)).toNat < 2 * s3.vars.toNat := validLit_lt hvN
  have hws : 2 * s3.vars.toNat ≤ s3.watches.size := by
    have := DV.watchesSize; rwa [show (fv s3).watches.size = s3.watches.size from fvW_size s3] at this
  have hlayV : (fv s3).arena.Layout := DV.lay
  have hfs : x.toNat < s3.flags.size := by
    have := DV.shd.act.core.fsize; exact Nat.lt_of_lt_of_le hx this
  have hun : asgF s3.asg x.toNat = false := by
    have := asgF_of_unassigned DV.core (DV.unassigned_of_active (v := x) hx hact)
    rwa [hIL] at this
  obtain ⟨DW, kW, gW, aW, xW, eL, eN, gsrc, dbk, hN2⟩ := weakenPF_spec DV hvL
  obtain ⟨Heq, hac, hfx, hwat⟩ := fdwTail_eq hx31 hLt hNt hk hN2
  have hPO := fe_pushOK DV hvL (by rw [hIL]; exact hun) (by rw [hIL]; exact hact)
  rw [hIL] at hPO
  have hBF := weakenPF_bfs (fv s3) (LIT x)
  simp only [EBKey, Prod.mk.injEq] at kW
  obtain ⟨-, -, -, -, kasg, kvars, -, -, -, -, -, -, -, kext⟩ := kW
  have hIf : (INC! (INC! s3 eliminated) fast_eliminated).flags = s3.flags := rfl
  generalize INC! (INC! s3 eliminated) fast_eliminated = I0 at hac hfx hIf
  have hfs' : x.toNat < I0.flags.size := by rw [hIf]; exact hfs
  have hE4 : ∀ v, elimF (fdwTail s3 x).flags v = if v = x.toNat then true else elimF s3.flags v := fun v => by
    rw [elimF_of_fxS hfx v, markElim_elimF _ x hfs' v, hIf]
  generalize weakenPF (fv s3) (LIT x) = B4 at DW kasg kvars kext gW aW xW eL eN gsrc dbk Heq hBF hPO
  generalize fdwTail s3 x = A4 at Heq hac hfx hwat hE4 ⊢
  have hxc := noX_of_empty DW eL eN
  have DM := DW.markElim (x := x) (by rw [kvars]; exact hx) (by rw [aW]; exact hact) (by rw [kasg]; exact hun)
    (fun a b h => by have := hxc.2 a b h; rwa [hIL] at this)
    (fun r hr hred y hy => by have := hxc.1 r hr hred y hy; rwa [hIL] at this)
  have hME : (B4.markEliminatedVariable x).extend = s3.extend := by
    rw [markElim_eq]; exact (meF_fields B4 x).2.2.2.2.2.2.2.2.2.2.2.1.trans kext
  have hTw : (B4.markEliminatedVariable x).watches = B4.watches := by
    rw [markElim_eq]; exact (meF_fields B4 x).2.2.2.2.2.1
  have hTa : (B4.markEliminatedVariable x).arena = B4.arena := by
    rw [markElim_eq]; exact (meF_fields B4 x).2.2.2.2.1
  have hTv : (B4.markEliminatedVariable x).vars = s3.vars := by
    rw [markElim_eq]; exact (meF_fields B4 x).2.2.2.2.2.2.1.trans kvars
  have ha' : actF I0.flags = actF B4.flags := by rw [hIf, aW, fv_flags]
  have hx' : fxS I0.flags = fxS B4.flags := by rw [hIf, xW, fv_flags]
  have hbits := markElim_bits x (t := I0) (u := B4) ha' hx' hfs'
  generalize B4.markEliminatedVariable x = M at DM hME hTw hTa hTv hbits hPO Heq
  have hA4v : A4.vars = s3.vars := by
    have e := congrArg Solver.vars Heq
    rw [fv_vars] at e
    rw [e]; exact hTv
  rw [Heq]
  have DZ := DM.pushes _ hPO
  rw [hME] at DZ
  have hsf : ∀ (t : Solver) (E : Array Extension), (setE t E).flags = t.flags := fun _ _ => rfl
  have DZ2 := DZ.flagsStats A4.flags A4.stats (by rw [hsf]; exact hac.trans hbits.1)
    (by rw [hsf]; exact hfx.trans hbits.2)
  have DZ3 := DZ2.schedule A4.schedule
  -- the watch lists of the view
  have hW := fdw_w (A := A4) hx31 hwat hA4v hws ⟨hLt, hNt⟩
  have hEx : elimF A4.flags x.toNat = true := by rw [hE4, ite_eq_left rfl]
  have hEo : ∀ v, v ≠ x.toNat → elimF A4.flags v = elimF s3.flags v := fun v hv => by rw [hE4, ite_eq_right hv]
  have hxl : ∀ l : Lit, IDX l = x → l.toNat < 2 * s3.vars.toNat := fun l hl => by
    rcases (IDX_eq_iff l (LIT x)).mp (by rw [hl, hIL]) with rfl | rfl
    · exact hLt
    · exact hNt
  have hne : ∀ l : Lit, IDX l ≠ x → l ≠ LIT x ∧ l ≠ NOT (LIT x) := fun l hl =>
    ⟨fun e => hl (by rw [e, hIL]), fun e => hl (by rw [e, IDX_NOT, hIL])⟩
  have hIx : ∀ l : Lit, IDX l ≠ x → (IDX l).toNat ≠ x.toNat := fun l hl e => hl (UInt32.toNat_inj.mp e)
  have hbin : ∀ (a : Lit) w, w ∈ ((fvW A4)[a.toNat]!).data.toList → watchIsBinary w = true →
      IDX a ≠ x ∧ IDX (watchLit w) ≠ x ∧ w ∈ ((fv s3).watchesOf a).data.toList := by
    intro a w hw hb
    by_cases ha : IDX a = x
    · rw [(hW _).1 ha] at hw; simp [WVec.empty] at hw
    rw [(hW _).2 ha] at hw
    by_cases hal : a.toNat < 2 * s3.vars.toNat
    · rw [ite_eq_left hal, fvL_data] at hw
      obtain ⟨hw1, hw2⟩ := List.mem_filter.mp hw
      have hke : elimF A4.flags (IDX (watchLit w)).toNat = false := by
        unfold keepW at hw2; rw [hb] at hw2; simpa using hw2
      have hwx : IDX (watchLit w) ≠ x := fun e => by rw [e, hEx] at hke; cases hke
      refine ⟨ha, hwx, ?_⟩
      rw [fv_watchesOf_lo s3 hal, fvL_data]
      refine List.mem_filter.mpr ⟨hw1, ?_⟩
      unfold keepW; rw [hb, ← hEo _ (hIx _ hwx), hke]; rfl
    · rw [ite_eq_right hal] at hw
      have := DV.hiw a (by rw [fv_vars]; omega)
      rw [fv_watchesOf_hi s3 (by omega)] at this
      rw [this] at hw; simp at hw
  have hcnt : ∀ a b : Lit, bcnt ((fvW A4)[a.toNat]!).data.toList b =
      if IDX a = x ∨ IDX b = x then 0 else bcnt ((fv s3).watchesOf a).data.toList b := by
    intro a b
    by_cases ha : IDX a = x
    · rw [(hW _).1 ha, ite_eq_left (Or.inl ha)]; exact bcnt_nil b
    rw [(hW _).2 ha]
    by_cases hb : IDX b = x
    · rw [ite_eq_left (Or.inr hb)]
      split
      · rw [fvL_data]; exact bcnt_filter_elim (by rw [hb]; exact hEx) _
      · rename_i hal
        have := DV.hiw a (by rw [fv_vars]; omega)
        rw [fv_watchesOf_hi s3 (by omega)] at this
        rw [this]; exact bcnt_nil b
    · rw [ite_eq_right (show ¬ (IDX a = x ∨ IDX b = x) by rintro (h | h) <;> contradiction)]
      split
      · rename_i hal
        rw [fvL_data, fv_watchesOf_lo s3 hal, fvL_data]
        exact bcnt_filter_congr (hEo _ (hIx _ hb)) _
      · rename_i hal
        rw [fv_watchesOf_hi s3 (by omega)]
  suffices key : ∀ T : Solver, DI Φ (fun _ => True) s3.propagate true T → T.watches = B4.watches →
      T.arena = B4.arena → T.vars = s3.vars → DI Φ (fun _ => True) s3.propagate true { T with watches := fvW A4 } from
    key _ DZ3 hTw hTa hTv
  intro T DT tW tA tV
  have tWo : ∀ l, T.watchesOf l = B4.watchesOf l := fun l => by unfold watchesOf; rw [tW]
  have tR : T.refsL = B4.refsL := by unfold refsL; rw [tA]
  have tC : ∀ r, T.clauseL r = B4.clauseL r := fun r => by rw [clauseL_eq_litsL, clauseL_eq_litsL, tA]
  have tL : ∀ r, T.LiveRef r ↔ B4.LiveRef r := fun r => by unfold LiveRef; rw [tR, tA]
  have hBR : B4.refsL = (fv s3).refsL := by unfold refsL; rw [gW.chain hlayV]
  refine DT.binChange (fvW A4) ?_ ?_ ?_ ?_ ?_ ?_ (CovP.of trivial)
  · rw [fvW_size, hwat, tW, hBF.wsize]
    show _ = (fvW s3).size
    rw [fvW_size]; simp
  · intro a b ⟨w, hw, hb, hwl⟩
    obtain ⟨ha, hwx, hwV⟩ := hbin a w hw hb
    rw [hwl] at hwx
    have hD : DBin (fv s3) a b := ⟨w, hwV, hb, hwl⟩
    unfold DBin; rw [tWo]
    exact dbk a b hD (hne a ha).1 (hne a ha).2 (hne b hwx).1 (hne b hwx).2
  · intro a b
    show bcnt ((fvW A4)[a.toNat]!).data.toList b = bcnt ((fvW A4)[b.toNat]!).data.toList a
    rw [hcnt a b, hcnt b a]
    by_cases h1 : IDX a = x ∨ IDX b = x
    · rw [ite_eq_left h1, ite_eq_left h1.symm]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.symm)]
      exact DV.bcnt_symm a b
  · intro l hl w hw hnb
    have hl' : l.toNat < 2 * s3.vars.toNat := by rw [tV] at hl; exact hl
    have hw' : w ∈ ((fvW A4)[l.toNat]!).data.toList := hw
    have hlx : IDX l ≠ x := fun e => by
      rw [(hW _).1 e] at hw'; simp [WVec.empty] at hw'
    rw [(hW _).2 hlx, ite_eq_left hl', fvL_data] at hw'
    have hwV : w ∈ ((fv s3).watchesOf l).data.toList := by
      rw [fv_watchesOf_lo s3 hl', fvL_data]
      exact List.mem_filter.mpr ⟨(List.mem_filter.mp hw').1, keepW_large hnb⟩
    obtain ⟨o1, o2, o3⟩ := DV.occ l (by rw [fv_vars]; exact hl') w hwV hnb
    have hr : watchRef w ∈ B4.refsL := by rw [hBR]; exact o1
    refine ⟨by rw [tR]; exact hr, by rw [tA, (gW.flags o1).1]; exact o2, fun hg => ?_⟩
    rw [tA] at hg
    rw [tC, show B4.clauseL (watchRef w) = (fv s3).clauseL (watchRef w) from by
      rw [clauseL_eq_litsL, clauseL_eq_litsL]; exact (gW.size hlayV o1).2.2]
    exact o3 (garbage_back gW o1 hg)
  · intro l hl
    have hl' : 2 * s3.vars.toNat ≤ l.toNat := by rw [tV] at hl; exact hl
    have hlx : IDX l ≠ x := fun e => by have := hxl l e; omega
    show ((fvW A4)[l.toNat]!).data.toList = []
    rw [(hW _).2 hlx, ite_eq_right (by omega)]
    have := DV.hiw l (by rw [fv_vars]; exact hl')
    rwa [fv_watchesOf_hi s3 hl'] at this
  · intro _ r hr hred y hy
    have hrB : B4.LiveRef r := (tL r).mp hr
    obtain ⟨hrV, hcl, hrd⟩ := gset_live hlayV gW hrB
    have hredB : B4.arena.redundant r = false := by rw [← tA]; exact hred
    have hyB : y ∈ B4.clauseL r := by rw [← tC]; exact hy
    have hyx : IDX y ≠ x := by have := hxc.1 r hrB hredB y hyB; rwa [hIL] at this
    have hyV : y ∈ (fv s3).clauseL r := by rw [← hcl]; exact hyB
    have hm := DV.conn rfl r hrV (by rw [← hrd]; exact hredB) y hyV
    have hyl : y.toNat < 2 * s3.vars.toNat := by
      apply Classical.byContradiction; intro h
      have := DV.hiw y (by rw [fv_vars]; omega)
      rw [this] at hm; simp at hm
    show largeWatch r ∈ ((fvW A4)[y.toNat]!).data.toList
    rw [(hW _).2 hyx, ite_eq_left hyl, fvL_data]
    rw [fv_watchesOf_lo s3 hyl, fvL_data] at hm
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp hm).1, keepW_large (largeWatch_not_binary r)⟩

theorem markElim_actF_ne (t : Solver) (x : UInt32) (v : Nat) (hv : v ≠ x.toNat) :
    actF (t.markEliminatedVariable x).flags v = actF t.flags v := by
  have hf : (t.markEliminatedVariable x).flags = (meF t x).flags := by rw [markElim_eq]
  rw [hf]; exact (meF_ne t x v hv).1

theorem fv_extend (s : Solver) : (fv s).extend = s.extend := rfl

/-- The fields of the view after `do_fast_eliminate` read by the coverage argument. -/
theorem fe_facts {s3 : Solver} (DV : DI Φ (fun _ => True) s3.propagate true (fv s3)) {x : UInt32}
    (hx : x.toNat < s3.vars.toNat) (hact : actF s3.flags x.toNat = true)
    (hk : ∀ l, IDX l = x → ∀ w ∈ (s3.watchesOf l).data.toList, keepW s3.flags w = true) :
    (fv (fdwTail s3 x)).vars = (fv s3).vars ∧ (fv (fdwTail s3 x)).exportMap = (fv s3).exportMap ∧
    (fv (fdwTail s3 x)).extend.toList = s3.extend.toList ++ fePushes (fv s3) (LIT x) ∧
    (∀ v, v ≠ x.toNat → nvF (fv s3).flags (fv s3).asg v = false →
      nvF (fv (fdwTail s3 x)).flags (fv (fdwTail s3 x)).asg v = false) ∧
    (∀ e, (fv (fdwTail s3 x)).Imported e ↔ (fv s3).Imported e ∧ e ≠ eOf (fv s3) x) ∧
    (∀ e, e ≠ eOf (fv s3) x → (fv (fdwTail s3 x)).importLit.get! e = (fv s3).importLit.get! e) ∧
    (∀ d, (bv (fv s3)).InIrrDB d → (∀ y ∈ d, IDX y ≠ x) → (bv (fv (fdwTail s3 x))).InIrrDB d) ∧
    (∀ y, (fv s3).RootTrue y → (bv (fv (fdwTail s3 x))).RootTrue y) := by
  have hv30 : s3.vars.toNat < 2 ^ 30 := DV.shd.inv.ws.varsBound
  have hx31 : x.toNat < 2 ^ 31 := by omega
  have hIL : IDX (LIT x) = x := IDX_LIT' x hx31
  have hvL : (fv s3).ValidLit (LIT x) := by unfold ValidLit; rw [hIL]; exact hx
  have hvN : (fv s3).ValidLit (NOT (LIT x)) := by unfold ValidLit; rw [IDX_NOT, hIL]; exact hx
  have hLt : (LIT x).toNat < 2 * s3.vars.toNat := validLit_lt hvL
  have hNt : (NOT (LIT x)).toNat < 2 * s3.vars.toNat := validLit_lt hvN
  have hws : 2 * s3.vars.toNat ≤ s3.watches.size := by
    have := DV.watchesSize; rwa [show (fv s3).watches.size = s3.watches.size from fvW_size s3] at this
  have hlayV : (fv s3).arena.Layout := DV.lay
  have hfs : x.toNat < s3.flags.size := by
    have := DV.shd.act.core.fsize; exact Nat.lt_of_lt_of_le hx this
  obtain ⟨DW, kW, gW, aW, xW, eL, eN, gsrc, dbk, hN2⟩ := weakenPF_spec DV hvL
  obtain ⟨Heq, hac, hfx, hwat⟩ := fdwTail_eq hx31 hLt hNt hk hN2
  simp only [EBKey, Prod.mk.injEq] at kW
  obtain ⟨-, kexp, kil, kib, kasg, kvars, -, -, -, -, -, -, -, -⟩ := kW
  have hIf : (INC! (INC! s3 eliminated) fast_eliminated).flags = s3.flags := rfl
  generalize INC! (INC! s3 eliminated) fast_eliminated = I0 at hac hfx hIf
  have hfs' : x.toNat < I0.flags.size := by rw [hIf]; exact hfs
  have hE4 : ∀ v, elimF (fdwTail s3 x).flags v = if v = x.toNat then true else elimF s3.flags v := fun v => by
    rw [elimF_of_fxS hfx v, markElim_elimF _ x hfs' v, hIf]
  have MI := markElim_imp (Y := weakenPF (fv s3) (LIT x)) DW.shd.imp DW.shd.act.units DW.shd.act.core
    (by rw [kvars]; exact hx) hx31 (by rw [aW]; exact hact)
  obtain ⟨-, -, -, -, -, -, hMimp, -, hMil, -⟩ := MI
  generalize weakenPF (fv s3) (LIT x) = B4 at DW kexp kil kib kasg kvars gW aW xW eL eN gsrc dbk Heq hMimp hMil
  generalize fdwTail s3 x = A4 at Heq hac hfx hwat hE4 ⊢
  have hMv : (B4.markEliminatedVariable x).vars = B4.vars := by
    rw [markElim_eq]; exact (meF_fields B4 x).2.2.2.2.2.2.1
  have hMval : (B4.markEliminatedVariable x).asg.values = B4.asg.values := markElim_asg_values B4 x
  have hMlv : (B4.markEliminatedVariable x).asg.aLevel = B4.asg.aLevel := markElim_aLevel B4 x
  have hMx : (B4.markEliminatedVariable x).exportMap = B4.exportMap := (markElim_fields B4 x).2.2.2.1
  have hMa : (B4.markEliminatedVariable x).arena = B4.arena := (markElim_fields B4 x).2.1
  generalize B4.markEliminatedVariable x = M at hMimp hMil hMv hMval hMlv hMx hMa Heq
  -- the fields of the view
  have hZv : (fv A4).vars = M.vars := by have e := congrArg Solver.vars Heq; exact e
  have hZx : (fv A4).exportMap = M.exportMap := by have e := congrArg Solver.exportMap Heq; exact e
  have hZval : (fv A4).asg.values = M.asg.values := by have e := congrArg (fun t => t.asg.values) Heq; exact e
  have hZlv : (fv A4).asg.aLevel = M.asg.aLevel := by have e := congrArg (fun t => t.asg.aLevel) Heq; exact e
  have hZa : (fv A4).arena = M.arena := by have e := congrArg Solver.arena Heq; exact e
  have hZib : (fv A4).importBits = M.importBits := by have e := congrArg Solver.importBits Heq; exact e
  have hZil : (fv A4).importLit = M.importLit := by have e := congrArg Solver.importLit Heq; exact e
  have hZe : (fv A4).extend.toList = s3.extend.toList ++ fePushes (fv s3) (LIT x) := by
    have e := congrArg (fun t => t.extend.toList) Heq; exact e
  have kval : B4.asg.values = (fv s3).asg.values := by rw [kasg]
  have klv : B4.asg.aLevel = (fv s3).asg.aLevel := by rw [kasg]
  have hA4v : A4.vars = s3.vars := by rw [← fv_vars A4, hZv, hMv, kvars, fv_vars]
  have hW := fdw_w (A := A4) hx31 hwat hA4v hws ⟨hLt, hNt⟩
  have hEo : ∀ v, v ≠ x.toNat → elimF A4.flags v = elimF s3.flags v := fun v hv => by rw [hE4, ite_eq_right hv]
  have hIx : ∀ l : Lit, IDX l ≠ x → (IDX l).toNat ≠ x.toNat := fun l hl e => hl (UInt32.toNat_inj.mp e)
  have hEO : eOf B4 x = eOf (fv s3) x := by
    show (B4.exportMap.get! x.toNat).toNat = ((fv s3).exportMap.get! x.toNat).toNat; rw [kexp]
  refine ⟨by rw [hZv, hMv, kvars], by rw [hZx, hMx, kexp], hZe, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv h
    rw [fv_flags]
    unfold nvF asgF at h ⊢
    rw [hZval, hMval, kval, hac, markElim_actF_ne I0 x v hv, hIf]
    rw [fv_flags] at h; exact h
  · intro e
    have e1 : (fv A4).Imported e ↔ M.Imported e := by unfold Imported; rw [hZib]
    have e2 : B4.Imported e ↔ (fv s3).Imported e := by unfold Imported; rw [kib]
    rw [e1, hMimp e, e2, hEO]
  · intro e he
    rw [hZil, hMil e (by rw [hEO]; exact he), kil]
  · intro d hd hfr
    rcases hd with ⟨r, hr, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
    · have hr1 : r ∈ (fv s3).refsL := hr.1
      have hr' : r ∈ B4.refsL := by unfold refsL; rw [gW.chain hlayV]; exact hr1
      have hgW : B4.arena.garbage r = false := by
        cases e : B4.arena.garbage r
        · rfl
        · exfalso
          rcases gsrc r hr1 e hr.2 with h | h
          · exact hfr _ h hIL
          · exact hfr _ h (by rw [IDX_NOT, hIL])
      have hred' : (fv s3).arena.redundant r = false := hred
      refine Or.inl ⟨r, ⟨?_, ?_⟩, ?_, ?_⟩
      · show r ∈ (fv A4).refsL
        unfold refsL; rw [hZa, hMa]; exact hr'
      · show (fv A4).arena.garbage r = false
        rw [hZa, hMa]; exact hgW
      · show (fv A4).arena.redundant r = false
        rw [hZa, hMa, (gW.flags hr1).1]; exact hred'
      · show (fv s3).clauseL r = (fv A4).clauseL r
        rw [clauseL_eq_litsL, clauseL_eq_litsL, hZa, hMa]; exact (gW.size hlayV hr1).2.2.symm
    · rw [bv_bin] at hab
      have ha := hfr a (by simp)
      have hb := hfr b (by simp)
      refine Or.inr ⟨a, b, (bv_bin _ _ _).mpr ?_, rfl⟩
      obtain ⟨w, hw, hwb, hwl⟩ := hab
      have hva := (DV.dbin ⟨w, hw, hwb, hwl⟩).2.1
      have hal : a.toNat < 2 * s3.vars.toNat := by have := validLit_lt hva; rwa [fv_vars] at this
      refine ⟨w, ?_, hwb, hwl⟩
      show w ∈ ((fvW A4)[a.toNat]!).data.toList
      rw [(hW _).2 ha, ite_eq_left hal, fvL_data]
      rw [fv_watchesOf_lo s3 hal, fvL_data] at hw
      obtain ⟨hw1, hw2⟩ := List.mem_filter.mp hw
      refine List.mem_filter.mpr ⟨hw1, ?_⟩
      unfold keepW at hw2 ⊢
      rw [hwb, hwl] at hw2 ⊢
      rw [hEo _ (hIx _ hb)]; exact hw2
  · intro y hy
    unfold RootTrue IsTrue lvl at hy ⊢
    have e1 : (bv (fv A4)).asg.values = (fv s3).asg.values := by
      show (fv A4).asg.values = _; rw [hZval, hMval, kval]
    have e2 : (bv (fv A4)).asg.aLevel = (fv s3).asg.aLevel := by
      show (fv A4).asg.aLevel = _; rw [hZlv, hMlv, klv]
    rw [e1, e2]; exact hy

end TailDI

end Solver
end LeanKissat
