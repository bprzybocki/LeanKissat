import LeanKissat.Proofs.FastelTailDI

/-!
# The coverage after eliminating the pivot in fast elimination

`do_fast_eliminate` pushes the clauses of the pivot and of its negation on the extension stack (both
blocks, as `weaken_clauses` does in incremental mode). When every pair of clauses of the pivot is
covered (a resolvent is satisfied by the root-level units or subsumed by a clause added to the
formula), the coverage of the input carries over to the view of the result (`fe_cov`).
-/

namespace LeanKissat
namespace Solver

section TailCov
variable {Φ : (Nat → Bool) → Prop}

/-- The coverage step of eliminating `L` by pushing both blocks of its clauses. -/
theorem fe_cov_core {S : Solver → Prop} {P P' : Nat} {V Z : Solver} (D3 : DI Φ S P true V)
    (DZ : DI Φ (fun _ => True) P' true Z) {L : Lit} {Rs : List (List Lit)}
    (hvL : V.ValidLit L) (hun3 : asgF V.asg (IDX L).toNat = false) (hact3 : actF V.flags (IDX L).toNat = true)
    (hZv : Z.vars = V.vars) (hZx : Z.exportMap = V.exportMap)
    (hZnv : ∀ v, v ≠ (IDX L).toNat → nvF V.flags V.asg v = false → nvF Z.flags Z.asg v = false)
    (hZext : Z.extend.toList = V.extend.toList ++ fePushes V L)
    (hZimp : ∀ e, Z.Imported e ↔ V.Imported e ∧ e ≠ eOf V (IDX L))
    (hZil : ∀ e, e ≠ eOf V (IDX L) → Z.importLit.get! e = V.importLit.get! e)
    (hfree : ∀ d, (bv V).InIrrDB d → (∀ y ∈ d, IDX y ≠ IDX L) → (bv Z).InIrrDB d)
    (hRT : ∀ y, V.RootTrue y → (bv Z).RootTrue y)
    (hCov : ∀ w0 ∈ (V.watchesOf L).data.toList, ∀ w1 ∈ (V.watchesOf (NOT L)).data.toList, wlive V w0 →
      wlive V w1 → Cov2 V Rs L (wcl V L w0) (wcl V (NOT L) w1))
    (hRvar : ∀ R ∈ Rs, ∀ y ∈ R, IDX y ≠ IDX L) (hSub : ∀ R ∈ Rs, Sub V R) :
    CovRel (bv V) (bv Z) := by
  have hv30 : V.vars.toNat < 2 ^ 30 := D3.shd.inv.ws.varsBound
  have hc3 : V.Core := D3.core
  have hU3 : UnitsOK V := D3.shd.act.units
  have hA3 : ActF V.flags V.asg V.vars.toNat := D3.shd.act.core
  have hlay := D3.lay
  have hnE3 : elimF V.flags (IDX L).toNat = false := by
    cases e : elimF V.flags (IDX L).toNat
    · rfl
    · have := (hA3.elim _ hvL e).1; rw [hact3] at this; cases this
  have hx0' : 0 < (V.exportMap.get! (IDX L).toNat).toNat := (hU3.1 _ hvL).1
  have hw0 : V.exportLiteral L ≠ 0 := exportLiteral_ne V L hx0'
  obtain ⟨k2, g2, n2, l2⟩ := weakenL_facts D3 hvL
  have hDs1 := ds_facts D3 hvL
  have hpush : fePushes V L = ((wcs L (V.watchesOf L) 0 V).map (eblock (V.exportLiteral L))).flatten ++
      ((wcs (NOT L) ((wS2 V L).watchesOf (NOT L)) 0 (wS2 V L)).map (eblock (-V.exportLiteral L))).flatten := by
    unfold fePushes; rw [exportLiteral_NOT]
  unfold wS2 at hpush
  generalize hs2d : (weakenLoop L false (V.watchesOf L) 0 V).modifyWatches L (fun _ => WVec.empty) = s2'
    at k2 g2 n2 l2 hpush
  have hDs : ∀ D ∈ wcs (NOT L) (s2'.watchesOf (NOT L)) 0 s2',
      ∃ w1 ∈ (V.watchesOf (NOT L)).data.toList, wlive V w1 ∧ D = ecl V (NOT L) w1 := by
    rw [hs2d] at hDs1; exact hDs1
  have hCs := cs_facts D3 hvL
  refine cov_elim (A := bv V) (Z := bv Z) hw0 (wcs L (V.watchesOf L) 0 V) (wcs (NOT L) (s2'.watchesOf (NOT L)) 0 s2')
    false false ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun h => absurd h (by decide))
  · -- the extension stack
    show Z.extend.toList.reverse = Ext.blocks _ _ (Ext.blocks _ _ V.extend.toList.reverse)
    rw [hZext, hpush]
    simp only [List.reverse_append, List.append_assoc]
    rw [blocks_flat, blocks_flat]
  · intro C hC l hl
    obtain ⟨w0, hw, hlw, rfl⟩ := hCs C hC
    obtain ⟨hb, -, hf⟩ := wfacts D3 hvL L (Or.inl rfl) w0 hw hlw
    obtain ⟨y, hy, -, rfl⟩ := ecl_mem_inv hb hl
    exact exportLiteral_ne V y (hU3.1 _ (hf y hy).1).1
  · intro D hD l hl
    obtain ⟨w1, hw, hlw, rfl⟩ := hDs D hD
    obtain ⟨hb, -, hf⟩ := wfacts D3 hvL (NOT L) (Or.inr rfl) w1 hw hlw
    obtain ⟨y, hy, -, rfl⟩ := ecl_mem_inv hb hl
    exact exportLiteral_ne V y (hU3.1 _ (hf y hy).1).1
  · intro D hD l hl
    obtain ⟨w1, hw, hlw, rfl⟩ := hDs D hD
    obtain ⟨hb, -, hf⟩ := wfacts D3 hvL (NOT L) (Or.inr rfl) w1 hw hlw
    obtain ⟨y, hy, hne, rfl⟩ := ecl_mem_inv hb hl
    obtain ⟨f1, f2, f3⟩ := hf y hy
    have hyx : IDX y ≠ IDX L := by have := f3 hne; rwa [IDX_NOT] at this
    have hy0 : 0 < (V.exportMap.get! (IDX y).toNat).toNat := (hU3.1 _ f1).1
    rw [exportLiteral_natAbs V y hy0, exportLiteral_natAbs V L hx0']
    intro e
    apply hyx
    have := exp_inj hU3 hv30 f1 hvL (hA3.elim_of_nv f1 f2) hnE3 (UInt32.toNat_inj.mp e)
    exact UInt32.toNat_inj.mp this
  · intro α b ⟨τ, hτ, hag⟩
    refine ⟨τ, hτ, fun e he => ?_⟩
    have he' : Z.Imported e := he
    have hne : e ≠ (V.exportLiteral L).natAbs := by
      rw [exportLiteral_natAbs V L hx0']
      intro e'; rw [e'] at he'
      exact ((hZimp _).mp he').2 rfl
    show (if e = (V.exportLiteral L).natAbs then b else α e) = _
    rw [ite_eq_right hne]; exact hag e he
  · -- the resolvents
    refine elim_hRC (Z := bv Z) (s2 := V) (s3 := V) (L := L) (Rs := Rs) DZ.shd.act.units DZ.shd.act.core hc3 hZv hZx
      hZnv (fun τ h => ?_) hCov (fun l w _ hw hlw => ⟨hw, hlw, rfl⟩)
      (fun l w hl hw hlw => (wfacts D3 hvL l hl w hw hlw).2.2) hCs hDs
    have hT : ∀ y, V.IsTrue y → τ y = true := fun y hy => h.roots y (hRT y ⟨hy, D3.lvl0 hy⟩)
    refine ⟨hT, fun R hR => ?_, fun y hy => ?_⟩
    · rcases hSub R hR with ⟨y, hy, hyt⟩ | ⟨d, hd, hsub⟩
      · exact ⟨y, hy, hT y hyt⟩
      · obtain ⟨y, hy, hyt⟩ := h.irr d (hfree d hd (fun y hy => hRvar R hR y (hsub y hy)))
        exact ⟨y, hsub y hy, hyt⟩
    · have hn : V.IsTrue (NOT y) := (hc3.valCons (NOT y)).1.mpr (by rw [NOT_NOT]; exact hy)
      have := hT _ hn; rw [h.neg] at this; simpa using this
  · -- the removed clauses
    have hun3' : ¬ V.IsTrue L := fun ht => by
      have := asgF_of_false hc3 ((hc3.valCons L).1.mp ht); rw [IDX_NOT, hun3] at this; simp at this
    have hvN : V.ValidLit (NOT L) := by unfold ValidLit at *; rw [IDX_NOT]; exact hvL
    have hstruct : ∀ d, (bv V).InIrrDB d → (∃ y ∈ d, IDX y = IDX L) → ∃ l, (l = L ∨ l = NOT L) ∧
        ∃ w0 ∈ (V.watchesOf l).data.toList, wlive V w0 ∧ ∀ y ∈ wcl V l w0, y ∈ d := by
      intro d hd ⟨y, hy, hyx⟩
      have hyl := (IDX_eq_iff y L).mp hyx
      rcases hd with ⟨r, hr, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
      · have hr' : V.LiveRef r := hr
        have hy' : y ∈ V.clauseL r := hy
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
    have hcovL : ∀ w0 ∈ (V.watchesOf L).data.toList, wlive V w0 →
        (∃ y ∈ wcl V L w0, y ≠ L ∧ V.IsTrue y) ∨ ecl V L w0 ∈ wcs L (V.watchesOf L) 0 V := by
      intro w0 hw0 hlw
      obtain ⟨k, hk, hkw⟩ := wvec_index hw0
      have := wcs_cover hc3 hlay hun3' (occ_refs D3 hvL) _ 0 V rfl rfl (GSet.refl' _) k hk (Nat.zero_le _)
        (by rw [hkw]; exact hlw)
      rw [hkw] at this; exact this
    have hcovN : ∀ w1 ∈ (V.watchesOf (NOT L)).data.toList, wlive V w1 →
        (∃ y ∈ wcl V (NOT L) w1, y ≠ NOT L ∧ V.IsTrue y) ∨
          ecl V (NOT L) w1 ∈ wcs (NOT L) (s2'.watchesOf (NOT L)) 0 s2' := by
      intro w1 hw1 hlw
      have hasg2 : s2'.asg = V.asg := congrArg (·.2.2.2.2.1) k2
      have hvars2 : s2'.vars = V.vars := congrArg (·.2.2.2.2.2.1) k2
      have hc2 : s2'.Core := core_congr hasg2 hvars2 hc3
      have hlay2 : s2'.arena.Layout := g2.layout hlay
      have hch : s2'.refsL = V.refsL := g2.chain hlay
      have hT2 : ∀ y, s2'.IsTrue y ↔ V.IsTrue y := fun y => by unfold IsTrue; rw [hasg2]
      have hun2 : ¬ s2'.IsTrue (NOT L) := fun h => by
        have h3 := (hT2 _).mp h
        have hf : V.IsFalse L := by have := (hc3.valCons (NOT L)).1.mp h3; rwa [NOT_NOT] at this
        have := asgF_of_false hc3 hf; rw [hun3] at this; simp at this
      have hocc2 : ∀ k (hk : k < (s2'.watchesOf (NOT L)).size), watchIsBinary (s2'.watchesOf (NOT L))[k] = false →
          watchRef (s2'.watchesOf (NOT L))[k] ∈ s2'.refsL := by
        rw [n2, hch]; exact occ_refs D3 hvN
      have hw1' : w1 ∈ (s2'.watchesOf (NOT L)).data.toList := by rw [n2]; exact hw1
      obtain ⟨k, hk, hkw⟩ := wvec_index hw1'
      have hwr : watchIsBinary w1 = false → watchRef w1 ∈ V.refsL := fun hb =>
        (D3.occ (NOT L) (validLit_lt hvN) w1 hw1 hb).1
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
    exact elim_hOld (Z := bv Z) (s3 := V) (L := L) DZ.shd.act.units DZ.shd.act.core hc3 hU3 hv30 hvL hun3 hnE3
      hZv hZx hZnv (fun y hy => D3.lvl0 hy) (fun e he hne => ⟨(hZimp e).mpr ⟨he, hne⟩, hZil e hne⟩)
      (fun τ h d hd hfr => h.irr d (hfree d hd hfr)) (fun τ h y hy => h.roots y (hRT y hy)) hstruct
      (fun l w hl hw hlw => wfacts D3 hvL l hl w hw hlw) hcovL hcovN

/-- The coverage after `do_fast_eliminate`, given that every pair of clauses of the pivot is
  covered. -/
theorem fe_cov {s3 : Solver} (DV : DI Φ (fun _ => True) s3.propagate true (fv s3)) {x : UInt32}
    (hx : x.toNat < s3.vars.toNat) (hact : actF s3.flags x.toNat = true)
    (hk : ∀ l, IDX l = x → ∀ w ∈ (s3.watchesOf l).data.toList, keepW s3.flags w = true)
    {Rs : List (List Lit)}
    (hCov : ∀ w0 ∈ ((fv s3).watchesOf (LIT x)).data.toList, ∀ w1 ∈ ((fv s3).watchesOf (NOT (LIT x))).data.toList,
      wlive (fv s3) w0 → wlive (fv s3) w1 →
        Cov2 (fv s3) Rs (LIT x) (wcl (fv s3) (LIT x) w0) (wcl (fv s3) (NOT (LIT x)) w1))
    (hRvar : ∀ R ∈ Rs, ∀ y ∈ R, IDX y ≠ x) (hSub : ∀ R ∈ Rs, Sub (fv s3) R) :
    CovRel (bv (fv s3)) (bv (fv (fdwTail s3 x))) := by
  have hv30 : s3.vars.toNat < 2 ^ 30 := DV.shd.inv.ws.varsBound
  have hx31 : x.toNat < 2 ^ 31 := by omega
  have hIL : IDX (LIT x) = x := IDX_LIT' x hx31
  have hvL : (fv s3).ValidLit (LIT x) := by unfold ValidLit; rw [hIL]; exact hx
  have DZ := fdwTail_DI DV hx hact hk
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := fe_facts DV hx hact hk
  have hun : asgF (fv s3).asg (IDX (LIT x)).toNat = false := by
    have := asgF_of_unassigned DV.core (DV.unassigned_of_active (v := x) hx hact); exact this
  have hact' : actF (fv s3).flags (IDX (LIT x)).toNat = true := by rw [hIL, fv_flags]; exact hact
  refine fe_cov_core DV DZ hvL hun hact' f1 f2 (fun v hv h => f4 v (by rw [hIL] at hv; exact hv) h)
    (by rw [f3, fv_extend]) (fun e => by rw [hIL]; exact f5 e) (fun e he => f6 e (by rw [hIL] at he; exact he))
    (fun d hd hfr => f7 d hd (fun y hy => by rw [← hIL]; exact hfr y hy)) f8 hCov
    (fun R hR y hy => by rw [hIL]; exact hRvar R hR y hy) hSub

theorem meF_keys (t : Solver) (x : UInt32) :
    (meF t x).propagate = t.propagate ∧ (meF t x).marks = t.marks ∧
    (meF t x).outOfResources = t.outOfResources := by
  unfold meF deactivateVariable
  simp only [setVarFlag]
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem markElim_keys (t : Solver) (x : UInt32) :
    (t.markEliminatedVariable x).propagate = t.propagate ∧ (t.markEliminatedVariable x).marks = t.marks ∧
    (t.markEliminatedVariable x).outOfResources = t.outOfResources := by
  have e1 : (t.markEliminatedVariable x).propagate = (meF t x).propagate := by rw [markElim_eq]
  have e2 : (t.markEliminatedVariable x).marks = (meF t x).marks := by rw [markElim_eq]
  have e3 : (t.markEliminatedVariable x).outOfResources = (meF t x).outOfResources := by rw [markElim_eq]
  obtain ⟨k1, k2, k3⟩ := meF_keys t x
  exact ⟨e1.trans k1, e2.trans k2, e3.trans k3⟩

theorem fv_asg (s : Solver) : (fv s).asg = s.asg := rfl
theorem fv_arena (s : Solver) : (fv s).arena = s.arena := rfl
theorem fv_propagate (s : Solver) : (fv s).propagate = s.propagate := rfl
theorem fv_marks' (s : Solver) : (fv s).marks = s.marks := rfl
theorem fv_oor (s : Solver) : (fv s).outOfResources = s.outOfResources := rfl

/-- The fields of the state after `do_fast_eliminate` read by the invariant of fast elimination. -/
theorem fe_keys {s3 : Solver} (DV : DI Φ (fun _ => True) s3.propagate true (fv s3)) {x : UInt32}
    (hx : x.toNat < s3.vars.toNat)
    (hk : ∀ l, IDX l = x → ∀ w ∈ (s3.watchesOf l).data.toList, keepW s3.flags w = true) :
    (fdwTail s3 x).propagate = s3.propagate ∧ (fdwTail s3 x).marks = s3.marks ∧
    (fdwTail s3 x).outOfResources = s3.outOfResources ∧ (fdwTail s3 x).trailL = s3.trailL ∧
    (∀ y, (fdwTail s3 x).IsTrue y ↔ s3.IsTrue y) ∧
    (∀ r, (fdwTail s3 x).LiveRef r → s3.LiveRef r ∧ (fdwTail s3 x).clauseL r = s3.clauseL r ∧
      (fdwTail s3 x).arena.redundant r = s3.arena.redundant r) := by
  have hv30 : s3.vars.toNat < 2 ^ 30 := DV.shd.inv.ws.varsBound
  have hx31 : x.toNat < 2 ^ 31 := by omega
  have hIL : IDX (LIT x) = x := IDX_LIT' x hx31
  have hvL : (fv s3).ValidLit (LIT x) := by unfold ValidLit; rw [hIL]; exact hx
  have hvN : (fv s3).ValidLit (NOT (LIT x)) := by unfold ValidLit; rw [IDX_NOT, hIL]; exact hx
  have hLt : (LIT x).toNat < 2 * s3.vars.toNat := validLit_lt hvL
  have hNt : (NOT (LIT x)).toNat < 2 * s3.vars.toNat := validLit_lt hvN
  have hlayV : (fv s3).arena.Layout := DV.lay
  obtain ⟨-, kW, gW, -, -, -, -, -, -, hN2⟩ := weakenPF_spec DV hvL
  obtain ⟨Heq, -, -, -⟩ := fdwTail_eq hx31 hLt hNt hk hN2
  simp only [EBKey, Prod.mk.injEq] at kW
  obtain ⟨-, -, -, -, kasg, -, kmarks, kprop, -, koor, -, -, -, -, -⟩ := kW
  have M1 := markElim_keys (weakenPF (fv s3) (LIT x)) x
  have M2 := markElim_trail (weakenPF (fv s3) (LIT x)) x
  have M3 := markElim_asg_values (weakenPF (fv s3) (LIT x)) x
  have M4 := (markElim_fields (weakenPF (fv s3) (LIT x)) x).2.1
  generalize weakenPF (fv s3) (LIT x) = B4 at kasg kmarks kprop koor gW Heq M1 M2 M3 M4
  generalize B4.markEliminatedVariable x = M at Heq M1 M2 M3 M4
  generalize fdwTail s3 x = A4 at Heq ⊢
  have zp : A4.propagate = M.propagate := by have e := congrArg Solver.propagate Heq; exact e
  have zm : A4.marks = M.marks := by have e := congrArg Solver.marks Heq; exact e
  have zo : A4.outOfResources = M.outOfResources := by have e := congrArg Solver.outOfResources Heq; exact e
  have zt : A4.asg.trail = M.asg.trail := by have e := congrArg (fun t => t.asg.trail) Heq; exact e
  have zv : A4.asg.values = M.asg.values := by have e := congrArg (fun t => t.asg.values) Heq; exact e
  have za : A4.arena = M.arena := by have e := congrArg Solver.arena Heq; exact e
  have hLV : ∀ r, (fv s3).LiveRef r ↔ s3.LiveRef r := fun r => by unfold LiveRef refsL; rw [fv_arena]
  refine ⟨by rw [zp, M1.1, kprop, fv_propagate], by rw [zm, M1.2.1, kmarks, fv_marks'],
    by rw [zo, M1.2.2, koor, fv_oor], by unfold trailL; rw [zt, M2, kasg, fv_asg],
    fun y => by unfold IsTrue; rw [zv, M3, kasg, fv_asg], fun r hr => ?_⟩
  have hrB : B4.LiveRef r := by
    have h1 : r ∈ A4.refsL := hr.1
    have h2 : A4.arena.garbage r = false := hr.2
    unfold refsL at h1; rw [za, M4] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨hrV, hcl, hrd⟩ := gset_live hlayV gW hrB
  refine ⟨(hLV r).mp hrV, ?_, ?_⟩
  · rw [clauseL_eq_litsL, clauseL_eq_litsL, za, M4, ← clauseL_eq_litsL, hcl, clauseL_eq_litsL, fv_arena,
      ← clauseL_eq_litsL]
  · rw [za, M4, hrd, fv_arena]

/-- `do_fast_eliminate` keeps the invariant of fast elimination when every pair of clauses of the
  pivot is covered. -/
theorem fdwTail_FA {E s3 : Solver} {T0 : List Lit} (h : FA Φ E T0 s3) {x : UInt32}
    (hx : x.toNat < s3.vars.toNat) (hact : actF s3.flags x.toNat = true)
    (hk : ∀ l, IDX l = x → ∀ w ∈ (s3.watchesOf l).data.toList, keepW s3.flags w = true)
    {Rs : List (List Lit)}
    (hCov : s3.outOfResources = false → ∀ w0 ∈ ((fv s3).watchesOf (LIT x)).data.toList,
      ∀ w1 ∈ ((fv s3).watchesOf (NOT (LIT x))).data.toList, wlive (fv s3) w0 → wlive (fv s3) w1 →
        Cov2 (fv s3) Rs (LIT x) (wcl (fv s3) (LIT x) w0) (wcl (fv s3) (NOT (LIT x)) w1))
    (hRvar : ∀ R ∈ Rs, ∀ y ∈ R, IDX y ≠ x) (hSub : s3.outOfResources = false → ∀ R ∈ Rs, Sub (fv s3) R) :
    FA Φ E T0 (fdwTail s3 x) := by
  have DV : DI Φ (fun _ => True) s3.propagate true (fv s3) := h.di
  obtain ⟨kp, km, ko, kt, kT, kL⟩ := fe_keys DV hx hk
  refine ⟨?_, fun hoor => ?_, ?_, ?_, ?_, ?_⟩
  · rw [kp]; exact fdwTail_DI DV hx hact hk
  · rw [ko] at hoor
    exact (h.cov hoor).trans (fe_cov DV hx hact hk (hCov hoor) hRvar (hSub hoor))
  · intro j; rw [km]; exact h.marks j
  · rw [kp]; exact h.prop
  · rw [kt]; exact h.trail
  · intro r hr hred y hy ht
    obtain ⟨hr3, hcl, hrd⟩ := kL r hr
    rw [kt]
    rw [hcl] at hy
    exact h.ns r hr3 (by rw [← hrd]; exact hred) y hy ((kT y).mp ht)

end TailCov

end Solver
end LeanKissat
