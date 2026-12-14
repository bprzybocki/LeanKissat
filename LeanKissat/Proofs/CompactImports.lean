import LeanKissat.Proofs.CompactMaps

/-!
# The import invariants after compaction

`CmpCtx`: the facts relating the state before compaction, the non-compacting result and the
compacting result. From them: `CmpCtx.importOK`, `CmpCtx.unitsOK` and the input coverage
`CmpCtx.cov`.
-/

namespace LeanKissat
namespace Solver
open Arena

theorem exists_first_fixed (f : U32Vec) : ∀ m, (∃ k < m, fixF f k = true) →
    ∃ k0 < m, fixF f k0 = true ∧ ∀ k < k0, fixF f k = false := by
  intro m
  induction m with
  | zero => intro ⟨k, hk, _⟩; omega
  | succ m ih =>
    intro hex
    by_cases hb : ∃ k < m, fixF f k = true
    · obtain ⟨k0, hk0, h1, h2⟩ := ih hb; exact ⟨k0, by omega, h1, h2⟩
    · obtain ⟨k, hk, hf⟩ := hex
      have hkm : k = m := by
        apply Classical.byContradiction; intro hne; exact hb ⟨k, by omega, hf⟩
      subst hkm
      refine ⟨k, by omega, hf, fun j hj => ?_⟩
      cases e : fixF f j
      · rfl
      · exact absurd ⟨j, hj, e⟩ hb

theorem ff0_spec {f : U32Vec} {n : Nat} (h : anyFixed f n = true) :
    ff0 f n < n ∧ fixF f (ff0 f n) = true ∧ keepV f (ff0 f n) = true := by
  obtain ⟨k0, hk0, h1, h2⟩ := exists_first_fixed f n ((anyFixed_iff f n).mp h)
  have hany : anyFixed f k0 = false := by
    cases e : anyFixed f k0
    · rfl
    · obtain ⟨k, hk, hf⟩ := (anyFixed_iff f _).mp e; rw [h2 k hk] at hf; simp at hf
  rw [find_fixF_of hk0 h1 hany]
  refine ⟨hk0, h1, ?_⟩
  unfold keepV; rw [firstF_of h1 hany]; rfl

theorem newLit_not (f : U32Vec) (x : Lit) : newLit f (NOT x) = NOT (newLit f x) := by
  unfold newLit
  rw [IDX_NOT]
  have hn : NEGATED (NOT x) = !NEGATED x := by
    unfold NEGATED NOT; generalize x = w; cases h' : (w &&& 1 != 0) <;> simp_all <;> bv_k
  rw [hn]
  cases NEGATED x <;> simp [NOT_NOT]

/-- The facts relating the state before compaction `u`, the non-compacting result `a` and the
  compacting result `b`. -/
structure CmpCtx (Φ : (Nat → Bool) → Prop) (u a b : Solver) (M : Lit → Lit) : Prop where
  pre : CmpPre Φ u
  units : UnitsOK u
  maps : BMaps u b
  ren : Ren (compactRen u.flags u.vars.toNat pre.sinv.ws.varsBound M) a b
  ail : a.importLit = u.importLit
  aib : a.importBits = u.importBits
  afx : fxS a.flags = fxS u.flags
  aact : actF a.flags = actF u.flags
  avars : a.vars = u.vars
  acore : a.Core
  aroots : ∀ l, u.RootTrue l → a.RootTrue l
  aact' : ActF a.flags a.asg a.vars.toNat
  aext : a.extend = u.extend
  aExtS : ExtS a
  aEC : EClean a
  aOpt : OptsOK a

section
variable {Φ : (Nat → Bool) → Prop} {u a b : Solver} {M : Lit → Lit} (H : CmpCtx Φ u a b M)
include H

theorem CmpCtx.keep_of_unfixed {e : Nat} (he : b.Imported e)
    (hf : fixF u.flags (IDX (u.importLit.get! e)).toNat = false) : keepV u.flags (IDX (u.importLit.get! e)).toNat = true := by
  obtain ⟨c1, _⟩ := (imported_cases H.pre H.units ((H.maps.imp e).mp he).1).1 hf
  have hxn : (IDX (u.importLit.get! e)).toNat < u.vars.toNat := (H.pre.imp.1 e ((H.maps.imp e).mp he).1).2.1
  have hnd := ((H.maps.imp e).mp he).2 _ hxn
  unfold keepV firstF
  cases ha : actF u.flags (IDX (u.importLit.get! e)).toNat
  · exfalso; apply hnd (by unfold dropV; rw [hf, ha]; rfl) c1
  · rw [hf]; rfl

theorem CmpCtx.il_kept {e : Nat} (he : b.Imported e) (hk : keepV u.flags (IDX (u.importLit.get! e)).toNat = true) :
    b.importLit.get! e = newLit u.flags (u.importLit.get! e) := by
  have hxn : (IDX (u.importLit.get! e)).toNat < u.vars.toNat := (H.pre.imp.1 e ((H.maps.imp e).mp he).1).2.1
  cases hf : fixF u.flags (IDX (u.importLit.get! e)).toNat
  · exact H.maps.unfixed e he hf
  · by_cases hr : u.RootTrue (u.importLit.get! e)
    · rw [H.maps.fixedT e he hf hr, (newLit_mfx H.pre hxn hf hk).1 hr]
    · rw [H.maps.fixedF e he hf hr, (newLit_mfx H.pre hxn hf hk).2 hr]

theorem CmpCtx.vars_b : b.vars.toNat = cntK u.flags u.vars.toNat := H.ren.vars.2

/-- A live external variable whose internal variable is kept or fixed is not the export of a
  dropped variable. -/
theorem CmpCtx.nd_imp {e : Nat} (he : u.Imported e)
    (hkf : keepV u.flags (IDX (u.importLit.get! e)).toNat = true ∨ fixF u.flags (IDX (u.importLit.get! e)).toNat = true) :
    ∀ j < u.vars.toNat, dropV u.flags j = true → (u.exportMap.get! j).toNat ≠ e := by
  intro j hj hd hje
  have el : u.importLit.get! e = LIT (UInt32.ofNat j) := by
    rw [← hje]; exact H.units.1.lit hj (by rw [hje]; exact he)
  have hsm := H.pre.sinv.ws.varsBound
  have hx : (IDX (u.importLit.get! e)).toNat = j := by
    rw [el, IDX_LIT_toNat _ (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega)]
    exact UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  rw [hx] at hkf
  rcases hkf with hk | hf
  · rw [keepV_not_drop hk] at hd; simp at hd
  · unfold dropV at hd; rw [hf] at hd; simp at hd

/-- Root-true literals of kept variables stay root-true. -/
theorem CmpCtx.root_newLit {l : Lit} (hl : (IDX l).toNat < u.vars.toNat) (hk : keepV u.flags (IDX l).toNat = true)
    (hr : u.RootTrue l) : b.RootTrue (newLit u.flags l) := by
  have hKL : (compactRen u.flags u.vars.toNat H.pre.sinv.ws.varsBound M).KL l := ⟨hl, hk⟩
  rw [← rL_compact u.flags u.vars.toNat H.pre.sinv.ws.varsBound M hl]
  have hra := H.aroots l hr
  exact ⟨(H.ren.isTrue_rL hKL).mpr hra.1, by rw [H.ren.lvl_rL hKL]; exact hra.2⟩

/-- `mfixed` is root-true after compaction. -/
theorem CmpCtx.root_mfx (hany : anyFixed u.flags u.vars.toNat = true) : b.RootTrue (mfx u) := by
  have hc := H.pre.sinv.core
  obtain ⟨g1, g2, g3⟩ := ff0_spec hany
  generalize hj : ff0 u.flags u.vars.toNat = j at g1 g2 g3
  have hsm := H.pre.sinv.ws.varsBound
  have hjv : (UInt32.ofNat j).toNat = j := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  have hI : (IDX (LIT (UInt32.ofNat j))).toNat = j := by rw [IDX_LIT_toNat _ (by rw [hjv]; omega), hjv]
  obtain ⟨ha, hl0⟩ := (H.pre.act.fixd _ g1).mp g2
  have hlv : u.lvl (LIT (UInt32.ofNat j)) = 0 := by unfold lvl; rw [hI, hl0]; rfl
  have hlvN : u.lvl (NOT (LIT (UInt32.ofNat j))) = 0 := by unfold lvl; rw [IDX_NOT, hI, hl0]; rfl
  rcases assigned_of_asgF hc (x := LIT (UInt32.ofNat j)) (by rw [hI]; exact ha) with ht | hfl
  · have hr : u.RootTrue (LIT (UInt32.ofNat j)) := ⟨ht, hlv⟩
    have := (newLit_mfx H.pre (by rw [hI]; exact g1) (by rw [hI]; exact g2) (by rw [hI]; exact g3)).1 hr
    rw [← this]; exact H.root_newLit (by rw [hI]; exact g1) (by rw [hI]; exact g3) hr
  · have hr : u.RootTrue (NOT (LIT (UInt32.ofNat j))) :=
      ⟨(hc.valCons (NOT (LIT (UInt32.ofNat j)))).1.mpr (by rw [NOT_NOT]; exact hfl), hlvN⟩
    have hnr : ¬ u.RootTrue (LIT (UInt32.ofNat j)) := fun h' => rootTrue_not hc h' hr
    have := (newLit_mfx H.pre (by rw [hI]; exact g1) (by rw [hI]; exact g2) (by rw [hI]; exact g3)).2 hnr
    have e2 : newLit u.flags (NOT (LIT (UInt32.ofNat j))) = mfx u := by
      unfold newLit at this ⊢
      rw [IDX_NOT]
      have hn1 : NEGATED (NOT (LIT (UInt32.ofNat j))) = !NEGATED (LIT (UInt32.ofNat j)) := by
        unfold NEGATED NOT; generalize LIT (UInt32.ofNat j) = w; cases h' : (w &&& 1 != 0) <;> simp_all <;> bv_k
      rw [hn1]
      cases hN : NEGATED (LIT (UInt32.ofNat j))
      · simp only [hN, Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at this ⊢
        rw [this, NOT_NOT]
      · simp only [hN, Bool.not_true, ite_true, Bool.false_eq_true, ite_false] at this ⊢
        exact NOT_inj this
    rw [← e2]
    exact H.root_newLit (by rw [IDX_NOT, hI]; exact g1) (by rw [IDX_NOT, hI]; exact g3) hr

theorem CmpCtx.idx_lt {e : Nat} (he : b.Imported e) :
    (IDX (b.importLit.get! e)).toNat < b.vars.toNat := by
  rw [H.vars_b]
  have hsm := H.pre.sinv.ws.varsBound
  have hxn : (IDX (u.importLit.get! e)).toNat < u.vars.toNat := (H.pre.imp.1 e ((H.maps.imp e).mp he).1).2.1
  cases hf : fixF u.flags (IDX (u.importLit.get! e)).toNat
  · have hk := H.keep_of_unfixed he hf
    rw [H.il_kept he hk]
    have hc := cntK_lt u.flags hxn hk
    have := cntK_le u.flags u.vars.toNat
    have hc32 : (UInt32.ofNat (cntK u.flags (IDX (u.importLit.get! e)).toNat)).toNat =
        cntK u.flags (IDX (u.importLit.get! e)).toNat := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
    unfold newLit; split
    · rw [IDX_NOT, IDX_LIT_toNat _ (by rw [hc32]; omega), hc32]; exact hc
    · rw [IDX_LIT_toNat _ (by rw [hc32]; omega), hc32]; exact hc
  · have hany : anyFixed u.flags u.vars.toNat = true := (anyFixed_iff _ _).mpr ⟨_, hxn, hf⟩
    obtain ⟨g1, _, g3⟩ := ff0_spec hany
    obtain ⟨m1, m2⟩ := idx_mfx u hsm
    have hc := cntK_lt u.flags g1 g3
    by_cases hr : u.RootTrue (u.importLit.get! e)
    · rw [H.maps.fixedT e he hf hr, m1]; exact hc
    · rw [H.maps.fixedF e he hf hr, m2]; exact hc

theorem CmpCtx.exportOK : ExportOK b := by
  intro v hv
  rw [H.vars_b] at hv
  have hsm := H.pre.sinv.ws.varsBound
  have hEM := H.pre.em
  obtain ⟨g1, g2, g3⟩ := sigV_spec u.flags hv
  generalize hj : sigV u.flags u.vars.toNat v = j at g1 g2 g3
  rw [H.maps.em v hv, hj]
  have hne := hEM.nelim g1 (keepV_not_drop g2)
  have e1 := (H.units.1 j g1).1
  obtain ⟨e2, e3⟩ := H.pre.live g1 hne
  have hnd : ∀ j' < u.vars.toNat, dropV u.flags j' = true → (u.exportMap.get! j').toNat ≠ (u.exportMap.get! j).toNat := by
    intro j' hj' hd he'
    have := hEM.inj j g1 j' hj' hne he'.symm
    subst this; rw [keepV_not_drop g2] at hd; simp at hd
  have hbI : b.Imported (u.exportMap.get! j).toNat := (H.maps.imp _).mpr ⟨e2, hnd⟩
  have hjv : (UInt32.ofNat j).toNat = j := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  have hx : (IDX (u.importLit.get! (u.exportMap.get! j).toNat)).toNat = j := by
    rw [e3, IDX_LIT_toNat _ (by rw [hjv]; omega), hjv]
  refine ⟨e1, Or.inr ⟨hbI, ?_⟩⟩
  rw [H.il_kept hbI (by rw [hx]; exact g2), e3, newLit_LIT _ (by omega), g3]

/-- The extension stack and the values of the eliminated variables are those of `a`. -/
theorem CmpCtx.ext4 : b.extend = u.extend ∧ b.extended = a.extended ∧ b.eliminated = a.eliminated ∧
    b.etrail = a.etrail :=
  ⟨(show b.extend = a.extend by have := congrArg Solver.extend H.ren.strip; exact this).trans H.aext,
    by have := congrArg Solver.extended H.ren.strip; exact this,
    by have := congrArg Solver.eliminated H.ren.strip; exact this,
    by have := congrArg Solver.etrail H.ren.strip; exact this⟩

/-- The external variables on the extension stack are not cleared (their variables are active,
  fixed or eliminated). -/
theorem CmpCtx.ext_nclr {x : Extension} (hx : x ∈ u.extend.toList) :
    ∀ j < u.vars.toNat, clrV u.flags j = true → (u.exportMap.get! j).toNat ≠ x.lit.natAbs := by
  intro j hj hc hje
  have hel : elimF u.flags j = false := by
    unfold clrV at hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc; exact hc.2
  obtain ⟨hi, hl⟩ := H.pre.live hj hel
  rw [hje] at hi hl
  have hsm := H.pre.sinv.ws.varsBound
  have hx' : (IDX (u.importLit.get! x.lit.natAbs)).toNat = j := by
    rw [hl, IDX_LIT_toNat _ (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega)]
    exact UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  have := H.pre.ext x hx hi (by rw [hx']; exact hj)
  rw [hx', H.pre.dropV_nv hj (dropV_of_clrV hc)] at this
  simp at this

/-- The eliminated external variables are those of `u`. -/
theorem CmpCtx.elimImp (e : Nat) : b.ElimImp e ↔ u.ElimImp e := by
  have hb := H.maps.ibit e
  have he := H.maps.elim e
  unfold ImpBit at hb
  unfold ElimImp
  rw [he]
  constructor
  · rintro ⟨a, c⟩; exact ⟨(hb.mp a).1, c⟩
  · rintro ⟨a, c⟩
    refine ⟨hb.mpr ⟨a, fun j hj hc hje => ?_⟩, c⟩
    have hel : elimF u.flags j = false := by
      unfold clrV at hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc; exact hc.2
    have := (H.pre.live hj hel).1; rw [hje] at this
    exact c this.2

theorem CmpCtx.extS : ExtS b := by
  obtain ⟨x1, -, x3, -⟩ := H.ext4
  have hA := H.aExtS
  have hIB : ∀ e, a.ImpBit e ↔ u.ImpBit e := fun e => by unfold ImpBit; rw [H.aib]
  have hEA : ∀ e, a.ElimImp e ↔ u.ElimImp e := fun e => by unfold ElimImp; rw [H.aib]
  refine ⟨fun e he => ?_, fun x hx => ?_, fun x hx hw => ?_, fun e he => ?_, fun e e' he he' hq => ?_,
    fun i hi => ?_, fun e he => hA.bnd e ((hEA e).mpr ((H.elimImp e).mp he)), fun v hv w hw hq => by
      rw [H.vars_b] at hv hw
      have hEM := H.pre.em
      obtain ⟨g1, g2, g3⟩ := sigV_spec u.flags hv
      obtain ⟨k1, -, k3⟩ := sigV_spec u.flags hw
      rw [H.maps.em v hv, H.maps.em w hw] at hq
      have hne := hEM.nelim g1 (keepV_not_drop g2)
      have := hEM.inj _ g1 _ k1 hne (congrArg UInt32.toNat hq)
      rw [← g3, ← k3, this],
    by rw [H.maps.ibsz, H.maps.ilsz, ← H.aib, ← H.ail]; exact hA.bsize⟩
  rotate_right
  · rw [x3] at hi
    obtain ⟨e, he, hq⟩ := hA.surj i hi
    have hu := (hEA e).mp he
    exact ⟨e, (H.elimImp e).mpr hu, by rw [H.maps.eil e hu, ← H.ail]; exact hq⟩
  · rw [H.maps.ilsz, ← H.ail]; exact hA.size e ((hIB e).mpr ((H.maps.ibit e).mp he).1)
  · rw [x1] at hx
    obtain ⟨l1, l2⟩ := hA.lits x (by rw [H.aext]; exact hx)
    exact ⟨l1, (H.maps.ibit _).mpr ⟨(hIB _).mp l2, H.ext_nclr hx⟩⟩
  · rw [x1] at hx
    exact (H.elimImp _).mpr ((hEA _).mp (hA.wit x (by rw [H.aext]; exact hx) hw))
  · have hu := (H.elimImp e).mp he
    rw [H.maps.eil e hu, x3, ← H.ail]; exact hA.pos e ((hEA e).mpr hu)
  · have hu := (H.elimImp e).mp he
    have hu' := (H.elimImp e').mp he'
    rw [H.maps.eil e hu, H.maps.eil e' hu', ← H.ail] at hq
    exact hA.inj e e' ((hEA e).mpr hu) ((hEA e').mpr hu') hq

theorem CmpCtx.eclean : EClean b := by
  obtain ⟨-, x2, x3, x4⟩ := H.ext4
  exact H.aEC.congr x2 x4 x3

theorem CmpCtx.importOK : ImportOK b := by
  refine ⟨fun e he => ⟨?_, H.idx_lt he, ?_⟩, H.exportOK, H.extS, H.eclean,
    H.aOpt.congr (by have := congrArg Solver.options H.ren.strip; exact this)⟩
  · rw [H.maps.ilsz]; exact (H.pre.imp.1 e ((H.maps.imp e).mp he).1).1
  · rw [H.maps.elim]; exact (H.pre.imp.1 e ((H.maps.imp e).mp he).1).2.2

theorem CmpCtx.fixF_b {y : Nat} (hy : y < u.vars.toNat) (hk : keepV u.flags y = true) :
    fixF b.flags (cntK u.flags y) = fixF u.flags y := by
  have hv : cntK u.flags y < (compactRen u.flags u.vars.toNat H.pre.sinv.ws.varsBound M).n' := cntK_lt u.flags hy hk
  have e := H.ren.flags _ hv
  rw [compactRen_σ, sigV_cntK u.flags hy hk] at e
  have e2 : fixF b.flags (cntK u.flags y) = fixF a.flags y := congrArg Prod.fst e.2
  rw [e2]; exact fxK_fix (congrArg Prod.fst H.afx) y

theorem CmpCtx.unitsOK : UnitsOK b := by
  have hc := H.pre.sinv.core
  have hEM := H.pre.em
  refine ⟨H.exportOK, fun i hi => ?_, fun e he => ?_, fun e he => H.units.2.2.2.1 e ((H.maps.imp e).mp he).1,
    by rw [H.maps.emsz, H.vars_b], fun v hv => ?_⟩
  · rw [H.maps.units] at hi ⊢
    generalize hie : (u32ToInt (u.units.get! i)).natAbs = e
    have hf := unit_fixed H.pre H.units hi hie
    obtain ⟨ui1, ui2⟩ := H.units.2.1 i hi
    rw [hie] at ui1
    have hnd : ∀ j < u.vars.toNat, dropV u.flags j = true → (u.exportMap.get! j).toNat ≠ e := by
      intro j hj hd hje
      have el : u.importLit.get! e = LIT (UInt32.ofNat j) := by rw [← hje]; exact H.units.1.lit hj (by rw [hje]; exact ui1)
      have hsm := H.pre.sinv.ws.varsBound
      have hx : (IDX (u.importLit.get! e)).toNat = j := by
        rw [el, IDX_LIT_toNat _ (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega)]
        exact UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
      rw [hx] at hf; unfold dropV at hd; rw [hf] at hd; simp at hd
    have hbI : b.Imported e := (H.maps.imp e).mpr ⟨ui1, hnd⟩
    refine ⟨hbI, ?_⟩
    have hxn : (IDX (u.importLit.get! e)).toNat < u.vars.toNat := (H.pre.imp.1 e ui1).2.1
    have hany : anyFixed u.flags u.vars.toNat = true := (anyFixed_iff _ _).mpr ⟨_, hxn, hf⟩
    have hil : ∀ t : Solver, t.intLit (u32ToInt (u.units.get! i)) =
        if u32ToInt (u.units.get! i) < 0 then NOT (t.importLit.get! e) else t.importLit.get! e := by
      intro t; unfold intLit; dsimp only; rw [hie]
    rw [hil] at ui2 ⊢
    by_cases hneg : u32ToInt (u.units.get! i) < 0
    · rw [ite_eq_left hneg] at ui2 ⊢
      have hnr : ¬ u.RootTrue (u.importLit.get! e) := fun h' => rootTrue_not hc h' ui2
      rw [H.maps.fixedF e hbI hf hnr, NOT_NOT]; exact H.root_mfx hany
    · rw [ite_eq_right hneg] at ui2 ⊢
      rw [H.maps.fixedT e hbI hf ui2]; exact H.root_mfx hany
  · obtain ⟨he1, hnd⟩ := (H.maps.imp e).mp he
    rcases H.units.2.2.1 e he1 with ⟨y, hy, hey, hfy⟩ | ⟨i, hi, hie⟩
    · left
      have hk : keepV u.flags y = true := by
        unfold keepV firstF
        cases ha : actF u.flags y
        · exfalso; apply hnd y hy (by unfold dropV; rw [hfy, ha]; rfl) hey
        · rw [hfy]; rfl
      refine ⟨cntK u.flags y, by rw [H.vars_b]; exact cntK_lt u.flags hy hk, ?_, ?_⟩
      · rw [H.maps.em _ (cntK_lt u.flags hy hk), sigV_cntK u.flags hy hk]; exact hey
      · rw [H.fixF_b hy hk]; exact hfy
    · right; rw [H.maps.units]; exact ⟨i, hi, hie⟩
  · -- the kept variables are not eliminated and export live external variables
    have hRv : v < (compactRen u.flags u.vars.toNat H.pre.sinv.ws.varsBound M).n' := by
      rw [← H.ren.vars.2]; exact hv
    have e := (H.ren.flags _ hRv).2
    rw [compactRen_σ] at e
    have hv' : v < cntK u.flags u.vars.toNat := by rw [← H.vars_b]; exact hv
    obtain ⟨g1, g2, _⟩ := sigV_spec u.flags hv'
    have hne := hEM.nelim g1 (keepV_not_drop g2)
    have e2 : elimF b.flags v = elimF u.flags (sigV u.flags u.vars.toNat v) := by
      rw [show elimF b.flags v = elimF a.flags (sigV u.flags u.vars.toNat v) from congrArg Prod.snd e]
      exact fxK_elim (fxS_fxK H.afx) _
    rw [e2, hne]
    have := (H.exportOK v hv).2
    rcases this with h1 | h1
    · exact ⟨fun h => absurd h (by simp), fun h => absurd h1 (by
        have := ((H.elimImp _).mp h1); rw [H.maps.em v hv'] at this
        exact fun _ => by rw [(H.pre.elink _ g1).mpr this] at hne; simp at hne)⟩
    · exact ⟨fun h => absurd h (by simp), fun h => absurd h (not_elimImp_of_imported h1.1)⟩

theorem CmpCtx.root_newLitA {l : Lit} (hl : (IDX l).toNat < u.vars.toNat) (hk : keepV u.flags (IDX l).toNat = true)
    (hr : a.RootTrue l) : b.RootTrue (newLit u.flags l) := by
  have hKL : (compactRen u.flags u.vars.toNat H.pre.sinv.ws.varsBound M).KL l := ⟨hl, hk⟩
  rw [← rL_compact u.flags u.vars.toNat H.pre.sinv.ws.varsBound M hl]
  exact ⟨(H.ren.isTrue_rL hKL).mpr hr.1, by rw [H.ren.lvl_rL hKL]; exact hr.2⟩

theorem CmpCtx.fix_of_rootA {y : Lit} (hy : (IDX y).toNat < u.vars.toNat) (hr : a.RootTrue y) :
    fixF u.flags (IDX y).toNat = true := by
  have hya : (IDX y).toNat < a.vars.toNat := by rw [H.avars]; exact hy
  have := (H.aact'.fixd _ hya).mpr ⟨asgF_of_true H.acore hr.1, by
    have := hr.2; unfold lvl at this; exact UInt32.toNat_inj.mp (by rw [this]; rfl)⟩
  rw [← fxK_fix (congrArg Prod.fst H.afx)]; exact this

theorem CmpCtx.rootU_of_rootA {y : Lit} (hy : (IDX y).toNat < u.vars.toNat) (hf : fixF u.flags (IDX y).toNat = true)
    (hr : a.RootTrue y) : u.RootTrue y := by
  have hc := H.pre.sinv.core
  obtain ⟨ha, hl0⟩ := (H.pre.act.fixd _ hy).mp hf
  have hlv : u.lvl y = 0 := by unfold lvl; rw [hl0]; rfl
  rcases assigned_of_asgF hc ha with ht | hfl
  · exact ⟨ht, hlv⟩
  · have hnr : u.RootTrue (NOT y) := ⟨(hc.valCons (NOT y)).1.mpr (by rw [NOT_NOT]; exact hfl),
      by unfold lvl; rw [IDX_NOT, hl0]; rfl⟩
    exact absurd (H.aroots _ hnr) (rootTrue_not H.acore hr)

/-- A root-true imported literal of `a` stays root-true in `b`. -/
theorem CmpCtx.root_imp {e : Nat} (he : u.Imported e) (hR : a.RootTrue (u.importLit.get! e)) :
    b.Imported e ∧ b.RootTrue (b.importLit.get! e) := by
  have hxn : (IDX (u.importLit.get! e)).toNat < u.vars.toNat := (H.pre.imp.1 _ he).2.1
  have hfx := H.fix_of_rootA hxn hR
  have hbI : b.Imported e := (H.maps.imp _).mpr ⟨he, H.nd_imp he (Or.inr hfx)⟩
  refine ⟨hbI, ?_⟩
  by_cases hk : keepV u.flags (IDX (u.importLit.get! e)).toNat = true
  · rw [H.il_kept hbI hk]; exact H.root_newLitA hxn hk hR
  · have hRu := H.rootU_of_rootA hxn hfx hR
    have hany : anyFixed u.flags u.vars.toNat = true := (anyFixed_iff _ _).mpr ⟨_, hxn, hfx⟩
    rw [H.maps.fixedT _ hbI hfx hRu]; exact H.root_mfx hany

/-- A root-false imported literal of `a` stays root-false in `b`. -/
theorem CmpCtx.root_impN {e : Nat} (he : u.Imported e) (hR : a.RootTrue (NOT (u.importLit.get! e))) :
    b.Imported e ∧ b.RootTrue (NOT (b.importLit.get! e)) := by
  have hc := H.pre.sinv.core
  have hxn : (IDX (u.importLit.get! e)).toNat < u.vars.toNat := (H.pre.imp.1 _ he).2.1
  have hxn' : (IDX (NOT (u.importLit.get! e))).toNat < u.vars.toNat := by rw [IDX_NOT]; exact hxn
  have hfx := H.fix_of_rootA hxn' hR
  rw [IDX_NOT] at hfx
  have hbI : b.Imported e := (H.maps.imp _).mpr ⟨he, H.nd_imp he (Or.inr hfx)⟩
  refine ⟨hbI, ?_⟩
  by_cases hk : keepV u.flags (IDX (u.importLit.get! e)).toNat = true
  · rw [H.il_kept hbI hk, ← newLit_not]
    exact H.root_newLitA hxn' (by rw [IDX_NOT]; exact hk) hR
  · have hRu := H.rootU_of_rootA hxn' (by rw [IDX_NOT]; exact hfx) hR
    have hany : anyFixed u.flags u.vars.toNat = true := (anyFixed_iff _ _).mpr ⟨_, hxn, hfx⟩
    rw [H.maps.fixedF _ hbI hfx (fun h' => rootTrue_not hc h' hRu), NOT_NOT]; exact H.root_mfx hany

/-- Input coverage carries over from the non-compacting result to the compacting one: an
  assignment of the external variables agreeing with a model of `b` agrees with a model of `a`
  (the variables that are not kept get the values of their external variables). -/
theorem CmpCtx.cov
    (hKA : ∀ x, a.IsTrue x → 0 < a.lvl x → (compactRen u.flags u.vars.toNat H.pre.sinv.ws.varsBound M).KA x)
    (F : Std.Sat.CNF Nat) (hF : CovS F a) : CovS F b := by
  have hc := H.pre.sinv.core
  have hsm := H.pre.sinv.ws.varsBound
  have hext : b.extTop = a.extTop := by
    unfold extTop; rw [show b.extend = a.extend by have := congrArg Solver.extend H.ren.strip; exact this]
  unfold CovS at hF ⊢
  rw [hext]
  refine hF.mono (fun α hα => ?_)
  obtain ⟨τ', hτ', hag⟩ := hα
  have hIa : ∀ e, a.Imported e ↔ u.Imported e := fun e => by unfold Imported; rw [H.aib]
  -- the irredundant clauses of `a` are renamed irredundant clauses of `b`
  have hirr : ∀ d, a.InIrrDB d → (∀ z ∈ d, (compactRen u.flags u.vars.toNat H.pre.sinv.ws.varsBound M).KA z) ∧
      b.InIrrDB (d.map (compactRen u.flags u.vars.toNat H.pre.sinv.ws.varsBound M).rL) := by
    intro d hd
    rcases hd with ⟨r, hlive, hred, rfl⟩ | ⟨x, y, hxy, rfl⟩
    · refine ⟨fun z hz => H.ren.clK hlive.1 z hz, ?_⟩
      rw [← H.ren.clauseL hlive.1]
      refine Or.inl ⟨r, (H.ren.liveRef r).mpr hlive, ?_, rfl⟩
      obtain ⟨c0, _⟩ := H.ren.arena.cl r hlive.1
      rw [← redundant_of_word0 c0.symm]; exact hred
    · have hxK : (compactRen u.flags u.vars.toNat H.pre.sinv.ws.varsBound M).KA x := by
        apply Classical.byContradiction; intro hn
        have := H.ren.entA x hn
        unfold BinWatched at hxy; rw [this] at hxy; simp at hxy
      have hxl := RenMap.rL_lt _ hxK.kl
      have hyK : (compactRen u.flags u.vars.toNat H.pre.sinv.ws.varsBound M).KA y := by
        have := H.ren.entK _ hxl (.bin y) (by rw [RenMap.sL_rL _ hxK.kl]; exact hxy)
        exact this
      refine ⟨fun z hz => ?_, Or.inr ⟨_, _, (H.ren.binWatched _ _).mpr ⟨hxl, y, by rw [RenMap.sL_rL _ hxK.kl]; exact hxy, rfl⟩, rfl⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hxK
      · exact hyK
  classical
  let R := compactRen u.flags u.vars.toNat H.pre.sinv.ws.varsBound M
  let τ : Lit → Bool := fun x =>
    if R.KA x then τ' (R.rL x)
    else if a.IsTrue x then true else if a.IsTrue (NOT x) then false
    else if NEGATED x then !α (u.exportMap.get! (IDX x).toNat).toNat else α (u.exportMap.get! (IDX x).toNat).toNat
  have hvc := H.acore.valCons
  have hτ : TauOK a τ := by
    refine ⟨fun x => ?_, fun d hd => ?_, fun x hx => ?_⟩
    · by_cases hk : R.KA x
      · have hk' : R.KA (NOT x) := (RenMap.KA_not R).mpr hk
        simp only [τ, hk, hk', ite_true]
        rw [RenMap.rL_not _ hk.kl, hτ'.neg]
      · have hk' : ¬ R.KA (NOT x) := fun h => hk ((RenMap.KA_not R).mp h)
        simp only [τ, hk, hk', ite_false, NOT_NOT]
        by_cases h1 : a.IsTrue x
        · have h2 : ¬ a.IsTrue (NOT x) := fun h => (hvc x).2 ⟨h1, by
            have := (hvc (NOT x)).1.mp h; rwa [NOT_NOT] at this⟩
          simp [h1, h2]
        · by_cases h2 : a.IsTrue (NOT x)
          · simp [h1, h2]
          · simp only [h1, h2, ite_false, IDX_NOT, NEGATED_NOT']
            cases NEGATED x <;> simp
    · obtain ⟨hK, hb⟩ := hirr d hd
      obtain ⟨y, hy, hty⟩ := hτ'.irr _ hb
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      have hkz : R.KA z := hK z hz
      exact ⟨z, hz, by simp only [τ, hkz, ite_true]; exact hty⟩
    · have hfx : ¬ R.KA x := by
        intro hk
        have hxn : (IDX x).toNat < u.vars.toNat := hk.kl.1
        have := H.fix_of_rootA hxn hx
        exact hk.2 (by show fixF u.flags (IDX x).toNat = true; exact this)
      simp only [τ, hfx, ite_false, hx.1, ite_true]
  refine ⟨τ, hτ, fun e he' => ?_⟩
  have he : u.Imported e := (hIa e).mp he'
  show α e = τ (a.importLit.get! e)
  rw [H.ail]
  generalize hxe : u.importLit.get! e = x
  have hxn : (IDX x).toNat < u.vars.toNat := by rw [← hxe]; exact (H.pre.imp.1 e he).2.1
  by_cases hk : R.KA x
  · simp only [τ, hk, ite_true]
    have hk2 : keepV u.flags (IDX x).toNat = true := hk.kl.2
    have hbI : b.Imported e := (H.maps.imp _).mpr ⟨he, H.nd_imp he (Or.inl (by rw [hxe]; exact hk2))⟩
    rw [hag e hbI, H.il_kept hbI (by rw [hxe]; exact hk2), hxe, ← rL_compact _ _ _ _ hxn]
  · simp only [τ, hk, ite_false]
    by_cases h1 : a.IsTrue x
    · simp only [h1, ite_true]
      have hlv : a.lvl x = 0 := by
        apply Classical.byContradiction; intro hne
        exact hk (hKA _ h1 (by omega))
      obtain ⟨hbI, hbR⟩ := H.root_imp he (by rw [hxe]; exact ⟨h1, hlv⟩)
      rw [hag e hbI]; exact hτ'.roots _ hbR
    · simp only [h1, ite_false]
      by_cases h2 : a.IsTrue (NOT x)
      · simp only [h2, ite_true]
        have hlv : a.lvl (NOT x) = 0 := by
          apply Classical.byContradiction; intro hne
          exact hk ((RenMap.KA_not R).mp (hKA _ h2 (by omega)))
        obtain ⟨hbI, hbR⟩ := H.root_impN he (by rw [hxe]; exact ⟨h2, hlv⟩)
        rw [hag e hbI]
        have := hτ'.roots _ hbR; rw [hτ'.neg] at this; simpa using this
      · simp only [h2, ite_false]
        -- an unassigned imported variable is exported by its own (positive) internal literal
        rcases H.units.2.2.1 e he with ⟨y, hy, hey, _⟩ | ⟨i, hi, hie⟩
        · have el : x = LIT (UInt32.ofNat y) := by
            rw [← hxe, ← hey]; exact H.units.1.lit hy (by rw [hey]; exact he)
          have hI : (IDX x).toNat = y := by
            rw [el, IDX_LIT_toNat _ (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega)]
            exact UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
          rw [el, NEGATED_LIT', ← el, hI, hey]; rfl
        · exfalso
          have hr := H.aroots _ (H.units.2.1 i hi).2
          unfold intLit at hr; dsimp only at hr; rw [hie, hxe] at hr
          split at hr
          · exact h2 hr.1
          · exact h1 hr.1

end


end Solver
end LeanKissat
