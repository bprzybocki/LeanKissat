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
  obtain ⟨e1, e2, e3⟩ := H.units.1 j g1
  have hnd : ∀ j' < u.vars.toNat, dropV u.flags j' = true → (u.exportMap.get! j').toNat ≠ (u.exportMap.get! j).toNat := by
    intro j' hj' hd he'
    have := hEM.inj j' hj' j g1 he'
    subst this; rw [keepV_not_drop g2] at hd; simp at hd
  have hbI : b.Imported (u.exportMap.get! j).toNat := (H.maps.imp _).mpr ⟨e2, hnd⟩
  have hjv : (UInt32.ofNat j).toNat = j := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  have hx : (IDX (u.importLit.get! (u.exportMap.get! j).toNat)).toNat = j := by
    rw [e3, IDX_LIT_toNat _ (by rw [hjv]; omega), hjv]
  refine ⟨e1, hbI, ?_⟩
  rw [H.il_kept hbI (by rw [hx]; exact g2), e3, newLit_LIT _ (by omega), g3]

theorem CmpCtx.importOK : ImportOK b := by
  refine ⟨fun e he => ⟨?_, H.idx_lt he, ?_⟩, H.exportOK⟩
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
    by rw [H.maps.emsz, H.vars_b]⟩
  · rw [H.maps.units] at hi ⊢
    generalize hie : (u32ToInt (u.units.get! i)).natAbs = e
    have hf := unit_fixed H.pre H.units hi hie
    obtain ⟨ui1, ui2⟩ := H.units.2.1 i hi
    rw [hie] at ui1
    have hnd : ∀ j < u.vars.toNat, dropV u.flags j = true → (u.exportMap.get! j).toNat ≠ e := by
      intro j hj hd hje
      have el : u.importLit.get! e = LIT (UInt32.ofNat j) := by rw [← hje]; exact (H.units.1 j hj).2.2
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

/-- Input coverage carries over from the non-compacting result to the compacting one. -/
theorem CmpCtx.cov (hUa : UnitsOK a)
    (hKA : ∀ x, a.IsTrue x → 0 < a.lvl x → (compactRen u.flags u.vars.toNat H.pre.sinv.ws.varsBound M).KA x)
    (F : Std.Sat.CNF Nat) (hF : CovS F a) : CovS F b := by
  have hc := H.pre.sinv.core
  have hEM := H.pre.em
  have hIa : ∀ e, a.Imported e ↔ u.Imported e := fun e => by unfold Imported; rw [H.aib]
  have hCa : ∀ l, a.cnfLit l = u.cnfLit l := fun l => by unfold cnfLit; rw [H.ail]
  have hcnf : ∀ l, u.cnfLit l = (if l.2 then u.importLit.get! (l.1 + 1) else NOT (u.importLit.get! (l.1 + 1))) :=
    fun _ => rfl
  have hcnfb : ∀ l, b.cnfLit l = (if l.2 then b.importLit.get! (l.1 + 1) else NOT (b.importLit.get! (l.1 + 1))) :=
    fun _ => rfl
  have hidxc : ∀ l, IDX (u.cnfLit l) = IDX (u.importLit.get! (l.1 + 1)) := fun l => by
    rw [hcnf]; split
    · rfl
    · rw [IDX_NOT]
  -- not the export of a dropped variable
  have hnd : ∀ l, u.Imported (l.1 + 1) → keepV u.flags (IDX (u.cnfLit l)).toNat = true ∨
      fixF u.flags (IDX (u.cnfLit l)).toNat = true →
      ∀ j < u.vars.toNat, dropV u.flags j = true → (u.exportMap.get! j).toNat ≠ l.1 + 1 := by
    intro l he hkf j hj hd hje
    have el : u.importLit.get! (l.1 + 1) = LIT (UInt32.ofNat j) := by rw [← hje]; exact (H.units.1 j hj).2.2
    have hsm := H.pre.sinv.ws.varsBound
    have hx : (IDX (u.cnfLit l)).toNat = j := by
      rw [hidxc, el, IDX_LIT_toNat _ (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega)]
      exact UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
    rw [hx] at hkf
    rcases hkf with hk | hf
    · rw [keepV_not_drop hk] at hd; simp at hd
    · unfold dropV at hd; rw [hf] at hd; simp at hd
  -- a kept imported literal maps to its new literal
  have hkept : ∀ l, b.Imported (l.1 + 1) → keepV u.flags (IDX (u.cnfLit l)).toNat = true →
      b.cnfLit l = newLit u.flags (u.cnfLit l) := by
    intro l hb hk
    rw [hidxc] at hk
    rw [hcnfb, H.il_kept hb hk, hcnf]
    split
    · rfl
    · rw [newLit_not]
  -- a root-true imported literal stays root-true
  have hroot : ∀ l, a.Imported (l.1 + 1) → a.RootTrue (a.cnfLit l) →
      b.Imported (l.1 + 1) ∧ b.RootTrue (b.cnfLit l) := by
    intro l hIl hRl
    rw [hIa] at hIl; rw [hCa] at hRl
    have hxn : (IDX (u.cnfLit l)).toNat < u.vars.toNat := by rw [hidxc]; exact (H.pre.imp.1 _ hIl).2.1
    have hfx := H.fix_of_rootA hxn hRl
    have hbI : b.Imported (l.1 + 1) := (H.maps.imp _).mpr ⟨hIl, hnd l hIl (Or.inr hfx)⟩
    refine ⟨hbI, ?_⟩
    by_cases hk : keepV u.flags (IDX (u.cnfLit l)).toNat = true
    · rw [hkept l hbI hk]; exact H.root_newLitA hxn hk hRl
    · have hRu := H.rootU_of_rootA hxn hfx hRl
      have hany : anyFixed u.flags u.vars.toNat = true := (anyFixed_iff _ _).mpr ⟨_, hxn, hfx⟩
      rw [hidxc] at hfx
      rw [hcnfb]
      rw [hcnf] at hRu
      split
      · rename_i hpos
        rw [ite_eq_left hpos] at hRu
        rw [H.maps.fixedT _ hbI hfx hRu]; exact H.root_mfx hany
      · rename_i hpos
        rw [ite_eq_right hpos] at hRu
        rw [H.maps.fixedF _ hbI hfx (fun h' => rootTrue_not hc h' hRu), NOT_NOT]; exact H.root_mfx hany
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
  intro c hcF
  by_cases htc : ∃ v, (v, true) ∈ c.literals ∧ (v, false) ∈ c.literals
  · exact Or.inl htc
  rcases hF c hcF with ht | h2
  · exact absurd ht htc
  right
  intro τ' hτ'
  classical
  let R := compactRen u.flags u.vars.toNat H.pre.sinv.ws.varsBound M
  let inC : Lit → Prop := fun x => ∃ l ∈ c.literals, a.Imported (l.1 + 1) ∧ a.cnfLit l = x
  let τ : Lit → Bool := fun x =>
    if R.KA x then τ' (R.rL x)
    else if a.IsTrue x then true else if a.IsTrue (NOT x) then false
    else if inC x then false else if inC (NOT x) then true else NEGATED x
  have hvc := H.acore.valCons
  -- an unassigned literal and its negation are not both literals of the clause
  have hnc : ∀ x, ¬ a.IsTrue x → ¬ a.IsTrue (NOT x) → inC x → ¬ inC (NOT x) := by
    rintro x h1 h2 ⟨l1, hl1, hi1, e1⟩ ⟨l2, hl2, hi2, e2⟩
    have hsm : a.vars.toNat < 2 ^ 30 := by rw [H.avars]; exact H.pre.sinv.ws.varsBound
    obtain ⟨he, hs⟩ := cnfLit_compl hUa hsm hi1 hi2 (by rw [e2, e1]) (by rw [e1]; exact ⟨h1, h2⟩)
    apply htc
    cases e3 : l1.2
    · have : l2.2 = true := by revert hs; rw [e3]; cases l2.2 <;> simp
      refine ⟨l1.1, ?_, ?_⟩
      · rw [he]; have : l2 = (l2.1, true) := by rw [← this]
        rw [this] at hl2; exact hl2
      · have : l1 = (l1.1, false) := by rw [← e3]
        rw [this] at hl1; exact hl1
    · have : l2.2 = false := by revert hs; rw [e3]; cases l2.2 <;> simp
      refine ⟨l1.1, ?_, ?_⟩
      · have : l1 = (l1.1, true) := by rw [← e3]
        rw [this] at hl1; exact hl1
      · rw [he]; have : l2 = (l2.1, false) := by rw [← this]
        rw [this] at hl2; exact hl2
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
          · simp only [h1, h2, ite_false]
            by_cases h3 : inC x
            · have h4 := hnc x h1 h2 h3
              simp [h3, h4]
            · by_cases h4 : inC (NOT x)
              · simp [h3, h4]
              · simp only [h3, h4, ite_false]; exact NEGATED_NOT' x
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
  obtain ⟨l, hl, hi, hτl⟩ := h2 τ hτ
  by_cases hk : R.KA (a.cnfLit l)
  · simp only [τ, hk, ite_true] at hτl
    have hKL := hk.kl
    have hzn : (IDX (a.cnfLit l)).toNat < u.vars.toNat := hKL.1
    rw [hIa] at hi
    rw [hCa] at hKL hzn hτl
    have hk2 : keepV u.flags (IDX (u.cnfLit l)).toNat = true := hKL.2
    have hbI : b.Imported (l.1 + 1) := (H.maps.imp _).mpr ⟨hi, hnd l hi (Or.inl hk2)⟩
    refine ⟨l, hl, hbI, ?_⟩
    rw [hkept l hbI hk2, ← rL_compact _ _ _ _ hzn]; exact hτl
  · simp only [τ, hk, ite_false] at hτl
    by_cases h1 : a.IsTrue (a.cnfLit l)
    · have hlv : a.lvl (a.cnfLit l) = 0 := by
        apply Classical.byContradiction; intro hne
        exact hk (hKA _ h1 (by omega))
      obtain ⟨hbI, hbR⟩ := hroot l hi ⟨h1, hlv⟩
      exact ⟨l, hl, hbI, hτ'.roots _ hbR⟩
    · simp only [h1, ite_false] at hτl
      by_cases h2 : a.IsTrue (NOT (a.cnfLit l))
      · simp [h2] at hτl
      · have hin : inC (a.cnfLit l) := ⟨l, hl, hi, rfl⟩
        simp [h2, hin] at hτl

end


end Solver
end LeanKissat
