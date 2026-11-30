import LeanKissat.Proofs.SubstRE

/-!
# The coverage of a substitution round

An assignment satisfying the state after the round, extended by the equivalences on the extension
stack, gives an assignment satisfying the state before (`gs_back`): every literal takes the value of
its representative.
-/

namespace LeanKissat
namespace Solver

section Lits

theorem lit_cases (l : Lit) : (NEGATED l = false ∧ l = LIT (IDX l)) ∨ (NEGATED l = true ∧ l = NOT (LIT (IDX l))) := by
  unfold NEGATED LIT IDX NOT
  by_cases h : l &&& 1 = 0
  · left; refine ⟨by simp [h], ?_⟩; revert h; bv_k
  · right; refine ⟨by simp [h], ?_⟩; revert h; bv_k

/-- The value of the external literal of `l` under an assignment agreeing with `τ` on its
  variable. -/
theorem tval_export {s : Solver} {τ : Lit → Bool} (hneg : ∀ x, τ (NOT x) = !τ x) {α : Nat → Bool} (l : Lit)
    (h0 : 0 < (s.exportMap.get! (IDX l).toNat).toNat)
    (hα : α (s.exportMap.get! (IDX l).toNat).toNat = τ (LIT (IDX l))) :
    Ext.tval α (s.exportLiteral l) = τ l := by
  generalize hE : s.exportMap.get! (IDX l).toNat = E at h0 hα
  have hx : s.exportLiteral l = if NEGATED l then -(E.toNat : Int) else (E.toNat : Int) := by
    unfold exportLiteral; dsimp only; rw [hE]
    have hE0 : (E == 0) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; intro e; rw [e] at h0; simp at h0
    rw [hE0]; rfl
  rw [hx]
  unfold Ext.tval
  rcases lit_cases l with ⟨hn, hl⟩ | ⟨hn, hl⟩
  · rw [hn]; simp only [Bool.false_eq_true, ite_false]
    have : ¬ ((E.toNat : Int) < 0) := by omega
    rw [ite_eq_right this, Int.natAbs_natCast, hα, ← hl]
  · rw [hn]; simp only [ite_true]
    have : (-(E.toNat : Int)) < 0 := by omega
    rw [ite_eq_left this, Int.natAbs_neg, Int.natAbs_natCast, hα]
    conv => rhs; rw [hl]
    rw [hneg]

/-- New true literals of an assignment extension satisfy `P`. -/
theorem asgExt_true {P : Lit → Prop} {s t : Solver} (hc : t.Core) (h : AsgExt P s.asg t.asg) {x : Lit}
    (hx : t.IsTrue x) : s.IsTrue x ∨ P x := by
  by_cases e : t.asg.values.get! x.toNat = s.asg.values.get! x.toNat
  · left; unfold IsTrue at hx ⊢; rw [← e]; exact hx
  · obtain ⟨ext, hext, hP, hv⟩ := h
    obtain ⟨y, hy, hxy⟩ := hv _ e
    have hyt : t.IsTrue y := hc.trailTrue y (by unfold trailL; rw [hext]; exact List.mem_append_right _ hy)
    rcases hxy with h1 | h1
    · right; rw [show x = y from UInt32.toNat_inj.mp h1]; exact hP y hy
    · exfalso
      have hxN : x = NOT y := UInt32.toNat_inj.mp h1
      rw [hxN] at hx
      exact (hc.valCons y).2 ⟨hyt, by have := (hc.valCons (NOT y)).1.mp hx; rwa [NOT_NOT] at this⟩

end Lits

section Round
variable {Φ : (Nat → Bool) → Prop}

/-- The facts on the states of a substitution round used by the coverage argument: `s1` after
  `determine_representatives`, `s2` after `substitute_binaries`, `s3` after `substitute_clauses` and
  `s4` after `remove_representative_equivalences` (eliminating the variables of `e`). -/
structure RoundF (Φ : (Nat → Bool) → Prop) (s1 s2 s3 s4 : Solver) (repr : Array UInt32) (e : Array Bool) : Prop where
  rep : RepOK Φ s1 (2 * s1.vars.toNat) repr
  repv : ∀ l : Lit, l.toNat < 2 * s1.vars.toNat → rpA repr l ≠ l →
    e[(IDX l).toNat]! = true ∨ s1.RootTrue l ∨ s1.RootTrue (NOT l)
  esz : e.size = s1.vars.toNat
  eun : ∀ j < e.size, e[j]! = true → asgF s1.asg j = false
  eact : ∀ j < e.size, e[j]! = true → actF s1.flags j = true
  A1 : ActF s1.flags s1.asg s1.vars.toNat
  core1 : s1.Core
  lev1 : s1.LevelOK
  l01 : s1.level = 0
  U1 : UnitsOK s1
  imp1 : ImportOK s1
  v30 : s1.vars.toNat < 2 ^ 30
  live1 : ∀ r, s1.LiveRef r → ∀ x ∈ s1.clauseL r, x.toNat < 2 * s1.vars.toNat
  bin1 : ∀ l o, s1.BinWatched l o → l.toNat < 2 * s1.vars.toNat ∧ o.toNat < 2 * s1.vars.toNat
  tvalid : ∀ x, s1.IsTrue x → x.toNat < 2 * s1.vars.toNat
  sbArena : s2.arena = s1.arena
  sbBin : ∀ a b, s2.BinWatched a b ↔ a.toNat < 2 * s1.vars.toNat ∧
    ∃ l o, s1.BinWatched l o ∧ rpA repr l = a ∧ keepO repr l o = some b
  sbUnit : ∀ l o, s1.BinWatched l o → rpA repr o = rpA repr l → s2.RootTrue (rpA repr l)
  sbRoot : ∀ x, s1.RootTrue x → s2.RootTrue x
  sbAsg : AsgExt (fun x => x.toNat < 2 * s1.vars.toNat ∧ rpA repr x = x) s1.asg s2.asg
  core2 : s2.Core
  lev2 : s2.LevelOK
  l02 : s2.level = 0
  sbImap : IMap s2 s1
  sbExp : s2.exportMap = s1.exportMap
  sc : SCRes Φ s2 repr s3
  scExp : s3.exportMap = s2.exportMap
  re : REInv Φ s3 repr e e.size s4
  ctx : RECtx Φ s3 repr e

theorem tauOK_congr {s t : Solver} (ha : t.arena = s.arena) (hw : t.watches = s.watches)
    (hv : t.asg.values = s.asg.values) (hl : t.asg.aLevel = s.asg.aLevel) {τ : Lit → Bool} (h : TauOK t τ) :
    TauOK s τ := by
  refine ⟨h.neg, fun d hd => h.irr d ?_, fun x hx => h.roots x ?_⟩
  · unfold InIrrDB LiveRef refsL clauseL BinWatched entries watchesOf at hd ⊢; rw [ha, hw]; exact hd
  · unfold RootTrue IsTrue lvl at hx ⊢; rw [hv, hl]; exact hx

theorem tval_exportLIT (s : Solver) (x : UInt32) (hx : x.toNat < 2 ^ 31) (h0 : 0 < eOf s x) (α : Nat → Bool) :
    Ext.tval α (s.exportLiteral (LIT x)) = α (eOf s x) := by
  have hab := exportLiteral_LIT s x hx h0
  have hpos : ¬ s.exportLiteral (LIT x) < 0 := by
    unfold exportLiteral; rw [IDX_LIT' x hx, NEGATED_LIT']; dsimp only; split <;> simp
  unfold Ext.tval; rw [ite_eq_right hpos, hab]

theorem rootTrue_of_true {s : Solver} (hL : s.LevelOK) (h0 : s.level = 0) {x : Lit} (h : s.IsTrue x) : s.RootTrue x :=
  ⟨h, by have := hL.trueLe x h; rw [h0] at this; simpa using this⟩

/-- An assignment satisfying the state after the round with the equivalences of the eliminated
  variables satisfies the state before. -/
theorem gs_back {s1 s2 s3 s4 : Solver} {repr : Array UInt32} {e : Array Bool} (h : RoundF Φ s1 s2 s3 s4 repr e) :
    ∀ α, HC s3 repr e 0 (GS s4) α → GS s1 α := by
  intro α ⟨⟨τ, hτ4, hag⟩, hc⟩
  obtain ⟨Fa, Fw, Fv, -, -, Fval, -, Fexp, -, Flev, -⟩ := stR_fields h.re.fr
  have hτ : TauOK s3 τ := tauOK_congr Fa Fw Fval Flev hτ4
  have hR := h.rep
  -- roots carry over from `s1` to `s3`
  have R13 : ∀ x, s1.RootTrue x → s3.RootTrue x := fun x hx => h.sc.roots x (h.sbRoot x hx)
  have Rrep : ∀ x : Lit, x.toNat < 2 * s1.vars.toNat → s1.RootTrue x → τ (rpA repr x) = true := fun x hx hr =>
    hτ.roots _ (R13 _ (rootTrue_of_true h.lev1 h.l01 (hR.tru x hx hr.1)))
  -- the values of a literal and its representative
  have hneg := hτ.neg
  have hev : (2 * s1.vars.toNat) % 2 = 0 := by omega
  let τ' : Lit → Bool := fun l => if l.toNat < 2 * s1.vars.toNat then τ (rpA repr l) else τ l
  have hτ'lt : ∀ l : Lit, l.toNat < 2 * s1.vars.toNat → τ' l = τ (rpA repr l) := fun l hl => by
    show (if _ then _ else _) = _; rw [ite_eq_left hl]
  have heq : ∀ l : Lit, l.toNat < 2 * s1.vars.toNat → e[(IDX l).toNat]! = false → τ (rpA repr l) = τ l := by
    intro l hl hne
    by_cases hr : rpA repr l = l
    · rw [hr]
    · rcases h.repv l hl hr with h1 | h1 | h1
      · rw [h1] at hne; simp at hne
      · rw [Rrep l hl h1, hτ.roots _ (R13 _ h1)]
      · have hnl := not_lt_even hev hl
        have a1 := Rrep _ hnl h1
        rw [hR.dual l hl, hneg] at a1
        have a2 := hτ.roots _ (R13 _ h1)
        rw [hneg] at a2
        simp at a1 a2; rw [a1, a2]
  refine ⟨τ', ⟨fun x => ?_, fun d hd => ?_, fun x hx => ?_⟩, fun e' he' => ?_⟩
  · by_cases hx : x.toNat < 2 * s1.vars.toNat
    · rw [hτ'lt _ (not_lt_even hev hx), hτ'lt x hx, hR.dual x hx, hneg]
    · have hnx : ¬ (NOT x).toNat < 2 * s1.vars.toNat := by
        intro h'; have := not_lt_even hev h'; rw [NOT_NOT] at this; exact hx this
      show (if _ then _ else _) = !(if _ then _ else _)
      rw [ite_eq_right hnx, ite_eq_right hx, hneg]
  · rcases hd with ⟨r, hr, hred, rfl⟩ | ⟨l, o, hlo, rfl⟩
    · -- a large clause
      have hlt := h.live1 r hr
      have hr2 : r ∈ s2.refsL := by unfold refsL; rw [h.sbArena]; exact hr.1
      have hg2 : s2.arena.garbage r = false := by rw [h.sbArena]; exact hr.2
      have hcl : s2.clauseL r = s1.clauseL r := by unfold clauseL; rw [h.sbArena]
      have hred2 : s2.arena.redundant r = false := by rw [h.sbArena]; exact hred
      rcases h.sc.fate r hr2 hg2 with ⟨x, hx, ht⟩ | ⟨x, hx, y, hy, hxy⟩ | ⟨a, b, hab, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩ |
          ⟨u, hu, ⟨x, hx, rfl⟩⟩ | ⟨hl3, hred3, hall⟩
      · rw [hcl] at hx
        refine ⟨x, hx, ?_⟩
        rw [hτ'lt x (hlt x hx)]
        rcases ht with ht | ht
        · rcases asgExt_true h.core2 h.sbAsg ht with h1 | h1
          · exact Rrep x (hlt x hx) (rootTrue_of_true h.lev1 h.l01 h1)
          · rw [h1.2]; exact hτ.roots _ (h.sc.roots _ (rootTrue_of_true h.lev2 h.l02 ht))
        · exact hτ.roots _ (h.sc.roots _ (rootTrue_of_true h.lev2 h.l02 ht))
      · rw [hcl] at hx hy
        by_cases hxv : τ (rpA repr x) = true
        · exact ⟨x, hx, by rw [hτ'lt x (hlt x hx)]; exact hxv⟩
        · refine ⟨y, hy, ?_⟩
          rw [hτ'lt y (hlt y hy), hxy, hneg]; simpa using hxv
      · rw [hcl] at hx hy
        obtain ⟨z, hz, hzv⟩ := hτ.irr _ (Or.inr ⟨_, _, hab, rfl⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact ⟨x, hx, by rw [hτ'lt x (hlt x hx)]; exact hzv⟩
        · exact ⟨y, hy, by rw [hτ'lt y (hlt y hy)]; exact hzv⟩
      · rw [hcl] at hx
        exact ⟨x, hx, by rw [hτ'lt x (hlt x hx)]; exact hτ.roots _ hu⟩
      · obtain ⟨z, hz, hzv⟩ := hτ.irr _ (Or.inl ⟨r, hl3, by rw [hred3, hred2], rfl⟩)
        obtain ⟨x, hx, rfl⟩ := hall z hz
        rw [hcl] at hx
        exact ⟨x, hx, by rw [hτ'lt x (hlt x hx)]; exact hzv⟩
    · -- a binary clause
      obtain ⟨hl, ho⟩ := h.bin1 l o hlo
      cases hk : keepO repr l o with
      | some b =>
        have hb2 : s2.BinWatched (rpA repr l) b := (h.sbBin _ _).mpr ⟨hR.lt l hl, l, o, hlo, rfl, hk⟩
        obtain ⟨z, hz, hzv⟩ := hτ.irr _ (Or.inr ⟨_, _, h.sc.bmono _ _ hb2, rfl⟩)
        have hbo := (keepO_rev hk).2.1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact ⟨l, by simp, by rw [hτ'lt l hl]; exact hzv⟩
        · exact ⟨o, by simp, by rw [hτ'lt o ho, hbo]; exact hzv⟩
      | none =>
        unfold keepO at hk
        split at hk
        · rename_i hc'
          rcases hc' with hc' | hc'
          · by_cases hxv : τ (rpA repr l) = true
            · exact ⟨l, by simp, by rw [hτ'lt l hl]; exact hxv⟩
            · exact ⟨o, by simp, by rw [hτ'lt o ho, hc', hneg]; simpa using hxv⟩
          · exact ⟨l, by simp, by rw [hτ'lt l hl]; exact hτ.roots _ (h.sc.roots _ (h.sbUnit l o hlo hc'))⟩
        · simp at hk
  · rw [hτ'lt x (h.tvalid x hx.1)]; exact Rrep x (h.tvalid x hx.1) hx
  · -- the import map
    have hY3 := h.ctx.bst.shd
    have hU3 : UnitsOK s3 := hY3.act.units
    have hI3 : ∀ e'', s3.Imported e'' ↔ s1.Imported e'' := fun e'' => by
      unfold Imported; rw [h.sc.imap.2.1, h.sbImap.2.1]
    have hL3 : s3.importLit = s1.importLit := by rw [h.sc.imap.1, h.sbImap.1]
    have hX3 : s3.exportMap = s1.exportMap := by rw [h.scExp, h.sbExp]
    by_cases hel : ∃ j < e.size, e[j]! = true ∧ e' = eOf s3 (UInt32.ofNat j)
    · obtain ⟨j, hj, hej, rfl⟩ := hel
      obtain ⟨y1, y2, y3, y4, -, y6⟩ := re_exports h.ctx hj hej
      have hv1 := hc j (Nat.zero_le _) hj hej
      rw [tval_exportLIT s3 _ y2 y3] at hv1
      rw [hv1]
      -- the representative is imported after the loop
      have hA3 : ActF s3.flags s3.asg s3.vars.toNat := hY3.act.core
      have hrp := (h.ctx.pre j hj hej).2
      have hnE : elimF s3.flags (IDX (rpA repr (LIT (UInt32.ofNat j)))).toNat = false :=
        hA3.elim_of_nv hrp.valid hrp.nv
      obtain ⟨-, hrc⟩ := hU3.1 _ hrp.valid
      have hIr : s3.Imported (s3.exportMap.get! (IDX (rpA repr (LIT (UInt32.ofNat j)))).toNat).toNat ∧
          s3.importLit.get! (s3.exportMap.get! (IDX (rpA repr (LIT (UInt32.ofNat j)))).toNat).toNat =
            LIT (IDX (rpA repr (LIT (UInt32.ofNat j)))) := by
        rcases hrc with h1 | h1
        · exact absurd ((hU3.2.2.2.2.2 _ hrp.valid).mpr h1) (by rw [hnE]; simp)
        · refine ⟨h1.1, ?_⟩; rw [h1.2]; congr 1; simp
      have hI4 := (h.re.imp _).mpr ⟨hIr.1, fun k _ hk' hek => (re_exports h.ctx hk' hek).2.2.2.2.2 j hj hej⟩
      have hα : α (s3.exportMap.get! (IDX (rpA repr (LIT (UInt32.ofNat j)))).toNat).toNat =
          τ (LIT (IDX (rpA repr (LIT (UInt32.ofNat j))))) := by
        rw [hag _ hI4, h.re.lits _ hI4, hIr.2]
      rw [tval_export (s := s3) hneg _ y4 hα]
      -- the eliminated variable was imported before
      have hx1 : (UInt32.ofNat j).toNat < s1.vars.toNat := by rw [y1]; rw [← h.esz]; exact hj
      have hnv1 : nvF s1.flags s1.asg (UInt32.ofNat j).toNat = false := by
        unfold nvF; rw [y1, h.eact j hj hej]; rfl
      have hnE1 : elimF s1.flags (UInt32.ofNat j).toNat = false := h.A1.elim_of_nv hx1 hnv1
      have hl1 : s1.importLit.get! (eOf s3 (UInt32.ofNat j)) = LIT (UInt32.ofNat j) := by
        obtain ⟨-, hc1⟩ := h.U1.1 _ hx1
        unfold eOf; rw [hX3]
        rcases hc1 with h1 | h1
        · exact absurd ((h.U1.2.2.2.2.2 _ hx1).mpr h1) (by rw [hnE1]; simp)
        · rw [h1.2, y1]
      rw [hl1, hτ'lt _ (by rw [IDX_toNat] at *; have := hx1; unfold LIT; rw [UInt32.toNat_shiftLeft]; simp; omega)]
    · have hI4 : s4.Imported e' := (h.re.imp e').mpr ⟨(hI3 e').mpr he', fun k _ hk' hek he => hel ⟨k, hk', hek, he⟩⟩
      rw [hag e' hI4, h.re.lits e' hI4, hL3]
      have hlt : (s1.importLit.get! e').toNat < 2 * s1.vars.toNat := by
        have := (h.imp1.1 e' he').2.1; rw [IDX_toNat] at this; omega
      rw [hτ'lt _ hlt]
      refine (heq _ hlt ?_).symm
      have hIDX := (h.imp1.1 e' he').2.1
      generalize hlv : s1.importLit.get! e' = l at hlt hIDX
      cases hE : e[(IDX l).toNat]!
      · rfl
      · exfalso
        have hjl : (IDX l).toNat < e.size := by rw [h.esz]; exact hIDX
        have hun : asgF s1.asg (IDX l).toNat = false := h.eun _ hjl hE
        have := imp_idx h.U1 h.core1 h.v30 (x := IDX l) hun he' (by rw [hlv])
        apply hel
        refine ⟨_, hjl, hE, ?_⟩
        rw [this]; unfold eOf; rw [hX3]; simp

/-- The external literal of the representative of an eliminated variable takes its value after the
  loop. -/
theorem rep_agree {s3 s4 : Solver} {repr : Array UInt32} {e : Array Bool} (hC : RECtx Φ s3 repr e)
    (hI : REInv Φ s3 repr e e.size s4) {τ : Lit → Bool} (hneg : ∀ x, τ (NOT x) = !τ x) {α : Nat → Bool}
    (hag : s4.AgreeE τ α) {j : Nat} (hj : j < e.size) (hej : e[j]! = true) :
    Ext.tval α (rlj s3 repr j) = τ (rpA repr (LIT (UInt32.ofNat j))) := by
  have hY3 := hC.bst.shd
  have hU3 : UnitsOK s3 := hY3.act.units
  have hA3 : ActF s3.flags s3.asg s3.vars.toNat := hY3.act.core
  obtain ⟨-, -, -, y4, -, -⟩ := re_exports hC hj hej
  have hrp := (hC.pre j hj hej).2
  have hnE : elimF s3.flags (IDX (rpA repr (LIT (UInt32.ofNat j)))).toNat = false :=
    hA3.elim_of_nv hrp.valid hrp.nv
  obtain ⟨-, hrc⟩ := hU3.1 _ hrp.valid
  have hIr : s3.Imported (s3.exportMap.get! (IDX (rpA repr (LIT (UInt32.ofNat j)))).toNat).toNat ∧
      s3.importLit.get! (s3.exportMap.get! (IDX (rpA repr (LIT (UInt32.ofNat j)))).toNat).toNat =
        LIT (IDX (rpA repr (LIT (UInt32.ofNat j)))) := by
    rcases hrc with h1 | h1
    · exact absurd ((hU3.2.2.2.2.2 _ hrp.valid).mpr h1) (by rw [hnE]; simp)
    · refine ⟨h1.1, ?_⟩; rw [h1.2]; congr 1; simp
  have hI4 := (hI.imp _).mpr ⟨hIr.1, fun k _ hk' hek => (re_exports hC hk' hek).2.2.2.2.2 j hj hej⟩
  have hα : α (s3.exportMap.get! (IDX (rpA repr (LIT (UInt32.ofNat j)))).toNat).toNat =
      τ (LIT (IDX (rpA repr (LIT (UInt32.ofNat j))))) := by
    rw [hag _ hI4, hI.lits _ hI4, hIr.2]
  exact tval_export (s := s3) hneg _ y4 hα

/-- The assignments of the state after the loop are independent of the eliminated variables and
  give the fixed representatives their values. -/
theorem baseOK_gs {s3 s4 : Solver} {repr : Array UInt32} {e : Array Bool} (hC : RECtx Φ s3 repr e)
    (hI : REInv Φ s3 repr e e.size s4) : BaseOK s3 repr e (GS s4) := by
  obtain ⟨Fa, Fw, Fv, -, -, Fval, -, Fexp, -, Flev, -⟩ := stR_fields hI.fr
  have hRT : ∀ x, s3.IsTrue x → s4.RootTrue x := fun x hx => by
    have := rootTrue_of_true hC.bst.shd.inv.levelOK hC.bst.level hx
    unfold RootTrue IsTrue lvl at this ⊢; rw [Fval, Flev]; exact this
  refine ⟨fun j hj hej α b ⟨τ, hτ, hag⟩ => ⟨τ, hτ, fun e' he' => ?_⟩, fun j hj hej ht α ⟨τ, hτ, hag⟩ => ?_,
    fun j hj hej hf α ⟨τ, hτ, hag⟩ => ?_⟩
  · have hne := ((hI.imp e').mp he').2 j hj hj hej
    show (if e' = _ then b else α e') = _
    rw [ite_eq_right hne]; exact hag e' he'
  · rw [rep_agree hC hI hτ.neg hag hj hej]; exact hτ.roots _ (hRT _ ht)
  · rw [rep_agree hC hI hτ.neg hag hj hej]
    have hn : s3.IsTrue (NOT (rpA repr (LIT (UInt32.ofNat j)))) :=
      (hC.bst.shd.inv.core.valCons _).1.mpr (by rw [NOT_NOT]; exact hf)
    have := hτ.roots _ (hRT _ hn); rw [hτ.neg] at this; simpa using this

end Round

end Solver
end LeanKissat
