import LeanKissat.Proofs.ElimVar
import LeanKissat.Proofs.SubstGS

/-!
# The coverage of an eliminated variable

The extension stack after `weaken_clauses` holds the clauses `Cs` of the pivot (witness `w`) and the
clauses `Ds` of its negation (or the unit `¬w`), so `Ext.rec_elim` carries the coverage over, given
that every pair of clauses has a satisfied resolvent and that the removed clauses are satisfied by
the assignment extended on the eliminated variable (`cov_elim`).
-/

namespace LeanKissat
namespace Solver
open Ext

section Cov

theorem blocks_flat (w : Int) : ∀ (Cs : List (List Int)) (T : List Extension),
    ((Cs.map (eblock w)).flatten).reverse ++ T = Ext.blocks w Cs T
  | [], T => rfl
  | C :: Cs, T => by
    simp only [List.map_cons, List.flatten_cons, List.reverse_append, List.append_assoc]
    rw [blocks_flat w Cs]
    show _ = Ext.blocks w Cs (C.reverse.map (fun l => (⟨false, l⟩ : Extension)) ++ ⟨true, w⟩ :: T)
    congr 1
    unfold eblock
    simp [List.map_reverse]

/-- The coverage carried over the elimination of the external variable of `w` with the clauses
  `Cs` (witness `w`) and `Ds` (witness `-w`, or the unit `-w` with `opt`). -/
theorem cov_elim {A Z : Solver} {w : Int} (hw0 : w ≠ 0) (Cs Ds : List (List Int)) (opt unit : Bool)
    (hext : Z.extTop = (if opt then (if unit then ⟨true, -w⟩ :: blocks w Cs A.extTop else blocks w Cs A.extTop)
      else blocks (-w) Ds (blocks w Cs A.extTop)))
    (hCs0 : ∀ C ∈ Cs, ∀ l ∈ C, l ≠ 0) (hDs0 : ∀ D ∈ Ds, ∀ l ∈ D, l ≠ 0)
    (hDv : ∀ D ∈ Ds, ∀ l ∈ D, l.natAbs ≠ w.natAbs)
    (hB : ∀ α b, Z.GS α → Z.GS (fun e => if e = w.natAbs then b else α e))
    (hRC : ∀ α, Z.GS α → ∀ C ∈ Cs, ∀ D ∈ Ds, ResOK α C D)
    (hOld : ∀ α, Z.GS α → (∀ C ∈ Cs, CSat (w :: C) α) → (∀ D ∈ Ds, CSat (-w :: D) α) → A.GS α)
    (hu : opt = true → unit = false → Ds = []) : CovRel A Z := by
  intro F hA
  unfold CovS at hA ⊢
  rw [hext]
  have := rec_elim (F := F) (L := A.extTop) hw0 (Base := Z.GS) (Res := Z.GS) (Old := A.GS) Cs Ds hCs0 hDs0 hDv hB hB
    hRC (fun α h1 _ hc hd => hOld α h1 hc hd) hA opt unit hu
  exact this.mono (fun α h => ⟨h, h⟩)


/-! ### Internal and external literals -/

/-- The external literal of an active literal takes the value of the internal one under an agreeing
  assignment. -/
theorem bridge {Y : Solver} (hU : UnitsOK Y) (hA : ActF Y.flags Y.asg Y.vars.toNat) {τ : Lit → Bool}
    (hneg : ∀ x, τ (NOT x) = !τ x) {α : Nat → Bool} (hag : Y.AgreeE τ α) {y : Lit} (hv : Y.ValidLit y)
    (hnv : nvF Y.flags Y.asg (IDX y).toNat = false) : Ext.tval α (Y.exportLiteral y) = τ y := by
  have hnE : elimF Y.flags (IDX y).toNat = false := hA.elim_of_nv hv hnv
  obtain ⟨h0, hc⟩ := hU.1 _ hv
  have hI : Y.Imported (Y.exportMap.get! (IDX y).toNat).toNat ∧
      Y.importLit.get! (Y.exportMap.get! (IDX y).toNat).toNat = LIT (IDX y) := by
    rcases hc with h1 | h1
    · exact absurd ((hU.2.2.2.2.2 _ hv).mpr h1) (by rw [hnE]; simp)
    · refine ⟨h1.1, ?_⟩; rw [h1.2]; congr 1; simp
  apply tval_export hneg y h0
  rw [hag _ hI.1, hI.2]

/-- The literals of the live clause of a watch of `l` in dense mode. -/
theorem DI.wclFacts {Φ : (Nat → Bool) → Prop} {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver}
    (h : DI Φ S P conn t) {l : Lit} (hl : l.toNat < 2 * t.vars.toNat) {w : UInt32} (hw : w ∈ (t.watchesOf l).data.toList)
    (hlive : wlive t w) :
    l ∈ wcl t l w ∧ ∀ y ∈ wcl t l w, t.ValidLit y ∧ nvF t.flags t.asg (IDX y).toNat = false ∧
      (y ≠ l → IDX y ≠ IDX l) := by
  unfold wcl
  split
  · rename_i hb
    have hD : DBin t l (watchLit w) := ⟨w, hw, hb, rfl⟩
    obtain ⟨-, hvl, hvo, hne, -, hn1, hn2⟩ := h.dbin hD
    have hnt := h.btaut _ _ hD
    refine ⟨by simp, fun y hy => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨hvl, hn1, fun e => absurd rfl e⟩
    · refine ⟨hvo, hn2, fun _ e => ?_⟩
      rcases (IDX_eq_iff _ _).mp e with e1 | e1
      · exact hne e1.symm
      · exact hnt e1
  · rename_i hb
    have hb' : watchIsBinary w = false := by simpa using hb
    obtain ⟨o1, o2, o3⟩ := h.occ l hl w hw hb'
    have hr : t.LiveRef (watchRef w) := by
      rcases hlive with h1 | h1
      · exact absurd h1 hb
      · exact h1
    have hlm := o3 hr.2
    obtain ⟨-, l2, l3⟩ := h.live _ hr
    refine ⟨hlm, fun y hy => ⟨l3 y hy, h.act _ hr o2 y hy, fun hne e => ?_⟩⟩
    rcases (IDX_eq_iff _ _).mp e with e1 | e1
    · exact hne e1
    · exact h.taut _ hr l hlm (by rw [← e1]; exact hy)


theorem mem_ecl {s : Solver} (hc : s.Core) {l : Lit} {w : UInt32} {y : Lit} (hy : y ∈ wcl s l w) (hne : y ≠ l)
    (hf : ¬ s.IsFalse y) : s.exportLiteral y ∈ ecl s l w := by
  have hvn : vNeg (s.value y) = false := by
    cases e : vNeg (s.value y)
    · rfl
    · exact absurd ((vNeg_value hc y).mp e) hf
  unfold ecl pcI
  unfold wcl at hy
  split
  · rename_i hb
    rw [ite_eq_left hb] at hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact absurd rfl hne
    · rw [hvn]; simp
  · rename_i hb
    rw [ite_eq_right hb] at hy
    apply List.mem_flatMap.mpr
    refine ⟨y, List.mem_filter.mpr ⟨?_, by simpa using (Ne.symm hne)⟩, by rw [hvn]; simp⟩
    rw [lits_toList]; exact hy

/-- Every pair of a clause of the pivot and of its negation has a satisfied resolvent. -/
theorem elim_hRC {Z s2 s3 : Solver} {L : Lit} {Rs : List (List Lit)} {Cs Ds : List (List Int)}
    (hZU : UnitsOK Z) (hZA : ActF Z.flags Z.asg Z.vars.toNat) (hc3 : s3.Core)
    (hZv : Z.vars = s3.vars) (hZx : Z.exportMap = s3.exportMap)
    (hZnv : ∀ v, v ≠ (IDX L).toNat → nvF s3.flags s3.asg v = false → nvF Z.flags Z.asg v = false)
    (hτZ : ∀ τ, TauOK Z τ → (∀ y, s2.IsTrue y → τ y = true) ∧ (∀ R ∈ Rs, ∃ y ∈ R, τ y = true) ∧
        (∀ y, s3.IsFalse y → τ y = false))
    (hCov : ∀ w0 ∈ (s2.watchesOf L).data.toList, ∀ w1 ∈ (s2.watchesOf (NOT L)).data.toList, wlive s2 w0 →
        wlive s2 w1 → Cov2 s2 Rs L (wcl s2 L w0) (wcl s2 (NOT L) w1))
    (hlink : ∀ l w, (l = L ∨ l = NOT L) → w ∈ (s3.watchesOf l).data.toList → wlive s3 w →
        w ∈ (s2.watchesOf l).data.toList ∧ wlive s2 w ∧ wcl s2 l w = wcl s3 l w)
    (hfacts : ∀ l w, (l = L ∨ l = NOT L) → w ∈ (s3.watchesOf l).data.toList → wlive s3 w →
        ∀ y ∈ wcl s3 l w, s3.ValidLit y ∧ nvF s3.flags s3.asg (IDX y).toNat = false ∧ (y ≠ l → IDX y ≠ IDX l))
    (hCs : ∀ C ∈ Cs, ∃ w0 ∈ (s3.watchesOf L).data.toList, wlive s3 w0 ∧ C = ecl s3 L w0)
    (hDs : ∀ D ∈ Ds, ∃ w1 ∈ (s3.watchesOf (NOT L)).data.toList, wlive s3 w1 ∧ D = ecl s3 (NOT L) w1) :
    ∀ α, Z.GS α → ∀ C ∈ Cs, ∀ D ∈ Ds, ResOK α C D := by
  intro α ⟨τ, hτ, hag⟩ C hC D hD
  obtain ⟨w0, hw0, hl0, rfl⟩ := hCs C hC
  obtain ⟨w1, hw1, hl1, rfl⟩ := hDs D hD
  obtain ⟨T1, T2, T3⟩ := hτZ τ hτ
  obtain ⟨m0, l0', e0⟩ := hlink L w0 (Or.inl rfl) hw0 hl0
  obtain ⟨m1, l1', e1⟩ := hlink (NOT L) w1 (Or.inr rfl) hw1 hl1
  have hx : ∀ y, Z.exportLiteral y = s3.exportLiteral y := fun y => by unfold exportLiteral; rw [hZx]
  have key : ∀ l w y, (l = L ∨ l = NOT L) → w ∈ (s3.watchesOf l).data.toList → wlive s3 w →
      y ∈ wcl s3 l w → y ≠ l → τ y = true → CSat (ecl s3 l w) α := by
    intro l w y hl hw hlw hy hne hyt
    obtain ⟨f1, f2, f3⟩ := hfacts l w hl hw hlw y hy
    have hf : ¬ s3.IsFalse y := fun e => by rw [T3 y e] at hyt; simp at hyt
    refine ⟨s3.exportLiteral y, mem_ecl hc3 hy hne hf, ?_⟩
    have hIx : IDX y ≠ IDX L := by
      rcases hl with rfl | rfl
      · exact f3 hne
      · have := f3 hne; rwa [IDX_NOT] at this
    rw [← hx, bridge hZU hZA hτ.neg hag (by unfold ValidLit; rw [hZv]; exact f1)
      (hZnv _ (fun e => hIx (UInt32.toNat_inj.mp e)) f2)]
    exact hyt
  rcases hCov w0 m0 w1 m1 l0' l1' τ hτ.neg T1 T2 with ⟨y, hy, hne, hyt⟩ | ⟨y, hy, hne, hyt⟩
  · rw [e0] at hy; exact Or.inl (key L w0 y (Or.inl rfl) hw0 hl0 hy hne hyt)
  · rw [e1] at hy; exact Or.inr (key (NOT L) w1 y (Or.inr rfl) hw1 hl1 hy hne hyt)


theorem ecl_mem_inv {s : Solver} {l : Lit} {w : UInt32} (hbin : watchIsBinary w = true → watchLit w ≠ l) {z : Int}
    (hz : z ∈ ecl s l w) : ∃ y ∈ wcl s l w, y ≠ l ∧ z = s.exportLiteral y := by
  unfold ecl pcI at hz
  unfold wcl
  split
  · rename_i hb
    rw [ite_eq_left hb] at hz
    split at hz
    · simp at hz
    · simp only [List.mem_singleton] at hz
      exact ⟨watchLit w, by simp, hbin hb, hz⟩
  · rename_i hb
    rw [ite_eq_right hb] at hz
    obtain ⟨o, ho, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨ho1, ho2⟩ := List.mem_filter.mp ho
    split at hz
    · simp at hz
    · simp only [List.mem_singleton] at hz
      refine ⟨o, by rw [lits_toList] at ho1; exact ho1, fun e => by rw [e] at ho2; simp at ho2, hz⟩

/-- An assignment satisfying the state after the elimination and the pushed clauses extends to one
  satisfying the state before (the eliminated variable takes the value of the witness). -/
theorem elim_hOld {Z s3 : Solver} {L : Lit} {Cs Ds : List (List Int)}
    (hZU : UnitsOK Z) (hZA : ActF Z.flags Z.asg Z.vars.toNat) (hc3 : s3.Core) (hU3 : UnitsOK s3)
    (hv30 : s3.vars.toNat < 2 ^ 30) (hvL : s3.ValidLit L) (hun3 : asgF s3.asg (IDX L).toNat = false)
    (hnE3 : elimF s3.flags (IDX L).toNat = false)
    (hZv : Z.vars = s3.vars) (hZx : Z.exportMap = s3.exportMap)
    (hZnv : ∀ v, v ≠ (IDX L).toNat → nvF s3.flags s3.asg v = false → nvF Z.flags Z.asg v = false)
    (hlv0 : ∀ y, s3.IsTrue y → s3.lvl y = 0)
    (himp : ∀ e, s3.Imported e → e ≠ eOf s3 (IDX L) → Z.Imported e ∧ Z.importLit.get! e = s3.importLit.get! e)
    (hτW : ∀ τ, TauOK Z τ → ∀ d, (bv s3).InIrrDB d → (∀ y ∈ d, IDX y ≠ IDX L) → ∃ y ∈ d, τ y = true)
    (hroot : ∀ τ, TauOK Z τ → ∀ y, s3.RootTrue y → τ y = true)
    (hstruct : ∀ d, (bv s3).InIrrDB d → (∃ y ∈ d, IDX y = IDX L) → ∃ l, (l = L ∨ l = NOT L) ∧
      ∃ w0 ∈ (s3.watchesOf l).data.toList, wlive s3 w0 ∧ ∀ y ∈ wcl s3 l w0, y ∈ d)
    (hfacts : ∀ l w, (l = L ∨ l = NOT L) → w ∈ (s3.watchesOf l).data.toList → wlive s3 w →
        (watchIsBinary w = true → watchLit w ≠ l) ∧ l ∈ wcl s3 l w ∧
        ∀ y ∈ wcl s3 l w, s3.ValidLit y ∧ nvF s3.flags s3.asg (IDX y).toNat = false ∧ (y ≠ l → IDX y ≠ IDX l))
    (hcovL : ∀ w0 ∈ (s3.watchesOf L).data.toList, wlive s3 w0 →
      (∃ y ∈ wcl s3 L w0, y ≠ L ∧ s3.IsTrue y) ∨ ecl s3 L w0 ∈ Cs)
    (hcovN : ∀ w1 ∈ (s3.watchesOf (NOT L)).data.toList, wlive s3 w1 →
      (∃ y ∈ wcl s3 (NOT L) w1, y ≠ NOT L ∧ s3.IsTrue y) ∨ ecl s3 (NOT L) w1 ∈ Ds) :
    ∀ α, Z.GS α → (∀ C ∈ Cs, CSat (s3.exportLiteral L :: C) α) → (∀ D ∈ Ds, CSat (-s3.exportLiteral L :: D) α) →
      (bv s3).GS α := by
  intro α ⟨τ, hτ, hag⟩ hC hD
  have hneg := hτ.neg
  have hx0 : 0 < (s3.exportMap.get! (IDX L).toNat).toNat := (hU3.1 _ hvL).1
  have hw0 : s3.exportLiteral L ≠ 0 := exportLiteral_ne s3 L hx0
  have hxZ : ∀ y, Z.exportLiteral y = s3.exportLiteral y := fun y => by unfold exportLiteral; rw [hZx]
  -- the extended assignment
  let τ' : Lit → Bool := fun l => if IDX l = IDX L then Ext.tval α (s3.exportLiteral l) else τ l
  have hτ'x : ∀ l, IDX l = IDX L → τ' l = Ext.tval α (s3.exportLiteral l) := fun l h => by
    show (if _ then _ else _) = _; rw [ite_eq_left h]
  have hτ'o : ∀ l, IDX l ≠ IDX L → τ' l = τ l := fun l h => by
    show (if _ then _ else _) = _; rw [ite_eq_right h]
  have hL : τ' L = Ext.tval α (s3.exportLiteral L) := hτ'x L rfl
  have hNL : τ' (NOT L) = Ext.tval α (-s3.exportLiteral L) := by rw [hτ'x _ (IDX_NOT L), exportLiteral_NOT]
  -- the value of a literal of a pushed clause
  have hpush : ∀ l w0, (l = L ∨ l = NOT L) → w0 ∈ (s3.watchesOf l).data.toList → wlive s3 w0 →
      CSat (ecl s3 l w0) α → ∃ y ∈ wcl s3 l w0, τ' y = true := by
    intro l w0 hl hw hlw ⟨z, hz, hzv⟩
    obtain ⟨hb, -, hf⟩ := hfacts l w0 hl hw hlw
    obtain ⟨y, hy, hne, rfl⟩ := ecl_mem_inv hb hz
    obtain ⟨f1, f2, f3⟩ := hf y hy
    have hIx : IDX y ≠ IDX L := by
      rcases hl with rfl | rfl
      · exact f3 hne
      · have := f3 hne; rwa [IDX_NOT] at this
    refine ⟨y, hy, ?_⟩
    rw [hτ'o y hIx, ← bridge hZU hZA hneg hag (by unfold ValidLit; rw [hZv]; exact f1)
      (hZnv _ (fun e => hIx (UInt32.toNat_inj.mp e)) f2), hxZ]
    exact hzv
  have hsat : ∀ l w0, (l = L ∨ l = NOT L) → w0 ∈ (s3.watchesOf l).data.toList → wlive s3 w0 →
      ∃ y ∈ wcl s3 l w0, τ' y = true := by
    intro l w0 hl hw hlw
    obtain ⟨hb, hlm, hf⟩ := hfacts l w0 hl hw hlw
    have htrue : (∃ y ∈ wcl s3 l w0, y ≠ l ∧ s3.IsTrue y) → ∃ y ∈ wcl s3 l w0, τ' y = true := by
      rintro ⟨y, hy, hne, hyt⟩
      have hIx : IDX y ≠ IDX L := by
        rcases hl with rfl | rfl
        · exact (hf y hy).2.2 hne
        · have := (hf y hy).2.2 hne; rwa [IDX_NOT] at this
      have hr : s3.RootTrue y := ⟨hyt, hlv0 y hyt⟩
      exact ⟨y, hy, by rw [hτ'o y hIx]; exact hroot τ hτ y hr⟩
    rcases hl with rfl | rfl
    · rcases hcovL w0 hw hlw with h1 | h1
      · exact htrue h1
      · obtain ⟨z, hz, hzv⟩ := hC _ h1
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨l, hlm, by rw [hL]; exact hzv⟩
        · exact hpush l w0 (Or.inl rfl) hw hlw ⟨z, hz, hzv⟩
    · rcases hcovN w0 hw hlw with h1 | h1
      · exact htrue h1
      · obtain ⟨z, hz, hzv⟩ := hD _ h1
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨NOT L, hlm, by rw [hNL]; exact hzv⟩
        · exact hpush (NOT L) w0 (Or.inr rfl) hw hlw ⟨z, hz, hzv⟩
  refine ⟨τ', ⟨fun l => ?_, fun d hd => ?_, fun y hy => ?_⟩, fun e he => ?_⟩
  · by_cases h : IDX l = IDX L
    · rw [hτ'x l h, hτ'x (NOT l) (by rw [IDX_NOT]; exact h), exportLiteral_NOT, tval_neg _ _ ?_]
      have h0 : 0 < (s3.exportMap.get! (IDX l).toNat).toNat := by rw [h]; exact hx0
      exact exportLiteral_ne s3 l h0
    · rw [hτ'o l h, hτ'o (NOT l) (by rw [IDX_NOT]; exact h), hneg]
  · by_cases hx : ∃ y ∈ d, IDX y = IDX L
    · obtain ⟨l, hl, w0, hw, hlw, hsub⟩ := hstruct d hd hx
      obtain ⟨y, hy, hyt⟩ := hsat l w0 hl hw hlw
      exact ⟨y, hsub y hy, hyt⟩
    · have hfree : ∀ y ∈ d, IDX y ≠ IDX L := fun y hy e => hx ⟨y, hy, e⟩
      obtain ⟨y, hy, hyt⟩ := hτW τ hτ d hd hfree
      exact ⟨y, hy, by rw [hτ'o y (hfree y hy)]; exact hyt⟩
  · have hyx : IDX y ≠ IDX L := by
      intro e
      have hf : s3.IsFalse (NOT y) := (hc3.valCons y).1.mp hy.1
      have := asgF_of_false hc3 hf
      rw [IDX_NOT, e, hun3] at this; simp at this
    rw [hτ'o y hyx]; exact hroot τ hτ y hy
  · have he' : s3.Imported e := he
    by_cases hex : e = eOf s3 (IDX L)
    · subst hex
      have hIL : (IDX L).toNat < 2 ^ 31 := by have := hvL; unfold ValidLit at this; omega
      have hnot : ¬ s3.ElimImp (s3.exportMap.get! (IDX L).toNat).toNat := by
        intro h1; have := (hU3.2.2.2.2.2 _ hvL).mpr h1; rw [hnE3] at this; simp at this
      have hlit := (hU3.1.live hvL hnot).2
      show α (eOf s3 (IDX L)) = τ' (s3.importLit.get! (eOf s3 (IDX L)))
      unfold eOf at hlit ⊢
      rw [hlit, hτ'x _ (by rw [show UInt32.ofNat (IDX L).toNat = IDX L by simp, IDX_LIT' _ hIL]),
        show UInt32.ofNat (IDX L).toNat = IDX L by simp, tval_exportLIT s3 (IDX L) hIL hx0]
    · obtain ⟨hZi, hZl⟩ := himp e he' hex
      have hidx : IDX (s3.importLit.get! e) ≠ IDX L := fun e' => hex (imp_idx hU3 hc3 hv30 hun3 he' e')
      show α e = τ' (s3.importLit.get! e)
      rw [hτ'o _ hidx, hag e hZi, hZl]

end Cov




end Solver
end LeanKissat
