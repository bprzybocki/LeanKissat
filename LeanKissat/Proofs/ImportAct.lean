import LeanKissat.Proofs.ImportBase

/-!
# Activating the literals of an added clause

With lazy import (`tumble ≠ 0`) a variable is activated when the first clause containing it is
added (`kissat_activate_literals` in `kissat_add`). The literals of the clause buffer are
unassigned; activating one moves its variable from the never-activated ones to the unassigned
active ones (`activateLiteral_actInv`). Activation commutes with the clause buffer
(`activateLiterals_cfr`), so it can be applied to the base state of the literal phase.
-/

namespace LeanKissat
namespace Solver
open Std.Sat

/-- The state of the literal phase over the base `s`. -/
abbrev cfrU (s : Solver) (M : ByteArray) (C : U32Vec) (a b c : Bool) : Solver :=
  { s with marks := M, clause := C, clauseSatisfied := a, clauseTrivial := b, clauseShrink := c }

theorem activateCore_cfr (s : Solver) (M : ByteArray) (C : U32Vec) (a b c : Bool) (idx : UInt32) :
    (cfrU s M C a b c).activateCoreP idx = cfrU (s.activateCoreP idx) M C a b c := rfl

theorem markAddedLiteral_cfr (s : Solver) (M : ByteArray) (C : U32Vec) (a b c : Bool) (lit : Lit) :
    (cfrU s M C a b c).markAddedLiteral lit = cfrU (s.markAddedLiteral lit) M C a b c := rfl

theorem markRemovedLiteral_cfr (s : Solver) (M : ByteArray) (C : U32Vec) (a b c : Bool) (lit : Lit) :
    (cfrU s M C a b c).markRemovedLiteral lit = cfrU (s.markRemovedLiteral lit) M C a b c := by
  unfold markRemovedLiteral
  have e : (cfrU s M C a b c).varFlags (IDX lit) = s.varFlags (IDX lit) := rfl
  simp only [e]
  by_cases h1 : (s.varFlags (IDX lit) &&& VarFlags.fixed != 0) = true
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : (s.varFlags (IDX lit) &&& VarFlags.eliminate == 0) = true
    · rw [ite_eq_left h2, ite_eq_left h2]; rfl
    · rw [ite_eq_right h2, ite_eq_right h2]

theorem activateLiteral_cfr (s : Solver) (M : ByteArray) (C : U32Vec) (a b c : Bool) (x : Lit) :
    (cfrU s M C a b c).activateLiteralP x = cfrU (s.activateLiteralP x) M C a b c := by
  unfold activateLiteralP
  have e : (cfrU s M C a b c).isActive (IDX x) = s.isActive (IDX x) := rfl
  simp only [e]
  by_cases h : s.isActive (IDX x) = true
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, activateCore_cfr, markRemovedLiteral_cfr, markAddedLiteral_cfr]

theorem activateLiterals_cfr (L : List Lit) : ∀ (s : Solver) (M : ByteArray) (C : U32Vec) (a b c : Bool),
    L.foldl activateLiteralP (cfrU s M C a b c) = cfrU (L.foldl activateLiteralP s) M C a b c := by
  induction L with
  | nil => intro s M C a b c; rfl
  | cons x xs ih => intro s M C a b c; simp only [List.foldl_cons]; rw [activateLiteral_cfr, ih]

/-! ### One activation -/

theorem activateLiteral_strip (s : Solver) (x : Lit) : s.activateLiteralP x = s.activateLiteralP (LIT (IDX x)) := by
  have e1 : IDX (LIT (IDX x)) = IDX x := by unfold IDX LIT; bv_k
  have e2 : STRIP (LIT (IDX x)) = STRIP x := by unfold STRIP IDX LIT; bv_k
  unfold activateLiteralP; rw [e1, e2]

theorem activateLiteral_asg (s : Solver) (x : Lit) :
    (s.activateLiteralP x).asg = { s.asg with unassigned := (s.activateLiteralP x).asg.unassigned } := by
  unfold activateLiteralP; dsimp only; split
  · rfl
  · unfold markAddedLiteral markRemovedLiteral; dsimp only; split
    · rfl
    · split <;> rfl

theorem sinv_unas {Φ : (Nat → Bool) → Prop} (s : Solver) (u : UInt32) (hs : SInv Φ s) :
    SInv Φ { s with asg := { s.asg with unassigned := u } } :=
  ⟨⟨hs.core.1, hs.core.2, hs.core.3, hs.core.4, hs.core.5, hs.core.6⟩,
   ⟨hs.levelOK.1, hs.levelOK.2, hs.levelOK.3, hs.levelOK.4, hs.levelOK.5, hs.levelOK.6, hs.levelOK.7,
    hs.levelOK.8, hs.levelOK.9, hs.levelOK.10, hs.levelOK.11, hs.levelOK.12, hs.levelOK.13,
    TPos.of_eq (s := s) hs.levelOK.14.size rfl (fun _ _ => rfl) (fun _ _ => rfl) hs.levelOK.14⟩,
   ⟨hs.ws.1, hs.ws.2, hs.ws.3, hs.ws.4, hs.ws.5, hs.ws.6, hs.ws.7, hs.ws.8, hs.ws.9⟩, hs.layout, hs.reasons, hs.roots, hs.rsizes,
   hs.db, hs.binImp⟩

/-- Activation changes only flags, counters, queue, scores and the `unassigned` counter. -/
theorem ImpBase.of_afr {Φ : (Nat → Bool) → Prop} {s t : Solver} (hb : ImpBase Φ s) (hA : AFr t s)
    (hasg : t.asg = { s.asg with unassigned := t.asg.unassigned }) (hact : ActInv t) (hsz : SzMono t s) :
    ImpBase Φ t := by
  have hS : Same t { s with asg := { s.asg with unassigned := t.asg.unassigned } } :=
    ⟨hasg, hA.arena, hA.watches, hA.delayed, hA.vars, hA.level, hA.frameTrail, hA.propagate, hA.options, hA.frameDecision, hA.frameUsed, hA.levels, hA.shrinkable, congrArg U32Vec.size (hA.analyzed)⟩
  have hsi : SInv Φ t := hS.sinv (sinv_unas s _ hb.search.inv)
  have htr : t.trailL = s.trailL := by unfold trailL; rw [hA.trail]
  refine ⟨⟨hsi, fun c hc => ?_, fun i b hb' => ?_, by rw [hA.clause]; exact hb.search.clauseEmpty,
    fun e => hb.search.incons (by rw [← hA.inconsistent]; exact e), by rw [hA.watching]; exact hb.search.watching,
    hb.search.imp.congr hA.importLit hA.importBits hA.vars hA.exportMap hA.extend hA.extended hA.eliminated hA.etrail
      hA.options,
    hb.search.marks.congr hA.marks hA.vars,
    hb.search.ll.congr hA.ll (by unfold refsL; rw [hA.arena]), hact, hb.search.x.congr hA.arena hA.watches hA.li,
    by rw [hA.levels]; exact hb.search.levelsEmpty, by rw [hA.shrinkable]; exact hb.search.shrinkEmpty, by rw [hA.analyzed]; exact hb.search.anaEmpty,
    hb.search.cap.mono hsz hA.vars⟩,
    by rw [hA.level]; exact hb.level, by rw [hA.propagate, htr]; exact hb.prop,
    fun j => by rw [hA.marks]; exact hb.marks j, by rw [hA.cs]; exact hb.cs, by rw [hA.ct]; exact hb.ct,
    by rw [hA.csh]; exact hb.csh, by rw [hA.inconsistent]; exact hb.incons, fun hf => hb.flags ?_,
    by rw [hA.ll]; exact hb.llInv, (congrArg Prod.snd hA.li).trans hb.fr⟩
  · unfold InvS; rw [hS.invSAt, hS.propagate]
    exact hb.search.invS c ((hS.inDB c).mp hc)
  · unfold abit abits; rw [hA.aBits]; exact hb.search.clean i b hb'
  · unfold Flagged at *; rw [← hA.overflowed, ← hA.outOfResources, ← hA.notPorted]; exact hf

theorem ImpStruct.of_afr {N : Nat} {s t : Solver} (hs : ImpStruct N s) (hA : AFr t s) (hsz : SzMono t s) :
    ImpStruct N t := by
  have hI : ∀ e, t.Imported e ↔ s.Imported e := by intro e; unfold Imported; rw [hA.importBits]
  have hB : t.impB = s.impB := by funext e; unfold impB; rw [hA.importBits]
  refine ⟨hs.cap.mono hsz, hs.imp.congr hA.importLit hA.importBits hA.vars, by rw [hA.importBits, hA.importLit]; exact hs.bsize,
    fun e he => hs.range e ((hI e).mp he), fun e he => by rw [hA.importBits]; exact hs.bits e (fun h => he ((hI e).mpr h)),
    by unfold nImp; rw [hA.vars, hB]; exact hs.count, fun ht e h1 h2 => (hI e).mpr (hs.tumble (by rw [← hA.options]; exact ht) e h1 h2)⟩

theorem activateLiteral_units (s : Solver) (x : Lit) : (s.activateLiteralP x).units = s.units := by
  unfold activateLiteralP; dsimp only
  split
  · rfl
  · show ((s.activateCoreP (IDX x)).markRemovedLiteral (STRIP x)).units = s.units
    unfold markRemovedLiteral; dsimp only
    split
    · rfl
    · split <;> rfl

/-- Activating the variable of an unassigned literal keeps the activity invariant. -/
theorem activateLiteral_actInv {s : Solver} {x : Lit} (ha : ActInv s) (hv : (IDX x).toNat < s.vars.toNat)
    (hfs : (IDX x).toNat < s.flags.size) (hu : asgF s.asg (IDX x).toNat = false) (hsm : s.vars.toNat < 2 ^ 30)
    (hne : elimF s.flags (IDX x).toNat = false) :
    ActInv (s.activateLiteralP x) ∧ actF (s.activateLiteralP x).flags (IDX x).toNat = true ∧
    (∀ v, actF s.flags v = true → actF (s.activateLiteralP x).flags v = true) ∧ AFr (s.activateLiteralP x) s := by
  by_cases hact : s.isActive (IDX x) = true
  · have e : s.activateLiteralP x = s := by unfold activateLiteralP; dsimp only; rw [ite_eq_left hact]
    rw [e]; exact ⟨ha, by simpa [isActive, varFlags, actF] using hact, fun _ h => h, AFr.refl _⟩
  have hna : s.isActive (IDX x) = false := by simpa using hact
  have hD := activateLiteral_dec (s := s) x hsm hv hfs hu ha.dec
  rw [activateLiteral_strip] at hD ⊢
  have hidx : (IDX x).toNat < 2 ^ 31 := by omega
  obtain ⟨a1, a2, a3, a4⟩ := activateLiteral_spec s (IDX x) hidx hfs hna
  have hx := fxS_activateLiteral s (LIT (IDX x))
  have hun := activateLiteral_units s (LIT (IDX x))
  generalize s.activateLiteralP (LIT (IDX x)) = t at hD a1 a2 a3 a4 hx hun ⊢
  have hvt : t.vars = s.vars := a1.vars
  have hA : asgF t.asg = asgF s.asg := by funext v; unfold asgF; rw [a1.values]
  have hF : ∀ w, w ≠ (IDX x).toNat → actF t.flags w = actF s.flags w := by
    intro w hw; unfold actF; rw [a4 w hw]
  have hT : actF t.flags (IDX x).toNat = true := by simpa [isActive, varFlags, actF] using a3
  have hNS : ∀ w, w ≠ (IDX x).toNat → nvF s.flags s.asg w = nvF t.flags t.asg w := by
    intro w hw; unfold nvF; rw [hF w hw, hA]
  have hmono : ∀ v, actF s.flags v = true → actF t.flags v = true := by
    intro v hv'
    by_cases e : v = (IDX x).toNat
    · rw [e]; exact hT
    · rw [hF v e]; exact hv'
  have hna' : actF s.flags (IDX x).toNat = false := by simpa [isActive, varFlags, actF] using hna
  have hcnt := countP_range_update (fun w => nvF t.flags t.asg w) (fun w => nvF s.flags s.asg w) (IDX x).toNat
    (by unfold nvF; rw [hna', hu]; rfl) (by unfold nvF; rw [hT]; rfl) hNS s.vars.toNat hv
  have hc := ha.core.count
  have hcl := cnt_le s.flags s.asg s.vars.toNat
  have hu1 : t.asg.unassigned.toNat = s.asg.unassigned.toNat + 1 := by
    rw [a2, UInt32.toNat_add]; simp; omega
  have hfna : ∀ v, fixF t.flags v = true → actF t.flags v = false := by
    intro v hfv
    rw [fxK_fix (fxS_fxK hx)] at hfv
    by_cases e : v = (IDX x).toNat
    · subst e
      have := (ha.core.fixd _ hv).mp hfv; rw [hu] at this; simp at this
    · rw [hF v e]; exact ha.core.fna v hfv
  refine ⟨⟨⟨?_, fun v hv' h1 h2 => ?_, fun v h1 => ?_,
    fun v hv' => by rw [hvt] at hv'; rw [fxK_fix (fxS_fxK hx), hA, a1.aLevel]; exact ha.core.fixd v hv',
    fun v hv' he => by
      rw [hvt] at hv'; rw [fxK_elim (fxS_fxK hx)] at he
      by_cases e : v = (IDX x).toNat
      · subst e; rw [hne] at he; exact absurd he (by simp)
      · obtain ⟨b1, b2, b3⟩ := ha.core.elim v hv' he
        exact ⟨by rw [hF v e]; exact b1, by rw [fxK_fix (fxS_fxK hx)]; exact b2, by rw [hA]; exact b3⟩,
    by rw [hvt, fxS_size hx]; exact ha.core.fsize,
    fun v hv' => by rw [hvt] at hv'; rw [fxK_fix (fxS_fxK hx), fxK_elim (fxS_fxK hx)]; exact ha.core.hi v hv',
    hfna⟩,
    fun c hc' y hy hyv => ?_, by rw [hvt]; exact hD,
    ha.units.mono hun a1.importLit a1.importBits a1.exportMap hvt (congrFun (fxS_fxK hx))
      (fun l hl => by unfold RootTrue IsTrue lvl at *; rw [a1.values, a1.aLevel]; exact hl),
    fun y hy hi hlt => by
      rw [a1.extend] at hy; rw [a1.importLit, hvt] at hlt; rw [a1.importLit]
      have hi' : s.Imported y.lit.natAbs := by unfold Imported at *; rw [← a1.importBits]; exact hi
      by_cases e : (IDX (s.importLit.get! y.lit.natAbs)).toNat = (IDX x).toNat
      · rw [e]; unfold nvF; rw [hT]; rfl
      · rw [← hNS _ e]; exact ha.ext y hy hi' hlt⟩, hT, hmono, a1⟩
  · rw [hvt, hu1]
    have e1 : cntAF t.asg s.vars.toNat = cntAF s.asg s.vars.toNat := by unfold cntAF; rw [hA]
    have e2 : cntNF s.flags s.asg s.vars.toNat = cntNF t.flags t.asg s.vars.toNat + 1 := hcnt
    rw [e1]; omega
  · rw [hvt] at hv'
    have h1' : asgF s.asg v = true := by rw [← hA]; exact h1
    have h2' : s.asg.aLevel.get! v ≠ 0 := by rw [← a1.aLevel]; exact h2
    exact hmono v (ha.core.shape v hv' h1' h2')
  · rw [hvt]
    by_cases e : v = (IDX x).toNat
    · rw [e]; exact hv
    · rw [hF v e] at h1; exact ha.core.bound v h1
  · have hc'' : s.InDB c := (inDB_of_eq a1.watches a1.arena c).mp hc'
    rw [hvt] at hyv
    have := ha.db c hc'' y hy hyv
    by_cases e : (IDX y).toNat = (IDX x).toNat
    · rw [e]; unfold nvF; rw [hT]; rfl
    · rw [← hNS _ e]; exact this

/-- Activating the variables of unassigned valid literals. -/
theorem activate_fold {Φ : (Nat → Bool) → Prop} {N : Nat} :
    ∀ (L : List Lit) (s : Solver), ImpBase Φ s → ImpStruct N s →
      (∀ x ∈ L, s.ValidLit x ∧ asgF s.asg (IDX x).toNat = false) →
      ImpBase Φ (L.foldl activateLiteralP s) ∧ ImpStruct N (L.foldl activateLiteralP s) ∧
      AFr (L.foldl activateLiteralP s) s ∧ (∀ x ∈ L, actF (L.foldl activateLiteralP s).flags (IDX x).toNat = true) ∧
      (∀ v, actF s.flags v = true → actF (L.foldl activateLiteralP s).flags v = true) ∧
      (L.foldl activateLiteralP s).asg = { s.asg with unassigned := (L.foldl activateLiteralP s).asg.unassigned } := by
  intro L
  induction L with
  | nil => intro s hb hs _; exact ⟨hb, hs, AFr.refl _, fun x hx => by simp at hx, fun _ h => h, rfl⟩
  | cons x xs ih =>
    intro s hb hs hL
    obtain ⟨hxv, hxu⟩ := hL x (List.mem_cons_self ..)
    have hfs : (IDX x).toNat < s.flags.size := by
      have := hs.cap.flags; have := hs.vars_le; unfold ValidLit at hxv; omega
    have hne : elimF s.flags (IDX x).toNat = false := by
      cases e : elimF s.flags (IDX x).toNat
      · rfl
      · exact absurd ((hb.search.act.units.2.2.2.2.2 _ hxv).mp e) (hs.noElim _)
    obtain ⟨b1, b2, b3, b4⟩ := activateLiteral_actInv hb.search.act hxv hfs hxu hs.small hne
    have hb1 : ImpBase Φ (s.activateLiteralP x) := hb.of_afr b4 (activateLiteral_asg s x) b1 (activateLiteral_sz s x)
    have hs1 : ImpStruct N (s.activateLiteralP x) := hs.of_afr b4 (activateLiteral_sz s x)
    have hA : asgF (s.activateLiteralP x).asg = asgF s.asg := by funext v; unfold asgF; rw [b4.values]
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := ih (s.activateLiteralP x) hb1 hs1 (fun y hy => by
      obtain ⟨h1, h2⟩ := hL y (List.mem_cons_of_mem _ hy)
      exact ⟨by unfold ValidLit at *; rw [b4.vars]; exact h1, by rw [hA]; exact h2⟩)
    simp only [List.foldl_cons]
    refine ⟨c1, c2, c3.trans b4, fun y hy => ?_, fun v hv => c5 v (b3 v hv), ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact c5 _ b2
      · exact c4 y hy
    · rw [c6, activateLiteral_asg s x]

end Solver
end LeanKissat
