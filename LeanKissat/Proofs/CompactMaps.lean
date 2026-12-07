import LeanKissat.Proofs.CompactP
import LeanKissat.Proofs.CompactFields

/-!
# The import and export maps after compaction

`compactUnits_spec`, `compactExport_spec`: the loops of `compact_units` and `compact_export`.
`finTail_maps`: the maps after the finalization. `collect_chain`: the maps of the compacting
collection come from the finalization of the state after the sweep.
-/

namespace LeanKissat
namespace Solver
open Arena

/-- The value `compact_units` gives the import of a unit. -/
def unitLit (mf : Lit) (u : UInt32) : Lit := if u32ToInt u < 0 then NOT mf else mf

/-- The import map after `compact_units`. -/
structure CUOut (IL units : U32Vec) (mf : Lit) (k : Nat) (il : U32Vec) : Prop where
  size : il.size = IL.size
  other : ∀ e, (∀ i < k, (u32ToInt (units.get! i)).natAbs ≠ e) → il.get! e = IL.get! e
  unit : ∀ e < IL.size, ∀ i0 < k, (u32ToInt (units.get! i0)).natAbs = e →
    ∃ i < k, (u32ToInt (units.get! i)).natAbs = e ∧ il.get! e = unitLit mf (units.get! i)

theorem compactUnits_spec (s : Solver) (mf : Lit) :
    ∃ il, CUOut s.importLit s.units mf s.units.size il ∧ s.compactUnits mf = { s with importLit := il } := by
  unfold compactUnits
  dsimp only [Id.run]
  have key := forIn_range_yield (fun k (il : U32Vec) => CUOut s.importLit s.units mf k il) s.units.size
    (fun i (il : U32Vec) =>
      if ((if u32ToInt (s.units.get! i) < 0 then NOT mf else mf) != il.get! (u32ToInt (s.units.get! i)).natAbs) = true then
        pure (ForInStep.yield (il.set! (u32ToInt (s.units.get! i)).natAbs
          (if u32ToInt (s.units.get! i) < 0 then NOT mf else mf)))
      else pure (ForInStep.yield il))
    (fun i il hi h => by
      have hm : (if u32ToInt (s.units.get! i) < 0 then NOT mf else mf) = unitLit mf (s.units.get! i) := rfl
      rw [hm]
      generalize he0 : (u32ToInt (s.units.get! i)).natAbs = e0
      by_cases hc : (unitLit mf (s.units.get! i) != il.get! e0) = true
      · rw [ite_eq_left hc]
        refine ⟨_, rfl, ⟨by rw [U32Vec.size_set!, h.size], fun e he => ?_, fun e he i0 hi0 hu => ?_⟩⟩
        · have hne : e0 ≠ e := fun h' => he i (by omega) (by rw [he0, h'])
          rw [U32Vec.get!_set!_ne _ _ _ _ hne]
          exact h.other e (fun i' hi' => he i' (by omega))
        · by_cases hee : e = e0
          · subst hee
            refine ⟨i, by omega, he0, ?_⟩
            rw [U32Vec.get!_set!_self _ _ _ (by rw [h.size]; exact he)]
          · have hi0' : i0 < i := by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi0 with h' | h'
              · exact h'
              · subst h'; exact absurd (hu.symm.trans he0) hee
            obtain ⟨i', hi', g1, g2⟩ := h.unit e he i0 hi0' hu
            refine ⟨i', by omega, g1, ?_⟩
            rw [U32Vec.get!_set!_ne _ _ _ _ (Ne.symm hee)]; exact g2
      · rw [ite_eq_right hc]
        have heq : il.get! e0 = unitLit mf (s.units.get! i) := by have := hc; simp at this; exact this.symm
        refine ⟨_, rfl, ⟨h.size, fun e he => h.other e (fun i' hi' => he i' (by omega)), fun e he i0 hi0 hu => ?_⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi0 with h' | h'
        · obtain ⟨i', hi', g1, g2⟩ := h.unit e he i0 h' hu
          exact ⟨i', by omega, g1, g2⟩
        · subst h'
          rw [he0] at hu; subst hu
          exact ⟨i0, by omega, he0, heq⟩)
    s.importLit ⟨rfl, fun _ _ => rfl, fun e _ i0 hi0 _ => absurd hi0 (by omega)⟩
  exact ⟨_, key, rfl⟩



/-- `compact_export`: the export map is moved along an index map `ρ` (with inverse `σ` on the
  kept indices `K`), given the imports of the kept exports. -/
theorem compactExport_spec (s : Solver) (v : UInt32) (K : Nat → Prop) (ρ σ : Nat → Nat) (n' : Nat)
    (hK : ∀ j < s.exportMap.size, s.exportMap.get! j ≠ 0 ↔ K j)
    (hKs : ∀ j, K j → j < s.exportMap.size)
    (hI : ∀ j, K j → (s.importBits.get! (s.exportMap.get! j).toNat &&& ImportBits.eliminated) = 0 ∧
      (IDX (s.importLit.get! (s.exportMap.get! j).toNat)).toNat = ρ j)
    (hle : ∀ j, K j → ρ j ≤ j) (hρ : ∀ j, K j → ρ j < n' ∧ σ (ρ j) = j)
    (hσ : ∀ p < n', K (σ p) ∧ ρ (σ p) = p) (hv : v.toNat = n') (hn' : n' ≤ s.exportMap.size) :
    (s.compactExport v).exportMap.size = n' ∧
    ∀ p < n', (s.compactExport v).exportMap.get! p = s.exportMap.get! (σ p) := by
  unfold compactExport
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun ex : U32Vec => ex.size = s.exportMap.size ∧
      ∀ p, ex.get! p = if p < n' ∧ σ p < s.exportMap.size then s.exportMap.get! (σ p) else s.exportMap.get! p)
    (P := fun r : Solver => r.exportMap.size = n' ∧ ∀ p < n', r.exportMap.get! p = s.exportMap.get! (σ p)) ?_ ?_
  rotate_right
  · intro ex ⟨k1, k2⟩
    refine ⟨by show (ex.shrink v.toNat).size = n'; rw [U32Vec.size_shrink, k1, hv]; omega, fun p hp => ?_⟩
    show (ex.shrink v.toNat).get! p = _
    rw [U32Vec.get!_shrink, ite_eq_left (by rw [hv]; exact hp), k2 p,
      ite_eq_left ⟨hp, hKs _ (hσ p hp).1⟩]
  exact forIn_range_yield (fun k (ex : U32Vec) => ex.size = s.exportMap.size ∧
      ∀ p, ex.get! p = if p < n' ∧ σ p < k then s.exportMap.get! (σ p) else s.exportMap.get! p) s.exportMap.size
    (fun iidx (ex : U32Vec) =>
      if (ex.get! iidx == 0) = true then pure (ForInStep.yield ex)
      else if (s.importBits.get! (ex.get! iidx).toNat &&& ImportBits.eliminated != 0) = true then
        pure (ForInStep.yield ex)
      else pure (ForInStep.yield (ex.set! (IDX (s.importLit.get! (ex.get! iidx).toNat)).toNat (ex.get! iidx))))
    (fun k ex hk h => by
      obtain ⟨hsz, hex⟩ := h
      have hkk : ex.get! k = s.exportMap.get! k := by
        rw [hex k]
        apply ite_eq_right
        rintro ⟨hp, hs⟩
        have := (hσ k hp).2
        have := hle _ (hσ k hp).1
        omega
      rw [hkk]
      by_cases h0 : (s.exportMap.get! k == 0) = true
      · rw [ite_eq_left h0]
        have hnK : ¬ K k := fun hk' => ((hK k hk).mpr hk') (by simpa using h0)
        refine ⟨_, rfl, hsz, fun p => ?_⟩
        rw [hex p]
        by_cases hp : p < n' ∧ σ p < k
        · rw [ite_eq_left hp, ite_eq_left ⟨hp.1, by omega⟩]
        · rw [ite_eq_right hp]
          by_cases hp' : p < n' ∧ σ p < k + 1
          · exfalso
            have : σ p = k := by omega
            exact hnK (this ▸ (hσ p hp'.1).1)
          · rw [ite_eq_right hp']
      · rw [ite_eq_right h0]
        have hKk : K k := (hK k hk).mp (by simpa using h0)
        obtain ⟨i1, i2⟩ := hI k hKk
        rw [ite_eq_right (by simp [i1])]
        rw [i2]
        refine ⟨_, rfl, by rw [U32Vec.size_set!, hsz], fun p => ?_⟩
        obtain ⟨r1, r2⟩ := hρ k hKk
        by_cases hpk : ρ k = p
        · subst hpk
          rw [U32Vec.get!_set!_self _ _ _ (by rw [hsz]; have := hle k hKk; omega), ite_eq_left ⟨r1, by omega⟩, r2]
        · rw [U32Vec.get!_set!_ne _ _ _ _ hpk, hex p]
          by_cases hp : p < n' ∧ σ p < k
          · rw [ite_eq_left hp, ite_eq_left ⟨hp.1, by omega⟩]
          · rw [ite_eq_right hp]
            by_cases hp' : p < n' ∧ σ p < k + 1
            · exfalso
              have e : σ p = k := by omega
              apply hpk; rw [← e]; exact (hσ p hp'.1).2
            · rw [ite_eq_right hp'])
    s.exportMap ⟨rfl, fun p => by rw [ite_eq_right (by omega)]⟩



/-- The import data (`importBits`, `importLit`, `units`) of a solver. -/
def impD (s : Solver) := (s.importBits, s.importLit, s.units)

theorem decreaseSize_m (s : Solver) : impD s.decreaseSize = impD s ∧ s.decreaseSize.exportMap = s.exportMap :=
  ⟨rfl, rfl⟩
theorem compactBT_m (s : Solver) (v : UInt32) :
    impD (s.compactBestAndTargetValues v) = impD s ∧ (s.compactBestAndTargetValues v).exportMap = s.exportMap :=
  ⟨rfl, rfl⟩
theorem compactExport_m (s : Solver) (v : UInt32) : impD (s.compactExport v) = impD s := rfl
theorem compactFrames_m (s : Solver) : impD s.compactFrames = impD s ∧ s.compactFrames.exportMap = s.exportMap :=
  ⟨rfl, rfl⟩
theorem compactScores_m (s : Solver) (v : UInt32) :
    impD (s.compactScores v) = impD s ∧ (s.compactScores v).exportMap = s.exportMap := by
  unfold compactScores; dsimp only [Id.run]; split <;> exact ⟨rfl, rfl⟩
theorem compactQueue_m (s : Solver) : impD s.compactQueueP = impD s ∧ s.compactQueueP.exportMap = s.exportMap := by
  rw [compactQueueP_with]; exact ⟨rfl, rfl⟩
theorem withVars_m (s : Solver) (v : UInt32) :
    impD ({ s with vars := v } : Solver) = impD s ∧ ({ s with vars := v } : Solver).exportMap = s.exportMap := ⟨rfl, rfl⟩

/-- The maps after the tail of the finalization. -/
theorem finTail_maps (S : Solver) (vars : UInt32) (mf : Lit) :
    (finTail S vars mf).importBits = S.importBits ∧ (finTail S vars mf).units = S.units ∧
    ∃ T : Solver, T.exportMap = S.exportMap ∧ T.importBits = S.importBits ∧
      T.importLit = (if (mf != INVALID_LIT) = true then (S.compactTrail.compactLiteralsLoop.compactUnits mf).importLit
        else S.importLit) ∧
      (finTail S vars mf).importLit = T.importLit ∧
      (finTail S vars mf).exportMap = (T.compactExport vars).exportMap := by
  rw [finTail_eq]
  generalize hU : (if (mf != INVALID_LIT) = true then S.compactTrail.compactLiteralsLoop.compactUnits mf
    else S.compactTrail.compactLiteralsLoop) = U
  have eU : impD U = (S.importBits, (if (mf != INVALID_LIT) = true then
      (S.compactTrail.compactLiteralsLoop.compactUnits mf).importLit else S.importLit), S.units) ∧
      U.exportMap = S.exportMap := by
    rw [← hU]; split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  obtain ⟨q1, q2⟩ := compactQueue_m U
  obtain ⟨c1, c2⟩ := compactScores_m U.compactQueueP vars
  obtain ⟨f1, f2⟩ := compactFrames_m (U.compactQueueP.compactScores vars)
  generalize (U.compactQueueP.compactScores vars).compactFrames = T at f1 f2 ⊢
  have tD : impD T = impD U := f1.trans (c1.trans q1)
  have tE : T.exportMap = U.exportMap := f2.trans (c2.trans q2)
  have x1 := compactExport_m T vars
  obtain ⟨b1, b2⟩ := compactBT_m (T.compactExport vars) vars
  obtain ⟨w1, w2⟩ := withVars_m ((T.compactExport vars).compactBestAndTargetValues vars) vars
  obtain ⟨d1, d2⟩ := decreaseSize_m ({ (T.compactExport vars).compactBestAndTargetValues vars with vars := vars } : Solver)
  have fD := d1.trans (w1.trans (b1.trans x1))
  have fE := d2.trans (w2.trans b2)
  have hD := tD.trans eU.1
  simp only [impD, Prod.mk.injEq] at fD hD
  refine ⟨by rw [fD.1, hD.1], by rw [fD.2.2, hD.2.2], T, by rw [tE, eU.2], hD.1, hD.2.1, fD.2.1, fE⟩


/-- The compacting collection: its maps are the maps of the finalization of the swept state, whose
  maps are those of `compactLiterals`. -/
theorem collect_chain {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u) :
    ∃ (st : U32Vec × ByteArray × U32Vec × Lit × UInt32) (X : Solver), CLInv u u.vars.toNat st ∧ X.importLit = st.1 ∧ X.importBits = st.2.1 ∧ X.exportMap = st.2.2.1 ∧
      X.units = u.units ∧ X.vars = u.vars ∧ actF X.flags = actF u.flags ∧ fxS X.flags = fxS u.flags ∧
      X.queue = u.queue ∧ X.scores = u.scores ∧
      impQ (u.sparseCollectP true 0) = impQ (X.finalizeCompactingP st.2.2.2.2 st.2.2.2.1) := by
  obtain ⟨st, hI, hcl⟩ := compactLiterals_spec u h.em
  unfold sparseCollectP
  simp only [ite_true]
  rw [sparseCollectCompact_eq]
  have e1 : u.compactLiterals.2.2 = cu1 u st := by rw [hcl]
  have e2 : u.compactLiterals.1 = st.2.2.2.2 := by rw [hcl]
  have e3 : u.compactLiterals.2.1 = st.2.2.2.1 := by rw [hcl]
  rw [e1, e2, e3]
  obtain ⟨F1, _, _, _, F5, F6⟩ := flushAllMap_spec (h.faHyp hI id)
  have u2L : ((cu1 u st).flushAllWatchedClausesMap 0).importLit = st.1 := by
    have := congrArg Solver.importLit F1; exact this
  have u2B : ((cu1 u st).flushAllWatchedClausesMap 0).importBits = st.2.1 := by
    have := congrArg Solver.importBits F1; exact this
  have u2E : ((cu1 u st).flushAllWatchedClausesMap 0).exportMap = st.2.2.1 := by
    have := congrArg Solver.exportMap F1; exact this
  have u2U : ((cu1 u st).flushAllWatchedClausesMap 0).units = u.units := by
    have := congrArg Solver.units F1; exact this
  have u2V : ((cu1 u st).flushAllWatchedClausesMap 0).vars = u.vars := by
    have := congrArg Solver.vars F1; exact this
  have u2Q : ((cu1 u st).flushAllWatchedClausesMap 0).queue = u.queue := by
    have := congrArg Solver.queue F1; exact this
  have u2H : ((cu1 u st).flushAllWatchedClausesMap 0).scores = u.scores := by
    have := congrArg Solver.scores F1; exact this
  generalize (cu1 u st).flushAllWatchedClausesMap 0 = u2 at F5 F6 u2L u2B u2E u2U u2V u2Q u2H ⊢
  have hiK := sweep_impK u2 0 u2.mapLiteral
  have hiQ := sweep_impQ u2 0 u2.mapLiteral
  generalize u2.sparseSweepGarbageClauses 0 u2.mapLiteral = rb at hiK hiQ ⊢
  obtain ⟨res, u3⟩ := rb
  simp only at hiK hiQ ⊢
  unfold impK at hiK
  simp only [Prod.mk.injEq] at hiK
  obtain ⟨k1, k2, k3, k4, k5⟩ := hiK
  have kU : u3.units = u2.units := by
    have := congrArg (fun p : Queue × Heap × ByteArray × U32Vec × U32Vec × ByteArray × U32Vec => p.2.2.2.1) hiQ
    exact this
  have kQ : u3.queue = u2.queue := by
    have := congrArg (fun p : Queue × Heap × ByteArray × U32Vec × U32Vec × ByteArray × U32Vec => p.1) hiQ
    exact this
  have kH : u3.scores = u2.scores := by
    have := congrArg (fun p : Queue × Heap × ByteArray × U32Vec × U32Vec × ByteArray × U32Vec => p.2.1) hiQ
    exact this
  refine ⟨st, u3, hI, k1.trans u2L, k2.trans u2B, k3.trans u2E, kU.trans u2U, k5.trans u2V,
    by rw [k4, F5], by rw [k4, F6], kQ.trans u2Q, kH.trans u2H, ?_⟩
  rw [rewatch_impQ]
  split
  · exact move_impQ _ _
  · rfl


/-- The maps of the compacted state `b` in terms of the state `u` before compaction. -/
structure BMaps (u b : Solver) : Prop where
  imp : ∀ e, b.Imported e ↔ u.Imported e ∧
    ∀ j < u.vars.toNat, dropV u.flags j = true → (u.exportMap.get! j).toNat ≠ e
  elim : ∀ e, (b.importBits.get! e &&& ImportBits.eliminated) = (u.importBits.get! e &&& ImportBits.eliminated)
  unfixed : ∀ e, b.Imported e → fixF u.flags (IDX (u.importLit.get! e)).toNat = false →
    b.importLit.get! e = newLit u.flags (u.importLit.get! e)
  fixedT : ∀ e, b.Imported e → fixF u.flags (IDX (u.importLit.get! e)).toNat = true →
    u.RootTrue (u.importLit.get! e) → b.importLit.get! e = mfx u
  fixedF : ∀ e, b.Imported e → fixF u.flags (IDX (u.importLit.get! e)).toNat = true →
    ¬ u.RootTrue (u.importLit.get! e) → b.importLit.get! e = NOT (mfx u)
  emsz : b.exportMap.size = cntK u.flags u.vars.toNat
  em : ∀ p < cntK u.flags u.vars.toNat, b.exportMap.get! p = u.exportMap.get! (sigV u.flags u.vars.toNat p)
  units : b.units = u.units
  ilsz : b.importLit.size = u.importLit.size
  ibit : ∀ e, b.ImpBit e ↔ u.ImpBit e ∧ ∀ j < u.vars.toNat, clrV u.flags j = true → (u.exportMap.get! j).toNat ≠ e
  eil : ∀ e, u.ElimImp e → b.importLit.get! e = u.importLit.get! e

/-- Root-true literals are not root-false. -/
theorem rootTrue_not {s : Solver} (hc : s.Core) {l : Lit} (h : s.RootTrue l) : ¬ s.RootTrue (NOT l) :=
  fun h' => (hc.valCons (NOT l)).2 ⟨h'.1, (hc.valCons l).1.mp h.1⟩

/-- The variable of a root-true literal is fixed. -/
theorem fixF_of_root {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u) {l : Lit} (hl : u.RootTrue l) :
    (IDX l).toNat < u.vars.toNat ∧ fixF u.flags (IDX l).toNat = true := by
  have hc := h.sinv.core
  have hxv : (IDX l).toNat < u.vars.toNat := by
    apply Classical.byContradiction; intro hge
    have h0 := h.sinv.rsizes.2.2.1 l.toNat (by rw [IDX_toNat] at hge; omega)
    have := hl.1; unfold IsTrue at this; rw [h0] at this; simp [VAL_TRUE] at this
  refine ⟨hxv, (h.act.fixd _ hxv).mpr ⟨asgF_of_true hc hl.1, ?_⟩⟩
  have := hl.2; unfold lvl at this
  exact UInt32.toNat_inj.mp (by rw [this]; rfl)

/-- The internal literal of an imported external variable: unfixed ones are exported by their variable,
  fixed ones are units. -/
theorem imported_cases {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u) (hU : UnitsOK u) {e : Nat}
    (he : u.Imported e) :
    (fixF u.flags (IDX (u.importLit.get! e)).toNat = false →
      (u.exportMap.get! (IDX (u.importLit.get! e)).toNat).toNat = e ∧
      u.importLit.get! e = LIT (UInt32.ofNat (IDX (u.importLit.get! e)).toNat)) ∧
    (fixF u.flags (IDX (u.importLit.get! e)).toNat = true →
      ∃ i < u.units.size, (u32ToInt (u.units.get! i)).natAbs = e) := by
  obtain ⟨E, U1, U2, _, _⟩ := hU
  have hsm := h.sinv.ws.varsBound
  have hidx : ∀ i < u.units.size, (u32ToInt (u.units.get! i)).natAbs = e →
      fixF u.flags (IDX (u.importLit.get! e)).toNat = true := by
    intro i hi hie
    have hr := (U1 i hi).2
    have hI : IDX (u.intLit (u32ToInt (u.units.get! i))) = IDX (u.importLit.get! e) := by
      unfold intLit; dsimp only; rw [hie]; split
      · rw [IDX_NOT]
      · rfl
    have := (fixF_of_root h hr).2
    rw [hI] at this; exact this
  rcases U2 e he with ⟨y, hy, hey, hfy⟩ | ⟨i, hi, hie⟩
  · have hl : u.importLit.get! e = LIT (UInt32.ofNat y) := by rw [← hey]; exact E.lit hy (by rw [hey]; exact he)
    have hx : (IDX (u.importLit.get! e)).toNat = y := by
      rw [hl]; rw [IDX_LIT_toNat _ (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega)]
      exact UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
    refine ⟨fun _ => ⟨by rw [hx]; exact hey, by rw [hx]; exact hl⟩, fun hf => ?_⟩
    rw [hx] at hf; rw [hfy] at hf; simp at hf
  · refine ⟨fun hf => ?_, fun _ => ⟨i, hi, hie⟩⟩
    rw [hidx i hi hie] at hf; simp at hf

theorem ff0_of_keep {f : U32Vec} {n j : Nat} (hj : j < n) (hf : fixF f j = true) (hk : keepV f j = true) :
    ff0 f n = j := by
  have h1 : firstF f j = true := by
    unfold keepV at hk; rw [hf] at hk; simpa using hk
  unfold firstF at h1
  exact find_fixF_of hj hf (by simp at h1; simpa using h1.2)

/-- The new literal of a literal of the kept fixed variable is `mfixed` or its negation. -/
theorem newLit_mfx {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u) {l : Lit}
    (hx : (IDX l).toNat < u.vars.toNat) (hf : fixF u.flags (IDX l).toNat = true)
    (hk : keepV u.flags (IDX l).toNat = true) :
    (u.RootTrue l → newLit u.flags l = mfx u) ∧ (¬ u.RootTrue l → newLit u.flags l = NOT (mfx u)) := by
  have hc := h.sinv.core
  have hsm := h.sinv.ws.varsBound
  have hj := ff0_of_keep hx hf hk
  obtain ⟨ha, hl0⟩ := (h.act.fixd _ hx).mp hf
  have hiv : UInt32.ofNat (IDX l).toNat = IDX l := UInt32.ofNat_toNat
  have hlit := lit_of_idx l
  -- the positive literal of the variable is assigned at level 0
  have hlv : u.level' (LIT (IDX l)) = 0 := by
    unfold level'; rw [IDX_LIT' _ (by omega)]; exact hl0
  have hassigned : u.IsTrue (LIT (IDX l)) ∨ u.IsFalse (LIT (IDX l)) := by
    apply assigned_of_asgF hc; rw [IDX_LIT' _ (by omega)]; exact ha
  have hfv : vFalse (u.fixedValue (LIT (IDX l))) = true ↔ u.IsFalse (LIT (IDX l)) := by
    unfold fixedValue; rw [hlv]
    rcases hassigned with ht | hfl
    · have : u.value (LIT (IDX l)) = VAL_TRUE := ht
      rw [this]; simp [VAL_TRUE, vFalse]
      intro hfl; exact (hc.valCons _).2 ⟨ht, hfl⟩
    · have : u.value (LIT (IDX l)) = VAL_FALSE := hfl
      rw [this]; simp [VAL_FALSE, vFalse]; exact hfl
  have hlvl : u.lvl l = 0 := by unfold lvl; rw [hl0]; rfl
  unfold mfx newLit
  dsimp only
  rw [hj, hiv]
  generalize LIT (UInt32.ofNat (cntK u.flags (IDX l).toNat)) = L
  cases hneg : NEGATED l
  · -- l is the positive literal
    simp only [hneg, Bool.false_eq_true, ite_false] at hlit ⊢
    rw [hlit] at hassigned hfv ⊢
    constructor
    · intro hr
      have hnf : ¬ u.IsFalse l := fun hfl => (hc.valCons _).2 ⟨hr.1, hfl⟩
      rw [ite_eq_right (fun e => hnf (hfv.mp e))]
    · intro hr
      have hfl : u.IsFalse l := by
        rcases hassigned with ht | hfl
        · exact absurd ⟨ht, hlvl⟩ hr
        · exact hfl
      rw [ite_eq_left (hfv.mpr hfl), NOT_NOT]
  · simp only [hneg, ite_true] at hlit ⊢
    have hP : LIT (IDX l) = NOT l := by
      rw [show NOT l = NOT (NOT (LIT (IDX l))) by rw [hlit], NOT_NOT]
    rw [hP] at hassigned hfv ⊢
    constructor
    · intro hr
      have hfl : u.IsFalse (NOT l) := (hc.valCons l).1.mp hr.1
      rw [ite_eq_left (hfv.mpr hfl)]
    · intro hr
      have hnf : ¬ u.IsFalse (NOT l) := by
        intro hfl
        apply hr
        exact ⟨(hc.valCons l).1.mpr hfl, hlvl⟩
      rw [ite_eq_right (fun e => hnf (hfv.mp e))]

theorem unit_fixed {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u) (hU : UnitsOK u) {e : Nat}
    {i : Nat} (hi : i < u.units.size) (hie : (u32ToInt (u.units.get! i)).natAbs = e) :
    fixF u.flags (IDX (u.importLit.get! e)).toNat = true := by
  have hr := (hU.2.1 i hi).2
  have hI : IDX (u.intLit (u32ToInt (u.units.get! i))) = IDX (u.importLit.get! e) := by
    unfold intLit; dsimp only; rw [hie]; split
    · rw [IDX_NOT]
    · rfl
  have := (fixF_of_root h hr).2
  rw [hI] at this; exact this

theorem keepV_not_drop {f : U32Vec} {j : Nat} (h : keepV f j = true) : dropV f j = false := by
  unfold keepV firstF at h; unfold dropV
  cases h1 : fixF f j <;> cases h2 : actF f j <;> simp_all

/-- For a live external variable, the dropped variables exporting it are the cleared ones. -/
theorem CmpPre.nclr_iff {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u) {e : Nat} (he : u.Imported e) :
    (∀ j < u.vars.toNat, clrV u.flags j = true → (u.exportMap.get! j).toNat ≠ e) ↔
      (∀ j < u.vars.toNat, dropV u.flags j = true → (u.exportMap.get! j).toNat ≠ e) := by
  constructor
  · intro hc j hj hd hje
    cases hel : elimF u.flags j
    · exact hc j hj (clrV_of_dropV hd hel) hje
    · have := (h.elink j hj).mp hel; rw [hje] at this; exact not_elimImp_of_imported he this
  · intro hd j hj hc hje; exact hd j hj (dropV_of_clrV hc) hje

/-- The export map after clearing the exports of the dropped variables. -/
theorem clearExport_keep {u u3 : Solver} {st : U32Vec × ByteArray × U32Vec × Lit × UInt32}
    (hI : CLInv u u.vars.toNat st) (hn : u.vars.toNat < 2 ^ 30)
    (hfna : ∀ v < u.vars.toNat, fixF u.flags v = true → actF u.flags v = false)
    (h3 : u3.exportMap = st.2.2.1) (h4 : u3.vars = u.vars)
    (ha : actF u3.flags = actF u.flags) (hx : fxS u3.flags = fxS u.flags) (j : Nat) :
    (clearExport u3).get! j = if j < u.vars.toNat then (if keepV u.flags j then u.exportMap.get! j else 0)
      else u.exportMap.get! j := by
  have hce := clearExport_spec u3 (by rw [h4]; exact hn) j
  rw [h4, firstF_congr hx, ha, h3, hI.em j] at hce
  rw [hce]
  by_cases hxn : j < u.vars.toNat
  · rw [ite_eq_left hxn]
    by_cases hk : keepV u.flags j = true
    · have hd : dropV u.flags j = false := keepV_not_drop hk
      have hnc : ¬ (j < u.vars.toNat ∧ firstF u.flags j = false ∧ actF u.flags j = false) := by
        rintro ⟨_, e1, e2⟩; unfold keepV at hk; rw [e1, e2] at hk; simp at hk
      rw [ite_eq_right hnc, ite_eq_right (fun h => by rw [dropV_of_clrV h.2] at hd; simp at hd), ite_eq_left hk]
    · rw [ite_eq_right hk]
      by_cases hc : j < u.vars.toNat ∧ firstF u.flags j = false ∧ actF u.flags j = false
      · rw [ite_eq_left hc]
      · exfalso
        apply hc
        refine ⟨hxn, ?_, ?_⟩
        · cases e : firstF u.flags j
          · rfl
          · exfalso; apply hk; unfold keepV; rw [e]; rfl
        · cases e : actF u.flags j
          · rfl
          · exfalso
            have hf0 : firstF u.flags j = false := by
              cases e' : firstF u.flags j
              · rfl
              · exfalso; apply hk; unfold keepV; rw [e']; rfl
            have hfix : fixF u.flags j = true := by
              apply Classical.byContradiction; intro hnf
              apply hk; unfold keepV; rw [hf0, e, Bool.eq_false_iff.mpr hnf]; rfl
            have := hfna j hxn hfix; rw [e] at this; simp at this
  · rw [ite_eq_right hxn, ite_eq_right (fun h' => hxn h'.1), ite_eq_right (fun h' => hxn h'.1)]

/-- The imported bit after `compactLiterals`. -/
theorem ib1_imported {u : Solver} {st : U32Vec × ByteArray × U32Vec × Lit × UInt32}
    (hI : CLInv u u.vars.toNat st) (e : Nat) :
    ((st.2.1.get! e &&& ImportBits.imported) ≠ 0 ↔ u.ImpBit e ∧
      ∀ j < u.vars.toNat, clrV u.flags j = true → (u.exportMap.get! j).toNat ≠ e) ∧
    (st.2.1.get! e &&& ImportBits.eliminated) = (u.importBits.get! e &&& ImportBits.eliminated) := by
  by_cases hd : ∃ j < u.vars.toNat, clrV u.flags j = true ∧ (u.exportMap.get! j).toNat = e
  · obtain ⟨j, hj, hdj, hje⟩ := hd
    have hA := hI.ibA j hj hdj
    rw [hje] at hA
    rw [hA]
    refine ⟨⟨fun hne => absurd ?_ hne, fun ⟨_, h2⟩ => absurd hje (h2 j hj hdj)⟩, ?_⟩
    · generalize u.importBits.get! e = w; simp only [ImportBits.imported]; bv_k
    · generalize u.importBits.get! e = w; simp only [ImportBits.imported, ImportBits.eliminated]; bv_k
  · have hne : ∀ j < u.vars.toNat, clrV u.flags j = true → (u.exportMap.get! j).toNat ≠ e :=
      fun j hj hdj hje => hd ⟨j, hj, hdj, hje⟩
    rw [hI.ibB e hne]
    exact ⟨⟨fun h' => ⟨h', hne⟩, fun h' => h'.1⟩, rfl⟩

theorem il1_unfixed {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u) (hU : UnitsOK u)
    {st : U32Vec × ByteArray × U32Vec × Lit × UInt32} (hI : CLInv u u.vars.toNat st) {e : Nat} (he : u.Imported e)
    (hnd : ∀ j < u.vars.toNat, dropV u.flags j = true → (u.exportMap.get! j).toNat ≠ e)
    (hf : fixF u.flags (IDX (u.importLit.get! e)).toNat = false) :
    st.1.get! e = newLit u.flags (u.importLit.get! e) := by
  obtain ⟨c1, c2⟩ := (imported_cases h hU he).1 hf
  have hsm := h.sinv.ws.varsBound
  generalize hx : (IDX (u.importLit.get! e)).toNat = x at c1 c2 hf
  have hxn : x < u.vars.toNat := by rw [← hx]; exact (h.imp.1 e he).2.1
  have hd : dropV u.flags x = false := by
    cases e' : dropV u.flags x
    · rfl
    · exact absurd c1 (hnd x hxn e')
  have hA := hI.ilA x hxn hd
  rw [c1] at hA
  rw [hA, c2, newLit_LIT _ (by omega)]
  unfold tgt
  have hff : firstF u.flags x = false := by unfold firstF; rw [hf]; rfl
  rw [ite_eq_right (by rw [hff]; simp), ite_eq_right (by rw [hf]; simp)]

/-- The import map after `compact_units` on the imported external variables. -/
theorem ilu_facts {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u) (hU : UnitsOK u)
    {st : U32Vec × ByteArray × U32Vec × Lit × UInt32} (hI : CLInv u u.vars.toNat st) {ILU : U32Vec}
    (hO : ∀ e, (∀ i < u.units.size, (u32ToInt (u.units.get! i)).natAbs ≠ e) → ILU.get! e = st.1.get! e)
    (hUn : anyFixed u.flags u.vars.toNat = true → ∀ e < st.1.size, ∀ i0 < u.units.size,
      (u32ToInt (u.units.get! i0)).natAbs = e →
      ∃ i < u.units.size, (u32ToInt (u.units.get! i)).natAbs = e ∧ ILU.get! e = unitLit (mfx u) (u.units.get! i))
    {e : Nat} (he : u.Imported e)
    (hnd : ∀ j < u.vars.toNat, dropV u.flags j = true → (u.exportMap.get! j).toNat ≠ e) :
    (fixF u.flags (IDX (u.importLit.get! e)).toNat = false → ILU.get! e = newLit u.flags (u.importLit.get! e)) ∧
    (fixF u.flags (IDX (u.importLit.get! e)).toNat = true → u.RootTrue (u.importLit.get! e) →
      ILU.get! e = mfx u) ∧
    (fixF u.flags (IDX (u.importLit.get! e)).toNat = true → ¬ u.RootTrue (u.importLit.get! e) →
      ILU.get! e = NOT (mfx u)) := by
  have hc := h.sinv.core
  have hxn : (IDX (u.importLit.get! e)).toNat < u.vars.toNat := (h.imp.1 e he).2.1
  refine ⟨fun hf => ?_, fun hf hr => ?_, fun hf hr => ?_⟩
  · rw [hO e (fun i hi hie => by rw [unit_fixed h hU hi hie] at hf; simp at hf)]
    exact il1_unfixed h hU hI he hnd hf
  all_goals
    obtain ⟨i0, hi0, hie0⟩ := (imported_cases h hU he).2 hf
    have hany : anyFixed u.flags u.vars.toNat = true := (anyFixed_iff _ _).mpr ⟨_, hxn, hf⟩
    have hesz : e < st.1.size := by rw [hI.ilsz]; exact (h.imp.1 e he).1
    obtain ⟨i, hi, hie, hv⟩ := hUn hany e hesz i0 hi0 hie0
    have hr0 := (hU.2.1 i hi).2
    have hil : u.intLit (u32ToInt (u.units.get! i)) =
        if u32ToInt (u.units.get! i) < 0 then NOT (u.importLit.get! e) else u.importLit.get! e := by
      unfold intLit; dsimp only; rw [hie]
    rw [hil] at hr0
    rw [hv]; unfold unitLit
  · by_cases hneg : u32ToInt (u.units.get! i) < 0
    · rw [ite_eq_left hneg] at hr0; exact absurd hr0 (rootTrue_not hc hr)
    · rw [ite_eq_right hneg]
  · by_cases hneg : u32ToInt (u.units.get! i) < 0
    · rw [ite_eq_left hneg]
    · rw [ite_eq_right hneg] at hr0; exact absurd hr0 hr

theorem idx_mfx (u : Solver) (hn : u.vars.toNat < 2 ^ 30) :
    (IDX (mfx u)).toNat = cntK u.flags (ff0 u.flags u.vars.toNat) ∧
    (IDX (NOT (mfx u))).toNat = cntK u.flags (ff0 u.flags u.vars.toNat) := by
  have h1 : cntK u.flags (ff0 u.flags u.vars.toNat) < 2 ^ 30 := by
    have := cntK_le u.flags (ff0 u.flags u.vars.toNat)
    have : ff0 u.flags u.vars.toNat < 2 ^ 30 ∨ ff0 u.flags u.vars.toNat = 0 := by
      unfold ff0
      cases e : (List.range u.vars.toNat).find? (fixF u.flags) with
      | none => right; rfl
      | some k => left; have := List.mem_of_find?_eq_some e; simp at this; simp; omega
    rcases this with h | h <;> omega
  have hL : (IDX (LIT (UInt32.ofNat (cntK u.flags (ff0 u.flags u.vars.toNat))))).toNat =
      cntK u.flags (ff0 u.flags u.vars.toNat) := by
    rw [IDX_LIT_toNat _ (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega)]
    exact UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  rw [IDX_NOT]
  unfold mfx; dsimp only
  split
  · rw [IDX_NOT]; exact ⟨hL, hL⟩
  · exact ⟨hL, hL⟩

/-- The export map after `compact_export`. -/
theorem bmaps_em {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u) (hU : UnitsOK u)
    {st : U32Vec × ByteArray × U32Vec × Lit × UInt32} {X T F : Solver} (hI : CLInv u u.vars.toNat st)
    (x2 : X.importBits = st.2.1) (x3 : X.exportMap = st.2.2.1) (x5 : X.vars = u.vars)
    (x6 : actF X.flags = actF u.flags) (x7 : fxS X.flags = fxS u.flags)
    (t1 : T.exportMap = clearExport X) (t2 : T.importBits = X.importBits)
    (hF : ∀ e, F.Imported e →
      (fixF u.flags (IDX (u.importLit.get! e)).toNat = false → T.importLit.get! e = newLit u.flags (u.importLit.get! e)) ∧
      (fixF u.flags (IDX (u.importLit.get! e)).toNat = true → u.RootTrue (u.importLit.get! e) → T.importLit.get! e = mfx u) ∧
      (fixF u.flags (IDX (u.importLit.get! e)).toNat = true → ¬ u.RootTrue (u.importLit.get! e) →
        T.importLit.get! e = NOT (mfx u)))
    (hIb : ∀ e, F.Imported e ↔ u.Imported e ∧ ∀ j < u.vars.toNat, dropV u.flags j = true → (u.exportMap.get! j).toNat ≠ e) :
    (T.compactExport st.2.2.2.2).exportMap.size = cntK u.flags u.vars.toNat ∧
    ∀ p < cntK u.flags u.vars.toNat, (T.compactExport st.2.2.2.2).exportMap.get! p =
      u.exportMap.get! (sigV u.flags u.vars.toNat p) := by
  have hsm := h.sinv.ws.varsBound
  have hEM := h.em
  have hE := hU.1
  have hEsz := hU.2.2.2.2.1
  have hCE := clearExport_keep hI hsm h.fna x3 x5 x6 x7
  have hEX : ∀ j, T.exportMap.get! j = if j < u.vars.toNat then (if keepV u.flags j then u.exportMap.get! j else 0)
      else u.exportMap.get! j := fun j => by rw [t1]; exact hCE j
  have hbeyond : ∀ j, ¬ j < u.vars.toNat → u.exportMap.get! j = 0 := fun j hj => by
    rw [U32Vec.get!_eq, dite_eq_right (by rw [hEsz]; exact hj)]
  have hK : ∀ j < T.exportMap.size, T.exportMap.get! j ≠ 0 ↔ (j < u.vars.toNat ∧ keepV u.flags j = true) := by
    intro j _
    rw [hEX j]
    by_cases hj : j < u.vars.toNat
    · rw [ite_eq_left hj]
      by_cases hk : keepV u.flags j = true
      · rw [ite_eq_left hk]
        have := hEM.pos j hj
        exact ⟨fun _ => ⟨hj, hk⟩, fun _ e => by rw [e] at this; simp at this⟩
      · rw [ite_eq_right hk]; exact ⟨fun h' => absurd rfl h', fun h' => absurd h'.2 hk⟩
    · rw [ite_eq_right hj, hbeyond j hj]; exact ⟨fun h' => absurd rfl h', fun h' => absurd h'.1 hj⟩
  have hKs : ∀ j, (j < u.vars.toNat ∧ keepV u.flags j = true) → j < T.exportMap.size := by
    intro j ⟨hj, hk⟩
    apply U32Vec.lt_size_of_get!_ne
    rw [hEX j, ite_eq_left hj, ite_eq_left hk]
    intro e; have := hEM.pos j hj; rw [e] at this; simp at this
  have hIm : ∀ j, (j < u.vars.toNat ∧ keepV u.flags j = true) →
      (T.importBits.get! (T.exportMap.get! j).toNat &&& ImportBits.eliminated) = 0 ∧
      (IDX (T.importLit.get! (T.exportMap.get! j).toNat)).toNat = cntK u.flags j := by
    intro j ⟨hj, hk⟩
    rw [hEX j, ite_eq_left hj, ite_eq_left hk]
    have hne := hEM.nelim hj (keepV_not_drop hk)
    obtain ⟨ei, el⟩ := h.live hj hne
    have hnd : ∀ j' < u.vars.toNat, dropV u.flags j' = true → (u.exportMap.get! j').toNat ≠ (u.exportMap.get! j).toNat := by
      intro j' hj' hd he'
      have := hEM.inj j hj j' hj' hne he'.symm
      subst this; rw [keepV_not_drop hk] at hd; simp at hd
    have hFi : F.Imported (u.exportMap.get! j).toNat := (hIb _).mpr ⟨ei, hnd⟩
    refine ⟨?_, ?_⟩
    · rw [t2, x2, (ib1_imported hI _).2]; exact (h.imp.1 _ ei).2.2
    · have hx : (IDX (u.importLit.get! (u.exportMap.get! j).toNat)).toNat = j := by
        rw [el, IDX_LIT_toNat _ (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega)]
        exact UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
      obtain ⟨f1, f2, f3⟩ := hF _ hFi
      rw [hx] at f1 f2 f3
      cases hf : fixF u.flags j
      · have hcj := cntK_le u.flags j
        have hc32 : (UInt32.ofNat (cntK u.flags j)).toNat = cntK u.flags j :=
          UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
        rw [f1 hf, el, newLit_LIT _ (by omega), IDX_LIT_toNat _ (by rw [hc32]; omega), hc32]
      · have h0 := ff0_of_keep hj hf hk
        obtain ⟨m1, m2⟩ := idx_mfx u hsm
        rw [h0] at m1 m2
        by_cases hr : u.RootTrue (u.importLit.get! (u.exportMap.get! j).toNat)
        · rw [f2 hf hr]; exact m1
        · rw [f3 hf hr]; exact m2
  have hv : st.2.2.2.2.toNat = cntK u.flags u.vars.toNat := by
    rw [hI.vars]; exact UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; have := cntK_le u.flags u.vars.toNat; omega)
  have hn' : cntK u.flags u.vars.toNat ≤ T.exportMap.size := by
    by_cases h0 : cntK u.flags u.vars.toNat = 0
    · omega
    · obtain ⟨g1, g2, g3⟩ := sigV_spec u.flags (show cntK u.flags u.vars.toNat - 1 < cntK u.flags u.vars.toNat by omega)
      have := hKs _ ⟨g1, g2⟩
      have := cntK_le u.flags (sigV u.flags u.vars.toNat (cntK u.flags u.vars.toNat - 1))
      omega
  obtain ⟨r1, r2⟩ := compactExport_spec T st.2.2.2.2 (fun j => j < u.vars.toNat ∧ keepV u.flags j = true)
    (cntK u.flags) (sigV u.flags u.vars.toNat) (cntK u.flags u.vars.toNat) hK hKs hIm
    (fun j _ => cntK_le u.flags j) (fun j ⟨hj, hk⟩ => ⟨cntK_lt u.flags hj hk, sigV_cntK u.flags hj hk⟩)
    (fun p hp => let g := sigV_spec u.flags hp; ⟨⟨g.1, g.2.1⟩, g.2.2⟩) hv hn'
  refine ⟨r1, fun p hp => ?_⟩
  rw [r2 p hp, hEX]
  obtain ⟨g1, g2, _⟩ := sigV_spec u.flags hp
  rw [ite_eq_left g1, ite_eq_left g2]

/-- The finalization when variables are dropped. -/
theorem bmaps_diff {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u) (hU : UnitsOK u)
    {st : U32Vec × ByteArray × U32Vec × Lit × UInt32} {X : Solver} (hI : CLInv u u.vars.toNat st)
    (x1 : X.importLit = st.1) (x2 : X.importBits = st.2.1) (x3 : X.exportMap = st.2.2.1) (x4 : X.units = u.units)
    (x5 : X.vars = u.vars) (x6 : actF X.flags = actF u.flags) (x7 : fxS X.flags = fxS u.flags)
    (hne : st.2.2.2.2 ≠ X.vars) : BMaps u (X.finalizeCompactingP st.2.2.2.2 st.2.2.2.1) := by
  have hsm := h.sinv.ws.varsBound
  have hEM := h.em
  rw [finalize_eq _ _ _ hne]
  obtain ⟨fb1, fb2, T, t1, t2, t3, t4, t5⟩ := finTail_maps { X with exportMap := clearExport X } st.2.2.2.2 st.2.2.2.1
  -- the import map after `compact_units`
  obtain ⟨il, hcu, hcue⟩ := compactUnits_spec
    ({ X with exportMap := clearExport X } : Solver).compactTrail.compactLiteralsLoop st.2.2.2.1
  have hS1 : (({ X with exportMap := clearExport X } : Solver).compactTrail.compactLiteralsLoop).importLit = st.1 := x1
  have hS2 : (({ X with exportMap := clearExport X } : Solver).compactTrail.compactLiteralsLoop).units = u.units := x4
  rw [hS1, hS2] at hcu
  have hILU : T.importLit = if (st.2.2.2.1 != INVALID_LIT) = true then il else st.1 := by
    rw [t3]; split
    · rw [hcue]
    · exact x1
  have hO : ∀ e, (∀ i < u.units.size, (u32ToInt (u.units.get! i)).natAbs ≠ e) → T.importLit.get! e = st.1.get! e := by
    intro e he; rw [hILU]; split
    · exact hcu.other e he
    · rfl
  have hmf := hI.mf
  have hUn : anyFixed u.flags u.vars.toNat = true → ∀ e < st.1.size, ∀ i0 < u.units.size,
      (u32ToInt (u.units.get! i0)).natAbs = e →
      ∃ i < u.units.size, (u32ToInt (u.units.get! i)).natAbs = e ∧
        T.importLit.get! e = unitLit (mfx u) (u.units.get! i) := by
    intro hany e he i0 hi0 hie
    rw [ite_eq_left hany] at hmf
    have hmv : (st.2.2.2.1 != INVALID_LIT) = true := by rw [hmf]; simpa using mfx_ne_invalid u hsm
    rw [hILU, ite_eq_left hmv, ← hmf]
    exact hcu.unit e he i0 hi0 hie
  have hIb : ∀ e, (finTail { X with exportMap := clearExport X } st.2.2.2.2 st.2.2.2.1).Imported e ↔
      u.Imported e ∧ ∀ j < u.vars.toNat, dropV u.flags j = true → (u.exportMap.get! j).toNat ≠ e := by
    intro e
    obtain ⟨i1, i2⟩ := ib1_imported hI e
    unfold Imported
    rw [fb1]
    show ((X.importBits.get! e &&& _) ≠ 0 ∧ (X.importBits.get! e &&& _) = 0) ↔ _
    rw [x2, i2]
    unfold ImpBit at i1
    constructor
    · rintro ⟨a, b⟩; exact ⟨⟨(i1.mp a).1, b⟩, (h.nclr_iff ⟨(i1.mp a).1, b⟩).mp (i1.mp a).2⟩
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨i1.mpr ⟨a, (h.nclr_iff ⟨a, b⟩).mpr c⟩, b⟩
  have hF := fun e (he : (finTail { X with exportMap := clearExport X } st.2.2.2.2 st.2.2.2.1).Imported e) =>
    ilu_facts h hU hI hO hUn ((hIb e).mp he).1 ((hIb e).mp he).2
  refine ⟨hIb, fun e => ?_, fun e he hf => ?_, fun e he hf hr => ?_, fun e he hf hr => ?_, ?_, ?_, ?_, ?_,
    fun e => ?_, fun e he => ?_⟩
  · rw [fb1]; show (X.importBits.get! e &&& _) = _; rw [x2]; exact (ib1_imported hI e).2
  · rw [t4]; exact (hF e he).1 hf
  · rw [t4]; exact (hF e he).2.1 hf hr
  · rw [t4]; exact (hF e he).2.2 hf hr
  · rw [t5]; exact (bmaps_em h hU hI x2 x3 x5 x6 x7 t1 t2 hF hIb).1
  · intro p hp
    rw [t5]; exact (bmaps_em h hU hI x2 x3 x5 x6 x7 t1 t2 hF hIb).2 p hp
  · exact fb2.trans x4
  · rw [t4, hILU]; split
    · rw [hcu.size, hI.ilsz]
    · exact hI.ilsz
  · have := (ib1_imported hI e).1; unfold ImpBit at this ⊢
    rw [fb1]; show (X.importBits.get! e &&& _) ≠ 0 ↔ _; rw [x2]; exact this
  · rw [t4, hO e (fun i hi hie => by
        have := (hU.2.1 i hi).1; rw [hie] at this; exact not_elimImp_of_imported this he),
      hI.ilB e (fun j hj hd hje => by
        have := (h.live hj (hEM.nelim hj hd)).1; rw [hje] at this; exact not_elimImp_of_imported this he)]

/-- The finalization when no variable is dropped (it returns the state). -/
theorem bmaps_same {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u) (hU : UnitsOK u)
    {st : U32Vec × ByteArray × U32Vec × Lit × UInt32} {X : Solver} (hI : CLInv u u.vars.toNat st)
    (x1 : X.importLit = st.1) (x2 : X.importBits = st.2.1) (x3 : X.exportMap = st.2.2.1) (x4 : X.units = u.units)
    (x5 : X.vars = u.vars) (heq : st.2.2.2.2 = X.vars) : BMaps u (X.finalizeCompactingP st.2.2.2.2 st.2.2.2.1) := by
  have hsm := h.sinv.ws.varsBound
  have hEM := h.em
  rw [heq, finalize_eq_self]
  have hcn : cntK u.flags u.vars.toNat = u.vars.toNat := by
    have e := hI.vars; rw [heq, x5] at e
    have := congrArg UInt32.toNat e
    rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; have := cntK_le u.flags u.vars.toNat; omega)] at this
    exact this.symm
  obtain ⟨hall1, hall2⟩ := cntK_all hcn
  have hIb : ∀ e, X.Imported e ↔
      u.Imported e ∧ ∀ j < u.vars.toNat, dropV u.flags j = true → (u.exportMap.get! j).toNat ≠ e := by
    intro e
    obtain ⟨i1, i2⟩ := ib1_imported hI e
    unfold Imported
    rw [x2, i2]
    unfold ImpBit at i1
    constructor
    · rintro ⟨a, b⟩; exact ⟨⟨(i1.mp a).1, b⟩, (h.nclr_iff ⟨(i1.mp a).1, b⟩).mp (i1.mp a).2⟩
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨i1.mpr ⟨a, (h.nclr_iff ⟨a, b⟩).mpr c⟩, b⟩
  -- the import of a fixed imported variable is its new literal
  have hfix : ∀ e, X.Imported e → fixF u.flags (IDX (u.importLit.get! e)).toNat = true →
      X.importLit.get! e = newLit u.flags (u.importLit.get! e) := by
    intro e he hf
    obtain ⟨he1, hnd⟩ := (hIb e).mp he
    have hxn : (IDX (u.importLit.get! e)).toNat < u.vars.toNat := (h.imp.1 e he1).2.1
    rw [x1]
    by_cases hex : ∃ j < u.vars.toNat, (u.exportMap.get! j).toNat = e
    · obtain ⟨j, hj, hje⟩ := hex
      have el : u.importLit.get! e = LIT (UInt32.ofNat j) := by rw [← hje]; exact hU.1.lit hj (by rw [hje]; exact he1)
      have hx : (IDX (u.importLit.get! e)).toNat = j := by
        rw [el, IDX_LIT_toNat _ (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega)]
        exact UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
      rw [hx] at hf
      have hA := hI.ilA j hj (keepV_not_drop (hall2 j hj))
      rw [hje] at hA
      rw [hA, el, newLit_LIT _ (by omega)]
      unfold tgt
      have hff : firstF u.flags j = true := by
        have := hall2 j hj; unfold keepV at this; rw [hf] at this; simpa using this
      rw [ite_eq_left hff]
    · rw [hI.ilB e (fun j hj _ hje => hex ⟨j, hj, hje⟩)]
      generalize hl : u.importLit.get! e = l at hxn ⊢
      have hc := hall1 (IDX l).toNat (by omega)
      unfold newLit
      rw [hc, UInt32.ofNat_toNat]
      exact (lit_of_idx l).symm
  refine ⟨hIb, fun e => by rw [x2]; exact (ib1_imported hI e).2, fun e he hf => ?_, fun e he hf hr => ?_,
    fun e he hf hr => ?_, by rw [x3, hI.emsz, hU.2.2.2.2.1, hcn], fun p hp => ?_, x4, by rw [x1, hI.ilsz],
    fun e => by have := (ib1_imported hI e).1; unfold ImpBit at this ⊢; rw [x2]; exact this,
    fun e he => by
      rw [x1, hI.ilB e (fun j hj hd hje => by
        have := (h.live hj (hEM.nelim hj hd)).1; rw [hje] at this; exact not_elimImp_of_imported this he)]⟩
  · obtain ⟨he1, hnd⟩ := (hIb e).mp he
    rw [x1]; exact il1_unfixed h hU hI he1 hnd hf
  · have hxn : (IDX (u.importLit.get! e)).toNat < u.vars.toNat := (h.imp.1 e ((hIb e).mp he).1).2.1
    rw [hfix e he hf]; exact (newLit_mfx h hxn hf (hall2 _ hxn)).1 hr
  · have hxn : (IDX (u.importLit.get! e)).toNat < u.vars.toNat := (h.imp.1 e ((hIb e).mp he).1).2.1
    rw [hfix e he hf]; exact (newLit_mfx h hxn hf (hall2 _ hxn)).2 hr
  · rw [hcn] at hp
    have hsg : sigV u.flags u.vars.toNat p = p := by
      have := sigV_cntK u.flags hp (hall2 p hp); rw [hall1 p (by omega)] at this; exact this
    rw [x3, hI.em p, ite_eq_right (fun h' => by
      have := dropV_of_clrV h'.2; rw [keepV_not_drop (hall2 p hp)] at this; exact absurd this (by simp)), hsg]

theorem BMaps.congr {u F b : Solver} (h : BMaps u F) (hq : impQ b = impQ F) : BMaps u b := by
  unfold impQ at hq; simp only [Prod.mk.injEq] at hq
  obtain ⟨_, _, _, e4, e5, e6, e7⟩ := hq
  have hI : ∀ e, b.Imported e ↔ F.Imported e := fun e => by unfold Imported; rw [e6]
  exact ⟨fun e => (hI e).trans (h.imp e), fun e => by rw [e6]; exact h.elim e,
    fun e he hf => by rw [e5]; exact h.unfixed e ((hI e).mp he) hf,
    fun e he hf hr => by rw [e5]; exact h.fixedT e ((hI e).mp he) hf hr,
    fun e he hf hr => by rw [e5]; exact h.fixedF e ((hI e).mp he) hf hr,
    by rw [e7]; exact h.emsz, fun p hp => by rw [e7]; exact h.em p hp, by rw [e4]; exact h.units,
    by rw [e5]; exact h.ilsz, fun e => by have := h.ibit e; unfold ImpBit at this ⊢; rw [e6]; exact this,
    fun e he => by rw [e5]; exact h.eil e he⟩

theorem collect_bmaps {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u) (hU : UnitsOK u) :
    BMaps u (u.sparseCollectP true 0) := by
  obtain ⟨st, X, hI, x1, x2, x3, x4, x5, x6, x7, -, -, hQ⟩ := collect_chain h
  refine BMaps.congr ?_ hQ
  by_cases heq : st.2.2.2.2 = X.vars
  · exact bmaps_same h hU hI x1 x2 x3 x4 x5 heq
  · exact bmaps_diff h hU hI x1 x2 x3 x4 x5 x6 x7 heq


end Solver
end LeanKissat
