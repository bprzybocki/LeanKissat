import LeanKissat.Proofs.CompactP
import LeanKissat.Proofs.CompactMove

/-!
# `kissat_finalize_compacting` on the swept states: the renaming relation

The compacting run after the sweep and `finalizeCompactingP` is the non-compacting run after the
sweep, renamed (`Ren`).
-/

namespace LeanKissat
namespace Solver
open Arena

/-! ### Fields that the sweep and the last steps of the finalization keep -/


/-- The fields compaction reads that the sweep does not change. -/
def impK (s : Solver) : U32Vec × ByteArray × U32Vec × U32Vec × UInt32 × U32Vec :=
  (s.importLit, s.importBits, s.exportMap, s.flags, s.vars, s.units)

theorem sweepBinary_impK (s : Solver) (dst src : Ref) (L : SweepLits) :
    impK (s.sweepBinary dst src L) = impK s := by
  unfold sweepBinary
  dsimp only
  repeat' split
  all_goals rfl

theorem updateLargeReason_impK (u : Solver) (f : Lit) (d : Ref) : impK (u.updateLargeReason f d) = impK u := by
  cases h : (u.reasonIdx (IDX f) != d) <;> simp [updateLargeReason, h, impK]

theorem updateLargeReasonFrom_impK (u : Solver) (f : Lit) (o d : Ref) :
    impK (u.updateLargeReasonFrom f o d) = impK u := by
  unfold updateLargeReasonFrom; split
  · exact updateLargeReason_impK _ _ _
  · rfl

theorem slReason_impK (u : Solver) (dst src : Ref) (f : Lit) : impK (slReason u dst src f) = impK u := by
  unfold slReason; split
  · exact updateLargeReasonFrom_impK _ _ _ _
  · rfl

theorem slEnd_fst (u : Solver) (dst : Ref) (st : SweepState) : (slEnd u dst st).1 = u := rfl

theorem impK_arena (x : Solver) (A : Arena) : impK { x with arena := A } = impK x := rfl

theorem largeRec_impK (s : Solver) (dst : Ref) (n : Nat) :
    impK { (if n < 3 then { s with notPorted := true } else s) with
        arena := largeArena (if n < 3 then { s with notPorted := true } else s).arena dst n } = impK s := by
  generalize hX : (if n < 3 then { s with notPorted := true } else s) = X
  have : impK X = impK s := by rw [← hX]; split <;> rfl
  exact (impK_arena X _).trans this

theorem sweepLarge_impK (s : Solver) (dst src : Ref) (n : Nat) (L : SweepLits) (st : SweepState) :
    impK (s.sweepLarge dst src n L st).1 = impK s := by
  rw [sweepLarge_split, slEnd_fst, slReason_impK]
  exact largeRec_impK s dst n

theorem scTail_impK (s : Solver) (first : Ref) (st : SweepState) (src : Ref) (r : Bool × SweepLits) :
    impK (scTail s first st src r).1 = impK s := by
  unfold scTail
  split
  · dsimp only; split <;> rfl
  · dsimp only; split
    · exact (sweepBinary_impK _ _ _ _).trans rfl
    · exact (sweepLarge_impK _ _ _ _ _ _).trans rfl

theorem sweepClause_impK (s : Solver) (m : Lit → Lit) (first : Ref) (st : SweepState) (src : Ref) :
    impK (s.sweepClause m first st src).1 = impK s := by
  rw [sweepClause_split]
  split
  · rfl
  · exact scTail_impK _ _ _ _ _

theorem sweepLoop_impK (m : Lit → Lit) (first endRef : Ref) (s : Solver) (st : SweepState) (src : Ref) :
    impK (s.sweepLoop m first endRef st src).1 = impK s :=
  sweepLoop_gen (fun t => impK t = impK s) m first endRef
    (fun t st src h => (sweepClause_impK t m first st src).trans h) s st src rfl

theorem sweep_impK (w : Solver) (start : Ref) (m : Lit → Lit) :
    impK (w.sparseSweepGarbageClauses start m).2 = impK w := by
  unfold sparseSweepGarbageClauses
  dsimp only
  generalize hR : w.sweepLoop m start (UInt32.ofNat w.arena.sizeWards) _ start = R
  have hi : impK R.1 = impK w := by rw [← hR, sweepLoop_impK]
  obtain ⟨r1, st⟩ := R
  dsimp only at hi ⊢
  rw [← hi, sweepFinal_eq]; rfl

theorem compactQueue_fields (s : Solver) :
    s.compactQueueP.asg = s.asg ∧ s.compactQueueP.arena = s.arena ∧ s.compactQueueP.watches = s.watches ∧
    s.compactQueueP.flags = s.flags ∧ s.compactQueueP.vars = s.vars ∧ s.compactQueueP.exportMap = s.exportMap ∧
    s.compactQueueP.importLit = s.importLit ∧ s.compactQueueP.importBits = s.importBits ∧
    stripRen s.compactQueueP = stripRen s := by
  rw [compactQueueP_with]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem compactTrail_strip (s : Solver) : stripRen s.compactTrail = stripRen s ∧ s.compactTrail.arena = s.arena ∧
    s.compactTrail.watches = s.watches ∧ s.compactTrail.flags = s.flags ∧ s.compactTrail.vars = s.vars ∧
    s.compactTrail.exportMap = s.exportMap ∧ s.compactTrail.importLit = s.importLit ∧
    s.compactTrail.importBits = s.importBits := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


theorem compactScores_fields (s : Solver) (v : UInt32) :
    (s.compactScores v).asg = s.asg ∧ (s.compactScores v).arena = s.arena ∧ (s.compactScores v).watches = s.watches ∧
    (s.compactScores v).flags = s.flags ∧ (s.compactScores v).vars = s.vars ∧ (s.compactScores v).marks = s.marks ∧
    stripRen (s.compactScores v) = stripRen s := by
  unfold compactScores; dsimp only [Id.run]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem decreaseSize_fields (s : Solver) :
    s.decreaseSize.asg = { s.asg with aLevel := s.asg.aLevel.shrink s.vars.toNat, aTrail := s.asg.aTrail.shrink s.vars.toNat, aReason := s.asg.aReason.shrink s.vars.toNat, aBits := truncBytes s.asg.aBits s.vars.toNat, values := truncBytes s.asg.values (2 * s.vars.toNat), phaseSaved := truncBytes s.asg.phaseSaved s.vars.toNat } ∧
    s.decreaseSize.arena = s.arena ∧ s.decreaseSize.watches = s.watches.shrink (2 * s.vars.toNat) ∧
    s.decreaseSize.flags = s.flags.shrink s.vars.toNat ∧ s.decreaseSize.vars = s.vars ∧
    s.decreaseSize.marks = truncBytes s.marks (2 * s.vars.toNat) ∧
    stripRen s.decreaseSize = stripRen s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


theorem compactFrames_fields (s : Solver) :
    s.compactFrames.asg = s.asg ∧ s.compactFrames.arena = s.arena ∧ s.compactFrames.watches = s.watches ∧
    s.compactFrames.flags = s.flags ∧ s.compactFrames.vars = s.vars ∧
    stripRen s.compactFrames = stripRen s := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem compactFramesLoop_get (s : Solver) (d : U32Vec) (k L : Nat) :
    (compactFramesLoop s d k).get! L = if k ≤ L ∧ L < d.size then s.mapLiteral (d.get! L) else d.get! L := by
  fun_induction compactFramesLoop s d k with
  | case1 d k hk ih =>
    rw [ih, U32Vec.size_set!]
    by_cases hL : k = L
    · subst hL
      rw [ite_eq_right (by omega), U32Vec.get!_set!_self _ _ _ hk, ite_eq_left ⟨Nat.le_refl _, hk⟩]
    · rw [U32Vec.get!_set!_ne _ _ _ _ hL]
      have e : (k + 1 ≤ L ∧ L < d.size) ↔ (k ≤ L ∧ L < d.size) := by omega
      simp only [e]
  | case2 d k hk => rw [ite_eq_right (by omega)]

/-- `compact_frames` maps the decisions of the levels from 1. -/
theorem compactFrames_get (s : Solver) (L : Nat) :
    s.compactFrames.frameDecision.get! L =
      if 1 ≤ L ∧ L < s.frameDecision.size then s.mapLiteral (s.frameDecision.get! L) else s.frameDecision.get! L := by
  have e : s.compactFrames.frameDecision = compactFramesLoop s s.frameDecision 1 := by
    unfold compactFrames
    show (⟨_, _, _⟩ : U32Vec) = ⟨(compactFramesLoop s s.frameDecision 1).data,
      (compactFramesLoop s s.frameDecision 1).size, (compactFramesLoop s s.frameDecision 1).hsize⟩
    rw [U32Vec.mk.injEq]; exact ⟨rfl, (size_compactFramesLoop _ _ _).symm⟩
  rw [e, compactFramesLoop_get]

theorem compactExport_fields (s : Solver) (v : UInt32) :
    (s.compactExport v).asg = s.asg ∧ (s.compactExport v).arena = s.arena ∧ (s.compactExport v).watches = s.watches ∧
    (s.compactExport v).flags = s.flags ∧ (s.compactExport v).vars = s.vars ∧
    stripRen (s.compactExport v) = stripRen s := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem compactBT_fields (s : Solver) (v : UInt32) :
    (s.compactBestAndTargetValues v).asg = s.asg ∧ (s.compactBestAndTargetValues v).arena = s.arena ∧
    (s.compactBestAndTargetValues v).watches = s.watches ∧
    (s.compactBestAndTargetValues v).flags = s.flags ∧ (s.compactBestAndTargetValues v).vars = s.vars ∧
    stripRen (s.compactBestAndTargetValues v) = stripRen s := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem marks_cF (s : Solver) : s.compactFrames.marks = s.marks := rfl
theorem marks_cE (s : Solver) (v : UInt32) : (s.compactExport v).marks = s.marks := rfl
theorem marks_cBT (s : Solver) (v : UInt32) : (s.compactBestAndTargetValues v).marks = s.marks := rfl

/-- The per-variable data after `decreaseSize`. -/
def finA (X : Solver) (vars : UInt32) : Asg :=
  { X.asg with aLevel := X.asg.aLevel.shrink vars.toNat, aTrail := X.asg.aTrail.shrink vars.toNat, aReason := X.asg.aReason.shrink vars.toNat, aBits := truncBytes X.asg.aBits vars.toNat, values := truncBytes X.asg.values (2 * vars.toNat), phaseSaved := truncBytes X.asg.phaseSaved vars.toNat }

theorem finTail_eq (S : Solver) (vars : UInt32) (mf : Lit) :
    finTail S vars mf = ({ ((((((if (mf != INVALID_LIT) = true then S.compactTrail.compactLiteralsLoop.compactUnits mf
      else S.compactTrail.compactLiteralsLoop).compactQueueP).compactScores vars).compactFrames).compactExport
      vars).compactBestAndTargetValues vars) with vars := vars } : Solver).decreaseSize := rfl

theorem finTail_fields (S : Solver) (vars : UInt32) (mf : Lit) :
    (finTail S vars mf).asg = finA S.compactTrail.compactLiteralsLoop vars ∧
    (finTail S vars mf).flags = S.compactTrail.compactLiteralsLoop.flags.shrink vars.toNat ∧
    (finTail S vars mf).arena = S.arena ∧
    (finTail S vars mf).watches = S.watches.shrink (2 * vars.toNat) ∧
    (finTail S vars mf).vars = vars ∧
    (finTail S vars mf).marks = truncBytes S.marks (2 * vars.toNat) ∧
    stripRen (finTail S vars mf) = stripRen S := by
  rw [finTail_eq]
  generalize hU : (if (mf != INVALID_LIT) = true then S.compactTrail.compactLiteralsLoop.compactUnits mf
    else S.compactTrail.compactLiteralsLoop) = U
  have eU : U.asg = S.compactTrail.compactLiteralsLoop.asg ∧ U.flags = S.compactTrail.compactLiteralsLoop.flags ∧
      U.arena = S.arena ∧ U.watches = S.watches ∧ U.marks = S.marks ∧ stripRen U = stripRen S := by
    rw [← hU]; split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨q1, q2, q3, q4, _, q6, q7⟩ := compactScores_fields U.compactQueueP vars
  generalize U.compactQueueP.compactScores vars = V at q1 q2 q3 q4 q6 q7 ⊢
  obtain ⟨a1, a2, a3, a4, _, a6⟩ := compactFrames_fields V
  obtain ⟨b1, b2, b3, b4, _, b6⟩ := compactExport_fields V.compactFrames vars
  obtain ⟨c1, c2, c3, c4, _, c6⟩ := compactBT_fields (V.compactFrames.compactExport vars) vars
  have c5 := marks_cBT (V.compactFrames.compactExport vars) vars
  generalize hW : (V.compactFrames.compactExport vars).compactBestAndTargetValues vars = W at c1 c2 c3 c4 c5 c6
  have w1 : W.asg = V.asg := c1.trans (b1.trans a1)
  have w2 : W.flags = V.flags := c4.trans (b4.trans a4)
  have w3 : W.arena = V.arena := c2.trans (b2.trans a2)
  have w4 : W.watches = V.watches := c3.trans (b3.trans a3)
  have w6 : stripRen W = stripRen V := c6.trans (b6.trans a6)
  have w5 : W.marks = V.marks := c5.trans ((marks_cE _ _).trans (marks_cF _))
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := decreaseSize_fields ({ W with vars := vars } : Solver)
  have u1 : U.compactQueueP.asg = U.asg := by rw [compactQueueP_with]
  have u2 : U.compactQueueP.flags = U.flags := by rw [compactQueueP_with]
  have u3 : U.compactQueueP.arena = U.arena := by rw [compactQueueP_with]
  have u4 : U.compactQueueP.watches = U.watches := by rw [compactQueueP_with]
  have u5 : U.compactQueueP.marks = U.marks := by rw [compactQueueP_with]
  have u6 : stripRen U.compactQueueP = stripRen U := by rw [compactQueueP_with]; rfl
  refine ⟨?_, ?_, ?_, ?_, d5, ?_, ?_⟩
  · rw [d1]; unfold finA; rw [show ({ W with vars := vars } : Solver).asg = W.asg from rfl, w1, q1, u1, eU.1]
  · rw [d4, show ({ W with vars := vars } : Solver).flags = W.flags from rfl, w2, q4, u2, eU.2.1]
  · rw [d2, show ({ W with vars := vars } : Solver).arena = W.arena from rfl, w3, q2, u3, eU.2.2.1]
  · rw [d3, show ({ W with vars := vars } : Solver).watches = W.watches from rfl, w4, q3, u4, eU.2.2.2.1]
  · rw [d6, show ({ W with vars := vars } : Solver).marks = W.marks from rfl, w5, q6, u5, eU.2.2.2.2.1]
  · rw [d7, show stripRen ({ W with vars := vars } : Solver) = stripRen W from rfl, w6, q7, u6, eU.2.2.2.2.2]

/-- The decisions after the tail of the finalization: mapped with the import map after
  `compact_units`. -/
theorem finTail_frames (S : Solver) (vars : UInt32) (mf : Lit) {L : Nat} (h1 : 1 ≤ L)
    (h2 : L < S.frameDecision.size) :
    (finTail S vars mf).frameDecision.get! L =
      mapLit S.exportMap (if (mf != INVALID_LIT) = true then
        (S.compactTrail.compactLiteralsLoop.compactUnits mf).importLit else S.importLit)
        S.importBits (S.frameDecision.get! L) := by
  rw [finTail_eq]
  generalize hU : (if (mf != INVALID_LIT) = true then S.compactTrail.compactLiteralsLoop.compactUnits mf
    else S.compactTrail.compactLiteralsLoop) = U
  have eU : U.frameDecision = S.frameDecision ∧ U.exportMap = S.exportMap ∧ U.importBits = S.importBits ∧
      U.importLit = (if (mf != INVALID_LIT) = true then
        (S.compactTrail.compactLiteralsLoop.compactUnits mf).importLit else S.importLit) := by
    rw [← hU]; by_cases hc : (mf != INVALID_LIT) = true
    · rw [ite_eq_left hc, ite_eq_left hc]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [ite_eq_right hc, ite_eq_right hc]; exact ⟨rfl, rfl, rfl, rfl⟩
  have eV : (U.compactQueueP.compactScores vars).frameDecision = U.frameDecision ∧
      (U.compactQueueP.compactScores vars).exportMap = U.exportMap ∧
      (U.compactQueueP.compactScores vars).importBits = U.importBits ∧
      (U.compactQueueP.compactScores vars).importLit = U.importLit := by
    rw [compactQueueP_with]; unfold compactScores; dsimp only [Id.run]; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  generalize U.compactQueueP.compactScores vars = V at eV ⊢
  show V.compactFrames.frameDecision.get! L = _
  rw [compactFrames_get, eV.1, eU.1, ite_eq_left ⟨h1, h2⟩]
  unfold mapLiteral; rw [eV.2.1, eV.2.2.1, eV.2.2.2, eU.2.1, eU.2.2.1, eU.2.2.2]

theorem truncBytes_size (b : ByteArray) (n : Nat) : (truncBytes b n).size = min b.size n := by
  unfold truncBytes; split
  · omega
  · show (b.data.shrink n).size = _; simp; omega
theorem truncBytes_get! (b : ByteArray) (n j : Nat) : (truncBytes b n).get! j = if j < n then b.get! j else 0 := by
  unfold truncBytes; split
  · split
    · rfl
    · exact ByteArray.get!_oob b j (by omega)
  · rename_i h
    show (b.data.shrink n)[j]! = _
    have hs : b.data.shrink n = b.data.extract 0 n := by simp
    rw [hs]
    split
    · rename_i hj
      by_cases hb : j < b.size
      · have hb' : j < b.data.size := hb
        rw [getElem!_pos (b.data.extract 0 n) j (by simp; omega), Array.getElem_extract]
        show _ = b.data[j]!
        rw [getElem!_pos b.data j hb']; simp
      · rw [ByteArray.get!_oob b j hb, getElem!_neg (b.data.extract 0 n) j (by simp; omega)]; rfl
    · rw [getElem!_neg (b.data.extract 0 n) j (by simp; omega)]; rfl

theorem NEGATED_eq (l : Lit) : NEGATED l = Decidable.decide (l.toNat % 2 = 1) := by
  unfold NEGATED
  have : (l &&& 1).toNat = l.toNat % 2 := by simp [UInt32.toNat_and, Nat.and_one_is_mod]
  by_cases h : l.toNat % 2 = 1
  · have : (l &&& 1) ≠ 0 := fun e => by rw [e] at this; simp at this; omega
    simp [this, h]
  · have : (l &&& 1) = 0 := UInt32.toNat_inj.mp (by rw [this]; simp; omega)
    simp [this, h]


/-! ### The renaming of compaction -/

/-- The renaming of `kissat_compact_literals` on the flags `f` of `n` variables. -/
def compactRen (f : U32Vec) (n : Nat) (hn : n < 2 ^ 30) (M : Lit → Lit) : RenMap where
  n := n
  n' := cntK f n
  ρ := cntK f
  σ := sigV f n
  K := fun v => v < n ∧ keepV f v = true
  kρ := fun _ h => ⟨h.1, cntK_lt f h.1 h.2, sigV_cntK f h.1 h.2⟩
  sσ := fun _ hy => ⟨⟨(sigV_spec f hy).1, (sigV_spec f hy).2.1⟩, (sigV_spec f hy).2.2⟩
  small := hn
  le := cntK_le f n
  fx := fun v => fixF f v = true
  M := M

/-- The new literal of a literal of a kept variable. -/
def newLit (f : U32Vec) (x : Lit) : Lit :=
  if NEGATED x then NOT (LIT (UInt32.ofNat (cntK f (IDX x).toNat))) else LIT (UInt32.ofNat (cntK f (IDX x).toNat))

theorem rL_compact (f : U32Vec) (n : Nat) (hn : n < 2 ^ 30) (M : Lit → Lit) {x : Lit} (hx : (IDX x).toNat < n) :
    (compactRen f n hn M).rL x = newLit f x := by
  apply UInt32.toNat_inj.mp
  have hc : cntK f (IDX x).toNat < 2 ^ 30 := by have := cntK_le f (IDX x).toNat; omega
  rw [IDX_toNat] at hc
  show (UInt32.ofNat (2 * cntK f (x.toNat / 2) + x.toNat % 2)).toNat = _
  rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]
  unfold newLit
  rw [NEGATED_eq, IDX_toNat]
  by_cases h : x.toNat % 2 = 1
  · simp only [h, decide_true, ite_true]; rw [NOT_LIT_ofNat_toNat _ (by omega)]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; rw [LIT_ofNat_toNat _ (by omega)]; omega

theorem firstF_congr {f f' : U32Vec} (hx : fxS f' = fxS f) : firstF f' = firstF f := by
  have h := congrArg Prod.fst hx
  funext j; unfold firstF anyFixed
  rw [show fixF f' = fixF f from funext (fxK_fix h)]

theorem keepV_congr {f f' : U32Vec} (ha : actF f' = actF f) (hx : fxS f' = fxS f) : keepV f' = keepV f := by
  have h := congrArg Prod.fst hx
  funext j; unfold keepV; rw [firstF_congr hx, fxK_fix h, ha]

/-- The literal map of the finalization (after clearing the exports of the dropped variables). -/
theorem mapLiteral_clear {u u3 : Solver} {st : U32Vec × ByteArray × U32Vec × Lit × UInt32}
    (hI : CLInv u u.vars.toNat st) (hF : EMFacts u)
    (hel : ∀ j < u.vars.toNat, (u.importBits.get! (u.exportMap.get! j).toNat &&& ImportBits.eliminated) = 0 ↔
      elimF u.flags j = false)
    (hfna : ∀ v < u.vars.toNat, fixF u.flags v = true → actF u.flags v = false)
    (h1 : u3.importLit = st.1) (h2 : u3.importBits = st.2.1) (h3 : u3.exportMap = st.2.2.1) (h4 : u3.vars = u.vars)
    (ha : actF u3.flags = actF u.flags) (hx : fxS u3.flags = fxS u.flags) (x : Lit)
    (hxn : (IDX x).toNat < u.vars.toNat) :
    ({ u3 with exportMap := clearExport u3 } : Solver).mapLiteral x =
      if keepV u.flags (IDX x).toNat then newLit u.flags x else INVALID_LIT := by
  have hn := hF.small
  generalize hj : (IDX x).toNat = j at hxn ⊢
  have hce := clearExport_spec u3 (by rw [h4]; exact hn) j
  rw [h4, firstF_congr hx, ha, h3, hI.em j] at hce
  have he : (clearExport u3).get! j = if keepV u.flags j then u.exportMap.get! j else 0 := by
    rw [hce]
    by_cases hk : keepV u.flags j = true
    · have hd : dropV u.flags j = false := by
        unfold keepV at hk; unfold dropV; unfold firstF at hk
        cases h1' : fixF u.flags j <;> cases h2' : actF u.flags j <;> simp_all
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
  unfold mapLiteral mapLit
  dsimp only
  rw [hj]
  show (if ((clearExport u3).get! j == 0) = true then INVALID_LIT else
    if (u3.importBits.get! ((clearExport u3).get! j).toNat &&& ImportBits.eliminated != 0) = true then INVALID_LIT
    else if NEGATED x = true then NOT (u3.importLit.get! ((clearExport u3).get! j).toNat)
    else u3.importLit.get! ((clearExport u3).get! j).toNat) = _
  rw [he]
  by_cases hk : keepV u.flags j = true
  · rw [ite_eq_left hk, ite_eq_left hk]
    have hd : dropV u.flags j = false := by
      unfold keepV at hk; unfold dropV; unfold firstF at hk
      cases h1' : fixF u.flags j <;> cases h2' : actF u.flags j <;> simp_all
    have hpos := hF.pos j hxn
    have hne : ¬ (u.exportMap.get! j == 0) = true := by
      intro e; simp only [beq_iff_eq] at e; rw [e] at hpos; simp at hpos
    rw [ite_eq_right hne]
    have hib : st.2.1.get! (u.exportMap.get! j).toNat = u.importBits.get! (u.exportMap.get! j).toNat := by
      apply hI.ibB
      intro j' hj' hd' e
      have hne' : elimF u.flags j' = false := by
        unfold clrV at hd'; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hd'; exact hd'.2
      have := hF.inj j' hj' j hxn hne' e
      subst this; rw [dropV_of_clrV hd'] at hd; simp at hd
    have htgt : tgt u j = LIT (UInt32.ofNat (cntK u.flags j)) := by
      unfold tgt
      by_cases hf : firstF u.flags j = true
      · rw [ite_eq_left hf]
      · rw [ite_eq_right hf]
        have hnf : fixF u.flags j = false := by
          unfold keepV at hk; rw [Bool.eq_false_iff.mpr hf] at hk; simp at hk; exact hk.1
        rw [ite_eq_right (by rw [hnf]; simp)]
    rw [h2, hib, (hel j hxn).mpr (hF.nelim hxn hd), h1, hI.ilA j hxn hd, htgt]
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
    unfold newLit
    rw [hj]
  · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_left (by rfl)]


/-! ### The finalization on the swept states -/

theorem watchesOf_shrinkW (s : Solver) (W : Array WVec) (k : Nat) (l : Lit) :
    ({ s with watches := W.shrink k } : Solver).watchesOf l =
      if l.toNat < k then ({ s with watches := W } : Solver).watchesOf l else default := by
  unfold watchesOf
  dsimp only
  by_cases h : l.toNat < k
  · rw [ite_eq_left h]
    by_cases h2 : l.toNat < W.size
    · rw [getElem!_pos (W.shrink k) l.toNat (by simp; omega), getElem!_pos W l.toNat h2, Array.getElem_shrink]
    · rw [getElem!_neg (W.shrink k) l.toNat (by simp; omega), getElem!_neg W l.toNat h2]
  · rw [ite_eq_right h, getElem!_neg (W.shrink k) l.toNat (by simp; omega)]

theorem getElem!_shrinkA (W : Array WVec) (k j : Nat) : (W.shrink k)[j]! = if j < k then W[j]! else default := by
  by_cases h : j < k
  · rw [ite_eq_left h]
    by_cases h2 : j < W.size
    · rw [getElem!_pos (W.shrink k) j (by simp; omega), getElem!_pos W j h2, Array.getElem_shrink]
    · rw [getElem!_neg (W.shrink k) j (by simp; omega), getElem!_neg W j h2]
  · rw [ite_eq_right h, getElem!_neg (W.shrink k) j (by simp; omega)]

theorem mapLit_of_get {E1 E2 IL : U32Vec} {IB : ByteArray} {x : Lit}
    (h : E1.get! (IDX x).toNat = E2.get! (IDX x).toNat) : mapLit E1 IL IB x = mapLit E2 IL IB x := by
  unfold mapLit; rw [h]

theorem mapLit_of_IL {E IL1 IL2 : U32Vec} {IB : ByteArray} {x : Lit}
    (h : IL1.get! (E.get! (IDX x).toNat).toNat = IL2.get! (E.get! (IDX x).toNat).toNat) :
    mapLit E IL1 IB x = mapLit E IL2 IB x := by
  unfold mapLit; simp only [h]

theorem newLit_LIT (f : U32Vec) {i : Nat} (hi : i < 2 ^ 30) :
    newLit f (LIT (UInt32.ofNat i)) = LIT (UInt32.ofNat (cntK f i)) := by
  have hI : (IDX (LIT (UInt32.ofNat i))).toNat = i := by
    rw [IDX_LIT_toNat _ (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega)]
    exact UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  unfold newLit
  rw [hI, NEGATED_eq, LIT_ofNat_toNat i (by omega)]
  simp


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



theorem keepV_not_drop {f : U32Vec} {j : Nat} (h : keepV f j = true) : dropV f j = false := by
  unfold keepV firstF at h; unfold dropV
  cases h1 : fixF f j <;> cases h2 : actF f j <;> simp_all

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

/-- `finalizeCompactingP` after the sweeps: the compacting state is the renamed non-compacting one. -/
theorem finalize_ren {u u3 a2 : Solver} {st : U32Vec × ByteArray × U32Vec × Lit × UInt32} {N : List Ref}
    {R : RenMap} (hI : CLInv u u.vars.toNat st) (hF : EMFacts u)
    (hR : R = compactRen u.flags u.vars.toNat hF.small ({ u3 with exportMap := clearExport u3 } : Solver).mapLiteral)
    (hel : ∀ j < u.vars.toNat, (u.importBits.get! (u.exportMap.get! j).toNat &&& ImportBits.eliminated) = 0 ↔
      elimF u.flags j = false)
    (hfna : ∀ v < u.vars.toNat, fixF u.flags v = true → actF u.flags v = false)
    (h1 : u3.importLit = st.1) (h2 : u3.importBits = st.2.1) (h3 : u3.exportMap = st.2.2.1)
    (hfa : actF u3.flags = actF u.flags) (hfx : fxS u3.flags = fxS u.flags)
    (hP : SwPost ({ u with importLit := st.1, importBits := st.2.1, exportMap := st.2.2.1 } : Solver).mapLiteral
      R.KA N a2 u3)
    (hav : a2.vars = u.vars) (haf : actF a2.flags = actF u.flags) (hax : fxS a2.flags = fxS u.flags)
    (hch : a2.arena.chain 0 a2.arena.sizeWards = N) (hshr : ∀ x ∈ N, a2.arena.shrunken x = false)
    (htrK : ∀ x ∈ a2.trailL, R.KA x) (hnd : (a2.trailL.map IDX).Nodup)
    (hon : ∀ j < u.vars.toNat, fixF u.flags j = false → asgF a2.asg j = true →
      ∃ i < a2.asg.trail.size, (IDX (a2.asg.trail.get! i)).toNat = j)
    (hsz : 2 * u.vars.toNat ≤ a2.asg.values.size ∧ u.vars.toNat ≤ a2.asg.aLevel.size ∧
      u.vars.toNat ≤ a2.asg.aReason.size ∧ u.vars.toNat ≤ a2.asg.aBits.size)
    (htsz : a2.asg.aLevel.size ≤ a2.asg.aTrail.size)
    (hfs : u.vars.toNat ≤ u3.flags.size) (hws : 2 * u.vars.toNat ≤ a2.watches.size)
    (hne : cntK u.flags u.vars.toNat ≠ u.vars.toNat)
    (hfu : ∀ j < u.vars.toNat, keepV u.flags j = true → fixF u.flags j = false →
      ∀ i < u3.units.size, (u32ToInt (u3.units.get! i)).natAbs ≠ (u.exportMap.get! j).toNat) :
    Ren R a2 (u3.finalizeCompactingP st.2.2.2.2 st.2.2.2.1) := by
  have hlitK := hP.clK
  have hentK := hP.wat.kept
  have hn := hF.small
  have hsC := hP.strip
  have h4 : u3.vars = u.vars := (stripC_vars hsC).trans hav
  have hasg : u3.asg = a2.asg := stripC_asg hsC
  have hRn : R.n = u.vars.toNat := by rw [hR]; rfl
  have hRn' : R.n' = cntK u.flags u.vars.toNat := by rw [hR]; rfl
  have hRρ : R.ρ = cntK u.flags := by rw [hR]; rfl
  have hle := cntK_le u.flags u.vars.toNat
  have hvars : st.2.2.2.2.toNat = cntK u.flags u.vars.toNat := by
    rw [hI.vars]; exact UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  have hne' : st.2.2.2.2 ≠ u3.vars := by
    intro e; apply hne; rw [← hvars, e, h4]
  rw [finalize_eq _ _ _ hne']
  have hMS : ∀ x, (IDX x).toNat < u.vars.toNat → ({ u3 with exportMap := clearExport u3 } : Solver).mapLiteral x =
      if keepV u.flags (IDX x).toNat then newLit u.flags x else INVALID_LIT :=
    fun x hx => mapLiteral_clear hI hF hel hfna h1 h2 h3 h4 hfa hfx x hx
  have hmS : ∀ x, (IDX x).toNat < u.vars.toNat → keepV u.flags (IDX x).toNat = true →
      ({ u with importLit := st.1, importBits := st.2.1, exportMap := st.2.2.1 } : Solver).mapLiteral x =
      ({ u3 with exportMap := clearExport u3 } : Solver).mapLiteral x := by
    intro x hx hk
    have hce := clearExport_spec u3 (by rw [h4]; exact hn) (IDX x).toNat
    rw [h4, firstF_congr hfx, hfa, h3] at hce
    have hnc : ¬ ((IDX x).toNat < u.vars.toNat ∧ firstF u.flags (IDX x).toNat = false ∧
        actF u.flags (IDX x).toNat = false) := by
      rintro ⟨_, e1, e2⟩; unfold keepV at hk; rw [e1, e2] at hk; simp at hk
    rw [ite_eq_right hnc] at hce
    unfold mapLiteral
    rw [h1, h2]
    exact mapLit_of_get hce.symm
  generalize hS : ({ u3 with exportMap := clearExport u3 } : Solver) = S at hR hMS hmS ⊢
  have Sa : S.asg = a2.asg := by rw [← hS]; exact hasg
  have Sf : S.flags = u3.flags := by rw [← hS]
  have Sv : S.vars = u.vars := by rw [← hS]; exact h4
  have Sar : S.arena = u3.arena := by rw [← hS]
  have Sw : S.watches = u3.watches := by rw [← hS]
  have Ss : stripRen S = stripRen u3 := by rw [← hS]; rfl
  obtain ⟨f1, f2, f3, f4, f5, _, f7⟩ := finTail_fields S st.2.2.2.2 st.2.2.2.1
  have fFD := fun L (h1 : 1 ≤ L) (h2 : L < S.frameDecision.size) => finTail_frames S st.2.2.2.2 st.2.2.2.1 h1 h2
  have Se : S.exportMap = clearExport u3 := by rw [← hS]
  have Su : S.units = u3.units := by rw [← hS]
  have eFD : S.frameDecision = a2.frameDecision := by
    rw [← hS]; have := congrArg Solver.frameDecision hsC; exact this
  generalize finTail S st.2.2.2.2 st.2.2.2.1 = B at f1 f2 f3 f4 f5 f7 fFD ⊢
  have hnd' : (S.asg.trail.view.map IDX).Nodup := by rw [Sa]; exact hnd
  have hrs' : ∀ i < S.asg.trail.size, (IDX (S.asg.trail.get! i)).toNat < S.asg.aReason.size := by
    rw [Sa]; intro i hi
    have hk := htrK _ (U32Vec.get!_mem_view _ _ hi)
    have := hk.1
    rw [hR] at this; have := this.1; omega
  obtain ⟨TT, RR, hTe, hTs, hTg, hRs, hRg⟩ := compactTrail_spec S hnd' hrs'
  rw [hTe] at f1 f2
  rw [compactLiteralsLoop_eq] at f1 f2
  have eM : ({ S with asg := { S.asg with trail := TT, aReason := RR } } : Solver).mapLiteral = S.mapLiteral := rfl
  rw [eM] at f1 f2
  have hV : ∀ i < u.vars.toNat, (S.mapLiteral (LIT (UInt32.ofNat i)) ≠ INVALID_LIT ↔ keepV u.flags i = true) := by
    intro i hi
    have hI2 : (IDX (LIT (UInt32.ofNat i))).toNat = i := by
      rw [IDX_LIT_toNat _ (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega)]
      exact UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
    rw [hMS _ (by rw [hI2]; exact hi), hI2]
    by_cases hk : keepV u.flags i = true
    · rw [ite_eq_left hk, newLit_LIT _ (by omega)]
      exact ⟨fun _ => hk, fun _ => LIT_ofNat_ne_invalid (by have := cntK_le u.flags i; omega)⟩
    · rw [ite_eq_right hk]; exact ⟨fun h => absurd rfl h, fun h => absurd h hk⟩
  have hC := cllLoop_spec S.mapLiteral S.vars.toNat { S.asg with trail := TT, aReason := RR } S.flags S.phaseBest
    S.phaseTarget (cntK u.flags) (by rw [Sv]; exact hn)
    (fun i hi hne => by
      rw [Sv] at hi
      have hk := (hV i hi).mp hne
      have hI2 : (IDX (LIT (UInt32.ofNat i))).toNat = i := by
        rw [IDX_LIT_toNat _ (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega)]
        exact UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
      rw [hMS _ (by rw [hI2]; exact hi), hI2, ite_eq_left hk, newLit_LIT _ (by omega)])
    ⟨fun i _ => cntK_le u.flags i, fun i i' hi hi' hlt => by
      rw [Sv] at hi hi'
      exact cntK_lt u.flags hlt ((hV i hi.1).mp hi.2)⟩
  generalize cllLoop S.mapLiteral S.vars.toNat { S.asg with trail := TT, aReason := RR } S.flags S.phaseBest
    S.phaseTarget = C at hC f1 f2
  obtain ⟨cL, cT, cR, cB, cV, cF, ctr, cun, cuf⟩ := hC
  rw [Sv] at cL cT cR cB cV cF
  -- the renaming
  have hRσ : R.σ = sigV u.flags u.vars.toNat := by rw [hR]; rfl
  have hRK : ∀ v, R.K v ↔ v < u.vars.toNat ∧ keepV u.flags v = true := by intro v; rw [hR]; rfl
  have hRfx : ∀ v, R.fx v ↔ fixF u.flags v = true := by intro v; rw [hR]; rfl
  have hRM : R.M = S.mapLiteral := by rw [hR]; rfl
  have hσ : ∀ v < cntK u.flags u.vars.toNat, R.σ v < u.vars.toNat ∧ keepV u.flags (R.σ v) = true ∧
      cntK u.flags (R.σ v) = v := fun v hv => by rw [hRσ]; exact sigV_spec u.flags hv
  have hVσ : ∀ v < cntK u.flags u.vars.toNat, R.σ v < u.vars.toNat ∧
      S.mapLiteral (LIT (UInt32.ofNat (R.σ v))) ≠ INVALID_LIT := fun v hv =>
    ⟨(hσ v hv).1, (hV _ (hσ v hv).1).mpr (hσ v hv).2.1⟩
  have hvn : st.2.2.2.2.toNat = cntK u.flags u.vars.toNat := hvars
  have hmK : ∀ x, R.KA x → ({ u with importLit := st.1, importBits := st.2.1, exportMap := st.2.2.1 } : Solver).mapLiteral x
      = R.rL x := by
    intro x hx
    have hk := (hRK _).mp hx.1
    rw [hmS x hk.1 hk.2, hMS x hk.1, ite_eq_left hk.2, hR, rL_compact _ _ _ _ hk.1]
  -- the per-variable arrays
  have fA : B.asg.aLevel = C.1.aLevel.shrink (cntK u.flags u.vars.toNat) ∧
      B.asg.aTrail = C.1.aTrail.shrink (cntK u.flags u.vars.toNat) ∧
      B.asg.aReason = C.1.aReason.shrink (cntK u.flags u.vars.toNat) ∧
      B.asg.aBits = truncBytes C.1.aBits (cntK u.flags u.vars.toNat) ∧
      B.asg.values = truncBytes C.1.values (2 * cntK u.flags u.vars.toNat) ∧ B.asg.trail = C.1.trail ∧
      B.asg.unassigned = C.1.unassigned ∧ B.asg.unflushed = C.1.unflushed := by
    rw [f1]; unfold finA; rw [hvn]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have fF : B.flags = C.2.1.shrink (cntK u.flags u.vars.toNat) := by rw [f2, hvn]
  have a0L : ({ S.asg with trail := TT, aReason := RR } : Asg).aLevel = a2.asg.aLevel := by rw [← Sa]
  have a0T : ({ S.asg with trail := TT, aReason := RR } : Asg).aTrail = a2.asg.aTrail := by rw [← Sa]
  have a0B : ({ S.asg with trail := TT, aReason := RR } : Asg).aBits = a2.asg.aBits := by rw [← Sa]
  have a0V : ({ S.asg with trail := TT, aReason := RR } : Asg).values = a2.asg.values := by rw [← Sa]
  rw [a0L] at cL; rw [a0T] at cT; rw [a0B] at cB; rw [a0V] at cV
  have cRR : ({ S.asg with trail := TT, aReason := RR } : Asg).aReason = RR := rfl
  rw [cRR] at cR
  have hlt' : ∀ v < cntK u.flags u.vars.toNat, v < u.vars.toNat := fun v hv => by omega
  have ht : ∀ v < cntK u.flags u.vars.toNat, cntK u.flags (R.σ v) = v := fun v hv => (hσ v hv).2.2
  have hBw : ∀ y : Lit, B.watchesOf y = if y.toNat < 2 * cntK u.flags u.vars.toNat then u3.watchesOf y else default := by
    intro y; unfold watchesOf; rw [f4, Sw, hvn, getElem!_shrinkA]
  refine ⟨?_, ⟨by rw [hav, hRn], by rw [f5, hRn', hvn]⟩, fun y => ?_, fun v hv => ?_, fun v hv _ => ?_,
    fun v hv _ => ?_, fun v => ?_, fun v hv hfv => ?_, ?_, htrK, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun v hv => ?_, ?_, ?_, ?_, ?_, hP.wat.nmv, ?_,
    by rw [fA.1, fA.2.1, U32Vec.size_shrink, U32Vec.size_shrink, cL.1, cT.1]; omega⟩
  · -- strip
    rw [f7, Ss]
    have := congrArg stripRen hsC; exact this
  · -- values
    rw [fA.2.2.2.2.1, truncBytes_get!, hRn']
    by_cases hy : (IDX y).toNat < cntK u.flags u.vars.toNat
    · rw [IDX_toNat] at hy
      rw [ite_eq_left (by omega), ite_eq_left (by rw [IDX_toNat]; exact hy)]
      have hv := hσ (y.toNat / 2) hy
      have hsl := RenMap.sL_toNat R (y := y) (by rw [hRn', IDX_toNat]; exact hy)
      obtain ⟨c1, c2⟩ := cV.2.1 (R.σ (y.toNat / 2)) hv.1 (hVσ _ hy)
      rw [hv.2.2] at c1 c2
      rw [hsl]
      rcases Nat.mod_two_eq_zero_or_one y.toNat with e | e
      · rw [e, Nat.add_zero, ← c1]; congr 1; omega
      · rw [e, ← c2]; congr 1; omega
    · rw [IDX_toNat] at hy
      rw [ite_eq_right (by omega), ite_eq_right (by rw [IDX_toNat]; exact hy)]
  · -- levels
    rw [hRn'] at hv
    rw [fA.1, U32Vec.get!_shrink, ite_eq_left hv, ← cL.2.1 _ (hVσ v hv).1 (hVσ v hv), ht v hv]
  · -- trail positions
    rw [hRn'] at hv
    rw [fA.2.1, U32Vec.get!_shrink, ite_eq_left hv, ← cT.2.1 _ (hVσ v hv).1 (hVσ v hv), ht v hv]
  · -- bits
    rw [hRn'] at hv
    rw [fA.2.2.2.1, truncBytes_get!, ite_eq_left hv, ← cB.2.1 _ (hVσ v hv).1 (hVσ v hv), ht v hv]
  · -- bits everywhere
    rw [fA.2.2.2.1, truncBytes_get!]
    by_cases hv : v.toNat < cntK u.flags u.vars.toNat
    · right; refine ⟨UInt32.ofNat (R.σ v.toNat), ?_⟩
      rw [UInt32.toNat_ofNat_of_lt' (by have := (hVσ _ hv).1; simp [UInt32.size]; omega)]
      rw [ite_eq_left hv, ← cB.2.1 _ (hVσ _ hv).1 (hVσ _ hv), ht _ hv]
    · left; rw [ite_eq_right hv]
  · -- reasons
    rw [hRn'] at hv
    have e : B.asg.aReason.get! v = RR.get! (R.σ v) := by
      rw [fA.2.2.1, U32Vec.get!_shrink, ite_eq_left hv, ← cR.2.1 _ (hVσ v hv).1 (hVσ v hv), ht v hv]
    rw [e, hRg, Sa, hRM]
    refine ⟨fun hb => ?_, fun hb ha => ?_⟩
    · rw [ite_eq_right (fun h => by rw [hb] at h; exact absurd h.2 (by simp))]
    · have hfv' : fixF u.flags (R.σ v) = false := by
        cases e' : fixF u.flags (R.σ v)
        · rfl
        · exact absurd ((hRfx _).mpr e') hfv
      obtain ⟨i, hi, hiv⟩ := hon _ (hVσ v hv).1 hfv' ha
      rw [ite_eq_left ⟨⟨i, hi, hiv⟩, hb⟩]
  · -- the trail
    unfold trailL; rw [fA.2.2.2.2.2.1, ctr]
    show TT.view = a2.asg.trail.view.map R.rL
    have hsz' : TT.size = a2.asg.trail.size := by rw [hTs, Sa]
    apply List.ext_getElem (by simp [hsz'])
    intro i h1 h2
    have hi : i < a2.asg.trail.size := by simpa [hsz'] using h1
    rw [← get!_eq_view_getElem TT (by omega), hTg i (by rw [Sa]; exact hi), List.getElem_map,
      ← get!_eq_view_getElem a2.asg.trail hi, Sa]
    have hk := (hRK _).mp (htrK _ (U32Vec.get!_mem_view _ _ hi)).1
    rw [hMS _ hk.1, ite_eq_left hk.2, hR, rL_compact _ _ _ _ hk.1]
  · -- sizes
    rw [hRn']
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [fA.2.2.2.2.1, truncBytes_size, cV.1]; omega
    · rw [fA.1, U32Vec.size_shrink, cL.1]; omega
    · rw [fA.2.2.1, U32Vec.size_shrink, cR.1, hRs, Sa]; omega
    · rw [fA.2.2.2.1, truncBytes_size, cB.1]; omega
  · rw [fA.2.2.2.2.2.2.1, cun, Sa]
  · rw [fA.2.2.2.2.2.2.2, cuf, Sa]
  · -- the arena
    rw [f3, Sar]
    have hcl := hP.cl
    have hsw : a2.arena.sizeWards = u3.arena.sizeWards := by unfold Arena.sizeWards; rw [hP.wsize]
    have hshB : ∀ x ∈ N, u3.arena.shrunken x = false := by
      intro x hx; unfold Arena.shrunken; rw [flag_eq_of_word0 (hcl x hx).1]; exact hshr x hx
    have hchE : a2.arena.chain 0 a2.arena.sizeWards = u3.arena.chain 0 a2.arena.sizeWards :=
      chain_congr' hsw _ 0 (fun x hx => by
        rw [hch] at hx; exact ⟨(hcl x hx).2.2.1.symm, hshr x hx, hshB x hx⟩)
    refine ⟨hP.wsize, by rw [← hsw, ← hchE], fun r hr => ?_, fun r hr i hi => ?_⟩
    · rw [hch] at hr
      obtain ⟨c1, c2, c3, c4⟩ := hcl r hr
      exact ⟨c1, c2, c3, fun i hi => by rw [c4 i hi, hmK _ (hlitK r hr i hi)]⟩
    · rw [hch] at hr; exact hlitK r hr i hi
  · -- entries
    intro y
    unfold entries; rw [hBw, hRn']
    by_cases hy : (IDX y).toNat < cntK u.flags u.vars.toNat
    · have hy2 : y.toNat < 2 * cntK u.flags u.vars.toNat := by rw [IDX_toNat] at hy; omega
      rw [ite_eq_left hy2, ite_eq_left hy]
      show u3.entries y = List.map (renE R.rL) (a2.entries (R.sL y))
      have hyn : (IDX y).toNat < R.n' := by rw [hRn']; exact hy
      by_cases hKA : R.KA (R.sL y)
      · have e1 := hP.wat.ent _ hKA
        rw [hmK _ hKA, RenMap.rL_sL _ hyn] at e1
        rw [e1]
        apply List.map_congr_left
        intro e he
        have hk := hentK _ hKA e he
        cases e with
        | bin o => simp only at hk; simp only [renE, hmK _ hk]
        | large bl r => simp only at hk; simp only [renE, hmK _ hk]
      · have e2 : u3.entries y = [] := hP.wat.free y (fun L hL e => hKA (by
          rw [← e, hmK _ hL, RenMap.sL_rL _ hL.kl]; exact hL))
        rw [e2, hP.wat.nmv _ hKA]; rfl
    · have hy2 : ¬ y.toNat < 2 * cntK u.flags u.vars.toNat := by rw [IDX_toNat] at hy; omega
      rw [ite_eq_right hy2, ite_eq_right hy]; rfl
  · -- the literals of the entries
    intro y _ e he
    by_cases hKA : R.KA (R.sL y)
    · exact hentK _ hKA e he
    · rw [hP.wat.nmv _ hKA] at he; simp at he
  · -- the words
    intro l; rw [hBw]; split
    · exact hP.wat.wordsB l
    · trivial
  · -- the size of the watches
    rw [f4, Sw, Array.size_shrink, hP.wat.wsz, hRn']; omega
  · -- flags
    rw [hRn'] at hv
    have hg : B.flags.get! v = u3.flags.get! (R.σ v) := by
      have := cF.2.1 _ (hVσ v hv).1 (hVσ v hv)
      rw [ht v hv, Sf] at this
      rw [fF, U32Vec.get!_shrink, ite_eq_left hv, this]
    have e1 : actF B.flags v = actF u3.flags (R.σ v) := by unfold actF; rw [hg]
    have e2 : fxK B.flags v = fxK u3.flags (R.σ v) := by unfold fxK fixF elimF; rw [hg]
    have k1 : fxK u3.flags = fxK u.flags := congrArg Prod.fst hfx
    have k2 : fxK a2.flags = fxK u.flags := congrArg Prod.fst hax
    refine ⟨by rw [e1, congrFun hfa, ← congrFun haf], by rw [e2, congrFun k1, ← congrFun k2]⟩
  · rw [fF, U32Vec.size_shrink, cF.1, Sf, hRn']; omega
  · intro v hv
    rw [hRn'] at hv
    have hg : B.flags.get! v = 0 := by rw [fF, U32Vec.get!_shrink, ite_eq_right (by omega)]
    unfold fxK fixF elimF; rw [hg]; rfl
  · intro j hj
    rw [hRn'] at hj
    rw [fA.2.2.2.2.1, truncBytes_get!, ite_eq_right (by omega)]
  · intro v hv
    rw [hRn'] at hv
    have hg : B.flags.get! v = 0 := by rw [fF, U32Vec.get!_shrink, ite_eq_right (by omega)]
    unfold actF; rw [hg]; rfl
  · -- the decisions
    intro L h0 hL hk
    rw [← eFD] at hL hk ⊢
    rw [fFD L h0 hL]
    generalize S.frameDecision.get! L = d at hk ⊢
    have hkK := (hRK _).mp hk.1
    have hdf : fixF u.flags (IDX d).toNat = false := by
      cases e : fixF u.flags (IDX d).toNat
      · rfl
      · exact absurd ((hRfx _).mpr e) hk.2
    have hSE : S.exportMap.get! (IDX d).toNat = u.exportMap.get! (IDX d).toNat := by
      rw [Se, clearExport_keep hI hn hfna h3 h4 hfa hfx, ite_eq_left hkK.1, ite_eq_left hkK.2]
    have hIL : mapLit S.exportMap (if (st.2.2.2.1 != INVALID_LIT) = true then
        (S.compactTrail.compactLiteralsLoop.compactUnits st.2.2.2.1).importLit else S.importLit) S.importBits d =
        S.mapLiteral d := by
      split
      · obtain ⟨il, hil, heq⟩ := compactUnits_spec S.compactTrail.compactLiteralsLoop st.2.2.2.1
        rw [heq]
        apply mapLit_of_IL
        rw [hSE]
        exact hil.other _ (fun i hi he => hfu _ hkK.1 hkK.2 hdf i (by rw [← Su]; exact hi) (by rw [← Su]; exact he))
      · rfl
    rw [hIL, hMS d hkK.1, ite_eq_left hkK.2, hR, rL_compact _ _ _ _ hkK.1]

theorem cntK_add_le (f : U32Vec) {j : Nat} : ∀ n, j ≤ n → cntK f n ≤ cntK f j + (n - j) := by
  intro n
  induction n with
  | zero => intro h; have : j = 0 := by omega
            subst this; simp
  | succ n ih =>
    intro h
    rcases Nat.lt_or_ge j (n + 1) with h1 | h1
    · have := ih (by omega); rw [cntK_succ]; split <;> omega
    · have : j = n + 1 := by omega
      subst this; simp

theorem cntK_all {f : U32Vec} {n : Nat} (h : cntK f n = n) :
    (∀ j ≤ n, cntK f j = j) ∧ ∀ j < n, keepV f j = true := by
  have h1 : ∀ j ≤ n, cntK f j = j := by
    intro j hj
    have a := cntK_add_le f n hj
    have b := cntK_le f j
    omega
  refine ⟨h1, fun j hj => ?_⟩
  have e := cntK_succ f j
  rw [h1 j (by omega), h1 (j + 1) (by omega)] at e
  apply Classical.byContradiction; intro hk
  rw [ite_eq_right hk] at e; omega


/-- `finalizeCompactingP` when no variable is dropped: the identity renaming. -/
theorem finalize_ren_same {u u3 a2 : Solver} {st : U32Vec × ByteArray × U32Vec × Lit × UInt32} {N : List Ref}
    {R : RenMap} (hI : CLInv u u.vars.toNat st) (hF : EMFacts u)
    (hR : R = compactRen u.flags u.vars.toNat hF.small ({ u3 with exportMap := clearExport u3 } : Solver).mapLiteral)
    (hel : ∀ j < u.vars.toNat, (u.importBits.get! (u.exportMap.get! j).toNat &&& ImportBits.eliminated) = 0 ↔
      elimF u.flags j = false)
    (hfna : ∀ v < u.vars.toNat, fixF u.flags v = true → actF u.flags v = false)
    (h1 : u3.importLit = st.1) (h2 : u3.importBits = st.2.1) (h3 : u3.exportMap = st.2.2.1)
    (hfa : actF u3.flags = actF u.flags) (hfx : fxS u3.flags = fxS u.flags)
    (hP : SwPost ({ u with importLit := st.1, importBits := st.2.1, exportMap := st.2.2.1 } : Solver).mapLiteral
      R.KA N a2 u3)
    (hav : a2.vars = u.vars) (haf : actF a2.flags = actF u.flags) (hax : fxS a2.flags = fxS u.flags)
    (hch : a2.arena.chain 0 a2.arena.sizeWards = N) (hshr : ∀ x ∈ N, a2.arena.shrunken x = false)
    (htrK : ∀ x ∈ a2.trailL, R.KA x)
    (hsz : 2 * u.vars.toNat ≤ a2.asg.values.size ∧ u.vars.toNat ≤ a2.asg.aLevel.size ∧
      u.vars.toNat ≤ a2.asg.aReason.size ∧ u.vars.toNat ≤ a2.asg.aBits.size)
    (htsz : a2.asg.aLevel.size ≤ a2.asg.aTrail.size)
    (hfs : u.vars.toNat ≤ u3.flags.size) (hws : 2 * u.vars.toNat ≤ a2.watches.size)
    (hv0 : ∀ j, 2 * u.vars.toNat ≤ j → a2.asg.values.get! j = 0)
    (hbr : ∀ v < u.vars.toNat, fixF u.flags v = false → (a2.asg.aBits.get! v &&& ABits.binary != 0) = true →
      asgF a2.asg v = true → (IDX (a2.asg.aReason.get! v)).toNat < u.vars.toNat)
    (hhi : ∀ v, u.vars.toNat ≤ v → fxK u.flags v = (false, false))
    (hbnd : ∀ v, actF u.flags v = true → v < u.vars.toNat)
    (hall : cntK u.flags u.vars.toNat = u.vars.toNat) :
    Ren R a2 (u3.finalizeCompactingP st.2.2.2.2 st.2.2.2.1) := by
  have hlitK := hP.clK
  have hentK := hP.wat.kept
  have hn := hF.small
  have hsC := hP.strip
  have h4 : u3.vars = u.vars := (stripC_vars hsC).trans hav
  have hasg : u3.asg = a2.asg := stripC_asg hsC
  have hRn : R.n = u.vars.toNat := by rw [hR]; rfl
  have hRn' : R.n' = u.vars.toNat := by rw [hR]; exact hall
  have hRσ : R.σ = sigV u.flags u.vars.toNat := by rw [hR]; rfl
  have hRK : ∀ v, R.K v ↔ v < u.vars.toNat ∧ keepV u.flags v = true := by intro v; rw [hR]; rfl
  have hRM : R.M = ({ u3 with exportMap := clearExport u3 } : Solver).mapLiteral := by rw [hR]; rfl
  obtain ⟨hid, hkall⟩ := cntK_all hall
  have hvars : st.2.2.2.2 = u3.vars := by
    rw [hI.vars, h4, hall]; exact UInt32.ofNat_toNat
  rw [hvars, finalize_eq_self]
  have hσ : ∀ v < u.vars.toNat, R.σ v = v := by
    intro v hv
    have := sigV_spec u.flags (show v < cntK u.flags u.vars.toNat by omega)
    rw [hRσ]; rw [hid _ (by omega)] at this; exact this.2.2
  have hrL : ∀ x : Lit, (IDX x).toNat < u.vars.toNat → R.rL x = x := by
    intro x hx
    apply UInt32.toNat_inj.mp
    have hρ : R.ρ = cntK u.flags := by rw [hR]; rfl
    rw [IDX_toNat] at hx
    show (UInt32.ofNat (2 * R.ρ (x.toNat / 2) + x.toNat % 2)).toNat = _
    rw [hρ, hid _ (by omega), UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega
  have hsL : ∀ y : Lit, (IDX y).toNat < u.vars.toNat → R.sL y = y := by
    intro y hy
    apply UInt32.toNat_inj.mp
    rw [RenMap.sL_toNat R (by rw [hRn']; exact hy)]
    rw [IDX_toNat] at hy
    rw [hσ _ hy]; omega
  have hmK : ∀ x, R.KA x → ({ u with importLit := st.1, importBits := st.2.1, exportMap := st.2.2.1 } : Solver).mapLiteral x
      = R.rL x := by
    intro x hx
    have hk := (hRK _).mp hx.1
    have hce := clearExport_spec u3 (by rw [h4]; exact hn) (IDX x).toNat
    rw [h4, firstF_congr hfx, hfa, h3] at hce
    have hnc : ¬ ((IDX x).toNat < u.vars.toNat ∧ firstF u.flags (IDX x).toNat = false ∧
        actF u.flags (IDX x).toNat = false) := by
      rintro ⟨_, e1, e2⟩; have := hk.2; unfold keepV at this; rw [e1, e2] at this; simp at this
    rw [ite_eq_right hnc] at hce
    have e1 : ({ u with importLit := st.1, importBits := st.2.1, exportMap := st.2.2.1 } : Solver).mapLiteral x =
        ({ u3 with exportMap := clearExport u3 } : Solver).mapLiteral x := by
      unfold mapLiteral; rw [h1, h2]; exact mapLit_of_get hce.symm
    rw [e1, mapLiteral_clear hI hF hel hfna h1 h2 h3 h4 hfa hfx x hk.1, ite_eq_left hk.2, hR,
      rL_compact _ _ _ _ hk.1]
  have hmId : ∀ x : Lit, (IDX x).toNat < u.vars.toNat → ({ u3 with exportMap := clearExport u3 } : Solver).mapLiteral x = x := by
    intro x hx
    rw [mapLiteral_clear hI hF hel hfna h1 h2 h3 h4 hfa hfx x hx, ite_eq_left (hkall _ hx)]
    have := hrL x hx
    rw [hR, rL_compact _ _ _ _ hx] at this; exact this
  have hKA : ∀ L : Lit, R.KA L → (IDX L).toNat < u.vars.toNat := fun L h => ((hRK _).mp h.1).1
  refine ⟨?_, ⟨by rw [hav, hRn], by rw [h4, hRn']⟩, fun y => ?_, fun v hv => ?_, fun v hv _ => ?_,
    fun v hv _ => ?_, fun v => Or.inr ⟨v, by rw [hasg]⟩, fun v hv _ => ?_, ?_, htrK, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun v hv => ?_, ?_, ?_, ?_, ?_, hP.wat.nmv, fun L _ _ hk => ?_, by rw [hasg]; exact htsz⟩
  rotate_right
  · have e : u3.frameDecision = a2.frameDecision := by have := congrArg Solver.frameDecision hsC; exact this
    rw [e, hrL _ (hKA _ hk)]
  · have := congrArg stripRen hsC; exact this
  · rw [hRn', hasg]
    by_cases hy : (IDX y).toNat < u.vars.toNat
    · rw [ite_eq_left hy, hsL y hy]
    · rw [ite_eq_right hy]; apply hv0; rw [IDX_toNat] at hy; omega
  · rw [hRn'] at hv; rw [hasg, hσ v hv]
  · rw [hRn'] at hv; rw [hasg, hσ v hv]
  · rw [hRn'] at hv; rw [hasg, hσ v hv]
  · rw [hRn'] at hv
    rw [hasg, hσ v hv]
    refine ⟨fun _ => rfl, fun hb ha => ?_⟩
    rw [hRM, hmId _ (hbr v hv (by
      cases e : fixF u.flags v
      · rfl
      · rename_i hfv; rw [hσ v hv] at hfv; exact absurd (by rw [hR]; exact e) hfv) hb ha)]
  · unfold trailL; rw [hasg]
    conv => lhs; rw [← List.map_id a2.asg.trail.view]
    apply List.map_congr_left
    intro x hx
    exact (hrL x (hKA x (htrK x hx))).symm
  · rw [hRn', hasg]; exact hsz
  · rw [hasg]
  · rw [hasg]
  · -- the arena
    have hcl := hP.cl
    have hsw : a2.arena.sizeWards = u3.arena.sizeWards := by unfold Arena.sizeWards; rw [hP.wsize]
    have hshB : ∀ x ∈ N, u3.arena.shrunken x = false := by
      intro x hx; unfold Arena.shrunken; rw [flag_eq_of_word0 (hcl x hx).1]; exact hshr x hx
    have hchE : a2.arena.chain 0 a2.arena.sizeWards = u3.arena.chain 0 a2.arena.sizeWards :=
      chain_congr' hsw _ 0 (fun x hx => by
        rw [hch] at hx; exact ⟨(hcl x hx).2.2.1.symm, hshr x hx, hshB x hx⟩)
    refine ⟨hP.wsize, by rw [← hsw, ← hchE], fun r hr => ?_, fun r hr i hi => ?_⟩
    · rw [hch] at hr
      obtain ⟨c1, c2, c3, c4⟩ := hcl r hr
      exact ⟨c1, c2, c3, fun i hi => by rw [c4 i hi, hmK _ (hlitK r hr i hi)]⟩
    · rw [hch] at hr; exact hlitK r hr i hi
  · -- entries
    intro y
    rw [hRn']
    have hfree : (∀ L, R.KA L → ({ u with importLit := st.1, importBits := st.2.1, exportMap := st.2.2.1 } :
        Solver).mapLiteral L ≠ y) → u3.entries y = [] := hP.wat.free y
    by_cases hy : (IDX y).toNat < u.vars.toNat
    · rw [ite_eq_left hy, hsL y hy]
      by_cases hk : R.KA y
      · have e1 := hP.wat.ent _ hk
        rw [hmK _ hk, hrL y hy] at e1
        rw [e1]
        apply List.map_congr_left
        intro e he
        have hk' := hentK _ hk e he
        cases e with
        | bin o => simp only at hk'; simp only [renE, hmK _ hk']
        | large bl r => simp only at hk'; simp only [renE, hmK _ hk']
      · rw [hfree (fun L hL e => hk (by rw [← e, hmK _ hL, hrL _ (hKA L hL)]; exact hL)), hP.wat.nmv _ hk]; rfl
    · rw [ite_eq_right hy]
      exact hfree (fun L hL e => hy (by rw [← e, hmK _ hL, hrL _ (hKA L hL)]; exact hKA L hL))
  · intro y _ e he
    by_cases hk : R.KA (R.sL y)
    · exact hentK _ hk e he
    · rw [hP.wat.nmv _ hk] at he; simp at he
  · exact hP.wat.wordsB
  · rw [hP.wat.wsz, hRn']; exact hws
  · rw [hRn'] at hv
    rw [hσ v hv]
    have k1 : fxK u3.flags = fxK u.flags := congrArg Prod.fst hfx
    have k2 : fxK a2.flags = fxK u.flags := congrArg Prod.fst hax
    exact ⟨by rw [congrFun hfa, ← congrFun haf], by rw [congrFun k1, ← congrFun k2]⟩
  · rw [hRn']; exact hfs
  · intro v hv; rw [hRn'] at hv
    have k1 : fxK u3.flags = fxK u.flags := congrArg Prod.fst hfx
    rw [congrFun k1]; exact hhi v hv
  · intro j hj; rw [hRn'] at hj; rw [hasg]; exact hv0 j hj
  · intro v hv; rw [hRn'] at hv
    rw [congrFun hfa]
    cases e : actF u.flags v
    · rfl
    · have := hbnd v e; omega

end Solver
end LeanKissat
