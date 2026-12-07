import LeanKissat.Proofs.CompactP
import LeanKissat.Proofs.CompactTransfer

/-!
# The fields of the compacted state that the renaming does not describe

Only `finalizeCompactingP` changes the queue, the heap, the marks and the units; the other phases of the
compacting collection keep them.
-/
namespace LeanKissat
namespace Solver
open Arena

/-- The fields that only the finalization of compaction changes. -/
def impQ (s : Solver) : Queue × Heap × ByteArray × U32Vec × U32Vec × ByteArray × U32Vec :=
  (s.queue, s.scores, s.marks, s.units, s.importLit, s.importBits, s.exportMap)

theorem impQ_arena (x : Solver) (A : Arena) : impQ { x with arena := A } = impQ x := rfl

theorem sweepBinary_impQ (s : Solver) (dst src : Ref) (L : SweepLits) :
    impQ (s.sweepBinary dst src L) = impQ s := by
  unfold sweepBinary
  dsimp (config := { zeta := true, beta := true, eta := false, proj := false, iota := false }) only
  generalize hw : (if (INC! s clauses_binary).arena.redundant dst = true then DEC! (INC! s clauses_binary) clauses_redundant
    else DEC! (INC! s clauses_binary) clauses_irredundant).watchBinary L.mfirst L.msecond = w
  have hq : impQ w = impQ s := by rw [← hw]; split <;> rfl
  split
  · split
    · exact hq
    · exact hq
  · exact hq

theorem updateLargeReason_impQ (u : Solver) (f : Lit) (d : Ref) : impQ (u.updateLargeReason f d) = impQ u := by
  cases h : (u.reasonIdx (IDX f) != d) <;> simp [updateLargeReason, h, impQ]

theorem updateLargeReasonFrom_impQ (u : Solver) (f : Lit) (o d : Ref) :
    impQ (u.updateLargeReasonFrom f o d) = impQ u := by
  unfold updateLargeReasonFrom; split
  · exact updateLargeReason_impQ _ _ _
  · rfl

theorem slReason_impQ (u : Solver) (dst src : Ref) (f : Lit) : impQ (slReason u dst src f) = impQ u := by
  unfold slReason; split
  · exact updateLargeReasonFrom_impQ _ _ _ _
  · rfl

theorem largeRec_impQ (s : Solver) (dst : Ref) (n : Nat) :
    impQ { (if n < 3 then { s with notPorted := true } else s) with
        arena := largeArena (if n < 3 then { s with notPorted := true } else s).arena dst n } = impQ s := by
  generalize hX : (if n < 3 then { s with notPorted := true } else s) = X
  have : impQ X = impQ s := by rw [← hX]; split <;> rfl
  exact (impQ_arena X _).trans this

theorem sweepLarge_impQ (s : Solver) (dst src : Ref) (n : Nat) (L : SweepLits) (st : SweepState) :
    impQ (s.sweepLarge dst src n L st).1 = impQ s := by
  rw [sweepLarge_split, slEnd_fst, slReason_impQ]
  exact largeRec_impQ s dst n

theorem scTail_impQ (s : Solver) (first : Ref) (st : SweepState) (src : Ref) (r : Bool × SweepLits) :
    impQ (scTail s first st src r).1 = impQ s := by
  unfold scTail
  split
  · dsimp only; split <;> rfl
  · dsimp only; split
    · exact (sweepBinary_impQ _ _ _ _).trans rfl
    · exact (sweepLarge_impQ _ _ _ _ _ _).trans rfl

theorem sweepClause_impQ (s : Solver) (m : Lit → Lit) (first : Ref) (st : SweepState) (src : Ref) :
    impQ (s.sweepClause m first st src).1 = impQ s := by
  rw [sweepClause_split]
  split
  · rfl
  · exact scTail_impQ _ _ _ _ _

theorem sweepLoop_impQ (m : Lit → Lit) (first endRef : Ref) (s : Solver) (st : SweepState) (src : Ref) :
    impQ (s.sweepLoop m first endRef st src).1 = impQ s :=
  sweepLoop_gen (fun t => impQ t = impQ s) m first endRef
    (fun t st src h => (sweepClause_impQ t m first st src).trans h) s st src rfl

theorem sweep_impQ (w : Solver) (start : Ref) (m : Lit → Lit) :
    impQ (w.sparseSweepGarbageClauses start m).2 = impQ w := by
  unfold sparseSweepGarbageClauses
  dsimp only
  generalize hR : w.sweepLoop m start (UInt32.ofNat w.arena.sizeWards) _ start = R
  have hi : impQ R.1 = impQ w := by rw [← hR, sweepLoop_impQ]
  obtain ⟨r1, st⟩ := R
  dsimp only at hi ⊢
  rw [← hi, sweepFinal_eq]; rfl


theorem markReasonLoop_impQ (start : Ref) (mark : Bool) (n : Nat) : ∀ (s : Solver) (i : Nat),
    impQ (markReasonLoop start mark n s i) = impQ s := by
  intro s i
  induction s, i using markReasonLoop.induct start mark n with
  | case1 t i hi idx r t' ih =>
    rw [markReasonLoop, ite_eq_left hi]; dsimp only
    refine Eq.trans ih ?_
    simp only [t']; split
    · rfl
    · split
      · rfl
      · exact impQ_arena _ _
  | case2 t i hi => rw [markReasonLoop, ite_eq_right hi]

theorem moveClause_impQ (old : U32Vec) (s : Solver) (p q w : Nat) : impQ (moveClause old s p q w) = impQ s := by
  rw [moveClause_split]
  unfold mcTail
  split
  · exact (updateLargeReasonFrom_impQ _ _ _ _).trans (impQ_arena _ _)
  · exact impQ_arena _ _

theorem moveIrrLoop_impQ (old : U32Vec) (e : Nat) : ∀ (fuel : Nat) (s : Solver) (li : Option Ref) (reds : Array Nat)
    (p q : Nat), impQ (moveIrrLoopF old e s li reds p q fuel).1 = impQ s := by
  intro fuel
  induction fuel with
  | zero => intro s _ _ _ _; rfl
  | succ n ih =>
    intro s li reds p q
    rw [moveIrrLoopF]
    split
    · rfl
    · dsimp only; split
      · exact ih _ _ _ _ _
      · rw [ih]; exact moveClause_impQ _ _ _ _ _

theorem moveRedLoop_impQ (old : U32Vec) : ∀ (L : List Nat) (s : Solver) (first : Option Ref) (q : Nat),
    impQ (moveRedLoop old s first q L).1 = impQ s := by
  intro L
  induction L with
  | nil => intro s _ _; rfl
  | cons x L ih => intro s first q; rw [moveRedLoop, ih]; exact moveClause_impQ _ _ _ _ _

theorem move_impQ (s : Solver) (ref : Ref) : impQ (s.moveRedundantClausesToTheEnd ref) = impQ s := by
  unfold moveRedundantClausesToTheEnd
  dsimp only
  rw [sweepFinal_eq]
  show impQ (moveRedLoop _ _ _ _ _).1 = _
  rw [moveRedLoop_impQ, moveIrrLoop_eq _ _ _ _ _ ref.toNat ref.toNat _ (Nat.le_refl _), moveIrrLoop_impQ]
  exact markReasonLoop_impQ _ _ _ _ _

theorem watchBlocking_impQ (s : Solver) (a b : Lit) (r : Ref) : impQ (s.watchBlocking a b r) = impQ s := rfl

theorem rewatchClause_impQ (s : Solver) (r : Ref) : impQ (s.rewatchClause r) = impQ s := by
  rw [rewatchClause_eq, watchBlocking_impQ, watchBlocking_impQ]
  exact impQ_arena s _

theorem rewatch_impQ (s : Solver) (start : Ref) : impQ (s.rewatchClauses start) = impQ s := by
  rw [rewatchClauses_list]
  generalize (s.arena.clauseRefsFrom start).toList = L
  induction L generalizing s with
  | nil => rfl
  | cons x L ih => simp only [List.foldl_cons]; rw [ih, rewatchClause_impQ]


theorem flushMap_impQ (u : Solver) (st : U32Vec × ByteArray × U32Vec × Lit × UInt32) {mv : Lit → Prop}
    (H : FAHyp (cu1 u st) mv) : impQ ((cu1 u st).flushAllWatchedClausesMap 0) = impQ (cu1 u st) := by
  obtain ⟨F1, _⟩ := flushAllMap_spec H
  have e1 : ((cu1 u st).flushAllWatchedClausesMap 0).queue = u.queue := by have := congrArg Solver.queue F1; exact this
  have e2 : ((cu1 u st).flushAllWatchedClausesMap 0).scores = u.scores := by have := congrArg Solver.scores F1; exact this
  have e3 : ((cu1 u st).flushAllWatchedClausesMap 0).marks = u.marks := by have := congrArg Solver.marks F1; exact this
  have e4 : ((cu1 u st).flushAllWatchedClausesMap 0).units = u.units := by have := congrArg Solver.units F1; exact this
  have e5 : ((cu1 u st).flushAllWatchedClausesMap 0).importLit = (cu1 u st).importLit := by
    have := congrArg Solver.importLit F1; exact this
  have e6 : ((cu1 u st).flushAllWatchedClausesMap 0).importBits = (cu1 u st).importBits := by
    have := congrArg Solver.importBits F1; exact this
  have e7 : ((cu1 u st).flushAllWatchedClausesMap 0).exportMap = (cu1 u st).exportMap := by
    have := congrArg Solver.exportMap F1; exact this
  unfold impQ; rw [e1, e2, e3, e4, e5, e6, e7]

theorem impQ_marks {s t : Solver} (h : impQ t = impQ s) : t.marks = s.marks :=
  congrArg (fun p : Queue × Heap × ByteArray × U32Vec × U32Vec × ByteArray × U32Vec => p.2.2.1) h

theorem truncBytes_clean {b : ByteArray} (h : ∀ j, b.get! j = 0) (k : Nat) : ∀ j, (truncBytes b k).get! j = 0 := by
  intro j; rw [truncBytes_get!]; split
  · exact h j
  · rfl

/-- The marks of the compacting collection stay clean, with a mark for every kept literal. -/
theorem collect_marks {Φ : (Nat → Bool) → Prop} {u : Solver} {Q : List Ref} (h : CmpPre Φ u)
    (_hC : ColPre Φ u 0 [] Q) (hm : MarksClean u) :
    (∀ j, (u.sparseCollectP true 0).marks.get! j = 0) ∧
      2 * cntK u.flags u.vars.toNat ≤ (u.sparseCollectP true 0).marks.size := by
  obtain ⟨st, hI, hcl⟩ := compactLiterals_spec u h.em
  have hn := h.sinv.ws.varsBound
  have hck := cntK_le u.flags u.vars.toNat
  have hstn : st.2.2.2.2.toNat = cntK u.flags u.vars.toNat := by
    rw [hI.vars]; exact UInt32.toNat_ofNat_of_lt (show cntK u.flags u.vars.toNat < 2 ^ 32 by omega)
  unfold sparseCollectP
  simp only [ite_true]
  rw [sparseCollectCompact_eq]
  have e1 : u.compactLiterals.2.2 = cu1 u st := by rw [hcl]
  have e2 : u.compactLiterals.1 = st.2.2.2.2 := by rw [hcl]
  have e3 : u.compactLiterals.2.1 = st.2.2.2.1 := by rw [hcl]
  rw [e1, e2, e3]
  have hq2 := flushMap_impQ u st (h.faHyp hI id)
  generalize (cu1 u st).flushAllWatchedClausesMap 0 = u2 at hq2 ⊢
  have hq3 := sweep_impQ u2 0 u2.mapLiteral
  generalize u2.sparseSweepGarbageClauses 0 u2.mapLiteral = rb at hq3 ⊢
  obtain ⟨res, u3⟩ := rb
  simp only at hq3 ⊢
  have hm3 : u3.marks = u.marks := (impQ_marks (hq3.trans hq2)).trans rfl
  have hX : (∀ j, (u3.finalizeCompactingP st.2.2.2.2 st.2.2.2.1).marks.get! j = 0) ∧
      2 * cntK u.flags u.vars.toNat ≤ (u3.finalizeCompactingP st.2.2.2.2 st.2.2.2.1).marks.size := by
    by_cases hne : st.2.2.2.2 = u3.vars
    · rw [hne, finalize_eq_self, hm3]; exact ⟨hm.1, by have := hm.2; omega⟩
    · rw [finalize_eq _ _ _ hne]
      obtain ⟨_, _, _, _, _, f6, _⟩ := finTail_fields { u3 with exportMap := clearExport u3 } st.2.2.2.2 st.2.2.2.1
      rw [f6]
      have hmu : ({ u3 with exportMap := clearExport u3 } : Solver).marks = u.marks := hm3
      refine ⟨truncBytes_clean (by rw [hmu]; exact hm.1) _, ?_⟩
      rw [truncBytes_size, hmu, hstn]; have := hm.2; omega
  generalize u3.finalizeCompactingP st.2.2.2.2 st.2.2.2.1 = X at hX ⊢
  have : impQ ((if (res != INVALID_REF) = true then X.moveRedundantClausesToTheEnd res else X).rewatchClauses 0) =
      impQ X := by
    rw [rewatch_impQ]; split
    · exact move_impQ _ _
    · rfl
  have hmk : ((if (res != INVALID_REF) = true then X.moveRedundantClausesToTheEnd res else X).rewatchClauses 0).marks =
      X.marks := congrArg (fun p : Queue × Heap × ByteArray × U32Vec × U32Vec × ByteArray × U32Vec => p.2.2.1) this
  rw [hmk]; exact hX

end Solver
end LeanKissat
