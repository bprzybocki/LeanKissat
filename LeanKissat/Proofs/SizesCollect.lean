import LeanKissat.Proofs.CompactDec
import LeanKissat.Proofs.SizesSearch

/-!
# Array sizes during the garbage collection

The sweep, the move of the redundant clauses and the rewatching keep the per-variable arrays
and the number of variables (`SzV`). After compaction (`kissat_finalize_compacting` ending with
`kissat_decrease_size`) the capacity is the new number of variables: the queue links and the
heap have exactly that size (`finTail_caps`). `collect_cap`: the compacting collection keeps the
capacity invariant `CapS`.
-/

namespace LeanKissat
namespace Solver
open Arena

/-- `SzMono` with the same number of variables. -/
def SzV (t s : Solver) : Prop := SzMono t s ∧ t.vars = s.vars

theorem SzV.refl (s : Solver) : SzV s s := ⟨SzMono.refl s, rfl⟩

theorem SzV.trans {a b c : Solver} (h1 : SzV a b) (h2 : SzV b c) : SzV a c :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem SzV.cap {s t : Solver} (h : SzV t s) (hc : CapS s) : CapS t := hc.mono h.1 h.2

macro "szv_rfl" : tactic => `(tactic| exact ⟨SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl⟩)

/-! ### The sweep -/

theorem updateLargeReason_szv (u : Solver) (f : Lit) (d : Ref) : SzV (u.updateLargeReason f d) u := by
  unfold updateLargeReason
  dsimp only
  by_cases h : (u.reasonIdx (IDX f) != d) = true
  · rw [ite_eq_left h]
    exact ⟨SzMono.of_eq rfl rfl rfl (U32Vec.size_set! _ _ _) rfl rfl rfl rfl rfl rfl rfl, rfl⟩
  · rw [ite_eq_right h]; szv_rfl

theorem sweepBinary_szv (s : Solver) (dst src : Ref) (L : SweepLits) : SzV (s.sweepBinary dst src L) s := by
  unfold sweepBinary
  dsimp (config := { zeta := true, beta := true, eta := false, proj := false, iota := false }) only
  generalize hw : (if (INC! s clauses_binary).arena.redundant dst = true then DEC! (INC! s clauses_binary) clauses_redundant
    else DEC! (INC! s clauses_binary) clauses_irredundant).watchBinary L.mfirst L.msecond = w
  have hq : SzV w s := by
    rw [← hw]
    refine SzV.trans ⟨watchBinary_sz _ _ _, rfl⟩ ?_
    split <;> szv_rfl
  split
  · refine SzV.trans (b := w) ⟨SzMono.of_eq rfl rfl rfl ?_ ?_ rfl rfl rfl rfl rfl rfl, rfl⟩ hq
    · simp [setABit, U32Vec.size_set!]
    · simp [setABit]
  · exact hq

theorem slReason_szv (u : Solver) (dst src : Ref) (f : Lit) : SzV (slReason u dst src f) u := by
  unfold slReason; split
  · exact updateLargeReason_szv _ _ _
  · exact SzV.refl _

theorem sweepLarge_szv (s : Solver) (dst src : Ref) (n : Nat) (L : SweepLits) (st : SweepState) :
    SzV (s.sweepLarge dst src n L st).1 s := by
  rw [sweepLarge_split, slEnd_fst]
  exact (slReason_szv _ _ _ _).trans (by szv_rfl)

theorem scTail_szv (s : Solver) (first : Ref) (st : SweepState) (src : Ref) (r : Bool × SweepLits) :
    SzV (scTail s first st src r).1 s := by
  unfold scTail
  split
  · dsimp only; split <;> szv_rfl
  · dsimp only; split
    · exact (sweepBinary_szv _ _ src _).trans (by szv_rfl)
    · exact (sweepLarge_szv _ _ src _ _ _).trans (by szv_rfl)

theorem sweepClause_szv (s : Solver) (m : Lit → Lit) (first : Ref) (st : SweepState) (src : Ref) :
    SzV (s.sweepClause m first st src).1 s := by
  rw [sweepClause_split]
  split
  · exact SzV.refl _
  · exact scTail_szv _ _ _ _ _

theorem sweep_szv (w : Solver) (start : Ref) (m : Lit → Lit) : SzV (w.sparseSweepGarbageClauses start m).2 w := by
  unfold sparseSweepGarbageClauses
  dsimp only
  generalize hR : w.sweepLoop m start (UInt32.ofNat w.arena.sizeWards) _ start = R
  have hi : SzV R.1 w := by
    rw [← hR]
    exact sweepLoop_gen (fun t => SzV t w) m start _
      (fun t st src h => (sweepClause_szv t m start st src).trans h) w _ start (SzV.refl _)
  obtain ⟨r1, st⟩ := R
  dsimp only at hi ⊢
  rw [sweepFinal_eq]
  exact SzV.trans (by szv_rfl) hi

/-! ### Moving the redundant clauses and rewatching -/

theorem markReasonLoop_szv (start : Ref) (mark : Bool) (n : Nat) : ∀ (s : Solver) (i : Nat),
    SzV (markReasonLoop start mark n s i) s := by
  intro s i
  induction s, i using markReasonLoop.induct start mark n with
  | case1 t i hi idx r t' ih =>
    rw [markReasonLoop, ite_eq_left hi]; dsimp only
    refine SzV.trans ih ?_
    simp only [t']; split
    · exact SzV.refl _
    · szv_rfl
  | case2 t i hi => rw [markReasonLoop, ite_eq_right hi]; exact SzV.refl _

theorem moveClause_szv (old : U32Vec) (s : Solver) (p q w : Nat) : SzV (moveClause old s p q w) s := by
  rw [moveClause_split]
  unfold mcTail
  split
  · exact (updateLargeReason_szv _ _ _).trans (by szv_rfl)
  · szv_rfl

theorem moveIrrLoop_szv (old : U32Vec) (e : Nat) : ∀ (fuel : Nat) (s : Solver) (li : Option Ref) (reds : Array Nat)
    (p q : Nat), SzV (moveIrrLoopF old e s li reds p q fuel).1 s := by
  intro fuel
  induction fuel with
  | zero => intro s _ _ _ _; exact SzV.refl _
  | succ n ih =>
    intro s li reds p q
    rw [moveIrrLoopF]
    split
    · exact SzV.refl _
    · dsimp only; split
      · exact ih _ _ _ _ _
      · exact (ih _ _ _ _ _).trans (moveClause_szv _ _ _ _ _)

theorem moveRedLoop_szv (old : U32Vec) : ∀ (L : List Nat) (s : Solver) (first : Option Ref) (q : Nat),
    SzV (moveRedLoop old s first q L).1 s := by
  intro L
  induction L with
  | nil => intro s _ _; exact SzV.refl _
  | cons x L ih => intro s first q; rw [moveRedLoop]; exact (ih _ _ _).trans (moveClause_szv _ _ _ _ _)

theorem move_szv (s : Solver) (ref : Ref) : SzV (s.moveRedundantClausesToTheEnd ref) s := by
  unfold moveRedundantClausesToTheEnd
  dsimp only
  rw [sweepFinal_eq]
  refine SzV.trans (b := (moveRedLoop _ _ _ _ _).1) (by szv_rfl) ?_
  refine (moveRedLoop_szv _ _ _ _ _).trans ?_
  rw [moveIrrLoop_eq _ _ _ _ _ ref.toNat ref.toNat _ (Nat.le_refl _)]
  exact (moveIrrLoop_szv _ _ _ _ _ _ _ _).trans (markReasonLoop_szv _ _ _ _ _)

theorem watchBlocking_szv (t : Solver) (a b : Lit) (r : Ref) : SzV (t.watchBlocking a b r) t :=
  ⟨watchBlocking_sz t a b r, rfl⟩

theorem rewatchClause_szv (s : Solver) (r : Ref) : SzV (s.rewatchClause r) s := by
  rw [rewatchClause_eq]
  have h0 : SzV (s.rwS r) s := by
    unfold rwS
    generalize s.rwArena r = A
    exact ⟨SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl⟩
  exact (watchBlocking_szv _ _ _ _).trans ((watchBlocking_szv _ _ _ _).trans h0)

theorem rewatch_szv (s : Solver) (start : Ref) : SzV (s.rewatchClauses start) s := by
  rw [rewatchClauses_list]
  generalize (s.arena.clauseRefsFrom start).toList = L
  induction L generalizing s with
  | nil => exact SzV.refl _
  | cons x L ih => simp only [List.foldl_cons]; exact (ih _).trans (rewatchClause_szv _ _)

/-! ### `kissat_decrease_size` after compaction -/

theorem forIn_heap_sizes (n : Nat) (f : Nat → Heap → Id (ForInStep Heap))
    (hf : ∀ i h, ∃ c, f i h = ForInStep.yield c ∧ c.size = h.size ∧ c.pos.size = h.pos.size) (h0 : Heap) :
    (forIn [:n] h0 f).size = h0.size ∧ (forIn [:n] h0 f).pos.size = h0.pos.size :=
  forIn_range_yield (fun _ (h : Heap) => h.size = h0.size ∧ h.pos.size = h0.pos.size) n f
    (fun i h _ hh => by
      obtain ⟨c, e, h1, h2⟩ := hf i h
      exact ⟨c, e, h1.trans hh.1, h2.trans hh.2⟩) h0 ⟨rfl, rfl⟩

/-- `compact_scores` builds a heap of capacity `vars`. -/
theorem compactScores_heap (s : Solver) (v : UInt32) :
    (s.compactScores v).scores.size = v.toNat ∧ (s.compactScores v).scores.pos.size = v.toNat := by
  have hmi : ∀ x, ({ s with scores := {} } : Solver).mapIdx x = s.mapIdx x := fun _ => rfl
  have h0 : (({} : Heap).resize v.toNat).size = v.toNat ∧ (({} : Heap).resize v.toNat).pos.size = v.toNat := by
    unfold Heap.resize; dsimp only
    by_cases hz : v.toNat = 0
    · rw [ite_eq_left (by omega)]; rw [hz]; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right (by omega)]
      refine ⟨rfl, ?_⟩
      show (Heap.pushN U32Vec.empty (v.toNat - 0) DISCONTAIN).size = v.toNat
      rw [Heap.pushN_size]
      show 0 + (v.toNat - 0) = v.toNat
      omega
  have hpush : ∀ h1 : Heap,
      (forIn (m := Id) [:s.scores.stack.size] h1 (fun i (h : Heap) =>
        if (s.mapIdx (s.scores.stack.get! i) == INVALID_IDX) = true then pure (ForInStep.yield h)
        else pure (ForInStep.yield (h.push (s.mapIdx (s.scores.stack.get! i)))))).size = h1.size ∧
      (forIn (m := Id) [:s.scores.stack.size] h1 (fun i (h : Heap) =>
        if (s.mapIdx (s.scores.stack.get! i) == INVALID_IDX) = true then pure (ForInStep.yield h)
        else pure (ForInStep.yield (h.push (s.mapIdx (s.scores.stack.get! i)))))).pos.size = h1.pos.size :=
    fun h1 => forIn_heap_sizes _ _ (fun i h => by
      by_cases hc : (s.mapIdx (s.scores.stack.get! i) == INVALID_IDX) = true
      · rw [ite_eq_left hc]; exact ⟨_, rfl, rfl, rfl⟩
      · rw [ite_eq_right hc]; exact ⟨_, rfl, Heap.push_hsize _ _, Heap.push_pos_size _ _⟩) h1
  have hupd : ∀ h1 : Heap,
      (forIn (m := Id) [:s.vars.toNat] h1 (fun i (h : Heap) =>
        if (s.mapIdx (UInt32.ofNat i) == INVALID_IDX) = true then pure (ForInStep.yield h)
        else pure (ForInStep.yield (h.update (s.mapIdx (UInt32.ofNat i)) (s.scores.getScore (UInt32.ofNat i)))))).size =
        h1.size ∧
      (forIn (m := Id) [:s.vars.toNat] h1 (fun i (h : Heap) =>
        if (s.mapIdx (UInt32.ofNat i) == INVALID_IDX) = true then pure (ForInStep.yield h)
        else pure (ForInStep.yield (h.update (s.mapIdx (UInt32.ofNat i)) (s.scores.getScore (UInt32.ofNat i)))))).pos.size =
        h1.pos.size :=
    fun h1 => forIn_heap_sizes _ _ (fun i h => by
      by_cases hc : (s.mapIdx (UInt32.ofNat i) == INVALID_IDX) = true
      · rw [ite_eq_left hc]; exact ⟨_, rfl, rfl, rfl⟩
      · rw [ite_eq_right hc]; exact ⟨_, rfl, Heap.update_hsize _ _ _, Heap.update_pos_size _ _ _⟩) h1
  unfold compactScores
  dsimp only [Id.run]
  simp only [hmi]
  split
  · exact ⟨(hpush _).1.trans ((hupd _).1.trans h0.1), (hpush _).2.trans ((hupd _).2.trans h0.2)⟩
  · exact ⟨(hpush _).1.trans h0.1, (hpush _).2.trans h0.2⟩

/-- After `kissat_decrease_size` the capacity is `vars`, and so are the sizes of the queue links
  and of the heap. -/
theorem finTail_caps (S : Solver) (vars : UInt32) (mf : Lit) :
    (finTail S vars mf).size = vars ∧ (finTail S vars mf).vars = vars ∧
    (finTail S vars mf).queue.prev.size = vars.toNat ∧ (finTail S vars mf).queue.next.size = vars.toNat ∧
    (finTail S vars mf).scores.size = vars.toNat ∧ (finTail S vars mf).scores.pos.size = vars.toNat := by
  obtain ⟨U, -, -, -, -, -, -, hq, hh, -⟩ := finTail_qs S vars mf
  obtain ⟨c1, c2⟩ := compactScores_heap U.compactQueueP vars
  have hr : (U.compactQueueP.compactScores vars).scores.resize vars.toNat =
      (U.compactQueueP.compactScores vars).scores := by
    generalize (U.compactQueueP.compactScores vars).scores = H at c1 c2 ⊢
    obtain ⟨tainted, vs, size, stack, score, pos⟩ := H
    unfold Heap.resize; dsimp only at c1 ⊢
    rw [ite_eq_left (by omega)]
  refine ⟨by rw [finTail_eq]; rfl, (finTail_fields S vars mf).2.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · rw [hq, (Queue.resizeLinks_fields _ _).1, Queue.resizeVec_size]
  · rw [hq, (Queue.resizeLinks_fields _ _).2.1, Queue.resizeVec_size]
  · rw [hh, hr, c1]
  · rw [hh, hr, c2]

/-! ### The compacting collection -/

/-- The compacting collection keeps the capacity invariant. -/
theorem collect_cap {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u) (hcap : CapS u) {R : RenMap}
    {a : Solver} (hR : Ren R a (u.sparseCollectP true 0)) (hmk : MarksClean (u.sparseCollectP true 0)) :
    CapS (u.sparseCollectP true 0) := by
  -- the state after the finalization, before moving and rewatching
  have key : ∃ X, SzV (u.sparseCollectP true 0) X ∧ (SzV X u ∨
      (X.size = X.vars ∧ X.vars.toNat ≤ X.queue.prev.size ∧ X.vars.toNat ≤ X.queue.next.size ∧
        X.vars.toNat ≤ X.scores.pos.size ∧ X.scores.size ≤ X.vars.toNat)) := by
    obtain ⟨st, hI, hcl⟩ := compactLiterals_spec u h.em
    unfold sparseCollectP
    simp only [ite_true]
    rw [sparseCollectCompact_eq]
    have e1 : u.compactLiterals.2.2 = cu1 u st := by rw [hcl]
    have e2 : u.compactLiterals.1 = st.2.2.2.2 := by rw [hcl]
    have e3 : u.compactLiterals.2.1 = st.2.2.2.1 := by rw [hcl]
    rw [e1, e2, e3]
    obtain ⟨F1, F2, _, _, _, F6⟩ := flushAllMap_spec (h.faHyp hI id)
    have hz2 : SzV ((cu1 u st).flushAllWatchedClausesMap 0) u := by
      have e : ∀ {α : Type} (g : Solver → α), (∀ x, g (stripW x) = g x) →
          g ((cu1 u st).flushAllWatchedClausesMap 0) = g (cu1 u st) := by
        intro α g hg; rw [← hg ((cu1 u st).flushAllWatchedClausesMap 0), ← hg (cu1 u st), F1]
      exact ⟨SzMono.of_eq (e (·.size) (fun _ => rfl)) (e (·.asg.values.size) (fun _ => rfl))
        (e (·.asg.aLevel.size) (fun _ => rfl)) (e (·.asg.aReason.size) (fun _ => rfl))
        (e (·.asg.aBits.size) (fun _ => rfl)) F2 (e (·.marks.size) (fun _ => rfl))
        (congrArg Prod.snd F6) (e (·.queue.prev.size) (fun _ => rfl))
        (e (·.queue.next.size) (fun _ => rfl)) (e (·.scores.pos.size) (fun _ => rfl))
        (e (·.scores.size) (fun _ => rfl)), e (·.vars) (fun _ => rfl)⟩
    generalize (cu1 u st).flushAllWatchedClausesMap 0 = u2 at hz2 ⊢
    have hz3 := sweep_szv u2 0 u2.mapLiteral
    generalize u2.sparseSweepGarbageClauses 0 u2.mapLiteral = rb at hz3 ⊢
    obtain ⟨res, u3⟩ := rb
    simp only at hz3 ⊢
    refine ⟨u3.finalizeCompactingP st.2.2.2.2 st.2.2.2.1, ?_, ?_⟩
    · refine (rewatch_szv _ _).trans ?_
      split
      · exact move_szv _ _
      · exact SzV.refl _
    · by_cases hne : st.2.2.2.2 = u3.vars
      · rw [hne, finalize_eq_self]; exact Or.inl (hz3.trans hz2)
      · rw [finalize_eq _ _ _ hne]
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := finTail_caps { u3 with exportMap := clearExport u3 } st.2.2.2.2
          st.2.2.2.1
        exact Or.inr ⟨by rw [g1, g2], by rw [g2, g3]; exact Nat.le_refl _, by rw [g2, g4]; exact Nat.le_refl _,
          by rw [g2, g6]; exact Nat.le_refl _, by rw [g2, g5]; exact Nat.le_refl _⟩
  obtain ⟨X, hb, hX | ⟨x1, x2, x3, x4, x5⟩⟩ := key
  · exact hb.cap (hX.cap hcap)
  · have hv : (u.sparseCollectP true 0).vars.toNat = R.n' := hR.vars.2
    have e0 := hb.1.size
    have ev := hb.2
    have q1 := hb.1.qprev
    have q2 := hb.1.qnext
    have q3 := hb.1.hpos
    have q4 := hb.1.hsize
    have hs : (u.sparseCollectP true 0).size.toNat = R.n' := by rw [e0, x1, ← ev, hv]
    obtain ⟨a1, a2, a3, a4⟩ := hR.asz
    have hw := hR.wsz
    have hf := hR.fsize
    have hm := hmk.2
    rw [hv] at hm
    rw [← ev, hv] at x2 x3 x4 x5
    unfold CapS
    rw [hs, hv]
    exact ⟨Nat.le_refl _, a1, a2, a3, a4, hw, hm, hf, Nat.le_trans x2 q1, Nat.le_trans x3 q2, Nat.le_trans x4 q3,
      by rw [q4]; exact x5⟩

end Solver
end LeanKissat
