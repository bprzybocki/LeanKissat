import LeanKissat.Exec.FrameVivify
import LeanKissat.Exec.FrameSubst

/-!
# The scheduling fields along `eliminate` (`SKey` frames)
-/

namespace LeanKissat
namespace Solver

/-! ### Shared helpers -/

theorem sk_foldl_list {α : Type} (f : Solver → α → Solver) (hf : ∀ s a, SKey (f s a) = SKey s) :
    ∀ (L : List α) (s : Solver), SKey (L.foldl f s) = SKey s := by
  intro L
  induction L with
  | nil => intro s; rfl
  | cons x L ih => intro s; rw [List.foldl_cons, ih, hf]

theorem sk_foldl_array {α : Type} (f : Solver → α → Solver) (hf : ∀ s a, SKey (f s a) = SKey s)
    (A : Array α) (s : Solver) : SKey (A.foldl f s) = SKey s := by
  rw [← Array.foldl_toList]; exact sk_foldl_list f hf _ _

theorem sk_of_eq2 {α : Type} {R : α × Solver} {a : α} {t s : Solver} (hR : R = (a, t))
    (h : SKey R.2 = SKey s) : SKey t = SKey s := by subst hR; exact h

theorem sk_of_eq3 {α β : Type} {R : α × β × Solver} {a : α} {b : β} {t s : Solver} (hR : R = (a, b, t))
    (h : SKey R.2.2 = SKey s) : SKey t = SKey s := by subst hR; exact h

theorem sk_of_eq4 {α β γ : Type} {R : α × β × γ × Solver} {a : α} {b : β} {c : γ} {t s : Solver}
    (hR : R = (a, b, c, t)) (h : SKey R.2.2.2 = SKey s) : SKey t = SKey s := by subst hR; exact h

theorem sk_foldl_pair {α β : Type} (f : Solver × β → α → Solver × β) (hf : ∀ q a, SKey (f q a).1 = SKey q.1) :
    ∀ (L : List α) (q : Solver × β), SKey (L.foldl f q).1 = SKey q.1 := by
  intro L
  induction L with
  | nil => intro q; rfl
  | cons x L ih => intro q; rw [List.foldl_cons, ih, hf]

theorem sk_foldr_pair {α β : Type} (f : α → Solver × β → Solver × β) (hf : ∀ a q, SKey (f a q).1 = SKey q.1) :
    ∀ (L : List α) (q : Solver × β), SKey (L.foldr f q).1 = SKey q.1 := by
  intro L
  induction L with
  | nil => intro q; rfl
  | cons x L ih => intro q; rw [List.foldr_cons, hf, ih]

theorem sk_foldl_pair_array {α β : Type} (f : Solver × β → α → Solver × β) (hf : ∀ q a, SKey (f q a).1 = SKey q.1)
    (A : Array α) (q : Solver × β) : SKey (A.foldl f q).1 = SKey q.1 := by
  rw [← Array.foldl_toList]; exact sk_foldl_pair f hf _ _

theorem sk_foldr_pair_array {α β : Type} (f : α → Solver × β → Solver × β) (hf : ∀ a q, SKey (f a q).1 = SKey q.1)
    (A : Array α) (q : Solver × β) : SKey (A.foldr f q).1 = SKey q.1 := by
  rw [← Array.foldr_toList]; exact sk_foldr_pair f hf _ _

theorem sk_of_gen {R : GenState} {a : Bool} {t : Solver} {r : Array Lit} {n : UInt64} {s : Solver}
    (hR : R = (a, t, r, n)) (h : SKey R.2.1 = SKey s) : SKey t = SKey s := by subst hR; exact h

theorem assign_sk (s : Solver) (p : Bool) (k : UInt32) (b : Bool) (l : Lit) (r : UInt32) :
    SKey (s.assign p k b l r) = SKey s := PKey.sk (assign_pk _ _ _ _ _ _)

theorem learnedUnit_skx (s : Solver) (l : Lit) : SKey (s.learnedUnit l) = SKey s := assign_sk _ _ _ _ _ _

theorem fastBinaryAssign_sk (s : Solver) (p : Bool) (k : UInt32) (l o : Lit) :
    SKey (s.fastBinaryAssign p k l o) = SKey s := by
  unfold fastBinaryAssign; split <;> exact assign_sk _ _ _ _ _ _

theorem assignReference_sk (s : Solver) (l : Lit) (r : Ref) : SKey (s.assignReference l r) = SKey s := by
  unfold assignReference; exact assign_sk _ _ _ _ _ _

theorem searchPropagate_skx (s : Solver) : SKey s.searchPropagateG.1 = SKey s := PKey.sk (searchPropagate_pk s)

theorem probingPropagate_skx (s : Solver) (ig : Option Ref) (f : Bool) :
    SKey (s.probingPropagateG ig f).1 = SKey s := PKey.sk (probingPropagate_pk s ig f)

theorem bpft_sk (s : Solver) : SKey s.backtrackPropagateAndFlushTrailG = SKey s := congrArg Prod.fst (bpft_tk s)

theorem flushLargeConnected_sk (s : Solver) : SKey s.flushLargeConnected = SKey s :=
  congrArg Prod.fst (flushLargeConnected_tk s)

theorem connectClause_sk (s : Solver) (r : Ref) : SKey (s.connectClause r) = SKey s :=
  PKey.sk (connectClause_pk s r)

theorem modifyWatches_sk (s : Solver) (l : Lit) (f : WVec → WVec) : SKey (s.modifyWatches l f) = SKey s := rfl

theorem pushClauseLiteral_sk (s : Solver) (l : Lit) : SKey (s.pushClauseLiteral l) = SKey s := by
  unfold pushClauseLiteral; split <;> rfl

theorem weakenClause_sk (s : Solver) (l : Lit) (c : Ref) : SKey (s.weakenClause l c) = SKey s := by
  unfold weakenClause
  rw [sk_foldl_array _ (fun t o => by split; exact pushClauseLiteral_sk _ _; rfl)]; rfl

/-! ### `ElimDense.lean` -/

theorem updateVariableScore_sk (s : Solver) (idx : UInt32) : SKey (s.updateVariableScore idx) = SKey s := rfl

theorem updateAfterAddingStack_sk (s : Solver) (st : Array Lit) : SKey (s.updateAfterAddingStack st) = SKey s := by
  unfold updateAfterAddingStack
  split
  · rfl
  · exact sk_foldl_array (fun s lit => s.updateVariableScore (IDX lit)) (fun _ _ => rfl) _ _

theorem updateAfterRemovingVariable_sk (s : Solver) (idx : UInt32) :
    SKey (s.updateAfterRemovingVariable idx) = SKey s := by
  unfold updateAfterRemovingVariable
  split
  · rfl
  split
  · rfl
  dsimp only; split <;> rfl

theorem updateAfterRemovingClause_sk (s : Solver) (c : Ref) (e : Lit) :
    SKey (s.updateAfterRemovingClause c e) = SKey s := by
  unfold updateAfterRemovingClause
  split
  · rfl
  · exact sk_foldl_array _ (fun t l => by split; exact updateAfterRemovingVariable_sk _ _; rfl) _ _

theorem eliminateBinary_sk (s : Solver) (l o : Lit) : SKey (s.eliminateBinary l o) = SKey s := by
  unfold eliminateBinary; rw [updateAfterRemovingVariable_sk, deleteBinary_sk]; rfl

theorem eliminateClause_sk (s : Solver) (c : Ref) (l : Lit) : SKey (s.eliminateClause c l) = SKey s := by
  unfold eliminateClause; rw [updateAfterRemovingClause_sk, markClauseAsGarbage_sk]

theorem denseWatchLoop_sk (n : Lit) (ws : WVec) : ∀ (i : Nat) (s : Solver),
    SKey (denseWatchLoop n ws i s).2 = SKey s := by
  intro i s
  fun_induction denseWatchLoop n ws i s
  all_goals first
    | rfl
    | (rename_i ih; exact ih)
    | (rename_i ih; exact ih.trans (fastBinaryAssign_sk _ _ _ _ _))
    | (rename_i ih; exact ih.trans (markClauseAsGarbage_sk _ _))
    | (rename_i ih; exact ih.trans (assignReference_sk _ _ _))

theorem densePropagateLiteral_sk (s : Solver) (l : Lit) : SKey (s.densePropagateLiteral l).2 = SKey s := by
  unfold densePropagateLiteral; exact denseWatchLoop_sk _ _ _ _

theorem densePropagateLoop_sk (bound : Nat) : ∀ (s : Solver) (i : Nat),
    SKey (densePropagateLoopG bound s i).2.1 = SKey s := by
  intro s i
  fun_induction densePropagateLoopG bound s i
  · rename_i t _ _ lit res t' he _
    have := densePropagateLiteral_sk t lit
    rw [he] at this; exact this
  · rename_i t _ _ lit res t' he _ ih
    rw [ih]
    have := densePropagateLiteral_sk t lit
    rw [he] at this; exact this
  · rfl

theorem densePropagate_sk (s : Solver) : SKey s.densePropagateG.2 = SKey s := by
  unfold densePropagateG
  dsimp only
  have := densePropagateLoop_sk s.vars.toNat s s.propagate
  generalize densePropagateLoopG s.vars.toNat s s.propagate = r at this ⊢
  obtain ⟨res, t1, i⟩ := r
  split
  · exact this
  · exact this

theorem flushUnitWatches_sk (unit : Lit) (ws : WVec) : ∀ (p : Nat) (out : Array UInt32) (s : Solver),
    SKey (flushUnitWatches unit ws p out s).2 = SKey s := by
  intro p out s
  fun_induction flushUnitWatches unit ws p out s
  · rename_i t _ _ _ _ t' ih
    rw [ih]
    show SKey (if _ then _ else t) = SKey t
    split
    · exact updateAfterRemovingVariable_sk _ _
    · rfl
  · rename_i t _ _ _ _ t' ih
    rw [ih]
    show SKey (if _ then t.eliminateClause _ unit else t) = SKey t
    split
    · exact eliminateClause_sk _ _ _
    · rfl
  · rfl

theorem flushUnitsLoop_sk (e : Nat) : ∀ (i : Nat) (s : Solver), SKey (flushUnitsLoop e i s) = SKey s := by
  intro i s
  fun_induction flushUnitsLoop e i s
  · rename_i ih; exact ih
  · rename_i i t hi u ws hz out t1 hfu t2 ih
    rw [ih]
    have h1 := flushUnitWatches_sk u ws 0 #[] t
    rw [hfu] at h1
    show SKey (if out.size == ws.size then t1 else t1.modifyWatches u (fun _ => ⟨out⟩)) = _
    split
    · exact h1
    · exact h1
  · rfl

theorem flushUnitsWhileConnected_sk (s : Solver) : SKey s.flushUnitsWhileConnectedG = SKey s := by
  unfold flushUnitsWhileConnectedG
  dsimp only
  split
  · rfl
  · have h1 := densePropagate_sk s
    generalize s.densePropagateG = r at h1 ⊢
    obtain ⟨res, t⟩ := r
    cases res
    · exact h1
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      rw [flushUnitsLoop_sk]; exact h1

theorem connectIrrLoop_sk (last : Ref) : ∀ (cs : List Ref) (s : Solver), SKey (connectIrrLoop last cs s) = SKey s := by
  intro cs
  induction cs with
  | nil => intro t; rfl
  | cons c cs ih =>
    intro t
    unfold connectIrrLoop
    split
    · rfl
    split
    · exact ih t
    split
    · exact ih t
    split
    · exact (ih _).trans (markClauseAsGarbage_sk t c)
    · exact (ih _).trans (connectClause_sk t c)

theorem connectIrredundantLargeClauses_sk (s : Solver) : SKey s.connectIrredundantLargeClauses = SKey s :=
  connectIrrLoop_sk _ _ s

theorem resetLastLearned_sk (s : Solver) : SKey s.resetLastLearned = SKey s := rfl

theorem denseCollect_sk (s : Solver) : SKey s.denseCollect = SKey s := by
  unfold denseCollect
  dsimp only
  generalize denseSweepLoop _ _ _ _ _ _ = R
  obtain ⟨a, dst, first, last⟩ := R
  dsimp only
  rw [resetLastLearned_sk, updateLastIrredundantEnd_sk, updateFirstReducibleEnd_sk]; rfl

theorem resumeWatchStep_sk (s : Solver) (r : Ref) : SKey (s.resumeWatchStep r) = SKey s := by
  unfold resumeWatchStep
  split
  · rfl
  split
  · exact markClauseAsGarbage_sk _ _
  · dsimp only
    rw [watchBlocking_sk, watchBlocking_sk]
    simp only [SKey]

theorem resumeWatchingAfterElim_sk (s : Solver) : SKey s.resumeWatchingAfterElim = SKey s := by
  unfold resumeWatchingAfterElim
  exact sk_foldl_array _ resumeWatchStep_sk _ _

theorem resumeSparseModeElim_sk (s : Solver) : SKey s.resumeSparseModeElimG = SKey s := by
  unfold resumeSparseModeElimG
  split
  · rfl
  dsimp only
  have base : SKey ({ ({ s.flushLargeConnected with watching := true } : Solver).resumeWatchingAfterElim with
      propagate := 0 } : Solver) = SKey s := by
    rw [show ∀ u : Solver, SKey ({ u with propagate := 0 } : Solver) = SKey u from fun _ => rfl,
      resumeWatchingAfterElim_sk]
    exact flushLargeConnected_sk s
  split
  · exact (probingPropagate_skx _ _ _).trans base
  · exact (searchPropagate_skx _).trans base

/-! ### `Forward.lean` -/

theorem elim_foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β) (hf : ∀ b a, P b → P (f b a)) :
    ∀ (L : List α) (b : β), P b → P (L.foldl f b) := by
  intro L
  induction L with
  | nil => intro b hb; exact hb
  | cons x L ih => intro b hb; rw [List.foldl_cons]; exact ih _ (hf _ _ hb)

theorem dupBinLoop_sk (lit : Lit) (ws : WVec) : ∀ (p : Nat) (out : Array UInt32) (m : ByteArray)
    (u : Array Lit) (s : Solver), SKey (dupBinLoop lit ws p out m u s).2.2.2 = SKey s := by
  intro p out m u s
  fun_induction dupBinLoop lit ws p out m u s
  all_goals first
    | rfl
    | (rename_i ih; exact ih)
    | (rename_i ih; exact ih.trans (by dsimp (config := {zetaDelta := true}) only; split <;> first | rfl | exact deleteBinary_sk _ _ _))

theorem removeDuplicatedBinaries_sk (s : Solver) (lit : Lit) (u : Array Lit) :
    SKey (s.removeDuplicatedBinaries lit u).2 = SKey s := by
  unfold removeDuplicatedBinaries
  dsimp only
  have h := dupBinLoop_sk lit (s.watchesOf lit) 0 #[] s.marks u { s with marks := .empty }
  generalize dupBinLoop _ _ _ _ _ _ _ = R at h ⊢
  obtain ⟨out, marks, units, t⟩ := R
  dsimp only at h ⊢
  split
  · exact h
  · exact h

theorem dupUnitsLoop_sk (units : Array Lit) : ∀ (i : Nat) (s : Solver), SKey (dupUnitsLoop units i s) = SKey s := by
  intro i s
  fun_induction dupUnitsLoop units i s
  all_goals first
    | rfl
    | (rename_i ih; exact ih)
    | (rename_i ih; exact ih.trans (learnedUnit_skx _ _))

theorem removeAllDuplicatedBinaryClauses_sk (s : Solver) : SKey s.removeAllDuplicatedBinaryClausesG = SKey s := by
  unfold removeAllDuplicatedBinaryClausesG
  have h : SKey ((List.range s.vars.toNat).foldl (fun (p : Array Lit × Solver) i =>
      let (units, s) := p
      let idx := UInt32.ofNat i
      let f := s.varFlags idx
      if f &&& VarFlags.active == 0 || f &&& VarFlags.subsume == 0 then (units, s) else
      let lit := LIT idx
      let (units, s) := s.removeDuplicatedBinaries lit units
      s.removeDuplicatedBinaries (NOT lit) units) (#[], s)).2 = SKey s := by
    refine elim_foldl_inv (fun p : Array Lit × Solver => SKey p.2 = SKey s) _ ?_ _ _ rfl
    intro b i hb
    obtain ⟨u, t⟩ := b
    dsimp only at hb ⊢
    split
    · exact hb
    · have h1 := removeDuplicatedBinaries_sk t (LIT (UInt32.ofNat i)) u
      generalize t.removeDuplicatedBinaries (LIT (UInt32.ofNat i)) u = R at h1 ⊢
      obtain ⟨u2, t2⟩ := R
      dsimp only at h1 ⊢
      rw [removeDuplicatedBinaries_sk, h1, hb]
  generalize (List.range s.vars.toNat).foldl _ (#[], s) = R at h ⊢
  obtain ⟨units, t⟩ := R
  dsimp only at h ⊢
  split
  · exact h
  · split
    · rw [flushUnitsWhileConnected_sk, dupUnitsLoop_sk]; exact h
    · rw [dupUnitsLoop_sk]; exact h

theorem candLoop_sk (last : Ref) (clslim : Nat) : ∀ (cs : List Ref) (s : Solver) (cands : Array Ref),
    SKey (candLoop last clslim cs s cands).1 = SKey s := by
  intro cs
  induction cs with
  | nil => intro s cands; rfl
  | cons c cs ih =>
    intro s cands
    unfold candLoop
    split
    · rfl
    split
    · exact ih _ _
    dsimp only
    split
    · exact ih _ _
    split
    · exact ih _ _
    split
    · exact (ih _ _).trans (markClauseAsGarbage_sk _ _)
    · split
      · exact ih _ _
      · exact ih _ _

theorem findForwardCandidates_sk (s : Solver) : SKey s.findForwardCandidates.1 = SKey s := by
  unfold findForwardCandidates; exact candLoop_sk _ _ _ _ _

theorem fwdLoop_sk (b : Bool) (ws : WVec) : ∀ (p : Nat) (out : Array UInt32) (r : Lit) (st ch : UInt64) (s : Solver),
    SKey (fwdLoop b ws p out r st ch s).2.2.2.2.2.2 = SKey s := by
  intro p out r st ch s
  fun_induction fwdLoop b ws p out r st ch s
  all_goals first
    | rfl
    | (rename_i ih; exact ih)
    | exact markClauseAsGarbage_sk _ _

theorem forwardLiteral_sk (s : Solver) (lit : Lit) (b : Bool) (r : Lit) (limit : Nat) :
    SKey (s.forwardLiteral lit b r limit).2.2 = SKey s := by
  unfold forwardLiteral
  dsimp only
  split
  · rfl
  split
  · rfl
  have h := fwdLoop_sk b (s.watchesOf lit) 0 #[] r (1 + cacheLines (UInt64.ofNat (s.watchesOf lit).size)) 0 s
  generalize fwdLoop _ _ _ _ _ _ _ _ = R at h ⊢
  obtain ⟨sub, rem, p, out, steps, checks, t⟩ := R
  dsimp only at h ⊢
  split
  · exact h
  · exact h

theorem fwdMarkedLoop_sk (c : Ref) (limit n : Nat) : ∀ (i : Nat) (r : Lit) (s : Solver),
    SKey (fwdMarkedLoop c limit n i r s).2.2 = SKey s := by
  intro i r s
  fun_induction fwdMarkedLoop c limit n i r s
  · rename_i ih; exact ih
  · rename_i x; exact sk_of_eq3 x (forwardLiteral_sk _ _ _ _ _)
  · rename_i x1 _ _ _ x2
    exact (sk_of_eq3 x2 (forwardLiteral_sk _ _ _ _ _)).trans (sk_of_eq3 x1 (forwardLiteral_sk _ _ _ _ _))
  · rename_i x1 _ _ _ _ x2 _ ih
    exact ih.trans ((sk_of_eq3 x2 (forwardLiteral_sk _ _ _ _ _)).trans (sk_of_eq3 x1 (forwardLiteral_sk _ _ _ _ _)))
  · rfl

theorem forwardMarkedClause_sk (s : Solver) (c : Ref) : SKey (s.forwardMarkedClause c).2.2 = SKey s := by
  unfold forwardMarkedClause; exact fwdMarkedLoop_sk _ _ _ _ _ _

theorem unmarkClause_sk (s : Solver) (c : Ref) : SKey (s.unmarkClause c) = SKey s := by
  simp only [unmarkClause, SKey]

theorem fwdShrinkLoop_sk (c : Ref) (r : Lit) (n : Nat) : ∀ (i k : Nat) (s : Solver),
    SKey (fwdShrinkLoop c r n i k s).2 = SKey s := by
  intro i k s
  fun_induction fwdShrinkLoop c r n i k s
  all_goals first
    | rfl
    | (rename_i ih; exact ih)

theorem fwdPairLoop_sk (c : Ref) (r : Lit) (n : Nat) : ∀ (i : Nat) (a b : Lit) (s : Solver),
    SKey (fwdPairLoop c r n i a b s).2.2 = SKey s := by
  intro i a b s
  fun_induction fwdPairLoop c r n i a b s
  all_goals first
    | rfl
    | (rename_i ih; exact ih)

theorem sk_arena_of {t s : Solver} (A : Arena) (h : SKey t = SKey s) : SKey { t with arena := A } = SKey s := h
theorem sk_arena (t : Solver) (A : Arena) : SKey { t with arena := A } = SKey t := rfl
theorem sk_stats (t : Solver) (st : Counters) : SKey { t with stats := st } = SKey t := rfl
theorem sk_incons (t : Solver) (b : Bool) : SKey { t with inconsistent := b } = SKey t := rfl
theorem sk_marks (t : Solver) (m : ByteArray) : SKey { t with marks := m } = SKey t := rfl
theorem sk_schedule (t : Solver) (h : Heap) : SKey { t with schedule := h } = SKey t := rfl
theorem sk_clause (t : Solver) (c : U32Vec) : SKey { t with clause := c } = SKey t := rfl
theorem sk_bounds (t : Solver) (b : Bounds) : SKey { t with bounds := b } = SKey t := rfl
theorem sk_notPorted (t : Solver) (b : Bool) : SKey { t with notPorted := b } = SKey t := rfl
theorem sk_watching (t : Solver) (b : Bool) : SKey { t with watching := b } = SKey t := rfl
theorem fbS_sk (t : Solver) : SKey (fbS t) = SKey t := rfl
theorem watchBinary_sk (t : Solver) (a b : Lit) : SKey (t.watchBinary a b) = SKey t := rfl

theorem fscL_sk (t : Solver) (c : Ref) (nb : Array Lit) (r : Lit) : SKey (fscL t c nb r).2.2.2 = SKey t := by
  rw [fscL_eq]
  exact sk_arena_of (t := (fwdShrinkLoop c r (t.arena.size c).toNat 0 0 t).2) _ (fwdShrinkLoop_sk _ _ _ _ _ _)

theorem fscB_sk (t : Solver) (c : Ref) (nb : Array Lit) (r : Lit) : SKey (fscB t c nb r).2.2.2 = SKey t := by
  rw [fscB_eq]
  dsimp only
  rw [fbS_sk, watchBinary_sk, fwdPairLoop_sk, sk_arena]

theorem fscR_sk (c : Ref) (nb : Array Lit) (nf : Nat) (u r : Lit) (t : Solver) :
    SKey (fscR flushUnitsWhileConnectedG c nb nf u r t).2.2.2 = SKey t := by
  unfold fscR
  dsimp only
  split
  · rw [flushUnitsWhileConnected_sk, markClauseAsGarbage_sk, learnedUnit_skx]; rfl
  · split
    · rw [fscL_sk, markRemovedLiteral_sk]; rfl
    · rw [fscB_sk, markRemovedLiteral_sk]; rfl

theorem fscM_sk (c : Ref) (nb : Array Lit) (nf : Nat) (u : Lit) (q : Bool × Lit × Solver) :
    SKey (fscM flushUnitsWhileConnectedG c nb nf u q).2.2.2 = SKey q.2.2 := by
  obtain ⟨sub, rem, t⟩ := q
  unfold fscM
  dsimp only
  split
  · rw [sk_stats, markClauseAsGarbage_sk, unmarkClause_sk]
  · split
    · rw [fscR_sk, unmarkClause_sk]
    · rw [unmarkClause_sk]

theorem fscS_sk (t : Solver) (c : Ref) (nb : Array Lit) (nf : Nat) (u : Lit) :
    SKey (fscS flushUnitsWhileConnectedG t c nb nf u).2.2.2 = SKey t := by
  unfold fscS
  split
  · dsimp only
    rw [sk_incons, unmarkClause_sk]
  · split
    · dsimp only
      rw [flushUnitsWhileConnected_sk, markClauseAsGarbage_sk, learnedUnit_skx, unmarkClause_sk]
    · rw [fscM_sk, forwardMarkedClause_sk]

theorem fscK_sk (t : Solver) (c : Ref) (nb : Array Lit) (p : ByteArray × Option (Nat × Lit)) :
    SKey (fscK flushUnitsWhileConnectedG t c nb p).2.2.2 = SKey t := by
  obtain ⟨marks, r⟩ := p
  unfold fscK
  dsimp only
  split
  · rw [markClauseAsGarbage_sk, unmarkClause_sk]; rfl
  · rw [fscS_sk]; rfl

theorem forwardSubsumedClause_sk (s : Solver) (c : Ref) (nb : Array Lit) :
    SKey (s.forwardSubsumedClauseG c nb).2.2.2 = SKey s := by
  rw [fsc_eq]; exact fscK_sk _ _ _ _

theorem connectSubsuming_sk (s : Solver) (o : Nat) (c : Ref) : SKey (s.connectSubsuming o c) = SKey s := by
  unfold connectSubsuming
  split
  · rfl
  · split <;> rfl

theorem fwdCandLoop_sk (cands : Array Ref) (limit : UInt64) (o : Nat) : ∀ (p : Nat) (nb : Array Lit) (s : Solver),
    SKey (fwdCandLoopG cands limit o p nb s).2.2 = SKey s := by
  intro p nb s
  fun_induction fwdCandLoopG cands limit o p nb s
  · rfl
  · rfl
  · rename_i x _; exact sk_of_eq4 x (forwardSubsumedClause_sk _ _ _)
  · rename_i x _ _ ih
    refine ih.trans (Eq.trans ?_ (sk_of_eq4 x (forwardSubsumedClause_sk _ _ _)))
    dsimp (config := {zetaDelta := true}) only
    split
    · exact connectSubsuming_sk _ _ _
    · rfl
  · rfl

theorem reactivateSubsume_sk (q : Solver × Nat) (l : Lit) : SKey (reactivateSubsume q l).1 = SKey q.1 := by
  obtain ⟨t, n⟩ := q
  unfold reactivateSubsume
  dsimp only
  split <;> rfl

theorem forwardSubsumeAllClauses_sk (s : Solver) : SKey s.forwardSubsumeAllClausesG.2 = SKey s := by
  unfold forwardSubsumeAllClausesG
  have h1 := findForwardCandidates_sk s
  generalize s.findForwardCandidates = R at h1 ⊢
  obtain ⟨s1, cands⟩ := R
  dsimp only at h1 ⊢
  generalize Radix.radixSortArray32 (fun c => s1.arena.size c) cands = cs
  generalize s1.effortLimit s1.stats.forward_steps s1.options.forwardeffort = limit
  have h2 := fwdCandLoop_sk cs limit s1.options.subsumeocclim 0 #[] s1
  generalize fwdCandLoopG cs limit s1.options.subsumeocclim 0 #[] s1 = R2 at h2 ⊢
  obtain ⟨p, nb, s3⟩ := R2
  dsimp only at h2 ⊢
  have h4 := sk_foldl_list (fun s i => s.setVarFlag (UInt32.ofNat i) VarFlags.subsume false) (fun _ _ => rfl)
    (List.range s3.vars.toNat) s3
  generalize (List.range s3.vars.toNat).foldl (fun s i => s.setVarFlag (UInt32.ofNat i) VarFlags.subsume false) s3
    = s4 at h4 ⊢
  refine (sk_foldr_pair_array (fun lit q => reactivateSubsume q lit) (fun l q => reactivateSubsume_sk q l) nb _).trans ?_
  refine (sk_foldl_pair _ ?_ _ _).trans ?_
  · intro q k
    split
    · rfl
    split
    · rfl
    · exact sk_foldl_pair_array reactivateSubsume reactivateSubsume_sk _ _
  · exact h4.trans (h2.trans h1)

theorem forwardSubsumeDuringElimination_sk (s : Solver) : SKey s.forwardSubsumeDuringEliminationG.2 = SKey s := by
  unfold forwardSubsumeDuringEliminationG
  dsimp only
  split
  · exact removeAllDuplicatedBinaryClauses_sk s
  · exact (forwardSubsumeAllClauses_sk _).trans (removeAllDuplicatedBinaryClauses_sk s)

/-! ### `Resolve.lean` -/

theorem markBinaries_sk (s : Solver) (l : Lit) : SKey (s.markBinaries l).2 = SKey s := by
  unfold markBinaries
  dsimp only
  rw [sk_marks]

theorem unmarkBinaries_sk (s : Solver) (l : Lit) : SKey (s.unmarkBinaries l) = SKey s := by
  simp only [unmarkBinaries, SKey]

theorem findEquivalenceGate_sk (s : Solver) (l : Lit) (g : Gates) :
    SKey (s.findEquivalenceGate l g).2.2 = SKey s := by
  unfold findEquivalenceGate
  split
  · rfl
  have h := markBinaries_sk s l
  generalize s.markBinaries l = R at h ⊢
  obtain ⟨n, t⟩ := R
  dsimp only at h ⊢
  split
  · exact h
  split
  · rw [unmarkBinaries_sk]; exact h
  · rw [unmarkBinaries_sk]; exact h

theorem andBaseLoop_sk (n : Lit) (ws : WVec) : ∀ (p : Nat) (s : Solver), SKey (andBaseLoop n ws p s).2 = SKey s := by
  intro p s
  fun_induction andBaseLoop n ws p s
  all_goals first
    | rfl
    | (rename_i ih; exact ih)
    | (rename_i ih; exact ih.trans (eliminateClause_sk _ _ _))

theorem findAndGate_sk (s : Solver) (l : Lit) (neg : Bool) (g : Gates) :
    SKey (s.findAndGate l neg g).2.2 = SKey s := by
  unfold findAndGate
  split
  · rfl
  have h := markBinaries_sk s l
  generalize s.markBinaries l = R at h ⊢
  obtain ⟨n, t⟩ := R
  dsimp only at h ⊢
  split
  · exact h
  split
  · rw [unmarkBinaries_sk]; exact h
  have h2 := andBaseLoop_sk (NOT l) (t.watchesOf (NOT l)) 0 t
  generalize andBaseLoop (NOT l) (t.watchesOf (NOT l)) 0 t = R2 at h2 ⊢
  obtain ⟨b, t2⟩ := R2
  dsimp only at h2 ⊢
  cases b
  · dsimp only; rw [unmarkBinaries_sk, h2, h]
  · dsimp only
    rw [sk_marks]; exact h2.trans h

theorem getTernaryClause_sk (s : Solver) (r : Ref) : SKey (s.getTernaryClause r).2 = SKey s := by
  unfold getTernaryClause
  split
  · rfl
  split
  · exact eliminateClause_sk _ _ _
  · rfl
  · split <;> rfl

theorem matchTernaryRef_sk (s : Solver) (r : Ref) (a b c : Lit) (g : Gates) :
    SKey (s.matchTernaryRef r a b c g).2.2 = SKey s := by
  unfold matchTernaryRef
  split
  · rfl
  split
  · exact eliminateClause_sk _ _ _
  · rfl
  · split <;> rfl

theorem matchTernaryWatch_sk (s : Solver) (w : UInt32) (a b c : Lit) (g : Gates) :
    SKey (s.matchTernaryWatch w a b c g).2.2 = SKey s := by
  unfold matchTernaryWatch
  split
  · dsimp only; split <;> rfl
  · exact matchTernaryRef_sk _ _ _ _ _ _

theorem findTernaryLoop_sk (ws : WVec) (a b c : Lit) : ∀ (p : Nat) (st : UInt64) (g : Gates) (s : Solver),
    SKey (findTernaryLoop ws a b c p st g s).2.2.2 = SKey s := by
  intro p st g s
  fun_induction findTernaryLoop ws a b c p st g s
  · rename_i x; exact sk_of_eq3 x (matchTernaryWatch_sk _ _ _ _ _ _)
  · rename_i x _ ih; exact ih.trans (sk_of_eq3 x (matchTernaryWatch_sk _ _ _ _ _ _))
  · rfl

theorem findTernaryClause_sk (s : Solver) (st : UInt64) (a b c : Lit) (g : Gates) :
    SKey (s.findTernaryClause st a b c g).2.2.2 = SKey s := by
  unfold findTernaryClause; exact findTernaryLoop_sk _ _ _ _ _ _ _ _

theorem iteInner_sk (lit : Lit) (neg : Bool) (ws : WVec) (limit : UInt64) (b1 c1 : Lit) :
    ∀ (p2 : Nat) (st : UInt64) (g : Gates) (s : Solver) (w1 : UInt32),
    SKey (iteInner lit neg ws limit b1 c1 p2 st g s w1).2.2.2 = SKey s := by
  intro p2 st g s w1
  fun_induction iteInner lit neg ws limit b1 c1 p2 st g s w1
  · rfl
  · rename_i ih; exact ih
  · rename_i x ih; exact ih.trans (sk_of_eq2 x (getTernaryClause_sk _ _))
  · rename_i x _ _ _ _ _ _ _ _ ih; exact ih.trans (sk_of_eq2 x (getTernaryClause_sk _ _))
  · rename_i x _ _ _ _ _ _ _ _ _ _ ih; exact ih.trans (sk_of_eq2 x (getTernaryClause_sk _ _))
  · rename_i x1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x2 ih
    exact ih.trans ((sk_of_eq4 x2 (findTernaryClause_sk _ _ _ _ _ _)).trans (sk_of_eq2 x1 (getTernaryClause_sk _ _)))
  · rename_i x1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x2 _ _ _ _ x3 ih
    exact ih.trans ((sk_of_eq4 x3 (findTernaryClause_sk _ _ _ _ _ _)).trans
      ((sk_of_eq4 x2 (findTernaryClause_sk _ _ _ _ _ _)).trans (sk_of_eq2 x1 (getTernaryClause_sk _ _))))
  · rename_i x1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x2 _ _ _ _ _ x3 _ _ _ _ _ _ _
    exact (sk_of_eq4 x3 (findTernaryClause_sk _ _ _ _ _ _)).trans
      ((sk_of_eq4 x2 (findTernaryClause_sk _ _ _ _ _ _)).trans (sk_of_eq2 x1 (getTernaryClause_sk _ _)))
  · rfl

theorem iteOuter_sk (lit : Lit) (neg : Bool) (ws : WVec) (limit : UInt64) :
    ∀ (p1 : Nat) (st : UInt64) (g : Gates) (s : Solver),
    SKey (iteOuter lit neg ws limit p1 st g s).2.2 = SKey s := by
  intro p1 st g s
  fun_induction iteOuter lit neg ws limit p1 st g s
  · rfl
  · rename_i ih; exact ih
  · rename_i x ih; exact ih.trans (sk_of_eq2 x (getTernaryClause_sk _ _))
  · rename_i x1 _ _ _ _ _ _ _ x2
    exact (sk_of_eq4 x2 (iteInner_sk _ _ _ _ _ _ _ _ _ _ _)).trans (sk_of_eq2 x1 (getTernaryClause_sk _ _))
  · rename_i x1 _ _ _ _ _ _ _ x2 ih
    exact ih.trans ((sk_of_eq4 x2 (iteInner_sk _ _ _ _ _ _ _ _ _ _ _)).trans (sk_of_eq2 x1 (getTernaryClause_sk _ _)))
  · rfl

theorem findIfThenElseGate_sk (s : Solver) (l : Lit) (neg : Bool) (g : Gates) :
    SKey (s.findIfThenElseGate l neg g).2.2 = SKey s := by
  unfold findIfThenElseGate
  split
  · rfl
  dsimp only
  split
  · rfl
  split
  · rfl
  · exact iteOuter_sk _ _ _ _ _ _ _ _

theorem findGatesChain_sk (s : Solver) (l : Lit) : SKey (s.findGatesChain l).2.2 = SKey s := by
  unfold findGatesChain
  dsimp only
  have h1 := findEquivalenceGate_sk s l {}
  generalize s.findEquivalenceGate l {} = R1 at h1 ⊢
  obtain ⟨r1, g1, t1⟩ := R1
  dsimp only at h1 ⊢
  split
  · exact h1
  have h2 := findAndGate_sk t1 l false g1
  generalize t1.findAndGate l false g1 = R2 at h2 ⊢
  obtain ⟨r2, g2, t2⟩ := R2
  dsimp only at h2 ⊢
  split
  · exact h2.trans h1
  have h3 := findAndGate_sk t2 (NOT l) true g2
  generalize t2.findAndGate (NOT l) true g2 = R3 at h3 ⊢
  obtain ⟨r3, g3, t3⟩ := R3
  dsimp only at h3 ⊢
  split
  · exact h3.trans (h2.trans h1)
  have h4 := findIfThenElseGate_sk t3 l false g3
  generalize t3.findIfThenElseGate l false g3 = R4 at h4 ⊢
  obtain ⟨r4, g4, t4⟩ := R4
  dsimp only at h4 ⊢
  split
  · exact h4.trans (h3.trans (h2.trans h1))
  · exact (findIfThenElseGate_sk _ _ _ _).trans (h4.trans (h3.trans (h2.trans h1)))

theorem findDefinition_sk (t : Solver) (lit : Lit) (g : Gates) (hc : DefPre t lit) :
    SKey (t.findDefinition lit g hc).2.2 = SKey t := by
  rcases findDefinition_shape t lit g hc with e | ⟨b, u, k, e⟩
  · rw [e]
  · rw [e]
    show SKey (if b then t.learnedUnit u else t) = SKey t
    split
    · exact learnedUnit_skx _ _
    · rfl

theorem findGates_sk (s : Solver) (l : Lit) : SKey (s.findGatesG l).2.2 = SKey s := by
  unfold findGatesG
  dsimp only
  split
  · rfl
  split
  · rfl
  have h := findGatesChain_sk s l
  split
  · rename_i g t heq; rw [heq] at h; exact h
  · rename_i g t heq
    rw [heq] at h
    split
    · rename_i hd; exact (findDefinition_sk t l g hd).trans h
    · exact h

theorem occLoop_sk (lit : Lit) (clslim : Nat) (ws : WVec) : ∀ (p : Nat) (out : Array UInt32) (res : UInt32)
    (s : Solver), SKey (occLoop lit clslim ws p out res s).2.2.2 = SKey s := by
  intro p out res s
  fun_induction occLoop lit clslim ws p out res s
  all_goals first
    | rfl
    | (rename_i ih; exact ih)
    | (rename_i ih; exact ih.trans (eliminateBinary_sk _ _ _))

theorem occurrencesLiteral_sk (s : Solver) (lit : Lit) (u : Bool) :
    SKey (s.occurrencesLiteral lit u).2.2 = SKey s := by
  unfold occurrencesLiteral
  dsimp only
  split
  · rfl
  have h := occLoop_sk lit s.options.eliminateclslim (s.watchesOf lit) 0 #[] 0 s
  generalize occLoop lit s.options.eliminateclslim (s.watchesOf lit) 0 #[] 0 s = R at h ⊢
  obtain ⟨r, p, out, t⟩ := R
  dsimp only at h ⊢
  have h' : SKey (if (out.size != p) = true then t.modifyWatches lit (fun _ => ⟨out ++ (s.watchesOf lit).data.extract p (s.watchesOf lit).size⟩) else t) = SKey s := by
    split
    · exact h
    · exact h
  generalize (if (out.size != p) = true then t.modifyWatches lit (fun _ => ⟨out ++ (s.watchesOf lit).data.extract p (s.watchesOf lit).size⟩) else t) = t2 at h' ⊢
  split
  · exact h'
  · exact h'

theorem genInner_sk (lit : Lit) (cs : Array Lit) (w1s : Array UInt32) (limit : UInt64) (clslim : Nat) :
    ∀ (j : Nat) (s : Solver) (res : Array Lit) (resolved : UInt64),
    SKey (genInner lit cs w1s limit clslim j s res resolved).2.1 = SKey s := by
  intro j s res resolved
  fun_induction genInner lit cs w1s limit clslim j s res resolved
  · rename_i ih; exact ih
  · rename_i ih
    refine ih.trans ?_
    dsimp (config := {zetaDelta := true}) only
    split
    · split
      · rw [sk_stats]
      · rw [eliminateClause_sk, sk_stats]
    · rw [sk_stats]
  · dsimp (config := {zetaDelta := true}) only; rw [sk_stats]
  · dsimp (config := {zetaDelta := true}) only; simp only [SKey]
  · rename_i ih
    refine ih.trans ?_
    dsimp (config := {zetaDelta := true}) only; rw [learnedUnit_skx, sk_stats]
  · dsimp (config := {zetaDelta := true}) only; rw [learnedUnit_skx, sk_stats]
  · dsimp (config := {zetaDelta := true}) only; rw [sk_stats]
  · rename_i ih
    refine ih.trans ?_
    dsimp (config := {zetaDelta := true}) only; rw [sk_stats]
  · rfl

theorem genOuter_sk (lit : Lit) (w0s w1s : Array UInt32) (limit : UInt64) (clslim : Nat) :
    ∀ (i : Nat) (s : Solver) (res : Array Lit) (resolved : UInt64),
    SKey (genOuter lit w0s w1s limit clslim i s res resolved).2.1 = SKey s := by
  intro i s res resolved
  fun_induction genOuter lit w0s w1s limit clslim i s res resolved
  · rename_i ih; exact ih
  · rename_i ih
    refine ih.trans ?_
    dsimp (config := {zetaDelta := true}) only
    split
    · rfl
    · exact eliminateClause_sk _ _ _
  · rename_i x
    have h := sk_of_gen x (genInner_sk _ _ _ _ _ _ _ _ _)
    dsimp (config := {zetaDelta := true}) only at h ⊢
    simp only [SKey] at h ⊢
    exact h
  · rename_i x _ _ _ _ _ ih
    refine ih.trans ?_
    have h := sk_of_gen x (genInner_sk _ _ _ _ _ _ _ _ _)
    dsimp (config := {zetaDelta := true}) only at h ⊢
    simp only [SKey] at h ⊢
    exact h
  · rfl

theorem generateResolventsWith_sk (s : Solver) (res : Array Lit) (rd : UInt64) (lit : Lit) (w0s w1s : Array UInt32)
    (limit : UInt64) : SKey (s.generateResolventsWith res rd lit w0s w1s limit).2.1 = SKey s := by
  unfold generateResolventsWith; exact genOuter_sk _ _ _ _ _ _ _ _ _

theorem resolveAll_sk (s : Solver) (lit : Lit) (gates : Bool) (g : Gates) (a0 a1 : Array UInt32) (limit : UInt64) :
    SKey (s.resolveAll lit gates g a0 a1 limit).2.1 = SKey s := by
  unfold resolveAll
  split
  · have h1 := generateResolventsWith_sk s #[] 0 lit g.g0 a1 limit
    generalize generateResolventsWith s #[] 0 lit g.g0 a1 limit = R1 at h1 ⊢
    obtain ⟨f1, t1, r1, n1⟩ := R1
    dsimp only at h1 ⊢
    split
    · exact h1
    have h2 := generateResolventsWith_sk t1 r1 n1 (NOT lit) g.g1 a0 limit
    generalize generateResolventsWith t1 r1 n1 (NOT lit) g.g1 a0 limit = R2 at h2 ⊢
    obtain ⟨f2, t2, r2, n2⟩ := R2
    dsimp only at h2 ⊢
    split
    · exact h2.trans h1
    split
    · exact (generateResolventsWith_sk _ _ _ _ _ _ _).trans (h2.trans h1)
    · exact h2.trans h1
  · exact generateResolventsWith_sk _ _ _ _ _ _ _

theorem generateResolvents_sk (s : Solver) (idx : UInt32) : SKey (s.generateResolventsG idx).2 = SKey s := by
  unfold generateResolventsG
  dsimp only
  have h1 := occurrencesLiteral_sk s (LIT idx) false
  generalize s.occurrencesLiteral (LIT idx) false = R1 at h1 ⊢
  obtain ⟨pc, u1, t1⟩ := R1
  dsimp only at h1 ⊢
  have h2 := occurrencesLiteral_sk t1 (NOT (LIT idx)) u1
  generalize t1.occurrencesLiteral (NOT (LIT idx)) u1 = R2 at h2 ⊢
  obtain ⟨nc, u2, t2⟩ := R2
  dsimp only at h2 ⊢
  have h12 := h2.trans h1
  generalize (if pc > nc then (NOT (LIT idx), nc, pc) else (LIT idx, pc, nc)) = Q
  obtain ⟨lit, p, n⟩ := Q
  dsimp only
  split
  · exact h12
  split
  · exact h12
  have h3 := findGates_sk t2 lit
  generalize t2.findGatesG lit = R3 at h3 ⊢
  obtain ⟨gates, g, t3⟩ := R3
  dsimp only at h3 ⊢
  split
  · exact h3.trans h12
  generalize t3.getAntecedents lit g = A
  obtain ⟨a0, a1⟩ := A
  dsimp only
  have h4 := resolveAll_sk t3 lit gates g a0 a1
    (p.toUInt64 + n.toUInt64 + UInt64.ofNat t2.bounds.eliminateAdditionalClauses.toNat)
  generalize t3.resolveAll lit gates g a0 a1
    (p.toUInt64 + n.toUInt64 + UInt64.ofNat t2.bounds.eliminateAdditionalClauses.toNat) = R4 at h4 ⊢
  split
  · dsimp only
    split
    · rw [updateVariableScore_sk]; exact h4.trans (h3.trans h12)
    · exact h4.trans (h3.trans h12)
  · exact h4.trans (h3.trans h12)

/-! ### `Eliminate.lean` -/

theorem connectResolventsLoop_sk (res : Array Lit) : ∀ (i : Nat) (sat : Bool) (s : Solver),
    SKey (connectResolventsLoop res i sat s) = SKey s := by
  intro i sat s
  fun_induction connectResolventsLoop res i sat s
  · rename_i ih; refine ih.trans ?_; simp only [SKey]
  · simp only [SKey]
  · rename_i ih; refine ih.trans ?_; dsimp only; rw [sk_clause, learnedUnit_skx]
  · rename_i x _ ih
    refine ih.trans ?_
    rw [sk_clause]
    exact (updateAfterAddingStack_sk _ _).trans (sk_of_eq2 x (newClause_sk _ _ _ _ _))
  · rename_i ih; exact ih
  · rename_i ih; exact ih
  · rename_i ih; refine ih.trans ?_; simp only [SKey]
  · rename_i ih; exact ih
  · rfl

theorem connectResolvents_sk (s : Solver) (res : Array Lit) : SKey (s.connectResolvents res) = SKey s := by
  unfold connectResolvents; exact connectResolventsLoop_sk _ _ _ _

theorem weakenLoop_sk (lit : Lit) (push : Bool) (ws : WVec) : ∀ (p : Nat) (s : Solver),
    SKey (weakenLoop lit push ws p s) = SKey s := by
  intro p s
  fun_induction weakenLoop lit push ws p s
  · rename_i ih
    refine ih.trans ((eliminateBinary_sk _ _ _).trans ?_)
    dsimp (config := {zetaDelta := true}) only
    split
    · exact weakenBinary_sk _ _ _
    · rfl
  · rename_i ih; exact ih
  · rename_i ih
    refine ih.trans ((eliminateClause_sk _ _ _).trans ?_)
    dsimp (config := {zetaDelta := true}) only
    split
    · exact weakenClause_sk _ _ _
    · rfl
  · rfl

theorem weakenClauses_sk (s : Solver) (lit : Lit) : SKey (s.weakenClausesG lit) = SKey s := by
  unfold weakenClausesG
  dsimp only
  rw [flushUnitsWhileConnected_sk, modifyWatches_sk]
  split
  · rw [weakenUnit_sk, weakenLoop_sk, modifyWatches_sk, weakenLoop_sk]
  · rw [weakenLoop_sk, modifyWatches_sk, weakenLoop_sk]

theorem sk_eve (t : Solver) (v : UInt64) :
    SKey { t with limits := { t.limits with eliminateVariablesEliminate := v } } = SKey t := rfl

theorem tryToEliminateAllVariablesAgain_sk (s : Solver) : SKey s.tryToEliminateAllVariablesAgain = SKey s := by
  unfold tryToEliminateAllVariablesAgain
  dsimp only
  rw [sk_eve]
  exact sk_foldl_list (fun s i => s.setVarFlag (UInt32.ofNat i) VarFlags.eliminate true) (fun _ _ => rfl) _ _

theorem setNextEliminationBound_sk (s : Solver) (c : Bool) : SKey (s.setNextEliminationBound c) = SKey s := by
  unfold setNextEliminationBound
  dsimp only
  split
  · rfl
  split
  · simp only [SKey]
  · rw [tryToEliminateAllVariablesAgain_sk, sk_bounds]

theorem eliminateVariable_sk (s : Solver) (idx : UInt32) : SKey (s.eliminateVariableG idx).2 = SKey s := by
  unfold eliminateVariableG
  dsimp only
  split
  · rename_i heq
    exact sk_of_eq2 heq (generateResolvents_sk _ _)
  · rename_i heq
    have h := sk_of_eq2 heq (generateResolvents_sk _ _)
    dsimp only
    rw [markEliminatedVariable_sk, sk_stats]
    split
    · rw [weakenClauses_sk, connectResolvents_sk]; exact h
    · rw [connectResolvents_sk]; exact h

theorem scheduleVariables_sk (s : Solver) : SKey s.scheduleVariables = SKey s := by
  unfold scheduleVariables
  dsimp only
  rw [sk_foldl_list _ (fun t i => by
    split
    · rfl
    split
    · rfl
    · exact updateAfterRemovingVariable_sk _ _), sk_schedule]

theorem elimLoop_sk (limit : UInt64) (c : Bool) (e : Nat) (s : Solver) :
    SKey (elimLoopG limit c e s).2.2 = SKey s := by
  fun_induction elimLoopG limit c e s
  · rfl
  · rfl
  · rename_i ih; exact ih
  · rfl
  · rename_i h1 h2 p idx s1 hce hlim R e hi2
    have hR : s1.eliminateVariableG idx = R := rfl
    have h3 := eliminateVariable_sk s1 idx
    rw [hR] at h3; exact h3
  · rename_i h1 h2 p idx s1 hce hlim R e hi2 t hd ih
    have hR : s1.eliminateVariableG idx = R := rfl
    have h3 := eliminateVariable_sk s1 idx
    rw [hR] at h3
    exact ih.trans ((flushUnitsWhileConnected_sk _).trans h3)
  · rename_i h1 h2 p idx s1 hce hlim R e hi2 t hd
    have hR : s1.eliminateVariableG idx = R := rfl
    have h3 := eliminateVariable_sk s1 idx
    rw [hR] at h3
    exact (sk_notPorted _ _).trans ((flushUnitsWhileConnected_sk _).trans h3)

/-- The solver after `rndPre` keeps `SKey`. -/
def RPS (s : Solver) : Solver ⊕ (Bool × Solver) → Prop
  | .inl t => SKey t = SKey s
  | .inr (_, t) => SKey t = SKey s

theorem sk_propagate (t : Solver) (p : Nat) : SKey { t with propagate := p } = SKey t := rfl

theorem rndPre_sk (fw : Bool) (s : Solver) : RPS s (rndPre fw s) := by
  unfold rndPre
  split
  · dsimp only
    have h1 := forwardSubsumeDuringElimination_sk s
    generalize s.forwardSubsumeDuringEliminationG = R at h1 ⊢
    obtain ⟨complete, s1⟩ := R
    dsimp only at h1 ⊢
    split
    · exact h1
    · split
      · show SKey (flushUnitsWhileConnectedG _) = _
        rw [flushUnitsWhileConnected_sk, sk_propagate, connectIrredundantLargeClauses_sk, flushLargeConnected_sk]
        exact h1
      · show SKey (flushUnitsWhileConnectedG _) = _
        rw [flushUnitsWhileConnected_sk, sk_propagate, connectIrredundantLargeClauses_sk, flushLargeConnected_sk]
        exact h1
  · exact connectIrredundantLargeClauses_sk s

theorem elimRounds_sk (limit : UInt64) (fw : Bool) (rounds : UInt32) : ∀ (round : UInt32) (s : Solver),
    SKey (elimRoundsG limit fw rounds round s) = SKey s := by
  suffices H : ∀ n (round : UInt32), (rounds - (round + 1)).toNat = n → ∀ s : Solver,
      SKey (elimRoundsG limit fw rounds round s) = SKey s from fun round s => H _ round rfl s
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro round hn s
    rw [elimRounds_succ]
    have RP := rndPre_sk fw s
    generalize rndPre fw s = r at RP ⊢
    cases r with
    | inl s1 => exact RP
    | inr q =>
      obtain ⟨c, s1⟩ := q
      unfold rndPost
      dsimp only
      have h2 := scheduleVariables_sk s1
      generalize s1.scheduleVariables = s2 at h2 ⊢
      have h3 := elimLoop_sk limit c 0 s2
      generalize elimLoopG limit c 0 s2 = R at h3 ⊢
      obtain ⟨c2, e2, u⟩ := R
      dsimp only at h3 ⊢
      have h4 : SKey (if !u.inconsistent then u.flushLargeConnected.denseCollect else u) = SKey s := by
        split
        · rw [denseCollect_sk, flushLargeConnected_sk, h3, h2]; exact RP
        · rw [h3, h2]; exact RP
      generalize (if !u.inconsistent then u.flushLargeConnected.denseCollect else u) = d at h4 ⊢
      repeat' split
      all_goals first
        | exact h4
        | (rw [sk_schedule]; exact h4)
        | exact (ih _ (hn ▸ rounds_dec ‹_›) _ rfl _).trans (by rw [sk_schedule]; exact h4)

theorem eliminateVariables_sk (s : Solver) : SKey s.eliminateVariablesG = SKey s := by
  unfold eliminateVariablesG
  generalize s.effortLimit s.stats.eliminate_resolutions s.options.eliminateeffort = limit
  dsimp only
  have h1 := elimRounds_sk limit (s.options.forward != 0) (UInt32.ofNat s.options.eliminaterounds) 0 s
  generalize elimRoundsG limit (s.options.forward != 0) (UInt32.ofNat s.options.eliminaterounds) 0 s = s2 at h1 ⊢
  split
  · rw [sk_schedule]; exact h1
  split
  · rw [setNextEliminationBound_sk, sk_schedule]; exact h1
  · rw [sk_foldl_list (fun s i => s.setVarFlag (UInt32.ofNat i) VarFlags.eliminate false) (fun _ _ => rfl),
      setNextEliminationBound_sk, sk_schedule]; exact h1

theorem initMapAndKitten_sk (s : Solver) : SKey s.initMapAndKitten = SKey s := by
  unfold initMapAndKitten; split <;> rfl

theorem resetMapAndKitten_sk (s : Solver) : SKey s.resetMapAndKitten = SKey s := by
  unfold resetMapAndKitten; dsimp only; split <;> rfl

theorem eliminateCore_sk (s : Solver) : SKey s.eliminateCoreG = SKey s := by
  unfold eliminateCoreG
  have h1 := bpft_sk s
  generalize s.backtrackPropagateAndFlushTrailG = t at h1 ⊢
  dsimp only
  split
  · exact h1
  · rw [resetMapAndKitten_sk, resumeSparseModeElim_sk, eliminateVariables_sk, sk_watching, flushLargeWatches_sk,
      initMapAndKitten_sk]; exact h1

end Solver
end LeanKissat
