import LeanKissat.Exec.FrameElim
import LeanKissat.Proofs.CallGEq

/-!
# The scheduling fields along `factor` (`SKey` and `first_reducible`)

Factorization keeps the scheduling fields of the search loop (`SKey`) and `first_reducible`: it
adds irredundant clauses only, and the fresh variables change neither.
-/

namespace LeanKissat
namespace Solver

/-- The scheduling fields and `first_reducible`. -/
def FacKey (s : Solver) := (SKey s, s.firstReducible)

theorem fk_foldl {α : Type} (g : Solver → α → Solver) (hg : ∀ s a, FacKey (g s a) = FacKey s) :
    ∀ (L : List α) (s : Solver), FacKey (L.foldl g s) = FacKey s
  | [], _ => rfl
  | a :: L, s => by rw [List.foldl_cons, fk_foldl g hg L, hg]

theorem fk_afoldl {α : Type} (g : Solver → α → Solver) (hg : ∀ s a, FacKey (g s a) = FacKey s)
    (A : Array α) (s : Solver) : FacKey (A.foldl g s) = FacKey s := by
  rw [← Array.foldl_toList]; exact fk_foldl g hg _ s

theorem fk_downFrom {qs : Array Quotient} (g : Solver → Quotient → Solver)
    (hg : ∀ s p, FacKey (g s p) = FacKey s) : ∀ n s, FacKey (downFrom qs g n s) = FacKey s
  | 0, s => hg _ _
  | n + 1, s => by unfold downFrom; rw [fk_downFrom g hg n, hg]

/-! ### Clauses -/

theorem markAddedLiteral_fk (s : Solver) (l : Lit) : FacKey (s.markAddedLiteral l) = FacKey s := rfl

theorem markRemovedLiteral_fk (s : Solver) (l : Lit) : FacKey (s.markRemovedLiteral l) = FacKey s := by
  unfold markRemovedLiteral; dsimp only; split
  · rfl
  · split <;> rfl

theorem decClause_fk (s : Solver) (r b : Bool) : FacKey (s.decClause r b) = FacKey s := by
  unfold decClause; split
  · rfl
  · split <;> rfl

theorem incClause_fk (s : Solver) (o r b : Bool) : FacKey (s.incClause o r b) = FacKey s := rfl

theorem newBinaryClauseAux_fk (s : Solver) (o w : Bool) (a b : Lit) :
    FacKey (s.newBinaryClauseAux o w a b) = FacKey s := by
  unfold newBinaryClauseAux
  dsimp only
  rw [incClause_fk, markAddedLiteral_fk, markAddedLiteral_fk]
  split <;> rfl

theorem newBinaryClause_fk (s : Solver) (a b : Lit) : FacKey (s.newBinaryClause a b) = FacKey s :=
  newBinaryClauseAux_fk s false true a b

theorem connectClause_fk (s : Solver) (ref : Ref) : FacKey (s.connectClause ref) = FacKey s := by
  have H := forIn_range_all (β := Solver) (fun _ t => FacKey t = FacKey s) (s.arena.size ref).toNat
    (fun i u => ForInStep.yield (u.connectLiteral (u.arena.lit ref i) ref)) (fun j t _ ht => ⟨_, rfl, ht⟩) s rfl
  unfold connectClause
  exact H

theorem markAddedLiterals_fk (s : Solver) (lits : Array Lit) :
    FacKey (s.markAddedLiterals lits) = FacKey s := by
  unfold markAddedLiterals; exact fk_afoldl _ markAddedLiteral_fk _ _

theorem newLargeClause_fk (s : Solver) (o : Bool) (g : UInt32) (lits : U32Vec) :
    FacKey (s.newLargeClause o false g lits).2 = FacKey s := by
  unfold newLargeClause
  dsimp only
  generalize s.arena.allocate false g lits = A
  obtain ⟨res, b⟩ := A
  cases res with
  | none => rfl
  | some res =>
    dsimp only
    have h1 : FacKey (if ({ s with arena := b } : Solver).watching then
        ({ s with arena := b } : Solver).watchReference (lits.get! 0) (lits.get! 1) res
        else ({ s with arena := b } : Solver).connectClause res) = FacKey s := by
      split
      · rfl
      · exact connectClause_fk _ _
    generalize (if ({ s with arena := b } : Solver).watching then
        ({ s with arena := b } : Solver).watchReference (lits.get! 0) (lits.get! 1) res
        else ({ s with arena := b } : Solver).connectClause res) = t at h1
    show FacKey (({ t.markAddedLiterals lits.toArray with lastIrredundant := res } : Solver).incClause o false false) =
      FacKey s
    rw [incClause_fk]
    exact (markAddedLiterals_fk _ _).trans h1

theorem newIrredundantClause_fk (s : Solver) : FacKey s.newIrredundantClause.2 = FacKey s := by
  unfold newIrredundantClause newClause
  split
  · exact newBinaryClauseAux_fk _ _ _ _ _
  · exact newLargeClause_fk _ _ _ _

theorem markClauseAsGarbage_fk (s : Solver) (r : Ref) : FacKey (s.markClauseAsGarbage r) = FacKey s := by
  unfold markClauseAsGarbage
  dsimp only
  have h1 : FacKey (if (!s.arena.redundant r) = true then s.markRemovedLiterals (s.arena.lits r) else s) =
      FacKey s := by
    split
    · unfold markRemovedLiterals; exact fk_afoldl _ markRemovedLiteral_fk _ _
    · rfl
  generalize (if (!s.arena.redundant r) = true then s.markRemovedLiterals (s.arena.lits r) else s) = t at h1 ⊢
  rw [show ∀ (u : Solver) (A : Arena), FacKey ({ u with arena := A } : Solver) = FacKey u from fun _ _ => rfl,
    decClause_fk]
  exact h1

theorem deleteBinary_fk (s : Solver) (a b : Lit) : FacKey (s.deleteBinary a b) = FacKey s := by
  unfold deleteBinary; dsimp only
  rw [decClause_fk, markRemovedLiteral_fk, markRemovedLiteral_fk]

theorem eagerlyRemoveWatch_fk (s : Solver) (l : Lit) (n : UInt32) (h : n ∈ (s.watchesOf l).data.toList) :
    FacKey (s.eagerlyRemoveWatch l n h) = FacKey s := rfl

theorem removeLargeLoop_fk (c : Ref) (watch : UInt32) (i : Nat) (s : Solver) (h : RemovePre c watch i s) :
    FacKey (removeLargeLoop c watch i s h) = FacKey s := by
  fun_induction removeLargeLoop c watch i s h with
  | case1 i s h hi ih => exact ih
  | case2 => rfl

theorem deleteUnfactoredClause_fk (factor : Lit) (s : Solver) (w : UInt32) (h : DelPre factor s w) :
    FacKey (deleteUnfactoredClause factor s w h) = FacKey s := by
  unfold deleteUnfactoredClause
  split
  · dsimp only; rw [deleteBinary_fk, eagerlyRemoveWatch_fk, eagerlyRemoveWatch_fk]
  · rw [markClauseAsGarbage_fk, removeLargeLoop_fk]

theorem deleteLoop_fk (qs : Array Quotient) (p i : Nat) (s : Solver) (h : DelOK qs s p i) :
    FacKey (deleteLoop qs p i s h) = FacKey s := by
  induction i, s, h using deleteLoop.induct qs p with
  | case1 i s h hi ih => rw [deleteLoop, dite_eq_left hi, ih, deleteUnfactoredClause_fk]
  | case2 i s h hi => rw [deleteLoop, dite_eq_right hi]

theorem deleteDown_fk (qs : Array Quotient) : ∀ p s (h : DelOK qs s p 0),
    FacKey (deleteDown qs p s h) = FacKey s
  | 0, s, h => deleteLoop_fk qs 0 0 s h
  | p + 1, s, h => by
    unfold deleteDown; exact (deleteDown_fk qs p _ _).trans (deleteLoop_fk qs (p + 1) 0 s h)

theorem addFactoredQuotientClause_fk (factor nf : Lit) (s : Solver) (w : UInt32) :
    FacKey (addFactoredQuotientClause factor nf s w) = FacKey s := by
  unfold addFactoredQuotientClause
  split
  · exact newBinaryClause_fk _ _ _
  · dsimp only
    have h := newIrredundantClause_fk
      ({ s with clause := quotientLits s.arena (watchRef w) factor 0 (s.clause.push nf) } : Solver)
    generalize ({ s with clause := quotientLits s.arena (watchRef w) factor 0 (s.clause.push nf) } : Solver).newIrredundantClause = R at h ⊢
    obtain ⟨r, t⟩ := R
    exact h

theorem addFactoredQuotient_fk (s : Solver) (q : Quotient) (nf : Lit) :
    FacKey (s.addFactoredQuotient q nf) = FacKey s :=
  fk_afoldl _ (addFactoredQuotientClause_fk q.factor nf) _ _

theorem addClauses_fk (s : Solver) (qs : Array Quotient) (q : Nat) (fresh : Lit) :
    FacKey (s.addClauses qs q fresh) = FacKey s := by
  unfold addClauses
  dsimp only
  rw [addFactoredQuotient_fk]
  exact fk_downFrom _ (fun s p => newBinaryClause_fk _ _ _) _ _

/-! ### The fresh variable -/

theorem increaseSize_fk (s : Solver) (n : UInt32) : FacKey (s.increaseSize n) = FacKey s := by
  unfold increaseSize; dsimp only; split <;> rfl

theorem enlargeVariables_fk (s : Solver) (n : UInt32) : FacKey (s.enlargeVariables n) = FacKey s := by
  unfold enlargeVariables
  split
  · rfl
  · dsimp only
    split
    · exact increaseSize_fk _ _
    · rfl

theorem adjustExports_fk (s : Solver) (e : Nat) (x : Bool) : FacKey (s.adjustExports e x) = FacKey s := by
  have h := enlargeVariables_fk s (s.vars + 1)
  unfold adjustExports; dsimp only
  generalize s.enlargeVariables (s.vars + 1) = t at h
  split <;> exact h

theorem importLiteralAux_fk (s : Solver) (e : Int) (x : Bool) :
    FacKey (s.importLiteralAux e x).2 = FacKey s := by
  unfold importLiteralAux
  dsimp only
  have h1 : FacKey (s.adjustImports e.natAbs) = FacKey s := by unfold adjustImports; split <;> rfl
  generalize s.adjustImports e.natAbs = t at h1 ⊢
  split
  · exact h1
  · dsimp only
    have h2 : FacKey (if t.importBitsAt e.natAbs &&& ImportBits.imported == 0 then t.adjustExports e.natAbs x
        else t) = FacKey s := by
      split
      · rw [adjustExports_fk]; exact h1
      · exact h1
    generalize (if t.importBitsAt e.natAbs &&& ImportBits.imported == 0 then t.adjustExports e.natAbs x
      else t) = u at h2 ⊢
    exact h2

theorem activateCore_fk (s : Solver) (idx : UInt32) (h : Queue.EnqueuePre (s.queue.detach idx) idx) :
    FacKey (s.activateCore idx h) = FacKey s := rfl

theorem activateLiteral_fk (s : Solver) (lit : Lit) (h : ActPre s) (hl : (IDX lit).toNat < s.vars.toNat) :
    FacKey (s.activateLiteral lit h hl) = FacKey s := by
  unfold activateLiteral
  dsimp only
  split
  · rfl
  · rw [markAddedLiteral_fk, markRemovedLiteral_fk, activateCore_fk]

theorem freshLiteral_fk (s : Solver) (h : FreshPre s) : FacKey (s.freshLiteral h).2 = FacKey s := by
  unfold freshLiteral
  dsimp only
  split
  · rfl
  · rw [activateLiteral_fk, importLiteralAux_fk]

/-! ### The rounds and the scheduling loop -/

theorem applyFactoring_fk (s : Solver) (f : Factoring) (sched : Heap) (q : Nat) (h : FreshPre s)
    (ha : 0 < f.allocated) (hd : ApplyPre s f q) : FacKey (s.applyFactoring f sched q h ha hd).2.1 = FacKey s := by
  have hf := freshLiteral_fk s h
  unfold applyFactoring
  split
  rename_i fresh s1 hr
  rw [hr] at hf
  dsimp only at hf ⊢
  split
  · exact hf
  · rw [deleteDown_fk, addClauses_fk]; exact hf

theorem clearFactorBit_fk (s : Solver) (first : Lit) : FacKey (s.clearFactorBit first) = FacKey s := rfl

theorem quotients_fk (s : Solver) (f : Factoring) (first : Lit) (h : FacRoundPre s f) :
    FacKey (s.quotients f first h).2.1 = FacKey s := by
  unfold quotients
  dsimp only
  split <;> rfl

theorem noneRound_fk (s : Solver) (f : Factoring) : FacKey (noneRound s f).1 = FacKey s := rfl

theorem applyRound_fk (s : Solver) (f : Factoring) (sched : Heap) (q : Nat) (h : FreshPre s)
    (ha : 0 < f.allocated) (hd : ApplyPre s f q) : FacKey (applyRound s f sched q h ha hd).2.1 = FacKey s :=
  applyFactoring_fk s f sched q h ha hd

theorem runLoop_fk (s : Solver) (sched : Heap) (f : Factoring) (hJ : LoopOK s sched f) :
    FacKey (runLoop s sched f hJ).1 = FacKey s :=
  runLoop_rec (fun t _ _ => FacKey t = FacKey s) (fun _ _ _ _ _ h => h)
    (fun t _ _ first _ h => (clearFactorBit_fk t first).trans h)
    (fun t _ _ hm first _ _ _ h => (noneRound_fk _ _).trans ((quotients_fk t _ first hm).trans h))
    (fun t _ _ hm first q hf ha hd _ _ _ h =>
      (applyRound_fk _ _ _ q hf ha hd).trans ((quotients_fk t _ first hm).trans h))
    s sched f hJ rfl

/-! ### Dense mode -/

theorem connectCands_fk (last : Ref) (sizeLimit : Nat) (bc lc : Array Nat) :
    ∀ (L : List Ref) (s : Solver), FacKey (connectCands last sizeLimit bc lc L s) = FacKey s
  | [], _ => rfl
  | c :: cs, s => by
    unfold connectCands
    split
    · exact connectCands_fk last sizeLimit bc lc cs s
    · rfl
    · split
      · rw [connectCands_fk]; exact connectClause_fk _ _
      · exact connectCands_fk last sizeLimit bc lc cs s

theorem connectClausesToFactor_fk (s : Solver) : FacKey s.connectClausesToFactor = FacKey s := by
  unfold connectClausesToFactor
  dsimp only
  split
  · rfl
  · exact connectCands_fk _ _ _ _ _ _

theorem flvLoop_fk (lit : Lit) (ws : WVec) : ∀ (p : Nat) (out : Array UInt32) (s : Solver) (marks : ByteArray),
    FacKey (flvLoop lit ws p out s marks).2.1 = FacKey s := by
  intro p out s marks
  fun_induction flvLoop lit ws p out s marks
  all_goals first
    | rfl
    | (rename_i ih; exact ih)
    | (rename_i ih; exact ih.trans (by split <;> first | rfl | exact deleteBinary_fk _ _ _))

theorem flushLargeWatchList_fk (lit : Lit) (ws : WVec) (s : Solver) (marks : ByteArray) :
    FacKey (flushLargeWatchList lit ws s marks).2.1 = FacKey s := by
  have h := flvLoop_fk lit ws 0 #[] s marks
  unfold flushLargeWatchList
  generalize flvLoop lit ws 0 #[] s marks = R at h ⊢
  obtain ⟨out, u, m⟩ := R
  exact h

theorem flushLargeWatches_fk (s : Solver) : FacKey s.flushLargeWatches = FacKey s := by
  unfold flushLargeWatches
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun st : Array WVec × ByteArray × Solver => FacKey st.2.2 = FacKey s)
    (P := fun r : Solver => FacKey r = FacKey s) ?_ (fun st h => h)
  apply forIn_range_inv (fun st : Array WVec × ByteArray × Solver => FacKey st.2.2 = FacKey s) _ _ ?_ _ rfl
  intro l st hst
  exact (flushLargeWatchList_fk _ _ _ _).trans hst

theorem factorStart_fk (s : Solver) : FacKey s.factorStart = FacKey s := by
  unfold factorStart
  dsimp only
  rw [connectClausesToFactor_fk]
  exact flushLargeWatches_fk _

theorem adjustFresh_fk (s : Solver) (fresh : Array Lit) (h : AdjustPre s fresh) :
    FacKey (s.adjustFresh fresh h) = FacKey s := rfl

theorem resumeSparseMode_fk (s : Solver) (irr : U32Vec) (h : ResumePre s irr) :
    FacKey (s.resumeSparseMode irr h) = FacKey s := by
  rw [resumeSparseMode_eqG]
  have hs : SKey (s.resumeSparseModeG irr) = SKey s := congrArg Prod.fst (resumeSparseMode_tk s irr)
  unfold FacKey
  rw [hs]
  congr 1
  unfold resumeSparseModeG
  split
  · rfl
  · dsimp only
    have base : ({ (({ s.flushLargeConnected with watching := true } : Solver).resumeWatchingIrredundantBinaries
        irr).watchLargeClauses with propagate := 0 } : Solver).firstReducible = s.firstReducible := by
      show (({ s.flushLargeConnected with watching := true } : Solver).resumeWatchingIrredundantBinaries
        irr).watchLargeClauses.firstReducible = s.firstReducible
      have h0 : ∀ u : Solver, u.watchLargeClauses.firstReducible = u.firstReducible := by
        intro u
        unfold watchLargeClauses
        dsimp only [Id.run]
        exact id_bind_inv (Q := fun _ => True) (P := fun r : Solver => r.firstReducible = u.firstReducible)
          trivial (fun _ _ => rfl)
      rw [h0]
      have h1 : s.flushLargeConnected.firstReducible = s.firstReducible := by
        unfold flushLargeConnected
        dsimp only [Id.run]
        exact id_bind_inv (Q := fun _ => True) (P := fun r : Solver => r.firstReducible = s.firstReducible)
          trivial (fun _ _ => rfl)
      have h2 : ∀ u : Solver, (u.resumeWatchingIrredundantBinaries irr).firstReducible = u.firstReducible := by
        intro u
        unfold resumeWatchingIrredundantBinaries
        dsimp only [Id.run]
        exact id_bind_inv (Q := fun _ => True) (P := fun r : Solver => r.firstReducible = u.firstReducible)
          trivial (fun _ _ => rfl)
      rw [h2]; exact h1
    split
    · exact (LKey.fr (probingPropagate_lkey _ _ _)).trans base
    · exact (LKey.fr (searchPropagate_li _)).trans base

theorem runFactorization_fk (s : Solver) (limit : UInt64) (h : RunOK s) :
    FacKey (s.runFactorization limit h).2 = FacKey s := by
  unfold runFactorization
  dsimp only
  rw [resumeSparseMode_fk, adjustFresh_fk]
  exact runLoop_fk _ _ _ _

/-- Factorization keeps the scheduling fields and `first_reducible`. -/
theorem factor_fk (s : Solver) (h : FactorPre s) : FacKey (s.factor h) = FacKey s := by
  unfold factor
  split
  · rfl
  split
  · rfl
  split
  · rfl
  rename_i hi hf hm
  dsimp only
  have h1 := runFactorization_fk s.factorStart (INC! s factorizations).factorLimit
    (h (by simpa using hi) (by simpa using hf) (by simpa using hm))
  rw [factorStart_fk] at h1
  obtain ⟨R, hR⟩ : ∃ R, s.factorStart.runFactorization (INC! s factorizations).factorLimit
      (h (by simpa using hi) (by simpa using hf) (by simpa using hm)) = R := ⟨_, rfl⟩
  rw [hR] at h1 ⊢
  obtain ⟨c, t⟩ := R
  dsimp only at h1 ⊢
  split <;> split <;> exact h1

theorem factor_sk (s : Solver) (h : FactorPre s) : SKey (s.factor h) = SKey s :=
  congrArg Prod.fst (factor_fk s h)

theorem factor_fr (s : Solver) (h : FactorPre s) : (s.factor h).firstReducible = s.firstReducible :=
  congrArg Prod.snd (factor_fk s h)

end Solver
end LeanKissat
