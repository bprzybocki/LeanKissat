import LeanKissat.Exec.FrameReduce

/-!
# The scheduling fields along `kissat_congruence` (`SKey` and `LKey` frames)

Congruence closure keeps the scheduling fields of the search loop (`SKey`), `last_irredundant`
and `first_reducible` (`LKey`): it allocates no large clause (only binary clauses are added) and
changes only the delay of congruence closure. The frames hold for every solver: the certificates
are irrelevant.
-/

namespace LeanKissat
namespace Solver

/-- The scheduling fields, `last_irredundant` and `first_reducible`. -/
def CgKey (s : Solver) := (SKey s, LKey s)

theorem CgKey.mk {s t : Solver} (h1 : SKey t = SKey s) (h2 : LKey t = LKey s) : CgKey t = CgKey s := by
  unfold CgKey; rw [h1, h2]

theorem CgKey.sk {s t : Solver} (h : CgKey t = CgKey s) : SKey t = SKey s := congrArg Prod.fst h

theorem CgKey.lk {s t : Solver} (h : CgKey t = CgKey s) : LKey t = LKey s := congrArg Prod.snd h

theorem CgKey.of_strip {s t : Solver} (h : strip t = strip s) : CgKey t = CgKey s := by
  have := congrArg CgKey h; exact this

/-! ### Primitives -/

theorem assign_cgk (s : Solver) (p : Bool) (k : UInt32) (b : Bool) (l : Lit) (r : UInt32) :
    CgKey (s.assign p k b l r) = CgKey s :=
  CgKey.mk (PKey.sk (assign_pk _ _ _ _ _ _)) (assign_lkey _ _ _ _ _ _)

theorem learnedUnit_cgk (s : Solver) (l : Lit) : CgKey (s.learnedUnit l) = CgKey s := assign_cgk _ _ _ _ _ _

theorem probingPropagate_cgk (s : Solver) (ig : Option Ref) (f : Bool) (h : PropPre ig s) :
    CgKey (s.probingPropagate ig f h).1 = CgKey s := by
  rw [probingPropagate_eqG]
  exact CgKey.mk (PKey.sk (probingPropagate_pk s ig f)) (probingPropagate_lkey s ig f)

theorem newBinaryClauseAux_cgk (s : Solver) (o w : Bool) (a b : Lit) :
    CgKey (s.newBinaryClauseAux o w a b) = CgKey s := by
  refine CgKey.mk (PKey.sk (newBinaryClauseAux_pk s o w a b)) ?_
  unfold newBinaryClauseAux
  dsimp only
  have hi : ∀ (t : Solver) (o r b : Bool), LKey (t.incClause o r b) = LKey t := fun _ _ _ _ => rfl
  rw [hi, markAddedLiteral_lkey, markAddedLiteral_lkey]
  split <;> rfl

theorem newBinaryClause_cgk (s : Solver) (a b : Lit) : CgKey (s.newBinaryClause a b) = CgKey s :=
  newBinaryClauseAux_cgk _ _ _ _ _

theorem newUnwatchedBinaryClause_cgk (s : Solver) (a b : Lit) :
    CgKey (s.newUnwatchedBinaryClause a b) = CgKey s :=
  newBinaryClauseAux_cgk _ _ _ _ _

theorem deleteBinary_cgk (s : Solver) (a b : Lit) : CgKey (s.deleteBinary a b) = CgKey s :=
  CgKey.of_strip (strip_deleteBinary s a b)

theorem markClauseAsGarbage_cgk (s : Solver) (c : Ref) : CgKey (s.markClauseAsGarbage c) = CgKey s := by
  refine CgKey.mk (markClauseAsGarbage_sk s c) ?_
  unfold markClauseAsGarbage
  dsimp only
  have hd : ∀ (t : Solver) (r b : Bool), LKey (t.decClause r b) = LKey t := by
    intro t r b; unfold decClause; split
    · rfl
    · split <;> rfl
  show LKey { (decClause _ _ _) with arena := _ } = _
  rw [show ∀ (u : Solver) (A : Arena), LKey { u with arena := A } = LKey u from fun _ _ => rfl, hd]
  split
  · exact CgKey.lk (CgKey.of_strip (strip_markRemovedLiterals s (s.arena.lits c)))
  · rfl

theorem connectClause_cgk (s : Solver) (ref : Ref) : CgKey (s.connectClause ref) = CgKey s := by
  have H := forIn_range_all (β := Solver) (fun _ t => CgKey t = CgKey s) (s.arena.size ref).toNat
    (fun i u => ForInStep.yield (u.connectLiteral (u.arena.lit ref i) ref)) (fun j t _ ht => ⟨_, rfl, ht⟩) s rfl
  unfold connectClause
  exact H

theorem flushLargeWatchesIrredundant_cgk (s : Solver) :
    CgKey s.flushLargeWatchesIrredundant.2 = CgKey s := by
  unfold flushLargeWatchesIrredundant
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun st : U32Vec × ByteArray × Array WVec × Solver => CgKey st.2.2.2 = CgKey s)
    (P := fun r : U32Vec × Solver => CgKey r.2 = CgKey s) ?_ (fun st h => h)
  apply forIn_range_inv (fun st : U32Vec × ByteArray × Array WVec × Solver => CgKey st.2.2.2 = CgKey s) _ _ ?_ _ rfl
  intro l st hst
  refine id_bind_inv (Q := fun _ => True)
    (P := fun r : ForInStep (U32Vec × ByteArray × Array WVec × Solver) => CgKey r.value.2.2.2 = CgKey s)
    trivial ?_
  intro m _
  exact flwLoop_gen (fun t => CgKey t = CgKey s)
    (fun t a b h => (deleteBinary_cgk t a b).trans h) _ _ _ _ _ _ _ _ hst

theorem resumeSparseModeG_lk_cgk (s : Solver) (irr : U32Vec) : LKey (s.resumeSparseModeG irr) = LKey s := by
  unfold resumeSparseModeG
  split
  · rfl
  · dsimp only
    have base : LKey ({ (({ s.flushLargeConnected with watching := true } : Solver).resumeWatchingIrredundantBinaries
        irr).watchLargeClauses with propagate := 0 } : Solver) = LKey s := by
      show LKey (({ s.flushLargeConnected with watching := true } : Solver).resumeWatchingIrredundantBinaries
        irr).watchLargeClauses = LKey s
      have h0 : ∀ u : Solver, LKey u.watchLargeClauses = LKey u := by
        intro u
        unfold watchLargeClauses
        dsimp only [Id.run]
        exact id_bind_inv (Q := fun _ => True) (P := fun r : Solver => LKey r = LKey u)
          trivial (fun _ _ => rfl)
      rw [h0]
      have h1 : LKey s.flushLargeConnected = LKey s := by
        unfold flushLargeConnected
        dsimp only [Id.run]
        exact id_bind_inv (Q := fun _ => True) (P := fun r : Solver => LKey r = LKey s)
          trivial (fun _ _ => rfl)
      have h2 : ∀ u : Solver, LKey (u.resumeWatchingIrredundantBinaries irr) = LKey u := by
        intro u
        unfold resumeWatchingIrredundantBinaries
        dsimp only [Id.run]
        exact id_bind_inv (Q := fun _ => True) (P := fun r : Solver => LKey r = LKey u)
          trivial (fun _ _ => rfl)
      rw [h2]; exact h1
    split
    · exact (probingPropagate_lkey _ _ _).trans base
    · exact (searchPropagate_li _).trans base

theorem resumeSparseMode_cgk (s : Solver) (irr : U32Vec) (h : ResumePre s irr) :
    CgKey (s.resumeSparseMode irr h) = CgKey s := by
  rw [resumeSparseMode_eqG]
  exact CgKey.mk (congrArg Prod.fst (resumeSparseMode_tk s irr)) (resumeSparseModeG_lk_cgk s irr)

theorem learnCongruenceUnit_cgk (s : Solver) (unit : Lit) (h : LearnPre s unit) :
    CgKey (s.learnCongruenceUnit unit h).2 = CgKey s := by
  unfold learnCongruenceUnit
  dsimp only
  split
  · rfl
  split
  · rfl
  rename_i h1 h2
  have e := (probingPropagate_cgk _ none false (h h1 h2)).trans (learnedUnit_cgk s unit)
  generalize (s.learnedUnit unit).probingPropagate none false (h h1 h2) = R at e ⊢
  obtain ⟨u, cf⟩ := R
  dsimp only
  split <;> exact e

theorem cgk_ite {c : Prop} [Decidable c] {a b s : Solver} (ha : CgKey a = CgKey s) (hb : CgKey b = CgKey s) :
    CgKey (if c then a else b) = CgKey s := by
  split
  · exact ha
  · exact hb

theorem cgk_foldl {α : Type} (g : Solver → α → Solver) (hg : ∀ s a, CgKey (g s a) = CgKey s) :
    ∀ (L : List α) (s : Solver), CgKey (L.foldl g s) = CgKey s
  | [], _ => rfl
  | a :: L, s => by rw [List.foldl_cons, cgk_foldl g hg L, hg]

theorem cgk_afoldl {α : Type} (g : Solver → α → Solver) (hg : ∀ s a, CgKey (g s a) = CgKey s)
    (A : Array α) (s : Solver) : CgKey (A.foldl g s) = CgKey s := by
  rw [← Array.foldl_toList]; exact cgk_foldl g hg _ s

theorem cgk_eq {α : Type} {p q : α} (f : α → Solver) {s : Solver} (heq : p = q)
    (h : CgKey (f p) = CgKey s) : CgKey (f q) = CgKey s := heq ▸ h

end Solver

/-! ### Gates (`congruence.c`) -/

namespace Closure
open Solver

theorem indexGate_cgk (c : Closure) (s : Solver) (id : Nat) : CgKey (c.indexGate s id).2 = CgKey s := by
  unfold indexGate
  dsimp only
  split <;> rfl

theorem findGate_cgk (c : Closure) (s : Solver) (tag : Nat) (hash : UInt32) (lits : Array Lit)
    (except : Option Nat) : CgKey (c.findGate s tag hash lits except).2.2 = CgKey s := by
  unfold findGate
  split
  · rfl
  · dsimp only
    split <;> rfl

theorem addBinaryClause_cgk (c : Closure) (s : Solver) (a b : Lit) (h : AbcPre s a b) :
    CgKey (c.addBinaryClause s a b h).2 = CgKey s := by
  unfold addBinaryClause
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · exact learnCongruenceUnit_cgk _ _ _
  split
  · exact newBinaryClause_cgk _ _ _
  · exact newUnwatchedBinaryClause_cgk _ _ _

theorem mergeLiterals_cgk (c : Closure) (s : Solver) (lit other : Lit) (h : MergePre c s lit other) :
    CgKey (c.mergeLiterals s lit other h).2.2 = CgKey s := by
  unfold mergeLiterals
  dsimp only
  split
  · rfl
  split
  · split
    · rfl
    split
    · rfl
    · exact learnCongruenceUnit_cgk _ _ _
  split
  · exact learnCongruenceUnit_cgk _ _ _
  split
  · exact learnedUnit_cgk _ _
  · exact (addBinaryClause_cgk _ _ _ _ _).trans (addBinaryClause_cgk _ _ _ _ _)

theorem newGate_cgk (c : Closure) (s : Solver) (tag : Nat) (hash : UInt32) (lhs : Lit) (rhs : Array Lit) :
    CgKey (c.newGate s tag hash lhs rhs).2.2 = CgKey s := by
  unfold newGate
  dsimp only
  exact indexGate_cgk _ _ _

theorem findAndLits_cgk (c : Closure) (s : Solver) (lits : Array Lit) (except : Option Nat) :
    CgKey (c.findAndLits s lits except).2.2.2.2 = CgKey s := by
  unfold findAndLits
  dsimp only
  split
  · exact findGate_cgk _ _ _ _ _ _
  · exact findGate_cgk _ _ _ _ _ _

theorem findXorLits_cgk (c : Closure) (s : Solver) (lits : Array Lit) (except : Option Nat) :
    CgKey (c.findXorLits s lits except).2.2.2.2 = CgKey s := by
  unfold findXorLits
  dsimp only
  split
  · exact findGate_cgk _ _ _ _ _ _
  · exact findGate_cgk _ _ _ _ _ _

theorem findIteLits_cgk (c : Closure) (s : Solver) (lits : Array Lit) (except : Option Nat) :
    CgKey (c.findIteLits s lits except).2.2.2.2.2 = CgKey s := by
  unfold findIteLits
  dsimp only
  split
  · exact findGate_cgk _ _ _ _ _ _
  · exact findGate_cgk _ _ _ _ _ _

theorem newAndGate_cgk (c : Closure) (s : Solver) (lhs : Lit) (h : NewAndPre c s lhs) :
    CgKey (c.newAndGate s lhs h).2.2 = CgKey s := by
  unfold newAndGate
  dsimp only
  split
  · exact (mergeLiterals_cgk _ _ _ _ _).trans (findAndLits_cgk _ _ _ _)
  · exact (newGate_cgk _ _ _ _ _ _).trans (findAndLits_cgk _ _ _ _)

theorem newXorGate_cgk (c : Closure) (s : Solver) (lhs : Lit) (h : NewXorPre c s lhs) :
    CgKey (c.newXorGate s lhs h).2.2 = CgKey s := by
  unfold newXorGate
  dsimp only
  split
  · exact (mergeLiterals_cgk _ _ _ _ _).trans (findXorLits_cgk _ _ _ _)
  · exact (newGate_cgk _ _ _ _ _ _).trans (findXorLits_cgk _ _ _ _)

theorem newIteGate_cgk (c : Closure) (s : Solver) (lhs cond thenLit elseLit : Lit)
    (h : NewItePre c s lhs cond thenLit elseLit) :
    CgKey (c.newIteGate s lhs cond thenLit elseLit h).2.2 = CgKey s := by
  unfold newIteGate
  dsimp only
  split
  · rfl
  split
  · exact mergeLiterals_cgk _ _ _ _ _
  split
  · exact (mergeLiterals_cgk _ _ _ _ _).trans (findIteLits_cgk _ _ _ _)
  · exact (newGate_cgk _ _ _ _ _ _).trans (findIteLits_cgk _ _ _ _)

theorem reindexGate_cgk (c : Closure) (s : Solver) (id : Nat) (hash : UInt32) :
    CgKey (c.reindexGate s id hash).2 = CgKey s := by
  unfold reindexGate
  exact indexGate_cgk _ _ _

theorem updateUnary_cgk (c : Closure) (s : Solver) (id : Nat) (h : UnaryPre c s id) :
    CgKey (c.updateUnary s id h).2 = CgKey s := by
  unfold updateUnary
  dsimp only
  split
  · exact learnCongruenceUnit_cgk _ _ _
  split
  · exact learnCongruenceUnit_cgk _ _ _
  · exact mergeLiterals_cgk _ _ _ _ _

theorem updateAndGate_cgk (c : Closure) (s : Solver) (id : Nat) (falsifies clashing : Lit)
    (h : UpdateAndPre c s id falsifies clashing) :
    CgKey (c.updateAndGate s id falsifies clashing h).2 = CgKey s := by
  unfold updateAndGate
  dsimp only
  split
  · exact learnCongruenceUnit_cgk _ _ _
  split
  · exact updateUnary_cgk _ _ _ _
  split
  · exact (mergeLiterals_cgk _ _ _ _ _).trans (findAndLits_cgk _ _ _ _)
  · exact (reindexGate_cgk _ _ _ _).trans (findAndLits_cgk _ _ _ _)

theorem simplifyAndGate_cgk (c : Closure) (s : Solver) (id : Nat) (h : SimplifyAndPre c s id) :
    CgKey (c.simplifyAndGate s id h).2 = CgKey s := by
  unfold simplifyAndGate
  dsimp only
  split
  · rfl
  · exact updateAndGate_cgk _ _ _ _ _ _

theorem rewriteAndGate_cgk (c : Closure) (s : Solver) (id : Nat) (dst src : Lit) (h : RewriteAndPre c s id dst src) :
    CgKey (c.rewriteAndGate s id dst src h).2 = CgKey s := by
  unfold rewriteAndGate
  dsimp only
  split
  · rfl
  split
  · rfl
  · exact updateAndGate_cgk _ _ _ _ _ _

theorem updateXorGate_cgk (c : Closure) (s : Solver) (id : Nat) (h : UpdateXorPre c s id) :
    CgKey (c.updateXorGate s id h).2 = CgKey s := by
  unfold updateXorGate
  dsimp only
  split
  · exact learnCongruenceUnit_cgk _ _ _
  split
  · exact updateUnary_cgk _ _ _ _
  split
  · exact (mergeLiterals_cgk _ _ _ _ _).trans (findXorLits_cgk _ _ _ _)
  · exact (reindexGate_cgk _ _ _ _).trans (findXorLits_cgk _ _ _ _)

theorem simplifyXorGate_cgk (c : Closure) (s : Solver) (id : Nat) (h : SimplifyXorPre c s id) :
    CgKey (c.simplifyXorGate s id h).2 = CgKey s := by
  unfold simplifyXorGate
  dsimp only
  split
  · rfl
  · exact updateXorGate_cgk _ _ _ _

theorem rewriteXorGate_cgk (c : Closure) (s : Solver) (id : Nat) (dst src : Lit) (h : RewriteXorPre c s id dst src) :
    CgKey (c.rewriteXorGate s id dst src h).2 = CgKey s := by
  unfold rewriteXorGate
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  · exact updateXorGate_cgk _ _ _ _

theorem simplifyIteGate_cgk (c : Closure) (s : Solver) (id : Nat) (h : SimplifyItePre c s id) :
    CgKey (c.simplifyIteGate s id h).2 = CgKey s := by
  unfold simplifyIteGate
  dsimp only
  split
  · rfl
  split
  · exact mergeLiterals_cgk _ _ _ _ _
  split
  · exact mergeLiterals_cgk _ _ _ _ _
  split
  · exact learnCongruenceUnit_cgk _ _ _
  split
  · exact learnCongruenceUnit_cgk _ _ _
  split
  · exact mergeLiterals_cgk _ _ _ _ _
  split
  · exact mergeLiterals_cgk _ _ _ _ _
  split
  · exact (mergeLiterals_cgk _ _ _ _ _).trans (findAndLits_cgk _ _ _ _)
  · exact (reindexGate_cgk _ _ _ _).trans (findAndLits_cgk _ _ _ _)

theorem aabLoop_cgk (a : Lit) : ∀ (lits : List Lit) (c : Closure) (s : Solver) (h : AabPre a lits s),
    CgKey (aabLoop a lits c s h).2 = CgKey s
  | [], _, _, _ => rfl
  | _ :: xs, _, _, _ => (aabLoop_cgk a xs _ _ _).trans (addBinaryClause_cgk _ _ _ _ _)

theorem addAndBinaries_cgk (c : Closure) (s : Solver) (id : Nat)
    (h : AabPre (NOT c.gates[id]!.lhs) c.gates[id]!.rhs.toList s) :
    CgKey (c.addAndBinaries s id h).2 = CgKey s := aabLoop_cgk _ _ _ _ _

theorem iteShrinkFind_cgk (c : Closure) (s : Solver) (id : Nat) (newTag : Nat) (r0 r1 : Lit) :
    CgKey (c.iteShrinkFind s id newTag r0 r1).2.2.2.2 = CgKey s := by
  unfold iteShrinkFind
  split
  · exact findAndLits_cgk _ _ _ _
  · exact findXorLits_cgk _ _ _ _

theorem rewriteIteShrinkNone_cgk (ri : Closure × Solver) (id : Nat) (dst cond thenLit elseLit : Lit)
    (h : IteShrinkNonePre ri id dst cond thenLit elseLit) :
    CgKey (rewriteIteShrinkNone ri id dst cond thenLit elseLit h).2 = CgKey ri.2 := by
  unfold rewriteIteShrinkNone
  dsimp only
  split
  · exact addAndBinaries_cgk _ _ _ _
  · rfl

theorem rewriteIteShrink_cgk (c : Closure) (s : Solver) (id : Nat) (dst newLhs : Lit) (rhs : Array Lit)
    (newTag : Nat) (cond thenLit elseLit : Lit) (h : IteShrinkPre c s id dst newLhs rhs newTag cond thenLit elseLit) :
    CgKey (c.rewriteIteShrink s id dst newLhs rhs newTag cond thenLit elseLit h).2 = CgKey s := by
  unfold rewriteIteShrink
  dsimp only
  split
  · exact (mergeLiterals_cgk _ _ _ _ _).trans (iteShrinkFind_cgk _ _ _ _ _ _)
  · exact (rewriteIteShrinkNone_cgk _ _ _ _ _ _ _).trans
      ((reindexGate_cgk _ _ _ _).trans (iteShrinkFind_cgk _ _ _ _ _ _))

theorem rewriteIteKeep_cgk (c : Closure) (s : Solver) (id : Nat) (dst lhs : Lit) (rhs : Array Lit)
    (cond thenLit elseLit : Lit) (h : IteKeepPre c s id lhs rhs) :
    CgKey (c.rewriteIteKeep s id dst lhs rhs cond thenLit elseLit h).2 = CgKey s := by
  unfold rewriteIteKeep
  dsimp only
  split
  · exact (mergeLiterals_cgk _ _ _ _ _).trans (findIteLits_cgk _ _ _ _)
  · exact (indexGate_cgk _ _ _).trans (findIteLits_cgk _ _ _ _)

theorem rewriteIteGate_cgk (c : Closure) (s : Solver) (id : Nat) (dst src : Lit) (h : RewriteItePre c s id dst src) :
    CgKey (c.rewriteIteGate s id dst src h).2 = CgKey s := by
  unfold rewriteIteGate
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · exact mergeLiterals_cgk _ _ _ _ _
  split
  · exact rewriteIteShrink_cgk _ _ _ _ _ _ _ _ _ _ _
  · exact rewriteIteKeep_cgk _ _ _ _ _ _ _ _ _ _

theorem simplifyGate_cgk (c : Closure) (s : Solver) (id : Nat) (h : SimplifyGatePre c s id) :
    CgKey (c.simplifyGate s id h).2.2 = CgKey s := by
  unfold simplifyGate
  dsimp only
  split
  · exact simplifyAndGate_cgk _ _ _ _
  split
  · exact simplifyXorGate_cgk _ _ _ _
  · exact simplifyIteGate_cgk _ _ _ _

theorem rewriteGate_cgk (c : Closure) (s : Solver) (id : Nat) (dst src : Lit) (h : RewriteGatePre c s id dst src) :
    CgKey (c.rewriteGate s id dst src h).2.2 = CgKey s := by
  unfold rewriteGate
  dsimp only
  split
  · exact rewriteAndGate_cgk _ _ _ _ _ _
  split
  · exact rewriteXorGate_cgk _ _ _ _ _ _
  · exact rewriteIteGate_cgk _ _ _ _ _ _

end Closure

namespace Solver

theorem cgk_foldl2 {α β : Type} (g : β × Solver → α → β × Solver) (hg : ∀ acc a, CgKey (g acc a).2 = CgKey acc.2) :
    ∀ (L : List α) (acc : β × Solver), CgKey (L.foldl g acc).2 = CgKey acc.2
  | [], _ => rfl
  | a :: L, acc => by rw [List.foldl_cons, cgk_foldl2 g hg L, hg]

theorem cgk_afoldl2 {α β : Type} (g : β × Solver → α → β × Solver) (hg : ∀ acc a, CgKey (g acc a).2 = CgKey acc.2)
    (A : Array α) (acc : β × Solver) : CgKey (A.foldl g acc).2 = CgKey acc.2 := by
  rw [← Array.foldl_toList]; exact cgk_foldl2 g hg _ acc

theorem flushAllConnected_cgk (s : Solver) : CgKey s.flushAllConnected = CgKey s := by
  unfold flushAllConnected
  rfl

theorem enterDenseModeIrr_cgk (s : Solver) : CgKey s.enterDenseModeIrr.2 = CgKey s := by
  unfold enterDenseModeIrr
  exact flushLargeWatchesIrredundant_cgk s

end Solver

/-! ### Gate extraction -/

namespace Closure
open Solver

theorem resetClosure_cgk (s : Solver) : CgKey (resetClosure s) = CgKey s := by
  unfold resetClosure
  split <;> rfl

theorem ebLoop_cgk (bins : Array (Lit × Lit)) (offs : Array (Nat × Nat)) (last : Ref) :
    ∀ (ds : List Ref) (c : Closure) (s : Solver) (n : Nat) (h : EbPre bins offs last ds c s),
      CgKey (ebLoop bins offs last ds c s n h).2.1 = CgKey s
  | [], _, _, _, _ => rfl
  | d :: ds, c, s, n, h => by
    rw [ebLoop]
    split
    · exact ebLoop_cgk bins offs last ds _ _ _ _
    split
    · rfl
    split
    · exact ebLoop_cgk bins offs last ds _ _ _ _
    · split
      · exact (ebLoop_cgk bins offs last ds _ _ _ _).trans (addBinaryClause_cgk _ _ _ _ _)
      · exact ebLoop_cgk bins offs last ds _ _ _ _

theorem dedupLoop_cgk (bins : Array (Lit × Lit)) (added : Nat) : ∀ (p : Nat) (kept : Array (Lit × Lit))
    (prev : Lit × Lit) (s : Solver), CgKey (dedupLoop bins added p kept prev s).2 = CgKey s := by
  intro p kept prev s
  fun_induction dedupLoop bins added p kept prev s
  all_goals first
    | (rename_i ih; exact ih.trans (deleteBinary_cgk _ _ _))
    | (rename_i ih; exact ih)
    | rfl

theorem extractBinaries_cgk (c : Closure) (s : Solver) (h : ExtractBinPre c s) :
    CgKey (c.extractBinaries s h).2 = CgKey s := by
  unfold extractBinaries
  split
  · rfl
  · dsimp only
    exact (dedupLoop_cgk _ _ _ _ _ _).trans (ebLoop_cgk _ _ _ _ _ _ _ _)

theorem initAndGateExtraction_cgk (c : Closure) (s : Solver) :
    CgKey (c.initAndGateExtraction s).2 = CgKey s := by
  unfold initAndGateExtraction
  dsimp only
  refine cgk_afoldl2 _ ?_ _ _
  intro acc a
  rfl

theorem findFirstAndGate_cgk (c : Closure) (s : Solver) (lhs : Lit) (h : FfaPre c s lhs) :
    CgKey (c.findFirstAndGate s lhs h).2.2 = CgKey s := by
  unfold findFirstAndGate
  dsimp only
  split
  · rfl
  · exact newAndGate_cgk _ _ _ _

theorem findRemainingAndGate_cgk (c : Closure) (s : Solver) (lhs : Lit) (h : FraPre c s lhs) :
    CgKey (c.findRemainingAndGate s lhs h).2.2 = CgKey s := by
  unfold findRemainingAndGate
  dsimp only
  split
  · rfl
  split
  · rfl
  · exact newAndGate_cgk _ _ _ _

theorem eaLhsLoop_cgk (lits : Array Lit) (d : Ref) : ∀ (p : Nat) (first : Bool) (c : Closure) (s : Solver)
    (h : LhsPre lits d p first c s), CgKey (eaLhsLoop lits d p first c s h).2 = CgKey s := by
  intro p first c s h
  fun_induction eaLhsLoop lits d p first c s h
  all_goals first
    | (rename_i ih; exact ih.trans (findFirstAndGate_cgk _ _ _ _))
    | (rename_i ih; exact ih.trans (findRemainingAndGate_cgk _ _ _ _))
    | rfl

theorem extractAndGatesWithBaseClause_cgk (c : Closure) (s : Solver) (d : Ref) (h : EabPre c s d) :
    CgKey (c.extractAndGatesWithBaseClause s d h).2 = CgKey s := by
  unfold extractAndGatesWithBaseClause
  dsimp only
  split
  · exact markClauseAsGarbage_cgk _ _
  · rfl
  · split
    · rfl
    split
    · rfl
    · exact eaLhsLoop_cgk _ _ _ _ _ _ _

theorem eagLoop_cgk (last : Ref) : ∀ (ds : List Ref) (c : Closure) (s : Solver) (h : EagPre last ds c s),
    CgKey (eagLoop last ds c s h).2 = CgKey s
  | [], _, _, _ => rfl
  | d :: ds, c, s, h => by
    rw [eagLoop]
    split
    · rfl
    split
    · rfl
    split
    · rfl
    split
    · exact eagLoop_cgk last ds _ _ _
    split
    · exact eagLoop_cgk last ds _ _ _
    · exact (eagLoop_cgk last ds _ _ _).trans (extractAndGatesWithBaseClause_cgk _ _ _ _)

theorem extractAndGates_cgk (c : Closure) (s : Solver) (h : AndPre c s) :
    CgKey (c.extractAndGates s h).2 = CgKey s := by
  unfold extractAndGates
  split
  · rfl
  · exact (flushAllConnected_cgk _).trans ((eagLoop_cgk _ _ _ _ _).trans (initAndGateExtraction_cgk _ _))

theorem xorCount_cgk (last : Ref) (sizeLimit : Nat) : ∀ (ds : List Ref) (s : Solver) (counts : Array Nat)
    (cands : Array Ref), CgKey (xorCount last sizeLimit ds s counts cands).1 = CgKey s
  | [], _, _, _ => rfl
  | d :: ds, s, counts, cands => by
    rw [xorCount]; dsimp only
    split
    · exact xorCount_cgk last sizeLimit ds _ _ _
    split
    · rfl
    split
    · exact xorCount_cgk last sizeLimit ds _ _ _
    split
    · exact (xorCount_cgk last sizeLimit ds _ _ _).trans (markClauseAsGarbage_cgk _ _)
    · exact xorCount_cgk last sizeLimit ds _ _ _
    · split
      · exact xorCount_cgk last sizeLimit ds _ _ _
      · exact xorCount_cgk last sizeLimit ds _ _ _

theorem initXorGateExtraction_cgk (c : Closure) (s : Solver) :
    CgKey (c.initXorGateExtraction s).2.2 = CgKey s := by
  unfold initXorGateExtraction
  dsimp only
  exact (cgk_afoldl _ (fun t d => connectClause_cgk t d) _ _).trans (xorCount_cgk _ _ _ _ _ _)

theorem xorSideLoop_cgk (ws : WVec) (sizeLits : Nat) (marks : ByteArray) : ∀ (p : Nat) (s : Solver),
    CgKey (xorSideLoop ws sizeLits marks p s).2 = CgKey s := by
  intro p s
  fun_induction xorSideLoop ws sizeLits marks p s
  all_goals first
    | (rename_i ih; exact ih.trans (markClauseAsGarbage_cgk _ _))
    | (rename_i ih; exact ih)
    | rfl

theorem findLargeXorSideClause_cgk (c : Closure) (s : Solver) (lits : Array Lit) :
    CgKey (c.findLargeXorSideClause s lits).2 = CgKey s := by
  unfold findLargeXorSideClause
  dsimp only
  exact xorSideLoop_cgk _ _ _ _ _

theorem xbSideLoop_cgk (c : Closure) (negated : Bool) (stop : Nat) : ∀ (k : Nat) (lits : Array Lit)
    (h : 0 < lits.size) (s : Solver), CgKey (xbSideLoop c negated stop k lits h s).2 = CgKey s := by
  intro k lits h s
  fun_induction xbSideLoop c negated stop k lits h s
  case case1 => rename_i x; exact cgk_eq (fun r => r.2) x (findLargeXorSideClause_cgk _ _ _)
  case case2 => rename_i x ih; exact ih.trans (cgk_eq (fun r => r.2) x (findLargeXorSideClause_cgk _ _ _))
  case case3 => rename_i ih; exact ih
  case case4 => rfl

theorem xbGateLoop_cgk (negated : Bool) (lits : Array Lit) : ∀ (i : Nat) (c : Closure) (s : Solver)
    (h : XbgPre negated lits i c s), CgKey (xbGateLoop negated lits i c s h).2 = CgKey s := by
  intro i c s h
  fun_induction xbGateLoop negated lits i c s h
  all_goals first
    | (rename_i ih; exact ih.trans (newXorGate_cgk _ _ _ _))
    | exact newXorGate_cgk _ _ _ _
    | rfl

theorem extractXorGatesWithBaseClause_cgk (c : Closure) (s : Solver) (d : Ref) (h : ExbPre c s d) :
    CgKey (c.extractXorGatesWithBaseClause s d h).2 = CgKey s := by
  unfold extractXorGatesWithBaseClause
  dsimp only
  split
  · exact markClauseAsGarbage_cgk _ _
  · rfl
  · split
    · rfl
    split
    · rfl
    split
    · rename_i heq
      exact cgk_eq (fun r => r.2) heq (xbSideLoop_cgk _ _ _ _ _ _ _)
    · rename_i heq
      exact (xbGateLoop_cgk _ _ _ _ _ _).trans (cgk_eq (fun r => r.2) heq (xbSideLoop_cgk _ _ _ _ _ _ _))

theorem exgLoop_cgk (cands : Array Ref) : ∀ (i : Nat) (c : Closure) (s : Solver) (h : ExgPre cands i c s),
    CgKey (exgLoop cands i c s h).2 = CgKey s := by
  intro i c s h
  fun_induction exgLoop cands i c s h
  all_goals first
    | (rename_i ih; exact ih.trans (extractXorGatesWithBaseClause_cgk _ _ _ _))
    | (rename_i ih; exact ih)
    | rfl

theorem extractXorGates_cgk (c : Closure) (s : Solver) (h : XorPre c s) :
    CgKey (c.extractXorGates s h).2 = CgKey s := by
  unfold extractXorGates
  split
  · rfl
  · exact (flushAllConnected_cgk _).trans ((exgLoop_cgk _ _ _ _ _).trans (initXorGateExtraction_cgk _ _))

theorem iteCount_cgk (last : Ref) : ∀ (ds : List Ref) (s : Solver) (counts : Array Nat)
    (ternary : Array Ref), CgKey (iteCount last ds s counts ternary).1 = CgKey s
  | [], _, _, _ => rfl
  | d :: ds, s, counts, ternary => by
    rw [iteCount]; dsimp only
    split
    · exact iteCount_cgk last ds _ _ _
    split
    · rfl
    split
    · exact iteCount_cgk last ds _ _ _
    split
    · exact (iteCount_cgk last ds _ _ _).trans (markClauseAsGarbage_cgk _ _)
    · exact iteCount_cgk last ds _ _ _
    · split
      · exact iteCount_cgk last ds _ _ _
      · exact iteCount_cgk last ds _ _ _

theorem initIteGateExtraction_cgk (c : Closure) (s : Solver) :
    CgKey (c.initIteGateExtraction s).2 = CgKey s := by
  unfold initIteGateExtraction
  dsimp only
  refine (cgk_afoldl _ ?_ _ _).trans (iteCount_cgk _ _ _ _ _)
  intro t d
  split
  · rfl
  · split
    · rfl
    · exact connectClause_cgk _ _

theorem mcInner_cgk (cond lhs thenLit : Lit) (notCondeq : Array (Lit × Lit)) : ∀ (q2 : Nat) (c : Closure)
    (s : Solver) (h : McInnerPre cond lhs thenLit notCondeq q2 c s),
    CgKey (mcInner cond lhs thenLit notCondeq q2 c s h).2 = CgKey s := by
  intro q2 c s h
  fun_induction mcInner cond lhs thenLit notCondeq q2 c s h
  all_goals first
    | (rename_i ih; exact ih.trans (newIteGate_cgk _ _ _ _ _ _ _))
    | exact newIteGate_cgk _ _ _ _ _ _ _
    | rfl

theorem mergeCondeq_cgk (cond : Lit) (condeq notCondeq : Array (Lit × Lit)) : ∀ (p q : Nat) (c : Closure)
    (s : Solver) (h : McPre cond condeq notCondeq p q c s),
    CgKey (mergeCondeq cond condeq notCondeq p q c s h).2 = CgKey s := by
  intro p q c s h
  fun_induction mergeCondeq cond condeq notCondeq p q c s h
  all_goals first
    | (rename_i ih; exact ih.trans (mcInner_cgk _ _ _ _ _ _ _ _))
    | exact mcInner_cgk _ _ _ _ _ _ _ _
    | rfl

theorem extractIteGatesOfLiteral_cgk (c : Closure) (s : Solver) (lit notLit : Lit) (h : EiglPre c s lit notLit) :
    CgKey (c.extractIteGatesOfLiteral s lit notLit h).2 = CgKey s := by
  unfold extractIteGatesOfLiteral
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · exact mergeCondeq_cgk _ _ _ _ _ _ _ _
  · exact mergeCondeq_cgk _ _ _ _ _ _ _ _

theorem extractIteGatesOfVariable_cgk (c : Closure) (s : Solver) (idx : UInt32) (h : EigvPre c s idx) :
    CgKey (c.extractIteGatesOfVariable s idx h).2 = CgKey s := by
  unfold extractIteGatesOfVariable
  dsimp only
  split
  · split
    · exact extractIteGatesOfLiteral_cgk _ _ _ _ _
    · rfl
  split
  · exact extractIteGatesOfLiteral_cgk _ _ _ _ _
  · rfl

theorem eitLoop_cgk (vars : Nat) : ∀ (idx : Nat) (c : Closure) (s : Solver) (h : EitPre vars idx c s),
    CgKey (eitLoop vars idx c s h).2 = CgKey s := by
  intro idx c s h
  fun_induction eitLoop vars idx c s h
  all_goals first
    | (rename_i ih; exact ih.trans (extractIteGatesOfVariable_cgk _ _ _ _))
    | exact extractIteGatesOfVariable_cgk _ _ _ _
    | (rename_i ih; exact ih)
    | rfl

theorem extractIteGates_cgk (c : Closure) (s : Solver) (h : ItePre c s) :
    CgKey (c.extractIteGates s h).2 = CgKey s := by
  unfold extractIteGates
  split
  · rfl
  · exact (flushAllConnected_cgk _).trans ((eitLoop_cgk _ _ _ _ _).trans (initIteGateExtraction_cgk _ _))

theorem finishExtraction_cgk (c : Closure) (s : Solver) (h : s.ResumePre (ofPairs c.binaries)) :
    CgKey (c.finishExtraction s h).2 = CgKey s := by
  unfold finishExtraction
  exact resumeSparseMode_cgk s _ h

theorem extractGates_cgk (c : Closure) (s : Solver) (h : ExtractPre c s) :
    CgKey (c.extractGates s h).2 = CgKey s := by
  unfold extractGates
  dsimp only
  split
  · split
    · exact (finishExtraction_cgk _ _ _).trans ((extractIteGates_cgk _ _ _).trans ((extractXorGates_cgk _ _ _).trans
        ((extractAndGates_cgk _ _ _).trans ((extractBinaries_cgk _ _ _).trans (enterDenseModeIrr_cgk s)))))
    · exact (finishExtraction_cgk _ _ _).trans ((extractXorGates_cgk _ _ _).trans
        ((extractAndGates_cgk _ _ _).trans ((extractBinaries_cgk _ _ _).trans (enterDenseModeIrr_cgk s))))
  · exact (finishExtraction_cgk _ _ _).trans
      ((extractAndGates_cgk _ _ _).trans ((extractBinaries_cgk _ _ _).trans (enterDenseModeIrr_cgk s)))

/-! ### Propagation of units and equivalences -/

theorem fuSign_cgk (s : Solver) (lit : Lit) (h : FuSignPre s lit) : CgKey (fuSign s lit h).2 = CgKey s := by
  unfold fuSign
  dsimp only
  split
  · exact learnCongruenceUnit_cgk _ _ _
  · rfl

theorem findUnitsLoop_cgk (vars : Nat) : ∀ (idx : Nat) (s : Solver) (h : FuPre vars idx s),
    CgKey (findUnitsLoop vars idx s h) = CgKey s := by
  intro idx s h
  fun_induction findUnitsLoop vars idx s h
  all_goals first
    | (rename_i ih; exact ih.trans ((fuSign_cgk _ _ _).trans (fuSign_cgk _ _ _)))
    | (rename_i ih; exact ih.trans (fuSign_cgk _ _ _))
    | (rename_i ih; exact ih)
    | exact (fuSign_cgk _ _ _).trans (fuSign_cgk _ _ _)
    | exact fuSign_cgk _ _ _
    | rfl

theorem findUnits_cgk (c : Closure) (s : Solver) (h : FindUnitsPre s) : CgKey (c.findUnits s h).2 = CgKey s := by
  unfold findUnits
  exact findUnitsLoop_cgk _ _ _ _

theorem findEquivLoop_cgk (vars idx : Nat) (c : Closure) (s : Solver) (h : FePre vars idx c s) :
    CgKey (findEquivLoop vars idx c s h).2 = CgKey s := by
  have hF := (FePre.eq_1 _ _ _ _).mp h
  rw [findEquivLoop.eq_1]
  by_cases hi : idx < vars
  · rw [dite_eq_left hi]
    by_cases ha : (!s.isActive (UInt32.ofNat idx)) = true
    · rw [dite_eq_left ha]
      exact findEquivLoop_cgk vars (idx + 1) c s _
    · rw [dite_eq_right ha]
      have ha' : s.isActive (UInt32.ofNat idx) = true := by simpa using ha
      dsimp only
      split
      · exact findEquivLoop_cgk vars (idx + 1) c _ _
      · rename_i hm
        split
        · rename_i other he
          split
          · exact mergeLiterals_cgk _ _ _ _ _
          · rename_i hc
            have hd := ((((hF hi).2.2 ha' hm).2 other he).2 (((hF hi).2.2 ha' hm).2 other he).1 hc).1
            exact (findEquivLoop_cgk vars idx _ _ _).trans (mergeLiterals_cgk _ _ _ _ _)
        · exact findEquivLoop_cgk vars (idx + 1) c _ _
  · rw [dite_eq_right hi]
termination_by (vars - idx, c.roots + (if s.isActive (UInt32.ofNat idx) then 1 else 0))
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp only [*, ite_true]; assumption)

theorem findEquivalences_cgk (c : Closure) (s : Solver) (h : FindEquivPre c s) :
    CgKey (c.findEquivalences s h).2 = CgKey s := by
  unfold findEquivalences
  exact findEquivLoop_cgk _ _ _ _ _

theorem sgLoop_cgk (occs : Array Nat) : ∀ (i : Nat) (c : Closure) (s : Solver) (h : SgPre occs i c s),
    CgKey (sgLoop occs i c s h).2.2 = CgKey s := by
  intro i c s h
  fun_induction sgLoop occs i c s h
  all_goals first
    | (rename_i ih; exact ih.trans (simplifyGate_cgk _ _ _ _))
    | (dsimp only; exact simplifyGate_cgk _ _ _ _)
    | rfl

theorem simplifyGates_cgk (c : Closure) (s : Solver) (lit : Lit) (h : SimplifyGatesPre c s lit) :
    CgKey (c.simplifyGates s lit h).2.2 = CgKey s := by
  unfold simplifyGates
  dsimp only
  split
  · exact sgLoop_cgk _ _ _ _ _
  · exact sgLoop_cgk _ _ _ _ _

theorem rgLoop_cgk (occs : Array Nat) (dst src : Lit) : ∀ (i : Nat) (c : Closure) (s : Solver)
    (h : RgPre occs dst src i c s), CgKey (rgLoop occs dst src i c s h).2.2 = CgKey s := by
  intro i c s h
  fun_induction rgLoop occs dst src i c s h
  all_goals first
    | (rename_i ih; exact ih.trans (rewriteGate_cgk _ _ _ _ _ _))
    | (dsimp only; exact rewriteGate_cgk _ _ _ _ _ _)
    | rfl

theorem rewriteGates_cgk (c : Closure) (s : Solver) (dst src : Lit) (h : RewriteGatesPre c s dst src) :
    CgKey (c.rewriteGates s dst src h).2.2 = CgKey s := by
  unfold rewriteGates
  dsimp only
  split
  · exact rgLoop_cgk _ _ _ _ _ _ _
  · exact rgLoop_cgk _ _ _ _ _ _ _

theorem propagateUnit_cgk (c : Closure) (s : Solver) (lit : Lit) (h : PropagateUnitPre c s lit) :
    CgKey (c.propagateUnit s lit h).2.2 = CgKey s := by
  unfold propagateUnit
  dsimp only
  split
  · exact (simplifyGates_cgk _ _ _ _).trans (simplifyGates_cgk _ _ _ _)
  · exact simplifyGates_cgk _ _ _ _

theorem propagateEquivalence_cgk (c : Closure) (s : Solver) (lit : Lit) (h : PropagateEquivPre c s lit) :
    CgKey (c.propagateEquivalence s lit h).2.2 = CgKey s := by
  unfold propagateEquivalence
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · exact (rewriteGates_cgk _ _ _ _ _).trans (rewriteGates_cgk _ _ _ _ _)
  · exact rewriteGates_cgk _ _ _ _ _

theorem propagateUnits_cgk : ∀ (c : Closure) (s : Solver) (h : PropagateUnitsPre c s),
    CgKey (c.propagateUnits s h).2.2 = CgKey s := by
  intro c s h
  fun_induction propagateUnits c s h
  all_goals first
    | (rename_i ih; exact ih.trans (propagateUnit_cgk _ _ _ _))
    | exact propagateUnit_cgk _ _ _ _
    | rfl

theorem propagateLoop_cgk : ∀ (propagated : Nat) (c : Closure) (s : Solver) (h : PropagateLoopPre c s),
    CgKey (propagateLoop propagated c s h).2.2 = CgKey s := by
  intro propagated c s h
  fun_induction propagateLoop propagated c s h
  all_goals first
    | (rename_i ih; exact ih.trans ((propagateEquivalence_cgk _ _ _ _).trans (propagateUnits_cgk _ _ _)))
    | exact (propagateEquivalence_cgk _ _ _ _).trans (propagateUnits_cgk _ _ _)
    | exact propagateUnits_cgk _ _ _
    | rfl

/-! ### Forward subsumption -/

theorem findSubsumingClause_cgk (c : Closure) (s : Solver) (d : Ref) :
    CgKey (c.findSubsumingClause s d).2 = CgKey s := by
  unfold findSubsumingClause
  dsimp only
  split
  · exact markClauseAsGarbage_cgk _ _
  · rfl

theorem fmCands_cgk (c : Closure) (matchable : Array Bool) (last : Ref) :
    ∀ (ds : List Ref) (s : Solver) (cands : Array (Ref × UInt32)), CgKey (fmCands c matchable last ds s cands).1 = CgKey s
  | [], _, _ => rfl
  | d :: ds, s, cands => by
    rw [fmCands]
    dsimp only
    split
    · exact fmCands_cgk c matchable last ds _ _
    split
    · rfl
    split
    · exact (fmCands_cgk c matchable last ds _ _).trans (markClauseAsGarbage_cgk _ _)
    · exact fmCands_cgk c matchable last ds _ _
    · exact fmCands_cgk c matchable last ds _ _

theorem fmLoop_cgk (c : Closure) (cands : Array (Ref × UInt32)) : ∀ (i : Nat) (s : Solver),
    CgKey (fmLoop c cands i s) = CgKey s := by
  intro i s
  fun_induction fmLoop c cands i s
  all_goals first
    | (rename_i ih; exact ih.trans (findSubsumingClause_cgk _ _ _))
    | rfl

theorem fsmBody_cgk (c : Closure) (s : Solver) : CgKey (c.fsmBody s).2 = CgKey s := by
  unfold fsmBody
  dsimp only
  exact (fmLoop_cgk _ _ _ _).trans ((fmCands_cgk _ _ _ _ _ _).trans
    ((enterDenseModeIrr_cgk _).trans (resetClosure_cgk s)))

theorem forwardSubsumeMatchingClauses_cgk (c : Closure) (s : Solver) (h : FsmPre c s) :
    CgKey (c.forwardSubsumeMatchingClauses s h) = CgKey s := by
  unfold forwardSubsumeMatchingClauses
  exact (resumeSparseMode_cgk _ _ _).trans (fsmBody_cgk c s)

end Closure

/-! ### `kissat_congruence` -/

namespace Solver

theorem congFsm_cgk (p : Nat × Closure × Solver) (h : CongFsmPre p) : CgKey (congFsm p h).2 = CgKey p.2.2 := by
  unfold congFsm
  split
  · (try dsimp only); exact Closure.forwardSubsumeMatchingClauses_cgk _ _ _
  · (try dsimp only); exact Closure.resetClosure_cgk _

theorem congProp_cgk (e : Closure × Solver) (h : CongPropPre e) : CgKey (congProp e h).2 = CgKey e.2 := by
  unfold congProp
  split
  · (try dsimp only); exact (congFsm_cgk _ _).trans (Closure.propagateLoop_cgk _ _ _ _)
  · (try dsimp only); exact Closure.resetClosure_cgk _

theorem congEquiv_cgk (u : Closure × Solver) (h : CongEquivPre u) : CgKey (congEquiv u h).2 = CgKey u.2 := by
  unfold congEquiv
  split
  · (try dsimp only); exact (congProp_cgk _ _).trans (Closure.findEquivalences_cgk _ _ _)
  · (try dsimp only); exact Closure.resetClosure_cgk _

theorem congUnits_cgk (x : Closure × Solver) (h : CongUnitsPre x) : CgKey (congUnits x h).2 = CgKey x.2 := by
  unfold congUnits
  split
  · (try dsimp only); exact (congEquiv_cgk _ _).trans (Closure.findUnits_cgk _ _ _)
  · (try dsimp only); exact Closure.resetClosure_cgk _

theorem congruenceRun_cgk (s : Solver) (h : CongRunPre s) : CgKey (s.congruenceRun h).2 = CgKey s := by
  unfold congruenceRun
  exact (congUnits_cgk _ _).trans (Closure.extractGates_cgk _ _ _)

theorem congFinish_cgk (r : Closure × Solver) : CgKey (congFinish r).2 = CgKey r.2 := by
  obtain ⟨c, s⟩ := r
  unfold congFinish
  dsimp only
  generalize UInt32.ofNat (c.resetRepr s) = e
  generalize (if kissatAverage e.toFloat _ < 0.001 then _ else _) = d
  split <;> split <;> rfl

/-- Congruence closure keeps the scheduling fields, `last_irredundant` and `first_reducible`. -/
theorem congruence_cgk (s : Solver) (h : CongPre s) : CgKey (s.congruence h).2 = CgKey s := by
  by_cases h1 : s.inconsistent = true
  · unfold congruence; rw [dite_eq_left h1]
  by_cases h2 : (s.options.congruence == 0) = true
  · unfold congruence; rw [dite_eq_right h1, dite_eq_left h2]
  by_cases h3 : (s.options.congruenceands == 0 && s.options.congruenceites == 0 &&
      s.options.congruencexors == 0) = true
  · unfold congruence; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
  by_cases h4 : (s.options.congruenceonce != 0 && s.stats.closures != 0) = true
  · unfold congruence; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4]
  by_cases h5 : s.terminationFlagged = true
  · unfold congruence
    rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4, dite_eq_left h5]
  by_cases h6 : (s.delays.congruence.count != 0) = true
  · unfold congruence
    rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4, dite_eq_right h5]
    dsimp only
    rw [dite_eq_left h6]
    rfl
  rw [congruence_eq_finish s h h1 h2 h3 h4 h5 h6]
  exact (congFinish_cgk _).trans (congruenceRun_cgk _ _)

/-- Congruence closure keeps the scheduling fields of the search loop. -/
theorem congruence_sk (s : Solver) (h : CongPre s) : SKey (s.congruenceEntry h).2 = SKey s :=
  CgKey.sk (congruence_cgk s h)

/-- Congruence closure keeps `last_irredundant` and `first_reducible`: it adds no large clause. -/
theorem congruence_lk (s : Solver) (h : CongPre s) : LKey (s.congruenceEntry h).2 = LKey s :=
  CgKey.lk (congruence_cgk s h)

theorem congStep_sk (s : Solver) (h : s.notPorted = false → CongPre s) : SKey (congStep s h) = SKey s := by
  unfold congStep congStepB; split
  · rfl
  · exact congruence_sk _ _

theorem congStep_lk (s : Solver) (h : s.notPorted = false → CongPre s) : LKey (congStep s h) = LKey s := by
  unfold congStep congStepB; split
  · rfl
  · exact congruence_lk _ _

end Solver
end LeanKissat
