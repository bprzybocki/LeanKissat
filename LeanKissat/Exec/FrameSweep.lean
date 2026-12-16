import LeanKissat.Exec.FrameFastel

/-!
# The scheduling fields along `sweep` (`SKey` and `first_reducible`)

Sweeping keeps the scheduling fields of the search loop (`SKey`), `last_irredundant` and
`first_reducible` (`LKey`): it allocates no large clause, and changes only the delay of sweeping.
-/

namespace LeanKissat
namespace Solver

open Sweep

/-- The scheduling fields, `last_irredundant` and `first_reducible`. -/
def SwKey (s : Solver) := (SKey s, LKey s)

theorem SwKey.mk {s t : Solver} (h1 : SKey t = SKey s) (h2 : LKey t = LKey s) : SwKey t = SwKey s := by
  unfold SwKey; rw [h1, h2]

theorem SwKey.sk {s t : Solver} (h : SwKey t = SwKey s) : SKey t = SKey s := congrArg Prod.fst h

theorem SwKey.lk {s t : Solver} (h : SwKey t = SwKey s) : LKey t = LKey s := congrArg Prod.snd h

theorem swk_foldl {α : Type} (g : Solver → α → Solver) (hg : ∀ s a, SwKey (g s a) = SwKey s) :
    ∀ (L : List α) (s : Solver), SwKey (L.foldl g s) = SwKey s
  | [], _ => rfl
  | a :: L, s => by rw [List.foldl_cons, swk_foldl g hg L, hg]

theorem swk_afoldl {α : Type} (g : Solver → α → Solver) (hg : ∀ s a, SwKey (g s a) = SwKey s)
    (A : Array α) (s : Solver) : SwKey (A.foldl g s) = SwKey s := by
  rw [← Array.foldl_toList]; exact swk_foldl g hg _ s

theorem swk_stats (t : Solver) (st : Counters) : SwKey { t with stats := st } = SwKey t := rfl
theorem swk_arena (t : Solver) (A : Arena) : SwKey { t with arena := A } = SwKey t := rfl
theorem swk_setVarFlag (t : Solver) (i b : UInt32) (on : Bool) : SwKey (t.setVarFlag i b on) = SwKey t := rfl
theorem swk_modifyWatches (t : Solver) (l : Lit) (f : WVec → WVec) :
    SwKey (t.modifyWatches l f) = SwKey t := rfl

theorem swk_sched (t : Solver) (A : Array UInt32) : SwKey { t with sweepSchedule := A } = SwKey t := rfl
theorem swk_incomplete (t : Solver) (b : Bool) : SwKey { t with sweepIncomplete := b } = SwKey t := rfl
theorem swk_propagate (t : Solver) (p : Nat) : SwKey { t with propagate := p } = SwKey t := rfl
theorem swk_np (t : Solver) (b : Bool) : SwKey { t with notPorted := b } = SwKey t := rfl
theorem incSweep_swk (t : Solver) : SwKey t.incSweep = SwKey t := rfl
theorem incSweepCompleted_swk (t : Solver) : SwKey t.incSweepCompleted = SwKey t := rfl
theorem incSweepEquivalences_swk (t : Solver) : SwKey t.incSweepEquivalences = SwKey t := rfl

theorem swk_ite {c : Prop} [Decidable c] {a b s : Solver} (ha : SwKey a = SwKey s) (hb : SwKey b = SwKey s) :
    SwKey (if c then a else b) = SwKey s := by
  split
  · exact ha
  · exact hb

theorem lkey_of_strip {s t : Solver} (h : strip t = strip s) : LKey t = LKey s := by
  have := congrArg LKey h; exact this

/-! ### Clauses and assignments -/

theorem assign_swk (s : Solver) (p : Bool) (k : UInt32) (b : Bool) (l : Lit) (r : UInt32) :
    SwKey (s.assign p k b l r) = SwKey s :=
  SwKey.mk (assign_sk _ _ _ _ _ _) (assign_lkey _ _ _ _ _ _)

theorem assignUnit_swk (s : Solver) (l : Lit) : SwKey (s.assignUnit l) = SwKey s := assign_swk _ _ _ _ _ _

theorem fastBinaryAssign_swk (s : Solver) (p : Bool) (k : UInt32) (l o : Lit) :
    SwKey (s.fastBinaryAssign p k l o) = SwKey s := by
  unfold fastBinaryAssign; split <;> exact assign_swk _ _ _ _ _ _

theorem assignReference_swk (s : Solver) (l : Lit) (r : Ref) : SwKey (s.assignReference l r) = SwKey s := by
  unfold assignReference; exact assign_swk _ _ _ _ _ _

theorem markClauseAsGarbage_swk (s : Solver) (c : Ref) : SwKey (s.markClauseAsGarbage c) = SwKey s := by
  refine SwKey.mk (congrArg Prod.fst (markClauseAsGarbage_fk s c)) ?_
  unfold markClauseAsGarbage
  dsimp only
  have hd : ∀ (t : Solver) (r b : Bool), LKey (t.decClause r b) = LKey t := by
    intro t r b; unfold decClause; split
    · rfl
    · split <;> rfl
  show LKey { (decClause _ _ _) with arena := _ } = _
  rw [show ∀ (u : Solver) (A : Arena), LKey { u with arena := A } = LKey u from fun _ _ => rfl, hd]
  split
  · exact lkey_of_strip (strip_markRemovedLiterals s (s.arena.lits c))
  · rfl

theorem newBinaryClause_swk (s : Solver) (a b : Lit) : SwKey (s.newBinaryClause a b) = SwKey s := by
  refine SwKey.mk (congrArg Prod.fst (newBinaryClause_fk s a b)) ?_
  unfold newBinaryClause newBinaryClauseAux
  dsimp only
  have hi : ∀ (t : Solver) (o r b : Bool), LKey (t.incClause o r b) = LKey t := fun _ _ _ _ => rfl
  rw [hi, markAddedLiteral_lkey, markAddedLiteral_lkey]
  split <;> rfl

theorem markAddedLiterals_swk (s : Solver) (lits : Array Lit) :
    SwKey (s.markAddedLiterals lits) = SwKey s :=
  SwKey.mk (congrArg Prod.fst (markAddedLiterals_fk s lits)) (lkey_of_strip (strip_markAddedLiterals s lits))

theorem deleteBinary_swk (s : Solver) (a b : Lit) : SwKey (s.deleteBinary a b) = SwKey s :=
  SwKey.mk (congrArg Prod.fst (deleteBinary_fk s a b)) (lkey_of_strip (strip_deleteBinary s a b))

theorem promoteClause_swk (s : Solver) (r : Ref) (g : UInt32) : SwKey (s.promoteClause r g) = SwKey s := by
  unfold promoteClause; split <;> rfl

theorem connectClause_swk (s : Solver) (ref : Ref) : SwKey (s.connectClause ref) = SwKey s := by
  have H := forIn_range_all (β := Solver) (fun _ t => SwKey t = SwKey s) (s.arena.size ref).toNat
    (fun i u => ForInStep.yield (u.connectLiteral (u.arena.lit ref i) ref)) (fun j t _ ht => ⟨_, rfl, ht⟩) s rfl
  unfold connectClause
  exact H

/-! ### Dense mode and propagation -/

theorem connectIrrLoop_swk (last : Ref) : ∀ (cs : List Ref) (s : Solver),
    SwKey (connectIrrLoop last cs s) = SwKey s := by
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
    · exact (ih _).trans (markClauseAsGarbage_swk t c)
    · exact (ih _).trans (connectClause_swk t c)

theorem flvLoop_swk (lit : Lit) (ws : WVec) : ∀ (p : Nat) (out : Array UInt32) (s : Solver) (marks : ByteArray),
    SwKey (flvLoop lit ws p out s marks).2.1 = SwKey s := by
  intro p out s marks
  fun_induction flvLoop lit ws p out s marks
  all_goals first
    | rfl
    | (rename_i ih; exact ih)
    | (rename_i ih; exact ih.trans (by split <;> first | rfl | exact deleteBinary_swk _ _ _))

theorem flushLargeWatchList_swk (lit : Lit) (ws : WVec) (s : Solver) (marks : ByteArray) :
    SwKey (flushLargeWatchList lit ws s marks).2.1 = SwKey s := by
  have h := flvLoop_swk lit ws 0 #[] s marks
  unfold flushLargeWatchList
  generalize flvLoop lit ws 0 #[] s marks = R at h ⊢
  obtain ⟨out, u, m⟩ := R
  exact h

theorem flushLargeWatches_swk (s : Solver) : SwKey s.flushLargeWatches = SwKey s := by
  unfold flushLargeWatches
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun st : Array WVec × ByteArray × Solver => SwKey st.2.2 = SwKey s)
    (P := fun r : Solver => SwKey r = SwKey s) ?_ (fun st h => h)
  apply forIn_range_inv (fun st : Array WVec × ByteArray × Solver => SwKey st.2.2 = SwKey s) _ _ ?_ _ rfl
  intro l st hst
  exact (flushLargeWatchList_swk _ _ _ _).trans hst

theorem sweepStart_swk (s : Solver) : SwKey s.sweepStart = SwKey s := by
  unfold sweepStart connectIrredundantLargeClauses
  rw [connectIrrLoop_swk]
  exact flushLargeWatches_swk s

theorem denseWatchLoop_swk (n : Lit) (ws : WVec) : ∀ (i : Nat) (s : Solver),
    SwKey (denseWatchLoop n ws i s).2 = SwKey s := by
  intro i s
  fun_induction denseWatchLoop n ws i s
  all_goals first
    | rfl
    | (rename_i ih; exact ih)
    | (rename_i ih; exact ih.trans (fastBinaryAssign_swk _ _ _ _ _))
    | (rename_i ih; exact ih.trans (markClauseAsGarbage_swk _ _))
    | (rename_i ih; exact ih.trans (assignReference_swk _ _ _))

theorem densePropagateLiteral_swk (s : Solver) (l : Lit) :
    SwKey (s.densePropagateLiteral l).2 = SwKey s := by
  unfold densePropagateLiteral; exact denseWatchLoop_swk _ _ _ _

theorem densePropagateLoop_swk (bound : Nat) : ∀ (s : Solver) (i : Nat),
    SwKey (densePropagateLoopG bound s i).2.1 = SwKey s := by
  intro s i
  fun_induction densePropagateLoopG bound s i
  · rename_i t _ _ lit res t' he _
    have := densePropagateLiteral_swk t lit
    rw [he] at this; exact this
  · rename_i t _ _ lit res t' he _ ih
    rw [ih]
    have := densePropagateLiteral_swk t lit
    rw [he] at this; exact this
  · rfl

theorem densePropagateG_swk (s : Solver) : SwKey s.densePropagateG.2 = SwKey s := by
  unfold densePropagateG
  dsimp only
  have := densePropagateLoop_swk s.vars.toNat s s.propagate
  generalize densePropagateLoopG s.vars.toNat s s.propagate = r at this ⊢
  obtain ⟨res, t1, i⟩ := r
  split
  · exact this
  · exact this

theorem probingPropagateG_swk (s : Solver) (ig : Option Ref) (f : Bool) :
    SwKey (s.probingPropagateG ig f).1 = SwKey s :=
  SwKey.mk (probingPropagate_skx s ig f) (probingPropagate_lkey s ig f)

theorem resumeSparseModeG_lk (s : Solver) (irr : U32Vec) : LKey (s.resumeSparseModeG irr) = LKey s := by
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

theorem resumeSparseMode_swk (s : Solver) (irr : U32Vec) (h : ResumePre s irr) :
    SwKey (s.resumeSparseMode irr h) = SwKey s := by
  rw [resumeSparseMode_eqG]
  exact SwKey.mk (congrArg Prod.fst (resumeSparseMode_tk s irr)) (resumeSparseModeG_lk s irr)

/-! ### The environment -/

theorem envRandomSwap_swk {V : Nat} (expand : Nat) (choices : UInt32) (e : EnvSt V) :
    SwKey (envRandomSwap expand choices e).1.s = SwKey e.s := by
  unfold envRandomSwap
  split
  · dsimp only; split <;> rfl
  · rfl

theorem sweepEnvClause_swk {V : Nat} (e : EnvSt V) (depth : UInt32) (hdp : depth.toNat < 2 ^ 31)
    (clause : Array Lit) (hl : ∀ l ∈ clause.toList, l.toNat < 2 * V)
    (hd : Kitten.DistinctVars clause Kitten.INVALID) (hb : Kitten.ExtLitsOK clause Kitten.INVALID) :
    SwKey (sweepEnvClause e depth hdp clause hl hd hb).1.s = SwKey e.s := rfl

theorem sweepEnvBinary_swk {V : Nat} (e : EnvSt V) (depth : UInt32) (hdp : depth.toNat < 2 ^ 31)
    (lit other : Lit) (hl : lit.toNat < 2 * V) (ho : other.toNat < 2 * V) (hv : other / 2 ≠ lit / 2) :
    SwKey (sweepEnvBinary e depth hdp lit other hl ho hv).1.s = SwKey e.s := by
  unfold sweepEnvBinary
  dsimp only
  repeat' split
  all_goals rfl

theorem sweepEnvReference_swk {V : Nat} (e : EnvSt V) (depth : UInt32) (hdp : depth.toNat < 2 ^ 31)
    (ref : Ref) (hw : EnvWatched e.s ref) :
    SwKey (sweepEnvReference e depth hdp ref hw).1.s = SwKey e.s := by
  unfold sweepEnvReference
  split
  · rfl
  split
  · rfl
  split
  · exact markClauseAsGarbage_swk _ _
  · rfl

theorem envSt_dite_swk {V : Nat} {e : EnvSt V} {c : Prop} [Decidable c] {a : c → {e' : EnvSt V // EnvLe e e'}}
    {b : ¬c → {e' : EnvSt V // EnvLe e e'}} (ha : ∀ h, SwKey (a h).1.s = SwKey e.s)
    (hb : ∀ h, SwKey (b h).1.s = SwKey e.s) : SwKey (dite c a b).1.s = SwKey e.s := by
  split
  · exact ha _
  · exact hb _

theorem envWatchLoop_swk {V : Nat} (depth : UInt32) (hdp : depth.toNat < 2 ^ 31) (lit : Lit)
    (hl : lit.toNat < 2 * V) (ws : WVec) : ∀ (i : Nat) (e : EnvSt V) (hws : ws = e.s.watchesOf lit),
    SwKey (envWatchLoop depth hdp lit hl ws i e hws).1.2.s = SwKey e.s := by
  intro i e hws
  fun_induction envWatchLoop depth hdp lit hl ws i e hws
  · exact envSt_dite_swk (fun _ => sweepEnvBinary_swk _ _ _ _ _ _ _ _) (fun _ => sweepEnvReference_swk _ _ _ _ _)
  · rename_i ih _
    exact ih.trans (envSt_dite_swk (fun _ => sweepEnvBinary_swk _ _ _ _ _ _ _ _)
      (fun _ => sweepEnvReference_swk _ _ _ _ _))
  · rfl

theorem envVariable_swk {V : Nat} (depth : UInt32) (hdp : depth.toNat < 2 ^ 31) (idx : UInt32)
    (hi : idx.toNat < V) (e : EnvSt V) : SwKey (envVariable depth hdp idx hi e).1.2.s = SwKey e.s := by
  unfold envVariable
  dsimp only
  split
  · exact envWatchLoop_swk _ _ _ _ _ _ _ _
  · exact (envWatchLoop_swk _ _ _ _ _ _ _ _).trans (envWatchLoop_swk _ _ _ _ _ _ _ _)

theorem envLoop_swk {V : Nat} (expand next : Nat) (depth : UInt32) (hd : depth.toNat < 2 ^ 31) (e : EnvSt V)
    (h : expand ≤ next ∧ next ≤ e.sw.vars.size) : SwKey (envLoop expand next depth hd e h).1.s = SwKey e.s := by
  fun_induction envLoop expand next depth hd e h
  · rfl
  · rfl
  · rfl
  · exact (envVariable_swk _ _ _ _ _).trans (envRandomSwap_swk _ _ _)
  · rename_i ih _
    exact ih.trans ((envVariable_swk _ _ _ _ _).trans (envRandomSwap_swk _ _ _))

/-! ### Solving and the cores -/

theorem sweepSolve_swk (s : Solver) (k : {k : Kitten // Kitten.SKn 2 k ∧ k.status = 0}) :
    SwKey (sweepSolve s k).s = SwKey s := rfl

theorem sweepSolve2_swk (s : Solver) (k : SKit) (a b : Lit) (ha : Kitten.ExtLitOK a) (hb : Kitten.ExtLitOK b) :
    SwKey (sweepSolve2 s k a b ha hb).s = SwKey s := rfl

theorem addCoreLoop_swk (core : Array Lit) (p q : Nat) (s : Solver) :
    SwKey (addCoreLoop core p q s).2.2 = SwKey s := by
  fun_induction addCoreLoop core p q s
  all_goals first
    | rfl
    | (rename_i ih; exact ih)
    | (rename_i ih; exact ih.trans ((swk_stats _ _).trans (assignUnit_swk _ _)))

theorem addCore_swk (s : Solver) (sw : Sweeper) (i : Nat) : SwKey (addCore s sw i).1 = SwKey s := by
  unfold addCore
  split
  · rfl
  · dsimp only
    split <;> exact addCoreLoop_swk _ _ _ _

theorem saveAddClearCore_swk (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 20) :
    SwKey (saveAddClearCore s sw k hs).1 = SwKey s := by
  unfold saveAddClearCore
  generalize saveCore s sw k hs 0 = A
  obtain ⟨sw1, k1⟩ := A
  dsimp only
  have h := addCore_swk s sw1 0
  generalize addCore s sw1 0 = B at h ⊢
  obtain ⟨s1, sw2⟩ := B
  exact h

/-! ### Backbone -/

theorem sweepBackboneSolved_swk (sw : Sweeper) (r : SolveR) :
    SwKey (sweepBackboneSolved sw r).2.1 = SwKey r.s := by
  unfold sweepBackboneSolved
  split
  · rfl
  split
  · have h := saveAddClearCore_swk r.s sw r.k (r.hs.trans (by assumption))
    generalize saveAddClearCore r.s sw r.k _ = A at h ⊢
    obtain ⟨s1, sw1, k1⟩ := A
    exact h
  · rfl

theorem sweepBackboneFlipped_swk (s : Solver) (sw : Sweeper) (lit : Lit) (hb : Kitten.ExtLitOK (NOT lit))
    (flip : Bool × SKit) : SwKey (sweepBackboneFlipped s sw lit hb flip).2.1 = SwKey s := by
  unfold sweepBackboneFlipped
  dsimp only
  split
  · rfl
  · exact (sweepBackboneSolved_swk _ _).trans (sweepSolve_swk _ _)

theorem sweepBackboneCandidate_swk (s : Solver) (sw : Sweeper) (k : SKit) (lit : Lit)
    (hb : Kitten.ExtLitOK (NOT lit)) : SwKey (sweepBackboneCandidate s sw k lit hb).2.1 = SwKey s := by
  unfold sweepBackboneCandidate
  dsimp only
  split
  · rfl
  · exact sweepBackboneFlipped_swk _ _ _ _ _

theorem sweepBackboneLoop_swk (s : Solver) (sw : Sweeper) (k : SKit) (hb : BbLt sw.backbone) :
    SwKey (sweepBackboneLoop s sw k hb).2.1 = SwKey s := by
  fun_induction sweepBackboneLoop s sw k hb
  all_goals first
    | rfl
    | (rename_i ih; exact ih)
    | (rename_i ih; exact ih.trans (sweepBackboneCandidate_swk _ _ _ _ _))

/-! ### Equivalences -/

theorem swk_shrunkenTail (u : Solver) (c : Ref) (n : Nat) :
    SwKey (if !u.arena.shrunken c then ({ u with arena := (u.arena.setShrunken c true).setLit c n INVALID_LIT } : Solver)
      else u) = SwKey u :=
  swk_ite (swk_arena _ _) rfl

theorem substShrink_swk (s : Solver) (c : Ref) (clause : Array Lit) :
    SwKey (s.substShrink c clause) = SwKey s := by
  unfold substShrink
  extract_lets newSize oldSize s1
  have h1 : SwKey s1 = SwKey s := swk_arena _ _
  clear_value s1
  split
  · rename_i s2 s3 _
    have h2 : SwKey s2 = SwKey s1 := swk_arena _ _
    have h3 : SwKey s3 = SwKey s2 := swk_ite (promoteClause_swk _ _ _) rfl
    clear_value s3
    exact swk_ite ((swk_arena _ _).trans (h3.trans (h2.trans h1))) (h3.trans (h2.trans h1))
  · exact h1

theorem substWatch_swk (s : Solver) (lit repr : Lit) (head : UInt32) (delayed : Array UInt32) :
    SwKey (s.substWatch lit repr head delayed).1 = SwKey s := by
  unfold substWatch
  split
  · dsimp only
    repeat' split
    all_goals first | rfl | exact (swk_stats _ _).trans (assignUnit_swk _ _)
  · dsimp only
    split
    · rfl
    split
    · exact markClauseAsGarbage_swk _ _
    · split
      · rfl
      split
      · exact (swk_stats _ _).trans (assignUnit_swk _ _)
      · rename_i clause _ _ _ _
        refine (?_ : SwKey _ = SwKey (if (!s.arena.redundant (watchRef head)) = true then
          s.markAddedLiterals clause else s)).trans (swk_ite (markAddedLiterals_swk _ _) rfl)
        generalize (if (!s.arena.redundant (watchRef head)) = true then s.markAddedLiterals clause else s) = u
        split
        · rfl
        · exact substShrink_swk _ _ _

theorem substLoop_swk (lit repr : Lit) (ws : WVec) (p : Nat) (out delayed : Array UInt32) (s : Solver) :
    SwKey (substLoop lit repr ws p out delayed s).1 = SwKey s := by
  fun_induction substLoop lit repr ws p out delayed s
  · rename_i hx ih
    exact ih.trans ((congrArg (fun r => SwKey r.1) hx).symm.trans (substWatch_swk _ _ _ _ _))
  · rename_i hx ih
    exact ih.trans ((congrArg (fun r => SwKey r.1) hx).symm.trans (substWatch_swk _ _ _ _ _))
  · rename_i hx
    exact (congrArg (fun r => SwKey r.1) hx).symm.trans (substWatch_swk _ _ _ _ _)
  · rfl

theorem substituteConnectedClauses_swk (s : Solver) (lit repr : Lit) :
    SwKey (substituteConnectedClauses s lit repr) = SwKey s := by
  unfold substituteConnectedClauses
  split
  · rfl
  split
  · rfl
  split
  · rfl
  dsimp only
  have h := substLoop_swk lit repr (s.watchesOf lit) 0 #[] #[] s
  generalize substLoop lit repr (s.watchesOf lit) 0 #[] #[] s = R at h ⊢
  obtain ⟨t, out, delayed⟩ := R
  refine (swk_afoldl _ ?_ _ _).trans ((swk_modifyWatches _ _ _).trans h)
  exact fun _ _ => rfl

theorem sweepEquivalenceCores_swk (s : Solver) (sw : Sweeper) (lit other : Lit) :
    SwKey (sweepEquivalenceCores s sw lit other).1 = SwKey s := by
  unfold sweepEquivalenceCores addBinary
  exact (newBinaryClause_swk _ _ _).trans ((addCore_swk _ _ _).trans ((newBinaryClause_swk _ _ _).trans
    ((addCore_swk _ _ _).trans (incSweepEquivalences_swk s))))

theorem sweepEquivalenceRepr_swk (s : Solver) (sw : Sweeper) (smaller larger : Lit)
    (hlt : smaller.toNat / 2 < larger.toNat / 2) :
    SwKey (sweepEquivalenceRepr s sw smaller larger hlt).1 = SwKey s := by
  unfold sweepEquivalenceRepr
  exact (substituteConnectedClauses_swk _ _ _).trans (substituteConnectedClauses_swk _ _ _)

theorem sweepEquivalence_swk (s : Solver) (sw : Sweeper) (lit other : Lit) (hv : lit.toNat / 2 ≠ other.toNat / 2) :
    SwKey (sweepEquivalence s sw lit other hv).1 = SwKey s := by
  unfold sweepEquivalence
  dsimp only
  split
  · exact (sweepEquivalenceRepr_swk _ _ _ _ _).trans (sweepEquivalenceCores_swk _ _ _ _)
  · exact (sweepEquivalenceRepr_swk _ _ _ _ _).trans (sweepEquivalenceCores_swk _ _ _ _)

theorem secSolved2_swk (sw : Sweeper) (lit other : Lit) (hv : lit.toNat / 2 ≠ other.toNat / 2) (r2 : SolveR) :
    SwKey (secSolved2 sw lit other hv r2).2.1 = SwKey r2.s := by
  unfold secSolved2
  split
  · rfl
  split
  · rfl
  · exact sweepEquivalence_swk _ _ _ _ _

theorem secSolved1_swk (sw : Sweeper) (lit other : Lit) (hl : Kitten.ExtLitOK lit)
    (ho' : Kitten.ExtLitOK (NOT other)) (hv : lit.toNat / 2 ≠ other.toNat / 2) (r : SolveR) :
    SwKey (secSolved1 sw lit other hl ho' hv r).2.1 = SwKey r.s := by
  unfold secSolved1
  split
  · rfl
  split
  · rfl
  · exact (secSolved2_swk _ _ _ _ _).trans (sweepSolve2_swk _ _ _ _ _ _)

theorem secFlipped_swk (s : Solver) (sw : Sweeper) (lit other : Lit)
    (hl : Kitten.ExtLitOK lit) (hl' : Kitten.ExtLitOK (NOT lit)) (ho : Kitten.ExtLitOK other)
    (ho' : Kitten.ExtLitOK (NOT other)) (hv : lit.toNat / 2 ≠ other.toNat / 2) (flip : Nat × SKit) :
    SwKey (secFlipped s sw lit other hl hl' ho ho' hv flip).2.1 = SwKey s := by
  unfold secFlipped
  dsimp only
  split
  · rfl
  split
  · rfl
  · exact (secSolved1_swk _ _ _ _ _ _ _).trans (sweepSolve2_swk _ _ _ _ _ _)

theorem sweepEquivalenceCandidates_swk (s : Solver) (sw : Sweeper) (k : SKit) (lit other : Lit)
    (hl : Kitten.ExtLitOK lit) (hl' : Kitten.ExtLitOK (NOT lit)) (ho : Kitten.ExtLitOK other)
    (ho' : Kitten.ExtLitOK (NOT other)) (hv : lit.toNat / 2 ≠ other.toNat / 2) :
    SwKey (sweepEquivalenceCandidates s sw k lit other hl hl' ho ho' hv).2.1 = SwKey s := by
  unfold sweepEquivalenceCandidates
  exact secFlipped_swk _ _ _ _ _ _ _ _ _ _

theorem sweepPartitionLoop_swk (s : Solver) (sw : Sweeper) (k : SKit) (hp : PartPre sw k) :
    SwKey (sweepPartitionLoop s sw k hp).1 = SwKey s := by
  fun_induction sweepPartitionLoop s sw k hp
  all_goals first
    | rfl
    | (rename_i ih; exact ih.trans (sweepEquivalenceCandidates_swk _ _ _ _ _ _ _ _ _ _))
    | (rename_i ih; exact ih)

/-! ### `sweep_variable` -/

theorem sweepCandidates_swk (s : Solver) (sw : Sweeper) (k : SKit) (hk : k.1.status = 0)
    (hb : BbLt sw.backbone) (hv : ∀ x ∈ sw.vars.toList, x.toNat < 2 ^ 30) (hn : sw.vars.toList.Nodup)
    (hp0 : sw.partition = #[]) (hlim : sw.limTicks ≤ k.1.limitTicks)
    (hterm : k.1.kissat.terminated = false) :
    SwKey (sweepCandidates s sw k hk hb hv hn hp0 hlim hterm).1 = SwKey s := by
  unfold sweepCandidates
  dsimp only
  split
  · split
    · exact (sweepBackboneLoop_swk _ _ _ _).trans (sweepSolve_swk _ _)
    · exact (sweepPartitionLoop_swk _ _ _ _).trans ((sweepBackboneLoop_swk _ _ _ _).trans (sweepSolve_swk _ _))
  · split
    · exact (saveAddClearCore_swk _ _ _ _).trans (sweepSolve_swk _ _)
    · rfl

theorem clearSwept_swk (refs : Array Ref) (i : Nat) (s : Solver) : SwKey (clearSwept refs i s) = SwKey s := by
  fun_induction clearSwept refs i s
  · rename_i ih; exact ih.trans (swk_arena _ _)
  · rfl

theorem clearSweeper_swk (s : Solver) (sw : Sweeper) (k : SKit) : SwKey (clearSweeper s sw k).1 = SwKey s := by
  unfold clearSweeper
  exact clearSwept_swk _ _ _

theorem sweepVariableCore_swk (s : Solver) (sw : Sweeper) (k : SKit) (idx : UInt32) (h : VarPre s sw k) :
    SwKey (sweepVariableCore s sw k idx h).1 = SwKey s := by
  unfold sweepVariableCore
  by_cases ha : (!s.isActive idx) = true
  · rw [dite_eq_left ha]
  rw [dite_eq_right ha]
  extract_lets start
  by_cases hr : (sw.reprs.1[start.toNat]! != start) = true
  · rw [dite_eq_left hr]
  rw [dite_eq_right hr]
  extract_lets hi hV e1 hb0 hinv hld sw1 e0 e
  exact (clearSweeper_swk _ _ _).trans ((sweepCandidates_swk _ _ _ _ _ _ _ _ _ _).trans (envLoop_swk _ _ _ _ _ _))

theorem sweepRoundCore_swk (s : Solver) (sw : Sweeper) (k : SKit) (idx : UInt32)
    (h : VarPre (s.setVarFlag idx VarFlags.sweep false) sw k) :
    SwKey (sweepRoundCore s sw k idx h).1 = SwKey s := by
  unfold sweepRoundCore
  exact (sweepVariableCore_swk _ _ _ _ _).trans (swk_setVarFlag _ _ _ _)

theorem sweepDense_swk (s : Solver) (h : s.inconsistent = false → s.propagated = false → KAt SDK s) :
    SwKey (sweepDense s h) = SwKey s := by
  unfold sweepDense
  split
  · rfl
  split
  · rfl
  rw [densePropagate_eqG]
  exact densePropagateG_swk s

/-! ### Scheduling -/

theorem rescheduleLoop_swk (rem : Array UInt32) (i : Nat) (s : Solver) (sw : Sweeper) :
    SwKey (rescheduleLoop rem i s sw).1 = SwKey s := by
  fun_induction rescheduleLoop rem i s sw
  · rename_i ih; exact ih
  · rename_i ih; exact ih
  · rename_i ih; exact ih.trans (swk_setVarFlag _ _ _ _)
  · rename_i ih; exact ih
  · rfl

theorem reschedulePreviouslyRemaining_swk (s : Solver) (sw : Sweeper) :
    SwKey (reschedulePreviouslyRemaining s sw).1 = SwKey s := by
  unfold reschedulePreviouslyRemaining
  exact (swk_sched _ _).trans (rescheduleLoop_swk _ _ _ _)

theorem scheduleFreshLoop_swk (incomplete : Bool) (sw : Sweeper) (idx : Nat) (s : Solver)
    (fresh : Array SweepCandidate) : SwKey (scheduleFreshLoop incomplete sw idx s fresh).1 = SwKey s := by
  fun_induction scheduleFreshLoop incomplete sw idx s fresh
  · rename_i ih; exact ih
  · rename_i ih; exact ih
  · rename_i ih; exact ih
  · rename_i ih; exact ih.trans (swk_setVarFlag _ _ _ _)
  · rename_i ih; exact ih
  · rfl

theorem scheduleAll_swk (s : Solver) (sw : Sweeper) : SwKey (scheduleAll s sw).1 = SwKey s := by
  unfold scheduleAll scheduleAllOtherNotScheduledYet
  exact (scheduleFreshLoop_swk _ _ _ _ _).trans (reschedulePreviouslyRemaining_swk _ _)

theorem allScheduled_swk (sw : Sweeper) (f : Solver → UInt32 → Solver) (hf : ∀ t i, SwKey (f t i) = SwKey t)
    (idx : UInt32) (a : Solver) (h : SchedChain sw idx) : SwKey (allScheduled sw f idx a h) = SwKey a := by
  fun_induction allScheduled sw f idx a h
  · rfl
  · rename_i ih; exact ih.trans (hf _ _)

theorem markIncomplete_swk (s : Solver) (sw : Sweeper) (h : SchedChain sw sw.first) :
    SwKey (markIncomplete s sw h) = SwKey s := by
  unfold markIncomplete
  exact (swk_incomplete _ _).trans (allScheduled_swk _ _ (fun _ _ => swk_ite (swk_setVarFlag _ _ _ _) rfl) _ _ _)

theorem scheduleSweeping_swk (s : Solver) (sw : Sweeper)
    (h : SchedChain (scheduleAll s sw).2 (scheduleAll s sw).2.first) :
    SwKey (scheduleSweeping s sw h).1 = SwKey s := by
  unfold scheduleSweeping
  dsimp only
  split
  · exact scheduleAll_swk _ _
  · exact (markIncomplete_swk _ _ _).trans
      ((swk_ite (incSweepCompleted_swk _) rfl).trans (scheduleAll_swk _ _))

theorem sweepBegin_swk (s : Solver) (h : SchedChain (sweepSched s).2 (sweepSched s).2.first) :
    SwKey (sweepBegin s h).1 = SwKey s := by
  unfold sweepBegin initSweeper
  exact (scheduleSweeping_swk _ _ _).trans ((sweepStart_swk _).trans (incSweep_swk s))

/-! ### `kissat_sweep` -/

theorem sweepMainLoop_swk : ∀ (n : Nat) (s : Solver) (sw : Sweeper) (k : SKit) (swept : Nat)
    (h : SweepLoopOK s sw k), sweepMeasure sw = n → SwKey (sweepMainLoop s sw k swept h).1 = SwKey s := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s sw k swept h hn
  rw [sweepMainLoop]
  by_cases h1 : s.inconsistent = true
  · rw [dite_eq_left h1]
  rw [dite_eq_right h1]
  have h1' : s.inconsistent = false := by simpa using h1
  by_cases h2 : s.terminationFlagged = true
  · rw [ite_eq_left h2]
  rw [ite_eq_right h2]
  by_cases h3 : k.1.kissat.kitten_ticks > sw.limTicks
  · rw [ite_eq_left h3]
  rw [ite_eq_right h3]
  by_cases h4 : (nextScheduled sw).1 = INVALID_IDX
  · rw [dite_eq_left h4]
  rw [dite_eq_right h4]
  exact (ih _ (hn ▸ h.dec h1' h4) _ _ _ _ _ rfl).trans ((sweepDense_swk _ _).trans (sweepRoundCore_swk _ _ _ _ _))

theorem releaseKitten_swk (s : Solver) (k : SKit) : SwKey (s.releaseKitten k) = SwKey s := by
  unfold releaseKitten
  dsimp only
  split <;> rfl

theorem unscheduleSweeping_swk (s : Solver) (sw : Sweeper) (h : SchedChain sw sw.first) :
    SwKey (unscheduleSweeping s sw h) = SwKey s := by
  unfold unscheduleSweeping
  dsimp only
  split <;> rfl

theorem sweepFinish_swk (s : Solver) (k : SKit) (h : SweepFinPre s k) :
    SwKey (sweepFinish s k h) = SwKey s := by
  unfold sweepFinish
  dsimp only
  split
  · exact (resumeSparseMode_swk _ _ _).trans (releaseKitten_swk _ _)
  · rw [probingPropagate_eqG]
    exact (probingPropagateG_swk _ _ _).trans ((swk_propagate _ _).trans
      ((resumeSparseMode_swk _ _ _).trans (releaseKitten_swk _ _)))

theorem sweepDelay_swk (s : Solver) (eliminated swept : Nat) :
    SwKey (sweepDelay s eliminated swept) = SwKey s := by
  unfold sweepDelay; split <;> rfl

theorem sweepEnd_swk (s : Solver) (r : Solver × Sweeper × SKit × Nat) (h : SweepFin r.1 r.2.1 r.2.2.1) :
    SwKey (sweepEnd s r h).2 = SwKey r.1 := by
  have hu := (sweepDelay_swk (sweepFinish (unscheduleSweeping r.1 r.2.1 h.chain) r.2.2.1 h.fin)
    (sweepEliminated s.incSweep (sweepFinish (unscheduleSweeping r.1 r.2.1 h.chain) r.2.2.1 h.fin)).toNat
    r.2.2.2).trans ((sweepFinish_swk _ _ _).trans (unscheduleSweeping_swk _ _ _))
  unfold sweepEnd
  dsimp only
  exact swk_ite ((swk_np _ _).trans hu) hu

theorem sweepRun_swk (s : Solver) (h : SweepRunOK s) : SwKey (sweepRun s h).2 = SwKey s := by
  unfold sweepRun
  exact (sweepEnd_swk _ _ _).trans ((sweepMainLoop_swk _ _ _ _ _ _ rfl).trans (sweepBegin_swk _ _))

/-- Sweeping keeps the scheduling fields, `last_irredundant` and `first_reducible`. -/
theorem sweep_swk (s : Solver) (h : SweepPre s) : SwKey (s.sweep h).2 = SwKey s := by
  unfold sweep
  split
  · rfl
  split
  · rfl
  split
  · rfl
  dsimp only
  split
  · rfl
  · exact sweepRun_swk _ _

theorem sweep_sk (s : Solver) (h : SweepPre s) : SKey (s.sweep h).2 = SKey s :=
  SwKey.sk (sweep_swk s h)

theorem sweep_lk (s : Solver) (h : SweepPre s) : LKey (s.sweep h).2 = LKey s :=
  SwKey.lk (sweep_swk s h)

end Solver
end LeanKissat
