import LeanKissat.Exec.Progress
import LeanKissat.Proofs.Main
import LeanKissat.Proofs.CompactReduce
import LeanKissat.Util.RandomPeriod
import LeanKissat.Proofs.ProbeSpec

/-!
# The erased hypotheses of the search procedures

The decision heuristics, the warm-up and rephasing take erased hypotheses (`DecPre`,
`WarmKeep`, `RephaseHooks`) instead of runtime checks or fuel. They are proved here for the
states of the search loop (`LoopInv`), which gives the procedures of `kissat_search`
(`procedures`).
* `RandomPre`: an active unassigned variable exists (`ActF`, C's `solver->unassigned`), and
  the generator has full period (`nextRandom32_hits_every_draw`), so a future draw hits it.
* `WalkPre`: the queue links the active variables back to `DISCONNECT` (`QL`), whose literal
  has value 0 (out of range).
-/

namespace LeanKissat
namespace Solver

/-! ### `WarmKeep`: warm-up decisions and propagations keep `warming` and `stable` -/

/-- The fields read by the warm-up loop. -/
def WKey (s : Solver) := (s.warming, s.stable)

theorem markFixedLiteral_wk (s : Solver) (lit : Lit) : WKey (s.markFixedLiteral lit) = WKey s := by
  have h : ∀ (t : Solver) (idx : UInt32), WKey (t.deactivateVariable idx) = WKey t := by
    intro t idx; unfold deactivateVariable; dsimp only; split <;> rfl
  exact h (s.setVarFlag (IDX lit) VarFlags.fixed true) (IDX lit)

theorem propLoop_wk (ignore : Option Ref) (beyond probing jump : Bool) (level : UInt32) (notLit : Lit) :
    ∀ (ws : WVec) (p q : Nat) (a : Asg) (arena : Arena) (delayed : U32Vec) (s : Solver) (ticks : UInt64)
      (res : Option CRef),
    WKey (propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res).s = WKey s := by
  intro ws p q a arena delayed s ticks res
  fun_induction propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res
  all_goals first
    | rfl
    | (rename_i ih; rw [ih]; done)
    | (rename_i ih; rw [ih]; rfl)
    | (rename_i ih; rw [ih]; dsimp (config := {zetaDelta := true}) only; split <;> simp only [markFixedLiteral_wk])

theorem propagateLiteral_wk (s : Solver) (ig : Option Ref) (b : Bool) (lit : Lit) :
    WKey (s.propagateLiteral ig b lit).1 = WKey s := by
  unfold propagateLiteral
  dsimp only
  exact propLoop_wk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem propagateBeyondLoop_wk (bound : Nat) : ∀ (s : Solver) (i : Nat),
    WKey (propagateBeyondLoop bound s i).1 = WKey s := by
  intro s i
  fun_induction propagateBeyondLoop bound s i with
  | case1 s i h lit s' res hp ih => rw [ih, ← propagateLiteral_wk s none true lit, hp]
  | case2 s i h => rfl

theorem propagateBeyondConflicts_wk (s : Solver) : WKey s.propagateBeyondConflicts = WKey s := by
  unfold propagateBeyondConflicts
  dsimp only
  exact propagateBeyondLoop_wk _ _ _

theorem conflictsPlus_wk (s : Solver) (d : UInt64) : WKey (s.conflictsPlus d).2 = WKey s := by
  unfold conflictsPlus; dsimp only; split <;> rfl

theorem startRandomSequence_wk (s : Solver) : WKey s.startRandomSequence = WKey s := by
  unfold startRandomSequence
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  dsimp only
  split
  · rfl
  · exact conflictsPlus_wk _ _

theorem largestScoreLoop_wk (s : Solver) : WKey s.largestScoreLoop.2 = WKey s := by
  rw [largestScoreLoop_eq]; rfl

theorem nextDecisionVariable_wk (s : Solver) (h : DecPre s) : WKey (s.nextDecisionVariable h).2 = WKey s :=
  nextDecisionVariable_key WKey (fun _ _ => rfl) startRandomSequence_wk largestScoreLoop_wk (fun _ _ => rfl) s h

theorem assign_wk (s : Solver) (probing : Bool) (k : UInt32) (b : Bool) (lit : Lit) (r : UInt32) :
    WKey (s.assign probing k b lit r) = WKey s := by
  unfold assign; dsimp only
  split
  · exact markFixedLiteral_wk s lit
  · rfl

theorem decide_wk (s : Solver) (h : DecPre s) : WKey (s.decide h) = WKey s := by
  rw [decide_eq]
  have h1 : WKey (s.decideStart.nextDecisionVariable (decPre_decideStart h)).2 = WKey s := by
    rw [nextDecisionVariable_wk]; unfold decideStart; split <;> rfl
  generalize s.decideStart.nextDecisionVariable (decPre_decideStart h) = R at h1
  obtain ⟨idx, u⟩ := R
  dsimp only at h1 ⊢
  unfold decideOn
  dsimp only; unfold assignDecision; rw [assign_wk]; exact h1

theorem warmKeep : WarmKeep := fun s h => by
  have e := (propagateBeyondConflicts_wk (s.decide h)).trans (decide_wk s h)
  simp only [WKey, Prod.mk.injEq] at e
  exact e

/-- The hooks of `kissat_rephase`. -/
theorem rephaseHooks : RephaseHooks := ⟨warmKeep, fun s => (TKey.fields (bpft_tk s)).2.1⟩

/-! ### `DecPre` on the states of the search loop -/

/-- A list linked through `link` ends in `DISCONNECT`. -/
theorem Linked.reach {link : U32Vec} : ∀ {x : UInt32} {L : List UInt32}, Queue.Linked link x L →
    ∃ n, Queue.prevIter link n x = DISCONNECT
  | _, [], h => ⟨0, h⟩
  | _, _ :: _, ⟨h1, _, h3⟩ => by
    obtain ⟨n, hn⟩ := Linked.reach h3
    subst h1
    exact ⟨n + 1, (repeat_succ_start (fun y : UInt32 => link.get! y.toNat) n _).trans hn⟩

/-- The walk of `last_enqueued_unassigned_variable` reaches `DISCONNECT` at the latest. -/
theorem walkPre_of_ql {A : Nat → Bool} {n : Nat} {q : Queue} (h : Queue.QL A n q) (values : ByteArray)
    (hv : values.get! (LIT DISCONNECT).toNat = 0) (hs : values.get! (LIT q.searchIdx).toNat != 0) :
    Queue.WalkPre q.prev values (q.prev.get! q.searchIdx.toNat) := by
  obtain ⟨L, hL, hsr⟩ := h
  rcases hsr with e | hm
  · rw [e, hv] at hs; exact absurd hs (by decide)
  · obtain ⟨P, Q, hPQ⟩ := List.append_of_mem (List.mem_reverse.mpr hm)
    have hb := hL.bwd
    rw [hPQ] at hb
    obtain ⟨k, hk⟩ := Linked.reach (Queue.Linked.after P hb)
    exact ⟨k, by rw [hk]; exact hv⟩

/-- With an active unassigned variable, a future draw of the generator hits one. -/
theorem randomPre_of_exists {s : Solver} (hsm : s.vars.toNat < 2 ^ 31)
    (he : ∃ v, v < s.vars.toNat ∧ actF s.flags v = true ∧ asgF s.asg v = false) : s.RandomPre := by
  obtain ⟨v, hv, h1, h2⟩ := he
  have hvn : (UInt32.ofNat v).toNat = v := by simp; omega
  obtain ⟨k, -, hk⟩ := nextRandom32_hits_every_draw s.vars (UInt32.ofNat v)
    (by rw [UInt32.lt_iff_toNat_lt, hvn]; exact hv) s.random
  have hrep : Nat.repeat rngStep k s.random = Nat.repeat lcgStep k s.random := rfl
  have hd : drawIdx s.vars (Nat.repeat rngStep k s.random) = UInt32.ofNat v := by
    unfold drawIdx; rw [hrep]; exact hk
  refine ⟨k, ?_⟩
  unfold GoodDraw
  rw [hd]
  refine ⟨by rw [hvn]; exact h1, ?_⟩
  rw [LIT_toNat' _ (by omega), hvn]
  simpa [asgF] using h2

theorem randomPre_of {s : Solver} (hA : ActF s.flags s.asg s.vars.toNat) (hu : s.asg.unassigned ≠ 0)
    (hsm : s.vars.toNat < 2 ^ 31) : s.RandomPre :=
  randomPre_of_exists hsm (hA.exists_active hu)

/-- The decision heuristics' hypotheses hold in the search loop with unassigned variables. -/
theorem decPreLoop (s : Solver) (h : LoopInv s) (hu : s.asg.unassigned ≠ 0) : DecPre s := by
  obtain ⟨⟨Φ, hS⟩, _, _⟩ := h
  exact ⟨fun _ => randomPre_of hS.act.core hu (by have := hS.inv.ws.varsBound; omega),
    fun _ hs => walkPre_of_ql hS.act.dec.ql s.asg.values (values_disconnect hS.inv) hs⟩

/-! ### `ReduceHooks` and `ReducePre`: the queue is a chain at `compact_queue` -/

theorem deleteBinary_queue (s : Solver) (a b : Lit) : (s.deleteBinary a b).queue = s.queue := by
  have := congrArg Solver.queue (strip_deleteBinary s a b); exact this

theorem fwmLoop_queue (lit : Lit) (lf : Value) (st : Ref) (ws : WVec) : ∀ (p : Nat) (s : Solver) (out : WVec),
    (fwmLoop lit lf st ws p s out).1.queue = s.queue := by
  intro p s out
  fun_induction fwmLoop lit lf st ws p s out
  all_goals first
    | rfl
    | (rename_i ih; exact ih)
    | (rename_i ih; exact ih.trans (by
        split
        · exact deleteBinary_queue _ _ _
        · rfl))

theorem flushWatchedClausesByLiteralMap_queue (s : Solver) (lit : Lit) (st : Ref) :
    (s.flushWatchedClausesByLiteralMap lit st).queue = s.queue := by
  unfold flushWatchedClausesByLiteralMap
  dsimp only
  have h := fwmLoop_queue lit (if s.value lit != 0 && s.level' lit == 0 then s.value lit else 0) st
    (s.watchesOf lit) 0 (s.modifyWatches lit (fun _ => WVec.empty)) WVec.empty
  generalize fwmLoop _ _ _ _ _ _ _ = R at h ⊢
  repeat' split
  all_goals exact h

theorem flushAllWatchedClausesMap_queue (s : Solver) (st : Ref) :
    (s.flushAllWatchedClausesMap st).queue = s.queue := by
  unfold flushAllWatchedClausesMap
  dsimp only [Id.run]
  apply forIn_range_inv (fun t : Solver => t.queue = s.queue) _ _ ?_ _ rfl
  intro i t ht
  show (flushWatchedClausesByLiteralMap (flushWatchedClausesByLiteralMap t _ st) _ st).queue = _
  rw [flushWatchedClausesByLiteralMap_queue, flushWatchedClausesByLiteralMap_queue]; exact ht

theorem collectLoop_queue (refs : Array Ref) (t1 t2 : UInt32) : ∀ (s : Solver) (reds : Array Reducible) (i : Nat),
    (collectLoop refs t1 t2 s reds i).1.queue = s.queue := by
  intro s reds i
  fun_induction collectLoop refs t1 t2 s reds i
  all_goals first
    | rfl
    | (rename_i ih; exact ih)
    | (rename_i ih; rw [ih]; dsimp (config := { zetaDelta := true }) only; split <;> rfl)

theorem collectReducibles_queue (s : Solver) (start : Ref) : (s.collectReducibles start).2.queue = s.queue := by
  unfold collectReducibles collectFrom
  dsimp only
  split
  · rfl
  · split
    · exact collectLoop_queue _ _ _ _ _ _
    · exact collectLoop_queue _ _ _ _ _ _

theorem markGarbageLoop_queue (reds : Array Reducible) (n : Nat) : ∀ (s : Solver) (i : Nat),
    (markGarbageLoop reds n s i).queue = s.queue := by
  intro s i
  fun_induction markGarbageLoop reds n s i with
  | case1 s i hi ih => rw [ih, markClauseAsGarbage_shape]
  | case2 => rfl

theorem markLess_queue (s : Solver) (reds : Array Reducible) :
    (s.markLessUsefulClausesAsGarbage reds).queue = s.queue := by
  unfold markLessUsefulClausesAsGarbage
  exact markGarbageLoop_queue _ _ _ _

/-- The queue frames of `kissat_reduce` before `compact_queue`. -/
theorem reduceHooks : ReduceHooks where
  flush := flushAllWatchedClausesMap_queue
  sweep := fun w start m => congrArg Prod.fst (sweep_impQ w start m)
  collect := collectReducibles_queue
  mark := markLess_queue

/-- `kissat_backtrack_propagate_and_flush_trail` keeps the invariants (or flags `notPorted`). -/
theorem bpft_inv {Φ : (Nat → Bool) → Prop} {s : Solver} (hS : SearchInv Φ s) :
    s.backtrackPropagateAndFlushTrail.notPorted = true ∨ SearchInv Φ s.backtrackPropagateAndFlushTrail := by
  unfold backtrackPropagateAndFlushTrail
  split
  · rename_i hlv
    have hl0 : s.level ≠ 0 := by simpa using hlv
    unfold backtrackInConsistentState
    have h1 := updateTargetAndBestPhases_sf s
    have hS1 := h1.searchInv hS
    have hl1 : s.updateTargetAndBestPhases.level ≠ 0 := by rw [h1.same.level]; exact hl0
    obtain ⟨b1, -, -⟩ := backtrack0_spec hS1 hl1
    dsimp only
    generalize s.updateTargetAndBestPhases.backtrackWithoutUpdatingPhases 0 = b at b1 ⊢
    have key : (if b.probing then b.probingPropagate none true else b.searchPropagate).2 = none →
        SearchInv Φ (if b.probing then b.probingPropagate none true else b.searchPropagate).1 := by
      split
      · exact fun h => ((probingProp_spec b1).2.1 h).1
      · exact fun h => ((searchProp_spec b1).2.1 h).1
    generalize (if b.probing then b.probingPropagate none true else b.searchPropagate) = R at key ⊢
    obtain ⟨t, res⟩ := R
    cases res with
    | none => rw [ite_eq_right (by simp)]; exact Or.inr (key rfl)
    | some c => rw [ite_eq_left (by simp)]; exact Or.inl rfl
  · exact Or.inr hS

theorem flushAndMark_inv {Φ : (Nat → Bool) → Prop} {s : Solver} (hS : SearchInv Φ s) (start : Ref) :
    (s.flushAndMarkReasonClauses start).2.notPorted = true ∨ SearchInv Φ (s.flushAndMarkReasonClauses start).2 := by
  unfold flushAndMarkReasonClauses
  split
  · exact bpft_inv hS
  · rename_i hu
    exact Or.inr ((markReasonClauses_spec s start true hS.inv (by simpa using hu)).1.searchInv hS)

/-- In the search loop, the queue after flushing is a chain from `first` (it links the active
  variables, `DecF.ql`). -/
theorem reducePreLoop (s : Solver) (h : LoopInv s) : ReducePre s := by
  obtain ⟨⟨Φ, hS⟩, _, _⟩ := h
  unfold ReducePre ReduceStartPre
  intro _ hn
  rcases flushAndMark_inv ((reduce_prefix_sff s).sf.searchInv hS) 0 with e | hT
  · rw [e] at hn; exact absurd hn (by decide)
  · obtain ⟨L, hL, -⟩ := hT.act.dec.ql
    exact hL.fwd.chain

/-- The moves of the focused-mode reordering get the queue invariant (`DecF.ql`) and the active
  variables sorted by weight (`sortActive_act`). -/
theorem reorderPreLoop (s : Solver) (h : LoopInv s) : ReorderAt s := by
  obtain ⟨⟨Φ, hS⟩, _, _⟩ := h
  intro _
  exact ⟨⟨hS.act.dec.ql, hS.act.core.bound⟩, sortActive_act (INC! s reordered) _⟩

theorem reducePreStep (s : Solver) (h : StepInv s) : ReducePre s := reducePreLoop s h.1

theorem decPreStep (s : Solver) (h : StepInv s) (hu : s.asg.unassigned ≠ 0) : DecPre s := decPreLoop s h.1 hu

theorem reorderPreStep (s : Solver) (h : StepInv s) : ReorderAt s := reorderPreLoop s h.1

/-- The erased invariant at the start of probing: the search loop schedules probing on propagated
  states (`StepInv`). -/
theorem probePreStep (s : Solver) (h : StepInv s) : J0I s.probeStart := by
  obtain ⟨⟨⟨Φ, hS⟩, hi, _⟩, hp, hu⟩ := h
  exact j0_probeStart hS hi hp hu

/-- The procedures scheduled by `kissat_search`. -/
def procedures : Procedures StepInv :=
  mkProcedures rephaseHooks reduceHooks reducePreStep decPreStep reorderPreStep probeHooks probePreStep

end Solver
end LeanKissat
