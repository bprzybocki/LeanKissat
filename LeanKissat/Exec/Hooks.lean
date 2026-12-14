import LeanKissat.Exec.Progress
import LeanKissat.Proofs.Main
import LeanKissat.Proofs.CompactReduce
import LeanKissat.Util.RandomPeriod
import LeanKissat.Proofs.ProbeSpec
import LeanKissat.Proofs.ElimHooks
import LeanKissat.Proofs.ProbeHooksC
import LeanKissat.Proofs.SubstHooksC
import LeanKissat.Proofs.VivHooksC
import LeanKissat.Proofs.PreSpec

/-!
# The erased hypotheses of the search procedures

The decision heuristics, the warm-up and rephasing take erased hypotheses (`DecPre`,
`WarmHooks`, `RephaseHooks`) instead of runtime checks or fuel. They are proved here for the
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

theorem propagateBeyondLoop_wk {K : Solver → Prop} (hb : BeyondHooks K) : ∀ (s : Solver) (hs : K s) (i : Nat),
    WKey (propagateBeyondLoop hb s hs i).1 = WKey s := by
  intro s hs i
  fun_induction propagateBeyondLoop hb s hs i with
  | case1 s hs i h lit ih => rw [ih, propagateLiteral_wk s none true lit]
  | case2 s hs i h => rfl

theorem propagateBeyondConflicts_wk {K : Solver → Prop} (hb : BeyondHooks K) (s : Solver) (hs : K s) :
    WKey (s.propagateBeyondConflicts hb hs) = WKey s := by
  unfold propagateBeyondConflicts
  dsimp only
  exact propagateBeyondLoop_wk hb _ _ _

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
  · rfl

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

theorem warmKeep {K : Solver → Prop} (hb : BeyondHooks K) (s : Solver) (h : DecPre s) (c : K (s.decide h)) :
    ((s.decide h).propagateBeyondConflicts hb c).warming = s.warming ∧
    ((s.decide h).propagateBeyondConflicts hb c).stable = s.stable := by
  have e := (propagateBeyondConflicts_wk hb (s.decide h) c).trans (decide_wk s h)
  simp only [WKey, Prod.mk.injEq] at e
  exact e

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
    s.backtrackPropagateAndFlushTrailG.notPorted = true ∨ SearchInv Φ s.backtrackPropagateAndFlushTrailG := by
  unfold backtrackPropagateAndFlushTrailG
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
    have key : (if b.probing then b.probingPropagateG none true else b.searchPropagateG).2 = none →
        SearchInv Φ (if b.probing then b.probingPropagateG none true else b.searchPropagateG).1 := by
      split
      · exact fun h => ((probingProp_spec b1).2.1 h).1
      · exact fun h => ((searchProp_spec b1).2.1 h).1
    generalize (if b.probing then b.probingPropagateG none true else b.searchPropagateG) = R at key ⊢
    obtain ⟨t, res⟩ := R
    cases res with
    | none => rw [ite_eq_right (by simp)]; exact Or.inr (key rfl)
    | some c => rw [ite_eq_left (by simp)]; exact Or.inl rfl
  · exact Or.inr hS

theorem flushAndMark_inv {Φ : (Nat → Bool) → Prop} {s : Solver} (hS : SearchInv Φ s) (start : Ref) :
    (s.flushAndMarkReasonClausesG start).2.notPorted = true ∨ SearchInvW Φ (s.flushAndMarkReasonClausesG start).2 := by
  unfold flushAndMarkReasonClausesG
  split
  · exact (bpft_inv hS).imp id SearchInv.w
  · rename_i hu
    exact Or.inr ((markReasonClauses_spec s start true hS.inv (by simpa using hu)).1.searchInvW hS.w)

/-- In the search loop, the queue after flushing is a chain from `first` (it links the active
  variables, `DecF.ql`). -/
theorem reducePreLoop (s : Solver) (h : LoopInv s) : ReducePre s := by
  obtain ⟨⟨Φ, hS⟩, _, _⟩ := h
  have hS1 := (reduce_prefix_sff s).sf.searchInv hS
  unfold ReducePre ReduceStartPre
  refine ⟨bpftPre_of hS1, fun hb _ hn => ?_⟩
  rw [flushAndMarkReasonClauses_eqG] at hn ⊢
  rcases flushAndMark_inv hS1 0 with e | hT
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
  obtain ⟨⟨⟨Φ, hS⟩, hi, _⟩, hp, hu, -⟩ := h
  exact j0_probeStart hS hi hp hu

/-! ### The warm-up hooks

The warm-up runs on the state after `kissat_backtrack_propagate_and_flush_trail`. The hooks are
stated for every such state, including one where it found a conflict (the `notPorted` path),
although `rephase` skips the warm-up there. Its states keep `SInv` with the watch
invariant at pointer `0` (`WarmW`). After a decision taken with the propagation pointer behind
the end of the trail, `SInv` holds for the state with the pointer at the end of the trail
(`BeyK`), which caps the trail by `vars` during the propagation beyond conflicts. -/

theorem propLoop_vars (ignore : Option Ref) (beyond probing jump : Bool) (level : UInt32) (notLit : Lit) :
    ∀ (ws : WVec) (p q : Nat) (a : Asg) (arena : Arena) (delayed : U32Vec) (s : Solver) (ticks : UInt64)
      (res : Option CRef),
    (propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res).s.vars = s.vars := by
  intro ws p q a arena delayed s ticks res
  fun_induction propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res
  all_goals first
    | rfl
    | (rename_i ih; rw [ih]; done)
    | (rename_i ih; rw [ih]; rfl)
    | (rename_i ih; rw [ih]; dsimp (config := {zetaDelta := true}) only; split <;> simp only [markFixedLiteral_vars])

theorem propagateLiteral_vars (s : Solver) (ig : Option Ref) (b : Bool) (lit : Lit) :
    (s.propagateLiteral ig b lit).1.vars = s.vars := by
  unfold propagateLiteral
  dsimp only
  exact propLoop_vars _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The invariant of the propagation beyond conflicts. -/
def BeyK (s : Solver) : Prop :=
  ∃ Φ, SInv Φ { s with propagate := s.trailL.length } ∧ ∀ c, s.InDB c → s.InvSAt 0 c

/-- The invariant of the warm-up loop. -/
def WarmW (s : Solver) : Prop :=
  ∃ Φ, SInv Φ s ∧ (∀ c, s.InDB c → s.InvSAt 0 c) ∧ ActInv s

theorem WarmW.sfr {s t : Solver} (h : WarmW s) (hf : SFr t s) : WarmW t := by
  obtain ⟨Φ, h1, h2, h3⟩ := h
  exact ⟨Φ, hf.same.sinv h1, fun c hc => (hf.same.invSAt 0 c).mpr (h2 c ((hf.same.inDB c).mp hc)),
    h3.of_dec hf.act hf.same.asg hf.same.vars hf.same.inDB hf.dec hf.fx hf.ukey⟩

theorem beyondHooks : BeyondHooks BeyK where
  cap := fun s ⟨_, h, _⟩ => by
    have h1 : s.trailL.length ≤ s.vars.toNat := h.trail_le
    have h2 := length_trailL s
    omega
  step := fun s i ⟨Φ, hS, hinv⟩ hi => by
    obtain ⟨po, hs'⟩ := propLitB_step (s := { s with propagate := s.trailL.length }) hS hi hinv
    have po' : PropOutB Φ { s with propagate := s.trailL.length } 0 (s.asg.trail.get! i)
        (({ s with propagate := s.trailL.length } : Solver).propagateLiteral none true (s.asg.trail.get! i)).1
        (({ s with propagate := s.trailL.length } : Solver).propagateLiteral none true (s.asg.trail.get! i)).2 := po
    have hs'' : SInv Φ (({ s with propagate := s.trailL.length } : Solver).propagateLiteral none true
        (s.asg.trail.get! i)).1 := hs'
    rw [propagateLiteral_setProp] at po' hs''
    refine ⟨Φ, hs''.setProp ?_ (Nat.le_refl _), fun c hc => po'.invC c hc⟩
    obtain ⟨ext, hext⟩ := po'.trail
    have hext' : (s.propagateLiteral none true (s.asg.trail.get! i)).1.trailL = s.trailL ++ ext := hext
    show s.trailL.length ≤ _; rw [hext']; simp
  vars := fun s lit => propagateLiteral_vars s none true lit
  ticks := fun s ⟨Φ, hS, hinv⟩ =>
    ⟨Φ, Same.sinv (t := { ({ s with ticks := 0 } : Solver) with propagate := s.trailL.length })
      (s := { s with propagate := s.trailL.length })
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hS, fun c hc => hinv c hc⟩

/-- A decision, possibly with the propagation pointer behind the end of the trail, keeps the
  invariants of the state with the pointer at the end of the trail. -/
theorem decideOn_beyond {Φ : (Nat → Bool) → Prop} {s W : Solver} (hs : SInv Φ s)
    (hinv : ∀ c, s.InDB c → s.InvSAt 0 c) (hact : ActInv s) (hS : SFr W { s with level := s.level + 1 })
    (idx : UInt32)
    (hg : idx.toNat < s.vars.toNat ∧ s.asg.values.get! (LIT idx).toNat = 0 ∧
      nvF s.flags s.asg idx.toNat = false) :
    SInv Φ { W.decideOn idx with propagate := (W.decideOn idx).trailL.length } ∧
    (∀ c, (W.decideOn idx).InDB c → (W.decideOn idx).InvSAt 0 c) ∧ ActInv (W.decideOn idx) ∧
    (W.decideOn idx).propagate ≤ (W.decideOn idx).trailL.length := by
  obtain ⟨hidx', hval', hg⟩ := hg
  have hD : W.decideOn idx = (W.pushFrame (if W.decidePhase idx then LIT idx else NOT (LIT idx))).assign W.probing
      W.level false (if W.decidePhase idx then LIT idx else NOT (LIT idx)) DECISION_REASON := rfl
  rw [hD]
  have ha : W.asg = s.asg := hS.same.asg
  have hv : W.vars = s.vars := hS.same.vars
  have hsmall := hs.ws.varsBound
  have hvalid : ∀ b : Bool, s.ValidLit (if b then LIT idx else NOT (LIT idx)) := by
    intro b; unfold ValidLit; cases b
    · simp only [Bool.false_eq_true, ite_false]; rw [IDX_NOT, IDX_LIT_toNat _ (by omega)]; exact hidx'
    · simp only [ite_true]; rw [IDX_LIT_toNat _ (by omega)]; exact hidx'
  have hun := unassigned_of_value hs.core hval' (W.decidePhase idx)
  have hs' : SInv Φ { s with propagate := s.trailL.length } := hs.setProp hs.levelOK.propLe (Nat.le_refl _)
  generalize hL : (if W.decidePhase idx then LIT idx else NOT (LIT idx)) = L at hun ⊢
  have hvL : s.ValidLit L := by rw [← hL]; exact hvalid _
  obtain ⟨p1, p2, -⟩ := pushAssign_spec (s := { s with propagate := s.trailL.length })
    (W := { W with propagate := s.trailL.length }) hs' (Nat.zero_le _) hinv rfl ha hS.same.arena hS.same.watches
    hS.same.delayed hv hS.same.options rfl hS.same.frameTrail hS.same.level hS.same.frameDecision hvL hun W.probing
    (hfu := hS.same.frameUsed) (hlvs := hS.same.levels)
  have e : (({ W with propagate := s.trailL.length } : Solver).pushFrame L).assign W.probing
      ({ W with propagate := s.trailL.length } : Solver).level false L DECISION_REASON =
      { (W.pushFrame L).assign W.probing W.level false L DECISION_REASON with propagate := s.trailL.length } :=
    assign_setProp (W.pushFrame L) s.trailL.length W.probing W.level false L DECISION_REASON
  rw [e] at p1 p2
  have hle : s.trailL.length ≤ ((W.pushFrame L).assign W.probing W.level false L DECISION_REASON).trailL.length :=
    p1.levelOK.propLe
  refine ⟨p1.setProp hle (Nat.le_refl _), fun c hc => p2 c hc, ?_, ?_⟩
  · have hWf : actF W.flags = actF s.flags := hS.act
    have hs1 : ActInv ({ s with level := s.level + 1 } : Solver) :=
      ActInv.of_key (s := s) (actKey_eq rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) rfl rfl) hact
    have hW : ActInv W := hs1.of_dec hS.act hS.same.asg hS.same.vars hS.same.inDB hS.dec hS.fx hS.ukey
    have hP : ActInv (W.pushFrame L) :=
      ActInv.of_key (s := W) (actKey_eq rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) rfl rfl) hW
    have hIL : (IDX L).toNat = idx.toNat := by
      rw [← hL]; split
      · exact IDX_LIT_toNat _ (by omega)
      · rw [IDX_NOT]; exact IDX_LIT_toNat _ (by omega)
    have hPa : (W.pushFrame L).asg = s.asg := ha
    have hPv : (W.pushFrame L).vars = s.vars := hv
    have hN : nvF (W.pushFrame L).flags (W.pushFrame L).asg (IDX L).toNat = false := by
      rw [hIL, hPa]
      have := hg
      unfold nvF at this ⊢
      rw [show (W.pushFrame L).flags = W.flags from rfl, hWf]; exact this
    exact hP.assign (core_congr hPa hPv hs.core) (by unfold ValidLit; rw [hPv]; exact hvL)
      ⟨fun e => hun.1 (by unfold IsTrue at e ⊢; rw [hPa] at e; exact e),
       fun e => hun.2 (by unfold IsFalse at e ⊢; rw [hPa] at e; exact e)⟩ hN _ _ _ _
  · rw [assign_propagate]
    show W.propagate ≤ _
    rw [hS.same.propagate]
    exact Nat.le_trans hs.levelOK.propLe hle

theorem decide_beyond {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s)
    (hinv : ∀ c, s.InDB c → s.InvSAt 0 c) (hact : ActInv s) (hu : s.asg.unassigned ≠ 0) (hd : DecPre s) :
    SInv Φ { s.decide hd with propagate := (s.decide hd).trailL.length } ∧
    (∀ c, (s.decide hd).InDB c → (s.decide hd).InvSAt 0 c) ∧ ActInv (s.decide hd) ∧
    (s.decide hd).propagate ≤ (s.decide hd).trailL.length := by
  rw [decide_eq]
  have hS0 : SFr s.decideStart { s with level := s.level + 1 } := by unfold decideStart; split <;> sf_rfl
  obtain ⟨d1, d2⟩ := decide_parts hs hact hu hS0 (decPre_decideStart hd)
  exact decideOn_beyond hs hinv hact d1 _ d2

theorem pbc_warm {Φ : (Nat → Bool) → Prop} {d : Solver} (hc : BeyK d)
    (h1 : SInv Φ { d with propagate := d.trailL.length }) (h2 : ∀ c, d.InDB c → d.InvSAt 0 c) (h3 : ActInv d)
    (h4 : d.propagate ≤ d.trailL.length) : WarmW (d.propagateBeyondConflicts beyondHooks hc) := by
  unfold propagateBeyondConflicts
  dsimp only
  have hS0 : SInv Φ { ({ d with ticks := 0 } : Solver) with propagate := d.trailL.length } :=
    Same.sinv (t := { ({ d with ticks := 0 } : Solver) with propagate := d.trailL.length })
      (s := { d with propagate := d.trailL.length })
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h1
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, -⟩ := propagateBeyondLoop_spec (Φ := Φ) beyondHooks
    { d with ticks := 0 } (beyondHooks.ticks d hc) d.propagate hS0 (fun c hc => h2 c hc) h4
  generalize propagateBeyondLoop beyondHooks { d with ticks := 0 } (beyondHooks.ticks d hc) d.propagate = R
    at l1 l2 l3 l4 l5 l6 l7 l8 l9 ⊢
  obtain ⟨r, i⟩ := R
  dsimp only at l1 l2 l3 l4 l5 l6 l7 l8 l9 ⊢
  subst l8
  have h30 : ActInv ({ d with ticks := 0 } : Solver) :=
    ActInv.of_key (s := d) (actKey_eq rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) rfl rfl) h3
  have hr : ActInv r := h30.of_step l9 l2.vars l4 l2.extend l2.importLit l2.importBits
  have hW : WarmW { r with propagate := r.trailL.length } :=
    ⟨Φ, l1, fun c hc => l5 c hc,
      ActInv.of_key (s := r) (actKey_eq rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) rfl rfl) hr⟩
  exact hW.sfr (by sf_rfl)

/-- A decision assigns its variable. -/
theorem decide_unasg {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) (hact : ActInv s)
    (hu : s.asg.unassigned ≠ 0) (hd : DecPre s) : unasg (s.decide hd) < unasg s := by
  rw [decide_eq]
  have hS0 : SFr s.decideStart { s with level := s.level + 1 } := by unfold decideStart; split <;> sf_rfl
  have hg := decide_parts hs hact hu hS0 (decPre_decideStart hd)
  generalize s.decideStart.nextDecisionVariable (decPre_decideStart hd) = R at hg ⊢
  obtain ⟨idx, u⟩ := R
  dsimp only at hg ⊢
  obtain ⟨d1, hidx, hc2, -⟩ := hg
  unfold decideOn
  dsimp only
  generalize hl : (if u.decidePhase idx then LIT idx else NOT (LIT idx)) = lit
  unfold assignDecision
  obtain ⟨a1, a2, -, -, -⟩ := assign_facts (u.pushFrame lit) (u.pushFrame lit).probing
    (u.pushFrame lit).level false lit DECISION_REASON
  have hvars : (u.pushFrame lit |>.assign (u.pushFrame lit).probing (u.pushFrame lit).level false lit
      DECISION_REASON).vars = s.vars := by rw [a2]; exact d1.same.vars
  have hvb := hs.ws.varsBound
  have hvs := hs.core.sizes.1
  have hL : (LIT idx).toNat = 2 * idx.toNat := LIT_toNat' idx (by omega)
  have hN : (NOT (LIT idx)).toNat = 2 * idx.toNat + 1 := by
    rw [NOT_toNat_of, hL]; simp
  have hlit : (lit.toNat = 2 * idx.toNat ∧ (NOT lit).toNat = 2 * idx.toNat + 1) ∨
      (lit.toNat = 2 * idx.toNat + 1 ∧ (NOT lit).toNat = 2 * idx.toNat) := by
    rw [← hl]; split
    · exact Or.inl ⟨hL, hN⟩
    · right; refine ⟨hN, ?_⟩; rw [NOT_NOT]; exact hL
  have hval : (u.pushFrame lit).asg = s.asg := d1.same.asg
  unfold unasg
  rw [hvars, a1, hval]
  apply filter_len_lt _ _ _ _ idx.toNat (List.mem_range.mpr hidx) List.nodup_range
  · simp only [beq_iff_eq]
    rw [hL] at hc2; exact hc2
  · simp only [beq_eq_false_iff_ne, ne_eq]
    unfold Asg.assign; dsimp only
    rcases hlit with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [ByteArray.get!_set!_ne _ _ _ _ (by omega), ← e1, ByteArray.get!_set!_self _ _ _ (by omega)]
      decide
    · rw [← e2, ByteArray.get!_set!_self _ _ _ (by simp; omega)]; decide
  · intro x hx
    simp only [beq_iff_eq] at hx ⊢
    exact Classical.byContradiction fun hne => Asg.assign_vmono _ _ _ _ _ _ _ hne hx

theorem propagateBeyondLoop_vm {K : Solver → Prop} (hb : BeyondHooks K) (s : Solver) (hs : K s) (i : Nat) :
    (propagateBeyondLoop hb s hs i).1.vars = s.vars ∧
      VMono s.asg.values (propagateBeyondLoop hb s hs i).1.asg.values := by
  fun_induction propagateBeyondLoop hb s hs i with
  | case1 s hs i hi lit ih => exact ⟨ih.1.trans (hb.vars s lit), (propagateLiteral_vmono s none true lit).trans ih.2⟩
  | case2 s hs i hi => exact ⟨rfl, VMono.refl _⟩

/-- Propagation beyond conflicts only assigns variables. -/
theorem pbc_unasg {K : Solver → Prop} (hb : BeyondHooks K) (d : Solver) (hc : K d) :
    unasg (d.propagateBeyondConflicts hb hc) ≤ unasg d := by
  unfold propagateBeyondConflicts
  dsimp only
  have h := propagateBeyondLoop_vm hb { d with ticks := 0 } (hb.ticks d hc) d.propagate
  generalize propagateBeyondLoop hb { d with ticks := 0 } (hb.ticks d hc) d.propagate = R at h ⊢
  obtain ⟨r, i⟩ := R
  exact unasg_le h.1 h.2

theorem warmHooks : WarmHooks BeyK WarmW where
  beyond := beyondHooks
  dec := fun s hd ⟨Φ, h1, h2, h3⟩ hu => by
    obtain ⟨e1, e2, -⟩ := decide_beyond h1 h2 h3 hu hd
    exact ⟨Φ, e1, e2⟩
  keep := fun s hd ⟨Φ, h1, h2, h3⟩ hu => by
    obtain ⟨e1, e2, e3, e4⟩ := decide_beyond h1 h2 h3 hu hd
    exact pbc_warm _ e1 e2 e3 e4
  warm := fun s h c => warmKeep beyondHooks s h c
  start := fun s h => h.sfr (by sf_rfl)
  lt := fun s hd ⟨_, h1, _, h3⟩ hu => Nat.lt_of_le_of_lt (pbc_unasg beyondHooks _ _) (decide_unasg h1 h3 hu hd)

/-- The state after `kissat_backtrack_propagate_and_flush_trail` keeps `SInv`, with the watch
  invariant at pointer `0` (also after a conflict). -/
theorem bpft_warm {Φ : (Nat → Bool) → Prop} {s : Solver} (hS : SearchInv Φ s) :
    WarmW s.backtrackPropagateAndFlushTrailG := by
  unfold backtrackPropagateAndFlushTrailG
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
    have sp := searchPropagate_spec b1.inv b1.invS
    obtain ⟨_, hn, hc⟩ := searchProp_spec b1
    have key : WarmW b.searchPropagateG.1 := by
      cases hr : b.searchPropagateG.2 with
      | none =>
        obtain ⟨a1, -⟩ := hn hr
        exact ⟨Φ, a1.inv, fun c hc => (a1.invS c hc).anti (Nat.zero_le _), a1.act⟩
      | some c =>
        obtain ⟨-, -, -, -, -, a6, -⟩ := hc c hr
        obtain ⟨-, -, -, -, -⟩ := sp.some c hr
        exact ⟨Φ, sp.inv, fun d hd => ((sp.some c hr).2.2.2.1 d hd).anti (Nat.zero_le _), a6⟩
    have key' : WarmW (if b.probing then b.probingPropagateG none true else b.searchPropagateG).1 := by
      split
      · obtain ⟨-, e2, -, -⟩ := probingPropagate_sf b
        exact key.sfr e2
      · exact key
    generalize (if b.probing then b.probingPropagateG none true else b.searchPropagateG) = R at key' ⊢
    obtain ⟨t, res⟩ := R
    split
    · exact key'.sfr (by sf_rfl)
    · exact key'
  · exact ⟨Φ, hS.inv, fun c hc => (hS.invS c hc).anti (Nat.zero_le _), hS.act⟩

/-- The hooks of `kissat_rephase`. -/
theorem rephaseHooks : RephaseHooksG StepInv BeyK WarmW :=
  ⟨warmHooks, fun s => (TKey.fields (bpft_tk s)).2.1, fun s ⟨⟨⟨_, hS⟩, _, _⟩, _, _, _⟩ => (bpft_warm hS).sfr (by sf_rfl)⟩

theorem rephaseBpre (s : Solver) (h : StepInv s) : BpftPre s := by
  obtain ⟨⟨⟨Φ, hS⟩, -, -⟩, -⟩ := h
  exact bpftPre_of hS

/-- The state of the walking phase of rephasing: inconsistent, or at the root level with an empty
  trail. -/
theorem rephase_root (s : Solver) (h : StepInv s) :
    (INC! s.backtrackPropagateAndFlushTrailG rephased).inconsistent = true ∨
    ∃ Φ, SearchInv Φ (INC! s.backtrackPropagateAndFlushTrailG rephased) ∧
      (INC! s.backtrackPropagateAndFlushTrailG rephased).inconsistent = false ∧
      (INC! s.backtrackPropagateAndFlushTrailG rephased).level = 0 ∧
      (INC! s.backtrackPropagateAndFlushTrailG rephased).trailL = [] ∧
      (INC! s.backtrackPropagateAndFlushTrailG rephased).propagate = 0 := by
  obtain ⟨⟨⟨Φ, hS⟩, hc, -⟩, hp, hu, hnp⟩ := h
  have hb := bpft_rootInv hS hp hu hc hnp
  generalize s.backtrackPropagateAndFlushTrailG = t at hb
  have hinc : SFr (INC! t rephased) t := by sf_rfl
  rcases hb with hb | ⟨b1, b2, b3, b4, b5⟩
  · exact Or.inl (by rw [Flg.inconsistent hinc.flg]; exact hb)
  · refine Or.inr ⟨Φ, hinc.searchInv b1, by rw [Flg.inconsistent hinc.flg]; exact b2, by rw [hinc.same.level]; exact b3,
      ?_, by rw [hinc.same.propagate]; exact b5⟩
    unfold trailL; rw [hinc.same.asg]; exact b4

/-- The certificates of `kissat_rephase`. -/
theorem rephaseHooksC : RephaseHooks StepInv BeyK WarmW where
  warm := warmHooks
  bpre := rephaseBpre
  bpft s h := by rw [backtrackPropagateAndFlushTrail_eqG]; exact (TKey.fields (bpft_tk s)).2.1
  pre s h := by rw [backtrackPropagateAndFlushTrail_eqG]; exact rephaseHooks.pre s h
  walk s h hs := by
    have hr := rephase_root s h
    rw [← backtrackPropagateAndFlushTrail_eqG s (rephaseBpre s h)] at hr
    exact walkPre_warm warmHooks _ hs _ hr

/-- The start of `kissat_eliminate`. -/
theorem elimPreStep (s : Solver) (h : StepInv s) : PE s := by
  obtain ⟨⟨⟨Φ, hS⟩, hi, _⟩, hp, hu, -⟩ := h
  exact ⟨Φ, hS, hi, hp, hu⟩

/-- The invariant at the start of a probing round of the code: the one of the model and the
  certificate of `kissat_backtrack_propagate_and_flush_trail`. -/
def J0C (t : Solver) : Prop := J0I t ∧ (t.notPorted = false → BpftPre t)

theorem bpftPre_of_JI {t : Solver} (h : JI t) (hn : t.notPorted = false) : BpftPre t := by
  obtain ⟨Φ, s0, h | ⟨h1, h2⟩⟩ := h
  · rw [hn] at h; exact absurd h (by decide)
  · cases hi : t.inconsistent
    · exact bpftPre_of (h2 hi).1
    · intro hl; exact absurd (h1 hi).2 hl

/-- The hooks of the probing model with the start invariant of the code. -/
theorem probeHooksG' : ProbeHooksG J0C JI KbI KtI KStI where
  first t h := probeHooks.first t h.1
  cong := probeHooks.cong
  subst := probeHooks.subst
  viv := probeHooks.viv
  sweep := probeHooks.sweep
  facPre := probeHooks.facPre
  factor := probeHooks.factor
  hbb := bbHooks
  bbS := probe_bbS
  bbT t ht := probe_bbT t ht _
  bbKeep := probe_bbKeep
  htr := trHooks
  tr := probe_tr
  trKeep := probe_trKeep
  last t h := ⟨probeHooks.last t h, bpftPre_of_JI h⟩

theorem probePreStepC (s : Solver) (h : StepInv s) : J0C s.probeStart := by
  refine ⟨probePreStep s h, fun _ => ?_⟩
  obtain ⟨⟨⟨Φ, hS⟩, -⟩, -⟩ := h
  have hS1 : SearchInv Φ (INC! s probings) := (show SFr (INC! s probings) s by sf_rfl).searchInv hS
  exact bpftPre_of (hS1.withProbing true)

/-- The hooks of the probing code: those of the model, with the certificates of backbone
  computation, transitive reduction, substitution and vivification. -/
theorem probeHooksC : ProbeHooks J0C JI KbI KtI KStI KsC KrC KeC KvC KlC KcC where
  bpre t h hn := h.2 hn
  first t h := by rw [bpftStep_eqG]; exact probeHooks.first t h.1
  cong := probeHooks.cong
  hsub := substHooksC
  subPre := subPreC
  subst t h := by rw [substStep_eqG]; exact probeHooks.subst t h
  hviv := vivHooksC
  vivPre := vivPreC
  viv t h := by rw [vivStep_eqG]; exact probeHooks.viv t h
  sweep := probeHooks.sweep
  facPre := probeHooks.facPre
  factor := probeHooks.factor
  hbb := bbHooksC
  bbS t ht := probe_bbSC substHooksC t ht _
  bbT t ht := probe_bbTC substHooksC t ht _ _
  bbKeep := probe_bbKeepC
  htr := trHooksC
  tr := probe_tr
  trKeep := probe_trKeepC
  last := probeHooksG'.last

/-- The hooks of the initial preprocessing (`kissat_preprocess`). -/
theorem preHooksC : PreHooks PreState PJC KbI KsC KrC KeC := preHooksOf reduceHooks.toCollectHooks

/-- The procedures scheduled by `kissat_search`, and the initial preprocessing. -/
def procedures : Procedures StepInv :=
  mkProcedures rephaseHooksC reduceHooks reducePreStep decPreStep reorderPreStep probeHooksC probePreStepC
    elimHooks elimPreStep preHooksC

end Solver
end LeanKissat
