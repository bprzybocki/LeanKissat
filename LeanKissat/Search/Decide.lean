import LeanKissat.Search.Backtrack
import LeanKissat.Core.Limits
import LeanKissat.Util.LeastW

/-
Decisions (`decide.c`).
-/
namespace LeanKissat
namespace Solver

/-- `INITIAL_PHASE` (decide.h) as a C `value`. -/
@[inline] def initialPhase (s : Solver) : Value := if s.options.phase != 0 then 1 else 0xFF

/-- Pop assigned variables off the score heap (`largest_score_unassigned_variable`, decide.c):
  `for (;;) { res = kissat_max_heap; if (!VALUE (LIT (res))) return res; pop }`. It recurses on
  the heap size, which every pop decreases. On an empty heap C's `kissat_max_heap` would read
  outside the heap; this boundary is unreachable, since an unassigned variable stays on the
  heap (`largestScoreLoop_spec`). -/
def largestScoreLoop (s : Solver) : UInt32 × Solver :=
  if _h : s.scores.sizeHeap = 0 then (s.scores.maxHeap, s) else
    let res := s.scores.maxHeap
    if s.value (LIT res) != 0 then largestScoreLoop { s with scores := s.scores.popMax.2 }
    else (res, s)
termination_by s.scores.sizeHeap
decreasing_by
  have := Heap.size_popMax s.scores (by unfold Heap.sizeHeap at _h; omega)
  unfold Heap.sizeHeap at *; omega

/-- Port of `largest_score_unassigned_variable` (decide.c, static). -/
def largestScoreUnassignedVariable (s : Solver) : UInt32 × Solver :=
  largestScoreLoop s

/-- Port of `kissat_start_random_sequence` (decide.c). -/
def startRandomSequence (s : Solver) : Solver :=
  if s.options.randec == 0 then s
  else if s.stable && s.options.randecstable == 0 then s
  else if !s.stable && s.options.randecfocused == 0 then s
  else if s.randec != 0 then s
  else
    let s := INC! s random_sequences
    let count := s.stats.random_sequences
    let length : UInt32 := ((UInt64.ofNat s.options.randeclength).toFloat * kLogn count).toUInt32
    let s := { s with randec := length }
    -- UPDATE_CONFLICT_LIMIT (randec, random_sequences, LOGN, false)
    if s.inconsistent then s else
    let delta := s.updateConflictLimitDelta s.options.randecint count kLogn false 0
    let (lim, s) := s.conflictsPlus delta
    { s with limits := { s.limits with randecConflicts := lim } }

/-- One draw of the random number generator. -/
def randomDraw (s : Solver) : UInt32 × Solver :=
  let (r, rng) := Generator.nextRandom32 s.random
  (r, { s with random := rng })

/-- The index drawn from the generator state `x` (`kissat_next_random32 (…) % VARS`). -/
@[inline] def drawIdx (vars : UInt32) (x : Generator) : UInt32 := (Generator.nextRandom32 x).1 % vars

/-- The draw from generator state `x` hits an active unassigned variable (of the flags `f` and the
  values `vals` of `vars` variables). -/
def GoodDraw (f : U32Vec) (vals : ByteArray) (vars : UInt32) (x : Generator) : Prop :=
  (f.get! (drawIdx vars x).toNat &&& VarFlags.active) != 0 ∧ vals.get! (LIT (drawIdx vars x)).toNat = 0

instance (f : U32Vec) (vals : ByteArray) (vars : UInt32) (x : Generator) :
    Decidable (GoodDraw f vals vars x) := by
  unfold GoodDraw; infer_instance

/-- The generator step. -/
@[inline] def rngStep (x : Generator) : Generator := (Generator.nextRandom32 x).2

/-- Some future draw of the generator hits an active unassigned variable: the precondition of
  the random decision loop (C relies on the full period of the generator and on
  `solver->unassigned`, see `nextRandom32_hits_every_draw`). -/
def RandomPre (s : Solver) : Prop :=
  ∃ k, GoodDraw s.flags s.asg.values s.vars (Nat.repeat rngStep k s.random)

/-- The `for (;;)` loop of `next_random_decision`: draws until an active unassigned variable. It
  recurses on the number of draws to the first hit (`RandomPre`). -/
def randomPickLoop (s : Solver) (h : s.RandomPre) : UInt32 × Solver :=
  if hg : GoodDraw s.flags s.asg.values s.vars s.random then
    (drawIdx s.vars s.random, { s with random := rngStep s.random })
  else randomPickLoop { s with random := rngStep s.random } (by
    obtain ⟨k, hk⟩ := exists_succ_of h hg
    exact ⟨k, by show GoodDraw s.flags s.asg.values s.vars (Nat.repeat rngStep k (rngStep s.random))
                 rw [← repeat_succ_start]; exact hk⟩)
termination_by leastW h
decreasing_by
  have key : ∀ q : RandomPre { s with random := rngStep s.random }, leastW q < leastW h :=
    fun q => leastW_step rngStep (GoodDraw s.flags s.asg.values s.vars) s.random h hg q
  exact key _

/-- Start (or continue) a random decision sequence: `none` if no random decision is made. -/
def randomStart (s : Solver) : Option Solver :=
  if s.randec == 0 then
    if s.level > 1 then none
    else if s.nConflicts < s.limits.randecConflicts then none
    else some s.startRandomSequence
  else some s

/-- The fields read by the random decision loop. -/
def RKey (s : Solver) := (s.flags, s.asg, s.vars, s.random)

theorem conflictsPlus_rkey (s : Solver) (d : UInt64) : RKey (s.conflictsPlus d).2 = RKey s := by
  unfold conflictsPlus; dsimp only; split <;> rfl

theorem startRandomSequence_rkey (s : Solver) : RKey s.startRandomSequence = RKey s := by
  unfold startRandomSequence
  repeat' split
  all_goals first
    | rfl
    | (dsimp only; split
       · rfl
       · exact conflictsPlus_rkey _ _)

theorem randomStart_rkey {s t : Solver} (h : s.randomStart = some t) : RKey t = RKey s := by
  unfold randomStart at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact startRandomSequence_rkey s
  · cases h; rfl

theorem randomPre_rkey {s t : Solver} (h : RKey t = RKey s) (hr : s.RandomPre) : t.RandomPre := by
  simp only [RKey, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold RandomPre; rw [h1, h2, h3, h4]; exact hr

/-- Port of `next_random_decision` (decide.c, static). -/
def nextRandomDecision (s : Solver) (h : s.warming = false → s.RandomPre) : UInt32 × Solver :=
  if s.vars == 0 then (INVALID_IDX, s)
  else if hw : s.warming then (INVALID_IDX, s)
  else if s.options.randec == 0 then (INVALID_IDX, s)
  else if s.stable && s.options.randecstable == 0 then (INVALID_IDX, s)
  else if !s.stable && s.options.randecfocused == 0 then (INVALID_IDX, s)
  else
    match hs : s.randomStart with
    | none => (INVALID_IDX, s)
    | some t => randomPickLoop t (randomPre_rkey (randomStart_rkey hs) (h (by simpa using hw)))

/-- What the decision heuristics need (erased): outside warm-up a future random draw hits an
  active unassigned variable, and in focused mode the queue walk reaches an unassigned variable. -/
structure DecPre (s : Solver) : Prop where
  random : s.warming = false → s.RandomPre
  walk : s.stable = false → s.asg.values.get! (LIT s.queue.searchIdx).toNat != 0 →
    Queue.WalkPre s.queue.prev s.asg.values (s.queue.prev.get! s.queue.searchIdx.toNat)

/-- The fields read by `DecPre`. -/
def DKey' (s : Solver) := (s.warming, s.stable, s.flags, s.asg, s.vars, s.random, s.queue)

theorem decPre_key {s t : Solver} (h : DKey' t = DKey' s) (hd : DecPre s) : DecPre t := by
  simp only [DKey', Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨fun e => ?_, fun e => ?_⟩
  · unfold RandomPre; rw [h3, h4, h5, h6]; exact hd.random (by rw [← h1]; exact e)
  · rw [h4, h7]; exact hd.walk (by rw [← h2]; exact e)

/-- The fields kept by the random decision. -/
def NKey (s : Solver) := (s.stable, s.queue, s.asg, s.scores, s.vars)

theorem nkey_random (t : Solver) (g : Generator) : NKey { t with random := g } = NKey t := by
  simp only [NKey]

theorem randomPickLoop_nkey (s : Solver) (h : s.RandomPre) : NKey (s.randomPickLoop h).2 = NKey s := by
  fun_induction randomPickLoop s h with
  | case1 s h hg => exact nkey_random s _
  | case2 s h hg ih => exact ih.trans (nkey_random s _)

theorem conflictsPlus_nkey (s : Solver) (d : UInt64) : NKey (s.conflictsPlus d).2 = NKey s := by
  unfold conflictsPlus; dsimp only; split <;> rfl

theorem startRandomSequence_nkey (s : Solver) : NKey s.startRandomSequence = NKey s := by
  unfold startRandomSequence
  repeat' split
  all_goals first
    | rfl
    | (dsimp only; split
       · rfl
       · exact conflictsPlus_nkey _ _)

theorem randomStart_nkey {s t : Solver} (h : s.randomStart = some t) : NKey t = NKey s := by
  unfold randomStart at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact startRandomSequence_nkey s
  · cases h; rfl

theorem nextRandomDecision_nkey (s : Solver) (h : s.warming = false → s.RandomPre) :
    NKey (s.nextRandomDecision h).2 = NKey s := by
  unfold nextRandomDecision
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  · rename_i t hs
    exact (randomPickLoop_nkey _ _).trans (randomStart_nkey hs)

theorem walk_nkey {s t : Solver} (hk : NKey t = NKey s) (hd : DecPre s) :
    t.stable = false → t.asg.values.get! (LIT t.queue.searchIdx).toNat != 0 →
      Queue.WalkPre t.queue.prev t.asg.values (t.queue.prev.get! t.queue.searchIdx.toNat) := by
  simp only [NKey, Prod.mk.injEq] at hk
  obtain ⟨h1, h2, h3, -, -⟩ := hk
  rw [h1, h2, h3]; exact hd.walk

/-- Port of `kissat_next_decision_variable` (decide.c). -/
def nextDecisionVariable (s : Solver) (h : DecPre s) : UInt32 × Solver :=
  match hn : s.nextRandomDecision h.random with
  | (res, t) =>
  if res == INVALID_IDX then
    if hst : t.stable then
      -- INC (score_decisions): METRIC
      t.largestScoreUnassignedVariable
    else
      -- INC (queue_decisions): STATISTIC
      let (res, q) := t.queue.lastEnqueuedUnassigned t.asg.values
        (walk_nkey (by have := nextRandomDecision_nkey s h.random; rw [hn] at this; exact this) h
          (by simpa using hst))
      (res, { t with queue := q })
  else
    -- INC (random_decisions): STATISTIC
    (res, t)

/-- Port of `kissat_decide_phase` (decide.c). Returns `true` for positive phase. -/
def decidePhase (s : Solver) (idx : UInt32) : Bool :=
  let force := s.options.forcephase != 0
  let useTarget :=
    if force then false
    else if s.options.target == 0 then false
    else s.stable || s.options.target > 1
  let useSaved := !force && s.options.phasesaving != 0
  let res : Value :=
    if !s.stable then
      match (s.stats.switched >>> 1) &&& 7 with
      | 1 => s.initialPhase
      | 3 => s.initialPhase.neg
      | _ => 0
    else 0
  let res := if res == 0 && useTarget then s.phaseTarget.get! idx.toNat else res
  let res := if res == 0 && useSaved then s.asg.phaseSaved.get! idx.toNat else res
  let res := if res == 0 then s.initialPhase else res
  !vFalse res

/-- The counter and level increment at the start of `kissat_decide`. -/
def decideStart (s : Solver) : Solver :=
  let s := if s.warming then INC! s warming_decisions
    else INC! s decisions  -- {stable,focused}_decisions: METRIC
  { s with level := s.level + 1 }

/-- The decision on variable `idx` in `kissat_decide`. -/
def decideOn (s : Solver) (idx : UInt32) : Solver :=
  -- ASSERT (checked): C asserts that the decision variable is unassigned
  -- (`kissat_assign`); if it is not, stop with `unknown`.
  if idx ≥ s.vars || s.value (LIT idx) != 0 then { s with notPorted := true } else
  let lit := LIT idx
  let lit := if s.decidePhase idx then lit else NOT lit
  let s := s.pushFrame lit
  s.assignDecision lit

theorem decPre_decideStart {s : Solver} (h : DecPre s) : DecPre s.decideStart := by
  apply decPre_key _ h
  unfold decideStart; split <;> rfl

/-- Port of `kissat_decide` (decide.c). -/
def decide (s : Solver) (h : DecPre s) : Solver :=
  let (idx, t) := s.decideStart.nextDecisionVariable (decPre_decideStart h)
  t.decideOn idx

/-- Port of `kissat_internal_assume` (decide.c). -/
def internalAssume (s : Solver) (lit : Lit) : Solver :=
  let s := { s with level := s.level + 1 }
  (s.pushFrame lit).assignDecision lit

end Solver
end LeanKissat
