import LeanKissat.Search.Init

/-
Search loop (`search.c`), limits initialization (`kimits.c`), restarts
(`restart.c`), mode switching (`mode.c`), classification (`classify.c`).
The scheduled procedures and the initial preprocessing are in their own files. When the solver
runs out of resources (`outOfResources`, where C aborts), the remaining procedures are skipped and
the search stops with `unknown`.
-/
namespace LeanKissat
namespace Solver

/-! ### `classify.c` -/

/-- Port of `kissat_classify` (classify.c). -/
def classify (s : Solver) : Solver :=
  let clauses := s.stats.clauses_binary + s.stats.clauses_irredundant
  if clauses ≤ UInt64.ofNat s.options.smallclauses then
    { s with classification := { small := true, bigbig := false } }
  else
    let percent := (UInt64.ofNat s.options.bigbigfraction).toFloat / 1000.0
    let actual := kissatPercent s.stats.clauses_binary.toFloat clauses.toFloat
    { s with classification := { small := false, bigbig := actual ≥ percent } }

/-! ### `kimits.c` -/

/-- Port of `init_enabled` (kimits.c). -/
def initEnabled (s : Solver) : Solver :=
  let o := s.options
  let probe :=
    if o.simplify == 0 then false
    else if o.probe == 0 then false
    else o.substitute != 0 || o.sweep != 0 || o.vivify != 0
  let eliminate := o.simplify != 0 && o.eliminate != 0
  { s with enabled := { s.enabled with probe := probe, eliminate := eliminate } }

/-- `INIT_CONFLICT_LIMIT (NAME, SCALE)` (kimits.c). -/
def initConflictLimit (s : Solver) (init : Nat) (scale : Bool) : UInt64 × Solver :=
  let delta : UInt64 := UInt64.ofNat init
  let scaled := if scale then s.scaleDelta delta else delta
  s.conflictsPlus scaled

/-- Port of `kissat_update_focused_restart_limit` (restart.c). -/
def updateFocusedRestartLimit (s : Solver) : Solver :=
  let restarts := s.stats.restarts
  let delta : UInt64 := UInt64.ofNat s.options.restartint
  let delta := if restarts != 0 then (delta.toFloat + (kLogn restarts - 1)).toUInt64 else delta
  -- CLAMP: `restartint ≥ 1` and `logn ≥ 1`, so C's delta is ≥ 1.
  let delta := max delta 1
  let (lim, s) := s.conflictsPlus delta
  { s with limits := { s.limits with restartConflicts := lim } }

/-- Port of `kissat_init_mode_limit` (mode.c). -/
def initModeLimit (s : Solver) : Solver :=
  if s.options.stable == 1 then
    let (lim, s) := s.conflictsPlus (UInt64.ofNat s.options.modeinit)
    let s := { s with limits := { s.limits with modeConflicts := lim, modeTicks := 0, modeCount := 0 } }
    { s with mode := { s.mode with ticks := s.stats.search_ticks, conflicts := s.nConflicts } }
  else s

/-- `INIT_CONFLICT_LIMIT` for one limit (kimits.c). -/
@[inline] def initLimitWith (s : Solver) (enabled : Bool) (init : Nat) (scale : Bool)
    (set : UInt64 → Solver → Solver) : Solver :=
  if enabled then
    let (l, s') := s.initConflictLimit init scale
    set l s'
  else s

/-- Port of `kissat_init_limits` (kimits.c). -/
def initLimits (s : Solver) : Solver :=
  let s := s.initEnabled
  let o := s.options
  let s := s.initLimitWith (o.randec != 0) o.randecinit false
    (fun l s => { s with limits := { s.limits with randecConflicts := l } })
  let s := s.initLimitWith (o.reduce != 0) o.reduceinit false
    (fun l s => { s with limits := { s.limits with reduceConflicts := l } })
  let s := s.initLimitWith (o.reorder != 0) o.reorderinit false
    (fun l s => { s with limits := { s.limits with reorderConflicts := l } })
  let s := s.initLimitWith (o.rephase != 0) o.rephaseinit false
    (fun l s => { s with limits := { s.limits with rephaseConflicts := l } })
  let s := if !s.stable then s.updateFocusedRestartLimit else s
  let s := s.initModeLimit
  let s := s.initLimitWith s.enabled.eliminate o.eliminateinit true
    (fun l s => { s with limits := { s.limits with eliminateConflicts := l },
                         bounds := { eliminateMaxBoundCompleted := 0, eliminateAdditionalClauses := 0 } })
  s.initLimitWith s.enabled.probe o.probeinit true
    (fun l s => { s with limits := { s.limits with probeConflicts := l } })

/-! ### `restart.c` -/

/-- Port of `kissat_restarting` (restart.c). -/
def restarting (s : Solver) : Bool × Solver :=
  if s.options.restart == 0 then (false, s)
  else if s.level == 0 then (false, s)
  else if s.nConflicts < s.limits.restartConflicts then (false, s)
  else if s.stable then
    let (t, r) := s.reluctant.triggered
    (t, { s with reluctant := r })
  else
    let fast := s.averagesCur.fastGlue.value
    let slow := s.averagesCur.slowGlue.value
    let margin := (100.0 + (UInt64.ofNat s.options.restartmargin).toFloat) / 100.0
    let limit := margin * slow
    (limit ≤ fast, s)

/-- `reuse_stable_trail` / `reuse_focused_trail` (restart.c). -/
def reuseTrail (s : Solver) (h : DecPre s) : UInt32 × Solver := Id.run do
  if s.options.restartreusetrail == 0 then return (0, s)
  let (nextIdx, s) := s.nextDecisionVariable h
  let level := s.level
  let mut res : UInt32 := 0
  if s.stable then
    let limit := s.scores.getScore nextIdx
    for _ in [0:level.toNat] do
      let idx := IDX (s.frameDecisionAt (res + 1))
      if s.scores.getScore idx ≤ limit then break
      res := res + 1
  else
    let limit := s.queue.linkStamp nextIdx
    for _ in [0:level.toNat] do
      let idx := IDX (s.frameDecisionAt (res + 1))
      if s.queue.linkStamp idx ≤ limit then break
      res := res + 1
  -- restarts_reused_trails / restarts_reused_levels: STATISTIC/METRIC
  return (res, s)

/-- Port of `kissat_restart` (restart.c). -/
def restart (s : Solver) (h : DecPre s) : Solver :=
  let t := INC! s restarts
  -- restarts_levels: METRIC; {stable,focused}_restarts: COUNTER?
  let (level, s) := t.reuseTrail (decPre_key (s := s) rfl h)
  let s := s.backtrackInConsistentState level
  if !s.stable then s.updateFocusedRestartLimit else s

/-! ### `mode.c` -/

/-- Port of `kissat_init_reluctant` (reluctant.c). -/
def initReluctant (s : Solver) : Solver :=
  let r := s.reluctant.initFromOptions (s.options.reluctant != 0)
    s.options.reluctantint s.options.reluctantlim
  { s with reluctant := r }

/-- Port of `kissat_init_averages` (averages.c) for the current mode. -/
def initAverages (s : Solver) : Solver :=
  s.modifyAverages (·.init s.options.emafast s.options.emaslow)

/-- Port of `update_mode_limit` (mode.c). -/
def updateModeLimit (s : Solver) (deltaTicks : UInt64) : Solver :=
  let s := s.initAverages
  let s :=
    if s.limits.modeCount &&& 1 != 0 then
      -- `SEARCH_TICKS + delta_ticks` wraps as in C (the stable phase then ends at once)
      { s with limits := { s.limits with modeTicks := s.stats.search_ticks + deltaTicks } }
    else
      let interval := UInt64.ofNat s.options.modeint
      let count := (s.stats.switched + 1) / 2
      let scaled := (interval.toFloat * kNlogpown count 4).toUInt64
      -- CLAMP: `modeint ≥ 10` and `nlog⁴n ≥ 1`.
      let scaled := max scaled 1
      let (lim, s) := s.conflictsPlus scaled
      { s with limits := { s.limits with modeConflicts := lim } }
  { s with mode := { s.mode with ticks := s.stats.search_ticks, conflicts := s.nConflicts } }

/-- Port of `kissat_switching_search_mode` (mode.c). -/
def switchingSearchMode (s : Solver) : Bool :=
  if s.options.stable != 1 then false
  else if s.limits.modeCount &&& 1 != 0 then s.stats.search_ticks ≥ s.limits.modeTicks
  else s.nConflicts ≥ s.limits.modeConflicts

/-- Port of `kissat_switch_search_mode` (mode.c). -/
def switchSearchMode (s : Solver) : Solver :=
  let s := INC! s switched
  let s := { s with limits := { s.limits with modeCount := s.limits.modeCount + 1 } }
  let deltaTicks := s.stats.search_ticks - s.mode.ticks
  let s :=
    if s.stable then
      -- switch_to_focused_mode
      let s := { s with stable := false }
      let s := s.updateModeLimit deltaTicks
      let s := { s with queue := s.queue.resetSearch }
      s.updateFocusedRestartLimit
    else
      -- switch_to_stable_mode
      let s := { s with stable := true }
      let s := s.updateModeLimit deltaTicks
      s.initReluctant.updateScores
  let s := s.modifyAverages fun a => { a with savedDecisions := s.stats.decisions }
  s.startRandomSequence

/-! ### `search.c` -/

/-- `init_tiers` (search.c). -/
def initTier (s : Solver) (st : Nat) : Solver :=
  if s.tier1[st]! == 0 then
    let t1 := UInt32.ofNat s.options.tier1
    let t2 := UInt32.ofNat s.options.tier2
    let t2 := if t2 ≤ t1 then t1 else t2
    let s := { s with tier1 := s.tier1.set! st t1, tier2 := s.tier2.set! st t2 }
    if s.limits.glueInterval == 0 then { s with limits := { s.limits with glueInterval := 2 } } else s
  else s

def initTiers (s : Solver) : Solver := (s.initTier 0).initTier 1

/-- `INC (searches)` and the initial mode (part of `start_search`). -/
def searchesInc (s : Solver) : Solver :=
  let s := INC! s searches
  { s with stable := s.options.stable == 2 }

/-- Stable-mode initialization (part of `start_search`). -/
def stableInit (s : Solver) : Solver := if s.stable then s.initReluctant.updateScores else s

/-- Seed the random number generator (part of `start_search`). -/
def setSeed (s : Solver) : Solver := { s with random := UInt64.ofNat s.options.seed }

/-- Port of `start_search` (search.c). -/
def startSearch (s : Solver) : Solver :=
  (((((s.searchesInc.initAverages).classify).stableInit).initTiers).initLimits).setSeed

/-- Port of `stop_search` (search.c). -/
def stopSearch (s : Solver) : Solver :=
  { s with limited := {}, terminationFlagged := false, stable := false }

/-- `conflict_limit_hit` (search.c). -/
@[inline] def conflictLimitHit (s : Solver) : Bool :=
  s.limited.conflicts && s.limits.conflicts ≤ s.nConflicts

/-- `decision_limit_hit` (search.c). -/
@[inline] def decisionLimitHit (s : Solver) : Bool :=
  s.limited.decisions && s.limits.decisions ≤ s.stats.decisions

/-- `searching` (search.c). -/
def searching (s : Solver) : Bool :=
  if !s.propagated then true
  else if s.options.probeinit == 0 then true
  else if s.options.eliminateinit == 0 then true
  else !s.conflictLimitHit

/-- Port of `kissat_reducing` (reduce.c). -/
def reducing (s : Solver) : Bool :=
  s.options.reduce != 0 && s.stats.clauses_redundant != 0 &&
    s.nConflicts ≥ s.limits.reduceConflicts

/-- Port of `kissat_reordering` (reorder.c). -/
def reordering (s : Solver) : Bool :=
  if s.options.reorder == 0 then false
  else if !s.stable && s.options.reorder < 2 then false
  else if s.level != 0 then false
  else s.nConflicts ≥ s.limits.reorderConflicts

/-- Port of `kissat_rephasing` (rephase.c). -/
def rephasing (s : Solver) : Bool :=
  s.options.rephase != 0 && s.stable && s.nConflicts > s.limits.rephaseConflicts

/-- Port of `kissat_probing` (probe.c). -/
def probingP (s : Solver) : Bool :=
  if !s.enabled.probe then false
  else if s.last.conflictsReduce == s.nConflicts then false
  else s.limits.probeConflicts < s.nConflicts

/-- Port of `kissat_eliminating` (eliminate.c). -/
def eliminating (s : Solver) : Bool :=
  if !s.enabled.eliminate then false
  else if s.stats.clauses_irredundant == 0 then false
  else if s.last.conflictsReduce == s.nConflicts then false
  else if s.limits.eliminateConflicts > s.nConflicts then false
  else if s.limits.eliminateVariablesEliminate < s.stats.variables_eliminate then true
  else s.limits.eliminateVariablesSubsume < s.stats.variables_subsume

/-- The procedures scheduled by the search loop, and the initial preprocessing. They take the
  invariant `I` of the search loop (erased at runtime): procedures whose loops terminate only because
  of the search invariants need it. Preprocessing runs before the search loop and takes its own
  precondition `preIn` (erased). -/
structure Procedures (I : Solver → Prop) where
  reduce : (s : Solver) → I s → s.reducing = true → UInt32 × Solver
  reorder : (s : Solver) → I s → s.reordering = true → Solver
  rephase : (s : Solver) → I s → s.rephasing = true → Solver
  probe : (s : Solver) → I s → s.probingP = true → UInt32 × Solver
  eliminate : (s : Solver) → I s → s.eliminating = true → UInt32 × Solver
  /-- the precondition of `preprocess` -/
  preIn : Solver → Prop
  preprocess : (s : Solver) → preIn s → UInt32 × Solver
  /-- the invariant gives the precondition of the decision heuristics -/
  decPre : ∀ s, I s → s.asg.unassigned ≠ 0 → DecPre s

/-- `kissat_restarting` without a restart keeps the state. -/
theorem restarting_false {t t' : Solver} (h : t.restarting = (false, t')) : t' = t := by
  unfold restarting at h
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  split at h
  · generalize hT : t.reluctant.triggered = T at h
    obtain ⟨b, r⟩ := T
    simp only [Prod.mk.injEq] at h
    obtain ⟨hb, rfl⟩ := h
    subst hb
    unfold Reluctant.triggered at hT
    split at hT
    · simp only [Prod.mk.injEq] at hT; rw [← hT.2]
    · simp at hT
  · simp only [Prod.mk.injEq] at h; exact h.2.symm

theorem restarting_inv {I : Solver → Prop} {s s' : Solver} {r : Bool} (hr : s.restarting = (r, s'))
    (hf : ¬ r = true) (h : I s) : I s' := by
  have e : r = false := by simpa using hf
  subst e
  rw [restarting_false hr]; exact h

theorem restarting_decPre {s s' : Solver} {r : Bool} (hr : s.restarting = (r, s')) (h : DecPre s) :
    DecPre s' := by
  apply decPre_key _ h
  unfold restarting at hr
  split at hr
  · cases hr; rfl
  split at hr
  · cases hr; rfl
  split at hr
  · cases hr; rfl
  split at hr
  · simp only [Prod.mk.injEq] at hr; obtain ⟨-, rfl⟩ := hr; rfl
  · simp only [Prod.mk.injEq] at hr; obtain ⟨-, rfl⟩ := hr; rfl

/-- The iteration of the `while (!res)` loop in `kissat_search` after a propagation without
  conflict. Returns `some res` to stop the loop (`res` may be 0 for `break`). -/
def searchStepNone {I : Solver → Prop} (P : Procedures I) (s : Solver) (h : I s) : Option UInt32 × Solver :=
  if s.iterating then (none, { s with iterating := false })
  else if hu : s.asg.unassigned == 0 then (some 10, s)
  else if s.terminationFlagged then (some 0, s)
  else if hrd : s.reducing then
    let (res, s) := P.reduce s h hrd
    if res != 0 then (some res, s) else (none, s)
  else if s.switchingSearchMode then (none, s.switchSearchMode)
  else
    have hd : DecPre s := P.decPre s h (by simpa using hu)
    match hr : s.restarting with
    | (r, s') =>
    if hrr : r then (none, s'.restart (restarting_decPre hr hd))
    else
      have h' : I s' := restarting_inv hr hrr h
      if hro : s'.reordering then (none, P.reorder s' h' hro)
      else if hrp : s'.rephasing then (none, P.rephase s' h' hrp)
      else if hpb : s'.probingP then
        let (res, s) := P.probe s' h' hpb
        if res != 0 then (some res, s) else (none, s)
      else if hel : s'.eliminating then
        let (res, s) := P.eliminate s' h' hel
        if res != 0 then (some res, s) else (none, s)
      else if s'.conflictLimitHit then (some 0, s')
      else if s'.decisionLimitHit then (some 0, s')
      else (none, s'.decide (restarting_decPre hr hd))

end Solver
end LeanKissat
