import LeanKissat.Search.Resolve

/-!
Bounded variable elimination (`eliminate.c`).

Counters of kind `METRIC` and `STATISTIC` are not kept. General definitions (`definition.c`) use
the kitten sub-solver of the solver, created by `init_map_and_kitten` before entering dense mode
and released by `reset_map_and_kitten` after resuming sparse mode.
-/

namespace LeanKissat
namespace Solver

/-! ### Connecting the resolvents -/

/-- The loop of `connect_resolvents` (eliminate.c) over the resolvents `res` (separated by
  `INVALID_LIT`) from position `i`; the current resolvent is collected in `solver->clause`. -/
def connectResolventsLoop (res : Array Lit) (i : Nat) (satisfied : Bool) (s : Solver) : Solver :=
  if i < res.size then
    let other := res[i]!
    if other == INVALID_LIT then
      if satisfied then connectResolventsLoop res (i + 1) false { s with clause := s.clause.clear }
      else
        let size := s.clause.size
        if size == 0 then { s with inconsistent := true }
        else if size == 1 then
          let unit := s.clause.get! 0
          connectResolventsLoop res (i + 1) false { s.learnedUnit unit with clause := s.clause.clear }
        else
          let (_, s) := s.newIrredundantClause
          let s := s.updateAfterAddingStack s.clause.toArray
          connectResolventsLoop res (i + 1) false { s with clause := s.clause.clear }
    else if !satisfied then
      let v := s.value other
      if vPos v then connectResolventsLoop res (i + 1) true s
      else if vNeg v then connectResolventsLoop res (i + 1) false s
      else connectResolventsLoop res (i + 1) false { s with clause := s.clause.push other }
    else connectResolventsLoop res (i + 1) satisfied s
  else s
termination_by res.size - i

/-- Port of `connect_resolvents` (eliminate.c). -/
def connectResolvents (s : Solver) (res : Array Lit) : Solver :=
  connectResolventsLoop res 0 false s

/-! ### Removing the clauses of the eliminated variable -/

/-- The loop over the watches of `lit` in `weaken_clauses` (eliminate.c) from position `p`
  (`push`: the clauses are pushed on the extension stack). -/
def weakenLoop (lit : Lit) (push : Bool) (ws : WVec) (p : Nat) (s : Solver) : Solver :=
  if h : p < ws.size then
    let w := ws[p]
    if watchIsBinary w then
      let other := watchLit w
      let s := if push && !vPos (s.value other) then s.weakenBinary lit other else s
      weakenLoop lit push ws (p + 1) (s.eliminateBinary lit other)
    else
      let c := watchRef w
      if s.arena.garbage c then weakenLoop lit push ws (p + 1) s else
      let s := if push && !s.hasTrueLit c 0 then s.weakenClause lit c else s
      weakenLoop lit push ws (p + 1) (s.eliminateClause c lit)
  else s
termination_by ws.size - p

/-- The erased certificates of `eliminate_variable`: `V s idx` at the start gives `W` for the
  clauses of the eliminated literal, which gives the certificate of dense propagation at the flush
  of `weaken_clauses`. -/
structure VarHooks (K : Solver → Nat → Prop) (W : Solver → Lit → Prop) (V : Solver → UInt32 → Prop) : Prop where
  dense : DenseHooks K
  flush : ∀ (s : Solver) (lit : Lit), W s lit →
    let s1 := weakenLoop lit true (s.watchesOf lit) 0 s
    let s2 := s1.modifyWatches lit (fun _ => WVec.empty)
    let optimize := s2.options.incremental == 0
    let negWatches := s2.watchesOf (NOT lit)
    let s3 := weakenLoop (NOT lit) (!optimize) negWatches 0 s2
    let s4 := if optimize && negWatches.size != 0 then s3.weakenUnit (NOT lit) else s3
    KAt K (s4.modifyWatches (NOT lit) (fun _ => WVec.empty))
  gen : ∀ (s : Solver) (idx : UInt32), V s idx → GRCert (s.setVarFlag idx VarFlags.eliminate false) idx
  weak : ∀ (s : Solver) (idx : UInt32) (lit : Lit) (res : Array Lit) (t : Solver), V s idx →
    ∀ hc, (s.setVarFlag idx VarFlags.eliminate false).generateResolvents idx hc = (some (lit, res), t) →
    (!(t.connectResolvents res).inconsistent) = true → W (t.connectResolvents res) lit

/-- Port of `weaken_clauses` (eliminate.c). -/
def weakenClauses {K : Solver → Nat → Prop} {W : Solver → Lit → Prop} {V : Solver → UInt32 → Prop}
    (hk : VarHooks K W V) (s0 : Solver) (lit : Lit) (hs : W s0 lit) : Solver :=
  let notLit := NOT lit
  let s := weakenLoop lit true (s0.watchesOf lit) 0 s0
  let s := s.modifyWatches lit (fun _ => WVec.empty)
  let optimize := s.options.incremental == 0
  let negWatches := s.watchesOf notLit
  let s := weakenLoop notLit (!optimize) negWatches 0 s
  let s := if optimize && negWatches.size != 0 then s.weakenUnit notLit else s
  let s := s.modifyWatches notLit (fun _ => WVec.empty)
  s.flushUnitsWhileConnected hk.dense (hk.flush s0 lit hs)

/-! ### Rounds -/

/-- Port of `try_to_eliminate_all_variables_again` (eliminate.c). -/
def tryToEliminateAllVariablesAgain (s : Solver) : Solver :=
  let s := (List.range s.vars.toNat).foldl
    (fun s i => s.setVarFlag (UInt32.ofNat i) VarFlags.eliminate true) s
  { s with limits := { s.limits with eliminateVariablesEliminate := 0 } }

/-- Port of `set_next_elimination_bound` (eliminate.c). -/
def setNextEliminationBound (s : Solver) (complete : Bool) : Solver :=
  let maxBound : UInt32 := UInt32.ofNat s.options.eliminatebound
  let current := s.bounds.eliminateAdditionalClauses
  if !complete then s
  else if current == maxBound then
    let s := { s with limits := { s.limits with
      eliminateVariablesEliminate := s.stats.variables_eliminate
      eliminateVariablesSubsume := s.stats.variables_subsume } }
    { s with bounds := { s.bounds with eliminateMaxBoundCompleted := s.bounds.eliminateMaxBoundCompleted + 1 } }
  else
    let next := if current == 0 then 1 else min (2 * current) maxBound
    let s := { s with bounds := { s.bounds with eliminateAdditionalClauses := next } }
    s.tryToEliminateAllVariablesAgain

/-- Port of `can_eliminate_variable` (eliminate.c). -/
@[inline] def canEliminateVariable (s : Solver) (idx : UInt32) : Bool :=
  let f := s.varFlags idx
  f &&& VarFlags.active != 0 && f &&& VarFlags.eliminate != 0

/-- Port of `eliminate_variable` (eliminate.c). -/
def eliminateVariable {K : Solver → Nat → Prop} {W : Solver → Lit → Prop} {V : Solver → UInt32 → Prop}
    (hk : VarHooks K W V) (s0 : Solver) (idx : UInt32) (hs : V s0 idx) : Bool × Solver :=
  let s := s0.setVarFlag idx VarFlags.eliminate false
  match hg : s.generateResolvents idx (hk.gen s0 idx hs) with
  | (none, s) => (false, s)
  | (some (lit, res), s) =>
    let s := s.connectResolvents res
    let s := if hc : !s.inconsistent then s.weakenClauses hk lit (hk.weak s0 idx lit res _ hs _ hg hc) else s
    let s := INC! s eliminated
    (true, s.markEliminatedVariable idx)

/-- Port of `schedule_variables` (eliminate.c). -/
def scheduleVariables (s : Solver) : Solver :=
  let s := { s with schedule := s.schedule.resize s.vars.toNat }
  (List.range s.vars.toNat).foldl (fun s i =>
    let idx := UInt32.ofNat i
    let f := s.varFlags idx
    if f &&& VarFlags.active == 0 then s
    else if f &&& VarFlags.eliminate == 0 then s
    else s.updateAfterRemovingVariable idx) s

/-- The measure of the elimination loop, first component: the free trail slots plus the
  variables that are not eliminated. -/
def elimSlots (s : Solver) : Nat :=
  s.vars.toNat - s.asg.trail.size +
    (List.range s.vars.toNat).countP (fun v => s.flags.get! v &&& VarFlags.eliminated == 0)

/-- The measure of the elimination loop, second component: the live large clauses. -/
def liveClauses (s : Solver) : Nat :=
  (s.arena.chain 0 s.arena.sizeWards).countP (fun r => !s.arena.garbage r)

/-- The measure of the elimination loop, ordered lexicographically (`MLt`): every iteration
  pops a variable from the schedule (third component), an attempt to eliminate a variable does not
  increase the measure (`ElimLe`, proof in `Proofs/ElimMeasure.lean`). -/
def elimMeasure (s : Solver) : Nat × Nat × Nat :=
  (if s.inconsistent then 0 else s.elimSlots, s.liveClauses, s.schedule.sizeHeap)

/-- The non-strict lexicographic order of `elimMeasure`. -/
def ElimLe (a b : Nat × Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 ≤ b.2.2)))

/-- The strict lexicographic order of `elimMeasure` (the order of `termination_by`). -/
abbrev MLt (a b : Nat × Nat × Nat) : Prop := Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) a b

/-- Popping from the non-empty schedule decreases the measure. -/
theorem elimMeasure_pop {s : Solver} (h1 : ¬ (s.inconsistent || s.schedule.isEmpty) = true) :
    MLt (elimMeasure { s with schedule := s.schedule.popMax.2 }) (elimMeasure s) := by
  have hne : 0 < s.schedule.stack.size := by
    have : s.schedule.isEmpty = false := by cases e : s.schedule.isEmpty <;> simp_all
    unfold Heap.isEmpty at this; simp at this; omega
  have e := Heap.size_popMax s.schedule hne
  unfold elimMeasure
  apply Prod.Lex.right
  apply Prod.Lex.right
  show s.schedule.popMax.2.stack.size < s.schedule.stack.size
  omega

theorem mle_lex {a b c : Nat × Nat × Nat} (h1 : ElimLe a b) (h2 : MLt b c) (h3 : b.1 = c.1 ∧ b.2.1 = c.2.1) :
    MLt a c := by
  obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b; obtain ⟨c1, c2, c3⟩ := c
  simp only at h3; obtain ⟨rfl, rfl⟩ := h3
  unfold ElimLe at h1; simp only at h1
  rcases h2 with _ | ⟨_, h2⟩
  · omega
  rcases h2 with _ | ⟨_, h2⟩
  · omega
  rcases h1 with h1 | ⟨rfl, h1 | ⟨rfl, h1⟩⟩
  · exact Prod.Lex.left _ _ h1
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ h1)
  · exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))

/-- The erased certificates of the elimination loop: the loop invariant `Lp` gives `V` for
  the eliminated variable and the certificate of dense propagation at the flush after it, is kept
  by the steps, and an attempt to eliminate a variable does not increase `elimMeasure` (`dec`). -/
structure LoopHooks (K : Solver → Nat → Prop) (W : Solver → Lit → Prop) (V : Solver → UInt32 → Prop)
    (Lp : Solver → Prop) : Prop where
  var : VarHooks K W V
  sched : ∀ (s : Solver) (h : Heap), Lp s → Lp { s with schedule := h }
  v : ∀ (s : Solver) (idx : UInt32), Lp s → ¬ s.inconsistent = true → s.canEliminateVariable idx = true → V s idx
  flush : ∀ (s : Solver) (idx : UInt32) (h : Lp s) (hi : ¬ s.inconsistent = true) (hc : s.canEliminateVariable idx = true),
    ¬ (s.eliminateVariable var idx (v s idx h hi hc)).2.inconsistent = true →
    KAt K (s.eliminateVariable var idx (v s idx h hi hc)).2
  next : ∀ (s : Solver) (idx : UInt32) (h : Lp s) (hi : ¬ s.inconsistent = true) (hc : s.canEliminateVariable idx = true)
    (hi2 : ¬ (s.eliminateVariable var idx (v s idx h hi hc)).2.inconsistent = true),
    Lp ((s.eliminateVariable var idx (v s idx h hi hc)).2.flushUnitsWhileConnected var.dense (flush s idx h hi hc hi2))
  dec : ∀ (s : Solver) (idx : UInt32) (h : Lp s) (hi : ¬ s.inconsistent = true) (hc : s.canEliminateVariable idx = true)
    (hi2 : ¬ (s.eliminateVariable var idx (v s idx h hi hc)).2.inconsistent = true),
    ElimLe (elimMeasure ((s.eliminateVariable var idx (v s idx h hi hc)).2.flushUnitsWhileConnected var.dense
      (flush s idx h hi hc hi2))) (elimMeasure s)

theorem bool_of_not_not {b : Bool} (h : ¬ (!b) = true) : b = true := by cases b <;> simp_all

theorem not_left_of_or {a b : Bool} (h : ¬ (a || b) = true) : ¬ a = true := fun e => h (by rw [e]; rfl)

/-- The body of the elimination loop of a round of `eliminate_variables` (eliminate.c), with the
  rest of the loop `loop` (inlined into `elimLoop`), called on states of smaller measure. -/
@[inline] def elimLoopStep {K : Solver → Nat → Prop} {W : Solver → Lit → Prop} {V : Solver → UInt32 → Prop}
    {Lp : Solver → Prop} (hk : LoopHooks K W V Lp) (limit : UInt64) (complete : Bool) (eliminated : Nat)
    (s : Solver) (hs : Lp s)
    (loop : Bool → Nat → (t : Solver) → Lp t → MLt (elimMeasure t) (elimMeasure s) → Bool × Nat × Solver) :
    Bool × Nat × Solver :=
  if h1 : s.inconsistent || s.schedule.isEmpty then (complete, eliminated, s)
  else if s.terminationFlagged then (false, eliminated, s) else
  let p := s.schedule.popMax
  let idx := p.1
  let s1 := { s with schedule := p.2 }
  have hs1 : Lp s1 := hk.sched _ p.2 hs
  have hi : ¬ s1.inconsistent = true := not_left_of_or h1
  have hlt : MLt (elimMeasure s1) (elimMeasure s) := elimMeasure_pop h1
  if hce : !s1.canEliminateVariable idx then loop complete eliminated s1 hs1 hlt
  else if s1.stats.eliminate_resolutions > limit then (false, eliminated, s1) else
  have hce : s1.canEliminateVariable idx = true := bool_of_not_not hce
  let R := s1.eliminateVariable hk.var idx (hk.v s1 idx hs1 hi hce)
  let s' := R.2
  let eliminated := if R.1 then eliminated + 1 else eliminated
  if hi2 : s'.inconsistent then (complete, eliminated, s') else
  loop complete eliminated (s'.flushUnitsWhileConnected hk.var.dense (hk.flush s1 idx hs1 hi hce hi2))
    (hk.next s1 idx hs1 hi hce hi2) (mle_lex (hk.dec s1 idx hs1 hi hce hi2) hlt ⟨rfl, rfl⟩)

/-- The elimination loop of a round of `eliminate_variables` (eliminate.c): whether the round is
  still complete and the number of eliminated variables. It terminates on `elimMeasure`. -/
def elimLoop {K : Solver → Nat → Prop} {W : Solver → Lit → Prop} {V : Solver → UInt32 → Prop} {Lp : Solver → Prop}
    (hk : LoopHooks K W V Lp) (limit : UInt64) (complete : Bool) (eliminated : Nat) (s : Solver) (hs : Lp s) :
    Bool × Nat × Solver :=
  elimLoopStep hk limit complete eliminated s hs (fun c e t ht _ => elimLoop hk limit c e t ht)
termination_by elimMeasure s
decreasing_by assumption

/-- The erased certificates of the rounds of `eliminate_variables`: the round invariant `R`
  gives `F` for forward subsumption, the certificate of dense propagation at the flush after it,
  the invariant `Lp` of the elimination loop, and is restored after the loop. -/
structure RoundHooks (K : Solver → Nat → Prop) (C : Solver → Ref → Prop) (L : Array Ref → Nat → Nat → Solver → Prop)
    (A D F : Solver → Prop) (W : Solver → Lit → Prop) (V : Solver → UInt32 → Prop) (Lp R : Solver → Prop) : Prop where
  fsde : FsdeHooks K C L A D F
  loop : LoopHooks K W V Lp
  f : ∀ (s : Solver), R s → F s
  fflush : ∀ (s : Solver) (h : R s),
    let t := (s.forwardSubsumeDuringElimination fsde (f s h)).2
    ¬ t.inconsistent = true →
    KAt K { t.flushLargeConnected.connectIrredundantLargeClauses with propagate := s.propagate }
  fstart : ∀ (s : Solver) (h : R s) (hi : ¬ (s.forwardSubsumeDuringElimination fsde (f s h)).2.inconsistent = true),
    let t := (s.forwardSubsumeDuringElimination fsde (f s h)).2
    let u := ({ t.flushLargeConnected.connectIrredundantLargeClauses with propagate := s.propagate } : Solver).flushUnitsWhileConnected
      loop.var.dense (fflush s h hi)
    ¬ u.inconsistent = true → Lp u.scheduleVariables
  nstart : ∀ (s : Solver), R s → Lp s.connectIrredundantLargeClauses.scheduleVariables
  next : ∀ (limit : UInt64) (c0 : Bool) (t : Solver) (h : Lp t),
    let u := (elimLoop loop limit c0 0 t h).2.2
    ¬ (if !u.inconsistent then u.flushLargeConnected.denseCollect else u).inconsistent = true →
    R { (if !u.inconsistent then u.flushLargeConnected.denseCollect else u) with
      schedule := (if !u.inconsistent then u.flushLargeConnected.denseCollect else u).schedule.release }

/-- The start of a round of `eliminate_variables` (eliminate.c), up to the scheduling: `.inl` is
  the inconsistent state after forward subsumption, `.inr` carries the certificate of the
  elimination loop (erased). -/
@[inline] def elimRoundStart {K : Solver → Nat → Prop} {C : Solver → Ref → Prop}
    {L : Array Ref → Nat → Nat → Solver → Prop} {A D F : Solver → Prop} {W : Solver → Lit → Prop}
    {V : Solver → UInt32 → Prop} {Lp R : Solver → Prop} (hk : RoundHooks K C L A D F W V Lp R) (forward : Bool)
    (s : Solver) (hs : R s) : Solver ⊕ { p : Bool × Solver // Lp p.2.scheduleVariables } :=
  if forward then
    let propagate := s.propagate
    let q := s.forwardSubsumeDuringElimination hk.fsde (hk.f s hs)
    let complete := q.1
    let t := q.2
    if hi : t.inconsistent then .inl t else
    let t := t.flushLargeConnected
    let t := t.connectIrredundantLargeClauses
    let t := { t with propagate := propagate }
    let t := t.flushUnitsWhileConnected hk.loop.var.dense (hk.fflush s hs hi)
    if hi2 : t.inconsistent then .inl t else .inr ⟨(complete, t), hk.fstart s hs hi hi2⟩
  else .inr ⟨(true, s.connectIrredundantLargeClauses), hk.nstart s hs⟩

/-- The rounds of `eliminate_variables` (eliminate.c) after round `round` (C: `int round`, at most
  `rounds`). `rounds` is `GET_OPTION (eliminaterounds)`, read once (the options do not change during
  elimination). The test `round == GET_OPTION (eliminaterounds)` bounds the rounds. -/
def elimRounds {K : Solver → Nat → Prop} {C : Solver → Ref → Prop} {L : Array Ref → Nat → Nat → Solver → Prop}
    {A D F : Solver → Prop} {W : Solver → Lit → Prop} {V : Solver → UInt32 → Prop} {Lp R : Solver → Prop}
    (hk : RoundHooks K C L A D F W V Lp R) (limit : UInt64) (forward : Bool) (rounds round : UInt32) (s : Solver)
    (hs : R s) : Solver :=
  -- `round + 1` is the current round (C: `round++`)
  match elimRoundStart hk forward s hs with
  | .inl s => s
  | .inr ⟨(complete, s), hl⟩ =>
    let s := s.scheduleVariables
    let q := elimLoop hk.loop limit complete 0 s hl
    let eliminated := q.2.1
    let s := q.2.2
    let complete := if eliminated != 0 then false else q.1
    let s := if !s.inconsistent then s.flushLargeConnected.denseCollect else s
    if hi : s.inconsistent then s else
    let s := { s with schedule := s.schedule.release }
    if complete then s
    else if h : round + 1 == rounds then s
    else if s.stats.eliminate_resolutions > limit then s
    else if s.terminationFlagged then s
    else elimRounds hk limit forward rounds (round + 1) s (hk.next limit _ _ hl hi)
termination_by (rounds - (round + 1)).toNat
decreasing_by
  have h' : (round + 1).toNat ≠ rounds.toNat := fun e => h (by simp [UInt32.toNat_inj.mp e])
  simp only [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_one] at h' ⊢
  have := UInt32.toNat_lt rounds; have := UInt32.toNat_lt round
  omega

/-- Port of `eliminate_variables` (eliminate.c). -/
def eliminateVariables {K : Solver → Nat → Prop} {C : Solver → Ref → Prop} {L : Array Ref → Nat → Nat → Solver → Prop}
    {A D F : Solver → Prop} {W : Solver → Lit → Prop} {V : Solver → UInt32 → Prop} {Lp R : Solver → Prop}
    (hk : RoundHooks K C L A D F W V Lp R) (s : Solver) (hs : R s) : Solver :=
  let limit := s.effortLimit s.stats.eliminate_resolutions s.options.eliminateeffort
  let s := elimRounds hk limit (s.options.forward != 0) (UInt32.ofNat s.options.eliminaterounds) 0 s hs
  let remain := s.schedule.sizeHeap
  let s := { s with schedule := s.schedule.release }
  if s.inconsistent then s else
  -- C: `!remain && !last_round_eliminated`, where `last_round_eliminated` is the variable of the
  -- function (always zero), not the one of the rounds
  let complete := remain == 0
  let s := s.setNextEliminationBound complete
  if complete then s else
  (List.range s.vars.toNat).foldl (fun s i => s.setVarFlag (UInt32.ofNat i) VarFlags.eliminate false) s

/-- `UPDATE_CONFLICT_LIMIT (eliminate, eliminations, NLOG2N, true)` (eliminate.c). -/
def updateEliminateLimit (s : Solver) : Solver :=
  if s.inconsistent then s else
  let delta := s.updateConflictLimitDelta s.options.eliminateint s.stats.eliminations (kNlogpown · 2) true
    -- CLAMP: `eliminateint ≥ 10`, `nlog2n (eliminations) ≥ 1` and `scale_delta` scales by at least 25
    (UInt64.ofNat s.options.eliminateint)
  let (lim, s) := s.conflictsPlus delta
  { s with limits := { s.limits with eliminateConflicts := lim } }

/-- Port of `init_map_and_kitten` (eliminate.c): with general definitions, a new kitten embedded
  in the solver (`kitten_embedded`). -/
def initMapAndKitten (s : Solver) : Solver :=
  if s.options.definitions == 0 then s else
  { s with kitten := ⟨Kitten.kittenEmbedded s.kittenEmbedding, Kitten.KInv.kittenEmbedded _⟩ }

/-- Port of `reset_map_and_kitten` (eliminate.c): `kitten_release` and `solver->kitten = 0`; here
  a fresh kitten replaces the kitten. DEVIATION: if kitten ran out of resources (its flag
  `outOfResources`, see `Kitten.lean`), the solver is out of resources as well, so that the run
  ends with `unknown`. -/
def resetMapAndKitten (s : Solver) : Solver :=
  let s := if s.kitten.1.outOfResources then { s with outOfResources := true } else s
  { s with kitten := default }

/-- The erased certificates of `kissat_eliminate`: `Pe` at the start gives `Pc` for
  `eliminate`, which gives the certificate of the backtrack, the round invariant `R` in dense mode
  and the certificate of the propagation after resuming the sparse mode. -/
structure ElimHooks (K : Solver → Nat → Prop) (C : Solver → Ref → Prop) (L : Array Ref → Nat → Nat → Solver → Prop)
    (A D F : Solver → Prop) (W : Solver → Lit → Prop) (V : Solver → UInt32 → Prop) (Lp R Pc Pe : Solver → Prop) :
    Prop where
  round : RoundHooks K C L A D F W V Lp R
  bpre : ∀ (s : Solver), Pc s → BpftPre s
  core : ∀ (s : Solver) (h : Pc s), ¬ (s.backtrackPropagateAndFlushTrail (bpre s h)).notPorted = true →
    R { (s.backtrackPropagateAndFlushTrail (bpre s h)).initMapAndKitten.flushLargeWatches with watching := false }
  resume : ∀ (s : Solver) (h : Pc s) (hn : ¬ (s.backtrackPropagateAndFlushTrail (bpre s h)).notPorted = true),
    ResumeElimPre
      ({ (s.backtrackPropagateAndFlushTrail (bpre s h)).initMapAndKitten.flushLargeWatches with
        watching := false }.eliminateVariables round (core s h hn))
  elim : ∀ (s : Solver), Pe s → Pc (INC! s eliminations)

/-- Port of `eliminate` (eliminate.c). -/
def eliminateCore {K : Solver → Nat → Prop} {C : Solver → Ref → Prop} {L : Array Ref → Nat → Nat → Solver → Prop}
    {A D F : Solver → Prop} {W : Solver → Lit → Prop} {V : Solver → UInt32 → Prop} {Lp R Pc Pe : Solver → Prop}
    (hk : ElimHooks K C L A D F W V Lp R Pc Pe) (s0 : Solver) (hs : Pc s0) : Solver :=
  let s := s0.backtrackPropagateAndFlushTrail (hk.bpre s0 hs)
  -- C asserts `!solver->inconsistent`: a conflict of this propagation (impossible in C) stops the
  -- port (`notPorted`), as after the same call in `reduce`
  if hn : s.notPorted then s else
  let s := s.initMapAndKitten
  -- `kissat_enter_dense_mode (solver, 0)`
  let s := s.flushLargeWatches
  let s := { s with watching := false }
  let s := s.eliminateVariables hk.round (hk.core s0 hs hn)
  let s := s.resumeSparseModeElim (by exact hk.resume s0 hs hn)
  s.resetMapAndKitten

/-- Port of `kissat_eliminate` (eliminate.c). -/
def eliminate {K : Solver → Nat → Prop} {C : Solver → Ref → Prop} {L : Array Ref → Nat → Nat → Solver → Prop}
    {A D F : Solver → Prop} {W : Solver → Lit → Prop} {V : Solver → UInt32 → Prop} {Lp R Pc Pe : Solver → Prop}
    (hk : ElimHooks K C L A D F W V Lp R Pc Pe) (s : Solver) (hs : Pe s) : UInt32 × Solver :=
  let s' := INC! s eliminations
  let s' := s'.eliminateCore hk (hk.elim s hs)
  let s' := s'.classify
  let s' := s'.updateEliminateLimit
  let s' := { s' with last := { s'.last with ticksEliminate := s'.stats.search_ticks } }
  -- after a failed check the result is `unknown`
  (if s'.inconsistent && !s'.notPorted then 20 else 0, s')

end Solver
end LeanKissat
