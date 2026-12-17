import LeanKissat.Search.Probe
import LeanKissat.Search.Fastel

/-!
Initial preprocessing (`preprocess.c`): the initial propagation (`propinitially.c`), the initial
sparse collection (`collect.c`) and the preprocessing rounds of initial probing (`probe.c`) and
fast variable elimination (`fastel.c`, in `Fastel.lean`). Initial probing runs congruence closure
(`congruence.c`, in `CongruenceMain.lean`), the binary clause backbone (`backbone.c`), sweeping
(`sweep.c`, in `Sweep.lean`), substitution (`substitute.c`, in `Substitute.lean`) and
factorization (`factor.c`, in `Factor.lean`). When a technique runs out of resources, the solver
stops with `unknown` (`outOfResources`) and the techniques after it are skipped (`unlessOOR`).

Counters of kind `METRIC` and `STATISTIC` are not kept (as everywhere in the port); only the
`COUNTER`s that steer the search are.
-/
namespace LeanKissat
namespace Solver

/-! ### `propinitially.c` -/

/-- `update_initial_propagation_statistics` (propinitially.c). -/
def updateInitialPropagationStatistics (s : Solver) (savedPropagate : Nat) : Solver :=
  let propagated := UInt64.ofNat (s.propagate - savedPropagate)
  -- ticks: STATISTIC
  ADD! s propagations propagated

/-- `kissat_initially_propagate` (propinitially.c) up to the analysis: `initially_propagate`, its
  statistics and `kissat_update_conflicts_and_trail (solver, conflict, true)`. The propagation of a
  literal (`initially_propagate_literal`) is `proplit.h` instantiated as for the search
  (`searchPropagateLoop`); only the statistics differ from `kissat_search_propagate`. -/
def initialPropagation (s : Solver) (h : PropPre none s) : Solver × Option CRef :=
  let s := { s with ticks := 0 }
  let saved := s.propagate
  let (s, conflict, i) := searchPropagateLoop s s.propagate h
  let s := { s with propagate := i }
  let s := s.updateInitialPropagationStatistics saved
  let s := s.updateConflictsAndTrail conflict true true
  (s, conflict)

/-- Port of `kissat_initially_propagate` (propinitially.c): `false` after a conflict. The conflict
  is on the root level, so the solver is inconsistent and `kissat_analyze` returns 20 at once, as C
  asserts. The certificate of the analysis is erased. -/
def initiallyPropagate (s : Solver) (h : PropPre none s)
    (ha : ∀ c, (s.initialPropagation h).2 = some c → AnaPre (s.initialPropagation h).1 c) : Bool × Solver :=
  match hc : (s.initialPropagation h).2 with
  | none => (true, (s.initialPropagation h).1)
  | some c => (false, ((s.initialPropagation h).1.analyze c (ha c hc)).2)

/-! ### `collect.c` -/

/-- Port of `kissat_initial_sparse_collect` (collect.c). When compacting, the queue is a chain from
  `first` (erased). -/
def initialSparseCollect (s : Solver) (hk : CollectHooks)
    (h : (s.options.compact != 0) = true → Queue.ChainPre s.queue.next s.queue.first) : Solver :=
  -- REPORT: output only
  if s.stats.units != 0 then s.sparseCollect (s.options.compact != 0) 0 hk h else s

/-! ### The steps of the preprocessing rounds -/

/-- `if (GET_OPTION (preprocesscongruence)) kissat_congruence (solver)` (probe.c), with its result
  (`false` when it does not run). -/
def congIf (s : Solver) (h : s.outOfResources = false → CongPre s) : Bool × Solver :=
  if s.options.preprocesscongruence != 0 then congStepB s h else (false, s)

/-- `if (GET_OPTION (preprocessweep)) kissat_sweep (solver)` (probe.c), with its result (`false`
  when it does not run). -/
def sweepIf (s : Solver) (h : s.outOfResources = false → SweepPre s) : Bool × Solver :=
  if s.options.preprocessweep != 0 then
    if hn : s.outOfResources then (false, s) else s.sweep (h (by simpa using hn))
  else (false, s)

/-- `if (GET_OPTION (preprocessfactor)) kissat_factor (solver)` (probe.c). -/
def factorIf (s : Solver) (h : s.outOfResources = false → FactorPre s) : Solver :=
  if s.options.preprocessfactor != 0 then facStep s h else s

/-- `if (GET_OPTION (fastel)) kissat_fast_variable_elimination (solver)` (preprocess.c), unless
  stopped. -/
def fastelIf (s : Solver) (h : s.outOfResources = false → FastelPre s) : Solver :=
  if s.options.fastel != 0 then
    if hn : s.outOfResources then s else s.fastVariableElimination (h (by simpa using hn))
  else s

/-- The end of `kissat_probe_initially` (probe.c). -/
def probeInitiallyFinish (s : Solver) : Solver := { s with probing := false }

/-- The certificates of `kissat_preprocess` on an unflagged state `s` (erased): those of the initial
  propagation and of its analysis, and on the state after a conflict-free initial propagation, the
  queue for the compacting collection, the bound of the rounds (`preprocessrounds ≥ 1`) and the
  invariant `J` of the rounds after the collection. -/
structure PreEntry (J : Solver → Prop) (s : Solver) : Prop where
  prop : PropPre none s
  ana : ∀ c, (s.initialPropagation prop).2 = some c → AnaPre (s.initialPropagation prop).1 c
  coll : ∀ t, s.initiallyPropagate prop ana = (true, t) →
    (t.options.compact != 0) = true → Queue.ChainPre t.queue.next t.queue.first
  rounds : ∀ t, s.initiallyPropagate prop ana = (true, t) → 1 ≤ t.options.preprocessrounds
  start : ∀ t, s.initiallyPropagate prop ana = (true, t) → ∀ (hk : CollectHooks) hc,
    J (({ t with preprocessing := true } : Solver).initialSparseCollect hk hc)

/-- The invariants of preprocessing (erased): `J0` on entry and `J` at the start of a round and
  between the techniques of initial probing. They give the certificates of the entry (`PreEntry`),
  of substitution (`Ks`) and of the backbone computation (`Kb`), and are kept by every technique. -/
structure PreHooks (J0 J : Solver → Prop) (Kb : Solver → Array Lit → Nat → Array Lit → Prop)
    (Ks Kr Ke : Solver → Prop) : Prop where
  hk : CollectHooks
  entry : ∀ s, J0 s → (s.overflowed || s.outOfResources) = false → PreEntry J s
  start : ∀ t, J t → J t.probeStart
  congPre : ∀ t, J t → t.outOfResources = false → CongPre t
  cong : ∀ t (ht : J t), J (congIf t (congPre t ht)).2
  hsub : SubstHooks Ks Kr Ke
  subPre : ∀ t, J t → t.outOfResources = false → Ks t
  subst : ∀ complete t (ht : J t), J (substStep hsub complete t (subPre t ht))
  hbb : BBHooks Kb
  bbPre : ∀ t, J t → BBPre Kb t
  bbKeep : ∀ t (hb : BBPre Kb t), J t → J (bbStep hbb t hb)
  swPre : ∀ t, J t → t.outOfResources = false → SweepPre t
  sweep : ∀ t (ht : J t), J (sweepIf t (swPre t ht)).2
  facPre : ∀ t, J t → t.outOfResources = false → FactorPre t
  factor : ∀ t (ht : J t), J (factorIf t (facPre t ht))
  finish : ∀ t, J t → J t.probeInitiallyFinish
  fastelPre : ∀ t, J t → t.outOfResources = false → FastelPre t
  fastel : ∀ t (ht : J t), J (fastelIf t (fastelPre t ht))

variable {J0 J : Solver → Prop} {Kb : Solver → Array Lit → Nat → Array Lit → Prop} {Ks Kr Ke : Solver → Prop}

/-- `kissat_substitute (solver, complete)` (probe.c) when `b` holds. -/
def substIf (H : PreHooks J0 J Kb Ks Kr Ke) (b complete : Bool) (s : Solver) (h : J s) : Solver :=
  if b then substStep H.hsub complete s (H.subPre s h) else s

theorem substIf_J (H : PreHooks J0 J Kb Ks Kr Ke) (b complete : Bool) (s : Solver) (h : J s) :
    J (substIf H b complete s h) := by
  unfold substIf
  split
  · exact H.subst complete s h
  · exact h

/-- `if (GET_OPTION (preprocessbackbone)) kissat_binary_clauses_backbone (solver)` (probe.c). -/
def bbIf (H : PreHooks J0 J Kb Ks Kr Ke) (s : Solver) (h : J s) : Solver :=
  if s.options.preprocessbackbone != 0 then bbStep H.hbb s (H.bbPre s h) else s

theorem bbIf_J (H : PreHooks J0 J Kb Ks Kr Ke) (s : Solver) (h : J s) : J (bbIf H s h) := by
  unfold bbIf
  split
  · exact H.bbKeep s _ h
  · exact h

/-- Port of `kissat_probe_initially` and `probe_initially` (probe.c). Substitution runs with
  `complete` after a congruence closure or a sweep that found equivalences, otherwise once at the
  end (`substitute_at_the_end`). The result of `kissat_probe_initially` is not used
  (`kissat_preprocess`). -/
def probeInitially (H : PreHooks J0 J Kb Ks Kr Ke) (s : Solver) (h : J s) : Solver :=
  -- INC (probings), solver->probing = true; START (probe) and kissat_phase: profiling and output only
  let s1 := s.probeStart
  have h1 := H.start s h
  let r2 := congIf s1 (H.congPre s1 h1)
  have h2 := H.cong s1 h1
  let s3 := substIf H r2.1 true r2.2 h2
  have h3 := substIf_J H r2.1 true r2.2 h2
  let s4 := bbIf H s3 h3
  have h4 := bbIf_J H s3 h3
  let r5 := sweepIf s4 (H.swPre s4 h4)
  have h5 := H.sweep s4 h4
  let s6 := substIf H r5.1 true r5.2 h5
  have h6 := substIf_J H r5.1 true r5.2 h5
  let substituteAtTheEnd := !r2.1 && !r5.1
  let s7 := substIf H substituteAtTheEnd false s6 h6
  have h7 := substIf_J H substituteAtTheEnd false s6 h6
  (factorIf s7 (H.facPre s7 h7)).probeInitiallyFinish

theorem probeInitially_J (H : PreHooks J0 J Kb Ks Kr Ke) (s : Solver) (h : J s) :
    J (probeInitially H s h) :=
  H.finish _ (H.factor _ (substIf_J H _ false _ _))

/-- `if (GET_OPTION (preprocessprobe)) kissat_probe_initially (solver)` (preprocess.c). -/
def probeInitiallyIf (H : PreHooks J0 J Kb Ks Kr Ke) (s : Solver) (h : J s) : Solver :=
  if s.options.preprocessprobe != 0 then probeInitially H s h else s

theorem probeInitiallyIf_J (H : PreHooks J0 J Kb Ks Kr Ke) (s : Solver) (h : J s) :
    J (probeInitiallyIf H s h) := by
  unfold probeInitiallyIf
  split
  · exact probeInitially_J H s h
  · exact h

/-- One preprocessing round of `kissat_preprocess` (preprocess.c). -/
def preprocessRound (H : PreHooks J0 J Kb Ks Kr Ke) (s : Solver) (h : J s) : Solver :=
  fastelIf (probeInitiallyIf H s h) (H.fastelPre _ (probeInitiallyIf_J H s h))

theorem preprocessRound_J (H : PreHooks J0 J Kb Ks Kr Ke) (s : Solver) (h : J s) :
    J (preprocessRound H s h) :=
  H.fastel _ (probeInitiallyIf_J H s h)

/-- The preprocessing rounds of `kissat_preprocess` (preprocess.c) from round `round` on, at most
  `maxRounds` (`preprocessrounds`). The loop ends on inconsistency, on termination, after the last
  round, or after a round that changed neither the number of active variables nor
  `BINIRR_CLAUSES`. The messages are output only. -/
def preprocessRounds (H : PreHooks J0 J Kb Ks Kr Ke) (s : Solver) (h : J s) (round maxRounds : Nat)
    (hr : round ≤ maxRounds) : Solver :=
  if s.inconsistent then s
  -- TERMINATED (preprocess_terminated_1)
  else if s.terminationFlagged then s
  else
    let variablesBefore := s.active
    let clausesBefore := s.binirrClauses
    let s' := preprocessRound H s h
    let variablesAfter := s'.active
    let clausesAfter := s'.binirrClauses
    if hm : round = maxRounds then s'
    else if variablesBefore == variablesAfter && clausesBefore == clausesAfter then s'
    else preprocessRounds H s' (preprocessRound_J H s h) (round + 1) maxRounds (by omega)
termination_by maxRounds - round

/-- The end of `kissat_preprocess` (preprocess.c): `solver->preprocessing = false` and the result;
  when out of resources it is `unknown`. -/
def preprocessFinish (s : Solver) : UInt32 × Solver :=
  let s := { s with preprocessing := false }
  -- STOP (preprocess), REPORT and the messages: profiling and output only
  (if s.inconsistent && !s.outOfResources then 20 else 0, s)

/-- Port of `kissat_preprocess` (preprocess.c); `h` is the invariant on entry (erased). -/
def preprocess (H : PreHooks J0 J Kb Ks Kr Ke) (s : Solver) (h : J0 s) : UInt32 × Solver :=
  -- a flagged state (`unknown`) is left alone
  if hf : s.overflowed || s.outOfResources then (0, s) else
  have he := H.entry s h (by simpa using hf)
  match hp : s.initiallyPropagate he.prop he.ana with
  | (false, t) => (20, t)
  | (true, t) =>
    -- START (preprocess), REPORT and the messages: profiling and output only
    let t1 := { t with preprocessing := true }
    let maxRounds := t1.options.preprocessrounds
    let t2 := t1.initialSparseCollect H.hk (he.coll t hp)
    preprocessFinish (preprocessRounds H t2 (he.start t hp H.hk (he.coll t hp)) 1 maxRounds (he.rounds t hp))

end Solver
end LeanKissat
