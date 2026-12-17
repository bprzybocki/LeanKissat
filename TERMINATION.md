# Termination of Kissat's search loop (`search.c: kissat_search`)

## Verdict
The outer CDCL loop **terminates mathematically**, assuming
(a) all inner procedures terminate (each probe/eliminate sub-procedure, walk, etc. —
audited separately, they are effort/ticks/rounds bounded),
(b) the chronological-backtracking propagation invariant (Möhle & Biere, SAT'19) holds
for Kissat's propagation code (to be proven as part of the port), and
(c) counters are unbounded.

With C's actual `uint64_t` counters and `double` scheduling arithmetic, termination is
**not provable**: the worst-case bound is astronomically larger than 2^64 conflicts,
after which `limits.X.conflicts = CONFLICTS + delta` wraps (and huge `double → uint64_t`
conversions are UB). See "Issues to decide" below.

## Argument

### Step kinds of one loop iteration
propagate (no conflict) / analyze (conflict) / iterate / SAT / reduce / mode switch /
restart / reorder / rephase (+walk) / probe / eliminate / decide.

### 1. Non-conflict steps between conflicts are bounded
* decide: trail grows; bounded by #vars.
* restart: focused — limit becomes `CONFLICTS + delta`, `delta ≥ restartint ≥ 1`;
  stable — needs reluctant `trigger`, which is set only by learning (`learn.c:124`) and
  consumed by the restart. ⇒ ≤ 1 restart per conflict.
* reduce, reorder, rephase, probe, eliminate: fire only when `CONFLICTS ≥ limit` and
  then set `limit = CONFLICTS + delta`, `delta ≥ 1` (option minima: reduceint ≥ 2,
  reorderint ≥ 1, rephaseint ≥ 10, probeint ≥ 2, eliminateint ≥ 10, scale factor ≥ 25).
  eliminate without changed variables does not fire and does not move its limit, but
  it can then fire at most once before its limit moves.
* mode switch: focused→stable needs `+modeint·nlog⁴n ≥ 10` conflicts; stable→focused
  needs ticks; so ≤ 2 switches per conflict.
* iterate: flag is set only by learning units.

### 2. "Missed implications" and post-backtrack learnings form bounded chains
Measure `M` = vector `(n_0, n_1, …)`, `n_i` = #literals assigned at level `i`, compared
lexicographically (finite domain: Σ n_i ≤ #vars).
* propagation (lit at level ≤ current) and decisions increase `M`.
* missed implication (`one_literal_on_conflict_level`): backtracks to
  `new_level ≥ jump_level` (keeps all levels ≤ new_level) and assigns the forced literal
  at `jump_level` ⇒ `M` increases.
* learning: backtrack to conflict level, then to `new_level ≥ jump`, UIP at `jump` ⇒
  `M` increases. Same for learned units / failed-literal units at level 0.
* Backtracking in a consistent state (restart, rephase, reorder, …) cannot produce a
  conflict before the next decision: the retained trail is a subset of a UP-closed,
  conflict-free assignment and unit propagation is monotone.
* After a decision with complete propagation, every literal assigned before the next
  backtrack has the decision level, so the next conflict has ≥ 2 literals on the current
  level ⇒ no missed implication.
Hence missed implications and "non-fresh" learnings (in the propagation directly after a
backtrack, before a decision) only occur in chains after a fresh learning, and each chain
strictly increases `M` ⇒ bounded length.

### 3. Fresh learnings strictly grow the subsumption closure
Let `Up(D)` = set of clauses subsumed by some clause of the DB `D` (root units included).
A **fresh** learned clause (conflict reached after a decision without intervening
backtrack) is not subsumed by any clause of `D`: such a clause would have been
falsified or unit before the last decision. So `Up(D)` strictly grows.
Within search, the only other clause changes are eager subsumption (removes clauses
subsumed by the new one), OTFS (replaces a clause by a strict subset), non-fresh learnings
(add clauses), root-satisfied clause removal (subsumed by a unit) — none shrinks `Up(D)`.
Note: non-fresh learnings *can* be subsumed by (even equal to) an existing clause, when
that clause is falsified but not yet propagated; so a plain "no clause is learned twice"
argument does **not** work for Kissat; this two-level argument is needed.

The clause universe is finite: fresh variables (BVA/`factor`) come from
`kissat_fresh_literal`. C refuses a fresh variable when the import stack has exactly
`EXTERNAL_MAX_VAR` entries and asserts that it never has more. That assertion fails when the
input uses the external variable `EXTERNAL_MAX_VAR = 2^30 − 1` (the stack then has `2^30`
entries), and release Kissat would go on importing variables beyond the legal range. The port
refuses when the stack has `EXTERNAL_MAX_VAR` or more entries (a documented deviation,
`freshLiteral` in `Search/Factor.lean`), which agrees with C wherever C's assertion holds. So a
fresh variable is imported only when the assertion holds (`freshLiteral_imps`), fresh variables
never push the stack beyond `EXTERNAL_MAX_VAR` entries (`freshLiteral_size`), and there are at
most `2^30` external variables, hence fewer than `2^30` internal ones.
⇒ conflicts per *event-free window* (no reduce/probe/eliminate/rephase-walk, the only
steps that delete non-subsumed clauses, or add arbitrary ones) are bounded by a constant B.

### 4. Event gaps tend to infinity
Consecutive reduce / probe / eliminate / rephase events are separated by
`int·sqrt(k)`, `int·k·log(k)·scale`, `int·k·log²(k)·scale`, `int·k·log³(k)` conflicts —
each → ∞. Once every kind's gap exceeds 4B, any 5 consecutive events span ≤ 4B
conflicts (each window ≤ B) yet contain two events of the same kind (4 kinds):
contradiction.
So only finitely many events, then at most B more conflicts, then the loop stops (SAT,
UNSAT, or a user limit).

Formal measure (lexicographic): events-until-all-gaps-exceed-4B, remaining events (≤ 5),
`|universe \ Up(D)|`, chain measure (`M` from top), non-conflict-step measure.

## Issues to decide (port deviations needed for a *proof*)
1. **64-bit counters.** Proposal: use `Nat` for monotone statistics counters and limits.
   Identical to C below 2^64 (unreachable in practice); makes the argument go through.
2. **Floating-point scheduling.** Deltas use `sqrt`, `log10`, `double` multiplication
   (`kimits.c`, `restart.c:44`, `mode.c`). Lean's `Float` is opaque — nothing can be proven
   about it (not even `log10 x ≥ 1`). Proposal: keep the exact Float computation but clamp
   with an integer lower bound that is provably ≤ the exact real value and → ∞, e.g.
   `max(floatDelta, int · Nat.sqrt k)` for reduce, `max(…, restartint)` for restarts.
   For counts < 2^53 and a monotone correctly-rounded `sqrt`/`log10` this never changes
   behaviour. (Alternative: a pure-Lean softfloat implementation; costly, and libm `log10`
   is not specified bit-exactly anyway.)
3. Bound `B` is astronomically large (≈ 3^(2^28)); fine for a proof, irrelevant in practice.

## Decision (2026-11-22)
UInt64 counters with `unknown` on overflow. The Lean termination proof therefore only
needs: (1) finitely many loop iterations between consecutive conflicts (§1, plus the
OTFS increments inside `kissat_analyze`), and (2) the conflict counter cannot exceed
2^64 without returning. The closure/event-gap argument (§2–§4) is kept as the answer to
"does idealized Kissat terminate", not as part of the Lean proof.
Corrections after reviewing Codex's notes: OTFS increments `CONFLICTS` without finishing
a conflict (bounded by clause shrinkage); arena/variable exhaustion is a separate outcome.

## Lean proof of the search loop (2026-12-05)
`searchLoopN` (`Exec/Loop.lean`) has no conflict cap and no step bound. It recurses on the
lexicographic measure `(2^64 − CONFLICTS, budget, unassigned)`:
* **A conflict increases `CONFLICTS`.** Documented change: when the counter wraps past 2^64
  the loop stops with `unknown` (`overflowed`), and a limit addition that would wrap does the
  same (`conflictsPlus`). C keeps running with wrapped limits and can then loop forever
  without a conflict.
* **`budget` counts the events that can still fire before the next conflict:** iterate,
  reduce, mode switches (two in focused mode), restart, reorder, rephase, probe and
  eliminate. A scheduled procedure moves its own limit past `CONFLICTS` (`delta ≥ 1` from the
  option minima and the documented clamps) and keeps every other field the budget reads.
  The frame lemmas are `SKey` (`Exec/Frame*.lean`, `Proofs/SchedFrame.lean`). It may set
  `iterating`, which weighs less than one event (`budget = iterating + 4·rest`).
* **`unassigned` counts the unassigned variables.** A decision assigns one.

The step lemmas need the search invariants. The loop therefore takes
`¬ Flagged s → LoopInv s` as an erased argument and passes it on (`inv_after_analyze`,
`inv_after_none`). `search` (`Exec/Search.lean`) derives it from `SearchPre` of the state
handed to `kissat_search`, and `solve` (`Exec/Solve.lean`) derives `SearchPre` from the API
calls (`Reach`).

## Inner loops with semantic termination (2026-12-06)
Loops whose termination in C rests on a solver invariant take that invariant as an erased
precondition and recurse on a measure, without fuel:
* `analyzeLoop` (OTFS): on `2^64 − CONFLICTS`, stopping at the wrap like the search loop.
* `randomPickLoop` (`next_random_decision`): `RandomPre` says some future draw hits an active
  unassigned variable. The measure is the index of the first such draw (`leastW`). The
  precondition comes from `unassigned ≠ 0` (an active unassigned variable exists, `ActF`) and
  the full period of the generator (`Util/RandomPeriod.lean`).
* `walkPrevAssigned` (`last_enqueued_unassigned_variable`): `WalkPre` says the `prev` chain
  reaches a literal of value 0. The measure is the number of steps to it. The queue links the
  active variables back to `DISCONNECT` (`QL`), whose literal is out of range (value 0).
* `cqLoop` (the first loop of `compact_queue`, 2026-12-07): `ChainPre` says the `next` chain
  from the current variable reaches `DISCONNECT`. The measure is the number of steps to it; the
  write to the previous link does not touch the rest of the chain (`cqStep_pre`). The
  precondition comes from `kissat_reduce` (`ReducePre`: after flushing, the queue links the
  active variables, `DecF.ql`), through queue frames of the collection steps (`ReduceHooks`).
* `reassignLoop` (`kissat_reassign_queue_stamps`, 2026-12-09): `ChainPre next first`;
  the measure is the number of steps to `DISCONNECT`. It runs from `enqueue` (at the stamp
  overflow), so `enqueue`, `moveToFront` and their callers take erased preconditions
  (`EnqueuePre`, `MoveToFrontPre`, from `Queue.QL` by `QL.enqueuePre`/`QL.moveToFrontPre`):
  activation during import (`ActPre`, hence preconditions of `add`/`reserve`, proved from
  `AppReach` in `Exec/ReachInv`), the bump of the conflict analyses (`QueueOK`; `AnaPre`, proved
  from `AStepPre` and `ActInv` by `anaPre_of`), the analyses of lucky (`LuckyPre`, proved in
  `Proofs/Lucky` by reach predicates over its phases) and `reorder` (`ReorderAt`, a
  `mkProcedures` hook). The bump also runs after an arena-exhaustion flag (`overflowed` /
  `outOfResources`), so the learning specs carry the queue part of the invariant in those
  disjuncts too (`QPres`, framed by `QKey`). The proofs use the non-dependent forms
  (`Proofs/SearchP.lean`, `…_eqP`).

The decision procedures take these preconditions as `DecPre`. `Procedures (I)` has a `decPre`
hook and passes the trigger proofs to the procedures; `mkProcedures` also takes `ReducePre` and
`ReduceHooks`. Rephasing passes `WarmKeep` (warm-up
decisions and propagations keep `warming` and `stable`) down to the walk and the warm-up.
`Exec/Hooks.lean` proves the hooks for the search loop.

## Further loops without fuel (2026-12-12)
* `warmupLoop`: on the number of unassigned variables (`WarmHooks.lt`: a decision
  assigns its variable and propagation only assigns).
* `quickSort`: `L < I ≤ R` is proved (`quickSortStep_range`), so the C assertion is
  no longer a runtime test. `scanDown` takes `L ≤ J` as an erased argument and recurses
  on `J − L`.
* `readLoop` (parser): every chunk read is non-empty, so the loop recurses on
  `2^64 − bytes`. Documented change: it stops with "input too large" once `2^64` bytes have
  been read, where C's `uint64_t bytes` counter wraps; C reads until end-of-file (forever on an
  infinite input).
* `walkRound`: every step adds at least two to `walk_steps`, so `st < steps`
  fails exactly at the 64-bit wrap. Documented change: the round stops there; C keeps walking
  with the wrapped counter (with `limit = 2^64 − 1` it never reaches the limit).
* `waitUntil` (`--time`): a timer task (`sleepMs`, on the remaining milliseconds)
  and `IO.waitAny` replace the polling loop with its 10^9-poll fuel.
* `vivifyDeduceLoop` (`vivify_deduce`): every iteration consumes an analyzed literal
  and a variable is analyzed at most once, so the loop takes `VDOK` (at most `vars` analyzed
  literals on every reached state) and recurses on `vars − i`.
* `minimizeBinaryChain` (`minimize.c`): each step follows a binary reason to a false
  literal strictly earlier on the trail (`MinCert`), so the mutual minimization block recurses
  on `(maxDepth + 2 − depth, 1, trailIdx next)` without fuel.
* `elimLoop` (`eliminate.c`): lexicographic measure `elimMeasure` = (free trail
  slots + non-eliminated variables, or 0 once inconsistent; live clauses; schedule size). Each
  pop shrinks the schedule, and an elimination attempt plus flush never increases the measure
  (`LoopHooks.dec`, `elim_dec` in `Proofs/ElimMeasure.lean`).
* `backboneAnalyzeLoop` (`backbone.c`): recurses on the trail position `t`
  with the erased certificate `BBAnaAt s t` (two analyzed literals stay in `[d, t)` until the
  UIP), so it never walks past the start of the trail and has no `| 0` case.
* `runLoop` (`run_factorization`, `factor.c`): every round pops a candidate from the
  schedule heap; only a successful `apply_factoring` pushes candidates again, and it imports a
  fresh external variable (`applyFactoring_imports`). The loop recurses on
  `(EXTERNAL_MAX_VAR − imported, heap size)` lexicographically, without the ticks limit.
* `quotientLoop` (the `next_factor`/`factorize_next` loop of `run_factorization`): every round
  marks a new factor, a literal at most `initial` without the `FACTOR` mark, so the loop recurses
  on the number of such literals (`unfactored`). The scores are `double`s and are not used by
  the measure; the certificate `QPre` (marks cover the literals, `counted` empty,
  `initial < INVALID_LIT`) is kept by every round.
* `fastelRounds` (`kissat_fast_variable_elimination`, `fastel.c`): recurses on
  `fastelrounds − round` (C's `round++ >= fastelrounds` exit); the candidate loop recurses on the
  remaining candidates, the gathering loop on the remaining variables, and the clause and watch
  loops on their remaining positions. `flush_occurrences` compacts the list in place below its
  size at the start, as C; the loops of `resolvents_limited` and `do_fast_eliminate` read the two
  lists of the pivot once, since their contents do not change while they run (`CRF`, `XRF`).
* `sweepMainLoop` (`kissat_sweep`, `sweep.c`): recurses on `sweepMeasure` = 2 · (representative
  variables) + (scheduled variables). Every round dequeues a variable, and in the loop
  `schedule_inner` schedules a variable again only after a new equivalence, which makes a
  representative a non-representative (`SweepHooks.dec`, part of the erased certificate
  `SweepPre`); C's ticks limit is not needed. `next_scheduled` and the scheduling walks follow
  the `next` links of the schedule, which reach `INVALID_IDX` (`SchedChain`, on the least number
  of steps `leastW`). The representatives are found by `reprRoot`/`reprCompress` on the previous
  literal, since every representative link points to a literal of a smaller variable (`ReprOK`).
* The environment loop of `sweep_variable` (`envLoop`) recurses on
  `(limDepth − depth, next − expand)` lexicographically (a new depth starts when `expand` reaches
  `next`, and the loop stops at C's depth limit). The backbone loop recurses on the size of the
  backbone stack (flipping only removes literals, every candidate pops one); the partition loop
  on `partMeasure` (the stop flag, the pairs of literals in a class, the size of the partition:
  every refinement keeps or splits the classes, and every candidate pair removes one literal).
  The flip rounds recurse on `sweepfliprounds − round`, and the other loops of sweeping on their
  remaining positions.
* Congruence closure (`congruence.c`): `find_units` and `find_equivalences` restart on the same
  variable after a unit or a merge (`goto RESTART`), so they recurse lexicographically on
  `(vars − idx, roots + [idx active])`: a learned unit makes the variable inactive and a merge
  decreases the number of representatives `roots` (the erased certificates `FuPre`, `FePre`).
  `propagate_units` recurses on the unassigned variables plus the units still to propagate
  (`PropagateUnitsPre`), and the rounds of `propagate_units_and_equivalences` on `plMeasure`,
  the representatives plus the scheduled literals still to propagate (`PropagateLoopPre`: every
  round dequeues a scheduled literal, and literals are only scheduled by merges, which decrease
  the number of representatives at least as much). `find_repr` follows links to smaller
  literals. The loop of `inc_lits` that reaches the parity of the base clause runs at most twice
  (`parityMeasure`), and the probes of the gate table at most once per slot.
