# Proof plan (Phase 1: `--plain` core, then extended per technique)

Top-level statements (`Proofs/Spec.lean`):
* `solveCNF_sat   : (solveCNF o F).1 = 10 → F.Sat (modelOf (solveCNF o F).2)`
* `solveCNF_unsat : (solveCNF o F).1 = 20 → F.Unsat`
for all options, assuming `CNF.ValidVars F`.

## Semantic view of a solver state
* `DB s`: literals of all non-garbage arena clauses (arena layout = chain of
  `nextClause` from 0) plus all binary watches; `IrrDB s` the irredundant part
  (all binaries are irredundant in Kissat 4).
* Assignment: `values`, levels `aLevel`, trail positions `aTrail`, frames.
* `pushLevel s p`: the decision level current when trail position `p` was pushed
  (`max L` with `frame[L].trail ≤ p`).
* `ext s`: internal ↔ external literal maps (`importLit`, `exportMap`).

## Invariants
1. **WF** (structural): array sizes, literal ranges, trail/positions/levels/frames
   consistent, arena layout valid, each non-garbage large clause watched exactly
   by `lits[0]` and `lits[1]` (or pending in `delayed`), blocking literals belong
   to the clause, `level(l) ≤ pushLevel(pos l)`, root assignments never undone.
2. **Implied** (UNSAT direction): every clause of `DB s` and every root-true literal
   is implied by `F` (after `ext`). Reason invariant: the reason of every trail
   literal contains it, its other literals are false with smaller trail position
   and level ≤ its level.
3. **Covered** (SAT direction): every clause of `F` is a tautology, or has a
   root-true literal, or is a superset (modulo root-false literals) of a clause of
   `IrrDB s`.
4. **Watch invariant** (SAT direction only), per watch (`InvSAt`, `Proofs/Defs.lean`). For
   every non-garbage clause `C` with watches `w0 = lits[0]`, `w1 = lits[1]`: if a watch `w` is
   false and propagated with push level `k` (`¬w` at a trail position `q < propagate` with
   `k = pushLevel q`, or `w` root-false and already flushed from the trail with `k = 0`), then
   `C` contains a true literal `t` with `level t ≤ k`. Binary clauses constrain only the second
   watch: both orders of a binary clause are in the database, so the first watch is the second
   watch of the other order (`flush_large_watches` in `dense.c` deletes binary clauses with an
   assigned literal, asserting they are satisfied). Exceptions: the unvisited watches of the
   literal being propagated (the pointer parameter of `InvSAt`; when a conflict is found they are
   repaired by the subsequent backtrack, since every trail position `≥ frame[newLevel+1].trail` is
   re-propagated), and the current conflict clause during analysis (`InDBx`, `ExcC` in
   `Proofs/ConflictLevel.lean`): the clause that on-the-fly strengthening turns into the next
   conflict may have its second watch false below the conflict level without a true literal,
   until `one_literal_on_conflict_level` moves its watches. The lucky phases take the invariant of
   all clauses below the start of every level (`WiAll`).
   With chronological backtracking the trail is not sorted by level. When `rewatch_clauses`
   (`reduce`) watches a clause with a true and a false literal, `kissat_sort_literals` (sort.c)
   watches the false literal latest on the trail, which keeps the invariant
   (`sortLiterals_elev`, `Proofs/SortElev.lean`; `collect_second`, `Proofs/RedCollect.lean`).
   After full propagation the invariant makes the assignment closed under unit propagation
   (`upc_of_invS`, `Proofs/BpftNoConf.lean`); propagating after a backtrack only assigns literals
   true before it (`run_subT`, `Proofs/PropSub.lean`), so the propagation of
   `kissat_backtrack_propagate_and_flush_trail` finds no conflict, as C asserts
   (`bpft_noConflict`).
   History: up to Kissat 4.0.4, `rewatch_clauses` at a decision level > 0 could watch a true
   literal of high level together with a false literal pushed earlier at a lower level. The
   per-watch version was then not preserved, the port proved only the weaker pair version (both
   watches false and propagated), and a conflict of the propagation after backtracking to the root
   level (reachable in 4.0.4) stopped the port with `unknown`. Kissat 4.0.5 extends the elevation
   of `kissat_sort_literals` to this case, which restores the per-watch version.

## Consequences
* SAT: when `unassigned = 0`, `propagate = trail.size` and no conflict, invariant 4
  implies every `DB` clause is satisfied (a false watch ⇒ witness true);
  with 3 every input clause is satisfied.
* UNSAT: `inconsistent` is only set on a conflict at level 0 (or an empty clause);
  all literals of the conflict clause are root-false, hence implied false; with 2,
  `F ⊨ ⊥`.
* Learned clauses: the clause produced by analysis (+ minimize / shrink / OTFS) is
  the negation of a cut of the implication graph: every literal of the conflict is
  derivable by reasons from the cut ⇒ implied (`Proofs/Analyze`).

## Termination
* Inner loops: structural / `termination_by`. Loops with a C loop variable recurse on it (no
  fuel); where C would read outside an array (`*--t` before the trail, past the end of a watch
  list, an empty heap, the end of the arena, pointer wrap-around), the port has a boundary case
  whose unreachability is part of the loop's specification (`findUip_spec`, `DInv.t_ne`,
  `findShrinkable_spec`, `shrinkBlockLoop_spec`, `findSet_spec`, `largestScoreLoop_spec`).
  Loops whose termination in C is semantic take an erased precondition and recurse on a measure
  (no fuel): `analyzeLoop` (2^64 − CONFLICTS), `randomPickLoop` (`RandomPre`: some future draw
  hits an active unassigned variable; measure = least such draw, `leastW`; by the full period
  of the generator, `Util/RandomPeriod`), `walkPrevAssigned` (`WalkPre`: the `prev` chain reaches
  a literal of value 0; measure = least such step). Their callers take the preconditions as
  arguments (`DecPre`, `Procedures (I)` with a `decPre` hook, `RephaseHooks`/`WarmHooks`), proved
  for the search loop in `Exec/Hooks.lean`. The propagation loops of backbone computation and
  transitive reduction stop only at C's `i < trail.size`: they take an erased certificate
  (`BinOK`/`TBinOK`, `Search/ProbeCert.lean`: the binary watches hold literals below `2·vars`,
  which `values` covers) and recurse on `freeSlots + (trail.size − i)`, since every assignment
  fills a zero of `values` and pushes one trail literal. The backbone rounds, the transitive
  probes and the probing rounds carry the certificate through erased invariants (`BBHooks`,
  `TRHooks`, `ProbeHooks`), proved in `ProbeSpec.lean` (`probeHooks`, from `SearchInv.binOK`);
  probing is scheduled on propagated states (`StepInv`, `Exec/Loop.lean`). The propagation beyond
  conflicts of the warm-up (`propagateBeyondLoop`) also stops only at `i < trail.size`: it takes
  `BeyondHooks K` (an invariant capping the trail by `vars`, kept by propagating a trail literal)
  and recurses on `vars − i`. The warm-up carries `K` through `WarmHooks K W` (loop invariant `W`)
  and rephasing through `RephaseHooks I K W` (from the procedures' invariant `I`). In `Exec/Hooks.lean`
  `K` is `SInv` of the state with the propagation pointer at the end of the trail (`BeyK`), since
  the warm-up propagates beyond conflicts, after which a decision is taken with the pointer behind
  the trail end; propagating a literal and assigning do not read the pointer
  (`propagateLiteral_setProp`, `assign_setProp`).
  Dense propagation (`densePropagateLoop`) also stops only at `i < trail.size`: it takes
  `DenseHooks K` (cap `trail.size ≤ vars`, closure under one dense literal) and recurses on
  `vars − i`. Every flush of elimination gets `K` from a hook structure of its function
  (`DupHooks`, `FscHooks`, `CandHooks`, `FsdeHooks`, `VarHooks`, `LoopHooks`, `RoundHooks`,
  `ElimHooks`), and `mkProcedures` takes `ElimHooks` with the start `I s → Pe s`. The proofs run
  on verbatim copies of the old code (`Proofs/ElimG.lean`, suffix `G`); `Proofs/ElimGEq.lean`
  shows the certified code equals them for every certificate, and `Proofs/ElimHooks.lean`
  instantiates the predicates from the specifications (`KD`: `DI` up to the extension stack, since
  `weaken_clauses` flushes after pushing the pivot's entries and before marking it eliminated).
  The search and probing propagation loops (`searchPropagateLoop`, its fused fast version,
  `propagateTrailLoop`) also stop only at `i < trail.size`: they take `PropOK ignore s i`
  (on every state the loop reaches, `PropReach`, the trail has at most `vars` literals and `vars`
  is kept) and recurse on `vars − i`; `searchPropagate`/`probingPropagate` take `PropPre`. Every
  caller passes it: the search loop (`loopPropPre` from `LoopInv`), `BpftPre`
  (`kissat_backtrack_propagate_and_flush_trail`, so `ReduceStartPre`, `RephaseHooks.bpre/walk`,
  `ElimHooks.bpre/resume`, `ProbeHooks.bpre`), `ResumePre`/`WalkingPre` (walking and resuming
  sparse mode), `UnitPre` (imported units), the units of substitution (`UnitsReach`/`UnitsPre`,
  `DRPre`, `SBPre`, `SCPre`, `RoundPre`, `SubstHooks`), vivification (`AssumeReach`/`AssumePre`,
  `OutPre`, `ClauseHooks`, `RoundLoopHooks`, `VivHooks`), and the learned units of backbone
  computation and transitive reduction (`BBHooks.endPre`, `TRHooks.pre`). As for elimination, the proofs
  run on verbatim models of the old code (`Proofs/PropG.lean`, `Proofs/CallG.lean`, suffix `G`),
  `Proofs/CallGEq.lean` proves certified code = model for every certificate, and the certificates
  come from `SInv` with the watch invariant of the DB (`propPre_of_sinv`, `Proofs/PropCert.lean`;
  with an ignored clause `propPreI_of_sinv`, `Proofs/PropCertI.lean`). Instances:
  `Exec/Hooks.lean` (`rephaseHooksC`, `probeHooksC`, `StepInv` now has `notPorted = false`),
  `Proofs/BpftCert.lean`, `Proofs/ElimHooks.lean`, `Proofs/ProbeHooksC.lean` (backbone,
  transitive), `Proofs/SubstHooksC.lean`, `Proofs/VivHooksC.lean`. After
  `kissat_backtrack_propagate_and_flush_trail` (no conflict, `bpft_prop_none`) the walk runs on an
  empty trail at the root (`walkingPre_root`, `bpft_rootInv`). The warm-up loop (`warmupLoop`)
  recurses on the number of unassigned variables: `WarmHooks.lt` (each decision assigns its variable, propagation
  only assigns; `decide_unasg`, `pbc_unasg` in `Exec/Hooks.lean`); `warmupLoop_induct` is its
  induction principle. The Tarjan search of substitution (`drWork`) recurses on
  `(unmarked literals, work stack size)` with the erased certificate `DRAct` (the active literals
  are below `2 * vars < 2^31`) and the local invariant `DWInv`. The analysis loop of `vivify_deduce`
  (`vivifyDeduceLoop`) takes
  `VDOK i s` (on every state it reaches, `VDReach`, at most `vars` literals are analyzed) and
  recurses on `vars − i`; `vivifyDeduce` takes `VDPre` (`VDOK` at the start of the loop) from
  `ClauseHooks.deduce`, proved in `Proofs/VivHooksC.lean` (`deduce_preV`, from `vivifyDeduce_pre`:
  the analysis invariant `DL` holds on the reached states, `vdReach_dl`, and its analyzed literals
  are false with distinct variables, `DL.size_le`). The deduction no longer stops the solver, so
  `vivify_clause` has no `notPorted` test after it (as in C). The proofs reason about the model
  `vivifyDeduceG` (`Proofs/CallG.lean`: the certified deduction if `VDPre` holds, noncomputable,
  as are its callers in the models), equal to the code by `vivifyDeduce_eqG`; the frame lemmas use
  `vivifyDeduceLoop_induct`/`vivifyDeduce_induct`.
  The binary chain of clause minimization (`minimizeBinaryChain`)
  follows binary reasons like C's `for (next = lit;;)`, without fuel: the mutual block of
  `Search/Minimize.lean` takes the erased certificate `MinCert` (for a false literal above the
  root, a binary reason literal is false and earlier on the trail, the other literals of a large
  reason are false), recurses on `(maxDepth + 2 − depth, 1, trailIdx next)` and returns states
  with the same assignment (`MinFrame`). Its callers take `MinPre`, `ShrinkPre` (`ClauseReach`),
  `MinDedPre` and `CorePre`; `AnaPre` now gives `AnaRoundPre` for every round (`AnaReach`). The
  certificate comes from `DBase` (`minCert_of`: `ReasonAtA` and the trail positions `TPos`), and
  `minimizeDeduced_spec`, `corePre_of`, `anaReach_pre` prove the preconditions; the proofs run on
  models of the old callers (`Proofs/MinimizeP.lean`, suffix `P`, with `_eqP` lemmas).
  No executed loop of the port has fuel any more (`Arena.chain` is a specification function).
* Elimination loop (`elimLoop`, 2026-12-12): no fuel. It recurses on `elimMeasure` =
  (free trail slots + non-eliminated variables, or 0 once inconsistent; live large clauses;
  schedule size), lexicographic (`MLt`). Each pop shrinks the schedule (`elimMeasure_pop`), and the
  erased fact `LoopHooks.dec` (`elim_dec`, `Proofs/ElimMeasure.lean`) says that an attempt
  (`eliminate_variable` + flush) does not increase the measure (`ElimLe`): a success eliminates
  the pivot, a failure with a new unit takes a trail slot, a failure without a unit (the flush is
  a no-op) either kills a clause that was live or pushes nothing on the schedule (only
  `eliminate_clause` of a large clause pushes; the binaries that `occurrences_literal` removes are
  satisfied by a fixed literal). The model `elimLoopG` has no hooks, so it tests `ElimLe` and stops
  `notPorted` otherwise; `elimLoop_eqG` shows the test holds on the code's states.
* Search loop (`Exec/Loop.lean`, 2026-12-05): no cap and no step bound. The measure is
  `(2^64 − CONFLICTS, budget, unassigned)`, and the invariants are an erased argument
  (`¬ Flagged s → LoopInv s`). Documented change: the loop stops with `unknown` when
  `CONFLICTS` or a limit addition wraps past 2^64 (C would keep running with wrapped limits).
  See `TERMINATION.md`, "Lean proof of the search loop".
* API invariant (`Exec/Reach*.lean`, 2026-12-06): every state reachable through the
  application's API calls (`AppReach`: init, reserve on the init state, any `kissat_add`, limits)
  satisfies `SearchInv (fun _ => False)` once no clause is incomplete (`appReach_inv`); the
  per-variable arrays may grow (`increaseSize` on a general state, relaxed parsing).

## Layers / files
* `Proofs/Vec.lean`: get!/set!/push lemmas for `U32Vec`, `WVec`.
* `Proofs/Abstract/*.lean`: invariants 2–4 on an abstract list-based model of the
  trail / watches / clauses and the exact Kissat steps (propagate, backtrack,
  learn, reduce, restart). This is where a Kissat bug blocking the proof would show.
* `Proofs/Refine/*.lean`: the concrete functions refine the abstract steps.

## Status (2026-11-23)
Proven (complete proofs, no placeholders):
* `PropSpec`: `propLoop` ↔ list spec `PS.run`.
* `PropSem`/`PropStep`: one propagation round preserves Core, the arena relation (clause
  permutations), the watch invariant; visit conditions; conflicts are all-false DB clauses.
* `PropWatch`: watch-list structure (`WSA`) across a round (replacement, delayed watches).
* `Justify`/`PropJust`: reasons (`ReasonOK`), root implications (`RootImplied`), value range,
  `unassigned` counter, trail nodup (`ReasonSizes`) across a round.
* `PropLit`: `propagateLiteral_spec` (concrete code, watch flushing, delayed watches).
* `SearchProp`: `SInv`, `searchPropagateLoop_spec`, `searchPropagate_spec` (flush at root,
  conflict bookkeeping; `inconsistent` set on root conflicts).
* `Backtrack`: `backtrack_spec` (trail compaction, unassignment counter, watch invariant at the
  new propagation pointer, reasons keep trail order).
* `Derive`: `DerFalse` (literals derivable from a clause by reasons) ⇒ the clause is implied.
* `ArenaSame`/`AnaFrame`/`AnaBits`: analysis bookkeeping frame (`AF`), header-bit writes.
* `Deduce`: `deduceFirstUip_specO` (first-UIP clause; every conflict literal is derivable).
Code changes for provability (behavior-preserving, difftested): recursive helpers for the
deduction loops (`analyzeReasonLits`, `analyzeConflictLits`, `resolveReason`), fuel exhaustion in
`analyzeLoop` sets `overflowed` (unknown) instead of returning garbage/UNSAT; `deduceLoop` and
`failedWalk` recurse on the trail pointer `t`; checked assertion "a resolved literal's reason is
not a decision".
* `Minimize`/`Shrink`/`SortSpec`/`Analysis`: sorting, minimization (`minimizeClause`, all
  `shrink` values) and shrinking keep the `removable` marks justified (`Good`); every deduced
  literal is derivable from the final clause (`minimizeDeduced_spec`), whose literals are false
  with positive level; every set analysis bit is on its stack (`Listed`). The level sort
  (`sortDeducedClause_spec`) needs no check: deduction keeps the `used` counters of the listed
  levels equal to the number of deduced literals on each level (`UCnt`), so the bucket positions
  tile the clause and the counters are restored. The final clause has the asserting shape
  (`CShape`: the negated UIP first, the other literals below the conflict level, no duplicates):
  the sort sorts the tail by decreasing level, minimization only drops tail literals, and shrinking
  keeps the block invariant `BlkInv` (positions before the current block untouched, later
  positions invalid or on the original level, valid literals distinct, blocks end at level
  changes; `nextBlock_spec`), since the block UIP is on the block level (`ShLvl`).
Code changes for provability (behavior-preserving, difftested `--plain`, `--basic`,
`--shrink=0..2`, `--minimize=0`): recursive `minimizeDown`, `sortWrite` (sorting split into
`sortStarts`/`sortWrite`/`sortRestore`), `U32Vec.replicate` via `pushN`, functional
`analyzeStep` (`minimizeDeduced`, `learnDeduced`, `finishAnalysis`).
* Learning (done, `learnClause_spec` in `Eager`): `AssignSInv` (`assign_sinv`: assignments outside propagation),
  `BacktrackConflict` (`backtrackAfterConflict_spec`), `LearnSpec`,
  `Allocate` (`allocate_layout`: arena append keeps the layout), `WatchAdd` (watch-list pushes,
  `watchBinary_ws`, `allocWatch_ws`), `LearnAdd` (`sinv_extend`, `newLargeClause_spec`).
  Code changes: `learnReference` backtracks before allocating (disjoint state);
  `assignmentLevel` uses the recursive `asgAssignmentLevel`;
  `Arena.allocate` uses `appendFrom`/`pushN`; `incClause` via `incClauseStats`.
  Further refactors: `selectJump`, functional `learnReference`, `learnPrefix` (unit/binary),
  `markAddedFlags`, eager-subsumption flag read before learning.
* `Unwatch`/`ConflictLevel`: watch-list removal, watch re-ordering (`moveWatch_ws`, `MoveRel`),
  `oneLiteralOnConflictLevel_spec` (root conflict ⇒ UNSAT; forced literal; otherwise the analysis
  precondition `APost` on the conflict level). `FailedLit`: `analyzeFailedLiteral_spec` (all
  learned units implied: UIP units via the walk invariant `FInv`, `¬failed` via the checked
  assertion that `failed` is the only level-1 decision).
  Refactors: recursive `conflictLevelLoop`/`highestLoop`/`moveHighest`, `failedInit`/
  `prevAnalyzed`/`failedLarge`/`failedResolve`/`failedStep`/`failedWalk`/`learnUnits`.
  Proved (no longer checked, 2026-12-07): the first watch is on the conflict level after
  re-ordering (`moveHighest01_level`); with one literal on the conflict level the jump level is
  below it and bounds the other literals (`conflictLevelLoop_jump`, invariant `CJ`), so the new
  level is below the current one and, after backtracking, the forced literal is unassigned and
  the others stay false; a binary reason literal is not on the root level (`ReasonAtA`).
  Still checked: failed-literal walk: analyzed literal found, no decision resolved, `failed` the
  only level-1 decision, units unassigned before assigning.
* `AnalyzeSpec`: `analyze_spec`: result 20 ⇒
  UNSAT; result 0 ⇒ flagged, or `SInv`, watch invariant, clean analysis bits, empty clause.
  The analysis loop (`analyzeLoop`) runs a round per conflict produced by on-the-fly
  strengthening: `analyzeStep_spec` returns either a final outcome or the precondition
  `AStepPre` of the next round with the relation `CRel` to the start of the step.
  Refactors: field-only bump updates (`bumpVarPair`, `moveAnalyzedToFront` fold), resets via
  `clearBitsUp`, `zeroUsed`, `analyzeReasonSideLiteralsCore`, `updateAnalysisAverages`;
  `AF` now also fixes `watching`/`probing`.
* Search level (2026-11-23): `SearchInv`, `IrrMono` (irredundant database and root literals only
  grow, up to subsumption; threaded through the analysis chain), `decide_spec`, `restart_spec`,
  `searchStep_spec`, `lucky_spec` (`Decide`, `SearchStep`, `Lucky`, `SearchTop`); since 2026-12-05
  `searchLoopN_spec`, `kissatSearch_spec` (`Exec/Loop`, `Exec/Search`). Import: `init_reserve_spec`, literal phase `LitPhase`, `addClauseBody_spec`,
  `addClauseEnd_spec`, `importAll` (`Import`, `ImportAdd`). Final: `solveCNF_unsat`, `solveCNF_sat`
  (`Final`, `Main`) under `PlainConfig` and the hypothesis `ReduceOK (PhiF F) Solver.reduce`.
  `solveCNF` now reserves `maxVar F` variables (as the binary after the header).
  Refactors (difftested): decide (`decideStart`/`decideOn`/`randomDraw`/`randomStart`), lucky
  (`luckyFlip`/`luckyFailed`/`luckySatLoop`/`luckyAssignLoop`/`luckySatPhases`),
  `initLimits` (`initLimitWith`), `startSearch` pipeline, functional `search`, `addClauseBody`/
  `addTail`/`clearClauseMarks`, `reserveImport`/`reserveActivate`, `growBytes`/`growU32`,
  `activateCore`, `markFlagBit`, `U32Vec.toArray` via `Array.ofFn`.
  Checked assertions added: lucky (complete assignment before `SAT`), flagged states end lucky /
  clause addition. The lucky decision preconditions and the root-conflict check were removed
  (2026-12-09): `LuckyI` (the trail is propagated and `LvlExact`, every literal's
  level is at least its push level, so backtracking keeps nothing), `analyze_level1`, and
  `SearchPre` records level 0 with a propagated trail (`Stage.root`). The conflict check of the
  uniform assignment was removed (2026-12-09; `LuckySem`): with no live redundant large
  clause (`first_reducible` invalid: import adds irredundant clauses only, `ImpBase.fr`, and lucky
  learns units only, `IrrMonoI`, `analyze_level1`), `no_all_*_clauses` make `luckyModel s0 pos`
  (root values, `pos` elsewhere) a model of `LModels s0` (`luckyModel_sat`), `SearchInv (LModels s0)`
  holds at the start (`SearchInv.lmodels`), and every decision is true under it (`DecT`), so a
  conflict is impossible (`no_conflict`, from `ana_sem` in `TrailSem`). The result and flag tests
  after the failed-literal analysis and the flag test of the phase loop were removed (2026-12-12): on decision level one with the trail in level order the conflict level is one
  (`oneLiteral_level1_cl`), so the analysis of a consistent state takes one failed-literal round,
  returns `0` and keeps `overflowed`/`outOfResources`/`notPorted` (`analyze_level1_stop`,
  `LuckyAna`); propagation, assumption and backtracking keep them too (`stopFlags` in `IrrMonoI`),
  so the phases run on `LState` (search invariants, `LuckyI`, consistent, `Unflagged`) and only
  `kissat_lucky` tests the flags, on entry.
* Reduce (2026-11-23, done): `reduce_ok : ReduceOK Φ Solver.reduce` (`RedMain`), so
  `solveCNF_unsat_sound`/`solveCNF_sat_sound` (`Soundness`) hold under `PlainConfig` and
  `CNF.ValidVars F` alone. Files: `RadixMem` (radix sort keeps its elements), `RedFlush`
  (`flushAll_spec`), `RedArena` (arena segments `LayoutTo`), `RedSweepLits`/`RedSweep` (the sparse
  sweep: `sweepClause_spec`, `sweep_spec`, output `SwOut`), `RedSort` (`sortLiterals_spec`),
  `RedRewatch` (`rewatch_spec`), `RedCollect` (`sparseCollect_spec`, `CollOut.final`: `SInv`, watch
  invariant, `IrrMono`), `RedPre` (reason marking, candidates, garbage marking: `RF`/`RFN`/`GSame`),
  `RedMain` (flush or mark reasons, checks, assembly).
  Refactors (difftested `--plain`/`--basic`): recursive flush/sweep/move/rewatch/mark loops
  (`flushLoop`, `sweepLits`/`SweepLits.keep`, `sweepClause`/`sweepBinary`/`sweepLarge`,
  `sweepLoop`, `moveIrrLoop`/`moveRedLoop`, `rewatchClause`, `markReasonLoop`, `skipIrredundant`,
  `collectLoop`/`collectFrom`, `markGarbageLoop`, `moveSmallestLoop`), `rootF`/`rootT`.
  Design deviation (not observable): `flushLoop` keeps the large watches of clauses before
  `start` also for root-fixed literals (C drops them). After flushing the trail no root-level
  literal is propagated again, so these lists are never visited; keeping them keeps every live
  clause watched twice (`WatchStruct.live` unchanged).
  Proven, not checked: `first_reducible` is a clause reference (`XInv.fr`, `layout_split_mem`),
  the watch lists of the literals ≥ 2·vars are empty (`WatchStruct.high`, `high_entries`), and the
  garbage candidates are redundant, non-reason and at or after `start` (`sorted_cands`), and
  `mark_reason_clauses` sees no level-0 trail literal (C asserts it): it runs with
  `unflushed = 0`, and `unflushed` counts the root-level trail literals (`flushed_lvl_pos`,
  `ColPre.uf`, `SwPre.upos`; the reduce entry receives `level = 0 → unflushed = 0`).
  The propagation after backtracking has no conflict, as C asserts (`bpft_noConflict`, invariant 4).
  Reason updates of the sweep (2026-12-12): `sweepBinary`/`sweepLarge` update the
  reason of `forced` whenever the reason bit is set, as C does, without checking that the clause is
  that reason. Proof: the new `XInv` field `RClr` (no live clause has its reason bit set) holds
  outside reduce's mark→sweep window; every arena writer keeps the bit of the live clauses
  (`gr_reason`, `GSet.reason`, `Alloc.newReason`, `WLI.reason`, `APerm.reason`, `DI.rclr`, …).
  Inside the window `SearchInvW` (with `XInv0`, the other `XInv` fields) holds, and
  `flushAndMark_spec` gives `RBW`: a set bit marks the reason of a true literal from `start` on.
  `ColPre.rbr`/`ColPre.rbP` and `SwPre.rbr` carry it to the sweep (`marked_forced`,
  `marked_other`: `forced` is the only true literal of the clause, `other` a kept false literal);
  `update_large_reason` clears the bit, so `CollOut` restores `RClr`, and `rclr_unmark` does so
  when no clause is collected.
  `move_redundant_clauses_to_the_end` (`RedMove`, `move_spec`): runs when the sweep finds an
  irredundant clause after a redundant one (on-the-fly subsumption turns redundant reason clauses
  irredundant). The sweep output `SwOut` carries `rb` (swept clauses have no reason bit) and the
  sweep result is `INVALID_REF` or a swept clause. Marking (`markLoop_move`) sets the reason bit of
  exactly the large reasons from the move start on (`MvCtx.mark`); the two copy loops
  (`moveIrr_spec`, `moveRed_spec`, step `move_step`) keep `MvI`: the moved clauses form a segment,
  each a copy of a swept clause with the same key bits, size, literals and no reason bit, and the
  reasons of the true literals point to the new positions (the forced literal of a marked clause is
  its only true literal). `mvI_swOut` rebuilds `SwOut` with the moved part permuted.

* Options beyond `--plain` (Part 1). The soundness theorems hold for every option value: the
  option assumption `PlainConfig` (and `SearchInv.opts`) is gone.
  Covered (difftested against C Kissat with each option enabled on top of `--plain`):
  * `chrono`: covered by the original proofs (the trail model allows out-of-order levels).
  * `restartreusetrail`: `reuseTrail_spec` (the reused level is at most the current level),
    `backtrackLe_spec`, `restart_spec` (`SearchStep`).
  * `reorder`, mode switching (`stable` ≠ 2): `reorder_sf`, `switchSearchMode_sf` (only scores,
    queue, limits and averages change). The search loop takes the procedure specifications as
    `ProcsOK` (`reduce`, `reorder`, `rephase`, `probe`, `eliminate`).
  * `bumpreasons`: `analyzeReasonSideLiterals_mout` (`AnalyzeSpec`): bumping reason-side literals
    only grows the `analyzed` stack (invariant `BRInv`); generic loop lemmas in `Loop`.
  * `jumpreasons`: a binary reason is no longer required to be a watched clause. `ReasonAt`'s binary
    case only requires the antecedent condition, and `SInv.binImp : BinImplied Φ s` states that
    `[l, reasonOf l]` is implied (a resolvent of watched binary clauses when reasons are jumped;
    `Implied.resolve2`, `assignBinary_reason`). Decisions are recorded as non-binary
    (`ReasonAt`'s first case).
  * `eagersubsume`: `eager_spec` (`Eager`). `SearchInv` gained `marks : MarksClean s` (all marks
    are zero between conflicts) and `ll : LLOK s` (valid `last_learned` entries are clause
    references). Learning starts from the clause shape (`LShape`, from `CShape`): the new level is
    below the current one and at least the other literals' levels (`newLevel_facts`,
    `selectJump_level`), so after backtracking the UIP is unassigned and the others stay false
    (`shape_after_backtrack`). Learning returns `UF`: the
    asserting literal is true and assigned at the root, by a binary reason, or by the new clause
    `ref`, whose size is the learned clause size. A subsumed clause contains the asserting literal
    (count of marked literals, no duplicates on either side) and is strictly larger than the
    learned clause, so it is no reason; marking it as garbage keeps `SInv`. The option value is
    unbounded: entries past the `last_learned` array read the default reference `0`, which is
    either a clause reference or not redundant (`zero_ref`).
  * `rephase` with the walking phase: `rephase_ok` (`Rephase`), `walk_ok` (`Warmup`),
    `walkingPhase_spec` (`Walk`). Warming up (`warmup_spec`, `Warmup`) propagates beyond conflicts
    (`propagateLiteralB_spec`, `PropBeyond`): the run invariant takes a flag `bey` under which the
    visit and conflict conditions are dropped, and the watch invariant is kept at pointer `0`
    (root-level literals only; with an empty root trail every warm-up assignment is above the root,
    `step_unflushed`), which survives conflicts; the final backtrack to the root restores an empty
    trail (`frames0_zero`). The dense mode (`flush_large_watches`, the walker's counters,
    `resume_sparse_mode`) is specified on parsed watch lists; `RebuildPre.searchInv` rebuilds
    `SearchInv` for the state with new phases, arena and watches. Deleted binary clauses are
    root-satisfied by the binary root condition of the watch invariant; satisfied irredundant
    large clauses are marked garbage; the re-propagation in `resume_sparse_mode` runs on an empty
    trail.
    New invariants: `ReasonSizes` states `unflushed` = number of root-level trail literals
    (`Asg.UFCount`; C asserts it in `kissat_flush_trail`); the search loop carries
    `inconsistent = false` (`StepOut`, `ProcOK`, `ReduceOK`, `IrrMonoI` in `Lucky`); `ProcOK`
    receives `level = 0 → unflushed = 0`, which holds after a conflict-free search propagation.
    Port refactors (difftested): `walkMid` = `importDecisionPhases` + `connectBinaryCounters` +
    `connectLargeCounters` + `walkSearch` (`walkLimit`, `saveFinalMinimum`, `exportBestValues`).
  * `tumble`: with `tumble ≠ 0`, `kissat_reserve` only sizes the per-variable arrays and `kissat_add`
    imports variables lazily (the next internal index) and activates the clause literals.
    * Activity (`Active`): variables that occur only in trivial or satisfied clauses are imported but
      never activated, and `unassigned` counts active unassigned variables only. The activity
      invariant `ActInv` has three parts:
      * `ActF`: `unassigned + #assigned + #never-activated = vars`; variables assigned above the
        root level are active; active variables are below `vars`.
      * `DBAct`: database literals are not never-activated.
      * `DecF`: the VMTF queue's search pointer, last element and the links of good (not
        never-activated) variables are `DISCONNECT` or good (`QueueSpec`). The score heap is
        consistent (`HeapSpec`), contains only good variables, and in stable mode contains every
        active unassigned variable. The queue links exactly the active variables and satisfies
        the search invariant `QVA` (`QueueVA`, 2026-12-07): the stamps increase along the list,
        are positive and bounded by `queue.stamp`, the search stamp is the cursor's stamp (0 for a
        disconnected cursor), and in focused mode every active variable after the cursor is
        assigned (`kissat_update_queue`). The stamps are allocated with the links. Every queue
        operation keeps `QVA` (dequeue, enqueue, move to front with stamp reassignment, putting
        back unassigned variables, the decision walk, compaction renumbering the stamps, growing).
        Mode switches: stable → focused resets the cursor (`toFocusedSwitch_sf`, needs an active
        variable); the search starts in focused mode only from `stable = false` (the API states,
        `reach_stable`; `lucky` and the analysis keep `stable`, `LuckyOut`, `CleanOut`);
        `kissat_stop_search` clears `stable` only with every variable assigned (SAT).
    * Decisions: C has no assertion that the decision variable is active. The proof derives it:
      in stable mode from heap completeness and `unassigned ≠ 0` (the heap loop pops assigned
      variables only); in focused mode from the queue invariant; random decisions draw until an
      active unassigned variable (`randomPickLoop_act`, `decide_parts`, `Decide`). The same
      proof gives C's assertion in `kissat_assign` that the decision variable is unassigned and
      below `vars` (`nextDecisionVariable_good`), so `decideOn` has no check.
    * Heuristic steps: `SFr` carries `dec : DecStep` (heuristic changes keep `DecF`). `SFrF` drops it
      for steps through intermediate states, e.g. switching to stable mode before
      `kissat_update_scores` restores completeness (`toStable_sf`, `startMode_sf` for `stable = 2`).
    * Where `ActInv` is kept: bumping (`bumpAnalyzed_dec`), reorder, collection (`CollOut.dbMem`),
      restart with trail reuse, lucky phases (the flipped literal is active by `ActF`) and
      activation (`activateLiteral_actInv`, `ImportAct`). Learned clauses, failed-literal units and
      forced literals use literals that are false above the root, hence active. A satisfying
      assignment only assigns the database variables (`dbAssigned_of_complete`).
    * Import map: `ImportOK` states that the map is well formed: an imported external variable maps
      to a positive internal literal below `vars`, is not eliminated, and the map is injective.
      Search steps keep `importLit`/`importBits` (`IMono` = `IrrMono` plus `IMap`, threaded
      through `SATState`, `ReduceOK`, `ProcOK`, `StepOut`, lucky, rephase and walk).
    * Models (`Final`): `PhiF ι F` is the set of assignments satisfying `F` through a map `ι` of CNF
      variables to internal variables; `cnfLit s l` is the literal under the solver's own map, and
      `Agree ι s` relates the two. UNSAT uses `extMap` (the final import map, extended injectively to
      variables not imported; `unsat_ext`); SAT reads the model through the solver's own map.
    * Clause addition (`ImportBase`, `ImportAct`, `ImportAdd`): `ImpBase Φ s` is generic in `Φ`;
      `ImpStruct N s` holds the facts that do not depend on `Φ` (array capacities `CapOK` for the
      `N` declared variables, `vars` = number of imported variables, import bits). The literal phase
      (`LitPhase`, in terms of the solver's own map) moves its base state along each import
      (`import_step`, `newVar_base`); activation commutes with the clause buffer
      (`activateLiterals_cfr`) and is applied to the base. Between clauses the invariant is
      `ImpGood F N s`: `ImpBase (PhiF ι F) s` for every `ι` agreeing with the import map
      (`addClause_spec`). The import map only grows (`MapExt`), so coverage of earlier clauses is
      kept.
    * Capacities (`Sizes`, `ImportCap`): no add-phase operation shrinks an array (`SzMono`, including
      search propagation, `searchPropagate_sz`), and a new import in range never needs to enlarge
      them (`ImpStruct.room`, counting imported variables).
    * Reserve: `init_reserve_spec` (`tumble = 0`, all variables imported and activated) and
      `init_reserve_lazy` (`tumble ≠ 0`).
    Port visibility changes (no behavior change): `Heap.fillPos`, `Heap.pushN`, `Queue.resizeVec`.
  * `otfs` (on-the-fly strengthening and subsumption, `strengthen.c`, the strengthening branch of
    `kissat_deduce_first_uip_clause`):
    * Counting (`OtfsCount`, `OtfsDeduce`): `resolvent_size` is the length of the clause tail plus
      the unresolved conflict-level literals (`DCnt`); `antecedent_size` counts the non-root
      literals of the reason other than the resolved literal (`antL`, `nrc`). When
      `resolvent_size < antecedent_size`, the resolvent (`resolventL`: the clause tail and the
      pending conflict-level literals) and `antL` have the same literals (`subset_of_count`, both
      duplicate free). Every analyzed literal is derivable from the resolvent (`derive_mid`), so
      `antL`, and hence the strengthened clause, is implied (`OPoint.implied`). In the first round a
      strengthened clause smaller than the conflict is contained in the conflict (`first_sub`).
    * Shrunken clauses (`ArenaLayout`): a clause shrunk in place keeps its extent; the extent
      `Arena.ext` runs up to the `INVALID_LIT` terminator (`TermOK`), and the layout is stated with
      it (`ext_shrunk`, `shrink_layout`).
    * Relaxed reasons: the resolved literal keeps its old reason, which no longer contains it
      (large) or is garbage (binary). `ReasonAtA` (case 3: the reason is a clause reference and some
      database clause is contained in the literal, the reason's literals and root-false literals)
      is the reason invariant of analysis (`SInvA`); `StaleOK` states that literals without a strict
      reason are on the current level, at least 2, so the backtrack at the end of analysis removes
      them. `StaleP`/`StaleC`: they lie on the trail at or after a position `P` before which all
      conflict-level literals of the current conflict are, so the deduction never resolves them
      (`uip_strict`, `DPos`).
    * Watched reasons: `ReasonAt` (case 3) requires the literal to be one of the two watches of its
      reason (`l ∈ (clauseL r).take 2`), which `large_on_the_fly_strengthen` asserts. Propagation
      only moves the watches of clauses without a true watch (`replace_take2`); learned and forced
      clauses assign their first literal; rewatching after reduction sorts the only non-false
      literal of a reason to the front.
    * Strengthening (`OtfsArena`, `OtfsWatch`, `OtfsLarge`, `OtfsBinary`, `OtfsSubsume`, `OtfsStep`):
      `large_arena` (the arena effect step by step: `otfsFilter_spec`, `otfsHighest_spec`,
      `lgS1`…`lgS7`), `large_watches` (`findSet_spec` for the blocking-literal update), `large_next`
      and `bin_next` (the invariants of the next round, `ONext`: one watch of the new conflict is on
      the conflict level, so it satisfies the watch invariant at the start of the level),
      `subsume_next`, `otfs_tail_next`, `otfs_finish`. The conflict level stays the same in later
      rounds.
    * `IrrMono` allows the subsuming clause to have extra root-false literals (`InR`): the
      strengthened clause keeps its first watch, which may be false at the root.
    Port refactor (difftested): `largeOnTheFlyStrengthen` with `otfsFilter`, `otfsHighest`,
    `otfsFindWatch`.
    Faithfulness fix: the non-compacting collector stopped (`notPorted`) when the sweep found an
    irredundant clause after a redundant one, assuming only unported procedures produce that. On-the-fly
    subsumption of an irredundant conflict by a redundant large reason does (`strengthen.c`), so the
    collector now calls `move_redundant_clauses_to_the_end` as C does (`RedMove`). Not observed in
    the difftests or on the benchmark sample (the `moved` metric of a metrics build of C Kissat
    stays 0 there).

  * `compact`: `compact_out` (`CompactReduce`): the compacting collection keeps `SearchInv` for
    the renamed formula `PhiR R Φ` (`Φ' β' := ∃ β, Φ β ∧ β' v = β (σ v)` below the new number of
    variables), with `Cont Φ s Φ' t` (refuting `Φ'` refutes `Φ`; the input coverage carries over);
    `reduce_ok` covers both the compacting and the non-compacting reduce.
    * Proof method: the compacting run `b` is compared with the non-compacting run `a` from the
      same state `u` (whose invariants are known), up to the renaming `R = compactRen` (`Ren R a b`,
      `CompactRen`). Steps: `compactLiterals_spec` (`CompactLits`: the map `cntK`/`keepV`, the
      first fixed variable `mfx` represents every root-fixed literal), the compacting flush
      (`CompactFlush`), the sweep with the map (`CompactSweep*`), `finalize_ren`
      (`CompactFinRen`: trail, per-variable arrays, sizes), the move and rewatch (`CompactMove`,
      `CompactRewatch`), `collect_ren` (`CompactChain`), and the transfer of the invariants
      (`CompactTransfer`: `Ren.searchInv`, `Ren.actFInv`, `phiR_unsat`/`phiR_sat`).
    * The import maps after compaction (`CompactMaps`, `CompactImports`): `compactUnits_spec`,
      `compactExport_spec`, `BMaps` (the maps of `b` in terms of those of `u`), `ImportOK`,
      `UnitsOK` and `CovRel u b`.
    * The decision structures (`CompactDec`): `compactQueue_out` (the first loop of
      `compact_queue` walks the list from `first` and renames the links; the second moves the links
      of every kept variable to its new index), `cqOut_ql` (after the reallocation the queue links
      exactly the active variables), `compactScores_spec`, `Heap.resize_spec`, `compact_dec`.
      The first loop (`cqLoop`) recurses on the steps to `DISCONNECT` along `next` and takes
      `ChainPre` (erased), passed down from `kissat_reduce` (`ReducePre`, proved from `DecF.ql` in
      `Exec/Hooks`, with the queue frames `ReduceHooks`). The proofs use the non-dependent forms of
      `CompactP` (`compactQueueP`, …, `reduceP`, equal to the code by `reduce_eqP`); the loop
      proofs go by induction along the list (`cqLoop_list`).
    * New global invariants (threaded through the whole search): `ActF.fixd` (the `fixed` flag holds
      exactly for the root-assigned variables), `ActF.elim` (no variable is eliminated), `ActF.fna`
      (fixed variables are inactive), `UnitsOK` (`Units`, a field of `ActInv`: the `units` stack
      holds imported external literals that are true at the root, and every imported external
      variable is exported by an unfixed variable or is on the stack), `DecF.ql` (`QueueList`: the
      doubly linked list of the queue from `first` holds exactly the active variables, the links of
      the other variables are disconnected and the search cursor is on the list; `compact_queue`
      copies the links of every kept variable, so an unlinked active variable would get stale
      links), `ReasonAt`'s binary case requires a positive level for the other literal (C asserts it
      in `compact_trail`), and `unflushed = 0` at a root-level reduce.
    Difftested against C Kissat with `--compact=1 --compactlim=0 --reduceint=10` on instances
    where a metrics build of C Kissat reports compactions (up to 60 per run), alone and with the
    other Part 1 options.

  * `probe` (`ProbeInv`, `ProbeStale`, `ProbeBackbone`, `ProbeRounds`, `ProbeTransitive`,
    `ProbeSpec`): `probe_ok`: the probing procedure meets `ProbeOK`. During probing the state is at
    the root, propagated and flushed, or refuting (`PGood`); every technique keeps it or stops at an
    unported procedure or a failed check (`PStepOK`). The ported techniques are the backbone
    computation, transitive reduction, vivification and substitution; the entries of the others stop
    with `notPorted` when they would run.
    * Backbone (`backbone.c`): the temporary assignments over the root state `S` (`BBI`: the values
      of `S` with the temporary trail literals true; each temporary literal is a decision, an
      implied unit, or implied by an earlier one through a binary clause of `S`). `bbAnalyze_spec`:
      the negation of the UIP is implied (the analyzed frontier has at most two literals). Back at
      the root (`BBI.root`) the stale levels, reasons and binary bits of unassigned variables do not
      matter (`withLR_searchInv`). `bbCandLoop_spec`, `learnBB_spec`, `backboneRounds_spec`,
      `computeBackbone_spec`, `backbone_ok`.
    * Backbone analysis without checks (`ProbeBBLev.lean`): `backboneAnalyzeLoop` takes
      `BBAnaAt` (a position `d` with two analyzed literals in `[d, t)` and the reason of every
      literal above `d` in `[d, j)`) and recurses on `t`, so `t > BEGIN_ARRAY(trail)` and the
      reasons it reads are trail literals, never UNIT or DECISION; `bbForced` assigns the
      negated UIP without a test. The certificate `BBCandPre` (`BBHooks.ana`, `kbI_ana`):
      with `d` the trail size before the last decision, propagation keeps the reasons above `d`
      and the closure of the binary watches below `d` (`bbPropagate_lev`, using the binaries-first
      watch lists `LcwOK` of `ProbeBF.lean` when `largeClausesWatchedAfterBinaryClauses` is set), so
      a conflict has both literals in `[d, t)` (`bb_conf_pos`) and the UIP lies above `d`, hence is
      unassigned after backtracking (`uip_unas`, `bbForced_spec`). `LcwOK` holds at both backbone
      calls of `probe`, after substitution (`substituteG_lcw`) and after transitive reduction
      (`trStepG_lcw`) (`ProbeHooks.bbS/bbT`, `KbI`); vivification may break it in between. The
      `notPorted` tests of the backbone rounds were dead and are removed.
    * Transitive reduction (`transitive.c`): `prioritize_rstart` (binary watches first,
      `prio_spec`). A probe (`TT`, `tWatchLoop_spec`, `tPropLoop_spec`) justifies every temporary
      literal by an allowed binary watch (in the binary prefix, not the probed watch, not removed).
      `TT.sem`: every assignment satisfying these watches and `NOT src` satisfies `dst`, so removing
      `src ∨ dst` keeps the coverage (`TL.sem`); `TT.failed_implied`: a failed probe makes `src` an
      implied unit. `TL` is the invariant of the loop over the watches of `src` (the removed watches
      are counted by `Del`), `tDelete_spec` the removal, `tFinal_spec` the state after the
      compaction of the watches of `src` (search invariants, `Cont` with a semantic `CovRel`),
      `transitiveReduce_spec`, `transitive_ok`.
    * Vivification (`vivify.c`; `PropIgnore`, `VivifyBase` to `VivifyRound`): above the root the
      state keeps the full watch invariant at the root level only (`VB`, as for `PropBeyond`): a
      level-sorted trail whose decisions are recorded in their frames (`LevelOK.fsz`: one frame per
      level), and binary reasons follow from binary clauses. Propagation ignoring the candidate
      (`PropIgnore`) keeps the candidate from becoming a reason (`NRc`). A live clause that has
      not yet been a candidate of the round keeps the one-watch form of the watch invariant
      (`VivifyWatch`: a false watch has a true literal of the clause of level at most its own;
      `OWB` for the watches below a bound while a conflict is pending on the current level). It
      holds at the root after the large clauses are watched again (`VB.ow0`, `roundSetup_spec`)
      and is kept by decisions, by propagation ignoring another clause (an ignoring step is a plain
      step for the other clauses, `stepI_eq_step_of`, `PropOW`, `PR.ow`, `assume_prop_ow`), by
      backtracking (`OWB.backtrack`) and by the changes of other clauses (`OOut`, `CRes`, `KlC`).
      So the candidate is not falsified when its assumptions start (`OW.nonFalse`): its sorted
      literals do not all reuse the decisions of a deeper trail, the assumptions end on at most as
      many levels as sorted literals (`VAX`, `OIn.ilev`), and in the instantiation branch the level
      is the number of sorted literals (`inst_level`, with `shrinkable_false`), as C asserts. The analysis (`ana_sem`) shows the
      deduced clause implied by the formula, and with irredundant reasons only the candidate an
      asymmetric tautology (removed under the semantic coverage). Every outcome (subsumed, learned
      as a unit, a binary or a shrunken clause, removed, kept or instantiated) keeps the round state
      `VC` (`vivifyClause_spec`, `vivifyRoundLoop_spec`). A round flushes the large watches
      (`flush_nw`), simplifies and schedules the candidates at the root with only binary watches
      (`NW`, `simplify_spec`, `schedule_spec`), sorts them (`sort_spec`; sorting the literals of a
      clause permutes a segment of the arena, `SortFrame`) and watches the large clauses again
      (`NW.rewatch`, `roundSetup_spec`). `vivifyRounds_spec` (the tiers), `vivify_ok`.
    * Equivalent-literal substitution (`substitute.c`; `SubstDR` to `SubstRoundSpec`): a round
      determines the representatives (`SubstDR`: Tarjan's algorithm over the binary implication
      graph, `dr_res`/`DRes`: every literal and its representative reach each other, the
      representative is the smallest literal of its component and `rep (NOT l) = NOT (rep l)`; the
      units, failed literals of roots reaching both literals of a variable, are implied, and a
      component with both literals of a variable refutes the formula), substitutes the binary
      clauses (`sb_spec`) and the large clauses (`sC_spec`), and eliminates the substituted variables
      (`re_loop`), pushing `x ↔ rep x` on the extension stack. The first round starts with all
      watches (`SearchInv`); `substitute_binaries` drops the large watches, so the later rounds and
      the rest of the first one run with binary watches only: `BSt` states the search invariants of
      the state without its large clauses (`sh`: every clause garbage, `SubstShadow`) plus the facts
      on the live large clauses. Propagation with binary watches only does not depend on the arena
      (`SubstProp`) and only assigns representatives (`AsgExt`, `SubstTrace`), so the substituted
      variables stay active and unassigned until they are eliminated (`ElimPre`, `SubstElim`). At
      the end the large clauses are watched again with nothing propagated (`bst_final`): their
      false literals are on the trail (`NoFF`). `round_after`, `round_W`, `round_B`,
      `roundsLoop_spec`, `substitute_ok'`.
      Coverage with eliminated variables (`ExtSem`, `ExtFinal`): `CovS F s := Ext.Rec F s.extTop
      s.GS`, where `Ext.Rec` states that running the extension stack on a partial assignment whose
      completions satisfy `G` yields one whose completions satisfy `F`; `GS s` are the external
      assignments agreeing with a `TauOK s` assignment on the imported variables that are not
      eliminated (`AgreeE`). `sat_final` reads the model after `extendIfNeeded` (`extendLoop_ext`:
      the port refines `Ext.ExtL`). A round keeps the coverage (`SubstCov`: the four shapes of the
      pushes of `x ↔ r`, by the value of `r` and the `incremental` option; `gs_back`: an assignment
      `τ` satisfying the state after the round gives `τ ∘ rep` satisfying the state before;
      `baseOK_gs`). The import invariants account for eliminated variables (`Imported` excludes
      them, `ExportOK`, `ExtS`: the extension stack is well formed, every eliminated position is
      used and below `2 ^ 31`; `EClean`; `ActF.elim`; compaction drops no eliminated variable).
    * Coverage is semantic (`CovS`, `TauOK`): every input clause is covered under every assignment
      satisfying the irredundant clauses and the root units, since transitive reduction removes
      irredundant clauses implied by others; with eliminated variables through the extension stack
      (see above).
    * New global invariant: `WatchStruct.binCnt` (every binary clause is watched equally often in
      the watch lists of both its literals).
    Port refactors (behavior-preserving, difftested): `probeRound` skips every step after a stop,
    `transitiveProbe`/`transitiveProbeStart`/
    `transitiveProbeEnd`, `transitiveRemove` and `transitiveReduceTicks` split
    `transitive_reduce`. Difftested against C Kissat with `--plain --simplify=1 --eliminate=0
    --congruence=0 --substitute=0 --sweep=0 --factor=0 --vivifyirr=0 --vivifytier1=0
    --vivifytier2=0 --vivifytier3=0 --probeinit=10 --probeint=10` (alone, with `--transitivekeep=0`,
    and with compaction) on instances where a metrics build of C Kissat reports backbone units and
    transitive reductions.
    Vivification asserts of C, proved instead of checked: the deduction loop terminates without
    fuel, the instantiation level is the number of sorted literals (`inst_level`), the candidate
    is live and not a reason, `solver->clause` and `solver->analyzed` are empty before the
    deduction (`VC.anaEmpty`; the analyzed stack is empty between analyses,
    `SearchInv.anaEmpty`), a learned unit is unassigned, the backtrack level of
    `vivify_learn_large` is at most the current level, a
    strengthened clause stays large and a binary strengthening keeps exactly two literals, the
    reestablished watch level is positive, the instantiated literal is false on the top level and
    unassigned after backtracking, and a simplified candidate keeps at least three literals.
    Port refactors (behavior-preserving, difftested): `vivifyReasonBacktrack` is factored out of
    `vivify_clause`, the literal loop of `large_strengthen_after_instantiation` is the recursive
    `instFilter`, and the tier rounds of `kissat_vivify` are staged (`vivifyBudgetRound`,
    `vivifyRounds`); vivification has no `notPorted` test (as in C). `Arena.chain` is computed
    tail-recursively for `clauseRefsFrom` and `rewatchClauses` (`chainArr`; the non-tail-recursive
    version overflowed the stack on large instances). Difftested with the options above with
    vivification enabled (alone and with compaction) and on SAT Anniversary Track instances.
    Substitution port (`Core/Extend.lean`, `Search/Substitute.lean`): the extension stack
    (`weaken_binary`, `weaken_unit`, `kissat_extend_solution`; `Solver.solve` extends the model
    after the search, C extends it lazily in `kissat_value`, which is not observable), the
    representatives (the Tarjan search without fuel, as above), and
    `remove_representative_equivalences` over the variables chosen before `substitute_binaries`
    (equivalent: substituted variables stay unassigned). C's assert that a component containing
    both literals of a variable has made the solver inconsistent is proven (`clash_incons`:
    the last unit reaches both literals, and the propagated root state is closed under the binary
    clauses), not checked. C's bound on the positions of eliminated variables is proven
    (`ExtS.bnd`), not checked. Options are clamped to
    their ranges as by `kissat_set_option` (`Options.clamp` in `solveCNF`, invariant `OptsOK`):
    with `substituterounds = 0`, outside C's range 1..100, `substitute_rounds` would watch the
    already watched large clauses again. Difftested with `--plain --simplify=1 --eliminate=0
    --congruence=0 --sweep=0 --factor=0 --probeinit=10 --probeint=10` (alone, with `--vivify=0`,
    compaction, `--incremental=1` and `--substituterounds=1`) on instances where a metrics build
    of C Kissat reports substituted variables, on random equivalence-chain instances and on SAT
    Anniversary Track instances.

  * `eliminate` (`eliminate.c`, `dense.c`, `propdense.c`, `forward.c`, `resolve.c`, `gates.c`,
    `ands.c`, `equivalences.c`, `ifthenelse.c`, `classify.c`; `ElimDI` to `ElimSpec`):
    `eliminate_ok`: bounded variable elimination (the model `eliminateG`) meets `ProbeOK`;
    `eliminate_okH` transfers it to the certified code. After
    `backtrack_propagate_and_flush_trail` the solver enters dense mode (`di_entry`). `DI` states
    the search invariants of the state with binary watches only and every large clause garbage
    (`dsh`), the occurrence lists of the irredundant large clauses (`occ`; `conn` once they are
    connected), the facts on the live large clauses (well formed, implied, of active variables, not
    tautological, bounded by `last_irredundant` and `first_reducible`) and the coverage of the binary
    view `bv` (`cov : CovP S (bv t)`, fewer models than a state of `S`). Every step keeps `DI`:
    dense propagation (`ElimProp`, `ElimFlush`); forward subsumption and strengthening (`ElimFwd*`:
    in-place strengthening by resolution `DI.replaceC`, duplicated binary clauses and hyper unary
    resolution `ElimFwdDup`); gate extraction (`ElimGateEq`, `ElimGateAnd`, `ElimGateIte`,
    `findGates_spec`, `GateOK`); the resolvents (`ElimGen*`, `generateResolvents_spec`: every
    resolvent is implied, and with a gate the omitted resolvents of two non-gate clauses are
    covered by the gate) and connecting them (`ElimConnRes`); weakening the clauses of the
    eliminated variable onto the extension stack (`ElimWeaken`, `ElimVar`, `ElimVarSpec`; coverage
    by `cov_elim`, an instance of `rec_elim`: an assignment of the remaining clauses extends to the
    removed ones by the value of the eliminated variable); the elimination loop and rounds
    (`ElimLoop`, `elimRounds_spec`, `eliminateVariables_spec`); dense garbage collection
    (`ElimCollect`: the compacted arena holds the same clauses, `last_irredundant` and
    `first_reducible` are recomputed); and resuming sparse mode (`ElimResume`, `ElimResumeInv`:
    after watching the large clauses again with nothing propagated, `resumeSparseModeElim_spec`
    gives the search invariants).
    New global invariants (`XInv`, a field of `SearchInv`, in `Defs.lean`): `LIOK`
    (`last_irredundant` bounds the live irredundant large clauses; if it is `INVALID_REF`, every
    live irredundant large clause precedes every live redundant one), `FROK` (`first_reducible` is
    `INVALID_REF` or a clause reference and bounds the live redundant large clauses from below), no
    live large clause is tautological and no binary clause is `a ∨ ¬a`. They are kept by learning
    (`XInv.append`), reduction (the sweep recomputes both references, `SwOK`), compaction,
    vivification (promotion updates `last_irredundant`), substitution (`XL`, a field of `BSt`; the
    rewritten clauses are not tautological, `ScanOut.nt`) and elimination.
    `WatchStruct.high` (the watch lists of the literals beyond `2 * vars` are empty) is global as
    well: the dense collection moves the clauses, so a stale watch there would dangle.
    Port checks and port changes (unreachable in C, or C stops): a watch list with `2 ^ 32` or more
    entries (C aborts in `enlarge_vectors`) stops `occurrencesLiteral` with `notPorted`; the
    elimination loop terminates on `elimMeasure` (no fuel), the rounds stop on C's
    `round == eliminaterounds` (`UInt32` round counter); a full arena
    (C aborts) leaves the resolvent out and sets `outOfResources`; the propagation at the start of
    `eliminate` finds no conflict, as C asserts (`bpft_prop_none`). The gates are kept in
    a local structure instead of `solver->gates`, and the AND-gate loop is split into named steps
    (behavior-preserving). Options are clamped to their ranges (`OptsOK`), so
    `eliminateocclim < UINT_MAX` and occurrence counts saturated at `UINT_MAX` never pass the limit.
    Difftested against C Kissat with `--plain --simplify=1 --probe=0 --definitions=0
    --eliminateinit=10 --eliminateint=10` and with `--eliminateinit=0`, alone and with
    `--forward=0`, `--extract=0`, `--ands=0 --ifthenelse=0`, `--incremental=1`, compaction,
    `--stable=1`, `--eliminatebound=0`, `--eliminaterounds=1 --eliminatebound=8192`, together with
    probing, and with all Part 1 options on top (about 30,000 runs on random instances).

  * General definitions (`definition.c`, `init_map_and_kitten` and `reset_map_and_kitten` of
    `eliminate.c`; `Search/Definition.lean`, `ElimDef`, `KittenDef`, `KittenDefCore`,
    `KittenKeep`): `findDefinition_spec`: `kissat_find_definition`, the last gate kind of
    `kissat_find_gates` (`findGates_spec`), meets `FGOut` like the other gate kinds: the found
    gate clauses satisfy `GateOK` (`GateOK.dfn`), `DI` and the frame `GFr` are kept. The solver
    holds the kitten in the field `kitten` with kitten's invariant between API calls (`KInv`);
    `initMapAndKitten` embeds a new kitten before dense mode, and `findDefinition` copies the
    embedding (`kitten->kissat`: the counters `kitten_ticks`, `kitten_propagations`,
    `kitten_solved` and the termination flag) into the kitten at its start and back into the solver
    at its end (`endDefinition`). The occurrences of `lit` and `NOT lit` are exported without the
    pivot (`kitten_clause_with_id_and_exception`) with their watch positions as identifiers.
    kitten's invariant for this use, `DK` (`KittenDef`, kept by exporting, solving, computing and
    shrinking the core and shuffling, `KittenKeep`), relates every kitten clause to an exported
    clause (`KC`, `Corr`); `defCore_falsified` (`KittenDefCore`) turns the unsatisfiable core
    (`DK.core_unsat`, from kitten's semantic theorems) into: every assignment of the external
    variables falsifies some core clause without its exception. With the assignment of the solver
    literals as external variables (`litT_tau`), the core clauses are a gate of `lit`, and a core
    with clauses of one side only implies the other literal, which is learned as a unit
    (`kissat_learned_unit`; `Implied`, `DI.unit`, `GFr.unit`). kitten's preconditions (distinct
    variables, importable literals, a literal other than the exception, fewer than `2^32`
    identifiers) are the certificate `DefPre`, passed through `findGates` and `generateResolvents`
    (`FGCert`, `GRCert`; `findGates_eqG` and `generateResolvents_eqG` relate them to the models
    `findGatesG` and `generateResolventsG`) and discharged by `grCert_of` from `DI`: live large
    clauses have no duplicate literal and are not tautological (`DI.expOK`, `IDX_eq_iff`), literals
    are below `2^31`, the occurrence counts are below `eliminateocclim < 2^31`, and the gate chain
    before it does not change the exported clauses (`defLits_eq`). C asserts that a core round
    answers 0 or 20 (`DK.round20`) and that a core identifier names a watch (`KC.coreIds_lt`); both
    are proven. The core rounds stop at `definitioncores` (`defCores`, measure `cores + 1 - i`).
    The counters `definitions_checked`, `definitions_extracted`, `definition_units` and
    `definitions_eliminated` are `METRIC`s and `STATISTIC`s and not kept; the branch with
    `traverse_one_sided_core_lemma` is only for proof output and internal checking.
    Port change: if kitten runs out of resources (its flag `outOfResources`; C aborts),
    `resetMapAndKitten` sets the solver's `outOfResources`, so the run ends with `unknown`.
    Difftested against C Kissat (`gate_def`: about 11,000 runs) with
    `--plain --simplify=1 --probe=0 --eliminateinit=10 --eliminateint=10`, alone and with
    `--definitions=0`, `--definitioncores=1`, `--definitioncores=4`, `--definitionticks=1000`,
    `--definitionticks=0`, `--ands=0 --ifthenelse=0 --equivalences=0`, compaction, `--stable=1`,
    and with the default options with `--congruence=0 --sweep=0` (also with
    `--eliminateinit=10 --eliminateint=10`), on XOR chains, threshold, random, planted and
    pigeon-hole instances and on miters, where a metrics build of C Kissat reports extracted
    definitions; the kitten counters match.

  * `preprocess` (`preprocess.c`, `propinitially.c`, `kissat_initial_sparse_collect`,
    `kissat_probe_initially`, the entry of `kissat_fast_variable_elimination`;
    `Search/Preprocess.lean`, `PreSpec`, `Exec/FramePre`): `preprocess_spec`: `kissat_preprocess`
    meets `PreAt`, what `kissat_search` needs before `luckylate` and the search loop (`PreOK`):
    result 20 refutes the formula; result 0 leaves the state flagged or a consistent, propagated root
    state with the search invariant for a formula that continues the input (`Cont`: the extension
    stack after substitution), with the options and the mode of the input and `first_reducible`
    invalid. The state after `luckyearly` (`PreState`) is propagated (`kissat_add` propagates its
    units), so the initial propagation finds nothing to propagate: it only updates the statistics
    and flushes the trail (`initialPropagation_spec`), and its conflict branch (`kissat_analyze`) is
    unreachable (its certificate is vacuous). The initial sparse collection, compacting or not,
    keeps the search invariants (`initialCollect_spec`, from `sparseCollect_spec`,
    `collect_false_out` and `compact_out`); with no live redundant large clause (`first_reducible`
    invalid, `FROK`) it leaves `first_reducible` invalid (`collect0_frame`; `sweep_frr`: after the
    sweep `first_reducible` is invalid or a kept redundant clause, from the new `SwK.frr`; the
    compacted state renames the non-compacting one with the same fields, `Ren.strip`). The rounds
    run initial probing on the invariant of search-time probing (`PRes`, `JI`) plus binaries-first
    watch lists whenever `large_clauses_watched_after_binary_clauses` is set (`PQ`, `LcwOK`): the
    backbone computation reads the flag, and from the second round on it runs after a substitution.
    The flag is unset on entry (`SearchPre`, `reach_lcw`: only substitution sets it, so `PKey` and
    `LuckyOut` now record it), substitution establishes it (`substituteG_lcw`) and the other steps
    keep it (`computeBackbone_lcw`). Substitution and the backbone computation rewrite clauses in
    place, add binary clauses and learn units, so they keep the scheduling fields and
    `first_reducible` (`PreKey`, `preprocessRounds_prk`). The round loop terminates by C's bound
    `preprocessrounds - round` (at least one round: the options are clamped). The hooks
    (`PreHooks`, `preHooksOf`, `preHooksC`) reuse those of search-time probing (`substHooksC`,
    `bbHooksC`, `subPreC`, `bbPre_of`). Congruence closure, factorization, fast variable
    elimination and sweeping were stubs that set `notPorted` when they would run; they are now
    ported (see `congruence`, `factor`, `fastel` and `sweep` below) and set `notPorted` only when
    they run out of resources. The techniques after a
    stop are skipped (`unlessNP`), and the round loop then ends by C's own exit test, since nothing
    changes. The entries of `kissat_congruence` and `kissat_sweep` return their `bool` (false on
    every early return), which selects `kissat_substitute (solver, true)` and
    `substitute_at_the_end`; congruence closure returns true when it found equivalent literals,
    sweeping returns true when it found units or equivalences, and the call with `complete = true`
    is certified (the hooks are generic in `complete`). As for `probe` and `eliminate`, the
    result is 0 (unknown) after a stop. Difftested against C Kissat with default options and
    `--congruence=0 --sweep=0 --factor=0 --definitions=0` (answers and all statistics), also on
    equivalence-chain instances.
  * Capacity (`Sizes`, `SizesSearch`, `SizesAnalyze`, `SizesCollect`): `SearchInv` (and
    `SearchInvW` and the vivification invariants `SearchInvX`, `VB`, `NW`) gained `cap : CapS s`: every
    per-variable array has room for `size` variables, `vars ≤ size`, and the scores heap has
    capacity at most `size` (`CapN`). `kissat_enlarge_variables` reallocates only when `size` is
    exceeded, so growing the variables later relies on it. The frames record that no array
    shrinks (`SzMono`: `size` and the heap capacity are kept, the other sizes do not decrease): it
    is a field of the search frames (`SFr.sz`, `SFrF.sz`, `SFrM.sz`), of the analysis frame
    (`AF0.size`) and of the outcomes of analysis and propagation (`AOut`, `CleanOut`, `CRel`, the
    propagation outcomes of `PropLit`, `PropBeyond` and `PropIgnore`), so `CapS.mono` carries the
    capacity along every search procedure. The import
    path establishes it from `CapOK` (`CapOK.capS`, `CapS.newVar`), and the compacting
    collection re-establishes it after `kissat_decrease_size` (`collect_cap`, `finTail_caps`).
    Proof-only: no code changed.

  * `factor` (`factor.c`, `kissat_fresh_literal` in `import.c`; `Search/Factor.lean`,
    `Exec/FrameFactor.lean`, `Proofs/FactorInv.lean`, `FactorRound`, `FactorQuot`, `FactorFresh`,
    `FactorAdjust`, `FactorStart`, `FactorAdd`, `FactorDel`, `FactorSpec`). Verified:
    `factorPre_of` (the certificates of the scheduling loop from the hooks `factorHooks`),
    `factor_res` (`PResX`: the search invariants for a formula over the extension variables that
    continues the formula before) and `factor_lcw`. Termination: `runLoop` on
    `(EXTERNAL_MAX_VAR − imported, heap size)` (a round that applies a quotient imports a fresh
    variable), `quotientLoop` on the unfactored literals with the certificate `QPre`; the induction
    principle of the scheduling loop is `runLoop_rec`.
    The dense state of factorization (`FI`): the invariant `DI` of dense mode at the root with an
    empty trail and the trivial coverage predicate, watch lists without duplicates whose large
    watches are occurrences of live irredundant clauses in the lists of all their literals (`FWL`),
    live clauses of activated or assigned variables (`NV`), and the coverage of the binary view
    while no allocation has failed. `factorStart_spec` establishes it after
    `kissat_enter_dense_mode` and `connect_clauses_to_factor` (`flush_large_watches` removes
    duplicate binary watches, so `FWL.nodup` holds); `factor_resume` gives the search invariants
    after `kissat_resume_sparse_mode` (the trail is empty, so the final propagation changes
    nothing). The scheduling loop keeps `FJ` (`FI` for the formula of the rounds so far, cleared
    marks, the factoring record between rounds `FP` once there is a variable, since
    `init_factoring` allocates `2 * vars` entries and a round needs an active candidate, and the
    fresh variables `FreshOK`: distinct active unassigned positive literals, which
    `adjust_scores_and_phases_of_fresh_variables` needs to relink the queue).
    A round computes the quotients (`quotients_spec`, `QOut`): the state changes only in the marks,
    the `quotient` bits and the statistics, and the quotients satisfy `QM` (the clauses of a
    quotient are distinct watches of its factor, the factors are distinct active literals, each
    clause matches a clause of the previous quotient with the same quotient literals: a matched
    clause has no repeated literals and the size of the clause it matches, so a count shows that it
    consists of the next factor and the other literals, `match_rest`); after
    `flush_unmatched_clauses` the quotients up to the best one form a matrix (`flushAll_mx`, `Mx`:
    the clauses at the same position have the same quotient literals). The formula after a round
    with the fresh variable `x` (`facF`, `roundF`) is the formula before on the other variables
    with `x` true iff every quotient clause `R_k` holds: refuting it refutes the formula before
    (`facF_unsat`), it agrees below the old variables (`facF_proj`, `fi_reformula`), and it implies
    the dividers `x ∨ f_p` (`round_div`, from the matrix: every clause of `f_p` is `f_p ∨ R_k`) and
    the quotient clauses `¬x ∨ R_k` (`round_quo`). `kissat_fresh_literal` keeps `FI` with an
    unassigned active fresh variable with empty watch lists (`fresh_spec`, `FrOut`; the variable
    growth relies on the capacity invariant `CapS`, and the new external variable is
    `importLit.size`, fresh by `ExtS.bsize` and below `EXTERNAL_MAX_VAR` by the injectivity of the
    export map, `ExtS.einj`); `addClauses_dk` and `del_hooks` carry the
    invariant `DK` of the deletion loops (the dividers, the factored quotient while no allocation
    has failed, and the matrix clauses still to delete, so that `eagerly_remove_watch` finds its
    watch: the erased certificates `DelPre`, `DelOK`, `ApplyPre`). `FacLoopHooks` gives the rounds
    that the candidate is active (`runLoop` checks it before the round) and the apply hook the
    best quotient.
    Coverage of the import map across the growth: `ExtS` gained the injectivity of the export map
    on the internal variables and `importBits.size = importLit.size`; the elimination proofs use
    `DGoodL` for any bound of the live literals (the fresh variables enlarge it).
    DEVIATION: when the arena is exhausted while a factored quotient clause is allocated, C aborts
    (`kissat_fatal`); the port sets `outOfResources`, finishes factorization and then stops with
    `unknown` (`notPorted`), since the matrix was deleted without its replacement. The coverage of
    `FI` is only claimed while `outOfResources` is unset.
    Difftested against C Kissat with `--congruence=0 --sweep=0 --definitions=0` and variants of the
    factorization options (`preprocessfactor`, `factordelay`, `factoreffort`, `factorstructural`,
    `factorsize`, `factorhops`, `factorcandrounds`, `factoriniticks`) on families with at-most-one
    constraints (answers and all statistics; factorization fires in about 40% of the runs).
  * `fastel` (`fastel.c`; `Search/Fastel.lean`, `Exec/FrameFastel.lean`, `Proofs/FastelView.lean`,
    `FastelProp`, `FastelFlush`, `FastelInv`, `FastelUnits`, `FastelFfs`, `FastelOcc`, `FastelStep`,
    `FastelNew`, `FastelDfr`, `FastelLL`, `FastelTail`, `FastelTailDI`, `FastelTailCov`,
    `FastelElim`, `FastelCount`, `FastelCountLL`, `FastelLimited`, `FastelAttempt`, `FastelLoop`,
    `FastelSpec`). Verified: `fastelPre_of` (the erased certificates of the rounds from the hooks
    `fastelHooks`), `fastelIf_res` (`PRes`: a refuted state or the search invariants for a formula
    with fewer models; the eliminated variables are repaired through the extension stack),
    `fastelIf_lcw` (resuming sparse mode keeps only the binary watches and watches the large
    clauses after them) and `fastelIf_fk` (the scheduling fields and `first_reducible`).
    Termination: the rounds recurse on `fastelrounds − round`, every other loop on its remaining
    positions.
    The view (`fv`): `kissat_delete_binary` leaves the watch of a deleted binary clause in the list
    of its other literal, so after an elimination the lists hold binary watches of eliminated
    variables until `flush_occurrences` or `flush_eliminated_binary_clauses` drops them. `fv` drops
    these watches. On the view the invariant of dense mode `DI` holds; dense propagation and the
    flush of the units commute with the view (`densePropagateLiteral_fv`, `denseHooks_KV`,
    `flush_fv`, up to the schedule), and so do new clauses over variables that are not eliminated
    (`fv_newClause`). The invariant of the loops `FA Φ E T0 t` (`FH` at the heads, where `T0` is
    the trail): `DI` on the view with every irredundant large clause connected, fewer models of the
    binary view than the start `E` unless out of resources, clear marks, and no literal of `T0` in
    a live irredundant large clause (so `flush_occurrences` finds every connected clause with a
    true literal garbage and never takes that branch, `flushOccSatLoop_nop`). `fastelStart_spec`
    establishes `FH` after `kissat_enter_dense_mode` and `kissat_connect_irredundant_large_clauses`;
    `flushOcc_spec` (the compaction in place, with `OccI` stated on the state with the original
    lists) and `gatherCandidates_spec` keep it; `tryToFastEliminate_spec` gives a refuted state or
    `FA`, and `flush_FA` gives `FH` again after `kissat_flush_units_while_connected`.
    Counting the resolvents (`resolvents_limited`, `can_fast_resolve*`; `cfrBL_spec`, `cfrLL_spec`,
    `resolventsLimited_spec`) can learn units, delete satisfied clauses and strengthen an
    antecedent (add a resolvent that subsumes it and delete it, `cfrSub_spec`). Every step keeps
    `FA` and the frame `CRF` (the watches of the literals of the pivot, the `eliminated` flags, the
    active flag of the pivot and the clause references), so the loops over the lists taken at the
    start are C's loops: C reloads its pointers into the lists after every resolvent, but their
    contents do not change, since no resolvent contains the pivot. `do_fast_eliminate` resolves all
    pairs (`dfrBB_spec`, `dfrBL_spec`, `dfrLL_spec`; `SOut`: the resolvents added cover the pair,
    `Cov2`; `doFastEliminate_spec`). With all pairs covered, deleting the clauses of the pivot and
    pushing them on the extension stack (`fast_delete_and_weaken_clauses`, which simulates
    `weaken_clauses` of bounded elimination, `fdw_sim`) keeps the coverage of the input (`fe_cov`)
    and `DI` on the view (`fdwTail_DI`, `fdwTail_FA`). `fastelEnd_spec`: resetting the `eliminate`
    flags, flushing the binary clauses of eliminated variables and resuming sparse mode give a
    refuted state or a search state with fewer models.
    The gathering of the candidates keeps C's `const unsigned not_lit = LIT (pivot)`: the score
    counts the occurrences of `LIT (pivot)` twice and the list of `NOT (LIT (pivot))` is not
    flushed there. Only the choice of the candidates depends on it: `try_to_fast_eliminate`
    flushes both lists, and the invariants do not need flushed lists.
    DEVIATION: when the arena is exhausted while a resolvent or a strengthened clause is allocated,
    C aborts (`kissat_fatal`); the port sets `outOfResources`, finishes fast elimination and then
    stops with `unknown` (`notPorted`), since the clauses of an eliminated variable may have been
    deleted without all their resolvents. The coverage of `FA` is only claimed while
    `outOfResources` is unset.
    Difftested against C Kissat with `--congruence=0 --sweep=0 --fastel=1`, alone and with
    variants of the fast elimination options (`fastelrounds`, `fasteloccs`, `fastelim`,
    `fastelclslim`, `fastelsub`) and of preprocessing (`preprocessrounds`, `preprocessprobe`,
    `stable`, `--definitions=0 --factor=0`, `--plain --preprocess=1`), on the families of the other
    gates (answers and all statistics; 4,800 runs: a variable is fast eliminated in 3,068 of them,
    a clause subsumed in 1,502 and strengthened in 1,572).
  * `sweep` (`sweep.c`; `Search/SweepBase.lean`, `Search/Sweep.lean`, `Proofs/KittenSweep.lean`,
    `KittenLim`, `KittenSweepSem`, `SweepPart`, `SweepStale`, `SweepInv`, `SweepDense`, `SweepBin`,
    `SweepEnv`, `SweepCore`, `SweepFrames`, `SweepSched`, `SweepCI`, `SweepBB`, `SweepEqc`,
    `SweepSubst`, `SweepEqv`, `SweepRound`, `SweepResume`, `SweepLoop`, `SweepSpec`). Verified:
    `sweepPre_of` (the erased certificates of `kissat_sweep`: the scheduling chain and the hooks
    `swHooks` of the main loop with their invariant `SwLJ`), `sweep_res` (`PRes`: a refuted state
    or the invariant of probing for the same formula), `sweep_lcw` and `swStep_res` (the sweeping
    step of probing and of initial probing). Termination: see `TERMINATION.md`; the main loop
    recurses on `sweepMeasure`, whose decrease is a field of the hooks (`SweepHooks.dec`).
    Kitten (`KittenSweep`, `KittenLim`, `KittenSweepSem`, new theorems only): one kitten serves the
    whole sweep. `SKn` is its API invariant (kept by `kitten_clear`, `kitten_clause`,
    `kitten_solve`, `kitten_flip_literal` and the core traversal), `kittenSolve_zero` (the answer 0
    only at the ticks limit, on termination or out of resources), `kittenSolve_assumed` (after 10
    the assumptions are true, which makes the refinement of the candidates progress), `LFr` (the
    API keeps the ticks limit and the termination flag). `KSS Φ P k`: the original clauses of kitten
    hold in every model of `Φ` through the exports (`KOK`), the exported variables satisfy `P`, and
    the core stack is empty unless the status is 21. Then an answer 20 under the assumptions `a`,
    `b` implies `¬a ∨ ¬b` (`sweepSolve2_unsat`), and the clauses of the clausal core that `save_core`
    traverses are implied (`saveCore_coreL`). Kitten's counters (`kitten_ticks`,
    `kitten_propagations`, `kitten_solved`) are copied into the kitten at `init_sweeper` and
    written back at `release_sweeper` (`releaseKitten`).
    The invariant of dense mode is non-strict during sweeping: `DI` gained a flag `strict`; with
    `strict = true` (bounded and fast elimination) every large watch is a watch of a clause that
    contains its literal, as before; with `strict = false` a large watch may be stale (`Stale`: its
    literal is in the clause, false, or no longer a representative, `NR`), since C keeps the watch
    of a substituted literal and of the false literals removed from a clause. The watches of the
    live irredundant clauses are unique for representatives (`Uniq`). A round (`SwRI`/`SwRS`)
    keeps `DI` at the propagation position of its start, the units on the trail, the
    never-activated variables (`NSame`) and the exportable clauses (`EnvOK`); between rounds
    (`SwB`) everything is propagated. The environment exports the unassigned literals of watched
    clauses, which are implied (`envLoop_rs`, `EnvI`, `envQOK_kss`); the candidates keep `CI`
    (`sweepCandidates_ci`): the units of the cores are implied (`add_core`, `CoreOK`,
    `saveAddClearCore_ci`), the backbone and partition loops keep `CI` (`sweepBackboneLoop_ci`,
    `sweepPartitionLoop_ci`). An equivalence (`sweepEquivalence_rs`) adds both binary clauses
    `lit ∨ ¬other`, `¬lit ∨ other` and substitutes the larger literal and its negation in the
    connected clauses (`substituteConnectedClauses_spec`): with the binary clauses present, every
    rewritten clause is implied and the new database implies the old one, so the formula stays the
    same. `sweepDense_b` gives `SwB` after the dense propagation; `sweepFinish_spec` and
    `resumeS_inv` give the search invariant after `release_sweeper`, `kissat_resume_sparse_mode`
    (the large clauses are rewatched with sorted literals, `sortLiterals_root0`) and the final
    `kissat_probing_propagate`.
    DEVIATION (`kittenTicksLimitHit`): a kitten out of resources (C truncates its watch references
    or breaks its queue order) counts as hitting the ticks limit, since kitten answers 0 to every
    call then and the partition loop would try the same candidates without end; `release_sweeper`
    then sets the solver's `outOfResources`, and sweeping finishes and stops with `unknown`
    (`sweepEnd`, `notPorted`), as for fast elimination and factorization.
    Difftested against C Kissat (`gate_sweep`) with the default options with `--congruence=0`,
    alone and with variants of the sweeping options (`sweepcomplete`, `sweepeffort`,
    `sweepclauses`, `sweepdepth`, `sweepmaxdepth`, `sweepfliprounds`, `sweeprand`, `sweepvars`,
    `preprocessweep`) and of probing (`probeinit`, `probeint`, `stable`,
    `--definitions=0 --factor=0`), on parity, XOR-chain, random k-SAT and miter instances (answers
    and all statistics; 7,000 runs: sweeping found equivalences in 3,610 of them and units in
    2,335; two random k-SAT runs with `--sweepcomplete=1` exceed the 60 s limit of the gate, where C
    takes 8 to 12 s, and match C with a longer limit).
  * `congruence` (`congruence.c`; `Search/Congruence.lean`, `Search/CongruenceMain.lean`,
    `Exec/FrameCong.lean`, `Proofs/CongSem.lean`, `CongSub`, `CongCI`, `CongGateSem`, `CongInv`,
    `CongSort`, `CongFlush`, `CongEnter`, `CongPrimE`, `CongAnd`, `CongXor`, `CongIte`,
    `CongFinish`, `CongResume`, `CongExtract`, `CongPrimW`, `CongFind`, `CongSimp`, `CongProp`,
    `CongFsm`, `CongTop`, `CongSpec`). Verified: `congPre_of` (the erased certificates of
    `kissat_congruence` during probing), `congruence_res` (`PRes`: a refuted state or the invariant
    of probing for the same formula), `congruence_lcw` and `congStep_res`/`congStep_lcw` (the
    congruence step of probing and of initial probing). The body (`run_top`, `CongTop`) runs the
    phases `extract_gates` (`extract_spec`), `find_units` (`findUnits_spec`), `find_equivalences`
    (`findEquiv_spec`), `propagate_units_and_equivalences` (`propagateLoop_spec`) and
    `forward_subsume_matching_clauses` (`fsm_spec`) or `reset_closure` (`resetClosure_spec`).
    The soundness argument:
    * The closure invariant `CI` (`CongCI`): every live gate holds under every model of the
      formula (`GOK`, `GateSem`), and every literal has the value of its representative under every
      model (`ReprSem`, `findRepr_val`). Two gates with the same tag and the same right-hand side
      have outputs with the same value (`gateSem_congr`), so merging the outputs of congruent gates
      (`find_gate` in `new_*_gate`, `mergeE_spec`, `mergeW_spec`) only merges literals with the same
      value (`SameVal`). The gate table is only used to find candidates: a found gate is checked to
      have the same tag and inputs, so hash values and collisions play no role (and no property of
      floating point numbers is used).
    * Gate extraction runs in dense mode from the root state `u` (`EI`, `EF`: the solver only
      differs from `u` in scratch fields and in satisfied irredundant clauses that became garbage).
      The AND gates come from a base clause and the binary clauses of its negated literals
      (`CongAnd`: the saved binary clauses have no duplicates, `flushLargeWatchesIrredundant_nodup`
      and the deduplication of `extract_binaries`, so counting matched binary watches finds them
      all); the XOR gates from the `2ⁿ` clauses of one parity (`CongXor`: the sign patterns of
      `inc_lits` cover all patterns, `cov_all`, and the clauses then force the parity, `xor_true`);
      the ITE gates from two pairs of conditional equivalences (`CongIte`). Extracted binary
      clauses strengthen ternary clauses by saved binary clauses (`extractBinaries_spec`: the
      saved pairs are sorted by groups for `find_binary`, `enter_sorted`, `findBinary_iff`).
      `reset_extraction` watches the saved binary clauses again and resumes sparse mode
      (`finish_spec`, `resumeR_spec`: the root trail may hold propagated units, and propagating it
      again assigns nothing).
    * Propagation (`WI`, sparse mode at the root): the two binary clauses of every representative
      link are satisfied at the root or watched binary clauses up to root-false literals (`Links`,
      `SubB`), so at a propagated
      consistent state a literal and its representative have the same value (`reprVal`). The
      assertions of `merge_literals` (the representatives are unassigned) and of
      `add_binary_clause` (both literals unassigned after the unit checks, `addBinW_spec`) follow.
      Learned units and binary clauses are implied (`learnUnitW_spec`, `addBinW_spec`), so the
      formula stays the same (`Cont`). Simplifying and rewriting a gate keeps its semantics under
      every assignment that agrees with the root values (`CongGateSem`); an ITE gate that becomes
      an AND gate adds binary clauses that are not falsified, by unit propagation over the four
      clauses of the ITE gate, which stay in the database up to the classes of the
      representatives (`ITEC`, `Sub`). The live ITE gates in the occurrences of a literal contain
      its variable (`OccITE`), which proves the assertion `then_value || else_value` of
      `simplify_ite_gate`. The right-hand sides of XOR gates have no duplicate literals (`XorND`),
      which the parity argument of `rewrite_xor_gate` needs; `repr[NOT i] = NOT repr[i]`
      (`ReprNeg`), so the classes of negated literals are merged together. Binary watches stay
      before large watches (`LcwOK`, which probing keeps) as long as no scheduled literal was
      propagated, unless a literal is scheduled (`LB`): only merges add binary clauses before
      that, and they schedule a literal. The schedule is not dequeued before
      `propagate_units_and_equivalences` (`WOH`, `findEquivalences_head`), so if it propagates
      no equivalence, the binary watches are still first (`propagateLoop_spec_head`).
    * Forward subsumption modulo representatives (`CongFsm`): irredundant clauses that are
      satisfied, contain complementary representatives, or are subsumed modulo representatives
      by a connected clause are deleted. Under every assignment that satisfies the remaining
      irredundant clauses a literal and its representative have the same value (the binary
      clauses of the links are never deleted), so the deleted clauses stay satisfied: the
      remaining clauses imply the old ones (`CovRel`) and the formula is the same.
    Termination: `find_units` and `find_equivalences` restart on the same variable after a unit or
    a merge, which deactivates a variable or decreases the number of representatives; the rounds
    of `propagate_units_and_equivalences` decrease the number of representatives plus the
    scheduled literals still to propagate (see `TERMINATION.md`).
    C asserts that `extract_binaries` pushed one pair per strengthened clause
    (`after - before == extracted`); the port counts with C's `extracted` and proves the
    assertion (`addBinaryClause_push`: a strengthened pair has two distinct, non-complementary,
    unassigned literals).
    DEVIATION (`index_gate`): when the gate table has reached `MAX_HASH_TABLE_SIZE` (2^32 slots)
    and every slot holds a gate, C searches for a free slot forever; the port does not index the
    gate and sets `outOfResources`, and congruence closure finishes and stops with `unknown`
    (`notPorted`), as for fast elimination, factorization and sweeping.
    Difftested against C Kissat 4.0.5 (`gate_cong`) with the default options with `--sweep=0`,
    alone and with variants of the congruence options (`congruenceands`, `congruenceites`,
    `congruencexors`, `congruencebinaries`, `congruenceonce`, `congruencexorarity`,
    `congruenceandarity`, `congruencexorcounts`, `preprocesscongruence`) and of probing
    (`probeinit`, `probeint`, `stable`, `--definitions=0 --factor=0`), on miters of two copies of
    a circuit with duplicated AND, XOR and ITE gates, XOR-chain, parity, equivalence-chain and
    miter instances (answers and all statistics; 8,400 runs: congruence closure merged literals
    in 4,620 of them and found congruent gates in 5,465).

### Findings (not bugs, implicit invariants made explicit)
* In `substitute_connected_clauses` (sweep.c), the branch that keeps more than two literals
  declares `unsigned *q = lits;`, which shadows the watch pointer `q`, so its final `q--` does not
  remove the watch: the substituted clause stays in the watch list of the substituted literal
  (and is also watched by the representative unless it was already). The port keeps this
  (`substWatch` returns `.keep`). It is harmless: the literal is no longer a representative and
  its variable is not swept again in this sweep, and resuming sparse mode flushes all large
  watches. The proofs allow such stale large watches in dense mode (`DI` with `strict = false`,
  `Stale`, `Uniq`).
* `kitten` models C's overflow of its watch references as the sticky flag `outOfResources`,
  after which it answers 0 to every call; the loops of `sweep_variable` stop only at the ticks
  limit or on termination, so the port counts it as hitting the limit (see `sweep` above).
* `kissat_fresh_literal` asserts `imported <= EXTERNAL_MAX_VAR` and refuses a fresh variable only
  when `imported == EXTERNAL_MAX_VAR`. If the input uses the external variable `2^30 − 1`, the
  import stack has `2^30` entries, the assertion fails, and release Kissat imports the extension
  variable `2^30`, outside the legal range (with enough of them the internal literals no longer fit
  in 31 bits). The port refuses when `imported >= EXTERNAL_MAX_VAR` (a documented deviation that
  agrees with C wherever the assertion holds).
* `next_factor` skips candidate literals with `next > initial`, where `initial` is the number of
  literals at the start of factorization; `>=` was probably intended (to skip the literals of the
  extension variables). This only affects heuristics (the port follows C).
* `first_factor` skips binary watches with a `continue` only in debug builds (`#ifndef NDEBUG`), so
  release and debug builds count different ticks. The port follows the release build.
* `apply_factoring` deletes the clauses of the matrix with `eagerly_remove_watch`, which only
  asserts that the watch is present (`p != end`). This holds because the watch lists have no
  duplicates during factorization: `kissat_enter_dense_mode` removes duplicate binary watches
  (`flush_large_watches`), every new binary clause contains the fresh literal or its negation,
  whose lists start empty, and two binary clauses of one quotient differ (`FWL.nodup`, `DK.rem`).
* `find_first_and_gate` (congruence.c) asserts `~(tmp & 2)` on the mark of a matched literal.
  The bitwise complement of `0` or `2` is never zero, so the assertion always holds;
  `!(tmp & 2)` was probably intended (no binary clause is matched twice). The AND gate extraction
  counts matched binary watches and needs exactly that: the saved binary clauses have no
  duplicates (`flushLargeWatchesIrredundant_nodup` and the deduplication of `extract_binaries`).
* `simplify_ite_gate` asserts `then_value || else_value` when the condition is unassigned. It
  holds because a live ITE gate is only in the occurrences of the literals of its inputs, so the
  assigned literal whose gates are simplified is a branch (`OccITE`).
* When `rewrite_ite_gate` turns an ITE gate into an AND gate, `add_binary_clause` asserts that its
  literals are unassigned after the unit checks (no two false literals). This follows from unit
  propagation at the root over the four clauses of the ITE gate, which stay in the database up
  to the classes of the representatives (`ITEC`). `merge_literals` asserts that the
  representatives are unassigned; this holds because a literal and its representative have the
  same value at a propagated root (`reprVal`). The assertions `rhs[0] < rhs[1]` and
  `rhs[0] != NOT (rhs[1])` after the rewrite are not needed for soundness and are not proved (the
  proofs do not track that the inputs of an ITE gate have distinct variables).
* In the keep case of `rewrite_ite_gate` with a congruent gate, `find_ite_lits` rewrites `g->rhs`
  in place before `merge_literals`, so a gate with a negated output is wrong for a moment. This is
  harmless because `merge_literals` does not read the gates.
* Binary clauses that `merge_literals` adds in sparse mode are watched after the large watches.
  Kissat still has binary watches first at the end (`large_clauses_watched_after_binary_clauses`)
  because every such merge schedules a literal, so an equivalence is propagated and
  `forward_subsume_matching_clauses` rewatches all clauses when sparse mode is resumed (`LB`).
* `index_gate` loops forever when the gate table has reached `MAX_HASH_TABLE_SIZE` and every slot
  holds a gate (see the deviation under `congruence`).
* `last_irredundant` does not always bound the live irredundant clauses. `reduce` collects from
  `first_reducible`; if every clause from there on is dropped, `sparse_sweep_garbage_clauses` sets
  `last_irredundant` to `INVALID_REF` although irredundant clauses precede `first_reducible`.
  Kissat stays sound: no live redundant clause precedes `first_reducible`, so the irredundant
  clauses precede every redundant one, `kissat_update_last_irredundant` (promotion from
  `INVALID_REF`) only moves the reference to a later clause, and
  `kissat_connect_irredundant_large_clauses` only stops early when the reference is valid. The
  proof uses this weaker invariant (`LIOK` with its `INVALID_REF` case, together with `FROK`).
* Elimination relies on the absence of tautological clauses (a resolvent of a tautology would keep
  the eliminated variable); the proof makes it a global invariant (`XInv.taut`, `XInv.btaut`).
* Forward subsumption does not check that the subsuming clause differs from the candidate. This
  holds because the candidates are distinct (the radix sort permutes them, `radixSortArray32_nodup`)
  and a candidate stays live until it is processed (flushing only removes connected clauses).
* The AND-gate extraction assumes that the watch lists contain no garbage (asserted in C); the
  occurrence flush before it ensures it. Duplicated binary clauses yield extra copies of a gate
  clause, so a gate clause may also be an antecedent (`GateOK.taut`).
* `eliminate_variables` computes `complete = !remain && !last_round_eliminated` with the
  function's own `last_round_eliminated`, which is always zero, and `remain` is read after the
  schedule is released. This only affects heuristics (the port follows C).
* C allocates one mark per literal; `flush_large_watches` removes duplicate binary watches with
  marks indexed by the other literal. The proof makes the size explicit (`MarksClean`:
  `2 * vars ≤ marks.size`), which also gives the symmetric watch counts (`WatchStruct.binCnt`)
  after the duplicate removal.
* Transitive reduction removes one watch of the reduced clause from the watch list of `dst` and
  marks the other one in the list of `src`. If binary watches were only symmetric as sets, a
  duplicated binary clause watched twice on one side and once on the other could keep a one-sided
  watch. Kissat always watches a binary clause once on each side; the proof makes this explicit as
  `WatchStruct.binCnt`.
* `compact_queue` compares the old index `idx` of each visited variable with
  `queue.search.idx`, which it may already have set to a new index. If a later variable on the list
  has an old index equal to that new index, the cursor moves to that later variable. This is
  harmless: the cursor stays on the list (all the proof needs), and it only moves towards `last`, so
  the variables after it remain a subset of those after the intended position.
* `kissat_resume_sparse_mode` re-propagates the root trail after the walk. If that found a
  conflict, C would set `inconsistent` and continue the search loop (`kissat_rephase` does not check
  it). It cannot happen because the trail is empty at the walk: `unflushed` counts the root-level
  trail literals (asserted in `kissat_flush_trail`), and a conflict-free search propagation at the
  root flushes the trail.
* `flush_large_watches` deletes binary clauses with an assigned literal (only asserted to be
  satisfied). They are root-satisfied by the binary root condition of the watch invariant at a
  fully propagated root.
* `shrink_along_binary` (shrink.c) ignores a failing `shrink_literal` on the binary reason
  literal, and so does the port. It is sound because a binary reason literal has the level of
  the implied literal (`ReasonAt`; binary propagation and `kissat_assign_binary` use the level of
  the other literal), which is the block level (`ShLvl`), so `shrink_literal` returns `0` or `1`
  (`shrinkLiteral_spec`). Shrinking never resolves a decision (`shrink_along_reason` asserts
  it): while more than one literal is open, another shrinkable literal of the block level lies
  below `uip` on the trail, so `uip` does not start its level (`reason_ne_decision_lvl`, from
  `DecOK`). Every block literal becomes shrinkable (`push_literals_of_block` asserts it): block
  literals are distinct, on the block level and not yet shrinkable (`shrinkBlockLits_spec`).
  The trail walk starts at `max_trail` without checks: `assigned[idx].trail` is the trail
  position of every assigned literal above the root (`TPos`, a `LevelOK` field kept by assigning,
  backtracking and compaction), and `next_block` takes the maximum over the block
  (`nextBlock_mt`). The shrinkable stack is empty when a block is shrunk
  (`minimize_and_shrink_block` asserts it): it is empty between analyses (`shrinkEmpty` in the
  search invariants, threaded like `levelsEmpty`), analysis and minimization do not touch it,
  and every shrunk block ends with `reset_shrinkable` or `mark_shrinkable_as_removable`
  (`DInv.sempty`, `BPre.sempty`).
* `Proofs/Minimize.lean`: `minimize_all` (the minimization recursion keeps `removable` marks
  justified).
