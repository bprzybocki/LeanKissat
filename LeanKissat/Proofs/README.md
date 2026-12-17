# The proofs

This is a guide to the correctness proofs. It covers what the main theorems say, the invariants
behind them, the patterns that recur in the proofs, where each technique is proved, how
termination is shown, and the facts about C Kissat that the proofs make explicit. Paths are
relative to `LeanKissat/`.

## The main theorems

`Exec/Solve.lean`:

```lean
theorem solveCNF_unsat_sound :
    (solveCNF opts F).1 = 20 → F.Unsat
theorem solveCNF_sat_sound :
    (solveCNF opts F).1 = 10 → F.Sat (modelOf (solveCNF opts F).2)
```

* `solveCNF opts F` does what the binary does after parsing: create the solver with the options
  clamped to Kissat's ranges (`Options.clamp`), reserve `F.maxVar` variables
  (`kissat_reserve`), add every clause literal by literal (`kissat_add`, `addClause` in
  `Proofs/Spec.lean`) and call `Solver.solve` (`kissat_solve`, followed by the extension of a
  model to the eliminated variables). Variable `v` of `F` is the DIMACS variable `v + 1`.
* `solveCNF` is noncomputable: it uses `reserveP` and `addP` (`Proofs/SearchP.lean`), forms of
  `kissat_reserve` and `kissat_add` without the erased preconditions. The solver interface of the
  binary (`Exec/Solve.lean`) uses `reserve` and `add`, equal to them by `Solver.reserve_eqP` and
  `Solver.add_eqP`.
* `modelOf s v` is `kissat_value (solver, v + 1) > 0`.
* The theorems hold for every `F`. The proofs split on `CNF.ValidVars F` (`Proofs/Spec.lean`):
  every DIMACS variable is at most `EXTERNAL_MAX_VAR = 2^30 − 1`. If it fails, `kissat_reserve`
  sets `outOfResources` where C aborts, adding the clauses keeps the state flagged
  (`import_flagged`), and the result is 0 (`solveCNF_of_not_validVars`). If it holds,
  `import_spec` (`Proofs/Main.lean`) describes the state handed to `kissat_solve`.
* `AppReach s` (`Exec/Reach.lean`): `s` is reachable through the API calls of the application
  (init, reserve, add, limits). `appReach_inv` (`Exec/ReachInv.lean`) gives the search invariants
  once no clause is incomplete, and `reach_pre` gives `SearchPre`, the precondition of
  `kissat_search` (`Exec/Search.lean`). `kissatSearch_spec` is the specification of the search.
* Results other than 10 and 20 carry no claim.

## Semantic view of a solver state

`Proofs/Defs.lean` reads the concrete fields through the total accessors the code uses (`get!`).

* The database `InDB s`: the literal lists of the live (non-garbage) arena clauses (`LiveRef`,
  in arena order `refsL`) and of the binary watches (`BinWatched`). `InIrrDB s` is its
  irredundant part; all binary clauses are irredundant.
* The assignment: `IsTrue`, `IsFalse`, the level `lvl`, the trail `trailL` and the frames.
  `pushLevel s p` is the decision level that was current when trail position `p` was pushed.
* A formula is a set `Φ : (Nat → Bool) → Prop` of assignments of the internal variables.
  `Implied Φ c` (`Proofs/Justify.lean`): every assignment of `Φ` satisfies `c`. The input enters as
  `PhiF` (`Proofs/Final.lean`): the assignments satisfying `F` through a map of CNF variables to
  internal variables.

## Invariants

`SearchInv Φ s` (`Proofs/Decide.lean`) holds between two search steps. Its parts:

1. **Structure** (`SInv` in `Proofs/SearchProp.lean`, with `XInv`, `ActInv`, `ImportOK`,
   `CapS`): array sizes and literal ranges, a consistent trail with levels and frames
   (`LevelOK`), a valid arena layout, watch lists (`WatchStruct`: every live large clause is
   watched by its first two literals, every binary clause once on each side), reasons
   (`ReasonAt`), the import map, the activity of variables, the VMTF queue and the score heap.
2. **Implied** (UNSAT direction): every clause of `InDB s`, every root-level true literal and
   every binary reason is implied by `Φ` (`DBImplied`, `RootImplied`, `BinImplied`). A reason
   contains its literal, and its other literals are false, earlier on the trail and of no larger
   level.
3. **Covered** (SAT direction): `CovS F s` (`Proofs/SearchStep.lean`). Under every assignment
   that satisfies the irredundant clauses and the root-level units (`TauOK`), running the
   extension stack yields an assignment that satisfies every input clause. `Cont Φ s Φ' t`
   ("`t` continues `s`") states that refuting `Φ'` refutes `Φ` and that coverage carries over
   from `s` to `t` (`CovRel`).
4. **Watch invariant** (SAT direction), per watch: `InvSAt s P c` (`Proofs/Defs.lean`). If a
   watch of `c` is false and propagated before the pointer `P` with push level `k`
   (`PropFalseAt`), then `c` has a true literal of level at most `k`. For binary clauses only the
   second watch is constrained, since the first watch is the second watch of the other order of
   the clause. With chronological backtracking the trail is not sorted by level;
   `kissat_sort_literals` keeps the invariant when a clause with a true and a false literal is
   watched again, by watching the false literal latest on the trail (`sortLiterals_elev`,
   `Proofs/SortElev.lean`). After full propagation the invariant makes the assignment closed under
   unit propagation (`upc_of_invS`), so the propagation of
   `kissat_backtrack_propagate_and_flush_trail` finds no conflict, as C asserts
   (`bpft_noConflict`, `Proofs/BpftNoConf.lean`; `run_subT`, `Proofs/PropSub.lean`).

The theorems follow:

* **UNSAT.** `inconsistent` is set only by a conflict at the root (or an empty clause). All
  literals of that clause are root-false, hence implied false; by invariant 2, `Φ` has no model,
  and `PhiF` turns this into `F.Unsat`.
* **SAT.** With every variable assigned, everything propagated and no conflict, invariant 4
  gives every database clause a true literal; invariant 3 then satisfies every input clause after
  the extension stack runs (`sat_final`, `Proofs/ExtFinal.lean`; `extendLoop_ext`).
* **Learned clauses** are the negation of a cut of the implication graph: every literal of the
  conflict is derivable by reasons from the cut, so the clause is implied (`Proofs/Derive.lean`,
  `Proofs/Deduce.lean`).

## Proof patterns

* **Erased certificates.** Where C relies on a fact it never checks (a loop finds what it looks
  for, an index is in range, an assertion holds), the Lean function takes that fact as a `Prop`
  argument, which the compiler erases. Examples: `PropPre` for propagation, `BpftPre`, `MinCert`
  for minimization, `RandomPre` for random decisions. The callers prove the certificates.
* **Hooks.** A procedure that calls others takes their certificates in one structure (`ProbeHooks`,
  `ElimHooks`, `PreHooks`, `RephaseHooks`, `ReduceHooks`, `WarmHooks`, `DenseHooks`,
  `SweepHooks`). The search loop takes the scheduled procedures as `Procedures I`
  (`Search/Search.lean`); `mkProcedures` (`Search/Api.lean`) builds them from hooks, and
  `procedures` (`Exec/Hooks.lean`) is the instance the solver runs. The hooks are proved in
  `Exec/Hooks.lean` and in files such as `Proofs/ProbeHooksC.lean` and
  `Proofs/ElimHooks.lean`.
* **Models of the code.** Most proofs reason about non-dependent copies of the certified code
  (suffix `G` or `P`: `Proofs/PropG.lean`, `Proofs/CallG.lean`, `Proofs/ElimG.lean`,
  `Proofs/SortModel.lean`, `Proofs/SearchP.lean`, `Proofs/MinimizeP.lean`,
  `Proofs/CompactP.lean`). Lemmas named `…_eqG` and `…_eqP` show that the certified code equals
  the model for every certificate.
* **Procedure specifications.** `ProcsOK` (`Proofs/SearchStep.lean`) collects the specifications
  of the scheduled procedures. A probing or elimination step ends in `PRes`
  (`Proofs/ProbeInv.lean`): it stopped, or `PGood` holds (refuted, or at the root, propagated and
  flushed, with the search invariants for a formula that continues the start).
* **Frames.** Keys list the fields a step keeps: `SKey` (`Proofs/SchedFrame.lean`, the fields the
  search-loop measure reads) and its extensions `SwKey`, `PreKey`, `FacKey`, as well as `PKey`,
  `QKey` and `Flg`. `ProcsProg` (`Exec/Loop.lean`) states that each procedure decreases the budget
  of the search loop (it moves its own limit past `CONFLICTS`, see "Termination").
* **Stops.** `Flagged s` (`overflowed` or `outOfResources`) ends the run with 0 (unknown). The
  specifications have a flagged case that claims nothing.

## Where each technique is proved

| Technique | Code | Main proofs |
|---|---|---|
| propagation | `Search/Propagate.lean` | `searchPropagate_spec` (`Proofs/SearchProp.lean`), `Proofs/Prop*.lean` |
| analysis, minimization, shrinking, on-the-fly strengthening | `Search/Analyze.lean`, `Search/Minimize.lean` | `analyze_spec` (`Proofs/AnalyzeSpec.lean`), `deduceFirstUip_specO` (`Proofs/OtfsDeduce.lean`), `Proofs/Otfs*.lean`, `Proofs/Shrink.lean` |
| learning, eager subsumption | `Search/Learn.lean` | `learnClause_spec`, `eager_spec` (`Proofs/Eager.lean`) |
| decisions, restarts, mode switching, reordering | `Search/Decide.lean`, `Search/Search.lean`, `Search/Reorder.lean` | `decide_spec` (`Proofs/Decide.lean`), `restart_spec`, `reuseTrail_spec`, `switchSearchMode_sf`, `reorder_sf` (`Proofs/SearchStep.lean`) |
| lucky phases | `Search/Lucky.lean` | `lucky_spec` (`Proofs/Lucky.lean`) |
| the search loop | `Exec/Loop.lean`, `Exec/Search.lean` | `searchLoopN_spec`, `kissatSearch_spec` |
| clause addition and import | `Core/Import.lean` | `addClause_spec` (`Proofs/ImportAdd.lean`), `appReach_inv` |
| reduction, collection, compaction | `Search/Reduce.lean`, `Search/Collect.lean`, `Search/Compact.lean` | `reduce_ok`, `compact_out` (`Proofs/CompactReduce.lean`), `sparseCollect_spec` (`Proofs/RedCollect.lean`) |
| rephasing, walking, warm-up | `Search/Rephase.lean`, `Search/Walk.lean`, `Search/Warmup.lean` | `rephase_ok` (`Proofs/Rephase.lean`), `walk_ok`, `warmup_spec` (`Proofs/Warmup.lean`), `walkingPhase_spec` (`Proofs/Walk.lean`) |
| probing | `Search/Probe.lean` | `probe_ok` (`Proofs/ProbeSpec.lean`) |
| backbone, transitive reduction | `Search/Probe.lean` | `backbone_ok` (`Proofs/ProbeBBLev.lean`), `transitive_ok` (`Proofs/ProbeTransitive.lean`) |
| vivification | `Search/Vivify.lean` | `vivify_ok` (`Proofs/ProbeSpec.lean`), `Proofs/Vivify*.lean` |
| substitution, extension stack | `Search/Substitute.lean`, `Core/Extend.lean` | `substitute_ok'` (`Proofs/SubstRoundSpec.lean`), `Proofs/ExtSem.lean`, `Proofs/ExtFinal.lean` |
| kitten | `Search/Kitten.lean`, `Search/KittenSolve.lean`, `Search/KittenApi.lean` | `kittenSolve_unsat`, `kittenSolve_model`, `kittenComputeClausalCore_sem` (`Proofs/KittenSemMain.lean`) |
| sweeping | `Search/SweepBase.lean`, `Search/Sweep.lean` | `sweep_res` (`Proofs/SweepSpec.lean`), `sweepSolve2_unsat` (`Proofs/KittenSweepSem.lean`) |
| congruence closure | `Search/Congruence.lean`, `Search/CongruenceMain.lean` | `congruence_res` (`Proofs/CongSpec.lean`), `gateSem_congr` (`Proofs/CongSem.lean`) |
| factorization | `Search/Factor.lean` | `factor_res` (`Proofs/FactorSpec.lean`) |
| bounded variable elimination, forward subsumption, gates | `Search/Eliminate.lean`, `Search/ElimDense.lean`, `Search/Forward.lean`, `Search/Resolve.lean` | `eliminate_ok` (`Proofs/ElimSpec.lean`), `eliminate_okH` (`Proofs/ElimHooks.lean`), `cov_elim` (`Proofs/ElimCov.lean`) |
| general definitions | `Search/Definition.lean` | `findDefinition_spec` (`Proofs/ElimDef.lean`), `defCore_falsified` (`Proofs/KittenDefCore.lean`) |
| fast variable elimination | `Search/Fastel.lean` | `fastelIf_res` (`Proofs/FastelLoop.lean`), `fe_cov` (`Proofs/FastelTailCov.lean`) |
| preprocessing | `Search/Preprocess.lean` | `preprocess_spec` (`Exec/FramePre.lean`), `Proofs/PreSpec.lean` |

Elimination, fast elimination, factorization and sweeping run in dense mode (binary clauses in
the watch lists, large clauses in occurrence lists). Their invariant is `DI`
(`Proofs/ElimDI.lean`). With its flag `strict` false (during sweeping) a large watch may be stale
(`Stale`): C keeps the watch of a substituted literal and of the false literals removed from a
clause. The gate extraction of congruence closure also runs in dense mode, with its own invariant
`EI` (`Proofs/CongInv.lean`).

## Termination

There is no `partial` and no fuel. Every loop recurses structurally or on an explicit measure.

* **The search loop** (`searchLoopN`, `Exec/Loop.lean`) recurses on
  `(2^64 − CONFLICTS, budget, unassigned)`, ordered lexicographically. A conflict increases
  `CONFLICTS`. `budget` counts the scheduled procedures that can still fire before the next
  conflict; each moves its own limit past `CONFLICTS` (`ProcsProg`). Reduction and reordering
  scale their delta by their counter; when its increment wraps around, the delta is scaled by 0
  as in C and the limit can stay reached, so `budget` counts one more firing for them then
  (`countedTerm`). A decision assigns a variable. The loop takes its invariant `LoopInv` as an
  erased argument.
* **The 2^64 wrap.** When `CONFLICTS` or a limit addition would wrap past 2^64
  (`conflictsPlus`), the loop stops with `overflowed`. C keeps running with wrapped limits and can
  then loop forever without a conflict (for example, `kissat_reducing` holds in every iteration).
  The analysis loop (`analyzeLoop`) stops at the same wrap. The walker's round (`walkRound`) stops
  at the wrap of `walk_steps`, and the parser's `readLoop` after 2^64 bytes.
* **Loops that terminate for a semantic reason** take an erased precondition and recurse on a
  measure. Random decisions (`randomPickLoop`, `RandomPre`) recurse on the index of the first
  draw that hits an active unassigned variable (`leastW`, `Util/LeastW.lean`), which exists by the
  full period of the generator (`Util/RandomPeriod.lean`). Propagation (`searchPropagateLoop`,
  `PropOK`; dense propagation `densePropagateLoop`, `DenseHooks`) recurses on `vars − i`.
  Elimination (`elimLoop`) recurses on `elimMeasure` (`elim_dec`, `Proofs/ElimMeasure.lean`),
  sweeping (`sweepMainLoop`) on `sweepMeasure` (`SweepHooks.dec`), the propagation rounds of
  congruence closure on `plMeasure`, factorization (`runLoop`) on
  `(EXTERNAL_MAX_VAR − imported, heap size)`, the binary chains of minimization
  (`minimizeBinaryChain`) along `MinCert`, and the walker's score table (`scoreTableLoop`), which
  multiplies by `base` until the product is zero, on the value of the product: `base` is at most
  `1/2` because the walker's average clause size is not negative (`FloatFacts.score_step`).
* **Bounds.** Where C would read outside an array (before the start of the trail, past the end of
  a watch list), the port has a boundary case whose unreachability is part of the loop's
  specification (for example `findUip_spec`). `Arena.chain`, which has an explicit bound, is used
  only in specifications and measures. The scans of the sorts have no bound, as in C
  (`Util/Sort.lean`): the pivot stops the upward scan of the quick sort's partition, because every
  comparator is irreflexive (`Sorting.Irrefl`), and the element that the first loop of the
  insertion sort leaves below each position stops its inner loop, because the comparator is
  asymmetric on the sorted values (`Sorting.AsymmOn`) and the slice is in the buffer. The
  comparator of vivification (`moreOccurrences`) is asymmetric only on literals below `2^31` with
  counts below `2^31` (`moreOccurrences_asymm`): the code passes the bound of the literals of the
  candidates (`ClauseHooks.lits`, `SortFoldPre`) and of the saturated counts (`CountsLt`). The
  proofs reason about models of the insertion sort that also test the start of the range
  (`Proofs/SortModel.lean`), equal to the code (`sortRange_eqG`).
* **Floating point.** Lean's `Float` has a model for `+ - * / sqrt`, comparisons and
  conversions, but `log10` and `floor` are opaque. `Util/FloatFacts.lean` proves the facts about
  the model that the port uses (the value of a finite float, rounding, the operations as rounded
  exact results, conversions). The deltas of reduction and reordering (`sqrt` and linear scaling
  of the counter) are at least the option interval for a positive counter
  (`FloatFacts.delta_sqrt_ge`, `delta_linear_ge`). The deltas that use `log10` (restarts, mode
  switching, rephasing, probing, elimination) are clamped from below by a provable integer bound
  that never changes their value in practice (`-- CLAMP:` comments; the `minDelta` argument of
  `updateConflictLimitDelta` in `Core/Limits.lean`).

Idealized Kissat with unbounded counters terminates as well, but that argument (a lexicographic
measure over the subsumption closure of the database and the growing gaps between scheduled
procedures) is not needed for the port.

## Findings

Facts about C Kissat that the proofs make explicit. None of them is a bug in Kissat's results.

* `substitute_connected_clauses` (sweep.c) declares `unsigned *q = lits;` in the branch that keeps
  more than two literals. This shadows the watch pointer `q`, so the final `q--` does not remove
  the watch, and the substituted clause stays in the watch list of the substituted literal. The
  port keeps this. It is harmless: the literal is no longer a representative, and resuming
  sparse mode flushes all large watches (`DI` with `strict = false`, `Stale`, `Uniq`).
* `find_first_and_gate` (congruence.c) asserts `~(tmp & 2)`, which always holds; `!(tmp & 2)`
  was probably intended. The AND-gate extraction needs exactly that: the saved binary clauses have
  no duplicates (`flushLargeWatchesIrredundant_nodup`).
* `kissat_fresh_literal` asserts `imported <= EXTERNAL_MAX_VAR` and refuses a fresh variable only
  when `imported == EXTERNAL_MAX_VAR`. If the input uses the variable `2^30 − 1`, release Kissat
  imports extension variables beyond the legal range. The port refuses when
  `imported >= EXTERNAL_MAX_VAR` (`freshLiteral`, a documented deviation).
* The gathering of candidates in `fastel.c` uses `const unsigned not_lit = LIT (pivot)` (not
  `NOT (LIT (pivot))`), so it counts the occurrences of `LIT (pivot)` twice. Only the choice of
  candidates depends on it; the port follows C.
* `next_factor` (factor.c) skips candidates with `next > initial`; `>=` was probably intended.
  `first_factor` skips binary watches only in debug builds, so release and debug builds count
  different ticks. Both only affect heuristics; the port follows the release build.
* `eliminate_variables` computes `complete = !remain && !last_round_eliminated` with a
  `last_round_eliminated` declared at the top of the function and never incremented (the loop
  increments a shadowing variable of the same name). This only affects heuristics.
* `apply_factoring` deletes the matrix clauses with `eagerly_remove_watch`, which only asserts
  that the watch is present. It holds because the watch lists have no duplicates during
  factorization (`FWL`).
* `simplify_ite_gate` asserts `then_value || else_value`: a live ITE gate is only in the
  occurrences of its inputs (`OccITE`). `merge_literals` asserts that the representatives are
  unassigned: a literal and its representative have the same value at a propagated root
  (`reprVal`). When `rewrite_ite_gate` turns an ITE gate into an AND gate, the literals that
  `add_binary_clause` adds are unassigned, by unit propagation over the four ITE clauses (`ITEC`).
* `index_gate` (congruence.c) searches forever for a free slot when the gate table has reached
  `MAX_HASH_TABLE_SIZE` and every slot holds a gate. The port sets `outOfResources` instead
  (`indexGate`, a documented deviation).
* `last_irredundant` does not always bound the live irredundant clauses: if `reduce` drops every
  clause from `first_reducible` on, it becomes `INVALID_REF` although irredundant clauses precede
  `first_reducible`. Kissat stays sound because the irredundant clauses still precede every
  redundant one; the proofs use this weaker invariant (`LIOK`, `FROK`).
* Elimination relies on the absence of tautological clauses (a resolvent of a tautology would
  keep the eliminated variable); the proofs make it an invariant (`XInv`).
* Forward subsumption does not check that the subsuming clause differs from the candidate. This
  holds because the candidates are distinct (`radixSortArray32_nodup`) and a candidate stays live
  until it is processed.
* Kissat watches a binary clause exactly once on each side; transitive reduction and
  `flush_large_watches` rely on it (`WatchStruct`, `MarksClean`).
* `compact_queue` compares the old index of each visited variable with `queue.search.idx`, which
  it may already have set to a new index, so the search cursor can move to a later variable. This
  is harmless: the cursor stays on the list, and only moves towards its end.
* `kissat_resume_sparse_mode` re-propagates the root trail after the walk without checking for a
  conflict. None is possible: the trail is empty at the walk.
* The inner loop of `INSERTION_SORT` (sort.h) does not test the start of the range: the element
  that the first loop leaves below each position stops it only if `LESS` is asymmetric on the
  sorted values. `more_occurrences` (vivify.c) is asymmetric only if the counts and the literals
  are below `2^31` (`moreOccurrences_asymm`); with equal counts, two literals that differ by
  `2^31` are each less than the other. Both bounds hold: `count_literal` saturates at `INT_MAX`
  (`CountsLt`), and literals are below `2^31`.
