# LeanKissat

LeanKissat is a port of the [Kissat](https://github.com/arminbiere/kissat) SAT solver
(version 4.0.5) to Lean 4. All of Kissat's options are ported, including the default
configuration with its preprocessing and inprocessing. A machine-checked proof shows that the
solver is sound for every option setting:

* if it reports **UNSATISFIABLE**, the formula has no satisfying assignment;
* if it reports **SATISFIABLE**, the model it returns satisfies the formula.

The code contains no `unsafe`, `partial`, `implemented_by`, `extern` or `sorry`, so every
function provably terminates. The soundness theorems depend only on Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).

All code, proofs and documentation in this repository were written entirely by an AI model.

## Status and limitations

* **Faithfulness:** LeanKissat was compared against C Kissat 4.0.5 on thousands of random
  instances, under the default configuration, `--plain`, `--sat`, `--unsat` and many option
  combinations. Results and all statistics counters printed by both (conflicts, decisions,
  propagations, restarts, reductions, ...) matched exactly.
* **Deviations:** the port differs from C only where C aborts (the clause arena is exhausted, or
  more than 2^30 − 1 variables are requested), loops forever (the congruence gate table is full at 2^32 slots) or continues with wrapped or
  truncated values (a 64-bit counter overflows, or kitten's 31-bit clause references overflow).
  LeanKissat answers `UNKNOWN` in these cases. In addition, if the input already uses the
  largest variable 2^30 − 1, factorization in C creates extension variables beyond that limit,
  while the port creates none. Each case is marked `DEVIATION:` in the code.
* **Performance:** it is slower than C Kissat 4.0.5. With the default configuration, on SAT
  Anniversary Track instances, its run time is 6.7× that of C (geometric mean; 5.5–9.4× per
  instance) on a set of 19 instances that C solves in a few seconds, and 5.4× (1.8–9.4×) on
  30 further instances that C solves in under a second or in up to a minute. On all 49 the
  results and the numbers of conflicts, decisions and propagations were identical to C's.
* **Not supported:** compressed input (`.gz`, `.xz`, ...), DRAT proof output, and writing
  the simplified formula (`-o`).

## Building

You need [elan](https://github.com/leanprover/elan). The Lean version is pinned in
`lean-toolchain` (4.37.0), and the only dependency,
[Batteries](https://github.com/leanprover-community/batteries), is fetched by Lake.

```sh
lake build            # library plus all proofs (about 25 minutes from scratch on a 12-core machine)
lake build lkissat    # the command-line solver: .lake/build/bin/lkissat
```

## Using the command-line solver

The interface follows Kissat's:

```sh
.lake/build/bin/lkissat formula.cnf      # solve a DIMACS file
.lake/build/bin/lkissat < formula.cnf    # read from standard input
.lake/build/bin/lkissat -q formula.cnf   # only print the result
.lake/build/bin/lkissat -n formula.cnf   # do not print the model
.lake/build/bin/lkissat --help           # all options
```

Output uses the SAT competition format. The answer is an `s` line, and for satisfiable
formulas the model is printed on `v` lines:

```
s SATISFIABLE
v -1 2 3 0
```

| Exit code | Meaning |
|---|---|
| 10 | satisfiable |
| 20 | unsatisfiable |
| 0 | unknown (limit reached or resources exhausted) |
| 1 | error (for example, a parse error or an unknown option) |

Useful options:

* `--plain`, `--basic`, `--sat`, `--unsat`: Kissat's configurations. `--plain` is CDCL search
  without preprocessing or inprocessing.
* `--conflicts=N`, `--decisions=N`, `--time=SECONDS`: stop with `UNKNOWN` once the limit is
  reached. The time limit is wall-clock time from startup. When it fires, no statistics are
  printed.
* `-s` / `--statistics`: print search statistics.
* `--relaxed` / `--strict`: change how strictly the DIMACS header is checked.
* Individual Kissat options, for example `--restartint=10` or `--sweep=0`. Values are clamped
  to Kissat's ranges, as Kissat's own option setter does.

## Using it from Lean

The main theorems are about `LeanKissat.solveCNF`. It takes options and a `Std.Sat.CNF Nat`,
and returns Kissat's result code (10, 20 or 0) together with the final solver state. They are
in `LeanKissat/Exec/Solve.lean`:

```lean
theorem solveCNF_unsat_sound :
    (solveCNF opts F).1 = 20 → F.Unsat
theorem solveCNF_sat_sound :
    (solveCNF opts F).1 = 10 → F.Sat (modelOf (solveCNF opts F).2)
```

* `opts` is arbitrary. `{}` is the default configuration, and `plainOptions` is the option set
  the command line produces for `--plain`.
* `F` is arbitrary as well. Variable `v` of `F` is the DIMACS variable `v + 1`. If one of them is
  larger than Kissat's limit of 2^30 − 1, `solveCNF` returns 0 (unknown), where C Kissat aborts.

```lean
import LeanKissat
open LeanKissat Std.Sat

-- (x0 ∨ x1) ∧ ¬x0 ∧ (¬x1 ∨ x2)
def F : CNF Nat :=
  ⟨#[.ofLiterals [(0, true), (1, true)], .ofLiterals [(0, false)],
     .ofLiterals [(1, false), (2, true)]]⟩

example (r : (solveCNF {} F).1 = 20) : F.Unsat :=
  solveCNF_unsat_sound r
```

## What is and is not verified

Verified (checked by Lean's kernel), for every option setting:

* the search: propagation, conflict analysis, minimization and shrinking, learning,
  backtracking, restarts, decisions, mode switching, rephasing (with walking), reordering,
  clause database reduction and garbage collection (including compaction);
* the lucky phases and the initial preprocessing;
* probing: backbone computation, transitive reduction, vivification, substitution and SAT
  sweeping (with the backbones and equivalences that the sub-solver `kitten` finds);
* bounded variable elimination, also fast elimination (`fastel`), with forward subsumption,
  gate extraction (including the general definitions found by `kitten`) and the extension of
  the model to eliminated variables;
* factorization, including the fresh extension variables it adds;
* congruence closure: the extraction of AND, XOR and if-then-else gates, their merging and
  simplification, and the substitution of the equivalent literals it finds.

The theorems cover soundness only. When `solveCNF` stops at a limit or runs out of resources,
it returns 0 (unknown), and the theorems allow that answer.

Not verified (part of the trusted base):

* The DIMACS parser, option parsing and output printing of the command-line front end
  (`LeanKissat/Frontend`, `Main.lean`). The binary runs the same search code as `solveCNF`,
  but the path from file to formula is unproven.
* The Lean compiler, runtime and C toolchain that produce the binary.
* That the statements of the theorems express what you want. Read `Exec/Solve.lean` and
  `Proofs/Spec.lean`.

## Repository layout

| Path | Contents |
|---|---|
| `LeanKissat/Core`, `LeanKissat/Search`, `LeanKissat/Util` | the solver |
| `LeanKissat/Frontend`, `Main.lean` | command-line front end (unverified) |
| `LeanKissat/Exec` | the search loop and the main theorems |
| `LeanKissat/Proofs` | correctness proofs; `README.md` there is a guide to the proofs |
| `CONVENTIONS.md` | porting conventions |
| `scripts/` | random CNF generator, differential tester, profiling helper |
| `test/` | unit tests against Kissat's C data structures, kitten tests, regression tests |

## Testing against C Kissat (optional)

The library and proofs are self-contained. Only the differential tests need a C Kissat
4.0.5, which you must build yourself:

```sh
# compare the Lean binary against C Kissat on random instances
KISSAT=/path/to/kissat/build/kissat \
  python3 -I scripts/difftest.py --candidate .lake/build/bin/lkissat \
  --count 500 --jobs 8

# unit tests: compile Kissat's data structures next to the Lean versions and compare
KISSAT_SRC=/path/to/kissat/src sh test/unit/run.sh
```

`scripts/README.md` describes the generator and tester in detail.

## Acknowledgements

LeanKissat is a translation of Kissat by Armin Biere and contributors, which is distributed
under the MIT license. The algorithms, heuristics and options are Kissat's.

## License

MIT. See `LICENSE`, which also carries Kissat's copyright notices.
