# Porting conventions (Kissat 4.0.5 → Lean 4.37)

Reference C sources: `src/` of Kissat 4.0.5 (https://github.com/arminbiere/kissat, tag `rel-4.0.5`). Target = default release build
(`./configure && make`: `-DNDEBUG`, no `LOGGING`, not `QUIET`, no `EMBEDDED`,
no `STATISTICS`/`METRICS`). Code under `#ifndef NDEBUG`, `LOGGING`, `METRICS`,
`COVERAGE`, `#if 0`, proof (`proof.c`) and checker (`check.c`) is not ported.
Reporting/verbose printing is ported only where needed for user-visible output
(`-q`, `-v`, `--statistics`, banner may be simplified).

## Scope
* Kissat is non-incremental (`kissat_require (!GET (searches), ...)` in `internal.c` rejects a
  second `kissat_solve`), and so is the port.
* Not ported: DRAT proof output (ASCII and binary), compressed input (C reads it through
  `popen`) and `-o` (writing the simplified formula).
* The front end (DIMACS parser, option parsing, printing) is ported but not verified. The
  theorems are about the parsed `Std.Sat.CNF`.
* No runtime model check (Kissat checks models only in debug builds): the SAT direction is
  proven through the extension stack.

## Hard rules
* No `partial`, `unsafe`, `implemented_by`, `@[extern]`, `opaque` definitions with
  runtime behaviour, no `sorry` in committed code, no `IO.Ref`-based mutation in the core.
  The core is a pure state transformer over `Solver`; IO happens only in the front end
  (parsing, printing, time limits).
* Termination: structural recursion or `termination_by` with an explicit measure.
  Loops over arrays: `for` over ranges / `Nat.fold` / well-founded recursion on
  `size - i`. Never use `while true` style loops without a measure. No fuel: a loop never
  stops at an iteration bound that C does not have (see "Termination" in
  `LeanKissat/Proofs/README.md`).
* Dependencies: Lean core + `Std` + `Batteries` only (no Mathlib).
* A faster executable version of a definition may be registered with `@[csimp]`, but only
  with a kernel-checked equality (`@[csimp] theorem f_eq_fFast : @f = @fFast`). Proofs keep
  reasoning about `f`; the compiler uses `fFast`.

## Faithfulness
* The port must follow the *same search trajectory* as C Kissat: same order of
  operations, same tie-breaking, same RNG, same `double` arithmetic (Lean `Float` is
  IEEE binary64; use the same operation order as C to get identical rounding),
  same `ticks` accounting, same arena layout and reference values. Differential testing
  then compares not only results but every statistics counter.
* C `unsigned` → `UInt32`, `uint64_t` → `UInt64`, `int` → `Int32` only when negative
  values matter, otherwise `UInt32`/`Nat` as documented. `size_t` → `Nat` or `UInt64`.
  Keep C's wrap-around semantics only where C relies on it; otherwise counters that
  could overflow must be checked (see below).
* Scheduling counters / limits (`statistics.*`, `limits.*`) are `UInt64` (not `Nat`:
  unboxed fields, no bignum checks). If one would overflow, the solver stops with `unknown`
  (C behaviour there is undefined/wrapping). Where C calls `kissat_fatal` because a resource
  is exhausted (arena, variables), the port sets `outOfResources` and stops with `unknown`.
* Float-computed scheduling deltas are computed exactly as in C. Lean's `Float` has a model
  for `+ - * / sqrt`, comparisons and conversions, but `log10` and `floor` are opaque; there is
  no custom IEEE implementation. Facts about the model go to `LeanKissat/Util/FloatFacts.lean`.
  A delta whose lower bound depends on `log10` is clamped from below by a provable integer bound
  that never changes the value in practice (see "Termination" in
  `LeanKissat/Proofs/README.md`). Comment each clamp with `-- CLAMP:`.
* Every deviation from C behaviour gets a `-- DEVIATION:` comment explaining why. A
  deviation is allowed only where C provably misbehaves (aborts, loops forever, overflows,
  or depends on undefined behaviour), never for convenience, and the port adds no runtime
  checks that C does not have.
* Files follow Kissat's source files (`Search/Vivify.lean` ↔ `vivify.c`); large ones are
  split (`Search/Kitten*.lean` ↔ `kitten.c`). Each Lean function that ports a C function
  names it in its docstring: `/-- Port of `kissat_bump_analyzed` (bump.c). -/`.

## Representation
* Literals: `UInt32`, `lit = 2*idx + sign`, `NOT lit = lit ^^^ 1`, `IDX lit = lit >>> 1`
  (`Core/Basic.lean`). `INVALID_LIT = UInt32.max`.
* `UInt32` stacks and the arena: `U32Vec` (`Util/U32Vec.lean`, `ByteArray`-backed). Watch
  lists: `WVec` (`Util/WVec.lean`, `Array UInt32`-backed: sequential scans with in-place
  write-back are faster than with `U32Vec`). Per-literal and per-variable byte data (values,
  marks, phases, flags): `ByteArray` (signed C `char` stored as `UInt8` two's complement).
  `double` arrays: `FloatArray`.
* Solver state is a single structure `Solver` updated functionally:
  write `def f (s : Solver) : Solver` / `Solver → α × Solver`, update with
  `{ s with field := s.field.set! i v }` (compiles to in-place update when `s` is
  unique). Never keep an old copy of `s` alive
  while updating it (this silently makes updates O(n)). Nested arrays (`Array WVec`
  for watches) are updated with `Array.modify`.
* Arena: one `U32Vec` of 32-bit words; a clause reference `ref` (C: index in 16-byte
  `ward`s) points at word `4*ref`. Header = 3 words (flags+glue+used, searched, size),
  then literals, padded to a multiple of 4 words, exactly like C (`Core/Clause.lean`).
* Watches: one `WVec` per literal with C's encoding (`binary` bit 31;
  large watch = blocking-literal word followed by reference word).

## Code style
Follow the Lean standard library guides: [style](https://github.com/leanprover/lean4/blob/master/doc/std/style.md)
and [naming](https://github.com/leanprover/lean4/blob/master/doc/std/naming.md).
For example: `fun x =>` (not `↦`/`λ`), `snake_case` theorem names built from the statement
(`C_of_A_of_B`, `_iff`), `?`/`!` suffixes for `Option`/panicking variants, no `erw`,
squeezed non-terminal `simp`. Exceptions and additions for this project:

* **Names that mirror C.** Constants and macros keep their C spelling (`IDX`, `NOT`, `LIT`,
  `MAX_GLUE`, `INVALID_REF`). Option and statistics fields keep Kissat's names exactly
  (`eagersubsume`, `restartreusetrail`), because they are matched against command-line
  strings and `--statistics` output. Ported C functions use the lowerCamelCase form of the C
  name (`mark_fixed_literal` → `markFixedLiteral`). Local variables follow the C code
  (`s` for the solver, `lit`, `ref`, `idx`, `level`).
* **`unfold` and `simp only` on the solver.** The guide prefers `simp`/`rw` over `unfold`.
  Here, `unfold` is the normal way to open one step of a large or recursive definition, and
  goals mentioning `Solver` (≈90 fields) use `simp only`/`dsimp only`: a full `simp` or
  `simp_all` there is slow and unstable. Terminal `simp` elsewhere is fine.
* **Linters:** besides Lean's default linters, `lakefile.lean` enables
  `linter.extra.unreachableTactic`, `linter.extra.unnecessarySeqFocus` and
  `linter.extra.dupNamespace`. The build must produce no warnings.

## Proof style
* Executable code lives in `LeanKissat/<Area>/*.lean`; specifications and proofs in
  `LeanKissat/Proofs/...` (or next to the code for small lemmas).
* Prefer stating invariants as separate predicates on `Solver` over subtypes in hot
  data structures. Use `a[i]!` in code where a bounds proof would be invasive; record
  the needed invariant in the proof layer. (`a[i]!` is safe: out of bounds it panics and
  returns a default value, which cannot make a proof unsound.)
* `LeanKissat/Proofs/README.md` is a guide to the proofs: the invariants behind the main
  theorems, the recurring proof patterns and where each technique is proved.

## Testing
* Differential testing against C Kissat 4.0.5 (`./configure && make`): random formulas
  from `scripts/cnfgen.py`, comparing the result, the validity of the model and all
  `--statistics` counters (`scripts/difftest.py`; see `scripts/README.md`).
* Performance is measured as the time ratio to C Kissat on a sample of SAT Anniversary
  Track instances.

## Performance rules (learned the hard way; see git history of Search/Propagate.lean)
* The `Solver` record has almost 90 fields (its constructor is
  `lean_alloc_ctor(0, 50, 136)`: 50 boxed fields and 136 bytes of scalars). A structure update
  `{ s with … }` is in place only if the compiler can reuse `s`. Reuse is lost (the whole record
  is rebuilt: every field copied + allocation + freeing) when the code between reading fields of
  `s` and building the new record contains a *branch*: an `if`/`match`, or an inlined
  helper that branches (e.g. `U32Vec.push`, any `{ v with … }` on a nested
  structure). Rules:
  - Do branching on scalars before the update, or write it branch-free
    (`Bool.toUInt32`, masks), or move it into a `@[noinline]` helper.
  - Mark helpers that update nested structures `@[noinline]` when they are used
    inside updates of `Solver`.
  - Check with: `grep "lean_alloc_ctor(0, 50, 136)" .lake/build/ir/LeanKissat/<Module>.c |
    grep -v reuseFailAlloc`. The compiler names the allocation of a reuse site that finds `s`
    shared `reuseFailAlloc`; every other hit is a function that always rebuilds the record and
    must not run in a hot loop.
* Hot loops: thread the needed parts of the state as separate parameters (take them
  out of `s` first: `let a := s.asg; let s := { s with asg := {} }`), and put them
  back once at the end. Return a single structure from a loop, not nested tuples.
* Never keep a reference to an array that is about to be updated (e.g. in an error
  branch, or `let x := s.f` followed by `{ s with f := s.f.push … }` while `x` is
  live): this silently copies the whole array.
* Statistics: use the `INC!`/`ADD!` macros (packed `Counters`), never a record.
* Profile with `scripts/profile.sh <cnf> <options>` (macOS `sample`).
