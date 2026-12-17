import LeanKissat.Core.Random

/-!
# Kitten, Kissat's sub-solver (`kitten.c`, embedded mode)

A port of `kitten.c` in the configuration that Kissat uses (`kitten_embedded`, not
`STAND_ALONE_KITTEN`, no `LOGGING`, no `CHECK_KITTEN`, `KITTEN_BLIT` defined). Kitten is a
small CDCL solver with assumptions, clausal cores and antecedent tracking, used by general
definition extraction (`definition.c`) and SAT sweeping (`sweep.c`).

Kitten's own state is the structure `Kitten` (C's `struct kitten`). The fields of the enclosing
Kissat solver that kitten reads or writes (C's `kitten->kissat`) are the structure
`Kitten.Embedding`: the counters `kitten_ticks`, `kitten_propagations` and `kitten_solved` (the
`STATISTIC`s `kitten_conflicts`, `kitten_decisions`, … are no-ops in the default build) and the
termination flag read by `TERMINATED (kitten_terminated_1)`.

This file has the functions whose loops recurse on a C loop variable. The functions whose
termination needs the invariants of the kitten state (the propagation loop, the decision queue
walk, the root-level analysis, the core computation and the search loop) are in
`Search/KittenSolve.lean`.

Documented changes (`DEVIATION:`): kitten's watches store clause references in a 31-bit field
(`unsigned ref : 31`), but C only stops (`kissat_fatal`) at `UINT_MAX`; from `2^31` arena words
on C truncates watch references and dereferences wrong clauses. Here a reference of `2^31` or
more is arena exhaustion: the clause is not added and the sticky flag `outOfResources` is set.
The same flag is set when the 64-bit queue stamp would wrap (C's queue order then breaks).
Once the flag is set, `kitten_solve` returns 0 (unknown).

Random picks (`kissat_pick_random` in the three shuffles) compute C's `double` arithmetic exactly
with integers (`pickRandom`), so that the bound of the pick is provable.
-/

namespace LeanKissat

namespace Kitten

/-- `INVALID` (`UINT_MAX`, kitten.c). -/
def INVALID : UInt32 := 0xFFFFFFFF

/-- `CORE_FLAG` (kitten.c). -/
def CORE_FLAG : UInt32 := 1

/-- `LEARNED_FLAG` (kitten.c). -/
def LEARNED_FLAG : UInt32 := 2

/-- DEVIATION: first clause reference that counts as arena exhaustion. The `ref` field of a
  watch (`struct katch`) has 31 bits, so C truncates references from `2^31` on (C itself only
  stops at `UINT_MAX` with `kissat_fatal`). -/
def MAX_REF : Nat := 2 ^ 31

/-- C's `struct katch` (with `KITTEN_BLIT`): blocking literal, clause reference (31 bits in C;
  references stay below `MAX_REF` here) and the binary flag. -/
structure Katch where
  blit : UInt32
  ref : UInt32
  binary : Bool
  deriving Inhabited, Repr, DecidableEq

/-- The fields of the enclosing Kissat solver used by kitten (`kitten->kissat`). -/
structure Embedding where
  /-- `solver->statistics.kitten_ticks` (`KITTEN_TICKS`). -/
  kitten_ticks : UInt64 := 0
  /-- `solver->statistics.kitten_propagations`. -/
  kitten_propagations : UInt64 := 0
  /-- `solver->statistics.kitten_solved`. -/
  kitten_solved : UInt64 := 0
  /-- `solver->termination.flagged`, read by `TERMINATED (kitten_terminated_1)`. -/
  terminated : Bool := false
  deriving Inhabited

end Kitten

open Kitten in
/-- C's `struct kitten` (kitten.c). `vars` (`struct kar`) is split into `levels` and `reasons`,
  `links` (`struct kink`) into `lnext`, `lprev` and `lstamp`, `queue` into `qfirst`, `qlast`,
  `qstamp` and `qsearch`, and `limits.ticks` is `limitTicks`. Per-variable arrays have
  `size / 2` entries and per-literal arrays `size` entries (the allocated sizes in C). -/
structure Kitten where
  kissat : Embedding := {}
  status : Int := 0
  antecedents : Bool := false
  learned : Bool := false
  level : UInt32 := 0
  propagated : UInt32 := 0
  unassigned : UInt32 := 0
  inconsistent : UInt32 := 0
  failing : UInt32 := 0
  generator : UInt64 := 0
  lits : Nat := 0
  evars : Nat := 0
  endOriginalRef : Nat := 0
  qfirst : UInt32 := 0
  qlast : UInt32 := 0
  qstamp : UInt64 := 0
  qsearch : UInt32 := 0
  size : Nat := 0
  esize : Nat := 0
  levels : Array UInt32 := #[]
  reasons : Array UInt32 := #[]
  lnext : Array UInt32 := #[]
  lprev : Array UInt32 := #[]
  lstamp : Array UInt64 := #[]
  marks : Array Bool := #[]
  values : Array Int8 := #[]
  failed : Array Bool := #[]
  phases : Array UInt8 := #[]
  imports : Array UInt32 := #[]
  watches : Array (Array Katch) := #[]
  analyzed : Array UInt32 := #[]
  assumptions : Array UInt32 := #[]
  core : Array UInt32 := #[]
  eclause : Array UInt32 := #[]
  exports : Array UInt32 := #[]
  klause : Array UInt32 := #[]
  klauses : Array UInt32 := #[]
  resolved : Array UInt32 := #[]
  trail : Array UInt32 := #[]
  units : Array UInt32 := #[]
  limitTicks : UInt64 := 0
  initialized : UInt64 := 0
  /-- DEVIATION: arena exhaustion (a reference of `MAX_REF` or more) or a wrap of the queue
    stamp. Sticky; `kitten_solve` returns 0 once it is set. C truncates watch references or
    breaks the queue order there. Maps to the solver's `outOfResources`. -/
  outOfResources : Bool := false
  deriving Inhabited

namespace Kitten

/-! ### Random picks -/

/-- C's `double` product `delta * fraction` with `fraction = tmp / 2^32` (`kissat_pick_random`,
  random.h), computed exactly: the exact product `P = delta * tmp` (below `2^64`) rounded to 53
  significant bits with round-half-to-even, as IEEE `double` multiplication does (the division
  by `2^32` is exact and commutes with the rounding). -/
def roundToDouble (P : Nat) : Nat :=
  if P < 2 ^ 53 then P
  else
    let e := Nat.log2 P - 52
    let q := P >>> e
    let r := P % 2 ^ e
    let half := 2 ^ (e - 1)
    let q := if r > half || (r == half && q % 2 == 1) then q + 1 else q
    q <<< e

/-- Port of `kissat_pick_random` (random.h) on kitten's generator: a value in `[l, r)` (or `l`
  if `l = r`). `(unsigned) (delta * fraction)` truncates the rounded product divided by `2^32`,
  which is `roundToDouble (delta * tmp) / 2^32` (the rounded product is an integer). -/
def pickRandom (rng : Generator) (l r : UInt32) : UInt32 × Generator :=
  if l == r then (l, rng)
  else
    let delta := r - l
    let (tmp, rng) := Generator.nextRandom32 rng
    let scaled := roundToDouble (delta.toNat * tmp.toNat) / 2 ^ 32
    (l + UInt32.ofNat scaled, rng)

/-! ### Clauses in the arena

A clause at reference `ref` occupies the words `aux, size, flags, lits[size]` of `klauses`,
followed by `aux` antecedent references for learned clauses if antecedents are tracked
(`struct klause`). `aux` is the identifier of an original clause. -/

/-- `c->aux`. -/
@[inline] def kaux (k : Kitten) (c : Nat) : UInt32 := k.klauses[c]!

/-- `c->size`. -/
@[inline] def ksize (k : Kitten) (c : Nat) : UInt32 := k.klauses[c + 1]!

/-- `c->flags`. -/
@[inline] def kflags (k : Kitten) (c : Nat) : UInt32 := k.klauses[c + 2]!

/-- `c->lits[i]`. -/
@[inline] def klit (k : Kitten) (c i : Nat) : UInt32 := k.klauses[c + 3 + i]!

/-- Port of `is_learned_klause` (kitten.c). -/
@[inline] def isLearned (k : Kitten) (c : Nat) : Bool := k.kflags c &&& LEARNED_FLAG != 0

/-- Port of `is_core_klause` (kitten.c). -/
@[inline] def isCore (k : Kitten) (c : Nat) : Bool := k.kflags c &&& CORE_FLAG != 0

/-- Port of `set_core_klause` (kitten.c). -/
def setCore (k : Kitten) (c : Nat) : Kitten :=
  { k with klauses := k.klauses.set! (c + 2) (k.kflags c ||| CORE_FLAG) }

/-- Port of `unset_core_klause` (kitten.c). -/
def unsetCore (k : Kitten) (c : Nat) : Kitten :=
  { k with klauses := k.klauses.set! (c + 2) (k.kflags c &&& ~~~CORE_FLAG) }

/-- Port of `next_klause` (kitten.c): the reference after clause `c`. -/
@[inline] def nextKlause (k : Kitten) (c : Nat) : Nat :=
  let res := c + 3 + (k.ksize c).toNat
  if k.antecedents && k.isLearned c then res + (k.kaux c).toNat else res

/-! ### The decision queue -/

/-- Port of `update_search` (kitten.c). -/
@[inline] def updateSearch (k : Kitten) (idx : UInt32) : Kitten :=
  { k with qsearch := idx }

/-- Port of `enqueue` (kitten.c). DEVIATION: sets `outOfResources` when the stamp wraps (the
  next stamp would be 0); C's queue order breaks from then on. -/
def enqueue (k : Kitten) (idx : UInt32) : Kitten :=
  let last := k.qlast
  let k := if last == INVALID then { k with qfirst := idx }
    else { k with lnext := k.lnext.set! last.toNat idx }
  let k := { k with lprev := k.lprev.set! idx.toNat last }
  let k := { k with lnext := k.lnext.set! idx.toNat INVALID }
  let k := { k with qlast := idx }
  let stamp := k.qstamp
  { k with lstamp := k.lstamp.set! idx.toNat stamp, qstamp := stamp + 1,
           outOfResources := k.outOfResources || stamp == 0xFFFFFFFFFFFFFFFF }

/-- Port of `dequeue` (kitten.c). -/
def dequeue (k : Kitten) (idx : UInt32) : Kitten :=
  let prev := k.lprev[idx.toNat]!
  let next := k.lnext[idx.toNat]!
  let k := if prev == INVALID then { k with qfirst := next }
    else { k with lnext := k.lnext.set! prev.toNat next }
  if next == INVALID then { k with qlast := prev }
  else { k with lprev := k.lprev.set! next.toNat prev }

/-- The loop of `init_queue` (kitten.c). -/
def initQueueLoop (k : Kitten) (idx newVars : Nat) : Kitten :=
  if idx < newVars then
    let k := { k with unassigned := k.unassigned + 1 }
    initQueueLoop (k.enqueue (UInt32.ofNat idx)) (idx + 1) newVars
  else k
termination_by newVars - idx

/-- Port of `init_queue` (kitten.c). -/
def initQueue (k : Kitten) (oldVars newVars : Nat) : Kitten :=
  let k := k.initQueueLoop oldVars newVars
  k.updateSearch k.qlast

/-! ### Resizing -/

/-- `while (new_size <= limit) new_size *= 2`. -/
def growSize (s n : Nat) (h : 0 < s) : Nat :=
  if s ≤ n then growSize (2 * s) n (by omega) else s
termination_by n + 1 - s

/-- `CALLOC` of `n` entries followed by `memcpy` of the first `keep` old entries
  (`RESIZE1`, `RESIZE2`, `enlarge_external`). -/
def resized {α : Type} [Inhabited α] (a : Array α) (keep n : Nat) (z : α) : Array α :=
  Array.ofFn fun (i : Fin n) => if i.val < keep then a[i.val]! else z

/-- The new arrays of `enlarge_internal` (kitten.c) for the new size `newSize`. -/
def resizeInternal (k : Kitten) (oldLits newSize : Nat) : Kitten :=
  let oldVars := oldLits / 2
  { k with
    marks := resized k.marks oldVars (newSize / 2) false
    phases := resized k.phases oldVars (newSize / 2) 0
    values := resized k.values oldLits newSize 0
    failed := resized k.failed oldLits newSize false
    levels := resized k.levels oldVars (newSize / 2) 0
    reasons := resized k.reasons oldVars (newSize / 2) 0
    lnext := resized k.lnext oldVars (newSize / 2) 0
    lprev := resized k.lprev oldVars (newSize / 2) 0
    lstamp := resized k.lstamp oldVars (newSize / 2) 0
    watches := resized k.watches oldLits newSize #[]
    size := newSize }

/-- Port of `enlarge_internal` (kitten.c). -/
def enlargeInternal (k : Kitten) (newLits : Nat) : Kitten :=
  let oldLits := k.lits
  let oldSize := k.size
  let newVars := newLits / 2
  let oldVars := oldLits / 2
  let k := if oldSize < newLits then
      let newSize := growSize (if oldSize ≠ 0 then 2 * oldSize else 2) newLits (by split <;> omega)
      k.resizeInternal oldLits newSize
    else k
  let k := { k with lits := newLits }
  k.initQueue oldVars newVars

/-- Port of `enlarge_external` (kitten.c). -/
def enlargeExternal (k : Kitten) (eidx : Nat) : Kitten :=
  let oldSize := k.esize
  let oldEvars := k.evars
  let newEvars := eidx + 1
  let k := if oldSize ≤ eidx then
      let newSize := growSize (if oldSize ≠ 0 then 2 * oldSize else 1) eidx (by split <;> omega)
      { k with imports := resized k.imports oldEvars newSize 0, esize := newSize }
    else k
  { k with evars := newEvars }

/-- Port of `import_literal` (kitten.c). -/
def importLiteral (k : Kitten) (elit : UInt32) : UInt32 × Kitten :=
  let eidx := (elit / 2).toNat
  let k := if eidx ≥ k.evars then k.enlargeExternal eidx else k
  let iidx := k.imports[eidx]!
  let (iidx, k) := if iidx == 0 then
      let iidx := UInt32.ofNat k.exports.size
      (iidx, { k with exports := k.exports.push (UInt32.ofNat eidx),
                      imports := k.imports.set! eidx (iidx + 1) })
    else (iidx - 1, k)
  let ilit := 2 * iidx + (elit &&& 1)
  let newLits := (ilit ||| 1).toNat + 1
  let k := if newLits > k.lits then k.enlargeInternal newLits else k
  (ilit, k)

/-- Port of `export_literal` (kitten.c). -/
def exportLiteral (k : Kitten) (ilit : UInt32) : UInt32 :=
  let iidx := ilit / 2
  let eidx := k.exports[iidx.toNat]!
  2 * eidx + (ilit &&& 1)

/-! ### Initialization -/

/-- Port of `initialize_kitten` (kitten.c). -/
def initializeKitten (k : Kitten) : Kitten :=
  { k with qfirst := INVALID, qlast := INVALID, inconsistent := INVALID, failing := INVALID,
           qsearch := INVALID, limitTicks := 0xFFFFFFFFFFFFFFFF, generator := k.initialized,
           initialized := k.initialized + 1 }

/-- Port of `clear_kitten` (kitten.c): `memset` of the fields from `status` up to `size`, then
  `initialize_kitten`. -/
def clearKitten (k : Kitten) : Kitten :=
  initializeKitten
    { k with status := 0, antecedents := false, learned := false, level := 0, propagated := 0,
             unassigned := 0, inconsistent := 0, failing := 0, generator := 0, lits := 0,
             evars := 0, endOriginalRef := 0, qfirst := 0, qlast := 0, qstamp := 0, qsearch := 0 }

/-- Port of `kitten_embedded` (kitten.c): a zero-initialized kitten (`CALLOC`) for the embedding
  `kissat`. -/
def kittenEmbedded (kissat : Embedding) : Kitten :=
  initializeKitten { kissat := kissat }

/-- Port of `kitten_track_antecedents` (kitten.c). Precondition (C: `INVALID_API_USAGE`):
  status 0 and nothing learned yet. -/
def kittenTrackAntecedents (k : Kitten) (_h : k.status = 0 ∧ k.learned = false) : Kitten :=
  { k with antecedents := true }

/-! ### Phases and limits -/

/-- The 64 phases of one block of `kitten_randomize_phases` (kitten.c): `p[j] = (random >> j) &
  0x0101010101010101` writes bit `j + 8 b` of `random` into byte `b` of the little-endian word
  `p[j]`, that is into `phases[i + 8 j + b]`. -/
def randomizeBlock (phases : Array UInt8) (i : Nat) (random : UInt64) (t : Nat) : Array UInt8 :=
  if t < 64 then
    let bit := t / 8 + 8 * (t % 8)
    randomizeBlock (phases.set! (i + t) ((random >>> UInt64.ofNat bit) &&& 1).toUInt8) i random (t + 1)
  else phases
termination_by 64 - t

/-- The first loop of `kitten_randomize_phases`: blocks of 64 phases. -/
def randomizeBlocks (k : Kitten) (random : UInt64) (i rest : Nat) : Kitten × UInt64 × Nat :=
  if i < rest then
    let k := { k with phases := randomizeBlock k.phases i random 0 }
    let (random, g) := Generator.nextRandom64 k.generator
    randomizeBlocks { k with generator := g } random (i + 64) rest
  else (k, random, i)
termination_by rest - i

/-- The second loop of `kitten_randomize_phases`: the remaining phases. -/
def randomizeTail (phases : Array UInt8) (random : UInt64) (i vars shift : Nat) : Array UInt8 :=
  if i < vars then
    randomizeTail (phases.set! i ((random >>> UInt64.ofNat shift) &&& 1).toUInt8) random (i + 1)
      vars (shift + 1)
  else phases
termination_by vars - i

/-- Port of `kitten_randomize_phases` (kitten.c). It randomizes all `size / 2` allocated phases. -/
def kittenRandomizePhases (k : Kitten) : Kitten :=
  let vars := k.size / 2
  let (random, g) := Generator.nextRandom64 k.generator
  let k := { k with generator := g }
  let rest := vars / 64 * 64
  let (k, random, i) := k.randomizeBlocks random 0 rest
  { k with phases := randomizeTail k.phases random i vars 0 }

/-- The loops of `kitten_flip_phases`: the 8-byte blocks `*p ^= 0x0101010101010101` flip bit 0
  of every byte, as the byte loop does for the rest. -/
def flipPhasesLoop (phases : Array UInt8) (i vars : Nat) : Array UInt8 :=
  if i < vars then flipPhasesLoop (phases.set! i (phases[i]! ^^^ 1)) (i + 1) vars else phases
termination_by vars - i

/-- Port of `kitten_flip_phases` (kitten.c). -/
def kittenFlipPhases (k : Kitten) : Kitten :=
  { k with phases := flipPhasesLoop k.phases 0 (k.size / 2) }

/-- Port of `kitten_no_ticks_limit` (kitten.c). -/
def kittenNoTicksLimit (k : Kitten) : Kitten := { k with limitTicks := 0xFFFFFFFFFFFFFFFF }

/-- Port of `kitten_set_ticks_limit` (kitten.c). -/
def kittenSetTicksLimit (k : Kitten) (delta : UInt64) : Kitten :=
  let current := k.kissat.kitten_ticks
  let limit := if 0xFFFFFFFFFFFFFFFF - delta ≤ current then 0xFFFFFFFFFFFFFFFF else current + delta
  { k with limitTicks := limit }

/-! ### Shuffling -/

/-- Port of `shuffle_unsigned_array` (kitten.c). -/
def shuffleUnsigned (g : Generator) (a : Array UInt32) (i : Nat) : Generator × Array UInt32 :=
  if i < a.size then
    let (j, g) := pickRandom g 0 (UInt32.ofNat i)
    if j.toNat == i then shuffleUnsigned g a (i + 1)
    else
      let first := a[i]!
      let second := a[j.toNat]!
      shuffleUnsigned g ((a.set! i second).set! j.toNat first) (i + 1)
  else (g, a)
termination_by a.size - i
decreasing_by all_goals first | omega | (simp only [Array.size_set!]; omega)

/-- Port of `shuffle_katches_array` (kitten.c). -/
def shuffleKatches (g : Generator) (a : Array Katch) (i : Nat) : Generator × Array Katch :=
  if i < a.size then
    let (j, g) := pickRandom g 0 (UInt32.ofNat i)
    if j.toNat == i then shuffleKatches g a (i + 1)
    else
      let first := a[i]!
      let second := a[j.toNat]!
      shuffleKatches g ((a.set! i second).set! j.toNat first) (i + 1)
  else (g, a)
termination_by a.size - i
decreasing_by all_goals first | omega | (simp only [Array.size_set!]; omega)

/-- Port of `shuffle_katches` (kitten.c): every watch list in turn. -/
def shuffleWatches (k : Kitten) (lit lits : Nat) : Kitten :=
  if lit < lits then
    let ws := k.watches[lit]!
    let k := { k with watches := k.watches.set! lit #[] }
    let (g, ws) := shuffleKatches k.generator ws 0
    shuffleWatches { k with generator := g, watches := k.watches.set! lit ws } (lit + 1) lits
  else k
termination_by lits - lit

/-- The loop of `shuffle_queue` (kitten.c). -/
def shuffleQueueLoop (k : Kitten) (i vars : Nat) : Kitten :=
  if i < vars then
    let (idx, g) := pickRandom k.generator 0 (UInt32.ofNat vars)
    let k := { k with generator := g }
    shuffleQueueLoop ((k.dequeue idx).enqueue idx) (i + 1) vars
  else k
termination_by vars - i

/-- Port of `shuffle_queue` (kitten.c). -/
def shuffleQueue (k : Kitten) : Kitten :=
  let k := k.shuffleQueueLoop 0 (k.lits / 2)
  k.updateSearch k.qlast

/-- Port of `shuffle_units` (kitten.c). -/
def shuffleUnits (k : Kitten) : Kitten :=
  let units := k.units
  let (g, units) := shuffleUnsigned k.generator units 0
  { k with generator := g, units := units }

/-- Port of `kitten_shuffle_clauses` (kitten.c). Precondition (C: `INVALID_API_USAGE`): status
  0. -/
def kittenShuffleClauses (k : Kitten) (_h : k.status = 0) : Kitten :=
  let k := k.shuffleQueue
  let k := k.shuffleWatches 0 k.lits
  k.shuffleUnits

/-! ### Adding clauses -/

/-- Port of `watch_klause` (kitten.c): watch `lit` of the clause stored at `c` with the
  reference `ref` (the same except in `kitten_shrink_to_clausal_core`). -/
def watchKlauseOf (k : Kitten) (lit : UInt32) (c : Nat) (ref : UInt32) : Kitten :=
  let blit := k.klit c 0 ^^^ k.klit c 1 ^^^ lit
  let binary := k.ksize c == 2
  { k with watches := k.watches.modify lit.toNat (·.push ⟨blit, ref, binary⟩) }

/-- Port of `watch_klause` (kitten.c) for the clause `ref`. -/
@[inline] def watchKlause (k : Kitten) (lit ref : UInt32) : Kitten :=
  k.watchKlauseOf lit ref.toNat ref

/-- Port of `connect_new_klause` (kitten.c). -/
def connectNewKlause (k : Kitten) (ref : UInt32) : Kitten :=
  let c := ref.toNat
  let size := k.ksize c
  if size == 0 then
    if k.inconsistent == INVALID then { k with inconsistent := ref } else k
  else if size == 1 then { k with units := k.units.push ref }
  else
    let k := k.watchKlause (k.klit c 0) ref
    k.watchKlause (k.klit c 1) ref

/-- Port of `new_reference` (kitten.c) after its exhaustion check (`INC (kitten_ticks)`). -/
def newReference (k : Kitten) : UInt32 × Kitten :=
  (UInt32.ofNat k.klauses.size,
   { k with kissat := { k.kissat with kitten_ticks := k.kissat.kitten_ticks + 1 } })

/-- Port of `new_original_klause` (kitten.c) for the literals in `klause`. DEVIATION: a
  reference of `MAX_REF` or more (C: `kissat_fatal` at `UINT_MAX`; C truncates watch references
  from `2^31` on) does not add the clause and sets `outOfResources`. -/
def newOriginalKlause (k : Kitten) (id : UInt32) : Kitten :=
  if k.klauses.size ≥ MAX_REF then { k with outOfResources := true } else
  let (res, k) := k.newReference
  let size := UInt32.ofNat k.klause.size
  let k := { k with klauses := ((k.klauses.push id).push size).push 0 ++ k.klause }
  let k := k.connectNewKlause res
  { k with endOriginalRef := k.klauses.size }

/-- Port of `new_learned_klause` (kitten.c) for the literals in `klause` and the antecedents in
  `resolved`. DEVIATION: a reference of `MAX_REF` or more (C: `kissat_fatal` at `UINT_MAX`)
  does not add the clause, sets `outOfResources` and returns `INVALID`. -/
def newLearnedKlause (k : Kitten) : UInt32 × Kitten :=
  if k.klauses.size ≥ MAX_REF then (INVALID, { k with outOfResources := true }) else
  let (res, k) := k.newReference
  let size := k.klause.size
  let aux := if k.antecedents then k.resolved.size else 0
  let klauses := ((k.klauses.push (UInt32.ofNat aux)).push (UInt32.ofNat size)).push LEARNED_FLAG
    ++ k.klause
  let klauses := if aux != 0 then klauses ++ k.resolved else klauses
  let k := { k with klauses := klauses }
  let k := k.connectNewKlause res
  (res, { k with learned := true })

/-! ### Assignments -/

/-- The loop of `assign` (kitten.c) over the literals of the reason `c` at the root level:
  `vars[other / 2].reason` of every literal other than `lit` goes to `resolved`. -/
def pushOtherReasons (k : Kitten) (c : Nat) (lit : UInt32) (i n : Nat) : Kitten :=
  if i < n then
    let other := k.klit c i
    let k := if other != lit then { k with resolved := k.resolved.push k.reasons[(other / 2).toNat]! }
      else k
    k.pushOtherReasons c lit (i + 1) n
  else k
termination_by n - i

/-- The antecedents of the learned unit of `assign` (kitten.c) at the root level: the reason and
  the reasons of its other literals, if antecedents are tracked. -/
def rootAntecedents (k : Kitten) (lit reason : UInt32) : Kitten :=
  if k.antecedents then
    let k := { k with resolved := k.resolved.push reason }
    k.pushOtherReasons reason.toNat lit 0 (k.ksize reason.toNat).toNat
  else k

/-- The root-level part of `assign` (kitten.c): a reason with more than one literal is replaced
  by a new learned unit clause (with the reasons of the other literals as antecedents). -/
def rootReason (k : Kitten) (lit reason : UInt32) : UInt32 × Kitten :=
  let size := k.ksize reason.toNat
  if size > 1 then
    let k := k.rootAntecedents lit reason
    let k := { k with klause := k.klause.push lit }
    let (reason, k) := k.newLearnedKlause
    (reason, { k with resolved := #[], klause := #[] })
  else (reason, k)

/-- Port of `assign` (kitten.c). -/
def assign (k : Kitten) (lit reason : UInt32) : Kitten :=
  let notLit := lit ^^^ 1
  let k := { k with values := (k.values.set! lit.toNat 1).set! notLit.toNat (-1) }
  let idx := (lit / 2).toNat
  let sign := lit &&& 1
  let k := { k with phases := k.phases.set! idx sign.toUInt8 }
  let k := { k with trail := k.trail.push lit }
  let k := { k with levels := k.levels.set! idx k.level }
  let (reason, k) := if k.level == 0 then k.rootReason lit reason else (reason, k)
  let k := { k with reasons := k.reasons.set! idx reason }
  { k with unassigned := k.unassigned - 1 }

/-- Executable version of `assign`; see `assign_eq_assignFast`. Off the root level all
  updates are one record update, so the compiler does not build and drop the intermediate
  record that `rootReason` takes. -/
def assignFast (k : Kitten) (lit reason : UInt32) : Kitten :=
  let notLit := lit ^^^ 1
  let idx := (lit / 2).toNat
  let sign := lit &&& 1
  if k.level == 0 then
    let k := { k with values := (k.values.set! lit.toNat 1).set! notLit.toNat (-1),
                      phases := k.phases.set! idx sign.toUInt8, trail := k.trail.push lit,
                      levels := k.levels.set! idx k.level }
    let (reason, k) := k.rootReason lit reason
    { k with reasons := k.reasons.set! idx reason, unassigned := k.unassigned - 1 }
  else
    { k with values := (k.values.set! lit.toNat 1).set! notLit.toNat (-1),
             phases := k.phases.set! idx sign.toUInt8, trail := k.trail.push lit,
             levels := k.levels.set! idx k.level, reasons := k.reasons.set! idx reason,
             unassigned := k.unassigned - 1 }

/-- The compiler runs `assignFast`; proofs reason about `assign`. -/
@[csimp] theorem assign_eq_assignFast : @assign = @assignFast := by
  funext k lit reason
  unfold assign assignFast
  dsimp only
  by_cases h : (k.level == 0) = true
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, Bool.false_eq_true]

/-! ### Propagation of one literal -/

/-- The search for a replacement watch in `propagate_literal` (kitten.c): the first position
  `r ≥ i` of clause `c` with a literal of value `≥ 0`, its literal and value; `(n, last, -1)`
  if there is none. -/
def findReplacement (k : Kitten) (c : Nat) (i n : Nat) (repl : UInt32) (v : Int8) :
    Nat × UInt32 × Int8 :=
  if i < n then
    let replacement := k.klit c i
    let value := k.values[replacement.toNat]!
    if value ≥ 0 then (i, replacement, value)
    else k.findReplacement c (i + 1) n replacement value
  else (n, repl, v)
termination_by n - i

/-- The result of the watch loop of `propagate_literal` and `flip_literal`: the kitten, the
  watch list (being compacted), the read and write positions, the ticks and the conflict. -/
structure WRes where
  k : Kitten
  ws : Array Katch
  p : Nat
  q : Nat
  ticks : UInt64
  conflict : UInt32

/-- `while (p != end_watches) *q++ = *p++` (kitten.c). -/
def copyTail (ws : Array Katch) (p q : Nat) : Array Katch :=
  if p < ws.size then copyTail (ws.set! q ws[p]!) (p + 1) (q + 1) else ws
termination_by ws.size - p
decreasing_by simp only [Array.size_set!]; omega

/-- Move the watch of clause `c` (watched by `notLit` and `other`) to the replacement at
  position `r` (`lits[0] = other; lits[1] = replacement; *r = not_lit`). -/
def moveWatch (k : Kitten) (c : Nat) (other replacement notLit : UInt32) (r : Nat) : Kitten :=
  let kl := k.klauses.set! (c + 3) other
  let kl := kl.set! (c + 4) replacement
  { k with klauses := kl.set! (c + 3 + r) notLit }

/-- The watch loop of `propagate_literal` (kitten.c) over the watches of `notLit`, which are
  detached in `ws`. `p` is the read position and `q` the write position. -/
def propLoop (k : Kitten) (notLit : UInt32) (ws : Array Katch) (p q : Nat) (ticks : UInt64) :
    WRes :=
  if hp : p < ws.size then
    let katch := ws[p]
    let ws := ws.set! q katch
    let q := q + 1
    let ref := katch.ref
    let blit := katch.blit
    let blitValue := k.values[blit.toNat]!
    if blitValue > 0 then propLoop k notLit ws (p + 1) q ticks
    else if katch.binary then
      if blitValue < 0 then ⟨k, ws, p + 1, q, ticks, ref⟩
      else propLoop (k.assign blit ref) notLit ws (p + 1) q ticks
    else
      let c := ref.toNat
      let other := k.klit c 0 ^^^ k.klit c 1 ^^^ notLit
      let otherValue := k.values[other.toNat]!
      let ticks := ticks + 1
      if otherValue > 0 then
        propLoop k notLit (ws.set! (q - 1) { katch with blit := other }) (p + 1) q ticks
      else
        let (r, replacement, replacementValue) :=
          k.findReplacement c 2 (k.ksize c).toNat INVALID (-1)
        if replacementValue ≥ 0 then
          let k := k.moveWatch c other replacement notLit r
          let k := k.watchKlause replacement ref
          propLoop k notLit ws (p + 1) (q - 1) ticks
        else if otherValue < 0 then ⟨k, ws, p + 1, q, ticks, ref⟩
        else propLoop (k.assign other ref) notLit ws (p + 1) q ticks
  else ⟨k, ws, p, q, ticks, INVALID⟩
termination_by ws.size - p
decreasing_by all_goals (simp only [Array.size_set!]; omega)

/-- Port of `propagate_literal` (kitten.c). The watches of `not_lit` are detached during the
  loop (C works on them in place; the loop only pushes to the watches of other literals). -/
def propagateLiteral (k : Kitten) (lit : UInt32) : UInt32 × Kitten :=
  let notLit := lit ^^^ 1
  let ws := k.watches[notLit.toNat]!
  let k := { k with watches := k.watches.set! notLit.toNat #[] }
  let ticks : UInt64 := UInt64.ofNat ((8 * ws.size) >>> 7) + 1
  let r := propLoop k notLit ws 0 0 ticks
  let ws := copyTail r.ws r.p r.q
  let ws := ws.shrink (r.q + (r.ws.size - r.p))
  let k := r.k
  let k := { k with watches := k.watches.set! notLit.toNat ws }
  (r.conflict,
   { k with kissat := { k.kissat with kitten_ticks := k.kissat.kitten_ticks + r.ticks } })

/-! ### Backtracking -/

/-- Port of `move_to_front` (kitten.c). -/
def moveToFront (k : Kitten) (idx : UInt32) : Kitten :=
  if idx == k.qlast then k else (k.dequeue idx).enqueue idx

/-- The loop of `bump` (kitten.c) over the analyzed variables `an`. -/
def bumpLoop (k : Kitten) (an : Array UInt32) (i : Nat) : Kitten :=
  if i < an.size then
    let idx := an[i]!
    let k := { k with marks := k.marks.set! idx.toNat false }
    bumpLoop (k.moveToFront idx) an (i + 1)
  else k
termination_by an.size - i

/-- Port of `bump` (kitten.c). -/
def bump (k : Kitten) : Kitten := k.bumpLoop k.analyzed 0

/-- Port of `unassign` (kitten.c). -/
def unassign (k : Kitten) (lit : UInt32) : Kitten :=
  let notLit := lit ^^^ 1
  let k := { k with values := (k.values.set! lit.toNat 0).set! notLit.toNat 0 }
  let k := { k with unassigned := k.unassigned + 1 }
  let idx := lit / 2
  if k.lstamp[idx.toNat]! > k.lstamp[k.qsearch.toNat]! then k.updateSearch idx else k

/-- Executable version of `unassign`; see `unassign_eq_unassignFast`. The search position is
  computed first and written in the same record update, so the compiler does not keep both the
  updated record and its fields alive across the comparison. -/
def unassignFast (k : Kitten) (lit : UInt32) : Kitten :=
  let notLit := lit ^^^ 1
  let idx := lit / 2
  let qsearch := if k.lstamp[idx.toNat]! > k.lstamp[k.qsearch.toNat]! then idx else k.qsearch
  { k with values := (k.values.set! lit.toNat 0).set! notLit.toNat 0,
           unassigned := k.unassigned + 1, qsearch := qsearch }

/-- The compiler runs `unassignFast`; proofs reason about `unassign`. -/
@[csimp] theorem unassign_eq_unassignFast : @unassign = @unassignFast := by
  funext k lit
  unfold unassign unassignFast updateSearch
  dsimp only
  split <;> rfl

theorem unassign_trail (k : Kitten) (lit : UInt32) : (k.unassign lit).trail = k.trail := by
  unfold unassign updateSearch; dsimp only; split <;> rfl

/-- The loop of `backtrack` (kitten.c). -/
def backtrackLoop (k : Kitten) (jump : UInt32) : Kitten :=
  if h : 0 < k.trail.size then
    let lit := k.trail[k.trail.size - 1]
    let idx := lit / 2
    let level := k.levels[idx.toNat]!
    if level == jump then k
    else backtrackLoop ({ k with trail := k.trail.pop }.unassign lit) jump
  else k
termination_by k.trail.size
decreasing_by rw [unassign_trail]; simp only [Array.size_pop]; omega

/-- Port of `backtrack` (kitten.c). -/
def backtrack (k : Kitten) (jump : UInt32) : Kitten :=
  let k := k.backtrackLoop jump
  { k with propagated := UInt32.ofNat k.trail.size, level := jump }

/-- The trail loop of `completely_backtrack_to_root_level` (kitten.c). C asserts that every
  literal on the trail is above the root level. That fails after a root-level conflict found
  while propagating at level 0 (`kitten_solve` returns 20 with root-level literals on the trail)
  followed by an incremental call; unassigning them as well has no effect, since all literals
  are unassigned afterwards. -/
def cbTrail (k : Kitten) (i : Nat) : Kitten :=
  if i < k.trail.size then cbTrail (k.unassign k.trail[i]!) (i + 1) else k
termination_by k.trail.size - i
decreasing_by rw [unassign_trail]; omega

/-- The unit loop of `completely_backtrack_to_root_level` (kitten.c). -/
def cbUnits (k : Kitten) (i : Nat) : Kitten :=
  if i < k.units.size then
    let ref := k.units[i]!
    let unit := k.klit ref.toNat 0
    let value := k.values[unit.toNat]!
    if value ≤ 0 then cbUnits k (i + 1) else cbUnits (k.unassign unit) (i + 1)
  else k
termination_by k.units.size - i
decreasing_by
  all_goals
    have : ∀ (k : Kitten) (lit : UInt32), (k.unassign lit).units = k.units := by
      intro k lit; unfold unassign updateSearch; dsimp only; split <;> rfl
    first | omega | (rw [this]; omega)

/-- Port of `completely_backtrack_to_root_level` (kitten.c). -/
def completelyBacktrackToRootLevel (k : Kitten) : Kitten :=
  let k := k.cbTrail 0
  let k := { k with trail := #[] }
  let k := k.cbUnits 0
  { k with propagated := 0, level := 0 }

/-! ### Conflict analysis -/

/-- The literal loop of `analyze` (kitten.c) over clause `c`: marks new variables, collects the
  literals below the conflict level in `klause` (the one of the highest level at position 1)
  and counts the open ones on the conflict level. Returns `(open, jump, size)`. -/
def anaLits (k : Kitten) (c : Nat) (level : UInt32) (i n : Nat) (op jump size : UInt32) :
    Kitten × UInt32 × UInt32 × UInt32 :=
  if i < n then
    let lit := k.klit c i
    let idx := (lit / 2).toNat
    if k.marks[idx]! then k.anaLits c level (i + 1) n op jump size
    else
      let k := { k with marks := k.marks.set! idx true }
      let k := { k with analyzed := k.analyzed.push (UInt32.ofNat idx) }
      let tmp := k.levels[idx]!
      if tmp < level then
        let (k, jump, lit) :=
          if tmp > jump then
            if size > 1 then
              let other := k.klause[1]!
              ({ k with klause := k.klause.set! 1 lit }, tmp, other)
            else (k, tmp, lit)
          else (k, jump, lit)
        let k := { k with klause := k.klause.push lit }
        k.anaLits c level (i + 1) n op jump (size + 1)
      else k.anaLits c level (i + 1) n (op + 1) jump size
  else (k, op, jump, size)
termination_by n - i

/-- The `do … while` loops of `analyze` and `failing` (kitten.c): the next marked variable going
  down the trail from position `p`, with its literal and position. At position 0 C would read
  before the trail; `(INVALID, 0)` is returned there. -/
def findMarked (k : Kitten) (p : Nat) : UInt32 × Nat :=
  if p = 0 then (INVALID, 0) else
  let uip := k.trail[p - 1]!
  if k.marks[(uip / 2).toNat]! then (uip, p - 1) else k.findMarked (p - 1)
termination_by p

theorem findMarked_le (k : Kitten) : ∀ p, (k.findMarked p).2 ≤ p - 1
  | 0 => by rw [findMarked]; simp
  | p + 1 => by
    rw [findMarked]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    split
    · simp
    · have := findMarked_le k p; omega

theorem findMarked_lt (k : Kitten) (p : Nat) (hp : p ≠ 0) : (k.findMarked p).2 < p := by
  have := findMarked_le k p; omega

/-- The main loop of `analyze` (kitten.c): resolves `reason`, then finds the next marked literal
  on the trail; stops at the first UIP. Returns the kitten, the UIP and the jump level. It
  recurses on the trail position `p`; at `p = 0` C would read before the trail (unreachable). -/
def anaLoop (k : Kitten) (level reason : UInt32) (p : Nat) (op jump size : UInt32) :
    Kitten × UInt32 × UInt32 :=
  let k := { k with resolved := k.resolved.push reason }
  let c := reason.toNat
  let (k, op, jump, size) := k.anaLits c level 0 (k.ksize c).toNat op jump size
  if hp : p = 0 then (k, INVALID, jump) else
  let uip := (k.findMarked p).1
  let op := op - 1
  if op == 0 then (k, uip, jump)
  else k.anaLoop level k.reasons[(uip / 2).toNat]! (k.findMarked p).2 op jump size
termination_by p
decreasing_by exact findMarked_lt _ p hp

/-- Port of `analyze` (kitten.c). -/
def analyze (k : Kitten) (conflict : UInt32) : Kitten :=
  let k := { k with klause := k.klause.push INVALID }
  let (k, uip, jump) := k.anaLoop k.level conflict k.trail.size 0 0 1
  let notUip := uip ^^^ 1
  let k := { k with klause := k.klause.set! 0 notUip }
  let k := k.bump
  let k := { k with analyzed := #[] }
  let (learnedRef, k) := k.newLearnedKlause
  let k := { k with resolved := #[], klause := #[] }
  let k := k.backtrack jump
  k.assign notUip learnedRef

/-! ### Failing assumptions -/

/-- The assumption loop of `failing` (kitten.c): `(failed_clashing, first_failed, failed_unit)`. -/
def failingScan (k : Kitten) (i : Nat) (clashing first : UInt32) : UInt32 × UInt32 × UInt32 :=
  if i < k.assumptions.size then
    let lit := k.assumptions[i]!
    if k.values[lit.toNat]! ≥ 0 then k.failingScan (i + 1) clashing first
    else
      let first := if first == INVALID then lit else first
      let failedIdx := (lit / 2).toNat
      if k.levels[failedIdx]! == 0 then (clashing, first, lit)
      else
        let clashing := if clashing == INVALID && k.reasons[failedIdx]! == INVALID then lit
          else clashing
        k.failingScan (i + 1) clashing first
  else (clashing, first, INVALID)
termination_by k.assumptions.size - i

/-- The failed assumption of a decision variable `idx` in `failing` (kitten.c): its true literal
  is marked as failed and its negation added to `klause`. -/
def failedDecision (k : Kitten) (idx : UInt32) : Kitten :=
  let lit := 2 * idx
  let lit := if k.values[lit.toNat]! < 0 then lit ^^^ 1 else lit
  let k := { k with failed := k.failed.set! lit.toNat true }
  { k with klause := k.klause.push (lit ^^^ 1) }

/-- The literal loop of `failing` (kitten.c) over the reason `c`: marks new variables, counts the
  open ones above the root level and collects the root-level ones in `work`. -/
def failingLits (k : Kitten) (c : Nat) (i n : Nat) (op : UInt32) (work : Array UInt32) :
    Kitten × UInt32 × Array UInt32 :=
  if i < n then
    let other := k.klit c i
    let otherIdx := (other / 2).toNat
    if k.marks[otherIdx]! then k.failingLits c (i + 1) n op work
    else
      let k := { k with marks := k.marks.set! otherIdx true }
      let lvl : UInt32 := k.levels[otherIdx]!
      let (op, work) := if lvl != 0 then (op + 1, work)
        else (op, work.push (UInt32.ofNat otherIdx))
      let k := { k with analyzed := k.analyzed.push (UInt32.ofNat otherIdx) }
      k.failingLits c (i + 1) n op work
  else (k, op, work)
termination_by n - i

/-- The main loop of `failing` (kitten.c) on the trail position `p`; at `p = 0` C would read
  before the trail (unreachable while a variable is open). -/
def failingLoop (k : Kitten) (p : Nat) (op : UInt32) (work : Array UInt32) :
    Kitten × Array UInt32 :=
  if op == 0 then (k, work) else
  let op := op - 1
  if hp : p = 0 then (k, work) else
  let uip := (k.findMarked p).1
  let idx := uip / 2
  let reason := k.reasons[idx.toNat]!
  if reason == INVALID then (k.failedDecision idx).failingLoop (k.findMarked p).2 op work
  else
    let k1 := { k with resolved := k.resolved.push reason }
    let r := k1.failingLits reason.toNat 0 (k1.ksize reason.toNat).toNat op work
    r.1.failingLoop (k.findMarked p).2 r.2.1 r.2.2
termination_by p
decreasing_by all_goals exact findMarked_lt _ p hp

/-- The `work` loop of `failing` (kitten.c) over the root-level variables. -/
def failingWork (k : Kitten) (work : Array UInt32) (i : Nat) : Kitten :=
  if i < work.size then
    let idx := work[i]!
    let reason := k.reasons[idx.toNat]!
    let k := if reason == INVALID then k.failedDecision idx
      else { k with resolved := k.resolved.push reason }
    k.failingWork work (i + 1)
  else k
termination_by work.size - i

/-- `for (all_stack (unsigned, idx, kitten->analyzed)) marks[idx] = 0` (kitten.c). -/
def unmarkAnalyzed (k : Kitten) (i : Nat) : Kitten :=
  if i < k.analyzed.size then
    unmarkAnalyzed { k with marks := k.marks.set! k.analyzed[i]!.toNat false } (i + 1)
  else k
termination_by k.analyzed.size - i

/-- Port of `failing` (kitten.c). -/
def analyzeFailing (k : Kitten) : Kitten :=
  let (clashing, first, unit) := k.failingScan 0 INVALID INVALID
  let failed := if unit != INVALID then unit else if clashing != INVALID then clashing else first
  let failedIdx := (failed / 2).toNat
  let failedReason := k.reasons[failedIdx]!
  let k := { k with failed := k.failed.set! failed.toNat true }
  if unit != INVALID then { k with failing := failedReason } else
  let notFailed := failed ^^^ 1
  if clashing != INVALID then { k with failed := k.failed.set! notFailed.toNat true } else
  let k := { k with marks := k.marks.set! failedIdx true }
  let k := { k with analyzed := k.analyzed.push (UInt32.ofNat failedIdx) }
  let k := { k with klause := k.klause.push notFailed }
  let (k, work) := k.failingLoop k.trail.size 1 #[]
  let k := k.failingWork work 0
  let k := k.unmarkAnalyzed 0
  let k := { k with analyzed := #[] }
  let (failingRef, k) := if k.resolved.size == 1 then (k.resolved[0]!, k)
    else k.newLearnedKlause
  { k with failing := failingRef, resolved := #[], klause := #[] }

/-! ### Resetting -/

/-- Port of `flush_trail` (kitten.c). -/
def flushTrail (k : Kitten) : Kitten := { k with propagated := 0, trail := #[] }

/-- The loop of `reset_core` (kitten.c) over all clauses up to `stop` (the end of the arena
  when the loop starts; C iterates `c != end`). -/
def resetCoreLoop (k : Kitten) (stop c : Nat) : Kitten :=
  if c < stop then
    let next := k.nextKlause c
    let k' := if k.isCore c then k.unsetCore c else k
    resetCoreLoop k' stop next
  else k
termination_by stop - c
decreasing_by
  have : c < k.nextKlause c := by unfold nextKlause; dsimp only; split <;> omega
  omega

/-- Port of `reset_core` (kitten.c). -/
def resetCore (k : Kitten) : Kitten := { k.resetCoreLoop k.klauses.size 0 with core := #[] }

/-- The loop of `reset_assumptions` (kitten.c). -/
def resetAssumptionsLoop (k : Kitten) : Kitten :=
  if h : 0 < k.assumptions.size then
    let assumption := k.assumptions[k.assumptions.size - 1]
    resetAssumptionsLoop { k with assumptions := k.assumptions.pop,
                                  failed := k.failed.set! assumption.toNat false }
  else k
termination_by k.assumptions.size
decreasing_by simp only [Array.size_pop]; omega

/-- Port of `reset_assumptions` (kitten.c). -/
def resetAssumptions (k : Kitten) : Kitten :=
  let k := k.resetAssumptionsLoop
  let k := { k with assumptions := #[] }
  if k.failing != INVALID then { k with failing := INVALID } else k

/-- Port of `reset_incremental` (kitten.c). -/
def resetIncremental (k : Kitten) : Kitten :=
  let k := k.completelyBacktrackToRootLevel
  let k := if k.assumptions.size != 0 then k.resetAssumptions else k
  let k := if k.status == 21 then k.resetCore else k
  { k with status := 0 }

/-! ### Flipping -/

/-- The search for a true replacement watch in `flip_literal` (kitten.c): the first position
  `r ≥ i` of clause `c` with a literal of value `> 0`, its literal and value. -/
def findTrue (k : Kitten) (c : Nat) (i n : Nat) (repl : UInt32) (v : Int8) :
    Nat × UInt32 × Int8 :=
  if i < n then
    let replacement := k.klit c i
    let value := k.values[replacement.toNat]!
    if value > 0 then (i, replacement, value)
    else k.findTrue c (i + 1) n replacement value
  else (n, repl, v)
termination_by n - i

/-- The watch loop of `flip_literal` (kitten.c) over the watches of `lit` (detached in `ws`).
  The conflict field is 0 when a clause is only satisfied by `lit` (`res = false`). -/
def flipLoop (k : Kitten) (lit : UInt32) (ws : Array Katch) (p q : Nat) (ticks : UInt64) : WRes :=
  if hp : p < ws.size then
    let katch := ws[p]
    let ws := ws.set! q katch
    let q := q + 1
    let blit := katch.blit
    if k.values[blit.toNat]! > 0 then flipLoop k lit ws (p + 1) q ticks
    else
      let ref := katch.ref
      let c := ref.toNat
      let other := k.klit c 0 ^^^ k.klit c 1 ^^^ lit
      let otherValue := k.values[other.toNat]!
      let ticks := ticks + 1
      if otherValue > 0 then flipLoop k lit ws (p + 1) q ticks
      else
        let (r, replacement, replacementValue) := k.findTrue c 2 (k.ksize c).toNat INVALID (-1)
        if replacementValue > 0 then
          let k := k.moveWatch c other replacement lit r
          let k := k.watchKlause replacement ref
          flipLoop k lit ws (p + 1) (q - 1) ticks
        else ⟨k, ws, p + 1, q, ticks, 0⟩
  else ⟨k, ws, p, q, ticks, 1⟩
termination_by ws.size - p
decreasing_by all_goals (simp only [Array.size_set!]; omega)

/-- Port of `flip_literal` (kitten.c). It only checks the clauses watched by the literal; a
  clause can be satisfied by the literal through a stale blocking literal of another watch, so
  a successful flip can falsify a clause (the values are then no longer a model). -/
def flipLiteral (k : Kitten) (lit : UInt32) : Bool × Kitten :=
  if k.levels[(lit / 2).toNat]! == 0 then (false, k) else
  let lit := if k.values[lit.toNat]! < 0 then lit ^^^ 1 else lit
  let ws := k.watches[lit.toNat]!
  let k := { k with watches := k.watches.set! lit.toNat #[] }
  let ticks : UInt64 := UInt64.ofNat ((8 * ws.size) >>> 7) + 1
  let r := flipLoop k lit ws 0 0 ticks
  let ws := copyTail r.ws r.p r.q
  let ws := ws.shrink (r.q + (r.ws.size - r.p))
  let k := r.k
  let k := { k with watches := k.watches.set! lit.toNat ws }
  let k := { k with kissat := { k.kissat with kitten_ticks := k.kissat.kitten_ticks + r.ticks } }
  let res := r.conflict == 1
  if res then
    (true, { k with values := (k.values.set! lit.toNat (-1)).set! (lit ^^^ 1).toNat 1 })
  else (false, k)

/-! ### API -/

/-- The import loop of `kitten_clause_with_id_and_exception` (kitten.c): every literal except
  `except` is imported, marked and added to `klause`. -/
def importClause (k : Kitten) (elits : Array UInt32) (except : UInt32) (i : Nat) : Kitten :=
  if i < elits.size then
    let elit := elits[i]!
    if elit == except then k.importClause elits except (i + 1)
    else
      let (ilit, k) := k.importLiteral elit
      let iidx := (ilit / 2).toNat
      let k := { k with marks := k.marks.set! iidx true }
      let k := { k with klause := k.klause.push ilit }
      k.importClause elits except (i + 1)
  else k
termination_by elits.size - i

/-- The unmarking loop of `kitten_clause_with_id_and_exception` (kitten.c). -/
def unmarkKlause (k : Kitten) (i : Nat) : Kitten :=
  if i < k.klause.size then
    unmarkKlause { k with marks := k.marks.set! (k.klause[i]! / 2).toNat false } (i + 1)
  else k
termination_by k.klause.size - i

/-- The literals of `elits` other than `except` mention distinct variables (C:
  `INVALID_API_USAGE ("variable '%u' of literal '%u' occurs twice")`). -/
def DistinctVars (elits : Array UInt32) (except : UInt32) : Prop :=
  ∀ i, i < elits.size → ∀ j, j < elits.size → i ≠ j → elits[i]! ≠ except → elits[j]! ≠ except →
    elits[i]! / 2 ≠ elits[j]! / 2

instance (elits : Array UInt32) (except : UInt32) : Decidable (DistinctVars elits except) :=
  Nat.decidableBallLT _ _

/-- An external literal that kitten can import: below `2^32 - 2`. Then there are fewer than
  `2^31 - 1` external variables and every internal literal is below `INVALID`, which kitten.c
  uses as a marker (with `2^31` variables C's `failing` reaches `assert (failed != INVALID)`). -/
def ExtLitOK (elit : UInt32) : Prop := elit.toNat + 2 < 2 ^ 32

instance (elit : UInt32) : Decidable (ExtLitOK elit) := inferInstanceAs (Decidable (_ < _))

/-- The literals of `elits` other than `except` can be imported (`ExtLitOK`). -/
def ExtLitsOK (elits : Array UInt32) (except : UInt32) : Prop :=
  ∀ i, i < elits.size → elits[i]! ≠ except → ExtLitOK elits[i]!

instance (elits : Array UInt32) (except : UInt32) : Decidable (ExtLitsOK elits except) :=
  Nat.decidableBallLT _ _

/-- Port of `kitten_clause_with_id_and_exception` (kitten.c). Preconditions: the literals other
  than `except` have distinct variables (C: `INVALID_API_USAGE`) and can be imported
  (`ExtLitsOK`). -/
def kittenClauseWithIdAndException (k : Kitten) (id : UInt32) (elits : Array UInt32) (except : UInt32)
    (_h : DistinctVars elits except) (_hb : ExtLitsOK elits except) : Kitten :=
  let k := if k.status != 0 then k.resetIncremental else k
  let k := k.importClause elits except 0
  let k := k.unmarkKlause 0
  let k := k.newOriginalKlause id
  { k with klause := #[] }

/-- Port of `kitten_clause` (kitten.c). -/
def kittenClause (k : Kitten) (elits : Array UInt32) (h : DistinctVars elits INVALID)
    (hb : ExtLitsOK elits INVALID) : Kitten :=
  k.kittenClauseWithIdAndException INVALID elits INVALID h hb

theorem distinctVars_unit (lit : UInt32) : DistinctVars #[lit] INVALID := by
  intro i hi j hj hij; simp at hi hj; omega

theorem extLitsOK_unit {lit : UInt32} (h : ExtLitOK lit) : ExtLitsOK #[lit] INVALID := by
  intro i hi _; simp at hi; subst hi; exact h

/-- Port of `kitten_unit` (kitten.c). -/
def kittenUnit (k : Kitten) (lit : UInt32) (hb : ExtLitOK lit) : Kitten :=
  k.kittenClause #[lit] (distinctVars_unit lit) (extLitsOK_unit hb)

/-- Port of `kitten_binary` (kitten.c). Precondition (C: `INVALID_API_USAGE`): the two literals
  have different variables. -/
def kittenBinary (k : Kitten) (a b : UInt32) (h : DistinctVars #[a, b] INVALID)
    (hb : ExtLitsOK #[a, b] INVALID) : Kitten :=
  k.kittenClause #[a, b] h hb

/-- Port of `kitten_assume` (kitten.c). Preconditions: fewer than `2^31 - 1` assumptions so far
  (with `2^32` assumptions C's decision level would wrap), and the literal can be imported
  (`ExtLitOK`). -/
def kittenAssume (k : Kitten) (elit : UInt32) (_h : k.assumptions.size + 1 < 2 ^ 31)
    (_hb : ExtLitOK elit) : Kitten :=
  let k := if k.status != 0 then k.resetIncremental else k
  let (ilit, k) := k.importLiteral elit
  { k with assumptions := k.assumptions.push ilit }

/-- Port of `kitten_status` (kitten.c). -/
def kittenStatus (k : Kitten) : Int := k.status

/-- The external literal `elit` as an internal literal, if it is imported (`kitten_value`,
  `kitten_fixed`, `kitten_flip_literal`, `kitten_failed`). -/
def internalLit? (k : Kitten) (elit : UInt32) : Option UInt32 :=
  let eidx := (elit / 2).toNat
  if eidx ≥ k.evars then none else
  let iidx := k.imports[eidx]!
  if iidx == 0 then none else some (2 * (iidx - 1) + (elit &&& 1))

/-- Port of `kitten_value` (kitten.c). Precondition (C: `INVALID_API_USAGE`): status 10. -/
def kittenValue (k : Kitten) (elit : UInt32) (_h : k.status = 10) : Int8 :=
  match k.internalLit? elit with
  | none => 0
  | some ilit => k.values[ilit.toNat]!

/-- Port of `kitten_fixed` (kitten.c). -/
def kittenFixed (k : Kitten) (elit : UInt32) : Int8 :=
  match k.internalLit? elit with
  | none => 0
  | some ilit =>
    let res := k.values[ilit.toNat]!
    if res == 0 then 0
    else if k.levels[(ilit / 2).toNat]! != 0 then 0 else res

/-- Port of `kitten_flip_literal` (kitten.c). Precondition (C: `INVALID_API_USAGE`): status 10.
  A successful flip need not keep the values a model (see `flipLiteral`). -/
def kittenFlipLiteral (k : Kitten) (elit : UInt32) (_h : k.status = 10) : Bool × Kitten :=
  match k.internalLit? elit with
  | none => (false, k)
  | some ilit => if k.kittenFixed elit != 0 then (false, k) else k.flipLiteral ilit

/-- Port of `kitten_failed` (kitten.c). Precondition (C: `INVALID_API_USAGE`): status 20. -/
def kittenFailed (k : Kitten) (elit : UInt32) (_h : k.status = 20) : Bool :=
  match k.internalLit? elit with
  | none => false
  | some ilit => k.failed[ilit.toNat]!

/-- The loop of `kitten_traverse_core_ids` (kitten.c) over the original clauses from `c`. C
  asserts that they are not learned; that fails when original clauses are added after learning
  (incremental use), and C's release code skips learned clauses, as here. The loop stops at the
  end of the original clauses (C iterates `c != end`). -/
def traverseIdsLoop {σ : Type} (k : Kitten) (f : σ → UInt32 → σ) (c : Nat) (st : σ) : σ :=
  if c < k.endOriginalRef then
    let next := k.nextKlause c
    if k.isLearned c then traverseIdsLoop k f next st
    else if !k.isCore c then traverseIdsLoop k f next st
    else traverseIdsLoop k f next (f st (k.kaux c))
  else st
termination_by k.endOriginalRef - c
decreasing_by
  all_goals
    have : c < k.nextKlause c := by unfold nextKlause; dsimp only; split <;> omega
    omega

/-- Port of `kitten_traverse_core_ids` (kitten.c): `traverse` folds over the identifiers of the
  original core clauses. Precondition (C: `INVALID_API_USAGE`): status 21. -/
def kittenTraverseCoreIds {σ : Type} (k : Kitten) (state : σ) (traverse : σ → UInt32 → σ)
    (_h : k.status = 21) : σ :=
  k.traverseIdsLoop traverse 0 state

/-- The exported literals of clause `c` (`kitten_traverse_core_clauses` collects them in
  `eclause`). -/
def exportClause (k : Kitten) (c : Nat) (i n : Nat) (acc : Array UInt32) : Array UInt32 :=
  if i < n then k.exportClause c (i + 1) n (acc.push (k.exportLiteral (k.klit c i))) else acc
termination_by n - i

/-- The loop of `kitten_traverse_core_clauses` (kitten.c) over the core stack. -/
def traverseClausesLoop {σ : Type} (k : Kitten) (f : σ → Bool → Array UInt32 → σ) (i : Nat)
    (st : σ) : σ :=
  if i < k.core.size then
    let c := k.core[i]!.toNat
    let learned := k.isLearned c
    let eclause := k.exportClause c 0 (k.ksize c).toNat #[]
    traverseClausesLoop k f (i + 1) (f st learned eclause)
  else st
termination_by k.core.size - i

/-- Port of `kitten_traverse_core_clauses` (kitten.c): `traverse` folds over the core clauses
  (learned flag and exported literals). Precondition (C: `INVALID_API_USAGE`): status 21. -/
def kittenTraverseCoreClauses {σ : Type} (k : Kitten) (state : σ)
    (traverse : σ → Bool → Array UInt32 → σ) (_h : k.status = 21) : σ :=
  k.traverseClausesLoop traverse 0 state

/-- `memmove (q, c, bytes)` of the arena words `[src, src + n)` to `dst ≤ src`. -/
def moveWords (a : Array UInt32) (src dst n : Nat) : Array UInt32 :=
  if n = 0 then a else moveWords (a.set! dst a[src]!) (src + 1) (dst + 1) (n - 1)
termination_by n

/-- The compaction loop of `kitten_shrink_to_clausal_core` (kitten.c) over the original clauses
  from `c` to `stop` (`end_original_klauses`), writing to `q`. C asserts that the clauses are
  not learned (fails as in `traverseIdsLoop`, harmless since learned clauses are skipped). The
  loop stops at `stop` (C iterates `c != end`). -/
def shrinkLoop (k : Kitten) (stop c q : Nat) : Kitten × Nat :=
  if c < stop then
    let next := k.nextKlause c
    if k.isLearned c then shrinkLoop k stop next q
    else if !k.isCore c then shrinkLoop k stop next q
    else
      let k1 := k.unsetCore c
      let dst := UInt32.ofNat q
      let size := k1.ksize c
      let k2 := if size == 0 then
          if k1.inconsistent == 0 then { k1 with inconsistent := dst } else k1
        else if size == 1 then { k1 with units := k1.units.push dst }
        else
          let k3 := k1.watchKlauseOf (k1.klit c 0) c dst
          k3.watchKlauseOf (k3.klit c 1) c dst
      if c == q then shrinkLoop k2 stop next next
      else
        shrinkLoop { k2 with klauses := moveWords k2.klauses c q (next - c) } stop next
          (q + (next - c))
  else (k, q)
termination_by stop - c
decreasing_by
  all_goals
    have : c < k.nextKlause c := by unfold nextKlause; dsimp only; split <;> omega
    omega

/-- Clear the watch lists of the literals below `lits`. -/
def clearWatches (k : Kitten) (lit lits : Nat) : Kitten :=
  if lit < lits then clearWatches { k with watches := k.watches.set! lit #[] } (lit + 1) lits
  else k
termination_by lits - lit

/-- `memset (kitten->values, 0, kitten->lits)`. -/
def clearValues (values : Array Int8) (i n : Nat) : Array Int8 :=
  if i < n then clearValues (values.set! i 0) (i + 1) n else values
termination_by n - i

/-- Port of `kitten_shrink_to_clausal_core` (kitten.c). Precondition (C: `INVALID_API_USAGE`
  and an assertion): status 21 with `inconsistent ≠ INVALID` (no failed assumptions), and the
  inconsistent clause is learned or not empty or at reference 0. C bug: a kept empty original
  clause is moved to the start of the compacted arena, but C only updates `inconsistent` if it
  is 0 (`if (!kitten->inconsistent)`); for an empty original clause at another reference
  `inconsistent` then points past the end of the arena (and a later core computation sets the
  core flag outside the arena, so that the traversal misses it). -/
def kittenShrinkToClausalCore (k : Kitten)
    (_h : k.status = 21 ∧ k.inconsistent ≠ INVALID ∧
      (k.isLearned k.inconsistent.toNat ∨ k.ksize k.inconsistent.toNat ≠ 0 ∨ k.inconsistent = 0)) :
    Kitten :=
  let k := { k with trail := #[] }
  let k := { k with unassigned := UInt32.ofNat (k.lits / 2), propagated := 0, level := 0 }
  let k := k.updateSearch k.qlast
  let k := { k with values := clearValues k.values 0 k.lits }
  let k := k.clearWatches 0 k.lits
  let inc := k.inconsistent.toNat
  let k := if k.isLearned inc || k.ksize inc != 0 then { k with inconsistent := INVALID } else k
  let k := { k with units := #[] }
  let (k, q) := k.shrinkLoop k.endOriginalRef 0 0
  let k := { k with klauses := k.klauses.shrink q }
  let k := { k with endOriginalRef := k.klauses.size }
  { k with core := #[], status := 0 }

/-! ### Clearing and releasing -/

/-- `while (!EMPTY_STACK (kitten->export)) kitten->import[POP_STACK (kitten->export)] = 0`. -/
def clearImports (k : Kitten) : Kitten :=
  if h : 0 < k.exports.size then
    let eidx := k.exports[k.exports.size - 1]
    clearImports { k with exports := k.exports.pop, imports := k.imports.set! eidx.toNat 0 }
  else k
termination_by k.exports.size
decreasing_by simp only [Array.size_pop]; omega

/-- Clear the low `b` bytes of the little-endian word `x`. -/
@[inline] def clearLowBytes (x : UInt32) (b : Nat) : UInt32 :=
  if b ≥ 4 then 0 else x &&& ~~~((1 <<< (8 * UInt32.ofNat b)) - 1)

/-- `memset (kitten->vars, 0, vars)` (kitten.c): C clears only the first `vars` bytes of the
  8-byte `struct kar` array (`level` in bytes `8 e .. 8 e + 3` and `reason` in bytes
  `8 e + 4 .. 8 e + 7` of entry `e`, little-endian). This has no effect: levels and reasons of
  unassigned variables are never read. -/
def clearVarBytes (levels reasons : Array UInt32) (e bytes : Nat) : Array UInt32 × Array UInt32 :=
  if 8 * e < bytes then
    let n := bytes - 8 * e
    let levels := levels.set! e (clearLowBytes levels[e]! n)
    let reasons := if n > 4 then reasons.set! e (clearLowBytes reasons[e]! (n - 4)) else reasons
    clearVarBytes levels reasons (e + 1) bytes
  else (levels, reasons)
termination_by bytes - 8 * e

/-- `memset (p, 0, n)` on a byte or boolean array. -/
def clearPrefix {α : Type} (a : Array α) (z : α) (i n : Nat) : Array α :=
  if i < n then clearPrefix (a.set! i z) z (i + 1) n else a
termination_by n - i

/-- Port of `kitten_clear` (kitten.c). -/
def kittenClear (k : Kitten) : Kitten :=
  let k := { k with assumptions := #[], core := #[], klause := #[], klauses := #[], trail := #[],
                    units := #[] }
  let k := k.clearWatches 0 k.lits
  let k := k.clearImports
  let lits := k.size
  let vars := lits / 2
  let k := if vars != 0 then
      let (levels, reasons) := clearVarBytes k.levels k.reasons 0 vars
      { k with phases := clearPrefix k.phases 0 0 vars, levels := levels, reasons := reasons }
    else k
  let k := if lits != 0 then
      { k with values := clearPrefix k.values 0 0 lits, failed := clearPrefix k.failed false 0 lits }
    else k
  k.clearKitten

/-- Port of `kitten_release` (kitten.c): nothing to free. -/
def kittenRelease (_k : Kitten) : Unit := ()

/-! ### Loops with semantic termination

These loops end for reasons that C does not check: the trail holds each variable at most once
(`propagate`), the decision queue is a list (`decide`), each variable is analyzed once
(`inconsistent`) and antecedents precede the clauses derived from them (core computation). They
are `kwhile` loops that take a proof (erased at runtime) that the loop ends from the given state.
These proofs follow from the invariant of the kitten state (`Proofs/KittenTerm.lean`). -/

/-- A state of type `α` with a proof that the relation `R` is accessible from it. -/
structure AccS {α : Type} (R : α → α → Prop) where
  val : α
  acc : Acc R val

instance {α : Type} (R : α → α → Prop) : WellFoundedRelation (AccS R) where
  rel x y := R x.val y.val
  wf := ⟨fun ⟨a, h⟩ => by
    induction h with
    | intro x _ ih => exact ⟨_, fun ⟨y, _⟩ hr => ih y hr⟩⟩

/-- The step relation of `while (cont (s)) s = body (s)`. The body may use that the condition
  holds. -/
def WhileR {α : Type} (cont : α → Bool) (body : (s : α) → cont s = true → α) (t s : α) : Prop :=
  ∃ hc : cont s = true, t = body s hc

/-- `while (cont (s)) s = body (s)`, on a state from which the loop ends (`h`, erased). -/
@[specialize] def kwhile {α : Type} (cont : α → Bool) (body : (s : α) → cont s = true → α) (s : α)
    (h : Acc (WhileR cont body) s) : α :=
  if hc : cont s then kwhile cont body (body s hc) (h.inv ⟨hc, rfl⟩) else s
termination_by (⟨s, h⟩ : AccS (WhileR cont body))
decreasing_by exact ⟨hc, rfl⟩

/-- The step relation of `while (cont (s)) s = body (s)` with an invariant `P` that the body
  may use and keeps. -/
def WhileRI {α : Type} (cont : α → Bool) (P : α → Prop) (body : (s : α) → cont s = true → P s → α)
    (t s : α) : Prop :=
  ∃ hc : cont s = true, ∃ hp : P s, t = body s hc hp

/-- `while (cont (s)) s = body (s)` with an invariant `P` kept by the body (`pres`), on a state
  satisfying `P` from which the loop ends (`h`). The proofs are erased. -/
@[specialize] def kwhileI {α : Type} (cont : α → Bool) (P : α → Prop)
    (body : (s : α) → cont s = true → P s → α) (pres : ∀ s hc hp, P (body s hc hp)) (s : α)
    (hp : P s) (h : Acc (WhileRI cont P body) s) : α :=
  if hc : cont s then kwhileI cont P body pres (body s hc hp) (pres s hc hp) (h.inv ⟨hc, hp, rfl⟩)
  else s
termination_by (⟨s, h⟩ : AccS (WhileRI cont P body))
decreasing_by exact ⟨hc, hp, rfl⟩

/-- The condition of the loop of `propagate` (kitten.c) on `(kitten, conflict, propagated)`. -/
def propCont (s : Kitten × UInt32 × UInt32) : Bool :=
  s.2.1 == INVALID && s.1.propagated.toNat < s.1.trail.size

/-- The body of the loop of `propagate` (kitten.c). -/
def propBody (s : Kitten × UInt32 × UInt32) (_ : propCont s = true) : Kitten × UInt32 × UInt32 :=
  let k := s.1
  let lit := k.trail[k.propagated.toNat]!
  let (conflict, k) := k.propagateLiteral lit
  ({ k with propagated := k.propagated + 1 }, conflict, s.2.2 + 1)

/-- Port of `propagate` (kitten.c). -/
def propagate (k : Kitten) (h : Acc (WhileR propCont propBody) (k, INVALID, 0)) :
    UInt32 × Kitten :=
  let (k, conflict, propagated) := kwhile propCont propBody (k, INVALID, 0) h
  (conflict, { k with kissat := { k.kissat with
    kitten_propagations := k.kissat.kitten_propagations + propagated.toUInt64 } })

theorem pushOtherReasons_sizes (k : Kitten) (c : Nat) (lit : UInt32) (i n : Nat) :
    (k.pushOtherReasons c lit i n).klauses = k.klauses ∧
      (k.pushOtherReasons c lit i n).units = k.units := by
  induction h : n - i generalizing k i with
  | zero => rw [pushOtherReasons]; simp [show ¬ i < n by omega]
  | succ m ih =>
    rw [pushOtherReasons]
    simp only [show i < n by omega, ↓reduceIte]
    obtain ⟨h1, h2⟩ := ih _ (i + 1) (by omega)
    refine ⟨h1.trans ?_, h2.trans ?_⟩ <;> split <;> rfl

theorem rootAntecedents_sizes (k : Kitten) (lit reason : UInt32) :
    (k.rootAntecedents lit reason).klauses = k.klauses ∧
      (k.rootAntecedents lit reason).units = k.units := by
  unfold rootAntecedents; split
  · exact pushOtherReasons_sizes _ _ _ _ _
  · exact ⟨rfl, rfl⟩

/-- `new_learned_klause` keeps the arena and the units or grows the arena from below
  `MAX_REF`. -/
theorem newLearnedKlause_grow (k : Kitten) :
    ((k.newLearnedKlause).2.klauses.size = k.klauses.size ∧
      (k.newLearnedKlause).2.units = k.units) ∨
    (k.klauses.size < MAX_REF ∧ k.klauses.size < (k.newLearnedKlause).2.klauses.size) := by
  unfold newLearnedKlause
  by_cases h : k.klauses.size ≥ MAX_REF
  · left; simp [h]
  · right
    simp only [h, ↓reduceIte]
    refine ⟨by omega, ?_⟩
    unfold connectNewKlause newReference watchKlause watchKlauseOf
    dsimp only
    split <;> (try split) <;> (try split) <;> (try split) <;>
      simp only [Array.size_append, Array.size_push] <;> omega

theorem rootReason_snd (k : Kitten) (lit reason : UInt32) :
    (k.rootReason lit reason).2 =
      if k.ksize reason.toNat > 1 then
        { ({ k.rootAntecedents lit reason with
              klause := (k.rootAntecedents lit reason).klause.push lit }).newLearnedKlause.2 with
          resolved := #[], klause := #[] }
      else k := by
  unfold rootReason; dsimp only; split <;> rfl

theorem rootReason_grow (k : Kitten) (lit reason : UInt32) :
    ((k.rootReason lit reason).2.klauses.size = k.klauses.size ∧
      (k.rootReason lit reason).2.units = k.units) ∨
    (k.klauses.size < MAX_REF ∧ k.klauses.size < (k.rootReason lit reason).2.klauses.size) := by
  rw [rootReason_snd]
  split
  · have e := rootAntecedents_sizes k lit reason
    generalize hk1 : ({ k.rootAntecedents lit reason with
      klause := (k.rootAntecedents lit reason).klause.push lit } : Kitten) = k1
    have e1 : k1.klauses = k.klauses := by rw [← hk1]; exact e.1
    have e2 : k1.units = k.units := by rw [← hk1]; exact e.2
    have := newLearnedKlause_grow k1
    rw [e1, e2] at this
    exact this
  · left; exact ⟨rfl, rfl⟩

/-- `assign` keeps the arena and the units or grows the arena from below `MAX_REF`. -/
theorem assign_grow (k : Kitten) (lit reason : UInt32) :
    ((k.assign lit reason).klauses.size = k.klauses.size ∧
      (k.assign lit reason).units = k.units) ∨
    (k.klauses.size < MAX_REF ∧ k.klauses.size < (k.assign lit reason).klauses.size) := by
  unfold assign
  dsimp only
  split
  · exact rootReason_grow _ _ _
  · left; exact ⟨rfl, rfl⟩

/-- The unit loop of `propagate_units` (kitten.c) from position `next`: returns the kitten and
  the first falsified unit (`INVALID` if none). New units come only from new learned clauses,
  whose arena stays below `MAX_REF`. -/
def unitsLoop (k : Kitten) (next : Nat) : Kitten × UInt32 :=
  if h : next < k.units.size then
    let ref := k.units[next]
    let unit := k.klit ref.toNat 0
    let value := k.values[unit.toNat]!
    if value > 0 then unitsLoop k (next + 1)
    else if value < 0 then (k, ref)
    else unitsLoop (k.assign unit ref) (next + 1)
  else (k, INVALID)
termination_by (MAX_REF - k.klauses.size, k.units.size - next)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · rcases assign_grow k (k.klit k.units[next].toNat 0) k.units[next] with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact Prod.Lex.right _ (by omega)
    · exact Prod.Lex.left _ _ (by omega)

/-- The assumption loop of `decide` (kitten.c): the kitten, whether an assumption is
  falsified, and the assumption to decide (`INVALID` if none). Satisfied assumptions get pseudo
  decision levels. Precondition: fewer than `2^31` assumptions (the level does not wrap). -/
def decideAssumptions (k : Kitten) (h : k.assumptions.size < 2 ^ 31) : Kitten × Bool × UInt32 :=
  if hl : k.level.toNat < k.assumptions.size then
    let assumption := k.assumptions[k.level.toNat]
    let value := k.values[assumption.toNat]!
    if value < 0 then (k, true, INVALID)
    else if value > 0 then decideAssumptions { k with level := k.level + 1 } h
    else (k, false, assumption)
  else (k, false, INVALID)
termination_by k.assumptions.size - k.level.toNat
decreasing_by
  have : (k.level + 1).toNat = k.level.toNat + 1 := by
    rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat]; omega
  simp only [this]; omega

/-- The condition of the decision queue walk of `decide` (kitten.c): `values[2 * idx]`. -/
def walkCont (k : Kitten) (idx : UInt32) : Bool := k.values[(2 * idx).toNat]! != 0

/-- The step of the decision queue walk of `decide` (kitten.c): `links[idx].prev`. -/
def walkBody (k : Kitten) (idx : UInt32) (_ : walkCont k idx = true) : UInt32 :=
  k.lprev[idx.toNat]!

/-- The body of one round of `inconsistent` (kitten.c): `ref` goes to `resolved` and the new
  variables of its clause are marked and pushed to `analyzed`. -/
def incMark (k : Kitten) (ref : UInt32) : Kitten :=
  let k := { k with resolved := k.resolved.push ref }
  let c := ref.toNat
  incMarkLoop k c 0 (k.ksize c).toNat
where
  incMarkLoop (k : Kitten) (c : Nat) (i n : Nat) : Kitten :=
    if i < n then
      let lit := k.klit c i
      let idx := (lit / 2).toNat
      if k.marks[idx]! then incMarkLoop k c (i + 1) n
      else
        let k := { k with marks := k.marks.set! idx true }
        let k := { k with analyzed := k.analyzed.push (UInt32.ofNat idx) }
        incMarkLoop k c (i + 1) n
    else k
  termination_by n - i

/-- The condition of the loop of `inconsistent` (kitten.c) on `(kitten, next)`. -/
def incCont (s : Kitten × Nat) : Bool := s.2 != s.1.analyzed.size

/-- The step of the loop of `inconsistent` (kitten.c): the reason of the next analyzed
  variable is analyzed. -/
def incBody (s : Kitten × Nat) (_ : incCont s = true) : Kitten × Nat :=
  let k := s.1
  let idx := k.analyzed[s.2]!
  (k.incMark k.reasons[idx.toNat]!, s.2 + 1)

/-- Port of `inconsistent` (kitten.c). -/
def analyzeInconsistent (k : Kitten) (ref : UInt32) (h : Acc (WhileR incCont incBody) (k.incMark ref, 0)) :
    Kitten :=
  if !k.antecedents then { k with inconsistent := ref } else
  let (k, _) := kwhile incCont incBody (k.incMark ref, 0) h
  let (ref, k) := k.newLearnedKlause
  let k := { k with inconsistent := ref }
  let k := k.unmarkAnalyzed 0
  { k with analyzed := #[], resolved := #[] }

/-- The antecedent loop of `kitten_compute_clausal_core` (kitten.c): the antecedents `d` of the
  learned clause `c` that are not in the core go to `resolved`. -/
def pushAntecedents (k : Kitten) (c : Nat) (i n : Nat) : Kitten :=
  if i < n then
    let dRef := k.klauses[c + 3 + (k.ksize c).toNat + i]!
    let k := if !k.isCore dRef.toNat then { k with resolved := k.resolved.push dRef } else k
    k.pushAntecedents c (i + 1) n
  else k
termination_by n - i

/-- The condition of the loop of `kitten_compute_clausal_core` (kitten.c) on
  `(kitten, original, learned)`. -/
def coreCont (s : Kitten × UInt32 × UInt64) : Bool := s.1.resolved.size != 0

/-- The body of the loop of `kitten_compute_clausal_core` (kitten.c). An `INVALID` entry marks
  that the antecedents of the clause below it are done: the clause goes to the core. -/
def coreBody (s : Kitten × UInt32 × UInt64) (_ : coreCont s = true) : Kitten × UInt32 × UInt64 :=
  let (k, original, learned) := s
  let cRef := k.resolved.back!
  let k := { k with resolved := k.resolved.pop }
  if cRef == INVALID then
    let dRef := k.resolved.back!
    let k := { k with resolved := k.resolved.pop }
    let k := { k with core := k.core.push dRef }
    let d := dRef.toNat
    let k := k.setCore d
    if k.isLearned d then (k, original, learned + 1) else (k, original + 1, learned)
  else
    let c := cRef.toNat
    if k.isCore c then (k, original, learned)
    else
      let k := { k with resolved := (k.resolved.push cRef).push INVALID }
      if !k.isLearned c then (k, original, learned)
      else (k.pushAntecedents c 0 (k.kaux c).toNat, original, learned)

/-- The start of `kitten_compute_clausal_core` (kitten.c): the clause the core is computed from
  (`INVALID` if the assumptions are inconsistent by themselves). -/
def coreStart (k : Kitten) : UInt32 :=
  if k.inconsistent == INVALID then k.failing else k.inconsistent

/-- Port of `kitten_compute_clausal_core` (kitten.c): the number of original and learned core
  clauses. Preconditions (C: `INVALID_API_USAGE`): status 20 and antecedents tracked. -/
def computeClausalCore (k : Kitten)
    (h : Acc (WhileR coreCont coreBody) ({ k with resolved := k.resolved.push k.coreStart }, 0, 0)) :
    UInt32 × UInt64 × Kitten :=
  let reasonRef := k.coreStart
  if reasonRef == INVALID then (0, 0, { k with status := 21 }) else
  let (k, original, learned) :=
    kwhile coreCont coreBody ({ k with resolved := k.resolved.push reasonRef }, 0, 0) h
  (original, learned, { k with status := 21 })

end Kitten
end LeanKissat
