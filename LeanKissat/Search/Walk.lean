import LeanKissat.Search.Warmup
import LeanKissat.Util.FloatFacts
import LeanKissat.Proofs.Loop

/-
Local search (`walk.c`) and the dense-mode switch it needs (`dense.c`:
`kissat_enter_dense_mode` with saved irredundant binaries,
`kissat_resume_sparse_mode` without flushing eliminated literals, `watch.c`:
`kissat_flush_large_connected`, `kissat_watch_large_clauses`).

Representation of the walker (C → Lean):
* `counter *counters` (`{count, pos}`) → two parallel arrays `counts` and `poss`
  (`Array UInt32`, which is faster than the byte-packed `U32Vec` for this random access).
* `tagged *refs` (`ref:31`, `binary:1`) → `U32Vec` of words `ref ||| binary <<< 31`.
* `litpairs *binaries` → flat `U32Vec` (`lits[0]`, `lits[1]` at `2*i`, `2*i+1`).
* `solver->values` during walking → `Walker.values` (the solver's values are left
  untouched; C swaps the pointer and restores it in `release_walker`).
* the walker watch lists (`kissat_push_large_watch` of counter references, one word
  each) → `WalkCtx.watches`, the solver's watch array taken out of the state.
* `doubles scores` → `FloatArray` scratch buffer indexed from 0 per pick.
The fields that change in the flip loop are in `Walker`, the read-only ones in
`WalkCtx`.
-/
namespace LeanKissat
namespace Solver

/-! ### `dense.c` / `watch.c` helpers -/

/-- The loop `while (p != end_watches)` of `flush_large_watches` (dense.c) over the watch list `ws`
  of `lit` from position `p` (saved pairs, marks, solver, marked literals). -/
def flwLoop (lit : Lit) (litValue : Value) (ws : WVec) (p : Nat) (irr : U32Vec) (marks : ByteArray)
    (s : Solver) (marked : Array Lit) : U32Vec × ByteArray × Solver × Array Lit :=
  if _h : p < ws.size then
    let w := ws.get! p
    if watchIsBinary w then
      let other := watchLit w
      let otherValue := s.value other
      if litValue == 0 && otherValue == 0 then
        if marks.get! other.toNat != 0 then
          flwLoop lit litValue ws (p + 1) irr marks (if lit < other then s.deleteBinary lit other else s) marked
        else
          flwLoop lit litValue ws (p + 1) (if lit < other then (irr.push lit).push other else irr)
            (marks.set! other.toNat 1) s (marked.push other)
      else flwLoop lit litValue ws (p + 1) irr marks (if lit < other then s.deleteBinary lit other else s) marked
    else flwLoop lit litValue ws (p + 2) irr marks s marked
  else (irr, marks, s, marked)
termination_by ws.size - p

/-- Port of `flush_large_watches` (dense.c) with `irredundant != 0`: removes all
  watches, deletes satisfied and duplicated binary clauses and returns the remaining
  binary clauses (`lit < other`) as a flat literal-pair stack. -/
def flushLargeWatchesIrredundant (s : Solver) : U32Vec × Solver := Id.run do
  let mut irr := U32Vec.empty
  let mut marks := s.marks
  let mut wss := s.watches
  let mut s := { s with marks := .empty, watches := #[] }
  for l in [0:2 * s.vars.toNat] do
    let lit := UInt32.ofNat l
    let litValue := s.value lit
    let ws := wss[l]!
    -- `memset (watches, 0, sizeof *watches)`
    wss := wss.set! l WVec.empty
    let r := flwLoop lit litValue ws 0 irr marks s #[]
    irr := r.1
    s := r.2.2.1
    marks := r.2.1
    for o in r.2.2.2 do
      marks := marks.set! o.toNat 0
  -- `kissat_release_vectors`: no observable effect
  return (irr, { s with marks := marks, watches := wss })

/-- Port of `kissat_flush_large_connected` (watch.c): keep only binary watches
  (all other watches are one-word large watches in non-watching mode). -/
def flushLargeConnected (s : Solver) : Solver := Id.run do
  let mut wss := s.watches
  let s := { s with watches := #[] }
  for l in [0:2 * s.vars.toNat] do
    let ws := wss[l]!
    wss := wss.set! l WVec.empty
    let mut q := 0
    let mut ws := ws
    for p in [0:ws.size] do
      let w := ws.get! p
      if watchIsBinary w then
        ws := ws.set! q w
        q := q + 1
    wss := wss.set! l (ws.shrink q)
  return { s with watches := wss }

/-- Port of `resume_watching_irredundant_binaries` (dense.c). -/
def resumeWatchingIrredundantBinaries (s : Solver) (irr : U32Vec) : Solver := Id.run do
  let mut wss := s.watches
  let s := { s with watches := #[] }
  for i in [0:irr.size / 2] do
    let first := irr.get! (2 * i)
    let second := irr.get! (2 * i + 1)
    wss := wss.modify first.toNat (·.push (binaryWatch second))
    wss := wss.modify second.toNat (·.push (binaryWatch first))
  return { s with watches := wss }

/-- Port of `kissat_watch_large_clauses` (watch.c). -/
def watchLargeClauses (s : Solver) : Solver := Id.run do
  let mut wss := s.watches
  let mut arena := s.arena
  let s := { s with watches := #[], arena := {} }
  for ref in arena.clauseRefsFrom 0 do
    if arena.garbage ref then continue
    let size := (arena.size ref).toNat
    let words := sortLiterals s.asg.values (fun idx => s.asg.aLevel.get! idx.toNat) (fun idx => s.asg.aTrail.get! idx.toNat)
      arena.words (Arena.litPos ref 0) size
    arena := { words := words }
    arena := arena.setSearched ref 2
    let l0 := arena.lit ref 0
    let l1 := arena.lit ref 1
    wss := wss.modify l0.toNat (fun w => (w.push (blockingWatch l1)).push (largeWatch ref))
    wss := wss.modify l1.toNat (fun w => (w.push (blockingWatch l0)).push (largeWatch ref))
  return { s with watches := wss, arena := arena }

/-- The state from which `kissat_resume_sparse_mode` propagates the whole trail. -/
def resumeState (s : Solver) (irr : U32Vec) : Solver :=
  { ({ s.flushLargeConnected with watching := true }.resumeWatchingIrredundantBinaries irr).watchLargeClauses
    with propagate := 0 }

/-- The certificate of `kissat_resume_sparse_mode` (erased): the propagation of the whole trail
  after watching the clauses again. -/
abbrev ResumePre (s : Solver) (irr : U32Vec) : Prop :=
  s.inconsistent = false → PropPre none (s.resumeState irr)

/-- Port of `kissat_resume_sparse_mode` (dense.c) for `flush_eliminated = false`
  and saved irredundant binaries. -/
def resumeSparseMode (s : Solver) (irr : U32Vec) (h : ResumePre s irr) : Solver :=
  if hi : s.inconsistent then s else
  have h : PropPre none (s.resumeState irr) := h (by simpa using hi)
  let s := s.flushLargeConnected
  let s := { s with watching := true }
  let s := s.resumeWatchingIrredundantBinaries irr
  let s := s.watchLargeClauses
  -- `kissat_reset_propagate`
  let s := { s with propagate := 0 }
  if s.probing then (s.probingPropagate none true h).1 else (s.searchPropagate h).1

/-! ### The walker -/

def LD_MAX_WALK_REF : Nat := 31
def MAX_WALK_REF : UInt64 := 0x7FFFFFFF
def INVALID_BEST_TRAIL_POS : UInt32 := UINT_MAX
def WALK_BINARY_BIT : UInt32 := 0x80000000

/-- Read-only part of `struct walker`. -/
structure WalkCtx where
  watches : Array WVec
  refs : U32Vec
  binaries : U32Vec
  arena : U32Vec
  table : FloatArray
  exponents : Nat
  epsilon : Float
  vars : UInt32

/-- The part of `struct walker` modified during local search. `steps` is
  `statistics.walk_steps`, kept here and written back at the end. -/
structure Walker where
  values : ByteArray
  counts : Array UInt32
  poss : Array UInt32
  unsat : Array UInt32
  trail : Array UInt32
  bestValues : ByteArray
  scores : FloatArray
  random : UInt64
  flipped : UInt64
  steps : UInt64
  bestTrailPos : UInt32
  current : UInt32
  minimum : UInt32

/-- `0.0` (closed constant). -/
def fzero : Float := 0.0

/-- `cbvals` (walk.c). -/
def cbvals : Array (Float × Float) :=
  #[(0.0, 2.00), (3.0, 2.50), (4.0, 2.85), (5.0, 3.70), (6.0, 5.10), (7.0, 7.40)]

/-- The loop `while (i + 2 < num_cbvals && (cbvals[i][0] > size || cbvals[i + 1][0] < size)) i++`
  of `fit_cbval` (walk.c). -/
def fitCbvalIdx (size : Float) (i : Nat) : Nat :=
  if _h : i + 2 < cbvals.size then
    if (cbvals[i]!).1 > size || (cbvals[i + 1]!).1 < size then fitCbvalIdx size (i + 1) else i
  else i
termination_by cbvals.size - i

/-- Port of `fit_cbval` (walk.c). -/
def fitCbval (size : Float) : Float := Id.run do
  let i := fitCbvalIdx size 0
  let x2 := (cbvals[i + 1]!).1
  let x1 := (cbvals[i]!).1
  let y2 := (cbvals[i + 1]!).2
  let y1 := (cbvals[i]!).2
  let dx := x2 - x1
  let dy := y2 - y1
  return dy * (size - x1) / dx + y1

open FloatFacts in
/-- The constants of `cbvals` that `fit_cbval` uses for the segment `i` (checked by evaluation):
  `x1 ≥ 0`, `dx > 0`, `dy > 0` and `y1 ≥ 2`. -/
theorem cbvals_facts : ∀ i, i < 5 →
    zeroPosB (up (cbvals[i]!).1) = true ∧ posFinB (up ((cbvals[i + 1]!).1 - (cbvals[i]!).1)) = true ∧
    posFinB (up ((cbvals[i + 1]!).2 - (cbvals[i]!).2)) = true ∧ geB (2 ^ 52) (-51) (up (cbvals[i]!).2) = true := by
  decide

/-- The loop of `fit_cbval` stops at a segment `i ≤ 4` whose left end is not above `size`. -/
theorem fitCbvalIdx_spec (size : Float) (i : Nat) (hi : i ≤ 4) (h : ¬ (cbvals[i]!).1 > size) :
    fitCbvalIdx size i ≤ 4 ∧ ¬ (cbvals[fitCbvalIdx size i]!).1 > size := by
  fun_induction fitCbvalIdx size i with
  | case1 i hlt hc ih =>
    apply ih (by simp [cbvals] at hlt; omega)
    have : ((cbvals[i + 1]!).1 < size) := by simpa [h] using hc
    exact Float.lt_asymm this
  | case2 i hlt hc => exact ⟨hi, h⟩
  | case3 i hlt => exact ⟨hi, h⟩

open FloatFacts Float.Model in
/-- `fit_cbval` is at least `2` (or `+∞`) for `size ≥ 0`: the result is `y1` plus a nonnegative
  term, and every `y1` is at least `2`. -/
theorem fitCbval_ge (size : Float) (h : NonNeg (up size)) : AtLeastTwo (up (fitCbval size)) := by
  have h0 : ¬ (cbvals[0]!).1 > size := by
    rw [gt_iff_lt, Float.lt_iff]
    show ¬ UnpackedFloat.compare (up size) (up (cbvals[0]!).1) = _
    rw [show up (cbvals[0]!).1 = .zero .positive from rfl]
    revert h
    cases up size with
    | infinity s => cases s <;> intro h <;> first | exact h.elim | simp [UnpackedFloat.compare]
    | notANumber => intro h; exact h.elim
    | zero s => intro _; simp [UnpackedFloat.compare]
    | finite s m e hm => cases s <;> intro h <;> first | exact h.elim | simp [UnpackedFloat.compare]
  obtain ⟨hj, hx⟩ := fitCbvalIdx_spec size 0 (by decide) h0
  unfold fitCbval
  simp only [Id.run]
  generalize fitCbvalIdx size 0 = j at hj hx
  obtain ⟨c1, c2, c3, c4⟩ := cbvals_facts j (by omega)
  have hsub : NonNeg (up (size - (cbvals[j]!).1)) := by
    rw [up_sub]
    refine nonNeg_sub h (wf_up _) (zeroPos_of_zeroPosB c1) (wf_up _) ?_
    rw [gt_iff_lt, Float.lt_iff] at hx; exact hx
  have hmul : NonNeg (up (((cbvals[j + 1]!).2 - (cbvals[j]!).2) * (size - (cbvals[j]!).1))) := by
    rw [up_mul]; exact nonNeg_mul' (posFin_of_posFinB c3) hsub
  have hdiv : NonNeg (up (((cbvals[j + 1]!).2 - (cbvals[j]!).2) * (size - (cbvals[j]!).1) /
      ((cbvals[j + 1]!).1 - (cbvals[j]!).1))) := by
    rw [up_div]; exact nonNeg_div hmul (posFin_of_posFinB c2)
  obtain ⟨my, ey, hmy, hy, h2⟩ := ge_of_geB c4
  have hwy := wf_up (cbvals[j]!).2
  rw [hy] at hwy
  show AtLeastTwo (up (((cbvals[j + 1]!).2 - (cbvals[j]!).2) * (size - (cbvals[j]!).1) /
    ((cbvals[j + 1]!).1 - (cbvals[j]!).1) + (cbvals[j]!).2))
  rw [up_add, hy]
  rcases add_ge hdiv (wf_up _) hwy with h3 | ⟨m, e, hm, h3, h4⟩
  · exact Or.inl h3
  · exact Or.inr ⟨m, e, hm, h3, Rat.le_trans h2 h4⟩

/-- The loops of `init_score_table` (walk.c): `table[i] = base^i` (iterated products) while
  non-zero, and `epsilon` the last non-zero entry. C counts the entries in a first loop over the
  same products and fills the table in a second one. The loop terminates because `base` is a zero
  or at most `1/2` (`hb`, erased), so each product is a zero or smaller than the previous one
  (`FloatFacts.score_step`); `next` is a zero or a positive float (`hn`, erased). -/
def scoreTableLoop (base : Float) (hb : FloatFacts.SmallBase (FloatFacts.up base)) (table : FloatArray)
    (next epsilon : Float) (hn : FloatFacts.ZeroPos (FloatFacts.up next)) : FloatArray × Float :=
  if h : next == 0 then (table, epsilon)
  else
    scoreTableLoop base hb (table.push next) (next * base) next
      (FloatFacts.score_step (FloatFacts.posFin_of_ne_zero hn (Bool.eq_false_iff.2 h)) hb).1
-- `wrap`: with a plain `Nat` measure Lean would use `WellFounded.Nat.fix`, which the kernel
-- unfolds on ground measures, and the measure of `1` is about `2^1074`.
termination_by Nat.lt_wfRel.wf.wrap (FloatFacts.nv (FloatFacts.up next))
decreasing_by exact (FloatFacts.score_step (FloatFacts.posFin_of_ne_zero hn (Bool.eq_false_iff.2 h)) hb).2

/-- `init_score_table` (walk.c) after computing `base`. -/
def scoreTable (base : Float) (hb : FloatFacts.SmallBase (FloatFacts.up base)) : FloatArray × Float :=
  scoreTableLoop base hb (FloatArray.mk #[]) 1 1 (by rw [FloatFacts.up_one]; trivial)

/-- `break_value` loop: number of counters with `count == 1`. -/
@[inline] def breakCount (ws : WVec) (counts : Array UInt32) : UInt32 :=
  ws.data.foldl (fun res ref => res + (counts[ref.toNat]! == 1).toUInt32) 0

/-- Result of the first loop of `pick_literal`. -/
structure PickAcc where
  scores : FloatArray
  sum : Float
  picked : Lit
  steps : UInt64

/-- First loop of `pick_literal` (walk.c), including `break_value` and
  `scale_score`. Literals are `src[off + j]` for `j < size`. -/
def pickScores (ctx : WalkCtx) (values : ByteArray) (counts : Array UInt32) (src : U32Vec)
    (off size j : Nat) (k : Nat) (scores : FloatArray) (sum : Float) (picked : Lit)
    (steps : UInt64) : PickAcc :=
  if _h : j < size then
    let lit := src.get! (off + j)
    if values.get! lit.toNat == 0 then
      pickScores ctx values counts src off size (j + 1) k scores sum picked steps
    else
      let ws := ctx.watches[(NOT lit).toNat]!
      let breaks := breakCount ws counts
      let steps := steps + 1 + UInt64.ofNat ws.size
      let score := if breaks.toNat < ctx.exponents then ctx.table.get! breaks.toNat
        else ctx.epsilon
      let scores := if k < scores.size then scores.set! k score else scores.push score
      pickScores ctx values counts src off size (j + 1) (k + 1) scores (sum + score) lit
        steps
  else ⟨scores, sum, picked, steps⟩
termination_by size - j

/-- Second loop of `pick_literal` (walk.c). -/
def pickSecond (values : ByteArray) (src : U32Vec) (off size : Nat) (scores : FloatArray)
    (threshold : Float) (j k : Nat) (sum : Float) (picked : Lit) : Lit :=
  if h : j < size then
    let lit := src.get! (off + j)
    if values.get! lit.toNat == 0 then
      pickSecond values src off size scores threshold (j + 1) k sum picked
    else
      let sum := sum + scores.get! k
      if threshold < sum then lit
      else pickSecond values src off size scores threshold (j + 1) (k + 1) sum picked
  else picked
termination_by size - j

/-- Counters, unsatisfied stack and steps threaded through `make_clauses` and
  `break_clauses`. -/
structure FlipAcc where
  counts : Array UInt32
  poss : Array UInt32
  unsat : Array UInt32
  steps : UInt64

/-- Loop of `make_clauses` (walk.c) including `pop_unsat`. -/
def makeLoop (ws : WVec) (i : Nat) (counts poss unsat : Array UInt32) (steps : UInt64) :
    FlipAcc :=
  if h : i < ws.size then
    let ref := ws[i]
    let c := counts[ref.toNat]!
    let counts := counts.set! ref.toNat (c + 1)
    if c != 0 then makeLoop ws (i + 1) counts poss unsat (steps + 1)
    else
      let pos := poss[ref.toNat]!
      let other := unsat.back!
      let unsat := unsat.pop
      if other != ref then
        let poss := poss.set! other.toNat pos
        let unsat := unsat.set! pos.toNat other
        makeLoop ws (i + 1) counts poss unsat (steps + 2)
      else makeLoop ws (i + 1) counts poss unsat (steps + 1)
  else ⟨counts, poss, unsat, steps⟩
termination_by ws.size - i

/-- Loop of `break_clauses` (walk.c) including `push_unsat`. -/
def breakLoop (ws : WVec) (i : Nat) (counts poss unsat : Array UInt32) (steps : UInt64) :
    FlipAcc :=
  if h : i < ws.size then
    let ref := ws[i]
    let c := counts[ref.toNat]! - 1
    let counts := counts.set! ref.toNat c
    if c != 0 then breakLoop ws (i + 1) counts poss unsat (steps + 1)
    else
      let poss := poss.set! ref.toNat (UInt32.ofNat unsat.size)
      breakLoop ws (i + 1) counts poss (unsat.push ref) (steps + 1)
  else ⟨counts, poss, unsat, steps⟩
termination_by ws.size - i

/-- The literal-saving loop of `save_walker_trail` (walk.c). -/
def saveTrailValues (trail : Array UInt32) (best : Nat) (bestValues : ByteArray) : ByteArray :=
  Id.run do
  let mut bv := bestValues
  for i in [0:best] do
    let lit := trail[i]!
    bv := bv.set! (IDX lit).toNat (if NEGATED lit then VAL_FALSE else VAL_TRUE)
  return bv

/-- The shifting part of `save_walker_trail (..., keep = true)`. -/
def shiftTrail (trail : Array UInt32) (best : Nat) : Array UInt32 := Id.run do
  let mut t := trail
  let n := trail.size
  for p in [best:n] do
    t := t.set! (p - best) t[p]!
  return t.shrink (n - best)

/-- Trail part of the walker, as updated by `push_flipped` / `update_best`. -/
structure WalkTrail where
  trail : Array UInt32
  bestTrailPos : UInt32
  bestValues : ByteArray

/-- Port of `push_flipped` (walk.c). -/
@[noinline] def pushFlipped (vars : UInt32) (t : WalkTrail) (flipped : Lit) : WalkTrail :=
  match t with
  | ⟨trail, bestTrailPos, bestValues⟩ =>
  if bestTrailPos == INVALID_BEST_TRAIL_POS then ⟨trail, bestTrailPos, bestValues⟩
  else
    let sizeTrail := trail.size
    let limit := vars / 4 + 1
    if sizeTrail < limit.toNat then ⟨trail.push flipped, bestTrailPos, bestValues⟩
    else if bestTrailPos != 0 then
      let bestValues := saveTrailValues trail bestTrailPos.toNat bestValues
      let trail := shiftTrail trail bestTrailPos.toNat
      ⟨trail.push flipped, 0, bestValues⟩
    else ⟨trail.shrink 0, INVALID_BEST_TRAIL_POS, bestValues⟩

/-- Port of `save_all_values` (walk.c). -/
def saveAllValues (vars : UInt32) (values bestValues : ByteArray) : ByteArray := Id.run do
  let mut bv := bestValues
  for idx in [0:vars.toNat] do
    let v := values.get! (2 * idx)
    if v != 0 then bv := bv.set! idx v
  return bv

/-- Port of `update_best` (walk.c) without the minimum update. -/
@[noinline] def updateBest (vars : UInt32) (values : ByteArray) (t : WalkTrail) : WalkTrail :=
  match t with
  | ⟨trail, bestTrailPos, bestValues⟩ =>
  if bestTrailPos == INVALID_BEST_TRAIL_POS then
    ⟨trail, 0, saveAllValues vars values bestValues⟩
  else ⟨trail, UInt32.ofNat trail.size, bestValues⟩

/-- Port of `local_search_step` (walk.c) with `pick_literal` and `flip_literal`. -/
def walkStep (ctx : WalkCtx) (w : Walker) : Walker :=
  match w with
  | { values, counts, poss, unsat, trail, bestValues, scores, random, flipped, steps,
      bestTrailPos, current, minimum } =>
  -- INC (flipped): STATISTIC
  let flipped := flipped + 1
  -- pick_literal
  let pos := (flipped % current.toUInt64).toNat
  let flipped := flipped + 1
  let cref := unsat[pos]!
  let tag := ctx.refs.get! cref.toNat
  let binary := tag &&& WALK_BINARY_BIT != 0
  let ref := tag &&& ~~~WALK_BINARY_BIT
  let src := if binary then ctx.binaries else ctx.arena
  let off := if binary then 2 * ref.toNat else Arena.litPos ref 0
  let size := if binary then 2 else (ctx.arena.get! (Arena.base ref + 2)).toNat
  match pickScores ctx values counts src off size 0 0 scores fzero INVALID_LIT 0 with
  | ⟨scores, sum, picked, pickSteps⟩ =>
  let (rnd, random) := Generator.pickDouble random
  let threshold := sum * rnd
  let picked := pickSecond values src off size scores threshold 0 0 fzero picked
  -- flip_literal
  let notPicked := NOT picked
  let values := (values.set! picked.toNat VAL_TRUE).set! notPicked.toNat VAL_FALSE
  match makeLoop ctx.watches[picked.toNat]! 0 counts poss unsat 1 with
  | ⟨counts, poss, unsat, makeSteps⟩ =>
  match breakLoop ctx.watches[notPicked.toNat]! 0 counts poss unsat 1 with
  | ⟨counts, poss, unsat, breakSteps⟩ =>
  let steps := steps + pickSteps + makeSteps + breakSteps
  let current := UInt32.ofNat unsat.size
  match pushFlipped ctx.vars ⟨trail, bestTrailPos, bestValues⟩ picked with
  | t =>
  let better := current < minimum
  let minimum := if better then current else minimum
  match (if better then updateBest ctx.vars values t else t) with
  | ⟨trail, bestTrailPos, bestValues⟩ =>
  { values, counts, poss, unsat, trail, bestValues, scores, random, flipped, steps,
    bestTrailPos, current, minimum }

/-- The loop of `local_search_round` (walk.c). `TERMINATED (walk_terminated_1)` only
  reads `termination.flagged`, which cannot change inside the pure core (checked
  once by the caller). Every step adds at least two to `walk_steps` (both
  `make_clauses` and `break_clauses` start with `steps = 1`), so the test `st < w.steps`
  fails exactly when the 64-bit counter wraps around. Documented change: the round stops
  there. C keeps walking with the wrapped counter and need not terminate (for example with
  `limit = 2^64 − 1`, even increments never reach the limit), like the search loop at the
  `CONFLICTS` wrap. -/
def walkRound (ctx : WalkCtx) (limit : UInt64) (w : Walker) : Walker :=
  if _hl : w.steps < limit then
    if w.minimum != 0 then
      let st := w.steps
      let w' := walkStep ctx w
      if _h : st < w'.steps then walkRound ctx limit w' else w'
    else w
  else w
termination_by limit.toNat - w.steps.toNat
decreasing_by
  have h1 := UInt64.lt_iff_toNat_lt.mp _hl
  have h2 := UInt64.lt_iff_toNat_lt.mp _h
  dsimp only [st, w'] at h2
  omega

/-- The counters, references and watch lists built by `connect_binary_counters` and
  `connect_large_counters` (walk.c). -/
structure WConn where
  refs : U32Vec
  wss : Array WVec
  counts : Array UInt32
  poss : Array UInt32
  unsat : Array UInt32
  cref : Nat
  wsize : Float

/-- Port of `connect_binary_counters` (walk.c). -/
def connectBinaryCounters (irr : U32Vec) (values : ByteArray) (refs : U32Vec) (wss : Array WVec)
    (counts poss unsat : Array UInt32) : WConn := Id.run do
  let mut refs := refs
  let mut wss := wss
  let mut counts := counts
  let mut poss := poss
  let mut unsat := unsat
  let mut cref : Nat := 0
  for b in [0:irr.size / 2] do
    let first := irr.get! (2 * b)
    let second := irr.get! (2 * b + 1)
    let fv := values.get! first.toNat
    let sv := values.get! second.toNat
    if fv == 0 || sv == 0 then continue
    refs := refs.set! cref (WALK_BINARY_BIT ||| UInt32.ofNat b)
    let cw := largeWatch (UInt32.ofNat cref)
    wss := wss.modify first.toNat (·.push cw)
    wss := wss.modify second.toNat (·.push cw)
    let count := (vTrue fv).toUInt32 + (vTrue sv).toUInt32
    counts := counts.set! cref count
    if count == 0 then
      poss := poss.set! cref (UInt32.ofNat unsat.size)
      unsat := unsat.push (UInt32.ofNat cref)
    cref := cref + 1
  return { refs, wss, counts, poss, unsat, cref, wsize := (0 : Float) + 2.0 * (UInt64.ofNat cref).toFloat }

/-- Port of `connect_large_counters` (walk.c): satisfied irredundant clauses are marked as
  garbage. -/
def connectLargeCounters (values : ByteArray) (s : Solver) (refs : U32Vec) (wss : Array WVec)
    (counts poss unsat : Array UInt32) (cref : Nat) (wsize : Float) : Solver × WConn := Id.run do
  let mut s := s
  let mut refs := refs
  let mut wss := wss
  let mut counts := counts
  let mut poss := poss
  let mut unsat := unsat
  let mut cref := cref
  let mut wsize := wsize
  let lastIrr := s.lastIrredundant
  for c in s.arena.clauseRefsFrom 0 do
    if lastIrr != INVALID_REF && c > lastIrr then break
    if s.arena.garbage c then continue
    if s.arena.redundant c then continue
    let csize := (s.arena.size c).toNat
    let mut satisfied := false
    for i in [0:csize] do
      if vTrue (s.value (s.arena.lit c i)) then
        satisfied := true
        break
    if satisfied then
      s := s.markClauseAsGarbage c
      continue
    refs := refs.set! cref c
    let cw := largeWatch (UInt32.ofNat cref)
    let mut count : UInt32 := 0
    let mut sz : UInt32 := 0
    for i in [0:csize] do
      let lit := s.arena.lit c i
      let v := values.get! lit.toNat
      if v == 0 then continue
      wss := wss.modify lit.toNat (·.push cw)
      sz := sz + 1
      if vTrue v then count := count + 1
    counts := counts.set! cref count
    if count == 0 then
      poss := poss.set! cref (UInt32.ofNat unsat.size)
      unsat := unsat.push (UInt32.ofNat cref)
    cref := cref + 1
    wsize := wsize + sz.toFloat
  return (s, { refs, wss, counts, poss, unsat, cref, wsize })

open FloatFacts in
theorem connectBinaryCounters_wsize (irr : U32Vec) (values : ByteArray) (refs : U32Vec) (wss : Array WVec)
    (counts poss unsat : Array UInt32) :
    NonNeg (up (connectBinaryCounters irr values refs wss counts poss unsat).wsize) := by
  unfold connectBinaryCounters
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun _ => True) (P := fun r : WConn => NonNeg (up r.wsize)) trivial (fun st _ => ?_)
  show NonNeg (up ((0 : Float) + 2.0 * (UInt64.ofNat st.2.2.2.2.2).toFloat))
  rw [up_add]
  exact nonNeg_add (by rw [up_zero]; trivial) (by rw [up_mul, up_two]; exact nonNeg_mul' trivial (zeroPos_uint64 _).nonNeg)

open FloatFacts in
/-- The sum of the clause sizes in the walker stays nonnegative. -/
theorem connectLargeCounters_wsize (values : ByteArray) (s : Solver) (refs : U32Vec) (wss : Array WVec)
    (counts poss unsat : Array UInt32) (cref : Nat) (wsize : Float) (h : NonNeg (up wsize)) :
    NonNeg (up (connectLargeCounters values s refs wss counts poss unsat cref wsize).2.wsize) := by
  unfold connectLargeCounters
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun st : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 ×
    Nat × Float => NonNeg (up st.2.2.2.2.2.2.2))
    (P := fun r : Solver × WConn => NonNeg (up r.2.wsize)) ?_ (fun st h => by exact h)
  rw [← Array.forIn_toList]
  apply forIn_list_inv (fun st : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 ×
    Nat × Float => NonNeg (up st.2.2.2.2.2.2.2)) _ ?_ _ _ ?_
  rotate_left
  · exact h
  intro c st hst
  split
  · exact hst
  split
  · exact hst
  split
  · exact hst
  show (fun st' : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 × Nat × Float =>
    NonNeg (up st'.2.2.2.2.2.2.2)) (ForInStep.value (if _ = true then _ else _))
  split
  · exact hst
  · show (fun st' : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 × Nat × Float =>
      NonNeg (up st'.2.2.2.2.2.2.2)) (ForInStep.value (if _ = true then _ else _))
    split <;>
    · show NonNeg (up (st.2.2.2.2.2.2.2 + _))
      rw [up_add]; exact nonNeg_add hst (zeroPos_uint32 _).nonNeg

open FloatFacts in
theorem kissatAverage_nonNeg (a : Float) (n : UInt64) (h : NonNeg (up a)) :
    NonNeg (up (kissatAverage a n.toFloat)) := by
  unfold kissatAverage
  split
  · rename_i hn
    rw [up_div]
    exact nonNeg_div h (posFin_of_ne_zero (zeroPos_uint64 n) (by simp only [bne] at hn; revert hn; cases (n.toFloat == 0) <;> simp))
  · show NonNeg (.zero .positive); trivial

/-- `import_decision_phases` (walk.c): the initial walker values (per literal) and best values
  (per variable) from the decision phases of the active variables. -/
def importDecisionPhases (s : Solver) (vars : Nat) : ByteArray × ByteArray := Id.run do
  let mut values := ByteArray.mk (Array.replicate (2 * vars) 0)
  let mut bestValues := ByteArray.mk (Array.replicate vars 0)
  -- INC (walk_decisions): METRIC
  for i in [0:vars] do
    let idx := UInt32.ofNat i
    if !s.isActive idx then continue
    let v : Value := if s.decidePhase idx then VAL_TRUE else VAL_FALSE
    bestValues := bestValues.set! i v
    values := (values.set! (2 * i) v).set! (2 * i + 1) v.neg
  return (values, bestValues)

/-- `init_walker_limit` (walk.c): `SET_EFFORT_LIMIT (limit, walk, walk_steps)` (the sum wraps
  around as in C). -/
def walkLimit (s : Solver) : UInt64 :=
  let oldLimit := s.stats.walk_steps
  let ticks := s.stats.search_ticks
  let last := if s.probing then s.last.ticksProbe else s.last.ticksEliminate
  let reference := ticks - last
  let minEffort : UInt64 := (1e6 * (UInt64.ofNat s.options.mineffort).toFloat).toUInt64
  let reference := if reference < minEffort then minEffort else reference
  let effort := (UInt64.ofNat s.options.walkeffort).toFloat * 1e-3
  let delta : UInt64 := (effort * reference.toFloat).toUInt64
  oldLimit + delta

/-- `export_best_values` (walk.c): `memcpy (saved, best, VARS)`. -/
def exportBestValues (s : Solver) (vars : Nat) (bv : ByteArray) : Solver := Id.run do
  let mut saved := s.asg.phaseSaved
  let s := { s with asg := { s.asg with phaseSaved := .empty } }
  for i in [0:vars] do
    saved := saved.set! i (bv.get! i)
  return { s with asg := { s.asg with phaseSaved := saved } }

/-- `save_final_minimum` (walk.c; `INC (walk_improved)` is a STATISTIC). -/
def saveFinalMinimum (s : Solver) (vars : Nat) (initial : UInt32) (w : Walker) : Solver :=
  if w.minimum != initial then
    let bv :=
      if w.bestTrailPos == 0 || w.bestTrailPos == INVALID_BEST_TRAIL_POS then w.bestValues
      else saveTrailValues w.trail w.bestTrailPos.toNat w.bestValues
    s.exportBestValues vars bv
  else s

/-- The part of `walking_phase` (walk.c) after connecting the counters: the rest of
  `init_walker`, `init_walker_limit`, `local_search_round`, `save_final_minimum` and
  `release_walker`. -/
def walkSearch (s : Solver) (irr : U32Vec) (clauses random : UInt64) (vars : Nat)
    (values bestValues : ByteArray) (lc : WConn) (hw : FloatFacts.NonNeg (FloatFacts.up lc.wsize)) : Solver :=
  let initial := UInt32.ofNat lc.unsat.size
  let size := kissatAverage lc.wsize clauses.toFloat
  -- init_score_table
  let cb := if s.stats.walks &&& 1 != 0 then fitCbval size else 2.0
  let base := 1 / cb
  let (table, epsilon) := scoreTable base (FloatFacts.smallBase_inv (by
    show FloatFacts.AtLeastTwo (FloatFacts.up (if s.stats.walks &&& 1 != 0 then fitCbval size else 2.0))
    split
    · exact fitCbval_ge size (kissatAverage_nonNeg _ _ hw)
    · exact FloatFacts.atLeastTwo_two))
  let oldLimit := s.stats.walk_steps
  let limit := s.walkLimit
  let ctx : WalkCtx :=
    { watches := lc.wss, refs := lc.refs, binaries := irr, arena := s.arena.words, table := table,
      exponents := table.size, epsilon := epsilon, vars := s.vars }
  let w : Walker :=
    { values := values, counts := lc.counts, poss := lc.poss, unsat := lc.unsat, trail := #[],
      bestValues := bestValues, scores := FloatArray.mk #[], random := random, flipped := 0,
      steps := oldLimit, bestTrailPos := 0, current := initial, minimum := initial }
  -- local_search_round
  let w := if s.terminationFlagged then w else walkRound ctx limit w
  let s := { s with stats := s.stats.set Counters.idx_walk_steps w.steps }
  let s := s.saveFinalMinimum vars initial w
  -- release_walker; kissat_resume_sparse_mode (solver, false, &irredundant)
  { s with watches := ctx.watches }

/-- The part of `walking_phase` (walk.c) in dense mode: `init_walker`, `init_walker_limit`,
  `local_search_round`, `save_final_minimum` and `release_walker`. `irr` are the saved irredundant
  binary clauses. -/
def walkMid (irr : U32Vec) (s : Solver) : Solver :=
  let s := { s with watching := false }
  -- init_walker
  let clauses := s.binirrClauses
  let random : UInt64 := s.random ^^^ s.stats.walks
  let vars := s.vars.toNat
  let (values, bestValues) := importDecisionPhases s vars
  let n := clauses.toNat
  let bc := connectBinaryCounters irr values (U32Vec.replicate n 0) s.watches (Array.replicate n 0)
    (Array.replicate n 0) #[]
  let r := connectLargeCounters values { s with watches := #[] } bc.refs bc.wss bc.counts bc.poss
    bc.unsat bc.cref bc.wsize
  walkSearch r.1 irr clauses random vars values bestValues r.2
    (connectLargeCounters_wsize _ _ _ _ _ _ _ _ _ (connectBinaryCounters_wsize _ _ _ _ _ _ _))

/-- The certificate of `walking_phase` (erased): the one of resuming sparse mode after the walk. -/
abbrev WalkingPre (s : Solver) : Prop :=
  ResumePre (walkMid (INC! s walks).flushLargeWatchesIrredundant.1 (INC! s walks).flushLargeWatchesIrredundant.2)
    (INC! s walks).flushLargeWatchesIrredundant.1

/-- Port of `walking_phase` (walk.c) with the dense mode switch around `walkMid`. -/
def walkingPhase (s : Solver) (h : WalkingPre s) : Solver :=
  let s1 := INC! s walks
  -- kissat_enter_dense_mode (solver, &irredundant)
  let r := s1.flushLargeWatchesIrredundant
  -- kissat_resume_sparse_mode (solver, false, &irredundant)
  (walkMid r.1 r.2).resumeSparseMode r.1 (by exact h)

/-- Port of `kissat_walking` (walk.c). -/
def walking (s : Solver) : Bool :=
  let lastIrr := if s.lastIrredundant == INVALID_REF then UInt64.ofNat s.arena.sizeWards
    else s.lastIrredundant.toUInt64
  if lastIrr > MAX_WALK_REF then false
  else s.binirrClauses ≤ MAX_WALK_REF

/-- Port of `kissat_walk` (walk.c). The erased certificate `hP` is the one of `walking_phase` on the
  state after the optional warm-up. -/
def walk {K W : Solver → Prop} (hk : WarmHooks K W) (s : Solver) (hs : s.stable = true) (hW : W s)
    (hP : WalkingPre (if s.options.warmup != 0 then s.warmup hk hs hW else s)) : Solver :=
  if !s.walking then s else
  let s' := if s.options.warmup != 0 then s.warmup hk hs hW else s
  s'.walkingPhase hP

end Solver
end LeanKissat
