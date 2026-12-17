import LeanKissat.Search.Walk
import LeanKissat.Search.Reorder
import LeanKissat.Util.Sort

/-!
Vivification (`vivify.c`): the clauses of the tiers of redundant clauses and the irredundant
clauses are vivified by assuming the negations of their literals and propagating, which may
shrink them (learning a shorter clause), show them subsumed, implied or asymmetric tautologies
(and remove them), or strengthen them by instantiation.

Counters of kind `METRIC` and `STATISTIC` are not kept (as everywhere in the port); only the
`COUNTER`s are. The assertions of C that the code relies on are proved (the certificates in the
hooks, erased at run time).
-/
namespace LeanKissat
namespace Solver

/-! ### Limits and delays (`kimits.c`) -/

/-- `SET_EFFORT_LIMIT (LIMIT, NAME, START)` (kimits.h) for the counter value `start` (the sum
  wraps around as in C). -/
def effortLimit (s : Solver) (start : UInt64) (effortOpt : Nat) : UInt64 :=
  let ticks := s.stats.search_ticks
  let last := if s.probing then s.last.ticksProbe else s.last.ticksEliminate
  let reference := ticks - last
  let minEffort : UInt64 := (1e6 * (UInt64.ofNat s.options.mineffort).toFloat).toUInt64
  let reference := if reference < minEffort then minEffort else reference
  let effort := (UInt64.ofNat effortOpt).toFloat * 1e-3
  let delta : UInt64 := (effort * reference.toFloat).toUInt64
  start + delta


/-- `kissat_bump_delay` (kimits.c). -/
def bumpDelay (d : Delay) : Delay :=
  let current := d.current + (if d.current < UINT_MAX then 1 else 0)
  { count := current, current := current }

/-- `kissat_reduce_delay` (kimits.c). -/
def reduceDelay (d : Delay) : Delay :=
  if d.current == 0 then d
  else
    let current := d.current / 2
    { count := current, current := current }

/-! ### `kissat_flush_large_watches` (watch.c) -/

/-- The loop `while (p != end)` of `kissat_flush_large_watches` (watch.c) over one watch list from
  position `p`; the kept watches are collected in `out`. -/
def flvLoop (lit : Lit) (ws : WVec) (p : Nat) (out : Array UInt32) (s : Solver) (marks : ByteArray) :
    Array UInt32 × Solver × ByteArray :=
  if _h : p < ws.size then
    let w := ws.get! p
    if !watchIsBinary w then flvLoop lit ws (p + 2) out s marks
    else
      let other := watchLit w
      if marks.get! other.toNat != 0 then
        flvLoop lit ws (p + 1) out (if lit < other then s.deleteBinary lit other else s) marks
      else flvLoop lit ws (p + 1) (out.push w) s (marks.set! other.toNat 1)
  else (out, s, marks)
termination_by ws.size - p

/-- The watch list of `lit` in `kissat_flush_large_watches` (watch.c): large watches are dropped,
  duplicated binary watches are removed (the clause is deleted once, from its smaller literal),
  and the marks of the kept binary watches are reset. -/
def flushLargeWatchList (lit : Lit) (ws : WVec) (s : Solver) (marks : ByteArray) :
    WVec × Solver × ByteArray := Id.run do
  let (out, s, marks) := flvLoop lit ws 0 #[] s marks
  let mut marks := marks
  for w in out do
    marks := marks.set! (watchLit w).toNat 0
  return (⟨out⟩, s, marks)

/-- Port of `kissat_flush_large_watches` (watch.c). -/
def flushLargeWatches (s : Solver) : Solver := Id.run do
  let mut wss := s.watches
  let mut marks := s.marks
  let mut s := { s with watches := #[], marks := .empty }
  for l in [0:2 * s.vars.toNat] do
    let ws := wss[l]!
    wss := wss.set! l WVec.empty
    let (ws, s', m) := flushLargeWatchList (UInt32.ofNat l) ws s marks
    s := s'
    marks := m
    wss := wss.set! l ws
  return { s with watches := wss, marks := marks }

/-! ### Counting and sorting -/

/-- `count_literal` (vivify.c). -/
@[inline] def countLiteral (counts : Array UInt32) (lit : Lit) : Array UInt32 :=
  counts.modify lit.toNat (fun c => c + (if c < 0x7FFFFFFF then 1 else 0))

/-- `count_clause` (vivify.c). -/
def countClause (counts : Array UInt32) (a : Arena) (c : Ref) : Array UInt32 :=
  (List.range (a.size c).toNat).foldl (fun counts i => countLiteral counts (a.lit c i)) counts

/-- `more_occurrences` (vivify.c), with the same unsigned arithmetic. -/
@[inline] def moreOccurrences (counts : Array UInt32) (a b : UInt32) : Bool :=
  let s := counts[a.toNat]!
  let t := counts[b.toNat]!
  (((t - s) ||| ((b - a) &&& ~~~(s - t))) >>> 31) != 0

theorem moreOccurrences_irrefl (counts : Array UInt32) : Sorting.Irrefl (moreOccurrences counts) := by
  intro a; simp [moreOccurrences]

/-- The counts are below `2^31`: `count_literal` (vivify.c) saturates at `INT_MAX`. -/
def CountsLt (counts : Array UInt32) : Prop := ∀ i (h : i < counts.size), counts[i].toNat < 2 ^ 31

theorem CountsLt.get! {counts : Array UInt32} (h : CountsLt counts) (i : Nat) : (counts[i]!).toNat < 2 ^ 31 := by
  by_cases hi : i < counts.size
  · rw [getElem!_pos counts i hi]; exact h i hi
  · rw [getElem!_neg counts i hi]; decide

theorem countsLt_replicate (n : Nat) : CountsLt (Array.replicate n 0) := by
  intro i h; simp

/-- Bit 31 of `x` (C: `x >> 31` for an `unsigned x`). -/
private theorem shiftRight31_ne (x : UInt32) : ((x >>> 31) != 0) = x.toNat.testBit 31 := by
  have hx : x.toNat < 2 ^ 32 := x.toNat_lt_size
  have e : (x >>> 31).toNat = x.toNat / 2 ^ 31 := by
    rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  rw [Nat.testBit_eq_decide_div_mod_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
  rw [← UInt32.toNat_inj, e, UInt32.toNat_zero]
  omega

private theorem testBit31_or (x y : UInt32) : (x ||| y).toNat.testBit 31 = (x.toNat.testBit 31 || y.toNat.testBit 31) := by
  rw [UInt32.toNat_or, Nat.testBit_or]

private theorem testBit31_and (x y : UInt32) : (x &&& y).toNat.testBit 31 = (x.toNat.testBit 31 && y.toNat.testBit 31) := by
  rw [UInt32.toNat_and, Nat.testBit_and]

private theorem testBit31_not (x : UInt32) : (~~~x).toNat.testBit 31 = !x.toNat.testBit 31 := by
  have hx : x.toNat < 2 ^ 32 := x.toNat_lt_size
  rw [UInt32.toNat_not, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, UInt32.size]
  omega

/-- The difference of two numbers below `2^31` is negative (bit 31) iff the first is smaller. -/
private theorem testBit31_sub {x y : UInt32} (hx : x.toNat < 2 ^ 31) (hy : y.toNat < 2 ^ 31) :
    (x - y).toNat.testBit 31 = Decidable.decide (x.toNat < y.toNat) := by
  rw [UInt32.toNat_sub, Nat.testBit_eq_decide_div_mod_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- `more_occurrences` is asymmetric on literals below `2^31` if the counts are below `2^31`: then
  it compares the counts and, if they are equal, the literals (descending). -/
theorem moreOccurrences_asymm {counts : Array UInt32} (hc : CountsLt counts) :
    Sorting.AsymmOn (moreOccurrences counts) (fun x : UInt32 => x.toNat < 2 ^ 31) := by
  intro a b ha hb
  have hs := hc.get! a.toNat
  have ht := hc.get! b.toNat
  simp only [moreOccurrences, shiftRight31_ne, testBit31_or, testBit31_and, testBit31_not,
    testBit31_sub ha hb, testBit31_sub hb ha, testBit31_sub hs ht, testBit31_sub ht hs]
  by_cases h1 : (counts[b.toNat]!).toNat < (counts[a.toNat]!).toNat <;>
    by_cases h2 : (counts[a.toNat]!).toNat < (counts[b.toNat]!).toNat <;>
    by_cases h3 : b.toNat < a.toNat <;> by_cases h4 : a.toNat < b.toNat <;>
    simp [h1, h2, h3, h4] <;> omega

/-- `vivify_sort_stack_by_counts` (vivify.c) for the literals `lits` below `2^31` (`h`). -/
@[inline] def vivifySortStackByCounts (counts : Array UInt32) (hc : CountsLt counts) (lits : Array Lit)
    (h : ∀ x ∈ lits, x.toNat < 2 ^ 31) : Array Lit :=
  Sorting.sortArrayOn (moreOccurrences counts) (moreOccurrences_irrefl counts) (moreOccurrences_asymm hc) lits h

/-- The certificate of sorting the literals of `c` by counts (erased): the counts are below `2^31`,
  and the literals of `c` are in the arena and below `2^31`. -/
def SortClausePre (a : Arena) (counts : Array UInt32) (c : Ref) : Prop :=
  CountsLt counts ∧ Arena.litPos c 0 + (a.size c).toNat ≤ a.words.size ∧
    Sorting.AllOn (fun x : UInt32 => x.toNat < 2 ^ 31) a.words (Arena.litPos c 0) (Arena.litPos c 0 + (a.size c).toNat)

/-- `vivify_sort_clause_by_counts` (vivify.c): the literals of `c` in the arena. -/
def sortClauseByCounts (a : Arena) (counts : Array UInt32) (c : Ref) (h : SortClausePre a counts c) : Arena :=
  let lo := Arena.litPos c 0
  { words := Sorting.sortU32Range (moreOccurrences counts) (moreOccurrences_irrefl counts) (moreOccurrences_asymm h.1)
      a.words lo (lo + (a.size c).toNat) h.2 }

/-- The certificate of sorting the literals of the clauses `L` by counts one after the other from
  the arena `a` (erased). -/
def SortFoldPre (counts : Array UInt32) : Arena → List Ref → Prop
  | _, [] => True
  | a, c :: cs => SortClausePre a counts c ∧
    ∀ h : SortClausePre a counts c, SortFoldPre counts (sortClauseByCounts a counts c h) cs

/-- The loop of `sort_scheduled_candidate_literals` (vivify.c) from the candidate `i` of `sch`. -/
def sortScheduledCandidateLiterals (counts : Array UInt32) (sch : Array Ref) (a : Arena) (i : Nat)
    (h : SortFoldPre counts a (sch.toList.drop i)) : Arena :=
  if hi : i < sch.size then
    have h' : SortClausePre a counts sch[i] ∧ ∀ h : SortClausePre a counts sch[i],
        SortFoldPre counts (sortClauseByCounts a counts sch[i] h) (sch.toList.drop (i + 1)) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi), Array.getElem_toList] at h; exact h
    sortScheduledCandidateLiterals counts sch (sortClauseByCounts a counts sch[i] h'.1) (i + 1) (h'.2 h'.1)
  else a
termination_by sch.size - i

/-- The loop of `worse_candidate` (vivify.c) over the literals of both clauses from position `i`;
  `x` and `y` are the last compared literals. -/
def worseCandidateLoop (a : Arena) (counts : Array UInt32) (r s : Ref) (i : Nat) (x y : Lit) : Bool :=
  if i < (a.size r).toNat ∧ i < (a.size s).toNat then
    let x := a.lit r i
    let y := a.lit s i
    let u := counts[x.toNat]!
    let v := counts[y.toNat]!
    if u < v then true
    else if u > v then false
    else worseCandidateLoop a counts r s (i + 1) x y
  else if i < (a.size r).toNat then true
  else if i < (a.size s).toNat then false
  else if x < y then true
  else if x > y then false
  else r < s
termination_by (a.size r).toNat - i

/-- `worse_candidate` (vivify.c). -/
def worseCandidate (a : Arena) (counts : Array UInt32) (r s : Ref) : Bool :=
  if !a.vivify r && a.vivify s then true
  else if a.vivify r && !a.vivify s then false
  else worseCandidateLoop a counts r s 0 INVALID_LIT INVALID_LIT

theorem worseCandidateLoop_asymm (a : Arena) (counts : Array UInt32) (r s : Ref) :
    ∀ n i (x y : Lit), (a.size r).toNat - i = n → worseCandidateLoop a counts r s i x y = true →
      worseCandidateLoop a counts s r i y x = false := by
  intro n
  induction n with
  | zero =>
    intro i x y h hxy
    have h1 : ¬ i < (a.size r).toNat := by omega
    rw [worseCandidateLoop] at hxy; rw [worseCandidateLoop]
    by_cases h2 : i < (a.size s).toNat
    · simp [h1, h2] at hxy
    · simp only [h1, h2, and_false, ↓reduceIte, gt_iff_lt] at hxy ⊢
      by_cases h3 : x < y
      · simp [h3, UInt32.lt_asymm h3]
      · by_cases h4 : y < x
        · simp [h3, h4] at hxy
        · simp only [h3, h4, ↓reduceIte, decide_eq_true_eq] at hxy ⊢
          simp [UInt32.lt_asymm hxy]
  | succ n ih =>
    intro i x y h hxy
    have h1 : i < (a.size r).toNat := by omega
    rw [worseCandidateLoop] at hxy; rw [worseCandidateLoop]
    by_cases h2 : i < (a.size s).toNat
    · simp only [h1, h2, and_self, ↓reduceIte, gt_iff_lt] at hxy ⊢
      by_cases h3 : counts[(a.lit r i).toNat]! < counts[(a.lit s i).toNat]!
      · simp [h3, UInt32.lt_asymm h3]
      · by_cases h4 : counts[(a.lit s i).toNat]! < counts[(a.lit r i).toNat]!
        · simp [h3, h4] at hxy
        · simp only [h3, h4, ↓reduceIte] at hxy ⊢
          exact ih (i + 1) _ _ (by omega) hxy
    · simp [h1, h2]

theorem worseCandidate_asymm (a : Arena) (counts : Array UInt32) :
    Sorting.Asymm (worseCandidate a counts) := by
  intro r s
  unfold worseCandidate
  cases a.vivify r <;> cases a.vivify s <;> simp <;>
    exact worseCandidateLoop_asymm a counts r s _ 0 _ _ rfl

/-- `struct countref` (vivify.c) with `COUNTREF_COUNTS = 1`. -/
structure Countref where
  vivify : Bool
  size : UInt32
  count : UInt32
  ref : Ref
  deriving Inhabited

/-- `init_countref` (vivify.c): the count is the largest count of a literal of `c`. -/
def initCountref (a : Arena) (counts : Array UInt32) (c : Ref) : Countref :=
  let best := (List.range (a.size c).toNat).foldl (fun best i =>
    let cnt := counts[(a.lit c i).toNat]!
    if cnt ≤ best then best else cnt) 0
  ⟨a.vivify c, a.size c, best, c⟩

/-! ### The vivifier -/

/-- `struct vivifier` (vivify.c). -/
structure Vivifier where
  counts : Array UInt32
  schedule : Array Ref := #[]
  sorted : Array Lit := #[]
  tried : Nat := 0
  vivified : Nat := 0
  tier : Nat := 0

/-- `vivify_tier1_limit` (vivify.c). -/
@[inline] def vivifyTier1Limit (s : Solver) : UInt32 :=
  if s.options.vivifyfocusedtiers != 0 then s.tier1[0]! else s.tier1Limit

/-- `vivify_tier2_limit` (vivify.c). -/
@[inline] def vivifyTier2Limit (s : Solver) : UInt32 :=
  if s.options.vivifyfocusedtiers != 0 then s.tier2[0]! else s.tier2Limit

/-- `simplify_vivification_candidate` (vivify.c) at the root: a satisfied candidate is removed, one
  with exactly two unassigned literals is replaced by a binary clause, and the root-falsified
  literals of the others are removed. Returns whether the candidate is gone. The temporary use of
  `solver->clause` is not observable and omitted. -/
def simplifyVivificationCandidate (s : Solver) (c : Ref) : Bool × Solver :=
  let lits := s.arena.lits c
  if lits.any (fun l => vPos (s.value l)) then (true, s.markClauseAsGarbage c)
  else
    let kept := lits.filter (fun l => s.value l == 0)
    let oldSize := lits.size
    if kept.size == oldSize then (false, s)
    else if kept.size == 2 then
      (true, (s.newBinaryClause kept[0]! kept[1]!).markClauseAsGarbage c)
    -- C asserts that at least three literals remain: a live clause at the root is satisfied or has
    -- two non-false literals (`NW.nonFalse`, from the root part of the watch invariant)
    else
      let newSize := kept.size
      let a := (List.range newSize).foldl (fun a i => a.setLit c i kept[i]!) s.arena
      let a := a.setSize c (UInt32.ofNat newSize)
      let a := a.setSearched c 2
      let s := { s with arena := a }
      let s := if s.arena.redundant c && s.arena.glue c ≥ UInt32.ofNat newSize then
        s.promoteClause c (UInt32.ofNat newSize - 1) else s
      let s := if !s.arena.shrunken c then
        { s with arena := (s.arena.setShrunken c true).setLit c (oldSize - 1) INVALID_LIT } else s
      (false, s)

/-- `schedule_vivification_candidates` (vivify.c). -/
def scheduleVivificationCandidates (s : Solver) (v : Vivifier) : Solver × Vivifier := Id.run do
  let tier := v.tier
  let tier1 := s.vivifyTier1Limit
  let tier2 := max tier1 s.vivifyTier2Limit
  let (lower, upper) : UInt32 × UInt32 :=
    if tier == 1 then (0, tier1)
    else if tier == 2 then (if tier1 < tier2 then tier1 + 1 else 0, tier2)
    else if tier == 3 then (tier2 + 1, UINT_MAX)
    else (0, UINT_MAX)
  let mut s := s
  let mut counts := v.counts
  let mut schedule : Array Ref := #[]
  let mut prioritized := 0
  for prioritize in [0:2] do
    -- the clauses do not move during scheduling (shrunken clauses keep their extent)
    for c in s.arena.clauseRefsFrom 0 do
      if s.arena.garbage c then continue
      if prioritize == 1 then counts := countClause counts s.arena c
      if tier != 0 then
        if !s.arena.redundant c then continue
        if s.arena.glue c < lower then continue
        if s.arena.glue c > upper then continue
      else if s.arena.redundant c then continue
      if s.arena.vivify c != (prioritize == 1) then continue
      let (gone, s') := s.simplifyVivificationCandidate c
      s := s'
      if gone then continue
      if prioritize == 1 then prioritized := prioritized + 1
      schedule := schedule.push c
  if prioritized == 0 then
    for c in schedule do
      s := { s with arena := s.arena.setVivify c true }
  return (s, { v with counts := counts, schedule := schedule, tried := 0, vivified := 0 })

/-- `sort_vivification_candidates` (vivify.c); the literals of the candidates can be sorted (`h`). -/
def sortVivificationCandidates (s : Solver) (v : Vivifier) (h : SortFoldPre v.counts s.arena v.schedule.toList) :
    Solver × Vivifier :=
  if v.tier != 0 then
    let a := sortScheduledCandidateLiterals v.counts v.schedule s.arena 0 (by simpa using h)
    let sched := Sorting.sortArray (worseCandidate a v.counts) (worseCandidate_asymm a v.counts) v.schedule
    ({ s with arena := a }, { v with schedule := sched })
  else
    let crs := v.schedule.map (initCountref s.arena v.counts)
    let crs := Radix.radixSortArray32 (fun cr => ~~~cr.size) crs
    let crs := Radix.radixSortArray32 (fun cr => cr.count) crs
    let crs := Radix.radixSortArray32 (fun cr => if cr.vivify then 1 else 0) crs
    (s, { v with schedule := crs.map (·.ref) })

/-! ### `vivify_deduce` (vivify.c) -/

/-- The literals of a conflict or candidate clause. -/
def crefLits (s : Solver) : CRef → Array Lit
  | .binConflict => #[s.conflictLit0, s.conflictLit1]
  | .large r => s.arena.lits r

/-- Whether a conflict or candidate clause is redundant (the binary conflict is not). -/
def crefRedundant (s : Solver) : CRef → Bool
  | .binConflict => false
  | .large r => s.arena.redundant r

/-- Mark `lit` analyzed and push it on `solver->analyzed` (vivification pushes literals). -/
@[inline] def vivifyAnalyze (s : Solver) (lit : Lit) : Solver :=
  { (s.setABit (IDX lit) ABits.analyzed true) with analyzed := s.analyzed.push lit }

/-- The literals of a large reason in the analysis loop of `vivify_deduce` from position `i`: the
  unanalyzed literals other than `lit` above the root are analyzed; returns whether the reason
  subsumes the candidate (all its literals are marked). -/
def vivifyDeduceReason (lit : Lit) (lits : Array Lit) (i : Nat) (subsumes : Bool) (s : Solver) :
    Solver × Bool :=
  if h : i < lits.size then
    let other := lits[i]
    let subsumes := subsumes && vPos (s.mark other)
    if other == lit then vivifyDeduceReason lit lits (i + 1) subsumes s
    else if s.level' other == 0 then vivifyDeduceReason lit lits (i + 1) subsumes s
    else if s.isAnalyzed (IDX other) then vivifyDeduceReason lit lits (i + 1) subsumes s
    else vivifyDeduceReason lit lits (i + 1) subsumes (s.vivifyAnalyze other)
  else (s, subsumes)
termination_by lits.size - i

/-- `vivifyDeduceReason` keeps the number of variables. -/
theorem vivifyDeduceReason_vars (lit : Lit) (lits : Array Lit) (i : Nat) (subsumes : Bool) (s : Solver) :
    (vivifyDeduceReason lit lits i subsumes s).1.vars = s.vars := by
  fun_induction vivifyDeduceReason lit lits i subsumes s <;> first | rfl | (rename_i ih; exact ih)

open Std.Do in
set_option linter.deprecated.syntax false in
/-- `kissat_recompute_and_promote` keeps the number of variables. -/
theorem recomputeAndPromote_vars (s : Solver) (r : Ref) : (s.recomputeAndPromote r).vars = s.vars := by
  have h : (s.recomputeGlue r (s.arena.glue r)).2.vars = s.vars := by
    generalize hR : s.recomputeGlue r (s.arena.glue r) = R
    apply Id.of_wp_run_eq hR
    mvcgen invariants
    · ⇓⟨_, st⟩ => ⌜st.1.vars = s.vars⌝
    · ⇓⟨_, st⟩ => ⌜st.vars = s.vars⌝
  unfold recomputeAndPromote
  dsimp only
  split
  · unfold promoteClause; split <;> exact h
  · exact h

/-- A large reason `reason` of `lit` in the analysis loop of `vivify_deduce`: the unanalyzed literals
  of the reason are analyzed and a redundant reason is promoted. Returns whether the reason
  subsumes the candidate. -/
def vivifyDeduceLarge (s : Solver) (lit : Lit) (reason : Ref) : Solver × Bool :=
  let r := vivifyDeduceReason lit (s.arena.lits reason) 0 true s
  (if s.arena.redundant reason then r.1.recomputeAndPromote reason else r.1, r.2)

theorem vivifyDeduceLarge_vars (s : Solver) (lit : Lit) (reason : Ref) :
    (s.vivifyDeduceLarge lit reason).1.vars = s.vars := by
  unfold vivifyDeduceLarge
  dsimp only
  split
  · rw [recomputeAndPromote_vars, vivifyDeduceReason_vars]
  · rw [vivifyDeduceReason_vars]

/-! The analysis loop of `vivify_deduce` has no bound: it ends because every iteration
  consumes an analyzed literal and a variable is analyzed at most once, so at most `vars` literals
  are analyzed. It takes the certificate `VDOK` (erased at runtime) that this bound holds on the
  states the loop visits, and recurses on `vars − i`. -/

/-- The states of the analysis loop of `vivify_deduce`: `VDReach i s j t` when the loop at `(i, s)`
  gets to `(j, t)` (one constructor per recursive call). -/
inductive VDReach : Nat → Solver → Nat → Solver → Prop
  | here (i : Nat) (s : Solver) : VDReach i s i s
  | dec {i : Nat} {s : Solver} {j : Nat} {t : Solver} (hi : i < s.analyzed.size)
      (hd : (s.reasonIdx (IDX (NOT (s.analyzed.get! i))) == DECISION_REASON) = true) :
      VDReach (i + 1) { s with clause := s.clause.push (s.analyzed.get! i) } j t → VDReach i s j t
  | binSkip {i : Nat} {s : Solver} {j : Nat} {t : Solver} (hi : i < s.analyzed.size)
      (hd : (s.reasonIdx (IDX (NOT (s.analyzed.get! i))) == DECISION_REASON) = false)
      (hb : s.isBinaryReason (IDX (NOT (s.analyzed.get! i))) = true)
      (ha : s.isAnalyzed (IDX (s.reasonIdx (IDX (NOT (s.analyzed.get! i))))) = true) :
      VDReach (i + 1) s j t → VDReach i s j t
  | binAna {i : Nat} {s : Solver} {j : Nat} {t : Solver} (hi : i < s.analyzed.size)
      (hd : (s.reasonIdx (IDX (NOT (s.analyzed.get! i))) == DECISION_REASON) = false)
      (hb : s.isBinaryReason (IDX (NOT (s.analyzed.get! i))) = true)
      (ha : s.isAnalyzed (IDX (s.reasonIdx (IDX (NOT (s.analyzed.get! i))))) = false) :
      VDReach (i + 1) (s.vivifyAnalyze (s.reasonIdx (IDX (NOT (s.analyzed.get! i))))) j t → VDReach i s j t
  | large {i : Nat} {s : Solver} {j : Nat} {t : Solver} (hi : i < s.analyzed.size)
      (hd : (s.reasonIdx (IDX (NOT (s.analyzed.get! i))) == DECISION_REASON) = false)
      (hb : s.isBinaryReason (IDX (NOT (s.analyzed.get! i))) = false) :
      VDReach (i + 1)
        (s.vivifyDeduceLarge (NOT (s.analyzed.get! i)) (s.reasonIdx (IDX (NOT (s.analyzed.get! i))))).1 j t →
      VDReach i s j t

/-- The certificate of the analysis loop of `vivify_deduce` (erased; proved in `Proofs`): on every
  state the loop reaches, at most `vars` literals are analyzed. -/
def VDOK (i : Nat) (s : Solver) : Prop := ∀ j t, VDReach i s j t → t.analyzed.size ≤ t.vars.toNat

theorem VDOK.cap {i : Nat} {s : Solver} (h : VDOK i s) : s.analyzed.size ≤ s.vars.toNat := h i s (.here i s)

/-- The measure of the analysis loop decreases when a step keeps the number of variables. -/
theorem VDOK.lt {i : Nat} {s t : Solver} (h : VDOK i s) (hi : i < s.analyzed.size) (ht : t.vars = s.vars) :
    t.vars.toNat - (i + 1) < s.vars.toNat - i := by
  have := h.cap
  rw [ht]
  omega

/-- The analysis loop of `vivify_deduce` over `solver->analyzed` from position `i`. Returns the
  subsuming clause, if any, and whether a redundant reason was used. -/
def vivifyDeduceLoop (cand : Ref) (redundant : Bool) (i : Nat) (s : Solver) (h : VDOK i s) :
    Solver × Option CRef × Bool :=
  if hi : i < s.analyzed.size then
    let notLit := s.analyzed.get! i
    let lit := NOT notLit
    let idx := IDX lit
    let reason := s.reasonIdx idx
    if hd : reason == DECISION_REASON then
      vivifyDeduceLoop cand redundant (i + 1) { s with clause := s.clause.push notLit }
        (fun j t r => h j t (.dec hi hd r))
    else if hb : s.isBinaryReason idx then
      let other := reason
      if vPos (s.mark lit) && vPos (s.mark other) then
        ({ s with conflictLit0 := lit, conflictLit1 := other }, some .binConflict, false)
      else if ha : s.isAnalyzed (IDX other) then
        vivifyDeduceLoop cand redundant (i + 1) s
          (fun j t r => h j t (.binSkip hi (Bool.eq_false_iff.mpr hd) hb ha r))
      else
        vivifyDeduceLoop cand redundant (i + 1) (s.vivifyAnalyze other)
          (fun j t r => h j t (.binAna hi (Bool.eq_false_iff.mpr hd) hb (Bool.eq_false_iff.mpr ha) r))
    else
      -- C asserts that the candidate is not a reason: no assignment above the root has the
      -- candidate as reason (`NRc`)
      let redundant := redundant || s.arena.redundant reason
      let r := s.vivifyDeduceLarge lit reason
      if r.2 then (r.1, some (.large reason), false)
      else
        vivifyDeduceLoop cand redundant (i + 1) r.1
          (fun j t r' => h j t (.large hi (Bool.eq_false_iff.mpr hd) (Bool.eq_false_iff.mpr hb) r'))
  else (s, none, redundant)
termination_by s.vars.toNat - i
decreasing_by
  all_goals first
    | exact VDOK.lt h hi rfl
    | exact VDOK.lt h hi (vivifyDeduceLarge_vars _ _ _)

/-- Induction along the analysis loop of `vivify_deduce`: a property of the states kept by its steps
  holds at its end. -/
theorem vivifyDeduceLoop_induct (P : Solver → Prop)
    (hclause : ∀ (s : Solver) (l : Lit), P s → P { s with clause := s.clause.push l })
    (hana : ∀ (s : Solver) (l : Lit), P s → P (s.vivifyAnalyze l))
    (hbin : ∀ (s : Solver) (a b : Lit), P s → P { s with conflictLit0 := a, conflictLit1 := b })
    (hlarge : ∀ (s : Solver) (l : Lit) (r : Ref), P s → P (s.vivifyDeduceLarge l r).1)
    (cand : Ref) (red : Bool) (i : Nat) (s : Solver) (h : VDOK i s) (hs : P s) :
    P (vivifyDeduceLoop cand red i s h).1 := by
  rw [vivifyDeduceLoop]
  split
  · dsimp only
    split
    · exact vivifyDeduceLoop_induct P hclause hana hbin hlarge cand _ _ _ _ (hclause _ _ hs)
    split
    · split
      · exact hbin _ _ _ hs
      split
      · exact vivifyDeduceLoop_induct P hclause hana hbin hlarge cand _ _ _ _ hs
      · exact vivifyDeduceLoop_induct P hclause hana hbin hlarge cand _ _ _ _ (hana _ _ hs)
    split
    · exact hlarge _ _ _ hs
    · exact vivifyDeduceLoop_induct P hclause hana hbin hlarge cand _ _ _ _ (hlarge _ _ _ hs)
  · exact hs
termination_by s.vars.toNat - i
decreasing_by
  all_goals first
    | exact VDOK.lt h (by assumption) rfl
    | exact VDOK.lt h (by assumption) (vivifyDeduceLarge_vars _ _ _)

/-- The literals of the conflict or candidate clause at the start of `vivify_deduce` from position
  `i`: the literals not false at the root are analyzed; returns whether all of them are marked. -/
def vivifyDeduceStart (lits : Array Lit) (i : Nat) (subsumes : Bool) (s : Solver) : Solver × Bool :=
  if h : i < lits.size then
    let other := lits[i]
    if vNeg (s.fixedValue other) then vivifyDeduceStart lits (i + 1) subsumes s
    else
      let s := s.vivifyAnalyze other
      vivifyDeduceStart lits (i + 1) (subsumes && vPos (s.mark other)) s
  else (s, subsumes)
termination_by lits.size - i

/-- The promotion of a redundant conflict at the start of `vivify_deduce` (C: `reason != candidate &&
  reason->redundant`; the binary conflict is irredundant). -/
def vivifyDeducePromote (s : Solver) (conflict : Option CRef) (reason : CRef) : Solver :=
  match reason with
  | .large r => if conflict.isSome && s.arena.redundant r then s.recomputeAndPromote r else s
  | .binConflict => s

/-- The certificate of `vivify_deduce` (erased; proved in `Proofs`): the certificate of its analysis
  loop at the start, from the implied literal or from the conflict or candidate clause. -/
def VDPre (s : Solver) (cand : Ref) (conflict : Option CRef) (implied : Lit) : Prop :=
  ((implied != INVALID_LIT) = true → VDOK 0
    { s.vivifyAnalyze (NOT implied) with clause := (s.vivifyAnalyze (NOT implied)).clause.push implied }) ∧
  ((implied != INVALID_LIT) = false → VDOK 0
    ((vivifyDeduceStart (s.crefLits (conflict.getD (.large cand))) 0 true s).1.vivifyDeducePromote conflict
      (conflict.getD (.large cand))))

/-- Port of `vivify_deduce` (vivify.c). Returns the subsuming clause, if any, and whether the
  derivation used a redundant clause; the deduced clause is in `solver->clause`. -/
def vivifyDeduce (s : Solver) (cand : Ref) (conflict : Option CRef) (implied : Lit)
    (h : VDPre s cand conflict implied) : Solver × Option CRef × Bool :=
  -- C asserts that `solver->clause` and `solver->analyzed` are empty (proved: `VC.clauseEmpty`,
  -- `VC.anaEmpty`, used by `vivifyDeduce_spec`)
  if hi : implied != INVALID_LIT then
    let notImplied := NOT implied
    let s := s.vivifyAnalyze notImplied
    let s := { s with clause := s.clause.push implied }
    vivifyDeduceLoop cand false 0 s (h.1 hi)
  else
    let reason := conflict.getD (.large cand)
    let redundant := s.crefRedundant reason
    let r := vivifyDeduceStart (s.crefLits reason) 0 true s
    let subsumes := conflict.isSome && r.2
    let s := r.1.vivifyDeducePromote conflict reason
    if subsumes then (s, some reason, false)
    else vivifyDeduceLoop cand redundant 0 s (h.2 (Bool.eq_false_iff.mpr hi))

/-- `reset_vivify_analyzed` (vivify.c). -/
def resetVivifyAnalyzed (s : Solver) : Solver :=
  let an := s.analyzed
  let s := (List.range an.size).foldl (fun s i => s.setABit (IDX (an.get! i)) ABits.analyzed false) s
  { s with analyzed := s.analyzed.clear, clause := s.clause.clear }

/-- `vivify_shrinkable` (vivify.c). -/
def vivifyShrinkable (s : Solver) (sorted : Array Lit) (conflict : Bool) : Bool := Id.run do
  if s.clause.size == sorted.size then return false
  let mut countImplied := 0
  for lit in sorted do
    let v := s.value lit
    if v == 0 then return true
    if vPos v then
      if conflict then return true
      if countImplied != 0 then return true
      countImplied := countImplied + 1
    else
      let idx := IDX lit
      if !s.isAnalyzed idx then return true
      if s.reasonIdx idx != DECISION_REASON then return true
  return false

/-! ### Learning -/

/-- The state from which `vivify_learn_unit` propagates the learned unit. -/
def learnUnitState (s : Solver) (c : Ref) : Solver :=
  let s := s.backtrackWithoutUpdatingPhases 0
  ({ s.learnedUnit (s.clause.get! 0) with iterating := true }).markClauseAsGarbage c

/-- The certificate of `vivify_learn_unit` (erased). -/
abbrev LearnUnitPre (s : Solver) (c : Ref) : Prop := PropPre none (s.learnUnitState c)

/-- `vivify_learn_unit` (vivify.c). -/
def vivifyLearnUnit (s : Solver) (c : Ref) (h : LearnUnitPre s c) : Solver :=
  let s := s.backtrackWithoutUpdatingPhases 0
  let unit := s.clause.get! 0
  -- `kissat_learned_unit` asserts that the unit is unassigned: it is a candidate literal not
  -- assigned at the root, and only root assignments remain (`vivifyLearnUnit_spec`)
  let s := s.learnedUnit unit
  let s := { s with iterating := true }
  let s := s.markClauseAsGarbage c
  -- vivify_units: STATISTIC
  (s.probingPropagate none true (by exact h)).1

/-- `vivify_learn_binary` (vivify.c). -/
def vivifyLearnBinary (s : Solver) (c : Ref) : Solver :=
  let s := s.backtrackWithoutUpdatingPhases 0
  let s := if s.arena.redundant c then (s.newRedundantClause 1).2 else s.newIrredundantClause.2
  s.markClauseAsGarbage c

/-- `swap_first_literal_with_best_watch` (vivify.c) on the literals of `c` from position `off` (of
  the `size` remaining ones). The loop runs only if the first literal is false (C tests the value
  of the first literal in the loop condition). -/
def swapFirstWithBestWatch (s : Solver) (c : Ref) (off size : Nat) : Solver := Id.run do
  let first := s.arena.lit c off
  let mut bestPos := off
  let mut best := first
  let mut bestLevel := s.level' first
  if vNeg (s.value first) then
    for p in [off + 1:off + size] do
      let lit := s.arena.lit c p
      if vNeg (s.value lit) then
        let level := s.level' lit
        if level ≤ bestLevel then continue
        bestLevel := level
      bestPos := p
      best := lit
  if bestPos == off then return s
  return { s with arena := (s.arena.setLit c bestPos first).setLit c off best }

/-- `vivify_unwatch_clause` (vivify.c). -/
def vivifyUnwatchClause (s : Solver) (c : Ref) : Solver :=
  let l0 := s.arena.lit c 0
  let l1 := s.arena.lit c 1
  (s.unwatchBlocking l0 c).unwatchBlocking l1 c

/-- `vivify_watch_clause` (vivify.c). -/
def vivifyWatchClause (s : Solver) (c : Ref) : Solver :=
  let size := (s.arena.size c).toNat
  let s := s.swapFirstWithBestWatch c 0 size
  let s := s.swapFirstWithBestWatch c 1 (size - 1)
  let l0 := s.arena.lit c 0
  let l1 := s.arena.lit c 1
  (s.watchBlocking l0 l1 c).watchBlocking l1 l0 c

/-- `vivify_learn_large` (vivify.c): the deduced clause replaces the candidate in place. -/
def vivifyLearnLarge (s : Solver) (c : Ref) (implied : Lit) : Solver :=
  let s := s.vivifyUnwatchClause c
  let irredundant := !s.arena.redundant c
  let oldSize := (s.arena.size c).toNat
  let s := if irredundant then s.markRemovedLiterals (s.arena.lits c) else s
  let newSize := s.clause.size
  let a := (List.range newSize).foldl (fun a i => a.setLit c i (s.clause.get! i)) s.arena
  let s := { s with arena := a }
  -- the size is still the old one when the added literals are marked (as in C)
  let s := if irredundant then s.markAddedLiterals (s.arena.lits c) else s
  let s := if !s.arena.shrunken c then
    { s with arena := (s.arena.setShrunken c true).setLit c (oldSize - 1) INVALID_LIT } else s
  let s := { s with arena := s.arena.setSize c (UInt32.ofNat newSize) }
  let s := if !irredundant && s.arena.glue c ≥ UInt32.ofNat newSize then
    s.promoteClause c (UInt32.ofNat newSize - 1) else s
  let s := { s with arena := s.arena.setSearched c 2 }
  -- `kissat_backtrack_without_updating_phases` asserts that the new level is at most the current
  -- level: without an implied literal, the deduced clause is a nonempty set of negated decisions
  -- of distinct levels (`OIn.cdec`, `vivifyLearnLarge_spec`)
  let s := if implied == INVALID_LIT then s.backtrackWithoutUpdatingPhases (UInt32.ofNat newSize - 2) else s
  s.vivifyWatchClause c

/-- `vivify_learn` (vivify.c). -/
def vivifyLearn (s : Solver) (c : Ref) (implied : Lit) (h : s.clause.size = 1 → LearnUnitPre s c) : Solver :=
  if hs : s.clause.size == 1 then s.vivifyLearnUnit c (h (by simpa using hs))
  else if s.clause.size == 2 then s.vivifyLearnBinary c
  else s.vivifyLearnLarge c implied

/-! ### Instantiation -/

/-- `binary_strengthen_after_instantiation` (vivify.c). -/
def binaryStrengthenAfterInstantiation (s : Solver) (c : Ref) (remove : Lit) : Solver :=
  let others := (s.arena.lits c).filter (fun l => l != remove && s.level' l != 0)
  -- C asserts that exactly two literals remain: at level 3 they are the negations of the first
  -- two decisions, the other literals being the removed one or false at the root (`instBinary_spec`)
  let s := { s with clause := (s.clause.clear.push others[0]!).push others[1]! }
  let s := if s.arena.redundant c then (s.newRedundantClause 1).2 else s.newIrredundantClause.2
  let s := s.markClauseAsGarbage c
  s.backtrackWithoutUpdatingPhases 0

/-- The literal loop of `large_strengthen_after_instantiation` over the positions `[i, n)`:
  drops `remove` and the root-level false literals and writes the others from `newSize` on. -/
def instFilter (s : Solver) (c : Ref) (remove : Lit) (irredundant : Bool) (i n newSize : Nat) : Solver × Nat :=
  if i < n then
    let lit := s.arena.lit c i
    if lit == remove then
      instFilter (if irredundant then s.markRemovedLiteral lit else s) c remove irredundant (i + 1) n newSize
    else if !vNeg (s.fixedValue lit) then
      let s := { s with arena := s.arena.setLit c newSize lit }
      let s := if irredundant then s.markAddedLiteral lit else s
      instFilter s c remove irredundant (i + 1) n (newSize + 1)
    else instFilter s c remove irredundant (i + 1) n newSize
  else (s, newSize)
termination_by n - i

/-- `large_strengthen_after_instantiation` (vivify.c). -/
def largeStrengthenAfterInstantiation (s : Solver) (c : Ref) (remove : Lit) : Solver :=
  let s := s.vivifyUnwatchClause c
  let irredundant := !s.arena.redundant c
  let oldSize := (s.arena.size c).toNat
  let r := s.instFilter c remove irredundant 0 oldSize 0
  let newSize := r.2
  let s := r.1
  -- C asserts that the strengthened clause stays large: it keeps the negations of the decisions
  -- below the last of at least four levels (`instLarge_spec`)
  let s := if !s.arena.shrunken c then
    { s with arena := (s.arena.setShrunken c true).setLit c (oldSize - 1) INVALID_LIT } else s
  let s := { s with arena := s.arena.setSize c (UInt32.ofNat newSize) }
  let s := if !irredundant && s.arena.glue c ≥ UInt32.ofNat newSize then
    s.promoteClause c (UInt32.ofNat newSize - 1) else s
  let s := { s with arena := s.arena.setSearched c 2 }
  let s := s.backtrackWithoutUpdatingPhases (s.level - 2)
  s.vivifyWatchClause c

/-- `vivify_strengthen_after_instantiation` (vivify.c). -/
def vivifyStrengthenAfterInstantiation (s : Solver) (c : Ref) (remove : Lit) : Solver :=
  if s.level == 3 then s.binaryStrengthenAfterInstantiation c remove
  else s.largeStrengthenAfterInstantiation c remove

/-! ### Vivifying one clause -/

/-- `vivify_mark_sorted_literals` (vivify.c). -/
def vivifyMarkSorted (s : Solver) (sorted : Array Lit) : Solver :=
  { s with marks := sorted.foldl (fun m lit => (m.set! lit.toNat 1).set! (NOT lit).toNat 0xFF) s.marks }

/-- `vivify_unmark_sorted_literals` (vivify.c). -/
def vivifyUnmarkSorted (s : Solver) (sorted : Array Lit) : Solver :=
  { s with marks := sorted.foldl (fun m lit => (m.set! lit.toNat 0).set! (NOT lit).toNat 0) s.marks }

/-- `reestablish_watch_invariant_for_candidate` (vivify.c). -/
def reestablishWatchInvariant (s : Solver) (c : Ref) : Solver :=
  if s.level == 0 then s
  else if s.arena.garbage c then s
  else
    let first := s.arena.lit c 0
    let second := s.arena.lit c 1
    let fv := s.value first
    let sv := s.value second
    let fl := if fv != 0 then s.level' first else 0
    let sl := if sv != 0 then s.level' second else 0
    let fNeg := vNeg fv
    let sNeg := vNeg sv
    let fPos := vPos fv
    let sPos := vPos sv
    if !fNeg && !sNeg then s
    else
      let newLevel? : Option UInt32 :=
        if fNeg && sv == 0 then some fl
        else if fNeg && sPos then (if fl ≥ sl then none else some fl)
        else if sNeg && fv == 0 then some sl
        else if sNeg && fPos then (if sl ≥ fl then none else some sl)
        else some (min fl sl)
      match newLevel? with
      | none => s
      | some newLevel =>
        -- C asserts that the new level is positive: no watch of the live candidate is false at the
        -- root (the root part of the watch invariant, as the candidate is not satisfied at the root)
        s.backtrackWithoutUpdatingPhases (newLevel - 1)

/-- The root-level literals of a candidate in `vivify_clause`: `none` if it is satisfied at the
  root, otherwise its literals not false at the root, in order. -/
def vivifyRootLits (s : Solver) (lits : Array Lit) : Option (Array Lit) :=
  if lits.any (fun l => vPos (s.fixedValue l)) then none
  else some (lits.filter (fun l => !vNeg (s.fixedValue l)))

/-- The unit-reason check of `vivify_clause`: the candidate is the reason of its only true
  literal (all others false) above the root. -/
def vivifyReasonUnit (s : Solver) (c : Ref) (lits : Array Lit) : Option Lit := Id.run do
  let mut unit := INVALID_LIT
  for lit in lits do
    let v := s.value lit
    if vNeg v then continue
    if v == 0 then return none
    if unit != INVALID_LIT then return none
    unit := lit
  if unit == INVALID_LIT then return none
  let idx := IDX unit
  if s.isBinaryReason idx then return none
  if s.reasonIdx idx != c then return none
  return some unit

/-- The unit-reason check of `vivify_clause`: backtrack below the level of the literal the candidate
  is the reason of. -/
def vivifyReasonBacktrack (s : Solver) (c : Ref) (lits : Array Lit) : Solver :=
  match s.vivifyReasonUnit c lits with
  | some unit => s.backtrackWithoutUpdatingPhases (s.level' unit - 1)
  | none => s

/-- The outcome of the assumptions of `vivify_clause`. -/
structure VivifyAssume where
  s : Solver
  implied : Lit
  conflict : Option CRef

/-- The trail scan after propagating an assumption: the first marked literal implied from
  position `p` on. -/
def vivifyImpliedFrom (s : Solver) (p : Nat) : Lit := Id.run do
  for i in [p:s.asg.trail.size] do
    let other := s.asg.trail.get! i
    if vPos (s.mark other) then return other
  return INVALID_LIT

/-- The backtrack of the assumption loop before the literal on level `old + 1`. -/
abbrev assumeBt (s : Solver) (old : UInt32) : Solver :=
  if old < s.level then s.backtrackWithoutUpdatingPhases (old + 1 - 1) else s

/-- The state of the assumption loop after assuming the negation of `lit` on level `old + 1`. -/
abbrev assumeState (s : Solver) (old : UInt32) (lit : Lit) : Solver :=
  (INC! (assumeBt s old) vivify_probes).internalAssume (NOT lit)

/-- The states of the assumption loop of `vivify_clause`: `AssumeReach cand sorted i level s j l t`
  when the loop at `(i, level, s)` gets to `(j, l, t)`. -/
inductive AssumeReach (cand : Ref) (sorted : Array Lit) :
    Nat → UInt32 → Solver → Nat → UInt32 → Solver → Prop
  | here (i : Nat) (level : UInt32) (s : Solver) : AssumeReach cand sorted i level s i level s
  | reuse {i : Nat} {level : UInt32} {s : Solver} {j : Nat} {l : UInt32} {t : Solver} (hi : i < sorted.size)
      (hr : (level < s.level && s.frameDecisionAt (level + 1) == NOT sorted[i]) = true) :
      AssumeReach cand sorted (i + 1) (level + 1) (INC! (INC! s vivify_reused) vivify_probes) j l t →
      AssumeReach cand sorted i level s j l t
  | neg {i : Nat} {level : UInt32} {s : Solver} {j : Nat} {l : UInt32} {t : Solver} (hi : i < sorted.size)
      (hr : (level < s.level && s.frameDecisionAt (level + 1) == NOT sorted[i]) = false)
      (hv : vNeg ((assumeBt s level).value sorted[i]) = true) :
      AssumeReach cand sorted (i + 1) (level + 1) (assumeBt s level) j l t →
      AssumeReach cand sorted i level s j l t
  | prop {i : Nat} {level : UInt32} {s : Solver} {j : Nat} {l : UInt32} {t : Solver} (hi : i < sorted.size)
      (hr : (level < s.level && s.frameDecisionAt (level + 1) == NOT sorted[i]) = false)
      (hn : vNeg ((assumeBt s level).value sorted[i]) = false)
      (hp : vPos ((assumeBt s level).value sorted[i]) = false)
      (h : PropPre (some cand) (assumeState s level sorted[i]))
      (hc : ((assumeState s level sorted[i]).probingPropagate (some cand) true h).2 = none)
      (hm : ((assumeState s level sorted[i]).probingPropagate (some cand) true h).1.vivifyImpliedFrom
        (assumeState s level sorted[i]).propagate = INVALID_LIT) :
      AssumeReach cand sorted (i + 1) (level + 1)
        ((assumeState s level sorted[i]).probingPropagate (some cand) true h).1 j l t →
      AssumeReach cand sorted i level s j l t

/-- The precondition of the assumption loop (erased): the certificate of every propagation. -/
abbrev AssumePre (cand : Ref) (sorted : Array Lit) (i : Nat) (level : UInt32) (s : Solver) : Prop :=
  ∀ j l t, AssumeReach cand sorted i level s j l t → (hj : j < sorted.size) →
    (l < t.level && t.frameDecisionAt (l + 1) == NOT sorted[j]) = false →
    vNeg ((assumeBt t l).value sorted[j]) = false → vPos ((assumeBt t l).value sorted[j]) = false →
    PropPre (some cand) (assumeState t l sorted[j])

/-- The assumption loop of `vivify_clause` over the sorted literals from position `i`; `level` is
  the C variable `level` (the number of literals tried). -/
def vivifyAssumeLoop (cand : Ref) (sorted : Array Lit) (i : Nat) (level : UInt32) (s : Solver)
    (h : AssumePre cand sorted i level s) : VivifyAssume :=
  if hi : i < sorted.size then
    let lit := sorted[i]
    let old := level
    let level := level + 1
    let reuse := old < s.level && s.frameDecisionAt level == NOT lit
    if hr : reuse then
      -- vivify_reused, vivify_probes: COUNTER
      let s' := INC! s vivify_reused
      let s' := INC! s' vivify_probes
      vivifyAssumeLoop cand sorted (i + 1) level s' (fun j l t r => h j l t (.reuse hi hr r))
    else
      let s' := if old < s.level then s.backtrackWithoutUpdatingPhases (level - 1) else s
      let v := s'.value lit
      if hn : vNeg v then
        vivifyAssumeLoop cand sorted (i + 1) level s' (fun j l t r => h j l t (.neg hi (Bool.eq_false_iff.mpr hr) hn r))
      else if hp : vPos v then ⟨s', lit, none⟩
      else
        have hq := h i old s (.here _ _ _) hi (Bool.eq_false_iff.mpr hr) (by simpa using hn) (by simpa using hp)
        let s' := INC! s' vivify_probes
        let s' := s'.internalAssume (NOT lit)
        let p := s'.propagate
        let r := s'.probingPropagate (some cand) true hq
        match hc : r.2 with
        | some c => ⟨r.1, INVALID_LIT, some c⟩
        | none =>
          let implied := r.1.vivifyImpliedFrom p
          if hm : implied != INVALID_LIT then ⟨r.1, implied, none⟩
          else vivifyAssumeLoop cand sorted (i + 1) level r.1
            (fun j l t r' => h j l t (.prop hi (Bool.eq_false_iff.mpr hr) (by simpa using hn) (by simpa using hp) hq hc
              (by simpa using hm) r'))
  else ⟨s, INVALID_LIT, none⟩
termination_by sorted.size - i

/-- The better implied literal of `vivify_clause`: the satisfied sorted literal earliest on the
  trail (the last one among equal positions). -/
def vivifyBetterImplied (s : Solver) (sorted : Array Lit) : Lit := Id.run do
  let mut best := INVALID_LIT
  let mut bestTrail := INVALID_TRAIL
  for lit in sorted do
    if !vPos (s.value lit) then continue
    let t := s.trailIdx (IDX lit)
    if t > bestTrail then continue
    bestTrail := t
    best := lit
  return best

/-- The handling of a subsuming clause in `vivify_clause`. -/
def vivifySubsumed (s : Solver) (cand : Ref) (sub : CRef) : Solver :=
  let s := if s.arena.redundant cand then
      let s := s.markClauseAsGarbage cand
      match sub with
      | .large r =>
        if s.arena.redundant r && s.arena.glue cand < s.arena.glue r then
          s.promoteClause r (s.arena.glue cand) else s
      | .binConflict => s
    else if !s.crefRedundant sub then s.markClauseAsGarbage cand
    else
      match sub with
      | .large r =>
        let s := s.markClauseAsGarbage cand
        let s := { s with arena := s.arena.setRedundant r false }
        let s := DEC! s clauses_redundant
        let s := INC! s clauses_irredundant
        let s := s.updateLastIrredundant r
        s.markAddedLiterals (s.arena.lits r)
      | .binConflict => s.markClauseAsGarbage cand
  s

/-- The certificate of the instantiation (erased): the level is the number of sorted literals (C
  asserts it), and the certificate of the propagation. -/
abbrev InstPre (s : Solver) (cand : Ref) (sorted : Array Lit) : Prop :=
  s.level.toNat = sorted.size ∧
    PropPre (some cand) ((s.backtrackWithoutUpdatingPhases (s.level - 1)).internalAssume sorted.back!)

/-- The instantiation of `vivify_clause`: the last literal is assumed true instead; a conflict
  strengthens the candidate by removing it. Returns whether it succeeded and the conflict. -/
def vivifyInstantiate (s : Solver) (cand : Ref) (sorted : Array Lit) (h : InstPre s cand sorted) :
    Solver × Bool × Option CRef :=
  -- C asserts that the level is above 2 (a vivified clause has at least three sorted literals)
  -- and that it is the number of sorted literals (`h.1`: the sorted literals are the negated
  -- decisions, and they do not all reuse the decisions of a deeper trail, since the candidate
  -- keeps the one-watch property until it is vivified and so is not falsified when its
  -- assumptions start)
  let lit := sorted.back!
  -- C asserts that `lit` is false on the current level: the sorted literals are the negated
  -- decisions, and the others are on lower levels (`inst_last`); after backtracking one level it
  -- is unassigned
  let s := s.backtrackWithoutUpdatingPhases (s.level - 1)
  let s := s.internalAssume lit
  let (s, conflict) := s.probingPropagate (some cand) true h.2
  match conflict with
  | some c => (s.vivifyStrengthenAfterInstantiation cand lit, true, some c)
  | none => (s.backtrackWithoutUpdatingPhases (s.level - 2), false, none)

/-- The certificates of the outcome analysis (erased): of learning a unit and of instantiation. -/
abbrev OutPre (s : Solver) (cand : Ref) (sorted : Array Lit) (implied : Lit) (conflict : Option CRef)
    (subsuming : Option CRef) : Prop :=
  subsuming = none → (s.vivifyShrinkable sorted conflict.isSome = true → s.clause.size = 1 → LearnUnitPre s cand) ∧
    (s.vivifyShrinkable sorted conflict.isSome = false → implied = INVALID_LIT → InstPre s cand sorted)

/-- The outcome analysis of `vivify_clause` after the deduction (without the final resets).
  Returns whether the candidate was vivified and the conflict (updated by instantiation). -/
def vivifyOutcome (s : Solver) (cand : Ref) (sorted : Array Lit) (implied : Lit)
    (conflict : Option CRef) (subsuming : Option CRef) (redundant : Bool)
    (h : OutPre s cand sorted implied conflict subsuming) : Solver × Bool × Option CRef :=
  match subsuming, h with
  | some sub, _ => (s.vivifySubsumed cand sub, true, conflict)
  | none, h =>
    if hs : s.vivifyShrinkable sorted conflict.isSome then
      (s.vivifyLearn cand implied ((h rfl).1 hs), true, conflict)
    else if implied != INVALID_LIT && s.arena.redundant cand then
      (s.markClauseAsGarbage cand, true, conflict)
    else if (conflict.isSome || implied != INVALID_LIT) && !s.arena.redundant cand && !redundant then
      (s.markClauseAsGarbage cand, true, conflict)
    else if hi : implied != INVALID_LIT then (s, false, conflict)
    else s.vivifyInstantiate cand sorted ((h rfl).2 (by simpa using hs) (by simpa using hi))

/-- The certificates of `vivify_clause` (erased; proved in `Proofs`): `Kc cand s` at the start
  gives the certificate of the assumption loop, after it the certificate of the deduction, and after
  the deduction the certificates of the outcome analysis. -/
structure ClauseHooks (Kc : Ref → Solver → Prop) : Prop where
  /-- the literals of a candidate are below `2^31` (they are literals of variables) -/
  lits : ∀ (s : Solver) (cand : Ref) (sorted : Array Lit), Kc cand s →
    s.vivifyRootLits (s.arena.lits cand) = some sorted → ∀ x ∈ sorted, x.toNat < 2 ^ 31
  start : ∀ (s : Solver) (counts : Array UInt32) (hcnt : CountsLt counts) (cand : Ref) (sorted : Array Lit)
    (hl : ∀ x ∈ sorted, x.toNat < 2 ^ 31), Kc cand s →
    s.vivifyRootLits (s.arena.lits cand) = some sorted → sorted.size ≠ 2 →
    AssumePre cand (vivifySortStackByCounts counts hcnt sorted hl) 0 0
      (((INC! s vivify_checks).vivifyReasonBacktrack cand (s.arena.lits cand)).vivifyMarkSorted
        (vivifySortStackByCounts counts hcnt sorted hl))
  deduce : ∀ (s : Solver) (counts : Array UInt32) (hcnt : CountsLt counts) (cand : Ref) (sorted : Array Lit)
    (hl : ∀ x ∈ sorted, x.toNat < 2 ^ 31) (hc : Kc cand s)
    (hr : s.vivifyRootLits (s.arena.lits cand) = some sorted) (h2 : sorted.size ≠ 2),
    let sorted' := vivifySortStackByCounts counts hcnt sorted hl
    let A := vivifyAssumeLoop cand sorted' 0 0
      (((INC! s vivify_checks).vivifyReasonBacktrack cand (s.arena.lits cand)).vivifyMarkSorted sorted')
      (start s counts hcnt cand sorted hl hc hr h2)
    let implied := if A.implied != INVALID_LIT then A.s.vivifyBetterImplied sorted' else INVALID_LIT
    VDPre A.s cand A.conflict implied
  mid : ∀ (s : Solver) (counts : Array UInt32) (hcnt : CountsLt counts) (cand : Ref) (sorted : Array Lit)
    (hl : ∀ x ∈ sorted, x.toNat < 2 ^ 31) (hc : Kc cand s)
    (hr : s.vivifyRootLits (s.arena.lits cand) = some sorted) (h2 : sorted.size ≠ 2),
    let sorted' := vivifySortStackByCounts counts hcnt sorted hl
    let A := vivifyAssumeLoop cand sorted' 0 0
      (((INC! s vivify_checks).vivifyReasonBacktrack cand (s.arena.lits cand)).vivifyMarkSorted sorted')
      (start s counts hcnt cand sorted hl hc hr h2)
    let implied := if A.implied != INVALID_LIT then A.s.vivifyBetterImplied sorted' else INVALID_LIT
    let D := A.s.vivifyDeduce cand A.conflict implied (deduce s counts hcnt cand sorted hl hc hr h2)
    OutPre (D.1.vivifyUnmarkSorted sorted') cand sorted' implied A.conflict D.2.1

/-- The end of `vivify_clause` (vivify.c) after the deduction. -/
def vivifyClauseEnd (s : Solver) (cand : Ref) (sorted : Array Lit) (implied : Lit) (conflict : Option CRef)
    (levelAfter : UInt32) (subsuming : Option CRef) (redundant : Bool)
    (h : OutPre (s.vivifyUnmarkSorted sorted) cand sorted implied conflict subsuming) :
    Solver × Bool :=
  let s' := s.vivifyUnmarkSorted sorted
  match s'.vivifyOutcome cand sorted implied conflict subsuming redundant h with
  | (s, res, conflict) =>
  let s := s.resetVivifyAnalyzed
  let s := if conflict.isSome && s.level == levelAfter then
    s.backtrackWithoutUpdatingPhases (s.level - 1) else s
  let s := s.reestablishWatchInvariant cand
  let s := if res then INC! s vivified else s
  (s, res)

/-- Port of `vivify_clause` (vivify.c). Returns whether the candidate was vivified. -/
def vivifyClause {Kc : Ref → Solver → Prop} (hk : ClauseHooks Kc) (s : Solver) (counts : Array UInt32)
    (hcnt : CountsLt counts) (cand : Ref) (h : Kc cand s) : Solver × Bool :=
  let lits := s.arena.lits cand
  match hr : s.vivifyRootLits lits with
  | none => (s.markClauseAsGarbage cand, false)
  | some sorted =>
    -- C asserts that at least two literals are not false at the root: the watches are not (the
    -- root part of the watch invariant, `VB.r0`, as the clause is not satisfied at the root)
    if h2 : sorted.size == 2 then (s, false) else
    have h2 : sorted.size ≠ 2 := by simpa using h2
    let s0 := s
    -- vivify_checks: COUNTER
    let s := INC! s vivify_checks
    let s := s.vivifyReasonBacktrack cand lits
    have hl := hk.lits s0 cand sorted h hr
    let sorted' := vivifySortStackByCounts counts hcnt sorted hl
    let s := s.vivifyMarkSorted sorted'
    let A := vivifyAssumeLoop cand sorted' 0 0 s (hk.start s0 counts hcnt cand sorted hl h hr h2)
    let s := A.s
    let implied := if A.implied != INVALID_LIT then s.vivifyBetterImplied sorted' else INVALID_LIT
    let levelAfter := s.level
    let D := s.vivifyDeduce cand A.conflict implied (by exact hk.deduce s0 counts hcnt cand sorted hl h hr h2)
    vivifyClauseEnd D.1 cand sorted' implied A.conflict levelAfter D.2.1 D.2.2
      (by exact hk.mid s0 counts hcnt cand sorted hl h hr h2)

/-! ### Rounds -/

/-- The certificates of the candidate loop of `vivify_round` (erased): the invariant `Kl` of the
  remaining schedule gives `Kc` for the next candidate and is kept by vivifying it. -/
structure RoundLoopHooks (Kl : Array Ref → Solver → Prop) {Kc : Ref → Solver → Prop} (hc : ClauseHooks Kc) :
    Prop where
  clause : ∀ (sch : Array Ref) (s : Solver), Kl sch s → sch.size ≠ 0 → Kc sch.back! s
  next : ∀ (counts : Array UInt32) (hcnt : CountsLt counts) (sch : Array Ref) (s : Solver) (h : Kl sch s)
    (hs : sch.size ≠ 0),
    (s.vivifyClause hc counts hcnt sch.back! (clause sch s h hs)).1.inconsistent = false →
    Kl sch.pop { (s.vivifyClause hc counts hcnt sch.back! (clause sch s h hs)).1 with
      arena := (s.vivifyClause hc counts hcnt sch.back! (clause sch s h hs)).1.arena.setVivify sch.back! false }

/-- The candidate loop of `vivify_round` (vivify.c): candidates are popped from the end of the
  schedule. -/
def vivifyRoundLoop {Kl : Array Ref → Solver → Prop} {Kc : Ref → Solver → Prop} {hc : ClauseHooks Kc}
    (hl : RoundLoopHooks Kl hc) (limit : UInt64) (counts : Array UInt32) (hcnt : CountsLt counts)
    (schedule : Array Ref) (tried vivified : Nat) (s : Solver) (h : Kl schedule s) : Solver × Array Ref × Nat × Nat :=
  if _h : schedule.size = 0 then (s, schedule, tried, vivified)
  else if s.stats.probing_ticks > limit then (s, schedule, tried, vivified)
  else if s.terminationFlagged then (s, schedule, tried, vivified)
  else
    let cand := schedule.back!
    let schedule' := schedule.pop
    -- C asserts that the candidate is not garbage: the scheduled candidates are distinct live
    -- clauses, and vivifying one keeps the other live clauses live
    let tried := tried + 1
    let r := s.vivifyClause hc counts hcnt cand (hl.clause schedule s h _h)
    let vivified := if r.2 then vivified + 1 else vivified
    if hn : r.1.inconsistent then (r.1, schedule', tried, vivified) else
    let s' := { r.1 with arena := r.1.arena.setVivify cand false }
    vivifyRoundLoop hl limit counts hcnt schedule' tried vivified s'
      (hl.next counts hcnt schedule s h _h (by simpa using hn))
termination_by schedule.size
decreasing_by all_goals (simp [Array.size_pop]; omega)

/-- The certificate of sorting in the setup of a vivification round (erased): the literals of the
  scheduled candidates can be sorted by counts. -/
abbrev SetupPre (s : Solver) (v : Vivifier) : Prop :=
  SortFoldPre (s.flushLargeWatches.scheduleVivificationCandidates v).2.counts
    (s.flushLargeWatches.scheduleVivificationCandidates v).1.arena
    (s.flushLargeWatches.scheduleVivificationCandidates v).2.schedule.toList

/-- The setup of a vivification round: the large watches are flushed, the candidates scheduled
  and sorted, and the large clauses watched again. -/
def roundSetup (s : Solver) (v : Vivifier) (h : SetupPre s v) : Solver × Vivifier :=
  match hr : s.flushLargeWatches.scheduleVivificationCandidates v with
  | (s, v) =>
  let (s, v) := if s.options.vivifysort != 0 then
      if v.tier != 0 || s.stats.clauses_irredundant / 10 ≤ s.stats.clauses_redundant then
        s.sortVivificationCandidates v (by unfold SetupPre at h; rw [hr] at h; exact h)
      else (s, v)
    else (s, v)
  (s.watchLargeClauses, v)

/-- The certificate of `vivify_round` (erased): the certificate of the setup, and after it counts
  below `2^31` and the invariant of the candidate loop. -/
abbrev RoundSetupPre (Kl : Array Ref → Solver → Prop) (s : Solver) (v : Vivifier) : Prop :=
  (v.tier != 0 && s.stats.clauses_redundant == 0) = false →
    SetupPre s v ∧
      ∀ h : SetupPre s v, CountsLt (s.roundSetup v h).2.counts ∧ Kl (s.roundSetup v h).2.schedule (s.roundSetup v h).1

/-- Port of `vivify_round` (vivify.c). -/
def vivifyRound {Kl : Array Ref → Solver → Prop} {Kc : Ref → Solver → Prop} {hc : ClauseHooks Kc}
    (hl : RoundLoopHooks Kl hc) (s : Solver) (v : Vivifier) (limit : UInt64) (h : RoundSetupPre Kl s v) :
    Solver × Vivifier :=
  if hb : v.tier != 0 && s.stats.clauses_redundant == 0 then (s, v) else
  have h := h (by simpa using hb)
  match hs : s.roundSetup v h.1 with
  | (s, v) =>
    match vivifyRoundLoop hl limit v.counts (by have h := (h.2 h.1).1; rw [hs] at h; exact h) v.schedule 0 0 s
      (by have h := (h.2 h.1).2; rw [hs] at h; exact h) with
    | (s, schedule, tried, vivified) =>
      let s := if s.level != 0 then s.backtrackWithoutUpdatingPhases 0 else s
      (s, { v with schedule := schedule, tried := tried, vivified := vivified })

/-- The certificates of `kissat_vivify` (erased; proved in `Proofs`): the invariant `Kv` between the
  rounds gives the invariant of the candidate loop after the setup of a round and is kept by a
  round, and by the counter and delay updates. -/
structure VivHooks (Kv : Solver → Prop) (Kl : Array Ref → Solver → Prop) (Kc : Ref → Solver → Prop) :
    Prop where
  clause : ClauseHooks Kc
  loop : RoundLoopHooks Kl clause
  setup : ∀ (s : Solver) (v : Vivifier), CountsLt v.counts → Kv s → s.inconsistent = false → RoundSetupPre Kl s v
  keep : ∀ (s : Solver) (v : Vivifier) (limit : UInt64) (h : RoundSetupPre Kl s v), Kv s →
    s.inconsistent = false → Kv (s.vivifyRound loop v limit h).1
  delays : ∀ (s : Solver) (d : Delays), Kv s → Kv { s with delays := d }
  stats : ∀ s : Solver, Kv s → Kv (INC! s vivifications)

/-- `clear_vivifier` (vivify.c). -/
def clearVivifier (v : Vivifier) : Vivifier :=
  { v with counts := Array.replicate v.counts.size 0, schedule := #[], sorted := #[] }

theorem countsLt_clearVivifier (v : Vivifier) : CountsLt (clearVivifier v).counts := countsLt_replicate _

/-- `kissat_average` (utilities.h). -/
@[inline] def average (a b : Nat) : Float := if b == 0 then 0 else a.toFloat / b.toFloat

/-- A round of `kissat_vivify` (vivify.c) run if `run`: the limit grows by the share `b / sum` of the
  `total` ticks (C: `limit += (total * b) / sum; vivify_tierN (&vivifier, limit)`). -/
def vivifyBudgetRound {Kv : Solver → Prop} {Kl : Array Ref → Solver → Prop} {Kc : Ref → Solver → Prop}
    (hk : VivHooks Kv Kl Kc) (s : Solver) (v : Vivifier) (limit total : UInt64) (sum b : Float) (run : Bool)
    (v' : Vivifier) (hv : CountsLt v'.counts) (h : run = true → Kv s ∧ s.inconsistent = false) :
    Solver × Vivifier × UInt64 :=
  if hr : run then
    let limit := (limit.toFloat + total.toFloat * b / sum).toUInt64
    let r := s.vivifyRound hk.loop v' limit (hk.setup s v' hv (h hr).1 (h hr).2)
    (r.1, r.2, limit)
  else (s, v, limit)

theorem vivifyBudgetRound_Kv {Kv : Solver → Prop} {Kl : Array Ref → Solver → Prop} {Kc : Ref → Solver → Prop}
    (hk : VivHooks Kv Kl Kc) (s : Solver) (v : Vivifier) (limit total : UInt64) (sum b : Float) (run : Bool)
    (v' : Vivifier) (hv : CountsLt v'.counts) (h : run = true → Kv s ∧ s.inconsistent = false) (hs : Kv s) :
    Kv (s.vivifyBudgetRound hk v limit total sum b run v' hv h).1 := by
  unfold vivifyBudgetRound
  split
  · rename_i hr
    exact hk.keep s v' _ _ (h hr).1 (h hr).2
  · exact hs

/-- The irredundant round of `kissat_vivify` (vivify.c) after the tier rounds `r`, with the delay
  update. -/
def vivifyRoundsIrr {Kv : Solver → Prop} {Kl : Array Ref → Solver → Prop} {Kc : Ref → Solver → Prop}
    (hk : VivHooks Kv Kl Kc) (r : Solver × Vivifier × UInt64) (total : UInt64) (sum irrBudget : Float)
    (h : Kv r.1) : Solver :=
  if hb : irrBudget != 0 && !r.1.inconsistent && !r.1.terminationFlagged then
    let r := r.1.vivifyBudgetRound hk r.2.1 r.2.2 total sum irrBudget true { clearVivifier r.2.1 with tier := 0 }
      (countsLt_clearVivifier r.2.1) (fun _ => ⟨h, by simp_all⟩)
    -- C: `unsigned bumpvivifyirrdelay = GET_OPTION (bumpvivifyirrdelay)`. Mode 1 bumps the delay
    -- unless fewer than 1% of the tried clauses were vivified. That is the opposite of 4.0.4, which
    -- bumped below 1%; the inversion is C's behaviour (vivify.c), kept as is.
    let bumpvivifyirrdelay := r.1.options.bumpvivifyirrdelay
    let bumpvivifyirrdelay :=
      if bumpvivifyirrdelay == 1 && average r.2.1.vivified r.2.1.tried < 0.01 then 0 else bumpvivifyirrdelay
    let d := r.1.delays.vivifyirr
    let d := if bumpvivifyirrdelay != 0 then bumpDelay d else reduceDelay d
    { r.1 with delays := { r.1.delays with vivifyirr := d } }
  else r.1

/-- The rounds of `kissat_vivify` (vivify.c) after the second tier round `r`. -/
def vivifyRounds3 {Kv : Solver → Prop} {Kl : Array Ref → Solver → Prop} {Kc : Ref → Solver → Prop}
    (hk : VivHooks Kv Kl Kc) (r : Solver × Vivifier × UInt64) (total : UInt64) (sum tier3Budget irrBudget : Float)
    (h : Kv r.1) : Solver :=
  have hc : (tier3Budget != 0 && !r.1.inconsistent && !r.1.terminationFlagged) = true →
      Kv r.1 ∧ r.1.inconsistent = false :=
    fun _ => ⟨h, by simp_all⟩
  vivifyRoundsIrr hk (r.1.vivifyBudgetRound hk r.2.1 r.2.2 total sum tier3Budget
    (tier3Budget != 0 && !r.1.inconsistent && !r.1.terminationFlagged) { clearVivifier r.2.1 with tier := 3 }
      (countsLt_clearVivifier r.2.1) hc)
    total sum irrBudget (vivifyBudgetRound_Kv hk r.1 r.2.1 r.2.2 total sum tier3Budget
      (tier3Budget != 0 && !r.1.inconsistent && !r.1.terminationFlagged) { clearVivifier r.2.1 with tier := 3 }
      (countsLt_clearVivifier r.2.1) hc h)

/-- The rounds of `kissat_vivify` (vivify.c) after the first tier round `r`. -/
def vivifyRounds2 {Kv : Solver → Prop} {Kl : Array Ref → Solver → Prop} {Kc : Ref → Solver → Prop}
    (hk : VivHooks Kv Kl Kc) (r : Solver × Vivifier × UInt64) (total : UInt64)
    (sum tier2Budget tier3Budget irrBudget : Float) (h : Kv r.1) : Solver :=
  have hc : (tier2Budget != 0 && !r.1.inconsistent && !r.1.terminationFlagged) = true →
      Kv r.1 ∧ r.1.inconsistent = false :=
    fun _ => ⟨h, by simp_all⟩
  vivifyRounds3 hk (r.1.vivifyBudgetRound hk r.2.1 r.2.2 total sum tier2Budget
    (tier2Budget != 0 && !r.1.inconsistent && !r.1.terminationFlagged) { clearVivifier r.2.1 with tier := 2 }
      (countsLt_clearVivifier r.2.1) hc)
    total sum tier3Budget irrBudget (vivifyBudgetRound_Kv hk r.1 r.2.1 r.2.2 total sum tier2Budget
      (tier2Budget != 0 && !r.1.inconsistent && !r.1.terminationFlagged) { clearVivifier r.2.1 with tier := 2 }
      (countsLt_clearVivifier r.2.1) hc h)

/-- The vivifier of `kissat_vivify` (vivify.c) before the first round. -/
def initVivifier (s : Solver) : Vivifier := { counts := Array.replicate (2 * s.vars.toNat) 0 }

/-- The rounds of `kissat_vivify` (vivify.c) after the budget computation. -/
def vivifyRounds {Kv : Solver → Prop} {Kl : Array Ref → Solver → Prop} {Kc : Ref → Solver → Prop}
    (hk : VivHooks Kv Kl Kc) (s : Solver) (total limit : UInt64)
    (sum tier1Budget tier2Budget tier3Budget irrBudget : Float)
    (h : Kv s ∧ s.inconsistent = false) : Solver :=
  vivifyRounds2 hk (s.vivifyBudgetRound hk (initVivifier s) limit total sum tier1Budget (tier1Budget != 0)
    { initVivifier s with tier := 1 } (countsLt_replicate _) (fun _ => h))
    total sum tier2Budget tier3Budget irrBudget (vivifyBudgetRound_Kv hk s (initVivifier s) limit total sum
      tier1Budget (tier1Budget != 0) { initVivifier s with tier := 1 } (countsLt_replicate _) (fun _ => h) h.1)

/-- Port of `kissat_vivify` (vivify.c). -/
def vivify {Kv : Solver → Prop} {Kl : Array Ref → Solver → Prop} {Kc : Ref → Solver → Prop}
    (hk : VivHooks Kv Kl Kc) (s : Solver) (h : Kv s) : Solver :=
  if hi : s.inconsistent then s
  else if s.options.vivify == 0 then s
  else if s.terminationFlagged then s
  else
    -- `DELAYING (vivifyirr)` decrements the delay counter
    let d := s.delays.vivifyirr
    let delaying := d.count != 0
    let s' := if delaying then
      { s with delays := { s.delays with vivifyirr := { d with count := d.count - 1 } } } else s
    have h' : Kv s' ∧ s'.inconsistent = false := by
      refine ⟨?_, ?_⟩ <;> (dsimp only [s']; split) <;> first
        | exact hk.delays _ _ h | exact h | simpa using hi
    let irrBudget : Float := if delaying then 0 else (UInt64.ofNat s'.options.vivifyirr).toFloat
    let noRed := s'.stats.clauses_redundant == 0
    let tier1Budget : Float := if noRed then 0 else (UInt64.ofNat s'.options.vivifytier1).toFloat
    let tier2Budget : Float := if noRed then 0 else (UInt64.ofNat s'.options.vivifytier2).toFloat
    let tier3Budget : Float := if noRed then 0 else (UInt64.ofNat s'.options.vivifytier3).toFloat
    let sum := irrBudget + tier1Budget + tier2Budget + tier3Budget
    if sum == 0 then s' else
    -- vivifications: COUNTER
    let s'' := INC! s' vivifications
    let limit := s''.effortLimit s''.stats.probing_ticks s''.options.vivifyeffort
    let total := limit - s''.stats.probing_ticks
    let limit := s''.stats.probing_ticks
    let (tier1Budget, tier2Budget) :=
      if tier1Budget != 0 && tier2Budget != 0 && s''.vivifyTier1Limit == s''.vivifyTier2Limit then
        (tier1Budget + tier2Budget, 0) else (tier1Budget, tier2Budget)
    s''.vivifyRounds hk total limit sum tier1Budget tier2Budget tier3Budget irrBudget
      ⟨hk.stats _ h'.1, h'.2⟩

end Solver
end LeanKissat
