import LeanKissat.Search.Congruence
import LeanKissat.Proofs.CongSort

/-!
# Congruence closure (`congruence.c`): gate extraction, propagation and the entry point

Port of the gate extraction (`extract_binaries`, `extract_and_gates`, `extract_xor_gates`,
`extract_ite_gates` with the conditional equivalences of `MERGE_CONDITIONAL_EQUIVALENCES`), of
`find_units`, `find_equivalences`, `propagate_units_and_equivalences`,
`forward_subsume_matching_clauses` and of `kissat_congruence`.

`INDEX_BINARY_CLAUSES` and `INDEX_LARGE_CLAUSES` are not defined in C, so the binary and large
clause hash tables are not used: AND gates are found with the marks of `find_first_and_gate` and
`find_remaining_and_gate`, XOR side clauses with `find_large_xor_side_clause`.

The extraction runs in dense mode (`kissat_enter_dense_mode` with the saved irredundant binary
clauses in `closure->binaries`): the watch lists hold the binary clauses during AND gate
extraction and one-word occurrences of the connected large clauses during XOR and ITE gate
extraction. The literal `marks` and the `analyzed` stack of the solver are taken out of the
solver while they are changed (C uses `solver->marks` and `solver->analyzed`).
-/

namespace LeanKissat
namespace Closure

/-! ### Litpair stacks -/

/-- The flat pair stack of `flush_large_watches` as `litpairs`. -/
def toPairs (irr : U32Vec) : Array (Lit × Lit) :=
  (List.range (irr.size / 2)).foldl (fun acc i => acc.push (irr.get! (2 * i), irr.get! (2 * i + 1))) #[]

/-- `litpairs` as the flat pair stack of `kissat_resume_sparse_mode`. -/
def ofPairs (ps : Array (Lit × Lit)) : U32Vec :=
  ps.foldl (fun acc p => (acc.push p.1).push p.2) U32Vec.empty

/-- `unmark_all` (congruence.c). -/
def unmarkAll (marked : U32Vec) (marks : ByteArray) : ByteArray :=
  (List.range marked.size).foldl (fun m i => m.set! (marked.get! i).toNat 0) marks

end Closure

namespace Solver

/-- `kissat_flush_all_connected` (watch.c): the watch lists of all literals are released. -/
def flushAllConnected (s : Solver) : Solver :=
  let wss := s.watches
  let s := { s with watches := #[] }
  { s with watches := (List.range (2 * s.vars.toNat)).foldl (fun w l => w.set! l WVec.empty) wss }

/-- `kissat_enter_dense_mode (solver, &binaries)` (dense.c). -/
def enterDenseModeIrr (s : Solver) : U32Vec × Solver :=
  let (irr, s) := s.flushLargeWatchesIrredundant
  (irr, { s with watching := false })

end Solver

namespace Closure

/-- Port of `reset_closure` (congruence.c): the remaining trail is flushed. -/
def resetClosure (s : Solver) : Solver :=
  if !s.inconsistent && s.asg.unflushed != 0 then s.flushTrail else s

/-- Port of `reset_repr` (congruence.c): the number of unassigned variables with a different
  representative. -/
def resetRepr (c : Closure) (s : Solver) : Nat :=
  (List.range s.vars.toNat).foldl (fun res idx =>
    let lit := LIT (UInt32.ofNat idx)
    if s.value lit == 0 && c.repr[lit.toNat]! != lit then res + 1 else res) 0

/-! ### `extract_binaries` -/

/-- `less_litpair` (congruence.c). -/
@[inline] def lessLitpair (p q : Lit × Lit) : Bool :=
  if p.1 < q.1 then true else if p.1 > q.1 then false else p.2 < q.2

theorem lessLitpair_asymm : Sorting.Asymm lessLitpair := by
  intro p q h
  unfold lessLitpair at h ⊢
  by_cases h1 : p.1 < q.1
  · simp [h1, UInt32.lt_asymm h1]
  · by_cases h2 : q.1 < p.1
    · simp [h1, h2] at h
    · simp only [h1, h2, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
      exact UInt32.lt_asymm h

theorem lessSnd_asymm : Sorting.Asymm (fun a b : Lit × Lit => a.2 < b.2) := by
  intro a b h
  simp only [decide_eq_true_eq] at h
  simp only [decide_eq_false_iff_not]
  exact UInt32.lt_asymm h

/-- `rank_litpair` (congruence.c). -/
@[inline] def rankLitpair (p : Lit × Lit) : UInt64 := (p.1.toUInt64 <<< 32) + p.2.toUInt64


/-- The end of the group of pairs with first literal `lit` from position `q`. -/
def groupEnd (bins : Array (Lit × Lit)) (lit : Lit) (q : Nat) : Nat :=
  if q < bins.size then (if bins[q]!.1 == lit then groupEnd bins lit (q + 1) else q) else q
termination_by bins.size - q

theorem groupEnd_ge (bins : Array (Lit × Lit)) (lit : Lit) (q : Nat) : q ≤ groupEnd bins lit q := by
  rw [groupEnd]
  split
  · split
    · have := groupEnd_ge bins lit (q + 1); omega
    · exact Nat.le_refl _
  · exact Nat.le_refl _
termination_by bins.size - q

theorem groupEnd_le (bins : Array (Lit × Lit)) (lit : Lit) (q : Nat) (h : q ≤ bins.size) :
    groupEnd bins lit q ≤ bins.size := by
  rw [groupEnd]
  split
  · split
    · exact groupEnd_le bins lit (q + 1) (by omega)
    · exact h
  · exact h
termination_by bins.size - q

/-- Sorting a group of `extract_binaries` keeps the size. -/
theorem sortGroup_size (bins : Array (Lit × Lit)) (p q : Nat) (hq : q ≤ bins.size) :
    (if q - p < 32 then Sorting.sortArrayRange (fun a b => a.2 < b.2) lessSnd_asymm bins p q hq
      else Radix.radixSortArrayRange32 (fun a => a.2) bins p q).size = bins.size := by
  split
  · exact Sorting.sortArrayRange_size _ _ _ _ _ _
  · exact Radix.radixSortCore_size _ _ _ _ _

/-- The sorting loop of `extract_binaries` (congruence.c) over the `n` pairs (`hn`): every group of
  pairs with the same first literal is sorted by the second literal, and its offset and size are
  recorded. -/
def sortGroups (n : Nat) (bins : Array (Lit × Lit)) (hn : n ≤ bins.size) (p : Nat) (offs : Array (Nat × Nat)) :
    Array (Lit × Lit) × Array (Nat × Nat) :=
  if hp : p < n then
    let lit := bins[p]!.1
    let q := groupEnd bins lit (p + 1)
    have hq : q ≤ bins.size := groupEnd_le bins lit (p + 1) (by omega)
    let size := q - p
    let sorted := if size < 32 then Sorting.sortArrayRange (fun a b => a.2 < b.2) lessSnd_asymm bins p q hq
      else Radix.radixSortArrayRange32 (fun a => a.2) bins p q
    sortGroups n sorted (Nat.le_trans hn (Nat.le_of_eq (sortGroup_size bins p q hq).symm)) q (offs.set! lit.toNat (p, size))
  else (bins, offs)
termination_by n - p
decreasing_by have := groupEnd_ge bins bins[p]!.1 (p + 1); omega

/-- The binary search of `find_binary` (congruence.c) in `[l, r)`. -/
def binSearch (bins : Array (Lit × Lit)) (other : Lit) (l r : Nat) : Bool :=
  if h : l < r then
    let m := (l + r) / 2
    let tmp := bins[m]!.2
    if tmp < other then binSearch bins other (m + 1) r
    else if tmp > other then binSearch bins other l m
    else true
  else false
termination_by r - l

/-- Port of `find_binary` (congruence.c). -/
def findBinary (bins : Array (Lit × Lit)) (offs : Array (Nat × Nat)) (lit other : Lit) : Bool :=
  let (lit, other) := if lit > other then (other, lit) else (lit, other)
  let (offset, size) := offs[lit.toNat]!
  binSearch bins other offset (offset + size)

/-- The candidate of the clause loop of `extract_binaries` (congruence.c) for a live clause: for
  an irredundant ternary clause with three unassigned literals one of which is strengthened by a
  saved binary clause, the binary clause of the two other literals. -/
def ebCand (bins : Array (Lit × Lit)) (offs : Array (Nat × Nat)) (s : Solver) (d : Ref) :
    Option (Lit × Lit) :=
  let a := s.arena
  if a.redundant d then none
  else if a.size d != 3 then none
  else
    let la := a.lit d 0
    let lb := a.lit d 1
    let lc := a.lit d 2
    if s.value la != 0 || s.value lb != 0 || s.value lc != 0 then none
    else
      let fb := findBinary bins offs
      if fb (NOT la) lb || fb (NOT la) lc then some (lb, lc)
      else if fb (NOT lb) la || fb (NOT lb) lc then some (la, lc)
      else if fb (NOT lc) la || fb (NOT lc) lb then some (la, lb)
      else none

/-- The certificate of the clause loop of `extract_binaries` (erased): the ones of the added
  binary clauses. -/
def EbPre (bins : Array (Lit × Lit)) (offs : Array (Nat × Nat)) (last : Ref) :
    List Ref → Closure → Solver → Prop
  | [], _, _ => True
  | d :: ds, c, s => EbPre bins offs last ds c s ∧
    (¬ s.arena.garbage d = true → ∀ l k, ebCand bins offs s d = some (l, k) → (!findBinary bins offs l k) = true →
      AbcPre s l k ∧ ∀ h, EbPre bins offs last ds (c.addBinaryClause s l k h).1 (c.addBinaryClause s l k h).2)

/-- The clause loop of `extract_binaries` (congruence.c): the number of added binary clauses. -/
def ebLoop (bins : Array (Lit × Lit)) (offs : Array (Nat × Nat)) (last : Ref) :
    (ds : List Ref) → (c : Closure) → (s : Solver) → Nat → EbPre bins offs last ds c s → Closure × Solver × Nat
  | [], c, s, n, _ => (c, s, n)
  | d :: ds, c, s, n, h =>
    if hg : s.arena.garbage d then ebLoop bins offs last ds c s n h.1
    else if last != INVALID_REF && d > last then (c, s, n)
    else
      match hl : ebCand bins offs s d with
      | none => ebLoop bins offs last ds c s n h.1
      | some (l, k) =>
        if hf : !findBinary bins offs l k then
          have h' := h.2 hg l k hl hf
          let r := c.addBinaryClause s l k h'.1
          ebLoop bins offs last ds r.1 r.2 (n + 1) (h'.2 h'.1)
        else ebLoop bins offs last ds c s n h.1

/-- The deduplication loop of `extract_binaries` (congruence.c) over the sorted added pairs from
  position `p`: the kept pairs and the solver with the duplicates deleted. -/
def dedupLoop (bins : Array (Lit × Lit)) (added p : Nat) (kept : Array (Lit × Lit)) (prev : Lit × Lit)
    (s : Solver) : Array (Lit × Lit) × Solver :=
  if p < bins.size then
    let pair := bins[p]!
    if p == added || pair.1 != prev.1 || pair.2 != prev.2 then
      dedupLoop bins added (p + 1) (kept.push pair) pair s
    else
      -- INC (duplicated) is local
      dedupLoop bins added (p + 1) kept prev (s.deleteBinary pair.1 pair.2)
  else (kept, s)
termination_by bins.size - p

/-- The certificate of `extract_binaries` (erased). -/
def ExtractBinPre (c : Closure) (s : Solver) : Prop :=
  ¬ (s.options.congruencebinaries == 0) = true →
    let g := sortGroups c.binaries.size c.binaries (Nat.le_refl _) 0 (Array.replicate (2 * s.vars.toNat) (0, 0))
    EbPre g.1 g.2 s.lastIrredundant (s.arena.clauseRefsFrom 0).toList { c with binaries := g.1 } s

/-- Port of `extract_binaries` (congruence.c). C asserts `after - before == extracted`: every
  strengthened binary clause is pushed (its literals are unassigned, distinct and not
  complementary, and no unit is learned), so the pushed pairs are the last `extracted` ones. -/
def extractBinaries (c : Closure) (s : Solver) (h : ExtractBinPre c s) : Closure × Solver :=
  if hb : s.options.congruencebinaries == 0 then (c, s)
  else
    let g := sortGroups c.binaries.size c.binaries (Nat.le_refl _) 0 (Array.replicate (2 * s.vars.toNat) (0, 0))
    let bins := g.1
    let offs := g.2
    let c := { c with binaries := bins }
    let before := bins.size
    let r := ebLoop bins offs s.lastIrredundant (s.arena.clauseRefsFrom 0).toList c s 0 (h hb)
    let c := r.1
    let s := r.2.1
    let extracted := r.2.2
    let all := Radix.radixSortArrayRange64 rankLitpair c.binaries before (before + extracted)
    let (kept, s) := dedupLoop all before before (all.extract 0 before) (INVALID_LIT, INVALID_LIT) s
    -- ADD (congruent_binaries, extracted - duplicated) is a STATISTIC
    ({ c with binaries := kept }, s)

/-! ### AND gate extraction -/

/-- Port of `init_and_gate_extraction` (congruence.c). -/
def initAndGateExtraction (c : Closure) (s : Solver) : Closure × Solver :=
  let lits := 2 * s.vars.toNat
  let (neg, s) := c.binaries.foldl (fun (acc : Array Nat × Solver) pair =>
    let (neg, s) := acc
    let neg := neg.modify (NOT pair.1).toNat (· + 1)
    let neg := neg.modify (NOT pair.2).toNat (· + 1)
    (neg, s.watchBinary pair.1 pair.2)) (Array.replicate lits 0, s)
  ({ c with negbincount := neg }, s)

/-- The marking loop of `find_first_and_gate` (congruence.c) over the watches of `NOT lhs`: the
  number of matched literals. -/
def ffaLoop (ws : WVec) (p : Nat) (marks : ByteArray) (marked : U32Vec) (matched : Nat) :
    ByteArray × U32Vec × Nat :=
  if p < ws.size then
    let other := watchLit (ws.get! p)
    let tmp := marks.get! other.toNat
    if tmp != 0 then
      ffaLoop ws (p + 1) (marks.set! other.toNat (tmp ||| 2)) (marked.push other) (matched + 1)
    else ffaLoop ws (p + 1) marks marked matched
  else (marks, marked, matched)
termination_by ws.size - p

/-- The certificate of `find_first_and_gate` (erased). -/
def FfaPre (c : Closure) (s : Solver) (lhs : Lit) : Prop :=
  let r := ffaLoop (s.watchesOf (NOT lhs)) 0 s.marks s.analyzed 0
  ¬ r.2.2 < c.lits.size - 1 → NewAndPre c { s with marks := r.1, analyzed := r.2.1 } lhs

/-- Port of `find_first_and_gate` (congruence.c). -/
def findFirstAndGate (c : Closure) (s : Solver) (lhs : Lit) (h : FfaPre c s lhs) :
    Option Nat × Closure × Solver :=
  let notLhs := NOT lhs
  let arity := c.lits.size - 1
  let marks := s.marks
  let marked := s.analyzed
  let s := { s with marks := .empty, analyzed := .empty }
  let r := ffaLoop (s.watchesOf notLhs) 0 marks marked 0
  let s := { s with marks := r.1, analyzed := r.2.1 }
  if hm : r.2.2 < arity then (none, c, s)
  else c.newAndGate s lhs (h hm)

/-- The matching loop of `find_remaining_and_gate` (congruence.c). -/
def fraLoop (ws : WVec) (p : Nat) (marks : ByteArray) (matched : Nat) : ByteArray × Nat :=
  if p < ws.size then
    let other := watchLit (ws.get! p)
    let mark := marks.get! other.toNat
    if mark == 0 then fraLoop ws (p + 1) marks matched
    else if mark &&& 2 == 0 then fraLoop ws (p + 1) marks (matched + 1)
    else fraLoop ws (p + 1) (marks.set! other.toNat (mark ||| 4)) (matched + 1)
  else (marks, matched)
termination_by ws.size - p

/-- The compaction loop of `find_remaining_and_gate` (congruence.c) over the marked literals. -/
def fraCompact (notLhs : Lit) (marked : U32Vec) (p : Nat) (kept : U32Vec) (marks : ByteArray) :
    U32Vec × ByteArray :=
  if p < marked.size then
    let lit := marked.get! p
    if lit == notLhs then fraCompact notLhs marked (p + 1) kept (marks.set! notLhs.toNat 1)
    else
      let mark := marks.get! lit.toNat
      if mark &&& 4 != 0 then fraCompact notLhs marked (p + 1) (kept.push lit) (marks.set! lit.toNat 3)
      else fraCompact notLhs marked (p + 1) kept (marks.set! lit.toNat 1)
  else (kept, marks)
termination_by marked.size - p

/-- The certificate of `find_remaining_and_gate` (erased). -/
def FraPre (c : Closure) (s : Solver) (lhs : Lit) : Prop :=
  ¬ s.marks.get! (NOT lhs).toNat < 2 →
    let r := fraLoop (s.watchesOf (NOT lhs)) 0 s.marks 0
    let k := fraCompact (NOT lhs) s.analyzed 0 U32Vec.empty r.1
    ¬ r.2 < c.lits.size - 1 → NewAndPre c { s with marks := k.2, analyzed := k.1 } lhs

/-- Port of `find_remaining_and_gate` (congruence.c). -/
def findRemainingAndGate (c : Closure) (s : Solver) (lhs : Lit) (h : FraPre c s lhs) :
    Option Nat × Closure × Solver :=
  let notLhs := NOT lhs
  if h1 : s.marks.get! notLhs.toNat < 2 then (none, c, s)
  else
    let arity := c.lits.size - 1
    let marks := s.marks
    let marked := s.analyzed
    let s := { s with marks := .empty, analyzed := .empty }
    let r := fraLoop (s.watchesOf notLhs) 0 marks 0
    let k := fraCompact notLhs marked 0 U32Vec.empty r.1
    let s := { s with marks := k.2, analyzed := k.1 }
    if hm : r.2 < arity then (none, c, s)
    else c.newAndGate s lhs (h h1 hm)

/-- `smaller_negated_bin_count` (congruence.c). -/
@[inline] def smallerNegBinCount (neg : Array Nat) (a b : Lit) : Bool :=
  let x := neg[a.toNat]!
  let y := neg[b.toNat]!
  if x < y then true else if x > y then false else a < b

theorem smallerNegBinCount_asymm (neg : Array Nat) : Sorting.Asymm (smallerNegBinCount neg) := by
  intro a b h
  unfold smallerNegBinCount at h ⊢
  by_cases h1 : neg[a.toNat]! < neg[b.toNat]!
  · simp [h1, Nat.lt_asymm h1]
  · by_cases h2 : neg[b.toNat]! < neg[a.toNat]!
    · simp [h1, h2] at h
    · simp only [h1, h2, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
      exact UInt32.lt_asymm h

/-- The literal loop of `extract_and_gates_with_base_clause` (congruence.c): `none` if the clause
  is skipped (`some true` if it is marked as garbage), otherwise the candidate literals and the
  maximum negated binary count. -/
def eaLits (s : Solver) (neg : Array Nat) (sizeLimit : Nat) (a : Arena) (d : Ref) (i n : Nat)
    (lits : Array Lit) (maxCount : Nat) : Option Bool ⊕ (Array Lit × Nat) :=
  if i < n then
    let lit := a.lit d i
    let v := s.value lit
    if vFalse v then eaLits s neg sizeLimit a d (i + 1) n lits maxCount
    else if vTrue v then .inl (some true)
    else if lits.size + 1 > sizeLimit then .inl none
    else
      let count := neg[lit.toNat]!
      if count == 0 then .inl none
      else eaLits s neg sizeLimit a d (i + 1) n (lits.push lit) (if count > maxCount then count else maxCount)
  else .inr (lits, maxCount)
termination_by n - i

/-- The partition loop of `extract_and_gates_with_base_clause` (congruence.c): sets the marks of
  the negated literals and moves the literals with fewer than `arity` negated binary
  occurrences to the front; returns the position of the first remaining literal. -/
def eaPartition (neg : Array Nat) (arity n : Nat) (p : Nat) (lits : Array Lit) (reduced : Nat)
    (marks : ByteArray) : Array Lit × Nat × ByteArray :=
  if p < n then
    let lit := lits[p]!
    let marks := marks.set! (NOT lit).toNat 1
    if neg[lit.toNat]! < arity then
      let lits := if reduced < p then (lits.set! p lits[reduced]!).set! reduced lit else lits
      eaPartition neg arity n (p + 1) lits (reduced + 1) marks
    else eaPartition neg arity n (p + 1) lits reduced marks
  else (lits, reduced, marks)
termination_by n - p

/-- The certificate of the LHS loop of `extract_and_gates_with_base_clause` (erased). -/
def LhsPre (lits : Array Lit) (d : Ref) (p : Nat) (first : Bool) (c : Closure) (s : Solver) : Prop :=
  p < lits.size → ¬ s.inconsistent = true → ¬ s.arena.garbage d = true →
    (first = true → FfaPre c s lits[p]! ∧
      ∀ h, LhsPre lits d (p + 1) false (c.findFirstAndGate s lits[p]! h).2.1 (c.findFirstAndGate s lits[p]! h).2.2) ∧
    (¬ first = true → ¬ (s.analyzed.size == 0) = true → FraPre c s lits[p]! ∧
      ∀ h, LhsPre lits d (p + 1) false (c.findRemainingAndGate s lits[p]! h).2.1
        (c.findRemainingAndGate s lits[p]! h).2.2)
termination_by lits.size - p

/-- The LHS loop of `extract_and_gates_with_base_clause` (congruence.c). -/
def eaLhsLoop (lits : Array Lit) (d : Ref) (p : Nat) (first : Bool) (c : Closure) (s : Solver)
    (h : LhsPre lits d p first c s) : Closure × Solver :=
  have h := (LhsPre.eq_1 _ _ _ _ _ _).mp h
  if hp : p < lits.size then
    if hi : s.inconsistent then (c, s)
    else if hg : s.arena.garbage d then (c, s)
    else
      let lhs := lits[p]!
      if hf : first then
        have h' := (h hp hi hg).1 hf
        let r := c.findFirstAndGate s lhs h'.1
        eaLhsLoop lits d (p + 1) false r.2.1 r.2.2 (h'.2 h'.1)
      else if ha : s.analyzed.size == 0 then (c, s)
      else
        have h' := (h hp hi hg).2 hf ha
        let r := c.findRemainingAndGate s lhs h'.1
        eaLhsLoop lits d (p + 1) false r.2.1 r.2.2 (h'.2 h'.1)
  else (c, s)
termination_by lits.size - p

/-- The candidate literals of `extract_and_gates_with_base_clause` (congruence.c) after the
  partition and the sorting, the position of the first one after the reduced ones and the marks. -/
def eaCands (neg : Array Nat) (lits : Array Lit) (marks : ByteArray) : Array Lit × Nat × ByteArray :=
  let arity := lits.size - 1
  let p := eaPartition neg arity lits.size 0 lits 0 marks
  (Sorting.sortArrayRange (smallerNegBinCount neg) (smallerNegBinCount_asymm neg) p.1 p.2.1 p.1.size
    (Nat.le_refl _), p.2.1, p.2.2)

/-- The certificate of `extract_and_gates_with_base_clause` (erased). -/
def EabPre (c : Closure) (s : Solver) (d : Ref) : Prop :=
  let sizeLimit := min s.options.congruenceandarity MAX_ARITY + 1
  ∀ lits maxCount, eaLits s c.negbincount sizeLimit s.arena d 0 (s.arena.size d).toNat #[] 0 = .inr (lits, maxCount) →
    ¬ lits.size < 3 → ¬ maxCount < lits.size - 1 →
      let e := eaCands c.negbincount lits s.marks
      LhsPre e.1 d e.2.1 true { c with lits := e.1 } { s with marks := e.2.2 }

/-- Port of `extract_and_gates_with_base_clause` (congruence.c). -/
def extractAndGatesWithBaseClause (c : Closure) (s : Solver) (d : Ref) (h : EabPre c s d) :
    Closure × Solver :=
  let arityLimit := min s.options.congruenceandarity MAX_ARITY
  let sizeLimit := arityLimit + 1
  let neg := c.negbincount
  match he : eaLits s neg sizeLimit s.arena d 0 (s.arena.size d).toNat #[] 0 with
  | .inl (some _) => (c, s.markClauseAsGarbage d)
  | .inl none => (c, s)
  | .inr (lits, maxCount) =>
    let size := lits.size
    if h1 : size < 3 then (c, s)
    else
      let arity := size - 1
      if h2 : maxCount < arity then (c, s)
      else
        have hl := h lits maxCount he h1 h2
        let marks := s.marks
        let s := { s with marks := .empty }
        let e := eaCands neg lits marks
        let lits := e.1
        let s := { s with marks := e.2.2 }
        let c := { c with lits := lits }
        let r := eaLhsLoop lits d e.2.1 true c s hl
        let c := r.1
        let s := r.2
        let marks := s.marks
        let s := { s with marks := .empty }
        let marks := c.lits.foldl (fun m lit => m.set! (NOT lit).toNat 0) marks
        (c, { s with marks := marks, analyzed := s.analyzed.clear })

/-- The certificate of the clause loop of `extract_and_gates` (erased). -/
def EagPre (last : Ref) : List Ref → Closure → Solver → Prop
  | [], _, _ => True
  | d :: ds, c, s =>
    ¬ s.terminationFlagged = true → ¬ s.inconsistent = true → ¬ (last != INVALID_REF && d > last) = true →
      EagPre last ds c s ∧ (¬ s.arena.redundant d = true → ¬ s.arena.garbage d = true →
        EabPre c s d ∧ ∀ h, EagPre last ds (c.extractAndGatesWithBaseClause s d h).1
          (c.extractAndGatesWithBaseClause s d h).2)

/-- The clause loop of `extract_and_gates` (congruence.c). -/
def eagLoop (last : Ref) : (ds : List Ref) → (c : Closure) → (s : Solver) → EagPre last ds c s → Closure × Solver
  | [], c, s, _ => (c, s)
  | d :: ds, c, s, h =>
    if h1 : s.terminationFlagged then (c, s)
    else if h2 : s.inconsistent then (c, s)
    else if h3 : last != INVALID_REF && d > last then (c, s)
    else if h4 : s.arena.redundant d then eagLoop last ds c s (h h1 h2 h3).1
    else if h5 : s.arena.garbage d then eagLoop last ds c s (h h1 h2 h3).1
    else
      have h' := (h h1 h2 h3).2 h4 h5
      let r := c.extractAndGatesWithBaseClause s d h'.1
      eagLoop last ds r.1 r.2 (h'.2 h'.1)

/-- The certificate of `extract_and_gates` (erased). -/
def AndPre (c : Closure) (s : Solver) : Prop :=
  ¬ (s.options.congruenceands == 0) = true →
    let r := c.initAndGateExtraction s
    EagPre r.2.lastIrredundant (r.2.arena.clauseRefsFrom 0).toList r.1 r.2

/-- Port of `extract_and_gates` (congruence.c) with `reset_and_gate_extraction`. -/
def extractAndGates (c : Closure) (s : Solver) (h : AndPre c s) : Closure × Solver :=
  if h1 : s.options.congruenceands == 0 then (c, s)
  else
    let r := c.initAndGateExtraction s
    let e := eagLoop r.2.lastIrredundant (r.2.arena.clauseRefsFrom 0).toList r.1 r.2 (h h1)
    ({ e.1 with negbincount := #[] }, e.2.flushAllConnected)

/-! ### XOR gate extraction -/

/-- The size check of `init_xor_gate_extraction` (congruence.c) over the literals of `d` from
  `i`: `none` if the clause has more than `sizeLimit` unassigned literals, `some none` if it is
  satisfied, otherwise `some (some size)`. -/
def xorSize (s : Solver) (a : Arena) (d : Ref) (sizeLimit : Nat) (i n size : Nat) : Option (Option Nat) :=
  if i < n then
    let v := s.value (a.lit d i)
    if vFalse v then xorSize s a d sizeLimit (i + 1) n size
    else if vTrue v then some none
    else if size == sizeLimit then none
    else xorSize s a d sizeLimit (i + 1) n (size + 1)
  else some (some size)
termination_by n - i

/-- `largecount[lit]++` for the unassigned literals of `d`. -/
def countUnassigned (s : Solver) (a : Arena) (d : Ref) (counts : Array Nat) : Array Nat :=
  (List.range (a.size d).toNat).foldl (fun counts i =>
    let lit := a.lit d i
    if s.value lit == 0 then counts.modify lit.toNat (· + 1) else counts) counts

/-- The counting loop of `init_xor_gate_extraction` (congruence.c) over all clauses. -/
def xorCount (last : Ref) (sizeLimit : Nat) :
    List Ref → Solver → Array Nat → Array Ref → Solver × Array Nat × Array Ref
  | [], s, counts, cands => (s, counts, cands)
  | d :: ds, s, counts, cands =>
    let a := s.arena
    if a.garbage d then xorCount last sizeLimit ds s counts cands
    else if last != INVALID_REF && d > last then (s, counts, cands)
    else if a.redundant d then xorCount last sizeLimit ds s counts cands
    else
      match xorSize s a d sizeLimit 0 (a.size d).toNat 0 with
      | some none => xorCount last sizeLimit ds (s.markClauseAsGarbage d) counts cands
      | none => xorCount last sizeLimit ds s counts cands
      | some (some size) =>
        if size < 3 then xorCount last sizeLimit ds s counts cands
        else xorCount last sizeLimit ds s (countUnassigned s a d counts) (cands.push d)

/-- One counting round of `init_xor_gate_extraction` (congruence.c): the remaining candidates,
  the new counts and the number of removed candidates. -/
def xorRound (s : Solver) (counts : Array Nat) (cands : Array Ref) (i : Nat) (kept : Array Ref)
    (newCounts : Array Nat) (removed : Nat) : Array Ref × Array Nat × Nat :=
  if i < cands.size then
    let d := cands[i]!
    let a := s.arena
    let n := (a.size d).toNat
    let size := (List.range n).foldl (fun k j => if s.value (a.lit d j) == 0 then k + 1 else k) 0
    let arity := size - 1
    let needed := 1 <<< (arity - 1)
    if (List.range n).any (fun j => counts[(a.lit d j).toNat]! < needed) then
      xorRound s counts cands (i + 1) kept newCounts (removed + 1)
    else xorRound s counts cands (i + 1) (kept.push d) (countUnassigned s a d newCounts) removed
  else (kept, newCounts, removed)
termination_by cands.size - i

/-- The counting rounds of `init_xor_gate_extraction` (congruence.c) from round `round`. -/
def xorRounds (s : Solver) (lits rounds round : Nat) (counts : Array Nat) (cands : Array Ref) :
    Array Nat × Array Ref :=
  if round ≤ rounds then
    let (cands, counts, removed) := xorRound s counts cands 0 #[] (Array.replicate lits 0) 0
    if removed == 0 then (counts, cands)
    else xorRounds s lits rounds (round + 1) counts cands
  else (counts, cands)
termination_by rounds + 1 - round

/-- Port of `init_xor_gate_extraction` (congruence.c): the candidate clauses. -/
def initXorGateExtraction (c : Closure) (s : Solver) : Array Ref × Closure × Solver :=
  let sizeLimit := s.options.congruencexorarity + 1
  let lits := 2 * s.vars.toNat
  let (s, counts, cands) := xorCount s.lastIrredundant sizeLimit (s.arena.clauseRefsFrom 0).toList s
    (Array.replicate lits 0) #[]
  let (counts, cands) := xorRounds s lits s.options.congruencexorcounts 1 counts cands
  let s := cands.foldl (fun s d => s.connectClause d) s
  (cands, { c with largecount := counts }, s)

/-- `parity_lits` (congruence.c). -/
def parityLits (lits : Array Lit) : Bool :=
  lits.foldl (fun p lit => p != NEGATED lit) false

/-- The carry loop of `inc_lits` (congruence.c). -/
def incLoop (n : Nat) (lits : Array Lit) (i : Nat) : Array Lit :=
  if i < n then
    let notLit := NOT lits[i]!
    let lits := lits.set! i notLit
    if !NEGATED notLit then incLoop n lits (i + 1) else lits
  else lits
termination_by n - i

/-- Port of `inc_lits` (congruence.c). -/
@[inline] def incLits (lits : Array Lit) : Array Lit := incLoop lits.size lits 0

theorem incLoop_size (n : Nat) (lits : Array Lit) (i : Nat) : (incLoop n lits i).size = lits.size := by
  rw [incLoop]
  split
  · dsimp only
    split
    · rw [incLoop_size]; simp
    · simp
  · rfl
termination_by n - i

theorem incLits_size (lits : Array Lit) : (incLits lits).size = lits.size := incLoop_size _ _ _

theorem negated_not (l : Lit) : NEGATED (NOT l) = !NEGATED l := by
  unfold NEGATED NOT
  by_cases h : l &&& 1 = 0
  · have e : (l ^^^ 1) &&& 1 = 1 := by revert h; bv_k
    rw [e, h]; decide
  · have e1 : l &&& 1 = 1 := by revert h; bv_k
    have e : (l ^^^ 1) &&& 1 = 0 := by revert h; bv_k
    rw [e, e1]; decide

/-- The carry loop does not change the literals before `i`. -/
theorem incLoop_below (n : Nat) (lits : Array Lit) (i j : Nat) (hj : j < i) :
    (incLoop n lits i)[j]! = lits[j]! := by
  rw [incLoop]
  split
  · dsimp only
    split
    · rw [incLoop_below n _ (i + 1) j (by omega), Array.getElem!_set!_ne _ _ _ _ (by omega)]
    · rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]
  · rfl
termination_by n - i

/-- `inc_lits` flips the first literal. -/
theorem incLits_first (lits : Array Lit) (h : 0 < lits.size) : (incLits lits)[0]! = NOT lits[0]! := by
  unfold incLits
  rw [incLoop, ite_eq_left h]
  dsimp only
  split
  · rw [incLoop_below _ _ 1 0 (by omega), Array.getElem!_set!_self _ _ _ h]
  · rw [Array.getElem!_set!_self _ _ _ h]

/-- Without a carry `inc_lits` only flips the first literal. -/
theorem incLits_nocarry (lits : Array Lit) (h : 0 < lits.size) (hn : NEGATED lits[0]! = false) :
    incLits lits = lits.set! 0 (NOT lits[0]!) := by
  unfold incLits
  rw [incLoop, ite_eq_left h]
  dsimp only
  rw [negated_not, hn]
  rfl

theorem parity_foldl_not (rest : List Lit) (b : Bool) :
    rest.foldl (fun p lit => p != NEGATED lit) (!b) = !(rest.foldl (fun p lit => p != NEGATED lit) b) := by
  induction rest generalizing b with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [← ih]
    cases b <;> cases NEGATED x <;> rfl

/-- Flipping the first literal flips the parity. -/
theorem parityLits_flip (lits : Array Lit) (h : 0 < lits.size) :
    parityLits (lits.set! 0 (NOT lits[0]!)) = !parityLits lits := by
  unfold parityLits
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_set!]
  rcases lits with ⟨l⟩
  cases l with
  | nil => simp at h
  | cons x rest =>
    have hx : (Array.mk (x :: rest))[0]! = x := by
      rw [getElem!_pos (Array.mk (x :: rest)) 0 h]; rfl
    rw [hx]
    simp only [List.set_cons_zero, List.foldl_cons]
    rw [negated_not]
    cases hx : NEGATED x
    · simp only [Bool.not_false, Bool.false_bne]
      rw [show true = !false from rfl, parity_foldl_not]
    · simp only [Bool.not_true, Bool.false_bne]
      rw [show true = !false from rfl, parity_foldl_not, Bool.not_not]

/-- The measure of `incToParity`. -/
def parityMeasure (negated : Bool) (lits : Array Lit) : Nat :=
  if parityLits lits != negated then (if NEGATED lits[0]! then 2 else 1) else 0

theorem parityMeasure_lt (negated : Bool) (lits : Array Lit) (h : 0 < lits.size)
    (hp : (parityLits lits != negated) = true) :
    parityMeasure negated (incLits lits) < parityMeasure negated lits := by
  have e1 : parityMeasure negated lits = (if NEGATED lits[0]! then 2 else 1) := by
    unfold parityMeasure; rw [ite_eq_left hp]
  rw [e1]
  cases hn : NEGATED lits[0]!
  · have : parityMeasure negated (incLits lits) = 0 := by
      unfold parityMeasure
      rw [incLits_nocarry lits h hn, parityLits_flip lits h]
      have : ((!parityLits lits) != negated) = false := by
        revert hp; cases parityLits lits <;> cases negated <;> decide
      rw [this]; rfl
    rw [this]; decide
  · have hf : NEGATED (incLits lits)[0]! = false := by rw [incLits_first lits h, negated_not, hn]; rfl
    have : parityMeasure negated (incLits lits) ≤ 1 := by
      unfold parityMeasure; rw [hf]; split <;> simp
    show parityMeasure negated (incLits lits) < 2
    omega

/-- `while (parity_lits (solver, lits) != negated) inc_lits (solver, lits)`: at most two
  increments (after the first the first literal is positive, and then one increment flips the
  parity). -/
def incToParity (negated : Bool) (lits : Array Lit) (h : 0 < lits.size) : Array Lit :=
  if hp : parityLits lits != negated then
    incToParity negated (incLits lits) (by rw [incLits_size]; exact h)
  else lits
termination_by parityMeasure negated lits
decreasing_by exact parityMeasure_lt negated lits h hp

theorem incToParity_size (negated : Bool) (lits : Array Lit) (h : 0 < lits.size) :
    (incToParity negated lits h).size = lits.size := by
  rw [incToParity]
  split
  · rw [incToParity_size, incLits_size]
  · rfl
termination_by parityMeasure negated lits
decreasing_by rename_i hp; exact parityMeasure_lt negated lits h hp

/-- The scan of a candidate clause in `find_large_xor_side_clause` (congruence.c): `none` if the
  clause is satisfied, otherwise whether all its unassigned literals are marked. -/
def xorSideScan (s : Solver) (marks : ByteArray) (a : Arena) (d : Ref) (i n : Nat) : Option Bool :=
  if i < n then
    let other := a.lit d i
    let v := s.value other
    if vFalse v then xorSideScan s marks a d (i + 1) n
    else if vTrue v then none
    else if marks.get! other.toNat != 0 then xorSideScan s marks a d (i + 1) n
    else some false
  else some true
termination_by n - i

/-- The watch loop of `find_large_xor_side_clause` (congruence.c). -/
def xorSideLoop (ws : WVec) (sizeLits : Nat) (marks : ByteArray) (p : Nat) (s : Solver) :
    Option Ref × Solver :=
  if p < ws.size then
    let w := ws.get! p
    if watchIsBinary w then (none, s)
    else
      let d := watchRef w
      let a := s.arena
      if a.garbage d then xorSideLoop ws sizeLits marks (p + 1) s
      else if (a.size d).toNat < sizeLits then xorSideLoop ws sizeLits marks (p + 1) s
      else
        match xorSideScan s marks a d 0 (a.size d).toNat with
        | none => xorSideLoop ws sizeLits marks (p + 1) (s.markClauseAsGarbage d)
        | some true => (some d, s)
        | some false => xorSideLoop ws sizeLits marks (p + 1) s
  else (none, s)
termination_by ws.size - p

/-- Port of `find_large_xor_side_clause` (congruence.c). -/
def findLargeXorSideClause (c : Closure) (s : Solver) (lits : Array Lit) : Option Ref × Solver :=
  let marks := s.marks
  let s := { s with marks := .empty }
  let (marks, least, _) := lits.foldl (fun (acc : ByteArray × Lit × Nat) lit =>
    let (marks, least, count) := acc
    let marks := marks.set! lit.toNat 1
    let k := c.largecount[lit.toNat]!
    if k >= count then (marks, least, count) else (marks, lit, k)) (marks, INVALID_LIT, UINT_MAX.toNat)
  let (res, s) := xorSideLoop (s.watchesOf least) lits.size marks 0 s
  let marks := lits.foldl (fun m lit => m.set! lit.toNat 0) marks
  (res, { s with marks := marks })

/-- The literal loop of `extract_xor_gates_with_base_clause` (congruence.c): `none` if the
  clause is skipped (`some true` if it is satisfied), otherwise the literals and `negated`. -/
def xbLits (s : Solver) (sizeLimit : Nat) (a : Arena) (d : Ref) (i n : Nat) (lits : Array Lit)
    (largest : Lit) (negated : Bool) : Option Bool ⊕ (Array Lit × Bool) :=
  if i < n then
    let lit := a.lit d i
    let v := s.value lit
    if vFalse v then xbLits s sizeLimit a d (i + 1) n lits largest negated
    else if vTrue v then .inl (some true)
    else if lits.size == sizeLimit then .inl none
    else
      let first := lits.size == 0
      if !first && lit > largest && NEGATED largest then .inl none
      else
        let largest := if first || lit > largest then lit else largest
        if NEGATED lit && lit < largest then .inl none
        else if NEGATED lit && negated then .inl none
        else
          let negated := negated || NEGATED lit
          xbLits s sizeLimit a d (i + 1) n (lits.push lit) largest negated
  else .inr (lits, negated)
termination_by n - i

/-- The side clause loop of `extract_xor_gates_with_base_clause` (congruence.c) for
  `i = k, …, end - 1`: the literals, or `none` if a side clause is missing. -/
def xbSideLoop (c : Closure) (negated : Bool) (stop : Nat) (k : Nat) (lits : Array Lit)
    (h : 0 < lits.size) (s : Solver) : Option (Array Lit) × Solver :=
  if k < stop then
    let lits' := if k != 0 then incToParity negated lits h else lits
    have h' : 0 < lits'.size := by
      simp only [lits']; split
      · rw [incToParity_size]; exact h
      · exact h
    if k != 0 then
      match c.findLargeXorSideClause s lits' with
      | (none, s) => (none, s)
      | (some _, s) => xbSideLoop c negated stop (k + 1) (incLits lits') (by rw [incLits_size]; exact h') s
    else xbSideLoop c negated stop (k + 1) (incLits lits') (by rw [incLits_size]; exact h') s
  else (some lits, s)
termination_by stop - k

theorem xbSideLoop_size (c : Closure) (negated : Bool) (stop : Nat) (k : Nat) (lits : Array Lit)
    (h : 0 < lits.size) (s : Solver) (r : Array Lit) (s' : Solver)
    (hr : xbSideLoop c negated stop k lits h s = (some r, s')) : r.size = lits.size := by
  rw [xbSideLoop] at hr
  split at hr
  · dsimp only at hr
    split at hr
    · split at hr
      · cases hr
      · rw [xbSideLoop_size _ _ _ _ _ _ _ _ _ hr, incLits_size]
        exact incToParity_size _ _ _
    · rw [xbSideLoop_size _ _ _ _ _ _ _ _ _ hr, incLits_size]
  · cases hr; rfl
termination_by stop - k

/-- The first negated literal (it exists when the parity is odd). -/
def firstNegated (lits : Array Lit) (p : Nat) : Nat :=
  if p < lits.size then (if NEGATED lits[p]! then p else firstNegated lits (p + 1)) else p
termination_by lits.size - p

/-- The certificate of the gate loop of `extract_xor_gates_with_base_clause` (erased). -/
def XbgPre (negated : Bool) (lits : Array Lit) (i : Nat) (c : Closure) (s : Solver) : Prop :=
  i < lits.size →
    let lhs := if !negated then NOT lits[i]! else lits[i]!
    NewXorPre c s lhs ∧ ∀ h, ¬ (c.newXorGate s lhs h).2.2.inconsistent = true →
      XbgPre negated lits (i + 1) (c.newXorGate s lhs h).2.1 (c.newXorGate s lhs h).2.2
termination_by lits.size - i

/-- The gate loop of `extract_xor_gates_with_base_clause` (congruence.c). -/
def xbGateLoop (negated : Bool) (lits : Array Lit) (i : Nat) (c : Closure) (s : Solver)
    (h : XbgPre negated lits i c s) : Closure × Solver :=
  have h := (XbgPre.eq_1 _ _ _ _ _).mp h
  if hi : i < lits.size then
    let lhs := lits[i]!
    let lhs := if !negated then NOT lhs else lhs
    have h' := h hi
    let r := c.newXorGate s lhs h'.1
    if hc : r.2.2.inconsistent then (r.2.1, r.2.2)
    else xbGateLoop negated lits (i + 1) r.2.1 r.2.2 (h'.2 h'.1 hc)
  else (c, s)
termination_by lits.size - i

/-- The literals of the XOR gates of `extract_xor_gates_with_base_clause` (congruence.c) after all
  side clauses were found: the parity is restored and, for an odd parity, the first negated literal
  is flipped. -/
def xbGateLits (negated : Bool) (lits : Array Lit) (h : 0 < lits.size) : Array Lit :=
  let lits := incToParity negated lits h
  if negated then
    let p := firstNegated lits 0
    lits.set! p (NOT lits[p]!)
  else lits

/-- The certificate of `extract_xor_gates_with_base_clause` (erased). -/
def ExbPre (c : Closure) (s : Solver) (d : Ref) : Prop :=
  let sizeLimit := min s.options.congruencexorarity MAX_ARITY + 1
  ∀ lits negated, xbLits s sizeLimit s.arena d 0 (s.arena.size d).toNat #[] 0 false = .inr (lits, negated) →
    ∀ (hs : ¬ lits.size < 3),
      ¬ (lits.any (fun lit => c.largecount[lit.toNat]! < 1 <<< (lits.size - 1 - 1) ||
        c.largecount[(NOT lit).toNat]! < 1 <<< (lits.size - 1 - 1))) = true →
      ∀ lits' s' (hx : xbSideLoop c negated (1 <<< (lits.size - 1)) 0 lits (by omega) s = (some lits', s')),
        let g := xbGateLits negated lits' (by rw [xbSideLoop_size _ _ _ _ _ _ _ _ _ hx]; omega)
        XbgPre negated g 0 { c with lits := g } s'

/-- Port of `extract_xor_gates_with_base_clause` (congruence.c). -/
def extractXorGatesWithBaseClause (c : Closure) (s : Solver) (d : Ref) (h : ExbPre c s d) :
    Closure × Solver :=
  let arityLimit := min s.options.congruencexorarity MAX_ARITY
  let sizeLimit := arityLimit + 1
  match he : xbLits s sizeLimit s.arena d 0 (s.arena.size d).toNat #[] 0 false with
  | .inl (some _) => (c, s.markClauseAsGarbage d)
  | .inl none => (c, s)
  | .inr (lits, negated) =>
    let size := lits.size
    if hs : size < 3 then (c, s)
    else
      let arity := size - 1
      let needed := 1 <<< (arity - 1)
      if hn : lits.any (fun lit => c.largecount[lit.toNat]! < needed || c.largecount[(NOT lit).toNat]! < needed) then
        (c, s)
      else
        let stop := 1 <<< arity
        match hx : xbSideLoop c negated stop 0 lits (by omega) s with
        | (none, s) => (c, s)
        | (some lits', s') =>
          let lits := xbGateLits negated lits' (by rw [xbSideLoop_size _ _ _ _ _ _ _ _ _ hx]; omega)
          let c := { c with lits := lits }
          xbGateLoop negated lits 0 c s' (h _ _ he hs hn lits' s' hx)

/-- The certificate of the candidate loop of `extract_xor_gates` (erased). -/
def ExgPre (cands : Array Ref) (i : Nat) (c : Closure) (s : Solver) : Prop :=
  i < cands.size → ¬ s.terminationFlagged = true → ¬ s.inconsistent = true →
    (s.arena.garbage cands[i]! = true → ExgPre cands (i + 1) c s) ∧
    (¬ s.arena.garbage cands[i]! = true → ExbPre c s cands[i]! ∧
      ∀ h, ExgPre cands (i + 1) (c.extractXorGatesWithBaseClause s cands[i]! h).1
        (c.extractXorGatesWithBaseClause s cands[i]! h).2)
termination_by cands.size - i

/-- The candidate loop of `extract_xor_gates` (congruence.c). -/
def exgLoop (cands : Array Ref) (i : Nat) (c : Closure) (s : Solver) (h : ExgPre cands i c s) :
    Closure × Solver :=
  have h := (ExgPre.eq_1 _ _ _ _).mp h
  if hi : i < cands.size then
    if h1 : s.terminationFlagged then (c, s)
    else if h2 : s.inconsistent then (c, s)
    else
      let d := cands[i]!
      if hg : s.arena.garbage d then exgLoop cands (i + 1) c s ((h hi h1 h2).1 hg)
      else
        have h' := (h hi h1 h2).2 hg
        let r := c.extractXorGatesWithBaseClause s d h'.1
        exgLoop cands (i + 1) r.1 r.2 (h'.2 h'.1)
  else (c, s)
termination_by cands.size - i

/-- The certificate of `extract_xor_gates` (erased). -/
def XorPre (c : Closure) (s : Solver) : Prop :=
  ¬ (s.options.congruencexors == 0) = true →
    let r := c.initXorGateExtraction s
    ExgPre r.1 0 r.2.1 r.2.2

/-- Port of `extract_xor_gates` (congruence.c) with `reset_xor_gate_extraction`. -/
def extractXorGates (c : Closure) (s : Solver) (h : XorPre c s) : Closure × Solver :=
  if h1 : s.options.congruencexors == 0 then (c, s)
  else
    let r := c.initXorGateExtraction s
    let e := exgLoop r.1 0 r.2.1 r.2.2 (h h1)
    ({ e.1 with largecount := #[] }, e.2.flushAllConnected)

/-! ### ITE gate extraction (`MERGE_CONDITIONAL_EQUIVALENCES`) -/

/-- The size check of `init_ite_gate_extraction` (congruence.c): `none` if the clause has more
  than three unassigned literals, `some none` if it is satisfied, otherwise the number of
  unassigned literals. -/
@[inline] def iteSize (s : Solver) (a : Arena) (d : Ref) : Option (Option Nat) :=
  xorSize s a d 3 0 (a.size d).toNat 0

/-- The counting loop of `init_ite_gate_extraction` (congruence.c). -/
def iteCount (last : Ref) : List Ref → Solver → Array Nat → Array Ref → Solver × Array Nat × Array Ref
  | [], s, counts, ternary => (s, counts, ternary)
  | d :: ds, s, counts, ternary =>
    let a := s.arena
    if a.garbage d then iteCount last ds s counts ternary
    else if last != INVALID_REF && d > last then (s, counts, ternary)
    else if a.redundant d then iteCount last ds s counts ternary
    else
      match iteSize s a d with
      | some none => iteCount last ds (s.markClauseAsGarbage d) counts ternary
      | none => iteCount last ds s counts ternary
      | some (some size) =>
        if size < 3 then iteCount last ds s counts ternary
        else iteCount last ds s (countUnassigned s a d counts) (ternary.push d)

/-- The literal check of the connecting loop of `init_ite_gate_extraction` (congruence.c):
  `none` if a negated literal does not occur, otherwise `twice`, `positive` and `negative`. -/
def iteTwice (s : Solver) (counts : Array Nat) (a : Arena) (d : Ref) (i n : Nat)
    (twice pos neg : Nat) : Option (Nat × Nat × Nat) :=
  if i < n then
    let lit := a.lit d i
    if s.value lit != 0 then iteTwice s counts a d (i + 1) n twice pos neg
    else
      let countNot := counts[(NOT lit).toNat]!
      if countNot == 0 then none
      else
        let count := counts[lit.toNat]!
        let twice := if count > 1 && countNot > 1 then twice + 1 else twice
        if NEGATED lit then iteTwice s counts a d (i + 1) n twice pos (neg + 1)
        else iteTwice s counts a d (i + 1) n twice (pos + 1) neg
  else some (twice, pos, neg)
termination_by n - i

/-- Port of `init_ite_gate_extraction` (congruence.c). -/
def initIteGateExtraction (c : Closure) (s : Solver) : Closure × Solver :=
  let lits := 2 * s.vars.toNat
  let (s, counts, ternary) := iteCount s.lastIrredundant (s.arena.clauseRefsFrom 0).toList s
    (Array.replicate lits 0) #[]
  let s := ternary.foldl (fun s d =>
    match iteTwice s counts s.arena d 0 (s.arena.size d).toNat 0 0 0 with
    | none => s
    | some (twice, _, _) => if twice < 2 then s else s.connectClause d) s
  -- the candidates are not used with MERGE_CONDITIONAL_EQUIVALENCES
  ({ c with largecount := counts }, s)

/-- Port of `copy_conditional_equivalences` (congruence.c). -/
def copyCondEquivalences (s : Solver) (lit : Lit) (ws : WVec) : Array (Lit × Lit) :=
  let a := s.arena
  (List.range ws.size).foldl (fun (acc : Array (Lit × Lit) × Bool) p =>
    let (condbin, stop) := acc
    if stop then acc
    else
      let w := ws.get! p
      if watchIsBinary w then (condbin, true)
      else
        let d := watchRef w
        let (first, second) := (List.range (a.size d).toNat).foldl (fun (fs : Lit × Lit) i =>
          let other := a.lit d i
          if s.value other != 0 || other == lit then fs
          else if fs.1 == INVALID_LIT then (other, fs.2) else (fs.1, other)) (INVALID_LIT, INVALID_LIT)
        let pair := if first < second then (first, second) else (second, first)
        (condbin.push pair, false)) (#[], false) |>.1

/-- Port of `sort_pairs` (congruence.c). -/
def sortPairs (pairs : Array (Lit × Lit)) : Array (Lit × Lit) :=
  if pairs.size < 32 then Sorting.sortArray lessLitpair lessLitpair_asymm pairs
  else Radix.radixSortArray64 rankLitpair (Radix.radixSortArray64 rankLitpair pairs)

/-- Port of `find_litpair_second_literal` (congruence.c) in `[l, r)`. -/
def findSecond (pairs : Array (Lit × Lit)) (lit : Lit) (l r : Nat) : Bool :=
  if h : l < r then
    let m := l + (r - l) / 2
    let other := pairs[m]!.2
    if other < lit then findSecond pairs lit (m + 1) r
    else if other > lit then findSecond pairs lit l m
    else true
  else false
termination_by r - l

/-- Port of `search_condeq` (congruence.c). -/
def searchCondeq (pairs : Array (Lit × Lit)) (posLit : Lit) (posBegin posEnd : Nat) (negLit : Lit)
    (negBegin negEnd : Nat) (condeq : Array (Lit × Lit)) : Array (Lit × Lit) :=
  (List.range (posEnd - posBegin)).foldl (fun condeq k =>
    let other := pairs[posBegin + k]!.2
    let notOther := NOT other
    if findSecond pairs notOther negBegin negEnd then
      let (first, second) := if NEGATED posLit then (negLit, other) else (posLit, notOther)
      let condeq := condeq.push (first, second)
      if NEGATED second then condeq.push (NOT second, NOT first) else condeq.push (second, first)
    else condeq) condeq

/-- The first position from `p` whose first literal is positive (`none` at the end). -/
def skipNegated (pairs : Array (Lit × Lit)) (p : Nat) : Option Nat :=
  if p < pairs.size then
    if !NEGATED pairs[p]!.1 then some p else skipNegated pairs (p + 1)
  else none
termination_by pairs.size - p

theorem skipNegated_ge (pairs : Array (Lit × Lit)) (p : Nat) :
    ∀ q, skipNegated pairs p = some q → p ≤ q := by
  intro q h
  rw [skipNegated] at h
  split at h
  · split at h
    · cases h; exact Nat.le_refl _
    · have := skipNegated_ge pairs (p + 1) q h; omega
  · cases h
termination_by pairs.size - p

/-- The main loop of `extract_condeq_pairs` (congruence.c) from the group starting at the
  position `posBegin` of a positive first literal. -/
def ecpLoop (pairs : Array (Lit × Lit)) (posBegin : Nat) (condeq : Array (Lit × Lit)) :
    Array (Lit × Lit) :=
  if _hb : posBegin < pairs.size then
    let posLit := pairs[posBegin]!.1
    let posEnd := groupEnd pairs posLit (posBegin + 1)
    if posEnd == pairs.size then condeq
    else
      let nextLit := pairs[posEnd]!.1
      let negLit := NOT posLit
      if nextLit != negLit then
        let pb := posEnd + (if NEGATED nextLit then 1 else 0)
        match hs : skipNegated pairs pb with
        | none => condeq
        | some pb' =>
          have := skipNegated_ge pairs pb pb' hs
          have := groupEnd_ge pairs posLit (posBegin + 1)
          ecpLoop pairs pb' condeq
      else
        let negBegin := posEnd
        let negEnd := groupEnd pairs negLit (negBegin + 1)
        let posSize := posEnd - posBegin
        let negSize := negEnd - negBegin
        let condeq := if posSize ≤ negSize then
            searchCondeq pairs posLit posBegin posEnd negLit negBegin negEnd condeq
          else searchCondeq pairs negLit negBegin negEnd posLit posBegin posEnd condeq
        if negEnd == pairs.size then condeq
        else
          let nextLit := pairs[negEnd]!.1
          let pb := negEnd + (if NEGATED nextLit then 1 else 0)
          match hs : skipNegated pairs pb with
          | none => condeq
          | some pb' =>
            have := skipNegated_ge pairs pb pb' hs
            have := groupEnd_ge pairs posLit (posBegin + 1)
            have := groupEnd_ge pairs negLit (negBegin + 1)
            ecpLoop pairs pb' condeq
  else condeq
termination_by pairs.size - posBegin
decreasing_by all_goals omega

/-- Port of `extract_condeq_pairs` (congruence.c). -/
def extractCondeqPairs (pairs : Array (Lit × Lit)) (condeq : Array (Lit × Lit)) : Array (Lit × Lit) :=
  match skipNegated pairs 0 with
  | none => condeq
  | some p => ecpLoop pairs p condeq

/-- Port of `find_conditional_equivalences` (congruence.c): the conditional equivalences. -/
def findCondEquivalences (s : Solver) (lit : Lit) (ws : WVec) : Array (Lit × Lit) :=
  let condbin := sortPairs (copyCondEquivalences s lit ws)
  sortPairs (extractCondeqPairs condbin #[])

/-- The certificate of the inner loop of `merge_condeq` (erased). -/
def McInnerPre (cond lhs thenLit : Lit) (notCondeq : Array (Lit × Lit)) (q2 : Nat) (c : Closure)
    (s : Solver) : Prop :=
  q2 < notCondeq.size → (notCondeq[q2]!.1 == lhs) = true →
    NewItePre c s lhs cond thenLit notCondeq[q2]!.2 ∧
    ∀ h, ¬ (c.newIteGate s lhs cond thenLit notCondeq[q2]!.2 h).2.2.inconsistent = true →
      McInnerPre cond lhs thenLit notCondeq (q2 + 1) (c.newIteGate s lhs cond thenLit notCondeq[q2]!.2 h).2.1
        (c.newIteGate s lhs cond thenLit notCondeq[q2]!.2 h).2.2
termination_by notCondeq.size - q2

/-- The inner loop of `merge_condeq` (congruence.c) over the pairs with first literal `lhs` from
  position `q2`. -/
def mcInner (cond lhs thenLit : Lit) (notCondeq : Array (Lit × Lit)) (q2 : Nat) (c : Closure)
    (s : Solver) (h : McInnerPre cond lhs thenLit notCondeq q2 c s) : Closure × Solver :=
  have h := (McInnerPre.eq_1 _ _ _ _ _ _ _).mp h
  if hq : q2 < notCondeq.size then
    if he : notCondeq[q2]!.1 == lhs then
      let elseLit := notCondeq[q2]!.2
      have h' := h hq he
      let r := c.newIteGate s lhs cond thenLit elseLit h'.1
      if hc : r.2.2.inconsistent then (r.2.1, r.2.2)
      else mcInner cond lhs thenLit notCondeq (q2 + 1) r.2.1 r.2.2 (h'.2 h'.1 hc)
    else (c, s)
  else (c, s)
termination_by notCondeq.size - q2

/-- The position of the first pair from `q` whose first literal is not below `lhs`. -/
def mcAdvance (notCondeq : Array (Lit × Lit)) (lhs : Lit) (q : Nat) : Nat :=
  if q < notCondeq.size then (if notCondeq[q]!.1 < lhs then mcAdvance notCondeq lhs (q + 1) else q) else q
termination_by notCondeq.size - q

/-- The certificate of `merge_condeq` (erased). -/
def McPre (cond : Lit) (condeq notCondeq : Array (Lit × Lit)) (p q : Nat) (c : Closure) (s : Solver) :
    Prop :=
  p < condeq.size →
    let q := mcAdvance notCondeq condeq[p]!.1 q
    McInnerPre cond condeq[p]!.1 condeq[p]!.2 notCondeq q c s ∧
    ∀ h, ¬ (mcInner cond condeq[p]!.1 condeq[p]!.2 notCondeq q c s h).2.inconsistent = true →
      McPre cond condeq notCondeq (p + 1) q (mcInner cond condeq[p]!.1 condeq[p]!.2 notCondeq q c s h).1
        (mcInner cond condeq[p]!.1 condeq[p]!.2 notCondeq q c s h).2
termination_by condeq.size - p

/-- Port of `merge_condeq` (congruence.c). -/
def mergeCondeq (cond : Lit) (condeq notCondeq : Array (Lit × Lit)) (p q : Nat) (c : Closure)
    (s : Solver) (h : McPre cond condeq notCondeq p q c s) : Closure × Solver :=
  have h := (McPre.eq_1 _ _ _ _ _ _ _).mp h
  if hp : p < condeq.size then
    let lhs := condeq[p]!.1
    let thenLit := condeq[p]!.2
    let q := mcAdvance notCondeq lhs q
    have h' := h hp
    let r := mcInner cond lhs thenLit notCondeq q c s h'.1
    if hc : r.2.inconsistent then r
    else mergeCondeq cond condeq notCondeq (p + 1) q r.1 r.2 (h'.2 h'.1 hc)
  else (c, s)
termination_by condeq.size - p

/-- The certificate of `extract_ite_gates_of_literal` (erased). -/
def EiglPre (c : Closure) (s : Solver) (lit notLit : Lit) : Prop :=
  let condeq0 := findCondEquivalences s lit (s.watchesOf lit)
  let condeq1 := findCondEquivalences s notLit (s.watchesOf notLit)
  ¬ (condeq0.size == 0) = true → ¬ (condeq1.size == 0) = true →
    (NEGATED lit = true → McPre notLit condeq0 condeq1 0 0 c s) ∧
    (¬ NEGATED lit = true → McPre lit condeq1 condeq0 0 0 c s)

/-- Port of `extract_ite_gates_of_literal` (congruence.c). -/
def extractIteGatesOfLiteral (c : Closure) (s : Solver) (lit notLit : Lit) (h : EiglPre c s lit notLit) :
    Closure × Solver :=
  let condeq0 := findCondEquivalences s lit (s.watchesOf lit)
  if h0 : condeq0.size == 0 then (c, s)
  else
    let condeq1 := findCondEquivalences s notLit (s.watchesOf notLit)
    if h1 : condeq1.size == 0 then (c, s)
    else if hn : NEGATED lit then mergeCondeq notLit condeq0 condeq1 0 0 c s ((h h0 h1).1 hn)
    else mergeCondeq lit condeq1 condeq0 0 0 c s ((h h0 h1).2 hn)

/-- The certificate of `extract_ite_gates_of_variable` (erased). -/
def EigvPre (c : Closure) (s : Solver) (idx : UInt32) : Prop :=
  let lit := LIT idx
  let notLit := NOT lit
  let sizeLit := (s.watchesOf lit).size
  let sizeNotLit := (s.watchesOf notLit).size
  (sizeLit ≤ sizeNotLit → sizeLit > 1 → EiglPre c s lit notLit) ∧
  (¬ sizeLit ≤ sizeNotLit → sizeNotLit > 1 → EiglPre c s notLit lit)

/-- Port of `extract_ite_gates_of_variable` (congruence.c). -/
def extractIteGatesOfVariable (c : Closure) (s : Solver) (idx : UInt32) (h : EigvPre c s idx) :
    Closure × Solver :=
  let lit := LIT idx
  let notLit := NOT lit
  let sizeLit := (s.watchesOf lit).size
  let sizeNotLit := (s.watchesOf notLit).size
  if h1 : sizeLit ≤ sizeNotLit then
    if h2 : sizeLit > 1 then c.extractIteGatesOfLiteral s lit notLit (h.1 h1 h2) else (c, s)
  else if h3 : sizeNotLit > 1 then c.extractIteGatesOfLiteral s notLit lit (h.2 h1 h3)
  else (c, s)

/-- The certificate of the variable loop of `extract_ite_gates` (erased). -/
def EitPre (vars idx : Nat) (c : Closure) (s : Solver) : Prop :=
  idx < vars →
    (¬ s.isActive (UInt32.ofNat idx) = true → EitPre vars (idx + 1) c s) ∧
    (s.isActive (UInt32.ofNat idx) = true → EigvPre c s (UInt32.ofNat idx) ∧
      ∀ h, ¬ (c.extractIteGatesOfVariable s (UInt32.ofNat idx) h).2.inconsistent = true →
        EitPre vars (idx + 1) (c.extractIteGatesOfVariable s (UInt32.ofNat idx) h).1
          (c.extractIteGatesOfVariable s (UInt32.ofNat idx) h).2)
termination_by vars - idx

/-- The variable loop of `extract_ite_gates` (congruence.c). -/
def eitLoop (vars idx : Nat) (c : Closure) (s : Solver) (h : EitPre vars idx c s) : Closure × Solver :=
  have h := (EitPre.eq_1 _ _ _ _).mp h
  if hi : idx < vars then
    if ha : s.isActive (UInt32.ofNat idx) then
      have h' := (h hi).2 ha
      let r := c.extractIteGatesOfVariable s (UInt32.ofNat idx) h'.1
      if hc : r.2.inconsistent then r else eitLoop vars (idx + 1) r.1 r.2 (h'.2 h'.1 hc)
    else eitLoop vars (idx + 1) c s ((h hi).1 ha)
  else (c, s)
termination_by vars - idx

/-- The certificate of `extract_ite_gates` (erased). -/
def ItePre (c : Closure) (s : Solver) : Prop :=
  ¬ (s.options.congruenceites == 0) = true →
    let r := c.initIteGateExtraction s
    EitPre s.vars.toNat 0 r.1 r.2

/-- Port of `extract_ite_gates` (congruence.c) with `reset_ite_gate_extraction`. -/
def extractIteGates (c : Closure) (s : Solver) (h : ItePre c s) : Closure × Solver :=
  if h1 : s.options.congruenceites == 0 then (c, s)
  else
    let r := c.initIteGateExtraction s
    let e := eitLoop s.vars.toNat 0 r.1 r.2 (h h1)
    ({ e.1 with largecount := #[] }, e.2.flushAllConnected)

/-! ### `extract_gates` -/

/-- `reset_extraction` (congruence.c): the saved binary clauses are watched again and the sparse
  mode is resumed. -/
def finishExtraction (c : Closure) (s : Solver) (h : s.ResumePre (ofPairs c.binaries)) : Closure × Solver :=
  ({ c with binaries := #[] }, s.resumeSparseMode (ofPairs c.binaries) h)

/-- The certificate of the extraction after the XOR gates (erased). -/
def AfterXorPre (x : Closure × Solver) : Prop :=
  ((!x.2.inconsistent && !x.2.terminationFlagged) = true → ItePre x.1 x.2 ∧
    ∀ h, Solver.ResumePre (x.1.extractIteGates x.2 h).2 (ofPairs (x.1.extractIteGates x.2 h).1.binaries)) ∧
  (¬ (!x.2.inconsistent && !x.2.terminationFlagged) = true → Solver.ResumePre x.2 (ofPairs x.1.binaries))

/-- The certificate of the extraction after the AND gates (erased). -/
def AfterAndPre (a : Closure × Solver) : Prop :=
  ((!a.2.inconsistent && !a.2.terminationFlagged) = true → XorPre a.1 a.2 ∧
    ∀ h, AfterXorPre (a.1.extractXorGates a.2 h)) ∧
  (¬ (!a.2.inconsistent && !a.2.terminationFlagged) = true → Solver.ResumePre a.2 (ofPairs a.1.binaries))

/-- The certificate of `extract_gates` (erased). -/
def ExtractPre (c : Closure) (s : Solver) : Prop :=
  let e := s.enterDenseModeIrr
  let c1 : Closure := { c with binaries := toPairs e.1 }
  ExtractBinPre c1 e.2 ∧ ∀ hb, AndPre (c1.extractBinaries e.2 hb).1 (c1.extractBinaries e.2 hb).2 ∧
    ∀ ha, AfterAndPre ((c1.extractBinaries e.2 hb).1.extractAndGates (c1.extractBinaries e.2 hb).2 ha)

/-- Port of `extract_gates` (congruence.c) with `init_extraction` and `reset_extraction`. -/
def extractGates (c : Closure) (s : Solver) (h : ExtractPre c s) : Closure × Solver :=
  let e := s.enterDenseModeIrr
  let c1 : Closure := { c with binaries := toPairs e.1 }
  let b := c1.extractBinaries e.2 h.1
  have hb := h.2 h.1
  let a := b.1.extractAndGates b.2 hb.1
  have ha := hb.2 hb.1
  if h1 : !a.2.inconsistent && !a.2.terminationFlagged then
    have hx := ha.1 h1
    let x := a.1.extractXorGates a.2 hx.1
    have hy := hx.2 hx.1
    if h2 : !x.2.inconsistent && !x.2.terminationFlagged then
      have hi := hy.1 h2
      let i := x.1.extractIteGates x.2 hi.1
      finishExtraction i.1 i.2 (hi.2 hi.1)
    else finishExtraction x.1 x.2 (hy.2 h2)
  else finishExtraction a.1 a.2 (ha.2 h1)

/-! ### `find_units` and `find_equivalences` -/

/-- The scan of the binary watches of `lit` in `find_units` (congruence.c): whether both
  `other` and `NOT other` occur, the marks and the marked literals. -/
def fuScan (ws : WVec) (p : Nat) (marks : ByteArray) (marked : U32Vec) : Bool × ByteArray × U32Vec :=
  if p < ws.size then
    let w := ws.get! p
    if !watchIsBinary w then (false, marks, marked)
    else
      let other := watchLit w
      if marks.get! (NOT other).toNat != 0 then (true, marks, marked)
      else if marks.get! other.toNat != 0 then fuScan ws (p + 1) marks marked
      else fuScan ws (p + 1) (marks.set! other.toNat 1) (marked.push other)
  else (false, marks, marked)
termination_by ws.size - p

/-- The certificate of one sign of `find_units` (erased): the one of the learned unit. -/
def FuSignPre (s : Solver) (lit : Lit) : Prop :=
  let r := fuScan (s.watchesOf lit) 0 s.marks s.analyzed
  r.1 = true → Solver.LearnPre { s with marks := r.2.1, analyzed := r.2.2 } lit

/-- One sign of the variable loop of `find_units` (congruence.c): `none` if no unit was found,
  `some ok` if `lit` was learned (`ok` is false on a conflict). -/
def fuSign (s : Solver) (lit : Lit) (h : FuSignPre s lit) : Option Bool × Solver :=
  let marks := s.marks
  let marked := s.analyzed
  let s := { s with marks := .empty, analyzed := .empty }
  let r := fuScan (s.watchesOf lit) 0 marks marked
  if hf : r.1 then
    let s := { s with marks := r.2.1, analyzed := r.2.2 }
    let l := s.learnCongruenceUnit lit (h hf)
    let s := l.2
    let marks := s.marks
    let marked := s.analyzed
    let s := { s with marks := .empty, analyzed := .empty }
    (some l.1, { s with marks := unmarkAll marked marks, analyzed := marked.clear })
  else (none, { s with marks := unmarkAll r.2.2 r.2.1, analyzed := r.2.2.clear })

/-- The certificate of the variable loop of `find_units` (erased): the ones of the learned units,
  and that a learned unit makes its variable inactive (the measure of `goto RESTART`). -/
def FuPre (vars idx : Nat) (s : Solver) : Prop :=
  idx < vars →
    (¬ s.isActive (UInt32.ofNat idx) = true → FuPre vars (idx + 1) s) ∧
    (s.isActive (UInt32.ofNat idx) = true →
      let lit := LIT (UInt32.ofNat idx)
      FuSignPre s lit ∧ ∀ h1,
        let r1 := fuSign s lit h1
        (r1.1 = some true → r1.2.isActive (UInt32.ofNat idx) = false ∧
          (r1.2.isActive (UInt32.ofNat idx) = false → FuPre vars idx r1.2)) ∧
        (r1.1 = none → FuSignPre r1.2 (lit + 1) ∧ ∀ h2,
          let r2 := fuSign r1.2 (lit + 1) h2
          (r2.1 = some true → r2.2.isActive (UInt32.ofNat idx) = false ∧
            (r2.2.isActive (UInt32.ofNat idx) = false → FuPre vars idx r2.2)) ∧
          (r2.1 = none → FuPre vars (idx + 1) r2.2)))
termination_by (vars - idx, if s.isActive (UInt32.ofNat idx) then 1 else 0)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right' <;> simp_all (config := { zetaDelta := true }))

/-- The variable loop of `find_units` (congruence.c); `goto RESTART` is the recursive call with
  the same variable. -/
def findUnitsLoop (vars idx : Nat) (s : Solver) (h : FuPre vars idx s) : Solver :=
  have h := (FuPre.eq_1 _ _ _).mp h
  if hi : idx < vars then
    if ha : !s.isActive (UInt32.ofNat idx) then findUnitsLoop vars (idx + 1) s ((h hi).1 (by simpa using ha))
    else
      have ha' : s.isActive (UInt32.ofNat idx) = true := by simpa using ha
      have h' := (h hi).2 ha'
      let lit := LIT (UInt32.ofNat idx)
      let r1 := fuSign s lit h'.1
      have h1 := h'.2 h'.1
      if e1 : r1.1 = some false then r1.2
      else if e2 : r1.1 = some true then
        have hd := (h1.1 e2).1
        findUnitsLoop vars idx r1.2 ((h1.1 e2).2 hd)
      else
        have e3 : r1.1 = none := by
          revert e1 e2; cases r1.1 with
          | none => intros; rfl
          | some b => cases b <;> simp
        have h2 := h1.2 e3
        let r2 := fuSign r1.2 (lit + 1) h2.1
        have h3 := h2.2 h2.1
        if e4 : r2.1 = some false then r2.2
        else if e5 : r2.1 = some true then
          have hd := (h3.1 e5).1
          findUnitsLoop vars idx r2.2 ((h3.1 e5).2 hd)
        else
          have e6 : r2.1 = none := by
            revert e4 e5; cases r2.1 with
            | none => intros; rfl
            | some b => cases b <;> simp
          findUnitsLoop vars (idx + 1) r2.2 (h3.2 e6)
  else s
termination_by (vars - idx, if s.isActive (UInt32.ofNat idx) then 1 else 0)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right' <;> simp_all (config := { zetaDelta := true }))

/-- The certificate of `find_units` (erased). -/
abbrev FindUnitsPre (s : Solver) : Prop := FuPre s.vars.toNat 0 s

/-- Port of `find_units` (congruence.c). -/
def findUnits (c : Closure) (s : Solver) (h : FindUnitsPre s) : Closure × Solver :=
  let c := { c with units := s.propagate }
  (c, findUnitsLoop s.vars.toNat 0 s h)

/-- The marking loop of `find_equivalences` (congruence.c) over the binary watches of `lit`. -/
def feMark (lit : Lit) (ws : WVec) (p : Nat) (marks : ByteArray) (marked : U32Vec) : ByteArray × U32Vec :=
  if p < ws.size then
    let w := ws.get! p
    if !watchIsBinary w then (marks, marked)
    else
      let other := watchLit w
      if lit > other then feMark lit ws (p + 1) marks marked
      else if marks.get! other.toNat != 0 then feMark lit ws (p + 1) marks marked
      else feMark lit ws (p + 1) (marks.set! other.toNat 1) (marked.push other)
  else (marks, marked)
termination_by ws.size - p

/-- The search loop of `find_equivalences` (congruence.c) over the binary watches of `NOT lit`:
  the first `other` with a different representative such that `lit` and `other` are
  equivalent. -/
def feSearch (c : Closure) (lit : Lit) (ws : WVec) (p : Nat) (marks : ByteArray) : Option Lit :=
  if p < ws.size then
    let w := ws.get! p
    if !watchIsBinary w then none
    else
      let other := watchLit w
      let notLit := NOT lit
      if notLit > other then feSearch c lit ws (p + 1) marks
      else if lit == other then feSearch c lit ws (p + 1) marks
      else if marks.get! (NOT other).toNat != 0 && c.findRepr lit != c.findRepr other then some other
      else feSearch c lit ws (p + 1) marks
  else none
termination_by ws.size - p

/-- The certificate of the variable loop of `find_equivalences` (erased): the ones of the merges,
  and that a merge that keeps the solver consistent decreases the number of roots or makes the
  variable inactive (the measure of `goto RESTART`). -/
def FePre (vars idx : Nat) (c : Closure) (s : Solver) : Prop :=
  idx < vars →
    (¬ s.isActive (UInt32.ofNat idx) = true → FePre vars (idx + 1) c s) ∧
    (s.isActive (UInt32.ofNat idx) = true →
      let lit := LIT (UInt32.ofNat idx)
      let m := feMark lit (s.watchesOf lit) 0 s.marks s.analyzed
      (m.2.size == 0) = true → FePre vars (idx + 1) c { s with marks := m.1, analyzed := m.2 }) ∧
    (s.isActive (UInt32.ofNat idx) = true →
      let lit := LIT (UInt32.ofNat idx)
      let m := feMark lit (s.watchesOf lit) 0 s.marks s.analyzed
      ¬ (m.2.size == 0) = true →
        (feSearch c lit (s.watchesOf (NOT lit)) 0 m.1 = none →
          FePre vars (idx + 1) c { s with marks := unmarkAll m.2 m.1, analyzed := m.2.clear }) ∧
        (∀ other, feSearch c lit (s.watchesOf (NOT lit)) 0 m.1 = some other →
          let s1 : Solver := { s with marks := m.1, analyzed := m.2 }
          MergePre c s1 lit other ∧ ∀ h,
            let r := c.mergeLiterals s1 lit other h
            let s2 : Solver :=
            { r.2.2 with marks := unmarkAll r.2.2.analyzed r.2.2.marks, analyzed := r.2.2.analyzed.clear }
            ¬ s2.inconsistent = true →
              r.2.1.roots + (if s2.isActive (UInt32.ofNat idx) then 1 else 0) < c.roots + 1 ∧
              (r.2.1.roots + (if s2.isActive (UInt32.ofNat idx) then 1 else 0) < c.roots + 1 →
                FePre vars idx r.2.1 s2)))
termination_by (vars - idx, c.roots + (if s.isActive (UInt32.ofNat idx) then 1 else 0))
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp only [*, ite_true]; assumption)

/-- The variable loop of `find_equivalences` (congruence.c); `goto RESTART` is the recursive call
  with the same variable. -/
def findEquivLoop (vars idx : Nat) (c : Closure) (s : Solver) (h : FePre vars idx c s) : Closure × Solver :=
  have h := (FePre.eq_1 _ _ _ _).mp h
  if hi : idx < vars then
    if ha : !s.isActive (UInt32.ofNat idx) then findEquivLoop vars (idx + 1) c s ((h hi).1 (by simpa using ha))
    else
      have ha' : s.isActive (UInt32.ofNat idx) = true := by simpa using ha
      let lit := LIT (UInt32.ofNat idx)
      let marks := s.marks
      let marked := s.analyzed
      let s0 := { s with marks := .empty, analyzed := .empty }
      let m := feMark lit (s0.watchesOf lit) 0 marks marked
      if hm : m.2.size == 0 then
        findEquivLoop vars (idx + 1) c { s0 with marks := m.1, analyzed := m.2 } ((h hi).2.1 ha' hm)
      else
        match he : feSearch c lit (s0.watchesOf (NOT lit)) 0 m.1 with
        | some other =>
          let s1 := { s0 with marks := m.1, analyzed := m.2 }
          have h' := ((h hi).2.2 ha' hm).2 other he
          let r := c.mergeLiterals s1 lit other h'.1
          -- INC (congruent_equivalences) is a STATISTIC
          let s := r.2.2
          let marks := s.marks
          let marked := s.analyzed
          let s := { s with marks := .empty, analyzed := .empty }
          let s := { s with marks := unmarkAll marked marks, analyzed := marked.clear }
          if hc : s.inconsistent then (r.2.1, s)
          else
            have hd := (h'.2 h'.1 hc).1
            findEquivLoop vars idx r.2.1 s ((h'.2 h'.1 hc).2 hd)
        | none =>
          findEquivLoop vars (idx + 1) c { s0 with marks := unmarkAll m.2 m.1, analyzed := m.2.clear }
            (((h hi).2.2 ha' hm).1 he)
  else (c, s)
termination_by (vars - idx, c.roots + (if s.isActive (UInt32.ofNat idx) then 1 else 0))
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp only [*, ite_true]; assumption)

/-- The certificate of `find_equivalences` (erased). -/
abbrev FindEquivPre (c : Closure) (s : Solver) : Prop := FePre s.vars.toNat 0 c s

/-- Port of `find_equivalences` (congruence.c). -/
def findEquivalences (c : Closure) (s : Solver) (h : FindEquivPre c s) : Closure × Solver :=
  findEquivLoop s.vars.toNat 0 c s h

/-! ### Propagation of units and equivalences -/

/-- The certificate of the gate loop of `simplify_gates` (erased). -/
def SgPre (occs : Array Nat) (i : Nat) (c : Closure) (s : Solver) : Prop :=
  i < occs.size → SimplifyGatePre c s occs[i]! ∧
    ∀ h, ¬ (!(c.simplifyGate s occs[i]! h).1) = true →
      SgPre occs (i + 1) (c.simplifyGate s occs[i]! h).2.1 (c.simplifyGate s occs[i]! h).2.2
termination_by occs.size - i

/-- The gate loop of `simplify_gates` (congruence.c). -/
def sgLoop (occs : Array Nat) (i : Nat) (c : Closure) (s : Solver) (h : SgPre occs i c s) :
    Bool × Closure × Solver :=
  have h := (SgPre.eq_1 _ _ _ _).mp h
  if hi : i < occs.size then
    have h' := h hi
    let r := c.simplifyGate s occs[i]! h'.1
    if hok : !r.1 then (false, r.2.1, r.2.2) else sgLoop occs (i + 1) r.2.1 r.2.2 (h'.2 h'.1 hok)
  else (true, c, s)
termination_by occs.size - i

/-- The certificate of `simplify_gates` (erased). -/
abbrev SimplifyGatesPre (c : Closure) (s : Solver) (lit : Lit) : Prop := SgPre c.occurrences[lit.toNat]! 0 c s

/-- Port of `simplify_gates` (congruence.c). -/
def simplifyGates (c : Closure) (s : Solver) (lit : Lit) (h : SimplifyGatesPre c s lit) : Bool × Closure × Solver :=
  let occs := c.occurrences[lit.toNat]!
  let r := sgLoop occs 0 c s h
  if r.1 then (true, { r.2.1 with occurrences := r.2.1.occurrences.set! lit.toNat #[] }, r.2.2)
  else r

/-- The occurrence update of the gate loop of `rewrite_gates` (congruence.c) after rewriting gate
  `id`. -/
@[inline] def rgConnect (c : Closure) (id : Nat) (dst : Lit) : Closure :=
  let g := c.gates[id]!
  if !g.garbage && gateContains g dst then { c with occurrences := c.occurrences.modify dst.toNat (·.push id) }
  else c

/-- The certificate of the gate loop of `rewrite_gates` (erased). -/
def RgPre (occs : Array Nat) (dst src : Lit) (i : Nat) (c : Closure) (s : Solver) : Prop :=
  i < occs.size → RewriteGatePre c s occs[i]! dst src ∧
    ∀ h, ¬ (!(c.rewriteGate s occs[i]! dst src h).1) = true →
      RgPre occs dst src (i + 1) ((c.rewriteGate s occs[i]! dst src h).2.1.rgConnect occs[i]! dst)
        (c.rewriteGate s occs[i]! dst src h).2.2
termination_by occs.size - i

/-- The gate loop of `rewrite_gates` (congruence.c). -/
def rgLoop (occs : Array Nat) (dst src : Lit) (i : Nat) (c : Closure) (s : Solver) (h : RgPre occs dst src i c s) :
    Bool × Closure × Solver :=
  have h := (RgPre.eq_1 _ _ _ _ _ _).mp h
  if hi : i < occs.size then
    let id := occs[i]!
    have h' := h hi
    let r := c.rewriteGate s id dst src h'.1
    if hok : !r.1 then (false, r.2.1, r.2.2)
    else rgLoop occs dst src (i + 1) (r.2.1.rgConnect id dst) r.2.2 (h'.2 h'.1 hok)
  else (true, c, s)
termination_by occs.size - i

/-- The certificate of `rewrite_gates` (erased). -/
abbrev RewriteGatesPre (c : Closure) (s : Solver) (dst src : Lit) : Prop := RgPre c.occurrences[src.toNat]! dst src 0 c s

/-- Port of `rewrite_gates` (congruence.c). -/
def rewriteGates (c : Closure) (s : Solver) (dst src : Lit) (h : RewriteGatesPre c s dst src) :
    Bool × Closure × Solver :=
  let occs := c.occurrences[src.toNat]!
  let r := rgLoop occs dst src 0 c s h
  if r.1 then (true, { r.2.1 with occurrences := r.2.1.occurrences.set! src.toNat #[] }, r.2.2)
  else r

/-- The certificate of `propagate_unit` (erased). -/
def PropagateUnitPre (c : Closure) (s : Solver) (lit : Lit) : Prop :=
  SimplifyGatesPre c s lit ∧ ∀ h, (c.simplifyGates s lit h).1 = true →
    SimplifyGatesPre (c.simplifyGates s lit h).2.1 (c.simplifyGates s lit h).2.2 (NOT lit)

/-- Port of `propagate_unit` (congruence.c). -/
def propagateUnit (c : Closure) (s : Solver) (lit : Lit) (h : PropagateUnitPre c s lit) : Bool × Closure × Solver :=
  let r := c.simplifyGates s lit h.1
  if hr : r.1 then r.2.1.simplifyGates r.2.2 (NOT lit) (h.2 h.1 hr) else r

/-- The certificate of `propagate_equivalence` (erased). -/
def PropagateEquivPre (c : Closure) (s : Solver) (lit : Lit) : Prop :=
  ¬ (s.value lit != 0) = true → ¬ s.inconsistent = true →
    let litRepr := c.findRepr lit
    RewriteGatesPre c s litRepr lit ∧ ∀ h, (c.rewriteGates s litRepr lit h).1 = true →
      RewriteGatesPre (c.rewriteGates s litRepr lit h).2.1 (c.rewriteGates s litRepr lit h).2.2 (NOT litRepr) (NOT lit)

/-- Port of `propagate_equivalence` (congruence.c). -/
def propagateEquivalence (c : Closure) (s : Solver) (lit : Lit) (h : PropagateEquivPre c s lit) :
    Bool × Closure × Solver :=
  if h1 : s.value lit != 0 then (true, c, s)
  else
    let litRepr := c.findRepr lit
    if h2 : s.inconsistent then (false, c, s)
    else
      have h' := h h1 h2
      let r := c.rewriteGates s litRepr lit h'.1
      if hr : r.1 then r.2.1.rewriteGates r.2.2 (NOT litRepr) (NOT lit) (h'.2 h'.1 hr) else r

/-- The certificate of `propagate_units` (erased): the ones of the propagated units, and that the
  number of unassigned variables plus the number of units still to propagate decreases. -/
def PropagateUnitsPre (c : Closure) (s : Solver) : Prop :=
  c.units < s.asg.trail.size →
    let lit := s.asg.trail.get! c.units
    let c1 := { c with units := c.units + 1 }
    PropagateUnitPre c1 s lit ∧ ∀ h, (c1.propagateUnit s lit h).1 = true →
      let r := c1.propagateUnit s lit h
      r.2.2.asg.unassigned.toNat + (r.2.2.asg.trail.size - r.2.1.units) <
          s.asg.unassigned.toNat + (s.asg.trail.size - c.units) ∧
        (r.2.2.asg.unassigned.toNat + (r.2.2.asg.trail.size - r.2.1.units) <
          s.asg.unassigned.toNat + (s.asg.trail.size - c.units) → PropagateUnitsPre r.2.1 r.2.2)
termination_by s.asg.unassigned.toNat + (s.asg.trail.size - c.units)

/-- Port of `propagate_units` (congruence.c). -/
def propagateUnits (c : Closure) (s : Solver) (h : PropagateUnitsPre c s) : Bool × Closure × Solver :=
  have h := (PropagateUnitsPre.eq_1 _ _).mp h
  if hu : c.units < s.asg.trail.size then
    let lit := s.asg.trail.get! c.units
    let c := { c with units := c.units + 1 }
    have h' := h hu
    let r := c.propagateUnit s lit h'.1
    if hr : r.1 then
      have hd := (h'.2 h'.1 hr).1
      propagateUnits r.2.1 r.2.2 ((h'.2 h'.1 hr).2 hd)
    else r
  else (true, c, s)
termination_by s.asg.unassigned.toNat + (s.asg.trail.size - c.units)

/-- The measure of the loop of `propagate_units_and_equivalences`: the number of roots plus the
  number of scheduled literals still to propagate. -/
@[inline] def plMeasure (c : Closure) : Nat := c.roots + (c.schedule.size - c.head)

/-- The certificate of the loop of `propagate_units_and_equivalences` (erased): the ones of the
  propagations, and that a round decreases `plMeasure`. -/
def PropagateLoopPre (c : Closure) (s : Solver) : Prop :=
  ¬ s.terminationFlagged = true → PropagateUnitsPre c s ∧ ∀ h, (c.propagateUnits s h).1 = true →
    let r := c.propagateUnits s h
    ¬ r.2.1.head ≥ r.2.1.schedule.size →
      let d := r.2.1.dequeue
      PropagateEquivPre d.2 r.2.2 d.1 ∧ ∀ h', (d.2.propagateEquivalence r.2.2 d.1 h').1 = true →
        let e := d.2.propagateEquivalence r.2.2 d.1 h'
        e.2.1.plMeasure < c.plMeasure ∧ (e.2.1.plMeasure < c.plMeasure → PropagateLoopPre e.2.1 e.2.2)
termination_by c.plMeasure

/-- The loop of `propagate_units_and_equivalences` (congruence.c): the number of propagated
  equivalences. -/
def propagateLoop (propagated : Nat) (c : Closure) (s : Solver) (h : PropagateLoopPre c s) :
    Nat × Closure × Solver :=
  have h := (PropagateLoopPre.eq_1 _ _).mp h
  if ht : s.terminationFlagged then (propagated, c, s)
  else
    have h' := h ht
    let r := c.propagateUnits s h'.1
    if hr : r.1 then
      if hh : r.2.1.head ≥ r.2.1.schedule.size then (propagated, r.2.1, r.2.2)
      else
        have h'' := h'.2 h'.1 hr hh
        let d := r.2.1.dequeue
        let e := d.2.propagateEquivalence r.2.2 d.1 h''.1
        if he : e.1 then
          have hd := (h''.2 h''.1 he).1
          propagateLoop (propagated + 1) e.2.1 e.2.2 ((h''.2 h''.1 he).2 hd)
        else (propagated + 1, e.2.1, e.2.2)
    else (propagated, r.2.1, r.2.2)
termination_by c.plMeasure

/-! ### `forward_subsume_matching_clauses` -/

/-- The marking loop of `find_subsuming_clause` (congruence.c). -/
def fsMark (c : Closure) (s : Solver) (a : Arena) (d : Ref) (marks : ByteArray) : ByteArray :=
  (List.range (a.size d).toNat).foldl (fun marks i =>
    let reprLit := c.findRepr (a.lit d i)
    if vFalse (s.value reprLit) then marks
    else if marks.get! reprLit.toNat != 0 then marks
    else marks.set! reprLit.toNat 1) marks

/-- Whether all unassigned literals of `d` have marked representatives (`find_subsuming_clause`). -/
def fsCovered (c : Closure) (s : Solver) (a : Arena) (d : Ref) (marks : ByteArray) : Bool :=
  (List.range (a.size d).toNat).all (fun i =>
    let other := a.lit d i
    vFalse (s.value other) || marks.get! (c.findRepr other).toNat != 0)

/-- The watch loop of `find_subsuming_clause` (congruence.c) over the watches of a representative:
  the subsuming clause, if any. -/
def fsWatches (c : Closure) (s : Solver) (redundant : Bool) (ws : WVec) (p : Nat) (marks : ByteArray) :
    Option Ref :=
  if p < ws.size then
    let d := watchRef (ws.get! p)
    let a := s.arena
    if !redundant && a.redundant d then fsWatches c s redundant ws (p + 1) marks
    else if fsCovered c s a d marks then some d
    else fsWatches c s redundant ws (p + 1) marks
  else none
termination_by ws.size - p

/-- The literal loop of `find_subsuming_clause` (congruence.c): the subsuming clause and the least
  occurring representative with its count. -/
def fsLits (c : Closure) (s : Solver) (d : Ref) (n : Nat) (marks : ByteArray) (i : Nat) (least : Lit)
    (count : Nat) : Option Ref × Lit :=
  if i < n then
    let reprLit := c.findRepr (s.arena.lit d i)
    let ws := s.watchesOf reprLit
    let (least, count) := if ws.size < count then (reprLit, ws.size) else (least, count)
    match fsWatches c s (s.arena.redundant d) ws 0 marks with
    | some e => (some e, least)
    | none => fsLits c s d n marks (i + 1) least count
  else (none, least)
termination_by n - i

/-- Port of `find_subsuming_clause` (congruence.c): whether `d` was subsumed. -/
def findSubsumingClause (c : Closure) (s : Solver) (d : Ref) : Bool × Solver :=
  let a := s.arena
  let marks := s.marks
  let s := { s with marks := .empty }
  let marks := c.fsMark s a d marks
  let (subsuming, least) := c.fsLits s d (a.size d).toNat marks 0 INVALID_LIT UINT_MAX.toNat
  let marks := (List.range (a.size d).toNat).foldl (fun marks i =>
    let reprLit := c.findRepr (a.lit d i)
    if s.value reprLit == 0 then marks.set! reprLit.toNat 0 else marks) marks
  let s := { s with marks := marks }
  match subsuming with
  | some _ =>
    -- INC (congruent_subsumed) is a STATISTIC
    (true, s.markClauseAsGarbage d)
  | none => (false, s.connectLiteral least d)

/-- The literal scan of the candidate loop of `forward_subsume_matching_clauses` (congruence.c):
  `none` if the clause is satisfied or contains a literal and the negation of another literal
  with the same representative (it is then marked as garbage by the caller), otherwise whether
  it contains a matchable variable; the marked representatives are in `marked`. -/
def fmScan (c : Closure) (s : Solver) (matchable : Array Bool) (a : Arena) (d : Ref) (i n : Nat)
    (marks : ByteArray) (marked : U32Vec) (contains : Bool) : Option Bool × ByteArray × U32Vec :=
  if i < n then
    let lit := a.lit d i
    let v := s.value lit
    if vFalse v then fmScan c s matchable a d (i + 1) n marks marked contains
    else if vTrue v then (none, marks, marked)
    else
      let contains := contains || matchable[(IDX lit).toNat]!
      let repr := c.findRepr lit
      if marks.get! repr.toNat != 0 then fmScan c s matchable a d (i + 1) n marks marked contains
      else if marks.get! (NOT repr).toNat != 0 then (none, marks, marked)
      else fmScan c s matchable a d (i + 1) n (marks.set! repr.toNat 1) (marked.push repr) contains
  else (some contains, marks, marked)
termination_by n - i

/-- The candidate loop of `forward_subsume_matching_clauses` (congruence.c). -/
def fmCands (c : Closure) (matchable : Array Bool) (last : Ref) :
    List Ref → Solver → Array (Ref × UInt32) → Solver × Array (Ref × UInt32)
  | [], s, cands => (s, cands)
  | d :: ds, s, cands =>
    let a := s.arena
    if a.garbage d then fmCands c matchable last ds s cands
    else if last != INVALID_REF && d > last then (s, cands)
    else
      let marks := s.marks
      let marked := s.analyzed
      let s := { s with marks := .empty, analyzed := .empty }
      let (r, marks, marked) := fmScan c s matchable a d 0 (a.size d).toNat marks marked false
      let size := marked.size
      let s := { s with marks := unmarkAll marked marks, analyzed := marked.clear }
      match r with
      | none => fmCands c matchable last ds (s.markClauseAsGarbage d) cands
      | some false => fmCands c matchable last ds s cands
      | some true => fmCands c matchable last ds s (cands.push (d, UInt32.ofNat size))

/-- The subsumption loop of `forward_subsume_matching_clauses` (congruence.c). -/
def fmLoop (c : Closure) (cands : Array (Ref × UInt32)) (i : Nat) (s : Solver) : Solver :=
  if i < cands.size then
    if s.terminationFlagged then s
    else fmLoop c cands (i + 1) (c.findSubsumingClause s cands[i]!.1).2
  else s
termination_by cands.size - i

/-- The matchable variables of `forward_subsume_matching_clauses` (congruence.c): the active
  variables with a different representative and their representatives. -/
def fmMatchable (c : Closure) (s : Solver) : Array Bool :=
  (List.range s.vars.toNat).foldl (fun m idx =>
    if s.isActive (UInt32.ofNat idx) then
      let lit := LIT (UInt32.ofNat idx)
      let repr := c.findRepr lit
      if lit == repr then m
      else (m.set! idx true).set! (IDX repr).toNat true
    else m) (Array.replicate s.vars.toNat false)

/-- The state of `forward_subsume_matching_clauses` (congruence.c) before resuming the sparse mode:
  the saved binary clauses and the solver. -/
def fsmBody (c : Closure) (s : Solver) : U32Vec × Solver :=
  let s := resetClosure s
  let e := s.enterDenseModeIrr
  let s := e.2
  let matchable := c.fmMatchable s
  let (s, cands) := fmCands c matchable s.lastIrredundant (s.arena.clauseRefsFrom 0).toList s #[]
  let cands := Radix.radixSortArray32 (fun p => p.2) cands
  (e.1, fmLoop c cands 0 s)

/-- The certificate of `forward_subsume_matching_clauses` (erased). -/
abbrev FsmPre (c : Closure) (s : Solver) : Prop := Solver.ResumePre (c.fsmBody s).2 (c.fsmBody s).1

/-- Port of `forward_subsume_matching_clauses` (congruence.c), which starts with
  `reset_closure`. -/
def forwardSubsumeMatchingClauses (c : Closure) (s : Solver) (h : FsmPre c s) : Solver :=
  let b := c.fsmBody s
  b.2.resumeSparseMode b.1 h

end Closure

namespace Solver

/-- The certificate of the last phase of `kissat_congruence` (erased): forward subsumption after
  propagation. -/
def CongFsmPre (p : Nat × Closure × Solver) : Prop :=
  (!p.2.2.inconsistent && p.1 != 0 && !p.2.2.terminationFlagged) = true → p.2.1.FsmPre p.2.2

/-- The last phase of `kissat_congruence` (congruence.c): forward subsumption if equivalences were
  propagated, otherwise `reset_closure`. -/
def congFsm (p : Nat × Closure × Solver) (h : CongFsmPre p) : Closure × Solver :=
  if g : !p.2.2.inconsistent && p.1 != 0 && !p.2.2.terminationFlagged then
    (p.2.1, p.2.1.forwardSubsumeMatchingClauses p.2.2 (h g))
  else (p.2.1, Closure.resetClosure p.2.2)

/-- The certificate of the propagation phase of `kissat_congruence` (erased). -/
def CongPropPre (e : Closure × Solver) : Prop :=
  (!e.2.inconsistent && !e.2.terminationFlagged) = true → e.1.PropagateLoopPre e.2 ∧
    ∀ h, CongFsmPre (Closure.propagateLoop 0 e.1 e.2 h)

/-- The propagation phase of `kissat_congruence` (congruence.c). -/
def congProp (e : Closure × Solver) (h : CongPropPre e) : Closure × Solver :=
  if g : !e.2.inconsistent && !e.2.terminationFlagged then
    congFsm (Closure.propagateLoop 0 e.1 e.2 (h g).1) ((h g).2 (h g).1)
  else (e.1, Closure.resetClosure e.2)

/-- The certificate of the equivalence phase of `kissat_congruence` (erased). -/
def CongEquivPre (u : Closure × Solver) : Prop :=
  (!u.2.inconsistent && !u.2.terminationFlagged) = true → u.1.FindEquivPre u.2 ∧
    ∀ h, CongPropPre (u.1.findEquivalences u.2 h)

/-- The equivalence phase of `kissat_congruence` (congruence.c). -/
def congEquiv (u : Closure × Solver) (h : CongEquivPre u) : Closure × Solver :=
  if g : !u.2.inconsistent && !u.2.terminationFlagged then
    congProp (u.1.findEquivalences u.2 (h g).1) ((h g).2 (h g).1)
  else (u.1, Closure.resetClosure u.2)

/-- The certificate of the unit phase of `kissat_congruence` (erased). -/
def CongUnitsPre (x : Closure × Solver) : Prop :=
  (!x.2.inconsistent && !x.2.terminationFlagged) = true → Closure.FindUnitsPre x.2 ∧
    ∀ h, CongEquivPre (x.1.findUnits x.2 h)

/-- The unit phase of `kissat_congruence` (congruence.c). -/
def congUnits (x : Closure × Solver) (h : CongUnitsPre x) : Closure × Solver :=
  if g : !x.2.inconsistent && !x.2.terminationFlagged then
    congEquiv (x.1.findUnits x.2 (h g).1) ((h g).2 (h g).1)
  else (x.1, Closure.resetClosure x.2)

/-- The certificate of the body of `kissat_congruence` (erased): the ones of the phases. -/
def CongRunPre (s : Solver) : Prop :=
  (Closure.init s).ExtractPre s ∧ ∀ h, CongUnitsPre ((Closure.init s).extractGates s h)

/-- The body of `kissat_congruence` (congruence.c) after the entry checks and `INC (closures)`:
  the closure and the solver before `reset_repr`. -/
def congruenceRun (s : Solver) (h : CongRunPre s) : Closure × Solver :=
  congUnits ((Closure.init s).extractGates s h.1) (h.2 h.1)

/-- The certificate of `kissat_congruence` (erased), when congruence closure runs. -/
def CongPre (s : Solver) : Prop :=
  ¬ s.inconsistent = true → ¬ (s.options.congruence == 0) = true →
    ¬ (s.options.congruenceands == 0 && s.options.congruenceites == 0 && s.options.congruencexors == 0) = true →
    ¬ (s.options.congruenceonce != 0 && s.stats.closures != 0) = true → ¬ s.terminationFlagged = true →
    ¬ (s.delays.congruence.count != 0) = true → CongRunPre (INC! s closures)

/-- Port of `kissat_congruence` (congruence.c): whether equivalent literals were found. -/
def congruence (s : Solver) (h : CongPre s) : Bool × Solver :=
  if h1 : s.inconsistent then (false, s)
  else if h2 : s.options.congruence == 0 then (false, s)
  else if h3 : s.options.congruenceands == 0 && s.options.congruenceites == 0 &&
      s.options.congruencexors == 0 then (false, s)
  else if h4 : s.options.congruenceonce != 0 && s.stats.closures != 0 then (false, s)
  else if h5 : s.terminationFlagged then (false, s)
  else
    let d := s.delays.congruence
    if h6 : d.count != 0 then
      (false, { s with delays := { s.delays with congruence := { d with count := d.count - 1 } } })
    else
      let s0 := INC! s closures
      let r := s0.congruenceRun (h h1 h2 h3 h4 h5 h6)
      let c := r.1
      let s := r.2
      let equivalent := UInt32.ofNat (c.resetRepr s)
      let s := { s with active := s.active - equivalent }
      let s := if !s.inconsistent then { s with active := s.active + equivalent } else s
      let d := s.delays.congruence
      let d := if kissatAverage equivalent.toFloat s.active.toFloat < 0.001 then bumpDelay d
        else reduceDelay d
      let s := { s with delays := { s.delays with congruence := d } }
      (equivalent != 0, s)

end Solver
end LeanKissat
