import LeanKissat.Search.ElimDense
import LeanKissat.Search.Probe

/-!
Forward subsumption and strengthening during variable elimination (`forward.c`).

Counters of kind `METRIC` and `STATISTIC` are not kept.
-/

namespace LeanKissat
namespace Solver

/-! ### Duplicated binary clauses -/

/-- The loop of `remove_duplicated_binaries_with_literal` (forward.c) over the (binary) watches
  of `lit` from position `p`: kept watches in `out`, the units of hyper unary resolution pushed on
  `units`. -/
def dupBinLoop (lit : Lit) (ws : WVec) (p : Nat) (out : Array UInt32) (marks : ByteArray)
    (units : Array Lit) (s : Solver) : Array UInt32 × ByteArray × Array Lit × Solver :=
  if h : p < ws.size then
    let w := ws[p]
    let other := watchLit w
    let f := s.varFlags (IDX other)
    if f &&& VarFlags.active == 0 || f &&& VarFlags.subsume == 0 then
      dupBinLoop lit ws (p + 1) (out.push w) marks units s
    else if marks.get! other.toNat != 0 then
      -- INC (duplicated): STATISTIC
      let s := if lit < other then s.deleteBinary lit other else s
      dupBinLoop lit ws (p + 1) out marks units s
    else
      let units := if marks.get! (NOT other).toNat != 0 then units.push lit else units
      dupBinLoop lit ws (p + 1) (out.push w) (marks.set! other.toNat 1) units s
  else (out, marks, units, s)
termination_by ws.size - p

/-- Port of `remove_duplicated_binaries_with_literal` (forward.c). -/
def removeDuplicatedBinaries (s : Solver) (lit : Lit) (units : Array Lit) : Array Lit × Solver :=
  let ws := s.watchesOf lit
  let marks := s.marks
  let s := { s with marks := .empty }
  let (out, marks, units, s) := dupBinLoop lit ws 0 #[] marks units s
  let marks := out.foldl (fun m w => m.set! (watchLit w).toNat 0) marks
  let s := { s with marks := marks }
  let s := if out.size == ws.size then s else s.modifyWatches lit (fun _ => ⟨out⟩)
  (units, s)

/-- The unit loop of `remove_all_duplicated_binary_clauses` (forward.c). -/
def dupUnitsLoop (units : Array Lit) (i : Nat) (s : Solver) : Solver :=
  if i < units.size then
    let unit := units[i]!
    let v := s.value unit
    if vPos v then dupUnitsLoop units (i + 1) s
    else if vNeg v then { s with inconsistent := true }
    else dupUnitsLoop units (i + 1) (s.learnedUnit unit)
  else s
termination_by units.size - i

/-- The body of the variable loop of `remove_all_duplicated_binary_clauses` (forward.c). -/
def dupStep (p : Array Lit × Solver) (i : Nat) : Array Lit × Solver :=
  let (units, s) := p
  let idx := UInt32.ofNat i
  let f := s.varFlags idx
  if f &&& VarFlags.active == 0 || f &&& VarFlags.subsume == 0 then (units, s) else
  let lit := LIT idx
  let (units, s) := s.removeDuplicatedBinaries lit units
  s.removeDuplicatedBinaries (NOT lit) units

/-- The erased certificates of `remove_all_duplicated_binary_clauses`: `D` at the start gives
  the certificate of dense propagation at the flush of the units. -/
structure DupHooks (K : Solver → Nat → Prop) (D : Solver → Prop) : Prop where
  dense : DenseHooks K
  flush : ∀ (s : Solver) (units : Array Lit) (t : Solver), D s →
    (List.range s.vars.toNat).foldl dupStep (#[], s) = (units, t) → ¬ (units.size == 0) = true →
    (!(dupUnitsLoop units 0 t).inconsistent) = true → KAt K (dupUnitsLoop units 0 t)

/-- Port of `remove_all_duplicated_binary_clauses` (forward.c). -/
def removeAllDuplicatedBinaryClauses {K : Solver → Nat → Prop} {D : Solver → Prop} (hk : DupHooks K D)
    (s : Solver) (hs : D s) : Solver :=
  match hp : (List.range s.vars.toNat).foldl dupStep (#[], s) with
  | (units, t) =>
    if hz : units.size == 0 then t else
    let t := dupUnitsLoop units 0 t
    if hc : !t.inconsistent then t.flushUnitsWhileConnected hk.dense (hk.flush s units _ hs hp hz hc) else t

/-! ### Candidates -/

/-- The literal scan of `find_forward_subsumption_candidates` (forward.c): the number of literals
  with the `subsume` flag from position `i`, or `none` if the clause is satisfied. -/
def candScan (s : Solver) (c : Ref) (i : Nat) (subsume : Nat) : Option Nat :=
  if i < (s.arena.size c).toNat then
    let lit := s.arena.lit c i
    let subsume := if s.varFlags (IDX lit) &&& VarFlags.subsume != 0 then subsume + 1 else subsume
    if vPos (s.value lit) then none else s.candScan c (i + 1) subsume
  else some subsume
termination_by (s.arena.size c).toNat - i

/-- The loop of `find_forward_subsumption_candidates` (forward.c). -/
def candLoop (last : Ref) (clslim : Nat) : List Ref → Solver → Array Ref → Solver × Array Ref
  | [], s, cands => (s, cands)
  | c :: cs, s, cands =>
    if last != INVALID_REF && c > last then (s, cands)
    else if s.arena.garbage c then candLoop last clslim cs s cands else
    let s := { s with arena := s.arena.setSubsume c false }
    if s.arena.redundant c then candLoop last clslim cs s cands
    else if (s.arena.size c).toNat > clslim then candLoop last clslim cs s cands else
    match s.candScan c 0 0 with
    | none => candLoop last clslim cs (s.markClauseAsGarbage c) cands
    | some subsume =>
      if subsume < 2 then candLoop last clslim cs s cands
      else candLoop last clslim cs s (cands.push c)

/-- Port of `find_forward_subsumption_candidates` (forward.c). -/
def findForwardCandidates (s : Solver) : Solver × Array Ref :=
  candLoop s.lastIrredundant s.options.subsumeclslim (s.arena.clauseRefsFrom 0).toList s #[]

/-! ### Subsumption checks -/

/-- The literal scan of a large watch in `forward_literal` (forward.c): `subsume` and the
  strengthening candidate, or `none` if the clause is satisfied (`d` is then marked as garbage). -/
def fwdScan (s : Solver) (marks : ByteArray) (d : Ref) (i : Nat) (subsume : Bool) (cand : Lit) :
    Option (Bool × Lit) :=
  if i < (s.arena.size d).toNat then
    let other := s.arena.lit d i
    if marks.get! other.toNat != 0 then s.fwdScan marks d (i + 1) subsume cand else
    let v := s.value other
    if vNeg v then s.fwdScan marks d (i + 1) subsume cand
    else if vPos v then none
    else if !subsume then some (false, INVALID_LIT)
    else
      let notOther := NOT other
      if marks.get! notOther.toNat == 0 then some (false, cand)
      else s.fwdScan marks d (i + 1) false notOther
  else some (subsume, cand)
termination_by (s.arena.size d).toNat - i

/-- The watch loop of `forward_literal` (forward.c) over the watches of `lit` from position `p`:
  the kept watches are pushed on `out`; returns whether the clause is subsumed, the literal to
  remove, the stop position, the steps and the checks. -/
def fwdLoop (binaries : Bool) (ws : WVec) (p : Nat) (out : Array UInt32) (remove : Lit)
    (steps checks : UInt64) (s : Solver) : Bool × Lit × Nat × Array UInt32 × UInt64 × UInt64 × Solver :=
  if h : p < ws.size then
    let w := ws[p]
    if watchIsBinary w then
      let out := out.push w
      if !binaries then fwdLoop binaries ws (p + 1) out remove steps checks s else
      let other := watchLit w
      if s.marks.get! other.toNat != 0 then (true, remove, p + 1, out, steps, checks, s)
      else
        let notOther := NOT other
        if s.marks.get! notOther.toNat != 0 then (false, notOther, p + 1, out, steps, checks, s)
        else fwdLoop binaries ws (p + 1) out remove steps checks s
    else
      let d := watchRef w
      let steps := steps + 1
      if s.arena.garbage d then fwdLoop binaries ws (p + 1) out remove steps checks s else
      let checks := checks + 1
      match s.fwdScan s.marks d 0 true INVALID_LIT with
      | none => (false, remove, p + 1, out, steps, checks, s.markClauseAsGarbage d)
      | some (true, _) => (true, remove, p + 1, out.push w, steps, checks, s)
      | some (false, cand) =>
        let remove := if cand != INVALID_LIT then cand else remove
        fwdLoop binaries ws (p + 1) (out.push w) remove steps checks s
  else (false, remove, p, out, steps, checks, s)
termination_by ws.size - p

/-- Port of `forward_literal` (forward.c). -/
def forwardLiteral (s : Solver) (lit : Lit) (binaries : Bool) (remove : Lit) (limit : Nat) :
    Bool × Lit × Solver :=
  let ws := s.watchesOf lit
  if ws.size == 0 then (false, remove, s)
  else if ws.size > limit then (false, remove, s) else
  let steps : UInt64 := 1 + cacheLines (UInt64.ofNat ws.size)
  let (subsume, remove, p, out, steps, checks, s) := fwdLoop binaries ws 0 #[] remove steps 0 s
  let s := if out.size + (ws.size - p) == ws.size then s
    else s.modifyWatches lit (fun _ => ⟨out ++ ws.data.extract p ws.size⟩)
  let s := ADD! s subsumption_checks checks
  let s := ADD! s forward_checks checks
  let s := ADD! s forward_steps steps
  (subsume, remove, s)

/-- The literal loop of `forward_marked_clause` (forward.c) over the literals of `c` from
  position `i`. -/
def fwdMarkedLoop (c : Ref) (limit : Nat) (n : Nat) (i : Nat) (remove : Lit) (s : Solver) : Bool × Lit × Solver :=
  if i < n then
    let lit := s.arena.lit c i
    if !s.isActive (IDX lit) then fwdMarkedLoop c limit n (i + 1) remove s else
    let (sub, remove, s) := s.forwardLiteral lit true remove limit
    if sub then (true, remove, s) else
    let (sub, remove, s) := s.forwardLiteral (NOT lit) false remove limit
    if sub then (true, remove, s) else fwdMarkedLoop c limit n (i + 1) remove s
  else (false, remove, s)
termination_by n - i

/-- Port of `forward_marked_clause` (forward.c). -/
def forwardMarkedClause (s : Solver) (c : Ref) : Bool × Lit × Solver :=
  let s := INC! s forward_steps
  fwdMarkedLoop c s.options.subsumeocclim (s.arena.size c).toNat 0 INVALID_LIT s

/-- The marking scan of `forward_subsumed_clause` (forward.c): the non-false literals are marked;
  `none` if the clause is satisfied; otherwise the number of non-false literals and the xor of
  them (the literal itself if there is one). -/
def fwdMarkScan (s : Solver) (c : Ref) (i : Nat) (marks : ByteArray) (nonFalse : Nat) (unit : Lit) :
    ByteArray × Option (Nat × Lit) :=
  if i < (s.arena.size c).toNat then
    let lit := s.arena.lit c i
    let v := s.value lit
    if vNeg v then s.fwdMarkScan c (i + 1) marks nonFalse unit
    else if vPos v then (marks, none)
    else
      let unit := if nonFalse != 0 then unit ^^^ lit else lit
      s.fwdMarkScan c (i + 1) (marks.set! lit.toNat 1) (nonFalse + 1) unit
  else (marks, some (nonFalse, unit))
termination_by (s.arena.size c).toNat - i

/-- Clear the marks of the literals of `c`. -/
def unmarkClause (s : Solver) (c : Ref) : Solver :=
  let marks := s.marks
  let s := { s with marks := .empty }
  { s with marks := (s.arena.lits c).foldl (fun m l => m.set! l.toNat 0) marks }

/-- The rewriting loop of a strengthened clause in `forward_subsumed_clause` (forward.c): the
  literals from position `i` other than `remove` that are not false are moved to `newSize`. -/
def fwdShrinkLoop (c : Ref) (remove : Lit) (n : Nat) (i newSize : Nat) (s : Solver) : Nat × Solver :=
  if i < n then
    let lit := s.arena.lit c i
    if lit == remove then fwdShrinkLoop c remove n (i + 1) newSize s
    else if vNeg (s.value lit) then fwdShrinkLoop c remove n (i + 1) newSize s
    else
      let s := { s with arena := s.arena.setLit c newSize lit }
      fwdShrinkLoop c remove n (i + 1) (newSize + 1) (s.markAddedLiteral lit)
  else (newSize, s)
termination_by n - i

/-- The two remaining literals of a strengthened ternary clause in `forward_subsumed_clause`
  (forward.c), from position `i`. -/
def fwdPairLoop (c : Ref) (remove : Lit) (n : Nat) (i : Nat) (first second : Lit) (s : Solver) : Lit × Lit × Solver :=
  if i < n then
    let lit := s.arena.lit c i
    if lit == remove then fwdPairLoop c remove n (i + 1) first second s
    else if vNeg (s.value lit) then fwdPairLoop c remove n (i + 1) first second s
    else
      let (first, second) := if first == INVALID_LIT then (lit, second) else (first, lit)
      fwdPairLoop c remove n (i + 1) first second (s.markAddedLiteral lit)
  else (first, second, s)
termination_by n - i

/-- The erased certificates of `forward_subsumed_clause`: `C s c` for the candidate `c` gives
  the certificate of dense propagation at the flushes of the two kinds of learned units. -/
structure FscHooks (K : Solver → Nat → Prop) (C : Solver → Ref → Prop) : Prop where
  dense : DenseHooks K
  unit : ∀ (s : Solver) (c : Ref) (m : ByteArray) (nf : Nat) (u : Lit), C s c →
    ({ s with marks := .empty } : Solver).fwdMarkScan c 0 s.marks 0 INVALID_LIT = (m, some (nf, u)) →
    ¬ (nf == 0) = true → (nf == 1) = true →
    KAt K (((({ ({ s with marks := .empty } : Solver) with marks := m } : Solver).unmarkClause c).learnedUnit u).markClauseAsGarbage c)
  str : ∀ (s : Solver) (c : Ref) (m : ByteArray) (nf : Nat) (u : Lit), C s c →
    ({ s with marks := .empty } : Solver).fwdMarkScan c 0 s.marks 0 INVALID_LIT = (m, some (nf, u)) →
    ¬ (nf == 0) = true → ¬ (nf == 1) = true →
    let q := ({ ({ s with marks := .empty } : Solver) with marks := m } : Solver).forwardMarkedClause c
    ¬ q.1 = true → (q.2.1 != INVALID_LIT) = true → (nf == 2) = true →
    KAt K (((INC! (q.2.2.unmarkClause c) strengthened).learnedUnit (u ^^^ q.2.1)).markClauseAsGarbage c)

/-- Port of `forward_subsumed_clause` (forward.c): whether `c` is subsumed, whether it is
  strengthened, the new binary clauses. -/
def forwardSubsumedClause {K : Solver → Nat → Prop} {C : Solver → Ref → Prop} (hk : FscHooks K C) (s0 : Solver)
    (c : Ref) (hc : C s0 c) (newBinaries : Array Lit) : Bool × Bool × Array Lit × Solver :=
  let marks := s0.marks
  let s := { s0 with marks := .empty }
  match hp : s.fwdMarkScan c 0 marks 0 INVALID_LIT with
  | (marks, none) =>
    let s := { s with marks := marks }
    -- satisfied: the marks set so far are cleared
    let s := s.unmarkClause c
    (false, false, newBinaries, s.markClauseAsGarbage c)
  | (marks, some (nonFalse, unit)) =>
    let s := { s with marks := marks }
    if h0 : nonFalse == 0 then
      let s := s.unmarkClause c
      (false, false, newBinaries, { s with inconsistent := true })
    else if h1 : nonFalse == 1 then
      let s := s.unmarkClause c
      let s := s.learnedUnit unit
      let s := s.markClauseAsGarbage c
      (false, false, newBinaries, s.flushUnitsWhileConnected hk.dense (hk.unit s0 c _ nonFalse unit hc hp h0 h1))
    else
      let q := s.forwardMarkedClause c
      let subsume := q.1
      let remove := q.2.1
      let s := q.2.2.unmarkClause c
      if hsub : subsume then
        let s := s.markClauseAsGarbage c
        let s := INC! s subsumed
        (true, false, newBinaries, s)
      else if hrm : remove != INVALID_LIT then
        let s := INC! s strengthened
        if h2 : nonFalse == 2 then
          let unit := unit ^^^ remove
          let s := s.learnedUnit unit
          let s := s.markClauseAsGarbage c
          (false, true, newBinaries,
            s.flushUnitsWhileConnected hk.dense (hk.str s0 c _ nonFalse _ hc hp h0 h1 hsub hrm h2))
        else
          let s := s.markRemovedLiteral remove
          if nonFalse > 3 then
            let size := (s.arena.size c).toNat
            let (newSize, s) := fwdShrinkLoop c remove size 0 0 s
            let a := s.arena
            let a := if !a.shrunken c then (a.setShrunken c true).setLit c (size - 1) INVALID_LIT else a
            let a := ((a.setSize c (UInt32.ofNat newSize)).setSearched c 2).setSubsume c true
            (false, true, newBinaries, { s with arena := a })
          else
            let s := { s with arena := s.arena.setGarbage c true }
            let (first, second, s) := fwdPairLoop c remove (s.arena.size c).toNat 0 INVALID_LIT INVALID_LIT s
            let s := (s.watchOther first second).watchOther second first
            let s := DEC! s clauses_irredundant
            let s := INC! s clauses_binary
            (false, true, (newBinaries.push first).push second, s)
      else (false, false, newBinaries, s)

/-- The literal scan of `connect_subsuming` (forward.c) from position `i`: the active literal
  with the fewest occurrences (the last of them), or `none` if an active literal lacks the
  `subsume` flag. -/
def connectSubScan (s : Solver) (c : Ref) (i : Nat) (minLit : Lit) (minOccs : Nat) : Option (Lit × Nat) :=
  if i < (s.arena.size c).toNat then
    let lit := s.arena.lit c i
    let f := s.varFlags (IDX lit)
    if f &&& VarFlags.active == 0 then s.connectSubScan c (i + 1) minLit minOccs
    else if f &&& VarFlags.subsume == 0 then none else
    let occs := (s.watchesOf lit).size
    if minLit != INVALID_LIT && occs > minOccs then s.connectSubScan c (i + 1) minLit minOccs
    else s.connectSubScan c (i + 1) lit occs
  else some (minLit, minOccs)
termination_by (s.arena.size c).toNat - i

/-- `MAX_SIZE_T`. -/
def MAX_SIZE_T : Nat := 2 ^ 64 - 1

/-- Port of `connect_subsuming` (forward.c). -/
def connectSubsuming (s : Solver) (occlim : Nat) (c : Ref) : Solver :=
  match s.connectSubScan c 0 INVALID_LIT MAX_SIZE_T with
  | none => s
  | some (minLit, minOccs) =>
    if minOccs > occlim then s else s.connectLiteral minLit c

/-- The erased certificates of the candidate loop of `forward_subsume_all_clauses`: the loop
  invariant `L` gives the certificate of the candidate and is kept by the steps. -/
structure CandHooks (K : Solver → Nat → Prop) (C : Solver → Ref → Prop)
    (L : Array Ref → Nat → Nat → Solver → Prop) : Prop where
  fsc : FscHooks K C
  cand : ∀ (cands : Array Ref) (occlim p : Nat) (s : Solver), L cands occlim p s → p < cands.size → C s cands[p]!
  next : ∀ (cands : Array Ref) (occlim p : Nat) (nb : Array Lit) (s : Solver) (h : L cands occlim p s)
    (hp : p < cands.size),
    let t := (s.forwardSubsumedClause fsc cands[p]! (cand cands occlim p s h hp) nb).2.2.2
    ¬ t.inconsistent = true →
    L cands occlim (p + 1) (if !t.arena.garbage cands[p]! then t.connectSubsuming occlim cands[p]! else t)

/-- The candidate loop of `forward_subsume_all_clauses` (forward.c) from position `p`: returns
  the stop position. -/
def fwdCandLoop {K : Solver → Nat → Prop} {C : Solver → Ref → Prop} {L : Array Ref → Nat → Nat → Solver → Prop}
    (hk : CandHooks K C L) (cands : Array Ref) (limit : UInt64) (occlim : Nat) (p : Nat) (newBinaries : Array Lit)
    (s : Solver) (hs : L cands occlim p s) : Nat × Array Lit × Solver :=
  if hp : p < cands.size then
    if s.stats.forward_steps > limit then (p, newBinaries, s)
    else if s.terminationFlagged then (p, newBinaries, s) else
    let c := cands[p]!
    let r := s.forwardSubsumedClause hk.fsc c (hk.cand cands occlim p s hs hp) newBinaries
    let newBinaries := r.2.2.1
    let s := r.2.2.2
    if hi : s.inconsistent then (p + 1, newBinaries, s) else
    let s := if !s.arena.garbage c then s.connectSubsuming occlim c else s
    fwdCandLoop hk cands limit occlim (p + 1) newBinaries s (hk.next cands occlim p _ _ hs hp hi)
  else (p, newBinaries, s)
termination_by cands.size - p

/-- Set the `subsume` flag of the variable of `lit`, counting the newly set ones. -/
def reactivateSubsume (p : Solver × Nat) (lit : Lit) : Solver × Nat :=
  let (s, n) := p
  let idx := IDX lit
  if s.varFlags idx &&& VarFlags.subsume != 0 then (s, n)
  else (s.setVarFlag idx VarFlags.subsume true, n + 1)

/-- The erased certificates of `kissat_forward_subsume_during_elimination`: `F` at the start
  gives `D` for the duplicated binary clauses and then `A` for the candidates, whose start gives
  the invariant `L` of the candidate loop. -/
structure FsdeHooks (K : Solver → Nat → Prop) (C : Solver → Ref → Prop) (L : Array Ref → Nat → Nat → Solver → Prop)
    (A D F : Solver → Prop) : Prop where
  dup : DupHooks K D
  cand : CandHooks K C L
  start : ∀ (s s1 : Solver) (cands : Array Ref), A s → s.findForwardCandidates = (s1, cands) →
    L (Radix.radixSortArray32 (fun c => s1.arena.size c) cands) s1.options.subsumeocclim 0 s1
  d : ∀ (s : Solver), F s → D s
  a : ∀ (s : Solver) (h : F s), ¬ (s.removeAllDuplicatedBinaryClauses dup (d s h)).inconsistent = true →
    A (s.removeAllDuplicatedBinaryClauses dup (d s h))

/-- Port of `forward_subsume_all_clauses` (forward.c). -/
def forwardSubsumeAllClauses {K : Solver → Nat → Prop} {C : Solver → Ref → Prop}
    {L : Array Ref → Nat → Nat → Solver → Prop} {A D F : Solver → Prop} (hk : FsdeHooks K C L A D F)
    (s0 : Solver) (hs : A s0) : Bool × Solver :=
  match hf : s0.findForwardCandidates with
  | (s, cands) =>
  let cands := Radix.radixSortArray32 (fun c => s.arena.size c) cands
  let occlim := s.options.subsumeocclim
  let limit := s.effortLimit s.stats.forward_steps s.options.forwardeffort
  let (p, newBinaries, s) := fwdCandLoop hk.cand cands limit occlim 0 #[] s (hk.start s0 _ _ hs hf)
  let s := (List.range s.vars.toNat).foldl (fun s i => s.setVarFlag (UInt32.ofNat i) VarFlags.subsume false) s
  let (s, reactivated) := (List.range cands.size).foldl (fun (q : Solver × Nat) k =>
      let (s, _) := q
      let c := cands[k]!
      if s.arena.garbage c then q
      else if k < p && !s.arena.subsume c then q
      else (s.arena.lits c).foldl reactivateSubsume q) (s, 0)
  let (s, reactivated) := newBinaries.foldr (fun lit q => reactivateSubsume q lit) (s, reactivated)
  let completed := if s.inconsistent then true else reactivated == 0
  (completed, s)

/-- Port of `kissat_forward_subsume_during_elimination` (forward.c). -/
def forwardSubsumeDuringElimination {K : Solver → Nat → Prop} {C : Solver → Ref → Prop}
    {L : Array Ref → Nat → Nat → Solver → Prop} {A D F : Solver → Prop} (hk : FsdeHooks K C L A D F)
    (s : Solver) (hs : F s) : Bool × Solver :=
  -- INC (forward_subsumptions): METRIC
  let s' := s.removeAllDuplicatedBinaryClauses hk.dup (hk.d s hs)
  if h : s'.inconsistent then (true, s') else s'.forwardSubsumeAllClauses hk (hk.a s hs h)

end Solver
end LeanKissat
