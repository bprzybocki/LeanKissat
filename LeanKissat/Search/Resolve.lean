import LeanKissat.Search.Definition

/-!
Gate extraction (`gates.c`, `ands.c`, `equivalences.c`, `ifthenelse.c`) and resolution
(`resolve.c`) for variable elimination.

The C stacks `solver->gates`, `solver->antecedents` and `solver->resolvents` are emptied after
each use; here they are local values (`Gates`, the antecedent arrays and the resolvent array).
`solver->gate_eliminated` only feeds statistics and is not kept.

General definitions (`definition.c`, the last gate kind of `kissat_find_gates`) are in
`Definition.lean`. The certificates `FGCert` and `GRCert` give the certificate `DefPre` of
`kissat_find_definition` at its call.
-/

namespace LeanKissat
namespace Solver

/-! ### Marking binary clauses (`gates.c`) -/

/-- Port of `kissat_mark_binaries` (gates.c): returns the number of newly marked literals. -/
def markBinaries (s : Solver) (lit : Lit) : Nat × Solver :=
  let ws := s.watchesOf lit
  let marks := s.marks
  let s := { s with marks := .empty }
  let (marks, n) := ws.data.foldl (fun (p : ByteArray × Nat) w =>
      let (marks, n) := p
      if !watchIsBinary w then (marks, n) else
      let other := watchLit w
      if marks.get! other.toNat != 0 then (marks, n) else (marks.set! other.toNat 1, n + 1))
    (marks, 0)
  (n, { s with marks := marks })

/-- Port of `kissat_unmark_binaries` (gates.c). -/
def unmarkBinaries (s : Solver) (lit : Lit) : Solver :=
  let ws := s.watchesOf lit
  let marks := s.marks
  let s := { s with marks := .empty }
  { s with marks := ws.data.foldl (fun marks w =>
      if watchIsBinary w then marks.set! (watchLit w).toNat 0 else marks) marks }

/-! ### Equivalence gates (`equivalences.c`) -/

/-- Port of `kissat_find_equivalence_gate` (equivalences.c). -/
def findEquivalenceGate (s : Solver) (lit : Lit) (g : Gates) : Bool × Gates × Solver :=
  if s.options.equivalences == 0 then (false, g, s) else
  let (n, s) := s.markBinaries lit
  if n == 0 then (false, g, s) else
  let notLit := NOT lit
  let ws := s.watchesOf notLit
  let replace := ws.data.foldl (fun (r : Lit) w =>
      if r != INVALID_LIT then r
      else if !watchIsBinary w then r
      else
        let other := watchLit w
        if s.marks.get! (NOT other).toNat == 0 then r else other) INVALID_LIT
  let s := s.unmarkBinaries lit
  if replace == INVALID_LIT then (false, g, s) else
  let g := g.push true (binaryWatch replace)
  let g := g.push false (binaryWatch (NOT replace))
  -- INC (equivalences_extracted): STATISTIC
  (true, g, s)

/-! ### And gates (`ands.c`) -/

/-- The literal scan of a base clause candidate in `kissat_find_and_gate` (ands.c): `none` if it
  is satisfied (it is then eliminated), otherwise whether every other unassigned literal has its
  negation marked. -/
def andBaseScan (s : Solver) (c : Ref) (notLit : Lit) (n : Nat) (i : Nat) : Option Bool :=
  if i < n then
    let other := s.arena.lit c i
    if other == notLit then s.andBaseScan c notLit n (i + 1) else
    let v := s.value other
    if vPos v then none
    else if vNeg v then s.andBaseScan c notLit n (i + 1)
    else if s.marks.get! (NOT other).toNat != 0 then s.andBaseScan c notLit n (i + 1)
    else some false
  else some true
termination_by n - i

/-- The base clause loop of `kissat_find_and_gate` (ands.c) over the watches of `notLit` from
  position `p`. -/
def andBaseLoop (notLit : Lit) (ws : WVec) (p : Nat) (s : Solver) : Option Ref × Solver :=
  if h : p < ws.size then
    let w := ws[p]
    if watchIsBinary w then andBaseLoop notLit ws (p + 1) s else
    let c := watchRef w
    match s.andBaseScan c notLit (s.arena.size c).toNat 0 with
    | none => andBaseLoop notLit ws (p + 1) (s.eliminateClause c INVALID_LIT)
    | some true => (some c, s)
    | some false => andBaseLoop notLit ws (p + 1) s
  else (none, s)
termination_by ws.size - p

/-- The unmarking of the negations of the unassigned literals of the base clause in
  `kissat_find_and_gate` (ands.c). -/
@[inline] def andUnmarkBase (s : Solver) (notLit : Lit) (base : Ref) (marks : ByteArray) : ByteArray :=
  (s.arena.lits base).foldl (fun marks other =>
    if other == notLit then marks
    else if s.value other != 0 then marks
    else marks.set! (NOT other).toNat 0) marks

/-- A step of the gate loop of `kissat_find_and_gate` (ands.c): a binary watch whose mark is
  already cleared is a gate clause. -/
@[inline] def andGateStep (negative : Bool) (p : ByteArray × Gates) (w : UInt32) : ByteArray × Gates :=
  let (marks, g) := p
  if !watchIsBinary w then (marks, g) else
  let other := watchLit w
  if marks.get! other.toNat != 0 then (marks.set! other.toNat 0, g)
  else (marks, g.push negative (binaryWatch other))

/-- Port of `kissat_find_and_gate` (ands.c). -/
def findAndGate (s : Solver) (lit : Lit) (negative : Bool) (g : Gates) : Bool × Gates × Solver :=
  if s.options.ands == 0 then (false, g, s) else
  let (marked, s) := s.markBinaries lit
  if marked == 0 then (false, g, s)
  else if marked < 2 then (false, g, s.unmarkBinaries lit) else
  let notLit := NOT lit
  match andBaseLoop notLit (s.watchesOf notLit) 0 s with
  | (none, s) => (false, g, s.unmarkBinaries lit)
  | (some base, s) =>
    let marks := s.marks
    let s := { s with marks := .empty }
    let marks := s.andUnmarkBase notLit base marks
    let ws := s.watchesOf lit
    let (marks, g) := ws.data.foldl (andGateStep negative) (marks, g)
    let s := { s with marks := marks }
    let g := g.push (!negative) (largeWatch base)
    -- INC (ands_extracted): STATISTIC
    (true, g, s)

/-! ### If-then-else gates (`ifthenelse.c`) -/

/-- The literal scan of `get_ternary_clause` (ifthenelse.c): `none` if the clause is satisfied (it
  is then eliminated) or has more than three unassigned literals, otherwise the unassigned
  literals found so far. -/
def ternaryScan (s : Solver) (c : Ref) (n : Nat) (i : Nat) (lits : Array Lit) : Option (Array Lit) × Bool :=
  if i < n then
    let other := s.arena.lit c i
    let v := s.value other
    if vPos v then (none, true)
    else if vNeg v then s.ternaryScan c n (i + 1) lits
    else if lits.size == 3 then (none, false)
    else s.ternaryScan c n (i + 1) (lits.push other)
  else (some lits, false)
termination_by n - i

/-- Port of `get_ternary_clause` (ifthenelse.c). -/
def getTernaryClause (s : Solver) (ref : Ref) : Option (Lit × Lit × Lit) × Solver :=
  if s.arena.garbage ref then (none, s) else
  match s.ternaryScan ref (s.arena.size ref).toNat 0 #[] with
  | (none, true) => (none, s.eliminateClause ref INVALID_LIT)
  | (none, false) => (none, s)
  | (some lits, _) =>
    if lits.size != 3 then (none, s) else (some (lits[0]!, lits[1]!, lits[2]!), s)

/-- The literal scan of `match_ternary_ref` (ifthenelse.c): `none` if the clause is satisfied,
  otherwise whether all unassigned literals are among `a`, `b`, `c` and their number. -/
def matchScan (s : Solver) (ref : Ref) (a b c : Lit) (n : Nat) (i : Nat) (found : Nat) : Option (Bool × Nat) :=
  if i < n then
    let other := s.arena.lit ref i
    let v := s.value other
    if vPos v then none
    else if vNeg v then s.matchScan ref a b c n (i + 1) found
    else if a != other && b != other && c != other then some (false, found)
    else s.matchScan ref a b c n (i + 1) (found + 1)
  else some (true, found)
termination_by n - i

/-- Port of `match_ternary_ref` (ifthenelse.c). -/
def matchTernaryRef (s : Solver) (ref : Ref) (a b c : Lit) (g : Gates) : Bool × Gates × Solver :=
  if s.arena.garbage ref then (false, g, s) else
  match s.matchScan ref a b c (s.arena.size ref).toNat 0 0 with
  | none => (false, g, s.eliminateClause ref INVALID_LIT)
  | some (false, _) => (false, g, s)
  | some (true, found) =>
    if found == 3 then (true, g, s) else (true, { g with resolveGate := true }, s)

/-- Port of `match_ternary_watch` (ifthenelse.c). -/
def matchTernaryWatch (s : Solver) (w : UInt32) (a b c : Lit) (g : Gates) : Bool × Gates × Solver :=
  if watchIsBinary w then
    let other := watchLit w
    if other != b && other != c then (false, g, s) else (true, { g with resolveGate := true }, s)
  else s.matchTernaryRef (watchRef w) a b c g

/-- The loop of `find_ternary_clause` (ifthenelse.c) over the watches of `a` from position `p`:
  the position of the matching watch. -/
def findTernaryLoop (ws : WVec) (a b c : Lit) (p : Nat) (steps : UInt64) (g : Gates) (s : Solver) :
    Option Nat × UInt64 × Gates × Solver :=
  if h : p < ws.size then
    let steps := steps + 1
    let (m, g, s) := s.matchTernaryWatch ws[p] a b c g
    if m then (some p, steps, g, s) else findTernaryLoop ws a b c (p + 1) steps g s
  else (none, steps, g, s)
termination_by ws.size - p

/-- Port of `find_ternary_clause` (ifthenelse.c). -/
def findTernaryClause (s : Solver) (steps : UInt64) (a b c : Lit) (g : Gates) :
    Option Nat × UInt64 × Gates × Solver :=
  findTernaryLoop (s.watchesOf a) a b c 0 steps g s

/-- Orient a ternary clause of `lit` so that `lit` comes first. -/
@[inline] def orientTernary (lit : Lit) (a b c : Lit) : Lit × Lit × Lit :=
  let (a, b) := if b == lit then (b, a) else (a, b)
  let (a, c) := if c == lit then (c, a) else (a, c)
  (a, b, c)

/-- The inner loop of `kissat_find_if_then_else_gate` (ifthenelse.c) over the second clauses
  `p2` (watch positions of `lit`) for the first clause `(lit, b1, c1)`. -/
def iteInner (lit : Lit) (negative : Bool) (ws : WVec) (limit : UInt64) (b1 c1 : Lit) (p2 : Nat)
    (steps : UInt64) (g : Gates) (s : Solver) (w1 : UInt32) : Bool × UInt64 × Gates × Solver :=
  if h : p2 < ws.size then
    if !(steps < limit) then (false, steps, g, s) else
    let w2 := ws[p2]
    if watchIsBinary w2 then iteInner lit negative ws limit b1 c1 (p2 + 1) steps g s w1 else
    match s.getTernaryClause (watchRef w2) with
    | (none, s) => iteInner lit negative ws limit b1 c1 (p2 + 1) steps g s w1
    | (some (a2, b2, c2), s) =>
      let (_, b2, c2) := orientTernary lit a2 b2 c2
      let (b2, c2) := if STRIP b1 == STRIP c2 then (c2, b2) else (b2, c2)
      if STRIP c1 == STRIP c2 then iteInner lit negative ws limit b1 c1 (p2 + 1) steps g s w1 else
      let notB2 := NOT b2
      if b1 != notB2 then iteInner lit negative ws limit b1 c1 (p2 + 1) steps g s w1 else
      let g := { g with resolveGate := false }
      let notLit := NOT lit
      let notC1 := NOT c1
      match s.findTernaryClause steps notLit b1 notC1 g with
      | (none, steps, g, s) => iteInner lit negative ws limit b1 c1 (p2 + 1) steps g s w1
      | (some p3, steps, g, s) =>
        let notC2 := NOT c2
        match s.findTernaryClause steps notLit b2 notC2 g with
        | (none, steps, g, s) => iteInner lit negative ws limit b1 c1 (p2 + 1) steps g s w1
        | (some p4, steps, g, s) =>
          let nws := s.watchesOf notLit
          let w3 := if p3 < p4 then nws.get! p3 else nws.get! p4
          let w4 := if p3 < p4 then nws.get! p4 else nws.get! p3
          let g := g.push negative w1
          let g := g.push negative w2
          let g := g.push (!negative) w3
          let g := g.push (!negative) w4
          -- INC (if_then_else_extracted): STATISTIC
          (true, steps, g, s)
  else (false, steps, g, s)
termination_by ws.size - p2

/-- The outer loop of `kissat_find_if_then_else_gate` (ifthenelse.c) over the first clauses `p1`
  (watch positions of `lit` before the last one). -/
def iteOuter (lit : Lit) (negative : Bool) (ws : WVec) (limit : UInt64) (p1 : Nat) (steps : UInt64)
    (g : Gates) (s : Solver) : Bool × Gates × Solver :=
  if p1 + 1 < ws.size then
    if !(steps < limit) then (false, g, s) else
    let w1 := ws.get! p1
    if watchIsBinary w1 then iteOuter lit negative ws limit (p1 + 1) steps g s else
    match s.getTernaryClause (watchRef w1) with
    | (none, s) => iteOuter lit negative ws limit (p1 + 1) steps g s
    | (some (a1, b1, c1), s) =>
      let (_, b1, c1) := orientTernary lit a1 b1 c1
      match iteInner lit negative ws limit b1 c1 (p1 + 1) steps g s w1 with
      | (true, _, g, s) => (true, g, s)
      | (false, steps, g, s) => iteOuter lit negative ws limit (p1 + 1) steps g s
  else (false, g, s)
termination_by ws.size - p1

/-- Port of `kissat_find_if_then_else_gate` (ifthenelse.c). -/
def findIfThenElseGate (s : Solver) (lit : Lit) (negative : Bool) (g : Gates) : Bool × Gates × Solver :=
  if s.options.ifthenelse == 0 then (false, g, s) else
  let ws := s.watchesOf lit
  if ws.size == 0 then (false, g, s) else
  let large : UInt64 := ws.data.foldl (fun n w => if watchIsBinary w then n else n + 1) 0
  let limit : UInt64 := UInt64.ofNat s.options.eliminateocclim
  if large * large > limit then (false, g, s) else
  iteOuter lit negative ws limit 0 0 g s

/-! ### Gates (`gates.c`) -/

/-- The gate kinds of `kissat_find_gates` (gates.c) before general definitions: equivalence, AND
  and if-then-else gates. -/
def findGatesChain (s : Solver) (lit : Lit) : Bool × Gates × Solver :=
  let g : Gates := {}
  let notLit := NOT lit
  let (r, g, s) := s.findEquivalenceGate lit g
  if r then (true, g, s) else
  let (r, g, s) := s.findAndGate lit false g
  if r then (true, g, s) else
  let (r, g, s) := s.findAndGate notLit true g
  if r then (true, g, s) else
  let (r, g, s) := s.findIfThenElseGate lit false g
  if r then (true, g, s) else
  s.findIfThenElseGate notLit true g

/-- The certificate of `kissat_find_gates`: the certificate of `kissat_find_definition` after the
  other gate kinds failed. -/
def FGCert (s : Solver) (lit : Lit) : Prop :=
  ∀ g t, s.findGatesChain lit = (false, g, t) → DefPre t lit

/-- Port of `kissat_find_gates` (gates.c). -/
def findGates (s : Solver) (lit : Lit) (hc : FGCert s lit) : Bool × Gates × Solver :=
  let g : Gates := {}
  if s.options.extract == 0 then (false, g, s) else
  -- INC (gates_checked): METRIC
  let notLit := NOT lit
  if (s.watchesOf notLit).size == 0 then (false, g, s) else
  match h : s.findGatesChain lit with
  | (true, g, s) => (true, g, s)
  | (false, g, s) => s.findDefinition lit g (hc g s h)
  -- INC (gates_extracted): METRIC

/-- The merge loop of `get_antecedents` (gates.c): the watches of `ws` from position `w` that are
  not the gate watches `gs` from position `j` (the gates are a subsequence of the watches). -/
def antecedentsLoop (ws : WVec) (gs : Array UInt32) (w j : Nat) (out : Array UInt32) : Array UInt32 :=
  if h : w < ws.size then
    let watch := ws[w]
    if j < gs.size && gs[j]! == watch then antecedentsLoop ws gs (w + 1) (j + 1) out
    else antecedentsLoop ws gs (w + 1) j (out.push watch)
  else out
termination_by ws.size - w

/-- Port of `kissat_get_antecedents` (gates.c). -/
def getAntecedents (s : Solver) (lit : Lit) (g : Gates) : Array UInt32 × Array UInt32 :=
  (antecedentsLoop (s.watchesOf lit) g.g0 0 0 #[], antecedentsLoop (s.watchesOf (NOT lit)) g.g1 0 0 #[])

/-! ### Occurrences (`resolve.c`) -/

/-- The loop of `occurrences_literal` (resolve.c) over the watches of `lit` from position `p`:
  kept watches in `out`, the number of occurrences; `none` at a too long clause (stop position). -/
def occLoop (lit : Lit) (clslim : Nat) (ws : WVec) (p : Nat) (out : Array UInt32) (res : UInt32)
    (s : Solver) : Option UInt32 × Nat × Array UInt32 × Solver :=
  if h : p < ws.size then
    let w := ws[p]
    if watchIsBinary w then
      let other := watchLit w
      if vPos (s.value other) then occLoop lit clslim ws (p + 1) out res (s.eliminateBinary lit other)
      else occLoop lit clslim ws (p + 1) (out.push w) (res + 1) s
    else
      let c := watchRef w
      if s.arena.garbage c then occLoop lit clslim ws (p + 1) out res s
      else if (s.arena.size c).toNat > clslim then (none, p + 1, out.push w, s)
      else occLoop lit clslim ws (p + 1) (out.push w) (res + 1) s
  else (some res, p, out, s)
termination_by ws.size - p

/-- Port of `occurrences_literal` (resolve.c): `UINT_MAX` at a too long clause (or a watch list too
  long for C, see below). -/
def occurrencesLiteral (s : Solver) (lit : Lit) (update : Bool) : UInt32 × Bool × Solver :=
  let ws := s.watchesOf lit
  -- Not in C, and unreachable there: `kissat_enlarge_vectors` aborts (`kissat_fatal`) before the
  -- vector storage exceeds 2^32 words. The watch vectors here are unbounded, and with 2^32
  -- occurrences the `unsigned` counter would wrap around (to a wrong pure literal). Here the solver
  -- is out of resources instead.
  if 2 ^ 32 ≤ ws.size then (UINT_MAX, update, { s with outOfResources := true }) else
  let (r, p, out, s) := occLoop lit s.options.eliminateclslim ws 0 #[] 0 s
  let changed := out.size != p
  let s := if changed then s.modifyWatches lit (fun _ => ⟨out ++ ws.data.extract p ws.size⟩) else s
  match r with
  | none => (UINT_MAX, update, s)
  | some res => (res, update || changed, s)

/-! ### Resolution (`resolve.c`) -/

/-- The literals of the antecedent of a watch of `lit` (`watch_to_clause`, resolve.c): a binary
  watch stands for the clause `lit ∨ other`. -/
def watchLits (s : Solver) (lit : Lit) (w : UInt32) : Array Lit :=
  if watchIsBinary w then #[lit, watchLit w] else s.arena.lits (watchRef w)

/-- `c->garbage` for the antecedent of a watch (binary clauses are never garbage). -/
@[inline] def watchGarbage (s : Solver) (w : UInt32) : Bool :=
  !watchIsBinary w && s.arena.garbage (watchRef w)

/-- The first satisfied literal (other than `lit`) of the antecedent literals `cs` from position
  `i`. -/
def satLit (s : Solver) (lit : Lit) (cs : Array Lit) (i : Nat) : Option Lit :=
  if i < cs.size then
    let other := cs[i]!
    if other == lit then s.satLit lit cs (i + 1)
    else if vPos (s.value other) then some other
    else s.satLit lit cs (i + 1)
  else none
termination_by cs.size - i

/-- The literal loop over the second antecedent `ds` in `generate_resolvents` (resolve.c): the
  resolvent literals of `ds` are pushed on `res`; `false` if the resolvent is satisfied or
  tautological (with the satisfying literal, if any; the pushed literals are then dropped by the
  caller). -/
def resolveSecond (s : Solver) (notLit : Lit) (ds : Array Lit) (i : Nat) (res : Array Lit) :
    Bool × Option Lit × Array Lit :=
  if i < ds.size then
    let other := ds[i]!
    if other == notLit then s.resolveSecond notLit ds (i + 1) res else
    let v := s.value other
    if vNeg v then s.resolveSecond notLit ds (i + 1) res
    else if vPos v then (false, some other, res)
    else if s.marks.get! other.toNat != 0 then s.resolveSecond notLit ds (i + 1) res
    else if s.marks.get! (NOT other).toNat != 0 then (false, none, res)
    else s.resolveSecond notLit ds (i + 1) (res.push other)
  else (true, none, res)
termination_by ds.size - i

/-- Push the unassigned literals of the first antecedent `cs` other than `lit`. -/
def pushFirst (s : Solver) (lit : Lit) (cs : Array Lit) (res : Array Lit) : Array Lit :=
  cs.foldl (fun res other => if other == lit || vNeg (s.value other) then res else res.push other) res

/-- The state of `generate_resolvents` (resolve.c): whether it failed, the solver, the resolvents
  and the number of resolved clauses. -/
abbrev GenState := Bool × Solver × Array Lit × UInt64

/-- The loop over the second antecedents `w1s` from position `j` in `generate_resolvents`
  (resolve.c) for the first antecedent `cs`. -/
def genInner (lit : Lit) (cs : Array Lit) (w1s : Array UInt32) (limit : UInt64) (clslim : Nat) (j : Nat)
    (s : Solver) (res : Array Lit) (resolved : UInt64) : GenState :=
  if j < w1s.size then
    let w1 := w1s[j]!
    let notLit := NOT lit
    if s.watchGarbage w1 then genInner lit cs w1s limit clslim (j + 1) s res resolved else
    let ds := s.watchLits notLit w1
    let s := INC! s eliminate_resolutions
    let saved := res.size
    match s.resolveSecond notLit ds 0 res with
    | (false, sat, res) =>
      let s := match sat with
        | some other => if watchIsBinary w1 then s else s.eliminateClause (watchRef w1) other
        | none => s
      genInner lit cs w1s limit clslim (j + 1) s (res.shrink saved) resolved
    | (true, _, res) =>
      let resolved := resolved + 1
      if resolved > limit then (true, s, res, resolved) else
      let res := s.pushFirst lit cs res
      let size := res.size - saved
      if size == 0 then (true, { s with inconsistent := true }, res, resolved)
      else if size == 1 then
        let unit := res[saved]!
        -- INC (eliminate_units): STATISTIC
        let s := s.learnedUnit unit
        let res := res.shrink saved
        if s.marks.get! unit.toNat == 0 then genInner lit cs w1s limit clslim (j + 1) s res resolved
        else (false, s, res, resolved)
      else if size > clslim then (true, s, res, resolved)
      else genInner lit cs w1s limit clslim (j + 1) s (res.push INVALID_LIT) resolved
  else (false, s, res, resolved)
termination_by w1s.size - j

/-- The loop over the first antecedents `w0s` from position `i` in `generate_resolvents`
  (resolve.c). -/
def genOuter (lit : Lit) (w0s w1s : Array UInt32) (limit : UInt64) (clslim : Nat) (i : Nat)
    (s : Solver) (res : Array Lit) (resolved : UInt64) : GenState :=
  if i < w0s.size then
    let w0 := w0s[i]!
    if s.watchGarbage w0 then genOuter lit w0s w1s limit clslim (i + 1) s res resolved else
    let cs := s.watchLits lit w0
    match s.satLit lit cs 0 with
    | some other =>
      let s := if watchIsBinary w0 then s else s.eliminateClause (watchRef w0) other
      genOuter lit w0s w1s limit clslim (i + 1) s res resolved
    | none =>
      let marks := s.marks
      let s := { s with marks := .empty }
      let marks := cs.foldl (fun m other => if other == lit then m else m.set! other.toNat 1) marks
      let (failed, s, res, resolved) := genInner lit cs w1s limit clslim 0 { s with marks := marks } res resolved
      let marks := s.marks
      let s := { s with marks := .empty }
      let marks := cs.foldl (fun m other => if other == lit then m else m.set! other.toNat 0) marks
      let s := { s with marks := marks }
      if failed then (true, s, res, resolved) else genOuter lit w0s w1s limit clslim (i + 1) s res resolved
  else (false, s, res, resolved)
termination_by w0s.size - i

/-- Port of `generate_resolvents` (resolve.c): resolve the antecedents `w0s` of `lit` against the
  antecedents `w1s` of `NOT lit`. -/
def generateResolventsWith (s : Solver) (res : Array Lit) (resolved : UInt64) (lit : Lit) (w0s w1s : Array UInt32)
    (limit : UInt64) : GenState :=
  genOuter lit w0s w1s limit s.options.eliminateclslim 0 s res resolved

/-- The resolution of `kissat_generate_resolvents` (resolve.c): the gate clauses against the
  antecedents (and against each other with `resolve_gate`), or all antecedents. -/
def resolveAll (s : Solver) (lit : Lit) (gates : Bool) (g : Gates) (a0 a1 : Array UInt32) (limit : UInt64) :
    GenState :=
  if gates then
    let (failed, s, res, resolved) := generateResolventsWith s #[] 0 lit g.g0 a1 limit
    if failed then (failed, s, res, resolved) else
    let (failed, s, res, resolved) := generateResolventsWith s res resolved (NOT lit) g.g1 a0 limit
    if failed then (failed, s, res, resolved) else
    if g.resolveGate then generateResolventsWith s res resolved lit g.g0 g.g1 limit
    else (false, s, res, resolved)
  else generateResolventsWith s #[] 0 lit a0 a1 limit

/-- The certificate of `kissat_generate_resolvents` for the variable `idx`: after counting the
  occurrences of both literals and ordering them, if the occurrence limit is not hit, the
  certificate of `kissat_find_gates`. -/
def GRCert (s : Solver) (idx : UInt32) : Prop :=
  ∀ pc u s1, s.occurrencesLiteral (LIT idx) false = (pc, u, s1) →
  ∀ nc u2 s2, s1.occurrencesLiteral (NOT (LIT idx)) u = (nc, u2, s2) →
  ∀ L pc' nc', (if pc > nc then (NOT (LIT idx), nc, pc) else (LIT idx, pc, nc)) = (L, pc', nc') → pc' ≠ 0 →
    ¬ (pc'.toUInt64 + nc'.toUInt64 > UInt64.ofNat s2.options.eliminateocclim) → FGCert s2 L

/-- Port of `kissat_generate_resolvents` (resolve.c): `none` if the variable is not eliminated,
  otherwise the literal to eliminate and the resolvents (separated by `INVALID_LIT`). -/
def generateResolvents (s : Solver) (idx : UInt32) (hc : GRCert s idx) : Option (Lit × Array Lit) × Solver :=
  let lit := LIT idx
  let notLit := NOT lit
  let r1 := s.occurrencesLiteral lit false
  let r2 := r1.2.2.occurrencesLiteral notLit r1.2.1
  let s := r2.2.2
  let update := r2.2.1
  -- the swapped `not_lit` is `NOT lit` again (used by `resolveAll`)
  let r3 := if r1.1 > r2.1 then (notLit, r2.1, r1.1) else (lit, r1.1, r2.1)
  let lit := r3.1
  let posCount := r3.2.1
  let negCount := r3.2.2
  let occlim : UInt64 := UInt64.ofNat s.options.eliminateocclim
  let limit : UInt64 := posCount.toUInt64 + negCount.toUInt64
  if h4 : posCount != 0 && limit > occlim then (none, s) else
  -- INC (eliminate_attempted): STATISTIC
  if h5 : posCount == 0 then (some (lit, #[]), s) else
  let limit := limit + UInt64.ofNat s.bounds.eliminateAdditionalClauses.toNat
  have hne : posCount ≠ 0 := fun e => h5 (beq_iff_eq.mpr e)
  have hf : FGCert s lit := hc r1.1 r1.2.1 r1.2.2 rfl r2.1 r2.2.1 r2.2.2 rfl r3.1 r3.2.1 r3.2.2 rfl hne
    (fun hg => h4 (Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr hne, decide_eq_true hg⟩))
  let (gates, g, s) := s.findGates lit hf
  if s.value lit != 0 then (none, s) else
  let (a0, a1) := s.getAntecedents lit g
  let (failed, s, res, _) := s.resolveAll lit gates g a0 a1 limit
  if failed then
    let s := if update then s.updateVariableScore idx else s
    (none, s)
  else (some (lit, res), s)

end Solver
end LeanKissat
