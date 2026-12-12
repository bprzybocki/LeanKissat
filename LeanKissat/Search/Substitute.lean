import LeanKissat.Search.Walk
import LeanKissat.Core.Extend

/-!
Equivalent literal substitution (`substitute.c`): the strongly connected components of the binary
implication graph are equivalence classes; every literal is replaced by the smallest literal of its
class (its representative), and the substituted variables are eliminated with their equivalences
pushed on the extension stack.

Counters of kind `METRIC` and `STATISTIC` are not kept; the proof and checker steps of C
(`CHECK_AND_ADD_*`, `*_PROOF`) are not ported.
-/
namespace LeanKissat
namespace Solver

/-! ### `assign_and_propagate_units` -/

/-- The states of the loop of `assign_and_propagate_units` below position `i`:
  `UnitsReach units i s j t` when the loop at `(i, s)` gets to `(j, t)`. -/
inductive UnitsReach (units : Array Lit) : Nat → Solver → Nat → Solver → Prop
  | here (i : Nat) (s : Solver) : UnitsReach units i s i s
  | skip {i : Nat} {s : Solver} {j : Nat} {t : Solver} (hc : s.inconsistent = false)
      (hv : vPos (s.value units[i]!) = true) :
      UnitsReach units i s j t → UnitsReach units (i + 1) s j t
  | prop {i : Nat} {s : Solver} {j : Nat} {t : Solver} (hc : s.inconsistent = false)
      (hp : vPos (s.value units[i]!) = false) (hn : vNeg (s.value units[i]!) = false)
      (h : PropPre none (s.learnedUnit units[i]!)) :
      UnitsReach units i ((s.learnedUnit units[i]!).probingPropagate none false h).1 j t →
      UnitsReach units (i + 1) s j t

/-- The precondition of `assign_and_propagate_units` (erased): the certificate of every
  propagation. -/
abbrev UnitsPre (units : Array Lit) (i : Nat) (s : Solver) : Prop :=
  ∀ j t, UnitsReach units i s (j + 1) t → t.inconsistent = false → vPos (t.value units[j]!) = false →
    vNeg (t.value units[j]!) = false → PropPre none (t.learnedUnit units[j]!)

/-- The loop of `assign_and_propagate_units` (substitute.c): the units are popped from the stack
  of units below position `i`. -/
def substituteUnitsLoop (units : Array Lit) : (i : Nat) → (s : Solver) → UnitsPre units i s → Solver
  | 0, s, _ => s
  | i + 1, s, h =>
    if hc : s.inconsistent then s else
    let unit := units[i]!
    let v := s.value unit
    if hp : vPos v then substituteUnitsLoop units i s (fun j t r => h j t (.skip (by simpa using hc) hp r))
    else if hn : vNeg v then { s with inconsistent := true }
    else
      have hq := h i s (.here _ _) (by simpa using hc) (by simpa using hp) (by simpa using hn)
      -- substitute_units: STATISTIC
      substituteUnitsLoop units i (s.learnedUnit unit |>.probingPropagate none false hq).1
        (fun j t r => h j t (.prop (by simpa using hc) (by simpa using hp) (by simpa using hn) hq r))

/-- `assign_and_propagate_units` (substitute.c). -/
def substituteUnits (s : Solver) (units : Array Lit) (h : UnitsPre units units.size s) : Solver :=
  substituteUnitsLoop units units.size s h

/-! ### `determine_representatives` -/

/-- The state of the depth-first search of `determine_representatives` (substitute.c). -/
structure SubstDR where
  repr : Array UInt32
  mark : Array UInt32
  reach : Array UInt32
  scc : Array UInt32
  work : Array UInt32
  units : Array Lit
  reached : UInt32 := 0
  inconsistent : Bool := false
  ticks : UInt64 := 0
  /-- the fuel of the search ran out (a failed check) -/
  exhausted : Bool := false

/-- The smallest `reach` of the active literals in the binary watches `ws` from position `j`. -/
def drMinReach (s : Solver) (reach : Array UInt32) (ws : WVec) (j : Nat) (r : UInt32) : UInt32 :=
  if h : j < ws.size then
    let w := ws[j]
    if watchIsBinary w then
      let other := watchLit w
      let r := if s.isActive (IDX other) && reach[other.toNat]! < r then reach[other.toNat]! else r
      drMinReach s reach ws (j + 1) r
    else drMinReach s reach ws (j + 2) r
  else r
termination_by ws.size - j

/-- Push the unmarked active literals of the binary watches `ws` from position `j` on `work`. -/
def drPushOthers (s : Solver) (mark : Array UInt32) (ws : WVec) (j : Nat) (work : Array UInt32) :
    Array UInt32 :=
  if h : j < ws.size then
    let w := ws[j]
    if watchIsBinary w then
      let other := watchLit w
      let work := if s.isActive (IDX other) && mark[other.toNat]! == 0 then work.push other else work
      drPushOthers s mark ws (j + 1) work
    else drPushOthers s mark ws (j + 2) work
  else work
termination_by ws.size - j

/-- The position of the last occurrence of `lit` in `scc` below `e` (`0` if there is none). -/
def sccBegin (scc : Array UInt32) (lit : UInt32) : Nat → Nat
  | 0 => 0
  | e + 1 => if scc[e]! == lit then e else sccBegin scc lit e

/-- The smallest literal of `scc` from position `i` below `e`. -/
def sccMin (scc : Array UInt32) (e : Nat) (i : Nat) (m : UInt32) : UInt32 :=
  if i < e then sccMin scc e (i + 1) (if scc[i]! < m then scc[i]! else m) else m
termination_by e - i

/-- The members of a completed component (positions `i` to `e` of `scc`) get the representative
  `minLit`; a component containing both literals of a variable makes the formula inconsistent, and
  a root reaching both literals of a variable is a failed literal. -/
def drAssign (root : Lit) (markRoot minLit : UInt32) (scc : Array UInt32) (e : Nat) (i : Nat)
    (d : SubstDR) (failed : Bool) : SubstDR × Bool :=
  if i < e then
    let other := scc[i]!
    let d := { d with repr := d.repr.set! other.toNat minLit, reach := d.reach.set! other.toNat UINT_MAX }
    let notOther := NOT other
    let reprNotOther := d.repr[notOther.toNat]!
    if reprNotOther == INVALID_LIT then drAssign root markRoot minLit scc e (i + 1) d failed
    else if minLit == reprNotOther then
      ({ d with units := d.units.push minLit, inconsistent := true }, failed)
    else if failed then drAssign root markRoot minLit scc e (i + 1) d failed
    else if markRoot > d.mark[notOther.toNat]! then drAssign root markRoot minLit scc e (i + 1) d failed
    else drAssign root markRoot minLit scc e (i + 1) { d with units := d.units.push (NOT root) } true
  else (d, failed)
termination_by e - i

/-- The work loop of `determine_representatives` (substitute.c) from `root` (Tarjan's algorithm
  with an explicit work stack; `INVALID_LIT` on the work stack marks a literal whose successors were
  pushed).
  -- FUEL: every iteration pops a work entry or marks a literal (pushing at most its binary watches
  and the marker), so `fuel = 4 * LITS + 2 * (watch words) + 2` suffices; running out of fuel is a
  failed check. -/
def drWork (s : Solver) (root : Lit) (markRoot : UInt32) : Nat → SubstDR → Bool → SubstDR × Bool
  | 0, d, failed => ({ d with exhausted := true }, failed)
  | fuel + 1, d, failed =>
    if d.inconsistent || d.work.size == 0 then (d, failed) else
    let lit := d.work.back!
    if lit == INVALID_LIT then
      let work := d.work.pop
      let lit := work.back!
      let work := work.pop
      let ws := s.watchesOf (NOT lit)
      let d := { d with work := work, ticks := d.ticks + 1 + cacheLines (UInt64.ofNat ws.size) }
      let reachLit := drMinReach s d.reach ws 0 d.reach[lit.toNat]!
      if reachLit != d.mark[lit.toNat]! then
        drWork s root markRoot fuel { d with reach := d.reach.set! lit.toNat reachLit } failed
      else
        let e := d.scc.size
        let b := sccBegin d.scc lit e
        let minLit := if e - b > 1 then sccMin d.scc e b lit else lit
        let scc := d.scc
        let (d, failed) := drAssign root markRoot minLit scc e b { d with scc := d.scc.shrink b } failed
        if d.inconsistent then (d, failed) else drWork s root markRoot fuel d failed
    else if d.mark[lit.toNat]! == 0 then
      let reached := d.reached + 1
      let ws := s.watchesOf (NOT lit)
      let mark := d.mark.set! lit.toNat reached
      let work := drPushOthers s mark ws 0 (d.work.push INVALID_LIT)
      let ticks := d.ticks + 1 + cacheLines (UInt64.ofNat ws.size)
      drWork s root markRoot fuel { d with work := work, scc := d.scc.push lit, reached := reached, mark := mark, reach := d.reach.set! lit.toNat reached, ticks := ticks } failed
    else drWork s root markRoot fuel { d with work := d.work.pop } failed

/-- The loop of `determine_representatives` (substitute.c) over the roots from literal `i` on. -/
def drRoots (s : Solver) (fuel : Nat) (i : Nat) (d : SubstDR) : SubstDR :=
  if i < 2 * s.vars.toNat then
    if d.inconsistent || d.exhausted then d else
    let root := UInt32.ofNat i
    if d.mark[i]! != 0 || !s.isActive (IDX root) then drRoots s fuel (i + 1) d
    else drRoots s fuel (i + 1) (drWork s root (d.reached + 1) fuel { d with work := d.work.push root } false).1
  else d
termination_by 2 * s.vars.toNat - i

/-- The depth-first search of `determine_representatives` (substitute.c). -/
def drSearch (s : Solver) : SubstDR :=
  let lits := 2 * s.vars.toNat
  let words := s.watches.foldl (fun n ws => n + ws.size) 0
  let d : SubstDR := { repr := Array.replicate lits INVALID_LIT, mark := Array.replicate lits 0, reach := Array.replicate lits 0, scc := #[], work := #[], units := #[] }
  drRoots s (4 * lits + 2 * words + 2) 0 d

/-- The certificate of `determine_representatives` (erased): the propagation of its units. -/
abbrev DRPre (s : Solver) : Prop :=
  s.drSearch.exhausted = false →
    UnitsPre s.drSearch.units s.drSearch.units.size (ADD! s substitute_ticks s.drSearch.ticks)

/-- Port of `determine_representatives` (substitute.c). -/
def determineRepresentatives (s : Solver) (h : DRPre s) : Array UInt32 × Solver :=
  let d := s.drSearch
  -- running out of fuel is a failed check
  if hx : d.exhausted then (d.repr, { s with notPorted := true }) else
  let s := ADD! s substitute_ticks d.ticks
  let s := s.substituteUnits d.units (h (by simpa using hx))
  -- C asserts that a component with both literals of a variable makes the solver inconsistent
  -- (checked)
  if d.inconsistent && !s.inconsistent then (d.repr, { s with notPorted := true }) else
  (d.repr.mapIdx (fun l r => if r == INVALID_LIT then UInt32.ofNat l else r), s)

/-! ### `substitute_binaries` -/

/-- The watches of `lit` in `substitute_binaries` (substitute.c) from position `j`: the
  substituted binary watches kept in the list of `lit` (if it is its own representative) or moved
  to the list of its representative (`delayed`), the units and the deleted binary clauses. Large
  watches are dropped. -/
def sbList (repr : Array UInt32) (lit : Lit) (ws : WVec) (j : Nat) (out delayed : Array UInt32)
    (units : Array Lit) (deleted : Array (Lit × Lit)) :
    Array UInt32 × Array UInt32 × Array Lit × Array (Lit × Lit) :=
  if h : j < ws.size then
    let src := ws[j]
    if !watchIsBinary src then sbList repr lit ws (j + 1) out delayed units deleted else
    let other := watchLit src
    let reprLit := repr[lit.toNat]!
    let reprOther := repr[other.toNat]!
    if reprOther == NOT reprLit then
      sbList repr lit ws (j + 1) out delayed units (if lit < other then deleted.push (lit, other) else deleted)
    else if reprOther == reprLit then
      sbList repr lit ws (j + 1) out delayed (if lit < other then units.push reprLit else units)
        (if lit < other then deleted.push (lit, other) else deleted)
    else
      let dst := binaryWatch reprOther
      if lit == reprLit then sbList repr lit ws (j + 1) (out.push dst) delayed units deleted
      else sbList repr lit ws (j + 1) out (delayed.push dst) units deleted
  else (out, delayed, units, deleted)
termination_by ws.size - j

/-- The loop of `substitute_binaries` (substitute.c) over the literals from `i` below `n`. -/
def sbLoop (repr : Array UInt32) (n i : Nat) (s : Solver) (units : Array Lit) (deleted : Array (Lit × Lit)) :
    Solver × Array Lit × Array (Lit × Lit) :=
  if i < n then
    let lit := UInt32.ofNat i
    let (out, delayed, units, deleted) := sbList repr lit (s.watchesOf lit) 0 #[] #[] units deleted
    let s := s.modifyWatches lit (fun _ => ⟨out⟩)
    let reprLit := repr[i]!
    let s := if lit == reprLit then s else s.modifyWatches reprLit (fun ws => ⟨ws.data ++ delayed⟩)
    sbLoop repr n (i + 1) s units deleted
  else (s, units, deleted)
termination_by n - i

/-- The certificate of `substitute_binaries` (erased): the propagation of its units. -/
abbrev SBPre (s : Solver) (repr : Array UInt32) : Prop :=
  s.inconsistent = false →
    UnitsPre (sbLoop repr (2 * s.vars.toNat) 0 s #[] #[]).2.1 (sbLoop repr (2 * s.vars.toNat) 0 s #[] #[]).2.1.size
      (sbLoop repr (2 * s.vars.toNat) 0 s #[] #[]).1

/-- Port of `substitute_binaries` (substitute.c). -/
def substituteBinaries (s : Solver) (repr : Array UInt32) (h : SBPre s repr) : Solver :=
  if hi : s.inconsistent then s else
  let r := sbLoop repr (2 * s.vars.toNat) 0 s #[] #[]
  let s := r.1.substituteUnits r.2.1 (by exact h (by simpa using hi))
  r.2.2.foldl (fun s (lit, other) => s.deleteBinary lit other) s

/-! ### `substitute_clauses` -/

/-- The scan of the literals of a large clause in `substitute_clauses` (substitute.c) from position
  `i`: the substituted literals not false and not duplicated (marked in `marks`) and whether the
  clause shrinks, is satisfied, changes or is tautological. -/
structure SCScan where
  clause : Array Lit := #[]
  marks : ByteArray
  shrink : Bool := false
  satisfied : Bool := false
  substitute : Bool := false
  tautological : Bool := false

def scScan (s : Solver) (repr : Array UInt32) (c : Ref) (i : Nat) (r : SCScan) : SCScan :=
  if i < (s.arena.size c).toNat then
    let lit := s.arena.lit c i
    let v := s.value lit
    if vNeg v then scScan s repr c (i + 1) { r with shrink := true }
    else if vPos v then { r with satisfied := true } else
    let reprLit := repr[lit.toNat]!
    let rv := s.value reprLit
    if vNeg rv then scScan s repr c (i + 1) { r with shrink := true }
    else if vPos rv then { r with satisfied := true } else
    let r := if lit != reprLit then { r with substitute := true } else r
    if r.marks.get! reprLit.toNat != 0 then scScan s repr c (i + 1) { r with shrink := true }
    else if r.marks.get! (NOT reprLit).toNat != 0 then { r with tautological := true }
    else scScan s repr c (i + 1) { r with marks := r.marks.set! reprLit.toNat 1, clause := r.clause.push reprLit }
  else r
termination_by (s.arena.size c).toNat - i

/-- The in-place update of a large clause in `substitute_clauses` (substitute.c) to the literals
  `lits` of at least three literals. -/
def scRewrite (s : Solver) (c : Ref) (lits : Array Lit) : Solver :=
  let oldSize := (s.arena.size c).toNat
  let a := (List.range lits.size).foldl (fun a i => a.setLit c i lits[i]!) s.arena
  if lits.size < oldSize then
    let a := (a.setSize c (UInt32.ofNat lits.size)).setSearched c 2
    let a := if !a.shrunken c then (a.setShrunken c true).setLit c (oldSize - 1) INVALID_LIT else a
    { s with arena := a }
  else { s with arena := a }

/-- The loop of `substitute_clauses` (substitute.c) over the clauses `cs`. -/
def scLoop (repr : Array UInt32) : List Ref → Solver → Array Lit → Array Ref → Solver × Array Lit × Array Ref
  | [], s, units, garbage => (s, units, garbage)
  | c :: cs, s, units, garbage =>
    if s.arena.garbage c then scLoop repr cs s units garbage else
    let r := scScan s repr c 0 { marks := s.marks }
    let clear (s : Solver) : Solver :=
      { s with marks := r.clause.foldl (fun m l => m.set! l.toNat 0) r.marks }
    if r.satisfied || r.tautological then
      scLoop repr cs (clear (s.markClauseAsGarbage c)) units garbage
    else if r.substitute || r.shrink then
      let size := r.clause.size
      if size == 0 then ({ s with inconsistent := true, marks := r.marks }, units, garbage)
      else if size == 1 then scLoop repr cs (clear s) (units.push r.clause[0]!) (garbage.push c)
      else if size == 2 then
        scLoop repr cs (clear ((s.newBinaryClause r.clause[0]! r.clause[1]!).markClauseAsGarbage c)) units garbage
      else scLoop repr cs (clear (s.scRewrite c r.clause)) units garbage
    else scLoop repr cs (clear s) units garbage

/-- The certificate of `substitute_clauses` (erased): the propagation of its units. -/
abbrev SCPre (s : Solver) (repr : Array UInt32) : Prop :=
  s.inconsistent = false →
    UnitsPre (scLoop repr (s.arena.clauseRefsFrom 0).toList s #[] #[]).2.1
      (scLoop repr (s.arena.clauseRefsFrom 0).toList s #[] #[]).2.1.size
      (scLoop repr (s.arena.clauseRefsFrom 0).toList s #[] #[]).1

/-- Port of `substitute_clauses` (substitute.c). -/
def substituteClauses (s : Solver) (repr : Array UInt32) (h : SCPre s repr) : Solver :=
  if hi : s.inconsistent then s else
  let r := scLoop repr (s.arena.clauseRefsFrom 0).toList s #[] #[]
  let s := r.1.substituteUnits r.2.1 (by exact h (by simpa using hi))
  r.2.2.foldl (fun s c => s.markClauseAsGarbage c) s

/-! ### The equivalences -/

/-- `add_representative_equivalences` (substitute.c): the active variables that are not their
  own representatives are eliminated (`none` if inconsistent). -/
def substituteEliminate (s : Solver) (repr : Array UInt32) : Option (Array Bool) :=
  if s.inconsistent then none else
  some ((Array.range s.vars.toNat).map fun idx =>
    let lit := LIT (UInt32.ofNat idx)
    s.isActive (UInt32.ofNat idx) && repr[lit.toNat]! != lit)

/-- The loop of `remove_representative_equivalences` (substitute.c) over the variables from `idx`
  on: every substituted variable is eliminated and its equivalence with its representative pushed
  on the extension stack. -/
def removeEquivalences (repr : Array UInt32) (eliminate : Array Bool) (idx : Nat) (s : Solver) : Solver :=
  if idx < eliminate.size then
    if !eliminate[idx]! then removeEquivalences repr eliminate (idx + 1) s else
    let lit := LIT (UInt32.ofNat idx)
    let other := repr[lit.toNat]!
    let s := INC! s substituted
    let s := s.markEliminatedVariable (UInt32.ofNat idx)
    let ov := s.value other
    let s :=
      if s.options.incremental != 0 || ov != 0 then
        let s := if !vPos ov then s.weakenBinary (NOT lit) other else s
        if !vNeg ov then s.weakenBinary lit (NOT other) else s
      else (s.weakenBinary (NOT lit) other).weakenUnit lit
    removeEquivalences repr eliminate (idx + 1) s
  else s
termination_by eliminate.size - idx

/-- Port of `remove_representative_equivalences` (substitute.c). -/
def removeRepresentativeEquivalences (s : Solver) (repr : Array UInt32) (eliminate : Option (Array Bool)) :
    Solver :=
  if s.inconsistent then s else
  match eliminate with
  | some e => removeEquivalences repr e 0 s
  | none => s

/-! ### Rounds -/

/-- The certificates of a round of `substitute_round` (erased): the propagations of the units of
  determining the representatives, of substituting binaries and of substituting clauses. -/
abbrev RoundPre (s : Solver) : Prop :=
  DRPre s ∧ ∀ h1 : DRPre s, (s.determineRepresentatives h1).2.notPorted = false →
    SBPre (s.determineRepresentatives h1).2 (s.determineRepresentatives h1).1 ∧
    ∀ h2, SCPre ((s.determineRepresentatives h1).2.substituteBinaries (s.determineRepresentatives h1).1 h2)
      (s.determineRepresentatives h1).1

/-- Port of `substitute_round` (substitute.c): returns whether variables were removed. -/
def substituteRound (s : Solver) (h : RoundPre s) : Bool × Solver :=
  let active := s.active
  let r := s.determineRepresentatives h.1
  let repr := r.1
  let s := r.2
  if hn : s.notPorted then (false, s) else
  have h2 := h.2 h.1 (by simpa using hn)
  let eliminate := s.substituteEliminate repr
  let s := s.substituteBinaries repr h2.1
  let s := s.substituteClauses repr (h2.2 h2.1)
  let s := s.removeRepresentativeEquivalences repr eliminate
  (!s.inconsistent && active - s.active != 0, s)

/-- The state from which `substitute_rounds` propagates the whole trail at the end. -/
def substPropState (s : Solver) : Solver :=
  { s.watchLargeClauses with largeClausesWatchedAfterBinaryClauses := true, propagate := 0 }

/-- The certificates of substitution (erased; proved in `Proofs`): the invariant `Kr` at the
  start of a round gives the certificates of the round and is kept by a round that removed
  variables; `Ke` holds when the rounds end and gives the certificate of the final propagation;
  `Ks` at the start of `kissat_substitute` gives `Kr` and the option bound
  `substituterounds ≥ 1` (so the first round always runs). -/
structure SubstHooks (Ks Kr Ke : Solver → Prop) : Prop where
  pre : ∀ s : Solver, Kr s → RoundPre s
  next : ∀ (s : Solver) (h : RoundPre s), Kr s → (s.substituteRound h).1 = true → Kr (s.substituteRound h).2
  last : ∀ (s : Solver) (h : RoundPre s), Kr s → Ke (s.substituteRound h).2
  fin : ∀ s : Solver, Ke s → s.inconsistent = false → s.notPorted = false → PropPre none s.substPropState
  start : ∀ s : Solver, Ks s → s.inconsistent = false →
    Kr { s with largeClausesWatchedAfterBinaryClauses := false } ∧ 1 ≤ s.options.substituterounds

/-- The rounds of `substitute_rounds` (substitute.c) from `round` on; the erased precondition
  gives `Ke` if no round runs. -/
def substituteRoundsLoop {Ks Kr Ke : Solver → Prop} (hk : SubstHooks Ks Kr Ke) (complete : Bool)
    (round maxRounds : Nat) (s : Solver) (h : Kr s ∧ (¬ round ≤ maxRounds → Ke s)) : Solver :=
  if round ≤ maxRounds then
    let before := s.stats.substitute_ticks
    let r := s.substituteRound (hk.pre s h.1)
    let more := r.1
    let s' := r.2
    if hm : !more then s' else
    let ticks := s'.stats.substitute_ticks - before
    let stop := !complete &&
      let reference := s'.stats.search_ticks - s'.last.ticksProbe
      let fraction := s'.options.substituteeffort.toFloat * 1e-3
      ticks > (fraction * reference.toFloat).toUInt64
    if stop then s' else substituteRoundsLoop hk complete (round + 1) maxRounds s'
      ⟨hk.next s _ h.1 (by simpa using hm), fun _ => hk.last s _ h.1⟩
  else s
termination_by maxRounds + 1 - round

theorem substituteRoundsLoop_Ke {Ks Kr Ke : Solver → Prop} (hk : SubstHooks Ks Kr Ke) (complete : Bool)
    (round maxRounds : Nat) (s : Solver) (h : Kr s ∧ (¬ round ≤ maxRounds → Ke s)) :
    Ke (substituteRoundsLoop hk complete round maxRounds s h) := by
  rw [substituteRoundsLoop]
  split
  · dsimp only
    split
    · exact hk.last s _ h.1
    · split
      · exact hk.last s _ h.1
      · exact substituteRoundsLoop_Ke hk complete (round + 1) maxRounds _ _
  · rename_i hr; exact h.2 hr
termination_by maxRounds + 1 - round

/-- Port of `substitute_rounds` (substitute.c). -/
def substituteRounds {Ks Kr Ke : Solver → Prop} (hk : SubstHooks Ks Kr Ke) (s : Solver) (complete : Bool)
    (h : Kr s ∧ (¬ 1 ≤ s.options.substituterounds → Ke s)) : Solver :=
  -- substitutions: STATISTIC
  let s' := substituteRoundsLoop hk complete 1 s.options.substituterounds s h
  if hc : s'.inconsistent || s'.notPorted then s' else
  let t := s'.substPropState
  (t.probingPropagate none true (hk.fin s' (substituteRoundsLoop_Ke hk complete 1 _ s h)
    (by simp_all) (by simp_all))).1

/-- Port of `kissat_substitute` (substitute.c). -/
def substitute {Ks Kr Ke : Solver → Prop} (hk : SubstHooks Ks Kr Ke) (complete : Bool) (s : Solver)
    (h : Ks s) : Solver :=
  if hi : s.inconsistent then s else
  have h' := hk.start s h (by simpa using hi)
  let s := { s with largeClausesWatchedAfterBinaryClauses := false }
  if s.options.substitute == 0 then s
  else if s.terminationFlagged then s
  else s.substituteRounds hk complete ⟨h'.1, fun hr => absurd h'.2 hr⟩

end Solver
end LeanKissat
