import LeanKissat.Core.Import
import LeanKissat.Core.SortLits

/-!
# The extension stack (`weaken.c`, `extend.c`)

Removed clauses are pushed on the extension stack as witness-labelled clauses of external
literals: first the witness (`blocking`), then the other literals that are not false. After a
satisfying assignment of the remaining formula is found, `kissat_extend` walks the stack downwards
and assigns the eliminated variables so that every pushed clause is satisfied.

Counters of kind `METRIC` (`weakened`) are not kept.
-/

namespace LeanKissat
namespace Solver

/-! ### Weakening (`weaken.c`) -/

/-- `push_witness_literal` (weaken.c). -/
def pushWitnessLiteral (s : Solver) (ilit : Lit) : Solver :=
  { s with extend := s.extend.push ⟨true, s.exportLiteral ilit⟩ }

/-- `push_clause_literal` (weaken.c): false literals are not pushed. -/
def pushClauseLiteral (s : Solver) (ilit : Lit) : Solver :=
  if vNeg (s.value ilit) then s
  else { s with extend := s.extend.push ⟨false, s.exportLiteral ilit⟩ }

/-- `kissat_weaken_binary` (weaken.c). -/
def weakenBinary (s : Solver) (lit other : Lit) : Solver :=
  (s.pushWitnessLiteral lit).pushClauseLiteral other

/-- `kissat_weaken_clause` (weaken.c): the clause `c` with witness `lit`. -/
def weakenClause (s : Solver) (lit : Lit) (c : Ref) : Solver :=
  (s.arena.lits c).foldl (fun s other => if lit != other then s.pushClauseLiteral other else s)
    (s.pushWitnessLiteral lit)

/-- `kissat_weaken_unit` (weaken.c). -/
def weakenUnit (s : Solver) (lit : Lit) : Solver :=
  s.pushWitnessLiteral lit

/-! ### Extension (`extend.c`) -/

/-- `undo_eliminated_assignment` (extend.c): the eliminated variables assigned by a previous
  extension are unassigned. -/
def undoEliminatedAssignment (s : Solver) : Solver :=
  { s with
    eliminated := (List.range s.etrail.size).foldl (fun ev i => ev.set! (s.etrail.get! i).toNat 0) s.eliminated
    etrail := .empty }

/-- `extend_assign` (extend.c): the eliminated external literal `lit` is assigned true. -/
def extendAssign (s : Solver) (lit : Int) : Solver :=
  let pos := s.importLit.get! lit.natAbs
  { s with
    eliminated := s.eliminated.set! pos.toNat (if lit < 0 then VAL_FALSE else VAL_TRUE)
    etrail := s.etrail.push pos }

/-- One literal of a witness-labelled clause in `kissat_extend` (extend.c): whether it satisfies
  the clause, and the unassigned eliminated literal with the largest position so far (`pos`,
  `eliminated`, with `eliminated = 0` if there is none). -/
def extendExamine (s : Solver) (elit : Int) (pos : UInt32) (eliminated : Int) : Bool × UInt32 × Int :=
  let eidx := elit.natAbs
  let ilit := s.importLit.get! eidx
  if s.importBits.get! eidx &&& ImportBits.eliminated != 0 then
    let v := s.eliminated.get! ilit.toNat
    let v := if elit < 0 then v.neg else v
    if vPos v then (true, pos, eliminated)
    else if v == 0 && (eliminated == 0 || pos < ilit) then (false, ilit, elit)
    else (false, pos, eliminated)
  else
    let v := s.value ilit
    let v := if elit < 0 then v.neg else v
    (vPos v, pos, eliminated)

/-- The loop of `kissat_extend` (extend.c) over the extension stack below position `p`;
  `satisfied`, `pos` and `eliminated` describe the part of the current witness-labelled clause
  above `p`. At its witness (`blocking`) an unsatisfied clause is satisfied by assigning its
  unassigned eliminated literal with the largest position, or else its witness. -/
def extendLoop (s : Solver) : Nat → Bool → UInt32 → Int → Solver
  | 0, _, _, _ => s
  | p + 1, satisfied, pos, eliminated =>
    let ext := s.extend[p]!
    let elit := ext.lit
    let (satisfied, pos, eliminated) :=
      if satisfied then (true, pos, eliminated) else s.extendExamine elit pos eliminated
    if ext.blocking then
      let s := if satisfied then s
        else if eliminated != 0 && eliminated != elit then s.extendAssign eliminated
        else s.extendAssign elit
      extendLoop s p false UINT_MAX 0
    else extendLoop s p satisfied pos eliminated

/-- Port of `kissat_extend` (extend.c). -/
def extendSolution (s : Solver) : Solver :=
  let s := { s with extended := true }
  let s := s.undoEliminatedAssignment
  s.extendLoop s.extend.size false UINT_MAX 0

/-- The extension triggered by `kissat_value` (internal.c) for an eliminated variable: C extends
  lazily at the first value query of an eliminated variable; the port extends once after a
  satisfiable result (the extension only writes the values of eliminated variables). -/
def extendIfNeeded (s : Solver) : Solver :=
  if !s.extended && s.extend.size != 0 then s.extendSolution else s

end Solver
end LeanKissat
