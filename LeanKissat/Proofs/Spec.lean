import LeanKissat.Search.Api
import LeanKissat.Proofs.SearchP
import Std.Sat.CNF

/-!
# Definitions of the top-level specification

Clauses of a CNF formula added through `kissat_add`, the reported model, and the input
restriction of `kissat_add`. The specification itself (`solveCNF`) and the main theorems
(`solveCNF_unsat_sound`, `solveCNF_sat_sound`) are in `Exec/Solve.lean`, after the search loop,
whose definition takes the search invariants as (erased) arguments.
-/

namespace LeanKissat
open Std.Sat

/-- External (DIMACS) literal of a CNF literal: variable `v` ↦ `v + 1`. -/
def extLit (l : Literal Nat) : Int := if l.2 then (l.1 + 1 : Int) else -((l.1 + 1 : Nat) : Int)

/-- Add one clause (`kissat_add` for each literal, then `kissat_add (solver, 0)`), with the
  non-dependent form `addP` of `kissat_add` (`Solver.add_eqP`). -/
noncomputable def addClause (s : Solver) (c : CNF.Clause Nat) : Solver :=
  (c.literals.foldl (fun s l => s.addP (extLit l)) s).addP 0

/-- The number of variables of `F` (the largest DIMACS variable). -/
def _root_.Std.Sat.CNF.maxVar (F : CNF Nat) : Nat :=
  F.clauses.foldl (fun m c => c.literals.foldl (fun m l => max m (l.1 + 1)) m) 0

/-- The model reported for variable `v` (`kissat_value (solver, v + 1) > 0`). -/
def modelOf (s : Solver) (v : Nat) : Bool := decide (s.valueOf (v + 1) > 0)

/-- Input restriction of `kissat_add`: variables (numbered from 1, `l.1 + 1`) must be at most
  `EXTERNAL_MAX_VAR`. -/
def CNF.ValidVars (F : CNF Nat) : Prop :=
  ∀ c ∈ F.clauses, ∀ l ∈ c.literals, l.1 + 1 ≤ EXTERNAL_MAX_VAR

end LeanKissat
