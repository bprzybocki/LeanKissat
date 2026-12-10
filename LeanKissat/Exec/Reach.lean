import LeanKissat.Proofs.Main

/-!
# The solver states reachable through the API calls of the application

`application.c` calls `kissat_init` (with the options set by `kissat_set_option`, hence
clamped), then `kissat_reserve` once after the DIMACS header and before any literal, then
`kissat_add` for every literal and terminating zero, then the limits and `kissat_solve`. The
parser calls the header callback before any literal, so the frontend starts again from
`kissat_init` for `kissat_reserve` (`SolverInterface.initReserve`).
-/

namespace LeanKissat

/-- The solver states reachable through the API calls of the application. -/
inductive AppReach : Solver → Prop
  | init (o : Options) : AppReach (Solver.init o.clamp)
  | initReserve (o : Options) (n : Nat) : AppReach ((Solver.init o.clamp).reserveP n)
  | add {s : Solver} (lit : Int) : AppReach s → AppReach (s.addP lit)
  | conflictLimit {s : Solver} (n : Nat) : AppReach s → AppReach (s.setConflictLimit n)
  | decisionLimit {s : Solver} (n : Nat) : AppReach s → AppReach (s.setDecisionLimit n)

end LeanKissat
