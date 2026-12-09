import LeanKissat.Proofs.RedFlush
import LeanKissat.Proofs.ArenaSeg

namespace LeanKissat
namespace Solver

theorem rewatchClauses_list (s : Solver) (start : Ref) :
    s.rewatchClauses start = (s.arena.clauseRefsFrom start).toList.foldl rewatchClause s := by
  unfold rewatchClauses; rw [Array.foldl_toList]

theorem rewatchClauses_eq {s : Solver} {start : Ref} {refs : List Ref}
    (h : Arena.LayoutTo s.arena start s.arena.sizeWards refs) :
    s.rewatchClauses start = (s.arena.chain start s.arena.sizeWards).foldl rewatchClause s := by
  unfold rewatchClauses; rw [Arena.clauseRefsFrom_eq h, List.foldl_toArray]

end Solver
end LeanKissat
