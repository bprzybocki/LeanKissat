import LeanKissat.Search.Api

/-!
# The propagation loops with the trail bound (models, B13)

The code's propagation loops (`Search/Propagate.lean`) have no bound: they take the certificate
`PropOK` and recurse on `vars − i`. The proofs reason about these models of the earlier code,
which stop at the bound `vars` (never reached under the certificate), and about the models of the
callers (suffix `G`). The equations `*_eqG` show that code and model compute the same.
-/

namespace LeanKissat
namespace Solver

/-- Model of `search_propagate` (propsearch.c) that stops at the bound `bound` (`vars`); under the
  certificate the bound is never reached (`searchPropagateLoop_eqG`). -/
def searchPropagateLoopG (bound : Nat) (s : Solver) (i : Nat) : Solver × Option CRef × Nat :=
  if _h : i < s.asg.trail.size ∧ i < bound then
    let lit := s.asg.trail.get! i
    let (s, res) := s.propagateLiteral none false lit
    if res.isSome then (s, res, i + 1) else searchPropagateLoopG bound s (i + 1)
  else (s, none, i)
termination_by bound - i

/-- Model of `kissat_search_propagate` (propsearch.c). -/
def searchPropagateG (s : Solver) : Solver × Option CRef :=
  let s := { s with ticks := 0 }
  let saved := s.propagate
  let (s, conflict, i) := searchPropagateLoopG s.vars.toNat s s.propagate
  let s := { s with propagate := i }
  let s := s.updateSearchPropagationStatistics saved
  let s := s.updateConflictsAndTrail conflict true true
  let s := if conflict.isSome && s.randec != 0 then { s with randec := s.randec - 1 } else s
  (s, conflict)

/-- Model of the probing propagation loop with the bound `bound`. -/
def propagateTrailLoopG (bound : Nat) (ignore : Option Ref) (s : Solver) (i : Nat) :
    Solver × Option CRef × Nat :=
  if _h : i < s.asg.trail.size ∧ i < bound then
    let lit := s.asg.trail.get! i
    let (s, res) := s.propagateLiteral ignore false lit
    if res.isSome then (s, res, i + 1) else propagateTrailLoopG bound ignore s (i + 1)
  else (s, none, i)
termination_by bound - i

/-- With no ignored clause, the probing propagation loop is the search propagation loop. -/
theorem propagateTrailLoopG_none (bound : Nat) (s : Solver) (i : Nat) :
    propagateTrailLoopG bound none s i = searchPropagateLoopG bound s i := by
  fun_induction propagateTrailLoopG bound none s i with
  | case1 s i hg lit s' res hp hres =>
    rw [searchPropagateLoopG, dite_eq_left hg]
    dsimp only
    rw [hp]
    dsimp only
    rw [ite_eq_left hres]
  | case2 s i hg lit s' res hp hres ih =>
    rw [searchPropagateLoopG, dite_eq_left hg]
    dsimp only
    rw [hp]
    dsimp only
    rw [ite_eq_right hres]
    exact ih
  | case3 s i hg =>
    rw [searchPropagateLoopG, dite_eq_right hg]

/-- Model of `kissat_probing_propagate` (proprobe.c). -/
def probingPropagateG (s : Solver) (ignore : Option Ref) (flush : Bool) : Solver × Option CRef :=
  let s := { s with ticks := 0 }
  let saved := s.propagate
  let (s, conflict, i) := propagateTrailLoopG s.vars.toNat ignore s s.propagate
  let propagated := UInt64.ofNat (i - saved)
  let s := { s with propagate := i }
  let t := s.ticks
  let s := ADD! s propagations propagated
  -- probing_propagations: METRIC; ticks: STATISTIC
  let s := ADD! s probing_ticks t
  let s := s.updateConflictsAndTrail conflict flush false
  (s, conflict)

/-! ### The loops compute as their guarded models -/

theorem searchPropagateLoop_eqG (bound : Nat) (s : Solver) (i : Nat) (h : PropOK none s i)
    (hb : s.vars.toNat = bound) : searchPropagateLoop s i h = searchPropagateLoopG bound s i := by
  rw [searchPropagateLoop, searchPropagateLoopG]
  by_cases hi : i < s.asg.trail.size
  · have hib : i < bound := by have := h.cap; omega
    rw [dite_eq_left_of_eq_true (eq_true hi),
      dite_eq_left_of_eq_true (eq_true (show i < s.asg.trail.size ∧ i < bound from ⟨hi, hib⟩))]
    by_cases hr : (s.propagateLiteral none false (s.asg.trail.get! i)).2.isSome = true
    · rw [dite_eq_left_of_eq_true (eq_true hr)]
      dsimp only
      rw [ite_eq_left hr]
    · rw [dite_eq_right_of_eq_false (eq_false hr)]
      have hdec : (s.propagateLiteral none false (s.asg.trail.get! i)).1.vars.toNat - (i + 1) <
          s.vars.toNat - i := by
        rw [h.vars hi (by simpa using hr)]
        have := h.cap
        omega
      rw [searchPropagateLoop_eqG bound _ (i + 1) _ (by rw [h.vars hi (by simpa using hr)]; exact hb)]
      dsimp only
      rw [ite_eq_right hr]
  · rw [dite_eq_right_of_eq_false (eq_false hi),
      dite_eq_right_of_eq_false (eq_false (fun h' : i < s.asg.trail.size ∧ i < bound => hi h'.1))]
termination_by s.vars.toNat - i
decreasing_by all_goals assumption

theorem propagateTrailLoop_eqG (bound : Nat) (ignore : Option Ref) (s : Solver) (i : Nat)
    (h : PropOK ignore s i) (hb : s.vars.toNat = bound) :
    propagateTrailLoop ignore s i h = propagateTrailLoopG bound ignore s i := by
  rw [propagateTrailLoop, propagateTrailLoopG]
  by_cases hi : i < s.asg.trail.size
  · have hib : i < bound := by have := h.cap; omega
    rw [dite_eq_left_of_eq_true (eq_true hi),
      dite_eq_left_of_eq_true (eq_true (show i < s.asg.trail.size ∧ i < bound from ⟨hi, hib⟩))]
    by_cases hr : (s.propagateLiteral ignore false (s.asg.trail.get! i)).2.isSome = true
    · rw [dite_eq_left_of_eq_true (eq_true hr)]
      dsimp only
      rw [ite_eq_left hr]
    · rw [dite_eq_right_of_eq_false (eq_false hr)]
      have hdec : (s.propagateLiteral ignore false (s.asg.trail.get! i)).1.vars.toNat - (i + 1) <
          s.vars.toNat - i := by
        rw [h.vars hi (by simpa using hr)]
        have := h.cap
        omega
      rw [propagateTrailLoop_eqG bound ignore _ (i + 1) _ (by rw [h.vars hi (by simpa using hr)]; exact hb)]
      dsimp only
      rw [ite_eq_right hr]
  · rw [dite_eq_right_of_eq_false (eq_false hi),
      dite_eq_right_of_eq_false (eq_false (fun h' : i < s.asg.trail.size ∧ i < bound => hi h'.1))]
termination_by s.vars.toNat - i
decreasing_by all_goals assumption

theorem searchPropagate_eqG (s : Solver) (h : PropPre none s) : s.searchPropagate h = s.searchPropagateG := by
  unfold searchPropagate searchPropagateG
  simp only [searchPropagateLoop_eqG s.vars.toNat _ _ h rfl]

theorem probingPropagate_eqG (s : Solver) (ignore : Option Ref) (flush : Bool) (h : PropPre ignore s) :
    s.probingPropagate ignore flush h = s.probingPropagateG ignore flush := by
  unfold probingPropagate probingPropagateG
  simp only [propagateTrailLoop_eqG s.vars.toNat ignore _ _ h rfl]

end Solver
end LeanKissat
