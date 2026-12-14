import LeanKissat.Proofs.KittenTerm
import LeanKissat.Proofs.KittenReset
import LeanKissat.Proofs.KittenCore

/-!
# Kitten: solving and the clausal core (`kitten.c`)
-/

namespace LeanKissat
namespace Kitten

/-- The start of `kitten_solve` (kitten.c): `reset_incremental` if the status is not 0, else
  `completely_backtrack_to_root_level`. -/
def solveStart (k : Kitten) : Kitten :=
  if k.status != 0 then k.resetIncremental else k.completelyBacktrackToRootLevel

theorem solveStart_spec (k : Kitten) (h : KInv k) :
    RootSt k k.solveStart ∧ k.solveStart.status = 0 ∧ k.solveStart.failing = INVALID := by
  unfold solveStart
  split
  · exact resetIncremental_spec k h
  · rename_i hne
    have hs : k.status = 0 := by simpa using hne
    obtain ⟨V, u, s, e, -⟩ := cb_spec k h.1
    refine ⟨rootSt_cb k h.1 h.2.2, ?_, ?_⟩ <;> rw [e]
    · exact hs
    · exact h.2.1 hs

/-- `INC (kitten_solved)` in `kitten_solve` (kitten.c). -/
def incSolved (k : Kitten) : Kitten :=
  { k with kissat := { k.kissat with kitten_solved := k.kissat.kitten_solved + 1 } }

theorem incSolved_spec {k0 k : Kitten} (h : RootSt k0 k ∧ k.status = 0 ∧ k.failing = INVALID) :
    RootSt k0 k.incSolved ∧ k.incSolved.status = 0 ∧ k.incSolved.failing = INVALID :=
  ⟨⟨{ h.1.ks with }, h.1.level, h.1.trail, h.1.propagated, h.1.flag, h.1.inconsistent,
    fun hf => { h.1.kt hf with }⟩, h.2.1, h.2.2⟩

/-- The search of `kitten_solve` (kitten.c) from `propagate_units` on. DEVIATION: if
  `outOfResources` is set on entry, the search is skipped (the result is 0 in that case). -/
def solveSearch (k : Kitten) (h : KS k) (hs : k.status = 0) : Int × Kitten :=
  if k.outOfResources then (0, k) else k.propagateUnits h hs

theorem solveSearch_spec (k : Kitten) (h : KS k) (hs : k.status = 0) (hfi : k.failing = INVALID)
    (hkt : k.outOfResources = false → KT k) (h0 : k.level = 0) : SInv (k.solveSearch h hs) := by
  unfold solveSearch
  split
  · rename_i hf
    exact ⟨h, fun hf' => by rw [hf] at hf'; simp at hf', Or.inl rfl, fun e => by simp at e,
      fun _ => ⟨hs, hfi, fun hf' => by rw [hf] at hf'; simp at hf'⟩⟩
  · rename_i hf
    have hf' : k.outOfResources = false := by simpa using hf
    exact propagateUnits_spec k h hs hfi hf' (hkt hf') h0

/-- The end of `kitten_solve` (kitten.c) after the search loop. -/
def solveEnd (s : Int × Kitten) : Int × Kitten :=
  let res := if s.1 < 0 || s.2.outOfResources then 0 else s.1
  let k4 := if res == 0 && s.2.assumptions.size != 0 then s.2.resetAssumptions else s.2
  (res, { k4 with status := res })

/-- Setting the status to 0 with all assumptions reset keeps the invariant. -/
theorem KInv.status0 {k : Kitten} (h : KS k) (hkw : k.outOfResources = false → KW k)
    (ha : k.assumptions.size = 0) : KInv { k with status := 0 } := by
  refine ⟨{ h with status := Or.inl rfl, status_flag := fun hne => absurd rfl hne }, fun _ => ?_,
    fun hf => { hkw hf with }⟩
  rcases h.failing with e | ⟨_, e, _⟩
  · exact e
  · exact absurd ha e

theorem solveEnd_spec (s : Int × Kitten) (hI : SInv s) :
    KInv (solveEnd s).2 ∧ (solveEnd s).2.status = (solveEnd s).1 ∧
      ((solveEnd s).1 = 10 → (solveEnd s).2.unassigned = 0) := by
  obtain ⟨hks, hkw, hran, h10, _⟩ := hI
  have zero : ∀ k : Kitten, KS k → (k.outOfResources = false → KW k) →
      KInv (((0 : Int), { (if (0 : Int) == 0 && k.assumptions.size != 0 then k.resetAssumptions
        else k) with status := 0 }) : Int × Kitten).2 := by
    intro k hk hw
    by_cases ha : (k.assumptions.size != 0) = true
    · rw [ite_eq_left (by simp only [beq_self_eq_true, Bool.true_and]; exact ha)]
      obtain ⟨F, e, _⟩ := resetAssumptions_eq k
      have h1 := KS.resetAssumptions hk
      have h2 := fun hf => KW.resetAssumptions (hw hf)
      rw [e] at h1 h2 ⊢
      exact KInv.status0 h1 h2 rfl
    · rw [ite_eq_right (by simp only [beq_self_eq_true, Bool.true_and]; exact ha)]
      exact KInv.status0 hk hw (by simpa using ha)
  unfold solveEnd
  dsimp only
  by_cases hz : (s.1 < 0 || s.2.outOfResources) = true
  · rw [ite_eq_left hz]
    exact ⟨zero s.2 hks hkw, rfl, fun e => by simp at e⟩
  rw [ite_eq_right hz]
  have hz' : 0 ≤ s.1 ∧ s.2.outOfResources = false := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hz
    exact ⟨by omega, hz.2⟩
  by_cases h0 : s.1 = 0
  · have := zero s.2 hks hkw
    rw [h0]
    exact ⟨this, rfl, fun e => by simp at e⟩
  · rw [ite_eq_right (by simp [h0])]
    have hr : s.1 = 10 ∨ s.1 = 20 := by omega
    refine ⟨⟨{ hks with
        status := by rcases hr with e | e
                     · exact Or.inr (Or.inl e)
                     · exact Or.inr (Or.inr (Or.inl e))
        status_flag := fun _ => hz'.2 },
      fun e => absurd e h0, fun hf => { hkw hf with }⟩, rfl, h10⟩

/-- Port of `kitten_solve` (kitten.c): 10 (satisfiable), 20 (unsatisfiable under the
  assumptions) or 0 (unknown: ticks limit hit or terminated). DEVIATION: returns 0 when
  `outOfResources` is set (the arena reached `MAX_REF` or the queue stamp wrapped), and then
  skips the search if the flag is set on entry (see `solveSearch`). The counters `kitten_sat`,
  `kitten_unsat` and `kitten_unknown` are statistics that Kissat only maintains in builds with
  statistics; they are not kept. -/
def kittenSolve (k : Kitten) (h : KInv k) : Int × Kitten :=
  let k1 := k.solveStart.incSolved
  have h1 := incSolved_spec (solveStart_spec k h)
  let r := k1.solveSearch h1.1.ks h1.2.1
  have hr := solveSearch_spec k1 h1.1.ks h1.2.1 h1.2.2
    (fun hf => h1.1.kt (by rw [← h1.1.flag]; exact hf)) h1.1.level
  solveEnd (kwhileI solveCont SInv solveStep solveStep_inv r hr (solveAcc r))

theorem kittenSolve_spec (k : Kitten) (h : KInv k) :
    KInv (k.kittenSolve h).2 ∧ (k.kittenSolve h).2.status = (k.kittenSolve h).1 ∧
      ((k.kittenSolve h).1 = 10 → (k.kittenSolve h).2.unassigned = 0) := by
  unfold kittenSolve
  dsimp only
  exact solveEnd_spec _ (kwhileI_inv solveCont SInv solveStep solveStep_inv SInv
    (fun s hc hp _ => solveStep_inv s hc hp) _ _ _
    (solveSearch_spec _ _ _ (incSolved_spec (solveStart_spec k h)).2.2
      (fun hf => (incSolved_spec (solveStart_spec k h)).1.kt
        (by rw [← (incSolved_spec (solveStart_spec k h)).1.flag]; exact hf))
      (incSolved_spec (solveStart_spec k h)).1.level)).1

/-- Port of `kitten_compute_clausal_core` (kitten.c): the number of original core clauses, the
  number of learned core clauses (`*learned_ptr`) and the kitten. Preconditions (C:
  `INVALID_API_USAGE`): status 20 and antecedents tracked. -/
def kittenComputeClausalCore (k : Kitten) (h : KInv k) (hs : k.status = 20 ∧ k.antecedents = true) :
    UInt32 × UInt64 × Kitten :=
  k.computeClausalCore (h.accCore hs)

end Kitten
end LeanKissat
