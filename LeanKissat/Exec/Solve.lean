import LeanKissat.Exec.FramePre
import LeanKissat.Exec.Hooks
import LeanKissat.Exec.ReachInv
import LeanKissat.Frontend.SolverInterface

/-!
# `kissat_solve`, the solver interface of the application, and the main theorems

`solve` runs `kissat_search` on a state reached through the API of the application
(`AppReach`); the invariants of the search come from `reach_pre` (`appReach_inv`).

`solveCNF opts F` is exactly what the `lkissat` binary does after parsing a DIMACS file whose
header declares `F.maxVar` variables: create the solver with the given options (clamped to their
ranges, as when set through `kissat_options_set_opt`; C options can never be out of range),
reserve the variables (`kissat_reserve`), add every clause of `F` literal by literal
(`kissat_add`), then call `kissat_solve` (with the extension of a satisfying assignment to the
eliminated variables). Variable `v` of `F` is the external DIMACS variable `v + 1`.

The main theorems `solveCNF_unsat_sound` and `solveCNF_sat_sound` state soundness for every
option setting and every formula. Results other than 10 and 20 (unknown: limits hit, an overflowing
counter, out of resources) carry no claim. If `F` has a variable beyond `EXTERNAL_MAX_VAR`
(`CNF.ValidVars` fails), the result is 0 (`solveCNF_of_not_validVars`).
-/

namespace LeanKissat
open Std.Sat

namespace Solver

theorem procedures_ok : ∀ Φ, ProcsOK Φ procedures :=
  fun Φ => procsOK rephaseHooksC rephaseHooks reduceHooks reducePreStep decPreStep reorderPreStep probeHooksC
    probeHooksG' probePreStepC elimHooks elimPreStep preHooksC
    (reduce_ok Φ) (rephase_ok rephaseHooks (walk_ok Φ warmHooks)) (probe_ok probeHooksG' kbI_lcw Φ)
    (fun s h => eliminate_okH Φ s (elimPreStep s h))

theorem procedures_prog : ProcsProg procedures :=
  ⟨fun s h hr => by
      show (s.reduce reduceHooks (reducePreStep s h)).1 = 0 → ¬ Flagged (s.reduce reduceHooks (reducePreStep s h)).2 →
        (s.reduce reduceHooks (reducePreStep s h)).2.inconsistent = false →
          Prog s (s.reduce reduceHooks (reducePreStep s h)).2
      rw [reduce_eqP]; exact reduce_prog s h.1 hr,
    fun s h hr => by
      show ¬ Flagged (s.reorder (reorderPreStep s h)) → (s.reorder (reorderPreStep s h)).inconsistent = false →
        Prog s (s.reorder (reorderPreStep s h))
      rw [reorder_eqP]; exact reorder_prog s h.1 hr,
    fun s h hr => by
      show ¬ Flagged (s.rephase rephaseHooksC (rephasing_stable hr) h) →
        (s.rephase rephaseHooksC (rephasing_stable hr) h).inconsistent = false →
          Prog s (s.rephase rephaseHooksC (rephasing_stable hr) h)
      rw [rephase_eqG rephaseHooksC rephaseHooks]; exact rephase_prog rephaseHooks s h.1 (rephasing_stable hr) h hr,
    fun s h hr => by
      show (s.probe probeHooksC (probePreStepC s h)).1 = 0 → ¬ Flagged (s.probe probeHooksC (probePreStepC s h)).2 →
        (s.probe probeHooksC (probePreStepC s h)).2.inconsistent = false →
          Prog s (s.probe probeHooksC (probePreStepC s h)).2
      rw [probe_eqG probeHooksC probeHooksG']; exact probe_prog probeHooksG' s (probePreStepC s h) h.1 hr,
    fun s h hr => by
      show (s.eliminate elimHooks (elimPreStep s h)).1 = 0 → ¬ Flagged (s.eliminate elimHooks (elimPreStep s h)).2 →
        (s.eliminate elimHooks (elimPreStep s h)).2.inconsistent = false → Prog s (s.eliminate elimHooks (elimPreStep s h)).2
      rw [eliminate_eqG]; exact eliminate_prog s h.1 hr⟩

/-- Preprocessing meets what `kissat_search` needs from it. -/
theorem procedures_pre : PreOK procedures :=
  ⟨fun _ h => h, fun s h hf => preprocess_flagged preHooksC s h hf, fun Φ s h => preprocess_spec preHooksC Φ s h⟩

theorem reach_options {s : Solver} (h : AppReach s) : ∃ o : Options, s.options = o.clamp := by
  induction h with
  | init o => exact ⟨o, rfl⟩
  | initReserve o n =>
    refine ⟨o, ?_⟩
    have := reserve_pk (Solver.init o.clamp) n; simp only [PKey, Prod.mk.injEq] at this; rw [this.1]; rfl
  | @add t lit _ ih =>
    obtain ⟨o, ho⟩ := ih
    refine ⟨o, ?_⟩
    have := add_pk t lit; simp only [PKey, Prod.mk.injEq] at this; rw [this.1, ho]
  | conflictLimit n _ ih => exact ih
  | decisionLimit n _ ih => exact ih

/-- The states reached through the API satisfy the invariants of the search once no clause is
  incomplete. -/
theorem reach_stable {s : Solver} (h : AppReach s) : s.stable = false := by
  induction h with
  | init o => rfl
  | initReserve o n =>
    have := reserve_pk (Solver.init o.clamp) n; simp only [PKey, Prod.mk.injEq] at this; rw [this.2.1]; rfl
  | @add t lit _ ih =>
    have := add_pk t lit; simp only [PKey, Prod.mk.injEq] at this; rw [this.2.1, ih]
  | conflictLimit n _ ih => exact ih
  | decisionLimit n _ ih => exact ih

/-- Only substitution sets `large_clauses_watched_after_binary_clauses`. -/
theorem reach_lcw {s : Solver} (h : AppReach s) : s.largeClausesWatchedAfterBinaryClauses = false := by
  induction h with
  | init o => rfl
  | initReserve o n =>
    have := reserve_pk (Solver.init o.clamp) n; simp only [PKey, Prod.mk.injEq] at this; rw [this.2.2.2.2.2.2.1]; rfl
  | @add t lit _ ih =>
    have := add_pk t lit; simp only [PKey, Prod.mk.injEq] at this; rw [this.2.2.2.2.2.2.1, ih]
  | conflictLimit n _ ih => exact ih
  | decisionLimit n _ ih => exact ih

theorem reach_pre {s : Solver} (h : AppReach s) (hc : s.clause.size = 0) : SearchPre s :=
  ⟨fun hnf hi => ⟨⟨_, ((appReach_inv h).2 hc hnf hi).1⟩, reach_options h, ((appReach_inv h).2 hc hnf hi).2⟩,
    reach_stable h, reach_lcw h⟩

/-- `kissat_solve` (internal.c) followed by the extension of a satisfying assignment to the
  eliminated variables (C extends lazily in `kissat_value`, see `extendIfNeeded`). -/
def solve (s : Solver) (h : AppReach s) : UInt32 × Solver :=
  -- `kissat_require (EMPTY_STACK (solver->clause))` and `kissat_require (!GET (searches))` abort
  -- in C (`kissat_fatal`)
  if hc : s.clause.size != 0 || s.nSearches != 0 then (0, { s with outOfResources := true }) else
  let (res, s) := search procedures procedures_ok procedures_prog procedures_pre s
    (reach_pre h (by simp at hc; exact hc.1))
  if res == 10 then (res, s.extendIfNeeded) else (res, s)

end Solver

/-- A solver state handed to the frontend before `kissat_solve`, with the proof that it is
  reachable through the API calls of the application (erased at runtime). -/
abbrev ISolver := { s : Solver // AppReach s }

open Frontend in
/-- The frontend's options are already clamped (`kissat_set_option`), so `o.clamp = o`. -/
instance : SolverInterface ISolver where
  Solved := Solver
  init o := ⟨Solver.init o.clamp, .init o⟩
  initReserve o n := ⟨(Solver.init o.clamp).reserve n (Solver.init_reservePre o.clamp n),
    by rw [Solver.reserve_eqP]; exact .initReserve o n⟩
  add s lit := ⟨s.1.add lit.toInt (Solver.addPre_reach s.2 lit.toInt), by rw [Solver.add_eqP]; exact .add lit.toInt s.2⟩
  solve s lim := do
    let s : ISolver := match lim.conflicts with
      | some n => ⟨s.1.setConflictLimit n, .conflictLimit n s.2⟩ | none => s
    let s : ISolver := match lim.decisions with
      | some n => ⟨s.1.setDecisionLimit n, .decisionLimit n s.2⟩ | none => s
    let (res, s) := Solver.solve s.1 s.2
    let r : SolveResult := if res == 10 then .sat else if res == 20 then .unsat else .unknown
    if s.outOfResources then
      IO.eprintln "c [lkissat] stopped: out of resources (C Kissat aborts here)"
    pure (r, s)
  value s lit := Int32.ofInt (s.valueOf lit.toInt)
  statistics s := s.statsOut.toStats

/-! ### The main theorems -/

theorem reach_addClause {s : Solver} (h : AppReach s) (c : CNF.Clause Nat) : AppReach (addClause s c) := by
  unfold addClause
  refine .add 0 ?_
  generalize c.literals = L
  induction L generalizing s with
  | nil => exact h
  | cons l L ih => exact ih (.add _ h)

theorem reach_foldAddClause (L : List (CNF.Clause Nat)) : ∀ {s : Solver}, AppReach s →
    AppReach (L.foldl addClause s) := by
  induction L with
  | nil => intro s h; exact h
  | cons c L ih => intro s h; exact ih (reach_addClause h c)

theorem reach_cnf (opts : Options) (F : CNF Nat) :
    AppReach (F.clauses.foldl addClause ((Solver.init opts.clamp).reserveP F.maxVar)) := by
  rw [← Array.foldl_toList]
  exact reach_foldAddClause _ (.initReserve opts _)

/-- Initialize, reserve the variables (`kissat_reserve` after the `p cnf` header), add all
  clauses of `F`, and solve. -/
noncomputable def solveCNF (opts : Options) (F : CNF Nat) : UInt32 × Solver :=
  Solver.solve (F.clauses.foldl addClause ((Solver.init opts.clamp).reserveP F.maxVar)) (reach_cnf opts F)

open Solver in
theorem solve_eq {s : Solver} (h : AppReach s) (hc : s.clause.size = 0) (hs : s.nSearches = 0) :
    solve s h = (let r := search procedures procedures_ok procedures_prog procedures_pre s (reach_pre h hc)
      if r.1 == 10 then (r.1, r.2.extendIfNeeded) else r) := by
  unfold solve
  split
  · rename_i h'; simp [hc, hs] at h'
  · rfl

open Solver in
/-- A flagged state that is not inconsistent is solved with 0 (unknown). -/
theorem solve_flagged {s : Solver} (h : AppReach s) (hf : Flagged s) (hi : s.inconsistent = false) :
    (solve s h).1 = 0 := by
  unfold solve
  split
  · rfl
  · rename_i hc
    have e := search_flagged procedures_ok procedures_prog procedures_pre
      (reach_pre h (by simp at hc; exact hc.1)) hf hi
    dsimp only
    split <;> exact e

theorem maxVar_gt_of_not_validVars {F : CNF Nat} (hv : ¬ CNF.ValidVars F) :
    F.maxVar > EXTERNAL_MAX_VAR :=
  Nat.lt_of_not_le fun hm => hv fun c hc l hl => by
    have := (maxVar_spec F).1 c (Array.mem_toList_iff.mpr hc) l hl; omega

open Solver in
/-- Adding clauses to an inconsistent or flagged state keeps `inconsistent` and the flags. -/
theorem foldAddClause_bad (L : List (CNF.Clause Nat)) :
    ∀ (s : Solver), (s.inconsistent = true ∨ Flagged s) → KFm (L.foldl addClause s) s := by
  induction L with
  | nil => intro s _; exact (KF.refl _).w
  | cons c L ih =>
    intro s hb
    have h1 := addClause_bad s c hb
    exact (ih _ (h1.bad hb)).trans h1

open Solver in
/-- If `F` has a variable beyond `EXTERNAL_MAX_VAR`, `kissat_reserve` sets `outOfResources` (C
  aborts) without reserving anything, and adding the clauses keeps the state flagged and not
  inconsistent. -/
theorem import_flagged {opts : Options} {F : CNF Nat} (hv : ¬ CNF.ValidVars F) :
    Flagged (F.clauses.foldl addClause ((Solver.init opts.clamp).reserveP F.maxVar)) ∧
    (F.clauses.foldl addClause ((Solver.init opts.clamp).reserveP F.maxVar)).inconsistent = false := by
  have e : (Solver.init opts.clamp).reserveP F.maxVar =
      { Solver.init opts.clamp with outOfResources := true } := by
    unfold reserveP; rw [ite_eq_left (maxVar_gt_of_not_validVars hv)]
  have hf : Flagged ((Solver.init opts.clamp).reserveP F.maxVar) := by rw [e]; exact Or.inr rfl
  have k := foldAddClause_bad F.clauses.toList _ (Or.inr hf)
  rw [← Array.foldl_toList]
  exact ⟨k.2 hf, by rw [k.1, e]; rfl⟩

/-- If `F` has a variable beyond `EXTERNAL_MAX_VAR`, the result is 0 (unknown): the state handed to
  `kissat_solve` is flagged (`import_flagged`), and the search of a flagged state returns 0. -/
theorem solveCNF_of_not_validVars {opts : Options} {F : CNF Nat} (hv : ¬ CNF.ValidVars F) :
    (solveCNF opts F).1 = 0 :=
  solve_flagged _ (import_flagged hv).1 (import_flagged hv).2

open Solver in
/-- Soundness of UNSAT answers. -/
theorem solveCNF_unsat_sound {opts : Options} {F : CNF Nat} :
    (solveCNF opts F).1 = 20 → F.Unsat := by
  intro h20
  by_cases hv : CNF.ValidVars F
  · have hF : ∀ c ∈ F.clauses.toList, ∀ l ∈ c.literals, l.1 < 2 ^ 30 := by
      have := (maxVar_spec F).2 hv; intro c hc l hl; have := (maxVar_spec F).1 c hc l hl; omega
    unfold solveCNF at h20
    rw [solve_eq _ (solveCNF_pre hv).1 (solveCNF_pre hv).2] at h20
    dsimp only at h20
    have h20' : (search procedures procedures_ok procedures_prog procedures_pre _
        (reach_pre (reach_cnf opts F) (solveCNF_pre hv).1)).1 = 20 := by
      revert h20; split <;> simp
    rcases import_spec hv with ⟨_, hu⟩ | ⟨hf, hi⟩ | ⟨hg, _⟩
    · exact hu
    · rw [search_flagged _ _ _ _ hf hi] at h20'; simp at h20'
    · have hb := hg.base
      exact unsat_ext hg.1.imp (by have := hg.1.vars_le; have := hg.1.cap.small; omega) hF
        ((kissatSearch_spec procedures_ok procedures_prog procedures_pre _ hb.search).1 h20')
  · rw [solveCNF_of_not_validVars hv] at h20; exact absurd h20 (by decide)

open Solver in
/-- Soundness of SAT answers: the reported model satisfies `F`. -/
theorem solveCNF_sat_sound {opts : Options} {F : CNF Nat} :
    (solveCNF opts F).1 = 10 → F.Sat (modelOf (solveCNF opts F).2) := by
  intro h10
  by_cases hv : CNF.ValidVars F
  · unfold solveCNF at h10 ⊢
    rw [solve_eq _ (solveCNF_pre hv).1 (solveCNF_pre hv).2] at h10 ⊢
    dsimp only at h10 ⊢
    generalize hR : search procedures procedures_ok procedures_prog procedures_pre _
        (reach_pre (reach_cnf opts F) (solveCNF_pre hv).1) = R at h10 ⊢
    obtain ⟨r, t⟩ := R
    have hr : r = 10 := by revert h10; dsimp only; split <;> simp_all
    subst hr
    simp only [beq_self_eq_true, ite_true]
    have h10' : (search procedures procedures_ok procedures_prog procedures_pre _
        (reach_pre (reach_cnf opts F) (solveCNF_pre hv).1)).1 = 10 := by rw [hR]
    rcases import_spec hv with ⟨hi, _⟩ | ⟨hf, hi⟩ | ⟨hg, hcov⟩
    · unfold search at h10'; rw [dite_eq_left hi] at h10'; simp at h10'
    · rw [search_flagged _ _ _ _ hf hi] at h10'; simp at h10'
    · have hb := hg.base
      obtain ⟨Φ', hS⟩ := (kissatSearch_spec procedures_ok procedures_prog procedures_pre _ hb.search).2 h10'
      rw [hR] at hS
      have hcI := covS_of_coveredI hb.search.inv (fun c hc => (hcov c hc).1) (fun c hc => (hcov c hc).2)
      exact sat_final hS (covS_of_covI hg.1.noElim hb.search.imp hcI)
  · rw [solveCNF_of_not_validVars hv] at h10; exact absurd h10 (by decide)

/-- The `--plain` configuration (`setPlainOptions` applied to the defaults). -/
def plainOptions : Options :=
  { bumpreasons := 0, chrono := 0, compact := 0, eagersubsume := 0, jumpreasons := 0, otfs := 0,
    preprocess := 0, reorder := 0, rephase := 0, restartreusetrail := 0, simplify := 0, stable := 2,
    tumble := 0 }

end LeanKissat
