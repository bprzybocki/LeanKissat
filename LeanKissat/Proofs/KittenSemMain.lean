import LeanKissat.Proofs.KittenSemResult
import LeanKissat.Proofs.KittenSemApi
import LeanKissat.Proofs.KittenSemCore

/-!
# Kitten proofs: the semantic theorems of the API

The facts are stated for the original clauses of a kitten (`SatOrig`: the clauses added since
the last `kitten_clear`, with the exception literals removed, over the internal variables; see
`KittenSemApi` for the translation to external literals) and its assumptions.

1. `kitten_solve` answering 20 (`kittenSolve_unsat`): every model of the original clauses
   falsifies a failed assumption; without assumptions, the original clauses have no model.
2. `kitten_compute_clausal_core` (`kittenComputeClausalCore_sem`): the original core clauses
   together with the failed assumptions have no model; `kitten_traverse_core_ids` visits the
   identifiers of exactly these clauses (`kittenTraverseCoreIds_eq`), whose number is the
   result; `kitten_shrink_to_clausal_core` keeps exactly these clauses
   (`kittenShrinkToClausalCore_keeps`), which have no model if the kitten is inconsistent
   (`shrink_unsat`).
3. `kitten_fixed` (`kittenFixed_pos`, `kittenFixed_neg` in `KittenSemApi`): a literal fixed to
   true (false) is true (false) in every model of the original clauses.
4. `kitten_solve` answering 10 (`kittenSolve_model`): the values satisfy all original clauses
   (and all clauses of the arena) and all assumptions.

Every API function keeps the semantic invariant `KSem` (`KittenSemApi`, `KittenSemCore` and
`kittenSolve_sem` here). Theorems 2 and 4 together show that solving the shrunk core never
answers 10 (`definition_resolve_ne_10`), as asserted in `definition.c`.
-/

namespace LeanKissat
namespace Kitten

/-! ### The start of `kitten_solve` -/

/-- The start of `kitten_solve` (kitten.c) keeps the semantic invariant and the original
  clauses. -/
theorem solveStart_sem (k : Kitten) (h : KInv k) (hsem : KSem k) :
    KSem k.solveStart ∧ OrigEq k k.solveStart := by
  unfold solveStart
  split
  · obtain ⟨a1, a2, -⟩ := KSem.resetIncremental h hsem
    exact ⟨a1, a2⟩
  · obtain ⟨a1, a2, -⟩ := KSem.cb h hsem
    exact ⟨a1, a2⟩

/-- The end of the search answers 10 or 20 only if `outOfResources` is not set. -/
theorem solveEnd_flag (s : Int × Kitten) :
    (solveEnd s).1 ≠ 0 → (solveEnd s).2.outOfResources = false := by
  unfold solveEnd
  dsimp only
  intro hne
  have hf : s.2.outOfResources = false := by
    cases e : s.2.outOfResources
    · rfl
    · rw [e] at hne; simp at hne
  have hres : ((if s.1 < 0 || s.2.outOfResources then 0 else s.1) == 0 &&
      s.2.assumptions.size != 0) = false := by
    have : (if s.1 < 0 || s.2.outOfResources then 0 else s.1) ≠ 0 := hne
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    exact Or.inl this
  rw [ite_eq_right (by rw [hres]; decide)]
  exact hf

/-! ### `kitten_solve` -/

/-- `kitten_solve` (kitten.c) keeps the semantic invariant and the original clauses; it answers
  10 or 20 only without `outOfResources`, 10 with values that satisfy the arena and the
  assumptions, and 20 with failed assumptions that explain the conflict. -/
theorem kittenSolve_sem (k : Kitten) (h : KInv k) (hsem : KSem k) :
    KSem (k.kittenSolve h).2 ∧
      ((k.kittenSolve h).2.outOfResources = false → OrigEq k (k.kittenSolve h).2) ∧
      ((k.kittenSolve h).1 ≠ 0 → (k.kittenSolve h).2.outOfResources = false) ∧
      ((k.kittenSolve h).1 = 10 → ModelP (k.kittenSolve h).2) ∧
      ((k.kittenSolve h).1 = 20 → FailP (k.kittenSolve h).2) := by
  obtain ⟨hst, hoe⟩ := solveStart_sem k h hsem
  have h1 := incSolved_spec (solveStart_spec k h)
  have hkt1 : k.solveStart.incSolved.outOfResources = false → KT k.solveStart.incSolved :=
    fun hf => h1.1.kt (by rw [← h1.1.flag]; exact hf)
  have hr := solveSearch_spec k.solveStart.incSolved h1.1.ks h1.2.1 h1.2.2 hkt1 h1.1.level
  -- the search from `propagate_units` on
  have hs0 : StepSem k.solveStart.incSolved
      (k.solveStart.incSolved.solveSearch h1.1.ks h1.2.1) := by
    unfold solveSearch
    split
    · rename_i hf
      intro hf'
      exact absurd hf' (by rw [hf]; decide)
    · rename_i hf
      have hf' : k.solveStart.incSolved.outOfResources = false := by simpa using hf
      have hu : KSemU k.solveStart := hst hf'
      exact propagateUnits_sem incSem _ h1.1.ks h1.2.1 h1.2.2 hf' (hkt1 hf') h1.1.level
        (hu.view rfl)
        (wi_of_unassigned (k := k.solveStart.incSolved) (solveStart_vals k h hf') _ _)
  have hloop := solveLoop_sem incSem failingSem failingFlag k.solveStart.incSolved _ hr hs0
  have hI := (kwhileI_inv solveCont SInv solveStep solveStep_inv SInv
    (fun s hc hp _ => solveStep_inv s hc hp) _ hr (solveAcc _) hr).1
  have hend := solveEnd_sem _ hI hloop
  have hoe1 : OrigEq k k.solveStart.incSolved := hoe
  unfold kittenSolve
  dsimp only
  refine ⟨fun hf => (hend hf).1, fun hf => hoe1.trans (hend hf).2.1, solveEnd_flag _,
    fun e => (hend (solveEnd_flag _ (by rw [e]; decide))).2.2.1 e,
    fun e => (hend (solveEnd_flag _ (by rw [e]; decide))).2.2.2 e⟩

/-! ### Theorem 1: unsatisfiable -/

/-- The clauses of the arena of a kitten with the semantic invariant follow from its original
  clauses. -/
theorem KSemU.satAll {k : Kitten} (hsem : KSemU k) {M : Nat → Bool}
    (hM : SatOrig M k.antecedents k.klauses) : SatAll M k.antecedents k.klauses :=
  hsem.sound M hM

/-- Theorem 1: if `kitten_solve` (kitten.c) answers 20, every model of the original clauses
  falsifies a failed assumption (of the assumptions of the result, which are the assumptions
  of the input if its status is 0, and none otherwise). -/
theorem kittenSolve_unsat (k : Kitten) (h : KInv k) (hsem : KSem k)
    (h20 : (k.kittenSolve h).1 = 20) :
    ∀ M, SatOrig M k.antecedents k.klauses →
      ∃ a ∈ (k.kittenSolve h).2.assumptions, (k.kittenSolve h).2.failed[a.toNat]! = true ∧
        ¬ LitT M a.toNat := by
  intro M hM
  obtain ⟨a1, a2, a3, -, a5⟩ := kittenSolve_sem k h hsem
  have hf := a3 (by rw [h20]; decide)
  have hu := a1 hf
  have hM' : SatOrig M (k.kittenSolve h).2.antecedents (k.kittenSolve h).2.klauses :=
    (a2 hf M).mpr hM
  have hall := hu.satAll hM'
  by_cases hi : (k.kittenSolve h).2.inconsistent = INVALID
  · refine a5 h20 hi M (fun hne => ?_)
    have hks := (kittenSolve_spec k h).1.1
    rcases hks.failing with e | ⟨_, _, hc⟩
    · exact absurd e hne
    · exact hall _ (hc hf)
  · exact absurd hall (hu.inc hi M)

/-- Theorem 1 without assumptions: if `kitten_solve` (kitten.c) answers 20 and the result has
  no assumptions, the original clauses have no model. -/
theorem kittenSolve_unsat_noAssumptions (k : Kitten) (h : KInv k) (hsem : KSem k)
    (h20 : (k.kittenSolve h).1 = 20) (ha : (k.kittenSolve h).2.assumptions = #[]) :
    ∀ M, ¬ SatOrig M k.antecedents k.klauses := by
  intro M hM
  obtain ⟨a, ha', -⟩ := kittenSolve_unsat k h hsem h20 M hM
  rw [ha] at ha'
  exact absurd ha' (by simp)

/-- A kitten with the semantic invariant in status 20 without assumptions is inconsistent. -/
theorem KSemU.inconsistent_of_20 {k : Kitten} (h : KS k) (hsem : KSemU k) (hs : k.status = 20)
    (ha : k.assumptions = #[]) : k.inconsistent ≠ INVALID := by
  intro hi
  have hfi : k.failing = INVALID := by
    rcases h.failing with e | ⟨_, e, _⟩
    · exact e
    · rw [ha] at e; exact absurd rfl e
  obtain ⟨a, ha', -⟩ := hsem.fail (Or.inl hs) hi (fun _ => false) (fun e => absurd hfi e)
  rw [ha] at ha'
  exact absurd ha' (by simp)

/-! ### Theorem 4: satisfiable -/

/-- The assignment of the values: a variable is true if its positive literal is. -/
def valModel (V : Array Int8) : Nat → Bool := fun v => V[2 * v]! == 1

/-- A true literal is true in the assignment of the values. -/
theorem litT_valModel {V : Array Int8} {lits : Nat} (hV : ValsP V lits) {x : Nat}
    (hx : V[x]! = 1) : LitT (valModel V) x := by
  unfold LitT valModel
  rcases Nat.mod_two_eq_zero_or_one x with e | e
  · have h2 : 2 * (x / 2) = x := by omega
    rw [h2, hx, e]; rfl
  · have h2 : 2 * (x / 2) = x ^^^ 1 := by
      rw [xor_one]; split <;> omega
    rw [h2, hV.neg, hx, e]; decide

/-- Theorem 4: if `kitten_solve` (kitten.c) answers 10, the values satisfy all clauses of the
  arena and all assumptions (literals with value 1), and their assignment satisfies the original
  clauses and the assumptions. -/
theorem kittenSolve_model (k : Kitten) (h : KInv k) (hsem : KSem k)
    (h10 : (k.kittenSolve h).1 = 10) :
    ModelP (k.kittenSolve h).2 ∧
      SatOrig (valModel (k.kittenSolve h).2.values) k.antecedents k.klauses ∧
      ∀ a ∈ (k.kittenSolve h).2.assumptions,
        LitT (valModel (k.kittenSolve h).2.values) a.toNat := by
  obtain ⟨-, a2, a3, a4, -⟩ := kittenSolve_sem k h hsem
  have hf := a3 (by rw [h10]; decide)
  have hm := a4 h10
  have hV := (kittenSolve_spec k h).1.1.vals
  refine ⟨hm, (a2 hf _).mp (fun c hc _ => ?_), fun a ha => litT_valModel hV (hm.2 a ha)⟩
  obtain ⟨i, hi, hx⟩ := hm.1 c hc
  exact ⟨i, hi, litT_valModel hV hx⟩

/-- If the original clauses have no model, `kitten_solve` (kitten.c) does not answer 10. -/
theorem kittenSolve_ne_10 (k : Kitten) (h : KInv k) (hsem : KSem k)
    (hu : ∀ M, ¬ SatOrig M k.antecedents k.klauses) : (k.kittenSolve h).1 ≠ 10 := fun h10 =>
  hu _ (kittenSolve_model k h hsem h10).2.1

/-! ### Theorem 2: cores -/

/-- Theorem 2 for `kitten_compute_clausal_core` (kitten.c): it keeps the semantic invariant and
  the original clauses and enters status 21; it returns the number of original core clauses and
  of learned core clauses; the original core clauses have no model if the kitten is
  inconsistent, and otherwise every model of them falsifies a failed assumption. -/
theorem kittenComputeClausalCore_sem (k : Kitten) (h : KInv k) (hsem : KSem k)
    (hs : k.status = 20 ∧ k.antecedents = true) :
    let r := k.kittenComputeClausalCore h hs
    KInv r.2.2 ∧ KSem r.2.2 ∧ OrigEq k r.2.2 ∧ r.2.2.status = 21 ∧
      r.1.toNat = (coreIds r.2.2).length ∧ r.2.1.toNat = (coreLearned r.2.2).length ∧
      ∀ M, (∀ c ∈ coreRefs r.2.2, SatC M r.2.2.klauses c) →
        (r.2.2.inconsistent ≠ INVALID → False) ∧
          ∃ a ∈ r.2.2.assumptions, r.2.2.failed[a.toNat]! = true ∧ ¬ LitT M a.toNat := by
  intro r
  have hf : k.outOfResources = false := h.1.status_flag (by rw [hs.1]; decide)
  have hu := hsem hf
  obtain ⟨b1, b2, b3, b4, b5⟩ := computeClausalCore_sem h hu hs (h.accCore hs)
  have hinv : KInv r.2.2 := (KInv.computeClausalCore h hs).1
  refine ⟨hinv, fun _ => b1, b2, b3, b4, b5, fun M hM => coreUnsat hinv b1 b3 M ?_⟩
  intro c hc hl hcore
  exact hM c (List.mem_filter.mpr ⟨hc, by simp [hl, hcore]⟩)

/-- `kitten_traverse_core_ids` (kitten.c) visits the identifiers of exactly the original core
  clauses, in arena order. -/
theorem kittenTraverseCoreIds_coreIds {σ : Type} (k : Kitten) (h : KInv k) (hsem : KSem k)
    (st : σ) (f : σ → UInt32 → σ) (hs : k.status = 21) :
    k.kittenTraverseCoreIds st f hs = (coreIds k).foldl f st :=
  kittenTraverseCoreIds_eq h.1 (hsem (h.1.status_flag (by rw [hs]; decide))) st f hs

/-- `kitten_shrink_to_clausal_core` (kitten.c) under C's precondition (status 21 with an
  inconsistent clause) and the precondition that this clause is learned, not empty or the first
  clause: it keeps the invariant and the semantic invariant, and the original clauses of the
  result have no model. -/
theorem kittenShrinkToClausalCore_sem' (k : Kitten) (h : KInv k) (hsem : KSem k)
    (hs : k.status = 21 ∧ k.inconsistent ≠ INVALID ∧
      (k.isLearned k.inconsistent.toNat ∨ k.ksize k.inconsistent.toNat ≠ 0 ∨ k.inconsistent = 0)) :
    KInv (k.kittenShrinkToClausalCore hs) ∧ KSem (k.kittenShrinkToClausalCore hs) ∧
      (k.kittenShrinkToClausalCore hs).status = 0 ∧
      ∀ M, ¬ SatOrig M (k.kittenShrinkToClausalCore hs).antecedents
        (k.kittenShrinkToClausalCore hs).klauses := by
  have hu := hsem (h.1.status_flag (by rw [hs.1]; decide))
  exact ⟨KInv.kittenShrinkToClausalCore' h hu hs, kittenShrinkToClausalCore_sem h hu hs,
    (KInv.kittenShrinkToClausalCore_spec h hs (shrinkToClausalCore_hkeep h hu hs)).2.2.2.2.1,
    shrink_unsat h hu hs⟩

/-- `definition.c`: after shrinking to the clausal core, shuffling the clauses and setting a
  ticks limit, `kitten_solve` does not answer 10 (it answers 0 or 20). -/
theorem definition_resolve_ne_10 (k : Kitten) (h : KInv k) (hsem : KSem k)
    (hs : k.status = 21 ∧ k.inconsistent ≠ INVALID ∧
      (k.isLearned k.inconsistent.toNat ∨ k.ksize k.inconsistent.toNat ≠ 0 ∨ k.inconsistent = 0))
    (hs0 : (k.kittenShrinkToClausalCore hs).status = 0) (d : UInt64)
    (hi : KInv (((k.kittenShrinkToClausalCore hs).kittenShuffleClauses hs0).kittenSetTicksLimit
      d)) :
    ((((k.kittenShrinkToClausalCore hs).kittenShuffleClauses hs0).kittenSetTicksLimit d).kittenSolve
      hi).1 ≠ 10 := by
  obtain ⟨i1, s1, -, u1⟩ := kittenShrinkToClausalCore_sem' k h hsem hs
  obtain ⟨s2, o2, -⟩ := KSem.kittenShuffleClauses i1 s1 hs0
  have s3 := KSem.kittenSetTicksLimit s2 d
  have o3 := (kittenSetTicksLimit_frame ((k.kittenShrinkToClausalCore hs).kittenShuffleClauses hs0)
    d).1
  exact kittenSolve_ne_10 _ hi s3 (fun M hM => u1 M ((o2 M).mp ((o3 M).mp hM)))

end Kitten
end LeanKissat
