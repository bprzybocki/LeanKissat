import LeanKissat.Proofs.VivifyTail

/-!
# The state before the outcome of `vivify_clause`

`OIn` collects the facts about the state after the deduction (and unmarking the sorted literals):
the vivification invariant, the candidate is no reason, the sorted literals, the subsuming clause,
the deduced clause (a subset of the sorted literals implied by the formula, which shows the
candidate an asymmetric tautology when only irredundant reasons were used), and for the
instantiation the decisions. `vivifyOutcome_spec`: every outcome is an `OOut`.
-/

namespace LeanKissat
namespace Solver
open Arena

/-- The state before `vivify_outcome`. -/
structure OIn (Φ : (Nat → Bool) → Prop) (s0 : Solver) (cand : Ref) (sorted : Array Lit) (implied : Lit)
    (conflict : Option CRef) (subsuming : Option CRef) (red : Bool) (u : Solver) : Prop where
  vb : VB Φ s0 u
  nr : NRc cand u
  live : u.LiveRef cand
  np : u.notPorted = false
  marks : MarksClean u
  ana : ANA u
  oth : ∀ v b, AnaBit b → b ≠ ABits.analyzed → u.abit v b = false
  sub : ∀ l ∈ sorted.toList, l ∈ u.clauseL cand
  cov : ∀ l ∈ u.clauseL cand, l ∈ sorted.toList ∨ (u.IsFalse l ∧ u.lvl l = 0)
  snd : sorted.toList.Nodup
  nroot : ∀ l ∈ sorted.toList, ¬ (u.IsFalse l ∧ u.lvl l = 0) ∧ ¬ (u.IsTrue l ∧ u.lvl l = 0)
  ssz : 3 ≤ sorted.size
  subOK : ∀ x, subsuming = some x → SubOK u cand x
  confL : conflict.isSome = true → u.level ≠ 0 ∧ implied = INVALID_LIT
  confOK : subsuming = none → ∀ c, conflict = some c → ConflictOK u u c ∧ c ≠ .large cand
  prop : conflict = none → u.propagate = u.trailL.length
  impl : implied ≠ INVALID_LIT → implied ∈ sorted.toList ∧ u.IsTrue implied
  csub : subsuming = none → ∀ y ∈ u.clause.view, y ∈ sorted.toList
  cnd : subsuming = none → u.clause.view.Nodup
  cimp : subsuming = none → Implied Φ u.clause.view
  ctau : subsuming = none → red = false → (conflict.isSome = true ∨ implied ≠ INVALID_LIT) →
    u.arena.redundant cand = false → CovRel u (u.markClauseAsGarbage cand)
  cimpl : subsuming = none → implied ≠ INVALID_LIT → implied ∈ u.clause.view
  ifal : conflict = none → implied = INVALID_LIT →
    ∀ l ∈ sorted.toList, u.IsFalse l ∧ u.lvl l ≤ min sorted.size u.level.toNat
  ivt : implied = INVALID_LIT → ∀ j, 1 ≤ j → j ≤ min sorted.size u.level.toNat →
    NOT (u.frameDecision.get! j) ∈ sorted.toList

/-- A database change at a fixed assignment is an outcome. -/
theorem OIn.keep {Φ : (Nat → Bool) → Prop} {s0 : Solver} {cand : Ref} {sorted : Array Lit} {implied : Lit}
    {conflict : Option CRef} {subsuming : Option CRef} {red : Bool} {u : Solver}
    (hI : OIn Φ s0 cand sorted implied conflict subsuming red u) {w : Solver} (hV : VB Φ s0 w) (hK : KeepA u w)
    (res : Bool) : OOut Φ s0 u.level u (w, res, conflict) := by
  have hana : anaSide w = anaSide u := hK.ana
  simp only [anaSide, Prod.mk.injEq] at hana
  refine ⟨fun hc => ?_, Or.inr (Or.inr ⟨hV, fun v hv => ?_, fun v b hb hb' => ?_, hI.marks.congr hK.marks (Flg.vars (flg_of_anaSide hK.ana)),
    by rw [hana.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hI.np, hK.refs, ?_⟩)⟩
  · exact (hI.confL hc).1
  · have hv' : u.isAnalyzed v = true := by unfold isAnalyzed abit abits at hv ⊢; rw [← hK.asg]; exact hv
    rw [hana.2.1]; exact hI.ana v hv'
  · unfold abit abits; rw [hK.asg]; exact hI.oth v b hb hb'
  · cases hc : conflict with
    | none =>
      left; rw [hK.propagate]; unfold trailL; rw [hK.asg]; exact hI.prop hc
    | some c => right; exact ⟨rfl, hK.level⟩

end Solver
end LeanKissat
