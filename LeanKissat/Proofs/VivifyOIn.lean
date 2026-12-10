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
  ilast : implied = INVALID_LIT → u.level.toNat = sorted.size →
    ∀ l ∈ sorted.toList.dropLast, u.lvl l < sorted.size

/-- No literal of the candidate is true at the root. -/
theorem OIn.nrt {Φ : (Nat → Bool) → Prop} {s0 : Solver} {cand : Ref} {sorted : Array Lit} {implied : Lit}
    {conflict : Option CRef} {subsuming : Option CRef} {red : Bool} {u : Solver}
    (hI : OIn Φ s0 cand sorted implied conflict subsuming red u) : ∀ x ∈ u.clauseL cand, ¬ u.RootTrue x := by
  intro x hx hr
  rcases hI.cov x hx with h | ⟨hf, _⟩
  · exact (hI.nroot x h).2 hr
  · exact true_not_false hI.vb.inv.core hr.1 hf

/-- The frame of the unchanged state. -/
theorem OIn.frame {Φ : (Nat → Bool) → Prop} {s0 : Solver} {cand : Ref} {sorted : Array Lit} {implied : Lit}
    {conflict : Option CRef} {subsuming : Option CRef} {red : Bool} {u : Solver}
    (hI : OIn Φ s0 cand sorted implied conflict subsuming red u) : OFrame cand u u :=
  ⟨hI.live.1, fun _ hr _ => hr, fun _ => hI.nrt⟩

/-- No new literal is true at the root after an assumption. -/
theorem AR.rootTrue {t u : Solver} {lit : Lit} (hA : AR t u lit) {x : Lit} (hx : u.RootTrue x) : t.RootTrue x := by
  obtain ⟨a, b⟩ := hx
  rcases (hA.isTrue x).mp a with e | ht
  · subst e; rw [hA.lvlLit] at b; omega
  · exact ⟨ht, by rw [hA.lvlOld x ht] at b; exact b⟩

/-- No new literal is true at the root after a propagation above the root. -/
theorem PR.rootTrue {t u : Solver} {cand : Ref} {c : Option CRef} (hP : PR t u cand c) (hl : t.level ≠ 0)
    {x : Lit} (hx : u.RootTrue x) : t.RootTrue x := by
  obtain ⟨a, b⟩ := hx
  by_cases ht : t.IsTrue x
  · exact ⟨ht, by rw [(hP.db.persist x ht).2] at b; exact b⟩
  · have := hP.newL x a ht
    have : t.level.toNat ≠ 0 := fun e => hl (UInt32.toNat_inj.mp (by simpa using e))
    omega

/-- The frame of a database step that keeps the clauses and adds no root literal. -/
theorem OIn.frameDBS {Φ : (Nat → Bool) → Prop} {s0 : Solver} {cand : Ref} {sorted : Array Lit} {implied : Lit}
    {conflict : Option CRef} {subsuming : Option CRef} {red : Bool} {u : Solver}
    (hI : OIn Φ s0 cand sorted implied conflict subsuming red u) {p : Solver} (hD : DBS u p)
    (hrT : ∀ y, p.RootTrue y → u.RootTrue y) : OFrame cand u p :=
  OFrame.of_live (by rw [hD.refs]; exact hI.live.1) (fun r hr _ => (hD.live r).mpr hr)
    (fun x hx => (hD.perm cand hI.live).mem_iff.mp hx) hrT hI.nrt

/-- The frame of the candidate marked as garbage after a step from `u` keeping the other clauses. -/
theorem OFrame.of_gfacts' {cand : Ref} {u t w : Solver} (G : GFacts t w cand) (hc : cand ∈ t.refsL)
    (hl : ∀ r, u.LiveRef r → r ≠ cand → t.LiveRef r) : OFrame cand u w :=
  OFrame.garbage (by rw [G.refs]; exact hc) (fun r hr hne => (G.live r).mpr ⟨hl r hr hne, hne⟩)
    (fun h => ((G.live cand).mp h).2 rfl)

/-- The frame of the candidate marked as garbage. -/
theorem OFrame.of_gfacts {cand : Ref} {u w : Solver} (G : GFacts u w cand) (hc : cand ∈ u.refsL) :
    OFrame cand u w :=
  OFrame.garbage (by rw [G.refs]; exact hc) (fun r hr hne => (G.live r).mpr ⟨hr, hne⟩)
    (fun h => ((G.live cand).mp h).2 rfl)

/-- A database change at a fixed assignment is an outcome. -/
theorem OIn.keep {Φ : (Nat → Bool) → Prop} {s0 : Solver} {cand : Ref} {sorted : Array Lit} {implied : Lit}
    {conflict : Option CRef} {subsuming : Option CRef} {red : Bool} {u : Solver}
    (hI : OIn Φ s0 cand sorted implied conflict subsuming red u) {w : Solver} (hV : VB Φ s0 w) (hK : KeepA u w)
    (res : Bool) (hF : OFrame cand u w) : OOut Φ s0 cand u.level u (w, res, conflict) := by
  have hana := hK.ana
  simp only [anaSide, Prod.mk.injEq] at hana
  refine ⟨fun hc => ?_, Or.inr (Or.inr ⟨hV, fun v hv => ?_, fun v b hb hb' => ?_, hI.marks.congr hK.marks (Flg.vars (by have := flg_of_anaSide hK.ana; exact this)),
    by rw [hana.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hI.np, hK.refs, ?_, hF⟩)⟩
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
