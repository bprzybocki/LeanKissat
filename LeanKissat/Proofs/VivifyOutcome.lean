import LeanKissat.Proofs.VivifyInst

/-!
# The outcome of `vivify_clause`

`vivifyOutcome_spec`: every outcome of a candidate (subsumed, shrunken, removed, kept or
instantiated) is an `OOut`.
-/

namespace LeanKissat
namespace Solver
open Arena

theorem vivifyOutcome_spec {Φ : (Nat → Bool) → Prop} {s0 : Solver} {cand : Ref} {sorted : Array Lit} {implied : Lit}
    {conflict : Option CRef} {subsuming : Option CRef} {red : Bool} {u : Solver}
    (hI : OIn Φ s0 cand sorted implied conflict subsuming red u) :
    OOut Φ s0 cand u.level conflict.isSome u (u.vivifyOutcomeG cand sorted implied conflict subsuming red) := by
  have gcl : ∀ r, u.LiveRef r → r ≠ cand → (u.markClauseAsGarbage cand).clauseL r = u.clauseL r :=
    fun r hr _ => (garbage_facts hI.vb.inv.layout hI.live.1).clauseL r hr.1
  unfold vivifyOutcomeG
  cases subsuming with
  | some sub =>
    obtain ⟨hV, hK, hL1, hL2, hL3⟩ := vivifySubsumed_spec hI.vb hI.live hI.nr (hI.subOK sub rfl)
    exact hI.keep hV hK true (OFrame.garbage (by rw [hK.refs]; exact hI.live.1) hL1 hL2) (fun r hr _ => hL3 r hr.1)
  | none =>
  dsimp only
  by_cases hshr : u.vivifyShrinkable sorted conflict.isSome = true
  · rw [ite_eq_left hshr]; exact vivifyLearn_spec hI hshr
  rw [ite_eq_right hshr]
  by_cases h1 : (implied != INVALID_LIT && u.arena.redundant cand) = true
  · rw [ite_eq_left h1]
    simp only [Bool.and_eq_true] at h1
    exact hI.keep (hI.vb.garbage hI.live hI.nr (Or.inl h1.2)) (garbage_keep hI.vb hI.live) true
      (OFrame.of_gfacts (garbage_facts hI.vb.inv.layout hI.live.1) hI.live.1) gcl
  rw [ite_eq_right h1]
  by_cases h2 : ((conflict.isSome || implied != INVALID_LIT) && !u.arena.redundant cand && !red) = true
  · rw [ite_eq_left h2]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h2
    obtain ⟨⟨h21, h22⟩, h23⟩ := h2
    have hcov := hI.ctau rfl h23 (h21.imp id (by simpa using ·)) h22
    exact hI.keep (hI.vb.garbage hI.live hI.nr (Or.inr hcov)) (garbage_keep hI.vb hI.live) true
      (OFrame.of_gfacts (garbage_facts hI.vb.inv.layout hI.live.1) hI.live.1) gcl
  rw [ite_eq_right h2]
  by_cases h3 : (implied != INVALID_LIT) = true
  · rw [ite_eq_left h3]; exact hI.keep hI.vb (KeepA.refl u) false hI.frame (fun _ _ _ => rfl)
  rw [ite_eq_right h3]
  have hi : implied = INVALID_LIT := by simpa using h3
  subst hi
  exact vivifyInstantiate_spec hI (inst_level hI (by simpa using hshr))

end Solver
end LeanKissat
