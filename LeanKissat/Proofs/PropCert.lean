import LeanKissat.Proofs.SearchProp

/-!
# The certificates of the propagation loops (B13)

The propagation loops of `Search/Propagate.lean` take the certificate `PropOK` (erased): on the
states the loop visits, the trail holds at most `vars` literals. It follows from the invariant of
the propagation specs (`searchPropagate_spec`, `probingPropI_spec`): each step keeps `SInv`
(`propLit_step`, `propLitI_step`), and `SInv` bounds the trail (`SInv.trail_le`).
-/

namespace LeanKissat
namespace Solver

/-- The certificate of the loop without an ignored clause, from the invariant of
  `searchPropagateLoop_spec`. -/
theorem propOK_of_sinv {Φ : (Nat → Bool) → Prop} : ∀ {s : Solver} {i : Nat} {t : Solver} {j : Nat},
    PropReach none s i t j → SInv Φ s → s.propagate ≤ i → i ≤ s.trailL.length →
    (∀ c, s.InDB c → s.InvSAt i c) → t.asg.trail.size ≤ t.vars.toNat ∧ t.vars = s.vars := by
  intro s i t j r
  induction r with
  | here s i =>
    intro hs _ _ _
    exact ⟨by have := hs.trail_le; have := length_trailL s; omega, rfl⟩
  | @step s i t j hi hn r ih =>
    intro hs hp hil hinv
    obtain ⟨po, hs'⟩ := propLit_step hs hi hp hinv
    obtain ⟨ext, hext⟩ := po.trail
    have := ih hs' (by rw [po.frame.propagate]; omega)
      (by rw [hext]; simp; have := length_trailL s; omega) (po.invN hn)
    exact ⟨this.1, this.2.trans po.frame.vars⟩

/-- The certificate of `searchPropagate` and of `probingPropagate none`, from the hypotheses of
  `searchPropagate_spec`. -/
theorem propPre_of_sinv {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s)
    (hinv : ∀ c, s.InDB c → s.InvS c) : PropPre none s := by
  have hs1 : SInv Φ { s with ticks := 0 } :=
    Same.sinv (t := { s with ticks := 0 }) (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hs
  intro t j r
  exact propOK_of_sinv r hs1 (Nat.le_refl _) hs.levelOK.propLe hinv

end Solver
end LeanKissat
