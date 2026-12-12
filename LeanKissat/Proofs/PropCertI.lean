import LeanKissat.Proofs.PropCert
import LeanKissat.Proofs.PropIgnore
import LeanKissat.Proofs.PropBeyond

/-!
# The certificate of the propagation with an ignored clause (B13)

As `PropCert`, from the invariant of `propagateTrailLoopI_spec` (`propLitI_step`).
-/

namespace LeanKissat
namespace Solver

/-- The certificate of the loop with an ignored clause, from the invariant of
  `propagateTrailLoopI_spec`. -/
theorem propOKI_of_sinv {Φ : (Nat → Bool) → Prop} {ig : Option Ref} :
    ∀ {s : Solver} {i : Nat} {t : Solver} {j : Nat}, PropReach ig s i t j → SInv Φ s →
    (∀ c, s.InDB c → s.InvSAt 0 c) → s.asg.unflushed = 0 → BinRsnOK s s.BinWatched → i ≤ s.trailL.length →
    (∀ l ∈ s.trailL.drop i, s.lvl l = s.level.toNat) → t.asg.trail.size ≤ t.vars.toNat ∧ t.vars = s.vars := by
  intro s i t j r
  induction r with
  | here s i =>
    intro hs _ _ _ _ _
    exact ⟨by have := hs.trail_le; have := length_trailL s; omega, rfl⟩
  | @step s i t j hi hn r ih =>
    intro hs hinv hu hbo hil htop
    obtain ⟨po, hs'⟩ := propLitI_step hs hi hinv ig hbo (by
      have := trail_lvl_pos hs hu (List.mem_of_getElem? (trailL_getElem? s i hi)); exact this)
    obtain ⟨ext, hext⟩ := po.trail
    have hu' : (s.propagateLiteral ig false (s.asg.trail.get! i)).1.asg.unflushed = 0 := by rw [po.unfl, hu]
    have hlitm : s.trailL[i]? = some (s.asg.trail.get! i) := trailL_getElem? s i hi
    have hlit : s.lvl (s.asg.trail.get! i) = s.level.toNat := htop _ (mem_drop_of_getElem? hlitm)
    have hnew := ext_new hs' hs.core hext hu' (fun l h => (po.persist l h).2)
    have hlen : i < s.trailL.length := by have := length_trailL s; omega
    have hlv' : (s.propagateLiteral ig false (s.asg.trail.get! i)).1.level = s.level := po.frame.level
    have htop' : ∀ l ∈ (s.propagateLiteral ig false (s.asg.trail.get! i)).1.trailL.drop (i + 1),
        (s.propagateLiteral ig false (s.asg.trail.get! i)).1.lvl l =
          (s.propagateLiteral ig false (s.asg.trail.get! i)).1.level.toNat := by
      intro l hl
      rw [hlv']
      rw [hext, List.drop_append_of_le_length (by omega)] at hl
      rcases List.mem_append.mp hl with hl | hl
      · have ht := hs.core.trailTrue l (List.mem_of_mem_drop hl)
        rw [(po.persist l ht).2]; exact htop l (mem_drop_of_succ hl)
      · have h1 := (po.newLits l (hs'.core.trailTrue l (by rw [hext]; exact List.mem_append_right _ hl))
          (hnew l hl)).1
        have h2 := hs'.levelOK.trueLe l (hs'.core.trailTrue l (by rw [hext]; exact List.mem_append_right _ hl))
        rw [po.frame.level] at h2
        rw [hlit] at h1; omega
    have := ih hs' po.invC hu' (binOK_congr po.binOK (fun a b => (po.bins a b).symm))
      (by rw [hext, List.length_append]; omega) htop'
    exact ⟨this.1, this.2.trans po.frame.vars⟩

/-- The certificate of `probingPropagate` with an ignored clause, from the hypotheses of
  `probingPropI_spec`. -/
theorem propPreI_of_sinv {Φ : (Nat → Bool) → Prop} {s : Solver} (ig : Option Ref) (hs : SInv Φ s)
    (hr0 : ∀ c, s.InDB c → s.InvSAt 0 c) (hu : s.asg.unflushed = 0) (hbo : BinRsnOK s s.BinWatched)
    (htop : ∀ l ∈ s.trailL.drop s.propagate, s.lvl l = s.level.toNat) : PropPre ig s := by
  have hs1 : SInv Φ { s with ticks := 0 } :=
    Same.sinv (t := { s with ticks := 0 }) (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hs
  intro t j r
  exact propOKI_of_sinv r hs1 hr0 hu hbo hs.levelOK.propLe htop

end Solver
end LeanKissat
