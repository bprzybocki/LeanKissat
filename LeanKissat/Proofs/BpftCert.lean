import LeanKissat.Proofs.Rephase
import LeanKissat.Proofs.PropCert
import LeanKissat.Proofs.WalkInc
import LeanKissat.Proofs.Warmup
import LeanKissat.Proofs.ElimSpec

/-!
# The certificates of `kissat_backtrack_propagate_and_flush_trail` and `kissat_walk` (B13)

The propagation after backtracking to the root level runs on a state with the search invariant,
which bounds the trail by the number of variables (`propPre_of_sinv`). After it, the state is
inconsistent (a conflict on the root level), or at the root level with an empty trail; then the
final propagation of the walking phase (`kissat_resume_sparse_mode`) runs on an empty trail, or
not at all.
-/

namespace LeanKissat
namespace Solver

theorem bpftPre_of {Φ : (Nat → Bool) → Prop} {s : Solver} (hS : SearchInv Φ s) : BpftPre s := by
  intro hl
  unfold backtrackInConsistentState
  have h1 := updateTargetAndBestPhases_sf s
  have hS1 := h1.searchInv hS
  have hl1 : s.updateTargetAndBestPhases.level ≠ 0 := by rw [h1.same.level]; exact hl
  obtain ⟨b1, -, -⟩ := backtrack0_spec hS1 hl1
  exact propPre_of_sinv b1.inv b1.invS

theorem updateTargetAndBestPhases_np (s : Solver) :
    s.updateTargetAndBestPhases.notPorted = s.notPorted := by
  have := updateTargetAndBestPhases_anaSide s
  simp only [anaSide, Prod.mk.injEq] at this
  exact this.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- `notPorted` is set only after a conflict, which makes the state inconsistent (root level). -/
theorem bpft_np_incons {Φ : (Nat → Bool) → Prop} {s : Solver} (hS : SearchInv Φ s) (hnp : s.notPorted = false)
    (h : s.backtrackPropagateAndFlushTrailG.notPorted = true) :
    s.backtrackPropagateAndFlushTrailG.inconsistent = true := by
  revert h
  unfold backtrackPropagateAndFlushTrailG
  split
  · rename_i hlv
    have hl0 : s.level ≠ 0 := by simpa using hlv
    unfold backtrackInConsistentState
    have h1 := updateTargetAndBestPhases_sf s
    have hS1 := h1.searchInv hS
    have hl1 : s.updateTargetAndBestPhases.level ≠ 0 := by rw [h1.same.level]; exact hl0
    obtain ⟨b1, -, bl⟩ := backtrack0_spec hS1 hl1
    have bnp : (s.updateTargetAndBestPhases.backtrackWithoutUpdatingPhases 0).notPorted = false := by
      rw [backtrack_np, updateTargetAndBestPhases_np, hnp]
    dsimp only
    generalize s.updateTargetAndBestPhases.backtrackWithoutUpdatingPhases 0 = b at b1 bl bnp ⊢
    have hsp := searchPropagate_spec b1.inv b1.invS
    have key : (if b.probing then b.probingPropagateG none true else b.searchPropagateG).2.isSome = true →
        (if b.probing then b.probingPropagateG none true else b.searchPropagateG).1.inconsistent = true := by
      intro hc
      obtain ⟨c, hcs⟩ := Option.isSome_iff_exists.mp hc
      by_cases hpb : b.probing = true
      · rw [ite_eq_left hpb] at hcs ⊢
        obtain ⟨e1, e2, -⟩ := probingPropagate_sf b
        rw [Flg.inconsistent e2.flg]
        exact (hsp.some c (by rw [← e1]; exact hcs)).2.2.2.2.1 (by rw [hsp.level, bl])
      · rw [ite_eq_right hpb] at hcs ⊢
        exact (hsp.some c hcs).2.2.2.2.1 (by rw [hsp.level, bl])
    have knp : (if b.probing then b.probingPropagateG none true else b.searchPropagateG).1.notPorted = false := by
      by_cases hpb : b.probing = true
      · rw [ite_eq_left hpb, probingPropagate_np]; exact bnp
      · rw [ite_eq_right hpb, searchPropagate_np]; exact bnp
    generalize (if b.probing then b.probingPropagateG none true else b.searchPropagateG) = R at key knp ⊢
    obtain ⟨t, res⟩ := R
    dsimp only at key knp ⊢
    split
    · rename_i hc; intro _; exact key hc
    · intro h; rw [knp] at h; exact absurd h (by decide)
  · intro h; rw [hnp] at h; exact absurd h (by decide)

/-- After `kissat_backtrack_propagate_and_flush_trail` on a propagated, consistent state: the
  state is inconsistent, or keeps the search invariant at the root level with an empty trail. -/
theorem bpft_rootInv {Φ : (Nat → Bool) → Prop} {s : Solver} (hS : SearchInv Φ s) (hp : s.propagate = s.trailL.length)
    (hu : s.level = 0 → s.asg.unflushed = 0) (hc : s.inconsistent = false) (hnp : s.notPorted = false) :
    s.backtrackPropagateAndFlushTrailG.inconsistent = true ∨
    (SearchInv Φ s.backtrackPropagateAndFlushTrailG ∧ s.backtrackPropagateAndFlushTrailG.inconsistent = false ∧
      s.backtrackPropagateAndFlushTrailG.level = 0 ∧ s.backtrackPropagateAndFlushTrailG.trailL = [] ∧
      s.backtrackPropagateAndFlushTrailG.propagate = 0) := by
  by_cases hn : s.backtrackPropagateAndFlushTrailG.notPorted = true
  · exact Or.inl (bpft_np_incons hS hnp hn)
  obtain ⟨-, g2⟩ := bpft_spec hS hp
  have g3 := bpft_unflushed s hu
  have g4 := bpft_consistent hS hc
  generalize s.backtrackPropagateAndFlushTrailG = t at hn g2 g3 g4 ⊢
  rcases g2 with g | ⟨n1, -, n3, n4⟩
  · exact absurd g hn
  rcases g3 with g | g
  · exact absurd g hn
  rcases g4 with g' | g'
  · exact absurd g' hn
  have hnil : t.trailL = [] := trail_nil_of_unflushed n1.inv n4 (g n4)
  exact Or.inr ⟨n1, g', n4, hnil, by rw [n3, hnil]; rfl⟩

theorem propReach_empty {ig : Option Ref} : ∀ {s : Solver} {i : Nat} {t : Solver} {j : Nat},
    PropReach ig s i t j → s.asg.trail.size = 0 → t = s := by
  intro s i t j r
  induction r with
  | here => intro _; rfl
  | step hi _ _ _ => intro h; omega

/-- On an empty trail the propagation loop stops at once. -/
theorem propPre_empty (ig : Option Ref) (s : Solver) (h : s.asg.trail.size = 0) : PropPre ig s := by
  intro t j r
  have e := propReach_empty r h
  subst e
  exact ⟨by show s.asg.trail.size ≤ s.vars.toNat; omega, rfl⟩

theorem flushLargeConnected_trail (s : Solver) : s.flushLargeConnected.asg.trail = s.asg.trail := by
  unfold flushLargeConnected
  dsimp only [Id.run]
  exact id_bind_inv (Q := fun _ => True) (P := fun r : Solver => r.asg.trail = s.asg.trail) trivial
    (fun _ _ => rfl)

theorem rwb_trail (s : Solver) (irr : U32Vec) :
    (s.resumeWatchingIrredundantBinaries irr).asg.trail = s.asg.trail := by
  unfold resumeWatchingIrredundantBinaries
  dsimp only [Id.run]
  exact id_bind_inv (Q := fun _ => True) (P := fun r : Solver => r.asg.trail = s.asg.trail) trivial
    (fun _ _ => rfl)

theorem watchLargeClauses_trail (s : Solver) : s.watchLargeClauses.asg.trail = s.asg.trail := by
  unfold watchLargeClauses
  dsimp only [Id.run]
  exact id_bind_inv (Q := fun _ => True) (P := fun r : Solver => r.asg.trail = s.asg.trail) trivial
    (fun _ _ => rfl)

theorem resumeState_trail (v : Solver) (irr : U32Vec) : (v.resumeState irr).asg.trail = v.asg.trail := by
  unfold resumeState
  show (({ v.flushLargeConnected with watching := true } : Solver).resumeWatchingIrredundantBinaries irr).watchLargeClauses.asg.trail = _
  rw [watchLargeClauses_trail, rwb_trail]
  exact flushLargeConnected_trail v

/-- The certificate of `walking_phase` with the search invariant and an empty trail: the final
  propagation runs on an empty trail. -/
theorem walkingPre_root {Φ : (Nat → Bool) → Prop} {u : Solver} (hS : SearchInv Φ u) (ht : u.trailL = []) :
    WalkingPre u := by
  intro _
  apply propPre_empty
  rw [resumeState_trail]
  have hD := dense_spec hS
  have e : (walkMid (INC! u walks).flushLargeWatchesIrredundant.1
      (INC! u walks).flushLargeWatchesIrredundant.2).asg.trail = u.asg.trail := by
    have e1 := congrArg (fun x : Solver => x.asg.trail) hD.sx
    exact e1
  rw [e, ← length_trailL, ht]; rfl

/-- The certificate of `kissat_walk` on an inconsistent state or one with the search invariant at
  the root level with an empty trail. -/
theorem walkPre_warm {K W : Solver → Prop} (hk : WarmHooks K W) (u : Solver) (hs : u.stable = true) (hW : W u)
    (hu : u.inconsistent = true ∨ ∃ Φ, SearchInv Φ u ∧ u.inconsistent = false ∧ u.level = 0 ∧ u.trailL = [] ∧
      u.propagate = 0) :
    WalkingPre (if u.options.warmup != 0 then u.warmup hk hs hW else u) := by
  split
  · rcases hu with hi | ⟨Φ, hS, hc, -, ht, hp⟩
    · exact walkingPre_incons _ (warmup_inc hk u hs hW hi)
    · obtain ⟨w1, -, -, -, w5, -⟩ := warmup_spec hk hs hW hS hc ht hp
      exact walkingPre_root w1 w5
  · rcases hu with hi | ⟨Φ, hS, -, -, ht, -⟩
    · exact walkingPre_incons _ hi
    · exact walkingPre_root hS ht

end Solver
end LeanKissat
