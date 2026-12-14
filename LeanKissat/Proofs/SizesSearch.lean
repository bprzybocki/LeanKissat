import LeanKissat.Proofs.SearchProp
import LeanKissat.Proofs.Sizes

/-!
# Array sizes during the search

Search propagation, watching and backtracking keep the per-variable arrays (`SzMono`).
-/

namespace LeanKissat
namespace Solver

/-! ### Search propagation keeps the array sizes -/

theorem searchPropagateLoop_sz {Φ : (Nat → Bool) → Prop} (bound : Nat) (s : Solver) (i : Nat) :
    SInv Φ s → bound = s.vars.toNat → s.propagate ≤ i → i ≤ s.trailL.length →
    (∀ c, s.InDB c → s.InvSAt i c) → SzMono (searchPropagateLoopG bound s i).1 s := by
  fun_induction searchPropagateLoopG bound s i with
  | case1 s i hi lit s' res hpl hres =>
    intro hs hb hp hil hinv
    obtain ⟨po, _⟩ := propLit_step hs hi.1 hp hinv
    simp only [lit, hpl] at po
    exact po.sz
  | case2 s i hi lit s' res hpl hres ih =>
    intro hs hb hp hil hinv
    obtain ⟨po, hs'⟩ := propLit_step hs hi.1 hp hinv
    simp only [lit, hpl] at po hs'
    have hres' : res = none := by simpa using hres
    obtain ⟨ext, hext⟩ := po.trail
    exact (ih hs' (by rw [po.frame.vars]; exact hb) (by rw [po.frame.propagate]; omega)
      (by rw [hext]; simp; have := length_trailL s; omega) (po.invN hres')).trans po.sz
  | case3 s i hi => intro _ _ _ _ _; exact SzMono.refl _

theorem spTail_sz (saved : Nat) (c : Option CRef) (s : Solver) : SzMono (spTail saved c s).1 s := by
  unfold spTail updateConflictsAndTrail updateSearchPropagationStatistics
  cases c <;> dsimp only <;> repeat' split
  all_goals sz_rfl

theorem searchPropagate_sz {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s)
    (hinv : ∀ c, s.InDB c → s.InvS c) : SzMono s.searchPropagateG.1 s := by
  rw [searchPropagate_eq]
  have hs1 : SInv Φ { s with ticks := 0 } :=
    Same.sinv (t := { s with ticks := 0 }) (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hs
  have L := searchPropagateLoop_sz (Φ := Φ) s.vars.toNat { s with ticks := 0 } s.propagate hs1 rfl
    (Nat.le_refl _) hs.levelOK.propLe hinv
  have hT : SzMono ({ s with ticks := 0 } : Solver) s := by sz_rfl
  generalize searchPropagateLoopG s.vars.toNat { s with ticks := 0 } s.propagate = r at L ⊢
  obtain ⟨s2, conflict, i⟩ := r
  rw [searchPropFinish_eq]
  refine (spTail_sz _ _ _).trans (SzMono.trans (b := s2) ?_ (L.trans hT))
  sz_rfl

theorem modifyWatches_sz (s : Solver) (lit : Lit) (f : WVec → WVec) : SzMono (s.modifyWatches lit f) s :=
  SzMono.of_eq rfl rfl rfl rfl rfl (by simp [modifyWatches]) rfl rfl rfl rfl rfl

theorem watchBinary_sz (s : Solver) (a b : Lit) : SzMono (s.watchBinary a b) s :=
  (modifyWatches_sz _ _ _).trans (modifyWatches_sz _ _ _)

theorem watchBlocking_sz (s : Solver) (lit b : Lit) (r : Ref) : SzMono (s.watchBlocking lit b r) s :=
  modifyWatches_sz _ _ _

theorem backtrackLoop_sz (a : Asg) (s : Solver) (newLevel : UInt32) (p q stop : Nat) :
    ASz (backtrackLoop a s newLevel p q stop).1 a ∧ SzMono (backtrackLoop a s newLevel p q stop).2.1 s := by
  fun_induction backtrackLoop a s newLevel p q stop with
  | case1 a s p q hp lit idx level hkeep a' ih => exact ⟨ih.1.trans ⟨rfl, rfl, rfl, rfl⟩, ih.2⟩
  | case2 a s p q hp lit idx level hkeep notLit a' s' ih =>
    refine ⟨ih.1.trans ⟨by simp [a'], rfl, rfl, rfl⟩, ih.2.trans ?_⟩
    simp only [s']
    split
    · split
      · exact SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (Heap.push_pos_size _ _) (Heap.push_hsize _ _)
      · exact SzMono.refl _
    · have e : ∀ q : Queue, (q.addUnassignedBack idx).prev = q.prev ∧ (q.addUnassignedBack idx).next = q.next := by
        intro q; unfold Queue.addUnassignedBack; split <;> exact ⟨rfl, rfl⟩
      exact SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl (by rw [(e _).1]) (by rw [(e _).2]) rfl
  | case3 => exact ⟨ASz.refl _, SzMono.refl _⟩

theorem backtrackWUP_sz (s : Solver) (k : UInt32) : SzMono (s.backtrackWithoutUpdatingPhases k) s := by
  unfold backtrackWithoutUpdatingPhases
  split
  · exact SzMono.refl _
  · dsimp only
    have := backtrackLoop_sz (s.shrinkFrames (k.toNat + 1)).asg { s.shrinkFrames (k.toNat + 1) with asg := {} } k
      (s.frameTrailAt (UInt32.ofNat (k.toNat + 1))).toNat (s.frameTrailAt (UInt32.ofNat (k.toNat + 1))).toNat
      (s.shrinkFrames (k.toNat + 1)).asg.trail.size
    generalize backtrackLoop (s.shrinkFrames (k.toNat + 1)).asg { s.shrinkFrames (k.toNat + 1) with asg := {} } k
      (s.frameTrailAt (UInt32.ofNat (k.toNat + 1))).toNat (s.frameTrailAt (UInt32.ofNat (k.toNat + 1))).toNat
      (s.shrinkFrames (k.toNat + 1)).asg.trail.size = r at this
    obtain ⟨a, s', q⟩ := r
    obtain ⟨⟨a1, a2, a3, a4⟩, h2⟩ := this
    exact ⟨h2.size, Nat.le_of_eq a1.symm, Nat.le_of_eq a2.symm, Nat.le_of_eq a3.symm, Nat.le_of_eq a4.symm,
      h2.watches, h2.marks, h2.flags, h2.qprev, h2.qnext, h2.hpos, h2.hsize⟩

theorem assignBinary_sz (s : Solver) (lit other : Lit) : SzMono (s.assignBinary lit other) s := by
  unfold assignBinary
  dsimp only
  split <;> exact assign_sz _ _ _ _ _ _

theorem assignReference_sz (s : Solver) (lit : Lit) (r : Ref) : SzMono (s.assignReference lit r) s := by
  unfold assignReference; exact assign_sz _ _ _ _ _ _

end Solver
end LeanKissat
