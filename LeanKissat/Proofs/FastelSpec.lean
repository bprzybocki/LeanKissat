import LeanKissat.Proofs.FastelLoop
import LeanKissat.Proofs.ProbeBF
import LeanKissat.Proofs.SchedFrame
import LeanKissat.Exec.FrameFastel

/-!
# Fast variable elimination (`kissat_fast_variable_elimination`)

Fast elimination ends by resuming sparse mode (`kissat_resume_sparse_mode`), which keeps only the
binary watches (`kissat_flush_large_connected`) and watches the large clauses after them. So the
watch lists keep binaries first when it does not stop (`fastelIf_lcw`), whatever the flag
`large_clauses_watched_after_binary_clauses` is. The scheduling fields and `first_reducible` are kept
(`fastelIf_sk`, `fastelIf_fr` in `Exec/FrameFastel.lean`).
-/

namespace LeanKissat
namespace Solver

/-- `kissat_flush_large_connected` keeps only binary watches. -/
theorem flushLargeConnected_bf (s : Solver) :
    AllBF (2 * s.vars.toNat) s.flushLargeConnected.watches ∧ s.flushLargeConnected.vars = s.vars := by
  obtain ⟨W, e, -, hlow, -⟩ := flushLargeConnected_bin s
  rw [e]
  refine ⟨fun j hj => ?_, rfl⟩
  show BFL (W[j]! : WVec).data.toList
  rw [hlow j hj]
  exact bfl_bin (fun w hw => (List.mem_filter.mp hw).2)

theorem resumeWatchStep_bf {n : Nat} (s : Solver) (r : Ref) (h : AllBF n s.watches) :
    AllBF n (s.resumeWatchStep r).watches ∧ (s.resumeWatchStep r).vars = s.vars := by
  rw [resumeWatchStep_eq]
  unfold resStep
  split
  · exact ⟨h, rfl⟩
  split
  · exact ⟨by rw [(markClauseAsGarbage_lf s r).2.2.1]; exact h, mcg_vars s r⟩
  · simp only [rewatchClause, watchBlocking, modifyWatches]
    exact ⟨(h.modify _ (fun _ hb => bfl_push2 hb _ _)).modify _ (fun _ hb => bfl_push2 hb _ _), trivial⟩

theorem resumeWatchFold_bf {n : Nat} : ∀ (L : List Ref) (s : Solver), AllBF n s.watches →
    AllBF n (L.foldl resumeWatchStep s).watches ∧ (L.foldl resumeWatchStep s).vars = s.vars
  | [], _, h => ⟨h, rfl⟩
  | r :: L, s, h => by
    obtain ⟨h1, h2⟩ := resumeWatchStep_bf s r h
    obtain ⟨k1, k2⟩ := resumeWatchFold_bf L (s.resumeWatchStep r) h1
    exact ⟨k1, k2.trans h2⟩

theorem resumeWatchingAfterElim_bf {n : Nat} (s : Solver) (h : AllBF n s.watches) :
    AllBF n s.resumeWatchingAfterElim.watches ∧ s.resumeWatchingAfterElim.vars = s.vars := by
  unfold resumeWatchingAfterElim
  rw [← Array.foldl_toList]
  exact resumeWatchFold_bf _ s h

/-- The search propagation keeps binaries first in every watch list. -/
theorem searchPropagateG_bfv {n : Nat} (s : Solver) (h : AllBF n s.watches) :
    AllBF n s.searchPropagateG.1.watches ∧ s.searchPropagateG.1.vars = s.vars := by
  unfold searchPropagateG
  dsimp only
  have hL := propagateTrailLoopG_bfv (n := n) s.vars.toNat none { s with ticks := 0 } s.propagate h
  rw [propagateTrailLoopG_none] at hL
  generalize searchPropagateLoopG s.vars.toNat { s with ticks := 0 } s.propagate = R at hL ⊢
  obtain ⟨t, c, i⟩ := R
  dsimp only at hL ⊢
  obtain ⟨u1, -, u3⟩ := uct_lcw (({ t with propagate := i } : Solver).updateSearchPropagationStatistics s.propagate)
    c true true
  generalize (({ t with propagate := i } : Solver).updateSearchPropagationStatistics s.propagate).updateConflictsAndTrail
    c true true = Y at u1 u3 ⊢
  have hY : AllBF n Y.watches ∧ Y.vars = s.vars := ⟨by rw [u1]; exact hL.1, by rw [u3]; exact hL.2.1⟩
  split
  · exact hY
  · exact hY

/-- Resuming sparse mode after elimination leaves binaries first in every watch list. -/
theorem resumeSparseModeElimG_bf (s : Solver) (hc : s.inconsistent = false) :
    AllBF (2 * s.resumeSparseModeElimG.vars.toNat) s.resumeSparseModeElimG.watches := by
  rw [resumeSparseModeElim_eq s hc]
  obtain ⟨b1, v1⟩ := flushLargeConnected_bf s
  obtain ⟨b2, v2⟩ := resumeWatchingAfterElim_bf ({ s.flushLargeConnected with watching := true } : Solver) b1
  have b3 : AllBF (2 * s.vars.toNat) ({ ({ s.flushLargeConnected with watching := true } : Solver).resumeWatchingAfterElim
      with propagate := 0 } : Solver).watches := b2
  have v3 : ({ ({ s.flushLargeConnected with watching := true } : Solver).resumeWatchingAfterElim
      with propagate := 0 } : Solver).vars = s.vars := v2.trans v1
  generalize ({ ({ s.flushLargeConnected with watching := true } : Solver).resumeWatchingAfterElim
      with propagate := 0 } : Solver) = T at b3 v3 ⊢
  unfold propRoot
  split
  · obtain ⟨c1, c2, -⟩ := probingPropagateG_bfv T none true b3
    rw [c2, v3]; exact c1
  · obtain ⟨c1, c2⟩ := searchPropagateG_bfv T b3
    rw [c2, v3]; exact c1

theorem fastelIf_lcw (t : Solver) (hc : t.notPorted = false → FastelPre t)
    (h : t.notPorted = false → t.inconsistent = false → LcwOK t) :
    (fastelIf t hc).notPorted = false → (fastelIf t hc).inconsistent = false → LcwOK (fastelIf t hc) := by
  unfold fastelIf
  split
  · split
    · exact h
    · unfold fastVariableElimination
      split
      · exact h
      split
      · exact h
      dsimp only
      rw [resumeSparseModeElim_eqG]
      generalize Solver.fastelEnd _ = U
      split
      · intro e; exact absurd e (by simp)
      · intro _ hi _
        have hU : U.inconsistent = false := by
          cases hu : U.inconsistent
          · rfl
          · have e : U.resumeSparseModeElimG = U := by unfold resumeSparseModeElimG; rw [ite_eq_left hu]
            rw [e, hu] at hi; exact absurd hi (by simp)
        exact resumeSparseModeElimG_bf U hU
  · exact h

end Solver
end LeanKissat
