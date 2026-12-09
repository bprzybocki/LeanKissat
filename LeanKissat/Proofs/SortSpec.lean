import LeanKissat.Proofs.Shrink
namespace LeanKissat
namespace Solver

theorem sortWrite_spec (s : Solver) (n : Nat) (hn : n ≤ s.clause.size) :
    ∀ (starts shadow : U32Vec) (written : Array Nat) (i : Nat),
    (∀ j, j < shadow.size → shadow.get! j = INVALID_LIT ∨ shadow.get! j ∈ s.clause.view) →
    (s.sortWrite starts shadow written i n).2.1.size = shadow.size ∧
    ∀ j, j < shadow.size → (s.sortWrite starts shadow written i n).2.1.get! j = INVALID_LIT ∨
      (s.sortWrite starts shadow written i n).2.1.get! j ∈ s.clause.view := by
  intro starts shadow written i
  fun_induction sortWrite s starts shadow written i n with
  | case1 starts shadow written i hi lit level p ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih (fun j hj => by
      rw [U32Vec.get!_set!]
      split
      · right; exact get!_mem_view _ _ (by omega)
      · exact h j (by simpa using hj))
    simp only [U32Vec.size_set!] at h1 h2
    exact ⟨h1, h2⟩
  | case2 => intro h; exact ⟨rfl, h⟩

theorem sortStarts_size (L : Array UInt32) : ∀ p (st : U32Vec) pos, (sortStarts L p st pos).size = st.size
  | 0, _, _ => rfl
  | p + 1, st, pos => by simp only [sortStarts]; rw [sortStarts_size L p]; simp

theorem sortStarts_get (L : Array UInt32) (v : Nat) : ∀ p (st : U32Vec) pos, (∀ q < p, (L[q]!).toNat ≠ v) →
    (sortStarts L p st pos).get! v = st.get! v
  | 0, _, _, _ => rfl
  | p + 1, st, pos, h => by
    simp only [sortStarts]
    rw [sortStarts_get L v p _ _ (fun q hq => h q (by omega)), U32Vec.get!_set!_ne _ _ _ _ (h p (by omega))]

theorem sortRestore_size (L : Array UInt32) : ∀ p (st : U32Vec) pos, (sortRestore L p st pos).size = st.size
  | 0, _, _ => rfl
  | p + 1, st, pos => by simp only [sortRestore]; rw [sortRestore_size L p]; simp

theorem sortRestore_get (L : Array UInt32) (v : Nat) : ∀ p (st : U32Vec) pos, (∀ q < p, (L[q]!).toNat ≠ v) →
    (sortRestore L p st pos).get! v = st.get! v
  | 0, _, _, _ => rfl
  | p + 1, st, pos, h => by
    simp only [sortRestore]
    rw [sortRestore_get L v p _ _ (fun q hq => h q (by omega)), U32Vec.get!_set!_ne _ _ _ _ (h p (by omega))]

theorem sortWrite_starts (s : Solver) (n : Nat) (v : Nat) :
    ∀ (starts shadow : U32Vec) (written : Array Nat) (i : Nat),
    (s.sortWrite starts shadow written i n).1.size = starts.size ∧
    ((∀ j, i ≤ j → j < n → (s.level' (s.clause.get! j)).toNat ≠ v) →
      (s.sortWrite starts shadow written i n).1.get! v = starts.get! v) := by
  intro starts shadow written i
  fun_induction sortWrite s starts shadow written i n with
  | case1 starts shadow written i hi lit level p ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by rw [h1]; simp, fun h => ?_⟩
    rw [h2 (fun j hj1 hj2 => h j (by omega) hj2), U32Vec.get!_set!_ne _ _ _ _ (h i (Nat.le_refl _) hi)]
  | case2 => exact ⟨rfl, fun _ => rfl⟩

theorem getElem!_mem_arr (A : Array UInt32) (q : Nat) (hq : q < A.size) : A[q]! ∈ A := by
  rw [getElem!_pos A q hq]; exact Array.getElem_mem hq

theorem mem_sortedLevels (s : Solver) (q : Nat) (hq : q < s.levels.toArray.mergeSort.size) :
    s.levels.toArray.mergeSort[q]! ∈ s.levels.view := by
  have := getElem!_mem_arr _ q hq
  rw [Array.mem_mergeSort] at this
  have e : s.levels.toArray.toList = s.levels.view := by simp [U32Vec.toArray, U32Vec.view]
  rw [← e]; exact Array.mem_toList_iff.mpr this

/-- The `used` counters after the sort keep their size and differ only on listed levels and the
  levels of the sorted literals. -/
theorem sortShadow_used (s : Solver) (fu : U32Vec) :
    (s.sortShadow fu).2.1.size = fu.size ∧
    ∀ v, v ∉ s.levels.view.map UInt32.toNat →
      (∀ j, 1 ≤ j → j < s.clause.size → (s.level' (s.clause.get! j)).toNat ≠ v) →
      (s.sortShadow fu).2.1.get! v = fu.get! v := by
  have hL : ∀ v, v ∉ s.levels.view.map UInt32.toNat → ∀ q < s.levels.toArray.mergeSort.size,
      (s.levels.toArray.mergeSort[q]!).toNat ≠ v := fun v hv q hq e =>
    hv (e ▸ List.mem_map_of_mem (mem_sortedLevels s q hq))
  unfold sortShadow
  simp only
  refine ⟨?_, fun v hv hc => ?_⟩
  · rw [sortRestore_size, (sortWrite_starts s _ 0 _ _ _ _).1, sortStarts_size]
  · rw [sortRestore_get _ v _ _ _ (hL v hv), (sortWrite_starts s _ v _ _ _ _).2 hc,
      sortStarts_get _ v _ _ _ (hL v hv)]

theorem sortShadow_spec (s : Solver) (frameUsed : U32Vec) :
    (s.sortShadow frameUsed).1.size = s.clause.size ∧
    ∀ j, j < s.clause.size → (s.sortShadow frameUsed).1.get! j = INVALID_LIT ∨
      (s.sortShadow frameUsed).1.get! j ∈ s.clause.view := by
  unfold sortShadow
  simp only
  have hsz : ((U32Vec.replicate s.clause.size INVALID_LIT).set! 0 (s.clause.get! 0)).size = s.clause.size := by
    simp [U32Vec.size_replicate]
  have := sortWrite_spec s _ (Nat.le_refl _)
    (sortStarts s.levels.toArray.mergeSort s.levels.toArray.mergeSort.size frameUsed 1)
    ((U32Vec.replicate s.clause.size INVALID_LIT).set! 0 (s.clause.get! 0)) (Array.emptyWithCapacity s.clause.size) 1
    (fun j hj => by
      rw [U32Vec.get!_set!]
      split
      · right; rename_i h; exact get!_mem_view _ _ (by rw [U32Vec.size_replicate] at h; omega)
      · left
        rw [U32Vec.get!_eq_view, U32Vec.view_replicate, List.getD_eq_getElem?_getD,
          List.getElem?_replicate]
        rw [hsz] at hj; simp [hj])
  rw [hsz] at this
  exact this

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

theorem allValid_spec (c : U32Vec) : ∀ i, allValid c i = true → ∀ k, i ≤ k → k < c.size → c.get! k ≠ INVALID_LIT := by
  intro i
  fun_induction allValid c i with
  | case1 i hi ih =>
    intro h k hk1 hk2
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    by_cases e : k = i
    · subst e; exact h.1
    · exact ih h.2 k (by omega) hk2
  | case2 i hi => intro _ k hk1 hk2; omega

theorem sortedOK_spec (c shadow : U32Vec) (written : Array Nat) :
    ∀ i, sortedOK c shadow written i = true → ∀ k, i ≤ k → k < c.size →
      written[k - 1]! < shadow.size ∧ shadow.get! written[k - 1]! = c.get! k := by
  intro i
  fun_induction sortedOK c shadow written i with
  | case1 i hi ih =>
    intro h k hk1 hk2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    by_cases e : k = i
    · subst e; exact ⟨h.1.1, h.1.2⟩
    · exact ih h.2 k (by omega) hk2
  | case2 i hi => intro _ k hk1 hk2; omega

theorem sortDeducedClause_spec (s : Solver) :
    s.sortDeducedClause.overflowed = true ∨
    ∃ sh st, s.sortDeducedClause = { s with clause := sh, frameUsed := st } ∧
      (∀ y ∈ sh.view, y ∈ s.clause.view) ∧ (∀ y ∈ s.clause.view, y ∈ sh.view) ∧
      st.size = s.frameUsed.size ∧
      (s.UsedIn → (∀ y ∈ s.clause.view.drop 1, s.lvl y ∈ s.levels.view.map UInt32.toNat) →
        ({ s with clause := sh, frameUsed := st } : Solver).UsedIn) := by
  obtain ⟨hsz, hsh⟩ := sortShadow_spec { s with frameUsed := .empty } s.frameUsed
  obtain ⟨hu1, hu2⟩ := sortShadow_used { s with frameUsed := .empty } s.frameUsed
  unfold sortDeducedClause
  dsimp only at hsz hsh hu1 hu2 ⊢
  generalize sortShadow { s with frameUsed := .empty } s.frameUsed = R at hsz hsh hu1 hu2 ⊢
  obtain ⟨sh, st, w⟩ := R
  simp only at hsz hsh hu1 hu2 ⊢
  have hU : s.UsedIn → (∀ y ∈ s.clause.view.drop 1, s.lvl y ∈ s.levels.view.map UInt32.toNat) →
      ({ s with clause := sh, frameUsed := st } : Solver).UsedIn := by
    intro hU hC v hv
    show v ∈ s.levels.view.map UInt32.toNat
    refine Classical.byContradiction fun hn => hv (?_ : st.get! v = 0)
    rw [hu2 v hn (fun j hj1 hj2 e => hn (by rw [← e]; exact hC _ (get!_mem_drop _ 1 j hj1 hj2)))]
    exact Classical.byContradiction fun h0 => hn (hU v h0)
  unfold sortFinish
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hc
    have hv := allValid_spec sh 0 h3
    have hs := sortedOK_spec s.clause sh w 1 h2
    right
    refine ⟨sh, st, rfl, fun y hy => ?_, fun y hy => ?_, hu1, hU⟩
    · obtain ⟨q, hq, hqy⟩ := mem_view_pos _ _ hy
      rcases hsh q (by omega) with h' | h'
      · exact absurd h' (hv q (Nat.zero_le _) hq)
      · rw [← hqy]; exact h'
    · obtain ⟨q, hq, hqy⟩ := mem_view_pos _ _ hy
      rw [← hqy]
      by_cases e : q = 0
      · subst e; rw [← h1]; exact get!_mem_view _ _ h0
      · obtain ⟨a, b⟩ := hs q (by omega) hq
        rw [← b]; exact get!_mem_view _ _ a
  · left; rfl

end Solver
end LeanKissat
