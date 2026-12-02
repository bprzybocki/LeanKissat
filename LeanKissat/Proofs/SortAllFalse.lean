import LeanKissat.Proofs.RedSort

/-!
# Sorting literals that are all false at the same level keeps them in place
-/

namespace LeanKissat

theorem vNeg_not_vPos {v : UInt8} (h : vNeg v = true) : vPos v = false ∧ (v == 0) = false := by
  unfold vNeg at h; unfold vPos
  simp only [decide_eq_true_eq, UInt8.le_iff_toNat_le] at h
  have h128 : (128 : UInt8).toNat = 128 := rfl
  rw [h128] at h
  constructor
  · have : ¬ v < 128 := by rw [UInt8.lt_iff_toNat_lt, h128]; omega
    simp [this]
  · have : v ≠ 0 := by intro e; rw [e] at h; simp at h
    simpa using this

theorem moveSmallestLoop_allFalse (values : ByteArray) (level : UInt32 → UInt32) (sat : Bool) (lits : U32Vec)
    (off size : Nat) (k : UInt32)
    (hf : ∀ j, j < size → vNeg (values.get! (lits.get! (off + j)).toNat) = true)
    (hl : ∀ j, j < size → level (IDX (lits.get! (off + j))) = k) :
    ∀ (pos : Nat) (best : Lit) (u : Value) (kk : UInt32) (i : Nat), vNeg u = true → kk = k →
      (moveSmallestLoop values level sat lits off size pos best u kk i).1 = pos := by
  intro pos best u kk i
  fun_induction moveSmallestLoop values level sat lits off size pos best u kk i with
  | case1 pos best u kk i hi b v hv =>
    intro hu hk
    obtain ⟨h1, h2⟩ := vNeg_not_vPos (hf i hi)
    simp only [b, v] at hv; rw [h1, h2] at hv; simp at hv
  | case2 pos best u kk i hi b v hv l better hb ih =>
    intro hu hk
    exfalso
    obtain ⟨h1, h2⟩ := vNeg_not_vPos (hf i hi)
    obtain ⟨h3, -⟩ := vNeg_not_vPos hu
    have hl' : l = k := by
      show (if h : (v != 0) = true then level (IDX b) else UInt32.ofNat 4294967295) = k
      have : (v != 0) = true := by simp only [v, b]; rw [bne_iff_ne, ne_eq, ← beq_iff_eq]; simp [h2]
      rw [dite_eq_left this]; exact hl i hi
    have : better = false := by
      show (if vNeg u && vPos v then true else if vPos u && vNeg v then false else if vNeg u then kk < l else kk > l) = false
      simp only [v, b, h1, h3, hu, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, ite_true, hl', hk]
      simp
    rw [this] at hb; simp at hb
  | case3 pos best u kk i hi b v hv l better hb ih =>
    intro hu hk; exact ih hu hk
  | case4 pos best u kk i hi =>
    intro _ _; rfl

theorem moveSmallest_allFalse (values : ByteArray) (level : UInt32 → UInt32) (sat : Bool) (lits : U32Vec)
    (off start size : Nat) (k : UInt32) (hs : start < size)
    (hf : ∀ j, j < size → vNeg (values.get! (lits.get! (off + j)).toNat) = true)
    (hl : ∀ j, j < size → level (IDX (lits.get! (off + j))) = k) :
    (moveSmallestLiteralToFront values level sat lits off start size).2 = lits := by
  unfold moveSmallestLiteralToFront
  obtain ⟨h1, h2⟩ := vNeg_not_vPos (hf start hs)
  simp only [h1, h2, Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false]
  have hk : (if (values.get! (lits.get! (off + start)).toNat != 0) = true then level (IDX (lits.get! (off + start)))
      else UInt32.ofNat 4294967295) = k := by
    have : (values.get! (lits.get! (off + start)).toNat != 0) = true := by
      rw [bne_iff_ne, ne_eq, ← beq_iff_eq]; simp [h2]
    rw [ite_eq_left this]; exact hl start hs
  rw [moveSmallestLoop_allFalse values level sat lits off size k hf hl _ _ _ _ _ (hf start hs) hk]
  simp

theorem sortLiterals_allFalse (values : ByteArray) (level : UInt32 → UInt32) (lits : U32Vec) (off size : Nat) (k : UInt32)
    (h2 : 2 ≤ size) (hf : ∀ j, j < size → vNeg (values.get! (lits.get! (off + j)).toNat) = true)
    (hl : ∀ j, j < size → level (IDX (lits.get! (off + j))) = k) :
    sortLiterals values level lits off size = lits := by
  unfold sortLiterals
  have e1 := moveSmallest_allFalse values level false lits off 0 size k (by omega) hf hl
  generalize moveSmallestLiteralToFront values level false lits off 0 size = R at e1 ⊢
  obtain ⟨u, l1⟩ := R
  simp only at e1 ⊢
  subst e1
  split
  · exact moveSmallest_allFalse values level _ l1 off 1 size k (by omega) hf hl
  · rfl

end LeanKissat
