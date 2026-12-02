import LeanKissat.Proofs.ElimFwdLit

/-!
# Forward subsumption: the loops of `forward_subsumed_clause`

The marking scan (`fwdMarkScan_spec`: the non-false literals of the candidate are marked, their
number and xor are computed), the unmarking, and the loops collecting the remaining literals of a
strengthened clause (`fwdShrinkLoop_spec`, `fwdPairLoop_spec`).
-/

namespace LeanKissat
namespace Solver

section Loops
variable {Φ : (Nat → Bool) → Prop}

/-- The xor of the literals (`INVALID_LIT` for none), as computed by `forward_subsumed_clause`. -/
def xorF : List Lit → Lit
  | [] => INVALID_LIT
  | l :: r => r.foldl (· ^^^ ·) l

theorem xorF_snoc (L : List Lit) (x : Lit) : xorF (L ++ [x]) = if L = [] then x else xorF L ^^^ x := by
  cases L with
  | nil => rfl
  | cons a r => simp [xorF, List.foldl_append]

/-- The non-false literals among the first `i` literals of `c`. -/
def NFt (s : Solver) (c : Ref) (i : Nat) : List Lit := ((s.clauseL c).take i).filter (fun y => !vNeg (s.value y))

theorem clauseL_length (s : Solver) (c : Ref) : (s.clauseL c).length = (s.arena.size c).toNat := by
  unfold clauseL; simp

theorem clauseL_getElem (s : Solver) (c : Ref) {i : Nat} (hi : i < (s.clauseL c).length) :
    (s.clauseL c)[i] = s.arena.lit c i := by
  simp [clauseL]

theorem lit_mem_take {s : Solver} {c : Ref} {i k : Nat} (hk : k < i) (hks : k < (s.arena.size c).toNat) :
    s.arena.lit c k ∈ (s.clauseL c).take i := by
  have h1 : k < ((s.clauseL c).take i).length := by simp [clauseL_length]; omega
  have := List.getElem_mem h1
  rw [List.getElem_take, clauseL_getElem] at this; exact this

theorem NFt_succ (s : Solver) (c : Ref) {i : Nat} (hi : i < (s.arena.size c).toNat) :
    s.NFt c (i + 1) = s.NFt c i ++ [s.arena.lit c i].filter (fun y => !vNeg (s.value y)) := by
  unfold NFt
  have hi' : i < (s.clauseL c).length := by rw [clauseL_length]; exact hi
  rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.filter_append, clauseL_getElem]

theorem mem_take_clauseL {s : Solver} {c : Ref} {i : Nat} {y : Lit} (hy : y ∈ (s.clauseL c).take i) :
    ∃ k, k < i ∧ k < (s.arena.size c).toNat ∧ s.arena.lit c k = y := by
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem hy
  rw [List.getElem_take] at e
  have hk' : k < (s.clauseL c).length := by have := List.length_take_le' i (s.clauseL c); simp at hk; omega
  rw [clauseL_getElem] at e
  refine ⟨k, by simp at hk; omega, by rw [← clauseL_length]; exact hk', e⟩

/-- The outcome of the marking scan of `forward_subsumed_clause`. -/
def FMS (s : Solver) (c : Ref) (m0 : ByteArray) : ByteArray × Option (Nat × Lit) → Prop
  | (m, none) => (∃ y ∈ s.clauseL c, s.IsTrue y) ∧ m.size = m0.size ∧
      ∀ j, m.get! j ≠ m0.get! j → j ∈ (s.clauseL c).map UInt32.toNat
  | (m, some (nf, u)) => (∀ y ∈ s.clauseL c, ¬ s.IsTrue y) ∧ nf = (s.NFt c (s.arena.size c).toNat).length ∧
      u = xorF (s.NFt c (s.arena.size c).toNat) ∧ m.size = m0.size ∧
      ∀ j, m.get! j = if j ∈ (s.NFt c (s.arena.size c).toNat).map UInt32.toNat then 1 else m0.get! j

theorem NFt_sub {s : Solver} {c : Ref} {i : Nat} {y : Lit} (hy : y ∈ s.NFt c i) : y ∈ s.clauseL c :=
  List.mem_of_mem_take (List.mem_filter.mp hy).1

theorem fwdMarkScan_spec (s : Solver) (hc : s.Core) (c : Ref) (m0 : ByteArray)
    (hsz : ∀ y ∈ s.clauseL c, y.toNat < m0.size) :
    ∀ (i : Nat) (marks : ByteArray) (nonFalse : Nat) (unit : Lit), i ≤ (s.arena.size c).toNat →
      marks.size = m0.size →
      (∀ j, marks.get! j = if j ∈ (s.NFt c i).map UInt32.toNat then 1 else m0.get! j) →
      nonFalse = (s.NFt c i).length → unit = xorF (s.NFt c i) →
      (∀ y ∈ (s.clauseL c).take i, ¬ s.IsTrue y) →
      FMS s c m0 (s.fwdMarkScan c i marks nonFalse unit) := by
  intro i marks nonFalse unit
  fun_induction s.fwdMarkScan c i marks nonFalse unit with
  | case1 i marks nonFalse unit hi lit v hv ih =>
    intro hle hs hm hn hu ht
    have hNF : s.NFt c (i + 1) = s.NFt c i := by
      rw [NFt_succ s c hi]; simp [lit, v] at hv ⊢; simp [hv]
    have hf : s.IsFalse lit := (vNeg_value hc lit).mp hv
    apply ih (by omega) hs (by rw [hNF]; exact hm) (by rw [hNF]; exact hn) (by rw [hNF]; exact hu)
    intro y hy
    obtain ⟨k, hk, hks, rfl⟩ := mem_take_clauseL hy
    by_cases e : k = i
    · subst e; exact notTrue_of_false hc hf
    · exact ht _ (lit_mem_take (by omega) hks)
  | case2 i marks nonFalse unit hi lit v hv hp =>
    intro hle hs hm hn hu ht
    refine ⟨⟨lit, lit_mem_clauseL' hi, (vPos_value hc lit).mp hp⟩, hs, fun j hne => ?_⟩
    rw [hm j] at hne
    split at hne
    · rename_i hj
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hj
      exact List.mem_map_of_mem (NFt_sub hy)
    · exact absurd rfl hne
  | case3 i marks nonFalse unit hi lit v hv hp unit' ih =>
    intro hle hs hm hn hu ht
    have hnv : (!vNeg (s.value lit)) = true := by simpa using hv
    have hnv' : (!vNeg (s.value (s.arena.lit c i))) = true := hnv
    have hNF : s.NFt c (i + 1) = s.NFt c i ++ [lit] := by
      rw [NFt_succ s c hi]; simp [hnv', lit]
    have hlm : lit.toNat < m0.size := hsz lit (lit_mem_clauseL' hi)
    have hnt : ¬ s.IsTrue lit := fun h => by rw [(vPos_value hc lit).mpr h] at hp; simp at hp
    apply ih (by omega) (by rw [ByteArray.size_set!]; exact hs)
    · intro j
      have hmem : (j ∈ (s.NFt c (i + 1)).map UInt32.toNat) ↔
          (j ∈ (s.NFt c i).map UInt32.toNat ∨ j = lit.toNat) := by
        rw [hNF]; simp [List.map_append, List.mem_append]
      rw [ByteArray.get!_set!]
      by_cases e : lit.toNat = j
      · subst e; rw [ite_eq_left ⟨rfl, by omega⟩, ite_eq_left (hmem.mpr (Or.inr rfl))]
      · rw [ite_eq_right (fun h => e h.1), hm j]
        by_cases h1 : j ∈ (s.NFt c i).map UInt32.toNat
        · rw [ite_eq_left h1, ite_eq_left (hmem.mpr (Or.inl h1))]
        · rw [ite_eq_right h1, ite_eq_right (fun h => (hmem.mp h).elim h1 (fun h' => e h'.symm))]
    · rw [hNF, List.length_append, hn]; rfl
    · rw [hNF, xorF_snoc]
      show (if nonFalse != 0 then unit ^^^ lit else lit) = _
      by_cases h0 : s.NFt c i = []
      · rw [ite_eq_left h0, hn, h0]; rfl
      · rw [ite_eq_right h0, hn, hu]
        have : (s.NFt c i).length ≠ 0 := fun e => h0 (List.eq_nil_of_length_eq_zero e)
        simp [this]
    · intro y hy
      obtain ⟨k, hk, hks, rfl⟩ := mem_take_clauseL hy
      by_cases e : k = i
      · subst e; exact hnt
      · exact ht _ (lit_mem_take (by omega) hks)
  | case4 i marks nonFalse unit hi =>
    intro hle hs hm hn hu ht
    have hi' : i = (s.arena.size c).toNat := by omega
    subst hi'
    have htk : (s.clauseL c).take (s.arena.size c).toNat = s.clauseL c := by
      rw [List.take_of_length_le (by rw [clauseL_length]; exact Nat.le_refl _)]
    rw [htk] at ht
    exact ⟨ht, hn, hu, hs, hm⟩

end Loops

end Solver
end LeanKissat
