import LeanKissat.Proofs.FastelUnits

/-!
# Forward subsumption in fast elimination (`fast_forward_subsumed`)

`ffs_sub`: when `fast_forward_subsumed` finds the clause `c` subsumed, a watch of a literal of `c`
is a binary watch whose other literal is a literal of `c`, or the watch of another large clause that
is not garbage and whose literals are false or literals of `c`. The marks are cleared again
(`ffs_marks`).
-/

namespace LeanKissat
namespace Solver

section Ffs

/-- The marked positions are literals of `c` from position `i` on (below `n`). -/
def MkN (s : Solver) (c : Ref) (i n : Nat) (m : ByteArray) : Prop :=
  ∀ j, m.get! j ≠ 0 → ∃ k, i ≤ k ∧ k < n ∧ (s.arena.lit c k).toNat = j

theorem ffsMaxLoop_mk (s : Solver) (c : Ref) (n : Nat) (i : Nat) (mo : Lit) (mocc : Nat) (m : ByteArray)
    (h : MkN s c 0 n m) : MkN s c 0 n (s.ffsMaxLoop c n i mo mocc m).2 := by
  rw [ffsMaxLoop]
  split
  · rename_i hi
    dsimp only
    split
    · exact ffsMaxLoop_mk s c n (i + 1) mo mocc m h
    split
    · exact ffsMaxLoop_mk s c n (i + 1) mo mocc m h
    · apply ffsMaxLoop_mk s c n (i + 1)
      intro j hj
      rw [ByteArray.get!_set!] at hj
      split at hj
      · rename_i e; exact ⟨i, Nat.zero_le _, hi, e.1⟩
      · exact h j hj
  · exact h
termination_by n - i

theorem unmarkLits_zero (s : Solver) (c : Ref) (n : Nat) (i : Nat) (m : ByteArray) (h : MkN s c i n m) :
    ∀ j, (s.unmarkLits c n i m).get! j = 0 := by
  rw [unmarkLits]
  split
  · rename_i hi
    apply unmarkLits_zero s c n (i + 1)
    intro j hj
    rw [ByteArray.get!_set!] at hj
    split at hj
    · exact absurd rfl hj
    · rename_i hne
      obtain ⟨k, hk1, hk2, hk3⟩ := h j hj
      by_cases e : k = i
      · subst e
        exfalso
        apply hj
        apply ByteArray.get!_oob
        intro hlt; exact hne ⟨hk3, by rw [hk3]; exact hlt⟩
      · exact ⟨k, by omega, hk2, hk3⟩
  · intro j
    apply Classical.byContradiction; intro hj
    obtain ⟨k, hk1, hk2, -⟩ := h j hj
    omega
termination_by n - i

theorem ffsAllMarked_spec (s : Solver) (m : ByteArray) (d : Ref) (n i : Nat) (h : s.ffsAllMarked m d n i = true) :
    ∀ j, i ≤ j → j < n → vNeg (s.value (s.arena.lit d j)) = true ∨ Mk m (s.arena.lit d j) := by
  rw [ffsAllMarked] at h
  split at h
  · rename_i hi
    intro j hj1 hj2
    dsimp only at h
    split at h
    · rename_i hv
      by_cases e : j = i
      · subst e; exact Or.inl hv
      · exact ffsAllMarked_spec s m d n (i + 1) h j (by omega) hj2
    split at h
    · exact absurd h (by simp)
    · rename_i _ hm
      by_cases e : j = i
      · subst e; right; unfold Mk; simpa using hm
      · exact ffsAllMarked_spec s m d n (i + 1) h j (by omega) hj2
  · intro j hj1 hj2; omega
termination_by n - i

/-- A subsuming watch for `c`: a binary watch with a marked other literal, or the watch of another
  large clause that is not garbage and whose literals are false or marked. -/
def WSub (s : Solver) (m : ByteArray) (c : Ref) (w : UInt32) : Prop :=
  (watchIsBinary w = true ∧ Mk m (watchLit w)) ∨
    (watchIsBinary w = false ∧ watchRef w ≠ c ∧ s.arena.garbage (watchRef w) = false ∧
      ∀ j < (s.arena.size (watchRef w)).toNat,
        vNeg (s.value (s.arena.lit (watchRef w) j)) = true ∨ Mk m (s.arena.lit (watchRef w) j))

theorem ffsWatchLoop_spec (s : Solver) (m : ByteArray) (c : Ref) (csize : UInt32) (ws : WVec) (p : Nat)
    (sub : Bool) (h : s.ffsWatchLoop m c csize ws p sub = true) :
    sub = true ∨ ∃ w ∈ ws.data.toList.drop p, WSub s m c w := by
  rw [ffsWatchLoop] at h
  split at h
  · rename_i hp
    have hd := wvec_drop_cons ws hp
    have mono : (sub = true ∨ ∃ w ∈ ws.data.toList.drop (p + 1), WSub s m c w) →
        sub = true ∨ ∃ w ∈ ws.data.toList.drop p, WSub s m c w := fun hb => by
      rcases hb with h1 | ⟨w, hw', h2⟩
      · exact Or.inl h1
      · right; exact ⟨w, by rw [hd]; exact List.mem_cons_of_mem _ hw', h2⟩
    dsimp only at h
    split at h
    · rename_i hb
      split at h
      · rename_i hm
        right; exact ⟨ws[p], by rw [hd]; simp, Or.inl ⟨hb, by unfold Mk; simpa using hm⟩⟩
      · exact mono (ffsWatchLoop_spec s m c csize ws (p + 1) sub h)
    · rename_i hb
      have hb' : watchIsBinary ws[p] = false := by simpa using hb
      split at h
      · exact mono (ffsWatchLoop_spec s m c csize ws (p + 1) sub h)
      split at h
      · exact mono (ffsWatchLoop_spec s m c csize ws (p + 1) sub h)
      split at h
      · exact mono (ffsWatchLoop_spec s m c csize ws (p + 1) sub h)
      rename_i hne hg _
      rcases ffsWatchLoop_spec s m c csize ws (p + 1) _ h with h1 | ⟨w, hw', h2⟩
      · right
        refine ⟨ws[p], by rw [hd]; simp, Or.inr ⟨hb', by simpa using hne, by simpa using hg, fun j hj => ?_⟩⟩
        exact ffsAllMarked_spec s m _ _ 0 h1 j (Nat.zero_le _) hj
      · right; exact ⟨w, by rw [hd]; exact List.mem_cons_of_mem _ hw', h2⟩
  · exact Or.inl h
termination_by ws.size - p

theorem ffsLitLoop_spec (s : Solver) (m : ByteArray) (c : Ref) (n : Nat) (mo : Lit) (i : Nat)
    (h : s.ffsLitLoop m c n mo i = true) :
    ∃ k, i ≤ k ∧ k < n ∧ ∃ w ∈ (s.watchesOf (s.arena.lit c k)).data.toList, WSub s m c w := by
  rw [ffsLitLoop] at h
  split at h
  · rename_i hi
    have ih : s.ffsLitLoop m c n mo (i + 1) = true →
        ∃ k, i ≤ k ∧ k < n ∧ ∃ w ∈ (s.watchesOf (s.arena.lit c k)).data.toList, WSub s m c w := fun h' => by
      obtain ⟨k, hk1, hk2, hk3⟩ := ffsLitLoop_spec s m c n mo (i + 1) h'
      exact ⟨k, by omega, hk2, hk3⟩
    dsimp only at h
    split at h
    · exact ih h
    split at h
    · exact ih h
    split at h
    · exact ih h
    split at h
    · rename_i hw
      rcases ffsWatchLoop_spec s m c _ _ 0 false hw with h1 | ⟨w, hw', h2⟩
      · exact absurd h1 (by simp)
      · exact ⟨i, Nat.le_refl _, hi, w, by simpa using hw', h2⟩
    · exact ih h
  · exact absurd h (by simp)
termination_by n - i

/-- `fast_forward_subsumed` on a state with clear marks: the marks are clear again; when `c` is
  subsumed, a literal of `c` has a subsuming watch for some marks on the literals of `c`, and `c` is
  garbage; otherwise only the marks change (to clear marks). -/
theorem ffs_spec (s : Solver) (c : Ref) (h0 : ∀ j, s.marks.get! j = 0) :
    (∀ j, (s.fastForwardSubsumed c).2.marks.get! j = 0) ∧
    ((s.fastForwardSubsumed c).1 = true →
      (∃ k < (s.arena.size c).toNat, ∃ w ∈ (s.watchesOf (s.arena.lit c k)).data.toList,
        ∃ M, MkN s c 0 (s.arena.size c).toNat M ∧ WSub s M c w) ∧
      ∃ (m : ByteArray) (st : Counters), (s.fastForwardSubsumed c).2 =
        { ({ s with marks := m } : Solver).markClauseAsGarbage c with stats := st }) ∧
    ((s.fastForwardSubsumed c).1 = false → ∃ m : ByteArray, (s.fastForwardSubsumed c).2 = { s with marks := m }) := by
  unfold fastForwardSubsumed
  dsimp only
  have hM := ffsMaxLoop_mk ({ s with marks := .empty } : Solver) c (s.arena.size c).toNat 0 INVALID_LIT 0 s.marks
    (fun j hj => absurd (h0 j) hj)
  generalize ({ s with marks := .empty } : Solver).ffsMaxLoop c (s.arena.size c).toNat 0 INVALID_LIT 0 s.marks = r at hM
  obtain ⟨mo, M⟩ := r
  dsimp only at hM ⊢
  have hz := unmarkLits_zero ({ s with marks := .empty } : Solver) c (s.arena.size c).toNat 0 M hM
  have hL := ffsLitLoop_spec ({ s with marks := .empty } : Solver) M c (s.arena.size c).toNat mo 0
  generalize ({ s with marks := .empty } : Solver).ffsLitLoop M c (s.arena.size c).toNat mo 0 = sub at hL ⊢
  generalize ({ s with marks := .empty } : Solver).unmarkLits c (s.arena.size c).toNat 0 M = M' at hz ⊢
  cases sub
  · refine ⟨fun j => hz j, fun e => absurd e (by simp), fun _ => ⟨M', rfl⟩⟩
  · simp only [ite_true]
    refine ⟨fun j => ?_, fun _ => ⟨?_, M', _, rfl⟩, fun e => absurd e (by simp)⟩
    · show (({ s with marks := M' } : Solver).markClauseAsGarbage c).marks.get! j = 0
      rw [markClauseAsGarbage_shape]; exact hz j
    · obtain ⟨k, -, hk, w, hw, h2⟩ := hL rfl
      exact ⟨k, hk, w, hw, M, hM, h2⟩

theorem ffsMaxLoop_size (s : Solver) (c : Ref) (n i : Nat) (mo : Lit) (mocc : Nat) (m : ByteArray) :
    (s.ffsMaxLoop c n i mo mocc m).2.size = m.size := by
  rw [ffsMaxLoop]
  split
  · dsimp only
    split
    · exact ffsMaxLoop_size s c n (i + 1) mo mocc m
    split
    · exact ffsMaxLoop_size s c n (i + 1) mo mocc m
    · rw [ffsMaxLoop_size]; exact ByteArray.size_set!' _ _ _
  · rfl
termination_by n - i

theorem unmarkLits_size (s : Solver) (c : Ref) (n i : Nat) (m : ByteArray) :
    (s.unmarkLits c n i m).size = m.size := by
  rw [unmarkLits]
  split
  · rw [unmarkLits_size]; exact ByteArray.size_set!' _ _ _
  · rfl
termination_by n - i

/-- `fast_forward_subsumed` keeps the size of the marks. -/
theorem ffs_msize (s : Solver) (c : Ref) : (s.fastForwardSubsumed c).2.marks.size = s.marks.size := by
  unfold fastForwardSubsumed
  dsimp only
  have h1 := ffsMaxLoop_size ({ s with marks := .empty } : Solver) c (s.arena.size c).toNat 0 INVALID_LIT 0 s.marks
  generalize ({ s with marks := .empty } : Solver).ffsMaxLoop c (s.arena.size c).toNat 0 INVALID_LIT 0 s.marks = r at h1
  obtain ⟨mo, M⟩ := r
  dsimp only at h1 ⊢
  have h2 := unmarkLits_size ({ s with marks := .empty } : Solver) c (s.arena.size c).toNat 0 M
  generalize ({ s with marks := .empty } : Solver).ffsLitLoop M c (s.arena.size c).toNat mo 0 = sub
  generalize ({ s with marks := .empty } : Solver).unmarkLits c (s.arena.size c).toNat 0 M = M' at h2 ⊢
  cases sub
  · exact h2.trans h1
  · show (({ s with marks := M' } : Solver).markClauseAsGarbage c).marks.size = _
    rw [markClauseAsGarbage_shape]; exact h2.trans h1

end Ffs

end Solver
end LeanKissat
