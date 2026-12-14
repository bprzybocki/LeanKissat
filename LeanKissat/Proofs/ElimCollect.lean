import LeanKissat.Proofs.ElimAdd

/-!
# Dense garbage collection (`kissat_dense_collect`)

The sweep moves the non-garbage clauses down (`memmove` of the literals, the header with the
`shrunken` bit cleared), so the compacted arena holds the same clauses (`DenseOut`): every clause of
the new arena is a moved live clause and every live clause is moved.
-/

namespace LeanKissat
namespace Arena

/-! ### `memmove` down -/

theorem moveWordsDown_spec (w0 : U32Vec) (src dst n : Nat) (hd : dst ≤ src) (hn : src + n ≤ w0.size)
    (i : Nat) (w : U32Vec) (hi : i ≤ n) (hs : w.size = w0.size)
    (hw : ∀ j, w.get! j = if dst ≤ j ∧ j < dst + i then w0.get! (src + (j - dst)) else w0.get! j) :
    (Solver.moveWordsDown w src dst n i).size = w0.size ∧
    ∀ j, (Solver.moveWordsDown w src dst n i).get! j =
      if dst ≤ j ∧ j < dst + n then w0.get! (src + (j - dst)) else w0.get! j := by
  rw [Solver.moveWordsDown.eq_1]
  split
  · rename_i hlt
    have hr : w.get! (src + i) = w0.get! (src + i) := by
      rw [hw, ite_eq_right (by omega)]
    apply moveWordsDown_spec w0 src dst n hd hn (i + 1) _ (by omega) (by simp [hs])
    intro j
    rw [U32Vec.get!_set!, hr]
    by_cases hj : dst + i = j
    · subst hj
      rw [ite_eq_left ⟨rfl, by omega⟩, ite_eq_left ⟨by omega, by omega⟩]
      congr 1; omega
    · rw [ite_eq_right (fun h => hj h.1), hw]
      by_cases h1 : dst ≤ j ∧ j < dst + i
      · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by omega⟩]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ⟨h.1, by omega⟩)]
  · have : i = n := by omega
    subst this; exact ⟨hs, hw⟩
termination_by n - i

/-- The move of the clause at `src` to `dst` in `dense_sweep_garbage_clauses`. -/
def denseMove (a : Arena) (src dst : Ref) : Arena :=
  { words := Solver.moveWordsDown ((((a.setWord0 dst (a.word0 src)).setSearched dst (a.searched src)).setSize dst
      (UInt32.ofNat (a.size src).toNat)).setShrunken dst false).words (litPos src 0) (litPos dst 0) (a.size src).toNat 0 }

theorem denseMove_reads (a : Arena) (src dst : Ref) (hd : dst.toNat ≤ src.toNat)
    (hfit : litPos src 0 + (a.size src).toNat ≤ a.words.size) :
    (denseMove a src dst).words.size = a.words.size ∧
    (∀ j, (j < 4 * dst.toNat ∨ litPos dst 0 + (a.size src).toNat ≤ j) →
      (denseMove a src dst).words.get! j = a.words.get! j) ∧
    (denseMove a src dst).word0 dst = a.word0 src &&& ~~~ClauseHeader.shrunkenBit ∧
    (denseMove a src dst).searched dst = a.searched src ∧
    (denseMove a src dst).size dst = a.size src ∧
    ∀ i, i < (a.size src).toNat → (denseMove a src dst).lit dst i = a.lit src i := by
  unfold denseMove
  simp only [setShrunken, setFlag, setWord0, setSize, setSearched, word0, size, searched, base, lit,
    Bool.false_eq_true, ite_false] at hfit ⊢
  generalize hn : (a.words.get! (4 * src.toNat + 2)).toNat = n at *
  generalize hW4 : ((((a.words.set! (4 * dst.toNat) (a.words.get! (4 * src.toNat))).set! (4 * dst.toNat + 1)
    (a.words.get! (4 * src.toNat + 1))).set! (4 * dst.toNat + 2) (UInt32.ofNat n)).set! (4 * dst.toNat)
    ((((a.words.set! (4 * dst.toNat) (a.words.get! (4 * src.toNat))).set! (4 * dst.toNat + 1)
    (a.words.get! (4 * src.toNat + 1))).set! (4 * dst.toNat + 2) (UInt32.ofNat n)).get! (4 * dst.toNat) &&&
      ~~~ClauseHeader.shrunkenBit)) = W4
  have hs4 : W4.size = a.words.size := by rw [← hW4]; simp
  have hfit' : litPos src 0 + n ≤ W4.size := by rw [hs4]; exact hfit
  have r4 : ∀ j, j ≠ 4 * dst.toNat → j ≠ 4 * dst.toNat + 1 → j ≠ 4 * dst.toNat + 2 → W4.get! j = a.words.get! j := by
    intro j h1 h2 h3; rw [← hW4]
    rw [U32Vec.get!_set!_ne _ _ _ _ (Ne.symm h1), U32Vec.get!_set!_ne _ _ _ _ (Ne.symm h3),
      U32Vec.get!_set!_ne _ _ _ _ (Ne.symm h2), U32Vec.get!_set!_ne _ _ _ _ (Ne.symm h1)]
  have hlt : 4 * dst.toNat + 2 < a.words.size := by unfold litPos base at hfit; omega
  have e0 : W4.get! (4 * dst.toNat) = a.words.get! (4 * src.toNat) &&& ~~~ClauseHeader.shrunkenBit := by
    rw [← hW4, U32Vec.get!_set!_self _ _ _ (by simp; omega), U32Vec.get!_set!_ne _ _ _ _ (by omega),
      U32Vec.get!_set!_ne _ _ _ _ (by omega), U32Vec.get!_set!_self _ _ _ (by omega)]
  have e1 : W4.get! (4 * dst.toNat + 1) = a.words.get! (4 * src.toNat + 1) := by
    rw [← hW4, U32Vec.get!_set!_ne _ _ _ _ (by omega), U32Vec.get!_set!_ne _ _ _ _ (by omega),
      U32Vec.get!_set!_self _ _ _ (by simp; omega)]
  have e2 : W4.get! (4 * dst.toNat + 2) = UInt32.ofNat n := by
    rw [← hW4, U32Vec.get!_set!_ne _ _ _ _ (by omega), U32Vec.get!_set!_self _ _ _ (by simp; omega)]
  obtain ⟨m1, m2⟩ := moveWordsDown_spec W4 (litPos src 0) (litPos dst 0) n
    (by unfold litPos base; omega) hfit' 0 W4 (Nat.zero_le _) rfl (fun j => by
      rw [ite_eq_right (by omega)])
  have hsrc : ∀ k, k < n → W4.get! (litPos src 0 + k) = a.words.get! (litPos src 0 + k) := by
    intro k hk; apply r4 <;> (unfold litPos base; omega)
  refine ⟨by rw [m1, hs4], fun j hj => ?_, ?_, ?_, ?_, fun i hi => ?_⟩
  · rw [m2, ite_eq_right (by unfold litPos base at *; omega)]
    apply r4 <;> (unfold litPos base at *; omega)
  · rw [m2, ite_eq_right (by unfold litPos base; omega), e0]
  · rw [m2, ite_eq_right (by unfold litPos base; omega), e1]
  · rw [m2, ite_eq_right (by unfold litPos base; omega), e2]
    have : n < 2 ^ 32 := by rw [← hn]; exact UInt32.toNat_lt _
    rw [← hn]; simp
  · rw [m2, ite_eq_left (by unfold litPos base; omega)]
    have : litPos src 0 + (litPos dst i - litPos dst 0) = litPos src 0 + i := by unfold litPos base; omega
    rw [this, hsrc i hi]; unfold litPos base; congr 1

theorem nextClause_toNat' (a : Arena) (x : Ref) (h : x.toNat + wardsOfClause (a.ext x) < 2 ^ 32) :
    (a.nextClause x).toNat = x.toNat + wardsOfClause (a.ext x) := by
  have hw : wardsOfClause (a.ext x) < 2 ^ 32 := by omega
  unfold nextClause; rw [actualWards_eq_ext, UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hw]
  exact Nat.mod_eq_of_lt h

/-! ### The sweep -/

/-- The clause at `n` of `a` is the clause at `r` of `A` moved (`shrunken` cleared). -/
structure DCorr (A a : Arena) (r n : Ref) : Prop where
  w0 : a.word0 n = A.word0 r &&& ~~~ClauseHeader.shrunkenBit
  searched : a.searched n = A.searched r
  size : a.size n = A.size r
  lits : a.litsL n = A.litsL r

theorem DCorr.flags {A a : Arena} {r n : Ref} (h : DCorr A a r n) :
    a.garbage n = A.garbage r ∧ a.redundant n = A.redundant r ∧ a.shrunken n = false := by
  obtain ⟨f1, f2, f3, -⟩ := Solver.flags_clear_shrunken (A.word0 r)
  unfold garbage redundant shrunken flag
  rw [h.w0]
  exact ⟨f2, f1, f3⟩

theorem DCorr.reason {A a : Arena} {r n : Ref} (h : DCorr A a r n) : a.reason n = A.reason r := by
  unfold Arena.reason Arena.flag
  rw [h.w0]
  exact (Solver.flags_clear_shrunken (A.word0 r)).2.2.2.1

theorem DCorr.ext {A a : Arena} {r n : Ref} (h : DCorr A a r n) : a.ext n = (A.size r).toNat := by
  rw [ext_of_not_shrunken a n h.flags.2.2, h.size]

/-- `DCorr` only depends on the words of the moved clause. -/
theorem DCorr.congr {A a b : Arena} {r n : Ref} (h : DCorr A a r n)
    (he : EqOn a b (4 * n.toNat) (4 * n.toNat + 4 * wardsOfClause (A.size r).toNat)) : DCorr A b r n := by
  obtain ⟨e0, e1, e2, e3⟩ := clause_eq_of_eqOn (a := a) (b := b) (x := n) (by rw [h.size]; exact he)
  exact ⟨by rw [← e0]; exact h.w0, by rw [← e1]; exact h.searched, by rw [← e2]; exact h.size,
    by rw [← e3]; exact h.lits⟩

/-- The invariant of `dense_sweep_garbage_clauses` on the original arena `A`: the clauses `D`
  are swept, `R` are left; the moved clauses `P` (old, new) are laid out up to `dst`. -/
structure DSI (A a : Arena) (src dst : Ref) (first last : Option Ref) (D R : List Ref) (P : List (Ref × Ref)) : Prop where
  split : D ++ R = A.chain 0 A.sizeWards
  rest : LayoutTo A src A.sizeWards R
  wsize : a.words.size = A.words.size
  eq : EqOn a A (4 * src.toNat) (4 * A.sizeWards)
  newL : LayoutTo a 0 dst.toNat (P.map Prod.snd)
  le : dst.toNat ≤ src.toNat
  corr : ∀ p ∈ P, p.1 ∈ D ∧ A.garbage p.1 = false ∧ DCorr A a p.1 p.2
  done : ∀ r ∈ D, A.garbage r = false → ∃ p ∈ P, p.1 = r
  lastI : ∀ p ∈ P, a.redundant p.2 = false → ∃ l, last = some l ∧ p.2.toNat ≤ l.toNat ∧ l.toNat < dst.toNat
  firstM : ∀ f, first = some f → ∃ p ∈ P, p.2 = f
  firstR : ∀ p ∈ P, a.redundant p.2 = true → ∃ f, first = some f ∧ f.toNat ≤ p.2.toNat

theorem dsl_garbage (endRef : Ref) (a : Arena) (src dst : Ref) (first last : Option Ref)
    (h1 : src < endRef) (hn : src < a.nextClause src) (h2 : a.garbage src = true) :
    Solver.denseSweepLoop endRef a src dst first last =
      Solver.denseSweepLoop endRef a (a.nextClause src) dst first last := by
  rw [Solver.denseSweepLoop, dite_eq_left h1, dite_eq_left hn]; dsimp only; rw [ite_eq_left h2]

theorem dsl_move (endRef : Ref) (a : Arena) (src dst : Ref) (first last : Option Ref)
    (h1 : src < endRef) (hn : src < a.nextClause src) (h2 : a.garbage src = false) :
    Solver.denseSweepLoop endRef a src dst first last =
      Solver.denseSweepLoop endRef (denseMove a src dst) (a.nextClause src) ((denseMove a src dst).nextClause dst)
        (if !(denseMove a src dst).redundant dst then first else (if first.isNone then some dst else first))
        (if !(denseMove a src dst).redundant dst then some dst else last) := by
  rw [Solver.denseSweepLoop, dite_eq_left h1, dite_eq_left hn]; dsimp only; rw [ite_eq_right (by rw [h2]; simp)]
  show (match (if !(denseMove a src dst).redundant dst then (first, some dst)
      else (if first.isNone then some dst else first, last)) with
    | (first, last) => Solver.denseSweepLoop endRef (denseMove a src dst) (a.nextClause src)
        ((denseMove a src dst).nextClause dst) first last) = _
  cases (denseMove a src dst).redundant dst <;> rfl

theorem dsl_step {A a : Arena} (hA : A.Layout) {src dst : Ref} {first last : Option Ref} {D R : List Ref}
    {P : List (Ref × Ref)} (h : DSI A a src dst first last D (src :: R) P) :
    (src.toNat < A.sizeWards) ∧ src < a.nextClause src ∧
    (a.garbage src = true → DSI A a (a.nextClause src) dst first last (D ++ [src]) R P) ∧
    (a.garbage src = false → DSI A (denseMove a src dst) (a.nextClause src) ((denseMove a src dst).nextClause dst)
      (if !(denseMove a src dst).redundant dst then first else (if first.isNone then some dst else first))
      (if !(denseMove a src dst).redundant dst then some dst else last) (D ++ [src]) R (P ++ [(src, dst)])) := by
  obtain ⟨-, hlt, hT, hnext, hrest⟩ := h.rest
  have hle := LayoutTo.le hrest
  have hb := hA.bound
  have hm4 := hA.mult4
  have hreg : EqOn A a (4 * src.toNat) (4 * src.toNat + 4 * wardsOfClause (A.ext src)) :=
    h.eq.symm.mono (Nat.le_refl _) (by omega)
  obtain ⟨ex, -⟩ := ext_of_eqOn hreg hT
  have hnc : a.nextClause src = A.nextClause src := nextClause_congr ex
  have hfs := fits_ext A src
  have hse := size_le_ext A src
  obtain ⟨c0, c1, c2, c3⟩ := clause_eq_of_eqOn (a := A) (b := a) (x := src)
    (hreg.mono (Nat.le_refl _) (by have := wardsOfClause_mono hse; omega))
  have hg : a.garbage src = A.garbage src := by unfold garbage; exact (flag_eq_of_word0 c0 _).symm
  have hsplit : (D ++ [src]) ++ R = A.chain 0 A.sizeWards := by rw [← h.split]; simp
  refine ⟨hlt, by rw [UInt32.lt_iff_toNat_lt, hnc, hnext]; have := wardsOfClause_pos (A.ext src); omega,
    fun hgt => ?_, fun hgf => ?_⟩
  · refine ⟨hsplit, by rw [hnc]; exact hrest, h.wsize, h.eq.mono (by rw [hnc]; omega) (Nat.le_refl _), h.newL,
      by rw [hnc]; have := h.le; omega, fun p hp => ?_, fun r hr hgr => ?_, h.lastI, h.firstM, h.firstR⟩
    · obtain ⟨k1, k2, k3⟩ := h.corr p hp; exact ⟨List.mem_append_left _ k1, k2, k3⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact h.done r hr hgr
      · simp at hr; subst hr; rw [← hg, hgt] at hgr; simp at hgr
  · -- the move
    have hn : (a.size src).toNat = (A.size src).toNat := by rw [c2]
    have hfit : litPos src 0 + (a.size src).toNat ≤ a.words.size := by
      rw [hn, h.wsize]; unfold litPos base; omega
    have hdle := h.le
    obtain ⟨R1, R2, R3, R4, R5, R6⟩ := denseMove_reads a src dst hdle hfit
    generalize hM : denseMove a src dst = M at R1 R2 R3 R4 R5 R6
    have hC : DCorr A M src dst := by
      refine ⟨by rw [R3, c0], by rw [R4, c1], by rw [R5, c2], ?_⟩
      rw [c3]; unfold litsL; rw [R5]
      apply List.map_congr_left
      intro i hi; simp at hi; exact R6 i hi
    obtain ⟨-, hred, hsh⟩ := hC.flags
    have hext : M.ext dst = (A.size src).toNat := hC.ext
    have hwm := wardsOfClause_mono hse
    have hnd : (M.nextClause dst).toNat = dst.toNat + wardsOfClause (M.ext dst) :=
      nextClause_toNat' M dst (by rw [hext]; omega)
    have hold : EqOn a M 0 (4 * dst.toNat) := fun j _ hj => (R2 j (Or.inl hj)).symm
    have hold' : ∀ p ∈ P, p.2.toNat < dst.toNat ∧ M.redundant p.2 = a.redundant p.2 := by
      intro p hp'
      obtain ⟨-, -, k3⟩ := h.corr p hp'
      have hb2 := (h.newL.mem_bounds p.2 (List.mem_map_of_mem hp')).2.1
      refine ⟨by have := wardsOfClause_pos (a.ext p.2); omega, ?_⟩
      have hc := k3.congr (b := M) (hold.mono (by omega) (by rw [k3.ext] at hb2; omega))
      rw [hc.flags.2.1, k3.flags.2.1]
    refine ⟨hsplit, by rw [hnc]; exact hrest, by rw [R1]; exact h.wsize, fun j h1 h2 => ?_, ?_, ?_,
      fun p hp => ?_, fun r hr hgr => ?_, fun p hp hpr => ?_, fun f hf => ?_, fun p hp hpr => ?_⟩
    · rw [R2 j (Or.inr (by rw [hn]; unfold litPos base; rw [hnc] at h1; omega))]
      exact h.eq j (by rw [hnc] at h1; omega) h2
    · rw [List.map_append]
      refine LayoutTo.append (m := dst) (LayoutTo.congr h.newL (hold.mono (by omega) (Nat.le_refl _))) ?_
      refine ⟨rfl, by rw [hnd]; have := wardsOfClause_pos (M.ext dst); omega, termOK_of_not_shrunken M dst hsh,
        hnd, ?_⟩
      show _ = _; rfl
    · rw [hnd, hnc, hext]; omega
    · rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨k1, k2, k3⟩ := h.corr p hp
        refine ⟨List.mem_append_left _ k1, k2, k3.congr (hold.mono (by omega) ?_)⟩
        have hb2 := (h.newL.mem_bounds p.2 (List.mem_map_of_mem hp)).2.1
        rw [k3.ext] at hb2; omega
      · simp at hp; subst hp; exact ⟨by simp, by rw [← hg]; exact hgf, hC⟩
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨p, hp, e⟩ := h.done r hr hgr; exact ⟨p, List.mem_append_left _ hp, e⟩
      · simp at hr; subst hr; exact ⟨(r, dst), by simp, rfl⟩
    · have hdlt : dst.toNat < (M.nextClause dst).toNat := by
        rw [hnd]; have := wardsOfClause_pos (M.ext dst); omega
      rcases List.mem_append.mp hp with hp' | hp'
      · obtain ⟨k1, k2, k3⟩ := h.corr p hp'
        have hb2 := (h.newL.mem_bounds p.2 (List.mem_map_of_mem hp')).2.1
        have hpd : p.2.toNat < dst.toNat := by have := wardsOfClause_pos (a.ext p.2); omega
        have e : M.redundant p.2 = a.redundant p.2 := by
          have hc := k3.congr (b := M) (hold.mono (by omega) (by rw [k3.ext] at hb2; omega))
          rw [hc.flags.2.1, k3.flags.2.1]
        rw [e] at hpr
        obtain ⟨l, hl, hl1, hl2⟩ := h.lastI p hp' hpr
        cases hrd : M.redundant dst
        · exact ⟨dst, by simp, by omega, hdlt⟩
        · exact ⟨l, by simpa using hl, hl1, by omega⟩
      · simp at hp'; subst hp'
        have hpr' : M.redundant dst = false := hpr
        rw [hpr']
        exact ⟨dst, by simp, Nat.le_refl _, hdlt⟩
    · -- the first redundant clause is a moved clause
      cases hrd : M.redundant dst
      · rw [hrd] at hf; simp only [Bool.not_false, ite_true] at hf
        obtain ⟨p, hp, e⟩ := h.firstM f hf
        exact ⟨p, List.mem_append_left _ hp, e⟩
      · rw [hrd] at hf; simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hf
        cases hfi : first with
        | none => rw [hfi] at hf; simp at hf; exact ⟨(src, dst), by simp, hf⟩
        | some g =>
          rw [hfi] at hf; simp at hf
          obtain ⟨p, hp, e⟩ := h.firstM g hfi
          exact ⟨p, List.mem_append_left _ hp, e.trans hf⟩
    · -- it precedes the moved redundant clauses
      rcases List.mem_append.mp hp with hp' | hp'
      · obtain ⟨-, e⟩ := hold' p hp'
        rw [e] at hpr
        obtain ⟨f, hf, hfl⟩ := h.firstR p hp' hpr
        refine ⟨f, ?_, hfl⟩
        rw [hf]; cases M.redundant dst <;> simp
      · simp at hp'; subst hp'
        have hpr' : M.redundant dst = true := hpr
        rw [hpr']; simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        cases hfi : first with
        | none => exact ⟨dst, by simp, Nat.le_refl _⟩
        | some g =>
          obtain ⟨q, hq, e⟩ := h.firstM g hfi
          refine ⟨g, by simp, ?_⟩
          rw [← e]; exact Nat.le_of_lt (hold' q hq).1

theorem dsl_spec {A : Arena} (hA : A.Layout) : ∀ (R : List Ref) (a : Arena) (src dst : Ref) (first last : Option Ref)
    (D : List Ref) (P : List (Ref × Ref)), DSI A a src dst first last D R P →
    ∃ src' P', DSI A (Solver.denseSweepLoop (UInt32.ofNat A.sizeWards) a src dst first last).1 src'
      (Solver.denseSweepLoop (UInt32.ofNat A.sizeWards) a src dst first last).2.1
      (Solver.denseSweepLoop (UInt32.ofNat A.sizeWards) a src dst first last).2.2.1
      (Solver.denseSweepLoop (UInt32.ofNat A.sizeWards) a src dst first last).2.2.2
      (A.chain 0 A.sizeWards) [] P' := by
  have hb := hA.bound
  have hE : (UInt32.ofNat A.sizeWards).toNat = A.sizeWards := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  intro R
  induction R with
  | nil =>
    intro a src dst first last D P h
    have hs : src.toNat = A.sizeWards := h.rest
    have hD : D = A.chain 0 A.sizeWards := by have := h.split; simpa using this
    rw [Solver.denseSweepLoop, dite_eq_right (by rw [UInt32.lt_iff_toNat_lt, hE]; omega)]
    rw [hD] at h
    exact ⟨src, P, h⟩
  | cons x R ih =>
    intro a src dst first last D P h
    have hx : x = src := h.rest.1
    subst hx
    obtain ⟨hlt, hn, hG, hMv⟩ := dsl_step hA h
    have h1 : x < UInt32.ofNat A.sizeWards := by rw [UInt32.lt_iff_toNat_lt, hE]; omega
    cases hg : a.garbage x
    · rw [dsl_move _ _ _ _ _ _ h1 hn hg]
      exact ih _ _ _ _ _ _ _ (hMv hg)
    · rw [dsl_garbage _ _ _ _ _ _ h1 hn hg]
      exact ih _ _ _ _ _ _ _ (hG hg)

theorem dsi_init {A : Arena} (hA : A.Layout) : DSI A A 0 0 none none [] (A.chain 0 A.sizeWards) [] := by
  refine ⟨rfl, layoutFrom_iff.mp hA.chain, rfl, fun _ _ _ => rfl, rfl, Nat.le_refl _, fun p hp => by simp at hp,
    fun r hr => by simp at hr, fun p hp => by simp at hp, fun f hf => by simp at hf, fun p hp => by simp at hp⟩

/-- The arena after `dense_sweep_garbage_clauses`. -/
structure DenseOut (A F : Arena) (first last : Option Ref) (P : List (Ref × Ref)) : Prop where
  lay : F.Layout
  chain : F.chain 0 F.sizeWards = P.map Prod.snd
  corr : ∀ p ∈ P, p.1 ∈ A.chain 0 A.sizeWards ∧ A.garbage p.1 = false ∧ DCorr A F p.1 p.2
  done : ∀ r ∈ A.chain 0 A.sizeWards, A.garbage r = false → ∃ p ∈ P, p.1 = r
  lastI : ∀ p ∈ P, F.redundant p.2 = false → ∃ l, last = some l ∧ p.2.toNat ≤ l.toNat ∧ l.toNat < F.sizeWards
  firstM : ∀ f, first = some f → f ∈ F.chain 0 F.sizeWards
  firstR : ∀ p ∈ P, F.redundant p.2 = true → ∃ f, first = some f ∧ f.toNat ≤ p.2.toNat

theorem dense_final {A a : Arena} (hA : A.Layout) {src dst : Ref} {first last : Option Ref} {P : List (Ref × Ref)}
    (h : DSI A a src dst first last (A.chain 0 A.sizeWards) [] P) :
    DenseOut A { words := a.words.shrink (4 * dst.toNat) } first last P := by
  have hs : src.toNat = A.sizeWards := h.rest
  have hb := hA.bound
  have hm4 := hA.mult4
  have hle := h.le
  generalize hF : ({ words := a.words.shrink (4 * dst.toNat) } : Arena) = F
  have hFs : F.words.size = 4 * dst.toNat := by
    rw [← hF]; simp only [U32Vec.size_shrink]; rw [h.wsize]; omega
  have hFw : F.sizeWards = dst.toNat := by unfold sizeWards; rw [hFs]; omega
  have hEq : EqOn a F 0 (4 * dst.toNat) := by
    intro j _ hj; rw [← hF]; show _ = (a.words.shrink _).get! j; rw [U32Vec.get!_shrink, ite_eq_left hj]
  have hL : LayoutTo F 0 F.sizeWards (P.map Prod.snd) := by
    rw [hFw]; exact LayoutTo.congr h.newL hEq
  have hcorr : ∀ p ∈ P, DCorr A F p.1 p.2 := by
    intro p hp
    obtain ⟨-, -, k3⟩ := h.corr p hp
    have hb2 := (h.newL.mem_bounds p.2 (List.mem_map_of_mem hp)).2.1
    rw [k3.ext] at hb2
    exact k3.congr (hEq.mono (by omega) (by omega))
  have hch : F.chain 0 F.sizeWards = P.map Prod.snd :=
    LayoutTo.chain_eq hL _ (by have := hL.length_le; simp at this ⊢; omega)
  refine ⟨⟨by rw [hch]; exact layoutFrom_iff.mpr hL, by rw [hFs, hFw], by rw [hFw]; omega⟩, hch, fun p hp => ?_,
    h.done, fun p hp hr => ?_, fun f hf => ?_, fun p hp hr => ?_⟩
  · obtain ⟨k1, k2, k3⟩ := h.corr p hp; exact ⟨k1, k2, hcorr p hp⟩
  · obtain ⟨-, -, k3⟩ := h.corr p hp
    have e : F.redundant p.2 = a.redundant p.2 := by rw [(hcorr p hp).flags.2.1, k3.flags.2.1]
    rw [e] at hr
    rw [hFw]; exact h.lastI p hp hr
  · obtain ⟨p, hp, e⟩ := h.firstM f hf
    rw [hch, ← e]; exact List.mem_map_of_mem hp
  · obtain ⟨-, -, k3⟩ := h.corr p hp
    have e : F.redundant p.2 = a.redundant p.2 := by rw [(hcorr p hp).flags.2.1, k3.flags.2.1]
    rw [e] at hr
    exact h.firstR p hp hr

/-- The result of the sweep loop of `kissat_dense_collect`. -/
def dRes (A : Arena) : Arena × Ref × Option Ref × Option Ref :=
  Solver.denseSweepLoop (UInt32.ofNat A.sizeWards) A 0 0 none none

/-- The compacted arena. -/
def dArena (r : Arena × Ref × Option Ref × Option Ref) : Arena := { words := r.1.words.shrink (4 * r.2.1.toNat) }

theorem denseSweep_spec {A : Arena} (hA : A.Layout) :
    ∃ P, DenseOut A (dArena (dRes A)) (dRes A).2.2.1 (dRes A).2.2.2 P ∧
      (dRes A).2.1.toNat = (dArena (dRes A)).sizeWards := by
  have hI := dsi_init hA
  have hlen : (A.chain 0 A.sizeWards).length ≤ A.sizeWards := by
    have := (layoutFrom_iff.mp hA.chain).length_le; simp at this; omega
  obtain ⟨src', P', h⟩ := dsl_spec hA _ A 0 0 none none [] [] hI
  change DSI A (dRes A).1 src' (dRes A).2.1 (dRes A).2.2.1 (dRes A).2.2.2 _ [] P' at h
  refine ⟨P', dense_final hA h, ?_⟩
  have hs : src'.toNat = A.sizeWards := h.rest
  have := h.le; have := hA.mult4; have := h.wsize
  have e : (dArena (dRes A)).words.size = min (4 * (dRes A).2.1.toNat) (dRes A).1.words.size := by
    unfold dArena; simp only [U32Vec.size_shrink]
  unfold sizeWards at *; rw [e]; omega

end Arena
end LeanKissat

namespace LeanKissat
namespace Arena

theorem DenseOut.fwd {A F : Arena} {first last : Option Ref} {P : List (Ref × Ref)} (h : DenseOut A F first last P) {n : Ref}
    (hn : n ∈ F.chain 0 F.sizeWards) : ∃ r, r ∈ A.chain 0 A.sizeWards ∧ A.garbage r = false ∧
      F.garbage n = false ∧ F.redundant n = A.redundant r ∧ F.size n = A.size r ∧ F.litsL n = A.litsL r ∧
      F.reason n = A.reason r := by
  rw [h.chain] at hn
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
  obtain ⟨k1, k2, k3⟩ := h.corr p hp
  obtain ⟨f1, f2, -⟩ := k3.flags
  exact ⟨p.1, k1, k2, by rw [f1, k2], f2, k3.size, k3.lits, k3.reason⟩

theorem DenseOut.bwd {A F : Arena} {first last : Option Ref} {P : List (Ref × Ref)} (h : DenseOut A F first last P) {r : Ref}
    (hr : r ∈ A.chain 0 A.sizeWards) (hg : A.garbage r = false) : ∃ n, n ∈ F.chain 0 F.sizeWards ∧
      F.garbage n = false ∧ F.redundant n = A.redundant r ∧ F.size n = A.size r ∧ F.litsL n = A.litsL r := by
  obtain ⟨p, hp, rfl⟩ := h.done r hr hg
  obtain ⟨-, k2, k3⟩ := h.corr p hp
  obtain ⟨f1, f2, -⟩ := k3.flags
  exact ⟨p.2, by rw [h.chain]; exact List.mem_map_of_mem hp, by rw [f1, k2], f2, k3.size, k3.lits⟩

theorem DenseOut.lastOK {A F : Arena} {first last : Option Ref} {P : List (Ref × Ref)} (h : DenseOut A F first last P) {n : Ref}
    (hn : n ∈ F.chain 0 F.sizeWards) (hr : F.redundant n = false) :
    ∃ l, last = some l ∧ n.toNat ≤ l.toNat ∧ l.toNat < F.sizeWards := by
  rw [h.chain] at hn
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
  exact h.lastI p hp hr

theorem DenseOut.firstOK {A F : Arena} {first last : Option Ref} {P : List (Ref × Ref)} (h : DenseOut A F first last P)
    {n : Ref} (hn : n ∈ F.chain 0 F.sizeWards) (hr : F.redundant n = true) :
    ∃ f, first = some f ∧ f.toNat ≤ n.toNat ∧ f ∈ F.chain 0 F.sizeWards := by
  rw [h.chain] at hn
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
  obtain ⟨f, hf, hle⟩ := h.firstR p hp hr
  exact ⟨f, hf, hle, h.firstM f hf⟩

end Arena

namespace Solver

section Collect
variable {Φ : (Nat → Bool) → Prop}

/-- `update_last_irredundant` with the end of the arena `d`. -/
def dcLI (d : Ref) : Option Ref → Ref
  | none => INVALID_REF
  | some r => if d ≤ r then INVALID_REF else r

/-- `update_first_reducible` with the end of the arena `d`. -/
def dcFR (d : Ref) : Option Ref → Ref
  | none => INVALID_REF
  | some r => if r ≥ d then INVALID_REF else r

theorem denseCollect_eq (s : Solver) : s.denseCollect = { s with
    arena := Arena.dArena (Arena.dRes s.arena),
    firstReducible := dcFR (Arena.dRes s.arena).2.1 (Arena.dRes s.arena).2.2.1,
    lastIrredundant := dcLI (Arena.dRes s.arena).2.1 (Arena.dRes s.arena).2.2.2,
    lastLearned := #[INVALID_REF, INVALID_REF, INVALID_REF, INVALID_REF] } := by
  unfold denseCollect Arena.dArena Arena.dRes
  dsimp only
  generalize denseSweepLoop (UInt32.ofNat s.arena.sizeWards) s.arena 0 0 none none = r
  obtain ⟨a, d, f, l⟩ := r
  dsimp only
  unfold updateFirstReducibleEnd updateLastIrredundantEnd resetLastLearned dcFR dcLI
  cases f <;> cases l <;> dsimp only <;> (try split) <;> (try split) <;> rfl

theorem SearchInv.setFRL {s : Solver} (hs : SearchInv Φ s) (a b : Ref) (L : Array Ref)
    (hL : LLOK { s with firstReducible := a, lastIrredundant := b, lastLearned := L })
    (hx : XInv { s with firstReducible := a, lastIrredundant := b, lastLearned := L }) :
    SearchInv Φ { s with firstReducible := a, lastIrredundant := b, lastLearned := L } := by
  have hsame : Same { s with firstReducible := a, lastIrredundant := b, lastLearned := L } s :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨hsame.sinv hs.inv, fun c hc => hs.invS c hc, fun i b hb => hs.clean i b hb, hs.clauseEmpty,
    hs.incons, hs.watching, hs.imp.congr rfl rfl rfl rfl, hs.marks, hL,
    hs.act.of_dec rfl rfl rfl (fun _ => Iff.rfl) (DecStep.of_eq rfl rfl rfl) rfl rfl, hx, hs.levelsEmpty, hs.shrinkEmpty, hs.anaEmpty, hs.cap⟩

/-- `SearchInv.of_arena` with the last learned clauses given directly. -/
theorem SearchInv.of_arena' {Y : Solver} (hY : SearchInv Φ Y) (hl0 : Y.level = 0)
    (hnoL : ∀ l b r, WEntry.large b r ∉ Y.entries l) (A : Arena) (hlay : A.Layout)
    (hnl : ∀ r, ¬ ({ Y with arena := A } : Solver).LiveRef r)
    (hll : LLOK ({ Y with arena := A } : Solver))
    (hfr : Y.firstReducible = INVALID_REF ∨ Y.firstReducible ∈ ({ Y with arena := A } : Solver).refsL) :
    SearchInv Φ { Y with arena := A } := by
  have hW := hY.inv.ws
  refine searchInv_bin' hY hl0 rfl hlay hnl hll (fun l => hW.words l) (fun l b r hm => absurd hm (hnoL l b r))
    (fun a b hab => hW.bin a b hab) (Nat.le_refl _) (fun a b => hW.binCnt a b)
    (fun a b hab => hY.inv.db [a, b] (Or.inr ⟨a, b, hab, rfl⟩))
    (fun a b hab => ?_) (fun a b hab => hY.invS [a, b] (Or.inr ⟨a, b, hab, rfl⟩)) (fun l hl => hW.high l hl)
    hfr (fun a b hab => hY.x.btaut a b hab)
  have hd := hY.act.db [a, b] (Or.inr ⟨a, b, hab, rfl⟩)
  obtain ⟨-, k2, k3, -⟩ := hW.bin a b hab
  exact ⟨hd a (by simp) k2, hd b (by simp) k3⟩

theorem lit_of_clauseL {s t : Solver} {r n : Ref} (hs : t.arena.size n = s.arena.size r)
    (hc : t.clauseL n = s.clauseL r) {i : Nat} (hi : i < (s.arena.size r).toNat) :
    t.arena.lit n i = s.arena.lit r i := by
  have h1 : (t.clauseL n)[i]? = some (t.arena.lit n i) := by
    unfold clauseL; rw [hs]; simp [hi]
  have h2 : (s.clauseL r)[i]? = some (s.arena.lit r i) := by
    unfold clauseL; simp [hi]
  rw [hc, h2] at h1
  exact (Option.some.inj h1).symm

theorem llok_of_invalid {s : Solver} (h : s.lastLearned = #[INVALID_REF, INVALID_REF, INVALID_REF, INVALID_REF]) :
    LLOK s := by
  intro i hi hne
  exfalso; apply hne
  rw [h] at hi ⊢
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-- `kissat_dense_collect` keeps the invariant of dense mode (all watches binary): the compacted arena
  holds the same live clauses. -/
theorem DI.denseCollect {S : Solver → Prop} {P : Nat} {t : Solver} (h : DI Φ S P false t)
    (hB : ∀ (l : Lit), ∀ w ∈ (t.watchesOf l).data.toList, watchIsBinary w = true) :
    DI Φ S P false t.denseCollect ∧ TRel (bv t) (bv t.denseCollect) ∧
    ∃ A fr li, t.denseCollect = { t with
      arena := A, firstReducible := fr, lastIrredundant := li,
      lastLearned := #[INVALID_REF, INVALID_REF, INVALID_REF, INVALID_REF] } := by
  obtain ⟨Pp, hO, hsw⟩ := Arena.denseSweep_spec h.lay
  rw [denseCollect_eq]
  generalize Arena.dRes t.arena = R at hO hsw
  generalize Arena.dArena R = F at hO hsw
  generalize hfrd : dcFR R.2.1 R.2.2.1 = fr
  generalize hli : dcLI R.2.1 R.2.2.2 = li
  let T : Solver := { t with
    arena := F, firstReducible := fr, lastIrredundant := li,
    lastLearned := #[INVALID_REF, INVALID_REF, INVALID_REF, INVALID_REF] }
  change DI Φ S P false T ∧ TRel (bv t) (bv T) ∧ ∃ A fr li, T = { t with
    arena := A, firstReducible := fr, lastIrredundant := li,
    lastLearned := #[INVALID_REF, INVALID_REF, INVALID_REF, INVALID_REF] }
  have eL : ∀ n, T.LiveRef n → ∃ r, t.LiveRef r ∧ T.arena.redundant n = t.arena.redundant r ∧
      T.clauseL n = t.clauseL r ∧ T.arena.size n = t.arena.size r := by
    rintro n ⟨hn, -⟩
    obtain ⟨r, k1, k2, -, k4, k5, k6, -⟩ := hO.fwd hn
    exact ⟨r, ⟨k1, k2⟩, k4, k6, k5⟩
  have eR : ∀ r, t.LiveRef r → ∃ n, T.LiveRef n ∧ T.arena.redundant n = t.arena.redundant r ∧
      T.clauseL n = t.clauseL r ∧ T.arena.size n = t.arena.size r := by
    rintro r ⟨hr, hg⟩
    obtain ⟨n, k1, k2, k3, k4, k5⟩ := hO.bwd hr hg
    exact ⟨n, ⟨k1, k2⟩, k3, k5, k4⟩
  have hTR : TRel (bv t) (bv T) := by
    refine ⟨fun τ hτ => ⟨hτ.neg, fun d hd => ?_, fun y hy => hτ.roots y hy⟩, rfl, rfl, rfl⟩
    rcases hd with ⟨r, hr, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
    · obtain ⟨n, hn, e1, e2, -⟩ := eR r hr
      have := hτ.irr (T.clauseL n) (Or.inl ⟨n, hn, by show T.arena.redundant n = false; rw [e1]; exact hred, rfl⟩)
      rw [e2] at this; exact this
    · exact hτ.irr [a, b] (Or.inr ⟨a, b, hab, rfl⟩)
  -- the first reducible clause is a clause of the new arena
  have hfrb : fr = INVALID_REF ∨ fr ∈ F.chain 0 F.sizeWards := by
    rw [← hfrd]
    cases hf : R.2.2.1 with
    | none => exact Or.inl rfl
    | some f =>
      unfold dcFR; dsimp only
      split
      · exact Or.inl rfl
      · exact Or.inr (hO.firstM f hf)
  -- the shadow: through invalid references, then the new arena, then the new references
  have hY1 : SearchInv Φ { dsh t with
      firstReducible := INVALID_REF, lastIrredundant := INVALID_REF,
      lastLearned := #[INVALID_REF, INVALID_REF, INVALID_REF, INVALID_REF] } :=
    h.shd.setFRL _ _ _ (llok_of_invalid rfl)
      (XInv.of_noLive h.shd.x rfl (gAll_noLive h.lay _ rfl) (Or.inl rfl))
  have hl := (gAll_spec F hO.lay).2.1
  have hY2 := SearchInv.of_arena' hY1 h.level (fun l b r => dsh_noLarge t l b r) (gAll F) hl
      (gAll_noLive hO.lay _ rfl) (llok_of_invalid rfl) (Or.inl rfl)
  have hshd : SearchInv Φ (dsh T) := by
    have := hY2.setFRL fr li #[INVALID_REF, INVALID_REF, INVALID_REF, INVALID_REF] (llok_of_invalid rfl)
      (XInv.of_noLive hY2.x rfl (gAll_noLive hO.lay _ rfl) (by
        rcases hfrb with g | g
        · exact Or.inl g
        · refine Or.inr ?_
          show fr ∈ (gAll F).chain 0 (gAll F).sizeWards
          rw [(gAll_spec F hO.lay).2.2.1]; exact g))
    exact this
  refine ⟨⟨hshd, hO.lay, h.level, h.incons, h.dense, h.p0, h.pconn, fun l _ w hw hb => ?_, h.hiw,
    fun n hn => ?_, fun n hn => ?_, fun n hn hred x hx => ?_, fun n hn x hx => ?_, fun e => absurd e (by simp),
    fun n hn hred => ?_, fun n hn hred => ?_, h.cov.trans hTR, fun n hn hred => ?_, fun n hn hred => ?_,
    fun n hn => ?_, h.btaut, fun n hn => ?_⟩,
    hTR, F, fr, li, rfl⟩
  · rw [hB l w hw] at hb; simp at hb
  · obtain ⟨r, hr, -, e2, e3⟩ := eL n hn
    obtain ⟨l1, l2, l3⟩ := h.live r hr
    exact ⟨by rw [e3]; exact l1, by rw [e2]; exact l2, fun x hx => l3 x (by rw [← e2]; exact hx)⟩
  · obtain ⟨r, hr, -, e2, -⟩ := eL n hn
    rw [e2]; exact h.db r hr
  · obtain ⟨r, hr, e1, e2, -⟩ := eL n hn
    exact h.act r hr (by rw [← e1]; exact hred) x (by rw [← e2]; exact hx)
  · obtain ⟨r, hr, -, e2, -⟩ := eL n hn
    exact h.ract r hr x (by rw [← e2]; exact hx)
  · obtain ⟨r, hr, e1, e2, -⟩ := eL n hn
    have := h.good r hr (by rw [← e1]; exact hred)
    unfold DGood at this ⊢; rw [e2]; exact this
  · obtain ⟨r, hr, e1, e2, e3⟩ := eL n hn
    have l1 := (h.live r hr).1
    have := h.red r hr (by rw [← e1]; exact hred)
    unfold RGood at this ⊢
    rw [e2, lit_of_clauseL e3 e2 (i := 0) (by omega), lit_of_clauseL e3 e2 (i := 1) (by omega)]
    exact this
  · obtain ⟨l, hl, hl1, hl2⟩ := hO.lastOK hn.1 hred
    have hb := hO.lay.bound
    have hli' : li = l := by
      rw [← hli, hl]; unfold dcLI; dsimp only
      rw [ite_eq_right (by rw [UInt32.le_iff_toNat_le]; omega)]
    show (li ≠ INVALID_REF ∧ n ≤ li) ∨ _
    rw [hli']
    refine Or.inl ⟨fun e => ?_, UInt32.le_iff_toNat_le.mpr hl1⟩
    have : l.toNat = 4294967295 := by rw [e]; rfl
    omega
  · -- the first reducible clause precedes the redundant clauses
    obtain ⟨f, hf, hf1, hf2⟩ := hO.firstOK hn.1 hred
    have hb := hO.lay.bound
    have hfl : f.toNat < F.sizeWards := ref_lt_sizeWards hO.lay hf2
    have hfr' : fr = f := by
      rw [← hfrd, hf]; unfold dcFR; dsimp only
      rw [ite_eq_right (by rw [ge_iff_le, UInt32.le_iff_toNat_le]; omega)]
    show fr ≠ INVALID_REF ∧ fr ≤ n
    rw [hfr']
    refine ⟨fun e => ?_, UInt32.le_iff_toNat_le.mpr hf1⟩
    have : f.toNat = 4294967295 := by rw [e]; rfl
    omega
  · obtain ⟨r, hr, -, e2, -⟩ := eL n hn
    rw [e2]; exact h.taut r hr
  · obtain ⟨r, k1, k2, -, -, -, -, k7⟩ := hO.fwd hn.1
    show F.reason n = false
    rw [k7]; exact h.rclr r ⟨k1, k2⟩

/-- `schedule_variables` only changes the schedule. -/
theorem scheduleVariables_sched (s : Solver) : SchedOnly s.scheduleVariables s := by
  unfold scheduleVariables
  have h0 : SchedOnly { s with schedule := s.schedule.resize s.vars.toNat } s := ⟨_, rfl⟩
  refine (foldl_sched _ (fun t i => ?_) _ _).trans h0
  dsimp only
  split
  · exact SchedOnly.refl _
  split
  · exact SchedOnly.refl _
  · exact updateAfterRemovingVariable_sched _ _

/-- At level 0 the propagation position can be moved back. -/
theorem SInv.lowerProp {s : Solver} (hs : SInv Φ s) (hl0 : s.level = 0) {i : Nat} (h2 : i ≤ s.trailL.length) :
    SInv Φ { s with propagate := i } := by
  have hL := hs.levelOK
  refine Same'.sinv (t := { s with propagate := i }) (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hs
    ⟨hL.trueLe, hL.pushLe, hL.sorted, hL.len, fun f hf => ?_, h2, hL.strict, hL.framesLt, hL.frames0, hL.fsz,
      hL.dec, hL.usz, hL.uin, TPos.congr (s := s) rfl hL.tpos⟩
  have hlen := hL.len
  rw [hl0] at hlen
  have : s.framesL = [] := List.eq_nil_of_length_eq_zero hlen
  exact absurd hf (by show f ∉ s.framesL; rw [this]; simp)

end Collect

end Solver
end LeanKissat
