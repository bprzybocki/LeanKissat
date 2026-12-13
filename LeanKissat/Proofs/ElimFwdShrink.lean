import LeanKissat.Proofs.ElimFwdDI

/-!
# Forward subsumption: shrinking the strengthened clause in place

`fwdShrinkLoop` moves the kept literals (not the removed one, not false) to the front of the clause;
then the clause is marked shrunken with a terminator and its size is set (`fwdShrink_arena`).
-/

namespace LeanKissat
namespace Solver

section Shrink
variable {Φ : (Nat → Bool) → Prop}

/-- The literals of the first `i` literals of `c` kept by the strengthening. -/
def KFw (s : Solver) (c : Ref) (remove : Lit) (i : Nat) : List Lit :=
  ((s.clauseL c).take i).filter (fun y => y != remove && !vNeg (s.value y))

theorem KFw_succ (s : Solver) (c : Ref) (remove : Lit) {i : Nat} (hi : i < (s.arena.size c).toNat) :
    s.KFw c remove (i + 1) = s.KFw c remove i ++
      [s.arena.lit c i].filter (fun y => y != remove && !vNeg (s.value y)) := by
  unfold KFw
  have hi' : i < (s.clauseL c).length := by rw [clauseL_length]; exact hi
  rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.filter_append, clauseL_getElem]

theorem KFw_length_le (s : Solver) (c : Ref) (remove : Lit) (i : Nat) : (s.KFw c remove i).length ≤ i := by
  unfold KFw
  exact Nat.le_trans (List.length_filter_le _ _) (List.length_take_le _ _)

theorem markAddedLiteral_shape' (s : Solver) (lit : Lit) :
    s.markAddedLiteral lit = { s with flags := (s.markAddedLiteral lit).flags, stats := (s.markAddedLiteral lit).stats } := by
  unfold markAddedLiteral
  generalize markAddedFlags s.flags s.stats lit = p
  obtain ⟨f, st⟩ := p
  rfl

/-- The invariant of `fwdShrinkLoop` from `s0`. -/
structure FSLI (s0 : Solver) (c : Ref) (remove : Lit) (i newSize : Nat) (s : Solver) : Prop where
  shape : ∃ A F st, s = { s0 with arena := A, flags := F, stats := st } ∧ actF F = actF s0.flags ∧
    fxS F = fxS s0.flags
  len : newSize = (s0.KFw c remove i).length
  wsize : s.arena.words.size = s0.arena.words.size
  out : ∀ j, (∀ k, k < newSize → j ≠ Arena.litPos c k) → s.arena.words.get! j = s0.arena.words.get! j
  kept : ∀ k (hk : k < newSize), s.arena.lit c k = (s0.KFw c remove i)[k]'(by omega)

theorem FSLI.asg {s0 : Solver} {c : Ref} {remove : Lit} {i n : Nat} {s : Solver} (h : FSLI s0 c remove i n s) :
    s.asg = s0.asg := by
  obtain ⟨A, F, st, rfl, -⟩ := h.shape; rfl

theorem FSLI.lit {s0 : Solver} {c : Ref} {remove : Lit} {i n : Nat} {s : Solver} (h : FSLI s0 c remove i n s)
    (hni : n ≤ i) : s.arena.lit c i = s0.arena.lit c i := by
  unfold Arena.lit
  exact h.out _ (fun k hk e => by unfold Arena.litPos Arena.base at e; omega)

theorem fwdShrinkLoop_spec (s0 : Solver) (c : Ref) (remove : Lit) (n : Nat) (hn : n = (s0.arena.size c).toNat)
    (hfit : Arena.litPos c 0 + n ≤ s0.arena.words.size) :
    ∀ (i newSize : Nat) (s : Solver), i ≤ n → FSLI s0 c remove i newSize s →
      FSLI s0 c remove n (fwdShrinkLoop c remove n i newSize s).1 (fwdShrinkLoop c remove n i newSize s).2 := by
  intro i newSize s
  fun_induction fwdShrinkLoop c remove n i newSize s with
  | case1 i newSize s hi lit he ih =>
    intro hle hI
    have hl : lit = s0.arena.lit c i := hI.lit (by have := KFw_length_le s0 c remove i; rw [hI.len]; exact this)
    have hK : s0.KFw c remove (i + 1) = s0.KFw c remove i := by
      rw [KFw_succ s0 c remove (by omega)]
      have : (s0.arena.lit c i != remove) = false := by rw [← hl]; simpa using he
      simp [this]
    exact ih (by omega) ⟨hI.shape, by rw [hK]; exact hI.len, hI.wsize, hI.out, fun k hk => by
      rw [hI.kept k hk]; simp only [hK]⟩
  | case2 i newSize s hi lit he hv ih =>
    intro hle hI
    have hl : lit = s0.arena.lit c i := hI.lit (by have := KFw_length_le s0 c remove i; rw [hI.len]; exact this)
    have hK : s0.KFw c remove (i + 1) = s0.KFw c remove i := by
      rw [KFw_succ s0 c remove (by omega)]
      have : vNeg (s0.value (s0.arena.lit c i)) = true := by
        rw [← hl]; unfold value at hv ⊢; rw [← hI.asg]; exact hv
      simp [this]
    exact ih (by omega) ⟨hI.shape, by rw [hK]; exact hI.len, hI.wsize, hI.out, fun k hk => by
      rw [hI.kept k hk]; simp only [hK]⟩
  | case3 i newSize s hi lit he hv s1 ih =>
    intro hle hI
    have hni : newSize ≤ i := by have := KFw_length_le s0 c remove i; rw [hI.len]; exact this
    have hl : lit = s0.arena.lit c i := hI.lit hni
    have hK : s0.KFw c remove (i + 1) = s0.KFw c remove i ++ [lit] := by
      rw [KFw_succ s0 c remove (by omega)]
      have h1 : (s0.arena.lit c i != remove) = true := by rw [← hl]; simpa using he
      have h2 : vNeg (s0.value (s0.arena.lit c i)) = false := by
        rw [← hl]; unfold value at hv ⊢; rw [← hI.asg]; simpa using hv
      simp [h1, h2, hl]
    have hpos : Arena.litPos c newSize < s.arena.words.size := by
      rw [hI.wsize]; unfold Arena.litPos Arena.base at *; omega
    obtain ⟨A, F, st, hs, hf1, hf2⟩ := hI.shape
    apply ih (by omega)
    have hs1 : s1 = ({ s with arena := s.arena.setLit c newSize lit } : Solver) := rfl
    have hfa := actF_markAddedLiterals [lit] s1
    have hfx := fxS_markAddedLiterals [lit] s1
    simp only [List.foldl_cons, List.foldl_nil] at hfa hfx
    have ha1 : (s1.markAddedLiteral lit).arena = s.arena.setLit c newSize lit := by rw [markAddedLiteral_arena, hs1]
    refine ⟨⟨s.arena.setLit c newSize lit, (s1.markAddedLiteral lit).flags, (s1.markAddedLiteral lit).stats, ?_, ?_, ?_⟩,
      by rw [hK, List.length_append, ← hI.len]; rfl,
      by rw [ha1]; simp [Arena.setLit, hI.wsize], fun j hj => ?_, fun k hk => ?_⟩
    · rw [markAddedLiteral_shape', hs1, hs]
    · rw [hfa, hs1, hs, hf1]
    · rw [hfx, hs1, hs, hf2]
    · rw [ha1]; unfold Arena.setLit
      rw [U32Vec.get!_set!_ne _ _ _ _ (fun e => hj newSize (by omega) e.symm)]
      exact hI.out j (fun k hk => hj k (by omega))
    · rw [ha1, Arena.lit_setLit _ _ _ _ _ hpos]
      simp only [hK]
      by_cases e : k = newSize
      · subst e; rw [ite_eq_left rfl, List.getElem_append_right (by rw [← hI.len]; exact Nat.le_refl _)]; simp [← hI.len]
      · rw [ite_eq_right e, List.getElem_append_left (by rw [← hI.len]; omega)]
        exact hI.kept k (by omega)
  | case4 i newSize s hi =>
    intro hle hI
    have : i = n := by omega
    subst this; exact hI

/-! ### The header of the shrunken clause -/

/-- The header writes after `fwdShrinkLoop` (`size` the old size, `newSize` the new one). -/
def fwdHdr (A : Arena) (c : Ref) (size newSize : Nat) : Arena :=
  ((((if !A.shrunken c then (A.setShrunken c true).setLit c (size - 1) INVALID_LIT else A).setSize c
    (UInt32.ofNat newSize)).setSearched c 2).setSubsume c true)

/-- The words between the size and the terminator of a shrunken clause are not terminators. -/
theorem Arena.tail_valid (a : Arena) (x : Ref) (hsh : a.shrunken x = true) :
    ∀ k, (a.size x).toNat ≤ k → k + 1 < a.ext x → a.lit x k ≠ INVALID_LIT := by
  intro k h1 h2
  have he : a.ext x = Arena.actualWards.go a (Arena.litPos x 0 + (a.size x).toNat)
      (a.words.size - (Arena.litPos x 0 + (a.size x).toNat)) - Arena.litPos x 0 := by
    unfold Arena.ext; rw [hsh]; rfl
  have hge := Arena.go_ge a (a.words.size - (Arena.litPos x 0 + (a.size x).toNat)) (Arena.litPos x 0 + (a.size x).toNat)
  have := (Arena.go_spec a (a.words.size - (Arena.litPos x 0 + (a.size x).toNat))
    (Arena.litPos x 0 + (a.size x).toNat)).1 (Arena.litPos x k) (by unfold Arena.litPos; omega)
    (by unfold Arena.litPos at *; omega)
  exact this

theorem gr_setSubsume (w : UInt32) : (w ||| ClauseHeader.subsumeBit) &&& Arena.grMask = w &&& Arena.grMask := by
  simp only [Arena.grMask, ClauseHeader.subsumeBit, ClauseHeader.garbageBit, ClauseHeader.redundantBit,
    ClauseHeader.reasonBit]; bv_k

theorem shrunken_setSubsume (w : UInt32) :
    ((w ||| ClauseHeader.subsumeBit) &&& ClauseHeader.shrunkenBit != 0) = (w &&& ClauseHeader.shrunkenBit != 0) := by
  have : (w ||| ClauseHeader.subsumeBit) &&& ClauseHeader.shrunkenBit = w &&& ClauseHeader.shrunkenBit := by
    simp only [ClauseHeader.subsumeBit, ClauseHeader.shrunkenBit]; bv_k
  rw [this]

theorem hdr1_size (A : Arena) (c : Ref) (m : Nat) :
    ((A.setShrunken c true).setLit c m INVALID_LIT).words.size = A.words.size := by
  unfold Arena.setLit Arena.setShrunken Arena.setFlag Arena.setWord0
  simp only [U32Vec.size_set!]

theorem hdr1_get (A : Arena) (c : Ref) (m j : Nat) (h1 : j ≠ Arena.base c) (h2 : j ≠ Arena.litPos c m) :
    ((A.setShrunken c true).setLit c m INVALID_LIT).words.get! j = A.words.get! j := by
  unfold Arena.setLit Arena.setShrunken Arena.setFlag Arena.setWord0
  simp only
  rw [U32Vec.get!_set!_ne _ _ _ _ (Ne.symm h2), U32Vec.get!_set!_ne _ _ _ _ (Ne.symm h1)]

theorem hdr1_lit (A : Arena) (c : Ref) (m k : Nat) (hm : Arena.litPos c m < A.words.size) :
    ((A.setShrunken c true).setLit c m INVALID_LIT).lit c k = if k = m then INVALID_LIT else A.lit c k := by
  have hs : (A.setShrunken c true).words.size = A.words.size := by
    unfold Arena.setShrunken Arena.setFlag Arena.setWord0; simp only [U32Vec.size_set!]
  rw [Arena.lit_setLit _ _ _ _ _ (by rw [hs]; exact hm)]
  split
  · rfl
  · unfold Arena.setShrunken Arena.setFlag; rw [Arena.lit_setWord0]

theorem hdr1_word0 (A : Arena) (c : Ref) (m : Nat) (hb : Arena.base c < A.words.size) :
    ((A.setShrunken c true).setLit c m INVALID_LIT).word0 c = A.word0 c ||| ClauseHeader.shrunkenBit := by
  rw [Arena.word0_setLit]
  unfold Arena.setShrunken Arena.setFlag
  rw [Arena.word0_setWord0 _ _ _ hb]; rfl

theorem hdr1_sz (A : Arena) (c : Ref) (m : Nat) :
    ((A.setShrunken c true).setLit c m INVALID_LIT).size c = A.size c := by
  rw [Arena.size_setLit]
  unfold Arena.setShrunken Arena.setFlag
  rw [Arena.size_setWord0]

/-- The last header writes. -/
def hdr2 (a1 : Arena) (c : Ref) (v : Nat) : Arena := ((a1.setSize c (UInt32.ofNat v)).setSearched c 2).setSubsume c true

theorem hdr2_size (a1 : Arena) (c : Ref) (v : Nat) : (hdr2 a1 c v).words.size = a1.words.size := by
  unfold hdr2 Arena.setSubsume Arena.setFlag Arena.setWord0 Arena.setSearched Arena.setSize
  simp only [U32Vec.size_set!]

theorem hdr2_get (a1 : Arena) (c : Ref) (v j : Nat) (h0 : j ≠ Arena.base c) (h1 : j ≠ Arena.base c + 1)
    (h2 : j ≠ Arena.base c + 2) : (hdr2 a1 c v).words.get! j = a1.words.get! j := by
  unfold hdr2 Arena.setSubsume Arena.setFlag Arena.setWord0 Arena.setSearched Arena.setSize
  simp only
  rw [U32Vec.get!_set!_ne _ _ _ _ (Ne.symm h0), U32Vec.get!_set!_ne _ _ _ _ (Ne.symm h1),
    U32Vec.get!_set!_ne _ _ _ _ (Ne.symm h2)]

theorem hdr2_lit (a1 : Arena) (c : Ref) (v k : Nat) : (hdr2 a1 c v).lit c k = a1.lit c k := by
  unfold hdr2 Arena.setSubsume Arena.setFlag
  rw [Arena.lit_setWord0, Arena.lit_setSearched, Arena.lit_setSize]

theorem hdr2_sz (a1 : Arena) (c : Ref) (v : Nat) (hb : Arena.base c + 2 < a1.words.size) :
    (hdr2 a1 c v).size c = UInt32.ofNat v := by
  unfold hdr2 Arena.setSubsume Arena.setFlag
  rw [Arena.size_setWord0, Arena.size_setSearched, Arena.size_setSize _ _ _ hb]

theorem hdr2_word0 (a1 : Arena) (c : Ref) (v : Nat) (hb : Arena.base c + 2 < a1.words.size) :
    (hdr2 a1 c v).word0 c = a1.word0 c ||| ClauseHeader.subsumeBit := by
  have hs : ((a1.setSize c (UInt32.ofNat v)).setSearched c 2).words.size = a1.words.size := by
    unfold Arena.setSearched Arena.setSize; simp only [U32Vec.size_set!]
  unfold hdr2 Arena.setSubsume Arena.setFlag
  rw [Arena.word0_setWord0 _ _ _ (by rw [hs]; unfold Arena.base at *; omega), Arena.word0_setSearched,
    Arena.word0_setSize]; rfl

theorem hdr_core {A0 a1 : Arena} (hl : A0.Layout) {c : Ref} (hc : c ∈ A0.chain 0 A0.sizeWards) {E : Nat}
    (hE : A0.ext c = E) {K : List Lit} (hKE : K.length < E) (hKlt : K.length < 2 ^ 32)
    (g1 : a1.words.size = A0.words.size)
    (g2 : ∀ j, (j < Arena.base c ∨ Arena.litPos c E ≤ j) → a1.words.get! j = A0.words.get! j)
    (g3 : ∀ k (hk : k < K.length), a1.lit c k = K[k])
    (g4 : (a1.word0 c &&& Arena.grMask) = (A0.word0 c &&& Arena.grMask))
    (g5 : (a1.word0 c &&& ClauseHeader.shrunkenBit != 0) = true)
    (g6 : ∀ k, K.length ≤ k → k + 1 < E → a1.lit c k ≠ INVALID_LIT)
    (g7 : a1.lit c (E - 1) = INVALID_LIT) :
    (hdr2 a1 c K.length).Layout ∧
    (hdr2 a1 c K.length).chain 0 (hdr2 a1 c K.length).sizeWards = A0.chain 0 A0.sizeWards ∧
    (∀ x ∈ A0.chain 0 A0.sizeWards, x ≠ c → (hdr2 a1 c K.length).word0 x = A0.word0 x ∧
      (hdr2 a1 c K.length).size x = A0.size x ∧ (hdr2 a1 c K.length).litsL x = A0.litsL x) ∧
    (hdr2 a1 c K.length).garbage c = A0.garbage c ∧ (hdr2 a1 c K.length).redundant c = A0.redundant c ∧
    (hdr2 a1 c K.length).litsL c = K ∧ (hdr2 a1 c K.length).reason c = A0.reason c := by
  have hb := hl.mem_bounds hc
  have hm4 := hl.mult4
  have hfe := Arena.fits_ext' A0 c
  rw [hE] at hb hfe
  have hb2 : Arena.base c + 2 < a1.words.size := by rw [g1]; unfold Arena.base; omega
  have hFsz : (hdr2 a1 c K.length).words.size = A0.words.size := by rw [hdr2_size, g1]
  have hFw := hdr2_word0 a1 c K.length hb2
  have hFsN : ((hdr2 a1 c K.length).size c).toNat = K.length := by
    rw [hdr2_sz _ _ _ hb2, UInt32.toNat_ofNat_of_lt' hKlt]
  have hFout : Arena.OutEq A0 (hdr2 a1 c K.length) c := by
    intro j hj
    rw [hE] at hj
    rw [hdr2_get _ _ _ _ (by unfold Arena.litPos Arena.base at *; omega) (by unfold Arena.litPos Arena.base at *; omega)
      (by unfold Arena.litPos Arena.base at *; omega)]
    exact g2 j hj
  have hFsh : (hdr2 a1 c K.length).shrunken c = true := by
    unfold Arena.shrunken Arena.flag; rw [hFw, shrunken_setSubsume]; exact g5
  obtain ⟨hext, hterm⟩ := Arena.ext_shrunk hFsh (E := E) (by rw [hFsN]; exact hKE)
    (by rw [hFsz]; unfold Arena.litPos Arena.base; omega)
    (fun k hk1 hk2 => by rw [hdr2_lit]; exact g6 k (by rw [hFsN] at hk1; exact hk1) (by omega))
    (by rw [hdr2_lit]; exact g7)
  obtain ⟨L1, -, L3, L4⟩ := Arena.shrink_layout hl hc hFsz hFout (by rw [hext, hE]) hterm
  obtain ⟨f1, f2⟩ := Arena.gr_flags (a := A0) (b := hdr2 a1 c K.length) (x := c) (by rw [hFw, gr_setSubsume, g4])
  have f3 := Arena.gr_reason (a := A0) (b := hdr2 a1 c K.length) (x := c) (by rw [hFw, gr_setSubsume, g4])
  refine ⟨L1, L3, fun x hx hne => ⟨(L4 x hx hne).1, (L4 x hx hne).2.1, (L4 x hx hne).2.2.1⟩, f1, f2, ?_, f3⟩
  apply List.ext_getElem
  · rw [Arena.length_litsL, hFsN]
  · intro k h1 h2
    rw [Arena.getElem_litsL, hdr2_lit]
    exact g3 k h2

theorem fwdHdr_eq (A : Arena) (c : Ref) (n v : Nat) :
    fwdHdr A c n v = hdr2 (if !A.shrunken c then (A.setShrunken c true).setLit c (n - 1) INVALID_LIT else A) c v := rfl

theorem fwdHdr_spec {A0 A : Arena} (hl : A0.Layout) {c : Ref} (hc : c ∈ A0.chain 0 A0.sizeWards) {n : Nat}
    (hn : n = (A0.size c).toNat) {K : List Lit} (hK : K.length < n) (hsz : A.words.size = A0.words.size)
    (hout : ∀ j, (∀ k, k < K.length → j ≠ Arena.litPos c k) → A.words.get! j = A0.words.get! j)
    (hkept : ∀ k (hk : k < K.length), A.lit c k = K[k]) (hvalid : ∀ k, k < n → A0.lit c k ≠ INVALID_LIT) :
    (fwdHdr A c n K.length).Layout ∧
    (fwdHdr A c n K.length).chain 0 (fwdHdr A c n K.length).sizeWards = A0.chain 0 A0.sizeWards ∧
    (∀ x ∈ A0.chain 0 A0.sizeWards, x ≠ c → (fwdHdr A c n K.length).word0 x = A0.word0 x ∧
      (fwdHdr A c n K.length).size x = A0.size x ∧ (fwdHdr A c n K.length).litsL x = A0.litsL x) ∧
    (fwdHdr A c n K.length).garbage c = A0.garbage c ∧ (fwdHdr A c n K.length).redundant c = A0.redundant c ∧
    (fwdHdr A c n K.length).litsL c = K ∧ (fwdHdr A c n K.length).reason c = A0.reason c := by
  have hb := hl.mem_bounds hc
  have hm4 := hl.mult4
  have hfe := Arena.fits_ext' A0 c
  have hnE := Arena.size_le_ext A0 c
  have hT := hl.termOK hc
  have hA0 : A.word0 c = A0.word0 c := hout _ (fun k _ e => by unfold Arena.litPos Arena.base at e; omega)
  have hAs : A.shrunken c = A0.shrunken c := by unfold Arena.shrunken Arena.flag; rw [hA0]
  have hAlit : ∀ k, K.length ≤ k → A.lit c k = A0.lit c k := fun k hk =>
    hout _ (fun k' hk' e => by unfold Arena.litPos Arena.base at e; omega)
  have hKl : K.length < 2 ^ 32 := by have := UInt32.toNat_lt (A0.size c); omega
  rw [fwdHdr_eq, hAs]
  cases hs0 : A0.shrunken c
  · simp only [Bool.not_false, ite_true]
    have hEn : A0.ext c = n := by rw [Arena.ext_of_not_shrunken _ _ hs0, hn]
    rw [hEn] at hb hfe
    have hpos : Arena.litPos c (n - 1) < A.words.size := by rw [hsz]; unfold Arena.litPos Arena.base; omega
    have hbase : Arena.base c < A.words.size := by rw [hsz]; unfold Arena.base; omega
    refine hdr_core hl hc hEn hK hKl (by rw [hdr1_size, hsz]) (fun j hj => ?_) (fun k hk => ?_) ?_ ?_ (fun k hk1 hk2 => ?_) ?_
    · rw [hdr1_get _ _ _ _ (by unfold Arena.litPos Arena.base at *; omega) (by unfold Arena.litPos Arena.base at *; omega)]
      exact hout j (fun k hk e => by unfold Arena.litPos Arena.base at *; omega)
    · rw [hdr1_lit _ _ _ _ hpos, ite_eq_right (by omega)]; exact hkept k hk
    · rw [hdr1_word0 _ _ _ hbase, Arena.gr_setShrunken, hA0]
    · rw [hdr1_word0 _ _ _ hbase]; exact Arena.shrunken_or _
    · rw [hdr1_lit _ _ _ _ hpos, ite_eq_right (by omega), hAlit k hk1]; exact hvalid k (by omega)
    · rw [hdr1_lit _ _ _ _ hpos, ite_eq_left rfl]
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    obtain ⟨t1, t2, t3⟩ := hT hs0
    refine hdr_core hl hc rfl (by omega) hKl hsz (fun j hj => hout j (fun k hk e => by unfold Arena.litPos Arena.base at *; omega))
      hkept (by rw [hA0]) (by have := hs0; unfold Arena.shrunken Arena.flag at this; rw [hA0]; exact this)
      (fun k hk1 hk2 => ?_) ?_
    · rw [hAlit k hk1]
      by_cases hk : k < n
      · exact hvalid k hk
      · exact Arena.tail_valid A0 c hs0 k (by omega) hk2
    · rw [hAlit _ (by omega)]; exact t3

end Shrink

end Solver
end LeanKissat
