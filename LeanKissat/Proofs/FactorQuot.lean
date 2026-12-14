import LeanKissat.Proofs.FactorInv

/-!
# The quotients of a factorization round

`quotients_spec`: the quotient computations of `run_factorization` (`first_factor`, the loop over
`next_factor` and `factorize_next`, `best_quotient`) change the state only in the marks, the
`quotient` bits of the clauses and the statistics, clear the marks except at the factors, and
compute quotients with the structure `QM`. `releaseMarks_spec`: `release_quotients` clears the
marks. `flushAll_mx`: `flush_unmatched_clauses` gives the matrix `Mx` of the best quotient.

The marks during a clause of `next_factor` and `factorize_next` are the marks at its start with
some `QUOTIENT` and `NOUNTED` bits set (`MS`); every clause clears the bits it set.
-/

namespace LeanKissat

namespace Arena

/-- Setting the `quotient` bit of a clause keeps the clauses. -/
theorem setQuotient_same {a : Arena} (h : a.Layout) {r : Ref} (hr : r ∈ a.chain 0 a.sizeWards) (b : Bool) :
    Same a (a.setQuotient r b) := by
  apply setWord0_same h hr
  simp only [keyMask, ClauseHeader.quotientBit, ClauseHeader.garbageBit,
    ClauseHeader.redundantBit, ClauseHeader.shrunkenBit]
  cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> bv_k

theorem setQuotient_reason (a : Arena) (r : Ref) (b : Bool) (x : Ref) :
    (a.setQuotient r b).reason x = a.reason x := by
  apply setWord0_reason
  simp only [ClauseHeader.quotientBit, ClauseHeader.reasonBit]
  cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> bv_k

theorem setQuotient_quotient_ne (a : Arena) (r : Ref) (b : Bool) {x : Ref} (hx : x ≠ r) :
    (a.setQuotient r b).quotient x = a.quotient x := by
  unfold setQuotient setFlag quotient flag word0 setWord0
  have : base r ≠ base x := by
    unfold base; intro h; apply hx; apply UInt32.toNat_inj.mp; omega
  dsimp only
  rw [U32Vec.get!_set!_ne _ _ _ _ this]

theorem base_lt_of_chain {a : Arena} (h : a.Layout) {r : Ref} (hr : r ∈ a.chain 0 a.sizeWards) :
    base r < a.words.size := by
  have h1 := h.mem_bounds hr
  have h2 : 1 ≤ wardsOfClause (a.ext r) := by unfold wardsOfClause; omega
  have := h.mult4
  unfold base; omega

theorem setQuotient_quotient_self {a : Arena} (h : a.Layout) {r : Ref} (hr : r ∈ a.chain 0 a.sizeWards) (b : Bool) :
    (a.setQuotient r b).quotient r = b := by
  unfold setQuotient setFlag quotient flag word0 setWord0
  dsimp only
  rw [U32Vec.get!_set!_self _ _ _ (base_lt_of_chain h hr)]
  simp only [ClauseHeader.quotientBit]
  cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> bv_k

theorem Same.lit_eq {a b : Arena} (h : Same a b) {x : Ref} (hx : x ∈ a.chain 0 a.sizeWards) {k : Nat}
    (hk : k < (a.size x).toNat) : b.lit x k = a.lit x k :=
  Solver.lit_eq_of_litsL_eq (h.lits x hx) (by rw [h.size x hx]; exact hk)

theorem Same.mem {a b : Arena} (h : Same a b) {x : Ref} (hx : x ∈ a.chain 0 a.sizeWards) :
    x ∈ b.chain 0 b.sizeWards := by rw [h.chain]; exact hx

end Arena

namespace Solver
open _root_.LeanKissat.Arena

/-! ### Marks with `QUOTIENT` and `NOUNTED` bits -/

/-- The `QUOTIENT` and `NOUNTED` bits are clear. -/
def BZ (m : ByteArray) : Prop := ∀ j, m.get! j &&& 6 = 0

/-- The marks `m` are the marks `m0` with `QUOTIENT` bits only at `Q` and `NOUNTED` bits only at
  `N`. -/
def MS (m0 : ByteArray) (Q N : Nat → Prop) (m : ByteArray) : Prop :=
  m.size = m0.size ∧ ∀ j, m.get! j &&& 249 = m0.get! j &&& 249 ∧
    (m.get! j &&& QUOTIENT ≠ 0 → Q j) ∧ (m.get! j &&& NOUNTED ≠ 0 → N j)

theorem MS.refl {m0 : ByteArray} (hz : BZ m0) (Q N : Nat → Prop) : MS m0 Q N m0 := by
  refine ⟨rfl, fun j => ⟨rfl, ?_, ?_⟩⟩
  · have := hz j; unfold QUOTIENT; intro h; exfalso; revert this h; bv_k
  · have := hz j; unfold NOUNTED; intro h; exfalso; revert this h; bv_k

theorem MS.mono {m0 m : ByteArray} {Q N Q' N' : Nat → Prop} (h : MS m0 Q N m)
    (hq : ∀ j, Q j → Q' j) (hn : ∀ j, N j → N' j) : MS m0 Q' N' m :=
  ⟨h.1, fun j => ⟨(h.2 j).1, fun e => hq j ((h.2 j).2.1 e), fun e => hn j ((h.2 j).2.2 e)⟩⟩

theorem u8_or2 (y : UInt8) : (y ||| 2) &&& 249 = y &&& 249 ∧ ((y ||| 2) &&& 4 ≠ 0 → y &&& 4 ≠ 0) := by
  refine ⟨by bv_k, ?_⟩
  intro h; revert h; bv_k
theorem u8_or4 (y : UInt8) : (y ||| 4) &&& 249 = y &&& 249 ∧ ((y ||| 4) &&& 2 ≠ 0 → y &&& 2 ≠ 0) := by
  refine ⟨by bv_k, ?_⟩
  intro h; revert h; bv_k
theorem u8_clr2 (y : UInt8) : (y &&& ~~~2) &&& 249 = y &&& 249 ∧ (y &&& ~~~2) &&& 2 = 0 ∧
    ((y &&& ~~~2) &&& 4 ≠ 0 → y &&& 4 ≠ 0) := by
  refine ⟨by bv_k, by bv_k, ?_⟩
  intro h; revert h; bv_k
theorem u8_clr4 (y : UInt8) : (y &&& ~~~4) &&& 249 = y &&& 249 ∧ (y &&& ~~~4) &&& 4 = 0 ∧
    ((y &&& ~~~4) &&& 2 ≠ 0 → y &&& 2 ≠ 0) := by
  refine ⟨by bv_k, by bv_k, ?_⟩
  intro h; revert h; bv_k

theorem orMark_get (m : ByteArray) (x : Lit) (b : UInt8) (j : Nat) :
    (Factoring.orMark m x b).get! j = if x.toNat = j ∧ x.toNat < m.size then m.get! j ||| b else m.get! j := by
  unfold Factoring.orMark; rw [ByteArray.get!_set!]
  split
  · rename_i h; rw [h.1]
  · rfl

theorem clearMark_get (m : ByteArray) (x : Lit) (b : UInt8) (j : Nat) :
    (Factoring.clearMark m x b).get! j = if x.toNat = j ∧ x.toNat < m.size then m.get! j &&& ~~~b else m.get! j := by
  unfold Factoring.clearMark; rw [ByteArray.get!_set!]
  split
  · rename_i h; rw [h.1]
  · rfl

theorem orMark_size (m : ByteArray) (x : Lit) (b : UInt8) : (Factoring.orMark m x b).size = m.size := by
  unfold Factoring.orMark; simp
theorem clearMark_size (m : ByteArray) (x : Lit) (b : UInt8) : (Factoring.clearMark m x b).size = m.size := by
  unfold Factoring.clearMark; simp

theorem MS.orQ {m0 m : ByteArray} {Q N : Nat → Prop} (h : MS m0 Q N m) (x : Lit) :
    MS m0 (fun j => Q j ∨ j = x.toNat) N (Factoring.orMark m x QUOTIENT) := by
  refine ⟨by rw [orMark_size]; exact h.1, fun j => ?_⟩
  rw [orMark_get]
  obtain ⟨e1, e2, e3⟩ := h.2 j
  split
  · rename_i hj
    obtain ⟨a, c⟩ := u8_or2 (m.get! j)
    refine ⟨by unfold QUOTIENT; rw [a]; exact e1, fun _ => Or.inr hj.1.symm, ?_⟩
    unfold QUOTIENT; unfold NOUNTED at e3 ⊢; exact fun e => e3 (c e)
  · exact ⟨e1, fun e => Or.inl (e2 e), e3⟩

theorem MS.orN {m0 m : ByteArray} {Q N : Nat → Prop} (h : MS m0 Q N m) (x : Lit) :
    MS m0 Q (fun j => N j ∨ j = x.toNat) (Factoring.orMark m x NOUNTED) := by
  refine ⟨by rw [orMark_size]; exact h.1, fun j => ?_⟩
  rw [orMark_get]
  obtain ⟨e1, e2, e3⟩ := h.2 j
  split
  · rename_i hj
    obtain ⟨a, c⟩ := u8_or4 (m.get! j)
    refine ⟨by unfold NOUNTED; rw [a]; exact e1, ?_, fun _ => Or.inr hj.1.symm⟩
    unfold NOUNTED; unfold QUOTIENT at e2 ⊢; exact fun e => e2 (c e)
  · exact ⟨e1, e2, fun e => Or.inl (e3 e)⟩

theorem MS.clrQ {m0 m : ByteArray} {Q N : Nat → Prop} (h : MS m0 Q N m) (x : Lit) :
    MS m0 (fun j => Q j ∧ j ≠ x.toNat) N (Factoring.clearMark m x QUOTIENT) := by
  refine ⟨by rw [clearMark_size]; exact h.1, fun j => ?_⟩
  rw [clearMark_get]
  obtain ⟨e1, e2, e3⟩ := h.2 j
  split
  · rename_i hj
    obtain ⟨a, b, c⟩ := u8_clr2 (m.get! j)
    refine ⟨by unfold QUOTIENT; rw [a]; exact e1, ?_, ?_⟩
    · unfold QUOTIENT; intro e; exact absurd b e
    · unfold QUOTIENT; unfold NOUNTED at e3 ⊢; exact fun e => e3 (c e)
  · rename_i hj
    refine ⟨e1, fun e => ⟨e2 e, fun ej => ?_⟩, e3⟩
    subst ej
    apply hj ⟨rfl, ?_⟩
    apply Classical.byContradiction; intro hlt
    rw [ByteArray.get!_oob _ _ hlt] at e; exact e rfl

theorem MS.clrN {m0 m : ByteArray} {Q N : Nat → Prop} (h : MS m0 Q N m) (x : Lit) :
    MS m0 Q (fun j => N j ∧ j ≠ x.toNat) (Factoring.clearMark m x NOUNTED) := by
  refine ⟨by rw [clearMark_size]; exact h.1, fun j => ?_⟩
  rw [clearMark_get]
  obtain ⟨e1, e2, e3⟩ := h.2 j
  split
  · rename_i hj
    obtain ⟨a, b, c⟩ := u8_clr4 (m.get! j)
    refine ⟨by unfold NOUNTED; rw [a]; exact e1, ?_, ?_⟩
    · unfold NOUNTED; unfold QUOTIENT at e2 ⊢; exact fun e => e2 (c e)
    · unfold NOUNTED; intro e; exact absurd b e
  · rename_i hj
    refine ⟨e1, e2, fun e => ⟨e3 e, fun ej => ?_⟩⟩
    subst ej
    apply hj ⟨rfl, ?_⟩
    apply Classical.byContradiction; intro hlt
    rw [ByteArray.get!_oob _ _ hlt] at e; exact e rfl

theorem u8_249_fac (y z : UInt8) (h : y &&& 249 = z &&& 249) : y &&& FACTOR = z &&& FACTOR := by
  unfold FACTOR; revert h; bv_k

theorem MS.fac {m0 m : ByteArray} {Q N : Nat → Prop} (h : MS m0 Q N m) (j : Nat) :
    m.get! j &&& FACTOR = m0.get! j &&& FACTOR := u8_249_fac _ _ (h.2 j).1

theorem u8_eq_of (y z : UInt8) (h : y &&& 249 = z &&& 249) (h1 : y &&& 2 = 0) (h2 : y &&& 4 = 0)
    (hz : z &&& 6 = 0) : y = z := by
  revert h h1 h2 hz; bv_k

/-- Marks without `QUOTIENT` and `NOUNTED` bits are the marks `m0`. -/
theorem MS.eq {m0 m : ByteArray} {Q N : Nat → Prop} (h : MS m0 Q N m) (hz : BZ m0)
    (hq : ∀ j, ¬ Q j) (hn : ∀ j, ¬ N j) (j : Nat) : m.get! j = m0.get! j := by
  obtain ⟨e1, e2, e3⟩ := h.2 j
  apply u8_eq_of _ _ e1 _ _ (hz j)
  · apply Classical.byContradiction; intro hc
    exact hq j (e2 (by unfold QUOTIENT; exact hc))
  · apply Classical.byContradiction; intro hc
    exact hn j (e3 (by unfold NOUNTED; exact hc))

/-! ### Arrays -/

theorem get_mem {α : Type} [Inhabited α] {a : Array α} {i : Nat} (h : i < a.size) : a[i]! ∈ a.toList :=
  Array.mem_toList_iff.mpr (Factoring.getElem!_mem' h)

theorem wget_mem {ws : WVec} {j : Nat} (h : j < ws.size) : ws.get! j ∈ ws.data.toList := get_mem h

theorem nodup_get_inj {α : Type} [Inhabited α] {a : Array α} (h : a.toList.Nodup) {i j : Nat} (hi : i < a.size)
    (hj : j < a.size) (e : a[i]! = a[j]!) : i = j := by
  rw [← Array.getElem!_toList, ← Array.getElem!_toList] at e
  exact (h.getElem!_inj (by simpa using hi) (by simpa using hj)).mp e

theorem push_get_lt {α : Type} [Inhabited α] (a : Array α) (x : α) {i : Nat} (h : i < a.size) :
    (a.push x)[i]! = a[i]! := by
  rw [getElem!_pos (a.push x) i (by simp; omega), getElem!_pos a i h, Array.getElem_push, dite_eq_left h]

theorem push_get_eq {α : Type} [Inhabited α] (a : Array α) (x : α) : (a.push x)[a.size]! = x := by
  rw [getElem!_pos (a.push x) a.size (by simp), Array.getElem_push, dite_eq_right (Nat.lt_irrefl _)]

theorem modify_get {α : Type} [Inhabited α] (a : Array α) (g : α → α) {i : Nat} (hi : i < a.size) (j : Nat) :
    (a.modify i g)[j]! = if i = j then g a[i]! else a[j]! := by
  by_cases hj : j < a.size
  · rw [getElem!_pos (a.modify i g) j (by simp; exact hj), Array.getElem_modify]
    split
    · rename_i e; subst e; rw [getElem!_pos a i hi]
    · rw [getElem!_pos a j hj]
  · rw [getElem!_neg (a.modify i g) j (by simp; omega), getElem!_neg a j (by omega), ite_eq_right (by omega)]

theorem set_get {α : Type} [Inhabited α] (a : Array α) {i : Nat} (hi : i < a.size) (x : α) (j : Nat) :
    (a.set! i x)[j]! = if i = j then x else a[j]! := by
  rw [Array.set!_eq_setIfInBounds]
  by_cases hj : j < a.size
  · rw [getElem!_pos _ j (by simp; exact hj), Array.getElem_setIfInBounds hj]
    split
    · rfl
    · rw [getElem!_pos a j hj]
  · rw [getElem!_neg _ j (by simp; omega), getElem!_neg a j (by omega), ite_eq_right (by omega)]

/-! ### Frames of the factoring record -/

/-- `initial`, `allocated` and `fresh` are unchanged. -/
def FacA (f f' : Factoring) : Prop := f'.initial = f.initial ∧ f'.allocated = f.allocated ∧ f'.fresh = f.fresh

theorem FacA.refl (f : Factoring) : FacA f f := ⟨rfl, rfl, rfl⟩

theorem FacA.trans {a b c : Factoring} (h1 : FacA a b) (h2 : FacA b c) : FacA a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- Only `count` and `counted` may change. -/
def FacC (f f' : Factoring) : Prop :=
  f'.quotients = f.quotients ∧ f'.nounted = f.nounted ∧ f'.qlauses = f.qlauses ∧ FacA f f'

theorem FacC.refl (f : Factoring) : FacC f f := ⟨rfl, rfl, rfl, FacA.refl f⟩

theorem FacC.trans {a b c : Factoring} (h1 : FacC a b) (h2 : FacC b c) : FacC a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

/-- Only the scores may change. -/
def FacD (f f' : Factoring) : Prop := FacC f f' ∧ f'.counted = f.counted

theorem FacD.refl (f : Factoring) : FacD f f := ⟨FacC.refl f, rfl⟩

theorem FacD.trans {a b c : Factoring} (h1 : FacD a b) (h2 : FacD b c) : FacD a c :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

theorem countNext_cf (f : Factoring) (x : Lit) : FacC f (f.countNext x) := ⟨rfl, rfl, rfl, FacA.refl f⟩

theorem nfBinLoop_cf (s : Solver) (marks : ByteArray) (ws : WVec) (j : Nat) (f : Factoring) :
    FacC f (Factoring.nfBinLoop s marks ws j f) := by
  fun_induction Factoring.nfBinLoop s marks ws j f with
  | case5 j f hj nw hb next hgt hmark hact ih => exact (countNext_cf f next).trans ih
  | case6 => exact FacC.refl _
  | _ => rename_i ih; exact ih

theorem dpClauseLoop_df (rec : Lit → Factoring → Counters → Float × Factoring × Counters)
    (hrec : ∀ l f st, FacD f (rec l f st).2.1) (a : Arena) (c : Ref) (src : Lit) (i : Nat) (res : Float)
    (f : Factoring) (st : Counters) : FacD f (Factoring.dpClauseLoop rec a c src i res f st).2.1 := by
  fun_induction Factoring.dpClauseLoop rec a c src i res f st with
  | case1 i res f st hi other hne r f' st' heq ih =>
    have h := hrec other f st; rw [heq] at h; exact h.trans ih
  | case2 => rename_i ih; exact ih
  | case3 => exact FacD.refl _

theorem dpWatchLoop_df (rec : Lit → Factoring → Counters → Float × Factoring × Counters)
    (hrec : ∀ l f st, FacD f (rec l f st).2.1) (a : Arena) (src : Lit) (ws : WVec) (j : Nat) (res : Float)
    (ticks : UInt64) (f : Factoring) (st : Counters) :
    FacD f (Factoring.dpWatchLoop rec a src ws j res ticks f st).2.2.1 := by
  fun_induction Factoring.dpWatchLoop rec a src ws j res ticks f st with
  | case1 j res ticks f st hj w hb r f' st' heq ih =>
    have h := hrec (watchLit w) f st; rw [heq] at h; exact h.trans ih
  | case2 j res ticks f st hj w hb r f' st' heq ih =>
    have h := dpClauseLoop_df rec hrec a (watchRef w) src 0 res f st; rw [heq] at h; exact h.trans ih
  | case3 => exact FacD.refl _

theorem distinctPaths_df (s : Solver) (a : Arena) (d : UInt32) :
    ∀ n l (f : Factoring) st, FacD f (Factoring.distinctPaths s a d n l f st).2.1
  | 0, l, f, st => FacD.refl f
  | n + 1, l, f, st => by
    unfold Factoring.distinctPaths
    dsimp only
    split
    · exact FacD.refl f
    · have h1 := dpWatchLoop_df (Factoring.distinctPaths s a d n) (distinctPaths_df s a d n) a l (s.watchesOf l) 0
        (if IDX l == d then 1 else 0) (1 + cacheLines (UInt64.ofNat (s.watchesOf l).size)) f st
      generalize Factoring.dpWatchLoop _ _ _ _ _ _ _ f st = R at h1 ⊢
      obtain ⟨r, t, f1, st1⟩ := R
      dsimp only at h1 ⊢
      have h2 := dpWatchLoop_df (Factoring.distinctPaths s a d n) (distinctPaths_df s a d n) a (l ^^^ 1)
        (s.watchesOf (l ^^^ 1)) 0 r (1 + cacheLines (UInt64.ofNat (s.watchesOf (l ^^^ 1)).size)) f1
        (st1.add Counters.idx_factor_ticks t)
      generalize Factoring.dpWatchLoop _ _ _ _ _ _ _ f1 _ = R at h2 ⊢
      obtain ⟨r2, t2, f2, st2⟩ := R
      exact h1.trans h2

theorem tiedScore_df (s : Solver) (f : Factoring) (w : FW) (lit : Lit) :
    FacD f (Factoring.tiedScore s f w lit).2.1 ∧ (Factoring.tiedScore s f w lit).2.2.marks = w.marks ∧
      (Factoring.tiedScore s f w lit).2.2.arena = w.arena := by
  unfold Factoring.tiedScore
  split
  · exact ⟨distinctPaths_df _ _ _ _ _ _ _, rfl, rfl⟩
  · exact ⟨FacD.refl _, rfl, rfl⟩

theorem tieLoop_df (s : Solver) (counted : Array Lit) (count : Array UInt32) (nc : UInt32) (i : Nat)
    (ns : Float) (next : Lit) (f : Factoring) (w : FW) :
    FacD f (Factoring.tieLoop s counted count nc i ns next f w).2.1 ∧
      (Factoring.tieLoop s counted count nc i ns next f w).2.2.marks = w.marks ∧
      (Factoring.tieLoop s counted count nc i ns next f w).2.2.arena = w.arena := by
  fun_induction Factoring.tieLoop s counted count nc i ns next f w with
  | case1 i ns next f w hi lit h ih => exact ih
  | case2 i ns next f w hi lit h ls f' w' heq hle ih =>
    have hf := tiedScore_df s f w lit
    rw [heq] at hf
    exact ⟨hf.1.trans ih.1, ih.2.1.trans hf.2.1, ih.2.2.trans hf.2.2⟩
  | case3 i ns next f w hi lit h ls f' w' heq hle ih =>
    have hf := tiedScore_df s f w lit
    rw [heq] at hf
    exact ⟨hf.1.trans ih.1, ih.2.1.trans hf.2.1, ih.2.2.trans hf.2.2⟩
  | case4 => exact ⟨FacD.refl _, rfl, rfl⟩

/-! ### `next_factor` -/

theorem MS.of_eq {m0 m : ByteArray} (hz : BZ m0) (hs : m.size = m0.size) (he : ∀ j, m.get! j = m0.get! j)
    (Q N : Nat → Prop) : MS m0 Q N m :=
  ⟨hs, fun j => by rw [he j]; exact (MS.refl hz Q N).2 j⟩

theorem scanClause_ms (t : Solver) (a : Arena) (c : Ref) (m0 : ByteArray) (N : Nat → Prop) (i : Nat)
    (marks : ByteArray) (minLit : Lit) (minSize factors : Nat) :
    ∀ Q : Nat → Prop, MS m0 Q N marks →
    MS m0 (fun j => Q j ∨ ∃ k < (a.size c).toNat, (a.lit c k).toNat = j ∧ m0.get! j &&& FACTOR = 0) N
      (Factoring.scanClause t a c i marks minLit minSize factors).1 := by
  fun_induction Factoring.scanClause t a c i marks minLit minSize factors
  all_goals intro Q h
  all_goals first
    | exact h.mono (fun _ e => Or.inl e) (fun _ e => e)
    | (rename_i ih; exact ih Q h)
    | (rename_i hi other hf _ _ _ ih
       refine (ih _ (h.orQ other)).mono ?_ (fun _ e => e)
       rintro j ((e | e) | e)
       · exact Or.inl e
       · right; refine ⟨_, hi, e.symm, ?_⟩
         rw [e, ← h.fac]; simpa using hf
       · exact Or.inr e)

theorem unmarkClause_ms (a : Arena) (c : Ref) (m0 : ByteArray) (N : Nat → Prop) (i : Nat) (marks : ByteArray) :
    ∀ Q : Nat → Prop, MS m0 Q N marks →
    MS m0 (fun j => Q j ∧ ∀ k, i ≤ k → k < (a.size c).toNat → (a.lit c k).toNat ≠ j) N
      (Factoring.unmarkClause a c QUOTIENT i marks) := by
  fun_induction Factoring.unmarkClause a c QUOTIENT i marks with
  | case1 i marks hi ih =>
    intro Q h
    refine (ih _ (h.clrQ (a.lit c i))).mono ?_ (fun _ e => e)
    rintro j ⟨⟨hq, hne⟩, hall⟩
    refine ⟨hq, fun k hk1 hk2 => ?_⟩
    rcases Nat.eq_or_lt_of_le hk1 with e | e
    · subst e; exact fun e' => hne e'.symm
    · exact hall k e hk2
  | case2 i marks hi =>
    intro Q h
    exact h.mono (fun j hq => ⟨hq, fun k hk1 hk2 => absurd (by omega) hi⟩) (fun _ e => e)

theorem clearNountedLoop_ms (nounted : Array Lit) (m0 : ByteArray) (Q : Nat → Prop) (i : Nat) (marks : ByteArray) :
    ∀ N : Nat → Prop, MS m0 Q N marks →
    MS m0 Q (fun j => N j ∧ ∀ k, i ≤ k → k < nounted.size → (nounted[k]!).toNat ≠ j)
      (Factoring.clearNountedLoop nounted i marks) := by
  fun_induction Factoring.clearNountedLoop nounted i marks with
  | case1 i marks hi ih =>
    intro N h
    refine (ih _ (h.clrN nounted[i]!)).mono (fun _ e => e) ?_
    rintro j ⟨⟨hn, hne⟩, hall⟩
    refine ⟨hn, fun k hk1 hk2 => ?_⟩
    rcases Nat.eq_or_lt_of_le hk1 with e | e
    · subst e; exact fun e' => hne e'.symm
    · exact hall k e hk2
  | case2 i marks hi =>
    intro N h
    exact h.mono (fun _ e => e) (fun j hn => ⟨hn, fun k hk1 hk2 => absurd (by omega) hi⟩)

/-- The marks after a clause: `QUOTIENT` bits only at literals of `c`, no `NOUNTED` bits; clearing the
  `QUOTIENT` bits of `c` restores the marks `m0`. -/
theorem unmark_restore {s : Solver} {m0 m : ByteArray} (hz : BZ m0) {A B : Arena} (hA : Arena.Same s.arena A)
    (hB : Arena.Same s.arena B) {c : Ref} (hc : c ∈ s.arena.chain 0 s.arena.sizeWards) {P : Nat → Prop}
    (h : MS m0 (fun j => False ∨ ∃ k < (A.size c).toNat, (A.lit c k).toNat = j ∧ P j) (fun _ => False) m) :
    (Factoring.unmarkClause B c QUOTIENT 0 m).size = m0.size ∧
      ∀ j, (Factoring.unmarkClause B c QUOTIENT 0 m).get! j = m0.get! j := by
  have h2 := unmarkClause_ms B c m0 (fun _ => False) 0 m _ h
  refine ⟨h2.1, MS.eq h2 hz ?_ (fun _ e => e)⟩
  rintro j ⟨h0 | ⟨k, hk, e, -⟩, hall⟩
  · exact h0.elim
  have hk' : k < (s.arena.size c).toNat := by rw [← hA.size c hc]; exact hk
  apply hall k (Nat.zero_le _) (by rw [hB.size c hc]; exact hk')
  rw [hB.lit_eq hc hk', ← hA.lit_eq hc hk']; exact e

/-- The state of the clause loop of `next_factor` with the marks `m0` and the factoring record `f0`
  at its start: the marks `m0`, the arena with the clauses of `s`, the clauses with the `quotient`
  bit in the arena, the quotients, `nounted` empty. -/
structure NI (s : Solver) (m0 : ByteArray) (f0 f : Factoring) (w : FW) : Prop where
  msize : w.marks.size = m0.size
  marks : ∀ j, w.marks.get! j = m0.get! j
  same : Arena.Same s.arena w.arena
  rsn : ∀ x, w.arena.reason x = s.arena.reason x
  ql : ∀ d ∈ f.qlauses, d ∈ s.arena.chain 0 s.arena.sizeWards
  qs : f.quotients = f0.quotients
  nounted : f.nounted = #[]
  fa : FacA f0 f

/-- The state of the watch loop of `next_factor`: the marks `m0` with `QUOTIENT` bits at `Q` and
  `NOUNTED` bits at `nounted`. -/
structure LI (s : Solver) (m0 : ByteArray) (Q : Nat → Prop) (f0 f : Factoring) (w : FW) : Prop where
  ms : MS m0 Q (fun k => ∃ x ∈ f.nounted, x.toNat = k) w.marks
  same : Arena.Same s.arena w.arena
  rsn : ∀ x, w.arena.reason x = s.arena.reason x
  ql : ∀ d ∈ f.qlauses, d ∈ s.arena.chain 0 s.arena.sizeWards
  qs : f.quotients = f0.quotients
  fa : FacA f0 f

theorem nfLargeLoop_li {s : Solver} (hl : s.arena.Layout) (t : Solver) (cRef : Ref) (cSize : UInt32) (ws : WVec)
    (hws : ∀ mw ∈ ws.data.toList, watchIsBinary mw = false → watchRef mw ∈ s.arena.chain 0 s.arena.sizeWards)
    {m0 : ByteArray} {Q : Nat → Prop} {f0 : Factoring} (j : Nat) (f : Factoring) (w : FW) (ticks : UInt64) :
    LI s m0 Q f0 f w → LI s m0 Q f0 (Factoring.nfLargeLoop t cRef cSize ws j f w ticks).1
      (Factoring.nfLargeLoop t cRef cSize ws j f w ticks).2.1 := by
  fun_induction Factoring.nfLargeLoop t cRef cSize ws j f w ticks with
  | case8 j f w ticks hj mw hb dRef hc ticks' hq hs next hn hgt hact w' f' ih =>
    intro h
    apply ih
    have hd : dRef ∈ s.arena.chain 0 s.arena.sizeWards := hws mw (wget_mem hj) (by simpa using hb)
    refine ⟨(h.ms.orN next).mono (fun _ e => e) ?_,
      h.same.trans (setQuotient_same (h.same.layout hl) (h.same.mem hd) true),
      fun x => by rw [setQuotient_reason]; exact h.rsn x, ?_, h.qs, h.fa⟩
    · rintro k (⟨x, hx, e⟩ | e)
      · exact ⟨x, Array.mem_push_of_mem _ hx, e⟩
      · exact ⟨next, Array.mem_push_self, e.symm⟩
    · intro d hd'
      rcases Array.mem_push.mp hd' with e | e
      · exact h.ql d e
      · rw [e]; exact hd
  | case9 => intro h; exact h
  | _ => intro h; rename_i ih; exact ih h

/-- A large clause of `next_factor` restores the marks and keeps the clauses. -/
theorem nfLarge_ni {s : Solver} (hl : s.arena.Layout) (t : Solver)
    (hW : ∀ (l : Lit) (mw : UInt32), mw ∈ (t.watchesOf l).data.toList → watchIsBinary mw = false →
      watchRef mw ∈ s.arena.chain 0 s.arena.sizeWards)
    {m0 : ByteArray} (hz : BZ m0) {f0 : Factoring} (cRef : Ref) (hc : cRef ∈ s.arena.chain 0 s.arena.sizeWards)
    (f : Factoring) (w : FW) (ticks : UInt64) (h : NI s m0 f0 f w) :
    NI s m0 f0 (Factoring.nfLarge t cRef f w ticks).1 (Factoring.nfLarge t cRef f w ticks).2.1 := by
  unfold Factoring.nfLarge
  dsimp only
  have h1 := scanClause_ms t w.arena cRef m0 (fun k => ∃ x ∈ f.nounted, x.toNat = k) 0 w.marks INVALID_LIT 0 0
    (fun _ => False) (MS.of_eq hz h.msize h.marks _ _)
  generalize Factoring.scanClause t w.arena cRef 0 w.marks INVALID_LIT 0 0 = R at h1 ⊢
  obtain ⟨marks, minLit, factors⟩ := R
  dsimp only at h1 ⊢
  split
  · have h2 := nfLargeLoop_li hl t cRef (w.arena.size cRef) (t.watchesOf minLit) (hW minLit) 0 f { w with marks }
      (ticks + 1 + 1 + cacheLines (UInt64.ofNat (t.watchesOf minLit).size))
      ⟨h1, h.same, h.rsn, h.ql, h.qs, h.fa⟩
    generalize Factoring.nfLargeLoop _ _ _ _ _ _ _ _ = R at h2 ⊢
    obtain ⟨f', w', t'⟩ := R
    dsimp only at h2 ⊢
    unfold Factoring.clearNounted
    dsimp only
    have h3 := clearNountedLoop_ms f'.nounted m0 _ 0 w'.marks _ h2.ms
    have hN : ∀ j, ((∃ x ∈ f'.nounted, x.toNat = j) ∧
        ∀ k, 0 ≤ k → k < f'.nounted.size → (f'.nounted[k]!).toNat ≠ j) → False := by
      rintro j ⟨⟨x, hx, e⟩, hall⟩
      obtain ⟨k, hk, ek⟩ := Array.mem_iff_getElem.mp hx
      exact hall k (Nat.zero_le _) hk (by rw [getElem!_pos _ k hk, ek, e])
    have h4 := unmark_restore (s := s) (P := fun j => m0.get! j &&& FACTOR = 0) hz h.same h2.same hc
      (h3.mono (fun _ e => e) (fun j e => (hN j e).elim))
    exact ⟨h4.1, h4.2, h2.same, h2.rsn, h2.ql, h2.qs, rfl, h2.fa⟩
  · have h4 := unmark_restore (s := s) (P := fun j => m0.get! j &&& FACTOR = 0) hz h.same h.same hc
      (h1.mono (fun _ e => e) (fun j ⟨x, hx, _⟩ => by rw [h.nounted] at hx; simp at hx))
    exact ⟨h4.1, h4.2, h.same, h.rsn, h.ql, h.qs, h.nounted, h.fa⟩

theorem nfStep_ni {s : Solver} (hl : s.arena.Layout) (t : Solver)
    (hW : ∀ (l : Lit) (mw : UInt32), mw ∈ (t.watchesOf l).data.toList → watchIsBinary mw = false →
      watchRef mw ∈ s.arena.chain 0 s.arena.sizeWards)
    {m0 : ByteArray} (hz : BZ m0) {f0 : Factoring} (qw : UInt32)
    (hq : watchIsBinary qw = false → watchRef qw ∈ s.arena.chain 0 s.arena.sizeWards)
    (f : Factoring) (w : FW) (ticks : UInt64) (h : NI s m0 f0 f w) :
    let r := (if _h : watchIsBinary qw = true then
      have qws := t.watchesOf (watchLit qw)
      have ticks := ticks + 1 + cacheLines (UInt64.ofNat qws.size)
      (Factoring.nfBinLoop t w.marks qws 0 f, w, ticks)
    else Factoring.nfLarge t (watchRef qw) f w ticks)
    NI s m0 f0 r.1 r.2.1 := by
  intro r
  unfold r
  split
  · obtain ⟨c1, c2, c3, c4⟩ := nfBinLoop_cf t w.marks (t.watchesOf (watchLit qw)) 0 f
    exact ⟨h.msize, h.marks, h.same, h.rsn, by rw [c3]; exact h.ql, by rw [c1]; exact h.qs,
      by rw [c2]; exact h.nounted, h.fa.trans c4⟩
  · rename_i hb
    exact nfLarge_ni hl t hW hz _ (hq (by simpa using hb)) f w ticks h

theorem nfLoop_ni {s : Solver} (hl : s.arena.Layout) (t : Solver)
    (hW : ∀ (l : Lit) (mw : UInt32), mw ∈ (t.watchesOf l).data.toList → watchIsBinary mw = false →
      watchRef mw ∈ s.arena.chain 0 s.arena.sizeWards)
    {m0 : ByteArray} (hz : BZ m0) {f0 : Factoring} (clauses : Array UInt32)
    (hc : ∀ qw ∈ clauses.toList, watchIsBinary qw = false → watchRef qw ∈ s.arena.chain 0 s.arena.sizeWards)
    (i : Nat) (f : Factoring) (w : FW) (ticks : UInt64) :
    NI s m0 f0 f w → NI s m0 f0 (Factoring.nfLoop t clauses i f w ticks).1 (Factoring.nfLoop t clauses i f w ticks).2 := by
  fun_induction Factoring.nfLoop t clauses i f w ticks with
  | case1 i f w ticks hi qw R f' w' heq w'' hlim =>
    intro h
    have h' := nfStep_ni hl t hW hz qw (hc qw (get_mem hi)) f w ticks h
    rw [heq] at h'
    exact ⟨h'.msize, h'.marks, h'.same, h'.rsn, h'.ql, h'.qs, h'.nounted, h'.fa⟩
  | case2 i f w ticks hi qw R f' w' heq w'' hlim ih =>
    intro h
    have h' := nfStep_ni hl t hW hz qw (hc qw (get_mem hi)) f w ticks h
    rw [heq] at h'
    exact ih ⟨h'.msize, h'.marks, h'.same, h'.rsn, h'.ql, h'.qs, h'.nounted, h'.fa⟩
  | case3 => intro h; exact h

theorem clearQlausesLoop_same {s : Solver} (hl : s.arena.Layout) (qlauses : Array Ref)
    (hq : ∀ d ∈ qlauses, d ∈ s.arena.chain 0 s.arena.sizeWards) (i : Nat) (a : Arena) :
    Arena.Same s.arena a → (∀ x, a.reason x = s.arena.reason x) →
    Arena.Same s.arena (Factoring.clearQlausesLoop qlauses i a) ∧
      ∀ x, (Factoring.clearQlausesLoop qlauses i a).reason x = s.arena.reason x := by
  fun_induction Factoring.clearQlausesLoop qlauses i a with
  | case1 i a hi ih =>
    intro h1 h2
    have hd := hq _ (Factoring.getElem!_mem' hi)
    exact ih (h1.trans (setQuotient_same (h1.layout hl) (h1.mem hd) false))
      (fun x => by rw [setQuotient_reason]; exact h2 x)
  | case2 => intro h1 h2; exact ⟨h1, h2⟩

/-- `next_factor` keeps the quotients, the marks, the clauses and the reasons, and clears `qlauses`. -/
theorem nextFactor_ni {s : Solver} (hl : s.arena.Layout) (t : Solver)
    (hW : ∀ (l : Lit) (mw : UInt32), mw ∈ (t.watchesOf l).data.toList → watchIsBinary mw = false →
      watchRef mw ∈ s.arena.chain 0 s.arena.sizeWards)
    {m0 : ByteArray} (hz : BZ m0) (f : Factoring) (w : FW)
    (hc : ∀ qw ∈ f.lastQ.clauses.toList, watchIsBinary qw = false → watchRef qw ∈ s.arena.chain 0 s.arena.sizeWards)
    (h : NI s m0 f f w) :
    NI s m0 f (Factoring.nextFactor t f w).2.2.1 (Factoring.nextFactor t f w).2.2.2 ∧
      (Factoring.nextFactor t f w).2.2.1.qlauses = #[] := by
  unfold Factoring.nextFactor
  dsimp only
  have h1 := nfLoop_ni hl t hW hz f.lastQ.clauses hc 0 f w (1 + cacheLines (UInt64.ofNat f.lastQ.clauses.size)) h
  generalize Factoring.nfLoop _ _ _ _ _ _ = R at h1 ⊢
  obtain ⟨f1, w1⟩ := R
  dsimp only at h1 ⊢
  unfold Factoring.clearQlauses
  dsimp only
  obtain ⟨a1, a2⟩ := clearQlausesLoop_same hl f1.qlauses h1.ql 0 w1.arena h1.same h1.rsn
  have base : NI s m0 f { f1 with qlauses := #[] }
      { w1 with arena := Factoring.clearQlausesLoop f1.qlauses 0 w1.arena } :=
    ⟨h1.msize, h1.marks, a1, a2, by simp, h1.qs, h1.nounted, h1.fa⟩
  have fin : ∀ (f3 : Factoring) (w3 : FW), NI s m0 f f3 w3 → f3.qlauses = #[] →
      NI s m0 f { f3 with count := Factoring.resetCountLoop f3.counted 0 f3.count, counted := #[] } w3 ∧
      ({ f3 with count := Factoring.resetCountLoop f3.counted 0 f3.count, counted := #[] } : Factoring).qlauses = #[] :=
    fun f3 w3 h3 e3 => ⟨⟨h3.msize, h3.marks, h3.same, h3.rsn, h3.ql, h3.qs, h3.nounted, h3.fa⟩, e3⟩
  split
  · generalize Factoring.selLoop _ _ _ _ _ = S
    obtain ⟨nc, next, ties⟩ := S
    dsimp only
    split
    · exact fin _ _ base rfl
    · split
      · have ht := tieLoop_df t f1.counted f1.count nc 0 (-1) next { f1 with qlauses := #[] }
          { w1 with arena := Factoring.clearQlausesLoop f1.qlauses 0 w1.arena }
        generalize Factoring.tieLoop _ _ _ _ _ _ _ _ _ = T at ht ⊢
        obtain ⟨next', f3, w3⟩ := T
        obtain ⟨⟨c1, c2, c3, c4⟩, -⟩ := ht.1
        obtain ⟨-, t2, t3⟩ := ht
        dsimp only at c1 c2 c3 c4 t2 t3 ⊢
        refine fin f3 w3 ⟨by rw [t2]; exact h1.msize, by rw [t2]; exact h1.marks, by rw [t3]; exact a1,
          by rw [t3]; exact a2, by rw [c3]; simp, by rw [c1]; exact h1.qs, by rw [c2]; exact h1.nounted,
          h1.fa.trans c4⟩ (by rw [c3])
      · exact fin _ _ base rfl
  · exact fin _ _ base rfl

/-! ### `factorize_next` -/

/-- The facts on the watch lists and the clauses of `s` used by the quotient computations: a large
  watch is the occurrence of a clause without duplicate literals that contains the literal and is
  in the lists of all its literals, the binary watches come in pairs of distinct literals, and no
  word occurs twice in a list. -/
structure QCtx (s : Solver) : Prop where
  lay : s.arena.Layout
  occ : ∀ (l : Lit) (w : UInt32), w ∈ (s.watchesOf l).data.toList → watchIsBinary w = false →
    watchRef w ∈ s.arena.chain 0 s.arena.sizeWards ∧ l ∈ s.clauseL (watchRef w) ∧
      (s.clauseL (watchRef w)).Nodup ∧ ∀ y ∈ s.clauseL (watchRef w), w ∈ (s.watchesOf y).data.toList
  bin : ∀ a b, DBin s a b → DBin s b a ∧ a ≠ b
  nodup : ∀ l : Lit, (s.watchesOf l).data.toList.Nodup

theorem qcl_of_large {s : Solver} {l : Lit} {w : UInt32} (h : watchIsBinary w = false) :
    qcl s l w = s.clauseL (watchRef w) := by
  simp [qcl, h]

theorem qcl_of_bin {s : Solver} {l : Lit} {w : UInt32} (h : watchIsBinary w = true) : qcl s l w = [l, watchLit w] := by
  simp [qcl, h]

theorem nodup_push {α : Type} {l : List α} {x : α} (h : l.Nodup) (hx : x ∉ l) : (l ++ [x]).Nodup := by
  rw [List.nodup_append]
  refine ⟨h, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
  intro a ha b hb
  simp only [List.mem_singleton] at hb
  subst hb
  exact fun e => hx (e ▸ ha)

theorem mem_toList_get {α : Type} [Inhabited α] {a : Array α} {x : α} (h : x ∈ a.toList) :
    ∃ k < a.size, a[k]! = x := by
  obtain ⟨k, hk, e⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp h)
  exact ⟨k, hk, by rw [getElem!_pos a k hk]; exact e⟩

/-- A clause `d` without duplicates, of the size of the clause `c` with the factor `fP`, whose
  literals are `next` or literals of `c` other than `fP`, has the literal `next` and the other
  literals of `c`. -/
theorem match_rest {c d : List Lit} {fP next : Lit} (hc : c.Nodup) (hd : d.Nodup) (hfc : fP ∈ c)
    (hlen : d.length = c.length) (hsub : ∀ y ∈ d, y = next ∨ (y ∈ c ∧ y ≠ fP)) :
    next ∈ d ∧ ∀ y, (y ∈ c ∧ y ≠ fP) ↔ (y ∈ d ∧ y ≠ next) := by
  have hE : ∀ y, y ∈ c.erase fP ↔ y ≠ fP ∧ y ∈ c := fun y => hc.mem_erase_iff
  have hlE : (c.erase fP).length = c.length - 1 := List.length_erase_of_mem hfc
  have hpos : 0 < c.length := List.length_pos_of_mem hfc
  have hn : ¬ (next ∈ c ∧ next ≠ fP) := by
    intro ⟨h1, h2⟩
    have hs : d ⊆ c.erase fP := by
      intro y hy
      rcases hsub y hy with rfl | ⟨a, b⟩
      · exact (hE _).mpr ⟨h2, h1⟩
      · exact (hE _).mpr ⟨b, a⟩
    have := hd.length_le_of_subset hs; omega
  have hnd : next ∈ d := by
    apply Classical.byContradiction; intro hnd
    have hs : d ⊆ c.erase fP := by
      intro y hy
      rcases hsub y hy with rfl | ⟨a, b⟩
      · exact absurd hy hnd
      · exact (hE _).mpr ⟨b, a⟩
    have := hd.length_le_of_subset hs; omega
  have hin : ∀ y, y ∈ c → y ≠ fP → y ∈ d := by
    intro y hy hyf
    apply Classical.byContradiction; intro hyd
    have hyE : y ∈ c.erase fP := (hE _).mpr ⟨hyf, hy⟩
    have hs : d ⊆ next :: (c.erase fP).erase y := by
      intro z hz
      rcases hsub z hz with rfl | ⟨a, b⟩
      · exact List.mem_cons_self
      · apply List.mem_cons_of_mem
        have hzy : z ≠ y := fun e => hyd (e ▸ hz)
        exact (List.mem_erase_of_ne hzy).mpr ((hE _).mpr ⟨b, a⟩)
    have h1 := hd.length_le_of_subset hs
    simp only [List.length_cons, List.length_erase_of_mem hyE] at h1
    have := List.length_pos_of_mem hyE
    omega
  refine ⟨hnd, fun y => ⟨fun ⟨h1, h2⟩ => ⟨hin y h1 h2, fun e => hn ⟨e ▸ h1, e ▸ h2⟩⟩, fun ⟨h1, h2⟩ => ?_⟩⟩
  rcases hsub y h1 with e | e
  · exact absurd e h2
  · exact e

/-- The quotient `Q` of the factor `next` built by `factorize_next` from the clauses `lc` before
  position `i` of the previous quotient, of the factor `fP`. -/
structure NQ (s : Solver) (lc : Array UInt32) (fP next : Lit) (i : Nat) (Q : Quotient) : Prop where
  fac : Q.factor = next
  msize : Q.matched.size = Q.clauses.size
  mlt : ∀ k < Q.matched.size, Q.matched[k]! < i
  mmono : ∀ k k', k < k' → k' < Q.matched.size → Q.matched[k]! < Q.matched[k']!
  mem : ∀ x ∈ Q.clauses.toList, x ∈ (s.watchesOf next).data.toList
  nodup : Q.clauses.toList.Nodup
  rs : ∀ k < Q.clauses.size, RSame s fP lc[Q.matched[k]!]! next Q.clauses[k]!
  bin : ∀ k < Q.clauses.size, watchIsBinary Q.clauses[k]! = true → Q.clauses[k]! = lc[Q.matched[k]!]!

theorem NQ.mono {s : Solver} {lc : Array UInt32} {fP next : Lit} {i : Nat} {Q : Quotient}
    (h : NQ s lc fP next i Q) : NQ s lc fP next (i + 1) Q :=
  ⟨h.fac, h.msize, fun k hk => Nat.lt_succ_of_lt (h.mlt k hk), h.mmono, h.mem, h.nodup, h.rs, h.bin⟩

theorem NQ.push {s : Solver} {lc : Array UInt32} {fP next : Lit} {i : Nat} {Q : Quotient}
    (h : NQ s lc fP next i Q) {x : UInt32} (hm : x ∈ (s.watchesOf next).data.toList)
    (hn : x ∉ Q.clauses.toList) (hr : RSame s fP lc[i]! next x) (hb : watchIsBinary x = true → x = lc[i]!) :
    NQ s lc fP next (i + 1) { Q with clauses := Q.clauses.push x, matched := Q.matched.push i } := by
  have hs := h.msize
  refine ⟨h.fac, by simp [hs], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    intro k hk
    simp only [Array.size_push] at hk
    rcases Nat.lt_or_ge k Q.matched.size with hk' | hk'
    · rw [push_get_lt _ _ hk']; exact Nat.lt_succ_of_lt (h.mlt k hk')
    · have : k = Q.matched.size := by omega
      subst this; rw [push_get_eq]; omega
  · dsimp only
    intro k k' hkk hk'
    simp only [Array.size_push] at hk'
    have hk : k < Q.matched.size := by omega
    rw [push_get_lt _ _ hk]
    rcases Nat.lt_or_ge k' Q.matched.size with hk'' | hk''
    · rw [push_get_lt _ _ hk'']; exact h.mmono k k' hkk hk''
    · have : k' = Q.matched.size := by omega
      subst this; rw [push_get_eq]; exact h.mlt k hk
  · dsimp only
    intro y hy
    rw [Array.toList_push] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact h.mem y hy
    · rw [List.mem_singleton.mp hy]; exact hm
  · dsimp only
    rw [Array.toList_push]; exact nodup_push h.nodup hn
  · dsimp only
    intro k hk
    simp only [Array.size_push] at hk
    rcases Nat.lt_or_ge k Q.clauses.size with hk' | hk'
    · rw [push_get_lt _ _ hk', push_get_lt _ _ (by omega : k < Q.matched.size)]; exact h.rs k hk'
    · have : k = Q.clauses.size := by omega
      subst this; rw [push_get_eq, ← hs, push_get_eq]; exact hr
  · dsimp only
    intro k hk
    simp only [Array.size_push] at hk
    rcases Nat.lt_or_ge k Q.clauses.size with hk' | hk'
    · rw [push_get_lt _ _ hk', push_get_lt _ _ (by omega : k < Q.matched.size)]; exact h.bin k hk'
    · have : k = Q.clauses.size := by omega
      subst this; rw [push_get_eq, ← hs, push_get_eq]; exact hb

theorem pushMatch_quotients (f : Factoring) (x : UInt32) (i : Nat) {n : Nat} (hn : f.quotients.size = n + 1) :
    (f.pushMatch x i).quotients.size = n + 1 ∧ (∀ p < n, (f.pushMatch x i).quotients[p]! = f.quotients[p]!) ∧
    (f.pushMatch x i).quotients[n]! =
      { f.quotients[n]! with clauses := (f.quotients[n]!).clauses.push x, matched := (f.quotients[n]!).matched.push i } := by
  unfold Factoring.pushMatch
  dsimp only
  rw [hn, Nat.add_sub_cancel]
  refine ⟨by simp [hn], fun p hp => ?_, ?_⟩
  · rw [modify_get _ _ (by omega) p, ite_eq_right (by omega)]
  · rw [modify_get _ _ (by omega) n, ite_eq_left rfl]

/-- The static facts of the clause loop of `factorize_next` on the code state `t` of `s`, for the
  clauses `lc` of the previous quotient of the factor `fP` and the marks `M`. -/
structure FS (s t : Solver) (lc : Array UInt32) (fP : Lit) (M : ByteArray) : Prop where
  ctx : QCtx s
  tw : t.watches = s.watches
  lcm : ∀ x ∈ lc.toList, x ∈ (s.watchesOf fP).data.toList
  lcn : lc.toList.Nodup
  bz : BZ M
  ffP : M.get! fP.toNat &&& FACTOR ≠ 0

/-- The state of the clause loop of `factorize_next` before position `i` of `lc`: the quotients `qs`
  with the new quotient of `next` (`NQ`), whose large clauses are in `qlauses`, which have the
  `quotient` bit; the marks `M`; the arena with the clauses of `s`. -/
structure FNI (s : Solver) (qs : Array Quotient) (lc : Array UInt32) (fP next : Lit) (M : ByteArray)
    (f0 : Factoring) (i : Nat) (f : Factoring) (w : FW) : Prop where
  size : f.quotients.size = qs.size + 1
  old : ∀ p < qs.size, f.quotients[p]! = qs[p]!
  nq : NQ s lc fP next i (f.quotients[qs.size]!)
  lq : ∀ k < (f.quotients[qs.size]!).clauses.size, watchIsBinary (f.quotients[qs.size]!).clauses[k]! = false →
    watchRef (f.quotients[qs.size]!).clauses[k]! ∈ f.qlauses
  qt : ∀ d ∈ f.qlauses, w.arena.quotient d = true ∧ d ∈ s.arena.chain 0 s.arena.sizeWards
  msize : w.marks.size = M.size
  marks : ∀ j, w.marks.get! j = M.get! j
  same : Arena.Same s.arena w.arena
  rsn : ∀ x, w.arena.reason x = s.arena.reason x
  fa : FacA f0 f
  counted : f.counted = f0.counted
  nounted : f.nounted = f0.nounted

theorem fnBinFind_spec (ws : WVec) (next : Lit) (j : Nat) (h : Factoring.fnBinFind ws next j = true) :
    ∃ qw ∈ ws.data.toList, watchIsBinary qw = true ∧ watchLit qw = next := by
  fun_induction Factoring.fnBinFind ws next j
  all_goals first
    | (rename_i ih; exact ih h)
    | (cases h; done)
    | (rename_i j hj qw hc
       simp only [Bool.and_eq_true, beq_iff_eq] at hc
       exact ⟨_, wget_mem hj, hc.1, hc.2⟩)

theorem fnScanD_spec (a : Arena) (d : Ref) (marks : ByteArray) (next : Lit) (i : Nat)
    (h : Factoring.fnScanD a d marks next i = true) :
    ∀ k, i ≤ k → k < (a.size d).toNat → marks.get! (a.lit d k).toNat &&& QUOTIENT ≠ 0 ∨ a.lit d k = next := by
  fun_induction Factoring.fnScanD a d marks next i
  all_goals first
    | (cases h; done)
    | (intro k hk1 hk2; omega)
    | (rename_i hi hq ih
       intro k hk1 hk2
       rcases Nat.eq_or_lt_of_le hk1 with e | e
       · subst e; left; simpa using hq
       · exact ih h k e hk2)
    | (rename_i hi hq hn ih
       intro k hk1 hk2
       rcases Nat.eq_or_lt_of_le hk1 with e | e
       · subst e; right; simpa using hn
       · exact ih h k e hk2)

/-- The watch loop of `factorize_next` adds no clause, or adds the first clause `d` of the watches
  without the `quotient` bit, of the size of `c`, whose literals are `next` or marked `QUOTIENT`. -/
theorem fnLargeLoop_cases (cRef : Ref) (cSize : UInt32) (next : Lit) (idx : Nat) (ws : WVec) (j : Nat)
    (f : Factoring) (w : FW) (ticks : UInt64) :
    ((Factoring.fnLargeLoop cRef cSize next idx ws j f w ticks).1 = f ∧
      (Factoring.fnLargeLoop cRef cSize next idx ws j f w ticks).2.1 = w) ∨
    ∃ mw ∈ ws.data.toList, watchIsBinary mw = false ∧ w.arena.quotient (watchRef mw) = false ∧
      w.arena.size (watchRef mw) = cSize ∧ Factoring.fnScanD w.arena (watchRef mw) w.marks next 0 = true ∧
      (Factoring.fnLargeLoop cRef cSize next idx ws j f w ticks).1 =
        { f.pushMatch mw idx with qlauses := (f.pushMatch mw idx).qlauses.push (watchRef mw) } ∧
      (Factoring.fnLargeLoop cRef cSize next idx ws j f w ticks).2.1 =
        { w with arena := w.arena.setQuotient (watchRef mw) true } := by
  fun_induction Factoring.fnLargeLoop cRef cSize next idx ws j f w ticks
  all_goals first
    | exact Or.inl ⟨rfl, rfl⟩
    | assumption
    | (refine Or.inr ⟨_, wget_mem ‹_›, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> simp_all +zetaDelta)

theorem FS.wof {s t : Solver} {lc : Array UInt32} {fP : Lit} {M : ByteArray} (S : FS s t lc fP M) (l : Lit) :
    t.watchesOf l = s.watchesOf l := by
  unfold watchesOf; rw [S.tw]

/-- A binary clause `(fP ∨ o)` of `factorize_next`: `(next ∨ o)` has the same binary watch. -/
theorem fnBin_fni {s t : Solver} {qs : Array Quotient} {lc : Array UInt32} {fP next : Lit} {M : ByteArray}
    {f0 : Factoring} (S : FS s t lc fP M) {i : Nat} (hi : i < lc.size) (hb : watchIsBinary lc[i]! = true)
    (f : Factoring) (w : FW) (h : FNI s qs lc fP next M f0 i f w) :
    FNI s qs lc fP next M f0 (i + 1)
      (if Factoring.fnBinFind (t.watchesOf (watchLit lc[i]!)) next 0 then f.pushMatch lc[i]! i else f) w := by
  split
  · rename_i hfind
    obtain ⟨qw, hqw, hqb, hql⟩ := fnBinFind_spec _ _ _ hfind
    rw [S.wof] at hqw
    obtain ⟨⟨x, hx, hxb, hxl⟩, hne1⟩ := S.ctx.bin _ _ ⟨qw, hqw, hqb, hql⟩
    have hxe : x = lc[i]! := by rw [watch_bin_eq x hxb, watch_bin_eq lc[i]! hb, hxl]
    have hmem : lc[i]! ∈ (s.watchesOf fP).data.toList := S.lcm _ (get_mem hi)
    obtain ⟨-, hne2⟩ := S.ctx.bin fP (watchLit lc[i]!) ⟨_, hmem, hb, rfl⟩
    obtain ⟨p1, p2, p3⟩ := pushMatch_quotients f lc[i]! i h.size
    have hnq := h.nq
    refine ⟨p1, fun p hp => (p2 p hp).trans (h.old p hp), ?_, ?_, h.qt, h.msize, h.marks, h.same, h.rsn, h.fa,
      h.counted, h.nounted⟩
    · rw [p3]
      refine hnq.push (by rw [← hxe]; exact hx) ?_ ?_ (fun _ => rfl)
      · intro hin
        obtain ⟨k, hk, ek⟩ := mem_toList_get hin
        have e2 := hnq.bin k hk (by rw [ek]; exact hb)
        have hk' : k < (f.quotients[qs.size]!).matched.size := by rw [hnq.msize]; exact hk
        have hlt := hnq.mlt k hk'
        have := nodup_get_inj S.lcn (by omega) hi (e2.symm.trans ek)
        omega
      · intro y
        rw [mem_qrest, mem_qrest, qcl_of_bin hb, qcl_of_bin hb]
        simp only [List.mem_cons, List.mem_nil_iff, or_false]
        constructor
        · rintro ⟨e | e, hy⟩
          · exact absurd e hy
          · subst e; exact ⟨Or.inr rfl, hne1⟩
        · rintro ⟨e | e, hy⟩
          · exact absurd e hy
          · subst e; exact ⟨Or.inr rfl, fun e => hne2 e.symm⟩
    · rw [p3]
      dsimp only
      intro k hk hkb
      simp only [Array.size_push] at hk
      rcases Nat.lt_or_ge k (f.quotients[qs.size]!).clauses.size with hk' | hk'
      · rw [push_get_lt _ _ hk'] at hkb ⊢; exact h.lq k hk' hkb
      · have : k = (f.quotients[qs.size]!).clauses.size := by omega
        subst this; rw [push_get_eq] at hkb; rw [hb] at hkb; cases hkb
  · exact ⟨h.size, h.old, h.nq.mono, h.lq, h.qt, h.msize, h.marks, h.same, h.rsn, h.fa, h.counted, h.nounted⟩

/-- A large clause of `factorize_next`: the matched clause `d` has the literal `next` and the other
  literals of `c` (`match_rest`). -/
theorem fnLarge_fni {s t : Solver} {qs : Array Quotient} {lc : Array UInt32} {fP next : Lit} {M : ByteArray}
    {f0 : Factoring} (S : FS s t lc fP M) {i : Nat} (hi : i < lc.size) (hb : watchIsBinary lc[i]! = false)
    (f : Factoring) (w : FW) (ticks : UInt64) (h : FNI s qs lc fP next M f0 i f w) :
    FNI s qs lc fP next M f0 (i + 1) (Factoring.fnLarge t next i (watchRef lc[i]!) f w ticks).1
      (Factoring.fnLarge t next i (watchRef lc[i]!) f w ticks).2.1 := by
  have hlw : lc[i]! ∈ (s.watchesOf fP).data.toList := S.lcm _ (get_mem hi)
  obtain ⟨hcC, hfc, hcn, -⟩ := S.ctx.occ fP lc[i]! hlw hb
  have hl := S.ctx.lay
  have hwl := h.same.layout hl
  unfold Factoring.fnLarge
  dsimp only
  have h1 := scanClause_ms t w.arena (watchRef lc[i]!) M (fun _ => False) 0 w.marks INVALID_LIT 0 0 (fun _ => False)
    (MS.of_eq S.bz h.msize h.marks _ _)
  generalize Factoring.scanClause t w.arena (watchRef lc[i]!) 0 w.marks INVALID_LIT 0 0 = R at h1 ⊢
  obtain ⟨marks, minLit, factors⟩ := R
  dsimp only at h1 ⊢
  have hres := fun (B : Arena) (hB : Arena.Same s.arena B) =>
    unmark_restore (s := s) (P := fun j => M.get! j &&& FACTOR = 0) S.bz h.same hB hcC h1
  have none : FNI s qs lc fP next M f0 (i + 1) f
      { w with marks := Factoring.unmarkClause w.arena (watchRef lc[i]!) QUOTIENT 0 marks } :=
    ⟨h.size, h.old, h.nq.mono, h.lq, h.qt, (hres _ h.same).1, (hres _ h.same).2, h.same, h.rsn, h.fa, h.counted,
      h.nounted⟩
  split
  · have hcases := fnLargeLoop_cases (watchRef lc[i]!) (w.arena.size (watchRef lc[i]!)) next i (t.watchesOf minLit) 0
      f { w with marks } (ticks + 1 + 1 + cacheLines (UInt64.ofNat (t.watchesOf minLit).size))
    generalize Factoring.fnLargeLoop _ _ _ _ _ _ _ _ _ = R at hcases ⊢
    obtain ⟨f', w', t'⟩ := R
    rcases hcases with ⟨e1, e2⟩ | ⟨mw, hmw, hmb, hmq, hms, hscan, e1, e2⟩
    · dsimp only at e1 e2 ⊢
      subst e1 e2
      exact none
    · dsimp only at e1 e2 hmq hms hscan ⊢
      subst e1 e2
      rw [S.wof] at hmw
      obtain ⟨hdC, -, hdn, hdall⟩ := S.ctx.occ minLit mw hmw hmb
      have hsz : s.arena.size (watchRef mw) = s.arena.size (watchRef lc[i]!) := by
        rw [← h.same.size _ hdC, ← h.same.size _ hcC]; exact hms
      have hsub : ∀ y ∈ s.clauseL (watchRef mw), y = next ∨ (y ∈ s.clauseL (watchRef lc[i]!) ∧ y ≠ fP) := by
        intro y hy
        rw [clauseL_eq_litsL, mem_litsL_iff] at hy
        obtain ⟨k, hk, rfl⟩ := hy
        have hk' : k < (w.arena.size (watchRef mw)).toNat := by rw [h.same.size _ hdC]; exact hk
        rcases fnScanD_spec _ _ _ _ _ hscan k (Nat.zero_le _) hk' with hq | hq
        · rcases (h1.2 _).2.1 hq with h0 | ⟨k', hk2, e, hF⟩
          · exact h0.elim
          · right
            have hk3 : k' < (s.arena.size (watchRef lc[i]!)).toNat := by rw [← h.same.size _ hcC]; exact hk2
            have e' := UInt32.toNat_inj.mp e
            rw [h.same.lit_eq hdC hk, h.same.lit_eq hcC hk3] at e'
            refine ⟨?_, fun e2 => ?_⟩
            · rw [clauseL_eq_litsL, mem_litsL_iff]; exact ⟨k', hk3, e'⟩
            · rw [h.same.lit_eq hdC hk, e2] at hF; exact S.ffP hF
        · left; rw [h.same.lit_eq hdC hk] at hq; exact hq
      obtain ⟨hnd, hiff⟩ := match_rest hcn hdn hfc
        (by rw [clauseL_eq_litsL, clauseL_eq_litsL, length_litsL, length_litsL, hsz]) hsub
      have hmn : mw ∈ (s.watchesOf next).data.toList := hdall next hnd
      obtain ⟨p1, p2, p3⟩ := pushMatch_quotients f mw i h.size
      have hnq := h.nq
      have hdw : watchRef mw ∈ w.arena.chain 0 w.arena.sizeWards := h.same.mem hdC
      have hB : Arena.Same s.arena (w.arena.setQuotient (watchRef mw) true) :=
        h.same.trans (setQuotient_same hwl hdw true)
      refine ⟨p1, fun p hp => (p2 p hp).trans (h.old p hp), ?_, ?_, ?_, (hres _ hB).1, (hres _ hB).2, hB,
        fun x => by rw [setQuotient_reason]; exact h.rsn x, h.fa, h.counted, h.nounted⟩
      · dsimp only
        rw [p3]
        refine hnq.push hmn ?_ ?_ (fun e => by rw [hmb] at e; cases e)
        · intro hin
          obtain ⟨k, hk, ek⟩ := mem_toList_get hin
          have := (h.qt _ (h.lq k hk (by rw [ek]; exact hmb))).1
          rw [ek] at this; rw [this] at hmq; cases hmq
        · intro y
          rw [mem_qrest, mem_qrest, qcl_of_large hb, qcl_of_large hmb]; exact hiff y
      · dsimp only
        rw [p3]; dsimp only
        intro k hk hkb
        simp only [Array.size_push] at hk
        rcases Nat.lt_or_ge k (f.quotients[qs.size]!).clauses.size with hk' | hk'
        · rw [push_get_lt _ _ hk'] at hkb ⊢; exact Array.mem_push_of_mem _ (h.lq k hk' hkb)
        · have : k = (f.quotients[qs.size]!).clauses.size := by omega
          subst this; rw [push_get_eq]; exact Array.mem_push_self
      · intro d hd
        rcases Array.mem_push.mp hd with hd | hd
        · obtain ⟨q1, q2⟩ := h.qt d hd
          refine ⟨?_, q2⟩
          by_cases e : d = watchRef mw
          · subst e; exact setQuotient_quotient_self hwl hdw true
          · rw [setQuotient_quotient_ne _ _ _ e]; exact q1
        · subst hd; exact ⟨setQuotient_quotient_self hwl hdw true, hdC⟩
  · exact none

/-- The clause loop of `factorize_next` keeps its invariant. -/
theorem fnLoop_fni {s t : Solver} {qs : Array Quotient} {lc : Array UInt32} {fP next : Lit} {M : ByteArray}
    {f0 : Factoring} (S : FS s t lc fP M) (i : Nat) (f : Factoring) (w : FW) (ticks : UInt64) :
    i ≤ lc.size → FNI s qs lc fP next M f0 i f w →
    FNI s qs lc fP next M f0 lc.size (Factoring.fnLoop t next lc i f w ticks).1
      (Factoring.fnLoop t next lc i f w ticks).2.1 := by
  fun_induction Factoring.fnLoop t next lc i f w ticks with
  | case1 i f w ticks hi lw f' w' t' heq ih =>
    intro _ h
    apply ih (by omega)
    have : (f', w', t') = _ := heq.symm
    split at this
    · rename_i hb
      cases this
      exact fnBin_fni S hi hb f w h
    · rename_i hb
      have h2 := fnLarge_fni S hi (by simpa using hb) f w ticks h
      rw [← this] at h2; exact h2
  | case2 i f w ticks hi =>
    intro hle h
    have : i = lc.size := by omega
    subst this; exact h

/-! ### The quotient loop -/

/-- The state of the quotient loop of `run_factorization` on `s` for the candidate `first`: the
  quotients (`QM`), the marks with `FACTOR` exactly at the factors, the arena with the clauses of
  `s`, `counted`, `nounted` and `qlauses` empty. -/
structure QLI (s : Solver) (f0 : Factoring) (first : Lit) (f : Factoring) (w : FW) : Prop where
  qm : QM s f.quotients
  first : (f.quotients[0]!).factor = first
  msize : w.marks.size = s.marks.size
  marks : ∀ j, w.marks.get! j = if ∃ p < f.quotients.size, (f.quotients[p]!).factor.toNat = j then FACTOR else 0
  same : Arena.Same s.arena w.arena
  rsn : ∀ x, w.arena.reason x = s.arena.reason x
  counted : f.counted = #[]
  nounted : f.nounted = #[]
  qlauses : f.qlauses = #[]
  fa : FacA f0 f

theorem QLI.bz {s : Solver} {f0 : Factoring} {first : Lit} {f : Factoring} {w : FW} (h : QLI s f0 first f w) :
    BZ w.marks := by
  intro j; rw [h.marks j]; split <;> decide

/-- A new quotient built by `factorize_next` for a new active factor extends the quotients. -/
theorem QM.extend {s : Solver} {qs qs' : Array Quotient} {next : Lit} (h : QM s qs) (hsize : qs'.size = qs.size + 1)
    (hold : ∀ p < qs.size, qs'[p]! = qs[p]!)
    (hnq : NQ s (qs[qs.size - 1]!).clauses (qs[qs.size - 1]!).factor next (qs[qs.size - 1]!).clauses.size
      (qs'[qs.size]!))
    (hfd : ∀ p < qs.size, (qs[p]!).factor ≠ next) (hact : s.isActive (IDX next) = true) : QM s qs' := by
  have hne := h.ne
  have cases : ∀ p, p < qs'.size → p < qs.size ∨ p = qs.size := fun p hp => by omega
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp x hx
    rcases cases p hp with hp | rfl
    · rw [hold p hp] at hx ⊢; exact h.mem p hp x hx
    · rw [hnq.fac]; exact hnq.mem x hx
  · intro p hp
    rcases cases p hp with hp | rfl
    · rw [hold p hp]; exact h.nodup p hp
    · exact hnq.nodup
  · intro p hp p' hp' e
    rcases cases p hp with hp1 | rfl <;> rcases cases p' hp' with hp2 | rfl
    · rw [hold p hp1, hold p' hp2] at e; exact h.fdist p hp1 p' hp2 e
    · rw [hold p hp1, hnq.fac] at e; exact absurd e (hfd p hp1)
    · rw [hold p' hp2, hnq.fac] at e; exact absurd e.symm (hfd p' hp2)
    · rfl
  · intro p hp
    rcases cases p hp with hp | rfl
    · rw [hold p hp]; exact h.act p hp
    · rw [hnq.fac]; exact hact
  · intro p hp0 hp
    rcases cases p hp with hp | rfl
    · rw [hold p hp]; exact h.msize p hp0 hp
    · exact hnq.msize
  · intro p hp0 hp k hk
    rcases cases p hp with hp | rfl
    · rw [hold p hp] at hk; rw [hold p hp, hold (p - 1) (by omega)]; exact h.mlt p hp0 hp k hk
    · rw [hold (qs.size - 1) (by omega)]; exact hnq.mlt k hk
  · intro p hp0 hp k k' hkk hk'
    rcases cases p hp with hp | rfl
    · rw [hold p hp] at hk' ⊢; exact h.mmono p hp0 hp k k' hkk hk'
    · exact hnq.mmono k k' hkk hk'
  · intro p hp0 hp k hk
    rcases cases p hp with hp | rfl
    · rw [hold p hp] at hk; rw [hold p hp, hold (p - 1) (by omega)]; exact h.rs p hp0 hp k hk
    · rw [hold (qs.size - 1) (by omega), hnq.fac]; exact hnq.rs k hk

/-- `factorize_next` for a new active factor `next` keeps the invariant of the quotient loop. -/
theorem factorizeNext_qli {s : Solver} (C : QCtx s) (t : Solver) (ht : t.watches = s.watches)
    (hmp : Factoring.MarksPre s s.marks) {f0 : Factoring} {first : Lit} (f : Factoring) (w : FW)
    (h : QLI s f0 first f w) (next : Lit) (hact : s.isActive (IDX next) = true)
    (hfz : w.marks.get! next.toNat &&& FACTOR = 0) :
    QLI s f0 first (Factoring.factorizeNext t next f w).1 (Factoring.factorizeNext t next f w).2 := by
  have hne := h.qm.ne
  have hnlt : next.toNat < w.marks.size := by
    have := hmp _ hact; have := Factoring.lit_le_idx next; rw [h.msize]; omega
  have hlast : f.lastQ = f.quotients[f.quotients.size - 1]! := rfl
  have hM : ∀ j, (w.marks.set! next.toNat FACTOR).get! j = if next.toNat = j then FACTOR else w.marks.get! j := by
    intro j; rw [ByteArray.get!_set!]
    by_cases e : next.toNat = j
    · rw [ite_eq_left ⟨e, hnlt⟩, ite_eq_left e]
    · rw [ite_eq_right (fun h => e h.1), ite_eq_right e]
  have S : FS s t f.lastQ.clauses f.lastQ.factor (w.marks.set! next.toNat FACTOR) := by
    refine ⟨C, ht, ?_, ?_, ?_, ?_⟩
    · rw [hlast]; exact h.qm.mem _ (by omega)
    · rw [hlast]; exact h.qm.nodup _ (by omega)
    · intro j; rw [hM, h.marks]; split
      · decide
      · split <;> decide
    · rw [hM, h.marks]
      split
      · decide
      · rw [ite_eq_left ⟨f.quotients.size - 1, by omega, by rw [hlast]⟩]; decide
  have hfd : ∀ p < f.quotients.size, (f.quotients[p]!).factor ≠ next := by
    intro p hp e
    rw [h.marks, ite_eq_left ⟨p, hp, by rw [e]⟩] at hfz
    exact absurd hfz (by decide)
  unfold Factoring.factorizeNext Factoring.newQuotient
  dsimp only
  have h0 : FNI s f.quotients f.lastQ.clauses f.lastQ.factor next (w.marks.set! next.toNat FACTOR) f 0
      { f with quotients := f.quotients.push { factor := next, clauses := #[], matched := #[] } }
      { w with marks := w.marks.set! next.toNat FACTOR } := by
    refine ⟨by simp, fun p hp => push_get_lt _ _ hp, ?_, ?_, ?_, rfl, fun _ => rfl, h.same, h.rsn, FacA.refl _, rfl,
      rfl⟩
    · dsimp only; rw [push_get_eq]
      exact ⟨rfl, rfl, fun k hk => absurd hk (by simp), fun k k' _ hk => absurd hk (by simp),
        fun x hx => absurd hx (by simp), List.nodup_nil, fun k hk => absurd hk (by simp),
        fun k hk => absurd hk (by simp)⟩
    · dsimp only; rw [push_get_eq]; intro k hk; exact absurd hk (by simp)
    · dsimp only; rw [h.qlauses]; intro d hd; simp at hd
  have h1 := fnLoop_fni S 0 _ _ (1 + cacheLines (UInt64.ofNat f.lastQ.clauses.size)) (Nat.zero_le _) h0
  generalize Factoring.fnLoop _ _ _ _ _ _ _ = R at h1 ⊢
  obtain ⟨f2, w2, t2⟩ := R
  dsimp only at h1 ⊢
  unfold Factoring.clearQlauses
  dsimp only
  obtain ⟨a1, a2⟩ := clearQlausesLoop_same C.lay f2.qlauses (fun d hd => (h1.qt d hd).2) 0 w2.arena h1.same h1.rsn
  have hnq := h1.nq
  refine ⟨h.qm.extend h1.size h1.old ?_ hfd (hact), ?_, ?_, ?_, a1, a2, ?_, ?_, rfl, h.fa.trans h1.fa⟩
  · exact hnq
  · rw [h1.old 0 hne]; exact h.first
  · rw [h1.msize, ByteArray.size_set!']; exact h.msize
  · intro j
    rw [h1.marks, hM, h.marks]
    have key : (∃ p < f2.quotients.size, (f2.quotients[p]!).factor.toNat = j) ↔
        (∃ p < f.quotients.size, (f.quotients[p]!).factor.toNat = j) ∨ next.toNat = j := by
      rw [h1.size]
      constructor
      · rintro ⟨p, hp, e⟩
        rcases Nat.lt_or_ge p f.quotients.size with hp' | hp'
        · rw [h1.old p hp'] at e; exact Or.inl ⟨p, hp', e⟩
        · have : p = f.quotients.size := by omega
          subst this; rw [h1.nq.fac] at e; exact Or.inr e
      · rintro (⟨p, hp, e⟩ | e)
        · exact ⟨p, by omega, by rw [h1.old p hp]; exact e⟩
        · exact ⟨f.quotients.size, by omega, by rw [h1.nq.fac]; exact e⟩
    by_cases e : next.toNat = j
    · rw [ite_eq_left e, ite_eq_left (key.mpr (Or.inr e))]
    · rw [ite_eq_right e]
      by_cases e2 : ∃ p < f.quotients.size, (f.quotients[p]!).factor.toNat = j
      · rw [ite_eq_left e2, ite_eq_left (key.mpr (Or.inl e2))]
      · rw [ite_eq_right e2, ite_eq_right (fun h => (key.mp h).elim e2 e)]
  · rw [h1.counted]; exact h.counted
  · rw [h1.nounted]; exact h.nounted

theorem nextFactor_qli {s : Solver} (C : QCtx s) (t : Solver) (ht : t.watches = s.watches)
    {f0 : Factoring} {first : Lit} (f : Factoring) (w : FW) (h : QLI s f0 first f w) (hI : INVALID_LIT > f.initial) :
    QLI s f0 first (Factoring.nextFactor t f w).2.2.1 (Factoring.nextFactor t f w).2.2.2 ∧
      ∀ j, (Factoring.nextFactor t f w).2.2.2.marks.get! j = w.marks.get! j := by
  have hW : ∀ (l : Lit) (mw : UInt32), mw ∈ (t.watchesOf l).data.toList → watchIsBinary mw = false →
      watchRef mw ∈ s.arena.chain 0 s.arena.sizeWards := by
    intro l mw hm hb
    have : t.watchesOf l = s.watchesOf l := by unfold watchesOf; rw [ht]
    rw [this] at hm; exact (C.occ l mw hm hb).1
  have hne := h.qm.ne
  have hc : ∀ qw ∈ f.lastQ.clauses.toList, watchIsBinary qw = false →
      watchRef qw ∈ s.arena.chain 0 s.arena.sizeWards :=
    fun qw hq hb => (C.occ _ qw (h.qm.mem (f.quotients.size - 1) (by omega) qw hq) hb).1
  have hN : NI s w.marks f f w :=
    ⟨rfl, fun _ => rfl, h.same, h.rsn, by rw [h.qlauses]; intro d hd; simp at hd, rfl, h.nounted, FacA.refl f⟩
  obtain ⟨n1, n2⟩ := nextFactor_ni C.lay t hW h.bz f w hc hN
  have n3 := (Factoring.nextFactor_spec' t f w h.counted hI).2.2.1
  exact ⟨⟨by rw [n1.qs]; exact h.qm, by rw [n1.qs]; exact h.first, by rw [n1.msize]; exact h.msize,
    fun j => by rw [n1.marks, n1.qs]; exact h.marks j, n1.same, n1.rsn, n3, n1.nounted, n2, h.fa.trans n1.fa⟩,
    n1.marks⟩

/-- The quotient loop keeps its invariant. -/
theorem quotientLoop_qli {s : Solver} (C : QCtx s) (t : Solver) (ht : t.watches = s.watches)
    (hfl : t.flags = s.flags) (hmp : Factoring.MarksPre s s.marks) {f0 : Factoring} {first : Lit} (f : Factoring)
    (w : FW) (hp : Factoring.QPre t f w.marks) :
    QLI s f0 first f w → QLI s f0 first (Factoring.quotientLoop t f w hp).1 (Factoring.quotientLoop t f w hp).2 := by
  fun_induction Factoring.quotientLoop t f w hp with
  | case1 f w hp hn => intro h; exact (nextFactor_qli C t ht f w h hp.initial).1
  | case2 f w hp hn hc => intro h; exact (nextFactor_qli C t ht f w h hp.initial).1
  | case3 f w hp hn hc ih =>
    intro h
    apply ih
    obtain ⟨q1, q2⟩ := nextFactor_qli C t ht f w h hp.initial
    obtain ⟨-, -, -, n4⟩ := Factoring.nextFactor_spec' t f w hp.counted hp.initial
    rcases n4 with e | ⟨-, b, c⟩
    · simp only [beq_iff_eq] at hn; exact absurd e hn
    · have hact : s.isActive (IDX (Factoring.nextFactor t f w).1) = true := by
        have : ∀ v, t.isActive v = s.isActive v := fun v => by unfold isActive varFlags; rw [hfl]
        rw [← this]; exact c
      exact factorizeNext_qli C t ht hmp _ _ q1 _ hact (by rw [q2]; exact b)

/-! ### `first_factor`, `best_quotient` and the result -/

theorem qctx_of_fi {Φ0 : (Nat → Bool) → Prop} {E : Solver} {Φ : (Nat → Bool) → Prop} {s : Solver}
    (hI : FI Φ0 E Φ s) : QCtx s := by
  refine ⟨hI.di.lay, fun l w hw hb => ?_, fun a b hab => ?_, hI.wl.nodup⟩
  · obtain ⟨o1, -, o3, o4⟩ := hI.wl.occ l w hw hb
    exact ⟨o1.1, o3, (hI.di.live _ o1).2.1, o4⟩
  · obtain ⟨d1, -, -, d4, -⟩ := hI.di.dbin hab
    exact ⟨d1, d4⟩

theorem QM.single {s : Solver} {qs : Array Quotient} (h1 : qs.size = 1)
    (hmem : ∀ w ∈ (qs[0]!).clauses.toList, w ∈ (s.watchesOf (qs[0]!).factor).data.toList)
    (hnd : (qs[0]!).clauses.toList.Nodup) (hact : s.isActive (IDX (qs[0]!).factor) = true) : QM s qs := by
  refine ⟨by omega, fun p hp => ?_, fun p hp => ?_, fun p hp p' hp' _ => by omega, fun p hp => ?_,
    fun p hp0 hp => by omega, fun p hp0 hp => by omega, fun p hp0 hp => by omega, fun p hp0 hp => by omega⟩
  all_goals (have : p = 0 := by omega); subst this; assumption

/-- `first_factor` establishes the invariant of the quotient loop. -/
theorem firstFactor_qli {s : Solver} (C : QCtx s) (t : Solver) (ht : t.watches = s.watches)
    (hmp : Factoring.MarksPre s s.marks) (hm : ∀ j, s.marks.get! j = 0) (f : Factoring)
    (hF : FP f) (first : Lit) (hA : s.isActive (IDX first) = true) :
    QLI s f first (f.firstFactor t ⟨s.marks, s.arena, s.stats⟩ first).2.1
      (f.firstFactor t ⟨s.marks, s.arena, s.stats⟩ first).2.2 := by
  have hw : t.watchesOf first = s.watchesOf first := by unfold watchesOf; rw [ht]
  have hlt : first.toNat < s.marks.size := by
    have := hmp _ hA; have := Factoring.lit_le_idx first; omega
  unfold Factoring.firstFactor Factoring.newQuotient Factoring.setClauses
  dsimp only
  rw [hF.quotients]
  have hs : ((#[] : Array Quotient).push { factor := first, clauses := #[], matched := #[] }).size = 1 := rfl
  rw [hs]
  have h1 : (((#[] : Array Quotient).push { factor := first, clauses := #[], matched := #[] }).modify (1 - 1)
      (fun q => { q with clauses := (t.watchesOf first).data })).size = 1 := by simp
  have h0 : (((#[] : Array Quotient).push { factor := first, clauses := #[], matched := #[] }).modify (1 - 1)
      (fun q => { q with clauses := (t.watchesOf first).data }))[0]! =
      { factor := first, clauses := (t.watchesOf first).data, matched := #[] } := by
    rw [modify_get _ _ (by simp) 0, ite_eq_left rfl]
    rfl
  refine ⟨QM.single h1 ?_ ?_ ?_, by rw [h0], by simp, fun j => ?_, Arena.Same.refl _, fun _ => rfl, hF.counted,
    hF.nounted, hF.qlauses, FacA.refl f⟩
  · rw [h0]; intro x hx; rw [← hw]; exact hx
  · rw [h0, hw]; exact C.nodup first
  · rw [h0]; exact hA
  · rw [ByteArray.get!_set!, h1, hm j]
    by_cases e : first.toNat = j
    · rw [ite_eq_left ⟨e, hlt⟩, ite_eq_left ⟨0, by omega, by rw [h0]; exact e⟩]
    · rw [ite_eq_right (fun h => e h.1), ite_eq_right]
      rintro ⟨p, hp, e'⟩
      have : p = 0 := by omega
      subst this; rw [h0] at e'; exact e e'

/-- `best_quotient` returns a quotient. -/
theorem bestQuotient_lt (f : Factoring) (i factors : Nat) (best : Option Nat) (br : Nat) :
    (∀ q, best = some q → q < f.quotients.size) →
    ∀ q, (Factoring.bestQuotient f i factors best br).1 = some q → q < f.quotients.size := by
  fun_induction Factoring.bestQuotient f i factors best br
  all_goals intro hb
  all_goals first
    | exact hb
    | (rename_i ih; exact ih hb)
    | (rename_i ih; apply ih; intro q e; cases e; assumption)

/-- The state after the quotient computations: the marks, the arena with the clauses of `s` and the
  statistics replaced. -/
theorem FI.scratch {Φ0 : (Nat → Bool) → Prop} {E : Solver} {Φ : (Nat → Bool) → Prop} {s : Solver}
    (hI : FI Φ0 E Φ s) {M : ByteArray} {A : Arena} {St : Counters} (hA : Arena.Same s.arena A)
    (hr : ∀ x, A.reason x = s.arena.reason x) (hM : M.size = s.marks.size) :
    FI Φ0 E Φ { s with marks := M, arena := A, stats := St } := by
  have hrefs : ({ s with marks := M, arena := A, stats := St } : Solver).refsL = s.refsL := by
    unfold refsL; exact hA.chain
  have hlive : ∀ x, ({ s with marks := M, arena := A, stats := St } : Solver).LiveRef x ↔ s.LiveRef x := by
    intro x
    constructor
    · rintro ⟨h1, h2⟩
      rw [hrefs] at h1
      exact ⟨h1, by rw [← (hA.flags h1).1]; exact h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [hrefs]; exact h1, by show A.garbage x = false; rw [(hA.flags h1).1]; exact h2⟩
  have hcl : ∀ x, s.LiveRef x →
      ({ s with marks := M, arena := A, stats := St } : Solver).clauseL x = s.clauseL x := by
    intro x hx
    rw [clauseL_eq_litsL, clauseL_eq_litsL]; exact hA.lits x hx.1
  have hred : ∀ x, s.LiveRef x → A.redundant x = s.arena.redundant x := fun x hx => (hA.flags hx.1).2.1
  refine ⟨?_, ⟨hI.wl.nodup, ?_⟩, ?_, hI.trail, hI.unsat, ?_⟩
  · have d1 := hI.di.arenaHdr (hA.layout hI.di.lay) hA.chain
      (fun x hx => ⟨hA.size x hx, hA.lits x hx, (hA.flags hx).1, (hA.flags hx).2.1⟩) (fun x _ => hr x)
    exact (d1.marks M hM).stats St
  · intro l w hw hb
    obtain ⟨o1, o2, o3, o4⟩ := hI.wl.occ l w hw hb
    refine ⟨(hlive _).mpr o1, by show A.redundant _ = false; rw [hred _ o1]; exact o2, by rw [hcl _ o1]; exact o3, ?_⟩
    rw [hcl _ o1]; exact o4
  · intro x hx y hy
    have hx' := (hlive x).mp hx
    rw [hcl x hx'] at hy
    exact hI.nv x hx' y hy
  · intro hoor
    refine (hI.cov hoor).trans (TRel.covRel (TRel.of_tau (fun τ hτ => ⟨hτ.neg, fun d hd => ?_,
      fun y hy => hτ.roots y hy⟩) rfl rfl rfl))
    rcases hd with ⟨x, hx, hrd, rfl⟩ | ⟨a, b, hab, rfl⟩
    · have := hτ.irr ((bv { s with marks := M, arena := A, stats := St }).clauseL x) (Or.inl ⟨x, (hlive x).mpr hx,
        by show A.redundant x = false; rw [hred x hx]; exact hrd, rfl⟩)
      have e' : (bv { s with marks := M, arena := A, stats := St }).clauseL x = s.clauseL x := hcl x hx
      rw [e'] at this; exact this
    · exact hτ.irr [a, b] (Or.inr ⟨a, b, hab, rfl⟩)

theorem qcl_scratch {s : Solver} (C : QCtx s) {M : ByteArray} {A : Arena} {St : Counters}
    (hA : Arena.Same s.arena A) {l : Lit} {w : UInt32} (hw : w ∈ (s.watchesOf l).data.toList) :
    qcl { s with marks := M, arena := A, stats := St } l w = qcl s l w := by
  unfold qcl
  split
  · rfl
  · rename_i hb
    have := (C.occ l w hw (by simpa using hb)).1
    rw [clauseL_eq_litsL, clauseL_eq_litsL]
    exact hA.lits _ this

/-- The quotients of the state after the quotient computations. -/
theorem QM.scratch {s : Solver} (C : QCtx s) {qs : Array Quotient} (h : QM s qs) {M : ByteArray} {A : Arena}
    {St : Counters} (hA : Arena.Same s.arena A) : QM { s with marks := M, arena := A, stats := St } qs := by
  refine ⟨h.ne, h.mem, h.nodup, h.fdist, h.act, h.msize, h.mlt, h.mmono, fun p hp0 hp k hk y => ?_⟩
  have hk' : k < (qs[p]!).matched.size := by rw [h.msize p hp0 hp]; exact hk
  have h1 := h.mem (p - 1) (by omega) _ (get_mem (h.mlt p hp0 hp k hk'))
  have h2 := h.mem p hp _ (get_mem hk)
  unfold qrest
  rw [qcl_scratch C hA h1, qcl_scratch C hA h2]
  exact h.rs p hp0 hp k hk y

theorem qout_of_qli {Φ0 : (Nat → Bool) → Prop} {E : Solver} {Φ : (Nat → Bool) → Prop} {s : Solver}
    {f : Factoring} {first : Lit} (hI : FI Φ0 E Φ s) (C : QCtx s) (F : Factoring) (W : FW) (best : Option Nat)
    (h : QLI s f first F W) (hb : ∀ q, best = some q → q < F.quotients.size) :
    QOut Φ0 E Φ s f first (F, { s with marks := W.marks, arena := W.arena, stats := W.stats }, best) := by
  refine ⟨hI.scratch h.same h.rsn h.msize, rfl, h.same, h.rsn, h.msize, ?_, h.qm.scratch C h.same, h.first, hb,
    h.counted, h.nounted, h.qlauses, h.fa.1, h.fa.2.1, h.fa.2.2⟩
  intro j hj
  dsimp only at hj
  rw [h.marks j] at hj
  split at hj
  · assumption
  · exact absurd rfl hj

/-- The quotient computations of `run_factorization` for the candidate `first`. -/
theorem quotients_spec {Φ0 : (Nat → Bool) → Prop} {E : Solver} {Φ : (Nat → Bool) → Prop} {s : Solver}
    {f : Factoring} {first : Lit} (h : FacRoundPre s f) (hI : FI Φ0 E Φ s) (hm : ∀ j, s.marks.get! j = 0)
    (hF : FP f) (hA : s.isActive (IDX first) = true) : QOut Φ0 E Φ s f first (s.quotients f first h) := by
  have C := qctx_of_fi hI
  have hq0 := firstFactor_qli C { s with marks := .empty, arena := {}, stats := Counters.empty } rfl h.marks hm f
    hF first hA
  unfold Solver.quotients
  dsimp only
  split
  · have hl := quotientLoop_qli C { s with marks := .empty, arena := {}, stats := Counters.empty } rfl rfl h.marks
      (f.firstFactor { s with marks := .empty, arena := {}, stats := Counters.empty } ⟨s.marks, s.arena, s.stats⟩
        first).2.1
      (f.firstFactor { s with marks := .empty, arena := {}, stats := Counters.empty } ⟨s.marks, s.arena, s.stats⟩
        first).2.2
      ⟨fun v hv => by rw [firstFactor_marks]; exact h.marks v hv, hq0.counted, by rw [hq0.fa.1]; exact h.initial⟩ hq0
    generalize Factoring.quotientLoop _ _ _ _ = L at hl ⊢
    obtain ⟨F, W⟩ := L
    dsimp only at hl ⊢
    have hb := bestQuotient_lt F 0 1 none 0 (fun q e => by cases e)
    generalize Factoring.bestQuotient F 0 1 none 0 = B at hb ⊢
    obtain ⟨q, red⟩ := B
    dsimp only at hb ⊢
    refine qout_of_qli hI C F W _ hl (fun q' e => ?_)
    split at e
    · exact hb q' e
    · cases e
  · exact qout_of_qli hI C _ _ none hq0 (fun q e => by cases e)

/-! ### `release_quotients` -/

theorem clearFactorsLoop_size (qs : Array Quotient) (i : Nat) (marks : ByteArray) :
    (Factoring.clearFactorsLoop qs i marks).size = marks.size := by
  fun_induction Factoring.clearFactorsLoop qs i marks with
  | case1 i marks hi ih => rw [ih]; simp
  | case2 => rfl

theorem clearFactorsLoop_zero (qs : Array Quotient) (i : Nat) (marks : ByteArray) :
    ∀ j, (marks.get! j = 0 ∨ ∃ p, i ≤ p ∧ p < qs.size ∧ (qs[p]!).factor.toNat = j) →
      (Factoring.clearFactorsLoop qs i marks).get! j = 0 := by
  fun_induction Factoring.clearFactorsLoop qs i marks with
  | case1 i marks hi ih =>
    intro j hj
    apply ih
    rw [ByteArray.get!_set!]
    by_cases e : (qs[i]!).factor.toNat = j
    · left
      by_cases hl : (qs[i]!).factor.toNat < marks.size
      · rw [ite_eq_left ⟨e, hl⟩]
      · rw [ite_eq_right (fun h => hl h.2)]; exact ByteArray.get!_oob _ _ (by rw [← e]; exact hl)
    · rw [ite_eq_right (fun h => e h.1)]
      rcases hj with hj | ⟨p, hp1, hp2, hp3⟩
      · exact Or.inl hj
      · right
        refine ⟨p, ?_, hp2, hp3⟩
        rcases Nat.eq_or_lt_of_le hp1 with e' | e'
        · subst e'; exact absurd hp3 e
        · exact e'
  | case2 i marks hi =>
    intro j hj
    rcases hj with hj | ⟨p, hp1, hp2, _⟩
    · exact hj
    · omega

/-- `release_quotients` clears the marks of the factors. -/
theorem releaseMarks_spec (s : Solver) (f : Factoring)
    (hm : ∀ j, s.marks.get! j ≠ 0 → ∃ p < f.quotients.size, (f.quotients[p]!).factor.toNat = j) :
    (s.releaseMarks f).2 = { s with marks := (s.releaseMarks f).2.marks } ∧
    (s.releaseMarks f).2.marks.size = s.marks.size ∧ (∀ j, (s.releaseMarks f).2.marks.get! j = 0) ∧
    (s.releaseMarks f).1.quotients = #[] ∧ (s.releaseMarks f).1.counted = f.counted ∧
    (s.releaseMarks f).1.nounted = f.nounted ∧ (s.releaseMarks f).1.qlauses = f.qlauses ∧
    (s.releaseMarks f).1.initial = f.initial ∧ (s.releaseMarks f).1.allocated = f.allocated ∧
    (s.releaseMarks f).1.fresh = f.fresh := by
  refine ⟨rfl, clearFactorsLoop_size _ _ _, fun j => clearFactorsLoop_zero _ _ _ j ?_, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩
  by_cases e : s.marks.get! j = 0
  · exact Or.inl e
  · obtain ⟨p, hp, e'⟩ := hm j e
    exact Or.inr ⟨p, Nat.zero_le _, hp, e'⟩

/-! ### `flush_unmatched_clauses` -/

theorem shrink_get {α : Type} [Inhabited α] (a : Array α) {n k : Nat} (hk : k < n) (hn : n ≤ a.size) :
    (a.shrink n)[k]! = a[k]! := by
  have hs : (a.shrink n).size = n := by rw [Array.size_shrink]; omega
  rw [getElem!_pos (a.shrink n) k (by omega), getElem!_pos a k (by omega), Array.getElem_shrink]

theorem shrink_size {α : Type} (a : Array α) {n : Nat} (hn : n ≤ a.size) : (a.shrink n).size = n := by
  rw [Array.size_shrink]; omega

theorem mono_ge (a : Array Nat) (n : Nat) (h : ∀ k k', k < k' → k' < n → a[k]! < a[k']!) :
    ∀ k < n, k ≤ a[k]! := by
  intro k
  induction k with
  | zero => intro _; omega
  | succ k ih => intro hk; have := ih (by omega); have := h k (k + 1) (by omega) hk; omega

theorem nodup_of_inj {α : Type} [Inhabited α] {a : Array α}
    (h : ∀ i j, i < a.size → j < a.size → a[i]! = a[j]! → i = j) : a.toList.Nodup := by
  rw [List.nodup_iff_eq_of_getElem_eq]
  intro i j hi hj e
  simp only [Array.length_toList] at hi hj
  apply h i j hi hj
  rw [getElem!_pos a i hi, getElem!_pos a j hj]
  simpa using e

/-- The copying loop of `flush_unmatched_clauses`: the clauses (and, unless the quotient is the first,
  the matched positions) before `n` are those at the positions `qm`; `qm[k] ≥ k`, so no position is
  read after it is written. -/
theorem flushLoop_q (qm : Array Nat) (b : Bool) (n : Nat) (P : Quotient) (hge : ∀ k < n, k ≤ qm[k]!)
    (hn : n ≤ P.clauses.size) (hmn : b = false → n ≤ P.matched.size) (i : Nat) (cur : Quotient) :
    i ≤ n → cur.factor = P.factor → cur.clauses.size = P.clauses.size → cur.matched.size = P.matched.size →
    (∀ k, cur.clauses[k]! = if k < i then P.clauses[qm[k]!]! else P.clauses[k]!) →
    (∀ k, cur.matched[k]! = if b = false ∧ k < i then P.matched[qm[k]!]! else P.matched[k]!) →
    (Factoring.flushLoop qm b n i cur).factor = P.factor ∧
    (Factoring.flushLoop qm b n i cur).clauses.size = P.clauses.size ∧
    (Factoring.flushLoop qm b n i cur).matched.size = P.matched.size ∧
    (∀ k, (Factoring.flushLoop qm b n i cur).clauses[k]! = if k < n then P.clauses[qm[k]!]! else P.clauses[k]!) ∧
    (∀ k, (Factoring.flushLoop qm b n i cur).matched[k]! =
      if b = false ∧ k < n then P.matched[qm[k]!]! else P.matched[k]!) := by
  fun_induction Factoring.flushLoop qm b n i cur with
  | case1 i cur hi j cur1 ih =>
    intro hin h1 h2 h3 h4 h5
    have hj : i ≤ qm[i]! := hge i hi
    have hc1 : cur1.factor = cur.factor ∧ cur1.clauses = cur.clauses ∧ cur1.matched.size = P.matched.size ∧
        ∀ k, cur1.matched[k]! = if b = false ∧ k < i + 1 then P.matched[qm[k]!]! else P.matched[k]! := by
      simp only [cur1, j]
      cases b
      · rw [dite_eq_left (show (!false) = true from rfl)]
        refine ⟨rfl, rfl, by simp only [Array.size_set!]; exact h3, fun k => ?_⟩
        have hiM : i < cur.matched.size := by rw [h3]; have := hmn rfl; omega
        dsimp only
        have hv : cur.matched[qm[i]!]! = P.matched[qm[i]!]! := by
          rw [h5, ite_eq_right (fun h => absurd h.2 (by omega))]
        rw [set_get _ hiM, hv]
        by_cases e : i = k
        · subst e; rw [ite_eq_left rfl, ite_eq_left ⟨rfl, by omega⟩]
        · rw [ite_eq_right e, h5 k]
          by_cases e2 : k < i
          · rw [ite_eq_left ⟨rfl, e2⟩, ite_eq_left ⟨rfl, by omega⟩]
          · rw [ite_eq_right (fun h => e2 h.2), ite_eq_right (fun h => absurd h.2 (by omega))]
      · rw [dite_eq_right (show ¬ (!true) = true by decide)]
        refine ⟨rfl, rfl, h3, fun k => ?_⟩
        rw [h5 k, ite_eq_right (fun h => by cases h.1), ite_eq_right (fun h => by cases h.1)]
    obtain ⟨c1, c2, c3, c4⟩ := hc1
    apply ih (by omega) (by rw [c1]; exact h1) (by simp [c2, h2]) c3 _ c4
    intro k
    have hiC : i < cur1.clauses.size := by rw [c2, h2]; omega
    have hv : cur.clauses[qm[i]!]! = P.clauses[qm[i]!]! := by rw [h4, ite_eq_right (by omega)]
    rw [set_get _ hiC, c2, hv]
    by_cases e : i = k
    · subst e; rw [ite_eq_left rfl, ite_eq_left (by omega)]
    · rw [ite_eq_right e, h4 k]
      by_cases e2 : k < i
      · rw [ite_eq_left e2, ite_eq_left (by omega)]
      · rw [ite_eq_right e2, ite_eq_right (by omega)]
  | case2 i cur hi =>
    intro hin h1 h2 h3 h4 h5
    have : i = n := by omega
    subst this
    exact ⟨h1, h2, h3, h4, h5⟩

/-- `flush_unmatched_clauses` for the quotient `p + 1` replaces the quotient `p` by its clauses (and
  matched positions) at the positions matched by the quotient `p + 1`. -/
theorem flushUnmatched_q (f : Factoring) (p : Nat)
    (hge : ∀ k < (f.quotients[p + 1]!).clauses.size, k ≤ (f.quotients[p + 1]!).matched[k]!)
    (hn : (f.quotients[p + 1]!).clauses.size ≤ (f.quotients[p]!).clauses.size)
    (hmn : p ≠ 0 → (f.quotients[p + 1]!).clauses.size ≤ (f.quotients[p]!).matched.size) :
    ∃ P' : Quotient, (f.flushUnmatched (p + 1)).quotients = f.quotients.set! p P' ∧
      P'.factor = (f.quotients[p]!).factor ∧ P'.clauses.size = (f.quotients[p + 1]!).clauses.size ∧
      (∀ k < (f.quotients[p + 1]!).clauses.size,
        P'.clauses[k]! = (f.quotients[p]!).clauses[(f.quotients[p + 1]!).matched[k]!]!) ∧
      (p ≠ 0 → P'.matched.size = (f.quotients[p + 1]!).clauses.size ∧ ∀ k < (f.quotients[p + 1]!).clauses.size,
        P'.matched[k]! = (f.quotients[p]!).matched[(f.quotients[p + 1]!).matched[k]!]!) := by
  unfold Factoring.flushUnmatched
  dsimp only
  rw [Nat.add_sub_cancel]
  obtain ⟨r1, r2, r3, r4, r5⟩ := flushLoop_q (f.quotients[p + 1]!).matched (p == 0)
    (f.quotients[p + 1]!).clauses.size (f.quotients[p]!) hge hn (fun h => hmn (by simpa using h)) 0
    (f.quotients[p]!) (Nat.zero_le _) rfl rfl rfl (fun k => by simp) (fun k => by simp)
  generalize Factoring.flushLoop _ _ _ _ _ = R at r1 r2 r3 r4 r5 ⊢
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · split <;> exact r1
  · split <;> exact shrink_size _ (by rw [r2]; exact hn)
  · intro k hk
    have e : (if (!(p == 0)) = true then { R with matched := R.matched.shrink (f.quotients[p + 1]!).clauses.size }
        else R).clauses = R.clauses := by split <;> rfl
    dsimp only
    rw [shrink_get _ hk (by rw [e, r2]; exact hn), e, r4 k, ite_eq_left hk]
  · intro hp
    have hb : (p == 0) = false := by simpa using hp
    have e : (if (!(p == 0)) = true then { R with matched := R.matched.shrink (f.quotients[p + 1]!).clauses.size }
        else R) = { R with matched := R.matched.shrink (f.quotients[p + 1]!).clauses.size } := by
      rw [hb]; rfl
    rw [e]
    dsimp only
    refine ⟨shrink_size _ (by rw [r3]; exact hmn hp), fun k hk => ?_⟩
    rw [shrink_get _ hk (by rw [r3]; exact hmn hp), r5 k, ite_eq_left ⟨hb, hk⟩]

/-- The quotients `qs'` during `flush_unmatched_clauses` down to the quotient `p` of the matrix up to
  `q`, from the quotients `qs` of the state `u`: the quotients before `p` unchanged, the quotient `p`
  still matched against the previous one, the quotients from `p` to `q` aligned. -/
structure FlJ (u : Solver) (qs qs' : Array Quotient) (q p : Nat) : Prop where
  pq : p ≤ q
  qlt : q < qs.size
  size : qs'.size = qs.size
  fac : ∀ r < qs.size, (qs'[r]!).factor = (qs[r]!).factor
  low : ∀ r < p, qs'[r]! = qs[r]!
  pmsize : 0 < p → (qs'[p]!).matched.size = (qs'[p]!).clauses.size
  pmlt : 0 < p → ∀ k < (qs'[p]!).matched.size, (qs'[p]!).matched[k]! < (qs[p - 1]!).clauses.size
  pmmono : 0 < p → ∀ k k', k < k' → k' < (qs'[p]!).matched.size →
    (qs'[p]!).matched[k]! < (qs'[p]!).matched[k']!
  prs : 0 < p → ∀ k < (qs'[p]!).clauses.size,
    RSame u (qs[p - 1]!).factor (qs[p - 1]!).clauses[(qs'[p]!).matched[k]!]! (qs'[p]!).factor (qs'[p]!).clauses[k]!
  msz : ∀ r, p ≤ r → r ≤ q → (qs'[r]!).clauses.size = (qs'[q]!).clauses.size
  mrs : ∀ r, p ≤ r → r < q → ∀ k < (qs'[q]!).clauses.size,
    RSame u (qs'[r]!).factor (qs'[r]!).clauses[k]! (qs'[r + 1]!).factor (qs'[r + 1]!).clauses[k]!
  mem : ∀ r ≤ q, ∀ w ∈ (qs'[r]!).clauses.toList, w ∈ (u.watchesOf (qs'[r]!).factor).data.toList
  nodup : ∀ r ≤ q, (qs'[r]!).clauses.toList.Nodup

theorem FlJ.init {u : Solver} {qs : Array Quotient} (hq : QM u qs) {q : Nat} (hlt : q < qs.size) :
    FlJ u qs qs q q :=
  ⟨Nat.le_refl q, hlt, rfl, fun _ _ => rfl, fun _ _ => rfl, fun h => hq.msize q h hlt, fun h => hq.mlt q h hlt,
    fun h => hq.mmono q h hlt, fun h => hq.rs q h hlt, fun r h1 h2 => by rw [show r = q by omega],
    fun r h1 h2 => absurd h2 (by omega), fun r hr => hq.mem r (by omega), fun r hr => hq.nodup r (by omega)⟩

theorem FlJ.mx {u : Solver} {qs qs' : Array Quotient} {q : Nat} (h : FlJ u qs qs' q 0) (hq : QM u qs) : Mx u qs' q :=
  ⟨by rw [h.size]; exact h.qlt, fun p hp => h.msz p (Nat.zero_le _) hp, h.mem, h.nodup,
    fun p hp p' hp' e => hq.fdist p (by have := h.qlt; omega) p' (by have := h.qlt; omega)
      (by rw [← h.fac p (by have := h.qlt; omega), ← h.fac p' (by have := h.qlt; omega)]; exact e),
    fun p hp => by rw [h.fac p (by have := h.qlt; omega)]; exact hq.act p (by have := h.qlt; omega),
    fun p hp => h.mrs p (Nat.zero_le _) hp⟩

theorem FlJ.step {u : Solver} {qs : Array Quotient} (hq : QM u qs) {f : Factoring} {q p : Nat}
    (h : FlJ u qs f.quotients q (p + 1)) : FlJ u qs (f.flushUnmatched (p + 1)).quotients q p := by
  have hpq := h.pq
  have hql := h.qlt
  have hsz := h.size
  have hP : f.quotients[p]! = qs[p]! := h.low p (by omega)
  have hms := h.pmsize (by omega)
  have hmlt := h.pmlt (by omega)
  have hmm := h.pmmono (by omega)
  have hprs := h.prs (by omega)
  simp only [Nat.add_sub_cancel] at hmlt hprs
  have hge := mono_ge (f.quotients[p + 1]!).matched (f.quotients[p + 1]!).clauses.size
    (fun k k' hkk hk' => hmm k k' hkk (by rw [hms]; exact hk'))
  have hn : (f.quotients[p + 1]!).clauses.size ≤ (f.quotients[p]!).clauses.size := by
    rw [hP]
    rcases Nat.eq_zero_or_pos (f.quotients[p + 1]!).clauses.size with e | e
    · rw [e]; exact Nat.zero_le _
    · have := hge _ (Nat.sub_lt e Nat.one_pos)
      have := hmlt _ (by rw [hms]; exact Nat.sub_lt e Nat.one_pos)
      omega
  have hPm : 0 < p → (qs[p]!).matched.size = (qs[p]!).clauses.size := fun h0 => hq.msize p h0 (by omega)
  have hmn : p ≠ 0 → (f.quotients[p + 1]!).clauses.size ≤ (f.quotients[p]!).matched.size := by
    intro hp0; rw [hP, hPm (by omega)]; rw [hP] at hn; exact hn
  obtain ⟨P', e, f1, f2, f3, f4⟩ := flushUnmatched_q f p hge hn hmn
  rw [hP] at f1 f3 f4
  rw [e]
  have hget : ∀ r, (f.quotients.set! p P')[r]! = if p = r then P' else f.quotients[r]! :=
    set_get _ (by omega) P'
  -- the positions of the new quotient `p`
  have hqm : ∀ k < (f.quotients[p + 1]!).clauses.size, (f.quotients[p + 1]!).matched[k]! < (qs[p]!).clauses.size :=
    fun k hk => hmlt k (by rw [hms]; exact hk)
  have hq1 : (f.quotients.set! p P')[p + 1]! = f.quotients[p + 1]! := by rw [hget, ite_eq_right (by omega)]
  have hqq : (f.quotients.set! p P')[q]! = f.quotients[q]! := by rw [hget, ite_eq_right (by omega)]
  refine ⟨by omega, hql, by simp [hsz], fun r hr => ?_, fun r hr => ?_, fun h0 => ?_, fun h0 k hk => ?_,
    fun h0 k k' hkk hk' => ?_, fun h0 k hk => ?_, fun r h1 h2 => ?_, fun r h1 h2 k hk => ?_, fun r hr w hw => ?_,
    fun r hr => ?_⟩
  · rw [hget]; split
    · rename_i e'; subst e'; rw [f1]
    · exact h.fac r hr
  · rw [hget, ite_eq_right (by omega)]; exact h.low r (by omega)
  · rw [hget, ite_eq_left rfl, f2]; exact (f4 (by omega)).1
  · rw [hget, ite_eq_left rfl] at hk ⊢
    rw [(f4 (by omega)).1] at hk
    rw [(f4 (by omega)).2 k hk]
    exact hq.mlt p h0 (by omega) _ (by rw [hPm h0]; exact hqm k hk)
  · rw [hget, ite_eq_left rfl] at hk' ⊢
    rw [(f4 (by omega)).1] at hk'
    rw [(f4 (by omega)).2 k (by omega), (f4 (by omega)).2 k' hk']
    exact hq.mmono p h0 (by omega) _ _ (hmm k k' hkk (by rw [hms]; exact hk')) (by rw [hPm h0]; exact hqm k' hk')
  · rw [hget, ite_eq_left rfl] at hk ⊢
    rw [f2] at hk
    rw [(f4 (by omega)).2 k hk, f1, f3 k hk]
    exact hq.rs p h0 (by omega) _ (hqm k hk)
  · rw [hqq]
    rcases Nat.eq_or_lt_of_le h1 with e' | e'
    · subst e'; rw [hget, ite_eq_left rfl, f2]; exact h.msz (p + 1) (Nat.le_refl _) hpq
    · rw [hget, ite_eq_right (by omega)]; exact h.msz r e' h2
  · rw [hqq] at hk
    rcases Nat.eq_or_lt_of_le h1 with e' | e'
    · subst e'
      rw [hq1, hget, ite_eq_left rfl, f1]
      have hk' : k < (f.quotients[p + 1]!).clauses.size := by rw [h.msz (p + 1) (Nat.le_refl _) hpq]; exact hk
      rw [f3 k hk']
      exact hprs k hk'
    · rw [hget, ite_eq_right (by omega), hget, ite_eq_right (by omega)]; exact h.mrs r e' h2 k hk
  · rw [hget] at hw ⊢
    split at hw
    · rename_i e'; subst e'
      rw [ite_eq_left rfl, f1]
      obtain ⟨k, hk, ek⟩ := mem_toList_get hw
      rw [f2] at hk
      rw [← ek, f3 k hk]
      have := h.mem p hr _ (get_mem (by rw [hP]; exact hqm k hk))
      rw [hP] at this; exact this
    · rename_i e'; rw [ite_eq_right e']; exact h.mem r hr w hw
  · rw [hget]; split
    · apply nodup_of_inj
      intro i j hi hj e'
      rw [f2] at hi hj
      rw [f3 i hi, f3 j hj] at e'
      have hnd := h.nodup p (by omega)
      rw [hP] at hnd
      have := nodup_get_inj hnd (hqm i hi) (hqm j hj) e'
      rcases Nat.lt_trichotomy i j with c | c | c
      · have := hmm i j c (by rw [hms]; exact hj); omega
      · exact c
      · have := hmm j i c (by rw [hms]; exact hi); omega
    · exact h.nodup r hr

/-- `flush_unmatched_clauses` down to the first quotient aligns the quotients up to `q`. -/
theorem flushAll_fj {u : Solver} {qs : Array Quotient} (hq : QM u qs) (q : Nat) :
    ∀ p (f : Factoring), FlJ u qs f.quotients q p →
      FlJ u qs (f.flushAll p).quotients q 0 ∧ (f.flushAll p).counted = f.counted ∧
      (f.flushAll p).nounted = f.nounted ∧ (f.flushAll p).qlauses = f.qlauses ∧
      (f.flushAll p).initial = f.initial ∧ (f.flushAll p).fresh = f.fresh
  | 0, _, h => ⟨h, rfl, rfl, rfl, rfl, rfl⟩
  | p + 1, f, h => flushAll_fj hq q p (f.flushUnmatched (p + 1)) (h.step hq)

/-- `flush_unmatched_clauses` from the quotient `q` gives the matrix of `q`. -/
theorem flushAll_mx {u : Solver} {f : Factoring} (hq : QM u f.quotients) {q : Nat} (hlt : q < f.quotients.size) :
    Mx u (f.flushAll q).quotients q ∧ (f.flushAll q).quotients.size = f.quotients.size ∧
    (∀ p < f.quotients.size, ((f.flushAll q).quotients[p]!).factor = (f.quotients[p]!).factor) ∧
    (f.flushAll q).counted = f.counted ∧ (f.flushAll q).nounted = f.nounted ∧
    (f.flushAll q).qlauses = f.qlauses ∧ (f.flushAll q).initial = f.initial ∧ (f.flushAll q).fresh = f.fresh := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := flushAll_fj hq q q f (FlJ.init hq hlt)
  exact ⟨h1.mx hq, h1.size, h1.fac, h2, h3, h4, h5, h6⟩

end Solver
end LeanKissat
