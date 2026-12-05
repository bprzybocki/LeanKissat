import LeanKissat.Proofs.Struct

/-!
# Arena layout

`LayoutFrom a r refs`: starting at ward `r`, the clauses `refs` follow each other without
gaps up to the end of the arena. A clause occupies `wardsOfClause (ext x)` wards, where the
extent `ext x` is its size, or for a clause shrunken by on-the-fly strengthening, the number of
literal slots up to and including the `INVALID_LIT` terminator after its literals
(`kissat_next_clause`). `TermOK` states that the terminator of a shrunken clause exists.

Consequences: the word ranges of distinct clauses are disjoint, so writes into one
clause's literals or header do not change any other clause, nor the chain itself.
-/

namespace LeanKissat
namespace Arena

/-! ### The extent of a clause -/

/-- `scanTerm` with a fuel bound (proof-only specification). -/
def actualWards.go (a : Arena) (p : Nat) : Nat → Nat
  | 0 => p
  | fuel + 1 => if a.words.get! p == INVALID_LIT then p + 1 else go a (p + 1) fuel

theorem scanTerm_eq (a : Arena) : ∀ (n p : Nat), a.words.size - p = n → a.scanTerm p = actualWards.go a p n := by
  intro n
  induction n with
  | zero =>
    intro p h
    rw [scanTerm, dite_eq_right (by omega)]; rfl
  | succ n ih =>
    intro p h
    rw [scanTerm, dite_eq_left (by omega), actualWards.go]
    split
    · rfl
    · exact ih (p + 1) (by omega)

theorem go_ge (a : Arena) : ∀ (fuel p : Nat), p ≤ actualWards.go a p fuel := by
  intro fuel
  induction fuel with
  | zero => intro p; simp [actualWards.go]
  | succ n ih =>
    intro p; unfold actualWards.go; split
    · omega
    · have := ih (p + 1); omega

/-- The scan stops at the first terminator, or after `fuel` words. -/
theorem go_spec (a : Arena) : ∀ (fuel p : Nat),
    (∀ j, p ≤ j → j + 1 < actualWards.go a p fuel → a.words.get! j ≠ INVALID_LIT) ∧
    (actualWards.go a p fuel = p + fuel ∧ (∀ j, p ≤ j → j < p + fuel → a.words.get! j ≠ INVALID_LIT) ∨
      (p < actualWards.go a p fuel ∧ a.words.get! (actualWards.go a p fuel - 1) = INVALID_LIT)) := by
  intro fuel
  induction fuel with
  | zero => intro p; simp only [actualWards.go]; exact ⟨fun j h1 h2 => by omega, Or.inl ⟨by omega, fun j h1 h2 => by omega⟩⟩
  | succ n ih =>
    intro p
    unfold actualWards.go
    split
    · rename_i h
      refine ⟨fun j h1 h2 => by omega, Or.inr ⟨by omega, ?_⟩⟩
      simp only [Nat.add_sub_cancel]; simpa using h
    · rename_i h
      obtain ⟨i1, i2⟩ := ih (p + 1)
      have hp : a.words.get! p ≠ INVALID_LIT := by simpa using h
      refine ⟨fun j h1 h2 => ?_, ?_⟩
      · by_cases e : j = p
        · rw [e]; exact hp
        · exact i1 j (by omega) h2
      · rcases i2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · left; refine ⟨by omega, fun j h1 h2 => ?_⟩
          by_cases e : j = p
          · rw [e]; exact hp
          · exact e2 j (by omega) (by omega)
        · right; exact ⟨by omega, e2⟩

/-- The scan depends only on the scanned words. -/
theorem go_congr (a b : Arena) : ∀ (fuel fuel' p : Nat),
    (∀ j, p ≤ j → j < actualWards.go a p fuel → b.words.get! j = a.words.get! j) →
    p < actualWards.go a p fuel → a.words.get! (actualWards.go a p fuel - 1) = INVALID_LIT →
    actualWards.go a p fuel - p ≤ fuel' → actualWards.go b p fuel' = actualWards.go a p fuel := by
  intro fuel
  induction fuel with
  | zero => intro fuel' p _ h; simp [actualWards.go] at h
  | succ n ih =>
    intro fuel' p hag hlt hterm hf
    cases fuel' with
    | zero =>
      exfalso
      have := go_ge a n (p + 1)
      unfold actualWards.go at hf
      by_cases hp : (a.words.get! p == INVALID_LIT) = true
      · rw [ite_eq_left hp] at hf; omega
      · rw [ite_eq_right hp] at hf; omega
    | succ m =>
      have hb : b.words.get! p = a.words.get! p := hag p (Nat.le_refl _) hlt
      unfold actualWards.go at hag hlt hterm hf ⊢
      by_cases hp : (a.words.get! p == INVALID_LIT) = true
      · rw [ite_eq_left hp] at hag hlt hterm hf ⊢
        rw [ite_eq_left (by rw [hb]; exact hp)]
      · rw [ite_eq_right hp] at hag hlt hterm hf ⊢
        rw [ite_eq_right (by rw [hb]; exact hp)]
        have hge := go_ge a n (p + 1)
        by_cases he : actualWards.go a (p + 1) n = p + 1
        · exfalso
          rw [he] at hterm; simp at hterm; exact hp (by simp [hterm])
        · exact ih m (p + 1) (fun j h1 h2 => hag j (by omega) h2) (by omega) hterm (by omega)

/-- The number of literal slots of the clause at `x` (up to and including the terminator of a
  shrunken clause). -/
def ext (a : Arena) (x : Ref) : Nat :=
  if a.shrunken x then
    actualWards.go a (litPos x 0 + (a.size x).toNat) (a.words.size - (litPos x 0 + (a.size x).toNat)) - litPos x 0
  else (a.size x).toNat

theorem size_le_ext (a : Arena) (x : Ref) : (a.size x).toNat ≤ a.ext x := by
  unfold ext; split
  · have := go_ge a (a.words.size - (litPos x 0 + (a.size x).toNat)) (litPos x 0 + (a.size x).toNat); omega
  · exact Nat.le_refl _

theorem ext_of_not_shrunken (a : Arena) (x : Ref) (h : a.shrunken x = false) : a.ext x = (a.size x).toNat := by
  unfold ext; rw [h]; rfl

theorem actualWards_eq_ext (a : Arena) (x : Ref) : a.actualWards x = wardsOfClause (a.ext x) := by
  unfold actualWards ext wardsOfClause litPos base
  dsimp only
  rw [scanTerm_eq a _ _ rfl]
  split
  · have := go_ge a (a.words.size - (4 * x.toNat + 3 + 0 + (a.size x).toNat)) (4 * x.toNat + 3 + 0 + (a.size x).toNat)
    omega
  · omega

/-- The terminator of a shrunken clause exists inside the arena. -/
def TermOK (a : Arena) (x : Ref) : Prop :=
  a.shrunken x = true → (a.size x).toNat < a.ext x ∧ litPos x (a.ext x - 1) < a.words.size ∧
    a.words.get! (litPos x (a.ext x - 1)) = INVALID_LIT

theorem termOK_of_not_shrunken (a : Arena) (x : Ref) (h : a.shrunken x = false) : a.TermOK x :=
  fun e => by rw [h] at e; exact absurd e (by decide)

/-- The extent depends on the header, the size and the words after the literals. -/
theorem ext_congr {a b : Arena} {x : Ref} (h0 : b.shrunken x = a.shrunken x) (h2 : b.size x = a.size x)
    (ht : a.TermOK x)
    (htail : ∀ j, (a.size x).toNat ≤ j → j < a.ext x → b.words.get! (litPos x j) = a.words.get! (litPos x j)) :
    b.ext x = a.ext x ∧ b.TermOK x := by
  have hsh : b.shrunken x = a.shrunken x := h0
  cases hs : a.shrunken x with
  | false =>
    have hsb : b.shrunken x = false := by rw [hsh, hs]
    rw [ext_of_not_shrunken b x hsb, ext_of_not_shrunken a x hs, h2]
    exact ⟨rfl, termOK_of_not_shrunken b x hsb⟩
  | true =>
    have hsb : b.shrunken x = true := by rw [hsh, hs]
    obtain ⟨t1, t2, t3⟩ := ht hs
    have hbt : b.words.get! (litPos x (a.ext x - 1)) = INVALID_LIT := (htail _ (by omega) (by omega)).trans t3
    have hbin : litPos x (a.ext x - 1) < b.words.size := by
      rcases Nat.lt_or_ge (litPos x (a.ext x - 1)) b.words.size with hc | hc
      · exact hc
      · rw [U32Vec.get!_eq, dite_eq_right (by omega)] at hbt; exact absurd hbt (by decide)
    have eA : a.ext x = actualWards.go a (litPos x 0 + (a.size x).toNat)
        (a.words.size - (litPos x 0 + (a.size x).toNat)) - litPos x 0 := by unfold ext; rw [hs]; rfl
    have hge := go_ge a (a.words.size - (litPos x 0 + (a.size x).toNat)) (litPos x 0 + (a.size x).toNat)
    generalize hG : actualWards.go a (litPos x 0 + (a.size x).toNat) (a.words.size - (litPos x 0 + (a.size x).toNat)) = G at eA hge
    have hG' : actualWards.go b (litPos x 0 + (b.size x).toNat) (b.words.size - (litPos x 0 + (b.size x).toNat)) = G := by
      rw [h2, ← hG]
      apply go_congr a b
      · intro j h1 h2'
        have hj : j = litPos x (j - litPos x 0) := by unfold litPos at *; omega
        rw [hj]; apply htail <;> (unfold litPos at *; rw [hG] at h2'; omega)
      · rw [hG]; unfold litPos at *; omega
      · rw [hG]
        have : litPos x (a.ext x - 1) = G - 1 := by unfold litPos at *; omega
        rw [← this]; exact t3
      · rw [hG]; unfold litPos at *; omega
    have eB : b.ext x = a.ext x := by rw [eA]; unfold ext; simp only [hsb, ite_true, hG']
    refine ⟨eB, fun _ => ⟨by rw [eB, h2]; exact t1, by rw [eB]; omega, ?_⟩⟩
    rw [eB, ← t3]
    have := htail (a.ext x - 1) (by omega) (by omega)
    exact this

/-- Exact layout of the clause chain from `r`. -/
def LayoutFrom (a : Arena) : Ref → List Ref → Prop
  | r, [] => r.toNat = a.sizeWards
  | r, r' :: rs => r' = r ∧ r.toNat < a.sizeWards ∧ a.TermOK r ∧
      (a.nextClause r).toNat = r.toNat + wardsOfClause (a.ext r) ∧
      LayoutFrom a (a.nextClause r) rs

/-- The arena layout invariant. -/
structure Layout (a : Arena) : Prop where
  chain : LayoutFrom a 0 (a.chain 0 a.sizeWards)
  mult4 : a.words.size = 4 * a.sizeWards
  bound : a.sizeWards ≤ 2 ^ 31

theorem wardsOfClause_pos (n : Nat) : 1 ≤ wardsOfClause n := by
  unfold wardsOfClause; omega

theorem wardsOfClause_fits (n : Nat) : 3 + n ≤ 4 * wardsOfClause n := by
  unfold wardsOfClause; omega

theorem wardsOfClause_mono {a b : Nat} (h : a ≤ b) : wardsOfClause a ≤ wardsOfClause b := by
  unfold wardsOfClause; omega

/-- The literals of a clause fit in its wards. -/
theorem fits_ext (a : Arena) (x : Ref) : 3 + (a.size x).toNat ≤ 4 * wardsOfClause (a.ext x) := by
  have := wardsOfClause_fits (a.ext x); have := size_le_ext a x; omega

/-- The extent of a clause fits in its wards. -/
theorem fits_ext' (a : Arena) (x : Ref) : 3 + a.ext x ≤ 4 * wardsOfClause (a.ext x) := wardsOfClause_fits _

theorem LayoutFrom.le_end {a : Arena} :
    ∀ {r : Ref} {refs : List Ref}, LayoutFrom a r refs → r.toNat ≤ a.sizeWards := by
  intro r refs h
  cases refs with
  | nil => simp [LayoutFrom] at h; omega
  | cons r' rs => obtain ⟨_, hlt, _⟩ := h; omega

/-- Every clause of an exact chain fits in its wards and lies inside the arena. -/
theorem LayoutFrom.mem_bounds {a : Arena} :
    ∀ {r : Ref} {refs : List Ref}, LayoutFrom a r refs → ∀ x ∈ refs,
      r.toNat ≤ x.toNat ∧ x.toNat + wardsOfClause (a.ext x) ≤ a.sizeWards := by
  intro r refs
  induction refs generalizing r with
  | nil => intro _ x hx; simp at hx
  | cons r' rs ih =>
    intro h x hx
    obtain ⟨rfl, hlt, _, hnext, hrest⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨Nat.le_refl _, ?_⟩
      have := LayoutFrom.le_end hrest
      omega
    · have ⟨h1, h2⟩ := ih hrest x hx
      exact ⟨by omega, h2⟩

/-- Distinct clauses of an exact chain occupy disjoint ward ranges. -/
theorem LayoutFrom.disjoint {a : Arena} :
    ∀ {r : Ref} {refs : List Ref}, LayoutFrom a r refs → ∀ x ∈ refs, ∀ y ∈ refs, x ≠ y →
      x.toNat + wardsOfClause (a.ext x) ≤ y.toNat ∨
      y.toNat + wardsOfClause (a.ext y) ≤ x.toNat := by
  intro r refs
  induction refs generalizing r with
  | nil => intro _ x hx; simp at hx
  | cons r' rs ih =>
    intro h x hx y hy hxy
    obtain ⟨rfl, hlt, _, hnext, hrest⟩ := h
    rcases List.mem_cons.mp hx with ex | hx' <;> rcases List.mem_cons.mp hy with ey | hy'
    · exact absurd (ex.trans ey.symm) hxy
    · subst ex; left; have := (LayoutFrom.mem_bounds hrest y hy').1; omega
    · subst ey; right; have := (LayoutFrom.mem_bounds hrest x hx').1; omega
    · exact ih hrest x hx' y hy' hxy

theorem LayoutFrom.termOK {a : Arena} :
    ∀ {r : Ref} {refs : List Ref}, LayoutFrom a r refs → ∀ x ∈ refs, a.TermOK x := by
  intro r refs
  induction refs generalizing r with
  | nil => intro _ x hx; simp at hx
  | cons r' rs ih =>
    intro hl x hx
    obtain ⟨rfl, _, hsh, _, hrest⟩ := hl
    rcases List.mem_cons.mp hx with ex | hx'
    · subst ex; exact hsh
    · exact ih hrest x hx'

theorem Layout.mem_bounds {a : Arena} (h : a.Layout) {x : Ref} (hx : x ∈ a.chain 0 a.sizeWards) :
    x.toNat + wardsOfClause (a.ext x) ≤ a.sizeWards :=
  (h.chain.mem_bounds x hx).2

theorem Layout.disjoint {a : Arena} (h : a.Layout) {x y : Ref}
    (hx : x ∈ a.chain 0 a.sizeWards) (hy : y ∈ a.chain 0 a.sizeWards) (hxy : x ≠ y) :
    x.toNat + wardsOfClause (a.ext x) ≤ y.toNat ∨
    y.toNat + wardsOfClause (a.ext y) ≤ x.toNat :=
  h.chain.disjoint x hx y hy hxy

theorem Layout.termOK {a : Arena} (h : a.Layout) {x : Ref} (hx : x ∈ a.chain 0 a.sizeWards) : a.TermOK x :=
  h.chain.termOK x hx

end Arena
end LeanKissat

namespace LeanKissat
namespace Arena

theorem actualWards_of_not_shrunken (a : Arena) (r : Ref) (h : a.shrunken r = false) :
    a.actualWards r = wardsOfClause (a.size r).toNat := by
  rw [actualWards_eq_ext, ext_of_not_shrunken a r h]

theorem nextClause_congr {a b : Arena} {r : Ref} (h : a.ext r = b.ext r) : a.nextClause r = b.nextClause r := by
  unfold nextClause; rw [actualWards_eq_ext, actualWards_eq_ext, h]

/-- Two arenas agreeing on the size and on the extents of the clauses of a chain have the
  same chain. -/
theorem chain_congr {a b : Arena} (hs : a.sizeWards = b.sizeWards) :
    ∀ (fuel : Nat) (r : Ref), (∀ x ∈ a.chain r fuel, a.ext x = b.ext x) →
    a.chain r fuel = b.chain r fuel := by
  intro fuel
  induction fuel with
  | zero => intro r _; rfl
  | succ n ih =>
    intro r h
    unfold chain
    by_cases hr : r.toNat < a.sizeWards
    · have hr' : r.toNat < b.sizeWards := by omega
      simp only [hr, hr', ite_true]
      have hmem : r ∈ a.chain r (n + 1) := by unfold chain; simp [hr]
      have hnext : a.nextClause r = b.nextClause r := nextClause_congr (h r hmem)
      rw [hnext, ih (b.nextClause r)]
      intro x hx
      apply h x
      unfold chain; simp only [hr, ite_true]; rw [hnext]; exact List.mem_cons_of_mem _ hx
    · have hr' : ¬ r.toNat < b.sizeWards := by omega
      simp [hr, hr']

end Arena
end LeanKissat

namespace LeanKissat
namespace Arena

theorem layoutFrom_congr {a b : Arena} (hs : a.sizeWards = b.sizeWards) :
    ∀ (refs : List Ref) (r : Ref), (∀ x ∈ refs, a.ext x = b.ext x ∧ (a.TermOK x → b.TermOK x)) →
    LayoutFrom a r refs → LayoutFrom b r refs := by
  intro refs
  induction refs with
  | nil => intro r _ h; simp [LayoutFrom] at *; omega
  | cons r' rs ih =>
    intro r hagree h
    obtain ⟨rfl, hlt, hsh, hnext, hrest⟩ := h
    obtain ⟨h2, ht⟩ := hagree r' (List.mem_cons_self ..)
    have hn : a.nextClause r' = b.nextClause r' := nextClause_congr h2
    refine ⟨rfl, by omega, ht hsh, by rw [← hn, hnext, h2], ?_⟩
    rw [← hn]
    exact ih _ (fun x hx => hagree x (List.mem_cons_of_mem _ hx)) hrest

/-- The extent of a clause in the tail region of the clause words. -/
def InTail (a : Arena) (x : Ref) (j : Nat) : Prop := ∃ i, (a.size x).toNat ≤ i ∧ i < a.ext x ∧ j = litPos x i

/-- Facts about a single-word write into the arena that avoids all header words
  (`word0`, `size`) and the tails of chain clauses. -/
theorem layout_write {a : Arena} (h : a.Layout) (j : Nat) (v : UInt32)
    (hj : ∀ x ∈ a.chain 0 a.sizeWards, j ≠ base x ∧ j ≠ base x + 2 ∧ ¬ a.InTail x j) :
    let b : Arena := { words := a.words.set! j v }
    b.sizeWards = a.sizeWards ∧ b.chain 0 b.sizeWards = a.chain 0 a.sizeWards ∧ b.Layout ∧
    (∀ x ∈ a.chain 0 a.sizeWards, b.word0 x = a.word0 x ∧ b.size x = a.size x ∧ b.ext x = a.ext x) := by
  intro b
  have hsw : b.sizeWards = a.sizeWards := by simp [b, sizeWards]
  have hg : ∀ k, k ≠ j → b.words.get! k = a.words.get! k := by
    intro k hk; simp only [b, U32Vec.get!_set!]; rw [ite_eq_right (by intro e; exact hk e.1.symm)]
  have hagree : ∀ x ∈ a.chain 0 a.sizeWards, b.word0 x = a.word0 x ∧ b.size x = a.size x ∧
      b.ext x = a.ext x ∧ b.TermOK x := by
    intro x hx
    obtain ⟨n0, n2, nt⟩ := hj x hx
    have e0 : b.word0 x = a.word0 x := hg _ (Ne.symm n0)
    have e2 : b.size x = a.size x := hg _ (Ne.symm n2)
    obtain ⟨e3, e4⟩ := ext_congr (by unfold shrunken flag; rw [e0]) e2 (h.termOK hx)
      (fun i h1 h2 => hg _ (fun e => nt ⟨i, h1, h2, e.symm⟩))
    exact ⟨e0, e2, e3, e4⟩
  have hch : b.chain 0 b.sizeWards = a.chain 0 a.sizeWards := by
    rw [hsw]
    exact (chain_congr (by rw [hsw]) _ 0 (fun x hx => (hagree x hx).2.2.1.symm)).symm
  refine ⟨hsw, hch, ⟨?_, ?_, ?_⟩, fun x hx => ⟨(hagree x hx).1, (hagree x hx).2.1, (hagree x hx).2.2.1⟩⟩
  · rw [hch]
    exact layoutFrom_congr hsw.symm _ 0 (fun x hx => ⟨(hagree x hx).2.2.1.symm, fun _ => (hagree x hx).2.2.2⟩) h.chain
  · simp only [b, sizeWards, U32Vec.size_set!]; have := h.mult4; simp [sizeWards] at this ⊢; omega
  · rw [hsw]; exact h.bound

end Arena
end LeanKissat

namespace LeanKissat
namespace Arena

/-- Header and literal positions of a chain clause. -/
theorem lit_pos_ne_header {a : Arena} (h : a.Layout) {x0 x : Ref}
    (hx0 : x0 ∈ a.chain 0 a.sizeWards) (hx : x ∈ a.chain 0 a.sizeWards) {k : Nat}
    (hk : k < a.ext x0) :
    litPos x0 k ≠ base x ∧ litPos x0 k ≠ base x + 1 ∧ litPos x0 k ≠ base x + 2 := by
  unfold litPos base
  have hf0 := fits_ext' a x0
  by_cases e : x0 = x
  · subst e; omega
  · rcases h.disjoint hx0 hx e with h1 | h1
    · have := fits_ext' a x; omega
    · have := fits_ext' a x; omega

/-- Literal positions of distinct chain clauses differ. -/
theorem lit_pos_ne_lit {a : Arena} (h : a.Layout) {x0 x : Ref}
    (hx0 : x0 ∈ a.chain 0 a.sizeWards) (hx : x ∈ a.chain 0 a.sizeWards) (hne : x0 ≠ x)
    {k i : Nat} (hk : k < a.ext x0) (hi : i < a.ext x) :
    litPos x0 k ≠ litPos x i := by
  unfold litPos base
  have hf0 := fits_ext' a x0
  have hf := fits_ext' a x
  rcases h.disjoint hx0 hx hne with h1 | h1 <;> omega

/-- A literal of a chain clause is in no tail. -/
theorem lit_not_inTail {a : Arena} (h : a.Layout) {x0 x : Ref}
    (hx0 : x0 ∈ a.chain 0 a.sizeWards) (hx : x ∈ a.chain 0 a.sizeWards) {k : Nat}
    (hk : k < (a.size x0).toNat) : ¬ a.InTail x (litPos x0 k) := by
  rintro ⟨i, h1, h2, e⟩
  by_cases hne : x0 = x
  · subst hne; unfold litPos at e; omega
  · exact lit_pos_ne_lit h hx0 hx hne (by have := size_le_ext a x0; omega) h2 e

/-- A header word of a chain clause is in no tail. -/
theorem header_not_inTail {a : Arena} (h : a.Layout) {x0 x : Ref}
    (hx0 : x0 ∈ a.chain 0 a.sizeWards) (hx : x ∈ a.chain 0 a.sizeWards) {d : Nat} (hd : d < 3) :
    ¬ a.InTail x (base x0 + d) := by
  rintro ⟨i, h1, h2, e⟩
  have := lit_pos_ne_header h hx hx0 h2
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
  · exact this.1 (by rw [← e]; rfl)
  · exact this.2.1 e.symm
  · exact this.2.2 e.symm

/-- An arena that differs only in the header words `word0` of chain clauses, keeping their
  shrunken bits, has the same extents. -/
theorem ext_of_hdr {a b : Arena} (hl : a.Layout)
    (hother : ∀ j, (∀ x ∈ a.chain 0 a.sizeWards, j ≠ base x) → b.words.get! j = a.words.get! j)
    (hsh : ∀ x ∈ a.chain 0 a.sizeWards, b.shrunken x = a.shrunken x) :
    ∀ x ∈ a.chain 0 a.sizeWards, b.ext x = a.ext x ∧ b.TermOK x := by
  intro x hx
  have hfx := fits_ext' a x
  refine ext_congr (hsh x hx) (hother _ (fun y hy => ?_)) (hl.termOK hx)
    (fun i _ hi => hother _ (fun y hy => (lit_pos_ne_header hl hx hy hi).1))
  by_cases e : x = y
  · subst e; unfold base; omega
  · rcases hl.disjoint hx hy e with h1 | h1
    · unfold base; omega
    · have := fits_ext' a y; unfold base; omega

theorem chain_of_hdr {a b : Arena} (hl : a.Layout) (hw : b.words.size = a.words.size)
    (hother : ∀ j, (∀ x ∈ a.chain 0 a.sizeWards, j ≠ base x) → b.words.get! j = a.words.get! j)
    (hsh : ∀ x ∈ a.chain 0 a.sizeWards, b.shrunken x = a.shrunken x) :
    b.chain 0 b.sizeWards = a.chain 0 a.sizeWards ∧ b.Layout := by
  have hsw : b.sizeWards = a.sizeWards := by simp [sizeWards, hw]
  have hE := ext_of_hdr hl hother hsh
  have hch : b.chain 0 b.sizeWards = a.chain 0 a.sizeWards := by
    rw [hsw]; exact (chain_congr hsw.symm _ 0 (fun x hx => (hE x hx).1.symm)).symm
  refine ⟨hch, ⟨?_, by rw [hw, hsw]; exact hl.mult4, by rw [hsw]; exact hl.bound⟩⟩
  rw [hch]
  exact layoutFrom_congr hsw.symm _ 0 (fun x hx => ⟨(hE x hx).1.symm, fun _ => (hE x hx).2⟩) hl.chain

end Arena
end LeanKissat
