import LeanKissat.Proofs.OtfsDeduce
import LeanKissat.Proofs.ConflictLevel

/-!
# The arena effect of large on-the-fly strengthening

`large_on_the_fly_strengthen` moves the non-root literals after the two watches to the front
(`otfsFilter`), shrinks the clause, marks it shrunken with an `INVALID_LIT` terminator at the
old end (so the arena extent is unchanged), and moves a literal of the highest level to the
second watch position (`otfsHighest`).
-/

namespace LeanKissat
namespace Solver
open Arena

/-- The non-root literals at positions `[i, n)` of `ref`. -/
def ofl (s0 : Solver) (ref : Ref) (i n : Nat) : List Lit :=
  ((List.range' i (n - i)).map (s0.arena.lit ref)).filter (fun x => s0.level' x != 0)

theorem ofl_succ_root (s0 : Solver) (ref : Ref) {i n : Nat} (hi : i < n) (h0 : s0.level' (s0.arena.lit ref i) = 0) :
    ofl s0 ref i n = ofl s0 ref (i + 1) n := by
  unfold ofl
  rw [show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ, List.map_cons, List.filter_cons]
  simp [h0]

theorem ofl_succ (s0 : Solver) (ref : Ref) {i n : Nat} (hi : i < n) (h0 : s0.level' (s0.arena.lit ref i) ≠ 0) :
    ofl s0 ref i n = s0.arena.lit ref i :: ofl s0 ref (i + 1) n := by
  unfold ofl
  rw [show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ, List.map_cons, List.filter_cons]
  simp [h0]

theorem ofl_end (s0 : Solver) (ref : Ref) {i n : Nat} (hi : ¬ i < n) : ofl s0 ref i n = [] := by
  unfold ofl; rw [show n - i = 0 by omega]; rfl

theorem ofl_length_le (s0 : Solver) (ref : Ref) (i n : Nat) : (ofl s0 ref i n).length ≤ n - i := by
  unfold ofl
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem litPos_inj {ref : Ref} {a b : Nat} (h : litPos ref a = litPos ref b) : a = b := by
  unfold litPos at h; omega

/-- The literal loop of large strengthening. -/
theorem otfsFilter_spec (s0 : Solver) (ref : Ref) (irr : Bool) (n : Nat)
    (hn : litPos ref n ≤ s0.arena.words.size) :
    ∀ (t : Solver) (i m : Nat), m ≤ i → t.arena.words.size = s0.arena.words.size →
    (∀ k, i ≤ k → k < n → t.arena.lit ref k = s0.arena.lit ref k) → t.asg = s0.asg →
    let r := t.otfsFilter ref irr i n m
    r.2 = m + (ofl s0 ref i n).length ∧
    r.1.arena.words.size = s0.arena.words.size ∧
    (∀ j, (∀ k, m ≤ k → k < r.2 → j ≠ litPos ref k) → r.1.arena.words.get! j = t.arena.words.get! j) ∧
    (∀ k (hk : k < (ofl s0 ref i n).length), r.1.arena.lit ref (m + k) = (ofl s0 ref i n)[k]) ∧
    r.1 = { t with arena := r.1.arena, flags := r.1.flags, stats := r.1.stats } ∧
    actF r.1.flags = actF t.flags ∧
    (irr = false → r.1.flags = t.flags) := by
  intro t i m
  fun_induction otfsFilter t ref irr i n m with
  | case1 t i m hi other h0 ih =>
    intro hm hsz hlit hasg
    have hlo : other = s0.arena.lit ref i := hlit i (Nat.le_refl _) hi
    have h0' : s0.level' (s0.arena.lit ref i) = 0 := by
      rw [← hlo]; unfold level' at *; rw [← hasg]; simpa using h0
    rw [ofl_succ_root s0 ref hi h0']
    exact ih (by omega) hsz (fun k hk1 hk2 => hlit k (by omega) hk2) hasg
  | case2 t i m hi other h0 t1 t2 ih =>
    intro hm hsz hlit hasg
    have hlo : other = s0.arena.lit ref i := hlit i (Nat.le_refl _) hi
    have h0' : s0.level' (s0.arena.lit ref i) ≠ 0 := by
      rw [← hlo]; unfold level' at *; rw [← hasg]; simpa using h0
    have ht1a : t1.arena = t.arena.setLit ref m other := rfl
    have ht2 : t2.arena = t1.arena ∧ t2.asg = t1.asg ∧
        t2 = { t1 with flags := t2.flags, stats := t2.stats } ∧ actF t2.flags = actF t1.flags ∧
        (irr = false → t2.flags = t1.flags) := by
      show (if irr then t1.markAddedLiteral other else t1).arena = _ ∧ _
      cases irr
      · exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
      · exact ⟨markAddedLiteral_arena _ _, markAddedLiteral_asg _ _, rfl, actF_markAddedLiteral _ _,
          fun e => absurd e (by simp)⟩
    obtain ⟨e1, e2, e3, e4, e5⟩ := ht2
    have hmn : litPos ref m < s0.arena.words.size := by
      have := ofl_length_le s0 ref i n; unfold litPos at *; omega
    have hsz2 : t2.arena.words.size = s0.arena.words.size := by
      rw [e1, ht1a]; simp [setLit, hsz]
    have hlit2 : ∀ k, i + 1 ≤ k → k < n → t2.arena.lit ref k = s0.arena.lit ref k := by
      intro k hk1 hk2
      rw [e1, ht1a]; unfold Arena.lit Arena.setLit
      rw [U32Vec.get!_set!_ne _ _ _ _ (fun e => by have := litPos_inj e; omega)]
      exact hlit k (by omega) hk2
    have hasg2 : t2.asg = s0.asg := by rw [e2]; exact hasg
    obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := ih (by omega) hsz2 hlit2 hasg2
    rw [ofl_succ s0 ref hi h0']
    refine ⟨by rw [r1]; simp; omega, r2, fun j hj => ?_, fun k hk => ?_, ?_, ?_, ?_⟩
    · rw [r3 j (fun k hk1 hk2 => hj k (by omega) hk2), e1, ht1a]
      unfold Arena.setLit
      rw [U32Vec.get!_set!_ne _ _ _ _ (fun e => hj m (Nat.le_refl _) (by rw [r1]; omega) e.symm)]
    · cases k with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.add_zero]
        have := r3 (litPos ref m) (fun k hk1 _ e => by have := litPos_inj e; omega)
        unfold Arena.lit; rw [this, e1, ht1a]; unfold Arena.setLit
        rw [U32Vec.get!_set!_self _ _ _ (by rw [hsz]; exact hmn), hlo]; rfl
      | succ k =>
        simp only [List.getElem_cons_succ]
        rw [show m + (k + 1) = (m + 1) + k by omega]
        exact r4 k (by simpa using hk)
    · rw [r5]; rw [e3]
    · rw [r6, e4]
    · intro hirr; rw [r7 hirr, e5 hirr]
  | case3 t i m hi =>
    intro _ hsz _ _
    rw [ofl_end s0 ref hi]
    exact ⟨rfl, hsz, fun _ _ => rfl, fun k hk => absurd hk (by simp), rfl, rfl, fun _ => rfl⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-- The position of a literal of the highest level. -/
theorem otfsHighest_spec (s : Solver) (ref : Ref) (n : Nat) :
    ∀ (i pos : Nat) (lvl : UInt32), s.level' (s.arena.lit ref pos) = lvl →
    let h := s.otfsHighest ref i n pos lvl
    (h = pos ∨ (i ≤ h ∧ h < n)) ∧ lvl ≤ s.level' (s.arena.lit ref h) ∧
    ∀ k, i ≤ k → k < n → s.level' (s.arena.lit ref k) ≤ s.level' (s.arena.lit ref h) := by
  intro i pos lvl
  fun_induction otfsHighest s ref i n pos lvl with
  | case1 i pos lvl hi level hle ih =>
    intro hp
    obtain ⟨h1, h2, h3⟩ := ih hp
    refine ⟨h1.imp_right (fun h => ⟨by omega, h.2⟩), h2, fun k hk1 hk2 => ?_⟩
    by_cases e : k = i
    · subst e; exact UInt32.le_trans hle h2
    · exact h3 k (by omega) hk2
  | case2 i pos lvl hi level hle ih =>
    intro hp
    obtain ⟨h1, h2, h3⟩ := ih rfl
    have hlt : lvl < level := UInt32.not_le.mp hle
    refine ⟨?_, UInt32.le_trans (UInt32.le_of_lt hlt) h2, fun k hk1 hk2 => ?_⟩
    · rcases h1 with h1 | h1
      · right; rw [h1]; exact ⟨Nat.le_refl _, hi⟩
      · right; exact ⟨by omega, h1.2⟩
    · by_cases e : k = i
      · subst e; exact h2
      · exact h3 k (by omega) hk2
  | case3 i pos lvl hi =>
    intro hp
    exact ⟨Or.inl rfl, by rw [hp]; exact UInt32.le_refl _, fun k hk1 hk2 => absurd hk2 (by omega)⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Arena

/-- The scan finds the first terminator. -/
theorem go_find (a : Arena) : ∀ (fuel p q : Nat), p ≤ q → q < p + fuel →
    (∀ j, p ≤ j → j < q → a.words.get! j ≠ INVALID_LIT) → a.words.get! q = INVALID_LIT →
    actualWards.go a p fuel = q + 1 := by
  intro fuel
  induction fuel with
  | zero => intro p q _ h; omega
  | succ n ih =>
    intro p q hpq hq hne hinv
    unfold actualWards.go
    by_cases e : p = q
    · subst e; rw [ite_eq_left (by simpa using hinv)]
    · rw [ite_eq_right (by simpa using hne p (Nat.le_refl _) (by omega))]
      exact ih (p + 1) q (by omega) (by omega) (fun j h1 h2 => hne j (by omega) h2) hinv

/-- The extent of a shrunken clause with its terminator at slot `E - 1`. -/
theorem ext_shrunk {b : Arena} {x : Ref} {E : Nat} (hsh : b.shrunken x = true) (hlt : (b.size x).toNat < E)
    (hin : litPos x (E - 1) < b.words.size)
    (hne : ∀ k, (b.size x).toNat ≤ k → k < E - 1 → b.lit x k ≠ INVALID_LIT) (hinv : b.lit x (E - 1) = INVALID_LIT) :
    b.ext x = E ∧ b.TermOK x := by
  have hg : actualWards.go b (litPos x 0 + (b.size x).toNat) (b.words.size - (litPos x 0 + (b.size x).toNat)) =
      litPos x (E - 1) + 1 := by
    apply go_find
    · unfold litPos; omega
    · unfold litPos at *; omega
    · intro j h1 h2
      have := hne (j - litPos x 0) (by unfold litPos at *; omega) (by unfold litPos at *; omega)
      unfold Arena.lit at this
      rwa [show litPos x (j - litPos x 0) = j by unfold litPos at *; omega] at this
    · exact hinv
  have he : b.ext x = E := by
    unfold ext; rw [ite_eq_left hsh, hg]; unfold litPos; omega
  refine ⟨he, fun _ => ⟨by rw [he]; exact hlt, by rw [he]; exact hin, by rw [he]; exact hinv⟩⟩

/-- Words outside the clause `x` (header and literal slots) are unchanged. -/
def OutEq (a b : Arena) (x : Ref) : Prop :=
  ∀ j, (j < base x ∨ litPos x (a.ext x) ≤ j) → b.words.get! j = a.words.get! j

/-- Changing only the header and the literal slots of `x`, keeping its extent. -/
theorem shrink_layout {a b : Arena} (hl : a.Layout) {x0 : Ref} (hx0 : x0 ∈ a.chain 0 a.sizeWards)
    (hsz : b.words.size = a.words.size) (hout : OutEq a b x0) (hext : b.ext x0 = a.ext x0) (hterm : b.TermOK x0) :
    b.Layout ∧ b.sizeWards = a.sizeWards ∧ b.chain 0 b.sizeWards = a.chain 0 a.sizeWards ∧
    ∀ x ∈ a.chain 0 a.sizeWards, x ≠ x0 → b.word0 x = a.word0 x ∧ b.size x = a.size x ∧
      b.litsL x = a.litsL x ∧ b.searched x = a.searched x ∧ b.ext x = a.ext x ∧ b.TermOK x := by
  have hsw : b.sizeWards = a.sizeWards := by unfold sizeWards; rw [hsz]
  have hb0 := hl.mem_bounds hx0
  have hf0 := fits_ext' a x0
  -- words of other clauses are unchanged
  have hother : ∀ x ∈ a.chain 0 a.sizeWards, x ≠ x0 → ∀ j, 4 * x.toNat ≤ j →
      j < 4 * x.toNat + 4 * wardsOfClause (a.ext x) → b.words.get! j = a.words.get! j := by
    intro x hx hne j h1 h2
    apply hout
    rcases hl.disjoint hx hx0 hne with h | h
    · left; unfold base; omega
    · right; unfold litPos base; omega
  have hcl : ∀ x ∈ a.chain 0 a.sizeWards, x ≠ x0 → b.word0 x = a.word0 x ∧ b.size x = a.size x ∧
      b.litsL x = a.litsL x ∧ b.searched x = a.searched x ∧ b.ext x = a.ext x ∧ b.TermOK x := by
    intro x hx hne
    have hfx := fits_ext' a x
    have hsx := size_le_ext a x
    have hw := hother x hx hne
    have e0 : b.word0 x = a.word0 x := hw _ (by unfold base; omega) (by unfold base; omega)
    have e1 : b.searched x = a.searched x := hw _ (by unfold base; omega) (by unfold base; omega)
    have e2 : b.size x = a.size x := hw _ (by unfold base; omega) (by unfold base; omega)
    have e3 : b.litsL x = a.litsL x := by
      unfold litsL; rw [e2]
      apply List.map_congr_left; intro k hk; simp at hk
      exact hw _ (by unfold litPos base; omega) (by unfold litPos base; omega)
    obtain ⟨e4, e5⟩ := ext_congr (by unfold shrunken flag; rw [e0]) e2 (hl.termOK hx)
      (fun i _ hi => hw _ (by unfold litPos base; omega) (by unfold litPos base; omega))
    exact ⟨e0, e2, e3, e1, e4, e5⟩
  have hagree : ∀ x ∈ a.chain 0 a.sizeWards, a.ext x = b.ext x ∧ (a.TermOK x → b.TermOK x) := by
    intro x hx
    by_cases e : x = x0
    · subst e; exact ⟨hext.symm, fun _ => hterm⟩
    · obtain ⟨_, _, _, _, e4, e5⟩ := hcl x hx e; exact ⟨e4.symm, fun _ => e5⟩
  have hch : a.chain 0 a.sizeWards = b.chain 0 b.sizeWards := by
    rw [hsw]; exact chain_congr hsw.symm _ _ (fun x hx => (hagree x hx).1)
  refine ⟨⟨?_, by rw [hsz, hl.mult4, hsw], by rw [hsw]; exact hl.bound⟩, hsw, hch.symm, hcl⟩
  rw [← hch]
  exact layoutFrom_congr hsw.symm _ _ hagree hl.chain

end Arena
end LeanKissat

namespace LeanKissat
namespace Arena

/-- `b` differs from `a` only inside the header and the first `n` literal slots of `x`. -/
structure Diff (a b : Arena) (x : Ref) (n : Nat) : Prop where
  size : b.words.size = a.words.size
  out : ∀ j, (j < base x ∨ litPos x n ≤ j) → b.words.get! j = a.words.get! j

theorem Diff.refl (a : Arena) (x : Ref) (n : Nat) : Diff a a x n := ⟨rfl, fun _ _ => rfl⟩

theorem Diff.trans {a b c : Arena} {x : Ref} {n : Nat} (h1 : Diff a b x n) (h2 : Diff b c x n) : Diff a c x n :=
  ⟨h2.size.trans h1.size, fun j hj => (h2.out j hj).trans (h1.out j hj)⟩

theorem Diff.setLit (a : Arena) (x : Ref) (n i : Nat) (hi : i < n) (v : Lit) : Diff a (a.setLit x i v) x n :=
  ⟨by simp [Arena.setLit], fun j hj => by
    unfold Arena.setLit; rw [U32Vec.get!_set!_ne _ _ _ _ (by unfold litPos base at *; omega)]⟩

theorem Diff.setWord0 (a : Arena) (x : Ref) (n : Nat) (w : UInt32) : Diff a (a.setWord0 x w) x n :=
  ⟨by simp [Arena.setWord0], fun j hj => by
    unfold Arena.setWord0; rw [U32Vec.get!_set!_ne _ _ _ _ (by unfold litPos base at *; omega)]⟩

theorem Diff.setSize (a : Arena) (x : Ref) (n : Nat) (v : UInt32) : Diff a (a.setSize x v) x n :=
  ⟨by simp [Arena.setSize], fun j hj => by
    unfold Arena.setSize; rw [U32Vec.get!_set!_ne _ _ _ _ (by unfold litPos base at *; omega)]⟩

theorem Diff.setSearched (a : Arena) (x : Ref) (n : Nat) (v : UInt32) : Diff a (a.setSearched x v) x n :=
  ⟨by simp [Arena.setSearched], fun j hj => by
    unfold Arena.setSearched; rw [U32Vec.get!_set!_ne _ _ _ _ (by unfold litPos base at *; omega)]⟩

theorem Diff.outEq {a b : Arena} {x : Ref} {n : Nat} (h : Diff a b x n) (hn : n ≤ a.ext x) : OutEq a b x :=
  fun j hj => h.out j (by rcases hj with hj | hj; exact Or.inl hj; right; unfold litPos at *; omega)

/-! ### Reading after writes -/

theorem lit_setLit (a : Arena) (x : Ref) (i k : Nat) (v : Lit) (hi : litPos x i < a.words.size) :
    (a.setLit x i v).lit x k = if k = i then v else a.lit x k := by
  unfold Arena.lit Arena.setLit
  rw [U32Vec.get!_set!]
  by_cases e : k = i
  · subst e; simp [hi]
  · rw [ite_eq_right (fun h => e (litPos_inj' h.1).symm), ite_eq_right e]
where litPos_inj' {a b : Nat} (h : litPos x a = litPos x b) : a = b := by unfold litPos at h; omega

theorem lit_setWord0 (a : Arena) (x : Ref) (k : Nat) (w : UInt32) : (a.setWord0 x w).lit x k = a.lit x k := by
  unfold Arena.lit Arena.setWord0; rw [U32Vec.get!_set!_ne _ _ _ _ (by unfold litPos base; omega)]

theorem lit_setSize (a : Arena) (x : Ref) (k : Nat) (v : UInt32) : (a.setSize x v).lit x k = a.lit x k := by
  unfold Arena.lit Arena.setSize; rw [U32Vec.get!_set!_ne _ _ _ _ (by unfold litPos base; omega)]

theorem lit_setSearched (a : Arena) (x : Ref) (k : Nat) (v : UInt32) : (a.setSearched x v).lit x k = a.lit x k := by
  unfold Arena.lit Arena.setSearched; rw [U32Vec.get!_set!_ne _ _ _ _ (by unfold litPos base; omega)]

theorem size_setLit (a : Arena) (x : Ref) (i : Nat) (v : Lit) : (a.setLit x i v).size x = a.size x := by
  unfold Arena.size Arena.setLit; rw [U32Vec.get!_set!_ne _ _ _ _ (by unfold litPos base; omega)]

theorem word0_setLit (a : Arena) (x : Ref) (i : Nat) (v : Lit) : (a.setLit x i v).word0 x = a.word0 x := by
  unfold Arena.word0 Arena.setLit; rw [U32Vec.get!_set!_ne _ _ _ _ (by unfold litPos base; omega)]

theorem searched_setLit (a : Arena) (x : Ref) (i : Nat) (v : Lit) : (a.setLit x i v).searched x = a.searched x := by
  unfold Arena.searched Arena.setLit; rw [U32Vec.get!_set!_ne _ _ _ _ (by unfold litPos base; omega)]

theorem size_setWord0 (a : Arena) (x : Ref) (w : UInt32) : (a.setWord0 x w).size x = a.size x := by
  unfold Arena.size Arena.setWord0; rw [U32Vec.get!_set!_ne _ _ _ _ (by unfold base; omega)]

theorem searched_setWord0 (a : Arena) (x : Ref) (w : UInt32) : (a.setWord0 x w).searched x = a.searched x := by
  unfold Arena.searched Arena.setWord0; rw [U32Vec.get!_set!_ne _ _ _ _ (by unfold base; omega)]

theorem word0_setWord0 (a : Arena) (x : Ref) (w : UInt32) (h : base x < a.words.size) :
    (a.setWord0 x w).word0 x = w := by
  unfold Arena.word0 Arena.setWord0; rw [U32Vec.get!_set!_self _ _ _ h]

theorem word0_setSize (a : Arena) (x : Ref) (v : UInt32) : (a.setSize x v).word0 x = a.word0 x := by
  unfold Arena.word0 Arena.setSize; rw [U32Vec.get!_set!_ne _ _ _ _ (by unfold base; omega)]

theorem word0_setSearched (a : Arena) (x : Ref) (v : UInt32) : (a.setSearched x v).word0 x = a.word0 x := by
  unfold Arena.word0 Arena.setSearched; rw [U32Vec.get!_set!_ne _ _ _ _ (by unfold base; omega)]

theorem size_setSearched (a : Arena) (x : Ref) (v : UInt32) : (a.setSearched x v).size x = a.size x := by
  unfold Arena.size Arena.setSearched; rw [U32Vec.get!_set!_ne _ _ _ _ (by unfold base; omega)]

theorem size_setSize (a : Arena) (x : Ref) (v : UInt32) (h : base x + 2 < a.words.size) :
    (a.setSize x v).size x = v := by
  unfold Arena.size Arena.setSize; rw [U32Vec.get!_set!_self _ _ _ h]

theorem searched_setSearched (a : Arena) (x : Ref) (v : UInt32) (h : base x + 1 < a.words.size) :
    (a.setSearched x v).searched x = v := by
  unfold Arena.searched Arena.setSearched; rw [U32Vec.get!_set!_self _ _ _ h]

theorem searched_setSize (a : Arena) (x : Ref) (v : UInt32) : (a.setSize x v).searched x = a.searched x := by
  unfold Arena.searched Arena.setSize; rw [U32Vec.get!_set!_ne _ _ _ _ (by unfold base; omega)]

end Arena
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-! ### The steps of `largeOnTheFlyStrengthen` -/

def lgS1 (s : Solver) (ref : Ref) (lit : Lit) : Solver :=
  if s.arena.lit ref 0 == lit then
    { s with arena := (s.arena.setLit ref 0 (s.arena.lit ref 1)).setLit ref 1 (s.arena.lit ref 0) }
  else s

def lgS4 (s : Solver) (ref : Ref) (m : Nat) : Solver :=
  { s with arena := (s.arena.setSize ref (UInt32.ofNat m)).setSearched ref 2 }

def lgS5 (s : Solver) (ref : Ref) (m : Nat) : Solver :=
  if s.arena.redundant ref && (s.arena.glue ref).toNat ≥ m then s.promoteClause ref (UInt32.ofNat (m - 1)) else s

def lgS6 (s : Solver) (ref : Ref) (n : Nat) : Solver :=
  if !s.arena.shrunken ref then
    { s with arena := (s.arena.setShrunken ref true).setLit ref (n - 1) INVALID_LIT }
  else s

def lgS7 (s : Solver) (ref : Ref) (h : Nat) : Solver :=
  if h != 1 then
    { s with arena := (s.arena.setLit ref 1 (s.arena.lit ref h)).setLit ref h (s.arena.lit ref 1) }
  else s

def lgTail (s : Solver) (ref : Ref) : Solver :=
  let s := s.watchBlocking (s.arena.lit ref 1) (s.arena.lit ref 0) ref
  let ws := s.watchesOf (s.arena.lit ref 0)
  let pos := otfsFindWatch ws ref 0
  if pos < ws.size then s.modifyWatches (s.arena.lit ref 0) (·.set! pos (blockingWatch (s.arena.lit ref 1))) else s

theorem large_eq (s : Solver) (ref : Ref) (lit : Lit) :
    s.largeOnTheFlyStrengthen ref lit =
      let s2 := (lgS1 s ref lit).unwatchBlocking lit ref
      let n := (s2.arena.size ref).toNat
      let r := s2.otfsFilter ref (!s2.arena.redundant ref) 2 n 1
      let s6 := lgS6 (lgS5 (lgS4 r.1 ref r.2) ref r.2) ref n
      lgTail (lgS7 s6 ref (s6.otfsHighest ref 2 r.2 1 (s6.level' (s6.arena.lit ref 1)))) ref := rfl

end Solver
end LeanKissat

namespace LeanKissat
namespace Arena

/-- The header bits kept by clause strengthening: garbage, redundant and reason (`RClr`). -/
def grMask : UInt32 := ClauseHeader.garbageBit ||| ClauseHeader.redundantBit ||| ClauseHeader.reasonBit

theorem gr_reason {a b : Arena} {x : Ref} (h : (b.word0 x &&& grMask) = (a.word0 x &&& grMask)) :
    b.reason x = a.reason x := by
  unfold reason flag
  have k : (b.word0 x &&& ClauseHeader.reasonBit = 0) ↔ (a.word0 x &&& ClauseHeader.reasonBit = 0) := by
    simp only [grMask, ClauseHeader.garbageBit, ClauseHeader.redundantBit, ClauseHeader.reasonBit] at h ⊢
    constructor <;> intro h' <;> bv_k
  cases h1 : (b.word0 x &&& ClauseHeader.reasonBit != 0) <;> cases h2 : (a.word0 x &&& ClauseHeader.reasonBit != 0) <;> simp_all

theorem gr_flags {a b : Arena} {x : Ref} (h : (b.word0 x &&& grMask) = (a.word0 x &&& grMask)) :
    b.garbage x = a.garbage x ∧ b.redundant x = a.redundant x := by
  unfold garbage redundant flag
  have k1 : (b.word0 x &&& ClauseHeader.garbageBit = 0) ↔ (a.word0 x &&& ClauseHeader.garbageBit = 0) := by
    simp only [grMask, ClauseHeader.garbageBit, ClauseHeader.redundantBit, ClauseHeader.reasonBit] at h ⊢
    constructor <;> intro h' <;> bv_k
  have k2 : (b.word0 x &&& ClauseHeader.redundantBit = 0) ↔ (a.word0 x &&& ClauseHeader.redundantBit = 0) := by
    simp only [grMask, ClauseHeader.garbageBit, ClauseHeader.redundantBit, ClauseHeader.reasonBit] at h ⊢
    constructor <;> intro h' <;> bv_k
  constructor
  · cases h1 : (b.word0 x &&& ClauseHeader.garbageBit != 0) <;> cases h2 : (a.word0 x &&& ClauseHeader.garbageBit != 0) <;> simp_all
  · cases h1 : (b.word0 x &&& ClauseHeader.redundantBit != 0) <;> cases h2 : (a.word0 x &&& ClauseHeader.redundantBit != 0) <;> simp_all

theorem gr_setGlue (w g : UInt32) : ((w &&& ~~~MAX_GLUE) ||| (g &&& MAX_GLUE)) &&& grMask = w &&& grMask := by
  simp only [grMask, MAX_GLUE, ClauseHeader.garbageBit, ClauseHeader.redundantBit, ClauseHeader.reasonBit]; bv_k

theorem gr_setShrunken (w : UInt32) : (w ||| ClauseHeader.shrunkenBit) &&& grMask = w &&& grMask := by
  simp only [grMask, ClauseHeader.shrunkenBit, ClauseHeader.garbageBit, ClauseHeader.redundantBit, ClauseHeader.reasonBit]; bv_k

theorem shrunken_or (w : UInt32) : ((w ||| ClauseHeader.shrunkenBit) &&& ClauseHeader.shrunkenBit != 0) = true := by
  simp only [ClauseHeader.shrunkenBit]
  have : (w ||| (1 : UInt32) <<< 23) &&& (1 : UInt32) <<< 23 = (1 : UInt32) <<< 23 := by bv_k
  rw [this]; decide

theorem shrunken_setGlue (w g : UInt32) :
    ((((w &&& ~~~MAX_GLUE) ||| (g &&& MAX_GLUE)) &&& ClauseHeader.shrunkenBit) != 0) =
      ((w &&& ClauseHeader.shrunkenBit) != 0) := by
  have : ((w &&& ~~~MAX_GLUE) ||| (g &&& MAX_GLUE)) &&& ClauseHeader.shrunkenBit = w &&& ClauseHeader.shrunkenBit := by
    simp only [MAX_GLUE, ClauseHeader.shrunkenBit]; bv_k
  rw [this]

theorem Diff.mono {a b : Arena} {x : Ref} {n n' : Nat} (h : Diff a b x n) (hn : n ≤ n') : Diff a b x n' :=
  ⟨h.size, fun j hj => h.out j (by rcases hj with hj | hj; exact Or.inl hj; right; unfold litPos at *; omega)⟩

end Arena
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem ofl_congr {s t : Solver} {ref : Ref} {i n : Nat} (hl : ∀ k, i ≤ k → k < n → t.arena.lit ref k = s.arena.lit ref k)
    (ha : t.asg = s.asg) : ofl t ref i n = ofl s ref i n := by
  unfold ofl
  have : (List.range' i (n - i)).map (t.arena.lit ref) = (List.range' i (n - i)).map (s.arena.lit ref) := by
    apply List.map_congr_left; intro k hk; simp at hk; exact hl k hk.1 (by omega)
  rw [this]
  have e : t.level' = s.level' := by funext x; unfold level'; rw [ha]
  rw [e]

theorem lgTail_arena (s : Solver) (ref : Ref) : (lgTail s ref).arena = s.arena := by
  unfold lgTail; dsimp only; split <;> rfl

theorem unwatchBlocking_arena (s : Solver) (l : Lit) (r : Ref) : (s.unwatchBlocking l r).arena = s.arena := rfl
theorem unwatchBlocking_asg (s : Solver) (l : Lit) (r : Ref) : (s.unwatchBlocking l r).asg = s.asg := rfl

theorem lgS4_spec (t : Solver) (R : Ref) (m n : Nat) (hb2 : base R + 2 < t.arena.words.size) (hm : m < 2 ^ 32) :
    Diff t.arena (t.lgS4 R m).arena R n ∧ ((t.lgS4 R m).arena.size R).toNat = m ∧ (t.lgS4 R m).arena.searched R = 2 ∧
    (t.lgS4 R m).arena.word0 R = t.arena.word0 R ∧ (∀ k, (t.lgS4 R m).arena.lit R k = t.arena.lit R k) ∧
    (t.lgS4 R m).asg = t.asg := by
  have e4 : (t.lgS4 R m).arena = (t.arena.setSize R (UInt32.ofNat m)).setSearched R 2 := rfl
  have ea : (t.lgS4 R m).asg = t.asg := by unfold lgS4; rfl
  rw [e4, ea]
  refine ⟨(Diff.setSize _ _ _ _).trans (Diff.setSearched _ _ _ _), ?_, ?_, by rw [word0_setSearched, word0_setSize],
    fun k => by rw [lit_setSearched, lit_setSize], rfl⟩
  · rw [size_setSearched, size_setSize _ _ _ hb2]; exact UInt32.toNat_ofNat_of_lt hm
  · rw [searched_setSearched _ _ _ (by simp [Arena.setSize]; omega)]

theorem lgS5_spec (t : Solver) (R : Ref) (m n : Nat) (hb0 : base R < t.arena.words.size) :
    Diff t.arena (t.lgS5 R m).arena R n ∧ (t.lgS5 R m).arena.size R = t.arena.size R ∧
    (t.lgS5 R m).arena.searched R = t.arena.searched R ∧
    ((t.lgS5 R m).arena.word0 R &&& grMask) = (t.arena.word0 R &&& grMask) ∧
    (t.lgS5 R m).arena.shrunken R = t.arena.shrunken R ∧
    (∀ k, (t.lgS5 R m).arena.lit R k = t.arena.lit R k) ∧ (t.lgS5 R m).asg = t.asg := by
  unfold lgS5 promoteClause
  split
  · split
    · exact ⟨Diff.refl _ _ _, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
    · refine ⟨Diff.setWord0 _ _ _ _, size_setWord0 _ _ _, searched_setWord0 _ _ _, ?_, ?_,
        fun k => lit_setWord0 _ _ _ _, rfl⟩
      · show (t.arena.setGlue R _).word0 R &&& grMask = _
        unfold Arena.setGlue; rw [word0_setWord0 _ _ _ hb0, gr_setGlue]
      · show (t.arena.setGlue R _).shrunken R = _
        unfold Arena.shrunken Arena.flag Arena.setGlue; rw [word0_setWord0 _ _ _ hb0, shrunken_setGlue]
  · exact ⟨Diff.refl _ _ _, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩

theorem lgS6_spec (t : Solver) (R : Ref) (n : Nat) (hn : 1 ≤ n) (hb0 : base R < t.arena.words.size)
    (hn1 : litPos R (n - 1) < t.arena.words.size) :
    Diff t.arena (t.lgS6 R n).arena R n ∧ (t.lgS6 R n).arena.size R = t.arena.size R ∧
    (t.lgS6 R n).arena.searched R = t.arena.searched R ∧ (t.lgS6 R n).arena.shrunken R = true ∧
    ((t.lgS6 R n).arena.word0 R &&& grMask) = (t.arena.word0 R &&& grMask) ∧
    (∀ k, k < n - 1 → (t.lgS6 R n).arena.lit R k = t.arena.lit R k) ∧
    (t.arena.shrunken R = false → (t.lgS6 R n).arena.lit R (n - 1) = INVALID_LIT) ∧
    (t.arena.shrunken R = true → (t.lgS6 R n).arena.lit R (n - 1) = t.arena.lit R (n - 1)) ∧
    (t.lgS6 R n).asg = t.asg := by
  unfold lgS6
  split
  · rename_i hns
    have hns' : t.arena.shrunken R = false := by simpa using hns
    have hn1' : litPos R (n - 1) < (t.arena.setShrunken R true).words.size := by
      simp [Arena.setShrunken, Arena.setFlag, Arena.setWord0]; exact hn1
    refine ⟨(Diff.setWord0 _ _ _ _).trans (Diff.setLit _ _ _ _ (by omega) _), ?_, ?_, ?_, ?_,
      fun k hk => ?_, fun _ => ?_, fun h => absurd h (by rw [hns']; decide), rfl⟩
    · show ((t.arena.setShrunken R true).setLit R (n - 1) INVALID_LIT).size R = _
      rw [size_setLit]; unfold Arena.setShrunken Arena.setFlag; rw [size_setWord0]
    · show ((t.arena.setShrunken R true).setLit R (n - 1) INVALID_LIT).searched R = _
      rw [searched_setLit]; unfold Arena.setShrunken Arena.setFlag; rw [searched_setWord0]
    · show ((t.arena.setShrunken R true).setLit R (n - 1) INVALID_LIT).shrunken R = true
      unfold Arena.shrunken Arena.flag; rw [word0_setLit]; unfold Arena.setShrunken Arena.setFlag
      rw [word0_setWord0 _ _ _ hb0]; simp only [ite_true]; exact shrunken_or _
    · show (((t.arena.setShrunken R true).setLit R (n - 1) INVALID_LIT).word0 R &&& grMask) = _
      rw [word0_setLit]; unfold Arena.setShrunken Arena.setFlag
      rw [word0_setWord0 _ _ _ hb0]; simp only [ite_true]; rw [gr_setShrunken]
    · show ((t.arena.setShrunken R true).setLit R (n - 1) INVALID_LIT).lit R k = _
      rw [lit_setLit _ _ _ _ _ hn1', ite_eq_right (by omega)]
      unfold Arena.setShrunken Arena.setFlag; rw [lit_setWord0]
    · show ((t.arena.setShrunken R true).setLit R (n - 1) INVALID_LIT).lit R (n - 1) = _
      rw [lit_setLit _ _ _ _ _ hn1', ite_eq_left rfl]
  · rename_i hns
    have hs' : t.arena.shrunken R = true := by simpa using hns
    exact ⟨Diff.refl _ _ _, rfl, rfl, hs', rfl, fun _ _ => rfl, fun h => absurd h (by rw [hs']; decide), fun _ => rfl, rfl⟩

theorem lgS7_spec (t : Solver) (R : Ref) (h n : Nat) (hh : h < n) (hn : 2 ≤ n)
    (hin : litPos R n ≤ t.arena.words.size) :
    Diff t.arena (t.lgS7 R h).arena R n ∧ (t.lgS7 R h).arena.size R = t.arena.size R ∧
    (t.lgS7 R h).arena.searched R = t.arena.searched R ∧ (t.lgS7 R h).arena.word0 R = t.arena.word0 R ∧
    (t.lgS7 R h).arena.lit R 1 = t.arena.lit R h ∧ (t.lgS7 R h).arena.lit R h = t.arena.lit R 1 ∧
    (∀ k, k ≠ 1 → k ≠ h → (t.lgS7 R h).arena.lit R k = t.arena.lit R k) ∧ (t.lgS7 R h).asg = t.asg := by
  unfold lgS7
  split
  · rename_i hne
    have hne' : h ≠ 1 := by simpa using hne
    have hp1 : litPos R 1 < t.arena.words.size := by unfold litPos at *; omega
    have hph : litPos R h < (t.arena.setLit R 1 (t.arena.lit R h)).words.size := by
      simp [Arena.setLit]; unfold litPos at *; omega
    refine ⟨(Diff.setLit _ _ _ _ (by omega) _).trans (Diff.setLit _ _ _ _ hh _), by rw [size_setLit, size_setLit],
      by rw [searched_setLit, searched_setLit], by rw [word0_setLit, word0_setLit], ?_, ?_, fun k hk1 hkh => ?_, rfl⟩
    · show ((t.arena.setLit R 1 (t.arena.lit R h)).setLit R h (t.arena.lit R 1)).lit R 1 = _
      rw [lit_setLit _ _ _ _ _ hph, ite_eq_right (Ne.symm hne'), lit_setLit _ _ _ _ _ hp1, ite_eq_left rfl]
    · show ((t.arena.setLit R 1 (t.arena.lit R h)).setLit R h (t.arena.lit R 1)).lit R h = _
      rw [lit_setLit _ _ _ _ _ hph, ite_eq_left rfl]
    · show ((t.arena.setLit R 1 (t.arena.lit R h)).setLit R h (t.arena.lit R 1)).lit R k = _
      rw [lit_setLit _ _ _ _ _ hph, ite_eq_right hkh, lit_setLit _ _ _ _ _ hp1, ite_eq_right hk1]
  · rename_i he
    have he' : h = 1 := by simpa using he
    subst he'
    exact ⟨Diff.refl _ _ _, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, rfl⟩

/-- The arena after large on-the-fly strengthening. -/
theorem large_arena {s : Solver} {R : Ref} {uip : Lit} (hl : s.arena.Layout) (hR : R ∈ s.arena.chain 0 s.arena.sizeWards)
    {n : Nat} (hn : (s.arena.size R).toNat = n) (hn3 : 3 ≤ n)
    (hw01 : uip = s.arena.lit R 0 ∨ uip = s.arena.lit R 1)
    (hvalid : ∀ k, k < n → s.arena.lit R k ≠ INVALID_LIT)
    {F : List Lit} (hF : F = ofl s R 2 n) (hF2 : 2 ≤ F.length)
    {w : Lit} (hw : w = if s.arena.lit R 0 = uip then s.arena.lit R 1 else s.arena.lit R 0) :
    ((s.largeOnTheFlyStrengthen R uip).arena.Layout ∧
      (s.largeOnTheFlyStrengthen R uip).arena.sizeWards = s.arena.sizeWards ∧
      (s.largeOnTheFlyStrengthen R uip).arena.chain 0 (s.largeOnTheFlyStrengthen R uip).arena.sizeWards =
        s.arena.chain 0 s.arena.sizeWards ∧
      ∀ x ∈ s.arena.chain 0 s.arena.sizeWards, x ≠ R →
        (s.largeOnTheFlyStrengthen R uip).arena.word0 x = s.arena.word0 x ∧
        (s.largeOnTheFlyStrengthen R uip).arena.size x = s.arena.size x ∧
        (s.largeOnTheFlyStrengthen R uip).arena.litsL x = s.arena.litsL x ∧
        (s.largeOnTheFlyStrengthen R uip).arena.searched x = s.arena.searched x ∧
        (s.largeOnTheFlyStrengthen R uip).arena.ext x = s.arena.ext x ∧
        (s.largeOnTheFlyStrengthen R uip).arena.TermOK x) ∧
    ((s.largeOnTheFlyStrengthen R uip).arena.size R).toNat = F.length + 1 ∧
    (s.largeOnTheFlyStrengthen R uip).arena.searched R = 2 ∧
    (s.largeOnTheFlyStrengthen R uip).arena.garbage R = s.arena.garbage R ∧
    (s.largeOnTheFlyStrengthen R uip).arena.redundant R = s.arena.redundant R ∧
    (s.largeOnTheFlyStrengthen R uip).arena.ext R = s.arena.ext R ∧
    (s.largeOnTheFlyStrengthen R uip).arena.lit R 0 = w ∧
    ((s.largeOnTheFlyStrengthen R uip).arena.litsL R).Perm (w :: F) ∧
    (∀ k, 1 ≤ k → k < F.length + 1 →
      s.level' ((s.largeOnTheFlyStrengthen R uip).arena.lit R k) ≤
        s.level' ((s.largeOnTheFlyStrengthen R uip).arena.lit R 1)) ∧
    (s.largeOnTheFlyStrengthen R uip).arena.reason R = s.arena.reason R := by
  have hbnd := hl.mem_bounds hR
  have hfit := fits_ext' s.arena R
  have hsle := size_le_ext s.arena R
  have hws := hl.mult4
  have hpos : litPos R (s.arena.ext R) ≤ s.arena.words.size := by unfold litPos base; omega
  have hpn : litPos R n ≤ s.arena.words.size := by unfold litPos at *; omega
  have hb2 : base R + 2 < s.arena.words.size := by unfold litPos base at *; omega
  rw [large_eq]
  simp only [lgTail_arena]
  -- step 1: the swap
  have f1 : (lgS1 s R uip).arena.words.size = s.arena.words.size ∧ Diff s.arena (lgS1 s R uip).arena R 2 ∧
      (lgS1 s R uip).arena.lit R 0 = w ∧ (lgS1 s R uip).arena.lit R 1 = uip ∧
      (∀ k, 2 ≤ k → (lgS1 s R uip).arena.lit R k = s.arena.lit R k) ∧
      (lgS1 s R uip).arena.word0 R = s.arena.word0 R ∧ (lgS1 s R uip).arena.size R = s.arena.size R ∧
      (lgS1 s R uip).asg = s.asg := by
    unfold lgS1
    split
    · rename_i he
      have he' : s.arena.lit R 0 = uip := by simpa using he
      have hp0 : litPos R 0 < s.arena.words.size := by unfold litPos at *; omega
      have hp1 : litPos R 1 < (s.arena.setLit R 0 (s.arena.lit R 1)).words.size := by
        simp [Arena.setLit]; unfold litPos at *; omega
      have hd := (Diff.setLit s.arena R 2 0 (by omega) (s.arena.lit R 1)).trans
        (Diff.setLit (s.arena.setLit R 0 (s.arena.lit R 1)) R 2 1 (by omega) (s.arena.lit R 0))
      refine ⟨hd.size, hd, ?_, ?_, fun k hk => ?_, by rw [word0_setLit, word0_setLit],
        by rw [size_setLit, size_setLit], rfl⟩
      · rw [lit_setLit _ _ _ _ _ hp1, ite_eq_right (by omega), lit_setLit _ _ _ _ _ hp0, ite_eq_left rfl, hw,
          ite_eq_left he']
      · rw [lit_setLit _ _ _ _ _ hp1, ite_eq_left rfl, he']
      · rw [lit_setLit _ _ _ _ _ hp1, ite_eq_right (by omega), lit_setLit _ _ _ _ _ hp0, ite_eq_right (by omega)]
    · rename_i he
      have he' : s.arena.lit R 0 ≠ uip := by simpa using he
      refine ⟨rfl, Diff.refl _ _ _, by rw [hw, ite_eq_right he'], ?_, fun _ _ => rfl, rfl, rfl, rfl⟩
      rcases hw01 with h | h
      · exact absurd h.symm he'
      · exact h.symm
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := f1
  generalize lgS1 s R uip = s1 at g1 g2 g3 g4 g5 g6 g7 g8 ⊢
  have e2a : (s1.unwatchBlocking uip R).arena = s1.arena := rfl
  have e2s : (s1.unwatchBlocking uip R).asg = s1.asg := rfl
  generalize s1.unwatchBlocking uip R = s2 at e2a e2s ⊢
  rw [← e2a] at g1 g2 g3 g4 g5 g6 g7
  rw [← e2s] at g8
  have hn2 : (s2.arena.size R).toNat = n := by rw [g7, hn]
  rw [hn2]
  have hpn2 : litPos R n ≤ s2.arena.words.size := by rw [g1]; exact hpn
  obtain ⟨r1, r2, r3, r4, r5, _, _⟩ := otfsFilter_spec s2 R (!s2.arena.redundant R) n hpn2 s2 2 1 (by omega) rfl
    (fun _ _ _ => rfl) rfl
  have hFe : ofl s2 R 2 n = F := by rw [hF]; exact ofl_congr (fun k hk _ => g5 k hk) g8
  rw [hFe] at r1 r4
  have r5' : (s2.otfsFilter R (!s2.arena.redundant R) 2 n 1).1.asg = s2.asg := by rw [r5]
  generalize s2.otfsFilter R (!s2.arena.redundant R) 2 n 1 = r at r1 r2 r3 r4 r5' ⊢
  obtain ⟨s3, m⟩ := r
  simp only at r1 r2 r3 r4 r5' ⊢
  have hm : m = F.length + 1 := by omega
  have hmn : m + 1 ≤ n := by
    have := ofl_length_le s R 2 n; rw [← hF] at this; omega
  have hm3 : 3 ≤ m := by omega
  -- the filtered arena
  have d3 : Diff s2.arena s3.arena R n :=
    ⟨r2, fun j hj => r3 j (fun k hk1 hk2 e => by
      subst e; rcases hj with hj | hj <;> unfold litPos base at * <;> omega)⟩
  have a3lit0 : s3.arena.lit R 0 = w := by
    unfold Arena.lit; rw [r3 _ (fun k hk1 _ e => by have := litPos_inj e; omega)]; exact g3
  have a3hi : ∀ k, m ≤ k → s3.arena.lit R k = s.arena.lit R k := by
    intro k hk; unfold Arena.lit; rw [r3 _ (fun k' _ hk' e => by have := litPos_inj e; omega)]
    exact g5 k (by omega)
  have a3F : ∀ k (hk : k < F.length), s3.arena.lit R (k + 1) = F[k] := by
    intro k hk; rw [Nat.add_comm]; exact r4 k hk
  have a3hdr : s3.arena.word0 R = s.arena.word0 R ∧ s3.arena.size R = s.arena.size R := by
    unfold Arena.word0 Arena.size
    rw [r3 _ (fun k _ _ e => by unfold litPos base at e; omega), r3 _ (fun k _ _ e => by unfold litPos base at e; omega)]
    exact ⟨g6, g7⟩
  have hs3sz : s3.arena.words.size = s.arena.words.size := r2.trans g1
  -- steps 4 to 6: size, searched, glue, shrunken
  have hmlt : m < 2 ^ 32 := by
    have := UInt32.toNat_lt (s.arena.size R); omega
  obtain ⟨d4, sz4, se4, w4, l4, as4⟩ := lgS4_spec s3 R m n (by rw [hs3sz]; exact hb2) hmlt
  have s4sz : (s3.lgS4 R m).arena.words.size = s.arena.words.size := by rw [d4.size, hs3sz]
  obtain ⟨d5, sz5, se5, w5, sh5, l5, as5⟩ := lgS5_spec (s3.lgS4 R m) R m n (by rw [s4sz]; omega)
  have s5sz : ((s3.lgS4 R m).lgS5 R m).arena.words.size = s.arena.words.size := by rw [d5.size, s4sz]
  have hsh5 : ((s3.lgS4 R m).lgS5 R m).arena.shrunken R = s.arena.shrunken R := by
    rw [sh5]; unfold Arena.shrunken Arena.flag; rw [w4, a3hdr.1]
  obtain ⟨d6', sz6', se6', sh6, w6', l6', i6', k6', as6'⟩ := lgS6_spec ((s3.lgS4 R m).lgS5 R m) R n (by omega)
    (by rw [s5sz]; omega) (by rw [s5sz]; unfold litPos at *; omega)
  rw [hsh5] at i6' k6'
  have f6 : Diff s3.arena (((s3.lgS4 R m).lgS5 R m).lgS6 R n).arena R n ∧
      ((((s3.lgS4 R m).lgS5 R m).lgS6 R n).arena.size R).toNat = m ∧
      (((s3.lgS4 R m).lgS5 R m).lgS6 R n).arena.searched R = 2 ∧
      (((s3.lgS4 R m).lgS5 R m).lgS6 R n).arena.shrunken R = true ∧
      ((((s3.lgS4 R m).lgS5 R m).lgS6 R n).arena.word0 R &&& grMask) = (s3.arena.word0 R &&& grMask) ∧
      (∀ k, k < n - 1 → (((s3.lgS4 R m).lgS5 R m).lgS6 R n).arena.lit R k = s3.arena.lit R k) ∧
      (s.arena.shrunken R = false → (((s3.lgS4 R m).lgS5 R m).lgS6 R n).arena.lit R (n - 1) = INVALID_LIT) ∧
      (s.arena.shrunken R = true → (((s3.lgS4 R m).lgS5 R m).lgS6 R n).arena.lit R (n - 1) = s3.arena.lit R (n - 1)) ∧
      (((s3.lgS4 R m).lgS5 R m).lgS6 R n).asg = s3.asg :=
    ⟨d4.trans (d5.trans d6'), by rw [sz6', sz5, sz4], by rw [se6', se5, se4], sh6, by rw [w6', w5, w4],
      fun k hk => by rw [l6' k hk, l5, l4], i6', fun h => by rw [k6' h, l5, l4], by rw [as6', as5, as4]⟩
  obtain ⟨d6, sz6, se6, sh6, w6, l6, i6, k6, as6⟩ := f6
  generalize ((s3.lgS4 R m).lgS5 R m).lgS6 R n = s6 at d6 sz6 se6 sh6 w6 l6 i6 k6 as6 ⊢
  have hlv6 : s6.level' = s.level' := by funext x; unfold level'; rw [as6, r5', g8]
  have hs6sz : s6.arena.words.size = s.arena.words.size := by rw [d6.size, hs3sz]
  -- step 7: the highest literal to the second watch
  obtain ⟨hh1, hh2, hh3⟩ := otfsHighest_spec s6 R m 2 1 (s6.level' (s6.arena.lit R 1)) rfl
  generalize s6.otfsHighest R 2 m 1 (s6.level' (s6.arena.lit R 1)) = h at hh1 hh2 hh3 ⊢
  have hhm : 1 ≤ h ∧ h < m := by rcases hh1 with e | ⟨e1, e2⟩ <;> omega
  obtain ⟨d7, sz7, se7, w7, l71, l7h, l7o, _⟩ := lgS7_spec s6 R h n (by omega) (by omega)
    (by rw [hs6sz]; exact hpn)
  generalize s6.lgS7 R h = s7 at d7 sz7 se7 w7 l71 l7h l7o ⊢
  rw [hlv6] at hh2 hh3
  have hs7sz : s7.arena.words.size = s.arena.words.size := by rw [d7.size, hs6sz]
  have dtot : Diff s.arena s7.arena R n := (g2.mono (by omega)).trans (d3.trans (d6.trans d7))
  -- the literals of `s6`
  have h6lit : ∀ k (hk : k < m), s6.arena.lit R k = (w :: F)[k]'(by simp; omega) := by
    intro k hk
    rw [l6 k (by omega)]
    cases k with
    | zero => simp; exact a3lit0
    | succ k => simp; exact a3F k (by omega)
  have h7lit0 : s7.arena.lit R 0 = w := by
    rw [l7o 0 (by omega) (by omega), h6lit 0 (by omega)]; rfl
  have hsz7 : (s7.arena.size R).toNat = m := by rw [sz7, sz6]
  have hL6 : s6.arena.litsL R = w :: F := by
    apply List.ext_getElem
    · rw [length_litsL, sz6]; simp; omega
    · intro k h1 h2
      rw [getElem_litsL]; exact h6lit k (by rw [length_litsL, sz6] at h1; exact h1)
  have hperm : (s7.arena.litsL R).Perm (w :: F) := by
    have hL7 : s7.arena.litsL R = (((w :: F).set 1 ((w :: F)[h]'(by simp; omega))).set h
        ((w :: F)[1]'(by simp; omega))) := by
      apply List.ext_getElem
      · rw [length_litsL, hsz7]; simp; omega
      · intro k h1 h2
        rw [getElem_litsL]
        have hk : k < m := by rw [length_litsL, hsz7] at h1; exact h1
        simp only [List.getElem_set]
        by_cases e1 : h = k
        · subst e1; rw [ite_eq_left rfl, l7h, h6lit 1 (by omega)]
        · rw [ite_eq_right e1]
          by_cases e2 : 1 = k
          · subst e2; rw [ite_eq_left rfl, l71, h6lit h hhm.2]
          · rw [ite_eq_right e2, l7o k (Ne.symm e2) (Ne.symm e1), h6lit k hk]
    rw [hL7]; exact List.set_set_perm (by simp; omega) (by simp; omega)
  have hlev : ∀ k, 1 ≤ k → k < F.length + 1 → s.level' (s7.arena.lit R k) ≤ s.level' (s7.arena.lit R 1) := by
    intro k hk1 hk2
    rw [l71]
    by_cases e1 : k = h
    · subst e1; rw [l7h]; exact hh2
    · by_cases e2 : k = 1
      · subst e2; rw [l71]; exact UInt32.le_refl _
      · rw [l7o k e2 e1]; exact hh3 k (by omega) (by omega)
  -- the extent is unchanged
  have hsh7 : s7.arena.shrunken R = true := by unfold Arena.shrunken Arena.flag; rw [w7]; exact sh6
  have hgr7 : (s7.arena.word0 R &&& grMask) = (s.arena.word0 R &&& grMask) := by rw [w7, w6, a3hdr.1]
  have htail : ∀ k, (s.arena.size R).toNat ≤ k → k + 1 < s.arena.ext R → s.arena.shrunken R = true →
      s.arena.lit R k ≠ INVALID_LIT := by
    intro k hk1 hk2 hsh
    have he : s.arena.ext R = actualWards.go s.arena (litPos R 0 + (s.arena.size R).toNat)
        (s.arena.words.size - (litPos R 0 + (s.arena.size R).toNat)) - litPos R 0 := by
      unfold ext; rw [ite_eq_left hsh]
    have hge := go_ge s.arena (s.arena.words.size - (litPos R 0 + (s.arena.size R).toNat)) (litPos R 0 + (s.arena.size R).toNat)
    have := (go_spec s.arena (s.arena.words.size - (litPos R 0 + (s.arena.size R).toNat))
      (litPos R 0 + (s.arena.size R).toNat)).1 (litPos R k) (by unfold litPos; omega) (by unfold litPos at *; omega)
    exact this
  have hTs := hl.termOK hR
  have hE : s7.arena.ext R = s.arena.ext R ∧ s7.arena.TermOK R := by
    apply ext_shrunk hsh7
    · rw [hsz7]; omega
    · rw [hs7sz]; have := size_le_ext s.arena R; unfold litPos at *; omega
    · intro k hk1 hk2
      rw [hsz7] at hk1
      by_cases hkn : k < n
      · rw [l7o k (by omega) (by omega)]
        by_cases hk1' : k < n - 1
        · rw [l6 k hk1', a3hi k hk1]; exact hvalid k hkn
        · have hkn1 : k = n - 1 := by omega
          have hshs : s.arena.shrunken R = true := by
            cases e : s.arena.shrunken R
            · rw [ext_of_not_shrunken _ _ e, hn] at hk2; omega
            · rfl
          rw [hkn1, k6 hshs, a3hi (n - 1) (by omega)]; exact hvalid (n - 1) (by omega)
      · have hshs : s.arena.shrunken R = true := by
          cases e : s.arena.shrunken R
          · rw [ext_of_not_shrunken _ _ e, hn] at hk2; omega
          · rfl
        unfold Arena.lit; rw [dtot.out _ (Or.inr (by unfold litPos; omega))]
        exact htail k (by rw [hn]; omega) (by omega) hshs
    · cases e : s.arena.shrunken R
      · rw [ext_of_not_shrunken _ _ e, hn, l7o (n - 1) (by omega) (by omega), i6 e]
      · obtain ⟨t1, _, t3⟩ := hTs e
        unfold Arena.lit; rw [dtot.out _ (Or.inr (by unfold litPos; omega))]; exact t3
  obtain ⟨b1, b2, b3, b4⟩ := shrink_layout hl hR hs7sz (dtot.outEq (by rw [← hn]; exact size_le_ext _ _)) hE.1 hE.2
  obtain ⟨gg, gr⟩ := gr_flags hgr7
  exact ⟨⟨b1, b2, b3, b4⟩, by rw [hsz7, hm], by rw [se7, se6], gg, gr, hE.1, h7lit0, hperm, hlev, gr_reason hgr7⟩

end Solver
end LeanKissat
