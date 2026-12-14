import LeanKissat.Proofs.KittenDefs
import Batteries.Data.List.Perm

/-!
# Kitten proofs: literals and the clause arena

Bit arithmetic on literals, and how the clauses of the arena change when the arena is written
(literal writes, flag writes) or a clause is appended.
-/

namespace LeanKissat
namespace Kitten

/-! ### Literals -/

theorem xor_one (n : Nat) : n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  split
  · cases i with
    | zero => simp [Nat.testBit_zero]; grind
    | succ i => simp [Nat.testBit_succ]; grind
  · cases i with
    | zero => simp [Nat.testBit_zero]; grind
    | succ i => simp [Nat.testBit_succ]; grind

theorem xor_one_div (n : Nat) : (n ^^^ 1) / 2 = n / 2 := by
  rw [xor_one]; split <;> omega

theorem xor_one_ne (n : Nat) : n ^^^ 1 ≠ n := by
  rw [xor_one]; split <;> omega

theorem xor_one_xor (n : Nat) : n ^^^ 1 ^^^ 1 = n := by
  rw [Nat.xor_assoc]; simp

theorem xor_one_lt {n m : Nat} (hm : m % 2 = 0) (h : n < m) : n ^^^ 1 < m := by
  rw [xor_one]; split <;> omega

theorem xor_one_mod (n : Nat) : (n ^^^ 1) % 2 = 1 - n % 2 := by
  rw [xor_one]; split <;> omega

theorem toNat_xor_one (a : UInt32) : (a ^^^ 1).toNat = a.toNat ^^^ 1 := by
  rw [UInt32.toNat_xor]; rfl

theorem toNat_div_two (a : UInt32) : (a / 2).toNat = a.toNat / 2 := by
  rw [UInt32.toNat_div]; rfl

theorem toNat_and_one (a : UInt32) : (a &&& 1).toNat = a.toNat % 2 := by
  rw [UInt32.toNat_and]; simp [Nat.and_one_is_mod]

theorem toNat_two_mul {a : UInt32} (h : a.toNat < 2 ^ 31) : (2 * a).toNat = 2 * a.toNat := by
  rw [UInt32.toNat_mul]; simp only [UInt32.reduceToNat]; omega

/-- Two literals with the same variable are equal or negations of each other. -/
theorem same_var {x y : Nat} (h : x / 2 = y / 2) : x = y ∨ x = y ^^^ 1 := by
  rw [xor_one]; split <;> omega

theorem toNat_INVALID : INVALID.toNat = 2 ^ 32 - 1 := rfl

theorem nodup_length_le {l : List Nat} {n : Nat} (h : l.Nodup) (h2 : ∀ x ∈ l, x < n) :
    l.length ≤ n := by
  have := (List.subperm_of_subset h (l₂ := List.range n)
    (fun x hx => List.mem_range.mpr (h2 x hx))).length_le
  simpa using this

/-! ### Clause positions -/

section Arena
variable {ant : Bool} {A : Array UInt32}

theorem IsCl.bounds (hp : Parse ant A 0 (starts ant A 0)) {c : Nat} (hc : IsCl ant A c) :
    c < A.size ∧ c + 3 + csize A c ≤ nextK ant A c ∧ nextK ant A c ≤ A.size := by
  have h1 := hp.mem c hc
  have h2 := nextK_ge ant A c
  have h3 := nextK_gt ant A c
  exact ⟨by omega, h2, h1.2⟩

theorem IsCl.sep (hp : Parse ant A 0 (starts ant A 0)) {c d : Nat} (hc : IsCl ant A c)
    (hd : IsCl ant A d) (h : c < d) : nextK ant A c ≤ d :=
  hp.sep c hc d hd h

/-- A literal position of clause `c` is not a header position of a clause. -/
theorem lit_ne_header (hp : Parse ant A 0 (starts ant A 0)) {c d j : Nat} (hc : IsCl ant A c)
    (hd : IsCl ant A d) (hj : j < csize A c) :
    c + 3 + j ≠ d ∧ c + 3 + j ≠ d + 1 ∧ c + 3 + j ≠ d + 2 := by
  have bc := IsCl.bounds hp hc
  have bd := IsCl.bounds hp hd
  rcases Nat.lt_trichotomy c d with h | h | h
  · have := IsCl.sep hp hc hd h; omega
  · subst h; omega
  · have := IsCl.sep hp hd hc h; omega

/-- Literal positions of different clauses differ. -/
theorem lit_ne_lit (hp : Parse ant A 0 (starts ant A 0)) {c d i j : Nat} (hc : IsCl ant A c)
    (hd : IsCl ant A d) (hj : j < csize A c) (hi : i < csize A d) (h : c + 3 + j = d + 3 + i) :
    c = d ∧ i = j := by
  have bc := IsCl.bounds hp hc
  have bd := IsCl.bounds hp hd
  rcases Nat.lt_trichotomy c d with h' | h' | h'
  · have := IsCl.sep hp hc hd h'; omega
  · subst h'; omega
  · have := IsCl.sep hp hd hc h'; omega

theorem starts_frame (hp : Parse ant A 0 (starts ant A 0)) {A' : Array UInt32}
    (hs : A'.size = A.size) (hn : ∀ d, IsCl ant A d → nextK ant A' d = nextK ant A d) :
    starts ant A' 0 = starts ant A 0 :=
  ((hp.frame hs hn).eq_starts).symm

/-- Writing a literal position keeps the clauses. -/
theorem starts_set_lit (hp : Parse ant A 0 (starts ant A 0)) {c j : Nat} (x : UInt32)
    (hc : IsCl ant A c) (hj : j < csize A c) :
    starts ant (A.set! (c + 3 + j) x) 0 = starts ant A 0 := by
  apply starts_frame hp (by simp)
  intro d hd
  have := lit_ne_header hp hc hd hj
  exact nextK_congr (gs_ne A x (by omega)) (gs_ne A x (by omega)) (gs_ne A x (by omega))

theorem csize_set_lit (hp : Parse ant A 0 (starts ant A 0)) {c j d : Nat} (x : UInt32)
    (hc : IsCl ant A c) (hd : IsCl ant A d) (hj : j < csize A c) :
    csize (A.set! (c + 3 + j) x) d = csize A d := by
  have := lit_ne_header hp hc hd hj
  unfold csize; rw [gs_ne A x (by omega)]

theorem clit_set_lit (hp : Parse ant A 0 (starts ant A 0)) {c j d i : Nat} (x : UInt32)
    (hc : IsCl ant A c) (hd : IsCl ant A d) (hj : j < csize A c) (hi : i < csize A d) :
    clit (A.set! (c + 3 + j) x) d i = if c = d ∧ i = j then x.toNat else clit A d i := by
  have bc := IsCl.bounds hp hc
  unfold clit
  split
  · rename_i h; obtain ⟨rfl, rfl⟩ := h
    rw [gs_self A _ x (by omega)]
  · rename_i h
    rw [gs_ne A x (fun e => h (lit_ne_lit hp hc hd hj hi e))]

/-! ### Appending a clause -/

theorem starts_append (hp : Parse ant A 0 (starts ant A 0)) (B : Array UInt32) (hB : 0 < B.size)
    (hn : nextK ant (A ++ B) A.size = A.size + B.size) :
    starts ant (A ++ B) 0 = starts ant A 0 ++ [A.size] :=
  ((hp.append B hB hn).eq_starts).symm

theorem isCl_append (hp : Parse ant A 0 (starts ant A 0)) (B : Array UInt32) (hB : 0 < B.size)
    (hn : nextK ant (A ++ B) A.size = A.size + B.size) (c : Nat) :
    IsCl ant (A ++ B) c ↔ IsCl ant A c ∨ c = A.size := by
  unfold IsCl; rw [starts_append hp B hB hn]; simp

theorem csize_append (hp : Parse ant A 0 (starts ant A 0)) (B : Array UInt32) {c : Nat}
    (hc : IsCl ant A c) : csize (A ++ B) c = csize A c := by
  have := IsCl.bounds hp hc
  unfold csize; rw [gappend_lt A B (by unfold csize at this; omega)]

theorem clit_append (hp : Parse ant A 0 (starts ant A 0)) (B : Array UInt32) {c i : Nat}
    (hc : IsCl ant A c) (hi : i < csize A c) : clit (A ++ B) c i = clit A c i := by
  have := IsCl.bounds hp hc
  unfold clit; rw [gappend_lt A B (by omega)]

theorem get_append_header (hp : Parse ant A 0 (starts ant A 0)) (B : Array UInt32) {c : Nat}
    (hc : IsCl ant A c) {j : Nat} (hj : j < 3) : (A ++ B)[c + j]! = A[c + j]! := by
  have := IsCl.bounds hp hc
  rw [gappend_lt A B (by omega)]

end Arena

end Kitten
end LeanKissat

namespace LeanKissat
namespace Kitten

/-- The arena `A'` keeps the clauses of `A` (with their sizes and literals). -/
def Ext (ant : Bool) (A A' : Array UInt32) : Prop :=
  ∀ c, IsCl ant A c → IsCl ant A' c ∧ csize A' c = csize A c ∧
    ∀ i, i < csize A c → clit A' c i = clit A c i

theorem Ext.refl (ant : Bool) (A : Array UInt32) : Ext ant A A :=
  fun _ hc => ⟨hc, rfl, fun _ _ => rfl⟩

theorem Ext.trans {ant : Bool} {A B C : Array UInt32} (h1 : Ext ant A B) (h2 : Ext ant B C) :
    Ext ant A C := by
  intro c hc
  obtain ⟨b1, b2, b3⟩ := h1 c hc
  obtain ⟨c1, c2, c3⟩ := h2 c b1
  exact ⟨c1, c2.trans b2, fun i hi => (c3 i (b2 ▸ hi)).trans (b3 i hi)⟩

theorem InCl.ext {ant : Bool} {A A' : Array UInt32} (he : Ext ant A A') {c x : Nat}
    (hc : IsCl ant A c) (h : InCl A c x) : InCl A' c x := by
  obtain ⟨_, e2, e3⟩ := he c hc
  obtain ⟨i, hi, hx⟩ := h
  exact ⟨i, e2 ▸ hi, (e3 i hi).trans hx⟩

theorem WatchOK.ext {ant : Bool} {A A' : Array UInt32} (he : Ext ant A A') {l : Nat} {w : Katch}
    (h : WatchOK ant A l w) : WatchOK ant A' l w := by
  obtain ⟨e1, e2, e3⟩ := he _ h.cl
  refine ⟨e1, e2 ▸ h.two, ?_, h.blit.ext he h.cl, h.blit_ne, e2 ▸ h.binary⟩
  rw [e3 0 (by have := h.two; omega), e3 1 (by have := h.two; omega)]
  exact h.pos

end Kitten
end LeanKissat
