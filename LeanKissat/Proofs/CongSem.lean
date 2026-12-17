import LeanKissat.Proofs.Justify
import LeanKissat.Search.Congruence

/-!
# Congruence closure: the semantics of gates and representatives

* `GateSem β g`: the output of the gate `g` is the AND, XOR or ITE of its inputs under `β`.
* `ReprSem Φ c`: under every model of `Φ` each literal of `c.repr` has the value of its literal,
  so `find_repr` keeps values (`findRepr_val`).
* The key lemma `gateSem_congr`: two gates with the same tag and the same inputs have outputs with
  the same value. Hash values play no role: matching compares tags and inputs.
-/

namespace LeanKissat
namespace Closure
open Solver

/-! ### Gate semantics -/

/-- The parity of a list of values. -/
def parity : List Bool → Bool
  | [] => false
  | b :: bs => b ^^ parity bs

theorem parity_append (l1 l2 : List Bool) : parity (l1 ++ l2) = (parity l1 ^^ parity l2) := by
  induction l1 with
  | nil => simp [parity]
  | cons b bs ih => simp [parity, ih]

/-- The value of the output of a gate under `β` as a function of its inputs. -/
def gateOut (β : Nat → Bool) (tag : Nat) (rhs : Array Lit) : Bool :=
  if tag = AND_GATE then rhs.toList.all (litVal β)
  else if tag = XOR_GATE then parity (rhs.toList.map (litVal β))
  else if litVal β rhs[0]! then litVal β rhs[1]! else litVal β rhs[2]!

/-- The gate `g` holds under `β`. -/
def GateSem (β : Nat → Bool) (g : Gate) : Prop := litVal β g.lhs = gateOut β g.tag g.rhs

/-- The key lemma of congruence closure: gates with the same tag and the same inputs have equal
  outputs. -/
theorem gateSem_congr {β : Nat → Bool} {g h : Gate} (hg : GateSem β g) (hh : GateSem β h)
    (ht : g.tag = h.tag) (hr : g.rhs = h.rhs) : litVal β g.lhs = litVal β h.lhs := by
  unfold GateSem at hg hh; rw [hg, hh, ht, hr]

/-! ### Equivalences -/

/-- `u` and `v` have the same value under every model of `Φ`. -/
def SameVal (Φ : (Nat → Bool) → Prop) (u v : Lit) : Prop := ∀ β, Φ β → litVal β u = litVal β v

theorem SameVal.refl (Φ : (Nat → Bool) → Prop) (u : Lit) : SameVal Φ u u := fun _ _ => rfl

theorem SameVal.symm {Φ : (Nat → Bool) → Prop} {u v : Lit} (h : SameVal Φ u v) : SameVal Φ v u :=
  fun β hβ => (h β hβ).symm

theorem SameVal.trans {Φ : (Nat → Bool) → Prop} {u v w : Lit} (h1 : SameVal Φ u v) (h2 : SameVal Φ v w) :
    SameVal Φ u w := fun β hβ => (h1 β hβ).trans (h2 β hβ)

theorem SameVal.not {Φ : (Nat → Bool) → Prop} {u v : Lit} (h : SameVal Φ u v) : SameVal Φ (NOT u) (NOT v) :=
  fun β hβ => by rw [litVal_NOT, litVal_NOT, h β hβ]

/-- The two binary clauses of an equivalence. -/
theorem SameVal.implied1 {Φ : (Nat → Bool) → Prop} {u v : Lit} (h : SameVal Φ u v) : Implied Φ [NOT u, v] := by
  intro β hβ
  cases e : litVal β v
  · exact ⟨NOT u, by simp, by rw [litVal_NOT, h β hβ, e]; rfl⟩
  · exact ⟨v, by simp, e⟩

theorem SameVal.implied2 {Φ : (Nat → Bool) → Prop} {u v : Lit} (h : SameVal Φ u v) : Implied Φ [u, NOT v] :=
  (h.symm.implied1).perm (fun x hx => by simp at hx ⊢; rcases hx with rfl | rfl <;> simp)

/-- An equivalence from its two binary clauses. -/
theorem SameVal.of_implied {Φ : (Nat → Bool) → Prop} {u v : Lit} (h1 : Implied Φ [NOT u, v])
    (h2 : Implied Φ [u, NOT v]) : SameVal Φ u v := by
  intro β hβ
  obtain ⟨x, hx, ex⟩ := h1 β hβ
  obtain ⟨y, hy, ey⟩ := h2 β hβ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rw [litVal_NOT] at ex; rw [ey] at ex; simp at ex
  · rw [litVal_NOT] at ex ey; cases e1 : litVal β u <;> cases e2 : litVal β v <;> simp_all
  · rw [ex, ey]
  · rw [litVal_NOT] at ey; rw [ex] at ey; simp at ey

/-! ### Representatives -/

/-- Every literal below `n` has the value of its representative entry under the models of `Φ`. -/
def ReprSem (Φ : (Nat → Bool) → Prop) (repr : Array Lit) (n : Nat) : Prop :=
  ∀ l : Lit, l.toNat < n → SameVal Φ l (repr[l.toNat]!)

theorem reprLoop_eq (repr : Array Lit) (h : ∀ i : Nat, (repr[i]!).toNat ≤ i) (res : Lit) :
    reprLoop repr h res = if res = repr[res.toNat]! then res else reprLoop repr h repr[res.toNat]! := by
  rw [reprLoop]; simp only [dite_eq_ite]

theorem reprLoop_val {Φ : (Nat → Bool) → Prop} {repr : Array Lit} (h : ∀ i : Nat, (repr[i]!).toNat ≤ i) {n : Nat}
    (hs : ReprSem Φ repr n) : ∀ (l : Lit), l.toNat < n → SameVal Φ l (reprLoop repr h l) := by
  intro l
  induction l using reprLoop.induct repr h with
  | case1 res next hn =>
    intro _; rw [reprLoop_eq, ite_eq_left hn]; exact SameVal.refl _ _
  | case2 res next hn ih =>
    intro hl
    rw [reprLoop_eq, ite_eq_right hn]
    have hle : (repr[res.toNat]!).toNat ≤ res.toNat := h res.toNat
    exact (hs res hl).trans (ih (show (repr[res.toNat]!).toNat < n by omega))

theorem findRepr_val {Φ : (Nat → Bool) → Prop} {c : Closure} {n : Nat} (hs : ReprSem Φ c.repr n) {l : Lit}
    (hl : l.toNat < n) : SameVal Φ l (c.findRepr l) :=
  reprLoop_val c.hrepr hs l hl

theorem reprLoop_le (repr : Array Lit) (h : ∀ i : Nat, (repr[i]!).toNat ≤ i) :
    ∀ (l : Lit), (reprLoop repr h l).toNat ≤ l.toNat := by
  intro l
  induction l using reprLoop.induct repr h with
  | case1 res next hn => rw [reprLoop_eq, ite_eq_left hn]; exact Nat.le_refl _
  | case2 res next hn ih =>
    rw [reprLoop_eq, ite_eq_right hn]
    have h1 := h res.toNat
    have h2 : (reprLoop repr h repr[res.toNat]!).toNat ≤ (repr[res.toNat]!).toNat := ih
    omega

theorem findRepr_le (c : Closure) (l : Lit) : (c.findRepr l).toNat ≤ l.toNat := reprLoop_le _ _ l

/-- The representative is a fixed point of the representative array. -/
theorem reprLoop_fix (repr : Array Lit) (h : ∀ i : Nat, (repr[i]!).toNat ≤ i) :
    ∀ (l : Lit), repr[(reprLoop repr h l).toNat]! = reprLoop repr h l := by
  intro l
  induction l using reprLoop.induct repr h with
  | case1 res next hn => rw [reprLoop_eq, ite_eq_left hn]; exact hn.symm
  | case2 res next hn ih => rw [reprLoop_eq, ite_eq_right hn]; exact ih

theorem findRepr_fix (c : Closure) (l : Lit) : c.repr[(c.findRepr l).toNat]! = c.findRepr l := reprLoop_fix _ _ l

theorem reprLoop_of_fix (repr : Array Lit) (h : ∀ i : Nat, (repr[i]!).toNat ≤ i) (l : Lit)
    (hl : repr[l.toNat]! = l) : reprLoop repr h l = l := by
  rw [reprLoop_eq, ite_eq_left hl.symm]

theorem findRepr_idem (c : Closure) (l : Lit) : c.findRepr (c.findRepr l) = c.findRepr l :=
  reprLoop_of_fix _ _ _ (findRepr_fix c l)

end Closure
end LeanKissat

namespace LeanKissat
namespace Closure
open Solver

/-! ### The closure operations on representatives and gates -/

theorem setRepr_repr (c : Closure) (i : Nat) (v : Lit) (h : v.toNat ≤ i) :
    (c.setRepr i v h).repr = c.repr.set! i v := rfl

theorem setRepr_gates (c : Closure) (i : Nat) (v : Lit) (h : v.toNat ≤ i) :
    (c.setRepr i v h).gates = c.gates := rfl

theorem addBinaryClause_repr (c : Closure) (s : Solver) (a b : Lit) (h : AbcPre s a b) :
    (c.addBinaryClause s a b h).1.repr = c.repr := by
  unfold addBinaryClause; dsimp only; repeat' split
  all_goals rfl

theorem addBinaryClause_gates (c : Closure) (s : Solver) (a b : Lit) (h : AbcPre s a b) :
    (c.addBinaryClause s a b h).1.gates = c.gates := by
  unfold addBinaryClause; dsimp only; repeat' split
  all_goals rfl

theorem scheduleLiteral_repr (c : Closure) (l : Lit) : (c.scheduleLiteral l).repr = c.repr := by
  unfold scheduleLiteral; dsimp only; split <;> rfl

theorem scheduleLiteral_gates (c : Closure) (l : Lit) : (c.scheduleLiteral l).gates = c.gates := by
  unfold scheduleLiteral; dsimp only; split <;> rfl

theorem ReprSem.set {Φ : (Nat → Bool) → Prop} {repr : Array Lit} {n : Nat} (hs : ReprSem Φ repr n) {l v : Lit}
    (hv : SameVal Φ l v) : ReprSem Φ (repr.set! l.toNat v) n := by
  intro x hx
  rw [getElem!_set!_ite]
  split
  · next e =>
    have : x = l := (UInt32.toNat_inj.mp e.1).symm
    subst this; exact hv
  · exact hs x hx

theorem NOT_lt {l : Lit} {n : Nat} (hn : n % 2 = 0) (hl : l.toNat < n) : (NOT l).toNat < n := by
  have := lit_not_toNat l
  split at this <;> omega

/-- Merging two literals with the same value keeps the semantics of the representatives. -/
theorem mergeLiterals_reprSem {Φ : (Nat → Bool) → Prop} {c : Closure} {s : Solver} {lit other : Lit}
    (h : MergePre c s lit other) {n : Nat} (_hn : n % 2 = 0) (hs : ReprSem Φ c.repr n) (heq : SameVal Φ lit other)
    (hl : lit.toNat < n) (ho : other.toNat < n) : ReprSem Φ (c.mergeLiterals s lit other h).2.1.repr n := by
  have hr1 := findRepr_val hs hl
  have hr2 := findRepr_val hs ho
  have hrr : SameVal Φ (c.findRepr lit) (c.findRepr other) := hr1.symm.trans (heq.trans hr2)
  unfold mergeLiterals
  dsimp only
  split
  · exact hs
  split
  · split
    · exact hs
    split
    · exact hs
    · exact hs
  split
  · exact hs
  split
  · exact hs
  rw [scheduleLiteral_repr, addBinaryClause_repr, addBinaryClause_repr, setRepr_repr, setRepr_repr]
  have hsl : SameVal Φ (if c.findRepr lit < c.findRepr other then c.findRepr other else c.findRepr lit)
      (if c.findRepr lit < c.findRepr other then c.findRepr lit else c.findRepr other) := by
    split
    · exact hrr.symm
    · exact hrr
  exact (hs.set hsl).set hsl.not
