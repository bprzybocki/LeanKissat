import LeanKissat.Proofs.Spec
import LeanKissat.Proofs.Vec

/-!
# Semantic view of a concrete solver state

Definitions used by the invariants (see `PROOF_PLAN.md`). All of them read the
concrete fields through the total accessors used by the code (`get!`), so that
lemmas about the executable functions can be stated directly.
-/

namespace LeanKissat
namespace Solver
open Std.Sat

/-! ### Literal values -/

/-- `values[l] > 0`. -/
def IsTrue (s : Solver) (l : Lit) : Prop := s.asg.values.get! l.toNat = VAL_TRUE
/-- `values[l] < 0`. -/
def IsFalse (s : Solver) (l : Lit) : Prop := s.asg.values.get! l.toNat = VAL_FALSE
/-- Level of the variable of `l`. -/
def lvl (s : Solver) (l : Lit) : Nat := (s.asg.aLevel.get! (IDX l).toNat).toNat
/-- `l` is true at decision level 0. -/
def RootTrue (s : Solver) (l : Lit) : Prop := s.IsTrue l ∧ s.lvl l = 0
/-- `l` is false at decision level 0. -/
def RootFalse (s : Solver) (l : Lit) : Prop := s.IsFalse l ∧ s.lvl l = 0

/-! ### Trail -/

def trailL (s : Solver) : List Lit := s.asg.trail.view

/-- Start positions of decision levels `1 .. level` (`frames[1..].trail`). -/
def framesL (s : Solver) : List Nat := (s.frameTrail.view.drop 1).map UInt32.toNat

/-- The decision level that was current when trail position `p` was pushed. -/
def pushLevel (s : Solver) (p : Nat) : Nat := s.framesL.countP (· ≤ p)

/-- The negation of `w` was propagated (relative to propagation pointer `P`), with
  push level `k`: either it sits on the trail before `P`, or it is a root-level
  literal that has already been flushed from the trail. -/
def PropFalseAt (s : Solver) (P : Nat) (w : Lit) (k : Nat) : Prop :=
  s.IsFalse w ∧
  ((∃ p, s.trailL[p]? = some (NOT w) ∧ p < P ∧ k = s.pushLevel p) ∨
   (NOT w ∉ s.trailL ∧ s.lvl w = 0 ∧ k = 0))

abbrev PropFalse (s : Solver) (w : Lit) (k : Nat) : Prop := s.PropFalseAt s.propagate w k

/-! ### Clauses -/

/-- Literals of the large clause at `r`. -/
def clauseL (s : Solver) (r : Ref) : List Lit :=
  (List.range (s.arena.size r).toNat).map (s.arena.lit r)

/-- Clause references of the arena, in arena order. -/
def refsL (s : Solver) : List Ref := s.arena.chain 0 s.arena.sizeWards

/-- `r` is a live (non-garbage) large clause. -/
def LiveRef (s : Solver) (r : Ref) : Prop := r ∈ s.refsL ∧ s.arena.garbage r = false

/-- A parsed watch-list entry. -/
inductive WEntry where
  | bin (other : Lit)
  | large (blocking : Lit) (ref : Ref)
  deriving DecidableEq, Repr

/-- Parse the raw words of a watch list into entries (a binary watch is one word,
  a large watch is a blocking-literal word followed by a reference word). -/
def parseWatches : List UInt32 → List WEntry
  | [] => []
  | w :: rest =>
    if watchIsBinary w then .bin (watchLit w) :: parseWatches rest
    else match rest with
      | t :: rest' => .large (watchLit w) (watchRef t) :: parseWatches rest'
      | [] => []

/-- Entries of the watch list of `l`. -/
def entries (s : Solver) (l : Lit) : List WEntry := parseWatches (s.watchesOf l).data.toList

/-- The binary clause `(a ∨ b)` is in the watch list of `a`. -/
def BinWatched (s : Solver) (a b : Lit) : Prop := WEntry.bin b ∈ s.entries a

/-- The clause database as lists of internal literals. -/
def InDB (s : Solver) (c : List Lit) : Prop :=
  (∃ r, s.LiveRef r ∧ c = s.clauseL r) ∨ (∃ a b, s.BinWatched a b ∧ c = [a, b])

/-- The irredundant part of the database (all binary clauses are irredundant). -/
def InIrrDB (s : Solver) (c : List Lit) : Prop :=
  (∃ r, s.LiveRef r ∧ s.arena.redundant r = false ∧ c = s.clauseL r) ∨
  (∃ a b, s.BinWatched a b ∧ c = [a, b])

/-! ### Watch invariant -/

/-- Watch invariant for a clause (first two literals are the watches), relative to
  propagation pointer `P`: if both watches are false and propagated, the clause has a true literal
  of level at most the larger push level. For a binary clause `[a, b]` whose second literal is false
  at the root and propagated (push level `k`), the clause has a true literal of level at most `k`
  (`flush_large_watches` in `dense.c` relies on this). -/
def InvSAt (s : Solver) (P : Nat) (c : List Lit) : Prop :=
  (∀ w0 w1 rest, c = w0 :: w1 :: rest →
    ∀ k0 k1, s.PropFalseAt P w0 k0 → s.PropFalseAt P w1 k1 →
    ∃ t ∈ c, s.IsTrue t ∧ s.lvl t ≤ max k0 k1) ∧
  (∀ a b, c = [a, b] → ∀ k, s.PropFalseAt P b k → s.lvl b = 0 → ∃ t ∈ c, s.IsTrue t ∧ s.lvl t ≤ k)

/-- Transport of the watch invariant between two states: propagated false literals of `t` are
  propagated false in `s` (with a push level satisfying `R` and the same level), and true literals
  of `s` of level at most such a push level stay true with the same level. -/
theorem InvSAt.transport {s t : Solver} {P Q : Nat} {c : List Lit} (R : Nat → Prop)
    (hR : ∀ a b, R a → R b → R (max a b))
    (hPF : ∀ w k, t.PropFalseAt Q w k → s.PropFalseAt P w k ∧ R k ∧ t.lvl w = s.lvl w)
    (hT : ∀ x k, R k → s.IsTrue x → s.lvl x ≤ k → t.IsTrue x ∧ t.lvl x = s.lvl x)
    (h : s.InvSAt P c) : t.InvSAt Q c := by
  refine ⟨fun w0 w1 rest hc k0 k1 h0 h1 => ?_, fun a b hc k hb hl => ?_⟩
  · obtain ⟨g0, r0, _⟩ := hPF _ _ h0
    obtain ⟨g1, r1, _⟩ := hPF _ _ h1
    obtain ⟨x, hx, hxt, hxl⟩ := h.1 w0 w1 rest hc k0 k1 g0 g1
    obtain ⟨e1, e2⟩ := hT x _ (hR _ _ r0 r1) hxt hxl
    exact ⟨x, hx, e1, by rw [e2]; exact hxl⟩
  · obtain ⟨g, r, el⟩ := hPF _ _ hb
    obtain ⟨x, hx, hxt, hxl⟩ := h.2 a b hc k g (by rw [← el]; exact hl)
    obtain ⟨e1, e2⟩ := hT x _ r hxt hxl
    exact ⟨x, hx, e1, by rw [e2]; exact hxl⟩

/-- A clause with a true literal of level at most the push level of each propagated false watch. -/
theorem invSAt_of_strong {s : Solver} {P : Nat} {c : List Lit}
    (h : ∀ w0 w1 rest, c = w0 :: w1 :: rest → ∀ k, (s.PropFalseAt P w0 k ∨ s.PropFalseAt P w1 k) →
      ∃ t ∈ c, s.IsTrue t ∧ s.lvl t ≤ k) :
    s.InvSAt P c := by
  refine ⟨fun w0 w1 rest hc k0 k1 h0 _ => ?_, fun a b hc k hb _ => ?_⟩
  · obtain ⟨t, ht, htt, hl⟩ := h w0 w1 rest hc k0 (Or.inl h0)
    exact ⟨t, ht, htt, Nat.le_trans hl (Nat.le_max_left _ _)⟩
  · exact h a b [] hc k (Or.inr hb)

abbrev InvS (s : Solver) (c : List Lit) : Prop := s.InvSAt s.propagate c

/-! ### External view -/

/-- Internal literal of an external literal (`kissat_import_literal`, read only). -/
def intLit (s : Solver) (e : Int) : Lit :=
  let l := s.importLit.get! e.natAbs
  if e < 0 then NOT l else l

/-- Truth of an external literal under an assignment of the CNF variables
  (`v` is external variable `v + 1`). -/
def extSat (α : Nat → Bool) (e : Int) : Bool :=
  if e < 0 then !α (e.natAbs - 1) else α (e.natAbs - 1)

/-- All marks are clear (`marks` is a scratch array, cleared after each use) and there is a mark
  for every literal (C: `marks` has `2 * vars` entries). -/
def MarksClean (s : Solver) : Prop := (∀ j, s.marks.get! j = 0) ∧ 2 * s.vars.toNat ≤ s.marks.size

/-- The recently learned clauses (`last_learned`, for eager subsumption) are clause references. -/
def LLOK (s : Solver) : Prop :=
  ∀ i, i < s.lastLearned.size → s.lastLearned[i]! ≠ INVALID_REF → s.lastLearned[i]! ∈ s.refsL

theorem LLOK.congr {s t : Solver} (h1 : t.lastLearned = s.lastLearned) (h2 : t.refsL = s.refsL)
    (h : LLOK s) : LLOK t := by
  unfold LLOK; rw [h1, h2]; exact h

theorem MarksClean.congr {s t : Solver} (h1 : t.marks = s.marks) (hv : t.vars = s.vars) (h : MarksClean s) :
    MarksClean t := by
  unfold MarksClean; rw [h1, hv]; exact h

/-- `t` evolved from `s` keeping the auxiliary invariants (clean marks, last-learned
  references). -/
structure AuxR (t s : Solver) : Prop where
  marks : MarksClean s → MarksClean t
  ll : LLOK s → LLOK t

theorem AuxR.refl (s : Solver) : AuxR s s := ⟨id, id⟩

theorem AuxR.trans {a b c : Solver} (h1 : AuxR a b) (h2 : AuxR b c) : AuxR a c :=
  ⟨fun h => h1.marks (h2.marks h), fun h => h1.ll (h2.ll h)⟩

theorem AuxR.of_eq {s t : Solver} (h1 : t.marks = s.marks) (h2 : t.lastLearned = s.lastLearned)
    (h3 : t.refsL = s.refsL) (h4 : t.vars = s.vars) : AuxR t s :=
  ⟨MarksClean.congr h1 h4, LLOK.congr h2 h3⟩

theorem AuxR.of_arena {s t : Solver} (h1 : t.marks = s.marks) (h2 : t.lastLearned = s.lastLearned)
    (h3 : t.arena = s.arena) (h4 : t.vars = s.vars) : AuxR t s :=
  AuxR.of_eq h1 h2 (by unfold refsL; rw [h3]) h4

/-- Clauses are only appended. -/
theorem LLOK.mono {s t : Solver} (h1 : t.lastLearned = s.lastLearned) (h2 : ∀ r ∈ s.refsL, r ∈ t.refsL)
    (h : LLOK s) : LLOK t := by
  intro i hi hne
  rw [h1] at hi hne ⊢
  exact h2 _ (h i hi hne)

end Solver
end LeanKissat
