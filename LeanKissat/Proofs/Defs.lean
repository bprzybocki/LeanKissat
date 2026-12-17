import LeanKissat.Proofs.Spec
import LeanKissat.Proofs.Vec

/-!
# Semantic view of a concrete solver state

Definitions used by the invariants (see `Proofs/README.md`). All of them read the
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
  propagation pointer `P`: a watch that is false and propagated with push level `k` gives a true
  literal of the clause of level at most `k`. For binary clauses only the second watch: the first
  one is the second watch of the symmetric clause. With chronological backtracking the trail is not
  sorted by level; `kissat_sort_literals` (sort.c) keeps the invariant when rewatching a clause with
  a true and a false watch by watching the false literal latest on the trail. After full
  propagation the invariant makes the assignment closed under unit propagation (`upc_of_invS`),
  which is why propagating after backtracking to the root level finds no conflict
  (`kissat_backtrack_propagate_and_flush_trail`, `bpft_noConflict`). `flush_large_watches` in
  `dense.c` relies on the binary case. -/
def InvSAt (s : Solver) (P : Nat) (c : List Lit) : Prop :=
  (∀ w0 w1 rest, c = w0 :: w1 :: rest → ∀ k, s.PropFalseAt P w1 k →
    ∃ t ∈ c, s.IsTrue t ∧ s.lvl t ≤ k) ∧
  (∀ w0 w1 x rest, c = w0 :: w1 :: x :: rest → ∀ k, s.PropFalseAt P w0 k →
    ∃ t ∈ c, s.IsTrue t ∧ s.lvl t ≤ k)

/-- Both watches false and propagated: a true literal of level at most the larger push level. -/
theorem InvSAt.pair {s : Solver} {P : Nat} {c : List Lit} (h : s.InvSAt P c) :
    ∀ w0 w1 rest, c = w0 :: w1 :: rest → ∀ k0 k1, s.PropFalseAt P w0 k0 → s.PropFalseAt P w1 k1 →
    ∃ t ∈ c, s.IsTrue t ∧ s.lvl t ≤ max k0 k1 := by
  intro w0 w1 rest hc k0 k1 _ h1
  obtain ⟨t, ht, htt, hl⟩ := h.1 w0 w1 rest hc k1 h1
  exact ⟨t, ht, htt, Nat.le_trans hl (Nat.le_max_right _ _)⟩

/-- The second watch false and propagated. -/
theorem InvSAt.second {s : Solver} {P : Nat} {c : List Lit} (h : s.InvSAt P c) {w0 w1 : Lit}
    {rest : List Lit} (hc : c = w0 :: w1 :: rest) {k : Nat} (hk : s.PropFalseAt P w1 k) :
    ∃ t ∈ c, s.IsTrue t ∧ s.lvl t ≤ k :=
  h.1 w0 w1 rest hc k hk

/-- A watch of a clause of at least three literals false and propagated. -/
theorem InvSAt.watch {s : Solver} {P : Nat} {c : List Lit} (h : s.InvSAt P c) {w0 w1 x : Lit}
    {rest : List Lit} (hc : c = w0 :: w1 :: x :: rest) {w : Lit} (hw : w = w0 ∨ w = w1) {k : Nat}
    (hk : s.PropFalseAt P w k) : ∃ t ∈ c, s.IsTrue t ∧ s.lvl t ≤ k := by
  rcases hw with rfl | rfl
  · exact h.2 _ _ x rest hc k hk
  · exact h.1 _ _ (x :: rest) hc k hk

/-- The binary case of the root part (the old form). -/
theorem InvSAt.binRoot {s : Solver} {P : Nat} {c : List Lit} (h : s.InvSAt P c) {a b : Lit}
    (hc : c = [a, b]) {k : Nat} (hb : s.PropFalseAt P b k) (_hl : s.lvl b = 0) :
    ∃ t ∈ c, s.IsTrue t ∧ s.lvl t ≤ k :=
  h.1 a b [] hc k hb

/-- A watch false at the root and propagated, for a clause of at least three literals. -/
theorem InvSAt.rootWatch {s : Solver} {P : Nat} {c : List Lit} (h : s.InvSAt P c) {w0 w1 x : Lit}
    {rest : List Lit} (hc : c = w0 :: w1 :: x :: rest) {w : Lit} (hw : w = w0 ∨ w = w1) {k : Nat}
    (hk : s.PropFalseAt P w k) (_hl : s.lvl w = 0) : ∃ t ∈ c, s.IsTrue t ∧ s.lvl t ≤ k :=
  h.watch hc hw hk

/-- Transport of the watch invariant between two states: propagated false literals of `t` are
  propagated false in `s` (with a push level satisfying `R` and the same level), and true literals
  of `s` of level at most such a push level stay true with the same level. -/
theorem InvSAt.transport {s t : Solver} {P Q : Nat} {c : List Lit} (R : Nat → Prop)
    (_hR : ∀ a b, R a → R b → R (max a b))
    (hPF : ∀ w k, t.PropFalseAt Q w k → s.PropFalseAt P w k ∧ R k ∧ t.lvl w = s.lvl w)
    (hT : ∀ x k, R k → s.IsTrue x → s.lvl x ≤ k → t.IsTrue x ∧ t.lvl x = s.lvl x)
    (h : s.InvSAt P c) : t.InvSAt Q c := by
  refine ⟨fun w0 w1 rest hc k hb => ?_, fun w0 w1 x rest hc k hb => ?_⟩
  · obtain ⟨g, r, _⟩ := hPF _ _ hb
    obtain ⟨y, hy, hyt, hyl⟩ := h.1 w0 w1 rest hc k g
    obtain ⟨e1, e2⟩ := hT y _ r hyt hyl
    exact ⟨y, hy, e1, by rw [e2]; exact hyl⟩
  · obtain ⟨g, r, _⟩ := hPF _ _ hb
    obtain ⟨y, hy, hyt, hyl⟩ := h.2 w0 w1 x rest hc k g
    obtain ⟨e1, e2⟩ := hT y _ r hyt hyl
    exact ⟨y, hy, e1, by rw [e2]; exact hyl⟩

/-- A clause with a true literal of level at most the push level of each propagated false watch. -/
theorem invSAt_of_strong {s : Solver} {P : Nat} {c : List Lit}
    (h : ∀ w0 w1 rest, c = w0 :: w1 :: rest → ∀ k, (s.PropFalseAt P w0 k ∨ s.PropFalseAt P w1 k) →
      ∃ t ∈ c, s.IsTrue t ∧ s.lvl t ≤ k) :
    s.InvSAt P c :=
  ⟨fun w0 w1 rest hc k hb => h w0 w1 rest hc k (Or.inr hb),
    fun w0 w1 x rest hc k hb => h w0 w1 (x :: rest) hc k (Or.inl hb)⟩

/-- The watch invariant of a clause whose two watches are not false. -/
theorem invSAt_of_watches {s : Solver} {P : Nat} {c : List Lit}
    (h : ∀ w0 w1 rest, c = w0 :: w1 :: rest → ¬ s.IsFalse w0 ∧ ¬ s.IsFalse w1) : s.InvSAt P c := by
  refine invSAt_of_strong fun w0 w1 rest hc k hk => ?_
  have := h w0 w1 rest hc
  rcases hk with hk | hk
  · exact absurd hk.1 this.1
  · exact absurd hk.1 this.2

/-- The watch invariant from its root parts, when every propagated false literal has level `0`
  (for example at the root level). -/
theorem invSAt_of_root {s : Solver} {P : Nat} {c : List Lit}
    (hlv : ∀ w k, s.PropFalseAt P w k → s.lvl w = 0)
    (h2 : ∀ w0 w1 rest, c = w0 :: w1 :: rest → ∀ k, s.PropFalseAt P w1 k → s.lvl w1 = 0 →
      ∃ t ∈ c, s.IsTrue t ∧ s.lvl t ≤ k)
    (h3 : ∀ w0 w1 x rest, c = w0 :: w1 :: x :: rest → ∀ k, s.PropFalseAt P w0 k → s.lvl w0 = 0 →
      ∃ t ∈ c, s.IsTrue t ∧ s.lvl t ≤ k) : s.InvSAt P c :=
  ⟨fun w0 w1 rest hc k hb => h2 w0 w1 rest hc k hb (hlv _ _ hb),
    fun w0 w1 x rest hc k hb => h3 w0 w1 x rest hc k hb (hlv _ _ hb)⟩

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

/-! ### Clause database facts (relied on by variable elimination) -/

/-- The arena bounds kept by the solver (`last_irredundant`, `first_reducible`). -/
abbrev LKey (s : Solver) : Ref × Ref := (s.lastIrredundant, s.firstReducible)

theorem LKey.li {s t : Solver} (h : LKey t = LKey s) : t.lastIrredundant = s.lastIrredundant :=
  congrArg Prod.fst h

theorem LKey.fr {s t : Solver} (h : LKey t = LKey s) : t.firstReducible = s.firstReducible :=
  congrArg Prod.snd h

/-- `last_irredundant`: every live irredundant large clause is at or before it. If it is
  `INVALID_REF`, every live irredundant large clause precedes every live redundant one: a sparse
  collection from `first_reducible` dropping every clause after it invalidates `last_irredundant`
  although irredundant clauses precede `first_reducible`, and `kissat_update_last_irredundant` then
  sets it to the clause made irredundant. -/
def LIOK (s : Solver) : Prop :=
  ∀ r, s.LiveRef r → s.arena.redundant r = false →
    (s.lastIrredundant ≠ INVALID_REF ∧ r ≤ s.lastIrredundant) ∨
    (s.lastIrredundant = INVALID_REF ∧ ∀ c, s.LiveRef c → s.arena.redundant c = true → r < c)

/-- `first_reducible`: every live redundant large clause is at or after it (`INVALID_REF`: there is
  none); it is a clause reference. -/
structure FROK (s : Solver) : Prop where
  le : ∀ c, s.LiveRef c → s.arena.redundant c = true → s.firstReducible ≠ INVALID_REF ∧ s.firstReducible ≤ c
  bnd : s.firstReducible = INVALID_REF ∨ s.firstReducible ∈ s.refsL

/-- A clause without complementary literals. -/
def NoTaut (c : List Lit) : Prop := ∀ x ∈ c, NOT x ∉ c

/-- The live large clauses of `t` are live in `s`, with the same redundancy. -/
def LiveSub (s t : Solver) : Prop := ∀ r, t.LiveRef r → s.LiveRef r ∧ t.arena.redundant r = s.arena.redundant r

theorem LiveSub.refl (s : Solver) : LiveSub s s := fun _ h => ⟨h, rfl⟩

theorem LiveSub.trans {a b c : Solver} (h1 : LiveSub a b) (h2 : LiveSub b c) : LiveSub a c := fun r hr =>
  ⟨(h1 r (h2 r hr).1).1, (h2 r hr).2.trans (h1 r (h2 r hr).1).2⟩

theorem LiveSub.of_arena {s t : Solver} (ha : t.arena = s.arena) : LiveSub s t := fun r hr =>
  ⟨by unfold LiveRef refsL at hr ⊢; rw [ha] at hr; exact hr, by rw [ha]⟩

theorem LIOK.mono {s t : Solver} (hl : t.lastIrredundant = s.lastIrredundant) (hs : LiveSub s t)
    (h : LIOK s) : LIOK t := by
  intro r hr hred
  obtain ⟨hr', e⟩ := hs r hr
  rw [hl]
  rcases h r hr' (by rw [← e]; exact hred) with g | ⟨g1, g2⟩
  · exact Or.inl g
  · exact Or.inr ⟨g1, fun c hc hcr => g2 c (hs c hc).1 (by rw [← (hs c hc).2]; exact hcr)⟩

theorem FROK.mono {s t : Solver} (hf : t.firstReducible = s.firstReducible) (hs : LiveSub s t)
    (hr : ∀ x ∈ s.refsL, x ∈ t.refsL) (h : FROK s) : FROK t := by
  refine ⟨fun c hc hcr => ?_, ?_⟩
  · rw [hf]; exact h.le c (hs c hc).1 (by rw [← (hs c hc).2]; exact hcr)
  · rw [hf]; rcases h.bnd with g | g
    · exact Or.inl g
    · exact Or.inr (hr _ g)

theorem FROK.monoR {s t : Solver} (hf : t.firstReducible = s.firstReducible)
    (hR : ∀ c, t.LiveRef c → t.arena.redundant c = true → s.LiveRef c ∧ s.arena.redundant c = true)
    (hr : ∀ x ∈ s.refsL, x ∈ t.refsL) (h : FROK s) : FROK t := by
  refine ⟨fun c hc hcr => ?_, ?_⟩
  · rw [hf]; exact h.le c (hR c hc hcr).1 (hR c hc hcr).2
  · rw [hf]; rcases h.bnd with g | g
    · exact Or.inl g
    · exact Or.inr (hr _ g)

/-- The bound part of `FROK`: every live redundant large clause is at or after `first_reducible`. -/
def FRLe (s : Solver) : Prop :=
  ∀ c, s.LiveRef c → s.arena.redundant c = true → s.firstReducible ≠ INVALID_REF ∧ s.firstReducible ≤ c

theorem FRLe.mono {s t : Solver} (hf : t.firstReducible = s.firstReducible) (hs : LiveSub s t)
    (h : FRLe s) : FRLe t := fun c hc hcr => by
  rw [hf]; exact h c (hs c hc).1 (by rw [← (hs c hc).2]; exact hcr)

theorem FRLe.congr {s t : Solver} (ha : t.arena = s.arena) (hf : t.firstReducible = s.firstReducible)
    (h : FRLe s) : FRLe t := h.mono hf (LiveSub.of_arena ha)

theorem LIOK.congr {s t : Solver} (ha : t.arena = s.arena) (hl : t.lastIrredundant = s.lastIrredundant)
    (h : LIOK s) : LIOK t := h.mono hl (LiveSub.of_arena ha)

theorem FROK.congr {s t : Solver} (ha : t.arena = s.arena) (hf : t.firstReducible = s.firstReducible)
    (h : FROK s) : FROK t := h.mono hf (LiveSub.of_arena ha) (fun x hx => by unfold refsL at *; rw [ha]; exact hx)

/-- The facts on the clause database without `RClr` (they also hold in `reduce` between marking and
  unmarking the reasons). -/
structure XInv0 (s : Solver) : Prop where
  li : LIOK s
  fr : FROK s
  taut : ∀ r, s.LiveRef r → NoTaut (s.clauseL r)
  btaut : ∀ a b, s.BinWatched a b → b ≠ NOT a

/-- No live large clause has its `reason` bit set: only `kissat_mark_reason_clauses` sets it, during
  `kissat_reduce`, and the collection (`update_large_reason`) or `kissat_unmark_reason_clauses`
  clears it before `kissat_reduce` ends. -/
def RClr (s : Solver) : Prop := ∀ r, s.LiveRef r → s.arena.reason r = false

theorem RClr.mono {s t : Solver} (h : RClr s)
    (hl : ∀ r, t.LiveRef r → s.LiveRef r ∧ t.arena.reason r = s.arena.reason r) : RClr t := fun r hr => by
  rw [(hl r hr).2]; exact h r (hl r hr).1

theorem RClr.congr {s t : Solver} (ha : t.arena = s.arena) (h : RClr s) : RClr t :=
  h.mono (fun r hr => ⟨by unfold LiveRef refsL at hr ⊢; rw [ha] at hr; exact hr, by rw [ha]⟩)

theorem RClr.of_word0 {s t : Solver} (h : RClr s)
    (hl : ∀ r, t.LiveRef r → s.LiveRef r ∧ t.arena.word0 r = s.arena.word0 r) : RClr t :=
  h.mono (fun r hr => ⟨(hl r hr).1, by unfold Arena.reason Arena.flag; rw [(hl r hr).2]⟩)

theorem RClr.of_noLive {t : Solver} (hnl : ∀ r, ¬ t.LiveRef r) : RClr t := fun r hr => absurd hr (hnl r)

/-- The facts on the clause database: `last_irredundant` and `first_reducible` bound the irredundant
  and redundant large clauses, no clause is tautological and no reason bit is set. -/
structure XInv (s : Solver) : Prop where
  li : LIOK s
  fr : FROK s
  taut : ∀ r, s.LiveRef r → NoTaut (s.clauseL r)
  btaut : ∀ a b, s.BinWatched a b → b ≠ NOT a
  rclr : RClr s

theorem XInv.x0 {s : Solver} (h : XInv s) : XInv0 s := ⟨h.li, h.fr, h.taut, h.btaut⟩

theorem XInv0.x {s : Solver} (h : XInv0 s) (hr : RClr s) : XInv s := ⟨h.li, h.fr, h.taut, h.btaut, hr⟩

theorem XInv0.congr {s t : Solver} (ha : t.arena = s.arena) (hw : t.watches = s.watches)
    (hl : LKey t = LKey s) (h : XInv0 s) : XInv0 t := by
  refine ⟨h.li.congr ha (LKey.li hl), h.fr.congr ha (LKey.fr hl), fun r hr => ?_, fun a b hab => h.btaut a b ?_⟩
  · have hr' : s.LiveRef r := by unfold LiveRef refsL at hr ⊢; rw [ha] at hr; exact hr
    have e : t.clauseL r = s.clauseL r := by unfold clauseL; rw [ha]
    rw [e]; exact h.taut r hr'
  · unfold BinWatched entries watchesOf at hab ⊢; rw [← hw]; exact hab

theorem XInv.congr {s t : Solver} (ha : t.arena = s.arena) (hw : t.watches = s.watches)
    (hl : LKey t = LKey s) (h : XInv s) : XInv t :=
  (h.x0.congr ha hw hl).x (h.rclr.congr ha)

/-- The database facts of a state without live large clauses. -/
theorem XInv.of_noLive {s t : Solver} (hx : XInv s) (hw : t.watches = s.watches) (hnl : ∀ r, ¬ t.LiveRef r)
    (hfr : t.firstReducible = INVALID_REF ∨ t.firstReducible ∈ t.refsL) : XInv t :=
  ⟨fun r hr => absurd hr (hnl r), ⟨fun c hc => absurd hc (hnl c), hfr⟩, fun r hr => absurd hr (hnl r),
    fun a b hab => hx.btaut a b (by unfold BinWatched entries watchesOf at hab ⊢; rw [← hw]; exact hab),
    RClr.of_noLive hnl⟩

end Solver
end LeanKissat
