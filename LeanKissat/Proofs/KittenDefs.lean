import LeanKissat.Proofs.KittenBase

/-!
# The invariant of the kitten state: definitions

The invariant has three layers:

* `KS`, structural facts that hold in every state (also once `outOfResources` is set): array
  sizes, the clause arena, the watch lists, the units, the values and a bound on the trail;
* `KW`, facts on the trail and the decision queue that hold between API calls while
  `outOfResources` is not set;
* `KT`, the trail invariant of the search (levels, reasons, decisions) while solving.

The components are predicates over the fields they read, so that a function that does not
change these fields keeps them by rewriting.
-/

namespace LeanKissat
namespace Kitten

/-! ### The clauses of the arena -/

theorem nextK_gt (ant : Bool) (A : Array UInt32) (c : Nat) : c < nextK ant A c := by
  have := nextK_ge ant A c; omega

/-- The clause starts of the arena `A` from `c` (walking `next_klause`). -/
def starts (ant : Bool) (A : Array UInt32) (c : Nat) : List Nat :=
  if c < A.size then c :: starts ant A (nextK ant A c) else []
termination_by A.size - c
decreasing_by have := nextK_gt ant A c; omega

theorem Parse.eq_starts {ant : Bool} {A : Array UInt32} {c : Nat} {L : List Nat}
    (h : Parse ant A c L) : L = starts ant A c := by
  induction h with
  | nil => rw [starts]; simp
  | cons hc _ ih => rw [starts]; simp [hc, ih]

/-- `c` is (the reference of) a clause of the arena. -/
def IsCl (ant : Bool) (A : Array UInt32) (c : Nat) : Prop := c ∈ starts ant A 0

/-- Literal `i` of clause `c` as a number. -/
def clit (A : Array UInt32) (c i : Nat) : Nat := A[c + 3 + i]!.toNat

/-- The size of clause `c`. -/
def csize (A : Array UInt32) (c : Nat) : Nat := A[c + 1]!.toNat

/-- Clause `c` contains the literal `x`. -/
def InCl (A : Array UInt32) (c x : Nat) : Prop := ∃ i, i < csize A c ∧ clit A c i = x

/-- The arena is a sequence of clauses below `MAX_REF` whose literals are below `lits`, with the
  variables of each clause distinct. -/
structure ArenaP (ant : Bool) (A : Array UInt32) (lits : Nat) : Prop where
  parse : Parse ant A 0 (starts ant A 0)
  ref_lt : ∀ c, IsCl ant A c → c < MAX_REF
  lit_lt : ∀ c, IsCl ant A c → ∀ i, i < csize A c → clit A c i < lits
  distinct : ∀ c, IsCl ant A c → ∀ i j, i < csize A c → j < csize A c → i ≠ j →
    clit A c i / 2 ≠ clit A c j / 2

/-- One watch `w` of the literal `l`: for a clause of the arena with at least two literals,
  watched by `l` at position 0 or 1, with a blocking literal of the clause other than `l`. -/
structure WatchOK (ant : Bool) (A : Array UInt32) (l : Nat) (w : Katch) : Prop where
  cl : IsCl ant A w.ref.toNat
  two : 2 ≤ csize A w.ref.toNat
  pos : l = clit A w.ref.toNat 0 ∨ l = clit A w.ref.toNat 1
  blit : InCl A w.ref.toNat w.blit.toNat
  blit_ne : w.blit.toNat ≠ l
  binary : w.binary = true ↔ csize A w.ref.toNat = 2

/-- The watch lists `wl`: every watch is valid; each list has a clause at most once; every
  clause with two or more literals is watched by its first two literals. -/
structure WatchP (ant : Bool) (A : Array UInt32) (wl : Nat → List Katch) : Prop where
  ok : ∀ l, ∀ w ∈ wl l, WatchOK ant A l w
  nodup : ∀ l, ((wl l).map (·.ref)).Nodup
  complete : ∀ c, IsCl ant A c → 2 ≤ csize A c →
    (∃ w ∈ wl (clit A c 0), w.ref.toNat = c) ∧ (∃ w ∈ wl (clit A c 1), w.ref.toNat = c)

/-- The unit clauses: `units` holds exactly the clauses of size one. -/
structure UnitsP (ant : Bool) (A : Array UInt32) (units : List UInt32) : Prop where
  mem : ∀ u ∈ units, IsCl ant A u.toNat ∧ csize A u.toNat = 1
  complete : ∀ c, IsCl ant A c → csize A c = 1 → ∃ u ∈ units, u.toNat = c

/-- The values: `0`, `1` or `-1`, negated for the negated literal, `0` from `lits` on. -/
structure ValsP (values : Array Int8) (lits : Nat) : Prop where
  vals : ∀ x : Nat, values[x]! = 0 ∨ values[x]! = 1 ∨ values[x]! = -1
  neg : ∀ x : Nat, values[x ^^^ 1]! = - values[x]!
  inactive : ∀ x : Nat, lits ≤ x → values[x]! = 0

/-- The imported variables: `exports` and `imports` are inverse, `imports` is zero from `evars`
  on, and there are fewer than `2^31` external variables (see `ExtLitOK`). -/
structure ImportsP (imports exports : Array UInt32) (evars : Nat) : Prop where
  exp : ∀ i, i < exports.size → exports[i]!.toNat < evars ∧ imports[exports[i]!.toNat]!.toNat = i + 1
  imp : ∀ e, e < evars → imports[e]! ≠ 0 →
    imports[e]!.toNat - 1 < exports.size ∧ exports[imports[e]!.toNat - 1]!.toNat = e
  evars_le : evars ≤ imports.size
  evars_lt : evars < 2 ^ 31
  zero : ∀ e, evars ≤ e → imports[e]! = 0

/-- The watch lists of a kitten. -/
def wlOf (k : Kitten) (l : Nat) : List Katch := (k.watches[l]!).toList

/-- The clause references of a kitten. -/
abbrev IsClK (k : Kitten) (c : Nat) : Prop := IsCl k.antecedents k.klauses c

/-- The structural invariant with the watch lists `wl` (the watch lists of the kitten, except
  during propagation, where one list is detached), without the temporaries. -/
structure KSb (k : Kitten) (wl : Nat → List Katch) : Prop where
  size_even : k.size % 2 = 0
  lits_le : k.lits ≤ k.size
  lits_eq : k.lits = 2 * k.exports.size
  values_size : k.values.size = k.size
  failed_size : k.failed.size = k.size
  watches_size : k.watches.size = k.size
  marks_size : k.marks.size = k.size / 2
  phases_size : k.phases.size = k.size / 2
  levels_size : k.levels.size = k.size / 2
  reasons_size : k.reasons.size = k.size / 2
  lnext_size : k.lnext.size = k.size / 2
  lprev_size : k.lprev.size = k.size / 2
  lstamp_size : k.lstamp.size = k.size / 2
  imports : ImportsP k.imports k.exports k.evars
  esize : k.imports.size = k.esize
  vals : ValsP k.values k.lits
  phases : ∀ v : Nat, k.phases[v]! ≤ 1
  arena : ArenaP k.antecedents k.klauses k.lits
  watch : WatchP k.antecedents k.klauses wl
  units : UnitsP k.antecedents k.klauses k.units.toList
  learned : k.learned = false → ∀ c, IsClK k c → (k.klauses[c + 2]! &&& LEARNED_FLAG != 0) = false
  endOrig : IsClK k k.endOriginalRef ∨ k.endOriginalRef = k.klauses.size
  inc : k.inconsistent = INVALID ∨ IsClK k k.inconsistent.toNat
  failing : k.failing = INVALID ∨
    (k.inconsistent = INVALID ∧ k.assumptions.size ≠ 0 ∧
      (k.outOfResources = false → IsClK k k.failing.toNat))
  assumptions : ∀ a ∈ k.assumptions, a.toNat < k.lits
  assumptions_size : k.assumptions.size < 2 ^ 31
  status : k.status = 0 ∨ k.status = 10 ∨ k.status = 20 ∨ k.status = 21
  status_flag : k.status ≠ 0 → k.outOfResources = false
  propagated : k.propagated.toNat ≤ k.trail.size
  trail_lt : ∀ i, i < k.trail.size → k.trail[i]!.toNat < k.lits
  trail_bound : 2 * k.trail.size + zeros k.values ≤ k.size

/-- The `failing` field of `KSb` carries over to a state with the same failing clause,
  inconsistent clause and assumptions, an exhaustion flag that is not cleared and an arena that
  keeps the failing clause. -/
theorem failing_congr {k k' : Kitten}
    (h : k.failing = INVALID ∨ (k.inconsistent = INVALID ∧ k.assumptions.size ≠ 0 ∧
      (k.outOfResources = false → IsClK k k.failing.toNat)))
    (e1 : k'.failing = k.failing) (e2 : k'.inconsistent = k.inconsistent)
    (e3 : k'.assumptions = k.assumptions) (e4 : k'.outOfResources = false → k.outOfResources = false)
    (e5 : IsClK k k.failing.toNat → IsClK k' k.failing.toNat) :
    k'.failing = INVALID ∨ (k'.inconsistent = INVALID ∧ k'.assumptions.size ≠ 0 ∧
      (k'.outOfResources = false → IsClK k' k'.failing.toNat)) := by
  rw [e1, e2, e3]
  rcases h with h | ⟨a1, a2, a3⟩
  · exact Or.inl h
  · exact Or.inr ⟨a1, a2, fun hf => e5 (a3 (e4 hf))⟩

/-- The structural invariant with empty temporaries (marks, analyzed variables, resolved
  clauses and the clause being built). -/
structure KSw (k : Kitten) (wl : Nat → List Katch) : Prop extends KSb k wl where
  marks : ∀ v : Nat, k.marks[v]! = false
  analyzed : k.analyzed = #[]
  resolved : k.resolved = #[]
  klause : k.klause = #[]

/-- The structural invariant: it holds in every state, also once `outOfResources` is set. -/
abbrev KS (k : Kitten) : Prop := KSw k (wlOf k)

/-! ### The trail and the decision queue -/

/-- The variable `v` is on the trail at position `i`. -/
def OnTrail (T : Array UInt32) (v i : Nat) : Prop := i < T.size ∧ T[i]!.toNat / 2 = v

/-- The number of unassigned variables below `v`. -/
def countU (values : Array Int8) : Nat → Nat
  | 0 => 0
  | v + 1 => countU values v + (if values[2 * v]! = 0 then 1 else 0)

/-- The decision queue is the list `Q` of all variables: `first`, `last`, `prev` and `next`
  links as in a doubly linked list. -/
structure QListP (vars : Nat) (first last : UInt32) (next prev : Array UInt32)
    (Q : List UInt32) : Prop where
  nodup : Q.Nodup
  mem : ∀ x, x ∈ Q ↔ x.toNat < vars
  first : first = Q.headD INVALID
  last : last = Q.getLastD INVALID
  prev : ∀ i (h : i < Q.length), prev[Q[i].toNat]! = if i = 0 then INVALID else Q[i - 1]!
  next : ∀ i (h : i < Q.length), next[Q[i].toNat]! = if i + 1 = Q.length then INVALID else Q[i + 1]!

/-- The stamps increase along the queue and are below the queue stamp; the search position is
  in the queue and every variable after it (with a larger stamp) is assigned. -/
structure QStampP (values : Array Int8) (stamps : Array UInt64) (qstamp : UInt64) (search : UInt32)
    (Q : List UInt32) : Prop where
  inc : ∀ i j (hi : i < Q.length) (hj : j < Q.length), i < j →
    stamps[Q[i].toNat]! < stamps[Q[j].toNat]!
  lt : ∀ x ∈ Q, stamps[x.toNat]! < qstamp
  search : Q ≠ [] → search ∈ Q ∧
    ∀ x ∈ Q, stamps[search.toNat]! < stamps[x.toNat]! → values[2 * x.toNat]! ≠ 0

/-- The decision queue invariant. -/
def QOK (k : Kitten) : Prop :=
  ∃ Q, QListP (k.lits / 2) k.qfirst k.qlast k.lnext k.lprev Q ∧
    QStampP k.values k.lstamp k.qstamp k.qsearch Q

/-- The root-level variable `v`: its reason is a unit clause in `units` with its true literal. -/
def RootOK (k : Kitten) (v : Nat) : Prop :=
  k.reasons[v]! ∈ k.units ∧ IsClK k k.reasons[v]!.toNat ∧ csize k.klauses k.reasons[v]!.toNat = 1 ∧
    clit k.klauses k.reasons[v]!.toNat 0 / 2 = v ∧
    k.values[clit k.klauses k.reasons[v]!.toNat 0]! = 1

/-- The antecedents of the learned clauses are earlier clauses (if antecedents are tracked). -/
def AntOK (ant : Bool) (A : Array UInt32) : Prop :=
  ant = true → ∀ c, IsCl ant A c → (A[c + 2]! &&& LEARNED_FLAG != 0) = true →
    ∀ j, j < A[c]!.toNat → IsCl ant A A[c + 3 + csize A c + j]!.toNat ∧
      A[c + 3 + csize A c + j]!.toNat < c

/-- The invariant between API calls while `outOfResources` is not set. -/
structure KW (k : Kitten) : Prop where
  trail_lit : ∀ i, i < k.trail.size → k.trail[i]!.toNat < k.lits ∧ k.values[k.trail[i]!.toNat]! ≠ 0
  trail_nodup : ∀ i j, i < k.trail.size → j < k.trail.size → i ≠ j →
    k.trail[i]!.toNat / 2 ≠ k.trail[j]!.toNat / 2
  assigned : ∀ v, v < k.lits / 2 → k.values[2 * v]! ≠ 0 →
    (∃ i, OnTrail k.trail v i) ∨ (k.levels[v]! = 0 ∧ RootOK k v)
  counter : k.unassigned.toNat = countU k.values (k.lits / 2)
  qok : QOK k
  ant : AntOK k.antecedents k.klauses

/-- The literal on the trail at position `i` has a valid reason: a clause of the arena with the
  literal at position 0 or 1 whose other literals are false and assigned below its level or earlier on the trail. -/
def ReasonOK (k : Kitten) (i : Nat) : Prop :=
  let l := k.trail[i]!.toNat
  let r := k.reasons[l / 2]!.toNat
  IsClK k r ∧ (∃ j, j < 2 ∧ j < csize k.klauses r ∧ clit k.klauses r j = l) ∧
    ∀ j, j < csize k.klauses r → clit k.klauses r j ≠ l →
      k.values[clit k.klauses r j]! = -1 ∧
      (k.levels[clit k.klauses r j / 2]! < k.levels[l / 2]! ∨
        ∃ i', i' < i ∧ OnTrail k.trail (clit k.klauses r j / 2) i')

/-- The trail invariant of the search while `outOfResources` is not set. -/
structure KT (k : Kitten) : Prop extends KW k where
  trail_true : ∀ i, i < k.trail.size → k.values[k.trail[i]!.toNat]! = 1
  level_le : ∀ i, i < k.trail.size → k.levels[k.trail[i]!.toNat / 2]! ≤ k.level
  sorted : ∀ i j, i ≤ j → j < k.trail.size →
    k.levels[k.trail[i]!.toNat / 2]! ≤ k.levels[k.trail[j]!.toNat / 2]!
  pending : ∀ i, k.propagated.toNat ≤ i → i < k.trail.size → k.levels[k.trail[i]!.toNat / 2]! = k.level
  root : ∀ v, v < k.lits / 2 → k.values[2 * v]! ≠ 0 → k.levels[v]! = 0 → RootOK k v
  reason : ∀ i, i < k.trail.size → k.levels[k.trail[i]!.toNat / 2]! ≠ 0 →
    k.reasons[k.trail[i]!.toNat / 2]! = INVALID ∨ ReasonOK k i
  decision : ∀ i, i < k.trail.size → k.levels[k.trail[i]!.toNat / 2]! ≠ 0 →
    k.reasons[k.trail[i]!.toNat / 2]! = INVALID →
    ∀ j, j < i → k.levels[k.trail[j]!.toNat / 2]! < k.levels[k.trail[i]!.toNat / 2]!
  levels : ∀ ℓ, k.assumptions.size < ℓ → ℓ ≤ k.level.toNat →
    ∃ i, i < k.trail.size ∧ (k.levels[k.trail[i]!.toNat / 2]!).toNat = ℓ

/-- The invariant of the kitten state between API calls. -/
def KInv (k : Kitten) : Prop :=
  KS k ∧ (k.status = 0 → k.failing = INVALID) ∧ (k.outOfResources = false → KW k)

/-- The invariant of the kitten state in the search loop. -/
def KInvS (k : Kitten) : Prop := KS k ∧ (k.outOfResources = false → KT k)

end Kitten
end LeanKissat
