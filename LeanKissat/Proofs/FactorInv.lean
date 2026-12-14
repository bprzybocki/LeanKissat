import LeanKissat.Proofs.ElimResumeInv
import LeanKissat.Proofs.ElimUnit
import LeanKissat.Proofs.ElimBin
import LeanKissat.Proofs.ElimConnRes
import LeanKissat.Proofs.ElimFlush
import LeanKissat.Proofs.ElimFwdCand
import LeanKissat.Proofs.ElimConnect
import LeanKissat.Proofs.ElimFrame
import LeanKissat.Proofs.ProbeInv
import LeanKissat.Proofs.ProbeBF

/-!
# The invariants of factorization

Factorization runs in dense mode (`kissat_enter_dense_mode`) at the root with an empty trail. The
invariant `FI` of a round is the invariant `DI` of dense mode (without a coverage predicate) with
watch lists without duplicates whose large watches are occurrences of connected live irredundant
clauses (`FWL`), live clauses of activated variables (`NV`), and the coverage of the binary view
while no allocation has failed.

A quotient of the factor `l` is a list of watches of `l`: the binary watch of `o` is the clause
`(l ∨ o)`, the large watch of `c` the clause `c` (`qcl`). The quotient literals of a watch are the
literals of its clause other than the factor (`qrest`). `QM` states what `run_factorization`
computes in the quotient loop; after `flush_unmatched_clauses` the quotients up to the best one have
the same size and the same quotient literals at every position (`Mx`).
-/

namespace LeanKissat
namespace Solver

/-! ### Watch words -/

theorem watch_bin_eq (w : UInt32) (h : watchIsBinary w = true) : w = binaryWatch (watchLit w) := by
  unfold watchIsBinary WATCH_BINARY_BIT at h
  unfold binaryWatch watchLit WATCH_BINARY_BIT
  have h' : w &&& 0x80000000 ≠ 0 := by simpa using h
  revert h'; bv_k

theorem watch_large_eq (w : UInt32) (h : watchIsBinary w = false) : w = largeWatch (watchRef w) := by
  unfold watchIsBinary WATCH_BINARY_BIT at h
  unfold largeWatch watchRef
  have h' : w &&& 0x80000000 = 0 := by simpa using h
  revert h'; bv_k

/-! ### The dense state of factorization -/

/-- The watch lists of the dense mode of factorization: no word occurs twice in a list, and every
  large watch is the occurrence of a live irredundant clause of the literal, which occurs in the
  lists of all literals of the clause. -/
structure FWL (t : Solver) : Prop where
  nodup : ∀ l : Lit, (t.watchesOf l).data.toList.Nodup
  occ : ∀ (l : Lit) (w : UInt32), w ∈ (t.watchesOf l).data.toList → watchIsBinary w = false →
    t.LiveRef (watchRef w) ∧ t.arena.redundant (watchRef w) = false ∧ l ∈ t.clauseL (watchRef w) ∧
    ∀ y ∈ t.clauseL (watchRef w), w ∈ (t.watchesOf y).data.toList

/-- The variables of the live clauses are active or assigned. -/
def NV (t : Solver) : Prop := ∀ r, t.LiveRef r → ∀ x ∈ t.clauseL r, nvF t.flags t.asg (IDX x).toNat = false

/-- The invariant of the dense state of factorization for the formula `Φ`, continuing the formula
  `Φ0`, with the entry state `E`: dense mode at the root with an empty trail, and the coverage of the
  binary view while no allocation has failed. -/
structure FI (Φ0 : (Nat → Bool) → Prop) (E : Solver) (Φ : (Nat → Bool) → Prop) (t : Solver) : Prop where
  di : DI Φ (fun _ => True) 0 false t
  wl : FWL t
  nv : NV t
  trail : t.trailL = []
  unsat : (¬ ∃ β, Φ β) → ¬ ∃ β, Φ0 β
  cov : t.outOfResources = false → CovRel E (bv t)

/-- The fresh variables of the rounds so far: positive literals of distinct active unassigned
  variables. -/
def FreshOK (t : Solver) (fresh : Array Lit) : Prop :=
  (fresh.toList.map (fun l => (IDX l).toNat)).Nodup ∧
  ∀ l ∈ fresh.toList, l = LIT (IDX l) ∧ (IDX l).toNat < t.vars.toNat ∧ actF t.flags (IDX l).toNat = true ∧
    asgF t.asg (IDX l).toNat = false

/-- The factoring record between the rounds. -/
structure FP (f : Factoring) : Prop where
  quotients : f.quotients = #[]
  counted : f.counted = #[]
  nounted : f.nounted = #[]
  qlauses : f.qlauses = #[]
  initial : INVALID_LIT > f.initial
  allocated : 0 < f.allocated

/-! ### Quotients -/

/-- The clause of the watch `w` in the list of the factor `l`. -/
def qcl (s : Solver) (l : Lit) (w : UInt32) : List Lit :=
  if watchIsBinary w then [l, watchLit w] else s.clauseL (watchRef w)

/-- The quotient literals of the watch `w` in the list of the factor `l`. -/
def qrest (s : Solver) (l : Lit) (w : UInt32) : List Lit := (qcl s l w).filter (fun y => y != l)

/-- The watches `w` of `l` and `w'` of `l'` have the same quotient literals. -/
def RSame (s : Solver) (l : Lit) (w : UInt32) (l' : Lit) (w' : UInt32) : Prop :=
  ∀ y, y ∈ qrest s l w ↔ y ∈ qrest s l' w'

/-- The quotients computed by the quotient loop of `run_factorization` on the state `s`: the clauses
  of a quotient are distinct watches of its factor, the factors are distinct active literals, and
  every clause of a quotient after the first has the quotient literals of the clause of the
  previous quotient it matched; the matched positions increase. -/
structure QM (s : Solver) (qs : Array Quotient) : Prop where
  ne : 0 < qs.size
  mem : ∀ p < qs.size, ∀ w ∈ (qs[p]!).clauses.toList, w ∈ (s.watchesOf (qs[p]!).factor).data.toList
  nodup : ∀ p < qs.size, (qs[p]!).clauses.toList.Nodup
  fdist : ∀ p < qs.size, ∀ p' < qs.size, (qs[p]!).factor = (qs[p']!).factor → p = p'
  act : ∀ p < qs.size, s.isActive (IDX (qs[p]!).factor) = true
  msize : ∀ p, 0 < p → p < qs.size → (qs[p]!).matched.size = (qs[p]!).clauses.size
  mlt : ∀ p, 0 < p → p < qs.size → ∀ k < (qs[p]!).matched.size,
    (qs[p]!).matched[k]! < (qs[p - 1]!).clauses.size
  mmono : ∀ p, 0 < p → p < qs.size → ∀ k k', k < k' → k' < (qs[p]!).matched.size →
    (qs[p]!).matched[k]! < (qs[p]!).matched[k']!
  rs : ∀ p, 0 < p → p < qs.size → ∀ k < (qs[p]!).clauses.size,
    RSame s (qs[p - 1]!).factor (qs[p - 1]!).clauses[(qs[p]!).matched[k]!]! (qs[p]!).factor (qs[p]!).clauses[k]!

/-- The matrix of the quotient `q` after `flush_unmatched_clauses`: the quotients up to `q` have the
  same number of clauses, and the clauses at the same position have the same quotient literals. -/
structure Mx (s : Solver) (qs : Array Quotient) (q : Nat) : Prop where
  lt : q < qs.size
  size : ∀ p ≤ q, (qs[p]!).clauses.size = (qs[q]!).clauses.size
  mem : ∀ p ≤ q, ∀ w ∈ (qs[p]!).clauses.toList, w ∈ (s.watchesOf (qs[p]!).factor).data.toList
  nodup : ∀ p ≤ q, (qs[p]!).clauses.toList.Nodup
  fdist : ∀ p ≤ q, ∀ p' ≤ q, (qs[p]!).factor = (qs[p']!).factor → p = p'
  act : ∀ p ≤ q, s.isActive (IDX (qs[p]!).factor) = true
  rs : ∀ p < q, ∀ k < (qs[q]!).clauses.size,
    RSame s (qs[p]!).factor (qs[p]!).clauses[k]! (qs[p + 1]!).factor (qs[p + 1]!).clauses[k]!

theorem mem_qrest {s : Solver} {l : Lit} {w : UInt32} {y : Lit} :
    y ∈ qrest s l w ↔ y ∈ qcl s l w ∧ y ≠ l := by
  unfold qrest; simp

theorem not_mem_qrest_self (s : Solver) (l : Lit) (w : UInt32) : l ∉ qrest s l w := by
  rw [mem_qrest]; exact fun h => h.2 rfl

/-- The literals of the clause of a watch of `l` containing `l`: `l` and the quotient literals. -/
theorem mem_qcl {s : Solver} {l : Lit} {w : UInt32} (hl : l ∈ qcl s l w) {y : Lit} :
    y ∈ qcl s l w ↔ y = l ∨ y ∈ qrest s l w := by
  rw [mem_qrest]
  constructor
  · intro h; by_cases e : y = l
    · exact Or.inl e
    · exact Or.inr ⟨h, e⟩
  · rintro (rfl | ⟨h, -⟩)
    · exact hl
    · exact h

theorem RSame.symm {s : Solver} {l l' : Lit} {w w' : UInt32} (h : RSame s l w l' w') : RSame s l' w' l w :=
  fun y => (h y).symm

theorem RSame.trans {s : Solver} {l l' l'' : Lit} {w w' w'' : UInt32} (h1 : RSame s l w l' w')
    (h2 : RSame s l' w' l'' w'') : RSame s l w l'' w'' :=
  fun y => (h1 y).trans (h2 y)

/-- In the matrix the clauses at the same position have the quotient literals of the clause of the
  last quotient. -/
theorem Mx.rest {s : Solver} {qs : Array Quotient} {q : Nat} (h : Mx s qs q) {p : Nat} (hp : p ≤ q)
    {k : Nat} (hk : k < (qs[q]!).clauses.size) :
    RSame s (qs[p]!).factor (qs[p]!).clauses[k]! (qs[q]!).factor (qs[q]!).clauses[k]! := by
  have key : ∀ d p, p + d = q → RSame s (qs[p]!).factor (qs[p]!).clauses[k]! (qs[q]!).factor (qs[q]!).clauses[k]! := by
    intro d
    induction d with
    | zero => intro p hp; subst hp; exact fun _ => Iff.rfl
    | succ d ih =>
      intro p hpd
      exact (h.rs p (by omega) k hk).trans (ih (p + 1) (by omega))
  exact key (q - p) p (by omega)

/-- No factor of the matrix is a quotient literal. -/
theorem Mx.nofac {s : Solver} {qs : Array Quotient} {q : Nat} (h : Mx s qs q) {p p' : Nat} (hp : p ≤ q)
    (hp' : p' ≤ q) {k : Nat} (hk : k < (qs[q]!).clauses.size) :
    (qs[p']!).factor ∉ qrest s (qs[p]!).factor (qs[p]!).clauses[k]! := by
  intro hm
  have e := ((h.rest hp hk).trans (h.rest hp' hk).symm) (qs[p']!).factor
  exact not_mem_qrest_self s _ _ (e.mp hm)

/-! ### The steps of a round -/

/-- The result `r` of the quotient computations of `run_factorization` for the candidate `first` on
  the state `s` with the factoring record `f`: the state changes only in the marks, the `quotient`
  bits of the clauses and the statistics; the marks are cleared except at the factors; the quotients
  of `r.2.1`; the best quotient. -/
structure QOut (Φ0 : (Nat → Bool) → Prop) (E : Solver) (Φ : (Nat → Bool) → Prop) (s : Solver) (f : Factoring)
    (first : Lit) (r : Factoring × Solver × Option Nat) : Prop where
  fi : FI Φ0 E Φ r.2.1
  shape : r.2.1 = { s with marks := r.2.1.marks, arena := r.2.1.arena, stats := r.2.1.stats }
  same : Arena.Same s.arena r.2.1.arena
  rsn : ∀ x, r.2.1.arena.reason x = s.arena.reason x
  msize : r.2.1.marks.size = s.marks.size
  mfac : ∀ j, r.2.1.marks.get! j ≠ 0 → ∃ p < r.1.quotients.size, (r.1.quotients[p]!).factor.toNat = j
  qm : QM r.2.1 r.1.quotients
  first : (r.1.quotients[0]!).factor = first
  best : ∀ q, r.2.2 = some q → q < r.1.quotients.size
  counted : r.1.counted = #[]
  nounted : r.1.nounted = #[]
  qlauses : r.1.qlauses = #[]
  initial : r.1.initial = f.initial
  allocated : r.1.allocated = f.allocated
  fresh : r.1.fresh = f.fresh

/-- The state `u1` after `kissat_fresh_literal` on `u` returned the literal `fresh`: the invariant
  of the dense state, the new variable `u.vars` active and unassigned with empty watch lists, the
  other variables, watch lists, clauses and marks unchanged. -/
structure FrOut (Φ0 : (Nat → Bool) → Prop) (E : Solver) (Φ : (Nat → Bool) → Prop) (u u1 : Solver) (fresh : Lit) :
    Prop where
  fi : FI Φ0 E Φ u1
  lit : fresh = LIT u.vars
  vars : u1.vars.toNat = u.vars.toNat + 1
  arena : u1.arena = u.arena
  wold : ∀ l : Lit, l.toNat < 2 * u.vars.toNat → u1.watchesOf l = u.watchesOf l
  wnew : ∀ l : Lit, 2 * u.vars.toNat ≤ l.toNat → (u1.watchesOf l).data.toList = []
  act : ∀ v < u.vars.toNat, actF u1.flags v = actF u.flags v
  actNew : actF u1.flags u.vars.toNat = true
  val : ∀ l : Lit, (IDX l).toNat < u.vars.toNat → u1.asg.values.get! l.toNat = u.asg.values.get! l.toNat
  asgNew : asgF u1.asg u.vars.toNat = false
  marks : ∀ j, u1.marks.get! j = u.marks.get! j
  oor : u1.outOfResources = u.outOfResources

/-- The static facts of a round that applies the quotient `q` of the matrix `qs` of the state `u`
  with the fresh literal `fresh` imported in the state `u1`. -/
structure RC (u u1 : Solver) (qs : Array Quotient) (q : Nat) (fresh : Lit) : Prop where
  mx : Mx u qs q
  lit : fresh = LIT u.vars
  vars : u1.vars.toNat = u.vars.toNat + 1
  valid : ∀ p ≤ q, ∀ k < (qs[q]!).clauses.size, ∀ y ∈ qcl u (qs[p]!).factor (qs[p]!).clauses[k]!,
    (IDX y).toNat < u.vars.toNat
  fac : ∀ p ≤ q, ∀ k < (qs[q]!).clauses.size, (qs[p]!).factor ∈ qcl u (qs[p]!).factor (qs[p]!).clauses[k]!

/-! ### The deletion loops of `apply_factoring` -/

/-- The invariant of the deletion loops of `apply_factoring`, before the clause `i` of the quotient
  `p`, for the matrix `qs` up to `q` of the state `u`, the fresh literal `fresh` imported in the state
  `u1`, the formula `Φ` and the entry state `E`: the invariant of the dense state, the state `u1` on
  the assignment, the variables, the marks and the activity, the dividers, the factored quotient
  while no allocation has failed, and the clauses of the matrix still to delete. -/
structure DK (E : Solver) (Φ : (Nat → Bool) → Prop) (u u1 : Solver) (qs : Array Quotient) (q : Nat) (fresh : Lit)
    (t : Solver) (p i : Nat) : Prop where
  pq : p ≤ q
  il : i ≤ (qs[q]!).clauses.size
  di : DI Φ (fun _ => True) 0 false t
  wl : FWL t
  nv : NV t
  trail : t.trailL = []
  cov : t.outOfResources = false → CovRel E (bv t)
  asg : t.asg = u1.asg
  vars : t.vars = u1.vars
  marks : t.marks = u1.marks
  act : actF t.flags = actF u1.flags
  div : ∀ p' ≤ q, DBin t fresh (qs[p']!).factor
  quo : t.outOfResources = false → ∀ k < (qs[q]!).clauses.size, ∃ c, (bv t).InIrrDB c ∧
    ∀ y ∈ c, y = NOT fresh ∨ y ∈ qrest u (qs[q]!).factor (qs[q]!).clauses[k]!
  rem : ∀ p' ≤ q, ∀ k < (qs[q]!).clauses.size, (p' < p ∨ (p' = p ∧ i ≤ k)) →
    (qs[p']!).clauses[k]! ∈ (t.watchesOf (qs[p']!).factor).data.toList ∧
    qcl t (qs[p']!).factor (qs[p']!).clauses[k]! = qcl u (qs[p']!).factor (qs[p']!).clauses[k]!

end Solver
end LeanKissat
