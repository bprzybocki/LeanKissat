import LeanKissat.Proofs.SweepStale

/-!
# The invariant of the solver along a round of `kissat_sweep`

Between two dense propagations the solver stays in dense mode at the root with the irredundant
large clauses connected (`DI` with `conn = true` at the propagation position, non-strict since the
watch lists may hold stale large watches, see `Stale`). The units found by sweeping are pushed on
the trail and propagated at the end of the round. The clauses in the watch lists can be exported
to kitten (`EnvOK`), and the never-activated variables are those of the start of the round
(`NSame`), so that the variables exported to kitten (`PV`) stay active or assigned.
-/

namespace LeanKissat
namespace Solver

variable {Φ : (Nat → Bool) → Prop}

/-- The variables that kitten may see during the round starting at `t0`: variables of the solver
  that are active or assigned. -/
def PV (t0 : Solver) (v : Nat) : Prop := v < t0.vars.toNat ∧ nvF t0.flags t0.asg v = false

/-- The solver invariant of a round starting at `t0` (consistent case): dense mode at the
  propagation position of `t0`, the trail extended, and the never-activated variables of `t0`. -/
structure SwRI (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (t0 : Solver) (N : Lit → Prop) (t : Solver) : Prop where
  di : DI Φ S t.propagate true t false
  env : EnvOK t
  nv : NV t
  marks : ∀ j, t.marks.get! j = 0
  stale : Stale t N
  uniq : Uniq t N
  prop : t.propagate = t0.propagate
  trail : ∃ L, t.trailL = t0.trailL ++ L
  /-- the literals that became true are on the trail -/
  tnew : ∀ x, t.IsTrue x → t0.IsTrue x ∨ x ∈ t.trailL
  /-- the true literals stay true -/
  tmono : ∀ x, t0.IsTrue x → t.IsTrue x
  nsame : NSame t0.flags t0.asg t.flags t.asg t0.vars.toNat
  vars : t.vars = t0.vars

/-- The solver invariant of a round: unsatisfiable at the root if inconsistent, `SwRI` otherwise. -/
def SwRS (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (t0 : Solver) (N : Lit → Prop) (t : Solver) : Prop :=
  (t.inconsistent = true → (¬ ∃ β, Φ β) ∧ t.level = 0) ∧ (t.inconsistent = false → SwRI Φ S t0 N t)

/-- The lemmas of a core stack (`sweeper->core[i]`) that `add_core` reads: every segment
  terminated by `INVALID_LIT`, and a non-empty last segment without it, is implied by `Φ`, and its
  variables satisfy `P`. -/
def CoreOK (Φ : (Nat → Bool) → Prop) (P : Nat → Prop) (c : Array UInt32) : Prop :=
  ∀ A L B : List UInt32, c.toList = A ++ L ++ B → (A = [] ∨ A.getLast? = some INVALID_LIT) →
    (B.head? = some INVALID_LIT ∨ (B = [] ∧ L ≠ [])) → INVALID_LIT ∉ L →
    Implied Φ L ∧ ∀ x ∈ L, P (x.toNat / 2)

/-- The solver invariant between two rounds (consistent case): dense mode with everything
  propagated. -/
structure SwB (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (N : Lit → Prop) (t : Solver) : Prop where
  di : DI Φ S t.propagate true t false
  plen : t.propagate = t.trailL.length
  env : EnvOK t
  nv : NV t
  marks : ∀ j, t.marks.get! j = 0
  stale : Stale t N
  uniq : Uniq t N

theorem SwRS.mono {S : Solver → Prop} {t0 : Solver} {N N' : Lit → Prop} {t : Solver} (h : SwRS Φ S t0 N t)
    (hN : ∀ l, N l → N' l) : SwRS Φ S t0 N' t :=
  ⟨h.1, fun hc => { h.2 hc with stale := (h.2 hc).stale.mono hN, uniq := (h.2 hc).uniq.mono hN }⟩

end Solver
end LeanKissat
