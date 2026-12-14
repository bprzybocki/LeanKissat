import LeanKissat.Proofs.KittenDecide

/-!
# Kitten: unit propagation, decisions and the steps of the search loop (`kitten.c`)

The functions here call loops of `Search/Kitten.lean` whose termination follows from the
invariants of the kitten state (`Proofs/KittenDefs.lean`). They take these invariants as erased
arguments.
-/

namespace LeanKissat
namespace Kitten

/-- Port of `propagate_units` (kitten.c). -/
def propagateUnits (k : Kitten) (h : KS k) (hs : k.status = 0) : Int × Kitten :=
  if k.inconsistent != INVALID then (20, k) else
  if k.units.size == 0 then (0, k) else
  let r := k.unitsLoop 0
  have hr := KS.unitsLoop k 0 h hs
  if r.2 != INVALID then
    (20, r.1.analyzeInconsistent r.2 (KS.accInc hr.1 r.2))
  else
    have hs1 : r.1.status = 0 := hr.2.1.status.trans hs
    let hp := KS.accProp hr.1 hs1
    let p := r.1.propagate hp
    if p.1 == INVALID then (0, p.2)
    else (20, p.2.analyzeInconsistent p.1 (KS.accInc (KS.propagate hr.1 hs1 hp).1 p.1))

/-- The choice of the decision literal in `decide` (kitten.c): the assumption `a`, or (if `a`
  is `INVALID`) the first unassigned variable on the decision queue from the search position,
  with its saved phase. -/
def decideSel (k2 : Kitten) (a : UInt32) (hq : QOK k2)
    (hc : k2.unassigned.toNat = countU k2.values (k2.lits / 2)) (hu : k2.unassigned ≠ 0)
    (hv : k2.lits / 2 ≤ 2 ^ 31) : Kitten × UInt32 :=
  if a == INVALID then
    let idx := kwhile (walkCont k2) (walkBody k2) k2.qsearch (accWalk hq hc hu hv)
    let k3 := k2.updateSearch idx
    let phase := k3.phases[idx.toNat]!
    (k3, 2 * idx + phase.toUInt32)
  else (k2, a)

/-- The part of `decide` (kitten.c) after the assumptions: `a` is the assumption to decide
  (`INVALID` if none). -/
def decideRest (k2 : Kitten) (a : UInt32) (hq : QOK k2)
    (hc : k2.unassigned.toNat = countU k2.values (k2.lits / 2)) (hv : k2.lits / 2 ≤ 2 ^ 31) :
    Int × Kitten :=
  if hu : k2.unassigned == 0 then (10, k2) else
  if k2.kissat.kitten_ticks ≥ k2.limitTicks then (-1, k2) else
  if k2.kissat.terminated then (-1, k2) else
  let s := decideSel k2 a hq hc (by simpa using hu) hv
  let k4 := { s.1 with level := s.1.level + 1 }
  (0, k4.assign s.2 INVALID)

/-- Port of `decide` (kitten.c). -/
def decide (k : Kitten) (hq : QOK k) (hc : k.unassigned.toNat = countU k.values (k.lits / 2))
    (ha : k.assumptions.size < 2 ^ 31) (hv : k.lits / 2 ≤ 2 ^ 31) : Int × Kitten :=
  let k1 := if k.level == 0 && k.trail.size != 0 then k.flushTrail else k
  have h1 : QOK k1 ∧ k1.unassigned.toNat = countU k1.values (k1.lits / 2) ∧
      k1.assumptions.size < 2 ^ 31 ∧ k1.lits / 2 ≤ 2 ^ 31 := by
    dsimp only [k1]; split
    · exact ⟨hq, hc, ha, hv⟩
    · exact ⟨hq, hc, ha, hv⟩
  let r := k1.decideAssumptions h1.2.2.1
  have h2 : QOK r.1 ∧ r.1.unassigned.toNat = countU r.1.values (r.1.lits / 2) ∧
      r.1.lits / 2 ≤ 2 ^ 31 := by
    obtain ⟨L, e, -⟩ := decideAssumptions_spec k1 h1.2.2.1
    dsimp only [r]
    rw [e]
    exact ⟨h1.1, h1.2.1, h1.2.2.2⟩
  if r.2.1 then (20, r.1.analyzeFailing) else decideRest r.1 r.2.2 h2.1 h2.2.1 h2.2.2

/-- The condition of the search loop of `kitten_solve` (kitten.c): no result yet. DEVIATION:
  the loop also stops when `outOfResources` is set. -/
def solveCont (s : Int × Kitten) : Bool := s.1 == 0 && !s.2.outOfResources

/-- The invariant of the search loop of `kitten_solve` (kitten.c): the structural invariant, the
  trail invariant while `outOfResources` is not set, the possible results (0 while there is no
  result, 10, 20 or -1 for a limit), all variables assigned for the result 10,
  and while there is no result the status 0, no failing assumption, and (while `outOfResources`
  is not set) no empty clause and the full trail invariant. -/
def SInv (s : Int × Kitten) : Prop :=
  KS s.2 ∧ (s.2.outOfResources = false → KW s.2) ∧ (s.1 = 0 ∨ s.1 = 10 ∨ s.1 = 20 ∨ s.1 = -1) ∧
    (s.1 = 10 → s.2.unassigned = 0) ∧
    (s.1 = 0 → s.2.status = 0 ∧ s.2.failing = INVALID ∧
      (s.2.outOfResources = false → s.2.inconsistent = INVALID ∧ KT s.2))

theorem solveCont_true {s : Int × Kitten} (hc : solveCont s = true) :
    s.1 = 0 ∧ s.2.outOfResources = false := by
  simp only [solveCont, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
  exact hc

/-- The body of the search loop of `kitten_solve` (kitten.c). -/
def solveStep (s : Int × Kitten) (hc : solveCont s = true) (h : SInv s) : Int × Kitten :=
  let k := s.2
  have h0 := solveCont_true hc
  have hI := h.2.2.2.2 h0.1
  let hp := KS.accProp h.1 hI.1
  let p := k.propagate hp
  have hP := KS.propagate h.1 hI.1 hp
  have hkt := (hI.2.2 h0.2).2
  if p.1 != INVALID then
    if p.2.level != 0 then (0, p.2.analyze p.1)
    else (20, p.2.analyzeInconsistent p.1 (KS.accInc hP.1 p.1))
  else p.2.decide (hP.2.1.qok hkt.qok) (hP.2.1.counter hkt.counter) hP.1.assumptions_size
    (Nat.le_trans (Nat.div_le_div_right hP.1.lits_le_pow) (by decide))

end Kitten
end LeanKissat
