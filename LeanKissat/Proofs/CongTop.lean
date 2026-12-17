import LeanKissat.Proofs.CongExtract
import LeanKissat.Proofs.CongFind
import LeanKissat.Proofs.CongProp
import LeanKissat.Proofs.CongFsm

/-!
# Congruence closure: the composition of the phases

`kissat_congruence` (congruence.c) runs the phases

1. `extract_gates` (`extract_spec`),
2. `find_units` (`findUnits_spec`),
3. `find_equivalences` (`findEquiv_spec`),
4. `propagate_units_and_equivalences` (`propagateLoop_spec`),
5. `forward_subsume_matching_clauses` if equivalences were propagated (`fsm_spec`), otherwise
   `reset_closure` (`resetClosure_spec`),

each one only if the solver is still consistent. The phases keep `WO` (the invariant of the
propagation phase or a refutation) and end with `FinOK`: the invariant of probing and binary watches
before large watches. Until `propagate_units_and_equivalences` the schedule is not dequeued
(`WOH`: `find_units` and `find_equivalences` keep `head`, `findEquivalences_head`).
-/

namespace LeanKissat
namespace Closure
open Solver

variable {Φ : (Nat → Bool) → Prop}

/-! ### The schedule head -/

theorem addBinaryClause_head (c : Closure) (s : Solver) (a b : Lit) (h : AbcPre s a b) :
    (c.addBinaryClause s a b h).1.head = c.head := by
  unfold addBinaryClause
  dsimp only
  repeat' split
  all_goals rfl

theorem scheduleLiteral_head (c : Closure) (l : Lit) : (c.scheduleLiteral l).head = c.head := by
  unfold scheduleLiteral; dsimp only; split <;> rfl

theorem mergeLiterals_head (c : Closure) (s : Solver) (lit other : Lit) (h : MergePre c s lit other) :
    (c.mergeLiterals s lit other h).2.1.head = c.head := by
  unfold mergeLiterals
  dsimp only
  repeat' split
  all_goals first
    | rfl
    | (rw [scheduleLiteral_head, addBinaryClause_head, addBinaryClause_head]; rfl)

open CFind in
theorem findEquivLoop_head (V : Nat) : ∀ (n idx : Nat), V - idx = n → ∀ (k : Nat) (c : Closure) (t : Solver),
    c.roots + (if t.isActive (UInt32.ofNat idx) then 1 else 0) = k → ∀ (h : FePre V idx c t),
    (findEquivLoop V idx c t h).1.head = c.head := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro idx hn k
  induction k using Nat.strongRecOn with
  | _ k ihk =>
  intro c t hk h
  have h0 := (FePre.eq_1 _ _ _ _).mp h
  by_cases hi : idx < V
  · have nxt : ∀ (c : Closure) (u : Solver) (h' : FePre V (idx + 1) c u),
        (findEquivLoop V (idx + 1) c u h').1.head = c.head :=
      fun c u h' => ihn (V - (idx + 1)) (by omega) (idx + 1) rfl _ c u rfl h'
    by_cases ha : t.isActive (UInt32.ofNat idx) = true
    · have hA := (h0 hi).2.1 ha
      have hB := (h0 hi).2.2 ha
      dsimp only at hA hB
      generalize hmE : feMark (LIT (UInt32.ofNat idx)) (t.watchesOf (LIT (UInt32.ofNat idx))) 0 t.marks
        t.analyzed = m at hA hB
      by_cases hm : (m.2.size == 0) = true
      · rw [feLoop_empty h hi ha hmE hm (hA hm)]; exact nxt _ _ _
      cases hs : feSearch c (LIT (UInt32.ofNat idx)) (t.watchesOf (NOT (LIT (UInt32.ofNat idx)))) 0 m.1 with
      | none => rw [feLoop_none h hi ha hmE hm hs ((hB hm).1 hs)]; exact nxt _ _ _
      | some o =>
        have hM := (hB hm).2 o hs
        by_cases hc : (c.mergeLiterals { t with marks := m.1, analyzed := m.2 } (LIT (UInt32.ofNat idx)) o
            hM.1).2.2.inconsistent = true
        · rw [feLoop_inc h hi ha hmE hm hs hM.1 hc]; exact mergeLiterals_head _ _ _ _ _
        · have hd := (hM.2 hM.1 hc).1
          rw [feLoop_cons h hi ha hmE hm hs hM.1 hc ((hM.2 hM.1 hc).2 hd)]
          have e1 : (if t.isActive (UInt32.ofNat idx) = true then 1 else 0) = 1 := by simp [ha]
          rw [← hk, e1] at ihk
          exact (ihk _ hd _ _ rfl _).trans (mergeLiterals_head _ _ _ _ _)
    · have hna : t.isActive (UInt32.ofNat idx) = false := by simpa using ha
      rw [feLoop_inact h hi hna ((h0 hi).1 (by simp [hna]))]; exact nxt _ _ _
  · rw [feLoop_ge h hi]

/-- `find_equivalences` does not dequeue the schedule. -/
theorem findEquivalences_head (c : Closure) (s : Solver) (h : c.FindEquivPre s) :
    (c.findEquivalences s h).1.head = c.head :=
  findEquivLoop_head _ _ 0 rfl _ c s rfl h

/-! ### Composition -/

theorem WO.term {s0 : Solver} {c : Closure} {s : Solver} (h : WO Φ s0 c s) : s.terminationFlagged = false := by
  cases hi : s.inconsistent
  · exact (h.2 hi).term
  · exact (h.1 hi).2.2

/-- `reset_closure` on a refutation. -/
theorem finOK_incons {s0 : Solver} {c : Closure} {s : Solver} (h : WO Φ s0 c s) (hi : s.inconsistent = true) :
    FinOK Φ s0 (resetClosure s) := by
  have e : resetClosure s = s := by unfold resetClosure; rw [hi]; rfl
  rw [e]
  exact ⟨⟨fun _ => ⟨(h.1 hi).1, (h.1 hi).2.1⟩, fun e => by rw [hi] at e; cases e⟩,
    fun e => by rw [hi] at e; cases e⟩

theorem fsm_top {s0 : Solver} {p : Nat × Closure × Solver} (h : WO Φ s0 p.2.1 p.2.2)
    (hl : p.2.2.inconsistent = false → p.1 = 0 → LcwOK p.2.2) :
    CongFsmPre p ∧ ∀ hp, FinOK Φ s0 (congFsm p hp).2 := by
  refine ⟨fun g => ?_, fun hp => ?_⟩
  · have hi : p.2.2.inconsistent = false := by
      revert g; cases p.2.2.inconsistent <;> simp
    exact (fsm_spec (h.2 hi)).1
  · unfold congFsm
    split
    · rename_i g
      have hi : p.2.2.inconsistent = false := by
        revert g; cases p.2.2.inconsistent <;> simp
      exact (fsm_spec (h.2 hi)).2 (hp g)
    · rename_i g
      refine resetClosure_spec h (fun hi => hl hi ?_)
      have ht := h.term
      rw [hi, ht] at g
      simpa using g

theorem prop_top {s0 : Solver} {e : Closure × Solver} (h : WOH Φ s0 e.1 e.2) :
    CongPropPre e ∧ ∀ hp, FinOK Φ s0 (congProp e hp).2 := by
  have ht := h.1.1.term
  refine ⟨fun g => ?_, fun hp => ?_⟩
  · have hi : e.2.inconsistent = false := by
      revert g; cases e.2.inconsistent <;> simp
    obtain ⟨q1, q2⟩ := propagateLoop_spec_head (h.1.1.2 hi) (h.1.2 hi) (h.2 hi)
    exact ⟨q1, fun hp => (fsm_top (q2 hp).1 (q2 hp).2).1⟩
  · unfold congProp
    split
    · rename_i g
      have hi : e.2.inconsistent = false := by
        revert g; cases e.2.inconsistent <;> simp
      obtain ⟨-, q2⟩ := propagateLoop_spec_head (h.1.1.2 hi) (h.1.2 hi) (h.2 hi)
      exact (fsm_top (q2 _).1 (q2 _).2).2 _
    · rename_i g
      have hi : e.2.inconsistent = true := by
        rw [ht] at g; revert g; cases e.2.inconsistent <;> simp
      exact finOK_incons h.1.1 hi

theorem equiv_top {s0 : Solver} {u : Closure × Solver} (h : WOH Φ s0 u.1 u.2) :
    CongEquivPre u ∧ ∀ hp, FinOK Φ s0 (congEquiv u hp).2 := by
  have ht := h.1.1.term
  refine ⟨fun g => ?_, fun hp => ?_⟩
  · have hi : u.2.inconsistent = false := by
      revert g; cases u.2.inconsistent <;> simp
    obtain ⟨q1, q2⟩ := findEquiv_spec (h.1.1.2 hi) (h.1.2 hi)
    exact ⟨q1, fun hp => (prop_top ⟨q2 hp, fun _ => (findEquivalences_head _ _ hp).trans (h.2 hi)⟩).1⟩
  · unfold congEquiv
    split
    · rename_i g
      have hi : u.2.inconsistent = false := by
        revert g; cases u.2.inconsistent <;> simp
      obtain ⟨-, q2⟩ := findEquiv_spec (h.1.1.2 hi) (h.1.2 hi)
      exact (prop_top ⟨q2 _, fun _ => (findEquivalences_head _ _ _).trans (h.2 hi)⟩).2 _
    · rename_i g
      have hi : u.2.inconsistent = true := by
        rw [ht] at g; revert g; cases u.2.inconsistent <;> simp
      exact finOK_incons h.1.1 hi

theorem units_top {s0 : Solver} {x : Closure × Solver} (h : WOH Φ s0 x.1 x.2) :
    CongUnitsPre x ∧ ∀ hp, FinOK Φ s0 (congUnits x hp).2 := by
  have ht := h.1.1.term
  refine ⟨fun g => ?_, fun hp => ?_⟩
  · have hi : x.2.inconsistent = false := by
      revert g; cases x.2.inconsistent <;> simp
    obtain ⟨q1, q2⟩ := findUnits_spec (h.1.1.2 hi) (h.1.2 hi)
    exact ⟨q1, fun hp => (equiv_top ⟨q2 hp, fun _ => h.2 hi⟩).1⟩
  · unfold congUnits
    split
    · rename_i g
      have hi : x.2.inconsistent = false := by
        revert g; cases x.2.inconsistent <;> simp
      obtain ⟨-, q2⟩ := findUnits_spec (h.1.1.2 hi) (h.1.2 hi)
      exact (equiv_top ⟨q2 _, fun _ => h.2 hi⟩).2 _
    · rename_i g
      have hi : x.2.inconsistent = true := by
        rw [ht] at g; revert g; cases x.2.inconsistent <;> simp
      exact finOK_incons h.1.1 hi

/-- The body of `kissat_congruence` from a root state. -/
theorem run_top {s0 u : Solver} (hR : Root Φ u) (hc : Cont Φ s0 Φ u) :
    CongRunPre u ∧ ∀ h, FinOK Φ s0 (u.congruenceRun h).2 := by
  obtain ⟨q1, q2⟩ := extract_spec hR hc
  exact ⟨⟨q1, fun h => (units_top (q2 h)).1⟩, fun h => (units_top (q2 h.1)).2 _⟩

end Closure
end LeanKissat
