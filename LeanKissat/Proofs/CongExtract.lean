import LeanKissat.Proofs.CongEnter
import LeanKissat.Proofs.CongAnd
import LeanKissat.Proofs.CongXor
import LeanKissat.Proofs.CongIte
import LeanKissat.Proofs.CongFinish

/-!
# Congruence closure: `extract_gates`

Entering dense mode, `extract_binaries`, the AND, XOR and ITE gates (each only while the solver
is consistent) and `reset_extraction`.
-/

namespace LeanKissat
namespace Closure
open Solver

variable {Φ : (Nat → Bool) → Prop}

theorem EO.term {u v : Solver} {c : Closure} (h : EO Φ u c v) : v.terminationFlagged = false := by
  cases hi : v.inconsistent
  · have e := h.2 hi
    rw [stripE_term e.fr.st]; exact e.root.term
  · exact (h.1 hi).2.2

theorem EO.of_ei {u v : Solver} {c : Closure} (h : EI Φ u c v) : EO Φ u c v :=
  ⟨fun e => (by rw [stripE_inconsistent h.fr.st, h.root.inc] at e; cases e), fun _ => h⟩

/-- `WOB` on a closure whose schedule was not dequeued yet (on a consistent state): the start of
  `propagate_units_and_equivalences`, which needs it for binary watches before large watches. -/
def WOH (Φ : (Nat → Bool) → Prop) (s0 : Solver) (c : Closure) (s : Solver) : Prop :=
  WOB Φ s0 c s ∧ (s.inconsistent = false → c.head = 0)

/-- `reset_extraction` gives `WOH`: the schedule head is still zero (`EC.hd`). -/
theorem finishH_spec {s0 u v : Solver} {c : Closure} (h : EO Φ u c v) (hc : Cont Φ s0 Φ u) :
    v.ResumePre (ofPairs c.binaries) ∧
      ∀ hr, WOH Φ s0 (finishExtraction c v hr).1 (finishExtraction c v hr).2 := by
  refine ⟨(finish_spec h hc).1, fun hr => ⟨(finish_spec h hc).2 hr, fun hi => ?_⟩⟩
  show c.head = 0
  by_cases hinc : v.inconsistent = true
  · have et : v.resumeSparseMode (ofPairs c.binaries) hr = v := by
      rw [resumeSparseMode, dite_eq_left hinc]
    have hi' : (v.resumeSparseMode (ofPairs c.binaries) hr).inconsistent = false := hi
    rw [et, hinc] at hi'; cases hi'
  · exact (h.2 (by simpa using hinc)).hd

/-- The gates after the AND gates. -/
theorem afterAnd_spec {s0 u : Solver} (hc : Cont Φ s0 Φ u) {a : Closure × Solver} (h : EO Φ u a.1 a.2) :
    AfterAndPre a ∧ ∀ (hx : AfterAndPre a),
      WOH Φ s0
        (if h1 : (!a.2.inconsistent && !a.2.terminationFlagged) = true then
          (if h2 : (!(a.1.extractXorGates a.2 (hx.1 h1).1).2.inconsistent &&
              !(a.1.extractXorGates a.2 (hx.1 h1).1).2.terminationFlagged) = true then
            finishExtraction ((a.1.extractXorGates a.2 (hx.1 h1).1).1.extractIteGates
              (a.1.extractXorGates a.2 (hx.1 h1).1).2 (((hx.1 h1).2 (hx.1 h1).1).1 h2).1).1
              ((a.1.extractXorGates a.2 (hx.1 h1).1).1.extractIteGates
              (a.1.extractXorGates a.2 (hx.1 h1).1).2 (((hx.1 h1).2 (hx.1 h1).1).1 h2).1).2
              ((((hx.1 h1).2 (hx.1 h1).1).1 h2).2 (((hx.1 h1).2 (hx.1 h1).1).1 h2).1)
          else finishExtraction (a.1.extractXorGates a.2 (hx.1 h1).1).1 (a.1.extractXorGates a.2 (hx.1 h1).1).2
            (((hx.1 h1).2 (hx.1 h1).1).2 h2))
        else finishExtraction a.1 a.2 (hx.2 h1)).1
        (if h1 : (!a.2.inconsistent && !a.2.terminationFlagged) = true then
          (if h2 : (!(a.1.extractXorGates a.2 (hx.1 h1).1).2.inconsistent &&
              !(a.1.extractXorGates a.2 (hx.1 h1).1).2.terminationFlagged) = true then
            finishExtraction ((a.1.extractXorGates a.2 (hx.1 h1).1).1.extractIteGates
              (a.1.extractXorGates a.2 (hx.1 h1).1).2 (((hx.1 h1).2 (hx.1 h1).1).1 h2).1).1
              ((a.1.extractXorGates a.2 (hx.1 h1).1).1.extractIteGates
              (a.1.extractXorGates a.2 (hx.1 h1).1).2 (((hx.1 h1).2 (hx.1 h1).1).1 h2).1).2
              ((((hx.1 h1).2 (hx.1 h1).1).1 h2).2 (((hx.1 h1).2 (hx.1 h1).1).1 h2).1)
          else finishExtraction (a.1.extractXorGates a.2 (hx.1 h1).1).1 (a.1.extractXorGates a.2 (hx.1 h1).1).2
            (((hx.1 h1).2 (hx.1 h1).1).2 h2))
        else finishExtraction a.1 a.2 (hx.2 h1)).2 := by
  have ht := h.term
  have cons : ∀ (x : Closure × Solver), (!x.2.inconsistent && !x.2.terminationFlagged) = true →
      x.2.inconsistent = false := by
    intro x g; revert g; cases x.2.inconsistent <;> simp
  refine ⟨⟨fun g => ?_, fun g => (finish_spec h hc).1⟩, fun hx => ?_⟩
  · have ea := h.2 (cons a g)
    obtain ⟨x1, x2⟩ := xor_spec ea
    refine ⟨x1, fun hx => ⟨fun g2 => ?_, fun _ => (finish_spec (x2 hx) hc).1⟩⟩
    obtain ⟨i1, i2⟩ := ite_spec ((x2 hx).2 (cons _ g2))
    exact ⟨i1, fun hi => (finish_spec (i2 hi) hc).1⟩
  · split
    · rename_i g
      have ea := h.2 (cons a g)
      obtain ⟨-, x2⟩ := xor_spec ea
      split
      · rename_i g2
        obtain ⟨-, i2⟩ := ite_spec ((x2 _).2 (cons _ g2))
        exact (finishH_spec (i2 _) hc).2 _
      · exact (finishH_spec (x2 _) hc).2 _
    · exact (finishH_spec h hc).2 _

/-- `extract_gates`. -/
theorem extract_spec {s0 u : Solver} (hR : Root Φ u) (hc : Cont Φ s0 Φ u) :
    (init u).ExtractPre u ∧
      ∀ h, WOH Φ s0 ((init u).extractGates u h).1 ((init u).extractGates u h).2 := by
  obtain ⟨e1, e2⟩ := enter_spec hR
  obtain ⟨b1, b2⟩ := extractBinaries_spec e1 e2 (enter_sorted hR)
  refine ⟨⟨b1, fun hb => ?_⟩, fun h => ?_⟩
  · obtain ⟨a1, a2⟩ := and_spec (b2 hb).1 (b2 hb).2
    exact ⟨a1, fun ha => (afterAnd_spec hc (a2 ha)).1⟩
  · obtain ⟨-, a2⟩ := and_spec (b2 h.1).1 (b2 h.1).2
    exact (afterAnd_spec hc (a2 (h.2 h.1).1)).2 ((h.2 h.1).2 (h.2 h.1).1)

end Closure
end LeanKissat
