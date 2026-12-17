import LeanKissat.Proofs.ProbeInv
import LeanKissat.Proofs.ProbeBF
import LeanKissat.Proofs.CongTop

/-!
# Congruence closure (`kissat_congruence`)

The interface of the congruence closure proofs to probing and preprocessing:

* `congPre_of`: the erased certificate `CongPre` of `kissat_congruence` holds during probing
  (`PGood`);
* `congruence_res`: congruence closure keeps `PGood` (for the same formula) or stops;
* `congruence_lcw`: it keeps binaries-first watch lists (`LcwOK`).
-/

namespace LeanKissat
namespace Solver

variable {Φ : (Nat → Bool) → Prop}

/-- The root state at the start of the body of `kissat_congruence`. -/
theorem cong_root {s0 t : Solver} (h : PGood Φ s0 t) (hi : t.inconsistent = false)
    (ht : t.terminationFlagged = false) :
    Closure.Root Φ (INC! t closures) ∧ Cont Φ s0 Φ (INC! t closures) := by
  have h1 : PGood Φ s0 (INC! t closures) := h.of_sfr (by sf_rfl)
  obtain ⟨q1, q2, q3, q4, q5⟩ := h1.2 hi
  exact ⟨⟨q1, hi, q3, q4, q5, ht⟩, q2⟩

/-- The certificate of `kissat_congruence` from the invariant of probing. -/
theorem congPre_of {s0 t : Solver} (h : PGood Φ s0 t) (_hn : t.notPorted = false) : CongPre t := by
  intro h1 _ _ _ h5 _
  obtain ⟨r1, r2⟩ := cong_root h (by simpa using h1) (by simpa using h5)
  exact (Closure.run_top r1 r2).1

/-- The end of `kissat_congruence` after the body: `reset_repr`, the delay and the result. -/
def congFinish (r : Closure × Solver) : Bool × Solver :=
  let c := r.1
  let s := r.2
  let equivalent := UInt32.ofNat (c.resetRepr s)
  let s := { s with active := s.active - equivalent }
  let s := if !s.inconsistent then { s with active := s.active + equivalent } else s
  let d := s.delays.congruence
  let d := if kissatAverage equivalent.toFloat s.active.toFloat < 0.001 then bumpDelay d
    else reduceDelay d
  let s := { s with delays := { s.delays with congruence := d } }
  let s := if s.outOfResources then { s with notPorted := true } else s
  (equivalent != 0, s)

theorem congruence_eq_finish (s : Solver) (h : CongPre s) (h1 : ¬ s.inconsistent = true)
    (h2 : ¬ (s.options.congruence == 0) = true)
    (h3 : ¬ (s.options.congruenceands == 0 && s.options.congruenceites == 0 &&
      s.options.congruencexors == 0) = true)
    (h4 : ¬ (s.options.congruenceonce != 0 && s.stats.closures != 0) = true)
    (h5 : ¬ s.terminationFlagged = true) (h6 : ¬ (s.delays.congruence.count != 0) = true) :
    s.congruence h = congFinish ((INC! s closures).congruenceRun (h h1 h2 h3 h4 h5 h6)) := by
  unfold congruence
  rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h3), dite_eq_right_of_eq_false (eq_false h4), dite_eq_right_of_eq_false (eq_false h5)]
  dsimp only
  rw [dite_eq_right_of_eq_false (eq_false h6)]
  rfl

/-- The end of `kissat_congruence` keeps the invariant of probing or stops. -/
theorem congFinish_spec {s0 : Solver} (r : Closure × Solver) (h : Closure.FinOK Φ s0 r.2) :
    PRes Φ s0 (congFinish r).2 ∧ ((congFinish r).2.inconsistent = false → LcwOK (congFinish r).2) := by
  obtain ⟨c, s⟩ := r
  unfold congFinish
  dsimp only
  generalize UInt32.ofNat (c.resetRepr s) = e
  generalize (if kissatAverage e.toFloat _ < 0.001 then _ else _) = d
  obtain ⟨hg, hl⟩ := h
  split <;> split
  · exact ⟨Or.inl rfl, fun hi => hl hi⟩
  · exact ⟨Or.inr (hg.of_sfr (by sf_rfl)), fun hi => hl hi⟩
  · exact ⟨Or.inl rfl, fun hi => hl hi⟩
  · exact ⟨Or.inr (hg.of_sfr (by sf_rfl)), fun hi => hl hi⟩

/-- Congruence closure keeps the invariant of probing or stops, and keeps binaries-first watch
  lists. -/
theorem congruence_spec {s0 t : Solver} (h : PGood Φ s0 t) (hc : CongPre t) :
    PRes Φ s0 (t.congruenceEntry hc).2 ∧ ((t.inconsistent = false → LcwOK t) →
      (t.congruenceEntry hc).2.inconsistent = false → LcwOK (t.congruenceEntry hc).2) := by
  unfold congruenceEntry
  by_cases h1 : t.inconsistent = true
  · unfold congruence; rw [dite_eq_left_of_eq_true (eq_true h1)]; exact ⟨Or.inr h, id⟩
  by_cases h2 : (t.options.congruence == 0) = true
  · unfold congruence; rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]; exact ⟨Or.inr h, id⟩
  by_cases h3 : (t.options.congruenceands == 0 && t.options.congruenceites == 0 &&
      t.options.congruencexors == 0) = true
  · unfold congruence; rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2), dite_eq_left_of_eq_true (eq_true h3)]; exact ⟨Or.inr h, id⟩
  by_cases h4 : (t.options.congruenceonce != 0 && t.stats.closures != 0) = true
  · unfold congruence; rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h3), dite_eq_left_of_eq_true (eq_true h4)]; exact ⟨Or.inr h, id⟩
  by_cases h5 : t.terminationFlagged = true
  · unfold congruence; rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h3), dite_eq_right_of_eq_false (eq_false h4), dite_eq_left_of_eq_true (eq_true h5)]; exact ⟨Or.inr h, id⟩
  by_cases h6 : (t.delays.congruence.count != 0) = true
  · unfold congruence; rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h3), dite_eq_right_of_eq_false (eq_false h4), dite_eq_right_of_eq_false (eq_false h5)]
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true h6)]
    exact ⟨Or.inr (h.of_sfr (by sf_rfl)), fun hl hi => hl hi⟩
  rw [congruence_eq_finish t hc h1 h2 h3 h4 h5 h6]
  have hi1 : t.inconsistent = false := by simpa using h1
  have ht5 : t.terminationFlagged = false := by simpa using h5
  have hR := cong_root h hi1 ht5
  have q := (Closure.run_top hR.1 hR.2).2 (hc h1 h2 h3 h4 h5 h6)
  obtain ⟨q1, q2⟩ := congFinish_spec _ q
  exact ⟨q1, fun _ => q2⟩

/-- Congruence closure keeps the invariant of probing or stops. -/
theorem congruence_res {s0 t : Solver} (h : PGood Φ s0 t) (_hn : t.notPorted = false) (hc : CongPre t) :
    PRes Φ s0 (t.congruenceEntry hc).2 :=
  (congruence_spec h hc).1

/-- Congruence closure keeps binaries-first watch lists. -/
theorem congruence_lcw {s0 t : Solver} (h : PGood Φ s0 t) (_hn : t.notPorted = false) (hc : CongPre t)
    (hl : t.inconsistent = false → LcwOK t) :
    (t.congruenceEntry hc).2.inconsistent = false → LcwOK (t.congruenceEntry hc).2 :=
  (congruence_spec h hc).2 hl

/-! ### The steps of probing and preprocessing -/

theorem congStepB_snd (t : Solver) (hc : t.notPorted = false → CongPre t) :
    (congStepB t hc).2 = congStep t hc := rfl

theorem congStep_np {t : Solver} (hc : t.notPorted = false → CongPre t) (hn : t.notPorted = true) :
    congStep t hc = t := by
  unfold congStep congStepB; rw [dite_eq_left_of_eq_true (by simpa using hn)]

theorem congStep_res {s0 t : Solver} (h : PRes Φ s0 t) (hc : t.notPorted = false → CongPre t) :
    PRes Φ s0 (congStep t hc) := by
  unfold congStep congStepB
  split
  · exact h
  · rename_i hn
    have hn' : t.notPorted = false := by simpa using hn
    rcases h with q | q
    · rw [hn'] at q; exact absurd q (by decide)
    · exact congruence_res q hn' _

theorem congStep_lcw {s0 t : Solver} (h : PRes Φ s0 t) (hc : t.notPorted = false → CongPre t)
    (hl : t.notPorted = false → t.inconsistent = false → LcwOK t) :
    (congStep t hc).notPorted = false → (congStep t hc).inconsistent = false → LcwOK (congStep t hc) := by
  unfold congStep congStepB
  split
  · exact fun e => hl e
  · rename_i hn
    have hn' : t.notPorted = false := by simpa using hn
    rcases h with q | q
    · rw [hn'] at q; exact absurd q (by decide)
    · exact fun _ => congruence_lcw q hn' _ (hl hn')

/-- The certificate of a congruence step from the invariant of probing. -/
theorem congPre_of_res {s0 t : Solver} (h : PRes Φ s0 t) (hn : t.notPorted = false) : CongPre t := by
  rcases h with q | q
  · rw [hn] at q; exact absurd q (by decide)
  · exact congPre_of q hn

end Solver
end LeanKissat
