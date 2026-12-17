import LeanKissat.Proofs.FastelLimited

/-!
# An attempt to eliminate a variable (`try_to_fast_eliminate`)

`tryToFastEliminate_spec`: from the invariant `FH` at the head of the candidate loop, an attempt
(flushing the occurrences of both literals, counting the resolvents unless the product of the
occurrences is within `fastelim`, and eliminating the pivot) gives a refuted state at level 0 or
the invariant `FA` with the trail at the head of the attempt.
-/

namespace LeanKissat
namespace Solver

section Attempt
variable {Φ : (Nat → Bool) → Prop}

/-- `try_to_fast_eliminate`: the flushes keep `FH`; the elimination (directly or after the counting)
  keeps `FA` with the trail of the start, unless the formula is found unsatisfiable. -/
theorem tryToFastEliminate_spec {E s : Solver} (h : FH Φ E s) (p : UInt32) :
    ((s.tryToFastEliminate p).2.inconsistent = true → (¬ ∃ β, Φ β) ∧ (s.tryToFastEliminate p).2.level = 0) ∧
    ((s.tryToFastEliminate p).2.inconsistent = false → FA Φ E s.trailL (s.tryToFastEliminate p).2) := by
  have keep : ∀ t : Solver, FA Φ E s.trailL t →
      (t.inconsistent = true → (¬ ∃ β, Φ β) ∧ t.level = 0) ∧ (t.inconsistent = false → FA Φ E s.trailL t) :=
    fun t F => ⟨fun e => absurd (F.incons.symm.trans e) (by simp), fun _ => F⟩
  unfold tryToFastEliminate
  by_cases ha : (!s.isActive p) = true
  · rw [ite_eq_left ha]; exact keep s h
  rw [ite_eq_right ha]
  have hact : actF s.flags p.toNat = true := by
    have : s.isActive p = true := by simpa using ha
    exact this
  have hA : ActF s.flags s.asg s.vars.toNat := h.di.shd.act.core
  have hlt : p.toNat < s.vars.toNat := hA.bound _ hact
  have hv30 : s.vars.toNat < 2 ^ 30 := h.di.shd.inv.ws.varsBound
  have hL : IDX (LIT p) = p := IDX_LIT' p (by omega)
  dsimp only
  have O1 := flushOcc_spec h (LIT p)
  generalize s.flushOccurrences (LIT p) = r1 at O1 ⊢
  obtain ⟨pos, s1⟩ := r1
  dsimp only at O1 ⊢
  obtain ⟨F1, -, -, el1, v1, op1, as1, kp1, ac1⟩ := O1
  have htr1 : s1.trailL = s.trailL := by unfold trailL; rw [as1]
  have F1' : FA Φ E s.trailL s1 := by rw [← htr1]; exact F1
  split
  · exact keep s1 F1'
  rename_i hpos
  have O2 := flushOcc_spec F1 (NOT (LIT p))
  generalize s1.flushOccurrences (NOT (LIT p)) = r2 at O2 ⊢
  obtain ⟨neg, s2⟩ := r2
  dsimp only at O2 ⊢
  obtain ⟨F2, -, oth2, el2, v2, op2, as2, kp2, ac2⟩ := O2
  have htr2 : s2.trailL = s.trailL := by unfold trailL; rw [as2, as1]
  have F2' : FA Φ E s.trailL s2 := by rw [← htr2]; exact F2
  split
  · exact keep s2 F2'
  rename_i hneg
  split
  · exact keep s2 F2'
  have hv2 : s2.vars = s.vars := v2.trans v1
  have W : XW s2 p := by
    refine ⟨by rw [hv2]; exact hlt, fun l hl w hw => ?_, fun l hl w hw hb => ?_⟩
    · rcases (IDX_eq_iff l (LIT p)).mp (by rw [hl, hL]) with rfl | rfl
      · have e : s2.watchesOf (LIT p) = s1.watchesOf (LIT p) := oth2 _ (lit_toNat_ne_not (LIT p))
        rw [e] at hw
        have k := kp1 (by omega) w hw
        rw [keepW_congr (fun v => (el2 v).trans (el1 v))]; exact k
      · have k := kp2 (by rw [op1]; omega) w hw
        rw [keepW_congr el2]; exact k
    · have hvl : (fv s2).ValidLit l := by unfold ValidLit; rw [hl]; show p.toNat < s2.vars.toNat; rw [hv2]; exact hlt
      have hw' : w ∈ ((fv s2).watchesOf l).data.toList := by
        rw [fv_watchesOf_lo s2 (validLit_lt hvl), fvL_data, List.mem_filter]
        exact ⟨hw, keepW_large hb⟩
      exact (F2.di.wof hvl hw').2 hb |>.1
  have hact2 : actF s2.flags p.toNat = true := by rw [ac2, ac1]; exact hact
  split
  · exact doFastEliminate_spec F2' W hact2
  have R := resolventsLimited_spec F2' W s2.options.fastelim
  generalize s2.resolventsLimited p s2.options.fastelim = r3 at R ⊢
  obtain ⟨lim, s3⟩ := r3
  dsimp only at R ⊢
  cases lim
  · rw [ite_eq_right (by simp)]
    exact ⟨R.1.1, fun e => (R.1.2 e).1⟩
  · rw [ite_eq_left rfl]
    obtain ⟨F3, X3⟩ := R.1.2 (R.2 rfl)
    exact doFastEliminate_spec F3 (W.crf X3) (by rw [X3.act]; exact hact2)

end Attempt

end Solver
end LeanKissat
