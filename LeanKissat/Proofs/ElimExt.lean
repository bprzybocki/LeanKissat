import LeanKissat.Proofs.SubstCov

/-!
# The extension stack of an eliminated variable

`weaken_clauses` (eliminate.c) pushes the clauses of the eliminated literal `w` (witness `w`)
and then either the unit `¬w` (`incremental = 0`) or the clauses of `¬w` (witness `¬w`). Every
assignment satisfying the remaining formula and the resolvents extends to one satisfying the
removed clauses (`rec_elim`): `w` is set to false unless a clause of `w` needs it, and then every
clause of `¬w` is satisfied by its resolvent with that clause.
-/

namespace LeanKissat
namespace Ext
open Std.Sat

/-- The witness-labelled clauses `Cs` (the clause literals in push order) with witness `w` pushed
  in order on the stack `L` (read from the top). -/
def blocks (w : Int) : List (List Int) → List Extension → List Extension
  | [], L => L
  | C :: Cs, L => blocks w Cs (C.reverse.map (fun l => (⟨false, l⟩ : Extension)) ++ ⟨true, w⟩ :: L)

/-- Pushing clauses with witness `w`: an assignment of `K` falsifying one of them gives one of `K`
  after making `w` true. -/
theorem rec_blocks {F : CNF Nat} {w : Int} (hw0 : w ≠ 0) (K : (Nat → Bool) → Prop) :
    ∀ (Cs : List (List Int)) (L : List Extension),
      (∀ C ∈ Cs, ∀ l ∈ C, l ≠ 0) →
      (∀ C ∈ Cs, ∀ α, K α → ¬ CSat (w :: C) α → K (flip α w)) →
      Rec F L (fun α => K α ∧ ∀ C ∈ Cs, CSat (w :: C) α) →
      Rec F (blocks w Cs L) K := by
  intro Cs
  induction Cs with
  | nil =>
    intro L _ _ hR
    exact hR.mono (fun α hα => ⟨hα, fun C hC => absurd hC (by simp)⟩)
  | cons C Cs ih =>
    intro L h0 hV hR
    apply ih _ (fun C' hC' => h0 C' (List.mem_cons_of_mem _ hC'))
      (fun C' hC' => hV C' (List.mem_cons_of_mem _ hC'))
    have hr := rec_push (F := F) (L := L) (w := w) (nb := C.reverse)
      (Ghi := fun α => K α ∧ ∀ C' ∈ Cs, CSat (w :: C') α) hR
      (fun l hl => by
        simp only [List.reverse_reverse, List.mem_cons] at hl
        rcases hl with rfl | hl
        · exact hw0
        · exact h0 C (by simp) l hl)
      (fun α ⟨hK, hCs⟩ hC => ⟨hK, fun C' hC' => by
        simp only [List.mem_cons] at hC'
        rcases hC' with rfl | hC'
        · rw [List.reverse_reverse] at hC; exact hC
        · exact hCs C' hC'⟩)
      (fun α ⟨hK, _⟩ hC => ⟨hV C (by simp) α hK (by rw [List.reverse_reverse] at hC; exact hC),
        fun C' _ => ⟨w, by simp, tval_flip_self α hw0⟩⟩)
    exact hr

/-- The assignment `α` satisfies the clause `C` (without the literal `w`) or the clause `D`. -/
def ResOK (α : Nat → Bool) (C D : List Int) : Prop := CSat C α ∨ CSat D α

theorem csat_cons_of {α : Nat → Bool} {w : Int} {C : List Int} (h : CSat C α) : CSat (w :: C) α := by
  obtain ⟨l, hl, hv⟩ := h; exact ⟨l, List.mem_cons_of_mem _ hl, hv⟩

theorem csat_flip {α : Nat → Bool} {w : Int} {C : List Int} (hC : ∀ l ∈ C, l.natAbs ≠ w.natAbs) :
    CSat C (flip α w) ↔ CSat C α := by
  constructor
  · rintro ⟨l, hl, hv⟩; exact ⟨l, hl, by rw [tval_flip_ne α (hC l hl)] at hv; exact hv⟩
  · rintro ⟨l, hl, hv⟩; exact ⟨l, hl, by rw [tval_flip_ne α (hC l hl)]; exact hv⟩

/-- Eliminating the variable of the external literal `w`: `Base` does not depend on the variable,
  every clause of `¬w` (`Ds`) is without the variable, and every pair of them has a
  satisfied resolvent under `Res`. With `opt` the unit `¬w` is pushed instead of the clauses of
  `¬w`. -/
theorem rec_elim {F : CNF Nat} {L : List Extension} {w : Int} (hw0 : w ≠ 0) {Base Res Old : (Nat → Bool) → Prop}
    (Cs Ds : List (List Int))
    (hCs0 : ∀ C ∈ Cs, ∀ l ∈ C, l ≠ 0) (hDs0 : ∀ D ∈ Ds, ∀ l ∈ D, l ≠ 0)
    (hDv : ∀ D ∈ Ds, ∀ l ∈ D, l.natAbs ≠ w.natAbs)
    (hB : ∀ α b, Base α → Base (fun e => if e = w.natAbs then b else α e))
    (hRes : ∀ α b, Res α → Res (fun e => if e = w.natAbs then b else α e))
    (hRC : ∀ α, Res α → ∀ C ∈ Cs, ∀ D ∈ Ds, ResOK α C D)
    (hOld : ∀ α, Base α → Res α → (∀ C ∈ Cs, CSat (w :: C) α) → (∀ D ∈ Ds, CSat (-w :: D) α) → Old α)
    (hR : Rec F L Old) (opt unit : Bool) (hu : opt = true → unit = false → Ds = []) :
    Rec F (if opt then (if unit then ⟨true, -w⟩ :: blocks w Cs L else blocks w Cs L)
      else blocks (-w) Ds (blocks w Cs L)) (fun α => Base α ∧ Res α) := by
  have hnw0 : -w ≠ 0 := by omega
  have hnabs : (-w).natAbs = w.natAbs := Int.natAbs_neg w
  have fB : ∀ α (v : Int), v.natAbs = w.natAbs → Base α → Base (flip α v) := fun α v hv h => by
    rw [flip_eq, hv]; exact hB α _ h
  have fR : ∀ α (v : Int), v.natAbs = w.natAbs → Res α → Res (flip α v) := fun α v hv h => by
    rw [flip_eq, hv]; exact hRes α _ h
  -- the clauses of `w`
  let K : (Nat → Bool) → Prop := fun α => Base α ∧ Res α ∧ ∀ D ∈ Ds, CSat (-w :: D) α
  have hP : Rec F (blocks w Cs L) K := by
    apply rec_blocks hw0 K Cs L hCs0
    · intro C hC α ⟨hb, hr, hd⟩ hn
      refine ⟨fB α w rfl hb, fR α w rfl hr, fun D hD => ?_⟩
      have hCf : ¬ CSat C α := fun h => hn (csat_cons_of h)
      rcases hRC α hr C hC D hD with h | h
      · exact absurd h hCf
      · exact csat_cons_of ((csat_flip (hDv D hD)).mpr h)
    · exact hR.mono (fun α ⟨⟨hb, hr, hd⟩, hc⟩ => hOld α hb hr hc hd)
  cases opt with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    apply rec_blocks hnw0 (fun α => Base α ∧ Res α) Ds _ hDs0
    · intro D _ α ⟨hb, hr⟩ _
      exact ⟨fB α (-w) hnabs hb, fR α (-w) hnabs hr⟩
    · exact hP.mono (fun α ⟨⟨hb, hr⟩, hd⟩ => ⟨hb, hr, hd⟩)
  | true =>
    simp only [ite_true]
    cases unit with
    | false =>
      have hD := hu rfl rfl
      simp only [Bool.false_eq_true, ite_false]
      exact hP.mono (fun α ⟨hb, hr⟩ => ⟨hb, hr, fun D h => by rw [hD] at h; simp at h⟩)
    | true =>
      simp only [ite_true]
      have := rec_push (F := F) (L := blocks w Cs L) (w := -w) (nb := []) (Ghi := fun α => Base α ∧ Res α) hP
          (fun l hl => by simp at hl; rw [hl]; exact hnw0)
          (fun α ⟨hb, hr⟩ hc => ⟨hb, hr, fun D _ => by
            obtain ⟨l, hl, hv⟩ := hc; simp at hl; rw [hl] at hv; exact ⟨-w, by simp, hv⟩⟩)
          (fun α ⟨hb, hr⟩ _ => ⟨fB α (-w) hnabs hb, fR α (-w) hnabs hr, fun D _ =>
            ⟨-w, by simp, tval_flip_self α hnw0⟩⟩)
      simpa using this

end Ext
end LeanKissat
