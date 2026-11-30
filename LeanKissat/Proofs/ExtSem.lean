import LeanKissat.Core.Solver
import Std.Sat.CNF

/-!
# The semantics of the extension stack

An abstract version of `kissat_extend` (extend.c) on partial assignments of the external
variables. The stack is read from the top (`ExtL`): the literals of a witness-labelled clause are
collected up to its witness (`blocking`); an unsatisfied clause is satisfied by assigning one of its
unassigned literals or, if all are false, by flipping the witness (`Step`).

`Rec F L G`: running the stack `L` on a partial assignment all of whose completions satisfy `G`
yields a partial assignment all of whose completions satisfy the input `F`. Pushing a clause `C`
with witness `w` keeps `Rec` when every assignment satisfying the new formula and `C` satisfies the
old formula (`V1`), and flipping `w` in an assignment satisfying the new formula but not `C` gives
an assignment satisfying the old formula (`V2`) (`rec_push`).
-/

namespace LeanKissat
namespace Ext
open Std.Sat

/-- A partial assignment of the external variables. -/
abbrev PA := Nat → Option Bool

/-- The value of the external literal `l` under the partial assignment `ρ`. -/
def val (ρ : PA) (l : Int) : Option Bool := (ρ l.natAbs).map (fun b => if l < 0 then !b else b)

/-- The value of the external literal `l` under the assignment `α`. -/
def tval (α : Nat → Bool) (l : Int) : Bool := if l < 0 then !α l.natAbs else α l.natAbs

/-- `ρ` with the external literal `l` true. -/
def set (ρ : PA) (l : Int) : PA := fun e => if e = l.natAbs then some (decide (0 < l)) else ρ e

/-- `α` with the external literal `l` true. -/
def flip (α : Nat → Bool) (l : Int) : Nat → Bool := fun e => if e = l.natAbs then decide (0 < l) else α e

/-- `α` completes the partial assignment `ρ`. -/
def Completes (ρ : PA) (α : Nat → Bool) : Prop := ∀ e b, ρ e = some b → α e = b

/-- `α` satisfies the clause `C` of external literals. -/
def CSat (C : List Int) (α : Nat → Bool) : Prop := ∃ l ∈ C, tval α l = true

/-- One witness-labelled clause `C` with witness `w` in `kissat_extend`. -/
def Step (C : List Int) (w : Int) (ρ ρ' : PA) : Prop :=
  ((∃ l ∈ C, val ρ l = some true) ∧ ρ' = ρ) ∨
  ((∀ l ∈ C, val ρ l ≠ some true) ∧ ∃ u ∈ C, val ρ u = none ∧ ρ' = set ρ u) ∨
  ((∀ l ∈ C, val ρ l = some false) ∧ ρ' = set ρ w)

/-- Running the extension stack, read from the top; `acc` are the literals of the current clause
  read so far. -/
inductive ExtL : List Extension → List Int → PA → PA → Prop where
  | nil (acc : List Int) (ρ : PA) : ExtL [] acc ρ ρ
  | lit {l : Int} {L : List Extension} {acc : List Int} {ρ ρ' : PA} :
      ExtL L (l :: acc) ρ ρ' → ExtL (⟨false, l⟩ :: L) acc ρ ρ'
  | wit {w : Int} {L : List Extension} {acc : List Int} {ρ ρ1 ρ' : PA} :
      Step (w :: acc) w ρ ρ1 → ExtL L [] ρ1 ρ' → ExtL (⟨true, w⟩ :: L) acc ρ ρ'

/-- The assignment `α` of the external variables satisfies the input `F` (variable `v` of `F` is
  the external variable `v + 1`). -/
def Sat (F : CNF Nat) (α : Nat → Bool) : Prop := ∀ c ∈ F.clauses.toList, ∃ l ∈ c.literals, α (l.1 + 1) = l.2

/-- The reconstruction property of the stack `L` for the formula `G`. -/
def Rec (F : CNF Nat) (L : List Extension) (G : (Nat → Bool) → Prop) : Prop :=
  ∀ ρ ρ', (∀ α, Completes ρ α → G α) → ExtL L [] ρ ρ' → ∀ α, Completes ρ' α → Sat F α

theorem Rec.mono {F : CNF Nat} {L : List Extension} {G G' : (Nat → Bool) → Prop} (h : Rec F L G)
    (hG : ∀ α, G' α → G α) : Rec F L G' :=
  fun ρ ρ' hρ hE α hα => h ρ ρ' (fun β hβ => hG β (hρ β hβ)) hE α hα

theorem rec_nil {F : CNF Nat} {G : (Nat → Bool) → Prop} (h : ∀ α, G α → Sat F α) : Rec F [] G := by
  intro ρ ρ' hρ hE α hα
  cases hE
  exact h α (hρ α hα)

theorem extL_lits (nb : List Int) : ∀ (X : List Extension) (acc : List Int) (ρ ρ' : PA),
    ExtL (nb.map (fun l => (⟨false, l⟩ : Extension)) ++ X) acc ρ ρ' → ExtL X (nb.reverse ++ acc) ρ ρ' := by
  induction nb with
  | nil => intro X acc ρ ρ' h; simpa using h
  | cons l nb ih =>
    intro X acc ρ ρ' h
    simp only [List.map_cons, List.cons_append] at h
    cases h with
    | lit h => have := ih X (l :: acc) ρ ρ' h; simpa using this

theorem val_some_of_completes {ρ : PA} {α : Nat → Bool} (h : Completes ρ α) {l : Int} {b : Bool}
    (hv : val ρ l = some b) : tval α l = b := by
  unfold val at hv; unfold tval
  cases e : ρ l.natAbs with
  | none => rw [e] at hv; simp at hv
  | some c =>
    rw [e] at hv; simp only [Option.map_some, Option.some.injEq] at hv
    rw [h _ _ e]; exact hv

theorem completes_of_set {ρ : PA} {u : Int} (hu : val ρ u = none) {α : Nat → Bool}
    (h : Completes (set ρ u) α) : Completes ρ α := by
  intro e b he
  by_cases ee : e = u.natAbs
  · subst ee; unfold val at hu; rw [he] at hu; simp at hu
  · have := h e b; unfold set at this; rw [ite_eq_right ee] at this; exact this he

theorem tval_set {ρ : PA} {u : Int} (hu0 : u ≠ 0) {α : Nat → Bool} (h : Completes (set ρ u) α) :
    tval α u = true := by
  have := h u.natAbs (decide (0 < u)) (by unfold set; simp)
  unfold tval; rw [this]
  by_cases hp : 0 < u
  · simp [hp]; omega
  · have : u < 0 := by omega
    simp [hp, this]

/-- Pushing the witness-labelled clause `w :: nb.reverse` with witness `w` on the stack `L`. -/
theorem rec_push {F : CNF Nat} {L : List Extension} {Ghi Glo : (Nat → Bool) → Prop} {w : Int}
    {nb : List Int} (hR : Rec F L Glo) (h0 : ∀ l ∈ w :: nb.reverse, l ≠ 0)
    (V1 : ∀ α, Ghi α → CSat (w :: nb.reverse) α → Glo α)
    (V2 : ∀ α, Ghi α → ¬ CSat (w :: nb.reverse) α → Glo (flip α w)) :
    Rec F (nb.map (fun l => (⟨false, l⟩ : Extension)) ++ ⟨true, w⟩ :: L) Ghi := by
  intro ρ ρ'' hG hE α hα
  have hE' := extL_lits nb _ [] ρ ρ'' hE
  rw [List.append_nil] at hE'
  cases hE' with
  | @wit _ _ _ _ ρ1 _ hS hL =>
    refine hR ρ1 ρ'' (fun β hβ => ?_) hL α hα
    rcases hS with ⟨⟨l, hl, hv⟩, rfl⟩ | ⟨_, u, hu, hun, rfl⟩ | ⟨hall, rfl⟩
    · exact V1 β (hG β hβ) ⟨l, hl, val_some_of_completes hβ hv⟩
    · exact V1 β (hG β (completes_of_set hun hβ)) ⟨u, hu, tval_set (h0 u hu) hβ⟩
    · have hw0 : w ≠ 0 := h0 w (by simp)
      -- the assignment with `w` false
      let β0 : Nat → Bool := fun e => if e = w.natAbs then !decide (0 < w) else β e
      have hβ0 : Completes ρ β0 := by
        intro e b he
        by_cases ee : e = w.natAbs
        · subst ee
          have hv := hall w (by simp)
          unfold val at hv; rw [he] at hv; simp only [Option.map_some, Option.some.injEq] at hv
          show (if w.natAbs = w.natAbs then !decide (0 < w) else β w.natAbs) = b
          rw [ite_eq_left rfl]
          by_cases hp : 0 < w
          · have : ¬ w < 0 := by omega
            simp [this] at hv; simp [hp, hv]
          · have : w < 0 := by omega
            simp [this] at hv; simp [hp]; cases b <;> simp_all
        · show (if e = w.natAbs then !decide (0 < w) else β e) = b
          rw [ite_eq_right ee]
          have := hβ e b; unfold set at this; rw [ite_eq_right ee] at this; exact this he
      have hn : ¬ CSat (w :: nb.reverse) β0 := by
        rintro ⟨l, hl, hv⟩
        rw [val_some_of_completes hβ0 (hall l hl)] at hv; simp at hv
      have := V2 β0 (hG β0 hβ0) hn
      have e : flip β0 w = β := by
        funext e
        unfold flip
        by_cases ee : e = w.natAbs
        · rw [ite_eq_left ee]
          have := hβ e (decide (0 < w)) (by unfold set; rw [ite_eq_left ee])
          rw [this]
        · rw [ite_eq_right ee]; show (if e = w.natAbs then !decide (0 < w) else β e) = β e; rw [ite_eq_right ee]
      rw [e] at this; exact this

end Ext
end LeanKissat
