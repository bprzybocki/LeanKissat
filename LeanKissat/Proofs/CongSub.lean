import LeanKissat.Proofs.CongCI
import LeanKissat.Proofs.VivifyRoot

/-!
# Congruence closure: clauses of the database up to root-level literals

`Sub t d` is the per-clause condition of `IrrMono`: the clause `d` is satisfied at the root of
`t` or subsumed, up to root-false literals, by an irredundant clause of `t`. It is kept by every
step with `IrrMono`, it holds under the models of the formula and under every assignment
satisfying `t` (`TauOK`), and at a propagated root state it is never falsified and propagates
(`Sub.not_allFalse`, `Sub.unit`).

The closure uses it for the binary clauses of the representative links and for the four clauses
of the ITE gates.
-/

namespace LeanKissat
namespace Closure
open Solver

/-- `d` is satisfied at the root of `t` or subsumed by an irredundant clause of `t` up to
  root-false literals. -/
def Sub (t : Solver) (d : List Lit) : Prop :=
  (∃ x, t.RootTrue x ∧ t.InR d x) ∨ ∃ d', t.InIrrDB d' ∧ ∀ x ∈ d', t.InR d x

theorem Sub.of_irr {t : Solver} {d : List Lit} (h : t.InIrrDB d) : Sub t d :=
  Or.inr ⟨d, h, fun _ hx => Or.inl hx⟩

theorem Sub.mono {s t : Solver} (h : IrrMono s t) {d : List Lit} (hs : Sub s d) : Sub t d := by
  rcases hs with ⟨x, hr, hx⟩ | ⟨d', hd', hsub⟩
  · exact Or.inl ⟨x, h.roots x hr, hx.mono h.roots⟩
  · rcases h.irr d' hd' with ⟨x, hr, hx⟩ | ⟨d'', hd'', hsub'⟩
    · exact Or.inl ⟨x, hr, hx.trans h.roots hsub⟩
    · exact Or.inr ⟨d'', hd'', fun x hx => (hsub' x hx).trans h.roots hsub⟩

/-- A clause containing a subsumed clause up to more literals. -/
theorem Sub.weaken {t : Solver} {d e : List Lit} (hs : Sub t d) (he : ∀ x ∈ d, x ∈ e) : Sub t e := by
  have hR : ∀ x, t.InR d x → t.InR e x := fun x h => h.imp_left (he x)
  rcases hs with ⟨x, hr, hx⟩ | ⟨d', hd', hsub⟩
  · exact Or.inl ⟨x, hr, hR x hx⟩
  · exact Or.inr ⟨d', hd', fun x hx => hR x (hsub x hx)⟩

theorem not_rootTrue_both {t : Solver} (hc : t.Core) {x : Lit} (h1 : t.RootTrue x) (h2 : t.RootTrue (NOT x)) :
    False := by
  have := (hc.valCons x).1.mp h1.1
  exact (hc.valCons (NOT x)).2 ⟨h2.1, this⟩

/-- Under an assignment satisfying `t`. -/
theorem Sub.tau {t : Solver} {d : List Lit} (hs : Sub t d) {τ : Lit → Bool} (hτ : TauOK t τ) :
    ∃ x ∈ d, τ x = true := by
  have hR : ∀ x, t.InR d x → τ x = true → x ∈ d := by
    intro x h hx
    rcases h with h | h
    · exact h
    · have := hτ.roots _ h; rw [hτ.neg, hx] at this; simp at this
  rcases hs with ⟨x, hr, hx⟩ | ⟨d', hd', hsub⟩
  · have ht := hτ.roots x hr
    exact ⟨x, hR x hx ht, ht⟩
  · obtain ⟨y, hy, ht⟩ := hτ.irr d' hd'
    exact ⟨y, hR y (hsub y hy) ht, ht⟩

/-- Under the models of the formula. -/
theorem Sub.implied {Φ : (Nat → Bool) → Prop} {t : Solver} (hS : SInv Φ t) {d : List Lit} (hs : Sub t d) :
    Implied Φ d := by
  intro β hβ
  have hR : ∀ x, t.InR d x → litVal β x = true → x ∈ d := by
    intro x h hx
    rcases h with h | h
    · exact h
    · obtain ⟨y, hy, hv⟩ := hS.roots _ h.1 h.2 β hβ
      simp at hy; subst hy; rw [litVal_NOT, hx] at hv; simp at hv
  rcases hs with ⟨x, hr, hx⟩ | ⟨d', hd', hsub⟩
  · obtain ⟨y, hy, hv⟩ := hS.roots _ hr.1 hr.2 β hβ
    simp at hy; subst hy
    exact ⟨y, hR y hx hv, hv⟩
  · have hdb : t.InDB d' := by
      rcases hd' with ⟨r, h1, _, rfl⟩ | ⟨a, b, h1, rfl⟩
      · exact Or.inl ⟨r, h1, rfl⟩
      · exact Or.inr ⟨a, b, h1, rfl⟩
    obtain ⟨y, hy, hv⟩ := hS.db _ hdb β hβ
    exact ⟨y, hR y (hsub y hy) hv, hv⟩

/-! ### Unit propagation at a propagated root state -/

theorem litsL_eq_cons2' {a : Arena} {r : Ref} (h : 2 ≤ (a.size r).toNat) :
    a.litsL r = a.lit r 0 :: a.lit r 1 :: (a.litsL r).drop 2 := by
  have hl : 2 ≤ (a.litsL r).length := by rw [Arena.length_litsL]; exact h
  match hL : a.litsL r, hl with
  | x :: y :: rest, _ =>
    obtain ⟨e0, e1⟩ := litsL_cons2 hL
    rw [e0, e1]; rfl

section UPC
variable {Φ : (Nat → Bool) → Prop} {s : Solver}

/-- A false literal of a propagated root state is propagated. -/
theorem propFalse_of_root (hs : SInv Φ s) (hl : s.level = 0) (hp : s.propagate = s.trailL.length)
    {w : Lit} (hw : s.IsFalse w) : ∃ k, s.PropFalseAt s.propagate w k := by
  have hc := hs.core
  have ht : s.IsTrue (NOT w) := (hc.valCons (NOT w)).1.mpr (by rw [NOT_NOT]; exact hw)
  by_cases hm : NOT w ∈ s.trailL
  · obtain ⟨p, hp', e⟩ := List.getElem_of_mem hm
    exact ⟨s.pushLevel p, hw, Or.inl ⟨p, by rw [List.getElem?_eq_getElem hp', e], by rw [hp]; exact hp', rfl⟩⟩
  · have h0 := hs.levelOK.trueLe _ ht
    rw [hl, hc.lvlVar] at h0
    exact ⟨0, hw, Or.inr ⟨hm, by simpa using h0, rfl⟩⟩

/-- At a propagated root state, a database clause all of whose literals other than `x` are false
  has `x` true. -/
theorem inDB_unit (hS : SearchInv Φ s) (hl : s.level = 0) (hp : s.propagate = s.trailL.length)
    {c : List Lit} (hc : s.InDB c) {x : Lit} (hf : ∀ y ∈ c, y ≠ x → s.IsFalse y) : s.IsTrue x := by
  have hs := hS.inv
  have hco := hs.core
  have hW := hs.ws
  -- a true literal of `c` is `x`
  have htx : ∀ t ∈ c, s.IsTrue t → s.IsTrue x := by
    intro t ht htt
    by_cases e : t = x
    · rw [← e]; exact htt
    · exact absurd ⟨htt, hf t ht e⟩ (hco.valCons t).2
  have hinv : ∀ d, s.InDB d → s.InvS d := hS.invS
  rcases hc with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
  · obtain ⟨h3, hnd, -, -, -, -, -⟩ := hW.live r hr
    have hsz : 2 ≤ (s.arena.size r).toNat := by omega
    have hcl : s.clauseL r = s.arena.lit r 0 :: s.arena.lit r 1 :: (s.arena.litsL r).drop 2 := by
      rw [clauseL_eq_litsL]; exact litsL_eq_cons2' hsz
    have hI := hinv _ (Or.inl ⟨r, hr, rfl⟩)
    rw [hcl] at hI hnd hf htx
    have hlen : 1 ≤ ((s.arena.litsL r).drop 2).length := by
      rw [List.length_drop, Arena.length_litsL]; omega
    generalize s.arena.lit r 0 = w0 at hI hnd hf htx
    generalize s.arena.lit r 1 = w1 at hI hnd hf htx
    generalize (s.arena.litsL r).drop 2 = rest at hI hnd hf htx hlen
    obtain ⟨y, rest', rfl⟩ : ∃ y rest', rest = y :: rest' := by
      cases rest with
      | nil => simp at hlen
      | cons y rest' => exact ⟨y, rest', rfl⟩
    have hne : w0 ≠ w1 := by intro e; rw [e] at hnd; simp at hnd
    by_cases e1 : w1 = x
    · -- `w0` is false
      have hw0 : s.IsFalse w0 := hf w0 (by simp) (by rw [← e1]; exact hne)
      obtain ⟨k, hk⟩ := propFalse_of_root hs hl hp hw0
      obtain ⟨t, ht, htt, -⟩ := hI.2 w0 w1 y rest' rfl k hk
      exact htx t ht htt
    · have hw1 : s.IsFalse w1 := hf w1 (by simp) e1
      obtain ⟨k, hk⟩ := propFalse_of_root hs hl hp hw1
      obtain ⟨t, ht, htt, -⟩ := hI.1 w0 w1 _ rfl k hk
      exact htx t ht htt
  · obtain ⟨hba, -, -, hne⟩ := hW.bin a b hab
    by_cases e1 : b = x
    · have hwa : s.IsFalse a := hf a (by simp) (by rw [← e1]; exact hne)
      obtain ⟨k, hk⟩ := propFalse_of_root hs hl hp hwa
      obtain ⟨t, ht, htt, -⟩ := (hinv _ (Or.inr ⟨b, a, hba, rfl⟩)).1 b a [] rfl k hk
      exact htx t (by simp at ht ⊢; rcases ht with h | h <;> simp [h]) htt
    · have hwb : s.IsFalse b := hf b (by simp) e1
      obtain ⟨k, hk⟩ := propFalse_of_root hs hl hp hwb
      obtain ⟨t, ht, htt, -⟩ := (hinv _ (Or.inr ⟨a, b, hab, rfl⟩)).1 a b [] rfl k hk
      exact htx t ht htt

theorem inDB_ne_nil {c : List Lit} (hs : SInv Φ s) (hc : s.InDB c) : c ≠ [] := by
  rcases hc with ⟨r, hr, rfl⟩ | ⟨a, b, _, rfl⟩
  · obtain ⟨h3, -⟩ := hs.ws.live r hr
    intro e
    have : (s.clauseL r).length = (s.arena.size r).toNat := by simp [clauseL]
    rw [e] at this; simp at this; omega
  · simp

/-- At a propagated root state, no database clause is falsified. -/
theorem inDB_not_allFalse (hS : SearchInv Φ s) (hl : s.level = 0) (hp : s.propagate = s.trailL.length)
    {c : List Lit} (hc : s.InDB c) (hf : ∀ y ∈ c, s.IsFalse y) : False := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil c (inDB_ne_nil hS.inv hc)
  have := inDB_unit hS hl hp hc (x := x) (fun y hy _ => hf y hy)
  exact (hS.inv.core.valCons x).2 ⟨this, hf x hx⟩

theorem inIrrDB_inDB {c : List Lit} (h : s.InIrrDB c) : s.InDB c := by
  rcases h with ⟨r, h1, _, rfl⟩ | ⟨a, b, h1, rfl⟩
  · exact Or.inl ⟨r, h1, rfl⟩
  · exact Or.inr ⟨a, b, h1, rfl⟩

/-- At a propagated root state, a clause of `Sub` is not falsified. -/
theorem Sub.not_allFalse (hS : SearchInv Φ s) (hl : s.level = 0) (hp : s.propagate = s.trailL.length)
    {d : List Lit} (hd : Sub s d) (hf : ∀ y ∈ d, s.IsFalse y) : False := by
  have hco := hS.inv.core
  have hR : ∀ x, s.InR d x → s.IsFalse x := by
    intro x h
    rcases h with h | h
    · exact hf x h
    · exact (hco.valCons (NOT x)).1.mp h.1 |> fun h' => by rw [NOT_NOT] at h'; exact h'
  rcases hd with ⟨x, hr, hx⟩ | ⟨d', hd', hsub⟩
  · exact (hco.valCons x).2 ⟨hr.1, hR x hx⟩
  · exact inDB_not_allFalse hS hl hp (inIrrDB_inDB hd') (fun y hy => hR y (hsub y hy))

/-- At a propagated root state, a clause of `Sub` all of whose literals other than `x` are false
  has `x` true. -/
theorem Sub.unit (hS : SearchInv Φ s) (hl : s.level = 0) (hp : s.propagate = s.trailL.length)
    {d : List Lit} (hd : Sub s d) {x : Lit} (hf : ∀ y ∈ d, y ≠ x → s.IsFalse y) : s.IsTrue x := by
  have hco := hS.inv.core
  have hR : ∀ y, s.InR d y → y ≠ x → s.IsFalse y := by
    intro y h hy
    rcases h with h | h
    · exact hf y h hy
    · exact (hco.valCons (NOT y)).1.mp h.1 |> fun h' => by rw [NOT_NOT] at h'; exact h'
  rcases hd with ⟨y, hr, hy⟩ | ⟨d', hd', hsub⟩
  · by_cases e : y = x
    · rw [← e]; exact hr.1
    · exact absurd ⟨hr.1, hR y hy e⟩ (hco.valCons y).2
  · exact inDB_unit hS hl hp (inIrrDB_inDB hd') (fun y hy hne => hR y (hsub y hy) hne)

end UPC

end Closure
end LeanKissat
