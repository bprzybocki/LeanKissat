import LeanKissat.Proofs.SearchStep

/-!
# The semantics of the trail

`ana_sem`: if a set `A` of false literals is closed under reasons (the other literals of the reason
of `NOT x` for `x ∈ A` are root-level false or in `A`), then every assignment that satisfies the
decisions among them, the reason clauses and the root-level units falsifies every literal of `A`.
It is used for assignments satisfying the formula (the vivified clause is implied), for
assignments satisfying the irredundant clauses (the vivification candidate is an asymmetric
tautology) and for the uniform lucky assignment (`no_all_negative_clauses`).
-/

namespace LeanKissat
namespace Solver
open Arena

theorem ref_lt_of_mem {a : Arena} (hl : a.Layout) {r : Ref} (hr : r ∈ a.chain 0 a.sizeWards) :
    r.toNat < 2 ^ 31 := by
  have h2 := hl.mem_bounds hr
  have := wardsOfClause_pos (a.ext r); have := hl.bound; omega

theorem ref_ne_decision {Φ : (Nat → Bool) → Prop} {t : Solver} (hs : SInv Φ t) {r : Ref} (hr : r ∈ t.refsL) :
    r ≠ DECISION_REASON := by
  intro e
  have := ref_lt_of_mem hs.layout hr
  rw [e] at this; unfold DECISION_REASON at this; simp at this

theorem idxOf_lt_of_sublist {α : Type} [BEq α] [LawfulBEq α] {a b : α} :
    ∀ (L : List α), L.Nodup → [a, b].Sublist L → L.idxOf a < L.idxOf b := by
  intro L
  induction L with
  | nil => intro _ h; simp at h
  | cons c L ih =>
    intro hnd h
    have hc : c ∉ L := (List.nodup_cons.mp hnd).1
    rcases List.sublist_cons_iff.mp h with h' | ⟨r, hr, h'⟩
    · have hb : b ∈ L := h'.subset (by simp)
      have hbc : b ≠ c := fun e => hc (e ▸ hb)
      have := ih (List.nodup_cons.mp hnd).2 h'
      have hcb : (c == b) = false := by simpa using (fun h => hbc h.symm)
      by_cases e : c = a
      · subst e; simp [List.idxOf_cons, hcb]
      · have hca : (c == a) = false := by simpa using e
        simp only [List.idxOf_cons, hca, hcb, Bool.false_eq_true, ite_false]; omega
    · simp only [List.cons.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have hb : b ∈ L := h'.subset (by simp)
      have hab : (a == b) = false := by simpa using (fun (h : a = b) => hc (h ▸ hb))
      simp [List.idxOf_cons, hab]

theorem trail_nodup {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) : s.trailL.Nodup :=
  (List.pairwise_map.mp hs.rsizes.nodup).imp (fun hne e => hne (congrArg IDX e))

theorem Before.idx_lt {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) {a b : Lit} (h : s.Before a b) :
    s.trailL.idxOf a < s.trailL.idxOf b :=
  idxOf_lt_of_sublist _ (trail_nodup hs) h

theorem false_eq_of_idx {s : Solver} (hc : s.Core) {x y : Lit} (hx : s.IsFalse x) (hy : s.IsFalse y)
    (h : IDX x = IDX y) : x = y := by
  rcases (IDX_eq_iff x y).mp h with e | e
  · exact e
  · exfalso
    subst e
    have := (hc.valCons y).1.mpr hx
    exact isTrue_not_false hc this hy
  where
    isTrue_not_false {s : Solver} (hc : s.Core) {l : Lit} (ht : s.IsTrue l) (hf : s.IsFalse l) : False := by
      unfold IsTrue IsFalse at *; rw [ht] at hf; simp [VAL_TRUE, VAL_FALSE] at hf

/-- Closure of a set of false literals under reasons. -/
def AnaClosed (s : Solver) (A : List Lit) : Prop :=
  ∀ x ∈ A, (s.binOf (NOT x) = true → ∃ z ∈ A, IDX z = IDX (s.reasonOf (NOT x))) ∧
    (s.binOf (NOT x) = false → s.reasonOf (NOT x) ≠ DECISION_REASON →
      ∀ y ∈ s.clauseL (s.reasonOf (NOT x)), y ≠ NOT x → s.lvl y = 0 ∨ ∃ z ∈ A, IDX z = IDX y)

theorem ana_sem {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) {A : List Lit}
    (hA : ∀ x ∈ A, s.IsFalse x ∧ 0 < s.lvl x) (hcl : AnaClosed s A) (val : Lit → Bool)
    (hneg : ∀ y, val (NOT y) = !val y)
    (hdec : ∀ x ∈ A, s.binOf (NOT x) = false → s.reasonOf (NOT x) = DECISION_REASON → val x = false)
    (hbin : ∀ x ∈ A, s.binOf (NOT x) = true → val (NOT x) = true ∨ val (s.reasonOf (NOT x)) = true)
    (hlarge : ∀ x ∈ A, s.binOf (NOT x) = false → s.reasonOf (NOT x) ≠ DECISION_REASON →
      ∃ y ∈ s.clauseL (s.reasonOf (NOT x)), val y = true)
    (hroot : ∀ y, s.IsFalse y → s.lvl y = 0 → val y = false) :
    ∀ x ∈ A, val x = false := by
  have hc := hs.core
  suffices H : ∀ n, ∀ x ∈ A, s.trailL.idxOf (NOT x) = n → val x = false from
    fun x hx => H _ x hx rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro x hx hn
  obtain ⟨hxf, hx0⟩ := hA x hx
  have hnt : s.IsTrue (NOT x) := by
    have := (hc.valCons (NOT x)).1; rw [NOT_NOT] at this; exact this.mpr hxf
  have hnl : 0 < s.lvl (NOT x) := by rw [hc.lvlVar]; exact hx0
  have hR := hs.reasons (NOT x) hnt hnl
  have hneg' : val (NOT x) = true → val x = false := fun h => by rw [hneg] at h; simpa using h
  -- the induction hypothesis for antecedents in `A`
  have hih : ∀ y, s.Ante (NOT x) y → 0 < s.lvl y → (∃ z ∈ A, IDX z = IDX y) → val y = false := by
    intro y hy hy0 ⟨z, hz, hzy⟩
    have hzy' : z = y := false_eq_of_idx hc (hA z hz).1 hy.1 hzy
    subst hzy'
    exact ih _ (by rw [← hn]; exact Before.idx_lt hs (hy.2.2 hy0)) z hz rfl
  rcases hR with ⟨hb, hr⟩ | ⟨hb, hante, hr0, _⟩ | ⟨hb, hlive, _, hall, _⟩
  · exact hdec x hx hb hr
  · rcases hbin x hx hb with h | h
    · exact hneg' h
    · rw [hih _ hante hr0 ((hcl x hx).1 hb)] at h; simp at h
  · have hnd : s.reasonOf (NOT x) ≠ DECISION_REASON := ref_ne_decision hs hlive.1
    obtain ⟨y, hy, hvy⟩ := hlarge x hx hb hnd
    by_cases e : y = NOT x
    · subst e; exact hneg' hvy
    · have hante := hall y hy e
      rcases (hcl x hx).2 hb hnd y hy e with h0 | hz
      · rw [hroot y hante.1 h0] at hvy; simp at hvy
      · have hy0 : 0 < s.lvl y := by
          apply Nat.pos_of_ne_zero; intro h0
          rw [hroot y hante.1 h0] at hvy; simp at hvy
        rw [hih y hante hy0 hz] at hvy; simp at hvy

theorem lit_cases (l : Lit) : (NEGATED l = false ∧ l = LIT (IDX l)) ∨ (NEGATED l = true ∧ l = NOT (LIT (IDX l))) := by
  unfold NEGATED LIT IDX NOT
  by_cases h : l &&& 1 = 0
  · left; refine ⟨by simp [h], ?_⟩; revert h; bv_k
  · right; refine ⟨by simp [h], ?_⟩; revert h; bv_k

end Solver
end LeanKissat
