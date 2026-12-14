import LeanKissat.Proofs.KittenSemAssign
import LeanKissat.Proofs.KittenTerm

/-!
# Kitten proofs: decisions and the semantic invariants

Flushing the root-level trail, deciding the assumptions and deciding a literal keep the semantic
invariant, the original clauses and the invariant of the search. If all variables are assigned
after deciding all assumptions, the values satisfy all clauses and the assumptions.
-/

namespace LeanKissat
namespace Kitten

theorem countU_zero (V : Array Int8) : ∀ n, countU V n = 0 → ∀ v, v < n → V[2 * v]! ≠ 0
  | 0 => fun _ v hv => absurd hv (Nat.not_lt_zero _)
  | n + 1 => fun h v hv => by
    simp only [countU] at h
    by_cases e : V[2 * n]! = 0
    · rw [ite_eq_left e] at h; omega
    · rw [ite_eq_right e] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | hv
      · exact countU_zero V n (by omega) v hv
      · rw [hv]; exact e

/-- The semantic invariant carries over to a state with the same fields that it reads. -/
theorem KSemU.congr {k k' : Kitten} (h : KSemU k) (hA : AntOK k.antecedents k.klauses)
    (hinc : k.inconsistent = INVALID ∨ IsClK k k.inconsistent.toNat)
    (hfc : (k.status = 20 ∨ k.status = 21) → k.failing ≠ INVALID → IsClK k k.failing.toNat)
    (ha : k'.antecedents = k.antecedents) (hkl : k'.klauses = k.klauses)
    (hv : k'.values = k.values) (hl : k'.levels = k.levels) (hr : k'.reasons = k.reasons)
    (hu : k'.units = k.units) (hi : k'.inconsistent = k.inconsistent)
    (hfa : k'.failing = k.failing) (hfd : k'.failed = k.failed)
    (has : k'.assumptions = k.assumptions) (hst : k'.status = k.status)
    (he : k'.endOriginalRef = k.endOriginalRef) (hlits : k'.lits = k.lits) : KSemU k' :=
  h.transfer hA hinc hfc (by rw [hkl]; exact Keeps.refl _ _)
    (fun c hc => by
      have : IsCl k'.antecedents k'.klauses c := hc
      rw [ha, hkl] at this; exact this)
    (fun c _ => by
      show (k'.klauses[c + 2]! &&& CORE_FLAG != 0) = (k.klauses[c + 2]! &&& CORE_FLAG != 0)
      rw [hkl])
    ha hv hl hr (fun u => by rw [hu]) hi hfa hfd has hst he hlits

/-! ### The assumptions -/

/-- The assumptions skipped by `decide_assumptions` are true; if none fails, either all are
  decided or the next one is returned. -/
theorem decideAssumptions_pos (k : Kitten) (h : k.assumptions.size < 2 ^ 31) :
    (∀ i, k.level.toNat ≤ i → i < (k.decideAssumptions h).1.level.toNat →
      i < k.assumptions.size ∧ k.values[k.assumptions[i]!.toNat]! > 0) ∧
    ((k.decideAssumptions h).2.1 = false →
      k.assumptions.size ≤ (k.decideAssumptions h).1.level.toNat ∨
        (k.decideAssumptions h).2.2 = k.assumptions[(k.decideAssumptions h).1.level.toNat]!) := by
  induction hn : k.assumptions.size - k.level.toNat generalizing k with
  | zero =>
    rw [decideAssumptions, dite_eq_right (by omega)]
    exact ⟨fun i h1 h2 => by dsimp only at h2; omega, fun _ => Or.inl (by dsimp only; omega)⟩
  | succ n ih =>
    have hl : k.level.toNat < k.assumptions.size := by omega
    have ha : k.assumptions[k.level.toNat] = k.assumptions[k.level.toNat]! := by
      rw [getElem!_pos k.assumptions k.level.toNat hl]
    rw [decideAssumptions, dite_eq_left hl]
    dsimp only
    rw [ha]
    by_cases h1 : k.values[k.assumptions[k.level.toNat]!.toNat]! < 0
    · rw [ite_eq_left h1]
      exact ⟨fun i h1 h2 => by dsimp only at h2; omega, fun e => by simp at e⟩
    · rw [ite_eq_right h1]
      by_cases h2 : k.values[k.assumptions[k.level.toNat]!.toNat]! > 0
      · rw [ite_eq_left h2]
        have hl1 : (k.level + 1).toNat = k.level.toNat + 1 := by
          rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat]; omega
        obtain ⟨a1, a2⟩ := ih { k with level := k.level + 1 } h
          (by show k.assumptions.size - (k.level + 1).toNat = n; omega)
        refine ⟨fun i hi1 hi2 => ?_, a2⟩
        by_cases e : i = k.level.toNat
        · subst e; exact ⟨hl, h2⟩
        · exact a1 i (by show (k.level + 1).toNat ≤ i; omega) hi2
      · rw [ite_eq_right h2]
        exact ⟨fun i h1 h2 => by dsimp only at h2; omega, fun _ => Or.inr rfl⟩

/-- `decide` with an assumption to decide picks it. -/
theorem decideSel_lit (k2 : Kitten) (a : UInt32) (hq : QOK k2)
    (hc : k2.unassigned.toNat = countU k2.values (k2.lits / 2)) (hu : k2.unassigned ≠ 0)
    (hv : k2.lits / 2 ≤ 2 ^ 31) (ha : a ≠ INVALID) : decideSel k2 a hq hc hu hv = (k2, a) := by
  unfold decideSel; rw [ite_eq_right (by simpa using ha)]

/-! ### All variables assigned -/

/-- With all variables assigned, all literals propagated and all assumptions decided, the values
  satisfy all clauses and the assumptions. -/
theorem modelP_of_assigned {k : Kitten} (h : KS k) (hp : k.propagated.toNat = k.trail.size)
    (hin : k.inconsistent = INVALID) (hsem : KSemU k) (hS : SearchSem k)
    (hall : ∀ v, v < k.lits / 2 → k.values[2 * v]! ≠ 0)
    (hle : k.assumptions.size ≤ k.level.toNat) : ModelP k := by
  have hev : k.lits % 2 = 0 := by rw [h.lits_eq]; omega
  have hlit : ∀ l, l < k.lits → k.values[l]! ≠ 0 := by
    intro l hl
    have := hall (l / 2) (by omega)
    rcases same_var (x := 2 * (l / 2)) (y := l) (by omega) with e | e
    · rw [← e]; exact this
    · rw [e, h.vals.neg] at this
      exact fun h0 => this (by rw [h0]; decide)
  refine ⟨fun c hc => ?_, fun b hb => ?_⟩
  · rcases Nat.lt_or_ge (csize k.klauses c) 2 with h2 | h2
    · rcases Nat.lt_or_ge (csize k.klauses c) 1 with h1 | h1
      · exact absurd hin (hsem.empty c hc (by omega))
      · obtain ⟨u, hu, eu⟩ := h.units.complete c hc (by omega)
        have := hS.units u (by simpa using hu)
        unfold UnitTrue at this
        rw [eu] at this
        exact ⟨0, by omega, this.1⟩
    · have h0l := h.arena.lit_lt c hc 0 (by omega)
      have hv0 := hlit _ h0l
      rcases h.vals.vals (clit k.klauses c 0) with e | e | e
      · exact absurd e hv0
      · exact ⟨0, by omega, e⟩
      · obtain ⟨i, hi, hvi, _⟩ := hS.wi c hc trivial h2 0 (by decide) e
          (fun i h1 h2 => absurd h2 (by omega)) (fun h => h)
        exact ⟨i, hi, hvi⟩
  · obtain ⟨i, hi, e⟩ := Array.getElem_of_mem hb
    have := (hS.assume i hi (by omega)).1
    rw [getElem!_pos k.assumptions i hi, e] at this
    exact this

/-! ### The decision -/

theorem decideRest_sem (k2 : Kitten) (a : UInt32) (hq : QOK k2)
    (hc : k2.unassigned.toNat = countU k2.values (k2.lits / 2)) (hv : k2.lits / 2 ≤ 2 ^ 31)
    (h : KS k2) (hs : k2.status = 0) (hkt : KT k2) (hp : k2.propagated.toNat = k2.trail.size)
    (hin : k2.inconsistent = INVALID) (hsem : KSemU k2) (hS : SearchSem k2)
    (ha : a ≠ INVALID → a.toNat < k2.lits ∧ k2.values[a.toNat]! = 0)
    (hda : k2.assumptions.size ≤ k2.level.toNat ∨ a = k2.assumptions[k2.level.toNat]!) :
    (decideRest k2 a hq hc hv).2.outOfResources = false →
      KSemU (decideRest k2 a hq hc hv).2 ∧ OrigEq k2 (decideRest k2 a hq hc hv).2 ∧
      ((decideRest k2 a hq hc hv).1 = 0 → SearchSem (decideRest k2 a hq hc hv).2) ∧
      ((decideRest k2 a hq hc hv).1 = 10 → ModelP (decideRest k2 a hq hc hv).2) ∧
      (decideRest k2 a hq hc hv).1 ≠ 20 ∧ (decideRest k2 a hq hc hv).2.status = 0 := by
  intro hf
  have hev : k2.lits % 2 = 0 := by rw [h.lits_eq]; omega
  unfold decideRest at hf ⊢
  by_cases hu : (k2.unassigned == 0) = true
  · rw [dite_eq_left hu]
    refine ⟨hsem, OrigEq.refl _, fun e => by simp at e, fun _ => ?_, by simp, hs⟩
    show ModelP k2
    have hu0 : k2.unassigned = 0 := by simpa using hu
    have hall : ∀ v, v < k2.lits / 2 → k2.values[2 * v]! ≠ 0 :=
      countU_zero _ _ (by rw [← hc, hu0]; rfl)
    refine modelP_of_assigned h hp hin hsem hS hall ?_
    rcases hda with h1 | h1
    · exact h1
    · refine Classical.byContradiction fun hlt => ?_
      have hlt' : k2.level.toNat < k2.assumptions.size := by omega
      have hmem : a ∈ k2.assumptions := by
        rw [h1, getElem!_pos k2.assumptions _ hlt']; exact Array.getElem_mem hlt'
      obtain ⟨a1, a2⟩ := ha (KS.assumptions_ne h a hmem)
      have := hall (a.toNat / 2) (by omega)
      rcases same_var (x := 2 * (a.toNat / 2)) (y := a.toNat) (by omega) with e | e
      · rw [e] at this; exact this a2
      · rw [e, h.vals.neg, a2] at this; exact this rfl
  rw [dite_eq_right hu] at hf ⊢
  by_cases ht : k2.kissat.kitten_ticks ≥ k2.limitTicks
  · rw [ite_eq_left ht]
    exact ⟨hsem, OrigEq.refl _, fun e => by simp at e, fun e => by simp at e, by simp, hs⟩
  rw [ite_eq_right ht] at hf ⊢
  by_cases hte : k2.kissat.terminated = true
  · rw [ite_eq_left hte]
    exact ⟨hsem, OrigEq.refl _, fun e => by simp at e, fun e => by simp at e, by simp, hs⟩
  rw [ite_eq_right hte] at hf ⊢
  dsimp only at hf ⊢
  have hu' : k2.unassigned ≠ 0 := by simpa using hu
  obtain ⟨⟨q, eq⟩, hq3, hl3, hv3⟩ := decideSel_spec k2 a hq hc hu' hv h ha
  have hsel : a ≠ INVALID → (decideSel k2 a hq hc hu' hv).2 = a := fun hne => by
    rw [decideSel_lit _ _ _ _ _ _ hne]
  generalize decideSel k2 a hq hc hu' hv = s at eq hq3 hl3 hv3 hsel hf ⊢
  obtain ⟨k3, lit⟩ := s
  dsimp only at eq hq3 hl3 hv3 hsel hf ⊢
  subst eq
  have hA := h.assumptions_size
  have hlev : k2.level.toNat + 1 < 2 ^ 32 := by
    have hb := hkt.level_bound
    obtain ⟨v, hv1, hv2⟩ := exists_unassigned hc hu'
    have := KW.trail_lt h hkt.toKW hv1 hv2
    omega
  have hl1 := toNat_succ_lt hlev
  have hne : k2.level + 1 ≠ 0 := fun e => by
    have := congrArg UInt32.toNat e; rw [hl1] at this; simp at this
  have h4 : KS ({ { k2 with qsearch := q } with level := k2.level + 1 } : Kitten) := { h with }
  have hkw4 : KW ({ { k2 with qsearch := q } with level := k2.level + 1 } : Kitten) :=
    { hkt.toKW with qok := hq3 }
  have hgr : GoodReason ({ { k2 with qsearch := q } with level := k2.level + 1 } : Kitten) lit
      INVALID := by
    refine ⟨fun _ => Or.inl ⟨rfl, fun i hi => ?_⟩, fun h0 => absurd h0 hne⟩
    have := hkt.level_le i hi
    rw [UInt32.le_iff_toNat_le] at this
    show k2.levels[k2.trail[i]!.toNat / 2]! < k2.level + 1
    rw [UInt32.lt_iff_toNat_lt, hl1]; omega
  have hsem4 : KSemU ({ { k2 with qsearch := q } with level := k2.level + 1 } : Kitten) :=
    hsem.congr hkt.ant h.inc (fun hs' => by rw [hs] at hs'; simp at hs') rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨rr, hF⟩ := assign_asgFrame h4 (fun h0 => absurd h0 hne) hgr hf
  obtain ⟨s1, s2, s3, _, s5⟩ := hF.sem h4 hs hkw4 hsem4 hl3 hv3
  -- the decision on an assumption level is that assumption
  have hdl : k2.level.toNat < k2.assumptions.size → lit = k2.assumptions[k2.level.toNat]! := by
    intro hlt
    rcases hda with h1 | h1
    · omega
    · have hmem : a ∈ k2.assumptions := by
        rw [h1, getElem!_pos k2.assumptions _ hlt]; exact Array.getElem_mem hlt
      rw [hsel (KS.assumptions_ne h a hmem), h1]
  refine ⟨s1, OrigEq.of_keeps hF.ant hF.keeps hF.newL, fun _ => ⟨s2 _ _ hS.wi, s5 hS.dec ?_, ?_,
    s3 hS.units⟩, fun e => by simp at e, by simp, hF.status.trans hs⟩
  · intro _ _ hle
    show lit = k2.assumptions[(k2.level + 1).toNat - 1]!
    rw [hl1] at hle ⊢
    exact hdl (by simp only at hle; omega)
  · intro i hi hl
    rw [hF.assumptions] at hi ⊢
    rw [hF.level] at hl
    change i < (k2.level + 1).toNat at hl
    rw [hl1] at hl
    by_cases hil : i < k2.level.toNat
    · obtain ⟨a1, a2⟩ := hS.assume i hi hil
      obtain ⟨f1, f2, _⟩ := hF.far h4 hl3 hv3 (y := k2.assumptions[i]!.toNat)
        (by rw [a1]; decide)
      rw [f1, f2]; exact ⟨a1, a2⟩
    · have hie : i = k2.level.toNat := by omega
      subst hie
      have e := hdl hi
      obtain ⟨x1, x2, _⟩ := hF.atX h4 hl3
      rw [← e, x1, x2]
      refine ⟨rfl, ?_⟩
      show (k2.level + 1).toNat ≤ k2.level.toNat + 1
      rw [hl1]; exact Nat.le_refl _

/-! ### `outOfResources` is not cleared -/

theorem decideRest_flag (k2 : Kitten) (a : UInt32) (hq : QOK k2)
    (hc : k2.unassigned.toNat = countU k2.values (k2.lits / 2)) (hv : k2.lits / 2 ≤ 2 ^ 31)
    (h : KS k2) (ha : a ≠ INVALID → a.toNat < k2.lits ∧ k2.values[a.toNat]! = 0) :
    (decideRest k2 a hq hc hv).2.outOfResources = false → k2.outOfResources = false := by
  intro hf
  unfold decideRest at hf
  by_cases hu : (k2.unassigned == 0) = true
  · rw [dite_eq_left hu] at hf; exact hf
  rw [dite_eq_right hu] at hf
  by_cases ht : k2.kissat.kitten_ticks ≥ k2.limitTicks
  · rw [ite_eq_left ht] at hf; exact hf
  rw [ite_eq_right ht] at hf
  by_cases hte : k2.kissat.terminated = true
  · rw [ite_eq_left hte] at hf; exact hf
  rw [ite_eq_right hte] at hf
  dsimp only at hf
  have hu' : k2.unassigned ≠ 0 := by simpa using hu
  obtain ⟨⟨q, eq⟩, -⟩ := decideSel_spec k2 a hq hc hu' hv h ha
  generalize decideSel k2 a hq hc hu' hv = s at eq hf
  obtain ⟨k3, lit⟩ := s
  dsimp only at eq hf
  subst eq
  exact assign_flag (k := ({ { k2 with qsearch := q } with level := k2.level + 1 } : Kitten))
    h.resolved h.klause lit INVALID hf

/-! ### The result of a step of the search -/

/-- The semantic facts about a result `r` of a step of the search from a state with the original
  clauses of `k0`, while `outOfResources` is not set: the semantic invariant, the same original
  clauses, the search invariant without a result, a model for 10, failed assumptions (or an
  inconsistent clause) for 20, and the status 0. -/
def StepSem (k0 : Kitten) (r : Int × Kitten) : Prop :=
  r.2.outOfResources = false → KSemU r.2 ∧ OrigEq k0 r.2 ∧ (r.1 = 0 → SearchSem r.2) ∧
    (r.1 = 10 → ModelP r.2) ∧ (r.1 = 20 → FailP r.2) ∧ r.2.status = 0

/-- The hypothesis on `analyze_failing` used by `decide`. -/
def FailingSem : Prop :=
  ∀ k2 : Kitten, KS k2 → k2.status = 0 → KT k2 → k2.propagated.toNat = k2.trail.size →
    k2.inconsistent = INVALID → k2.failing = INVALID → KSemU k2 → SearchSem k2 →
    k2.level.toNat < k2.assumptions.size → k2.values[k2.assumptions[k2.level.toNat]!.toNat]! < 0 →
    k2.analyzeFailing.outOfResources = false →
      KSemU k2.analyzeFailing ∧ OrigEq k2 k2.analyzeFailing ∧ FailP k2.analyzeFailing ∧
        k2.analyzeFailing.status = 0

/-- The hypothesis that `analyze_failing` does not clear `outOfResources`. -/
def FailingFlag : Prop :=
  ∀ k2 : Kitten, KS k2 → k2.analyzeFailing.outOfResources = false → k2.outOfResources = false

/-- `decide` after flushing the trail does not clear `outOfResources`. -/
theorem decide_tail_flag (hfl : FailingFlag) (k1 : Kitten) (hA : k1.assumptions.size < 2 ^ 31)
    (h2 : QOK (k1.decideAssumptions hA).1 ∧
      (k1.decideAssumptions hA).1.unassigned.toNat =
        countU (k1.decideAssumptions hA).1.values ((k1.decideAssumptions hA).1.lits / 2) ∧
      (k1.decideAssumptions hA).1.lits / 2 ≤ 2 ^ 31)
    (h : KS k1) :
    (if (k1.decideAssumptions hA).2.1 then
        ((20 : Int), (k1.decideAssumptions hA).1.analyzeFailing)
      else decideRest (k1.decideAssumptions hA).1 (k1.decideAssumptions hA).2.2 h2.1 h2.2.1
        h2.2.2).2.outOfResources = false → k1.outOfResources = false := by
  obtain ⟨L, e, -, -, -, hok⟩ := decideAssumptions_spec k1 hA
  have hk2 : KS (k1.decideAssumptions hA).1 := by rw [e]; exact h.setLevel L
  intro hff
  have e2 : (k1.decideAssumptions hA).1.outOfResources = k1.outOfResources := by rw [e]
  rw [← e2]
  by_cases hf : (k1.decideAssumptions hA).2.1 = true
  · rw [ite_eq_left hf] at hff; exact hfl _ hk2 hff
  · rw [ite_eq_right hf] at hff
    refine decideRest_flag _ _ _ _ _ hk2 (fun hne => ?_) hff
    have hf' : (k1.decideAssumptions hA).2.1 = false := by simpa using hf
    obtain ⟨a1, a2, a3⟩ := hok hf' hne
    refine ⟨?_, by rw [e]; exact a3⟩
    have hmem : (k1.decideAssumptions hA).2.2 ∈ (k1.decideAssumptions hA).1.assumptions := by
      rw [e, a2]; show k1.assumptions[L.toNat]! ∈ k1.assumptions
      rw [getElem!_pos k1.assumptions L.toNat a1]; exact Array.getElem_mem a1
    exact hk2.assumptions _ hmem

theorem decide_tail_sem (hfail : FailingSem) (hfl : FailingFlag) (k1 : Kitten)
    (hA : k1.assumptions.size < 2 ^ 31)
    (h2 : QOK (k1.decideAssumptions hA).1 ∧
      (k1.decideAssumptions hA).1.unassigned.toNat =
        countU (k1.decideAssumptions hA).1.values ((k1.decideAssumptions hA).1.lits / 2) ∧
      (k1.decideAssumptions hA).1.lits / 2 ≤ 2 ^ 31)
    (h : KS k1) (hs : k1.status = 0) (hkt' : k1.outOfResources = false → KT k1)
    (hp : k1.propagated.toNat = k1.trail.size)
    (hin : k1.inconsistent = INVALID) (hfi : k1.failing = INVALID)
    (hsem' : k1.outOfResources = false → KSemU k1)
    (hS' : k1.outOfResources = false → SearchSem k1) :
    StepSem k1 (if (k1.decideAssumptions hA).2.1 then
        ((20 : Int), (k1.decideAssumptions hA).1.analyzeFailing)
      else decideRest (k1.decideAssumptions hA).1 (k1.decideAssumptions hA).2.2 h2.1 h2.2.1
        h2.2.2) := by
  obtain ⟨L, e, hle, hLA, hfa, hok⟩ := decideAssumptions_spec k1 hA
  obtain ⟨hpos, hdone⟩ := decideAssumptions_pos k1 hA
  have hk2 : KS (k1.decideAssumptions hA).1 := by rw [e]; exact h.setLevel L
  intro hff
  have hf1 := decide_tail_flag hfl k1 hA h2 h hff
  have hkt := hkt' hf1
  have hsem := hsem' hf1
  have hS := hS' hf1
  have hkt2 : KT (k1.decideAssumptions hA).1 := by
    rw [e]; exact KT.setLevel hkt hp (by rw [UInt32.le_iff_toNat_le]; exact hle) hLA
  have hsem2 : KSemU (k1.decideAssumptions hA).1 := by
    rw [e]
    exact hsem.congr hkt.ant h.inc (fun hs' => by rw [hs] at hs'; simp at hs') rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hS2 : SearchSem (k1.decideAssumptions hA).1 := by
    rw [e] at hpos ⊢
    refine ⟨hS.wi, hS.dec, fun i hi hl => ?_, hS.units⟩
    by_cases hil : i < k1.level.toNat
    · exact hS.assume i hi hil
    · obtain ⟨_, hpo⟩ := hpos i (by omega) hl
      have hv1 : k1.values[k1.assumptions[i]!.toNat]! = 1 := by
        rcases h.vals.vals (k1.assumptions[i]!.toNat) with e' | e' | e' <;> rw [e'] at hpo ⊢
        · exact absurd hpo (by decide)
        · exact absurd hpo (by decide)
      refine ⟨hv1, ?_⟩
      have := hkt.lit_level_le h (l := k1.assumptions[i]!.toNat) (by rw [hv1]; decide)
      rw [UInt32.le_iff_toNat_le] at this
      show (k1.levels[k1.assumptions[i]!.toNat / 2]!).toNat ≤ i + 1
      omega
  have hoe : OrigEq k1 (k1.decideAssumptions hA).1 := by rw [e]; exact OrigEq.refl _
  have hp2 : (k1.decideAssumptions hA).1.propagated.toNat = (k1.decideAssumptions hA).1.trail.size := by
    rw [e]; exact hp
  have hin2 : (k1.decideAssumptions hA).1.inconsistent = INVALID := by rw [e]; exact hin
  have hfi2 : (k1.decideAssumptions hA).1.failing = INVALID := by rw [e]; exact hfi
  have hs2 : (k1.decideAssumptions hA).1.status = 0 := by rw [e]; exact hs
  by_cases hf : (k1.decideAssumptions hA).2.1 = true
  · rw [ite_eq_left hf] at hff ⊢
    obtain ⟨f1, f2⟩ := hfa hf
    have hL2 : (k1.decideAssumptions hA).1.level = L := by rw [e]
    obtain ⟨a1, a2, a3, a4⟩ := hfail _ hk2 hs2 hkt2 hp2 hin2 hfi2 hsem2 hS2
      (by rw [hL2, e]; exact f1) (by rw [hL2, e]; exact f2) hff
    exact ⟨a1, hoe.trans a2, fun e' => by simp at e', fun e' => by simp at e', fun _ => a3, a4⟩
  · rw [ite_eq_right hf] at hff ⊢
    have hf' : (k1.decideAssumptions hA).2.1 = false := by simpa using hf
    have hd := decideRest_sem (k1.decideAssumptions hA).1 (k1.decideAssumptions hA).2.2 h2.1
      h2.2.1 h2.2.2 hk2 hs2 hkt2 hp2 hin2 hsem2 hS2
      (fun hne => by
        obtain ⟨a1, a2, a3⟩ := hok hf' hne
        refine ⟨?_, by rw [e]; exact a3⟩
        have hmem : (k1.decideAssumptions hA).2.2 ∈ (k1.decideAssumptions hA).1.assumptions := by
          rw [e, a2]; show k1.assumptions[L.toNat]! ∈ k1.assumptions
          rw [getElem!_pos k1.assumptions L.toNat a1]; exact Array.getElem_mem a1
        exact hk2.assumptions _ hmem)
      (by
        rcases hdone hf' with d | d
        · left; rw [e] at d ⊢; exact d
        · right; rw [e] at d ⊢; exact d)
      hff
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hd
    exact ⟨d1, hoe.trans d2, d3, d4, fun e' => absurd e' d5, d6⟩

/-- The facts about the state after deciding the assumptions that `decide` passes on. -/
theorem decide_h2 (k : Kitten) (hq : QOK k)
    (hc : k.unassigned.toNat = countU k.values (k.lits / 2)) (hv : k.lits / 2 ≤ 2 ^ 31)
    (hA : (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).assumptions.size <
      2 ^ 31) :
    QOK ((if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).decideAssumptions hA).1 ∧
      ((if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).decideAssumptions
        hA).1.unassigned.toNat =
        countU ((if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).decideAssumptions
          hA).1.values (((if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).decideAssumptions
          hA).1.lits / 2) ∧
      ((if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).decideAssumptions
        hA).1.lits / 2 ≤ 2 ^ 31 := by
  obtain ⟨L, e, -⟩ := decideAssumptions_spec
    (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k) hA
  rw [e]
  have hq1 : QOK (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k) := by
    split
    · exact hq
    · exact hq
  have hc1 : (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).unassigned.toNat =
      countU (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).values
        ((if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).lits / 2) := by
    split
    · exact hc
    · exact hc
  have hv1 : (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).lits / 2 ≤
      2 ^ 31 := by
    split
    · exact hv
    · exact hv
  exact ⟨hq1, hc1, hv1⟩

/-- `decide` does not clear `outOfResources`. -/
theorem decide_flag (hfl : FailingFlag) (k : Kitten) (hq : QOK k)
    (hc : k.unassigned.toNat = countU k.values (k.lits / 2))
    (ha : k.assumptions.size < 2 ^ 31) (hv : k.lits / 2 ≤ 2 ^ 31) (h : KS k) :
    (k.decide hq hc ha hv).2.outOfResources = false → k.outOfResources = false := by
  intro hff
  have hk1 : KS (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k) := by
    split
    · exact h.flushTrail
    · exact h
  have e1 : (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).outOfResources =
      k.outOfResources := by
    split
    · rfl
    · rfl
  rw [← e1]
  exact decide_tail_flag hfl _ hk1.assumptions_size (decide_h2 k hq hc hv hk1.assumptions_size) hk1
    hff

theorem decide_sem (hfail : FailingSem) (hfl : FailingFlag) (k : Kitten) (hq : QOK k)
    (hc : k.unassigned.toNat = countU k.values (k.lits / 2))
    (ha : k.assumptions.size < 2 ^ 31) (hv : k.lits / 2 ≤ 2 ^ 31)
    (h : KS k) (hs : k.status = 0) (hkt : k.outOfResources = false → KT k)
    (hp : k.propagated.toNat = k.trail.size)
    (hin : k.inconsistent = INVALID) (hfi : k.failing = INVALID)
    (hsem : k.outOfResources = false → KSemU k)
    (hS : k.outOfResources = false → SearchSem k) : StepSem k (k.decide hq hc ha hv) := by
  have hk1 : KS (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k) ∧
      ((if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).outOfResources = false →
        KT (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k) ∧
        KSemU (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k) ∧
        SearchSem (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k)) ∧
      (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).propagated.toNat =
        (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).trail.size ∧
      OrigEq k (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k) ∧
      (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).status = 0 ∧
      (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).inconsistent = INVALID ∧
      (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).failing = INVALID := by
    split
    · rename_i hc0
      have h0 : k.level = 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hc0; exact hc0.1
      refine ⟨h.flushTrail, fun hf => ?_, rfl, OrigEq.refl _, hs, hin, hfi⟩
      have hkt0 := hkt hf
      have hS0 := hS hf
      refine ⟨KT.flushTrail h hkt0 h0,
        (hsem hf).congr hkt0.ant h.inc (fun hs' => by rw [hs] at hs'; simp at hs') rfl rfl rfl
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ⟨fun c hc hP h2 j hj hvj _ hE => ?_,
          fun i hi => absurd hi (by show ¬ i < 0; omega), hS0.assume, hS0.units⟩⟩
      exact hS0.wi c hc hP h2 j hj hvj (fun i h1 h2 => absurd h2 (by omega)) hE
    · exact ⟨h, fun hf => ⟨hkt hf, hsem hf, hS hf⟩, hp, OrigEq.refl _, hs, hin, hfi⟩
  obtain ⟨k1s, k1t, k1p, k1o, k1st, k1in, k1fi⟩ := hk1
  have hA : (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).assumptions.size <
      2 ^ 31 := k1s.assumptions_size
  have := decide_tail_sem hfail hfl (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k)
    hA
    (decide_h2 k hq hc hv hA)
    k1s k1st (fun hf => (k1t hf).1) k1p k1in k1fi (fun hf => (k1t hf).2.1) (fun hf => (k1t hf).2.2)
  intro hff
  obtain ⟨a1, a2, a3⟩ := this hff
  exact ⟨a1, k1o.trans a2, a3⟩

end Kitten
end LeanKissat
