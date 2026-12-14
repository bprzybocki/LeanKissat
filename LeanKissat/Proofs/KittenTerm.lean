import LeanKissat.Search.KittenSolve
import LeanKissat.Proofs.KittenFailing

/-!
# Kitten proofs: the steps of the search loop and its termination

Every step of the search loop of `kitten_solve` keeps the invariant `SInv`. A step that
continues the loop either learns a clause (the arena grows, and it is bounded by `MAX_REF`) or
assigns a variable without changing the arena, so the loop ends.
-/

namespace LeanKissat
namespace Kitten

theorem toNat_succ_lt {L : UInt32} (h : L.toNat + 1 < 2 ^ 32) : (L + 1).toNat = L.toNat + 1 := by
  rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat]; omega

/-- What a decision of the search loop changes: it keeps the structural invariant, the status,
  the arena and the exhaustion flag, keeps the trail invariant and assigns a variable. -/
structure DecOK (k r : Kitten) : Prop where
  ks : KS r
  status : r.status = 0
  failing : r.failing = k.failing
  inconsistent : r.inconsistent = k.inconsistent
  klauses : r.klauses = k.klauses
  flag : r.outOfResources = k.outOfResources
  kt : k.outOfResources = false → KT r
  zeros : zeros r.values + 2 = zeros k.values

theorem DecOK.congr {k k' r : Kitten} (h : DecOK k r) (e1 : k'.failing = k.failing)
    (e2 : k'.inconsistent = k.inconsistent) (e3 : k'.klauses = k.klauses)
    (e4 : k'.outOfResources = k.outOfResources) (e5 : k'.values = k.values) : DecOK k' r :=
  ⟨h.ks, h.status, by rw [e1]; exact h.failing, by rw [e2]; exact h.inconsistent,
    by rw [e3]; exact h.klauses, by rw [e4]; exact h.flag, fun hf => h.kt (by rw [← e4]; exact hf),
    by rw [e5]; exact h.zeros⟩

/-- No assumption is the literal `INVALID`. -/
theorem KS.assumptions_ne {k : Kitten} (h : KS k) : ∀ a ∈ k.assumptions, a ≠ INVALID := by
  intro a ha e
  have h1 := h.assumptions a ha
  have h2 := h.imports.exports_le
  have h3 := h.imports.evars_lt
  have h4 := h.lits_eq
  rw [e] at h1
  simp only [INVALID, UInt32.reduceToNat] at h1
  omega

/-! ### The decision literal -/

theorem decideSel_spec (k2 : Kitten) (a : UInt32) (hq : QOK k2)
    (hc : k2.unassigned.toNat = countU k2.values (k2.lits / 2)) (hu : k2.unassigned ≠ 0)
    (hv : k2.lits / 2 ≤ 2 ^ 31) (h : KS k2)
    (ha : a ≠ INVALID → a.toNat < k2.lits ∧ k2.values[a.toNat]! = 0) :
    (∃ q, (decideSel k2 a hq hc hu hv).1 = { k2 with qsearch := q }) ∧
      QOK (decideSel k2 a hq hc hu hv).1 ∧
      (decideSel k2 a hq hc hu hv).2.toNat < k2.lits ∧
      k2.values[(decideSel k2 a hq hc hu hv).2.toNat]! = 0 := by
  unfold decideSel
  split
  · obtain ⟨h1, h2, h3⟩ := walk_spec hq hc hu hv (accWalk hq hc hu hv)
    generalize kwhile (walkCont k2) (walkBody k2) k2.qsearch (accWalk hq hc hu hv) = idx at h1 h2 h3 ⊢
    have hph : (k2.phases[idx.toNat]!).toNat ≤ 1 := by
      have := h.phases idx.toNat
      rw [UInt8.le_iff_toNat_le] at this; exact this
    have hev : k2.lits % 2 = 0 := by rw [h.lits_eq]; omega
    have hlp := h.lits_le_pow
    have e : (2 * idx + (k2.phases[idx.toNat]!).toUInt32).toNat =
        2 * idx.toNat + (k2.phases[idx.toNat]!).toNat := by
      rw [UInt32.toNat_add, toNat_two_mul (by omega)]
      simp only [UInt8.toNat_toUInt32]
      omega
    refine ⟨⟨idx, rfl⟩, h3, ?_, ?_⟩
    · show (2 * idx + (k2.phases[idx.toNat]!).toUInt32).toNat < k2.lits
      rw [e]; omega
    · show k2.values[(2 * idx + (k2.phases[idx.toNat]!).toUInt32).toNat]! = 0
      rw [e]
      rcases Nat.lt_or_ge (k2.phases[idx.toNat]!).toNat 1 with hp | hp
      · rw [show (k2.phases[idx.toNat]!).toNat = 0 by omega, Nat.add_zero]; exact h2
      · rw [show (k2.phases[idx.toNat]!).toNat = 1 by omega]
        have : 2 * idx.toNat + 1 = 2 * idx.toNat ^^^ 1 := by rw [xor_one]; split <;> omega
        rw [this, h.vals.neg, h2]; rfl
  · rename_i hai
    have hai' : a ≠ INVALID := fun e => hai (by rw [e]; rfl)
    exact ⟨⟨k2.qsearch, rfl⟩, hq, (ha hai').1, (ha hai').2⟩

/-! ### The decision -/

/-- The assignment of a decision at the next level. -/
theorem decision_assign {k3 : Kitten} (h : KS k3) (hs : k3.status = 0)
    (hkt : k3.outOfResources = false → KT k3) (hp : k3.propagated.toNat = k3.trail.size)
    (hL : k3.level.toNat + 1 < 2 ^ 32) {lit : UInt32} (hl : lit.toNat < k3.lits)
    (hv : k3.values[lit.toNat]! = 0) :
    DecOK k3 (({ k3 with level := k3.level + 1 } : Kitten).assign lit INVALID) := by
  have hl1 := toNat_succ_lt hL
  have hne : k3.level + 1 ≠ 0 := fun e => by
    have := congrArg UInt32.toNat e; rw [hl1] at this; simp at this
  have h4 : KS ({ k3 with level := k3.level + 1 } : Kitten) := h.setLevel _
  obtain ⟨A, U, L', E, F, rr, e, _, hne0⟩ :=
    assign_shape ({ k3 with level := k3.level + 1 } : Kitten) lit INVALID h.resolved h.klause
  obtain ⟨e1, _, _, _, e5, _⟩ := hne0 hne
  obtain ⟨hks, hpf⟩ := KS.assign h4 hs hl hv (fun h0 => absurd h0 hne)
  have hm := assign_measure h4.toKSb h.resolved h.klause hl hv (reason := INVALID)
  have hT : (({ k3 with level := k3.level + 1 } : Kitten).assign lit INVALID).trail.size =
      k3.trail.size + 1 := by rw [e]; simp
  refine ⟨hks, hpf.status.trans hs, hpf.failing, hpf.inconsistent, by rw [e, e1], by rw [e, e5],
    fun hf => ?_, by rw [hT] at hm; dsimp only at hm; omega⟩
  have hkt3 := hkt hf
  refine KT.assignL (k := ({ k3 with level := k3.level + 1 } : Kitten)) (L := k3.level) hkt3 (Or.inr ⟨hl1, hp⟩) h4.toKSb h.resolved h.klause hl hv
    ⟨fun _ => Or.inl ⟨rfl, fun i hi => ?_⟩, fun h0 => absurd h0 hne⟩ (by rw [e, e5]; exact hf)
  have := hkt3.level_le i hi
  rw [UInt32.le_iff_toNat_le] at this
  show k3.levels[k3.trail[i]!.toNat / 2]! < k3.level + 1
  rw [UInt32.lt_iff_toNat_lt, hl1]; omega

theorem decideRest_spec (k2 : Kitten) (a : UInt32) (hq : QOK k2)
    (hc : k2.unassigned.toNat = countU k2.values (k2.lits / 2)) (hv : k2.lits / 2 ≤ 2 ^ 31)
    (h : KS k2) (hs : k2.status = 0) (hkt : k2.outOfResources = false → KT k2)
    (hp : k2.propagated.toNat = k2.trail.size)
    (hL : k2.outOfResources = true → k2.level.toNat ≤ k2.assumptions.size)
    (ha : a ≠ INVALID → a.toNat < k2.lits ∧ k2.values[a.toNat]! = 0) :
    (decideRest k2 a hq hc hv).1 = 0 → DecOK k2 (decideRest k2 a hq hc hv).2 := by
  intro h0
  unfold decideRest at h0 ⊢
  by_cases hu : (k2.unassigned == 0) = true
  · rw [dite_eq_left hu] at h0; simp at h0
  rw [dite_eq_right hu] at h0 ⊢
  by_cases ht : k2.kissat.kitten_ticks ≥ k2.limitTicks
  · rw [ite_eq_left ht] at h0; simp at h0
  rw [ite_eq_right ht] at h0 ⊢
  by_cases hte : k2.kissat.terminated = true
  · rw [ite_eq_left hte] at h0; simp at h0
  rw [ite_eq_right hte] at h0 ⊢
  dsimp only
  have hu' : k2.unassigned ≠ 0 := by simpa using hu
  obtain ⟨⟨q, eq⟩, hq3, hl3, hv3⟩ := decideSel_spec k2 a hq hc hu' hv h ha
  generalize decideSel k2 a hq hc hu' hv = s at eq hq3 hl3 hv3 ⊢
  obtain ⟨k3, lit⟩ := s
  dsimp only at eq hq3 hl3 hv3 ⊢
  subst eq
  have hA := h.assumptions_size
  have hlev : k2.level.toNat + 1 < 2 ^ 32 := by
    cases hf : k2.outOfResources
    · have hkt2 := hkt hf
      have hb := hkt2.level_bound
      obtain ⟨v, hv1, hv2⟩ := exists_unassigned hc hu'
      have := KW.trail_lt h hkt2.toKW hv1 hv2
      omega
    · have := hL hf; omega
  have hd := decision_assign (k3 := { k2 with qsearch := q }) { h with } hs
    (fun hf => { hkt hf with qok := hq3 }) hp hlev hl3 hv3
  exact hd.congr rfl rfl rfl rfl rfl

/-- A nonzero result of `decideRest`: all variables assigned (10) or a limit hit (-1), with the
  state unchanged. -/
theorem decideRest_nz (k2 : Kitten) (a : UInt32) (hq : QOK k2)
    (hc : k2.unassigned.toNat = countU k2.values (k2.lits / 2)) (hv : k2.lits / 2 ≤ 2 ^ 31)
    (h : KS k2) (hkt : k2.outOfResources = false → KT k2) :
    (decideRest k2 a hq hc hv).1 ≠ 0 → KS (decideRest k2 a hq hc hv).2 ∧
      ((decideRest k2 a hq hc hv).2.outOfResources = false → KW (decideRest k2 a hq hc hv).2) ∧
      ((decideRest k2 a hq hc hv).1 = 10 ∨ (decideRest k2 a hq hc hv).1 = 20 ∨
        (decideRest k2 a hq hc hv).1 = -1) ∧
      ((decideRest k2 a hq hc hv).1 = 10 → (decideRest k2 a hq hc hv).2.unassigned = 0) := by
  intro h0
  unfold decideRest at h0 ⊢
  by_cases hu : (k2.unassigned == 0) = true
  · rw [dite_eq_left hu]
    exact ⟨h, fun hf => (hkt hf).toKW, Or.inl rfl, fun _ => by simpa using hu⟩
  rw [dite_eq_right hu] at h0 ⊢
  by_cases ht : k2.kissat.kitten_ticks ≥ k2.limitTicks
  · rw [ite_eq_left ht]
    exact ⟨h, fun hf => (hkt hf).toKW, Or.inr (Or.inr rfl), fun e => by simp at e⟩
  rw [ite_eq_right ht] at h0 ⊢
  by_cases hte : k2.kissat.terminated = true
  · rw [ite_eq_left hte]
    exact ⟨h, fun hf => (hkt hf).toKW, Or.inr (Or.inr rfl), fun e => by simp at e⟩
  rw [ite_eq_right hte] at h0
  exact absurd rfl h0

theorem decide_tail (k1 : Kitten) (hA : k1.assumptions.size < 2 ^ 31)
    (h2 : QOK (k1.decideAssumptions hA).1 ∧
      (k1.decideAssumptions hA).1.unassigned.toNat =
        countU (k1.decideAssumptions hA).1.values ((k1.decideAssumptions hA).1.lits / 2) ∧
      (k1.decideAssumptions hA).1.lits / 2 ≤ 2 ^ 31)
    (h : KS k1) (hs : k1.status = 0) (hkt : k1.outOfResources = false → KT k1)
    (hp : k1.propagated.toNat = k1.trail.size) (hfl : k1.outOfResources = true → k1.level = 0) :
    (if (k1.decideAssumptions hA).2.1 then ((20 : Int), (k1.decideAssumptions hA).1.analyzeFailing)
      else decideRest (k1.decideAssumptions hA).1 (k1.decideAssumptions hA).2.2 h2.1 h2.2.1
        h2.2.2).1 = 0 →
    DecOK k1 (if (k1.decideAssumptions hA).2.1 then
        ((20 : Int), (k1.decideAssumptions hA).1.analyzeFailing)
      else decideRest (k1.decideAssumptions hA).1 (k1.decideAssumptions hA).2.2 h2.1 h2.2.1
        h2.2.2).2 := by
  intro h0
  obtain ⟨L, e, hle, hLA, _, hok⟩ := decideAssumptions_spec k1 hA
  by_cases hf : (k1.decideAssumptions hA).2.1 = true
  · rw [ite_eq_left hf] at h0; simp at h0
  rw [ite_eq_right hf] at h0 ⊢
  have hf' : (k1.decideAssumptions hA).2.1 = false := by simpa using hf
  have hd := decideRest_spec (k1.decideAssumptions hA).1 (k1.decideAssumptions hA).2.2 h2.1 h2.2.1
    h2.2.2 (by rw [e]; exact h.setLevel L) (by rw [e]; exact hs)
    (fun hf2 => by
      rw [e] at hf2 ⊢
      exact KT.setLevel (hkt hf2) hp (by rw [UInt32.le_iff_toNat_le]; exact hle) hLA)
    (by rw [e]; exact hp)
    (fun hf2 => by
      rw [e] at hf2 ⊢
      have h0' := hfl hf2
      rcases hLA with e' | e'
      · show L.toNat ≤ k1.assumptions.size
        rw [e', h0']; simp
      · exact e')
    (fun hne => by
      obtain ⟨a1, a2, a3⟩ := hok hf' hne
      rw [e]
      refine ⟨?_, a3⟩
      rw [a2]
      exact h.assumptions _ (by rw [getElem!_pos k1.assumptions L.toNat a1]; exact Array.getElem_mem a1))
    h0
  exact hd.congr (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e])

theorem decide_spec (k : Kitten) (hq : QOK k)
    (hc : k.unassigned.toNat = countU k.values (k.lits / 2))
    (ha : k.assumptions.size < 2 ^ 31) (hv : k.lits / 2 ≤ 2 ^ 31)
    (h : KS k) (hs : k.status = 0) (hkt : k.outOfResources = false → KT k)
    (hp : k.propagated.toNat = k.trail.size) (hfl : k.outOfResources = true → k.level = 0) :
    (k.decide hq hc ha hv).1 = 0 → DecOK k (k.decide hq hc ha hv).2 := by
  have hk1 : KS (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k) ∧
      (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).status = 0 ∧
      ((if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).outOfResources = false →
        KT (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k)) ∧
      (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).propagated.toNat =
        (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).trail.size ∧
      ((if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).outOfResources = true →
        (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).level = 0) ∧
      (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).failing = k.failing ∧
      (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).inconsistent =
        k.inconsistent ∧
      (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).klauses = k.klauses ∧
      (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).outOfResources =
        k.outOfResources ∧
      (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).values = k.values := by
    split
    · rename_i hc0
      have h0 : k.level = 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hc0; exact hc0.1
      exact ⟨h.flushTrail, hs, fun hf => KT.flushTrail h (hkt hf) h0, rfl, hfl, rfl, rfl, rfl, rfl,
        rfl⟩
    · exact ⟨h, hs, hkt, hp, hfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨k1s, k1st, k1t, k1p, k1f, e1, e2, e3, e4, e5⟩ := hk1
  have hA : (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).assumptions.size <
      2 ^ 31 := k1s.assumptions_size
  have := decide_tail (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k) hA
    (by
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
      exact ⟨hq1, hc1, hv1⟩)
    k1s k1st k1t k1p k1f
  intro h0
  exact (this h0).congr e1.symm e2.symm e3.symm e4.symm e5.symm

theorem decide_tail_nz (k1 : Kitten) (hA : k1.assumptions.size < 2 ^ 31)
    (h2 : QOK (k1.decideAssumptions hA).1 ∧
      (k1.decideAssumptions hA).1.unassigned.toNat =
        countU (k1.decideAssumptions hA).1.values ((k1.decideAssumptions hA).1.lits / 2) ∧
      (k1.decideAssumptions hA).1.lits / 2 ≤ 2 ^ 31)
    (h : KS k1) (hs : k1.status = 0) (hkt : k1.outOfResources = false → KT k1)
    (hp : k1.propagated.toNat = k1.trail.size) (hfi : k1.failing = INVALID)
    (hin : k1.inconsistent = INVALID) (hfA : k1.outOfResources = true → MAX_REF ≤ k1.klauses.size) :
    (if (k1.decideAssumptions hA).2.1 then ((20 : Int), (k1.decideAssumptions hA).1.analyzeFailing)
      else decideRest (k1.decideAssumptions hA).1 (k1.decideAssumptions hA).2.2 h2.1 h2.2.1
        h2.2.2).1 ≠ 0 →
    KS (if (k1.decideAssumptions hA).2.1 then
        ((20 : Int), (k1.decideAssumptions hA).1.analyzeFailing)
      else decideRest (k1.decideAssumptions hA).1 (k1.decideAssumptions hA).2.2 h2.1 h2.2.1
        h2.2.2).2 ∧
    ((if (k1.decideAssumptions hA).2.1 then
        ((20 : Int), (k1.decideAssumptions hA).1.analyzeFailing)
      else decideRest (k1.decideAssumptions hA).1 (k1.decideAssumptions hA).2.2 h2.1 h2.2.1
        h2.2.2).2.outOfResources = false →
      KW (if (k1.decideAssumptions hA).2.1 then
        ((20 : Int), (k1.decideAssumptions hA).1.analyzeFailing)
      else decideRest (k1.decideAssumptions hA).1 (k1.decideAssumptions hA).2.2 h2.1 h2.2.1
        h2.2.2).2) ∧
    ((if (k1.decideAssumptions hA).2.1 then
        ((20 : Int), (k1.decideAssumptions hA).1.analyzeFailing)
      else decideRest (k1.decideAssumptions hA).1 (k1.decideAssumptions hA).2.2 h2.1 h2.2.1
        h2.2.2).1 = 10 ∨ (if (k1.decideAssumptions hA).2.1 then
        ((20 : Int), (k1.decideAssumptions hA).1.analyzeFailing)
      else decideRest (k1.decideAssumptions hA).1 (k1.decideAssumptions hA).2.2 h2.1 h2.2.1
        h2.2.2).1 = 20 ∨
      (if (k1.decideAssumptions hA).2.1 then
        ((20 : Int), (k1.decideAssumptions hA).1.analyzeFailing)
      else decideRest (k1.decideAssumptions hA).1 (k1.decideAssumptions hA).2.2 h2.1 h2.2.1
        h2.2.2).1 = -1) ∧
    ((if (k1.decideAssumptions hA).2.1 then
        ((20 : Int), (k1.decideAssumptions hA).1.analyzeFailing)
      else decideRest (k1.decideAssumptions hA).1 (k1.decideAssumptions hA).2.2 h2.1 h2.2.1
        h2.2.2).1 = 10 →
      (if (k1.decideAssumptions hA).2.1 then
        ((20 : Int), (k1.decideAssumptions hA).1.analyzeFailing)
      else decideRest (k1.decideAssumptions hA).1 (k1.decideAssumptions hA).2.2 h2.1 h2.2.1
        h2.2.2).2.unassigned = 0) := by
  intro h0
  obtain ⟨L, e, hle, hLA, hfa, _⟩ := decideAssumptions_spec k1 hA
  have hks : KS (k1.decideAssumptions hA).1 := by rw [e]; exact h.setLevel L
  have hkt1 : (k1.decideAssumptions hA).1.outOfResources = false → KT (k1.decideAssumptions hA).1 :=
    fun hf2 => by
      rw [e] at hf2 ⊢
      exact KT.setLevel (hkt hf2) hp (by rw [UInt32.le_iff_toNat_le]; exact hle) hLA
  by_cases hf : (k1.decideAssumptions hA).2.1 = true
  · rw [ite_eq_left hf]
    have hfa' := hfa hf
    obtain ⟨a1, a2, _, a4⟩ := KS.analyzeFailing hks (by rw [e]; exact hs) (by rw [e]; exact hfi)
      (by rw [e]; exact hin) hkt1 (by rw [e]; exact hp) (by rw [e]; exact hfa'.1)
      (by rw [e]; exact hfa'.2) (by rw [e]; exact hfA) (KS.assumptions_ne hks)
    exact ⟨a1, a4, Or.inr (Or.inl rfl), fun e => by simp at e⟩
  · rw [ite_eq_right hf] at h0 ⊢
    exact decideRest_nz _ _ h2.1 h2.2.1 h2.2.2 hks hkt1 h0

theorem decide_nz (k : Kitten) (hq : QOK k)
    (hc : k.unassigned.toNat = countU k.values (k.lits / 2))
    (ha : k.assumptions.size < 2 ^ 31) (hv : k.lits / 2 ≤ 2 ^ 31)
    (h : KS k) (hs : k.status = 0) (hkt : k.outOfResources = false → KT k)
    (hp : k.propagated.toNat = k.trail.size) (hfi : k.failing = INVALID)
    (hin : k.inconsistent = INVALID) (hfA : k.outOfResources = true → MAX_REF ≤ k.klauses.size) :
    (k.decide hq hc ha hv).1 ≠ 0 → KS (k.decide hq hc ha hv).2 ∧
      ((k.decide hq hc ha hv).2.outOfResources = false → KW (k.decide hq hc ha hv).2) ∧
      ((k.decide hq hc ha hv).1 = 10 ∨ (k.decide hq hc ha hv).1 = 20 ∨
        (k.decide hq hc ha hv).1 = -1) ∧
      ((k.decide hq hc ha hv).1 = 10 → (k.decide hq hc ha hv).2.unassigned = 0) := by
  have hk1 : KS (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k) ∧
      (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).status = 0 ∧
      ((if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).outOfResources = false →
        KT (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k)) ∧
      (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).propagated.toNat =
        (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).trail.size ∧
      (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).failing = INVALID ∧
      (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).inconsistent = INVALID ∧
      ((if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).outOfResources = true →
        MAX_REF ≤ (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).klauses.size) := by
    split
    · rename_i hc0
      have h0 : k.level = 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hc0; exact hc0.1
      exact ⟨h.flushTrail, hs, fun hf => KT.flushTrail h (hkt hf) h0, rfl, hfi, hin, hfA⟩
    · exact ⟨h, hs, hkt, hp, hfi, hin, hfA⟩
  obtain ⟨k1s, k1st, k1t, k1p, k1fi, k1in, k1A⟩ := hk1
  have hA : (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k).assumptions.size <
      2 ^ 31 := k1s.assumptions_size
  exact decide_tail_nz (if k.level == 0 && k.trail.size != 0 then k.flushTrail else k) hA
    (by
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
      exact ⟨hq1, hc1, hv1⟩)
    k1s k1st k1t k1p k1fi k1in k1A

/-! ### A step of the search loop -/

/-- The measure of the search loop: the room left in the arena, then the unassigned literals. -/
def solveMeasure (s : Int × Kitten) : Nat × Nat := (MAX_REF - s.2.klauses.size, zeros s.2.values)

theorem solveTail (k : Kitten) (p : UInt32 × Kitten) (hst : k.status = 0)
    (hfi : k.failing = INVALID) (hin : k.inconsistent = INVALID) (hfk : k.outOfResources = false)
    (hP : KS p.2) (hF : QFrame k p.2) (hcl : p.1 = INVALID ∨ IsClK p.2 p.1.toNat)
    (hpr : p.1 = INVALID → p.2.propagated.toNat = p.2.trail.size)
    (hT : p.2.outOfResources = false → KT p.2 ∧ (p.1 = INVALID ∨ ConflictOK p.2 p.1.toNat))
    (hacc : Acc (WhileR incCont incBody) (p.2.incMark p.1, 0))
    (hq : QOK p.2) (hc : p.2.unassigned.toNat = countU p.2.values (p.2.lits / 2))
    (ha : p.2.assumptions.size < 2 ^ 31) (hv : p.2.lits / 2 ≤ 2 ^ 31) :
    SInv (if p.1 != INVALID then
        (if p.2.level != 0 then ((0 : Int), p.2.analyze p.1)
          else (20, p.2.analyzeInconsistent p.1 hacc))
      else p.2.decide hq hc ha hv) ∧
    (solveCont (if p.1 != INVALID then
        (if p.2.level != 0 then ((0 : Int), p.2.analyze p.1)
          else (20, p.2.analyzeInconsistent p.1 hacc))
      else p.2.decide hq hc ha hv) = true →
      Prod.Lex (· < ·) (· < ·) (solveMeasure (if p.1 != INVALID then
        (if p.2.level != 0 then ((0 : Int), p.2.analyze p.1)
          else (20, p.2.analyzeInconsistent p.1 hacc))
      else p.2.decide hq hc ha hv)) (solveMeasure ((0 : Int), k))) := by
  have hs2 : p.2.status = 0 := hF.status.trans hst
  have hfl0 : k.level ≠ 0 → p.2.outOfResources = false := fun h0 => (hF.flag0 h0).trans hfk
  by_cases hc1 : (p.1 != INVALID) = true
  · rw [ite_eq_left hc1]
    have hp1 : p.1 ≠ INVALID := by simpa using hc1
    by_cases hc2 : (p.2.level != 0) = true
    · rw [ite_eq_left hc2]
      have hl0 : p.2.level ≠ 0 := by simpa using hc2
      have hf2 := hfl0 (by rw [← hF.level]; exact hl0)
      obtain ⟨hkt2, hcf⟩ := hT hf2
      have hcf' : ConflictOK p.2 p.1.toNat := by
        rcases hcf with e | e
        · exact absurd e hp1
        · exact e
      obtain ⟨a1, a2, a3, a4, a5⟩ := KS.analyze hP hs2 hkt2 hl0 hcf'
      refine ⟨⟨a1, fun hf => (a5 hf).1.toKW, Or.inl rfl, fun e => by simp at e, fun _ => ⟨a2,
        by rw [a3, hF.failing, hfi], fun hf => ⟨by rw [a4, hF.inconsistent, hin], (a5 hf).1⟩⟩⟩,
        fun hcont => ?_⟩
      obtain ⟨_, hf⟩ := solveCont_true hcont
      obtain ⟨_, b2, b3⟩ := a5 hf
      have := hF.klauses_le
      apply Prod.Lex.left
      show MAX_REF - (p.2.analyze p.1).klauses.size < MAX_REF - k.klauses.size
      omega
    · rw [ite_eq_right hc2]
      have hl0 : p.2.level = 0 := by simpa using hc2
      have href : IsClK p.2 p.1.toNat := by
        rcases hcl with e | e
        · exact absurd e hp1
        · exact e
      obtain ⟨b1, b2, _⟩ := KS.analyzeInconsistent hP hs2 (by rw [hF.failing, hfi]) href
        (fun hf => by
          obtain ⟨hkt2, hcf⟩ := hT hf
          rcases hcf with e | e
          · exact absurd e hp1
          · exact ⟨hkt2, hl0, e.1, e.2.1⟩)
        (fun hf => hF.flagA hfk hf) hacc
      refine ⟨⟨b1, b2, Or.inr (Or.inr (Or.inl rfl)), fun e => by simp at e, fun e => by simp at e⟩,
        fun hcont => ?_⟩
      exact absurd (solveCont_true hcont).1 (by simp)
  · rw [ite_eq_right hc1]
    have hp1 : p.1 = INVALID := by simpa using hc1
    have hfl : p.2.outOfResources = true → p.2.level = 0 := fun hf => by
      rw [hF.level]
      exact Classical.byContradiction fun hne => by
        rw [hfl0 hne] at hf; exact absurd hf (by decide)
    have hd := decide_spec p.2 hq hc ha hv hP hs2 (fun hf => (hT hf).1) (hpr hp1) hfl
    have hdn := decide_nz p.2 hq hc ha hv hP hs2 (fun hf => (hT hf).1) (hpr hp1)
      (by rw [hF.failing, hfi]) (by rw [hF.inconsistent, hin]) (fun hf => hF.flagA hfk hf)
    refine ⟨?_, fun hcont => ?_⟩
    · by_cases h0 : (p.2.decide hq hc ha hv).1 = 0
      · have hd' := hd h0
        refine ⟨hd'.ks, fun hf => (hd'.kt (by rw [← hd'.flag]; exact hf)).toKW, Or.inl h0,
          fun e => by rw [h0] at e; simp at e, fun _ => ⟨hd'.status,
          by rw [hd'.failing, hF.failing, hfi], fun hf => ⟨by rw [hd'.inconsistent, hF.inconsistent, hin],
            hd'.kt (by rw [← hd'.flag]; exact hf)⟩⟩⟩
      · obtain ⟨n1, n2, n3, n4⟩ := hdn h0
        exact ⟨n1, n2, Or.inr n3, n4, fun e => absurd e h0⟩
    · obtain ⟨h0, hf⟩ := solveCont_true hcont
      have hd' := hd h0
      have h1 := hF.klauses_le
      have h2 := hF.measure
      have h3 := hF.trail_le
      have h4 := hd'.zeros
      have h5 := hd'.klauses
      show Prod.Lex (· < ·) (· < ·)
        (MAX_REF - (p.2.decide hq hc ha hv).2.klauses.size, zeros (p.2.decide hq hc ha hv).2.values)
        (MAX_REF - k.klauses.size, zeros k.values)
      rw [h5]
      by_cases e : MAX_REF - p.2.klauses.size = MAX_REF - k.klauses.size
      · rw [e]; apply Prod.Lex.right; omega
      · apply Prod.Lex.left; omega

theorem solveStep_spec (s : Int × Kitten) (hc : solveCont s = true) (h : SInv s) :
    SInv (solveStep s hc h) ∧
      (solveCont (solveStep s hc h) = true →
        Prod.Lex (· < ·) (· < ·) (solveMeasure (solveStep s hc h)) (solveMeasure s)) := by
  have h0 := solveCont_true hc
  have hI := h.2.2.2.2 h0.1
  have hp := KS.accProp h.1 hI.1
  have hP := KS.propagate h.1 hI.1 hp
  have hkt := (hI.2.2 h0.2).2
  have hT := KT.propagate h.1 hI.1 (fun hf => (hI.2.2 hf).2) hp
  have := solveTail s.2 (s.2.propagate hp) hI.1 hI.2.1 (hI.2.2 h0.2).1 h0.2 hP.1 hP.2.1
    hP.2.2.1 hP.2.2.2.2 hT (KS.accInc hP.1 (s.2.propagate hp).1) (hP.2.1.qok hkt.qok)
    (hP.2.1.counter hkt.counter) hP.1.assumptions_size
    (Nat.le_trans (Nat.div_le_div_right hP.1.lits_le_pow) (by decide))
  have hm : solveMeasure s = solveMeasure ((0 : Int), s.2) := rfl
  rw [hm]
  exact this

/-! ### The start of the search -/

/-- `propagate_units` (entered at the root level with the trail invariant and no failing
  assumption) gives the invariant of the search loop. -/
theorem propagateUnits_spec (k : Kitten) (h : KS k) (hs : k.status = 0)
    (hfi : k.failing = INVALID) (hfk : k.outOfResources = false) (hkt : KT k) (h0 : k.level = 0) :
    SInv (k.propagateUnits h hs) := by
  unfold propagateUnits
  by_cases hi : (k.inconsistent != INVALID) = true
  · rw [ite_eq_left hi]
    exact ⟨h, fun _ => hkt.toKW, Or.inr (Or.inr (Or.inl rfl)), fun e => by simp at e,
      fun e => by simp at e⟩
  rw [ite_eq_right hi]
  have hin : k.inconsistent = INVALID := by simpa using hi
  by_cases hu : (k.units.size == 0) = true
  · rw [ite_eq_left hu]
    exact ⟨h, fun _ => hkt.toKW, Or.inl rfl, fun e => by simp at e,
      fun _ => ⟨hs, hfi, fun _ => ⟨hin, hkt⟩⟩⟩
  rw [ite_eq_right hu]
  obtain ⟨r1, r2, r3⟩ := KS.unitsLoop k 0 h hs
  have rT := KT.unitsLoop k 0 h hs h0 (fun _ => hkt)
  have hs1 : (k.unitsLoop 0).1.status = 0 := r2.status.trans hs
  by_cases hr : ((k.unitsLoop 0).2 != INVALID) = true
  · rw [ite_eq_left hr]
    have hr' : (k.unitsLoop 0).2 ≠ INVALID := by simpa using hr
    have href : IsClK (k.unitsLoop 0).1 (k.unitsLoop 0).2.toNat := by
      rcases r3 with e | e
      · exact absurd e hr'
      · exact e
    obtain ⟨b1, b2, _⟩ := KS.analyzeInconsistent r1 hs1 (by rw [r2.failing, hfi]) href
      (fun hf => by
        obtain ⟨t1, t2⟩ := rT hf
        rcases t2 with e | e
        · exact absurd e hr'
        · exact ⟨t1, by rw [r2.level, h0], e⟩)
      (fun hf => r2.flagA hfk hf) (KS.accInc r1 (k.unitsLoop 0).2)
    exact ⟨b1, b2, Or.inr (Or.inr (Or.inl rfl)), fun e => by simp at e, fun e => by simp at e⟩
  rw [ite_eq_right hr]
  have hp := KS.accProp r1 hs1
  obtain ⟨p1, p2, p3, _, _⟩ := KS.propagate r1 hs1 hp
  have pT := KT.propagate r1 hs1 (fun hf => (rT hf).1) hp
  have hq : QFrame k ((k.unitsLoop 0).1.propagate hp).2 := r2.toQFrame.trans p2
  by_cases hp0 : (((k.unitsLoop 0).1.propagate hp).1 == INVALID) = true
  · rw [ite_eq_left hp0]
    exact ⟨p1, fun hf => (pT hf).1.toKW, Or.inl rfl, fun e => by simp at e, fun _ => ⟨hq.status.trans hs,
      by rw [hq.failing, hfi], fun hf => ⟨by rw [hq.inconsistent, hin], (pT hf).1⟩⟩⟩
  · rw [ite_eq_right hp0]
    have hp0' : ((k.unitsLoop 0).1.propagate hp).1 ≠ INVALID := by simpa using hp0
    have href : IsClK ((k.unitsLoop 0).1.propagate hp).2 ((k.unitsLoop 0).1.propagate hp).1.toNat := by
      rcases p3 with e | e
      · exact absurd e hp0'
      · exact e
    obtain ⟨b1, b2, _⟩ := KS.analyzeInconsistent p1 (hq.status.trans hs) (by rw [hq.failing, hfi])
      href
      (fun hf => by
        obtain ⟨t1, t2⟩ := pT hf
        rcases t2 with e | e
        · exact absurd e hp0'
        · exact ⟨t1, by rw [hq.level, h0], e.1, e.2.1⟩)
      (fun hf => hq.flagA hfk hf) (KS.accInc p1 ((k.unitsLoop 0).1.propagate hp).1)
    exact ⟨b1, b2, Or.inr (Or.inr (Or.inl rfl)), fun e => by simp at e, fun e => by simp at e⟩

/-- The search loop of `kitten_solve` ends. -/
theorem solveAcc (s : Int × Kitten) : Acc (WhileRI solveCont SInv solveStep) s := by
  have hwf : WellFounded (Prod.Lex (α := Nat) (β := Nat) (· < ·) (· < ·)) :=
    (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩ ⟨_, Nat.lt_wfRel.wf⟩).wf
  have : ∀ b, ∀ s, solveMeasure s = b → Acc (WhileRI solveCont SInv solveStep) s := fun b =>
    hwf.induction (C := fun b => ∀ s, solveMeasure s = b → Acc (WhileRI solveCont SInv solveStep) s)
      b (fun b ih s hb => ⟨_, fun t ⟨hc, hp, ht⟩ => by
        subst ht
        by_cases hct : solveCont (solveStep s hc hp) = true
        · exact ih _ (hb ▸ (solveStep_spec s hc hp).2 hct) _ rfl
        · exact ⟨_, fun u ⟨hc', _⟩ => absurd hc' hct⟩⟩)
  exact this _ s rfl

theorem solveStep_inv (s : Int × Kitten) (hc : solveCont s = true) (h : SInv s) :
    SInv (solveStep s hc h) := (solveStep_spec s hc h).1

end Kitten
end LeanKissat
