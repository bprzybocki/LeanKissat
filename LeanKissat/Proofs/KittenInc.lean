import LeanKissat.Proofs.KittenPropKT

/-!
# Kitten proofs: `inconsistent` keeps the invariant
-/

namespace LeanKissat
namespace Kitten

/-- A state of the loop of `inconsistent`: marks, analyzed variables and resolved clauses. -/
def incSt (k : Kitten) (M : Array Bool) (A R : Array UInt32) : Kitten :=
  { k with marks := M, analyzed := A, resolved := R }

theorem incMarkLoop_inv (k0 : Kitten) (R : Array UInt32) (c n : Nat)
    (I : Array Bool → Array UInt32 → Nat → Prop)
    (step : ∀ M A i, i < n → I M A i →
      (M[(k0.klit c i / 2).toNat]! = true → I M A (i + 1)) ∧
      (M[(k0.klit c i / 2).toNat]! = false →
        I (M.set! (k0.klit c i / 2).toNat true) (A.push (UInt32.ofNat (k0.klit c i / 2).toNat))
          (i + 1))) :
    ∀ M A i, i ≤ n → I M A i → ∃ M' A',
      incMark.incMarkLoop (incSt k0 M A R) c i n = incSt k0 M' A' R ∧ I M' A' n := by
  intro M A i
  induction hn : n - i generalizing M A i with
  | zero =>
    intro hi hI
    have : i = n := by omega
    subst this
    refine ⟨M, A, ?_, hI⟩
    rw [incMark.incMarkLoop, ite_eq_right (by omega)]
  | succ d ih =>
    intro hi hI
    have hi' : i < n := by omega
    rw [incMark.incMarkLoop, ite_eq_left hi']
    dsimp only
    obtain ⟨s1, s2⟩ := step M A i hi' hI
    split
    · rename_i hm
      exact ih M A (i + 1) (by omega) (by omega) (s1 hm)
    · rename_i hm
      exact ih _ _ (i + 1) (by omega) (by omega) (s2 (Bool.eq_false_iff.mpr hm))

theorem gs_false (a : Array Bool) (i : Nat) : (a.set! i false)[i]! = false := by
  rw [gs]; split
  · rfl
  · rename_i h; rw [getElem!_neg a i (by omega)]; rfl

theorem unmarkAnalyzed_spec (k : Kitten) (i : Nat) :
    ∃ M', k.unmarkAnalyzed i = { k with marks := M' } ∧ M'.size = k.marks.size ∧
      ∀ v : Nat, M'[v]! = true → k.marks[v]! = true ∧
        ∀ j, i ≤ j → j < k.analyzed.size → k.analyzed[j]!.toNat ≠ v := by
  induction hn : k.analyzed.size - i generalizing k i with
  | zero =>
    refine ⟨k.marks, ?_, rfl, fun v hv => ⟨hv, fun j h1 h2 => by omega⟩⟩
    rw [unmarkAnalyzed, ite_eq_right (by omega)]
  | succ d ih =>
    rw [unmarkAnalyzed, ite_eq_left (by omega)]
    obtain ⟨M', e, h1, h2⟩ := ih { k with marks := k.marks.set! k.analyzed[i]!.toNat false } (i + 1)
      (by dsimp only; omega)
    refine ⟨M', by rw [e], by rw [h1]; simp, fun v hv => ?_⟩
    obtain ⟨a1, a2⟩ := h2 v hv
    dsimp only at a1 a2
    have hne : k.analyzed[i]!.toNat ≠ v := fun e' => by
      rw [e', gs_false] at a1; exact absurd a1 (by decide)
    rw [gs_ne _ _ hne] at a1
    refine ⟨a1, fun j h1 h2 => ?_⟩
    by_cases hj : j = i
    · subst hj; exact hne
    · exact a2 j (by omega) h2

/-- The variables the loop of `inconsistent` marks at the root level. -/
def RootVar (k : Kitten) (v : Nat) : Prop := v < k.lits / 2 ∧ RootOK k v

/-- The marks of the loop of `inconsistent`: every mark is of an analyzed variable; under `Q`
  the analyzed variables are distinct marked root-level variables. -/
def MarkI (k0 : Kitten) (Q : Prop) (M : Array Bool) (A : Array UInt32) : Prop :=
  M.size = k0.marks.size ∧ (∀ v : Nat, M[v]! = true → ∃ i, i < A.size ∧ A[i]!.toNat = v) ∧
  (Q → (∀ i, i < A.size → RootVar k0 A[i]!.toNat ∧ M[A[i]!.toNat]! = true) ∧
    ∀ i j, i < A.size → j < A.size → i ≠ j → A[i]! ≠ A[j]!)

theorem MarkI.mark {k0 : Kitten} {Q : Prop} {M : Array Bool} {A : Array UInt32} (h : MarkI k0 Q M A)
    (hm : Q → k0.lits / 2 ≤ k0.marks.size) {x : Nat} (hx : x < 2 ^ 32) (hM : M[x]! = false)
    (hP : Q → RootVar k0 x) :
    MarkI k0 Q (M.set! x true) (A.push (UInt32.ofNat x)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hxx : (UInt32.ofNat x).toNat = x := toNat_ofNat_lt hx
  refine ⟨by simp [h1], fun v hv => ?_, fun hQ => ?_⟩
  · rw [gs] at hv
    split at hv
    · rename_i e
      exact ⟨A.size, by simp, by rw [gpush_eq, hxx]; exact e.1⟩
    · obtain ⟨i, hi, e⟩ := h2 v hv
      exact ⟨i, by simp; omega, by rw [gpush_lt _ _ hi]; exact e⟩
  · obtain ⟨q1, q2⟩ := h3 hQ
    have hxM : x < M.size := by have := (hP hQ).1; have := hm hQ; omega
    refine ⟨fun i hi => ?_, fun i j hi hj hij => ?_⟩
    · simp only [Array.size_push] at hi
      by_cases e : i = A.size
      · subst e
        rw [gpush_eq, hxx, gs_self _ _ _ hxM]
        exact ⟨hP hQ, rfl⟩
      · rw [gpush_lt _ _ (by omega)]
        obtain ⟨r1, r2⟩ := q1 i (by omega)
        refine ⟨r1, ?_⟩
        rw [gs]; split
        · rfl
        · exact r2
    · simp only [Array.size_push] at hi hj
      have key : ∀ j, j < A.size → A[j]! ≠ UInt32.ofNat x := fun j hj e => by
        have := (q1 j hj).2
        rw [e, hxx, hM] at this
        exact absurd this (by decide)
      by_cases ei : i = A.size
      · subst ei
        rw [gpush_eq, gpush_lt _ _ (by omega)]
        exact fun e => key j (by omega) e.symm
      · by_cases ej : j = A.size
        · subst ej
          rw [gpush_eq, gpush_lt _ _ (by omega)]
          exact key i (by omega)
        · rw [gpush_lt _ _ (by omega), gpush_lt _ _ (by omega)]
          exact q2 i j (by omega) (by omega) hij

/-- `incMark` on a clause whose literals are of root-level variables (under `Q`). -/
theorem incMark_inv (k0 : Kitten) (Q : Prop) (hm : Q → k0.lits / 2 ≤ k0.marks.size)
    (M : Array Bool) (A R : Array UInt32) (ref : UInt32) (hI : MarkI k0 Q M A)
    (hP : Q → ∀ t, t < (k0.ksize ref.toNat).toNat → RootVar k0 (k0.klit ref.toNat t / 2).toNat) :
    ∃ M' A', (incSt k0 M A R).incMark ref = incSt k0 M' A' (R.push ref) ∧ MarkI k0 Q M' A' ∧
      A.size ≤ A'.size := by
  have e : (incSt k0 M A R).incMark ref =
      incMark.incMarkLoop (incSt k0 M A (R.push ref)) ref.toNat 0 (k0.ksize ref.toNat).toNat := rfl
  rw [e]
  obtain ⟨M', A', e', h1, h2⟩ := incMarkLoop_inv k0 (R.push ref) ref.toNat (k0.ksize ref.toNat).toNat
    (fun M' A' _ => MarkI k0 Q M' A' ∧ A.size ≤ A'.size)
    (fun M' A' i hi hI' => ⟨fun _ => hI', fun hM => ⟨hI'.1.mark hm (UInt32.toNat_lt _) hM
      (fun hQ => hP hQ i hi), by simp; omega⟩⟩) M A 0 (Nat.zero_le _) ⟨hI, Nat.le_refl _⟩
  exact ⟨M', A', e', h1, h2⟩

/-- The invariant of the loop of `inconsistent`. -/
def IncInv (k0 : Kitten) (Q : Prop) (s : Kitten × Nat) : Prop :=
  ∃ M A R, s.1 = incSt k0 M A R ∧ MarkI k0 Q M A ∧ s.2 ≤ A.size ∧ R.size = s.2 + 1 ∧
    (Q → ∀ y ∈ R, IsClK k0 y.toNat)

theorem RootOK.var {k : Kitten} {v : Nat} (h : RootOK k v) :
    ∀ t, t < (k.ksize k.reasons[v]!.toNat).toNat → (k.klit k.reasons[v]!.toNat t / 2).toNat = v := by
  intro t ht
  have h3 : csize k.klauses k.reasons[v]!.toNat = 1 := h.2.2.1
  have : t = 0 := by
    have : (k.ksize k.reasons[v]!.toNat).toNat = csize k.klauses k.reasons[v]!.toNat := rfl
    omega
  subst this
  rw [toNat_div_two]; exact h.2.2.2.1

theorem IncInv.step (k0 : Kitten) (Q : Prop) (hm : Q → k0.lits / 2 ≤ k0.marks.size)
    (s : Kitten × Nat) (hc : incCont s = true) (h : IncInv k0 Q s) : IncInv k0 Q (incBody s hc) := by
  obtain ⟨M, A, R, e, hI, hn, hR, hRc⟩ := h
  obtain ⟨k, n⟩ := s
  dsimp only at e hn hR
  subst e
  simp only [incCont, bne_iff_ne, ne_eq] at hc
  have hlt : n < A.size := by
    have : n ≠ A.size := hc
    omega
  unfold incBody
  dsimp only
  have hr : (incSt k0 M A R).reasons = k0.reasons := rfl
  have ha : (incSt k0 M A R).analyzed = A := rfl
  rw [hr, ha]
  obtain ⟨M', A', e', h1, h2⟩ := incMark_inv k0 Q hm M A R k0.reasons[A[n]!.toNat]! hI (fun hQ t ht => by
    have hro := ((hI.2.2 hQ).1 n hlt).1
    rw [hro.2.var t ht]; exact hro)
  refine ⟨M', A', R.push k0.reasons[A[n]!.toNat]!, e', h1, by omega, by simp; omega, fun hQ y hy => ?_⟩
  rcases Array.mem_push.mp hy with hy | hy
  · exact hRc hQ y hy
  · subst hy; exact ((hI.2.2 hQ).1 n hlt).1.2.2.1

theorem nodup_size_le (A : Array UInt32) (m : Nat) (h1 : ∀ i, i < A.size → A[i]!.toNat < m)
    (h2 : ∀ i j, i < A.size → j < A.size → i ≠ j → A[i]! ≠ A[j]!) : A.size ≤ m := by
  have hnd := nodup_map_range (n := A.size) (f := fun i => A[i]!.toNat) (by
    intro i j hi hj e
    exact Classical.byContradiction fun hij => h2 i j hi hj hij (UInt32.toNat_inj.mp e))
  have := nodup_length_le hnd (n := m) (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact h1 i (List.mem_range.mp hi))
  simpa using this

theorem RootOK.ext {k k' : Kitten} {v : Nat} (h : RootOK k v) (hr : k'.reasons = k.reasons)
    (hu : ∀ u ∈ k.units, u ∈ k'.units) (ha : k'.antecedents = k.antecedents)
    (he : Ext k.antecedents k.klauses k'.klauses) (hv : k'.values = k.values) : RootOK k' v := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := h
  obtain ⟨c1, c2, c3⟩ := he _ r2
  unfold RootOK IsClK
  rw [hr, ha, c2, c3 0 (by omega), hv]
  exact ⟨hu _ r1, c1, r3, r4, r5⟩

/-- The trail and queue invariant does not depend on the arena, other than through the root
  reasons and the antecedents. -/
theorem KW.ext {k k' : Kitten} (h : KW k) (hT : k'.trail = k.trail) (hv : k'.values = k.values)
    (hl : k'.lits = k.lits) (hlev : k'.levels = k.levels) (hr : k'.reasons = k.reasons)
    (hun : k'.unassigned = k.unassigned) (hq : QOK k') (hu : ∀ u ∈ k.units, u ∈ k'.units)
    (ha : k'.antecedents = k.antecedents) (he : Ext k.antecedents k.klauses k'.klauses)
    (hant : AntOK k'.antecedents k'.klauses) : KW k' := by
  refine ⟨?_, ?_, ?_, ?_, hq, hant⟩
  · rw [hT, hv, hl]; exact h.trail_lit
  · rw [hT]; exact h.trail_nodup
  · intro v hv1 hv2
    rw [hl] at hv1; rw [hv] at hv2
    rcases h.assigned v hv1 hv2 with h1 | ⟨h1, h2⟩
    · left; rw [hT]; exact h1
    · right; rw [hlev]; exact ⟨h1, h2.ext hr hu ha he hv⟩
  · rw [hun, hv, hl]; exact h.counter

theorem eta_temps (k : Kitten) (ha : k.analyzed = #[]) (hr : k.resolved = #[]) :
    ({ k with analyzed := #[], resolved := #[] } : Kitten) = k := by
  cases k; cases ha; cases hr; rfl

theorem marks_eq_of_false {M M' : Array Bool} (hs : M'.size = M.size) (h : ∀ v : Nat, M[v]! = false)
    (h' : ∀ v : Nat, M'[v]! = false) : M' = M := by
  apply Array.ext hs
  intro i h1 h2
  have e1 := h i; have e2 := h' i
  rw [getElem!_pos M i h2] at e1
  rw [getElem!_pos M' i h1] at e2
  rw [e1, e2]

/-- `inconsistent` (kitten.c) keeps the structural invariant and, while the arena is not full,
  the trail invariant between API calls. For a conflict at the root level of a search state (or
  a full arena). -/
theorem KS.analyzeInconsistent {k : Kitten} (h : KS k) (hs : k.status = 0)
    (hfail : k.failing = INVALID) {ref : UInt32} (href : IsClK k ref.toNat)
    (hq : k.outOfResources = false → KT k ∧ k.level = 0 ∧ RootConf k ref.toNat)
    (hA : k.outOfResources = true → MAX_REF ≤ k.klauses.size)
    (hacc : Acc (WhileR incCont incBody) (k.incMark ref, 0)) :
    KS (k.analyzeInconsistent ref hacc) ∧
    ((k.analyzeInconsistent ref hacc).outOfResources = false → KW (k.analyzeInconsistent ref hacc)) ∧
    ∃ (A : Array UInt32) (I : UInt32) (L : Bool) (E : Embedding) (F : Bool),
      k.analyzeInconsistent ref hacc =
        { k with klauses := A, inconsistent := I, learned := L, kissat := E, outOfResources := F } ∧
      (F = false → k.outOfResources = false) := by
  unfold Kitten.analyzeInconsistent
  split
  · rename_i hant
    refine ⟨⟨{ h.toKSb with inc := Or.inr href, failing := Or.inl hfail }, h.marks, h.analyzed,
      h.resolved, h.klause⟩, fun hf => ?_, ⟨k.klauses, ref, k.learned, k.kissat,
      k.outOfResources, rfl, id⟩⟩
    have w := (hq hf).1.toKW
    exact ⟨w.trail_lit, w.trail_nodup, w.assigned, w.counter, w.qok, w.ant⟩
  · rename_i hant
    have hant' : k.antecedents = true := by simpa using hant
    let Q : Prop := k.outOfResources = false
    have hm : Q → k.lits / 2 ≤ k.marks.size := fun _ => by
      rw [h.marks_size]; have := h.lits_le; omega
    have hQ : Q → KT k ∧ k.level = 0 ∧ RootConf k ref.toNat := hq
    -- the initial state
    have e0 : k.incMark ref = incMark.incMarkLoop (incSt k k.marks k.analyzed (k.resolved.push ref))
        ref.toNat 0 (k.ksize ref.toNat).toNat := rfl
    have hI0 : MarkI k Q k.marks k.analyzed := by
      refine ⟨rfl, fun v hv => by rw [h.marks v] at hv; exact absurd hv (by decide), fun _ => ?_⟩
      rw [h.analyzed]
      exact ⟨fun i hi => by simp at hi, fun i j hi => by simp at hi⟩
    obtain ⟨M0, A0, e0', hI0', _⟩ := incMark_inv k Q hm k.marks k.analyzed k.resolved ref hI0
      (fun hq' t ht => by
        obtain ⟨hkt, h0, _, hneg⟩ := hQ hq'
        have hneg' := hneg t ht
        have hy : k.values[clit k.klauses ref.toNat t]! ≠ 0 := by rw [hneg']; decide
        obtain ⟨hl, hvar⟩ := h.vals.var (by rw [h.lits_eq]; omega) hy
        have e : (k.klit ref.toNat t / 2).toNat = clit k.klauses ref.toNat t / 2 := by
          rw [toNat_div_two]; rfl
        rw [e]
        exact ⟨by have := h.lits_eq; omega, hkt.rootOK h0 (by have := h.lits_eq; omega) hvar⟩)
    have hinv0 : IncInv k Q (k.incMark ref, 0) := by
      refine ⟨M0, A0, k.resolved.push ref, e0', hI0', Nat.zero_le _, by rw [h.resolved]; rfl,
        fun hq' y hy => ?_⟩
      rw [h.resolved] at hy
      have : y = ref := by simpa using hy
      subst this; exact href
    have hloop := kwhile_inv incCont incBody (IncInv k Q) (IncInv.step k Q hm) _ hacc hinv0
    generalize kwhile incCont incBody (k.incMark ref, 0) hacc = s at hloop
    obtain ⟨k1, n⟩ := s
    obtain ⟨⟨M, A, R, e1, hI, hn, hR, hRc⟩, hc⟩ := hloop
    dsimp only at e1 hn hR hc ⊢
    subst e1
    have hnA : n = A.size := by
      have hc' : (n != A.size) = false := hc
      simpa using hc'
    subst hnA
    -- the marks are cleared at the end
    have hclear : ∀ (k2 : Kitten), k2.marks = M → k2.analyzed = A →
        ∃ M', k2.unmarkAnalyzed 0 = { k2 with marks := M' } ∧ M'.size = M.size ∧
          ∀ v : Nat, M'[v]! = false := by
      intro k2 hm2 ha2
      obtain ⟨M', e, h1, h2⟩ := unmarkAnalyzed_spec k2 0
      refine ⟨M', e, by rw [h1, hm2], fun v => ?_⟩
      cases hv : M'[v]!
      · rfl
      · obtain ⟨a1, a2⟩ := h2 v hv
        rw [hm2] at a1
        obtain ⟨i, hi, ei⟩ := hI.2.1 v a1
        have := a2 i (Nat.zero_le _) (by rw [ha2]; exact hi)
        rw [ha2] at this
        exact absurd ei this
    by_cases hlt : (incSt k M A R).klauses.size < MAX_REF
    · -- learning succeeds
      have hlt' : k.klauses.size < MAX_REF := hlt
      have hfl : k.outOfResources = false := by
        cases hf : k.outOfResources
        · rfl
        · have := hA hf; omega
      obtain ⟨hkt, h0, hconf⟩ := hQ hfl
      obtain ⟨q1, q2⟩ := hI.2.2 hfl
      have hAs : A.size ≤ k.lits / 2 := nodup_size_le A _ (fun i hi => (q1 i hi).1.1) q2
      have hlp := h.lits_le_pow
      have hRs : lAux k.antecedents R < 2 ^ 32 := by unfold lAux; split <;> omega
      have hkl : (incSt k M A R).klause = #[] := h.klause
      have hMs : M.size = k.size / 2 := by rw [hI.1, h.marks_size]
      have hb : KSb (incSt k M A R) (wlOf k) := { h.toKSb with marks_size := hMs }
      have hn := hb.newLearned hlt (by rw [hkl]; simp) (by rw [hkl]; simp) (by rw [hkl]; simp)
        hRs (fun _ => hfail)
      rw [addW_short _ _ _ _ (by rw [hkl]; simp)] at hn
      have e2 := newLearnedKlause_snd' (incSt k M A R) hlt (by rw [hkl]; simp)
      have e2f := newLearnedKlause_fst (incSt k M A R) hlt
      generalize (incSt k M A R).newLearnedKlause = r at hn e2 e2f ⊢
      obtain ⟨ref', k2⟩ := r
      dsimp only at hn e2 e2f ⊢
      subst e2f
      have hk2 : k2 = { k with
          marks := M, analyzed := A, resolved := R
          kissat := { k.kissat with kitten_ticks := k.kissat.kitten_ticks + 1 }
          klauses := lArena k.antecedents k.klauses #[] R
          inconsistent := if k.inconsistent = INVALID then UInt32.ofNat k.klauses.size
            else k.inconsistent
          watches := k.watches
          learned := true } := by
        rw [e2]
        simp only [incSt, h.klause, List.size_toArray, List.length_nil, true_and, Nat.zero_ne_one,
          ↓reduceIte, cW, true_or]
      subst hk2
      generalize hk3 : ({ ({ k with
          marks := M, analyzed := A, resolved := R
          kissat := { k.kissat with kitten_ticks := k.kissat.kitten_ticks + 1 }
          klauses := lArena k.antecedents k.klauses #[] R
          inconsistent := if k.inconsistent = INVALID then UInt32.ofNat k.klauses.size
            else k.inconsistent
          watches := k.watches
          learned := true } : Kitten) with inconsistent := UInt32.ofNat (incSt k M A R).klauses.size } :
            Kitten) = k3
      obtain ⟨M', e3, s3, f3⟩ := hclear k3 (by rw [← hk3]) (by rw [← hk3])
      rw [e3]
      have hMe : M' = k.marks := marks_eq_of_false (by rw [s3, hI.1]) h.marks f3
      subst hMe
      have hshape : ({ { k3 with marks := k.marks } with analyzed := #[], resolved := #[] } : Kitten) =
          { k with
            klauses := lArena k.antecedents k.klauses #[] R
            inconsistent := UInt32.ofNat k.klauses.size
            learned := true
            kissat := { k.kissat with kitten_ticks := k.kissat.kitten_ticks + 1 }
            outOfResources := k.outOfResources } := by
        rw [← hk3]
        conv => rhs; rw [← eta_temps k h.analyzed h.resolved]
        rfl
      rw [hshape]
      have hp := h.arena.parse
      have hK : (#[] : Array UInt32).size < 2 ^ 32 := by simp
      have hcl := isCl_lArena k.antecedents k.klauses #[] R hp hK hRs
      have hsz : (UInt32.ofNat k.klauses.size).toNat = k.klauses.size :=
        toNat_ofNat_lt (by unfold MAX_REF at hlt'; omega)
      refine ⟨⟨?_, h.marks, h.analyzed, h.resolved, h.klause⟩, fun _ => ?_,
        ⟨_, _, _, _, _, rfl, fun _ => hfl⟩⟩
      · have hn' : KSb { k with
            klauses := lArena k.antecedents k.klauses #[] R
            inconsistent := UInt32.ofNat k.klauses.size
            learned := true
            kissat := { k.kissat with kitten_ticks := k.kissat.kitten_ticks + 1 }
            outOfResources := k.outOfResources } (wlOf k) :=
          { hn with
            marks_size := h.marks_size
            failing := Or.inl hfail
            inc := Or.inr (by show IsCl _ _ _; rw [hsz]; exact (hcl _).mpr (Or.inr rfl)) }
        exact hn'
      · refine hkt.toKW.ext rfl rfl rfl rfl rfl rfl ?_ (fun u hu => hu) rfl
          (Ext.lArena hp _ _ hK hRs) ?_
        · exact QOK.values hkt.qok rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl)
        · exact AntOK.lArena hp hkt.ant _ _ hK hRs (fun _ y hy => hRc hfl y hy)
    · -- the arena is full
      have hge : MAX_REF ≤ (incSt k M A R).klauses.size := by omega
      rw [newLearnedKlause_full _ hge]
      dsimp only
      generalize hk3 : ({ ({ incSt k M A R with outOfResources := true } : Kitten) with
        inconsistent := INVALID } : Kitten) = k3
      obtain ⟨M', e3, s3, f3⟩ := hclear k3 (by rw [← hk3]; rfl) (by rw [← hk3]; rfl)
      rw [e3]
      have hMe : M' = k.marks := marks_eq_of_false (by rw [s3, hI.1]) h.marks f3
      subst hMe
      have hshape : ({ { k3 with marks := k.marks } with analyzed := #[], resolved := #[] } : Kitten) =
          { k with klauses := k.klauses, inconsistent := INVALID, learned := k.learned,
                   kissat := k.kissat, outOfResources := true } := by
        rw [← hk3]
        conv => rhs; rw [← eta_temps k h.analyzed h.resolved]
        rfl
      rw [hshape]
      refine ⟨⟨{ h.toKSb with
          inc := Or.inl rfl
          failing := Or.inl hfail
          status_flag := fun hne => absurd hs hne }, h.marks, h.analyzed, h.resolved, h.klause⟩,
        fun hf => by first | cases hf | (rw [← hk3] at hf; cases hf),
        ⟨_, _, _, _, _, rfl, fun hf => absurd hf (by decide)⟩⟩

end Kitten
end LeanKissat
