import LeanKissat.Proofs.KittenSem
import LeanKissat.Proofs.KittenFailing

/-!
# Kitten proofs: `failing`, `inconsistent` and the semantic invariants

`failing` (kitten.c) explains a false assumption by a failing clause that implies the negation of
a failed assumption; `inconsistent` (kitten.c) records a root-level conflict, which has no model
together with the clauses (with antecedent tracking, as a learned empty clause). Both keep the
semantic invariant and the original clauses.
-/

namespace LeanKissat
namespace Kitten

/-! ### Literals -/

/-- A true and a false literal of the same variable are negations of each other. -/
private theorem sf_lit_xor {V : Array Int8} {x y : Nat} (hxy : x / 2 = y / 2) (hx : V[x]! = 1)
    (hy : V[y]! = -1) : x = y ^^^ 1 :=
  (same_var hxy).resolve_left fun e => by rw [e, hy] at hx; exact absurd hx (by decide)

private theorem sf_neg_one {k : Kitten} (h : KS k) {x : Nat} (hx : k.values[x]! < 0) :
    k.values[x]! = -1 := by
  rcases h.vals.vals x with e | e | e
  · rw [e] at hx; exact absurd hx (by decide)
  · rw [e] at hx; exact absurd hx (by decide)
  · exact e

/-- At the root level of a search state, a false literal has a unit reason with its negation. -/
private theorem sf_root_lit {k : Kitten} (h : KS k) (hkt : KT k) (h0 : k.level = 0) {x : Nat}
    (hx : k.values[x]! = -1) :
    RootOK k (x / 2) ∧ clit k.klauses k.reasons[x / 2]!.toNat 0 = x ^^^ 1 := by
  have hev : k.lits % 2 = 0 := by rw [h.lits_eq]; omega
  obtain ⟨hl, hvar⟩ := h.vals.var hev (by rw [hx]; decide)
  have ro := hkt.rootOK h0 (by omega) hvar
  exact ⟨ro, sf_lit_xor ro.2.2.2.1 ro.2.2.2.2 hx⟩

/-- At the root level of a search state, a false literal is false in every assignment that
  satisfies its unit reason. -/
private theorem sf_root_sat {k : Kitten} (h : KS k) (hkt : KT k) (h0 : k.level = 0) {x : Nat}
    (hx : k.values[x]! = -1) {σ : Nat → Bool} (hσ : SatC σ k.klauses k.reasons[x / 2]!.toNat) :
    ¬ LitT σ x := by
  obtain ⟨ro, e⟩ := sf_root_lit h hkt h0 hx
  obtain ⟨t, ht, htl⟩ := hσ
  have h1 := ro.2.2.1
  rw [show t = 0 by omega, e] at htl
  exact (litT_xor σ x).mp htl

/-- A clause of the arena is not `INVALID`. -/
private theorem sf_ne_invalid {k : Kitten} (h : KS k) {c : UInt32} (hc : IsClK k c.toNat) :
    c ≠ INVALID := fun e => by
  have := h.arena.ref_lt _ hc
  rw [e, toNat_INVALID] at this
  unfold MAX_REF at this
  omega

/-! ### Adding a learned clause -/

/-- The semantic invariant after adding a learned clause with the literals `K` and the
  antecedents `R` (as `new_learned_klause`) to a state in status 0 without an inconsistent
  clause: the clause follows from `R`, which holds clauses of the arena. -/
private theorem sf_learn {k k' : Kitten} (h : KS k) (hsem : KSemU k)
    (hA : AntOK k.antecedents k.klauses) (hs : k.status = 0) (hin : k.inconsistent = INVALID)
    (K R : Array UInt32) (hK : K.size < 2 ^ 32) (hRa : lAux k.antecedents R < 2 ^ 32)
    (hkl : k'.klauses = lArena k.antecedents k.klauses K R) (ha : k'.antecedents = k.antecedents)
    (hv : k'.values = k.values) (hl : k'.levels = k.levels) (hr : k'.reasons = k.reasons)
    (hu : ∀ u ∈ k.units, u ∈ k'.units) (hlits : k'.lits = k.lits) (hst : k'.status = k.status)
    (he : k'.endOriginalRef = k.endOriginalRef)
    (hR : ∀ y ∈ R, IsClK k y.toNat ∧ csize k.klauses y.toNat ≠ 0)
    (hKR : ∀ σ, (∀ y ∈ R, SatC σ k.klauses y.toNat) → ∃ j, j < K.size ∧ LitT σ K[j]!.toNat)
    (hinc : k'.inconsistent ≠ INVALID → k'.inconsistent.toNat = k.klauses.size ∧ K.size = 0)
    (hemp : K.size = 0 → k'.inconsistent ≠ INVALID) :
    KSemU k' ∧ OrigEq k k' := by
  have hp := h.arena.parse
  have hkeep := Keeps.lArena K R hp hK hRa
  have hnewL := NewL.lArena K R hp hK hRa
  have hcl := isCl_lArena k.antecedents k.klauses K R hp hK hRa
  have hcs := csize_lArena_new k.antecedents k.klauses K R hK
  have hcK : ∀ c, IsClK k' c ↔ IsCl k.antecedents (lArena k.antecedents k.klauses K R) c := by
    intro c; show IsCl k'.antecedents k'.klauses c ↔ _; rw [ha, hkl]
  -- the new clause follows from its antecedents
  have hsat : ∀ σ, (∀ y ∈ R, SatC σ k.klauses y.toNat) →
      SatC σ (lArena k.antecedents k.klauses K R) k.klauses.size := by
    intro σ hσ
    obtain ⟨j, hj, hjl⟩ := hKR σ hσ
    refine ⟨j, by rw [hcs]; exact hj, ?_⟩
    rw [clit_lArena_new k.antecedents k.klauses K R hj]; exact hjl
  -- with antecedent tracking, they are `R`
  have hlA : k.antecedents = true → lAux k.antecedents R = R.size := fun hant => by
    unfold lAux; rw [hant]; rfl
  have hants : k.antecedents = true → ∀ j, j < R.size →
      antRef (lArena k.antecedents k.klauses K R) k.klauses.size j = R[j]!.toNat := by
    intro hant j hj
    unfold antRef
    rw [hcs, lArena_R k.antecedents k.klauses K R (by rw [hlA hant]; exact hj)]
  have hnum : k.antecedents = true →
      (lArena k.antecedents k.klauses K R)[k.klauses.size]!.toNat = R.size := fun hant => by
    rw [lArena_aux, toNat_ofNat_lt hRa, hlA hant]
  have hRmem : ∀ j, j < R.size → R[j]! ∈ R := fun j hj => by
    rw [getElem!_pos R j hj]; exact Array.getElem_mem hj
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [ha, hkl]
    exact hsem.sound.step hkeep hnewL (fun c hc hn σ hall => by
      rcases (hcl c).mp hc with hc' | e
      · exact absurd hc' hn
      · subst e; exact hsat σ (fun y hy => hall _ (hR y hy).1))
  · rw [ha, hkl]
    exact hsem.antSound.step hA hkeep (fun c hc hn hant _ σ hσ => by
      rcases (hcl c).mp hc with hc' | e
      · exact absurd hc' hn
      · subst e
        refine hsat σ (fun y hy => ?_)
        obtain ⟨j, hj, ej⟩ := Array.mem_iff_getElem.mp hy
        have := hσ j (by rw [hnum hant]; exact hj)
        rw [hants hant j hj, getElem!_pos R j hj, ej] at this
        exact (hkeep.satC (hR y hy).1 σ).mp this)
  · rw [ha, hkl]
    exact hsem.antNE.step hA hkeep (fun c hc hn hant _ j hj => by
      rcases (hcl c).mp hc with hc' | e
      · exact absurd hc' hn
      · subst e
        rw [hnum hant] at hj
        rw [hants hant j hj, hkeep.size _ (hR _ (hRmem j hj)).1]
        exact (hR _ (hRmem j hj)).2)
  · intro v hv1 hv2 hv3
    rw [hlits] at hv1; rw [hv] at hv2; rw [hl] at hv3
    exact (hsem.root v hv1 hv2 hv3).ext hr hu ha (by rw [hkl]; exact Ext.lArena hp K R hK hRa) hv
  · intro hne σ hσ
    obtain ⟨_, e2⟩ := hinc hne
    rw [ha, hkl] at hσ
    exact not_satC_empty (by rw [hcs, e2]) (hσ k.klauses.size ((hcl _).mpr (Or.inr rfl)))
  · intro _ hne
    obtain ⟨e1, e2⟩ := hinc hne
    rw [hkl, e1, hcs, e2]
  · intro c hc hz
    rcases (hcl c).mp ((hcK c).mp hc) with hc' | e
    · rw [hkl, hkeep.size c hc'] at hz
      exact absurd hin (hsem.empty c hc' hz)
    · subst e
      rw [hkl, hcs] at hz
      exact hemp hz
  · intro c hc hlb
    rw [he]
    rcases (hcl c).mp ((hcK c).mp hc) with hc' | e
    · rw [hkl, hkeep.lbit c hc'] at hlb; exact hsem.origLt c hc' hlb
    · subst e; rw [hkl, lbit_lArena_new] at hlb; exact absurd hlb (by decide)
  · intro hst' c hc
    rw [hst] at hst'
    show (k'.klauses[c + 2]! &&& CORE_FLAG != 0) = false
    rw [hkl]
    rcases (hcl c).mp ((hcK c).mp hc) with hc' | e
    · rw [header_lArena_old k.antecedents k.klauses K R hp hc' (j := 2) (by decide)]
      exact hsem.noCore hst' c hc'
    · subst e; rw [lArena_flags]; decide
  · intro hs'
    rw [hst, hs] at hs'
    rcases hs' with e | e <;> exact absurd e (by decide)
  · intro hs'
    rw [hst, hs] at hs'
    exact absurd hs' (by decide)
  · intro σ; rw [ha, hkl]; exact hkeep.satOrig hnewL σ

/-! ### `failing` -/

/-- The scan of the assumptions: without a false assumption at the root level, a returned
  clashing assumption is a false assumption above the root level without a reason. -/
private theorem sf_scan_clash (k : Kitten) (hI : ∀ a ∈ k.assumptions, a ≠ INVALID) :
    ∀ (i : Nat) (c f : UInt32),
      (c ≠ INVALID → c ∈ k.assumptions ∧ k.values[c.toNat]! < 0 ∧ k.levels[(c / 2).toNat]! ≠ 0 ∧
        k.reasons[(c / 2).toNat]! = INVALID) →
      (k.failingScan i c f).2.2 = INVALID → (k.failingScan i c f).1 ≠ INVALID →
      (k.failingScan i c f).1 ∈ k.assumptions ∧ k.values[(k.failingScan i c f).1.toNat]! < 0 ∧
        k.levels[((k.failingScan i c f).1 / 2).toNat]! ≠ 0 ∧
        k.reasons[((k.failingScan i c f).1 / 2).toNat]! = INVALID := by
  intro i
  induction hn : k.assumptions.size - i generalizing i with
  | zero =>
    intro c f hc
    rw [failingScan, ite_eq_right (by omega)]
    exact fun _ => hc
  | succ m ih =>
    intro c f hc
    have hi : i < k.assumptions.size := by omega
    have hmem : k.assumptions[i]! ∈ k.assumptions := by
      rw [getElem!_pos k.assumptions i hi]; exact Array.getElem_mem hi
    rw [failingScan, ite_eq_left hi]
    dsimp only
    by_cases hv : 0 ≤ k.values[k.assumptions[i]!.toNat]!
    · rw [ite_eq_left hv]
      exact ih (i + 1) (by omega) c _ hc
    · rw [ite_eq_right hv]
      have hv' : k.values[k.assumptions[i]!.toNat]! < 0 := Int8.not_le.mp hv
      by_cases hl : (k.levels[(k.assumptions[i]! / 2).toNat]! == 0) = true
      · rw [ite_eq_left hl]
        exact fun hu => absurd hu (hI _ hmem)
      · rw [ite_eq_right hl]
        have hl' : k.levels[(k.assumptions[i]! / 2).toNat]! ≠ 0 := by simpa using hl
        refine ih (i + 1) (by omega) _ _ (fun hne => ?_)
        split
        · rename_i hcond
          have hr : k.reasons[(k.assumptions[i]! / 2).toNat]! = INVALID := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.2
          exact ⟨hmem, hv', hl', hr⟩
        · rename_i hcond
          rw [ite_eq_right hcond] at hne
          exact hc hne

/-- The end of `failing` in its main case: the failing clause (the single resolved clause or a
  learned clause with the literals `K`) implies the negation of a failed assumption. -/
private theorem sf_failTail {k : Kitten} (h : KS k) (hs : k.status = 0)
    (hin : k.inconsistent = INVALID) (hkt : KT k) (hsem : KSemU k) (R K : Array UInt32)
    (F : Array Bool) (hK1 : 1 ≤ K.size) (hRK : R.size + K.size ≤ k.lits / 2 + 1)
    (hR : ∀ y ∈ R, IsClK k y.toNat ∧ csize k.klauses y.toNat ≠ 0)
    (hKA : ∀ j, j < K.size → (K[j]! ^^^ 1) ∈ k.assumptions ∧ F[K[j]!.toNat ^^^ 1]! = true)
    (hKR : ∀ σ, (∀ y ∈ R, SatC σ k.klauses y.toNat) → ∃ j, j < K.size ∧ LitT σ K[j]!.toNat) :
    (failTail { k with analyzed := #[], resolved := R, klause := K, failed := F }).outOfResources =
        false →
      KSemU (failTail { k with analyzed := #[], resolved := R, klause := K, failed := F }) ∧
      OrigEq k (failTail { k with analyzed := #[], resolved := R, klause := K, failed := F }) ∧
      FailP (failTail { k with analyzed := #[], resolved := R, klause := K, failed := F }) := by
  have hlp := h.lits_le_pow
  -- a literal of `K` true gives a failed assumption that is false
  have hfail : ∀ σ j, j < K.size → LitT σ K[j]!.toNat →
      ∃ a ∈ k.assumptions, F[a.toNat]! = true ∧ ¬ LitT σ a.toNat := by
    intro σ j hj hl
    obtain ⟨a1, a2⟩ := hKA j hj
    refine ⟨K[j]! ^^^ 1, a1, by rw [toNat_xor_one]; exact a2, ?_⟩
    rw [toNat_xor_one]; exact fun h' => (litT_xor σ _).mp h' hl
  unfold failTail
  have hst : ({ k with analyzed := #[], resolved := R, klause := K, failed := F } :
      Kitten).resolved = R := rfl
  rw [hst]
  by_cases h1 : (R.size == 1) = true
  · -- the single resolved clause
    rw [ite_eq_left h1]
    dsimp only
    intro _
    have hR1 : R.size = 1 := by simpa using h1
    have hy0 : ∀ y ∈ R, y = R[0]! := fun y hy => by
      obtain ⟨i, hi, e⟩ := Array.mem_iff_getElem.mp hy
      have : i = 0 := by omega
      subst this
      rw [getElem!_pos R 0 hi]; exact e.symm
    have hR0 : R[0]! ∈ R := by rw [getElem!_pos R 0 (by omega)]; exact Array.getElem_mem _
    refine ⟨{ hsem with
        fail := fun hs' => by
          have e : k.status = 20 ∨ k.status = 21 := hs'
          rw [hs] at e
          rcases e with e | e <;> exact absurd e (by decide)
        core := fun hs' => by
          have e : k.status = 21 := hs'
          rw [hs] at e
          exact absurd e (by decide) }, fun _ => Iff.rfl, fun _ σ hσ => ?_⟩
    have hsat : SatC σ k.klauses R[0]!.toNat := hσ (sf_ne_invalid h (hR _ hR0).1)
    obtain ⟨j, hj, hl⟩ := hKR σ (fun y hy => by rw [hy0 y hy]; exact hsat)
    exact hfail σ j hj hl
  rw [ite_eq_right h1]
  have hKs : K.size < 2 ^ 32 := by omega
  have hRa : lAux k.antecedents R < 2 ^ 32 := by unfold lAux; split <;> omega
  by_cases hlt : k.klauses.size < MAX_REF
  · -- a learned clause
    have hlt' : ({ k with analyzed := #[], resolved := R, klause := K, failed := F } :
        Kitten).klauses.size < MAX_REF := hlt
    have e6 := newLearnedKlause_snd'
      { k with analyzed := #[], resolved := R, klause := K, failed := F } hlt' hKs
    have e6f := newLearnedKlause_fst
      { k with analyzed := #[], resolved := R, klause := K, failed := F } hlt'
    generalize ({ k with analyzed := #[], resolved := R, klause := K, failed := F } :
      Kitten).newLearnedKlause = r2 at e6 e6f ⊢
    obtain ⟨ref, k6⟩ := r2
    dsimp only at e6 e6f ⊢
    subst e6f
    subst e6
    intro _
    have hsz : (UInt32.ofNat k.klauses.size).toNat = k.klauses.size :=
      toNat_ofNat_lt (by unfold MAX_REF at hlt; omega)
    have hinc : (if K.size = 0 ∧ k.inconsistent = INVALID then UInt32.ofNat k.klauses.size
        else k.inconsistent) = INVALID := by
      rw [ite_eq_right (fun h' => by have := h'.1; omega)]; exact hin
    refine and_assoc.mp ⟨sf_learn h hsem hkt.ant hs hin K R hKs hRa rfl rfl rfl rfl rfl
      (fun u hu => by
        show u ∈ (if K.size = 1 then _ else _)
        split
        · exact Array.mem_push_of_mem _ hu
        · exact hu)
      rfl rfl rfl hR hKR (fun hne => absurd hinc hne) (fun h0 => by omega), fun _ σ hσ => ?_⟩
    have hne : UInt32.ofNat k.klauses.size ≠ INVALID := fun e => by
      have := congrArg UInt32.toNat e
      rw [hsz, toNat_INVALID] at this
      unfold MAX_REF at hlt
      omega
    have hsat := hσ hne
    obtain ⟨i, hi, hl⟩ := hsat
    have hi' : i < K.size := by
      rw [show (UInt32.ofNat k.klauses.size).toNat = k.klauses.size from hsz,
        csize_lArena_new k.antecedents k.klauses K R hKs] at hi
      exact hi
    have hl' : LitT σ K[i]!.toNat := by
      rw [show (UInt32.ofNat k.klauses.size).toNat = k.klauses.size from hsz,
        clit_lArena_new k.antecedents k.klauses K R hi'] at hl
      exact hl
    exact hfail σ i hi' hl'
  · -- the arena is full
    rw [newLearnedKlause_full _ (by show MAX_REF ≤ k.klauses.size; omega)]
    dsimp only
    exact fun hf => absurd hf (by decide)

/-- `failing` (kitten.c) on a search state whose assumption at the current level is false: if
  `outOfResources` stays unset, the semantic invariant holds, the original clauses are the same,
  and every model of the failing clause falsifies a failed assumption. The decisions on the
  trail must be assumptions (as with `DecAssm`), and the assumptions must differ from `INVALID`
  (as for `KS.analyzeFailing`). -/
theorem analyzeFailing_sem {k : Kitten} (h : KS k) (hs : k.status = 0)
    (hfi : k.failing = INVALID) (hin : k.inconsistent = INVALID)
    (hp : k.propagated.toNat = k.trail.size) (hL : k.level.toNat < k.assumptions.size)
    (hneg : k.values[k.assumptions[k.level.toNat]!.toNat]! < 0)
    (hI : ∀ a ∈ k.assumptions, a ≠ INVALID) (hkt : KT k) (hf : k.outOfResources = false)
    (hsem : KSemU k)
    (hdec : ∀ i, i < k.trail.size → k.levels[k.trail[i]!.toNat / 2]! ≠ 0 →
      k.reasons[k.trail[i]!.toNat / 2]! = INVALID → k.trail[i]! ∈ k.assumptions) :
    k.analyzeFailing.outOfResources = false →
      KSemU k.analyzeFailing ∧ OrigEq k k.analyzeFailing ∧ FailP k.analyzeFailing := by
  -- neither the propagation of all literals, nor the flag, nor the failing clause is needed
  have _ := hp
  have _ := hf
  have _ := hfi
  have hev : k.lits % 2 = 0 := by rw [h.lits_eq]; omega
  have hlp := h.lits_le_pow
  have hvac20 : ∀ (k' : Kitten), k'.status = k.status → (k'.status = 20 ∨ k'.status = 21) → False :=
    fun k' e hs' => by rw [e, hs] at hs'; rcases hs' with e | e <;> exact absurd e (by decide)
  have hvac21 : ∀ (k' : Kitten), k'.status = k.status → k'.status = 21 → False :=
    fun k' e hs' => by rw [e, hs] at hs'; exact absurd hs' (by decide)
  obtain ⟨sU, sC⟩ := failingScan_spec k hI 0 INVALID INVALID (fun _ j hj => absurd hj (by omega))
    (fun hf => absurd rfl hf)
  have sX := sf_scan_clash k hI 0 INVALID INVALID (fun hc => absurd rfl hc)
  generalize hsc : k.failingScan 0 INVALID INVALID = sc at sU sC sX
  obtain ⟨clashing, first, unit⟩ := sc
  dsimp only at sU sC sX
  by_cases hu : unit ≠ INVALID
  · -- a failed assumption at the root level: its unit reason is the failing clause
    rw [analyzeFailing_unit k hsc hu]
    intro _
    obtain ⟨u1, u2, u3⟩ := sU hu
    rw [toNat_div_two] at u3
    have hul := h.assumptions _ u1
    have hv := (h.vals.var hev (fun e => by rw [e] at u2; exact absurd u2 (by decide))).2
    have ro := hkt.root _ (by omega) hv u3
    refine ⟨{ hsem with
        fail := fun hs' => (hvac20 _ rfl hs').elim
        core := fun hs' => (hvac21 _ rfl hs').elim }, fun _ => Iff.rfl, fun _ σ hσ => ?_⟩
    have hne : k.reasons[(unit / 2).toNat]! ≠ INVALID := by
      rw [toNat_div_two]; exact sf_ne_invalid h ro.2.1
    have hsat : SatC σ k.klauses (k.reasons[(unit / 2).toNat]!).toNat := hσ hne
    rw [toNat_div_two] at hsat
    obtain ⟨_, _, r3, r4, r5⟩ := ro
    obtain ⟨t, ht, htl⟩ := hsat
    rw [show t = 0 by omega, sf_lit_xor r4 r5 (sf_neg_one h u2)] at htl
    refine ⟨unit, u1, ?_, (litT_xor σ _).mp htl⟩
    show (k.failed.set! unit.toNat true)[unit.toNat]! = true
    exact gs_self _ _ _ (by rw [h.failed_size]; have := h.lits_le; omega)
  have hu' : unit = INVALID := by simpa using hu
  subst hu'
  by_cases hc : clashing ≠ INVALID
  · -- clashing assumptions: an assumption and its negation (a decision) are both failed
    rw [analyzeFailing_clash k hsc hc]
    intro _
    obtain ⟨c1, c2, c3, c4⟩ := sX rfl hc
    rw [toNat_div_two] at c3 c4
    have hcl := h.assumptions _ c1
    have hv := (h.vals.var hev (fun e => by rw [e] at c2; exact absurd c2 (by decide))).2
    obtain ⟨i0, hi0, ei0⟩ : ∃ i0, OnTrail k.trail (clashing.toNat / 2) i0 := by
      rcases hkt.assigned _ (by omega) hv with e | ⟨e, _⟩
      · exact e
      · exact absurd e c3
    have e := sf_lit_xor ei0 (hkt.trail_true i0 hi0) (sf_neg_one h c2)
    have hmem := hdec i0 hi0 (by rw [ei0]; exact c3) (by rw [ei0]; exact c4)
    have hxe : clashing ^^^ 1 = k.trail[i0]! := UInt32.toNat_inj.mp (by rw [toNat_xor_one, e])
    have hx1 : (clashing ^^^ 1).toNat < k.failed.size := by
      rw [h.failed_size, toNat_xor_one]; have := xor_one_lt hev hcl; have := h.lits_le; omega
    refine ⟨{ hsem with
        fail := fun hs' => (hvac20 _ rfl hs').elim
        core := fun hs' => (hvac21 _ rfl hs').elim }, fun _ => Iff.rfl, fun _ σ _ => ?_⟩
    by_cases hl : LitT σ clashing.toNat
    · refine ⟨clashing ^^^ 1, by rw [hxe]; exact hmem, ?_, ?_⟩
      · show ((k.failed.set! clashing.toNat true).set! (clashing ^^^ 1).toNat true)[
          (clashing ^^^ 1).toNat]! = true
        exact gs_self _ _ _ (by simp only [Array.size_set!]; exact hx1)
      · rw [toNat_xor_one]; exact fun h' => (litT_xor σ _).mp h' hl
    · refine ⟨clashing, c1, ?_, hl⟩
      show ((k.failed.set! clashing.toNat true).set! (clashing ^^^ 1).toNat true)[clashing.toNat]! =
        true
      rw [gs_ne _ _ (by rw [toNat_xor_one]; exact xor_one_ne _),
        gs_self _ _ _ (by rw [h.failed_size]; have := h.lits_le; omega)]
  have hc' : clashing = INVALID := by simpa using hc
  subst hc'
  -- the first failed assumption, explained by the resolved clauses
  obtain ⟨m1, m2⟩ := sC rfl rfl
  have hf0 : first ≠ INVALID := fun e => by
    have := m1 e k.level.toNat hL
    exact absurd hneg (Int8.not_lt.mpr this)
  obtain ⟨f1, f2, f3, f4⟩ := m2 hf0
  rw [toNat_div_two] at f3 f4
  have hfl := h.assumptions _ f1
  obtain ⟨R, K, F, e, _, hK1, hRK, _, _, hR, hK0, hKn, hKf, hKs⟩ :=
    analyzeFailing_main_sem h hkt hsc hfl f2 f3 f4
  rw [e]
  refine sf_failTail h hs hin hkt hsem R K F hK1 hRK hR (fun j hj => ⟨?_, hKf j hj⟩)
    (fun σ hσ => hKs σ hσ)
  by_cases hj0 : j = 0
  · subst hj0
    have : K[0]! ^^^ 1 = first := UInt32.toNat_inj.mp (by rw [toNat_xor_one, hK0, xor_one_xor])
    rw [this]; exact f1
  · obtain ⟨q, hq, e1, e2, e3⟩ := hKn j (by omega) hj
    have : K[j]! ^^^ 1 = k.trail[q]! := UInt32.toNat_inj.mp (by rw [toNat_xor_one, e1, xor_one_xor])
    rw [this]; exact hdec q hq e2 e3

/-! ### `inconsistent` -/

/-- The semantic facts of the loop of `inconsistent`: the conflict `ref` and the reasons of the
  analyzed variables before the current one are resolved, and the variables of `ref` are
  marked. -/
private def IncSemP (k0 : Kitten) (ref : UInt32) (s : Kitten × Nat) : Prop :=
  ∃ M A R, s.1 = incSt k0 M A R ∧ ref ∈ R ∧ (∀ i, i < s.2 → k0.reasons[A[i]!.toNat]! ∈ R) ∧
    (∀ t, t < csize k0.klauses ref.toNat → M[clit k0.klauses ref.toNat t / 2]! = true) ∧
    s.2 ≤ A.size

private theorem incSemP_step (k0 : Kitten) (ref : UInt32) (s : Kitten × Nat)
    (hc : incCont s = true) (h : IncSemP k0 ref s) : IncSemP k0 ref (incBody s hc) := by
  obtain ⟨M, A, R, e, hr, hR, hM, hn⟩ := h
  obtain ⟨k1, n⟩ := s
  dsimp only at e hR hn
  subst e
  simp only [incCont, bne_iff_ne, ne_eq] at hc
  have hlt : n < A.size := by
    have : n ≠ A.size := hc
    omega
  unfold incBody
  dsimp only
  have hr' : (incSt k0 M A R).reasons = k0.reasons := rfl
  have ha : (incSt k0 M A R).analyzed = A := rfl
  rw [hr', ha]
  have e1 : (incSt k0 M A R).incMark k0.reasons[A[n]!.toNat]! =
      incMark.incMarkLoop (incSt k0 M A (R.push k0.reasons[A[n]!.toNat]!))
        (k0.reasons[A[n]!.toNat]!).toNat 0 (k0.ksize (k0.reasons[A[n]!.toNat]!).toNat).toNat := rfl
  rw [e1]
  have step : ∀ (M' : Array Bool) (A' : Array UInt32) (i : Nat),
      i < (k0.ksize (k0.reasons[A[n]!.toNat]!).toNat).toNat →
      ((∀ v : Nat, M[v]! = true → M'[v]! = true) ∧ A.size ≤ A'.size ∧
        ∀ j, j < A.size → A'[j]! = A[j]!) →
      (M'[(k0.klit (k0.reasons[A[n]!.toNat]!).toNat i / 2).toNat]! = true →
        (∀ v : Nat, M[v]! = true → M'[v]! = true) ∧ A.size ≤ A'.size ∧
          ∀ j, j < A.size → A'[j]! = A[j]!) ∧
      (M'[(k0.klit (k0.reasons[A[n]!.toNat]!).toNat i / 2).toNat]! = false →
        (∀ v : Nat, M[v]! = true →
          (M'.set! (k0.klit (k0.reasons[A[n]!.toNat]!).toNat i / 2).toNat true)[v]! = true) ∧
        A.size ≤
          (A'.push (UInt32.ofNat (k0.klit (k0.reasons[A[n]!.toNat]!).toNat i / 2).toNat)).size ∧
        ∀ j, j < A.size →
          (A'.push (UInt32.ofNat (k0.klit (k0.reasons[A[n]!.toNat]!).toNat i / 2).toNat))[j]! =
            A[j]!) := by
    intro M' A' i _ ⟨p1, p2, p3⟩
    refine ⟨fun _ => ⟨p1, p2, p3⟩, fun _ => ⟨fun v hv => ?_, by simp; omega, fun j hj => ?_⟩⟩
    · rw [gs]; split
      · rfl
      · exact p1 v hv
    · rw [gpush_lt _ _ (by omega)]; exact p3 j hj
  obtain ⟨M', A', e', p1, p2, p3⟩ := incMarkLoop_inv k0 (R.push k0.reasons[A[n]!.toNat]!)
    (k0.reasons[A[n]!.toNat]!).toNat (k0.ksize (k0.reasons[A[n]!.toNat]!).toNat).toNat
    (fun M' A' _ => (∀ v : Nat, M[v]! = true → M'[v]! = true) ∧ A.size ≤ A'.size ∧
      ∀ j, j < A.size → A'[j]! = A[j]!) step M A 0 (Nat.zero_le _)
    ⟨fun _ hv => hv, Nat.le_refl _, fun _ _ => rfl⟩
  rw [e']
  refine ⟨M', A', R.push k0.reasons[A[n]!.toNat]!, rfl, Array.mem_push_of_mem _ hr,
    fun i hi => ?_, fun t ht => p1 _ (hM t ht), by dsimp only; omega⟩
  dsimp only at hi
  by_cases e : i = n
  · subst e
    rw [p3 i hlt]
    exact Array.mem_push.mpr (Or.inr rfl)
  · rw [p3 i (by omega)]
    exact Array.mem_push_of_mem _ (hR i (by omega))

/-- `inconsistent` (kitten.c) on a root-level conflict `ref` of a search state at the root level
  without an inconsistent clause: if `outOfResources` stays unset, the semantic invariant holds,
  the original clauses are the same, and the kitten is inconsistent. -/
theorem analyzeInconsistent_sem {k : Kitten} (h : KS k) (hs : k.status = 0)
    (hfail : k.failing = INVALID) (hin : k.inconsistent = INVALID) {ref : UInt32}
    (href : IsClK k ref.toNat) (hkt : KT k) (h0 : k.level = 0) (hc : RootConf k ref.toNat)
    (hsem : KSemU k) (hacc : Acc (WhileR incCont incBody) (k.incMark ref, 0)) :
    (k.analyzeInconsistent ref hacc).outOfResources = false →
      KSemU (k.analyzeInconsistent ref hacc) ∧ OrigEq k (k.analyzeInconsistent ref hacc) ∧
      (k.analyzeInconsistent ref hacc).inconsistent ≠ INVALID := by
  -- the failing clause is not needed
  have _ := hfail
  have hev : k.lits % 2 = 0 := by rw [h.lits_eq]; omega
  have hlp := h.lits_le_pow
  have hrne := sf_ne_invalid h href
  unfold Kitten.analyzeInconsistent
  split
  · -- without antecedents: the conflict is the inconsistent clause
    rename_i hant
    intro _
    refine ⟨{ hsem with
        inc := fun _ σ hσ => ?_
        incAnt := fun ha' => by
          simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hant
          rw [hant] at ha'
          exact absurd ha' (by decide)
        empty := fun _ _ _ => hrne
        fail := fun hs' => by
          have e : k.status = 20 ∨ k.status = 21 := hs'
          rw [hs] at e
          rcases e with e | e <;> exact absurd e (by decide)
        core := fun hs' => by
          have e : k.status = 21 := hs'
          rw [hs] at e
          exact absurd e (by decide) }, fun _ => Iff.rfl, hrne⟩
    obtain ⟨t, ht, hl⟩ := hσ _ href
    have hx := hc.2 t ht
    exact sf_root_sat h hkt h0 hx (hσ _ (sf_root_lit h hkt h0 hx).1.2.1) hl
  · -- with antecedents: a learned empty clause with the resolved clauses as antecedents
    rename_i hant
    have hant' : k.antecedents = true := by simpa using hant
    have hm : True → k.lits / 2 ≤ k.marks.size := fun _ => by
      rw [h.marks_size]; have := h.lits_le; omega
    -- the variables of the conflict are root-level variables
    have hxr : ∀ t, t < (k.ksize ref.toNat).toNat →
        RootVar k (k.klit ref.toNat t / 2).toNat ∧
          (k.klit ref.toNat t / 2).toNat < k.marks.size := by
      intro t ht
      have hx := hc.2 t ht
      have hl := h.arena.lit_lt _ href t ht
      rw [klit_var]
      refine ⟨⟨by omega, (sf_root_lit h hkt h0 hx).1⟩, ?_⟩
      rw [h.marks_size]; have := h.lits_le; omega
    have e0 : k.incMark ref = incMark.incMarkLoop (incSt k k.marks k.analyzed (k.resolved.push ref))
        ref.toNat 0 (k.ksize ref.toNat).toNat := rfl
    have hI0 : MarkI k True k.marks k.analyzed := by
      refine ⟨rfl, fun v hv => by rw [h.marks v] at hv; exact absurd hv (by decide), fun _ => ?_⟩
      rw [h.analyzed]
      exact ⟨fun i hi => by simp at hi, fun i j hi => by simp at hi⟩
    have step : ∀ (M : Array Bool) (A : Array UInt32) (i : Nat), i < (k.ksize ref.toNat).toNat →
        (MarkI k True M A ∧ ∀ t, t < i → M[(k.klit ref.toNat t / 2).toNat]! = true) →
        (M[(k.klit ref.toNat i / 2).toNat]! = true →
          MarkI k True M A ∧ ∀ t, t < i + 1 → M[(k.klit ref.toNat t / 2).toNat]! = true) ∧
        (M[(k.klit ref.toNat i / 2).toNat]! = false →
          MarkI k True (M.set! (k.klit ref.toNat i / 2).toNat true)
            (A.push (UInt32.ofNat (k.klit ref.toNat i / 2).toNat)) ∧
          ∀ t, t < i + 1 →
            (M.set! (k.klit ref.toNat i / 2).toNat true)[(k.klit ref.toNat t / 2).toNat]! =
              true) := by
      intro M A i hi ⟨hI, hM⟩
      refine ⟨fun hm' => ⟨hI, fun t ht => ?_⟩, fun hm' =>
        ⟨hI.mark hm (UInt32.toNat_lt _) hm' (fun _ => (hxr i hi).1), fun t ht => ?_⟩⟩
      · by_cases e : t = i
        · subst e; exact hm'
        · exact hM t (by omega)
      · by_cases e : t = i
        · subst e
          exact gs_self _ _ _ (by rw [hI.1]; exact (hxr t hi).2)
        · rw [gs]; split
          · rfl
          · exact hM t (by omega)
    obtain ⟨M0, A0, e0', hI0', hM0⟩ := incMarkLoop_inv k (k.resolved.push ref) ref.toNat
      (k.ksize ref.toNat).toNat
      (fun M A i => MarkI k True M A ∧ ∀ t, t < i → M[(k.klit ref.toNat t / 2).toNat]! = true)
      step k.marks k.analyzed 0 (Nat.zero_le _) ⟨hI0, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
    have hinv0 : IncInv k True (k.incMark ref, 0) := by
      refine ⟨M0, A0, k.resolved.push ref, e0.trans e0', hI0', Nat.zero_le _,
        by rw [h.resolved]; rfl, fun _ y hy => ?_⟩
      rw [h.resolved] at hy
      have : y = ref := by simpa using hy
      subst this; exact href
    have hsem0 : IncSemP k ref (k.incMark ref, 0) :=
      ⟨M0, A0, k.resolved.push ref, e0.trans e0', Array.mem_push.mpr (Or.inr rfl),
        fun i hi => absurd hi (Nat.not_lt_zero _),
        fun t ht => by have := hM0 t ht; rw [klit_var] at this; exact this, Nat.zero_le _⟩
    have hloop := kwhile_inv incCont incBody (fun s => IncInv k True s ∧ IncSemP k ref s)
      (fun s hc hI => ⟨IncInv.step k True hm s hc hI.1, incSemP_step k ref s hc hI.2⟩) _ hacc
      ⟨hinv0, hsem0⟩
    generalize kwhile incCont incBody (k.incMark ref, 0) hacc = s at hloop
    obtain ⟨k1, n⟩ := s
    obtain ⟨⟨⟨M, A, R, e1, hI, _, _, hRc⟩, ⟨M2, A2, R2, e2, hr2, hR2, hM2, _⟩⟩, hc'⟩ := hloop
    dsimp only at e1 e2 hc' hR2 ⊢
    subst e1
    have eM : M2 = M := (congrArg Kitten.marks e2).symm
    have eA : A2 = A := (congrArg Kitten.analyzed e2).symm
    have eR : R2 = R := (congrArg Kitten.resolved e2).symm
    subst eM eA eR
    have hnA : n = A2.size := by
      have hc'' : (n != A2.size) = false := hc'
      simpa using hc''
    subst hnA
    -- the resolved clauses have no model
    have hRc' := hRc trivial
    have hU : ∀ σ, (∀ y ∈ R2, SatC σ k.klauses y.toNat) → False := by
      intro σ hσ
      obtain ⟨t, ht, hl⟩ := hσ ref hr2
      have hx := hc.2 t ht
      obtain ⟨i, hi, ei⟩ := hI.2.1 _ (hM2 t ht)
      have := hσ _ (hR2 i hi)
      rw [ei] at this
      exact sf_root_sat h hkt h0 hx this hl
    -- the marks are cleared at the end
    have hclear : ∀ (k2 : Kitten), k2.marks = M2 → k2.analyzed = A2 →
        ∃ M', k2.unmarkAnalyzed 0 = { k2 with marks := M' } ∧ M'.size = M2.size ∧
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
    by_cases hlt : (incSt k M2 A2 R2).klauses.size < MAX_REF
    · -- learning succeeds
      have hlt' : k.klauses.size < MAX_REF := hlt
      obtain ⟨q1, q2⟩ := hI.2.2 trivial
      have hAs : A2.size ≤ k.lits / 2 := nodup_size_le A2 _ (fun i hi => (q1 i hi).1.1) q2
      have hRs : lAux k.antecedents R2 < 2 ^ 32 := by unfold lAux; split <;> omega
      have hkl : (incSt k M2 A2 R2).klause = #[] := h.klause
      have e2' := newLearnedKlause_snd' (incSt k M2 A2 R2) hlt (by rw [hkl]; simp)
      have e2f := newLearnedKlause_fst (incSt k M2 A2 R2) hlt
      generalize (incSt k M2 A2 R2).newLearnedKlause = r at e2' e2f ⊢
      obtain ⟨ref', k2⟩ := r
      dsimp only at e2' e2f ⊢
      subst e2f
      have hk2 : k2 = { k with
          marks := M2, analyzed := A2, resolved := R2
          kissat := { k.kissat with kitten_ticks := k.kissat.kitten_ticks + 1 }
          klauses := lArena k.antecedents k.klauses #[] R2
          inconsistent := if k.inconsistent = INVALID then UInt32.ofNat k.klauses.size
            else k.inconsistent
          watches := k.watches
          learned := true } := by
        rw [e2']
        simp only [incSt, h.klause, List.size_toArray, List.length_nil, true_and, Nat.zero_ne_one,
          ↓reduceIte, cW, true_or]
      subst hk2
      generalize hk3 : ({ ({ k with
          marks := M2, analyzed := A2, resolved := R2
          kissat := { k.kissat with kitten_ticks := k.kissat.kitten_ticks + 1 }
          klauses := lArena k.antecedents k.klauses #[] R2
          inconsistent := if k.inconsistent = INVALID then UInt32.ofNat k.klauses.size
            else k.inconsistent
          watches := k.watches
          learned := true } : Kitten) with
            inconsistent := UInt32.ofNat (incSt k M2 A2 R2).klauses.size } : Kitten) = k3
      obtain ⟨M', e3, s3, f3⟩ := hclear k3 (by rw [← hk3]) (by rw [← hk3])
      rw [e3]
      have hMe : M' = k.marks := marks_eq_of_false (by rw [s3, hI.1]) h.marks f3
      subst hMe
      have hshape : ({ { k3 with marks := k.marks } with analyzed := #[], resolved := #[] } :
          Kitten) =
          { k with
            klauses := lArena k.antecedents k.klauses #[] R2
            inconsistent := UInt32.ofNat k.klauses.size
            learned := true
            kissat := { k.kissat with kitten_ticks := k.kissat.kitten_ticks + 1 }
            outOfResources := k.outOfResources } := by
        rw [← hk3]
        conv => rhs; rw [← eta_temps k h.analyzed h.resolved]
        rfl
      rw [hshape]
      intro _
      have hsz : (UInt32.ofNat k.klauses.size).toNat = k.klauses.size :=
        toNat_ofNat_lt (by unfold MAX_REF at hlt'; omega)
      have hne : UInt32.ofNat k.klauses.size ≠ INVALID := fun e => by
        have := congrArg UInt32.toNat e
        rw [hsz, toNat_INVALID] at this
        unfold MAX_REF at hlt'
        omega
      refine and_assoc.mp ⟨sf_learn h hsem hkt.ant hs hin #[] R2 (by simp) hRs rfl rfl rfl rfl rfl
        (fun _ hu => hu) rfl rfl rfl
        (fun y hy => ⟨hRc' y hy, fun hz => hsem.empty _ (hRc' y hy) hz hin⟩)
        (fun σ hσ => (hU σ hσ).elim) (fun _ => ⟨hsz, rfl⟩) (fun _ => hne), by rw [← hk3]; exact hne⟩
    · -- the arena is full
      have hge : MAX_REF ≤ (incSt k M2 A2 R2).klauses.size := by omega
      rw [newLearnedKlause_full _ hge]
      dsimp only
      generalize hk3 : ({ ({ incSt k M2 A2 R2 with outOfResources := true } : Kitten) with
        inconsistent := INVALID } : Kitten) = k3
      obtain ⟨M', e3, _, _⟩ := hclear k3 (by rw [← hk3]; rfl) (by rw [← hk3]; rfl)
      rw [e3]
      intro hf
      rw [← hk3] at hf
      cases hf

/-! ### The exhaustion flag of `failing` -/

private theorem sf_lits_flag (c n : Nat) :
    ∀ (i : Nat) (k : Kitten) (op : UInt32) (W : Array UInt32),
      (k.failingLits c i n op W).1.outOfResources = k.outOfResources := by
  intro i
  induction hn : n - i generalizing i with
  | zero =>
    intro k op W
    rw [failingLits, ite_eq_right (by omega)]
  | succ d ih =>
    intro k op W
    rw [failingLits, ite_eq_left (by omega)]
    dsimp only
    split
    · exact ih (i + 1) (by omega) k op W
    · split
      · exact ih (i + 1) (by omega) _ _ _
      · exact ih (i + 1) (by omega) _ _ _

private theorem sf_loop_flag : ∀ (p : Nat) (k : Kitten) (op : UInt32) (W : Array UInt32),
    (k.failingLoop p op W).1.outOfResources = k.outOfResources := by
  intro p
  induction p using Nat.strongRecOn with
  | _ p ih =>
  intro k op W
  rw [failingLoop]
  by_cases hop : (op == 0) = true
  · rw [ite_eq_left hop]
  rw [ite_eq_right hop]
  by_cases hp : p = 0
  · rw [dite_eq_left hp]
  rw [dite_eq_right hp]
  dsimp only
  have hlt := findMarked_lt k p hp
  split
  · exact ih _ hlt _ _ _
  · rw [ih _ hlt]
    exact sf_lits_flag _ _ 0 _ _ _

private theorem sf_work_flag (W : Array UInt32) : ∀ (i : Nat) (k : Kitten),
    (k.failingWork W i).outOfResources = k.outOfResources := by
  intro i
  induction hn : W.size - i generalizing i with
  | zero =>
    intro k
    rw [failingWork, ite_eq_right (by omega)]
  | succ d ih =>
    intro k
    rw [failingWork, ite_eq_left (by omega)]
    dsimp only
    split
    · exact ih (i + 1) (by omega) _
    · exact ih (i + 1) (by omega) _

private theorem sf_unmark_flag (k : Kitten) (i : Nat) :
    (k.unmarkAnalyzed i).outOfResources = k.outOfResources := by
  obtain ⟨M', e, _, _⟩ := unmarkAnalyzed_spec k i
  rw [e]

private theorem sf_learned_flag (k : Kitten) :
    k.newLearnedKlause.2.outOfResources = false → k.outOfResources = false := by
  rw [newLearnedKlause_eq]
  split
  · intro hf; cases hf
  · intro hf
    exact (congrArg Kitten.outOfResources (connectNewKlause_eta (lState k) _)).symm.trans hf

private theorem sf_tail_flag (k2 : Kitten) :
    (failTail k2).outOfResources = false → k2.outOfResources = false := by
  unfold failTail
  dsimp only
  split
  · exact id
  · exact sf_learned_flag k2

/-- `failing` (kitten.c) does not clear `outOfResources`. -/
theorem analyzeFailing_flag (k : Kitten) :
    k.analyzeFailing.outOfResources = false → k.outOfResources = false := by
  intro hf
  rcases hsc : k.failingScan 0 INVALID INVALID with ⟨c, f, u⟩
  by_cases hu : u ≠ INVALID
  · rw [analyzeFailing_unit k hsc hu] at hf; exact hf
  have hu' : u = INVALID := by simpa using hu
  subst hu'
  by_cases hc : c ≠ INVALID
  · rw [analyzeFailing_clash k hsc hc] at hf; exact hf
  have hc' : c = INVALID := by simpa using hc
  subst hc'
  rw [analyzeFailing_main k hsc] at hf
  dsimp only at hf
  have h1 := sf_tail_flag _ hf
  dsimp only at h1
  rw [sf_unmark_flag, sf_work_flag, sf_loop_flag] at h1
  exact h1

end Kitten
end LeanKissat
