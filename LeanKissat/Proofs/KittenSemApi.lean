import LeanKissat.Proofs.KittenSem
import LeanKissat.Proofs.KittenReset
import LeanKissat.Proofs.KittenClause
import LeanKissat.Proofs.KittenMisc
import LeanKissat.Proofs.KittenFlip

/-!
# Kitten proofs: the semantics of the API functions

The external literals of the API are translated to internal literals by `import_literal`;
`intOf k E` is the assignment of the internal variables induced by an assignment `E` of the
external variables. This file shows that

* the translations (`internalLit?`, `exportLiteral`) preserve the truth of literals;
* `kitten_fixed` only reports literals that follow from the original clauses;
* the API functions other than solving and the cores keep the semantic invariant `KSem`, and
  how they change the original clauses (in terms of external assignments).
-/

namespace LeanKissat
namespace Kitten

/-! ### External assignments -/

/-- The assignment of the internal variables induced by the assignment `E` of the external
  variables: internal variable `v` is the external variable `exports[v]`. -/
def intOf (k : Kitten) (E : Nat → Bool) : Nat → Bool := fun v => E k.exports[v]!.toNat

/-- The internal literal `x` is the external literal `e` in `k`: the variable of `x` is exported
  as the variable of `e`, with the same sign. -/
def ImpLit (k : Kitten) (x e : Nat) : Prop :=
  x / 2 < k.exports.size ∧ k.exports[x / 2]!.toNat = e / 2 ∧ x % 2 = e % 2

theorem ImpLit.litT {k : Kitten} {x e : Nat} (h : ImpLit k x e) (E : Nat → Bool) :
    LitT (intOf k E) x ↔ LitT E e := by
  obtain ⟨_, h2, h3⟩ := h
  unfold LitT intOf
  rw [h2, h3]

/-- `ImpLit` only reads the exports of the variable. -/
theorem ImpLit.mono {k k' : Kitten} {x e : Nat} (h : ImpLit k x e)
    (hp : ∀ v, v < k.exports.size → k'.exports[v]! = k.exports[v]!)
    (hs : k.exports.size ≤ k'.exports.size) : ImpLit k' x e := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by omega, by rw [hp _ h1]; exact h2, h3⟩

/-- An internal assignment `M` as an external assignment: external variable `e` is the internal
  variable it is imported as (and arbitrary if it is not imported). -/
def extOf (k : Kitten) (M : Nat → Bool) : Nat → Bool := fun e => M (k.imports[e]!.toNat - 1)

/-- Every assignment of the imported internal variables is induced by an external assignment. -/
theorem intOf_extOf {k : Kitten} (h : KS k) (M : Nat → Bool) {v : Nat} (hv : v < k.exports.size) :
    intOf k (extOf k M) v = M v := by
  unfold intOf extOf
  rw [(h.imports.exp v hv).2]
  rfl

/-- The internal literals of the kitten are the variables `v < lits / 2`; assignments that agree
  there satisfy the same clauses. -/
theorem satC_congr {k : Kitten} (h : KS k) {M M' : Nat → Bool} (hM : ∀ v, v < k.lits / 2 → M' v = M v)
    {c : Nat} (hc : IsClK k c) : SatC M' k.klauses c ↔ SatC M k.klauses c := by
  have hev : k.lits % 2 = 0 := by rw [h.lits_eq]; omega
  constructor
  · rintro ⟨i, hi, hx⟩
    have := h.arena.lit_lt c hc i hi
    exact ⟨i, hi, (litT_congr (hM _ (by omega))).mp hx⟩
  · rintro ⟨i, hi, hx⟩
    have := h.arena.lit_lt c hc i hi
    exact ⟨i, hi, (litT_congr (hM _ (by omega))).mpr hx⟩

theorem satOrig_congr {k : Kitten} (h : KS k) {M M' : Nat → Bool}
    (hM : ∀ v, v < k.lits / 2 → M' v = M v) :
    SatOrig M' k.antecedents k.klauses ↔ SatOrig M k.antecedents k.klauses :=
  ⟨fun hs c hc hl => (satC_congr h hM hc).mp (hs c hc hl),
    fun hs c hc hl => (satC_congr h hM hc).mpr (hs c hc hl)⟩

theorem satAll_congr {k : Kitten} (h : KS k) {M M' : Nat → Bool}
    (hM : ∀ v, v < k.lits / 2 → M' v = M v) :
    SatAll M' k.antecedents k.klauses ↔ SatAll M k.antecedents k.klauses :=
  ⟨fun hs c hc => (satC_congr h hM hc).mp (hs c hc),
    fun hs c hc => (satC_congr h hM hc).mpr (hs c hc)⟩

/-- The internal assignment of an external one, translated back: the same original clauses are
  satisfied. -/
theorem satOrig_intOf_extOf {k : Kitten} (h : KS k) (M : Nat → Bool) :
    SatOrig (intOf k (extOf k M)) k.antecedents k.klauses ↔ SatOrig M k.antecedents k.klauses :=
  satOrig_congr h fun v hv => intOf_extOf h M (by have := h.lits_eq; omega)

/-! ### Translating literals -/

theorem internalLit?_eq {k : Kitten} {elit ilit : UInt32} (he : k.internalLit? elit = some ilit) :
    (elit / 2).toNat < k.evars ∧ k.imports[(elit / 2).toNat]! ≠ 0 ∧
      ilit = 2 * (k.imports[(elit / 2).toNat]! - 1) + (elit &&& 1) := by
  unfold Kitten.internalLit? at he
  dsimp only at he
  by_cases h1 : (elit / 2).toNat ≥ k.evars
  · rw [ite_eq_left h1] at he; exact absurd he (by simp)
  rw [ite_eq_right h1] at he
  by_cases h2 : (k.imports[(elit / 2).toNat]! == 0) = true
  · rw [ite_eq_left h2] at he; exact absurd he (by simp)
  rw [ite_eq_right h2] at he
  exact ⟨by omega, by simpa using h2, (Option.some.inj he).symm⟩

/-- An imported external literal is an internal literal of the kitten, and the translation keeps
  its truth under every external assignment. -/
theorem internalLit?_spec {k : Kitten} (h : KS k) {elit ilit : UInt32}
    (he : k.internalLit? elit = some ilit) :
    ilit.toNat < k.lits ∧ ImpLit k ilit.toNat elit.toNat ∧
      ∀ E : Nat → Bool, LitT (intOf k E) ilit.toNat ↔ LitT E elit.toNat := by
  obtain ⟨h1, hne, e⟩ := internalLit?_eq he
  obtain ⟨a1, a2⟩ := h.imports.imp _ h1 hne
  have hex := h.imports.exports_le
  have hev := h.imports.evars_lt
  generalize k.imports[(elit / 2).toNat]! = I at hne a1 a2 e
  have hI0 : I.toNat ≠ 0 := fun e => hne (UInt32.toNat_inj.mp (by rw [e]; rfl))
  have hI : (I - 1).toNat = I.toNat - 1 := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]; simp
  have h2m : (2 * (I - 1)).toNat = 2 * (I.toNat - 1) := by
    rw [toNat_two_mul (by omega), hI]
  have hil : ilit.toNat = 2 * (I.toNat - 1) + elit.toNat % 2 := by
    rw [e, UInt32.toNat_add, h2m, toNat_and_one]
    have : elit.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  have himp : ImpLit k ilit.toNat elit.toNat := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hil]; omega
    · rw [hil, show (2 * (I.toNat - 1) + elit.toNat % 2) / 2 = I.toNat - 1 by omega, a2,
        toNat_div_two]
    · rw [hil]; omega
  refine ⟨?_, himp, himp.litT⟩
  rw [hil, h.lits_eq]
  omega

/-- `export_literal` keeps the truth of an internal literal under every external assignment. -/
theorem exportLiteral_spec {k : Kitten} (h : KS k) {ilit : UInt32} (hl : ilit.toNat < k.lits) :
    ImpLit k ilit.toNat (k.exportLiteral ilit).toNat ∧
      ∀ E : Nat → Bool, LitT (intOf k E) ilit.toNat ↔ LitT E (k.exportLiteral ilit).toNat := by
  have hv : ilit.toNat / 2 < k.exports.size := by have := h.lits_eq; omega
  have hd : (ilit / 2).toNat = ilit.toNat / 2 := toNat_div_two ilit
  have hx := (h.imports.exp _ hv).1
  have hev := h.imports.evars_lt
  have he : (k.exportLiteral ilit).toNat = 2 * k.exports[ilit.toNat / 2]!.toNat + ilit.toNat % 2 := by
    unfold exportLiteral
    dsimp only
    rw [hd, UInt32.toNat_add, toNat_two_mul (by omega), toNat_and_one]
    have : ilit.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  have himp : ImpLit k ilit.toNat (k.exportLiteral ilit).toNat :=
    ⟨hv, by rw [he]; omega, by rw [he]; omega⟩
  exact ⟨himp, himp.litT⟩

/-- `kitten_value` through the translation: 0 for literals that are not imported. -/
theorem kittenValue_none {k : Kitten} {elit : UInt32} (hs : k.status = 10)
    (he : k.internalLit? elit = none) : k.kittenValue elit hs = 0 := by
  unfold kittenValue; rw [he]

theorem kittenValue_some {k : Kitten} {elit ilit : UInt32} (hs : k.status = 10)
    (he : k.internalLit? elit = some ilit) : k.kittenValue elit hs = k.values[ilit.toNat]! := by
  unfold kittenValue; rw [he]

/-- `kitten_failed` through the translation: false for literals that are not imported. -/
theorem kittenFailed_none {k : Kitten} {elit : UInt32} (hs : k.status = 20)
    (he : k.internalLit? elit = none) : k.kittenFailed elit hs = false := by
  unfold kittenFailed; rw [he]

theorem kittenFailed_some {k : Kitten} {elit ilit : UInt32} (hs : k.status = 20)
    (he : k.internalLit? elit = some ilit) : k.kittenFailed elit hs = k.failed[ilit.toNat]! := by
  unfold kittenFailed; rw [he]

/-- `kitten_fixed` through the translation: a non-zero result is the value of the imported
  literal, assigned at the root level. -/
theorem kittenFixed_ne {k : Kitten} {elit : UInt32} (hne : k.kittenFixed elit ≠ 0) :
    ∃ ilit, k.internalLit? elit = some ilit ∧ k.kittenFixed elit = k.values[ilit.toNat]! ∧
      k.levels[ilit.toNat / 2]! = 0 := by
  unfold kittenFixed at hne ⊢
  split at hne
  · exact absurd rfl hne
  · rename_i ilit he
    refine ⟨ilit, he, ?_⟩
    dsimp only at hne ⊢
    by_cases h0 : (k.values[ilit.toNat]! == 0) = true
    · rw [ite_eq_left h0] at hne; exact absurd rfl hne
    rw [ite_eq_right h0] at hne ⊢
    by_cases h1 : (k.levels[(ilit / 2).toNat]! != 0) = true
    · rw [ite_eq_left h1] at hne; exact absurd rfl hne
    rw [ite_eq_right h1]
    refine ⟨rfl, ?_⟩
    rw [← toNat_div_two]; simpa using h1

/-! ### `kitten_fixed` -/

/-- A literal true at the root level holds in every assignment that satisfies the original
  clauses. -/
theorem KSemU.rootLit {k : Kitten} (h : KS k) (hsem : KSemU k) {x : Nat} (hx : x < k.lits)
    (hv : k.values[x]! = 1) (hl : k.levels[x / 2]! = 0) {M : Nat → Bool}
    (hM : SatOrig M k.antecedents k.klauses) : LitT M x := by
  have hev : k.lits % 2 = 0 := by rw [h.lits_eq]; omega
  have hv2 : k.values[2 * (x / 2)]! ≠ 0 := by
    rcases Nat.mod_two_eq_zero_or_one x with e | e
    · rw [show 2 * (x / 2) = x by omega, hv]; decide
    · have e1 : x ^^^ 1 = 2 * (x / 2) := by rw [xor_one]; split <;> omega
      rw [← e1, h.vals.neg, hv]; decide
  have hr := hsem.root (x / 2) (by omega) hv2 hl
  have ht := hr.litT (hsem.sound M hM)
  obtain ⟨_, _, _, r4, r5⟩ := hr
  rcases same_var r4 with e | e
  · rw [e] at ht; exact ht
  · rw [e, h.vals.neg, hv] at r5; exact absurd r5 (by decide)

/-- Theorem 3 (`kitten_fixed`, value 1): the literal follows from the original clauses, for
  every external assignment. -/
theorem kittenFixed_pos {k : Kitten} (h : KInv k) (hsem : KSem k) (hf : k.outOfResources = false)
    {elit : UInt32} (h1 : k.kittenFixed elit = 1) (E : Nat → Bool)
    (hE : SatOrig (intOf k E) k.antecedents k.klauses) : LitT E elit.toNat := by
  obtain ⟨ilit, he, e1, e2⟩ := kittenFixed_ne (by rw [h1]; decide)
  obtain ⟨hl, _, ht⟩ := internalLit?_spec h.1 he
  exact (ht E).mp (KSemU.rootLit h.1 (hsem hf) hl (by rw [← e1, h1]) e2 hE)

/-- Theorem 3 (`kitten_fixed`, value -1): the negation of the literal follows from the original
  clauses, for every external assignment. -/
theorem kittenFixed_neg {k : Kitten} (h : KInv k) (hsem : KSem k) (hf : k.outOfResources = false)
    {elit : UInt32} (h1 : k.kittenFixed elit = -1) (E : Nat → Bool)
    (hE : SatOrig (intOf k E) k.antecedents k.klauses) : ¬ LitT E elit.toNat := by
  obtain ⟨ilit, he, e1, e2⟩ := kittenFixed_ne (by rw [h1]; decide)
  obtain ⟨hl, _, ht⟩ := internalLit?_spec h.1 he
  have hev : k.lits % 2 = 0 := by rw [h.1.lits_eq]; omega
  have hx := KSemU.rootLit h.1 (hsem hf) (x := ilit.toNat ^^^ 1) (xor_one_lt hev hl)
    (by rw [h.1.vals.neg, ← e1, h1]; decide) (by rw [xor_one_div]; exact e2) hE
  rw [litT_xor] at hx
  exact fun hE' => hx ((ht E).mpr hE')

/-! ### Frames -/

/-- The fields that the semantic invariant and the original clauses read, and the exports. -/
def semView0 (k : Kitten) :=
  (k.klauses, k.antecedents, k.lits, k.values, k.levels, k.reasons, k.inconsistent,
    k.endOriginalRef, k.status, k.failing, k.failed, k.assumptions, k.exports, k.units)

/-- `semView0` and the exhaustion flag. -/
def semView (k : Kitten) := (semView0 k, k.outOfResources)

/-- The semantic invariant only reads its fields: the arena (with its core flags), the members of
  `units` (through the root-level variables), the inconsistent and failing clauses, the failed
  literals, the assumptions and the status; here the root-level variables of the new state are
  given. -/
theorem KSemU.frameR {k k' : Kitten} (h : KSemU k) (e1 : k'.klauses = k.klauses)
    (e2 : k'.antecedents = k.antecedents)
    (hroot : ∀ v, v < k'.lits / 2 → k'.values[2 * v]! ≠ 0 → k'.levels[v]! = 0 → RootOK k' v)
    (e8 : k'.inconsistent = k.inconsistent)
    (e9 : k'.endOriginalRef = k.endOriginalRef) (e10 : k'.status = k.status)
    (e11 : k'.failing = k.failing) (e12 : k'.failed = k.failed)
    (e13 : k'.assumptions = k.assumptions) : KSemU k' := by
  have hic : ∀ c, k'.isCore c = k.isCore c := fun c => by unfold isCore kflags; rw [e1]
  have hcl : ∀ c, IsClK k' c ↔ IsClK k c := fun c => by unfold IsClK; rw [e1, e2]
  have hcs : k'.coreStart = k.coreStart := by unfold coreStart; rw [e8, e11]
  refine ⟨?_, ?_, ?_, hroot, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, e2]; exact h.sound
  · rw [e1, e2]; exact h.antSound
  · rw [e1, e2]; exact h.antNE
  · intro hne M
    rw [e8] at hne; rw [e1, e2]; exact h.inc hne M
  · intro ha hne
    rw [e2] at ha; rw [e8] at hne ⊢; rw [e1]; exact h.incAnt ha hne
  · intro c hc hs
    rw [e1] at hs; rw [e8]; exact h.empty c ((hcl c).mp hc) hs
  · intro c hc hl
    rw [e1] at hl; rw [e9]; exact h.origLt c ((hcl c).mp hc) hl
  · intro hs c hc
    rw [e10] at hs; rw [hic]; exact h.noCore hs c ((hcl c).mp hc)
  · intro hs hi M hM
    rw [e10] at hs; rw [e8] at hi; rw [e13, e12]
    refine h.fail hs hi M fun hne => ?_
    rw [← e11] at hne
    have := hM hne
    rw [e11, e1] at this
    exact this
  · intro hs
    rw [e10] at hs
    have hc := h.core hs
    refine ⟨by rw [e2]; exact hc.ant, fun hne => ?_, fun c hc1 hc2 hc3 j hj => ?_,
      fun c hc1 hc2 hc3 => ?_⟩
    · rw [hcs] at hne ⊢; rw [hic]; exact hc.start hne
    · rw [hic] at hc2 ⊢; rw [e1] at hc3 hj ⊢
      exact hc.closed c ((hcl c).mp hc1) hc2 hc3 j hj
    · rw [hic] at hc2; rw [hcs] at hc3; rw [e1]
      exact hc.ne c ((hcl c).mp hc1) hc2 hc3

/-- The semantic invariant only reads its fields. -/
theorem KSemU.frame {k k' : Kitten} (h : KSemU k) (e1 : k'.klauses = k.klauses)
    (e2 : k'.antecedents = k.antecedents) (e3 : k'.lits = k.lits) (e4 : k'.values = k.values)
    (e5 : k'.levels = k.levels) (e6 : k'.reasons = k.reasons)
    (hu : ∀ u, u ∈ k'.units ↔ u ∈ k.units) (e8 : k'.inconsistent = k.inconsistent)
    (e9 : k'.endOriginalRef = k.endOriginalRef) (e10 : k'.status = k.status)
    (e11 : k'.failing = k.failing) (e12 : k'.failed = k.failed)
    (e13 : k'.assumptions = k.assumptions) : KSemU k' :=
  h.frameR e1 e2 (fun v hv1 hv2 hv3 => by
    rw [e3] at hv1; rw [e4] at hv2; rw [e5] at hv3
    exact (h.root v hv1 hv2 hv3).keeps (by rw [e1]; exact Keeps.refl _ _) e2 e4 e6 hu)
    e8 e9 e10 e11 e12 e13

/-- A state with the same semantic fields has the semantic invariant. -/
theorem KSemU.view {k k' : Kitten} (h : KSemU k) (e : semView0 k' = semView0 k) : KSemU k' := by
  simp only [semView0, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, _, e14⟩ := e
  exact h.frame e1 e2 e3 e4 e5 e6 (fun u => by rw [e14]) e7 e8 e9 e10 e11 e12

theorem KSem.view0 {k k' : Kitten} (h : KSem k) (e : semView0 k' = semView0 k)
    (hf : k'.outOfResources = false → k.outOfResources = false) : KSem k' :=
  fun hf' => (h (hf hf')).view e

theorem KSem.view {k k' : Kitten} (h : KSem k) (e : semView k' = semView k) : KSem k' := by
  simp only [semView, Prod.mk.injEq] at e
  exact h.view0 e.1 fun hf => e.2 ▸ hf

theorem OrigEq.view {k k' : Kitten} (e : semView0 k' = semView0 k) : OrigEq k k' := by
  simp only [semView0, Prod.mk.injEq] at e
  intro M; rw [e.1, e.2.1]

theorem exports_view {k k' : Kitten} (e : semView0 k' = semView0 k) : k'.exports = k.exports := by
  simp only [semView0, Prod.mk.injEq] at e
  exact e.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem semView0_of {k k' : Kitten} (e : semView k' = semView k) : semView0 k' = semView0 k := by
  simp only [semView, Prod.mk.injEq] at e; exact e.1

theorem outOfResources_view {k k' : Kitten} (e : semView k' = semView k) :
    k'.outOfResources = k.outOfResources := by
  simp only [semView, Prod.mk.injEq] at e; exact e.2

/-! ### Ticks limits and phases -/

theorem semView_limit (k : Kitten) (L : UInt64) : semView { k with limitTicks := L } = semView k :=
  rfl

theorem semView_phases (k : Kitten) (P : Array UInt8) : semView { k with phases := P } = semView k :=
  rfl

theorem semView_gen (k : Kitten) (g : UInt64) : semView { k with generator := g } = semView k :=
  rfl

theorem semView_phases_gen (k : Kitten) (P : Array UInt8) (g : UInt64) :
    semView { k with phases := P, generator := g } = semView k := rfl

theorem semView_gw (k : Kitten) (g : UInt64) (W : Array (Array Katch)) :
    semView { k with generator := g, watches := W } = semView k := rfl

theorem kittenNoTicksLimit_view (k : Kitten) : semView k.kittenNoTicksLimit = semView k :=
  semView_limit k _

theorem kittenSetTicksLimit_view (k : Kitten) (d : UInt64) :
    semView (k.kittenSetTicksLimit d) = semView k := semView_limit k _

theorem kittenFlipPhases_view (k : Kitten) : semView k.kittenFlipPhases = semView k :=
  semView_phases k _

theorem randomizeBlocks_view (rest : Nat) : ∀ (n : Nat) (k : Kitten) (random : UInt64) (i : Nat),
    rest - i ≤ n → semView (k.randomizeBlocks random i rest).1 = semView k := by
  intro n
  induction n with
  | zero =>
    intro k random i hn
    rw [randomizeBlocks, ite_eq_right (by omega)]
  | succ n ih =>
    intro k random i hn
    by_cases hi : i < rest
    · rw [randomizeBlocks, ite_eq_left hi]
      exact (ih _ _ _ (by omega)).trans (semView_phases_gen k _ _)
    · rw [randomizeBlocks, ite_eq_right hi]

private theorem sem_kittenRandomizePhases_eq (k : Kitten) : k.kittenRandomizePhases =
    { ({ k with generator := (Generator.nextRandom64 k.generator).2 } : Kitten).randomizeBlocks
        (Generator.nextRandom64 k.generator).1 0 (k.size / 2 / 64 * 64) |>.1 with
      phases := randomizeTail
        (({ k with generator := (Generator.nextRandom64 k.generator).2 } : Kitten).randomizeBlocks
          (Generator.nextRandom64 k.generator).1 0 (k.size / 2 / 64 * 64)).1.phases
        (({ k with generator := (Generator.nextRandom64 k.generator).2 } : Kitten).randomizeBlocks
          (Generator.nextRandom64 k.generator).1 0 (k.size / 2 / 64 * 64)).2.1
        (({ k with generator := (Generator.nextRandom64 k.generator).2 } : Kitten).randomizeBlocks
          (Generator.nextRandom64 k.generator).1 0 (k.size / 2 / 64 * 64)).2.2
        (k.size / 2) 0 } := rfl

theorem kittenRandomizePhases_view (k : Kitten) :
    semView k.kittenRandomizePhases = semView k := by
  rw [sem_kittenRandomizePhases_eq]
  exact (semView_phases _ _).trans ((randomizeBlocks_view (k.size / 2 / 64 * 64) _
    ({ k with generator := (Generator.nextRandom64 k.generator).2 } : Kitten)
    (Generator.nextRandom64 k.generator).1 0 (Nat.le_refl _)).trans (semView_gen k _))

theorem KSem.kittenNoTicksLimit {k : Kitten} (h : KSem k) : KSem k.kittenNoTicksLimit :=
  h.view (kittenNoTicksLimit_view k)

theorem KSem.kittenSetTicksLimit {k : Kitten} (h : KSem k) (d : UInt64) :
    KSem (k.kittenSetTicksLimit d) :=
  h.view (kittenSetTicksLimit_view k d)

theorem KSem.kittenFlipPhases {k : Kitten} (h : KSem k) : KSem k.kittenFlipPhases :=
  h.view (kittenFlipPhases_view k)

theorem KSem.kittenRandomizePhases {k : Kitten} (h : KSem k) : KSem k.kittenRandomizePhases :=
  h.view (kittenRandomizePhases_view k)

/-- A state with the same semantic view has the same original clauses and exports. -/
theorem frame_of_view {k k' : Kitten} (e : semView k' = semView k) :
    OrigEq k k' ∧ k'.exports = k.exports :=
  ⟨OrigEq.view (semView0_of e), exports_view (semView0_of e)⟩

theorem kittenNoTicksLimit_frame (k : Kitten) :
    OrigEq k k.kittenNoTicksLimit ∧ k.kittenNoTicksLimit.exports = k.exports :=
  frame_of_view (kittenNoTicksLimit_view k)

theorem kittenSetTicksLimit_frame (k : Kitten) (d : UInt64) :
    OrigEq k (k.kittenSetTicksLimit d) ∧ (k.kittenSetTicksLimit d).exports = k.exports :=
  frame_of_view (kittenSetTicksLimit_view k d)

theorem kittenFlipPhases_frame (k : Kitten) :
    OrigEq k k.kittenFlipPhases ∧ k.kittenFlipPhases.exports = k.exports :=
  frame_of_view (kittenFlipPhases_view k)

theorem kittenRandomizePhases_frame (k : Kitten) :
    OrigEq k k.kittenRandomizePhases ∧ k.kittenRandomizePhases.exports = k.exports :=
  frame_of_view (kittenRandomizePhases_view k)

/-! ### The zero state and tracking antecedents -/

private theorem sem_starts_empty (ant : Bool) : starts ant (#[] : Array UInt32) 0 = [] := by
  rw [starts]; simp

private theorem sem_isCl_empty {ant : Bool} {c : Nat} : ¬ IsCl ant (#[] : Array UInt32) c := by
  unfold IsCl; rw [sem_starts_empty]; simp

/-- The zero state of `kitten_embedded` has the semantic invariant (it has no clauses). -/
theorem KSem.kittenEmbedded (e : Embedding) : KSem (Kitten.kittenEmbedded e) := by
  intro _
  have hst : (Kitten.kittenEmbedded e).status = 0 := rfl
  refine ⟨fun _ _ c hc => absurd hc sem_isCl_empty, fun _ c hc => absurd hc sem_isCl_empty,
    fun _ c hc => absurd hc sem_isCl_empty,
    fun v hv => absurd hv (by show ¬ v < 0 / 2; omega),
    fun hne => absurd rfl hne, fun _ hne => absurd rfl hne, fun c hc => absurd hc sem_isCl_empty,
    fun c hc => absurd hc sem_isCl_empty, fun _ c hc => absurd hc sem_isCl_empty,
    fun hs => ?_, fun hs => ?_⟩
  · rw [hst] at hs; omega
  · rw [hst] at hs; omega

private theorem sem_parse_toAnt {A : Array UInt32} {c : Nat} {L : List Nat} (h : Parse false A c L)
    (hf : ∀ d ∈ L, (A[d + 2]! &&& LEARNED_FLAG != 0) = false) : Parse true A c L := by
  induction h with
  | nil => exact .nil
  | cons hc hp ih =>
    rename_i c' L'
    clear hp
    have e : nextK true A c' = nextK false A c' := by
      unfold nextK; simp [hf c' (List.mem_cons_self ..)]
    refine .cons hc ?_
    rw [e]
    exact ih fun d hd => hf d (List.mem_cons_of_mem _ hd)

/-- `kitten_track_antecedents` keeps the semantic invariant if there is no inconsistent clause
  or it is empty. The extra hypothesis is needed: without antecedent tracking a root-level
  conflict leaves a non-empty `inconsistent` clause and nothing need be learned (for example the
  units a and ¬a); after a later `kitten_clause` the status is 0 and `kitten_track_antecedents` is
  allowed, and then `kitten_compute_clausal_core` returns that single clause as the core, which is
  satisfiable. -/
theorem KSem.kittenTrackAntecedents {k : Kitten} (h : KInv k) (hsem : KSem k)
    (hs : k.status = 0 ∧ k.learned = false)
    (hinc : k.inconsistent = INVALID ∨ csize k.klauses k.inconsistent.toNat = 0) :
    KSem (k.kittenTrackAntecedents hs) := by
  intro hf
  have hu := hsem hf
  unfold Kitten.kittenTrackAntecedents at hf ⊢
  cases ha : k.antecedents
  · have h1 := h.1
    have hfl : ∀ d ∈ starts false k.klauses 0, (k.klauses[d + 2]! &&& LEARNED_FLAG != 0) = false :=
      fun d hd => h1.learned hs.2 d (by unfold IsClK IsCl; rw [ha]; exact hd)
    have hp : Parse false k.klauses 0 (starts false k.klauses 0) := by
      have := h1.arena.parse; rw [ha] at this; exact this
    have hp' := sem_parse_toAnt hp hfl
    have hst : starts true k.klauses 0 = starts false k.klauses 0 := hp'.eq_starts.symm
    have hcl : ∀ c, IsCl true k.klauses c ↔ IsClK k c := fun c => by
      unfold IsClK IsCl; rw [ha, hst]
    have hlb : ∀ c, IsCl true k.klauses c → LBit k.klauses c = false := fun c hc =>
      h1.learned hs.2 c ((hcl c).mp hc)
    have hs21 : ¬ (k.status = 20 ∨ k.status = 21) := by rw [hs.1]; omega
    refine ⟨fun M hM c hc => hM c hc (hlb c hc),
      fun _ c hc hl => absurd hl (by rw [hlb c hc]; decide),
      fun _ c hc hl => absurd hl (by rw [hlb c hc]; decide),
      fun v hv1 hv2 hv3 => ?_, fun hne M hM => ?_, fun _ hne => ?_, fun c hc hs0 => ?_,
      fun c hc hl => hu.origLt c ((hcl c).mp hc) hl,
      fun hs' c hc => hu.noCore hs' c ((hcl c).mp hc), fun hs' => absurd hs' hs21,
      fun hs' => absurd (Or.inr hs') hs21⟩
    · obtain ⟨r1, r2, r3, r4, r5⟩ := hu.root v hv1 hv2 hv3
      exact ⟨r1, (hcl _).mpr r2, r3, r4, r5⟩
    · exact hu.inc hne M fun c hc => hM c ((hcl c).mpr hc)
    · rcases hinc with e | e
      · exact absurd e hne
      · exact e
    · exact hu.empty c ((hcl c).mp hc) hs0
  · have e : ({ k with antecedents := true } : Kitten) = k := by
      cases k; simp only at ha; subst ha; rfl
    rw [e]; exact hu

/-- `kitten_track_antecedents` keeps the original clauses (no clause is learned yet, so the arena
  parses the same with antecedent tracking) and the exports. -/
theorem kittenTrackAntecedents_frame {k : Kitten} (h : KInv k)
    (hs : k.status = 0 ∧ k.learned = false) :
    OrigEq k (k.kittenTrackAntecedents hs) ∧ (k.kittenTrackAntecedents hs).exports = k.exports := by
  refine ⟨?_, rfl⟩
  unfold Kitten.kittenTrackAntecedents
  cases ha : k.antecedents
  · have h1 := h.1
    have hfl : ∀ d ∈ starts false k.klauses 0, (k.klauses[d + 2]! &&& LEARNED_FLAG != 0) = false :=
      fun d hd => h1.learned hs.2 d (by unfold IsClK IsCl; rw [ha]; exact hd)
    have hp : Parse false k.klauses 0 (starts false k.klauses 0) := by
      have := h1.arena.parse; rw [ha] at this; exact this
    have hst : starts true k.klauses 0 = starts false k.klauses 0 :=
      (sem_parse_toAnt hp hfl).eq_starts.symm
    intro M
    show SatOrig M true k.klauses ↔ SatOrig M k.antecedents k.klauses
    rw [ha]
    unfold SatOrig IsCl
    rw [hst]
  · have e : ({ k with antecedents := true } : Kitten) = k := by
      cases k; simp only at ha; subst ha; rfl
    rw [e]; exact OrigEq.refl k

/-! ### Changing the core flags, the values and the assumptions -/

/-- An arena that differs in the flag words keeps the clauses. -/
theorem Keeps.ofFlagFrame {ant : Bool} {A A' : Array UInt32} (hF : FlagFrame ant A A')
    (hp : Parse ant A 0 (starts ant A 0)) : Keeps ant A A' := by
  refine ⟨fun c hc => (hF.isCl hp c).mpr hc,
    fun c hc => hF.same c fun d hd => (header_not_flag hp hc hd).1, fun c hc => hF.csize_eq hp hc,
    fun c hc => ?_, fun c hc x => ?_, fun c hc ha hl j hj => ?_⟩
  · unfold LBit; rw [hF.learned c hc]
  · unfold InCl; rw [hF.csize_eq hp hc]
    exact ⟨fun ⟨i, hi, e⟩ => ⟨i, hi, by rw [← hF.clit_eq hp hc hi]; exact e⟩,
      fun ⟨i, hi, e⟩ => ⟨i, hi, by rw [hF.clit_eq hp hc hi]; exact e⟩⟩
  · unfold antRef
    rw [hF.csize_eq hp hc, hF.same _ fun d hd => ant_not_flag hp hc hd ha hl hj]

theorem OrigEq.ofFlagFrame {k k' : Kitten} (hF : FlagFrame k.antecedents k.klauses k'.klauses)
    (hp : Parse k.antecedents k.klauses 0 (starts k.antecedents k.klauses 0))
    (ha : k'.antecedents = k.antecedents) : OrigEq k k' :=
  OrigEq.of_keeps ha (Keeps.ofFlagFrame hF hp) fun c hc hn => absurd ((hF.isCl hp c).mp hc) hn

/-- The semantic invariant of a state outside status 20 and 21 whose arena differs in the flag
  words (with the core flags cleared outside status 21), with the given root-level variables. -/
theorem KSemU.reflag {k k' : Kitten} (h : KSemU k) (hA : AntOK k.antecedents k.klauses)
    (hp : Parse k.antecedents k.klauses 0 (starts k.antecedents k.klauses 0))
    (hinc : k.inconsistent = INVALID ∨ IsClK k k.inconsistent.toNat)
    (hF : FlagFrame k.antecedents k.klauses k'.klauses) (e2 : k'.antecedents = k.antecedents)
    (hroot : ∀ v, v < k'.lits / 2 → k'.values[2 * v]! ≠ 0 → k'.levels[v]! = 0 → RootOK k' v)
    (e8 : k'.inconsistent = k.inconsistent) (e9 : k'.endOriginalRef = k.endOriginalRef)
    (hst : k'.status ≠ 20 ∧ k'.status ≠ 21)
    (hnc : ∀ c, IsClK k c → k'.isCore c = false) : KSemU k' := by
  have hk := Keeps.ofFlagFrame hF hp
  have hcl : ∀ c, IsCl k.antecedents k'.klauses c ↔ IsClK k c := hF.isCl hp
  have hcl' : ∀ c, IsClK k' c → IsClK k c := fun c hc => by
    unfold IsClK at hc; rw [e2] at hc; exact (hcl c).mp hc
  refine ⟨?_, ?_, ?_, hroot, ?_, ?_, ?_, ?_, fun _ c hc => hnc c (hcl' c hc), ?_, ?_⟩
  · rw [e2]; exact h.sound.step hk (fun c hc hn => absurd ((hcl c).mp hc) hn)
      (fun c hc hn => absurd ((hcl c).mp hc) hn)
  · rw [e2]; exact h.antSound.step hA hk (fun c hc hn => absurd ((hcl c).mp hc) hn)
  · rw [e2]; exact h.antNE.step hA hk (fun c hc hn => absurd ((hcl c).mp hc) hn)
  · intro hne M hM
    rw [e8] at hne; rw [e2] at hM
    exact h.inc hne M (hk.satAll hM)
  · intro ha hne
    rw [e2] at ha; rw [e8] at hne ⊢
    rcases hinc with e | hc
    · exact absurd e hne
    · rw [hk.size _ hc]; exact h.incAnt ha hne
  · intro c hc hs
    have hc' := hcl' c hc
    rw [e8]; exact h.empty c hc' (by rw [← hk.size c hc']; exact hs)
  · intro c hc hl
    have hc' := hcl' c hc
    rw [e9]; exact h.origLt c hc' (by rw [← hk.lbit c hc']; exact hl)
  · intro hs; exact absurd hs (by omega)
  · intro hs; exact absurd hs hst.2

private theorem sem_core_unset (x : UInt32) : ((x &&& ~~~CORE_FLAG) &&& CORE_FLAG != 0) = false := by
  rw [UInt32.and_assoc, show (~~~CORE_FLAG &&& CORE_FLAG) = 0 by decide, UInt32.and_zero]; decide

/-- The loop of `reset_core` clears the core flags of the clauses from `c` on. -/
theorem resetCoreLoop_clear {ant : Bool} {A0 : Array UInt32} (hp : Parse ant A0 0 (starts ant A0 0))
    {c : Nat} {L : List Nat} (hL : Parse ant A0 c L) (hm : ∀ d ∈ L, IsCl ant A0 d) :
    ∀ k : Kitten, k.antecedents = ant → FlagFrame ant A0 k.klauses →
      (∀ d, IsCl ant A0 d → d < c → k.isCore d = false) →
      ∀ d, IsCl ant A0 d → (k.resetCoreLoop A0.size c).isCore d = false := by
  induction hL with
  | nil =>
    intro k _ _ hc d hd
    unfold resetCoreLoop
    rw [ite_eq_right (by omega)]
    exact hc d hd (IsCl.bounds hp hd).1
  | cons hc hp' ih =>
    rename_i c' L'
    clear hp'
    intro k ha hF hcore
    have hcl : IsCl ant A0 c' := hm c' (List.mem_cons_self ..)
    have hn : k.nextKlause c' = nextK ant A0 c' := by
      rw [nextKlause_eq, ha]; exact hF.nextK_eq hp hcl
    unfold resetCoreLoop
    rw [ite_eq_left hc]
    dsimp only
    rw [hn]
    have bc := IsCl.bounds hp hcl
    have hcs : c' + 2 < k.klauses.size := by rw [hF.size]; omega
    apply ih (fun d hd => hm d (List.mem_cons_of_mem _ hd))
    · split <;> exact ha
    · split
      · exact unsetCore_frame hp hF hcl
      · exact hF
    · intro d hd hlt
      by_cases e : d = c'
      · subst e
        split
        · show ((k.klauses.set! (d + 2) (k.klauses[d + 2]! &&& ~~~CORE_FLAG))[d + 2]! &&&
            CORE_FLAG != 0) = false
          rw [gs_self _ _ _ hcs]; exact sem_core_unset _
        · rename_i hco; simpa using hco
      · have hlt' : d < c' := by
          rcases Nat.lt_or_ge d c' with h | h
          · exact h
          · have := IsCl.sep hp hcl hd (by omega); omega
        have := hcore d hd hlt'
        split
        · show ((k.klauses.set! (c' + 2) (k.klauses[c' + 2]! &&& ~~~CORE_FLAG))[d + 2]! &&&
            CORE_FLAG != 0) = false
          rw [gs_ne _ _ (by omega)]; exact this
        · exact this

/-- `reset_core` clears the core flags of all clauses. -/
theorem resetCore_clear (k : Kitten)
    (hp : Parse k.antecedents k.klauses 0 (starts k.antecedents k.klauses 0)) :
    ∀ c, IsClK k c → k.resetCore.isCore c = false := fun c hc =>
  resetCoreLoop_clear hp hp (fun _ hd => hd) k rfl (FlagFrame.refl _ _)
    (fun _ _ hd => absurd hd (Nat.not_lt_zero _)) c hc

/-- `completely_backtrack_to_root_level` keeps the semantic invariant (it unassigns all
  variables) and the original clauses. -/
theorem KSem.cb {k : Kitten} (h : KInv k) (hsem : KSem k) :
    KSem k.completelyBacktrackToRootLevel ∧ OrigEq k k.completelyBacktrackToRootLevel ∧
      k.completelyBacktrackToRootLevel.exports = k.exports ∧
      k.completelyBacktrackToRootLevel.outOfResources = k.outOfResources := by
  obtain ⟨V, u, s, e, _, _, hz⟩ := cb_spec k h.1
  rw [e]
  refine ⟨fun hf => ?_, fun _ => Iff.rfl, rfl, rfl⟩
  have hf' : k.outOfResources = false := hf
  obtain ⟨hz0, _, _⟩ := hz hf' (h.2.2 hf')
  exact (hsem hf').frameR rfl rfl (fun v _ hv => absurd (hz0 _) hv) rfl rfl rfl rfl rfl rfl

/-- `reset_assumptions` keeps the semantic invariant outside status 20 and 21 (in these states
  the failed assumptions are part of the invariant), and the original clauses. -/
theorem KSem.resetAssumptions {k : Kitten} (h : KInv k) (hsem : KSem k)
    (hs : k.status ≠ 20 ∧ k.status ≠ 21) :
    KSem k.resetAssumptions ∧ OrigEq k k.resetAssumptions ∧ k.resetAssumptions.exports = k.exports ∧
      k.resetAssumptions.outOfResources = k.outOfResources := by
  obtain ⟨F, e, _⟩ := resetAssumptions_eq k
  rw [e]
  refine ⟨fun hf => ?_, fun _ => Iff.rfl, rfl, rfl⟩
  have hf' : k.outOfResources = false := hf
  have hu := hsem hf'
  exact hu.reflag (h.2.2 hf').ant h.1.arena.parse h.1.inc (FlagFrame.refl _ _) rfl hu.root rfl rfl
    hs (fun c hc => hu.noCore hs.2 c hc)

/-- `reset_incremental` keeps the semantic invariant (in any status; the result has status 0, no
  assigned variables and no core flags), and the original clauses. -/
theorem KSem.resetIncremental {k : Kitten} (h : KInv k) (hsem : KSem k) :
    KSem k.resetIncremental ∧ OrigEq k k.resetIncremental ∧ k.resetIncremental.exports = k.exports ∧
      k.resetIncremental.outOfResources = k.outOfResources ∧ k.resetIncremental.status = 0 := by
  obtain ⟨V, u, s, e, _, _, hz⟩ := cb_spec k h.1
  have hp := h.1.arena.parse
  unfold Kitten.resetIncremental
  dsimp only
  rw [e]
  generalize hk1 : ({ k with
    values := V, unassigned := u, qsearch := s, trail := #[], propagated := 0, level := 0 } :
      Kitten) = k1
  have e1 : k1.klauses = k.klauses ∧ k1.antecedents = k.antecedents ∧ k1.status = k.status ∧
      k1.exports = k.exports ∧ k1.outOfResources = k.outOfResources := by
    rw [← hk1]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  -- the state after the optional `reset_assumptions`
  have h2 : ∃ k2 : Kitten, (if k1.assumptions.size != 0 then k1.resetAssumptions else k1) = k2 ∧
      k2.klauses = k1.klauses ∧ k2.antecedents = k1.antecedents ∧ k2.status = k1.status ∧
      k2.exports = k1.exports ∧ k2.outOfResources = k1.outOfResources ∧ k2.lits = k1.lits ∧
      k2.values = k1.values ∧ k2.inconsistent = k1.inconsistent ∧
      k2.endOriginalRef = k1.endOriginalRef := by
    refine ⟨_, rfl, ?_⟩
    split
    · obtain ⟨F, e, _⟩ := resetAssumptions_eq k1
      rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨k2, ek2, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h2
  rw [ek2]
  have hp2 : Parse k2.antecedents k2.klauses 0 (starts k2.antecedents k2.klauses 0) := by
    rw [a1, a2, e1.1, e1.2.1]; exact hp
  -- the state after the optional `reset_core`
  have h3 : ∃ k3 : Kitten, (if k2.status == 21 then k2.resetCore else k2) = k3 ∧
      FlagFrame k2.antecedents k2.klauses k3.klauses ∧ k3.antecedents = k2.antecedents ∧
      k3.exports = k2.exports ∧ k3.outOfResources = k2.outOfResources ∧ k3.lits = k2.lits ∧
      k3.values = k2.values ∧ k3.inconsistent = k2.inconsistent ∧
      k3.endOriginalRef = k2.endOriginalRef ∧
      (∀ c, IsClK k2 c → (k2.status = 21 → k3.isCore c = false) ∧
        (k2.status ≠ 21 → k3.isCore c = k2.isCore c)) := by
    refine ⟨_, rfl, ?_⟩
    split
    · rename_i h21
      obtain ⟨B, e, hB⟩ := resetCore_eq k2 hp2
      have hc := resetCore_clear k2 hp2
      rw [e] at hc ⊢
      exact ⟨hB, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun c hc' =>
        ⟨fun _ => hc c hc', fun hne => absurd (by simpa using h21) hne⟩⟩
    · rename_i h21
      exact ⟨FlagFrame.refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun c _ =>
        ⟨fun he => absurd (by simp [he]) h21, fun _ => rfl⟩⟩
  obtain ⟨k3, ek3, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h3
  rw [ek3]
  have hF : FlagFrame k.antecedents k.klauses k3.klauses := by
    rw [← e1.1, ← e1.2.1, ← a1, ← a2]; exact b1
  have hcl : ∀ c, IsClK k c → IsClK k2 c := fun c hc => by
    unfold IsClK; rw [a1, a2, e1.1, e1.2.1]; exact hc
  refine ⟨fun hf => ?_, ?_, ?_, ?_, rfl⟩
  · have hf' : k.outOfResources = false := by
      have : k3.outOfResources = false := hf
      rw [b4, a5, e1.2.2.2.2] at this; exact this
    have hu := hsem hf'
    obtain ⟨hz0, _, _⟩ := hz hf' (h.2.2 hf')
    have hv : k3.values = V := by rw [b6, a7, ← hk1]
    refine hu.reflag (h.2.2 hf').ant hp h.1.inc hF (b2.trans (a2.trans e1.2.1))
      (fun v _ hv' => absurd (by show k3.values[2 * v]! = 0; rw [hv]; exact hz0 _) hv')
      (b7.trans (a8.trans (by rw [← hk1]))) (b8.trans (a9.trans (by rw [← hk1])))
      (by show (0 : Int) ≠ 20 ∧ (0 : Int) ≠ 21; decide) fun c hc => ?_
    have hc2 := hcl c hc
    obtain ⟨c1, c2⟩ := b9 c hc2
    show k3.isCore c = false
    by_cases h21 : k.status = 21
    · exact c1 (by rw [a3, e1.2.2.1]; exact h21)
    · rw [c2 (by rw [a3, e1.2.2.1]; exact h21)]
      have : k2.isCore c = k.isCore c := by unfold isCore kflags; rw [a1, e1.1]
      rw [this]; exact hu.noCore h21 c hc
  · exact OrigEq.ofFlagFrame (k' := { k3 with status := 0 }) hF hp (b2.trans (a2.trans e1.2.1))
  · exact b3.trans (a4.trans e1.2.2.2.1)
  · exact b4.trans (a5.trans e1.2.2.2.2)

/-! ### Shuffling -/

theorem semView_queue (k : Kitten) (g : UInt64) (f l : UInt32) (N P : Array UInt32)
    (S : Array UInt64) (qs : UInt64) (sr : UInt32) :
    semView { k with
      generator := g, qfirst := f, qlast := l, lnext := N, lprev := P, lstamp := S, qstamp := qs
      qsearch := sr } = semView k := rfl

theorem semView0_oor (k : Kitten) (F : Bool) : semView0 { k with outOfResources := F } = semView0 k :=
  rfl

theorem dequeue_view (k : Kitten) (idx : UInt32) : semView (k.dequeue idx) = semView k := by
  obtain ⟨f, l, N, P, e, -⟩ := dequeue_shape k idx
  rw [e]; exact semView_queue k k.generator f l N P k.lstamp k.qstamp k.qsearch

theorem enqueue_view (k : Kitten) (idx : UInt32) :
    semView0 (k.enqueue idx) = semView0 k ∧
      ((k.enqueue idx).outOfResources = false → k.outOfResources = false) := by
  obtain ⟨f, N, P, S, e, -⟩ := enqueue_shape k idx
  rw [e]
  have := semView_queue ({ k with
    outOfResources := k.outOfResources || k.qstamp == 0xFFFFFFFFFFFFFFFF } : Kitten) k.generator f idx
    N P S (k.qstamp + 1) k.qsearch
  exact ⟨(semView0_of this).trans (semView0_oor k _), fun hf => (Bool.or_eq_false_iff.mp hf).1⟩

theorem shuffleQueueLoop_view (vars : Nat) : ∀ (n : Nat) (k : Kitten) (i : Nat), vars - i ≤ n →
    semView0 (k.shuffleQueueLoop i vars) = semView0 k ∧
      ((k.shuffleQueueLoop i vars).outOfResources = false → k.outOfResources = false) := by
  intro n
  induction n with
  | zero =>
    intro k i hn
    rw [Kitten.shuffleQueueLoop, ite_eq_right (by omega)]
    exact ⟨rfl, id⟩
  | succ n ih =>
    intro k i hn
    by_cases hi : i < vars
    · rw [Kitten.shuffleQueueLoop, ite_eq_left hi]
      generalize pickRandom k.generator 0 (UInt32.ofNat vars) = p
      obtain ⟨idx, g⟩ := p
      dsimp only
      obtain ⟨a1, a2⟩ := ih ((({ k with generator := g } : Kitten).dequeue idx).enqueue idx) (i + 1)
        (by omega)
      obtain ⟨b1, b2⟩ := enqueue_view (({ k with generator := g } : Kitten).dequeue idx) idx
      have c1 := dequeue_view ({ k with generator := g } : Kitten) idx
      have d1 : semView ({ k with generator := g } : Kitten) = semView k := semView_gen k g
      refine ⟨a1.trans (b1.trans ((semView0_of c1).trans (semView0_of d1))), fun hf => ?_⟩
      have := b2 (a2 hf)
      rw [outOfResources_view c1, outOfResources_view d1] at this
      exact this
    · rw [Kitten.shuffleQueueLoop, ite_eq_right hi]
      exact ⟨rfl, id⟩

theorem shuffleWatches_view (lits : Nat) : ∀ (n : Nat) (k : Kitten) (lit : Nat), lits - lit ≤ n →
    semView (k.shuffleWatches lit lits) = semView k := by
  intro n
  induction n with
  | zero =>
    intro k lit hn
    rw [Kitten.shuffleWatches, ite_eq_right (by omega)]
  | succ n ih =>
    intro k lit hn
    by_cases hl : lit < lits
    · rw [Kitten.shuffleWatches, ite_eq_left hl]
      dsimp only
      generalize shuffleKatches k.generator k.watches[lit]! 0 = p
      obtain ⟨g, ws⟩ := p
      dsimp only
      exact (ih _ (lit + 1) (by omega)).trans (semView_gw k _ _)
    · rw [Kitten.shuffleWatches, ite_eq_right hl]

/-- Two unit lists of the same arena have the same members. -/
theorem UnitsP.mem_iff {ant : Bool} {A : Array UInt32} {U U' : List UInt32} (h : UnitsP ant A U)
    (h' : UnitsP ant A U') (u : UInt32) : u ∈ U' ↔ u ∈ U := by
  constructor
  · intro hu
    obtain ⟨m1, m2⟩ := h'.mem u hu
    obtain ⟨w, hw, e⟩ := h.complete _ m1 m2
    rw [show u = w from UInt32.toNat_inj.mp e.symm]; exact hw
  · intro hu
    obtain ⟨m1, m2⟩ := h.mem u hu
    obtain ⟨w, hw, e⟩ := h'.complete _ m1 m2
    rw [show u = w from UInt32.toNat_inj.mp e.symm]; exact hw

theorem kittenShuffleClauses_view (k : Kitten) (hs : k.status = 0) :
    ∃ (k3 : Kitten) (g : UInt64) (U : Array UInt32),
      k.kittenShuffleClauses hs = { k3 with generator := g, units := U } ∧
      semView0 k3 = semView0 k ∧ (k3.outOfResources = false → k.outOfResources = false) := by
  unfold Kitten.kittenShuffleClauses Kitten.shuffleQueue Kitten.updateSearch Kitten.shuffleUnits
  dsimp only
  obtain ⟨a1, a2⟩ := shuffleQueueLoop_view (k.lits / 2) _ k 0 (Nat.le_refl _)
  generalize k.shuffleQueueLoop 0 (k.lits / 2) = k1 at a1 a2
  have b1 : semView ({ k1 with qsearch := k1.qlast } : Kitten) = semView k1 := rfl
  generalize ({ k1 with qsearch := k1.qlast } : Kitten) = k2 at b1
  have c1 := shuffleWatches_view k1.lits _ k2 0 (Nat.le_refl _)
  generalize k2.shuffleWatches 0 k1.lits = k3 at c1
  generalize shuffleUnsigned k3.generator k3.units 0 = p
  obtain ⟨g, U⟩ := p
  refine ⟨k3, g, U, rfl, (semView0_of c1).trans ((semView0_of b1).trans a1), fun hf => ?_⟩
  rw [outOfResources_view c1, outOfResources_view b1] at hf; exact a2 hf

/-- `kitten_shuffle_clauses` keeps the semantic invariant (it permutes the decision queue, the
  watch lists and the units) and the original clauses. -/
theorem KSem.kittenShuffleClauses {k : Kitten} (h : KInv k) (hsem : KSem k) (hs : k.status = 0) :
    KSem (k.kittenShuffleClauses hs) ∧ OrigEq k (k.kittenShuffleClauses hs) ∧
      (k.kittenShuffleClauses hs).exports = k.exports := by
  have hK := (KInv.kittenShuffleClauses h hs).1
  obtain ⟨k3, g, U, e, e3, hf3⟩ := kittenShuffleClauses_view k hs
  rw [e] at hK ⊢
  simp only [semView0, Prod.mk.injEq] at e3
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, _⟩ := e3
  refine ⟨fun hf => ?_, fun M => by
    show SatOrig M k3.antecedents k3.klauses ↔ _
    rw [e1, e2], e13⟩
  have hu := hsem (hf3 hf)
  refine hu.frame e1 e2 e3 e4 e5 e6 (fun u => ?_) e7 e8 e9 e10 e11 e12
  have h1 := h.1.units
  have h2 := hK.units
  change UnitsP k3.antecedents k3.klauses U.toList at h2
  rw [e1, e2] at h2
  show u ∈ U ↔ u ∈ k.units
  rw [Array.mem_def, Array.mem_def]
  exact h1.mem_iff h2 u

/-! ### `kitten_clear` -/

/-- The end of `kitten_clear` before `clear_kitten`: clearing the variable and literal arrays. -/
private def clearTailS (k : Kitten) : Kitten :=
  let lits := k.size
  let vars := lits / 2
  let k := if vars != 0 then
      let (levels, reasons) := clearVarBytes k.levels k.reasons 0 vars
      { k with phases := clearPrefix k.phases 0 0 vars, levels := levels, reasons := reasons }
    else k
  if lits != 0 then
      { k with values := clearPrefix k.values 0 0 lits, failed := clearPrefix k.failed false 0 lits }
    else k

private theorem kittenClear_eqS (k : Kitten) : k.kittenClear = (clearTailS ((({ k with
    assumptions := #[], core := #[], klause := #[], klauses := #[], trail := #[], units := #[] } :
      Kitten).clearWatches 0 k.lits).clearImports)).clearKitten := rfl

private theorem clearTailS_fr (k : Kitten) : (clearTailS k).klauses = k.klauses ∧
    (clearTailS k).assumptions = k.assumptions ∧ (clearTailS k).exports = k.exports := by
  unfold clearTailS
  dsimp only
  split <;> split <;> exact ⟨rfl, rfl, rfl⟩

theorem clearWatches_fr (lits : Nat) : ∀ (n : Nat) (k : Kitten) (lit : Nat), lits - lit ≤ n →
    (k.clearWatches lit lits).klauses = k.klauses ∧
      (k.clearWatches lit lits).assumptions = k.assumptions := by
  intro n
  induction n with
  | zero =>
    intro k lit hn
    rw [Kitten.clearWatches, ite_eq_right (by omega)]
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro k lit hn
    by_cases hl : lit < lits
    · rw [Kitten.clearWatches, ite_eq_left hl]; exact ih _ _ (by omega)
    · rw [Kitten.clearWatches, ite_eq_right hl]; exact ⟨rfl, rfl⟩

theorem clearImports_fr : ∀ (n : Nat) (k : Kitten), k.exports.size ≤ n →
    k.clearImports.exports = #[] ∧ k.clearImports.klauses = k.klauses ∧
      k.clearImports.assumptions = k.assumptions := by
  intro n
  induction n with
  | zero =>
    intro k hn
    rw [Kitten.clearImports, dite_eq_right (by omega)]
    exact ⟨Array.eq_empty_of_size_eq_zero (by omega), rfl, rfl⟩
  | succ n ih =>
    intro k hn
    by_cases h : 0 < k.exports.size
    · rw [Kitten.clearImports, dite_eq_left h]; exact ih _ (by simp; omega)
    · rw [Kitten.clearImports, dite_eq_right h]
      exact ⟨Array.eq_empty_of_size_eq_zero (by omega), rfl, rfl⟩

theorem kittenClear_facts (k : Kitten) : k.kittenClear.klauses = #[] ∧
    k.kittenClear.assumptions = #[] ∧ k.kittenClear.exports = #[] ∧ k.kittenClear.lits = 0 ∧
      k.kittenClear.inconsistent = INVALID ∧ k.kittenClear.status = 0 := by
  rw [kittenClear_eqS]
  obtain ⟨w1, w2⟩ := clearWatches_fr k.lits _ ({ k with
    assumptions := #[], core := #[], klause := #[], klauses := #[], trail := #[], units := #[] } :
      Kitten) 0 (Nat.le_refl _)
  generalize ({ k with
    assumptions := #[], core := #[], klause := #[], klauses := #[], trail := #[], units := #[] } :
      Kitten).clearWatches 0 k.lits = k2 at w1 w2
  obtain ⟨i1, i2, i3⟩ := clearImports_fr _ k2 (Nat.le_refl _)
  generalize k2.clearImports = k3 at i1 i2 i3
  obtain ⟨t1, t2, t3⟩ := clearTailS_fr k3
  generalize clearTailS k3 = k4 at t1 t2 t3
  exact ⟨by show k4.klauses = #[]; rw [t1, i2, w1], by show k4.assumptions = #[]; rw [t2, i3, w2],
    by show k4.exports = #[]; rw [t3, i1], rfl, rfl, rfl⟩

/-- `kitten_clear` gives a state without clauses, exports and assumptions: it has the semantic
  invariant and every assignment satisfies its original clauses. -/
theorem KSem.kittenClear (k : Kitten) : KSem k.kittenClear ∧
    (∀ M, SatOrig M k.kittenClear.antecedents k.kittenClear.klauses) ∧
      k.kittenClear.exports = #[] ∧ k.kittenClear.assumptions = #[] := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := kittenClear_facts k
  have hcl : ∀ c, ¬ IsClK k.kittenClear c := fun c hc => by
    unfold IsClK at hc; rw [e1] at hc; exact sem_isCl_empty hc
  refine ⟨fun _ => ⟨fun M _ c hc => absurd hc (hcl c), fun _ c hc => absurd hc (hcl c),
    fun _ c hc => absurd hc (hcl c), fun v hv => by rw [e4] at hv; omega, fun hne => absurd e5 hne,
    fun _ hne => absurd e5 hne, fun c hc => absurd hc (hcl c), fun c hc => absurd hc (hcl c),
    fun _ c hc => absurd hc (hcl c), fun hs => by rw [e6] at hs; omega,
    fun hs => by rw [e6] at hs; omega⟩, fun M c hc => absurd hc (hcl c), e3, e2⟩

/-! ### Importing literals -/

private theorem semOr_one (n : Nat) : n ||| 1 = 2 * (n / 2) + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    simp only [Nat.testBit_succ]
    rw [show (2 * (n / 2) + 1) / 2 = n / 2 by omega]
    simp

private theorem semGrowSize_spec (n s : Nat) (h : 0 < s) (he : s % 2 = 0) :
    n < growSize s n h ∧ growSize s n h % 2 = 0 := by
  rw [growSize]
  split
  · exact semGrowSize_spec n (2 * s) (by omega) (by omega)
  · omega
termination_by n + 1 - s

private theorem semGrowSize_gt (n s : Nat) (h : 0 < s) : n < growSize s n h := by
  rw [growSize]
  split
  · exact semGrowSize_gt n (2 * s) (by omega)
  · omega
termination_by n + 1 - s

private theorem semIlit_toNat (iidx elit : UInt32) (h : iidx.toNat < 2 ^ 31) :
    (2 * iidx + (elit &&& 1)).toNat = 2 * iidx.toNat + elit.toNat % 2 := by
  rw [UInt32.toNat_add, toNat_two_mul h, toNat_and_one]
  have : elit.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  omega

private theorem semOr1_toNat (x : UInt32) : (x ||| 1).toNat = 2 * (x.toNat / 2) + 1 := by
  rw [UInt32.toNat_or]; exact semOr_one _

private theorem ImportsP.semWiden {I imports exports : Array UInt32} {evars ev : Nat}
    (h : ImportsP imports exports evars) (hz : ∀ e, evars ≤ e → imports[e]! = 0)
    (hg : ∀ e : Nat, I[e]! = imports[e]!) (h1 : evars ≤ ev) (h2 : ev ≤ I.size) (h3 : ev < 2 ^ 31) :
    ImportsP I exports ev := by
  refine ⟨fun i hi => ?_, fun e he hne => ?_, h2, h3, fun e he => by rw [hg]; exact hz e (by omega)⟩
  · rw [hg]; have := h.exp i hi; exact ⟨by omega, this.2⟩
  · rw [hg] at hne ⊢
    have he' : e < evars := Classical.byContradiction fun hc => hne (hz e (by omega))
    exact h.imp e he' hne

private theorem ImportsP.semAdd {I exports : Array UInt32} {ev eidx : Nat} (h : ImportsP I exports ev)
    (he : eidx < ev) (h0 : I[eidx]! = 0) :
    ImportsP (I.set! eidx (UInt32.ofNat exports.size + 1)) (exports.push (UInt32.ofNat eidx)) ev := by
  have hn := h.exports_le
  have hlt := h.evars_lt
  have hv : (UInt32.ofNat exports.size + 1).toNat = exports.size + 1 := by
    rw [UInt32.toNat_add, toNat_ofNat_lt (by omega)]; simp only [UInt32.reduceToNat]; omega
  have hev : (UInt32.ofNat eidx).toNat = eidx := toNat_ofNat_lt (by omega)
  have hsz : eidx < I.size := by have := h.evars_le; omega
  refine ⟨fun i hi => ?_, fun e he' hne => ?_, by simp only [Array.size_set!]; exact h.evars_le,
    h.evars_lt, fun e he' => by rw [gs_ne _ _ (by omega)]; exact h.zero e he'⟩
  · simp only [Array.size_push] at hi
    by_cases hi' : i < exports.size
    · rw [gpush_lt _ _ hi']
      have := h.exp i hi'
      have hne : eidx ≠ exports[i]!.toNat := fun e => by
        rw [← e, h0] at this; simp at this
      rw [gs_ne _ _ hne]; exact this
    · have : i = exports.size := by omega
      subst this
      rw [gpush_eq, hev, gs_self _ _ _ hsz, hv]
      exact ⟨he, rfl⟩
  · by_cases e1 : e = eidx
    · subst e1
      rw [gs_self _ _ _ hsz, hv]
      simp only [Nat.add_sub_cancel, Array.size_push, Nat.lt_add_one, true_and]
      rw [gpush_eq, hev]
    · rw [gs_ne _ _ (Ne.symm e1)] at hne ⊢
      have := h.imp e he' hne
      rw [gpush_lt _ _ this.1]
      exact ⟨by simp only [Array.size_push]; omega, this.2⟩

/-- The external part of `import_literal`: `enlarge_external` if needed. -/
private theorem semImportExt (k : Kitten) (hI : ImportsP k.imports k.exports k.evars)
    (hes : k.imports.size = k.esize) (eidx : Nat) (he : eidx + 1 < 2 ^ 31) :
    ∃ (I : Array UInt32) (es ev : Nat),
      (if eidx ≥ k.evars then k.enlargeExternal eidx else k) =
        { k with imports := I, esize := es, evars := ev } ∧
      ImportsP I k.exports ev ∧ I.size = es ∧ eidx < ev := by
  have hz := hI.zero
  by_cases hge : eidx ≥ k.evars
  · rw [ite_eq_left hge]
    unfold enlargeExternal
    dsimp only
    by_cases hsz : k.esize ≤ eidx
    · rw [ite_eq_left hsz]
      have hgt := semGrowSize_gt eidx (if k.esize ≠ 0 then 2 * k.esize else 1) (by split <;> omega)
      generalize growSize (if k.esize ≠ 0 then 2 * k.esize else 1) eidx _ = S at hgt ⊢
      have hg : ∀ e : Nat, (resized k.imports k.evars S 0)[e]! = k.imports[e]! := by
        intro e
        rw [gresized]
        by_cases h1 : e < S
        · rw [ite_eq_left h1]
          by_cases h2 : e < k.evars
          · rw [ite_eq_left h2]
          · rw [ite_eq_right h2]; exact (hz e (by omega)).symm
        · rw [ite_eq_right h1, hz e (by have := hI.evars_le; omega)]; rfl
      exact ⟨_, _, _, rfl, hI.semWiden hz hg (by omega) (by rw [size_resized]; omega) (by omega),
        size_resized _ _ _ _, by omega⟩
    · rw [ite_eq_right hsz]
      exact ⟨_, _, _, rfl, hI.semWiden hz (fun _ => rfl) (by omega) (by omega) (by omega), hes,
        by omega⟩
  · rw [ite_eq_right hge]
    exact ⟨k.imports, k.esize, k.evars, rfl, hI, hes, by omega⟩

/-- The facts on the imports and the internal arrays that `import_literal` reads and keeps. -/
structure ImpS (k : Kitten) : Prop where
  lits_eq : k.lits = 2 * k.exports.size
  imports : ImportsP k.imports k.exports k.evars
  esize : k.imports.size = k.esize
  lits_le : k.lits ≤ k.size
  size_even : k.size % 2 = 0
  inactive : ∀ x, k.lits ≤ x → k.values[x]! = 0

theorem KS.impS {k : Kitten} (h : KS k) : ImpS k :=
  ⟨h.lits_eq, h.imports, h.esize, h.lits_le, h.size_even, h.vals.inactive⟩

/-- The fields that adding a clause does not change before `new_original_klause`. -/
def clView (k : Kitten) :=
  (k.klauses, k.antecedents, k.units, k.inconsistent, k.endOriginalRef, k.status, k.failing,
    k.assumptions)

/-- The fields that importing a literal does not change. -/
def impView (k : Kitten) := (clView k, k.klause)

/-- The external variables. -/
def extView (k : Kitten) := (k.exports, k.imports, k.evars, k.esize)

/-- What `enlarge_internal` for one new variable `n` gives. -/
structure EnlOK (kB r : Kitten) (n : Nat) : Prop where
  imp : impView r = impView kB
  ext : extView r = extView kB
  lits : r.lits = 2 * n + 2
  size : 2 * n + 2 ≤ r.size
  even : r.size % 2 = 0
  values : ∀ x : Nat, r.values[x]! = kB.values[x]!
  vars : ∀ v, v < n → r.levels[v]! = kB.levels[v]! ∧ r.reasons[v]! = kB.reasons[v]!
  oor : r.outOfResources = false → kB.outOfResources = false

private theorem initQueue1 (k : Kitten) (n : Nat) :
    impView (k.initQueue n (n + 1)) = impView k ∧ extView (k.initQueue n (n + 1)) = extView k ∧
      (k.initQueue n (n + 1)).values = k.values ∧ (k.initQueue n (n + 1)).levels = k.levels ∧
      (k.initQueue n (n + 1)).reasons = k.reasons ∧ (k.initQueue n (n + 1)).size = k.size ∧
      (k.initQueue n (n + 1)).lits = k.lits ∧
      ((k.initQueue n (n + 1)).outOfResources = false → k.outOfResources = false) := by
  unfold initQueue updateSearch
  rw [initQueueLoop, ite_eq_left (by omega)]
  dsimp only
  rw [initQueueLoop, ite_eq_right (by omega)]
  obtain ⟨f, N, P, S, e, -⟩ := enqueue_shape ({ k with unassigned := k.unassigned + 1 } : Kitten)
    (UInt32.ofNat n)
  rw [e]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hf => (Bool.or_eq_false_iff.mp hf).1⟩

private theorem enlargeInternal_sem (kB : Kitten) (n : Nat) (hl : kB.lits = 2 * n)
    (hle : 2 * n ≤ kB.size) (hS : kB.size % 2 = 0) (hin : ∀ x, 2 * n ≤ x → kB.values[x]! = 0) :
    EnlOK kB (kB.enlargeInternal (2 * n + 2)) n := by
  unfold enlargeInternal
  simp only [hl, show 2 * n / 2 = n by omega, show (2 * n + 2) / 2 = n + 1 by omega]
  split
  · rename_i hr
    have hg := semGrowSize_spec (2 * n + 2) (if kB.size ≠ 0 then 2 * kB.size else 2)
      (by split <;> omega) (by split <;> omega)
    generalize growSize (if kB.size ≠ 0 then 2 * kB.size else 2) (2 * n + 2) _ = S at hg ⊢
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ :=
      initQueue1 ({ kB.resizeInternal (2 * n) S with lits := 2 * n + 2 } : Kitten) n
    refine ⟨a1, a2, a7, by rw [a6]; show 2 * n + 2 ≤ S; omega, by rw [a6]; exact hg.2,
      fun x => ?_, fun v hv => ?_, fun hf => a8 hf⟩
    · rw [a3]
      show (resized kB.values (2 * n) S 0)[x]! = _
      rw [gresized]
      by_cases h1 : x < S
      · rw [ite_eq_left h1]
        by_cases h2 : x < 2 * n
        · rw [ite_eq_left h2]
        · rw [ite_eq_right h2, hin x (by omega)]
      · rw [ite_eq_right h1, hin x (by omega)]; rfl
    · rw [a4, a5]
      show (resized kB.levels (2 * n / 2) (S / 2) 0)[v]! = _ ∧
        (resized kB.reasons (2 * n / 2) (S / 2) 0)[v]! = _
      rw [gresized, gresized, ite_eq_left (by omega), ite_eq_left (by omega),
        ite_eq_left (by omega), ite_eq_left (by omega)]
      exact ⟨rfl, rfl⟩
  · rename_i hr
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ :=
      initQueue1 ({ kB with lits := 2 * n + 2 } : Kitten) n
    refine ⟨a1, a2, a7, by rw [a6]; show 2 * n + 2 ≤ kB.size; omega, by rw [a6]; exact hS,
      fun x => by rw [a3], fun v _ => by rw [a4, a5]; exact ⟨rfl, rfl⟩, fun hf => a8 hf⟩

/-- What `import_literal` gives: the import facts are kept, the fields of `impView` do not
  change, the values do not change, the levels and reasons of the old variables do not change,
  the exports are extended, and the result is the internal literal of `elit`. -/
structure ImportOK (k : Kitten) (elit : UInt32) (ilit : UInt32) (r : Kitten) : Prop where
  impS : ImpS r
  imp : impView r = impView k
  values : ∀ x : Nat, r.values[x]! = k.values[x]!
  vars : ∀ v, v < k.lits / 2 → r.levels[v]! = k.levels[v]! ∧ r.reasons[v]! = k.reasons[v]!
  exports : ∀ v, v < k.exports.size → r.exports[v]! = k.exports[v]!
  exports_le : k.exports.size ≤ r.exports.size
  lits_le : k.lits ≤ r.lits
  lit : ImpLit r ilit.toNat elit.toNat
  oor : r.outOfResources = false → k.outOfResources = false

private theorem importLiteral_newS (k : Kitten) (hl : k.lits = 2 * k.exports.size) (elit : UInt32)
    (I : Array UInt32) (es ev : Nat)
    (hA : (if (elit / 2).toNat ≥ k.evars then k.enlargeExternal (elit / 2).toNat else k) =
      { k with imports := I, esize := es, evars := ev })
    (h0 : I[(elit / 2).toNat]! = 0) (hn : k.exports.size < 2 ^ 31) :
    k.importLiteral elit = (2 * UInt32.ofNat k.exports.size + (elit &&& 1),
      ({ k with
        imports := I.set! (elit / 2).toNat (UInt32.ofNat k.exports.size + 1), esize := es
        evars := ev, exports := k.exports.push (UInt32.ofNat (elit / 2).toNat) } :
          Kitten).enlargeInternal (2 * k.exports.size + 2)) := by
  unfold importLiteral
  dsimp only
  rw [hA]
  dsimp only
  rw [ite_eq_left (beq_iff_eq.mpr h0)]
  dsimp only
  have hv : (UInt32.ofNat k.exports.size).toNat = k.exports.size := toNat_ofNat_lt (by omega)
  have hL : (2 * UInt32.ofNat k.exports.size + (elit &&& 1) ||| 1).toNat + 1 =
      2 * k.exports.size + 2 := by
    rw [semOr1_toNat, semIlit_toNat _ _ (by omega), hv]
    have : elit.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  rw [hL, ite_eq_left (by rw [hl]; omega)]

private theorem importLiteral_oldS (k : Kitten) (hl : k.lits = 2 * k.exports.size) (elit : UInt32)
    (I : Array UInt32) (es ev : Nat)
    (hA : (if (elit / 2).toNat ≥ k.evars then k.enlargeExternal (elit / 2).toNat else k) =
      { k with imports := I, esize := es, evars := ev })
    (hI : ImportsP I k.exports ev) (he : (elit / 2).toNat < ev) (h0 : I[(elit / 2).toNat]! ≠ 0) :
    k.importLiteral elit = (2 * (I[(elit / 2).toNat]! - 1) + (elit &&& 1),
      { k with imports := I, esize := es, evars := ev }) := by
  have hi := hI.imp _ he h0
  have hn := hI.exports_le
  have hev := hI.evars_lt
  have hsub : (I[(elit / 2).toNat]! - 1).toNat = I[(elit / 2).toNat]!.toNat - 1 := by
    rw [UInt32.toNat_sub_of_le]
    · rfl
    · have : I[(elit / 2).toNat]!.toNat ≠ 0 := fun e => h0 (UInt32.toNat_inj.mp (by rw [e]; rfl))
      rw [UInt32.le_iff_toNat_le]; simp only [UInt32.reduceToNat]; omega
  have hL : (2 * (I[(elit / 2).toNat]! - 1) + (elit &&& 1) ||| 1).toNat + 1 =
      2 * (I[(elit / 2).toNat]!.toNat - 1) + 2 := by
    rw [semOr1_toNat, semIlit_toNat _ _ (by omega), hsub]
    have : elit.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  unfold importLiteral
  dsimp only
  rw [hA]
  dsimp only
  rw [ite_eq_right (by simpa using h0)]
  dsimp only
  rw [hL, ite_eq_right (by rw [hl]; omega)]

/-- `import_literal` (`ImportOK`). -/
theorem importLiteral_sem {k : Kitten} (h : ImpS k) (elit : UInt32) (hb : ExtLitOK elit) :
    ImportOK k elit (k.importLiteral elit).1 (k.importLiteral elit).2 := by
  have hE : (elit / 2).toNat + 1 < 2 ^ 31 := by
    rw [toNat_div_two]; unfold ExtLitOK at hb; omega
  obtain ⟨I, es, ev, hA, hI, hIs, he⟩ := semImportExt k h.imports h.esize _ hE
  have hle := h.lits_eq
  have hb2 : elit.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h0 : I[(elit / 2).toNat]! = 0
  · have hI' := hI.semAdd he h0
    have hn1 := hI'.exports_le
    have hev := hI.evars_lt
    simp only [Array.size_push] at hn1
    rw [importLiteral_newS k hle elit I es ev hA h0 (by omega)]
    have hE := enlargeInternal_sem ({ k with
        imports := I.set! (elit / 2).toNat (UInt32.ofNat k.exports.size + 1), esize := es
        evars := ev, exports := k.exports.push (UInt32.ofNat (elit / 2).toNat) } : Kitten)
      k.exports.size hle (by rw [← hle]; exact h.lits_le) h.size_even
      (fun x hx => h.inactive x (by omega))
    generalize ({ k with
        imports := I.set! (elit / 2).toNat (UInt32.ofNat k.exports.size + 1), esize := es
        evars := ev, exports := k.exports.push (UInt32.ofNat (elit / 2).toNat) } :
          Kitten).enlargeInternal (2 * k.exports.size + 2) = r at hE
    have hx := hE.ext
    simp only [extView, Prod.mk.injEq] at hx
    obtain ⟨x1, x2, x3, x4⟩ := hx
    have hi := semIlit_toNat (UInt32.ofNat k.exports.size) elit
      (by rw [toNat_ofNat_lt (by omega)]; omega)
    rw [toNat_ofNat_lt (by omega)] at hi
    have hsz : r.exports.size = k.exports.size + 1 := by rw [x1]; simp
    refine ⟨⟨?_, ?_, ?_, ?_, hE.even, fun x hx => ?_⟩, hE.imp, fun x => hE.values x,
      fun v hv => hE.vars v (by omega), fun v hv => ?_,
      by show k.exports.size ≤ r.exports.size; omega,
      by show k.lits ≤ r.lits; rw [hE.lits]; omega, ?_, hE.oor⟩
    · rw [hE.lits, hsz]; omega
    · rw [x1, x2, x3]; exact hI'
    · rw [x2, x4]; simp only [Array.size_set!]; exact hIs
    · rw [hE.lits]; exact hE.size
    · rw [hE.values]; exact h.inactive x (by rw [hE.lits] at hx; omega)
    · rw [x1]; exact gpush_lt _ _ hv
    · refine ⟨?_, ?_, ?_⟩
      · dsimp only; rw [hi, hsz]; omega
      · dsimp only
        rw [hi, show (2 * k.exports.size + elit.toNat % 2) / 2 = k.exports.size by omega, x1, gpush_eq,
          toNat_ofNat_lt (by omega), toNat_div_two]
      · dsimp only; rw [hi]; omega
  · rw [importLiteral_oldS k hle elit I es ev hA hI he h0]
    have hi := hI.imp _ he h0
    have hn := hI.exports_le
    have hev := hI.evars_lt
    have hsub : (I[(elit / 2).toNat]! - 1).toNat = I[(elit / 2).toNat]!.toNat - 1 := by
      rw [UInt32.toNat_sub_of_le]
      · rfl
      · have : I[(elit / 2).toNat]!.toNat ≠ 0 := fun e => h0 (UInt32.toNat_inj.mp (by rw [e]; rfl))
        rw [UInt32.le_iff_toNat_le]; simp only [UInt32.reduceToNat]; omega
    have hil := semIlit_toNat (I[(elit / 2).toNat]! - 1) elit (by rw [hsub]; omega)
    rw [hsub] at hil
    refine ⟨⟨hle, hI, hIs, h.lits_le, h.size_even, h.inactive⟩, rfl, fun _ => rfl,
      fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _, ?_, id⟩
    refine ⟨?_, ?_, ?_⟩
    · dsimp only; rw [hil]; omega
    · dsimp only
      rw [hil, show (2 * (I[(elit / 2).toNat]!.toNat - 1) + elit.toNat % 2) / 2 =
        I[(elit / 2).toNat]!.toNat - 1 by omega, hi.2, toNat_div_two]
    · dsimp only; rw [hil]; omega

/-! ### The import loop of a clause -/

/-- What the import loop of `kitten_clause_with_id_and_exception` from position `i` gives: the
  literals `L` appended to `klause` are the imported literals of `elits` from `i` on other than
  `except`, with distinct variables. -/
structure ClauseOK (elits : Array UInt32) (except : UInt32) (i : Nat) (k r : Kitten)
    (L : List UInt32) : Prop where
  impS : ImpS r
  cl : clView r = clView k
  klause : r.klause.toList = k.klause.toList ++ L
  values : ∀ x : Nat, r.values[x]! = k.values[x]!
  vars : ∀ v, v < k.lits / 2 → r.levels[v]! = k.levels[v]! ∧ r.reasons[v]! = k.reasons[v]!
  exports : ∀ v, v < k.exports.size → r.exports[v]! = k.exports[v]!
  exports_le : k.exports.size ≤ r.exports.size
  lits_le : k.lits ≤ r.lits
  oor : r.outOfResources = false → k.outOfResources = false
  lits : ∀ x ∈ L, ∃ t, i ≤ t ∧ t < elits.size ∧ elits[t]! ≠ except ∧
    ImpLit r x.toNat elits[t]!.toNat
  all : ∀ t, i ≤ t → t < elits.size → elits[t]! ≠ except → ∃ x ∈ L, ImpLit r x.toNat elits[t]!.toNat
  distinct : L.Pairwise fun x y => x.toNat / 2 ≠ y.toNat / 2

theorem importClause_sem {elits : Array UInt32} {except : UInt32} (hd : DistinctVars elits except)
    (hb : ExtLitsOK elits except) : ∀ (n i : Nat) (k : Kitten), elits.size - i ≤ n → ImpS k →
      ∃ L, ClauseOK elits except i k (k.importClause elits except i) L := by
  intro n
  induction n with
  | zero =>
    intro i k hn h
    rw [importClause, ite_eq_right (by omega)]
    exact ⟨[], h, rfl, by simp, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, Nat.le_refl _,
      Nat.le_refl _, id, fun x hx => absurd hx (by simp), fun t h1 h2 h3 => by omega,
      List.Pairwise.nil⟩
  | succ n ih =>
    intro i k hn h
    by_cases hi : i < elits.size
    · rw [importClause, ite_eq_left hi]
      dsimp only
      by_cases hex : (elits[i]! == except) = true
      · rw [ite_eq_left hex]
        have hex' : elits[i]! = except := by simpa using hex
        obtain ⟨L, hL⟩ := ih (i + 1) k (by omega) h
        refine ⟨L, { hL with
          lits := fun x hx => ?_
          all := fun t h1 h2 h3 => ?_ }⟩
        · obtain ⟨t, t1, t2, t3, t4⟩ := hL.lits x hx
          exact ⟨t, by omega, t2, t3, t4⟩
        · rcases Nat.lt_or_ge t (i + 1) with h4 | h4
          · rw [show t = i by omega] at h3; exact absurd hex' h3
          · exact hL.all t h4 h2 h3
      · rw [ite_eq_right hex]
        have hne : elits[i]! ≠ except := by simpa using hex
        have hI := importLiteral_sem h elits[i]! (hb i hi hne)
        generalize k.importLiteral elits[i]! = p at hI
        obtain ⟨ilit, k1⟩ := p
        dsimp only at hI ⊢
        have h2 : ImpS ({ ({ k1 with marks := k1.marks.set! (ilit / 2).toNat true } : Kitten) with
            klause := k1.klause.push ilit } : Kitten) :=
          ⟨hI.impS.lits_eq, hI.impS.imports, hI.impS.esize, hI.impS.lits_le, hI.impS.size_even,
            hI.impS.inactive⟩
        obtain ⟨L, hL⟩ := ih (i + 1) _ (by omega) h2
        have hf : ∀ k2 : Kitten, k2 = ({ ({ k1 with marks := k1.marks.set! (ilit / 2).toNat true } :
            Kitten) with klause := k1.klause.push ilit } : Kitten) →
            clView k2 = clView k1 ∧ k2.klause = k1.klause.push ilit ∧ k2.values = k1.values ∧
            k2.levels = k1.levels ∧ k2.reasons = k1.reasons ∧ k2.exports = k1.exports ∧
            k2.lits = k1.lits ∧ k2.outOfResources = k1.outOfResources := by
          intro k2 e; subst e; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        generalize ek2 : ({ ({ k1 with marks := k1.marks.set! (ilit / 2).toNat true } : Kitten) with
            klause := k1.klause.push ilit } : Kitten) = k2 at h2 hL hf
        obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := hf k2 rfl
        generalize k2.importClause elits except (i + 1) = r at hL
        have hcl1 : clView k1 = clView k := congrArg Prod.fst hI.imp
        have hkl1 : k1.klause = k.klause := congrArg Prod.snd hI.imp
        have hil : ImpLit r ilit.toNat elits[i]!.toNat :=
          hI.lit.mono (fun v hv => by rw [hL.exports v (by rw [f6]; exact hv), f6])
            (by rw [← f6]; exact hL.exports_le)
        refine ⟨ilit :: L, hL.impS, hL.cl.trans (f1.trans hcl1), ?_,
          fun x => by rw [hL.values, f3, hI.values], fun v hv => ?_, fun v hv => ?_, ?_, ?_,
          fun hf => hI.oor (by rw [← f8]; exact hL.oor hf), fun x hx => ?_, fun t h1 h2 h3 => ?_, ?_⟩
        · rw [hL.klause, f2, hkl1]; simp
        · have hv' : v < k2.lits / 2 := by rw [f7]; have := hI.lits_le; omega
          obtain ⟨a, b⟩ := hL.vars v hv'
          obtain ⟨c, d⟩ := hI.vars v hv
          exact ⟨by rw [a, f4, c], by rw [b, f5, d]⟩
        · rw [hL.exports v (by rw [f6]; exact Nat.lt_of_lt_of_le hv hI.exports_le), f6,
            hI.exports v hv]
        · have := hL.exports_le; rw [f6] at this; exact Nat.le_trans hI.exports_le this
        · have := hL.lits_le; rw [f7] at this; exact Nat.le_trans hI.lits_le this
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨i, Nat.le_refl _, hi, hne, hil⟩
          · obtain ⟨t, t1, t2, t3, t4⟩ := hL.lits x hx
            exact ⟨t, by omega, t2, t3, t4⟩
        · rcases Nat.lt_or_ge t (i + 1) with h4 | h4
          · rw [show t = i by omega]; exact ⟨ilit, List.mem_cons_self .., hil⟩
          · obtain ⟨x, hx, hx'⟩ := hL.all t h4 h2 h3
            exact ⟨x, List.mem_cons_of_mem _ hx, hx'⟩
        · refine List.pairwise_cons.mpr ⟨fun y hy e => ?_, hL.distinct⟩
          obtain ⟨t, t1, t2, t3, t4⟩ := hL.lits y hy
          have e1 := hil.2.1
          have e2 := t4.2.1
          rw [e] at e1
          rw [e1] at e2
          exact hd i hi t t2 (by omega) hne t3
            (UInt32.toNat_inj.mp (by rw [toNat_div_two, toNat_div_two]; exact e2))
    · rw [importClause, ite_eq_right hi]
      exact ⟨[], h, rfl, by simp, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, Nat.le_refl _,
        Nat.le_refl _, id, fun x hx => absurd hx (by simp), fun t h1 h2 h3 => by omega,
        List.Pairwise.nil⟩

theorem unmarkKlause_shape : ∀ (n i : Nat) (k : Kitten), k.klause.size - i ≤ n →
    ∃ M, k.unmarkKlause i = { k with marks := M } := by
  intro n
  induction n with
  | zero =>
    intro i k hn
    rw [unmarkKlause, ite_eq_right (by omega)]
    exact ⟨k.marks, rfl⟩
  | succ n ih =>
    intro i k hn
    by_cases hi : i < k.klause.size
    · rw [unmarkKlause, ite_eq_left hi]
      obtain ⟨M, e⟩ := ih (i + 1) { k with marks := k.marks.set! (k.klause[i]! / 2).toNat false }
        (by show k.klause.size - (i + 1) ≤ n; omega)
      exact ⟨M, e⟩
    · rw [unmarkKlause, ite_eq_right hi]
      exact ⟨k.marks, rfl⟩

/-! ### Appending an original clause -/

/-- The arena after `new_original_klause` with the identifier `id` and the literals `K`. -/
def oArenaS (A : Array UInt32) (id : UInt32) (K : Array UInt32) : Array UInt32 :=
  app3 A id (UInt32.ofNat K.size) 0 K

section OArenaS
variable {ant : Bool} {A : Array UInt32} {id : UInt32} {K : Array UInt32}

theorem oArenaS_size : (oArenaS A id K).size = A.size + 3 + K.size := app3_size _ _ _ _ _

theorem oArenaS_lt {i : Nat} (h : i < A.size) : (oArenaS A id K)[i]! = A[i]! :=
  app3_lt _ _ _ _ _ h

theorem nextK_oArenaS (hK : K.size < 2 ^ 32) :
    nextK ant (oArenaS A id K) A.size = (oArenaS A id K).size := by
  unfold nextK
  rw [show (oArenaS A id K)[A.size + 1]! = UInt32.ofNat K.size from app3_y _ _ _ _ _,
    show (oArenaS A id K)[A.size + 2]! = 0 from app3_z _ _ _ _ _, oArenaS_size]
  have h1 : (UInt32.ofNat K.size).toNat = K.size := toNat_ofNat_lt hK
  simp only [h1]
  simp

theorem parse_oArenaS (hp : Parse ant A 0 (starts ant A 0)) (hK : K.size < 2 ^ 32) :
    Parse ant (oArenaS A id K) 0 (starts ant A 0 ++ [A.size]) :=
  hp.extend (by rw [oArenaS_size]; omega) (fun _ hi => oArenaS_lt hi) (nextK_oArenaS hK)

theorem isCl_oArenaS (hp : Parse ant A 0 (starts ant A 0)) (hK : K.size < 2 ^ 32) (c : Nat) :
    IsCl ant (oArenaS A id K) c ↔ IsCl ant A c ∨ c = A.size := by
  unfold IsCl; rw [← (parse_oArenaS (id := id) hp hK).eq_starts]; simp

theorem csize_oArenaS_new (hK : K.size < 2 ^ 32) : csize (oArenaS A id K) A.size = K.size := by
  unfold csize; rw [show (oArenaS A id K)[A.size + 1]! = UInt32.ofNat K.size from app3_y _ _ _ _ _]
  exact toNat_ofNat_lt hK

theorem clit_oArenaS_new {i : Nat} (hi : i < K.size) :
    clit (oArenaS A id K) A.size i = K[i]!.toNat := by
  unfold clit; rw [show (oArenaS A id K)[A.size + 3 + i]! = K[i]! from app3_K _ _ _ _ _ hi]

theorem lbit_oArenaS_new : LBit (oArenaS A id K) A.size = false := by
  unfold LBit; rw [show (oArenaS A id K)[A.size + 2]! = 0 from app3_z _ _ _ _ _]; decide

theorem flags_oArenaS_new : (oArenaS A id K)[A.size + 2]! = 0 := app3_z _ _ _ _ _

theorem Keeps.oArenaS (hp : Parse ant A 0 (starts ant A 0)) (hK : K.size < 2 ^ 32) :
    Keeps ant A (Kitten.oArenaS A id K) := by
  have hcl := isCl_oArenaS (id := id) hp hK
  have hcs : ∀ c, IsCl ant A c → csize (Kitten.oArenaS A id K) c = csize A c := fun c hc => by
    have := IsCl.bounds hp hc
    unfold csize; rw [oArenaS_lt (by omega)]
  refine ⟨fun c hc => (hcl c).mpr (Or.inl hc), fun c hc => ?_, hcs, fun c hc => ?_,
    fun c hc x => ?_, fun c hc ha hl j hj => ?_⟩
  · have := IsCl.bounds hp hc; exact oArenaS_lt (by omega)
  · have := IsCl.bounds hp hc; unfold LBit; rw [oArenaS_lt (by omega)]
  · have := IsCl.bounds hp hc
    unfold InCl
    rw [hcs c hc]
    have e : ∀ i, i < csize A c → clit (Kitten.oArenaS A id K) c i = clit A c i := fun i hi => by
      unfold clit; rw [oArenaS_lt (by omega)]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, by rw [← e i hi]; exact h⟩,
      fun ⟨i, hi, h⟩ => ⟨i, hi, by rw [e i hi]; exact h⟩⟩
  · have hb := IsCl.bounds hp hc
    have hn : nextK ant A c = c + 3 + csize A c + A[c]!.toNat := by
      unfold nextK csize LBit at *; rw [ha] at *; simp only [Bool.true_and] at *; rw [hl]; simp
    unfold antRef
    rw [hcs c hc, oArenaS_lt (by omega)]

theorem flags_oArenaS_old (hp : Parse ant A 0 (starts ant A 0)) {c : Nat} (hc : IsCl ant A c) :
    (oArenaS A id K)[c + 2]! = A[c + 2]! := by
  have := IsCl.bounds hp hc; exact oArenaS_lt (by omega)

end OArenaS

/-- The state of `new_original_klause` before `connect_new_klause`. -/
private def oStateS (k : Kitten) (id : UInt32) : Kitten :=
  { k with kissat := { k.kissat with kitten_ticks := k.kissat.kitten_ticks + 1 },
           klauses := oArenaS k.klauses id k.klause }

theorem newOriginalKlause_eqS (k : Kitten) (id : UInt32) (hlt : k.klauses.size < MAX_REF)
    (hKs : k.klause.size < 2 ^ 32) :
    k.newOriginalKlause id =
      { k with kissat := { k.kissat with kitten_ticks := k.kissat.kitten_ticks + 1 },
               klauses := oArenaS k.klauses id k.klause,
               inconsistent := if k.klause.size = 0 ∧ k.inconsistent = INVALID then
                 UInt32.ofNat k.klauses.size else k.inconsistent,
               units := if k.klause.size = 1 then k.units.push (UInt32.ofNat k.klauses.size)
                 else k.units,
               watches := cW k.watches (oArenaS k.klauses id k.klause) k.klause.size
                 (UInt32.ofNat k.klauses.size),
               endOriginalRef := (oArenaS k.klauses id k.klause).size } := by
  have e0 : UInt32.ofNat k.klause.size = 0 ↔ k.klause.size = 0 :=
    ofNat_eq_iff (m := 0) hKs (by decide)
  have e1 : UInt32.ofNat k.klause.size = 1 ↔ k.klause.size = 1 :=
    ofNat_eq_iff (m := 1) hKs (by decide)
  have hk : (oStateS k id).ksize (UInt32.ofNat k.klauses.size).toNat = UInt32.ofNat k.klause.size := by
    rw [toNat_ofNat_lt (by unfold MAX_REF at hlt; omega)]
    unfold ksize oStateS; exact app3_y _ _ _ _ _
  have e : k.newOriginalKlause id =
      { (oStateS k id).connectNewKlause (UInt32.ofNat k.klauses.size) with
        endOriginalRef := ((oStateS k id).connectNewKlause (UInt32.ofNat k.klauses.size)).klauses.size } := by
    unfold newOriginalKlause newReference
    rw [ite_eq_right (by omega)]
    rfl
  rw [e, connectNewKlause_eta, connectNewKlause_inconsistent, connectNewKlause_units,
    connectNewKlause_watches, hk]
  simp only [e0, e1]
  rfl

/-- A root-level variable keeps its unit reason in a state that keeps the clauses, its reason,
  the value of its literal and its unit. -/
theorem RootOK.keepsS {k k' : Kitten} {v : Nat} (h : RootOK k v)
    (hk : Keeps k.antecedents k.klauses k'.klauses) (ha : k'.antecedents = k.antecedents)
    (hr : k'.reasons[v]! = k.reasons[v]!)
    (hv : k'.values[clit k.klauses k.reasons[v]!.toNat 0]! = k.values[clit k.klauses k.reasons[v]!.toNat 0]!)
    (hu : k.reasons[v]! ∈ k.units → k.reasons[v]! ∈ k'.units) : RootOK k' v := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hin : InCl k'.klauses k.reasons[v]!.toNat (clit k.klauses k.reasons[v]!.toNat 0) :=
    (hk.lits _ h2 _).mpr ⟨0, by omega, rfl⟩
  obtain ⟨i, hi, e⟩ := hin
  rw [hk.size _ h2, h3] at hi
  rw [show i = 0 by omega] at e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hr]
  · exact hu h1
  · show IsCl k'.antecedents k'.klauses _; rw [ha]; exact hk.cl _ h2
  · rw [hk.size _ h2]; exact h3
  · rw [e]; exact h4
  · rw [e, hv]; exact h5

/-- The semantic invariant after appending an original clause `K` (with the inconsistent clause,
  the units and `endOriginalRef` of `new_original_klause`) to a state of status 0. -/
theorem KSemU.addOrig {k0 kf : Kitten} (h : KSemU k0) (hks : KS k0)
    (hA : AntOK k0.antecedents k0.klauses) (hs : k0.status = 0) {id : UInt32} {K : Array UInt32}
    (hK : K.size < 2 ^ 32) (hlt : k0.klauses.size < MAX_REF)
    (ekl : kf.klauses = oArenaS k0.klauses id K) (ea : kf.antecedents = k0.antecedents)
    (einc : kf.inconsistent = if K.size = 0 ∧ k0.inconsistent = INVALID then
      UInt32.ofNat k0.klauses.size else k0.inconsistent)
    (eu : ∀ u ∈ k0.units, u ∈ kf.units) (eend : kf.endOriginalRef = kf.klauses.size)
    (est : kf.status = 0) (ev : ∀ x : Nat, kf.values[x]! = k0.values[x]!)
    (evars : ∀ v, v < k0.lits / 2 → kf.levels[v]! = k0.levels[v]! ∧ kf.reasons[v]! = k0.reasons[v]!) :
    KSemU kf := by
  have hp := hks.arena.parse
  have hk : Keeps k0.antecedents k0.klauses kf.klauses := by rw [ekl]; exact Keeps.oArenaS hp hK
  have hcl : ∀ c, IsClK kf c ↔ IsClK k0 c ∨ c = k0.klauses.size := fun c => by
    unfold IsClK; rw [ekl, ea]; exact isCl_oArenaS hp hK c
  have hcl' : ∀ c, IsCl k0.antecedents kf.klauses c ↔ IsClK k0 c ∨ c = k0.klauses.size := fun c => by
    rw [ekl]; exact isCl_oArenaS hp hK c
  have hnew_lb : LBit kf.klauses k0.klauses.size = false := by rw [ekl]; exact lbit_oArenaS_new
  have hnew_sz : csize kf.klauses k0.klauses.size = K.size := by rw [ekl]; exact csize_oArenaS_new hK
  have hpf : Parse k0.antecedents kf.klauses 0 (starts k0.antecedents kf.klauses 0) := by
    rw [ekl, ← (parse_oArenaS (id := id) hp hK).eq_starts]; exact parse_oArenaS hp hK
  have hev : k0.lits % 2 = 0 := by rw [hks.lits_eq]; omega
  have hMR : k0.klauses.size < 2 ^ 32 := by unfold MAX_REF at hlt; omega
  have hofs : (UInt32.ofNat k0.klauses.size) ≠ INVALID := fun e => by
    have := congrArg UInt32.toNat e
    rw [toNat_ofNat_lt hMR] at this
    unfold MAX_REF at hlt; unfold INVALID at this; simp at this; omega
  -- the old original clauses
  have horig : ∀ M, SatOrig M k0.antecedents kf.klauses → SatOrig M k0.antecedents k0.klauses :=
    fun M hm c hc hl => (hk.satC hc M).mp (hm c (hk.cl c hc) (by rw [hk.lbit c hc]; exact hl))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M hm c hc
    rw [ea] at hm hc
    rcases (hcl' c).mp hc with hc | rfl
    · exact (hk.satC hc M).mpr (h.sound M (horig M hm) c hc)
    · exact hm _ hc hnew_lb
  · rw [ea]
    exact h.antSound.step hA hk fun c hc hn _ hl => by
      rcases (hcl' c).mp hc with hc' | rfl
      · exact absurd hc' hn
      · rw [hnew_lb] at hl; exact absurd hl (by decide)
  · rw [ea]
    exact h.antNE.step hA hk fun c hc hn _ hl => by
      rcases (hcl' c).mp hc with hc' | rfl
      · exact absurd hc' hn
      · rw [hnew_lb] at hl; exact absurd hl (by decide)
  · intro v hv1 hv2 hv3
    rw [ev] at hv2
    have hv0 : v < k0.lits / 2 := Classical.byContradiction fun hc =>
      hv2 (hks.vals.inactive _ (by omega))
    obtain ⟨l1, r1⟩ := evars v hv0
    rw [l1] at hv3
    exact (h.root v hv0 hv2 hv3).keepsS hk ea r1 (ev _) (eu _)
  · intro hne M hm
    rw [ea] at hm
    rw [einc] at hne
    split at hne
    · rename_i hc
      have := hm _ ((hcl' _).mpr (Or.inr rfl))
      exact not_satC_empty (by rw [hnew_sz]; exact hc.1) this
    · exact h.inc hne M (hk.satAll hm)
  · intro ha hne
    rw [ea] at ha
    rw [einc] at hne ⊢
    split
    · rename_i hc
      rw [toNat_ofNat_lt hMR, hnew_sz]; exact hc.1
    · rename_i hc
      rw [ite_eq_right hc] at hne
      rcases hks.inc with e | hc2
      · exact absurd e hne
      · rw [hk.size _ hc2]; exact h.incAnt ha hne
  · intro c hc hs0
    rw [einc]
    rcases (hcl c).mp hc with hc' | rfl
    · have := h.empty c hc' (by rw [← hk.size c hc']; exact hs0)
      rw [ite_eq_right (fun hh => this hh.2)]; exact this
    · rw [hnew_sz] at hs0
      split
      · exact hofs
      · rename_i hc2
        intro hi; exact hc2 ⟨hs0, hi⟩
  · intro c hc _
    rw [eend]
    have := (hcl c).mp hc
    have hc2 : IsCl k0.antecedents kf.klauses c := by unfold IsClK at hc; rw [ea] at hc; exact hc
    exact (IsCl.bounds hpf hc2).1
  · intro _ c hc
    rcases (hcl c).mp hc with hc' | rfl
    · have := h.noCore (by rw [hs]; decide) c hc'
      unfold isCore kflags at this ⊢
      rw [ekl, flags_oArenaS_old hp hc']; exact this
    · unfold isCore kflags; rw [ekl, flags_oArenaS_new]; decide
  · intro hs'; rw [est] at hs'; omega
  · intro hs'; rw [est] at hs'; omega

/-! ### `kitten_clause_with_id_and_exception` and `kitten_assume` -/

/-- The first step of `kitten_clause_with_id_and_exception` and `kitten_assume`. -/
theorem resetIf_sem {k : Kitten} (h : KInv k) (hsem : KSem k) :
    KInv (if k.status != 0 then k.resetIncremental else k) ∧
      KSem (if k.status != 0 then k.resetIncremental else k) ∧
      OrigEq k (if k.status != 0 then k.resetIncremental else k) ∧
      (if k.status != 0 then k.resetIncremental else k).exports = k.exports ∧
      (if k.status != 0 then k.resetIncremental else k).status = 0 ∧
      (if k.status != 0 then k.resetIncremental else k).outOfResources = k.outOfResources := by
  split
  · obtain ⟨a1, a2, a3, a4, a5⟩ := KSem.resetIncremental h hsem
    exact ⟨h.resetIncremental, a1, a2, a3, a5, a4⟩
  · rename_i hne
    exact ⟨h, hsem, OrigEq.refl k, rfl, by simpa using hne, rfl⟩

/-- `reset_incremental` clears the assumptions. -/
theorem resetIncremental_assumptionsS (k : Kitten) (h : KS k) :
    k.resetIncremental.assumptions = #[] := by
  have h1 : KS k.completelyBacktrackToRootLevel := KS.cb h
  unfold Kitten.resetIncremental
  dsimp only
  generalize k.completelyBacktrackToRootLevel = k1 at h1
  have h2 : KS (if k1.assumptions.size != 0 then k1.resetAssumptions else k1) ∧
      (if k1.assumptions.size != 0 then k1.resetAssumptions else k1).assumptions = #[] := by
    split
    · refine ⟨h1.resetAssumptions, ?_⟩
      obtain ⟨F, e, _⟩ := resetAssumptions_eq k1
      rw [e]
    · rename_i hne
      exact ⟨h1, Array.eq_empty_of_size_eq_zero (by simpa using hne)⟩
  generalize (if k1.assumptions.size != 0 then k1.resetAssumptions else k1) = k2 at h2
  split
  · show k2.resetCore.assumptions = #[]
    rw [(resetCore_fields k2 h2.1).2.2.2.2.2]; exact h2.2
  · exact h2.2

theorem exists_lt_iff_mem {K : Array UInt32} {P : UInt32 → Prop} :
    (∃ i, i < K.size ∧ P K[i]!) ↔ ∃ x ∈ K.toList, P x := by
  constructor
  · rintro ⟨i, hi, hp⟩
    refine ⟨K[i], Array.getElem_mem_toList hi, ?_⟩
    rw [← getElem!_pos K i hi]; exact hp
  · rintro ⟨x, hx, hp⟩
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hx
    simp only [Array.length_toList] at hi
    refine ⟨i, hi, ?_⟩
    rw [getElem!_pos K i hi, ← Array.getElem_toList, e]; exact hp

/-- The original clauses after appending the original clause `K`. -/
theorem satOrig_oArenaS {ant : Bool} {A : Array UInt32} {id : UInt32} {K : Array UInt32}
    (hp : Parse ant A 0 (starts ant A 0)) (hK : K.size < 2 ^ 32) (M : Nat → Bool) :
    SatOrig M ant (oArenaS A id K) ↔
      SatOrig M ant A ∧ ∃ x ∈ K.toList, LitT M x.toNat := by
  have hk : Keeps ant A (oArenaS A id K) := Keeps.oArenaS hp hK
  have hnew : SatC M (oArenaS A id K) A.size ↔ ∃ x ∈ K.toList, LitT M x.toNat := by
    unfold SatC
    rw [csize_oArenaS_new hK, ← exists_lt_iff_mem]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, by rw [← clit_oArenaS_new hi]; exact h⟩,
      fun ⟨i, hi, h⟩ => ⟨i, hi, by rw [clit_oArenaS_new hi]; exact h⟩⟩
  constructor
  · intro hm
    refine ⟨fun c hc hl => (hk.satC hc M).mp (hm c (hk.cl c hc) (by rw [hk.lbit c hc]; exact hl)),
      hnew.mp (hm _ ((isCl_oArenaS hp hK _).mpr (Or.inr rfl)) lbit_oArenaS_new)⟩
  · rintro ⟨hm, hn⟩ c hc hl
    rcases (isCl_oArenaS hp hK c).mp hc with hc' | rfl
    · exact (hk.satC hc' M).mpr (hm c hc' (by rw [← hk.lbit c hc']; exact hl))
    · exact hnew.mpr hn

/-- `kitten_clause_with_id_and_exception` (hence `kitten_clause`, `kitten_unit` and
  `kitten_binary`) keeps the semantic invariant. If `outOfResources` stays unset, the models of
  the new original clauses (as external assignments) are the models of the old ones that
  satisfy a literal of `elits` other than `except`; the old exports are kept. -/
theorem KSem.kittenClauseWithIdAndException {k : Kitten} (h : KInv k) (hsem : KSem k)
    (id : UInt32) (elits : Array UInt32) (except : UInt32) (hd : DistinctVars elits except)
    (hb : ExtLitsOK elits except) :
    KSem (k.kittenClauseWithIdAndException id elits except hd hb) ∧
      ((k.kittenClauseWithIdAndException id elits except hd hb).outOfResources = false →
        ∀ E : Nat → Bool,
          (SatOrig (intOf (k.kittenClauseWithIdAndException id elits except hd hb) E)
            (k.kittenClauseWithIdAndException id elits except hd hb).antecedents
            (k.kittenClauseWithIdAndException id elits except hd hb).klauses ↔
          SatOrig (intOf k E) k.antecedents k.klauses ∧
            ∃ i, i < elits.size ∧ elits[i]! ≠ except ∧ LitT E elits[i]!.toNat)) ∧
      (∀ v, v < k.exports.size →
        (k.kittenClauseWithIdAndException id elits except hd hb).exports[v]! = k.exports[v]!) := by
  obtain ⟨h0, hs0, ho0, he0, hst0, hf0⟩ := resetIf_sem h hsem
  unfold Kitten.kittenClauseWithIdAndException
  dsimp only
  generalize (if k.status != 0 then k.resetIncremental else k) = k0 at h0 hs0 ho0 he0 hst0 hf0
  obtain ⟨L, hL⟩ := importClause_sem hd hb _ 0 k0 (Nat.le_refl _) (KS.impS h0.1)
  generalize k0.importClause elits except 0 = k1 at hL
  obtain ⟨M, eM⟩ := unmarkKlause_shape _ 0 k1 (Nat.le_refl _)
  rw [eM]
  have hKL : k1.klause.toList = L := by rw [hL.klause, h0.1.klause]; rfl
  have hcl1 := hL.cl
  simp only [clView, Prod.mk.injEq] at hcl1
  obtain ⟨c1, c2, c3, c4, c5, c6, _, _⟩ := hcl1
  have hKs : k1.klause.size < 2 ^ 32 := by
    have hlen : L.length ≤ k1.exports.size := by
      have hnd : (L.map fun x => x.toNat / 2).Nodup := List.pairwise_map.mpr hL.distinct
      have := Kitten.nodup_length_le hnd (n := k1.exports.size) (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        obtain ⟨t, _, _, _, ht⟩ := hL.lits x hx
        exact ht.1)
      simpa using this
    have hex := hL.impS.imports.exports_le
    have hev := hL.impS.imports.evars_lt
    have : k1.klause.size = L.length := by rw [← hKL]; simp
    omega
  have hexp : ∀ v, v < k.exports.size → k1.exports[v]! = k.exports[v]! := fun v hv => by
    rw [hL.exports v (by rw [he0]; exact hv), he0]
  by_cases hge : k1.klauses.size ≥ MAX_REF
  · have e : ({ k1 with marks := M } : Kitten).newOriginalKlause id =
        { ({ k1 with marks := M } : Kitten) with outOfResources := true } := by
      unfold newOriginalKlause; rw [ite_eq_left hge]
    rw [e]
    exact ⟨fun hf => (nomatch hf), fun hf => (nomatch hf), hexp⟩
  have hlt : k1.klauses.size < MAX_REF := by omega
  rw [newOriginalKlause_eqS ({ k1 with marks := M } : Kitten) id hlt hKs]
  have hp0 := h0.1.arena.parse
  refine ⟨fun hf => ?_, fun hf E => ?_, hexp⟩
  · have hf1 : k1.outOfResources = false := hf
    have hf0' := hL.oor hf1
    refine (hs0 hf0').addOrig h0.1 (h0.2.2 hf0').ant hst0 hKs (by rw [← c1]; exact hlt)
      (by show oArenaS k1.klauses id k1.klause = _; rw [c1]) c2 ?_ ?_ rfl (c6.trans hst0)
      hL.values hL.vars
    · show (if k1.klause.size = 0 ∧ k1.inconsistent = INVALID then UInt32.ofNat k1.klauses.size
        else k1.inconsistent) = _
      rw [c4, c1]
    · intro u hu
      show u ∈ (if k1.klause.size = 1 then k1.units.push (UInt32.ofNat k1.klauses.size) else k1.units)
      rw [c3]
      split
      · exact Array.mem_push_of_mem _ hu
      · exact hu
  · show SatOrig (intOf k1 E) k1.antecedents (oArenaS k1.klauses id k1.klause) ↔ _
    rw [c1, c2, satOrig_oArenaS hp0 hKs, hKL]
    have hc : SatOrig (intOf k1 E) k0.antecedents k0.klauses ↔
        SatOrig (intOf k E) k.antecedents k.klauses := by
      rw [satOrig_congr h0.1 (M := intOf k0 E) fun v hv => by
        unfold intOf; rw [hL.exports v (by have := h0.1.lits_eq; omega)]]
      have e : intOf k0 E = intOf k E := by unfold intOf; rw [he0]
      rw [e]; exact ho0 _
    rw [hc]
    refine and_congr_right fun _ => ⟨fun ⟨x, hx, hl⟩ => ?_, fun ⟨t, ht, hne, hl⟩ => ?_⟩
    · obtain ⟨t, _, t2, t3, t4⟩ := hL.lits x hx
      exact ⟨t, t2, t3, (t4.litT E).mp hl⟩
    · obtain ⟨x, hx, hi⟩ := hL.all t (Nat.zero_le _) ht hne
      exact ⟨x, hx, (hi.litT E).mpr hl⟩

/-- `kitten_clause` keeps the semantic invariant and adds the clause `elits`. -/
theorem KSem.kittenClause {k : Kitten} (h : KInv k) (hsem : KSem k) (elits : Array UInt32)
    (hd : DistinctVars elits INVALID) (hb : ExtLitsOK elits INVALID) :
    KSem (k.kittenClause elits hd hb) ∧
      ((k.kittenClause elits hd hb).outOfResources = false → ∀ E : Nat → Bool,
        (SatOrig (intOf (k.kittenClause elits hd hb) E) (k.kittenClause elits hd hb).antecedents
            (k.kittenClause elits hd hb).klauses ↔
          SatOrig (intOf k E) k.antecedents k.klauses ∧
            ∃ i, i < elits.size ∧ elits[i]! ≠ INVALID ∧ LitT E elits[i]!.toNat)) ∧
      (∀ v, v < k.exports.size → (k.kittenClause elits hd hb).exports[v]! = k.exports[v]!) :=
  KSem.kittenClauseWithIdAndException h hsem INVALID elits INVALID hd hb

private theorem extLitOK_ne {lit : UInt32} (hb : ExtLitOK lit) : lit ≠ INVALID := fun e => by
  unfold ExtLitOK at hb; rw [e] at hb; unfold INVALID at hb; simp at hb

/-- `kitten_unit` keeps the semantic invariant and adds the unit clause `lit`. -/
theorem KSem.kittenUnit {k : Kitten} (h : KInv k) (hsem : KSem k) (lit : UInt32)
    (hb : ExtLitOK lit) :
    KSem (k.kittenUnit lit hb) ∧
      ((k.kittenUnit lit hb).outOfResources = false → ∀ E : Nat → Bool,
        (SatOrig (intOf (k.kittenUnit lit hb) E) (k.kittenUnit lit hb).antecedents
            (k.kittenUnit lit hb).klauses ↔
          SatOrig (intOf k E) k.antecedents k.klauses ∧ LitT E lit.toNat)) ∧
      (∀ v, v < k.exports.size → (k.kittenUnit lit hb).exports[v]! = k.exports[v]!) := by
  obtain ⟨a1, a2, a3⟩ := KSem.kittenClause h hsem #[lit] (distinctVars_unit lit) (extLitsOK_unit hb)
  refine ⟨a1, fun hf E => (a2 hf E).trans (and_congr_right fun _ => ?_), a3⟩
  constructor
  · rintro ⟨i, hi, _, hl⟩
    simp only [List.size_toArray, List.length_cons, List.length_nil] at hi
    rw [show i = 0 by omega] at hl; exact hl
  · intro hl; exact ⟨0, by simp, extLitOK_ne hb, hl⟩

/-- `kitten_binary` keeps the semantic invariant and adds the binary clause `a ∨ b` (a literal
  equal to `INVALID` is skipped, as in C, since `kitten_clause` uses `INVALID` as exception). -/
theorem KSem.kittenBinary {k : Kitten} (h : KInv k) (hsem : KSem k) (a b : UInt32)
    (hd : DistinctVars #[a, b] INVALID) (hb : ExtLitsOK #[a, b] INVALID) :
    KSem (k.kittenBinary a b hd hb) ∧
      ((k.kittenBinary a b hd hb).outOfResources = false → ∀ E : Nat → Bool,
        (SatOrig (intOf (k.kittenBinary a b hd hb) E) (k.kittenBinary a b hd hb).antecedents
            (k.kittenBinary a b hd hb).klauses ↔
          SatOrig (intOf k E) k.antecedents k.klauses ∧
            ((a ≠ INVALID ∧ LitT E a.toNat) ∨ (b ≠ INVALID ∧ LitT E b.toNat)))) ∧
      (∀ v, v < k.exports.size → (k.kittenBinary a b hd hb).exports[v]! = k.exports[v]!) := by
  obtain ⟨a1, a2, a3⟩ := KSem.kittenClause h hsem #[a, b] hd hb
  refine ⟨a1, fun hf E => (a2 hf E).trans (and_congr_right fun _ => ?_), a3⟩
  constructor
  · rintro ⟨i, hi, hne, hl⟩
    have hi2 : i < 2 := by simpa using hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact Or.inl ⟨hne, hl⟩
    · exact Or.inr ⟨hne, hl⟩
  · rintro (⟨hne, hl⟩ | ⟨hne, hl⟩)
    · exact ⟨0, by simp, hne, hl⟩
    · exact ⟨1, by simp, hne, hl⟩

/-- `kitten_assume` keeps the semantic invariant and the original clauses; the new last
  assumption is the internal literal of `elit`. -/
theorem KSem.kittenAssume {k : Kitten} (h : KInv k) (hsem : KSem k) (elit : UInt32)
    (ha : k.assumptions.size + 1 < 2 ^ 31) (hb : ExtLitOK elit) :
    KSem (k.kittenAssume elit ha hb) ∧
      (∀ E : Nat → Bool, SatOrig (intOf (k.kittenAssume elit ha hb) E)
          (k.kittenAssume elit ha hb).antecedents (k.kittenAssume elit ha hb).klauses ↔
        SatOrig (intOf k E) k.antecedents k.klauses) ∧
      (∀ v, v < k.exports.size → (k.kittenAssume elit ha hb).exports[v]! = k.exports[v]!) ∧
      ∃ a, (k.kittenAssume elit ha hb).assumptions =
          (if k.status = 0 then k.assumptions else #[]).push a ∧
        a.toNat < (k.kittenAssume elit ha hb).lits ∧
        ∀ E : Nat → Bool, LitT (intOf (k.kittenAssume elit ha hb) E) a.toNat ↔ LitT E elit.toNat := by
  obtain ⟨h0, hs0, ho0, he0, hst0, hf0⟩ := resetIf_sem h hsem
  have hA0 : (if k.status != 0 then k.resetIncremental else k).assumptions =
      if k.status = 0 then k.assumptions else #[] := by
    split
    · rename_i hne
      rw [resetIncremental_assumptionsS k h.1, ite_eq_right (by simpa using hne)]
    · rename_i hne
      rw [ite_eq_left (by simpa using hne)]
  unfold Kitten.kittenAssume
  dsimp only
  generalize (if k.status != 0 then k.resetIncremental else k) = k0 at h0 hs0 ho0 he0 hst0 hf0 hA0
  have hI := importLiteral_sem (KS.impS h0.1) elit hb
  generalize k0.importLiteral elit = p at hI
  obtain ⟨ilit, k1⟩ := p
  dsimp only at hI ⊢
  have hcl := congrArg Prod.fst hI.imp
  simp only [impView, clView, Prod.mk.injEq] at hcl
  obtain ⟨c1, c2, c3, c4, c5, c6, _, c8⟩ := hcl
  have hp0 := h0.1.arena.parse
  refine ⟨fun hf => ?_, fun E => ?_, fun v hv => ?_, ilit, ?_, ?_, fun E => hI.lit.litT E⟩
  · have hf1 : k1.outOfResources = false := hf
    have hf0' := hI.oor hf1
    have hu0 := hs0 hf0'
    have hroot : ∀ v, v < k1.lits / 2 → k1.values[2 * v]! ≠ 0 → k1.levels[v]! = 0 →
        RootOK ({ k1 with assumptions := k1.assumptions.push ilit } : Kitten) v := by
      intro v _ hv2 hv3
      rw [hI.values] at hv2
      have hv0 : v < k0.lits / 2 := Classical.byContradiction fun hc =>
        hv2 (h0.1.vals.inactive _ (by have := h0.1.lits_eq; omega))
      obtain ⟨l1, r1⟩ := hI.vars v hv0
      rw [l1] at hv3
      exact (hu0.root v hv0 hv2 hv3).keepsS (by show Keeps _ _ k1.klauses; rw [c1]; exact Keeps.refl _ _)
        c2 r1 (hI.values _) (fun hu => by show _ ∈ k1.units; rw [c3]; exact hu)
    exact hu0.reflag (h0.2.2 hf0').ant hp0 h0.1.inc
      (by show FlagFrame _ _ k1.klauses; rw [c1]; exact FlagFrame.refl _ _) c2 hroot c4 c5
      (by show k1.status ≠ 20 ∧ k1.status ≠ 21; rw [c6, hst0]; decide)
      (fun c hc => by
        have := hu0.noCore (by rw [hst0]; decide) c hc
        unfold isCore kflags at this ⊢; show (k1.klauses[c + 2]! &&& CORE_FLAG != 0) = false
        rw [c1]; exact this)
  · show SatOrig (intOf k1 E) k1.antecedents k1.klauses ↔ _
    rw [c1, c2, satOrig_congr h0.1 (M := intOf k0 E) fun v hv => by
      unfold intOf; rw [hI.exports v (by have := h0.1.lits_eq; omega)]]
    have e : intOf k0 E = intOf k E := by unfold intOf; rw [he0]
    rw [e]; exact ho0 _
  · show k1.exports[v]! = _
    rw [hI.exports v (by rw [he0]; exact hv), he0]
  · show k1.assumptions.push ilit = _
    rw [c8, hA0]
  · show ilit.toNat < k1.lits
    have := hI.lit.1
    rw [hI.impS.lits_eq]; omega

/-! ### `kitten_flip_literal` -/

private theorem semFindTrue_spec (k : Kitten) (c : Nat) (i n : Nat) (repl : UInt32) (v : Int8)
    (hv : ¬ v > 0) :
    let r := k.findTrue c i n repl v
    r.2.2 > 0 → i ≤ r.1 ∧ r.1 < n ∧ r.2.1 = k.klit c r.1 := by
  induction hn : n - i generalizing i repl v with
  | zero =>
    rw [findTrue, ite_eq_right (by omega)]
    dsimp only
    intro h; exact absurd h hv
  | succ m ih =>
    rw [findTrue, ite_eq_left (by omega)]
    dsimp only
    split
    · intro _; exact ⟨Nat.le_refl _, by omega, rfl⟩
    · rename_i hlt
      intro h
      obtain ⟨h1, h2, h3⟩ := ih (i + 1) _ _ hlt (by omega) h
      exact ⟨by omega, h2, h3⟩

/-- The arena `A'` keeps the clauses of `A`, has no other clauses and the same flags. -/
structure ArenaMv (ant : Bool) (A A' : Array UInt32) : Prop where
  keeps : Keeps ant A A'
  cl : ∀ c, IsCl ant A' c → IsCl ant A c
  flags : ∀ c, IsCl ant A c → A'[c + 2]! = A[c + 2]!

theorem ArenaMv.refl (ant : Bool) (A : Array UInt32) : ArenaMv ant A A :=
  ⟨Keeps.refl _ _, fun _ h => h, fun _ _ => rfl⟩

/-- Moving a watch keeps `ArenaMv`. -/
theorem ArenaMv.mvA {ant : Bool} {A B : Array UInt32} (h : ArenaMv ant A B)
    (hp : Parse ant B 0 (starts ant B 0)) {c : Nat} (hc : IsCl ant B c) {r : Nat} (hr : 2 ≤ r)
    (hrs : r < csize B c) {other replacement notLit : UInt32}
    (hrep : replacement.toNat = clit B c r)
    (hw : (notLit.toNat = clit B c 0 ∧ other.toNat = clit B c 1) ∨
      (notLit.toNat = clit B c 1 ∧ other.toNat = clit B c 0)) :
    ArenaMv ant A (Kitten.mvA B c other replacement notLit r) := by
  obtain ⟨hst, _⟩ := mvA_starts (other := other) (replacement := replacement) (notLit := notLit)
    hp hc hr hrs
  refine ⟨h.keeps.trans (Keeps.mvA hp hc hr hrs hrep hw), fun d hd => h.cl d ?_, fun d hd => ?_⟩
  · unfold IsCl at hd ⊢; rw [hst] at hd; exact hd
  · have hdB := h.keeps.cl d hd
    have h0 := lit_ne_header hp hc hdB (j := 0) (by omega)
    have h1 := lit_ne_header hp hc hdB (j := 1) (by omega)
    have h2 := lit_ne_header hp hc hdB (j := r) hrs
    rw [mvA_get_ne hp hc hr hrs (by omega) (by omega) (by omega), h.flags d hd]

/-- The invariant of the watch loop of `flip_literal` started from `k0` with its watches of
  `nl` detached. -/
private structure FSm (k0 k : Kitten) (nl : UInt32) (ws : Array Katch) (p q : Nat) : Prop where
  ks : KSb k (vwl k nl.toNat (ws.toList.take q ++ ws.toList.drop p))
  qp : q ≤ p
  ps : p ≤ ws.size
  shape : ∃ A W, k = { k0 with klauses := A, watches := W }
  mv : ArenaMv k0.antecedents k0.klauses k.klauses

private theorem FSm.watch {k0 k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat}
    (h : FSm k0 k nl ws p q) (hp : p < ws.size) : WatchOK k.antecedents k.klauses nl.toNat ws[p] :=
  h.ks.watch.ok nl.toNat ws[p] (by unfold vwl; rw [ite_eq_left rfl]; exact mem_vlist ws hp)

private theorem FSm.keep {k0 k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat}
    (h : FSm k0 k nl ws p q) (hp : p < ws.size) : FSm k0 k nl (ws.set! q ws[p]) (p + 1) (q + 1) := by
  refine ⟨?_, by have := h.qp; omega, by simp; omega, h.shape, h.mv⟩
  rw [vlist_keep ws h.qp hp]; exact h.ks

private theorem FSm.move {k0 k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat}
    (h : FSm k0 k nl ws p q) (hp : p < ws.size) {r : Nat} {repl : UInt32} {v : Int8}
    (hf : k.findTrue ws[p].ref.toNat 2 (k.ksize ws[p].ref.toNat).toNat INVALID (-1) =
      (r, repl, v)) (hv : v > 0) :
    FSm k0 ((k.moveWatch ws[p].ref.toNat (otherLit k nl ws[p]) repl nl r).watchKlause repl ws[p].ref)
      nl (ws.set! q ws[p]) (p + 1) (q + 1 - 1) := by
  have hw := h.watch hp
  have hspec := semFindTrue_spec k ws[p].ref.toNat 2 (k.ksize ws[p].ref.toNat).toNat
    INVALID (-1) (by decide)
  rw [hf] at hspec
  obtain ⟨hr2, hrs, hrep⟩ := hspec hv
  dsimp only at hr2 hrs hrep
  have hrs' : r < csize k.klauses ws[p].ref.toNat := hrs
  have h3 : 3 ≤ csize k.klauses ws[p].ref.toNat := by omega
  have hks : KSb k (vwl k nl.toNat (ws.toList.take q ++ ws[p] :: ws.toList.drop (p + 1))) := by
    rw [← toList_drop_cons ws hp]; exact h.ks
  obtain ⟨hk', _⟩ := hks.move (other := otherLit k nl ws[p]) (replacement := repl) hw.cl h3 hr2
    hrs' (by rw [hrep]; rfl) (otherLit_spec hw)
  obtain ⟨A, W, e⟩ := h.shape
  have ha : k.antecedents = k0.antecedents := by rw [e]
  refine ⟨?_, by have := h.qp; omega, by simp; omega, ?_, ?_⟩
  · rw [show q + 1 - 1 = q by omega, vlist_drop ws _ h.qp hp]; exact hk'
  · rw [moveWatch_watchKlause_eq, e]; exact ⟨_, _, rfl⟩
  · rw [moveWatch_watchKlause_eq]
    have hp' := h.ks.arena.parse
    have hc := hw.cl
    rw [ha] at hp' hc
    exact h.mv.mvA hp' hc hr2 hrs' (by rw [hrep]; rfl) (otherLit_spec hw)

private def FPostS (k0 : Kitten) (nl : UInt32) (r : WRes) : Prop := FSm k0 r.k nl r.ws r.p r.q

private theorem semFlipLoop_spec (k0 : Kitten) (nl : UInt32) (n : Nat) :
    ∀ (k : Kitten) (ws : Array Katch) (p q : Nat) (ticks : UInt64), ws.size - p = n →
      FSm k0 k nl ws p q → FPostS k0 nl (flipLoop k nl ws p q ticks) := by
  induction n with
  | zero =>
    intro k ws p q ticks hn h
    have hp : ¬ p < ws.size := by omega
    rw [flipLoop, dite_eq_right hp]
    exact h
  | succ n ih =>
    intro k ws p q ticks hn h
    have hp : p < ws.size := by omega
    have hs : (ws.set! q ws[p]).size - (p + 1) = n := by simp only [Array.size_set!]; omega
    rw [flipLoop, dite_eq_left hp]
    dsimp only
    split
    · exact ih _ _ _ _ _ hs (h.keep hp)
    · split
      · exact ih _ _ _ _ _ hs (h.keep hp)
      · generalize hf : k.findTrue ws[p].ref.toNat 2 (k.ksize ws[p].ref.toNat).toNat
          INVALID (-1) = fr
        obtain ⟨r, repl, v⟩ := fr
        dsimp only
        split
        · rename_i hv
          exact ih _ _ _ _ _ hs (h.move hp hf hv)
        · exact h.keep hp

/-- The watch loop of `flip_literal` starts with the watches of `nl` detached. -/
private theorem FSm.init {k : Kitten} (h : KS k) {nl : UInt32} :
    FSm k { k with watches := k.watches.set! nl.toNat #[] } nl k.watches[nl.toNat]! 0 0 := by
  refine ⟨?_, Nat.le_refl _, Nat.zero_le _, ⟨_, _, rfl⟩, ArenaMv.refl _ _⟩
  have e : vwl { k with watches := k.watches.set! nl.toNat #[] } nl.toNat
      ((k.watches[nl.toNat]!).toList.take 0 ++ (k.watches[nl.toNat]!).toList.drop 0) =
      wlOf k := by
    funext l
    unfold vwl
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    by_cases e : l = nl.toNat
    · subst e; rw [ite_eq_left rfl]; rfl
    · rw [ite_eq_right e]; unfold wlOf; dsimp only; rw [gs_ne _ _ (Ne.symm e)]
  rw [e]
  exact h.toKSb.setWatches _ (by simp)

/-- The literal of the variable of `lit` that `flip_literal` flips. -/
private theorem semFlipLit {k : Kitten} (h : KS k) {lit : UInt32} (hl : lit.toNat < k.lits)
    (b : Prop) [Decidable b] :
    (if b then lit ^^^ 1 else lit).toNat < k.lits ∧
      (if b then lit ^^^ 1 else lit).toNat / 2 = lit.toNat / 2 := by
  have hev : k.lits % 2 = 0 := by rw [h.lits_eq]; omega
  by_cases hb : b
  · rw [ite_eq_left hb, toNat_xor_one]; exact ⟨xor_one_lt hev hl, xor_one_div _⟩
  · rw [ite_eq_right hb]; exact ⟨hl, rfl⟩

/-- The state after the watch loop of `flip_literal` (status 10): an arena that keeps the clauses,
  with new watches and embedding. -/
private theorem flip_kL {k : Kitten} (h : KInv k) (hu : KSemU k) (hs : k.status = 10)
    {A : Array UInt32} (hmv : ArenaMv k.antecedents k.klauses A) (W : Array (Array Katch))
    (E : Embedding) :
    KSemU { k with klauses := A, watches := W, kissat := E } ∧
      OrigEq k { k with klauses := A, watches := W, kissat := E } := by
  have hf : k.outOfResources = false := h.1.status_flag (by rw [hs]; decide)
  refine ⟨hu.transfer (h.2.2 hf).ant h.1.inc (fun hs' => absurd hs' (by rw [hs]; decide))
    hmv.keeps (fun c hc => hmv.cl c hc) (fun c hc => ?_) rfl rfl rfl rfl (fun _ => Iff.rfl)
    rfl rfl rfl rfl rfl rfl rfl, OrigEq.of_keeps rfl hmv.keeps (fun c hc hn => absurd (hmv.cl c hc) hn)⟩
  unfold isCore kflags
  show (A[c + 2]! &&& CORE_FLAG != 0) = _
  rw [hmv.flags c hc]

/-- Flipping the values of a variable that is not at the root level keeps the invariant. -/
private theorem flip_kF {k : Kitten} (h : KSemU k) {l : UInt32} (hlev : k.levels[l.toNat / 2]! ≠ 0) :
    KSemU { k with values := (k.values.set! l.toNat (-1)).set! (l ^^^ 1).toNat 1 } := by
  have hget : ∀ x : Nat, x / 2 ≠ l.toNat / 2 →
      ((k.values.set! l.toNat (-1)).set! (l ^^^ 1).toNat 1)[x]! = k.values[x]! := by
    intro x hx
    rw [gs_ne _ _ (fun e => hx (by rw [← e, toNat_xor_one, xor_one_div])),
      gs_ne _ _ (fun e => hx (by rw [← e]))]
  refine h.frameR rfl rfl (fun v hv hv2 hv3 => ?_) rfl rfl rfl rfl rfl rfl
  have hvl : v ≠ l.toNat / 2 := fun e => hlev (by rw [← e]; exact hv3)
  have hv2' : k.values[2 * v]! ≠ 0 := by rw [← hget _ (by omega)]; exact hv2
  have hr := h.root v hv hv2' hv3
  exact hr.keepsS (Keeps.refl _ _) rfl rfl (hget _ (by rw [hr.2.2.2.1]; exact hvl)) id

/-- `flip_literal` (status 10) keeps the semantic invariant and the original clauses. -/
theorem flipLiteral_sem {k : Kitten} (h : KInv k) (hsem : KSem k) (hs : k.status = 10)
    {lit : UInt32} (hl : lit.toNat < k.lits) :
    KSem (k.flipLiteral lit).2 ∧ OrigEq k (k.flipLiteral lit).2 ∧
      (k.flipLiteral lit).2.exports = k.exports := by
  have hks := h.1
  have hf : k.outOfResources = false := hks.status_flag (by rw [hs]; decide)
  have hu := hsem hf
  unfold Kitten.flipLiteral
  by_cases h0 : (k.levels[(lit / 2).toNat]! == 0) = true
  · rw [ite_eq_left h0]
    exact ⟨hsem, OrigEq.refl k, rfl⟩
  rw [ite_eq_right h0]
  have hd : (lit / 2).toNat = lit.toNat / 2 := by simp
  obtain ⟨hl', hdiv⟩ := semFlipLit hks hl (k.values[lit.toNat]! < 0)
  dsimp only
  generalize (if k.values[lit.toNat]! < 0 then lit ^^^ 1 else lit) = l at hl' hdiv ⊢
  have hlev : k.levels[l.toNat / 2]! ≠ 0 := by rw [hdiv, ← hd]; simpa using h0
  generalize hws : k.watches[l.toNat]! = ws
  generalize hk0 : ({ k with watches := k.watches.set! l.toNat #[] } : Kitten) = k0
  have hfs : FSm k k0 l ws 0 0 := by rw [← hk0, ← hws]; exact FSm.init hks
  generalize UInt64.ofNat ((8 * ws.size) >>> 7) + 1 = ticks
  have hpost := semFlipLoop_spec k l ws.size k0 ws 0 0 ticks (Nat.sub_zero _) hfs
  generalize flipLoop k0 l ws 0 0 ticks = r at hpost
  obtain ⟨A, W, hr⟩ := hpost.shape
  have hmv := hpost.mv
  generalize (copyTail r.ws r.p r.q).shrink (r.q + (r.ws.size - r.p)) = W'
  have hL : KSemU { r.k with
      watches := r.k.watches.set! l.toNat W'
      kissat := { r.k.kissat with kitten_ticks := r.k.kissat.kitten_ticks + r.ticks } } ∧
      OrigEq k { r.k with
        watches := r.k.watches.set! l.toNat W'
        kissat := { r.k.kissat with kitten_ticks := r.k.kissat.kitten_ticks + r.ticks } } := by
    rw [hr]; rw [hr] at hmv; exact flip_kL h hu hs hmv _ _
  have hex : r.k.exports = k.exports := by rw [hr]
  have hlev2 : r.k.levels[l.toNat / 2]! ≠ 0 := by rw [hr]; exact hlev
  by_cases hc : (r.conflict == 1) = true
  · rw [ite_eq_left hc]
    exact ⟨fun _ => flip_kF hL.1 hlev2, hL.2, hex⟩
  · rw [ite_eq_right hc]
    exact ⟨fun _ => hL.1, hL.2, hex⟩

/-- `kitten_flip_literal` (status 10) keeps the semantic invariant, the original clauses and the
  exports. -/
theorem KSem.kittenFlipLiteral {k : Kitten} (h : KInv k) (hsem : KSem k) (elit : UInt32)
    (hs : k.status = 10) :
    KSem (k.kittenFlipLiteral elit hs).2 ∧ OrigEq k (k.kittenFlipLiteral elit hs).2 ∧
      (k.kittenFlipLiteral elit hs).2.exports = k.exports := by
  unfold Kitten.kittenFlipLiteral
  split
  · exact ⟨hsem, OrigEq.refl k, rfl⟩
  · rename_i ilit he
    split
    · exact ⟨hsem, OrigEq.refl k, rfl⟩
    · exact flipLiteral_sem h hsem hs (internalLit?_spec h.1 he).1

end Kitten
end LeanKissat
