import LeanKissat.Proofs.KittenUnits

/-!
# Kitten proofs: the trail invariant under assignments
-/

namespace LeanKissat
namespace Kitten

/-! ### Learned clauses keep the antecedent invariant -/

theorem AntOK.lArena {ant : Bool} {A : Array UInt32} (hp : Parse ant A 0 (starts ant A 0))
    (hA : AntOK ant A) (K R : Array UInt32) (hK : K.size < 2 ^ 32) (hR : lAux ant R < 2 ^ 32)
    (hRc : ant = true → ∀ y ∈ R, IsCl ant A y.toNat) : AntOK ant (lArena ant A K R) := by
  intro ha c hc hfl j hj
  have hcl := isCl_lArena ant A K R hp hK hR
  rcases (hcl c).mp hc with hc | rfl
  · have hb := IsCl.bounds hp hc
    have hn := nextK_ge ant A c
    rw [lArena_lt ant A K R (by omega)] at hfl
    rw [lArena_lt ant A K R (by omega)] at hj
    have hnx : nextK ant A c = c + 3 + csize A c + A[c]!.toNat := by
      unfold nextK csize; subst ha; simp only [Bool.true_and, hfl, ↓reduceIte]
    have hpos : c + 3 + csize A c + j < A.size := by omega
    rw [csize_lArena_old ant A K R hp hc, lArena_lt ant A K R hpos]
    obtain ⟨h1, h2⟩ := hA ha c hc hfl j hj
    exact ⟨(hcl _).mpr (Or.inl h1), h2⟩
  · rw [lArena_aux] at hj
    have hl : lAux ant R = R.size := by unfold lAux; rw [ha]; rfl
    rw [toNat_ofNat_lt hR, hl] at hj
    rw [csize_lArena_new ant A K R hK, lArena_R ant A K R (by rw [hl]; exact hj)]
    have hm : R[j]! ∈ R := by rw [getElem!_pos R j hj]; exact Array.getElem_mem hj
    have h1 := hRc ha _ hm
    exact ⟨(hcl _).mpr (Or.inl h1), (IsCl.bounds hp h1).1⟩

/-! ### The reason of an assignment -/

/-- The reason `r` of an assignment of `x` in the search: above the root level a decision above
  all levels on the trail or a clause with `x` at position 0 or 1 and the other literals false;
  at the root level a unit clause of `x` or a clause with `x` and the other literals false. -/
def GoodReason (k : Kitten) (x r : UInt32) : Prop :=
  (k.level ≠ 0 →
    (r = INVALID ∧ ∀ i, i < k.trail.size → k.levels[k.trail[i]!.toNat / 2]! < k.level) ∨
    (IsClK k r.toNat ∧
      (∃ j, j < 2 ∧ j < csize k.klauses r.toNat ∧ clit k.klauses r.toNat j = x.toNat) ∧
      ∀ j, j < csize k.klauses r.toNat → clit k.klauses r.toNat j ≠ x.toNat →
        k.values[clit k.klauses r.toNat j]! = -1)) ∧
  (k.level = 0 →
    (IsClK k r.toNat ∧ csize k.klauses r.toNat = 1 ∧ r ∈ k.units ∧
      clit k.klauses r.toNat 0 = x.toNat) ∨
    (IsClK k r.toNat ∧ 2 ≤ csize k.klauses r.toNat ∧
      ∀ j, j < csize k.klauses r.toNat → clit k.klauses r.toNat j ≠ x.toNat →
        k.values[clit k.klauses r.toNat j]! = -1))

theorem GoodReason.ks {k : Kitten} {x r : UInt32} (h : GoodReason k x r) :
    k.level = 0 → IsClK k r.toNat ∨ (k.ksize r.toNat).toNat ≤ 1 ∨ MAX_REF ≤ k.klauses.size :=
  fun h0 => by rcases h.2 h0 with h | h; · exact Or.inl h.1
               · exact Or.inl h.1

/-- An assigned variable at level 0 has a unit reason. -/
theorem KT.rootOK {k : Kitten} (h : KT k) (h0 : k.level = 0) {v : Nat} (hv : v < k.lits / 2)
    (ha : k.values[2 * v]! ≠ 0) : RootOK k v := by
  apply h.root v hv ha
  rcases h.assigned v hv ha with ⟨i, hi, e⟩ | ⟨e, _⟩
  · have := h.level_le i hi; rw [e, h0] at this
    exact UInt32.le_zero_iff.mp this
  · exact e

/-- A literal with a nonzero value has an assigned variable. -/
theorem ValsP.var {V : Array Int8} {lits : Nat} (h : ValsP V lits) (hs : lits % 2 = 0) {y : Nat}
    (hy : V[y]! ≠ 0) : y < lits ∧ V[2 * (y / 2)]! ≠ 0 := by
  refine ⟨Classical.byContradiction fun hl => hy (h.inactive y (by omega)), ?_⟩
  rcases same_var (x := 2 * (y / 2)) (y := y) (by omega) with e | e
  · rw [e]; exact hy
  · rw [e, h.neg]; intro h2; exact hy (by have := congrArg Neg.neg h2; simpa using this)

/-- What `assign` does to the arena, the units and the reasons, when the arena is not full. -/
theorem assign_frame {k : Kitten} (hA : AntOK k.antecedents k.klauses)
    (hR : k.level = 0 → ∀ v, v < k.lits / 2 → k.values[2 * v]! ≠ 0 → RootOK k v)
    {wl : Nat → List Katch} (hk : KSb k wl)
    (hres0 : k.resolved = #[]) (hkl0 : k.klause = #[]) {x r : UInt32} (hr : GoodReason k x r)
    (hf : (k.assign x r).outOfResources = false) :
    ∃ (A U : Array UInt32) (rr : UInt32),
      (k.assign x r).klauses = A ∧ (k.assign x r).units = U ∧
      (k.assign x r).reasons = k.reasons.set! (x.toNat / 2) rr ∧
      Ext k.antecedents k.klauses A ∧ AntOK k.antecedents A ∧ (∀ u ∈ k.units, u ∈ U) ∧
      (k.level ≠ 0 → A = k.klauses ∧ rr = r) ∧
      (k.level = 0 → rr ∈ U ∧ IsCl k.antecedents A rr.toNat ∧ csize A rr.toNat = 1 ∧
        clit A rr.toNat 0 = x.toNat) := by
  have hp := hk.arena.parse
  by_cases h0 : k.level = 0
  · rw [assign_eq0 k x r h0] at hf ⊢
    have hres : (assign0 k x).resolved = #[] := hres0
    have hkl : (assign0 k x).klause = #[] := hkl0
    rcases rootReason_cases (assign0 k x) x r hres hkl with ⟨hle, e⟩ | ⟨hgt, hlt, R, E, e, hRsz, _, hRm⟩ |
        ⟨_, _, e⟩
    · rw [e]
      rcases hr.2 h0 with ⟨hc, hc1, hu, hl0⟩ | ⟨_, h2, _⟩
      · refine ⟨k.klauses, k.units, r, rfl, rfl, by rw [toNat_div_two]; rfl, Ext.refl _ _, hA,
          fun _ hu => hu, fun h1 => absurd h0 h1, fun _ => ⟨hu, hc, hc1, hl0⟩⟩
      · exfalso; have : csize k.klauses r.toNat = ((assign0 k x).ksize r.toNat).toNat := rfl
        omega
    · rw [e]
      have hK : (#[x] : Array UInt32).size < 2 ^ 32 := by simp
      have hRs : lAux k.antecedents R < 2 ^ 32 := by
        unfold lAux; split
        · have := hk.lits_le_pow
          rcases hr.2 h0 with ⟨hc, _⟩ | ⟨hc, _⟩ <;>
          · have := hk.csize_le hc
            have : ((assign0 k x).ksize r.toNat).toNat = csize k.klauses r.toNat := rfl
            omega
        · omega
      have hlt' : k.klauses.size < MAX_REF := hlt
      have hsz : (UInt32.ofNat k.klauses.size).toNat = k.klauses.size :=
        toNat_ofNat_lt (by unfold MAX_REF at hlt'; omega)
      refine ⟨lArena k.antecedents k.klauses #[x] R, k.units.push (UInt32.ofNat k.klauses.size),
        UInt32.ofNat k.klauses.size, rfl, rfl, by rw [toNat_div_two]; rfl,
        Ext.lArena hp _ _ hK hRs, ?_, fun u hu => Array.mem_push_of_mem _ hu,
        fun h1 => absurd h0 h1, fun _ => ⟨Array.mem_push_self .., ?_, ?_, ?_⟩⟩
      · apply AntOK.lArena hp hA _ _ hK hRs
        intro _ y hy
        rcases hRm y hy with rfl | ⟨j, hj, hne, rfl⟩
        · rcases hr.2 h0 with ⟨hc, _⟩ | ⟨hc, _⟩ <;> exact hc
        · have hcs : j < csize k.klauses r.toNat := hj
          rcases hr.2 h0 with ⟨_, hc1, _, hl0⟩ | ⟨hc, _, hneg⟩
          · exfalso; apply hne
            have : j = 0 := by omega
            subst this
            exact UInt32.toNat_inj.mp hl0
          · have hne' : clit k.klauses r.toNat j ≠ x.toNat := fun e' =>
              hne (UInt32.toNat_inj.mp e')
            have hneg' := hneg j hcs hne'
            have hl := hk.arena.lit_lt _ hc j hcs
            have hy : k.values[clit k.klauses r.toNat j]! ≠ 0 := by rw [hneg']; decide
            obtain ⟨_, hvar⟩ := hk.vals.var (by rw [hk.lits_eq]; omega) hy
            have hro := hR h0 (clit k.klauses r.toNat j / 2)
              (by have := hk.lits_eq; omega) hvar
            have e1 : ((assign0 k x).klit r.toNat j / 2).toNat = clit k.klauses r.toNat j / 2 := by
              rw [toNat_div_two]; rfl
            show IsClK k ((assign0 k x).reasons[((assign0 k x).klit r.toNat j / 2).toNat]!).toNat
            rw [e1]
            exact hro.2.1
      · rw [hsz]; exact (isCl_lArena _ _ _ _ hp hK hRs _).mpr (Or.inr rfl)
      · rw [hsz, csize_lArena_new _ _ _ _ hK]; rfl
      · rw [hsz, clit_lArena_new _ _ _ _ (by simp)]; rfl
    · rw [e] at hf; simp at hf
  · obtain ⟨A, U, L, E, F, rr, e, _, hne⟩ := assign_shape k x r hres0 hkl0
    obtain ⟨e1, e2, _, _, _, e6⟩ := hne h0
    rw [e]
    refine ⟨k.klauses, k.units, r, e1, e2, ?_, Ext.refl _ _, hA,
      fun _ hu => hu, fun _ => ⟨rfl, rfl⟩, fun h1 => absurd h1 h0⟩
    show k.reasons.set! (x / 2).toNat rr = _
    rw [e6, toNat_div_two]

/-! ### `assign` keeps the trail invariant -/

theorem QOK.values {k k' : Kitten} (h : QOK k) (hl : k'.lits = k.lits) (hf : k'.qfirst = k.qfirst)
    (hla : k'.qlast = k.qlast) (hn : k'.lnext = k.lnext) (hp : k'.lprev = k.lprev)
    (hs : k'.lstamp = k.lstamp) (hq : k'.qstamp = k.qstamp) (hse : k'.qsearch = k.qsearch)
    (hv : ∀ y : Nat, k.values[y]! ≠ 0 → k'.values[y]! = k.values[y]!) : QOK k' := by
  obtain ⟨Q, h1, h2⟩ := h
  refine ⟨Q, ?_, ?_⟩
  · rw [hl, hf, hla, hn, hp]; exact h1
  · rw [hs, hq, hse]
    refine ⟨h2.inc, h2.lt, fun hQ => ?_⟩
    obtain ⟨e1, e2⟩ := h2.search hQ
    exact ⟨e1, fun x hx hlt => by rw [hv _ (e2 x hx hlt)]; exact e2 x hx hlt⟩

/-- `assign` keeps the trail invariant. The state may have its level raised by one over a state
  with the invariant when all literals are propagated (a decision). -/
theorem KT.assignL {k : Kitten} {L : UInt32} (h : KT { k with level := L })
    (hL : k.level = L ∨ (k.level.toNat = L.toNat + 1 ∧ k.propagated.toNat = k.trail.size))
    {wl : Nat → List Katch} (hk : KSb k wl)
    (hres0 : k.resolved = #[]) (hkl0 : k.klause = #[]) {x r : UInt32}
    (hx : x.toNat < k.lits) (hv : k.values[x.toNat]! = 0) (hr : GoodReason k x r)
    (hf : (k.assign x r).outOfResources = false) : KT (k.assign x r) := by
  have hLe : L ≤ k.level := by
    rcases hL with e | ⟨e, _⟩
    · rw [e]; exact UInt32.le_refl _
    · rw [UInt32.le_iff_toNat_le]; omega
  have hl0 : k.level = 0 → L = 0 := fun h0 => by
    rcases hL with e | ⟨e, _⟩
    · rw [← e]; exact h0
    · rw [h0] at e; simp at e
  have hA0 : AntOK k.antecedents k.klauses := h.ant
  have hR0 : k.level = 0 → ∀ v, v < k.lits / 2 → k.values[2 * v]! ≠ 0 → RootOK k v :=
    fun h0 v hv ha => h.rootOK (hl0 h0) hv ha
  have hq0 : QOK k := h.qok
  have hasg : ∀ v, v < k.lits / 2 → k.values[2 * v]! ≠ 0 →
      (∃ i, OnTrail k.trail v i) ∨ (k.levels[v]! = 0 ∧ RootOK k v) := h.assigned
  have hlevs : ∀ ℓ, k.assumptions.size < ℓ → ℓ ≤ L.toNat →
      ∃ i, i < k.trail.size ∧ (k.levels[k.trail[i]!.toNat / 2]!).toNat = ℓ := h.levels
  obtain ⟨A, U, rr, eA, eU, eR, hext, hant, hU, hne0, h0r⟩ :=
    assign_frame hA0 hR0 hk hres0 hkl0 hr hf
  have hPF := PFrame.assign hk hres0 hkl0 hx hv (reason := r)
  obtain ⟨A', U', L', E', F', rr', e, _, _⟩ := assign_shape k x r hres0 hkl0
  have eT : (k.assign x r).trail = k.trail.push x := by rw [e]
  have eV : (k.assign x r).values = (k.values.set! x.toNat 1).set! (x.toNat ^^^ 1) (-1) := by
    rw [e, toNat_xor_one]
  have eL : (k.assign x r).levels = k.levels.set! (x.toNat / 2) k.level := by
    rw [e, toNat_div_two]
  have eAnt : (k.assign x r).antecedents = k.antecedents := hPF.antecedents
  generalize hk' : k.assign x r = k' at *
  -- basic facts
  have hsz := hk.values_size
  have hle := hk.lits_le
  have hev := hk.size_even
  have hlits := hk.lits_eq
  have hx' : x.toNat < k.values.size := by omega
  have hx1 : x.toNat ^^^ 1 < k.values.size := xor_one_lt (by rw [hsz]; exact hev) hx'
  have hv1 : k.values[x.toNat ^^^ 1]! = 0 := by rw [hk.vals.neg, hv]; rfl
  have hvs : x.toNat / 2 < k.levels.size := by rw [hk.levels_size]; omega
  have hrs : x.toNat / 2 < k.reasons.size := by rw [hk.reasons_size]; omega
  have gV : ∀ y : Nat, k'.values[y]! =
      if y = x.toNat then 1 else if y = x.toNat ^^^ 1 then -1 else k.values[y]! := fun y => by
    rw [eV]; exact assign_vals_get _ y hx' hx1
  have gL : ∀ w : Nat, k'.levels[w]! = if w = x.toNat / 2 then k.level else k.levels[w]! :=
    fun w => by
      rw [eL, gs]
      by_cases e : w = x.toNat / 2
      · subst e; simp [hvs]
      · simp [e, Ne.symm e]
  have gR : ∀ w : Nat, k'.reasons[w]! = if w = x.toNat / 2 then rr else k.reasons[w]! :=
    fun w => by
      rw [eR, gs]
      by_cases e : w = x.toNat / 2
      · subst e; simp [hrs]
      · simp [e, Ne.symm e]
  have gT : ∀ i, i < k.trail.size → k'.trail[i]! = k.trail[i]! := fun i hi => by
    rw [eT, gpush_lt _ _ hi]
  have gTn : k'.trail[k.trail.size]! = x := by rw [eT, gpush_eq]
  have hTs : k'.trail.size = k.trail.size + 1 := by rw [eT]; simp
  -- assigned literals are not of the variable of x
  have hne : ∀ y : Nat, k.values[y]! ≠ 0 → y / 2 ≠ x.toNat / 2 := fun y hy e' => by
    rcases same_var e' with e'' | e''
    · rw [e''] at hy; exact hy hv
    · rw [e''] at hy; exact hy hv1
  have hmono : ∀ y : Nat, k.values[y]! ≠ 0 → k'.values[y]! = k.values[y]! := fun y hy => by
    rw [gV]
    have h1 : y ≠ x.toNat := fun e' => hne y hy (by rw [e'])
    have h2 : y ≠ x.toNat ^^^ 1 := fun e' => hne y hy (by rw [e', xor_one_div])
    simp [h1, h2]
  have htv : ∀ i, i < k.trail.size → k.values[k.trail[i]!.toNat]! ≠ 0 := fun i hi =>
    (h.trail_lit i hi).2
  have htne : ∀ i, i < k.trail.size → k.trail[i]!.toNat / 2 ≠ x.toNat / 2 := fun i hi =>
    hne _ (htv i hi)
  have hV1 : k'.values[x.toNat]! = 1 := by rw [gV]; simp
  -- transfer of root reasons and reasons
  have hroot : ∀ w, RootOK k w → w ≠ x.toNat / 2 → RootOK k' w := by
    intro w ⟨r1, r2, r3, r4, r5⟩ hw
    obtain ⟨c1, c2, c3⟩ := hext _ r2
    have e0 : k'.reasons[w]! = k.reasons[w]! := by rw [gR, ite_eq_right hw]
    unfold RootOK IsClK
    rw [e0, eU, eA, eAnt, c2, c3 0 (by omega), hmono _ (by rw [r5]; decide)]
    exact ⟨hU _ r1, c1, r3, r4, r5⟩
  have hreason : ∀ i, i < k.trail.size → ReasonOK k i → ReasonOK k' i := by
    intro i hi ⟨r1, ⟨j, hj1, hj2, hj3⟩, r3⟩
    have ti := gT i hi
    have hw := htne i hi
    have e0 : k'.reasons[k.trail[i]!.toNat / 2]! = k.reasons[k.trail[i]!.toNat / 2]! := by
      rw [gR, ite_eq_right hw]
    obtain ⟨c1, c2, c3⟩ := hext _ r1
    unfold ReasonOK IsClK
    dsimp only
    rw [ti, e0, eA, eAnt, c2]
    refine ⟨c1, ⟨j, hj1, hj2, by rw [c3 j hj2]; exact hj3⟩, fun j' hj' hne' => ?_⟩
    rw [c3 j' hj'] at hne' ⊢
    obtain ⟨d1, d2⟩ := r3 j' hj' hne'
    have hy : k.values[clit k.klauses k.reasons[k.trail[i]!.toNat / 2]!.toNat j']! ≠ 0 := by
      rw [d1]; decide
    refine ⟨by rw [hmono _ hy]; exact d1, ?_⟩
    rw [gL, ite_eq_right (hne _ hy), gL, ite_eq_right hw]
    rcases d2 with d2 | ⟨i', hi', hi'1, hi'2⟩
    · exact Or.inl d2
    · exact Or.inr ⟨i', hi', by rw [hTs]; omega, by rw [gT i' hi'1]; exact hi'2⟩
  have hVw : ∀ w, w ≠ x.toNat / 2 → k'.values[2 * w]! = k.values[2 * w]! := fun w hw => by
    rw [gV]
    have h1 : 2 * w ≠ x.toNat := fun e' => hw (by omega)
    have h2 : 2 * w ≠ x.toNat ^^^ 1 := fun e' => hw (by have := xor_one_div x.toNat; omega)
    simp [h1, h2]
  have gTv : ∀ i, i < k.trail.size →
      k'.levels[k'.trail[i]!.toNat / 2]! = k.levels[k.trail[i]!.toNat / 2]! := fun i hi => by
    rw [gT i hi, gL, ite_eq_right (htne i hi)]
  have gTvn : k'.levels[k'.trail[k.trail.size]!.toNat / 2]! = k.level := by
    rw [gTn, gL, ite_eq_left rfl]
  have gTr : ∀ i, i < k.trail.size →
      k'.reasons[k'.trail[i]!.toNat / 2]! = k.reasons[k.trail[i]!.toNat / 2]! := fun i hi => by
    rw [gT i hi, gR, ite_eq_right (htne i hi)]
  have gTrn : k'.reasons[k'.trail[k.trail.size]!.toNat / 2]! = rr := by
    rw [gTn, gR, ite_eq_left rfl]
  refine ⟨⟨?_, ?_, ?_, hPF.counter h.counter, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- trail_lit
    intro i hi
    rw [hTs] at hi
    rw [hPF.lits]
    by_cases hin : i < k.trail.size
    · rw [gT i hin]; exact ⟨hk.trail_lt i hin, by rw [hmono _ (htv i hin)]; exact htv i hin⟩
    · have : i = k.trail.size := by omega
      subst this; rw [gTn]; exact ⟨hx, by rw [hV1]; decide⟩
  · -- trail_nodup
    intro i j hi hj hij
    rw [hTs] at hi hj
    by_cases hin : i < k.trail.size <;> by_cases hjn : j < k.trail.size
    · rw [gT i hin, gT j hjn]; exact h.trail_nodup i j hin hjn hij
    · have : j = k.trail.size := by omega
      subst this; rw [gT i hin, gTn]; exact htne i hin
    · have : i = k.trail.size := by omega
      subst this; rw [gT j hjn, gTn]; exact fun e' => htne j hjn e'.symm
    · omega
  · -- assigned
    intro w hw hval
    rw [hPF.lits] at hw
    by_cases hwv : w = x.toNat / 2
    · left; exact ⟨k.trail.size, by rw [hTs]; omega, by rw [gTn]; exact hwv.symm⟩
    · rw [hVw w hwv] at hval
      rcases hasg w hw hval with ⟨i, hi1, hi2⟩ | ⟨e1, e2⟩
      · left; exact ⟨i, by rw [hTs]; omega, by rw [gT i hi1]; exact hi2⟩
      · right; exact ⟨by rw [gL, ite_eq_right hwv]; exact e1, hroot w e2 hwv⟩
  · -- qok
    exact QOK.values hq0 hPF.lits hPF.qfirst hPF.qlast hPF.lnext hPF.lprev hPF.lstamp
      hPF.qstamp hPF.qsearch hmono
  · -- ant
    show AntOK k'.antecedents k'.klauses
    rw [eAnt, eA]; exact hant
  · -- trail_true
    intro i hi
    rw [hTs] at hi
    by_cases hin : i < k.trail.size
    · rw [gT i hin, hmono _ (htv i hin)]; exact h.trail_true i hin
    · have : i = k.trail.size := by omega
      subst this; rw [gTn]; exact hV1
  · -- level_le
    intro i hi
    rw [hTs] at hi
    rw [hPF.level]
    by_cases hin : i < k.trail.size
    · rw [gTv i hin]; exact UInt32.le_trans (h.level_le i hin) hLe
    · have : i = k.trail.size := by omega
      subst this; rw [gTvn]; exact UInt32.le_refl _
  · -- sorted
    intro i j hij hj
    rw [hTs] at hj
    by_cases hjn : j < k.trail.size
    · rw [gTv i (by omega), gTv j hjn]; exact h.sorted i j hij hjn
    · have : j = k.trail.size := by omega
      subst this
      rw [gTvn]
      by_cases hin : i < k.trail.size
      · rw [gTv i hin]; exact UInt32.le_trans (h.level_le i hin) hLe
      · have : i = k.trail.size := by omega
        subst this; rw [gTvn]; exact UInt32.le_refl _
  · -- pending
    intro i hp hi
    rw [hTs] at hi
    rw [hPF.propagated] at hp
    rw [hPF.level]
    by_cases hin : i < k.trail.size
    · rw [gTv i hin]
      rcases hL with e | ⟨_, e⟩
      · rw [e]; exact h.pending i hp hin
      · omega
    · have : i = k.trail.size := by omega
      subst this; exact gTvn
  · -- root
    intro w hw hval hl0
    rw [hPF.lits] at hw
    by_cases hwv : w = x.toNat / 2
    · subst hwv
      rw [gL, ite_eq_left rfl] at hl0
      obtain ⟨u1, u2, u3, u4⟩ := h0r hl0
      unfold RootOK IsClK
      rw [gR, ite_eq_left rfl, eU, eA, eAnt, u4, hV1]
      exact ⟨u1, u2, u3, rfl, rfl⟩
    · rw [hVw w hwv] at hval
      rw [gL, ite_eq_right hwv] at hl0
      exact hroot w (h.root w hw hval hl0) hwv
  · -- reason
    intro i hi hl0
    rw [hTs] at hi
    by_cases hin : i < k.trail.size
    · rw [gTv i hin] at hl0
      rw [gTr i hin]
      rcases h.reason i hin hl0 with e1 | e1
      · exact Or.inl e1
      · exact Or.inr (hreason i hin e1)
    · have : i = k.trail.size := by omega
      subst this
      rw [gTvn] at hl0
      obtain ⟨eA0, err⟩ := hne0 hl0
      rw [gTrn, err]
      rcases hr.1 hl0 with ⟨e1, _⟩ | ⟨c1, ⟨j, hj1, hj2, hj3⟩, c3⟩
      · exact Or.inl e1
      · right
        unfold ReasonOK IsClK
        dsimp only
        rw [gTn, gR, ite_eq_left rfl, err, eA, eAnt, eA0]
        refine ⟨c1, ⟨j, hj1, hj2, hj3⟩, fun j' hj' hne' => ?_⟩
        have hneg := c3 j' hj' hne'
        have hy : k.values[clit k.klauses r.toNat j']! ≠ 0 := by rw [hneg]; decide
        refine ⟨by rw [hmono _ hy]; exact hneg, ?_⟩
        rw [gL, ite_eq_right (hne _ hy), gL, ite_eq_left rfl]
        have hl := hk.arena.lit_lt _ c1 j' hj'
        obtain ⟨_, hvar⟩ := hk.vals.var (by rw [hlits]; omega) hy
        rcases hasg _ (by omega) hvar with ⟨i', hi'1, hi'2⟩ | ⟨e2, _⟩
        · exact Or.inr ⟨i', hi'1, by rw [hTs]; omega, by rw [gT i' hi'1]; exact hi'2⟩
        · left; rw [e2]; exact UInt32.pos_iff_ne_zero.mpr hl0
  · -- decision
    intro i hi hl0 hinv j hj
    rw [hTs] at hi
    by_cases hin : i < k.trail.size
    · rw [gTv i hin] at hl0 ⊢
      rw [gTr i hin] at hinv
      rw [gTv j (by omega)]
      exact h.decision i hin hl0 hinv j hj
    · have : i = k.trail.size := by omega
      subst this
      rw [gTvn] at hl0 ⊢
      rw [gTrn] at hinv
      obtain ⟨_, err⟩ := hne0 hl0
      rw [gTv j hj]
      rcases hr.1 hl0 with ⟨_, e2⟩ | ⟨c1, _⟩
      · exact e2 j hj
      · exfalso
        have := hk.arena.ref_lt _ c1
        rw [← err, hinv, toNat_INVALID] at this
        unfold MAX_REF at this; omega

  · -- levels
    intro l h1 h2
    rw [hPF.assumptions] at h1
    rw [hPF.level] at h2
    by_cases hlL : l ≤ L.toNat
    · obtain ⟨i, hi, e1⟩ := hlevs l h1 hlL
      exact ⟨i, by rw [hTs]; omega, by rw [gTv i hi]; exact e1⟩
    · have hlk : l = k.level.toNat := by
        rcases hL with e | ⟨e, _⟩
        · rw [e] at h2; omega
        · omega
      exact ⟨k.trail.size, by rw [hTs]; omega, by rw [gTvn]; exact hlk.symm⟩

theorem KT.assign {k : Kitten} (h : KT k) {wl : Nat → List Katch} (hk : KSb k wl)
    (hres0 : k.resolved = #[]) (hkl0 : k.klause = #[]) {x r : UInt32}
    (hx : x.toNat < k.lits) (hv : k.values[x.toNat]! = 0) (hr : GoodReason k x r)
    (hf : (k.assign x r).outOfResources = false) : KT (k.assign x r) :=
  KT.assignL (L := k.level) h (Or.inl rfl) hk hres0 hkl0 hx hv hr hf

/-! ### Moving a watch keeps the trail invariant -/

theorem AntOK.move {ant : Bool} {A : Array UInt32} (hp : Parse ant A 0 (starts ant A 0))
    (hA : AntOK ant A) {c : Nat} {other replacement notLit : UInt32} {r : Nat}
    (hc : IsCl ant A c) (hr : 2 ≤ r) (hrs : r < csize A c) :
    AntOK ant (mvA A c other replacement notLit r) := by
  obtain ⟨hst, hcs⟩ := mvA_starts (other := other) (replacement := replacement) (notLit := notLit)
    hp hc hr hrs
  have hcl : ∀ d, IsCl ant (mvA A c other replacement notLit r) d ↔ IsCl ant A d := fun d => by
    unfold IsCl; rw [hst]
  have bc := IsCl.bounds hp hc
  intro ha d hd hfl j hj
  have hd' := (hcl d).mp hd
  have bd := IsCl.bounds hp hd'
  have hh := fun i (hi : i < 3) => mvA_get_ne (other := other) (replacement := replacement)
    (notLit := notLit) (x := d + i) hp hc hr hrs
      (by have := lit_ne_header hp hc hd' (j := 0) (by omega); omega)
      (by have := lit_ne_header hp hc hd' (j := 1) (by omega); omega)
      (by have := lit_ne_header hp hc hd' (j := r) hrs; omega)
  have h2 := hh 2 (by omega)
  have h0 := hh 0 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h2] at hfl
  rw [h0] at hj
  rw [hcs d hd']
  have hnx : nextK ant A d = d + 3 + csize A d + A[d]!.toNat := by
    unfold nextK csize; subst ha; simp only [Bool.true_and, hfl, ↓reduceIte]
  have hpos : d + 3 + csize A d + j ≠ c + 3 ∧ d + 3 + csize A d + j ≠ c + 4 ∧
      d + 3 + csize A d + j ≠ c + 3 + r := by
    rcases Nat.lt_trichotomy d c with hdc | rfl | hdc
    · have := IsCl.sep hp hd' hc hdc; omega
    · omega
    · have := IsCl.sep hp hc hd' hdc; omega
  rw [mvA_get_ne hp hc hr hrs hpos.1 hpos.2.1 hpos.2.2]
  obtain ⟨e1, e2⟩ := hA ha d hd' hfl j hj
  exact ⟨(hcl _).mpr e1, e2⟩

theorem KT.move {k : Kitten} {wl : Nat → List Katch} (h : KT k) (hk : KSb k wl) {c : Nat}
    {other repl nl : UInt32} {r : Nat} (ref : UInt32) (hc : IsClK k c)
    (h3 : 3 ≤ csize k.klauses c) (hr : 2 ≤ r) (hrs : r < csize k.klauses c)
    (h01 : ∀ j, j < 2 → k.values[clit k.klauses c j]! ≠ 1) :
    KT ((k.moveWatch c other repl nl r).watchKlause repl ref) := by
  rw [moveWatch_watchKlause_eq]
  have hp := hk.arena.parse
  obtain ⟨hst, hcs⟩ := mvA_starts (other := other) (replacement := repl) (notLit := nl)
    hp hc hr hrs
  have hcl : ∀ d, IsCl k.antecedents (mvA k.klauses c other repl nl r) d ↔ IsClK k d :=
    fun d => by unfold IsCl IsClK IsCl; rw [hst]
  have hclit : ∀ d i, IsClK k d → d ≠ c → i < csize k.klauses d →
      clit (mvA k.klauses c other repl nl r) d i = clit k.klauses d i := fun d i hd hdc hi => by
    rw [mvA_clit hp hc hr hrs hd hi]; simp [hdc]
  have hroot : ∀ w, RootOK k w →
      RootOK { k with
        klauses := mvA k.klauses c other repl nl r
        watches := k.watches.modify repl.toNat
          (·.push (katchOf (mvA k.klauses c other repl nl r) repl ref.toNat ref)) } w := by
    intro w ⟨r1, r2, r3, r4, r5⟩
    have hne : k.reasons[w]!.toNat ≠ c := fun e => by rw [e] at r3; omega
    have e0 := hclit _ 0 r2 hne (by omega)
    unfold RootOK IsClK
    dsimp only
    rw [hcs _ r2, e0]
    exact ⟨r1, (hcl _).mpr r2, r3, r4, r5⟩
  refine { h with assigned := ?_, ant := ?_, root := ?_, reason := ?_ }
  · intro v hv ha
    rcases h.assigned v hv ha with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, hroot v h2⟩
  · exact AntOK.move hp h.ant hc hr hrs
  · intro v hv ha hl
    exact hroot v (h.root v hv ha hl)
  · intro i hi hl
    rcases h.reason i hi hl with h1 | ⟨r1, ⟨j, hj1, hj2, hj3⟩, r3⟩
    · exact Or.inl h1
    · right
      have hne : k.reasons[k.trail[i]!.toNat / 2]!.toNat ≠ c := fun e => by
        rw [e] at hj3 hj2
        have := h.trail_true i hi
        rw [← hj3] at this
        exact h01 j hj1 this
      unfold ReasonOK IsClK
      dsimp only
      rw [hcs _ r1]
      refine ⟨(hcl _).mpr r1, ⟨j, hj1, hj2, by rw [hclit _ _ r1 hne hj2]; exact hj3⟩,
        fun j' hj' hne' => ?_⟩
      rw [hclit _ _ r1 hne hj'] at hne' ⊢
      exact r3 j' hj' hne'

end Kitten
end LeanKissat
