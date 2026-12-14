import LeanKissat.Proofs.KittenAssign

/-!
# Kitten proofs: `assign` keeps the structural invariant
-/

namespace LeanKissat
namespace Kitten

theorem nodup_map_range {n : Nat} {f : Nat → Nat}
    (h : ∀ i j, i < n → j < n → f i = f j → i = j) : ((List.range n).map f).Nodup := by
  rw [List.nodup_iff_eq_of_getElem_eq]
  intro i j hi hj e
  simp only [List.length_map, List.length_range] at hi hj
  simp only [List.getElem_map, List.getElem_range] at e
  exact h i j hi hj e

theorem ImportsP.exports_le {imports exports : Array UInt32} {evars : Nat}
    (h : ImportsP imports exports evars) : exports.size ≤ evars := by
  have hnd := nodup_map_range (n := exports.size) (f := fun i => exports[i]!.toNat) (by
    intro i j hi hj e
    have h1 := (h.exp i hi).2
    have h2 := (h.exp j hj).2
    rw [e] at h1; omega)
  have := nodup_length_le hnd (n := evars) (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact (h.exp i (List.mem_range.mp hi)).1)
  simpa using this

theorem KSb.lits_le_pow {k : Kitten} {wl : Nat → List Katch} (h : KSb k wl) : k.lits ≤ 2 ^ 32 := by
  have h1 := h.imports.exports_le
  have h2 := h.imports.evars_lt
  rw [h.lits_eq]; omega

/-- The literals of a clause have distinct variables below `lits / 2`. -/
theorem KSb.csize_le {k : Kitten} {wl : Nat → List Katch} (h : KSb k wl) {c : Nat}
    (hc : IsClK k c) : csize k.klauses c ≤ k.lits / 2 := by
  have hnd := nodup_map_range (n := csize k.klauses c) (f := fun i => clit k.klauses c i / 2) (by
    intro i j hi hj e
    exact Classical.byContradiction fun hij => h.arena.distinct c hc i j hi hj hij e)
  have := nodup_length_le hnd (n := k.lits / 2) (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have := h.arena.lit_lt c hc i (List.mem_range.mp hi)
    have := h.lits_eq
    omega)
  simpa using this

/-! ### `assign` -/

/-- The assignment part of `assign` before the root-level reason. -/
def assign0 (k : Kitten) (lit : UInt32) : Kitten :=
  { k with values := (k.values.set! lit.toNat 1).set! (lit ^^^ 1).toNat (-1),
           phases := k.phases.set! (lit / 2).toNat (lit &&& 1).toUInt8,
           trail := k.trail.push lit,
           levels := k.levels.set! (lit / 2).toNat k.level }

theorem assign_eq (k : Kitten) (lit reason : UInt32) :
    k.assign lit reason =
      let rr := if k.level == 0 then (assign0 k lit).rootReason lit reason else (reason, assign0 k lit)
      { rr.2 with reasons := rr.2.reasons.set! (lit / 2).toNat rr.1,
                  unassigned := rr.2.unassigned - 1 } := by
  unfold assign assign0
  dsimp only

theorem rootReason_eq (k : Kitten) (lit reason : UInt32) :
    k.rootReason lit reason =
      if k.ksize reason.toNat > 1 then
        let k2 := { k.rootAntecedents lit reason with
          klause := (k.rootAntecedents lit reason).klause.push lit }
        (k2.newLearnedKlause.1, { k2.newLearnedKlause.2 with resolved := #[], klause := #[] })
      else (reason, k) := by
  unfold rootReason; dsimp only

theorem rootAntecedents_eq (k : Kitten) (lit reason : UInt32) :
    ∃ R : Array UInt32, k.rootAntecedents lit reason = { k with resolved := k.resolved ++ R } ∧
      R.size ≤ 1 + (k.ksize reason.toNat).toNat ∧ (k.antecedents = false → R = #[]) ∧
      ∀ x ∈ R, x = reason ∨ ∃ j, j < (k.ksize reason.toNat).toNat ∧ k.klit reason.toNat j ≠ lit ∧
        x = k.reasons[(k.klit reason.toNat j / 2).toNat]! := by
  unfold rootAntecedents
  split
  · rename_i ha
    obtain ⟨R, e, hs, hm⟩ := pushOtherReasons_eq { k with resolved := k.resolved.push reason }
      reason.toNat lit 0 (k.ksize reason.toNat).toNat
    have e' : ({ k with resolved := k.resolved.push reason } : Kitten).ksize reason.toNat =
      k.ksize reason.toNat := rfl
    refine ⟨#[reason] ++ R, ?_, ?_, by simp [ha], ?_⟩
    · dsimp only; rw [e', e]; simp
    · simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil]; omega
    · intro x hx
      rcases Array.mem_append.mp hx with hx | hx
      · simp at hx; exact Or.inl hx
      · obtain ⟨j, _, h2, h3, h4⟩ := hm x hx
        exact Or.inr ⟨j, h2, h3, h4⟩
  · refine ⟨#[], by simp, by simp, fun _ => rfl, by simp⟩

theorem KSb.temps {k : Kitten} {wl : Nat → List Katch} (h : KSb k wl) (r a c : Array UInt32) :
    KSb { k with resolved := r, analyzed := a, klause := c } wl := { h with }

theorem assign_vals_get (V : Array Int8) {a : Nat} (x : Nat) (ha : a < V.size)
    (ha1 : a ^^^ 1 < V.size) :
    ((V.set! a 1).set! (a ^^^ 1) (-1))[x]! = if x = a then 1 else if x = a ^^^ 1 then -1 else V[x]! := by
  have hne := xor_one_ne a
  rw [gs _ _ x, gs V a x]
  simp only [Array.size_set!]
  by_cases e1 : x = a
  · subst e1; simp [hne, ha]
  · by_cases e2 : x = a ^^^ 1
    · subst e2; simp [ha1, hne]
    · simp [Ne.symm e1, Ne.symm e2, e1, e2]

theorem ValsP.assign {V : Array Int8} {lits : Nat} (h : ValsP V lits) {a : Nat} (hs : V.size % 2 = 0)
    (hl : a < lits) (hlv : lits ≤ V.size) (hle : lits % 2 = 0) :
    ValsP ((V.set! a 1).set! (a ^^^ 1) (-1)) lits := by
  have ha : a < V.size := by omega
  have ha1 : a ^^^ 1 < V.size := xor_one_lt hs ha
  have ha1' : a ^^^ 1 < lits := xor_one_lt hle hl
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [assign_vals_get V x ha ha1]
    split
    · exact Or.inr (Or.inl rfl)
    · split
      · exact Or.inr (Or.inr rfl)
      · exact h.vals x
  · intro x
    rw [assign_vals_get V x ha ha1, assign_vals_get V (x ^^^ 1) ha ha1]
    by_cases e1 : x = a
    · subst e1; simp only [xor_one_ne, ↓reduceIte]
    · by_cases e2 : x = a ^^^ 1
      · subst e2; simp only [xor_one_xor, ↓reduceIte, e1]; decide
      · have e3 : x ^^^ 1 ≠ a := fun e => e2 (by rw [← e, xor_one_xor])
        have e4 : x ^^^ 1 ≠ a ^^^ 1 := fun e => e1 (by
          have := congrArg (· ^^^ 1) e; simpa [xor_one_xor] using this)
        simp only [e1, e2, e3, e4, ↓reduceIte]
        exact h.neg x
  · intro x hx
    rw [assign_vals_get V x ha ha1]
    simp only [show x ≠ a by omega, show x ≠ a ^^^ 1 by omega, ↓reduceIte]
    exact h.inactive x hx

theorem KSb.assign0 {k : Kitten} {wl : Nat → List Katch} (h : KSb k wl) {lit : UInt32}
    (hl : lit.toNat < k.lits) (hv : k.values[lit.toNat]! = 0) : KSb (assign0 k lit) wl := by
  have hs := h.values_size
  have hle := h.lits_le
  have hl1 : lit.toNat ^^^ 1 < k.size := xor_one_lt h.size_even (by omega)
  have hv1 : k.values[lit.toNat ^^^ 1]! = 0 := by rw [h.vals.neg, hv]; rfl
  unfold Kitten.assign0
  refine { h with
    values_size := ?_
    phases_size := ?_
    levels_size := ?_
    vals := ?_
    phases := ?_
    propagated := ?_
    trail_lt := ?_
    trail_bound := ?_ }
  · simp only [Array.size_set!]; exact h.values_size
  · simp only [Array.size_set!]; exact h.phases_size
  · simp only [Array.size_set!]; exact h.levels_size
  · show ValsP ((k.values.set! lit.toNat 1).set! (lit ^^^ 1).toNat (-1)) k.lits
    rw [toNat_xor_one]
    exact h.vals.assign (by rw [hs]; exact h.size_even) hl (by omega)
      (by rw [h.lits_eq]; omega)
  · intro v
    rw [gs]; split
    · show ((lit &&& 1).toUInt8) ≤ 1
      have : (lit &&& 1).toNat < 2 := by rw [toNat_and_one]; omega
      simp only [UInt8.le_iff_toNat_le, UInt32.toNat_toUInt8, UInt8.reduceToNat]; omega
    · exact h.phases v
  · show k.propagated.toNat ≤ (k.trail.push lit).size
    simp only [Array.size_push]; have := h.propagated; omega
  · show ∀ i, i < (k.trail.push lit).size → (k.trail.push lit)[i]!.toNat < k.lits
    intro i hi
    simp only [Array.size_push] at hi
    by_cases e : i = k.trail.size
    · subst e; rw [gpush_eq]; exact hl
    · rw [gpush_lt _ _ (by omega)]; exact h.trail_lt i (by omega)
  · show 2 * (k.trail.push lit).size + zeros ((k.values.set! lit.toNat 1).set! (lit ^^^ 1).toNat (-1)) ≤ k.size
    rw [toNat_xor_one]
    have := zeros_assign k.values lit.toNat (by omega) (by omega) hv hv1
    simp only [Array.size_push]
    have := h.trail_bound; omega

theorem addW_short (wl : Nat → List Katch) (A' K : Array UInt32) (ref : UInt32) (h : K.size < 2) :
    addW wl A' K ref = wl := by
  funext l; unfold addW; rw [ite_eq_right (by omega)]

theorem KSb.rootReason {k : Kitten} {wl : Nat → List Katch} (h : KSb k wl) {lit reason : UInt32}
    (hres : k.resolved = #[]) (hkl : k.klause = #[]) (hl : lit.toNat < k.lits) (hs : k.status = 0)
    (hr : IsClK k reason.toNat ∨ (k.ksize reason.toNat).toNat ≤ 1 ∨ MAX_REF ≤ k.klauses.size) :
    KSb (k.rootReason lit reason).2 wl ∧ (k.rootReason lit reason).2.resolved = #[] ∧
      (k.rootReason lit reason).2.klause = #[] := by
  rw [rootReason_eq]
  split
  · rename_i hgt
    obtain ⟨R, e, hRs, _, _⟩ := rootAntecedents_eq k lit reason
    dsimp only
    rw [e]
    generalize hk2 : ({ { k with resolved := k.resolved ++ R } with
      klause := ({ k with resolved := k.resolved ++ R } : Kitten).klause.push lit } : Kitten) = k2
    have h2 : KSb k2 wl := by rw [← hk2]; exact { h with }
    have hk2kl : k2.klause = #[lit] := by rw [← hk2]; simp [hkl]
    have hk2res : k2.resolved = R := by rw [← hk2]; simp [hres]
    have hk2st : k2.status = 0 := by rw [← hk2]; exact hs
    refine ⟨?_, rfl, rfl⟩
    by_cases hlt : k2.klauses.size < MAX_REF
    · have hk2a : k2.klauses = k.klauses := by rw [← hk2]
      have hcs : (k.ksize reason.toNat).toNat ≤ k.lits / 2 := by
        rcases hr with hr | hr | hr
        · exact h.csize_le hr
        · have := h.lits_eq; omega
        · rw [hk2a] at hlt; omega
      have hlits := h.lits_le_pow
      have hn := h2.newLearned hlt (by rw [hk2kl]; intro i hi; simp at hi; subst hi; simpa [← hk2])
        (by rw [hk2kl]; intro i j hi hj hij; simp at hi hj; omega)
        (by rw [hk2kl]; simp)
        (by unfold lAux; rw [hk2res]; split <;> omega)
        (by rw [hk2kl]; simp)
      rw [addW_short _ _ _ _ (by rw [hk2kl]; simp)] at hn
      exact hn.temps _ _ _
    · rw [newLearnedKlause_full k2 (by omega)]
      refine { h2 with status_flag := ?_, failing := ?_ }
      · show k2.failing = INVALID ∨ (k2.inconsistent = INVALID ∧ k2.assumptions.size ≠ 0 ∧
          (true = false → _))
        rcases h2.failing with e | ⟨e1, e2, _⟩
        · exact Or.inl e
        · exact Or.inr ⟨e1, e2, fun hf => absurd hf (by decide)⟩
      · intro hne; exact absurd hk2st hne
  · exact ⟨h, hres, hkl⟩

theorem KSb.assign {k : Kitten} {wl : Nat → List Katch} (h : KSb k wl) {lit reason : UInt32}
    (hres : k.resolved = #[]) (hkl : k.klause = #[]) (hl : lit.toNat < k.lits)
    (hv : k.values[lit.toNat]! = 0) (hs : k.status = 0)
    (hr : k.level = 0 →
      IsClK k reason.toNat ∨ (k.ksize reason.toNat).toNat ≤ 1 ∨ MAX_REF ≤ k.klauses.size) :
    KSb (k.assign lit reason) wl ∧ (k.assign lit reason).resolved = #[] ∧
      (k.assign lit reason).klause = #[] := by
  rw [assign_eq]
  dsimp only
  have h0 := h.assign0 hl hv
  split
  · rename_i hlev
    obtain ⟨h1, r1, k1⟩ := KSb.rootReason h0 hres hkl hl hs (hr (by simpa using hlev))
    exact ⟨{ h1 with reasons_size := by simp only [Array.size_set!]; exact h1.reasons_size }, r1, k1⟩
  · exact ⟨{ h0 with reasons_size := by simp only [Array.size_set!]; exact h0.reasons_size }, hres, hkl⟩

/-- `root_reason` only changes the arena, the units, the learned flag, the counters and the
  exhaustion flag (for empty temporaries). -/
theorem rootReason_shape (k : Kitten) (lit reason : UInt32) (hres : k.resolved = #[])
    (hkl : k.klause = #[]) :
    ∃ (A U : Array UInt32) (L : Bool) (E : Embedding) (F : Bool),
      (k.rootReason lit reason).2 =
        { k with klauses := A, units := U, learned := L, kissat := E, outOfResources := F } ∧
      E.terminated = k.kissat.terminated := by
  rw [rootReason_eq]
  split
  · obtain ⟨R, e, _, _, _⟩ := rootAntecedents_eq k lit reason
    dsimp only
    rw [e]
    generalize hk2 : ({ { k with resolved := k.resolved ++ R } with
      klause := ({ k with resolved := k.resolved ++ R } : Kitten).klause.push lit } : Kitten) = k2
    have hk2kl : k2.klause.size = 1 := by rw [← hk2]; simp [hkl]
    by_cases hlt : k2.klauses.size < MAX_REF
    · rw [newLearnedKlause_snd' k2 hlt (by omega)]
      refine ⟨lArena k2.antecedents k2.klauses k2.klause k2.resolved,
        k2.units.push (UInt32.ofNat k2.klauses.size), true,
        { k2.kissat with kitten_ticks := k2.kissat.kitten_ticks + 1 }, k2.outOfResources, ?_, ?_⟩
      · simp only [hk2kl, Nat.one_ne_zero, false_and, ↓reduceIte, cW, or_true]
        rw [← hk2]
        simp only [hkl, hres, Array.empty_append]
      · rw [← hk2]
    · rw [newLearnedKlause_full k2 (by omega)]
      refine ⟨k.klauses, k.units, k.learned, k.kissat, true, ?_, rfl⟩
      rw [← hk2]
      simp [hkl, hres]
  · exact ⟨k.klauses, k.units, k.learned, k.kissat, k.outOfResources, rfl, rfl⟩

/-- `assign` changes the values, phases, trail, levels, reasons and the counter, and through the
  root-level reason the arena, the units, the learned flag, the counters and the exhaustion flag. -/
theorem assign_shape (k : Kitten) (lit reason : UInt32) (hres : k.resolved = #[])
    (hkl : k.klause = #[]) :
    ∃ (A U : Array UInt32) (L : Bool) (E : Embedding) (F : Bool) (rr : UInt32),
      k.assign lit reason =
        { k with values := (k.values.set! lit.toNat 1).set! (lit ^^^ 1).toNat (-1)
                 phases := k.phases.set! (lit / 2).toNat (lit &&& 1).toUInt8
                 trail := k.trail.push lit
                 levels := k.levels.set! (lit / 2).toNat k.level
                 klauses := A
                 units := U
                 learned := L
                 kissat := E
                 outOfResources := F
                 reasons := k.reasons.set! (lit / 2).toNat rr
                 unassigned := k.unassigned - 1 } ∧
      E.terminated = k.kissat.terminated ∧
      (k.level ≠ 0 → A = k.klauses ∧ U = k.units ∧ L = k.learned ∧ E = k.kissat ∧
        F = k.outOfResources ∧ rr = reason) := by
  rw [assign_eq]
  dsimp only
  split
  · rename_i h0
    obtain ⟨A, U, L, E, F, e, ht⟩ := rootReason_shape (assign0 k lit) lit reason hres hkl
    refine ⟨A, U, L, E, F, ((assign0 k lit).rootReason lit reason).1, ?_, ht, ?_⟩
    · rw [e]; rfl
    · intro hne; simp at h0; exact absurd h0 hne
  · exact ⟨k.klauses, k.units, k.learned, k.kissat, k.outOfResources, reason, rfl, rfl,
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem rootReason_flag (k : Kitten) (lit reason : UInt32) (_hres : k.resolved = #[])
    (hkl : k.klause = #[]) (hf : k.outOfResources = true) :
    (k.rootReason lit reason).2.outOfResources = true := by
  rw [rootReason_eq]
  split
  · obtain ⟨R, e, _, _, _⟩ := rootAntecedents_eq k lit reason
    dsimp only
    rw [e]
    generalize hk2 : ({ { k with resolved := k.resolved ++ R } with
      klause := ({ k with resolved := k.resolved ++ R } : Kitten).klause.push lit } : Kitten) = k2
    have hk2f : k2.outOfResources = true := by rw [← hk2]; exact hf
    have hk2kl : k2.klause.size = 1 := by rw [← hk2]; simp [hkl]
    by_cases hlt : k2.klauses.size < MAX_REF
    · rw [newLearnedKlause_snd' k2 hlt (by omega)]; exact hk2f
    · rw [newLearnedKlause_full k2 (by omega)]
  · exact hf

/-- `assign` never clears the exhaustion flag. -/
theorem assign_flag_mono (k : Kitten) (lit reason : UInt32) (hres : k.resolved = #[])
    (hkl : k.klause = #[]) (hf : k.outOfResources = true) :
    (k.assign lit reason).outOfResources = true := by
  rw [assign_eq]
  dsimp only
  split
  · exact rootReason_flag _ _ _ hres hkl hf
  · exact hf

theorem assign_measure {k : Kitten} {wl : Nat → List Katch} (h : KSb k wl) {lit reason : UInt32}
    (hres : k.resolved = #[]) (hkl : k.klause = #[]) (hl : lit.toNat < k.lits)
    (hv : k.values[lit.toNat]! = 0) :
    2 * (k.assign lit reason).trail.size + zeros (k.assign lit reason).values =
      2 * k.trail.size + zeros k.values := by
  obtain ⟨A, U, L, E, F, rr, e, _, _⟩ := assign_shape k lit reason hres hkl
  rw [e]
  show 2 * (k.trail.push lit).size + zeros ((k.values.set! lit.toNat 1).set! (lit ^^^ 1).toNat (-1)) = _
  have hs := h.values_size
  have hle := h.lits_le
  have hl1 : lit.toNat ^^^ 1 < k.size := xor_one_lt h.size_even (by omega)
  have hv1 : k.values[lit.toNat ^^^ 1]! = 0 := by rw [h.vals.neg, hv]; rfl
  rw [toNat_xor_one]
  have := zeros_assign k.values lit.toNat (by omega) (by omega) hv hv1
  simp only [Array.size_push]
  omega

/-! ### The root-level reason -/

/-- The cases of `root_reason` (for empty temporaries): the reason is kept (at most one
  literal), a unit clause is learned with antecedents `R`, or the arena is full. -/
theorem rootReason_cases (k : Kitten) (x r : UInt32) (hres : k.resolved = #[])
    (hkl : k.klause = #[]) :
    ((k.ksize r.toNat).toNat ≤ 1 ∧ k.rootReason x r = (r, k)) ∨
    (1 < (k.ksize r.toNat).toNat ∧ k.klauses.size < MAX_REF ∧ ∃ (R : Array UInt32) (E : Embedding),
      k.rootReason x r = (UInt32.ofNat k.klauses.size, { k with
        klauses := lArena k.antecedents k.klauses #[x] R
        units := k.units.push (UInt32.ofNat k.klauses.size)
        learned := true
        kissat := E }) ∧
      R.size ≤ 1 + (k.ksize r.toNat).toNat ∧ (k.antecedents = false → R = #[]) ∧
      ∀ y ∈ R, y = r ∨ ∃ j, j < (k.ksize r.toNat).toNat ∧ k.klit r.toNat j ≠ x ∧
        y = k.reasons[(k.klit r.toNat j / 2).toNat]!) ∨
    (1 < (k.ksize r.toNat).toNat ∧ MAX_REF ≤ k.klauses.size ∧
      k.rootReason x r = (INVALID, { k with outOfResources := true })) := by
  rw [rootReason_eq]
  split
  · rename_i hgt
    have hgt' : 1 < (k.ksize r.toNat).toNat := by
      simpa [UInt32.lt_iff_toNat_lt] using hgt
    obtain ⟨R, e, hRs, hR0, hRm⟩ := rootAntecedents_eq k x r
    dsimp only
    rw [e]
    generalize hk2 : ({ { k with resolved := k.resolved ++ R } with
      klause := ({ k with resolved := k.resolved ++ R } : Kitten).klause.push x } : Kitten) = k2
    have hk2kl : k2.klause = #[x] := by rw [← hk2]; simp [hkl]
    have hk2res : k2.resolved = R := by rw [← hk2]; simp [hres]
    by_cases hlt : k.klauses.size < MAX_REF
    · right; left
      have hlt2 : k2.klauses.size < MAX_REF := by rw [← hk2]; exact hlt
      refine ⟨hgt', hlt, R, { k2.kissat with kitten_ticks := k2.kissat.kitten_ticks + 1 }, ?_,
        hRs, hR0, hRm⟩
      rw [newLearnedKlause_fst k2 hlt2, newLearnedKlause_snd' k2 hlt2 (by rw [hk2kl]; simp)]
      simp only [hk2kl, hk2res, List.size_toArray, List.length_cons, List.length_nil,
        Nat.zero_add, Nat.one_ne_zero, false_and, ↓reduceIte, cW, or_true]
      rw [← hk2]
      simp [hres, hkl]
    · right; right
      have hge : MAX_REF ≤ k2.klauses.size := by
        have : k2.klauses = k.klauses := by rw [← hk2]
        rw [this]; omega
      refine ⟨hgt', by omega, ?_⟩
      rw [newLearnedKlause_full k2 hge]
      rw [← hk2]
      simp [hres, hkl]
  · rename_i hle
    left
    refine ⟨?_, rfl⟩
    simp [UInt32.lt_iff_toNat_lt] at hle
    omega

theorem assign_eq0 (k : Kitten) (x r : UInt32) (h0 : k.level = 0) :
    k.assign x r =
      { ((assign0 k x).rootReason x r).2 with
        reasons := ((assign0 k x).rootReason x r).2.reasons.set! (x / 2).toNat
          ((assign0 k x).rootReason x r).1
        unassigned := ((assign0 k x).rootReason x r).2.unassigned - 1 } := by
  rw [assign_eq]; dsimp only; rw [ite_eq_left (by simp [h0])]

end Kitten
end LeanKissat
