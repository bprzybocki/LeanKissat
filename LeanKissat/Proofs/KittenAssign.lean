import LeanKissat.Proofs.KittenLearn

/-!
# Kitten proofs: the effect of the clause and assignment helpers on the state
-/

namespace LeanKissat
namespace Kitten

theorem u32_one_beq_zero : ((1 : UInt32) == 0) = false := by decide

theorem connectNewKlause_eta (k : Kitten) (ref : UInt32) :
    k.connectNewKlause ref =
      { k with inconsistent := (k.connectNewKlause ref).inconsistent,
               units := (k.connectNewKlause ref).units,
               watches := (k.connectNewKlause ref).watches } := by
  by_cases h0 : (k.ksize ref.toNat == 0) = true
  · by_cases hi : (k.inconsistent == INVALID) = true
    · simp only [connectNewKlause, h0, hi, ↓reduceIte]
    · simp only [connectNewKlause, h0, hi, ↓reduceIte, Bool.false_eq_true]
  · by_cases h1 : (k.ksize ref.toNat == 1) = true
    · simp only [connectNewKlause, h0, h1, ↓reduceIte, Bool.false_eq_true]
    · simp only [connectNewKlause, h0, h1, ↓reduceIte, Bool.false_eq_true, watchKlause,
        watchKlauseOf]

theorem connectNewKlause_inconsistent (k : Kitten) (ref : UInt32) :
    (k.connectNewKlause ref).inconsistent =
      if k.ksize ref.toNat = 0 ∧ k.inconsistent = INVALID then ref else k.inconsistent := by
  by_cases h0 : k.ksize ref.toNat = 0
  · by_cases hi : k.inconsistent = INVALID
    · simp only [connectNewKlause, h0, hi, beq_self_eq_true, ↓reduceIte, and_self]
    · simp only [connectNewKlause, h0, beq_self_eq_true, ↓reduceIte, hi, and_false]
      rw [ite_eq_right (by simpa using hi)]
  · have : (k.ksize ref.toNat == 0) = false := by simpa using h0
    simp only [connectNewKlause, this, Bool.false_eq_true, ↓reduceIte, h0, false_and,
      watchKlause, watchKlauseOf]
    split <;> rfl

theorem connectNewKlause_units (k : Kitten) (ref : UInt32) :
    (k.connectNewKlause ref).units = if k.ksize ref.toNat = 1 then k.units.push ref else k.units := by
  by_cases h0 : k.ksize ref.toNat = 0
  · have h1 : ¬ k.ksize ref.toNat = 1 := by rw [h0]; decide
    simp only [connectNewKlause, h0, beq_self_eq_true, ↓reduceIte]
    split <;> rfl
  · have : (k.ksize ref.toNat == 0) = false := by simpa using h0
    by_cases h1 : k.ksize ref.toNat = 1
    · simp only [connectNewKlause, h1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        u32_one_beq_zero]
    · have : (k.ksize ref.toNat == 1) = false := by simpa using h1
      simp only [connectNewKlause, *, Bool.false_eq_true, ↓reduceIte, watchKlause, watchKlauseOf]

/-- The watch of literal `lit` of the clause stored at `c` with reference `ref`. -/
def katchOf (A : Array UInt32) (lit : UInt32) (c : Nat) (ref : UInt32) : Katch :=
  ⟨A[c + 3]! ^^^ A[c + 3 + 1]! ^^^ lit, ref, A[c + 1]! == 2⟩

theorem watchKlauseOf_eq (k : Kitten) (lit : UInt32) (c : Nat) (ref : UInt32) :
    k.watchKlauseOf lit c ref =
      { k with watches := k.watches.modify lit.toNat (·.push (katchOf k.klauses lit c ref)) } := by
  simp only [watchKlauseOf, katchOf, klit, ksize, Nat.add_zero]

theorem connectNewKlause_watches (k : Kitten) (ref : UInt32) :
    (k.connectNewKlause ref).watches =
      if k.ksize ref.toNat = 0 ∨ k.ksize ref.toNat = 1 then k.watches
      else (k.watches.modify (k.klit ref.toNat 0).toNat
          (·.push (katchOf k.klauses (k.klit ref.toNat 0) ref.toNat ref))).modify
        (k.klit ref.toNat 1).toNat (·.push (katchOf k.klauses (k.klit ref.toNat 1) ref.toNat ref)) := by
  by_cases h0 : k.ksize ref.toNat = 0
  · simp only [connectNewKlause, h0, beq_self_eq_true, ↓reduceIte, true_or]
    split <;> rfl
  · have e0 : (k.ksize ref.toNat == 0) = false := by simpa using h0
    by_cases h1 : k.ksize ref.toNat = 1
    · simp only [connectNewKlause, h1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, or_true,
        u32_one_beq_zero]
    · have e1 : (k.ksize ref.toNat == 1) = false := by simpa using h1
      simp only [connectNewKlause, e0, e1, h0, h1, Bool.false_eq_true, ↓reduceIte, or_self,
        watchKlause, watchKlauseOf_eq]
      rfl

/-- The state of `new_learned_klause` before `connect_new_klause`. -/
def lState (k : Kitten) : Kitten :=
  { k with kissat := { k.kissat with kitten_ticks := k.kissat.kitten_ticks + 1 },
           klauses := lArena k.antecedents k.klauses k.klause k.resolved }

theorem newLearnedKlause_eq (k : Kitten) :
    k.newLearnedKlause =
      if k.klauses.size ≥ MAX_REF then (INVALID, { k with outOfResources := true })
      else (UInt32.ofNat k.klauses.size,
        { (lState k).connectNewKlause (UInt32.ofNat k.klauses.size) with learned := true }) := by
  unfold newLearnedKlause
  split
  · rfl
  · rfl

theorem newLearnedKlause_fst (k : Kitten) (h : k.klauses.size < MAX_REF) :
    k.newLearnedKlause.1 = UInt32.ofNat k.klauses.size := by
  rw [newLearnedKlause_eq, ite_eq_right (by omega)]

theorem newLearnedKlause_snd (k : Kitten) (h : k.klauses.size < MAX_REF) :
    k.newLearnedKlause.2 =
      { (lState k).connectNewKlause (UInt32.ofNat k.klauses.size) with learned := true } := by
  rw [newLearnedKlause_eq, ite_eq_right (by omega)]

theorem newLearnedKlause_full (k : Kitten) (h : MAX_REF ≤ k.klauses.size) :
    k.newLearnedKlause = (INVALID, { k with outOfResources := true }) := by
  rw [newLearnedKlause_eq, ite_eq_left h]

/-- `pushOtherReasons` appends reasons of literals of the clause. -/
theorem pushOtherReasons_eq (k : Kitten) (c : Nat) (lit : UInt32) (i n : Nat) :
    ∃ R : Array UInt32, k.pushOtherReasons c lit i n = { k with resolved := k.resolved ++ R } ∧
      R.size ≤ n - i ∧
      ∀ x ∈ R, ∃ j, i ≤ j ∧ j < n ∧ k.klit c j ≠ lit ∧ x = k.reasons[(k.klit c j / 2).toNat]! := by
  induction h : n - i generalizing k i with
  | zero =>
    refine ⟨#[], ?_, by simp, by simp⟩
    rw [pushOtherReasons, ite_eq_right (by omega)]; simp
  | succ m ih =>
    rw [pushOtherReasons, ite_eq_left (by omega)]
    dsimp only
    by_cases ho : k.klit c i != lit
    · rw [ite_eq_left ho]
      obtain ⟨R, e, hs, hm⟩ := ih { k with resolved := k.resolved.push k.reasons[(k.klit c i / 2).toNat]! }
        (i + 1) (by omega)
      refine ⟨#[k.reasons[(k.klit c i / 2).toNat]!] ++ R, ?_, by simp; omega, ?_⟩
      · rw [e]; simp
      · intro x hx
        rcases Array.mem_append.mp hx with hx | hx
        · simp at hx; exact ⟨i, Nat.le_refl _, by omega, by simpa using ho, hx⟩
        · obtain ⟨j, h1, h2, h3, h4⟩ := hm x hx
          exact ⟨j, by omega, h2, h3, h4⟩
    · rw [ite_eq_right ho]
      obtain ⟨R, e, hs, hm⟩ := ih k (i + 1) (by omega)
      refine ⟨R, e, by omega, ?_⟩
      intro x hx
      obtain ⟨j, h1, h2, h3, h4⟩ := hm x hx
      exact ⟨j, by omega, h2, h3, h4⟩



theorem nxor_cancel_left (a b : Nat) : a ^^^ b ^^^ a = b := by
  rw [Nat.xor_comm a b, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem nxor_cancel_right (a b : Nat) : a ^^^ b ^^^ b = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- The watch lists after adding the clause `ref` with literals `K` to the arena `A'`. -/
def addW (wl : Nat → List Katch) (A' K : Array UInt32) (ref : UInt32) (l : Nat) : List Katch :=
  if 2 ≤ K.size then
    wl l ++ (if l = K[0]!.toNat then [katchOf A' K[0]! ref.toNat ref] else []) ++
      (if l = K[1]!.toNat then [katchOf A' K[1]! ref.toNat ref] else [])
  else wl l

theorem lState_klauses (k : Kitten) :
    (lState k).klauses = lArena k.antecedents k.klauses k.klause k.resolved := rfl

theorem Ext.lArena {ant : Bool} {A : Array UInt32} (hp : Parse ant A 0 (starts ant A 0))
    (K R : Array UInt32) (hK : K.size < 2 ^ 32) (hR : lAux ant R < 2 ^ 32) :
    Ext ant A (lArena ant A K R) := fun c hc =>
  ⟨(isCl_lArena ant A K R hp hK hR c).mpr (Or.inl hc), csize_lArena_old ant A K R hp hc,
    fun _ hi => clit_lArena_old ant A K R hp hc hi⟩

theorem ksize_lState (k : Kitten) :
    (lState k).ksize k.klauses.size = UInt32.ofNat k.klause.size := by
  unfold ksize; rw [lState_klauses, lArena_size_word]

theorem klit_lState (k : Kitten) {i : Nat} (hi : i < k.klause.size) :
    (lState k).klit k.klauses.size i = k.klause[i]! := by
  unfold klit; rw [lState_klauses, lArena_K _ _ _ _ hi]

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := by
  simp; omega

theorem ofNat_eq_iff {n m : Nat} (hn : n < 2 ^ 32) (hm : m < 2 ^ 32) :
    UInt32.ofNat n = UInt32.ofNat m ↔ n = m := by
  constructor
  · intro h; have := congrArg UInt32.toNat h; rwa [toNat_ofNat_lt hn, toNat_ofNat_lt hm] at this
  · intro h; rw [h]

/-- The watch lists of `connect_new_klause` for the clause `ref` of size `n` in the arena `A'`. -/
def cW (W : Array (Array Katch)) (A' : Array UInt32) (n : Nat) (ref : UInt32) : Array (Array Katch) :=
  if n = 0 ∨ n = 1 then W
  else (W.modify (A'[ref.toNat + 3 + 0]!).toNat (·.push (katchOf A' A'[ref.toNat + 3 + 0]! ref.toNat ref))).modify
    (A'[ref.toNat + 3 + 1]!).toNat (·.push (katchOf A' A'[ref.toNat + 3 + 1]! ref.toNat ref))

theorem newLearnedKlause_snd' (k : Kitten) (hlt : k.klauses.size < MAX_REF)
    (hKs : k.klause.size < 2 ^ 32) :
    k.newLearnedKlause.2 =
      { k with kissat := { k.kissat with kitten_ticks := k.kissat.kitten_ticks + 1 },
               klauses := lArena k.antecedents k.klauses k.klause k.resolved,
               inconsistent := if k.klause.size = 0 ∧ k.inconsistent = INVALID then
                 UInt32.ofNat k.klauses.size else k.inconsistent,
               units := if k.klause.size = 1 then k.units.push (UInt32.ofNat k.klauses.size) else k.units,
               watches := cW k.watches (lArena k.antecedents k.klauses k.klause k.resolved) k.klause.size
                 (UInt32.ofNat k.klauses.size),
               learned := true } := by
  have e0 : UInt32.ofNat k.klause.size = 0 ↔ k.klause.size = 0 :=
    ofNat_eq_iff (m := 0) hKs (by decide)
  have e1 : UInt32.ofNat k.klause.size = 1 ↔ k.klause.size = 1 :=
    ofNat_eq_iff (m := 1) hKs (by decide)
  have hk : (lState k).ksize (UInt32.ofNat k.klauses.size).toNat = UInt32.ofNat k.klause.size := by
    rw [toNat_ofNat_lt (by unfold MAX_REF at hlt; omega)]; exact ksize_lState k
  rw [newLearnedKlause_snd k hlt, connectNewKlause_eta, connectNewKlause_inconsistent,
    connectNewKlause_units, connectNewKlause_watches, hk]
  simp only [e0, e1]
  rfl


theorem cW_size (W : Array (Array Katch)) (A' : Array UInt32) (n : Nat) (ref : UInt32) :
    (cW W A' n ref).size = W.size := by
  unfold cW; split <;> simp

/-- `new_learned_klause` keeps the structural invariant (for literals of distinct variables
  below `lits`); the watch lists get the watches of the new clause. -/
theorem KSb.newLearned {k : Kitten} {wl : Nat → List Katch} (h : KSb k wl)
    (hlt : k.klauses.size < MAX_REF)
    (hK : ∀ i, i < k.klause.size → k.klause[i]!.toNat < k.lits)
    (hKd : ∀ i j, i < k.klause.size → j < k.klause.size → i ≠ j →
      k.klause[i]!.toNat / 2 ≠ k.klause[j]!.toNat / 2)
    (hKs : k.klause.size < 2 ^ 32) (hR : lAux k.antecedents k.resolved < 2 ^ 32)
    (hf : k.klause.size = 0 → k.failing = INVALID) :
    KSb k.newLearnedKlause.2
      (addW wl (lArena k.antecedents k.klauses k.klause k.resolved) k.klause
        (UInt32.ofNat k.klauses.size)) := by
  have hp := h.arena.parse
  have href : (UInt32.ofNat k.klauses.size).toNat = k.klauses.size :=
    toNat_ofNat_lt (by unfold MAX_REF at hlt; omega)
  have hext := Ext.lArena hp k.klause k.resolved hKs hR
  have hcl := isCl_lArena k.antecedents k.klauses k.klause k.resolved hp hKs hR
  have hcs := csize_lArena_new k.antecedents k.klauses k.klause k.resolved hKs
  have hold : ∀ c, IsCl k.antecedents k.klauses c → c < k.klauses.size := fun c hc =>
    (IsCl.bounds hp hc).1
  have hKw : ∀ i, i < k.klause.size →
      (lArena k.antecedents k.klauses k.klause k.resolved)[k.klauses.size + 3 + i]! = k.klause[i]! :=
    fun i hi => lArena_K _ _ _ _ hi
  have hsw := lArena_size_word k.antecedents k.klauses k.klause k.resolved
  rw [newLearnedKlause_snd' k hlt hKs]
  generalize hA' : lArena k.antecedents k.klauses k.klause k.resolved = A' at *
  have hnew : IsCl k.antecedents A' k.klauses.size := (hcl _).mpr (Or.inr rfl)
  refine
    { size_even := h.size_even, lits_le := h.lits_le, lits_eq := h.lits_eq,
      values_size := h.values_size, failed_size := h.failed_size,
      watches_size := (cW_size _ _ _ _).trans h.watches_size,
      marks_size := h.marks_size, phases_size := h.phases_size, levels_size := h.levels_size,
      reasons_size := h.reasons_size, lnext_size := h.lnext_size, lprev_size := h.lprev_size,
      lstamp_size := h.lstamp_size, imports := h.imports, esize := h.esize, vals := h.vals,
      phases := h.phases, arena := ?_, watch := ?_, units := ?_, learned := ?_, endOrig := ?_,
      inc := ?_, failing := ?_, assumptions := h.assumptions,
      assumptions_size := h.assumptions_size, status := h.status, status_flag := h.status_flag,
      propagated := h.propagated, trail_lt := h.trail_lt, trail_bound := h.trail_bound }
  · -- arena
    show ArenaP k.antecedents A' k.lits
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hA', starts_lArena _ _ _ _ hp hKs hR]
      exact parse_lArena _ _ _ _ hp hKs hR
    · intro c hc
      rcases (hcl c).mp hc with hc | rfl
      · exact h.arena.ref_lt c hc
      · exact hlt
    · intro c hc i hi
      rcases (hcl c).mp hc with hc | rfl
      · obtain ⟨_, e2, e3⟩ := hext c hc
        rw [e3 i (e2 ▸ hi)]; exact h.arena.lit_lt c hc i (e2 ▸ hi)
      · rw [hcs] at hi; rw [← hA', clit_lArena_new _ _ _ _ hi]; exact hK i hi
    · intro c hc i j hi hj hij
      rcases (hcl c).mp hc with hc | rfl
      · obtain ⟨_, e2, e3⟩ := hext c hc
        rw [e3 i (e2 ▸ hi), e3 j (e2 ▸ hj)]
        exact h.arena.distinct c hc i j (e2 ▸ hi) (e2 ▸ hj) hij
      · rw [hcs] at hi hj
        rw [← hA', clit_lArena_new _ _ _ _ hi, clit_lArena_new _ _ _ _ hj]
        exact hKd i j hi hj hij
  · -- watches
    show WatchP k.antecedents A' (addW wl A' k.klause (UInt32.ofNat k.klauses.size))
    have hw0 : ∀ i j, i < k.klause.size → j < k.klause.size → i ≠ j → i < 2 → j < 2 →
        WatchOK k.antecedents A' k.klause[i]!.toNat
          (katchOf A' k.klause[i]! (UInt32.ofNat k.klauses.size).toNat
            (UInt32.ofNat k.klauses.size)) := by
      intro i j hi hj hij hi2 hj2
      have h2 : 2 ≤ k.klause.size := by omega
      have hb : (katchOf A' k.klause[i]! (UInt32.ofNat k.klauses.size).toNat
          (UInt32.ofNat k.klauses.size)).blit.toNat = k.klause[j]!.toNat := by
        unfold katchOf; dsimp only
        rw [href, hKw 0 (by omega), hKw 1 (by omega), UInt32.toNat_xor, UInt32.toNat_xor]
        rcases (by omega : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact nxor_cancel_left _ _
        · exact nxor_cancel_right _ _
      refine ⟨by unfold katchOf; dsimp only; rw [href]; exact hnew, ?_, ?_, ?_, ?_, ?_⟩
      · unfold katchOf; dsimp only; rw [href, hcs]; exact h2
      · unfold katchOf; dsimp only; rw [href, ← hA', clit_lArena_new _ _ _ _ (by omega),
          clit_lArena_new _ _ _ _ (by omega)]
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rw [hb]
        refine ⟨j, ?_, ?_⟩
        · unfold katchOf; dsimp only; rw [href, hcs]; exact hj
        · unfold katchOf; dsimp only; rw [href, ← hA', clit_lArena_new _ _ _ _ hj]
      · rw [hb]; intro e; exact hKd j i hj hi (Ne.symm hij) (by rw [e])
      · unfold katchOf; dsimp only; rw [href, hcs, hsw]
        constructor
        · intro e; have := (ofNat_eq_iff hKs (by decide : 2 < 2 ^ 32)).mp (by simpa using e); exact this
        · intro e; simp [e]
    have hrefne : ∀ l, ∀ w ∈ wl l, w.ref ≠ UInt32.ofNat k.klauses.size := by
      intro l w hw e
      have := hold _ (h.watch.ok l w hw).cl
      rw [e, href] at this; omega
    refine ⟨?_, ?_, ?_⟩
    · intro l w hw
      unfold addW at hw
      split at hw
      · rcases List.mem_append.mp hw with hw | hw
        · rcases List.mem_append.mp hw with hw | hw
          · exact (h.watch.ok l w hw).ext hext
          · split at hw
            · rename_i hl; simp at hw; subst hw; subst hl
              exact hw0 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)
            · simp at hw
        · split at hw
          · rename_i hl; simp at hw; subst hw; subst hl
            exact hw0 1 0 (by omega) (by omega) (by omega) (by omega) (by omega)
          · simp at hw
      · exact (h.watch.ok l w hw).ext hext
    · intro l
      unfold addW
      split
      · rename_i h2
        have hne : ¬ (l = k.klause[0]!.toNat ∧ l = k.klause[1]!.toNat) := by
          intro ⟨e1, e2⟩; exact hKd 0 1 (by omega) (by omega) (by omega) (by rw [← e1, ← e2])
        simp only [List.map_append]
        rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨h.watch.nodup l, ?_, ?_⟩, ?_, ?_⟩
        · split <;> simp
        · intro a ha b hb
          split at hb
          · simp [katchOf] at hb; subst hb
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
            exact hrefne l w hw
          · simp at hb
        · split <;> simp
        · intro a ha b hb
          split at hb
          · simp [katchOf] at hb; subst hb
            rcases List.mem_append.mp ha with ha | ha
            · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
              exact hrefne l w hw
            · split at ha
              · rename_i e1 e2; exact absurd ⟨e2, e1⟩ hne
              · simp at ha
          · simp at hb
      · exact h.watch.nodup l
    · intro c hc h2
      have hsub : ∀ l, ∀ w ∈ wl l, w ∈ addW wl A' k.klause (UInt32.ofNat k.klauses.size) l := by
        intro l w hw; unfold addW; split
        · exact List.mem_append_left _ (List.mem_append_left _ hw)
        · exact hw
      rcases (hcl c).mp hc with hc | rfl
      · obtain ⟨_, e2, e3⟩ := hext c hc
        obtain ⟨⟨w0, m0, r0⟩, ⟨w1, m1, r1⟩⟩ := h.watch.complete c hc (e2 ▸ h2)
        rw [e3 0 (by rw [← e2]; omega), e3 1 (by rw [← e2]; omega)]
        exact ⟨⟨w0, hsub _ w0 m0, r0⟩, ⟨w1, hsub _ w1 m1, r1⟩⟩
      · rw [hcs] at h2
        rw [← hA', clit_lArena_new _ _ _ _ (by omega), clit_lArena_new _ _ _ _ (by omega), hA']
        refine ⟨⟨katchOf A' k.klause[0]! (UInt32.ofNat k.klauses.size).toNat
            (UInt32.ofNat k.klauses.size), ?_, href⟩,
          ⟨katchOf A' k.klause[1]! (UInt32.ofNat k.klauses.size).toNat
            (UInt32.ofNat k.klauses.size), ?_, href⟩⟩
        · unfold addW; rw [ite_eq_left h2]
          exact List.mem_append_left _ (List.mem_append_right _ (by rw [ite_eq_left rfl]; simp [katchOf]))
        · unfold addW; rw [ite_eq_left h2]
          exact List.mem_append_right _ (by rw [ite_eq_left rfl]; simp [katchOf])
  · -- units
    show UnitsP k.antecedents A' (if k.klause.size = 1 then k.units.push (UInt32.ofNat k.klauses.size)
      else k.units).toList
    constructor
    · intro u hu
      have hu' : u ∈ k.units.toList ∨ (k.klause.size = 1 ∧ u = UInt32.ofNat k.klauses.size) := by
        split at hu
        · simp at hu; rcases hu with hu | hu
          · exact Or.inl (by simpa using hu)
          · exact Or.inr ⟨by assumption, hu⟩
        · exact Or.inl hu
      rcases hu' with hu | ⟨h1, rfl⟩
      · obtain ⟨m1, m2⟩ := h.units.mem u hu
        obtain ⟨e1, e2, _⟩ := hext _ m1
        exact ⟨e1, e2.trans m2⟩
      · rw [href]; exact ⟨hnew, hcs.trans h1⟩
    · intro c hc hs
      rcases (hcl c).mp hc with hc | rfl
      · obtain ⟨_, e2, _⟩ := hext c hc
        obtain ⟨u, hu, hu2⟩ := h.units.complete c hc (e2 ▸ hs)
        refine ⟨u, ?_, hu2⟩
        split
        · simp; exact Or.inl (by simpa using hu)
        · exact hu
      · rw [hcs] at hs
        refine ⟨UInt32.ofNat k.klauses.size, ?_, href⟩
        rw [ite_eq_left hs]; simp
  · intro hl; simp at hl
  · show IsCl k.antecedents A' k.endOriginalRef ∨ k.endOriginalRef = A'.size
    rcases h.endOrig with h1 | h1
    · exact Or.inl ((hcl _).mpr (Or.inl h1))
    · exact Or.inl (h1 ▸ hnew)
  · show (if k.klause.size = 0 ∧ k.inconsistent = INVALID then UInt32.ofNat k.klauses.size
        else k.inconsistent) = INVALID ∨ IsCl k.antecedents A'
        (if k.klause.size = 0 ∧ k.inconsistent = INVALID then UInt32.ofNat k.klauses.size
          else k.inconsistent).toNat
    split
    · exact Or.inr (by rw [href]; exact hnew)
    · rcases h.inc with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ((hcl _).mpr (Or.inl h1))
  · show k.failing = INVALID ∨ (_ = INVALID ∧ _ ∧
      (k.outOfResources = false → IsCl k.antecedents A' k.failing.toNat))
    by_cases h0 : k.failing = INVALID
    · exact Or.inl h0
    rcases h.failing with h1 | ⟨h2, h3, h4⟩
    · exact absurd h1 h0
    · refine Or.inr ⟨?_, h3, fun hf' => (hcl _).mpr (Or.inl (h4 hf'))⟩
      rw [ite_eq_right]; exact h2
      intro ⟨h5, _⟩
      exact h0 (hf h5)

end Kitten
end LeanKissat
