import LeanKissat.Proofs.KittenDecide

/-!
# Kitten proofs: the invariant under the simple API functions

The invariant `KInv` holds for the zero state of `kitten_embedded` and is kept by
`kitten_clear`, `kitten_track_antecedents`, the ticks limits, the phase functions and
`kitten_shuffle_clauses` (shuffling the decision queue, the watch lists and the units).
-/

namespace LeanKissat
namespace Kitten

/-! ### The zero state -/

private theorem zerosFrom_le (a : Array Int8) : ∀ i, zerosFrom a i ≤ a.size - i := by
  intro i
  induction hn : a.size - i generalizing i with
  | zero => rw [zerosFrom_end a (by omega)]; exact Nat.le_refl _
  | succ n ih =>
    rw [zerosFrom_succ a (by omega)]
    have := ih (i + 1) (by omega)
    split <;> omega

private theorem starts_empty (ant : Bool) : starts ant (#[] : Array UInt32) 0 = [] := by
  rw [starts]; simp

private theorem isCl_empty {ant : Bool} {c : Nat} : ¬ IsCl ant (#[] : Array UInt32) c := by
  unfold IsCl; rw [starts_empty]; simp

theorem KInv.kittenEmbedded (e : Embedding) : KInv (kittenEmbedded e) := by
  have hw : ∀ l, wlOf (Kitten.kittenEmbedded e) l = [] := fun l => by
    show (((#[] : Array (Array Katch)))[l]!).toList = []
    simp; rfl
  have hv : ∀ x : Nat, ((#[] : Array Int8))[x]! = 0 := fun x => by simp; rfl
  have hz : zeros (#[] : Array Int8) = 0 := zerosFrom_end _ (Nat.le_refl _)
  refine ⟨{
    size_even := rfl, lits_le := Nat.le_refl _, lits_eq := rfl, values_size := rfl,
    failed_size := rfl, watches_size := rfl, marks_size := (Nat.zero_div 2).symm, phases_size := (Nat.zero_div 2).symm,
    levels_size := (Nat.zero_div 2).symm, reasons_size := (Nat.zero_div 2).symm, lnext_size := (Nat.zero_div 2).symm, lprev_size := (Nat.zero_div 2).symm,
    lstamp_size := (Nat.zero_div 2).symm, imports := ⟨fun i hi => absurd hi (Nat.not_lt_zero _),
      fun e he => absurd he (Nat.not_lt_zero _), Nat.le_refl _, Nat.two_pow_pos 31,
      fun e _ => by show (#[] : Array UInt32)[e]! = 0; simp; rfl⟩,
    esize := rfl, vals := ⟨fun x => Or.inl (hv x), fun x => by
      show (#[] : Array Int8)[x ^^^ 1]! = -(#[] : Array Int8)[x]!; rw [hv, hv]; rfl, fun x _ => hv x⟩,
    phases := fun v => by show (#[] : Array UInt8)[v]! ≤ 1; simp; decide,
    arena := ⟨by
      show Parse false (#[] : Array UInt32) 0 (starts false #[] 0); rw [starts_empty]; exact .nil, fun _ h => absurd h isCl_empty,
      fun _ h => absurd h isCl_empty, fun _ h => absurd h isCl_empty⟩,
    watch := ⟨fun l w hw' => by rw [hw] at hw'; simp at hw', fun l => by rw [hw]; simp,
      fun _ h => absurd h isCl_empty⟩,
    units := ⟨fun u hu => by have : u ∈ ([] : List UInt32) := hu; simp at this, fun _ h => absurd h isCl_empty⟩,
    learned := fun _ _ h => absurd h isCl_empty,
    endOrig := Or.inr rfl, inc := Or.inl rfl, failing := Or.inl rfl,
    assumptions := fun a ha => by have : a ∈ (#[] : Array UInt32) := ha; simp at this,
    assumptions_size := by show (#[] : Array UInt32).size < 2 ^ 31; decide,
    status := Or.inl rfl, status_flag := fun h => absurd rfl h, propagated := Nat.le_refl _,
    trail_lt := fun i hi => absurd hi (Nat.not_lt_zero _),
    trail_bound := by show 2 * 0 + zeros (#[] : Array Int8) ≤ 0; rw [hz]; decide,
    marks := fun v => by show (#[] : Array Bool)[v]! = false; simp, analyzed := rfl, resolved := rfl, klause := rfl },
    fun _ => rfl, fun _ => ?_⟩
  have hl : (Kitten.kittenEmbedded e).lits / 2 = 0 := Nat.zero_div 2
  refine ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun i _ hi => absurd hi (Nat.not_lt_zero _),
    fun v hv' => absurd (hl ▸ hv') (Nat.not_lt_zero _), by rw [hl]; rfl,
    ⟨[], ⟨List.nodup_nil, fun x => by rw [hl]; simp, rfl, rfl,
      fun i h => absurd h (Nat.not_lt_zero _), fun i h => absurd h (Nat.not_lt_zero _)⟩,
      ⟨fun i _ hi => absurd hi (Nat.not_lt_zero _), fun x hx => by simp at hx,
        fun h => absurd rfl h⟩⟩,
    fun h => absurd h (by show ¬ false = true; decide)⟩

/-! ### Ticks limits and phases -/

private theorem KInv.setLimit {k : Kitten} (h : KInv k) (L : UInt64) :
    KInv { k with limitTicks := L } := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨{ h1 with }, h2, fun hf => { h3 hf with }⟩

theorem KInv.kittenSetTicksLimit {k : Kitten} (h : KInv k) (d : UInt64) :
    KInv (k.kittenSetTicksLimit d) := by
  unfold Kitten.kittenSetTicksLimit; exact h.setLimit _

theorem KInv.kittenNoTicksLimit {k : Kitten} (h : KInv k) : KInv k.kittenNoTicksLimit := by
  unfold Kitten.kittenNoTicksLimit; exact h.setLimit _

/-! ### Phases -/

private theorem phase_and_one (x : UInt64) : ((x &&& 1).toUInt8) ≤ 1 := by
  have h : (x &&& 1).toNat < 2 := by
    rw [UInt64.toNat_and]; simp only [UInt64.reduceToNat, Nat.and_one_is_mod]; omega
  rw [UInt8.le_iff_toNat_le, UInt64.toNat_toUInt8]
  simp only [UInt8.reduceToNat]; omega

private theorem phase_xor_one {p : UInt8} (h : p ≤ 1) : p ^^^ 1 ≤ 1 := by
  have h' : p.toNat ≤ 1 := by rw [UInt8.le_iff_toNat_le] at h; simpa using h
  have : p = 0 ∨ p = 1 := by
    rcases Nat.lt_or_ge p.toNat 1 with h' | h'
    · left; exact UInt8.toNat_inj.mp (by simp; omega)
    · right; exact UInt8.toNat_inj.mp (by simp; omega)
  rcases this with rfl | rfl <;> decide

private theorem phases_set {a : Array UInt8} (h : ∀ v : Nat, a[v]! ≤ 1) (i : Nat) {x : UInt8}
    (hx : x ≤ 1) : ∀ v : Nat, (a.set! i x)[v]! ≤ 1 := fun v => by
  rw [gs]; split
  · exact hx
  · exact h v

private theorem randomizeBlock_spec (random : UInt64) (i : Nat) :
    ∀ (a : Array UInt8) (t : Nat), (∀ v : Nat, a[v]! ≤ 1) →
      (randomizeBlock a i random t).size = a.size ∧ ∀ v : Nat, (randomizeBlock a i random t)[v]! ≤ 1 := by
  intro a t
  induction hn : 64 - t generalizing a t with
  | zero => intro h; rw [randomizeBlock, ite_eq_right (by omega)]; exact ⟨rfl, h⟩
  | succ n ih =>
    intro h
    rw [randomizeBlock, ite_eq_left (by omega)]
    obtain ⟨e1, e2⟩ := ih _ (t + 1) (by omega) (phases_set h _ (phase_and_one _))
    exact ⟨by rw [e1]; simp, e2⟩

private theorem randomizeTail_spec (random : UInt64) (vars : Nat) :
    ∀ (a : Array UInt8) (i shift : Nat), (∀ v : Nat, a[v]! ≤ 1) →
      (randomizeTail a random i vars shift).size = a.size ∧
        ∀ v : Nat, (randomizeTail a random i vars shift)[v]! ≤ 1 := by
  intro a i shift
  induction hn : vars - i generalizing a i shift with
  | zero => intro h; rw [randomizeTail, ite_eq_right (by omega)]; exact ⟨rfl, h⟩
  | succ n ih =>
    intro h
    rw [randomizeTail, ite_eq_left (by omega)]
    obtain ⟨e1, e2⟩ := ih _ (i + 1) (shift + 1) (by omega) (phases_set h _ (phase_and_one _))
    exact ⟨by rw [e1]; simp, e2⟩

private theorem randomizeBlocks_step (rest : Nat) (k : Kitten) (random : UInt64) (i : Nat)
    (hi : i < rest) : k.randomizeBlocks random i rest =
      ({ k with phases := randomizeBlock k.phases i random 0,
                generator := (Generator.nextRandom64 k.generator).2 } : Kitten).randomizeBlocks
        (Generator.nextRandom64 k.generator).1 (i + 64) rest := by
  rw [randomizeBlocks, ite_eq_left hi]

private theorem randomizeBlocks_spec (rest : Nat) : ∀ (n : Nat) (k : Kitten) (random : UInt64) (i : Nat),
    rest - i ≤ n → (∀ v : Nat, k.phases[v]! ≤ 1) →
    ∃ (P : Array UInt8) (g : UInt64), (k.randomizeBlocks random i rest).1 =
      { k with phases := P, generator := g } ∧ P.size = k.phases.size ∧
      ∀ v : Nat, P[v]! ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro k random i hn h
    rw [randomizeBlocks, ite_eq_right (by omega)]
    exact ⟨k.phases, k.generator, rfl, rfl, h⟩
  | succ n ih =>
    intro k random i hn h
    by_cases hi : i < rest
    · rw [randomizeBlocks_step rest k random i hi]
      obtain ⟨h2, h1⟩ := randomizeBlock_spec random i k.phases 0 h
      generalize randomizeBlock k.phases i random 0 = Q at h1 h2
      generalize hk1 : ({ k with phases := Q, generator := (Generator.nextRandom64 k.generator).2 } : Kitten) = k1
      obtain ⟨P, g, e, hs, hp⟩ := ih k1 (Generator.nextRandom64 k.generator).1 (i + 64) (by omega)
        (by rw [← hk1]; exact h1)
      refine ⟨P, g, ?_, by rw [hs, ← hk1]; exact h2, hp⟩
      rw [e, ← hk1]
    · rw [randomizeBlocks, ite_eq_right hi]
      exact ⟨k.phases, k.generator, rfl, rfl, h⟩

private theorem KInv.setPhases {k : Kitten} (h : KInv k) {P : Array UInt8} (g : UInt64)
    (hs : P.size = k.phases.size) (hp : ∀ v : Nat, P[v]! ≤ 1) :
    KInv { k with phases := P, generator := g } := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨{ h1 with phases_size := hs.trans h1.phases_size, phases := hp }, h2,
    fun hf => { h3 hf with }⟩

private theorem kittenRandomizePhases_eq (k : Kitten) : k.kittenRandomizePhases =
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

theorem KInv.kittenRandomizePhases {k : Kitten} (h : KInv k) : KInv k.kittenRandomizePhases := by
  rw [kittenRandomizePhases_eq]
  generalize hk1 : ({ k with generator := (Generator.nextRandom64 k.generator).2 } : Kitten) = k1
  have h1 : KInv k1 := by rw [← hk1]; exact h.setPhases _ rfl h.1.phases
  obtain ⟨P, g, e, hs, hp⟩ := randomizeBlocks_spec (k.size / 2 / 64 * 64) _ k1
    (Generator.nextRandom64 k.generator).1 0 (Nat.le_refl _) h1.1.phases
  generalize (k1.randomizeBlocks (Generator.nextRandom64 k.generator).1 0 (k.size / 2 / 64 * 64)) = r
    at e
  obtain ⟨k2, r1, r2⟩ := r
  dsimp only at e ⊢
  subst e
  obtain ⟨t1, t2⟩ := randomizeTail_spec r1 (k.size / 2) P r2 0 hp
  have h2 := h1.setPhases g hs hp
  have := h2.setPhases g (P := randomizeTail P r1 r2 (k.size / 2) 0) (by rw [t1]) t2
  exact this

theorem KInv.kittenFlipPhases {k : Kitten} (h : KInv k) : KInv k.kittenFlipPhases := by
  have hf : ∀ (a : Array UInt8) (i : Nat), (∀ v : Nat, a[v]! ≤ 1) →
      (flipPhasesLoop a i (k.size / 2)).size = a.size ∧
        ∀ v : Nat, (flipPhasesLoop a i (k.size / 2))[v]! ≤ 1 := by
    intro a i
    induction hn : k.size / 2 - i generalizing a i with
    | zero => intro h; rw [flipPhasesLoop, ite_eq_right (by omega)]; exact ⟨rfl, h⟩
    | succ n ih =>
      intro h
      rw [flipPhasesLoop, ite_eq_left (by omega)]
      obtain ⟨e1, e2⟩ := ih _ (i + 1) (by omega) (phases_set h _ (phase_xor_one (h i)))
      exact ⟨by rw [e1]; simp, e2⟩
  obtain ⟨e1, e2⟩ := hf k.phases 0 h.1.phases
  unfold Kitten.kittenFlipPhases
  exact h.setPhases (P := flipPhasesLoop k.phases 0 (k.size / 2)) k.generator e1 e2

/-! ### Tracking antecedents -/

private theorem Parse.toAnt {A : Array UInt32} {c : Nat} {L : List Nat} (h : Parse false A c L)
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

theorem KInv.kittenTrackAntecedents {k : Kitten} (h : KInv k) (hs : k.status = 0 ∧ k.learned = false) :
    KInv (k.kittenTrackAntecedents hs) := by
  unfold Kitten.kittenTrackAntecedents
  cases ha : k.antecedents
  · obtain ⟨h1, h2, h3⟩ := h
    have hfl : ∀ d ∈ starts false k.klauses 0, (k.klauses[d + 2]! &&& LEARNED_FLAG != 0) = false :=
      fun d hd => h1.learned hs.2 d (by unfold IsClK IsCl; rw [ha]; exact hd)
    have hp : Parse false k.klauses 0 (starts false k.klauses 0) := by
      have := h1.arena.parse; rw [ha] at this; exact this
    have hp' := hp.toAnt hfl
    have hst : starts true k.klauses 0 = starts false k.klauses 0 := hp'.eq_starts.symm
    have hcl : ∀ c, IsCl true k.klauses c ↔ IsClK k c := fun c => by
      unfold IsClK IsCl; rw [ha, hst]
    have hroot : ∀ v, RootOK k v → RootOK { k with antecedents := true } v :=
      fun v ⟨r1, r2, r3, r4, r5⟩ => ⟨r1, (hcl _).mpr r2, r3, r4, r5⟩
    refine ⟨{ h1 with
      arena := ⟨by rw [hst]; exact hp', fun c hc => h1.arena.ref_lt c ((hcl c).mp hc),
        fun c hc => h1.arena.lit_lt c ((hcl c).mp hc), fun c hc => h1.arena.distinct c ((hcl c).mp hc)⟩
      watch := ⟨fun l w hw => ⟨(hcl _).mpr (h1.watch.ok l w hw).cl, (h1.watch.ok l w hw).two,
          (h1.watch.ok l w hw).pos, (h1.watch.ok l w hw).blit, (h1.watch.ok l w hw).blit_ne,
          (h1.watch.ok l w hw).binary⟩,
        h1.watch.nodup, fun c hc => h1.watch.complete c ((hcl c).mp hc)⟩
      units := ⟨fun u hu => ⟨(hcl _).mpr (h1.units.mem u hu).1, (h1.units.mem u hu).2⟩,
        fun c hc => h1.units.complete c ((hcl c).mp hc)⟩
      learned := fun hl c hc => h1.learned hl c ((hcl c).mp hc)
      endOrig := h1.endOrig.imp (hcl _).mpr id
      inc := h1.inc.imp id (hcl _).mpr
      failing := h1.failing.imp id fun ⟨a, b, c⟩ => ⟨a, b, fun hf => (hcl _).mpr (c hf)⟩ },
      h2, fun hf => ?_⟩
    have w := h3 hf
    exact ⟨w.trail_lit, w.trail_nodup,
      fun v hv hval => (w.assigned v hv hval).imp id fun ⟨e1, e2⟩ => ⟨e1, hroot v e2⟩,
      w.counter, w.qok,
      fun _ c hc hf' => by
        have := h1.learned hs.2 c ((hcl c).mp hc)
        rw [this] at hf'; exact absurd hf' (by decide)⟩
  · have e : ({ k with antecedents := true } : Kitten) = k := by
      cases k; simp only at ha; subst ha; rfl
    rw [e]; exact h

/-! ### Clearing -/

private theorem clearWatches_spec (lits : Nat) : ∀ (n : Nat) (k : Kitten) (lit : Nat),
    lits - lit ≤ n → ∃ W : Array (Array Katch), k.clearWatches lit lits = { k with watches := W } ∧
      W.size = k.watches.size ∧
      ∀ l, (W[l]!).toList = [] ∨ ((l < lit ∨ lits ≤ l) ∧ W[l]! = k.watches[l]!) := by
  intro n
  induction n with
  | zero =>
    intro k lit hn
    refine ⟨k.watches, by rw [Kitten.clearWatches, ite_eq_right (by omega)], rfl,
      fun l => Or.inr ⟨by omega, rfl⟩⟩
  | succ n ih =>
    intro k lit hn
    by_cases hl : lit < lits
    · rw [Kitten.clearWatches, ite_eq_left hl]
      obtain ⟨W, e, hs, hW⟩ := ih { k with watches := k.watches.set! lit #[] } (lit + 1) (by omega)
      refine ⟨W, e, by rw [hs]; simp, fun l => ?_⟩
      rcases hW l with h | ⟨h1, h2⟩
      · exact Or.inl h
      · rw [h2]
        by_cases e : l = lit
        · subst e
          left
          rw [gs]
          split
          · rfl
          · rename_i hne
            rw [getElem!_neg k.watches l (fun h => hne ⟨rfl, h⟩)]; rfl
        · right
          refine ⟨by omega, gs_ne _ _ (Ne.symm e)⟩
    · refine ⟨k.watches, by rw [Kitten.clearWatches, ite_eq_right hl], rfl,
        fun l => Or.inr ⟨by omega, rfl⟩⟩

private theorem clearImports_spec : ∀ (n : Nat) (k : Kitten), k.exports.size ≤ n →
    ∃ I : Array UInt32, k.clearImports = { k with exports := #[], imports := I } ∧
      I.size = k.imports.size ∧
      ((∀ e : Nat, k.imports[e]! ≠ 0 → ∃ i, i < k.exports.size ∧ k.exports[i]!.toNat = e) →
        ∀ e : Nat, I[e]! = 0) := by
  intro n
  induction n with
  | zero =>
    intro k hn
    have he : k.exports = #[] := Array.eq_empty_of_size_eq_zero (by omega)
    refine ⟨k.imports, ?_, rfl, fun hz e => Classical.byContradiction fun hne => by
      obtain ⟨i, hi, _⟩ := hz e hne
      omega⟩
    rw [Kitten.clearImports, dite_eq_right (by omega)]
    cases k
    simp only at he
    subst he
    rfl
  | succ n ih =>
    intro k hn
    by_cases h : 0 < k.exports.size
    · rw [Kitten.clearImports, dite_eq_left h]
      obtain ⟨I, e, hs, hz⟩ := ih
        { k with
          exports := k.exports.pop
          imports := k.imports.set! (k.exports[k.exports.size - 1]).toNat 0 } (by simp; omega)
      refine ⟨I, e, by rw [hs]; simp, fun hn0 => hz fun x hx => ?_⟩
      have hb : k.exports[k.exports.size - 1] = k.exports[k.exports.size - 1]! :=
        (getElem!_pos k.exports _ (by omega)).symm
      change (k.imports.set! (k.exports[k.exports.size - 1]).toNat 0)[x]! ≠ 0 at hx
      rw [hb] at hx
      by_cases ex : k.exports[k.exports.size - 1]!.toNat = x
      · exfalso
        by_cases hx' : x < k.imports.size
        · rw [← ex, gs_self _ _ _ (by rw [ex]; exact hx')] at hx; exact hx rfl
        · rw [getElem!_neg _ x (by simp only [Array.size_set!]; exact hx')] at hx; exact hx rfl
      · rw [gs_ne _ _ ex] at hx
        obtain ⟨i, hi, hie⟩ := hn0 x hx
        have hi' : i < k.exports.size - 1 := by
          rcases Nat.lt_or_ge i (k.exports.size - 1) with h' | h'
          · exact h'
          · exact absurd (show i = k.exports.size - 1 by omega ▸ hie) ex
        refine ⟨i, by simp only [Array.size_pop]; exact hi', ?_⟩
        show k.exports.pop[i]!.toNat = x
        rw [getElem!_pos k.exports.pop i (by simp only [Array.size_pop]; exact hi'),
          Array.getElem_pop, ← getElem!_pos k.exports i (by omega)]
        exact hie
    · exact ih k (by omega)

private theorem clearVarBytes_size (bytes : Nat) : ∀ (n : Nat) (L R : Array UInt32) (e : Nat),
    bytes - 8 * e ≤ n →
    (clearVarBytes L R e bytes).1.size = L.size ∧ (clearVarBytes L R e bytes).2.size = R.size := by
  intro n
  induction n with
  | zero =>
    intro L R e hn
    rw [clearVarBytes, ite_eq_right (by omega)]
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro L R e hn
    by_cases h : 8 * e < bytes
    · rw [clearVarBytes, ite_eq_left h]
      dsimp only
      have := ih (L.set! e (clearLowBytes L[e]! (bytes - 8 * e)))
        (if bytes - 8 * e > 4 then R.set! e (clearLowBytes R[e]! (bytes - 8 * e - 4)) else R)
        (e + 1) (by omega)
      refine ⟨by rw [this.1]; simp, by rw [this.2]; split <;> simp⟩
    · rw [clearVarBytes, ite_eq_right h]
      exact ⟨rfl, rfl⟩

private theorem clearPrefix_spec {α : Type} [Inhabited α] (z : α) (n : Nat) :
    ∀ (m : Nat) (a : Array α) (i : Nat), n - i ≤ m →
    (clearPrefix a z i n).size = a.size ∧ ∀ x,
      (i ≤ x → x < n → x < a.size → (clearPrefix a z i n)[x]! = z) ∧
      ((clearPrefix a z i n)[x]! = a[x]! ∨ (clearPrefix a z i n)[x]! = z) := by
  intro m
  induction m with
  | zero =>
    intro a i hn
    rw [clearPrefix, ite_eq_right (by omega)]
    exact ⟨rfl, fun x => ⟨fun _ _ => by omega, Or.inl rfl⟩⟩
  | succ m ih =>
    intro a i hn
    by_cases h : i < n
    · rw [clearPrefix, ite_eq_left h]
      obtain ⟨hs, hx⟩ := ih (a.set! i z) (i + 1) (by omega)
      refine ⟨by rw [hs]; simp, fun x => ⟨fun h1 h2 h3 => ?_, ?_⟩⟩
      · by_cases e : x = i
        · subst e
          rcases (hx x).2 with h4 | h4
          · rw [h4, gs, ite_eq_left ⟨rfl, h3⟩]
          · exact h4
        · exact (hx x).1 (by omega) h2 (by simp; exact h3)
      · rcases (hx x).2 with h4 | h4
        · rw [h4, gs]
          split
          · exact Or.inr rfl
          · exact Or.inl rfl
        · exact Or.inr h4
    · rw [clearPrefix, ite_eq_right h]
      exact ⟨rfl, fun x => ⟨fun _ _ => by omega, Or.inl rfl⟩⟩

private theorem KInv.clearKitten {k : Kitten} (hs : k.size % 2 = 0)
    (ha : k.assumptions = #[]) (hkl : k.klause = #[]) (hk : k.klauses = #[]) (ht : k.trail = #[])
    (hu : k.units = #[]) (he : k.exports = #[]) (hw : ∀ l, wlOf k l = [])
    (hI : k.imports.size = k.esize) (h1 : k.values.size = k.size) (h2 : k.failed.size = k.size)
    (h3 : k.watches.size = k.size) (h4 : k.marks.size = k.size / 2)
    (h5 : k.phases.size = k.size / 2) (h6 : k.levels.size = k.size / 2)
    (h7 : k.reasons.size = k.size / 2) (h8 : k.lnext.size = k.size / 2)
    (h9 : k.lprev.size = k.size / 2) (h10 : k.lstamp.size = k.size / 2)
    (hp : ∀ v : Nat, k.phases[v]! ≤ 1) (hv : ∀ x : Nat, k.values[x]! = 0)
    (hm : ∀ v : Nat, k.marks[v]! = false) (han : k.analyzed = #[]) (hres : k.resolved = #[])
    (hiz : ∀ e : Nat, k.imports[e]! = 0) :
    KInv k.clearKitten := by
  have hcl : ∀ c, ¬ IsCl false k.klauses c := fun c => by rw [hk]; exact isCl_empty
  have hz := zerosFrom_le k.values 0
  refine ⟨{
    size_even := hs, lits_le := Nat.zero_le _, lits_eq := by show 0 = 2 * k.exports.size; rw [he]; rfl,
    values_size := h1, failed_size := h2, watches_size := h3, marks_size := h4,
    phases_size := h5, levels_size := h6, reasons_size := h7, lnext_size := h8,
    lprev_size := h9, lstamp_size := h10,
    imports := ⟨fun i hi => absurd hi (by show ¬ i < k.exports.size; rw [he]; exact Nat.not_lt_zero _),
      fun e he' => absurd he' (Nat.not_lt_zero _), Nat.zero_le _, Nat.two_pow_pos 31,
      fun e _ => hiz e⟩,
    esize := hI,
    vals := ⟨fun x => Or.inl (hv x), fun x => by
      show k.values[x ^^^ 1]! = -k.values[x]!; rw [hv, hv]; rfl, fun x _ => hv x⟩,
    phases := hp,
    arena := ⟨by show Parse false k.klauses 0 (starts false k.klauses 0); rw [hk, starts_empty]; exact .nil,
      fun c h => absurd h (hcl c), fun c h => absurd h (hcl c), fun c h => absurd h (hcl c)⟩,
    watch := ⟨fun l w hw' => by
        have : w ∈ wlOf k l := hw'
        rw [hw] at this; simp at this,
      fun l => by show ((wlOf k l).map (·.ref)).Nodup; rw [hw]; simp,
      fun c h => absurd h (hcl c)⟩,
    units := ⟨fun u hu' => by
      have : u ∈ k.units.toList := hu'
      rw [hu] at this; simp at this, fun c h => absurd h (hcl c)⟩,
    learned := fun _ c h => absurd h (hcl c),
    endOrig := Or.inr (by show 0 = k.klauses.size; rw [hk]; rfl),
    inc := Or.inl rfl, failing := Or.inl rfl,
    assumptions := fun a ha' => by
      have : a ∈ k.assumptions := ha'
      rw [ha] at this; simp at this,
    assumptions_size := by show k.assumptions.size < 2 ^ 31; rw [ha]; decide,
    status := Or.inl rfl, status_flag := fun h => absurd rfl h, propagated := Nat.zero_le _,
    trail_lt := fun i hi => absurd hi (by show ¬ i < k.trail.size; rw [ht]; exact Nat.not_lt_zero _),
    trail_bound := by
      show 2 * k.trail.size + zeros k.values ≤ k.size
      rw [ht]; unfold zeros; simp only [List.size_toArray, List.length_nil]; omega,
    marks := hm, analyzed := han, resolved := hres, klause := hkl },
    fun _ => rfl, fun _ => ?_⟩
  have hl : (Kitten.clearKitten k).lits / 2 = 0 := Nat.zero_div 2
  have htr : ∀ i, ¬ i < (Kitten.clearKitten k).trail.size := fun i => by
    show ¬ i < k.trail.size; rw [ht]; exact Nat.not_lt_zero _
  refine ⟨fun i hi => absurd hi (htr i), fun i _ hi => absurd hi (htr i),
    fun v hv' => absurd (hl ▸ hv') (Nat.not_lt_zero _), by rw [hl]; rfl,
    ⟨[], ⟨List.nodup_nil, fun x => by rw [hl]; simp, rfl, rfl,
      fun i h => absurd h (Nat.not_lt_zero _), fun i h => absurd h (Nat.not_lt_zero _)⟩,
      ⟨fun i _ hi => absurd hi (Nat.not_lt_zero _), fun x hx => by simp at hx,
        fun h => absurd rfl h⟩⟩,
    fun h => absurd h (by show ¬ false = true; decide)⟩

private theorem KInv.clearShape {k : Kitten} (h1 : KS k) (W : Array (Array Katch))
    (I : Array UInt32) (P : Array UInt8) (L R : Array UInt32) (V : Array Int8) (F : Array Bool)
    (hW : ∀ l : Nat, (W[l]!).toList = []) (hWs : W.size = k.watches.size) (hI : I.size = k.imports.size)
    (hP : P.size = k.phases.size) (hPv : ∀ v : Nat, P[v]! ≤ 1) (hL : L.size = k.levels.size)
    (hR : R.size = k.reasons.size) (hV : V.size = k.values.size) (hVv : ∀ x : Nat, V[x]! = 0)
    (hF : F.size = k.failed.size) (hIz : ∀ e : Nat, I[e]! = 0) :
    KInv (Kitten.clearKitten { k with
      assumptions := #[], core := #[], klause := #[], klauses := #[], trail := #[], units := #[],
      watches := W, exports := #[], imports := I, phases := P, levels := L, reasons := R,
      values := V, failed := F }) :=
  KInv.clearKitten (k := { k with
      assumptions := #[], core := #[], klause := #[], klauses := #[], trail := #[], units := #[],
      watches := W, exports := #[], imports := I, phases := P, levels := L, reasons := R,
      values := V, failed := F }) h1.size_even rfl rfl rfl rfl rfl rfl hW (hI.trans h1.esize)
    (hV.trans h1.values_size) (hF.trans h1.failed_size) (hWs.trans h1.watches_size) h1.marks_size
    (hP.trans h1.phases_size) (hL.trans h1.levels_size) (hR.trans h1.reasons_size) h1.lnext_size
    h1.lprev_size h1.lstamp_size hPv hVv h1.marks h1.analyzed h1.resolved hIz

theorem KInv.kittenClear {k : Kitten} (h : KInv k) : KInv k.kittenClear := by
  obtain ⟨h1, -, -⟩ := h
  have hwl : ∀ l, k.lits ≤ l → (k.watches[l]!).toList = [] := by
    intro l hl
    cases hw : (k.watches[l]!).toList with
    | nil => rfl
    | cons w ws =>
      have hok := h1.watch.ok l w (by
        show w ∈ (k.watches[l]!).toList; rw [hw]; exact List.mem_cons_self ..)
      have := hok.two
      have a0 := h1.arena.lit_lt _ hok.cl 0 (by omega)
      have a1 := h1.arena.lit_lt _ hok.cl 1 (by omega)
      rcases hok.pos with e | e <;> omega
  obtain ⟨W, eW, hWs, hW⟩ := clearWatches_spec k.lits k.lits
    ({ k with
      assumptions := #[], core := #[], klause := #[], klauses := #[], trail := #[], units := #[] } :
      Kitten) 0 (by omega)
  unfold Kitten.kittenClear
  dsimp only
  rw [eW]
  obtain ⟨I, eI, hIs, hIz⟩ := clearImports_spec _ ({ { k with
      assumptions := #[], core := #[], klause := #[], klauses := #[], trail := #[], units := #[] } with
      watches := W } : Kitten) (Nat.le_refl _)
  have hIz' : ∀ e : Nat, I[e]! = 0 := hIz fun x hx => by
    have hx' : k.imports[x]! ≠ 0 := hx
    have hxe : x < k.evars := Classical.byContradiction fun hc => hx' (h1.imports.zero x (by omega))
    obtain ⟨a1, a2⟩ := h1.imports.imp x hxe hx'
    exact ⟨_, a1, a2⟩
  rw [eI]
  dsimp only
  have hWe : ∀ l : Nat, (W[l]!).toList = [] := fun l => by
    rcases hW l with e | ⟨e1, e2⟩
    · exact e
    · rw [e2]
      rcases e1 with e1 | e1
      · omega
      · exact hwl l e1
  have hev := h1.size_even
  have hPs := clearPrefix_spec (0 : UInt8) (k.size / 2) _ k.phases 0 (Nat.le_refl _)
  have hVs := clearPrefix_spec (0 : Int8) k.size _ k.values 0 (Nat.le_refl _)
  have hFs := clearPrefix_spec false k.size _ k.failed 0 (Nat.le_refl _)
  have hCs := clearVarBytes_size (k.size / 2) _ k.levels k.reasons 0 (Nat.le_refl _)
  have hv0 : k.size = 0 → ∀ x : Nat, k.values[x]! = 0 := fun h0 x => by
    rw [getElem!_neg k.values x (by rw [h1.values_size, h0]; exact Nat.not_lt_zero _)]; rfl
  split
  · split
    · exact KInv.clearShape h1 W I _ _ _ _ _ hWe hWs hIs hPs.1
        (fun v => by
          rcases (hPs.2 v).2 with e | e
          · rw [e]; exact h1.phases v
          · rw [e]; decide) hCs.1 hCs.2 hVs.1
        (fun x => by
          by_cases hx : x < k.values.size
          · exact (hVs.2 x).1 (Nat.zero_le _) (by rw [← h1.values_size]; exact hx) hx
          · rw [getElem!_neg _ x (by rw [hVs.1]; exact hx)]; rfl) hFs.1 hIz'
    · rename_i hc1 hc2
      simp only [bne_iff_ne, ne_eq] at hc1 hc2
      omega
  · split
    · rename_i hc1 hc2
      simp only [bne_iff_ne, ne_eq] at hc1 hc2
      omega
    · rename_i hc1 hc2
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hc1 hc2
      exact KInv.clearShape h1 W I _ _ _ _ _ hWe hWs hIs rfl h1.phases rfl rfl rfl (hv0 (by omega)) rfl
        hIz'

/-! ### Random picks and permutations -/

private theorem roundToDouble_le (P : Nat) (hP : 2 ^ 53 ≤ P) :
    roundToDouble P ≤ P + 2 ^ (Nat.log2 P - 53) := by
  have hL53 : 53 ≤ Nat.log2 P := (Nat.le_log2 (by omega)).mpr hP
  unfold roundToDouble
  rw [ite_eq_right (by omega)]
  dsimp only
  have hE : 2 ^ (Nat.log2 P - 52) = 2 * 2 ^ (Nat.log2 P - 53) := by
    rw [show Nat.log2 P - 52 = (Nat.log2 P - 53) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hH : Nat.log2 P - 52 - 1 = Nat.log2 P - 53 := by omega
  rw [hH, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hdm := Nat.div_add_mod P (2 ^ (Nat.log2 P - 52))
  generalize 2 ^ (Nat.log2 P - 52) = E at hE hdm ⊢
  generalize 2 ^ (Nat.log2 P - 53) = H at hE ⊢
  subst hE
  split
  · rename_i hc
    have hr : H ≤ P % (2 * H) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hc
      omega
    rw [Nat.succ_mul, Nat.mul_comm]
    omega
  · rw [Nat.mul_comm]
    omega

private theorem pick_scaled_lt (d t : Nat) (hd : 0 < d) (ht : t < 2 ^ 32) :
    roundToDouble (d * t) / 2 ^ 32 < d := by
  rw [Nat.div_lt_iff_lt_mul (by decide)]
  have hP : d * t + d ≤ d * 2 ^ 32 := by
    have : d * (t + 1) ≤ d * 2 ^ 32 := Nat.mul_le_mul_left d ht
    rw [Nat.mul_succ] at this; exact this
  by_cases h53 : d * t < 2 ^ 53
  · unfold roundToDouble; rw [ite_eq_left h53]; omega
  · have h1 := roundToDouble_le (d * t) (by omega)
    have hL : 2 ^ Nat.log2 (d * t) ≤ d * t := Nat.log2_self_le (by omega)
    have hL53 : 53 ≤ Nat.log2 (d * t) := (Nat.le_log2 (by omega)).mpr (by omega)
    have e : 2 ^ Nat.log2 (d * t) = 2 ^ (Nat.log2 (d * t) - 53) * 2 ^ 53 := by
      rw [← Nat.pow_add]; congr 1; omega
    have hlt : 2 ^ (Nat.log2 (d * t) - 53) < d := by
      apply Nat.lt_of_not_le
      intro hc
      have h2 : d * 2 ^ 53 ≤ 2 ^ (Nat.log2 (d * t) - 53) * 2 ^ 53 := Nat.mul_le_mul_right _ hc
      have h3 : d * 2 ^ 32 < d * 2 ^ 53 := Nat.mul_lt_mul_of_pos_left (by decide) hd
      omega
    omega

private theorem pickRandom_lt (g : Generator) (n : UInt32) (hn : n ≠ 0) :
    (pickRandom g 0 n).1.toNat < n.toNat := by
  have hn' : n.toNat ≠ 0 := fun e => hn (UInt32.toNat_inj.mp (by rw [e]; rfl))
  unfold pickRandom
  rw [ite_eq_right (by simpa using fun e => hn e.symm)]
  generalize Generator.nextRandom32 g = p
  obtain ⟨t, g'⟩ := p
  dsimp only
  have hs := pick_scaled_lt n.toNat t.toNat (by omega) (UInt32.toNat_lt t)
  rw [UInt32.sub_zero, UInt32.zero_add, toNat_ofNat_lt (by have := UInt32.toNat_lt n; omega)]
  exact hs

private theorem pickRandom_le (g : Generator) (i : Nat) :
    (pickRandom g 0 (UInt32.ofNat i)).1.toNat ≤ i := by
  by_cases h : UInt32.ofNat i = 0
  · unfold pickRandom; rw [ite_eq_left (by simp [h])]; simp
  · have := pickRandom_lt g _ h
    have := UInt32.toNat_ofNat_le (n := i)
    omega

private theorem swap_perm {α : Type} [Inhabited α] (a : Array α) {i j : Nat} (hi : i < a.size)
    (hj : j < a.size) : ((a.set! i a[j]!).set! j a[i]!).toList.Perm a.toList := by
  rw [Array.toList_set!, Array.toList_set!, getElem!_pos a j hj, getElem!_pos a i hi]
  have := List.set_set_perm (as := a.toList) (i := i) (j := j) (by simpa using hi) (by simpa using hj)
  simpa using this

private theorem shuffleKatches_perm : ∀ (n : Nat) (g : Generator) (a : Array Katch) (i : Nat),
    a.size - i ≤ n → (shuffleKatches g a i).2.toList.Perm a.toList := by
  intro n
  induction n with
  | zero =>
    intro g a i hn
    rw [shuffleKatches, ite_eq_right (by omega)]
  | succ n ih =>
    intro g a i hn
    by_cases hi : i < a.size
    · rw [shuffleKatches, ite_eq_left hi]
      have hb := pickRandom_le g i
      generalize pickRandom g 0 (UInt32.ofNat i) = p at hb ⊢
      obtain ⟨j, g'⟩ := p
      dsimp only at hb ⊢
      split
      · exact ih g' a (i + 1) (by omega)
      · have hj : j.toNat < a.size := by omega
        exact (ih g' _ (i + 1) (by simp; omega)).trans (swap_perm a hi hj)
    · rw [shuffleKatches, ite_eq_right hi]

private theorem shuffleUnsigned_perm : ∀ (n : Nat) (g : Generator) (a : Array UInt32) (i : Nat),
    a.size - i ≤ n → (shuffleUnsigned g a i).2.toList.Perm a.toList := by
  intro n
  induction n with
  | zero =>
    intro g a i hn
    rw [shuffleUnsigned, ite_eq_right (by omega)]
  | succ n ih =>
    intro g a i hn
    by_cases hi : i < a.size
    · rw [shuffleUnsigned, ite_eq_left hi]
      have hb := pickRandom_le g i
      generalize pickRandom g 0 (UInt32.ofNat i) = p at hb ⊢
      obtain ⟨j, g'⟩ := p
      dsimp only at hb ⊢
      split
      · exact ih g' a (i + 1) (by omega)
      · have hj : j.toNat < a.size := by omega
        exact (ih g' _ (i + 1) (by simp; omega)).trans (swap_perm a hi hj)
    · rw [shuffleUnsigned, ite_eq_right hi]

/-! ### The decision queue under shuffling -/

/-- The stamps increase along the queue `Q` and are below the queue stamp. -/
private def QSt (S : Array UInt64) (qs : UInt64) (Q : List UInt32) : Prop :=
  (∀ i j (hi : i < Q.length) (hj : j < Q.length), i < j → S[Q[i].toNat]! < S[Q[j].toNat]!) ∧
    ∀ x ∈ Q, S[x.toNat]! < qs

private theorem u64_lt_succ {qs : UInt64} (hw : qs ≠ 0xFFFFFFFFFFFFFFFF) : qs < qs + 1 := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  have : qs.toNat ≠ 2 ^ 64 - 1 := fun e => hw (UInt64.toNat_inj.mp (by rw [e]; rfl))
  have := UInt64.toNat_lt qs
  simp only [UInt64.reduceToNat]
  omega

private theorem QSt.move {S : Array UInt64} {qs : UInt64} {Q : List UInt32} (h : QSt S qs Q)
    (hQ : Q.Nodup) {j : Nat} (hj : j < Q.length) (hS : Q[j]!.toNat < S.size)
    (hw : qs ≠ 0xFFFFFFFFFFFFFFFF) : QSt (S.set! Q[j]!.toNat qs) (qs + 1) (mvQ Q j) := by
  have hlen := mvQ_length Q j hj
  have hinj : ∀ a b, a < Q.length → b < Q.length → Q[a]! = Q[b]! → a = b := fun a b ha hb e => by
    rw [getElem!_pos Q a ha, getElem!_pos Q b hb] at e
    exact (List.nodup_iff_eq_of_getElem_eq.mp hQ) a b ha hb e
  have hlt1 := u64_lt_succ hw
  have gS : ∀ x : UInt32, (S.set! Q[j]!.toNat qs)[x.toNat]! = if Q[j]! = x then qs else S[x.toNat]! :=
    fun x => gsu S _ x qs hS
  have hmemQ : ∀ x, x ∈ mvQ Q j ↔ x ∈ Q := mem_mvQ Q j hj
  have hlt : ∀ x ∈ Q, S[x.toNat]! < qs := h.2
  refine ⟨fun a c ha hc hac => ?_, fun x hx => ?_⟩
  · rw [← getElem!_pos (mvQ Q j) a ha, ← getElem!_pos (mvQ Q j) c hc]
    rw [hlen] at ha hc
    by_cases ec : c + 1 = Q.length
    · have : c = Q.length - 1 := by omega
      subst this
      rw [mvQ_last Q j hj, gS Q[j]!, ite_eq_left rfl, mvQ_get Q j hj a (by omega), gS]
      have hne : Q[j]! ≠ Q[if a < j then a else a + 1]! := fun e => by
        have := hinj _ _ hj (by split <;> omega) e
        split at this <;> omega
      rw [ite_eq_right hne]
      exact hlt _ (list_getElem!_mem (by split <;> omega))
    · rw [mvQ_get Q j hj a (by omega), mvQ_get Q j hj c (by omega), gS, gS]
      have hne : ∀ b, b < Q.length - 1 → Q[j]! ≠ Q[if b < j then b else b + 1]! := fun b hb e => by
        have := hinj _ _ hj (by split <;> omega) e
        split at this <;> omega
      rw [ite_eq_right (hne a (by omega)), ite_eq_right (hne c (by omega))]
      have := h.1 (if a < j then a else a + 1) (if c < j then c else c + 1)
        (by split <;> omega) (by split <;> omega) (by split <;> split <;> omega)
      rw [← getElem!_pos Q _ (by split <;> omega), ← getElem!_pos Q _ (by split <;> omega)] at this
      exact this
  · rw [gS]
    split
    · exact hlt1
    · exact UInt64.lt_trans (hlt x ((hmemQ x).mp hx)) hlt1

private theorem mvQ_end (Q : List UInt32) (hQ : 0 < Q.length) : mvQ Q (Q.length - 1) = Q := by
  have hlen := mvQ_length Q (Q.length - 1) (by omega)
  apply List.ext_getElem hlen
  intro i h1 h2
  rw [← getElem!_pos (mvQ Q _) i h1, ← getElem!_pos Q i h2]
  by_cases e : i = Q.length - 1
  · subst e; exact mvQ_last Q _ (by omega)
  · exact mvQ_lt Q _ (by omega) (by omega)

private theorem gs_eq {α : Type} [Inhabited α] (A : Array α) (x v : Nat) (y : α)
    (h : x = v → A[v]! = y) : (A.set! x y)[v]! = A[v]! := by
  rw [gs]
  split
  · rename_i e; exact (h e.1).symm
  · rfl

private theorem gss {α : Type} [Inhabited α] (A : Array α) (x v : Nat) (y z : α) :
    ((A.set! x y).set! x z)[v]! = (A.set! x z)[v]! := by
  rw [gs, gs A x v y, gs A x v z]
  simp only [Array.size_set!]
  by_cases e : x = v ∧ x < A.size
  · rw [ite_eq_left e, ite_eq_left e]
  · rw [ite_eq_right e, ite_eq_right e, ite_eq_right e]

private theorem deqEnq_last (k : Kitten) (idx : UInt32) (hn : k.lnext[idx.toNat]! = INVALID) :
    (k.dequeue idx).enqueue idx = { k with
      qfirst := if k.lprev[idx.toNat]! = INVALID then idx else k.qfirst
      lnext := (if k.lprev[idx.toNat]! = INVALID then k.lnext
        else (k.lnext.set! k.lprev[idx.toNat]!.toNat INVALID).set! k.lprev[idx.toNat]!.toNat idx).set!
          idx.toNat INVALID
      lprev := k.lprev.set! idx.toNat k.lprev[idx.toNat]!
      qlast := idx
      lstamp := k.lstamp.set! idx.toNat k.qstamp
      qstamp := k.qstamp + 1
      outOfResources := k.outOfResources || k.qstamp == 0xFFFFFFFFFFFFFFFF } := by
  unfold dequeue enqueue
  by_cases hp : k.lprev[idx.toNat]! = INVALID
  · simp [hn, hp]
  · simp [hn, hp]

/-- The queue links and the increasing stamps (without the search position). -/
private def QLS (vars : Nat) (k : Kitten) : Prop :=
  ∃ Q, QListP vars k.qfirst k.qlast k.lnext k.lprev Q ∧ QSt k.lstamp k.qstamp Q

private theorem QLS.step {vars : Nat} {k : Kitten} (h : QLS vars k) (hN : vars ≤ k.lnext.size)
    (hP : vars ≤ k.lprev.size) (hS : vars ≤ k.lstamp.size) (hv : vars ≤ 2 ^ 31) {idx : UInt32}
    (hidx : idx.toNat < vars) (hf : ((k.dequeue idx).enqueue idx).outOfResources = false) :
    QLS vars ((k.dequeue idx).enqueue idx) := by
  obtain ⟨Q, hL, hS'⟩ := h
  have hmem : idx ∈ Q := (hL.mem idx).mpr hidx
  obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp hmem
  have ej' : Q[j]! = idx := by rw [getElem!_pos Q j hj]; exact ej
  have hQpos : 0 < Q.length := by omega
  have hlast : k.qlast = Q[Q.length - 1]! := by rw [hL.last]; exact getLastD_pos _ hQpos
  have hw : k.qstamp ≠ 0xFFFFFFFFFFFFFFFF := by
    intro e''
    obtain ⟨f', l', N', P', e', -⟩ := dequeue_shape k idx
    obtain ⟨f, N, P, S, e, -⟩ := enqueue_shape (k.dequeue idx) idx
    rw [e] at hf
    dsimp only at hf
    rw [e'] at hf
    dsimp only at hf
    rw [e''] at hf
    simp at hf
  by_cases hj1 : j + 1 < Q.length
  · have hl : idx ≠ k.qlast := fun e => by
      rw [hlast, ← ej'] at e; have := hL.inj hj (by omega) e; omega
    have hmv : (k.dequeue idx).enqueue idx = k.moveToFront idx := by
      unfold Kitten.moveToFront; rw [ite_eq_right (by simpa using hl)]
    rw [hmv]
    have hnext : k.lnext[idx.toNat]! = Q[j + 1]! := by
      rw [← ej', hL.next' hj, ite_eq_right (by omega)]
    have hnI : k.lnext[idx.toNat]! ≠ INVALID := by
      rw [hnext]; exact hL.ne_invalid hv (list_getElem!_mem hj1)
    have hlI : k.qlast ≠ INVALID := by
      rw [hlast]; exact hL.ne_invalid hv (list_getElem!_mem (by omega))
    rw [moveToFront_eq k idx hl hnI hlI]
    refine ⟨mvQ Q j, ?_, ?_⟩
    · have := hL.move hN hP hv hj1
      rw [ej'] at this
      exact this
    · have := hS'.move hL.nodup hj (by rw [ej']; omega) hw
      rw [ej'] at this
      exact this
  · have hjl : j = Q.length - 1 := by omega
    have hn : k.lnext[idx.toNat]! = INVALID := by
      rw [← ej', hL.next' hj, ite_eq_left (by omega)]
    have hp : k.lprev[idx.toNat]! = if j = 0 then INVALID else Q[j - 1]! := by
      rw [← ej', hL.prev' hj]
    rw [deqEnq_last k idx hn]
    refine ⟨Q, ⟨hL.nodup, hL.mem, ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩, ?_⟩
    · show (if k.lprev[idx.toNat]! = INVALID then idx else k.qfirst) = Q.headD INVALID
      rw [hp]
      by_cases e : j = 0
      · rw [ite_eq_left e, ite_eq_left rfl, headD_pos _ hQpos, ← ej', e]
      · rw [ite_eq_right e, ite_eq_right (hL.ne_invalid hv (list_getElem!_mem (by omega)))]
        exact hL.first
    · show idx = Q.getLastD INVALID
      rw [getLastD_pos _ hQpos, ← hjl, ej']
    · show (k.lprev.set! idx.toNat k.lprev[idx.toNat]!)[Q[i].toNat]! = _
      rw [gs_eq _ _ _ _ (fun e => by rw [← e])]
      exact hL.prev i hi
    · show ((if k.lprev[idx.toNat]! = INVALID then k.lnext
        else (k.lnext.set! k.lprev[idx.toNat]!.toNat INVALID).set! k.lprev[idx.toNat]!.toNat idx).set!
          idx.toNat INVALID)[Q[i].toNat]! = _
      have hX : ∀ v : Nat, (if k.lprev[idx.toNat]! = INVALID then k.lnext
          else (k.lnext.set! k.lprev[idx.toNat]!.toNat INVALID).set!
            k.lprev[idx.toNat]!.toNat idx)[v]! = k.lnext[v]! := by
        intro v
        split
        · rfl
        · rename_i hpI
          have hj0 : j ≠ 0 := fun e => hpI (by rw [hp, ite_eq_left e])
          rw [hp, ite_eq_right hj0] at hpI ⊢
          rw [gss]
          apply gs_eq
          intro e
          rw [← e, hL.next' (by omega), ite_eq_right (by omega), show j - 1 + 1 = j by omega, ej']
      rw [gs_eq _ _ _ _ (fun e => by rw [← e, hX, hn]), hX]
      exact hL.next i hi
    · have := hS'.move hL.nodup hj (by rw [ej']; omega) hw
      rw [ej', hjl, mvQ_end Q hQpos] at this
      exact this

private theorem deqEnq_shape (k : Kitten) (idx : UInt32) :
    ∃ (f : UInt32) (N P : Array UInt32) (S : Array UInt64),
      (k.dequeue idx).enqueue idx = { k with
        qfirst := f
        qlast := idx
        lnext := N
        lprev := P
        lstamp := S
        qstamp := k.qstamp + 1
        outOfResources := k.outOfResources || k.qstamp == 0xFFFFFFFFFFFFFFFF } ∧
      N.size = k.lnext.size ∧ P.size = k.lprev.size ∧ S.size = k.lstamp.size := by
  obtain ⟨f, l, N, P, e, n1, p1⟩ := dequeue_shape k idx
  rw [e]
  obtain ⟨f', N', P', S', e', n2, p2, s2⟩ := enqueue_shape
    { k with qfirst := f, qlast := l, lnext := N, lprev := P } idx
  rw [e']
  exact ⟨f', N', P', S', rfl, by rw [n2, ← n1], by rw [p2, ← p1], s2⟩

private theorem shuffleQueueLoop_spec (vars : Nat) (hv : vars ≤ 2 ^ 31) :
    ∀ (n : Nat) (k : Kitten) (i : Nat), vars - i ≤ n →
    vars ≤ k.lnext.size → vars ≤ k.lprev.size → vars ≤ k.lstamp.size →
    ∃ (g : Generator) (f l : UInt32) (N P : Array UInt32) (S : Array UInt64) (qs : UInt64) (F : Bool),
      k.shuffleQueueLoop i vars = { k with
        generator := g
        qfirst := f
        qlast := l
        lnext := N
        lprev := P
        lstamp := S
        qstamp := qs
        outOfResources := F } ∧
      N.size = k.lnext.size ∧ P.size = k.lprev.size ∧ S.size = k.lstamp.size ∧
      (F = false → k.outOfResources = false ∧ (QLS vars k → QLS vars (k.shuffleQueueLoop i vars))) := by
  intro n
  induction n with
  | zero =>
    intro k i hn _ _ _
    rw [Kitten.shuffleQueueLoop, ite_eq_right (by omega)]
    exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, fun hf => ⟨hf, id⟩⟩
  | succ n ih =>
    intro k i hn hN hP hS
    by_cases hi : i < vars
    · rw [Kitten.shuffleQueueLoop, ite_eq_left hi]
      have hb := pickRandom_lt k.generator (UInt32.ofNat vars) (fun e => by
        have := congrArg UInt32.toNat e
        rw [toNat_ofNat_lt (by omega)] at this
        simp at this; omega)
      rw [toNat_ofNat_lt (by omega)] at hb
      generalize pickRandom k.generator 0 (UInt32.ofNat vars) = p at hb ⊢
      obtain ⟨idx, g⟩ := p
      dsimp only at hb ⊢
      obtain ⟨f, N, P, S, e, n1, p1, s1⟩ := deqEnq_shape { k with generator := g } idx
      have hst : QLS vars { k with generator := g } →
          ((({ k with generator := g } : Kitten).dequeue idx).enqueue idx).outOfResources = false →
          QLS vars ((({ k with generator := g } : Kitten).dequeue idx).enqueue idx) :=
        fun hk hf => QLS.step hk hN hP hS hv hb hf
      obtain ⟨g', f', l', N', P', S', qs', F', e', n2, p2, s2, hF⟩ :=
        ih ((({ k with generator := g } : Kitten).dequeue idx).enqueue idx) (i + 1) (by omega)
          (by rw [e]; show vars ≤ N.size; rw [n1]; exact hN)
          (by rw [e]; show vars ≤ P.size; rw [p1]; exact hP)
          (by rw [e]; show vars ≤ S.size; rw [s1]; exact hS)
      refine ⟨g', f', l', N', P', S', qs', F', by rw [e', e], by rw [n2, e]; exact n1,
        by rw [p2, e]; exact p1, by rw [s2, e]; exact s1, fun hf => ?_⟩
      obtain ⟨hf1, hq⟩ := hF hf
      have hf2 := hf1
      rw [e] at hf2
      have hf0 : k.outOfResources = false := by
        simp only [Bool.or_eq_false_iff] at hf2; exact hf2.1
      exact ⟨hf0, fun hk => hq (hst hk hf1)⟩
    · rw [Kitten.shuffleQueueLoop, ite_eq_right hi]
      exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, fun hf => ⟨hf, id⟩⟩

private theorem qstamp_last {V : Array Int8} {S : Array UInt64} {qs : UInt64} {Q : List UInt32}
    {vars : Nat} {f l : UInt32} {N P : Array UInt32} (hL : QListP vars f l N P Q) (h : QSt S qs Q) :
    QStampP V S qs l Q := by
  refine ⟨h.1, h.2, fun hne => ?_⟩
  have hpos : 0 < Q.length := List.length_pos_iff.mpr hne
  have hl : l = Q[Q.length - 1]! := by rw [hL.last]; exact getLastD_pos _ hpos
  refine ⟨by rw [hl]; exact list_getElem!_mem (by omega), fun x hx hlt => ?_⟩
  exfalso
  obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [hl, getElem!_pos Q _ (by omega)] at hlt
  by_cases e : c = Q.length - 1
  · subst e; exact UInt64.lt_irrefl _ hlt
  · have := h.1 c (Q.length - 1) hc (by omega) (by omega)
    exact UInt64.lt_irrefl _ (UInt64.lt_trans this hlt)

/-! ### Watches and units under shuffling -/

private theorem shuffleWatches_spec (lits : Nat) : ∀ (n : Nat) (k : Kitten) (lit : Nat),
    lits - lit ≤ n → ∃ (g : Generator) (W : Array (Array Katch)),
      k.shuffleWatches lit lits = { k with generator := g, watches := W } ∧
      W.size = k.watches.size ∧ ∀ l : Nat, (W[l]!).toList.Perm (k.watches[l]!).toList := by
  intro n
  induction n with
  | zero =>
    intro k lit hn
    rw [Kitten.shuffleWatches, ite_eq_right (by omega)]
    exact ⟨_, _, rfl, rfl, fun l => List.Perm.refl _⟩
  | succ n ih =>
    intro k lit hn
    by_cases hl : lit < lits
    · rw [Kitten.shuffleWatches, ite_eq_left hl]
      dsimp only
      have hp := shuffleKatches_perm _ k.generator k.watches[lit]! 0 (Nat.le_refl _)
      generalize shuffleKatches k.generator k.watches[lit]! 0 = p at hp ⊢
      obtain ⟨g, ws⟩ := p
      dsimp only at hp ⊢
      obtain ⟨g', W, e, hs, hW⟩ := ih
        { k with generator := g, watches := (k.watches.set! lit #[]).set! lit ws } (lit + 1) (by omega)
      refine ⟨g', W, e, by rw [hs]; simp, fun l => (hW l).trans ?_⟩
      show (((k.watches.set! lit #[]).set! lit ws)[l]!).toList.Perm (k.watches[l]!).toList
      rw [gss, gs]
      split
      · rename_i h; rw [← h.1]; exact hp
      · exact List.Perm.refl _
    · rw [Kitten.shuffleWatches, ite_eq_right hl]
      exact ⟨_, _, rfl, rfl, fun l => List.Perm.refl _⟩

private theorem WatchP.perm {ant : Bool} {A : Array UInt32} {wl wl' : Nat → List Katch}
    (h : WatchP ant A wl) (hp : ∀ l, (wl' l).Perm (wl l)) : WatchP ant A wl' :=
  ⟨fun l w hw => h.ok l w ((hp l).mem_iff.mp hw),
    fun l => ((hp l).map _).nodup_iff.mpr (h.nodup l),
    fun c hc h2 => by
      obtain ⟨⟨w, hw, e⟩, ⟨w', hw', e'⟩⟩ := h.complete c hc h2
      exact ⟨⟨w, (hp _).mem_iff.mpr hw, e⟩, ⟨w', (hp _).mem_iff.mpr hw', e'⟩⟩⟩

private theorem UnitsP.perm {ant : Bool} {A : Array UInt32} {U U' : List UInt32} (h : UnitsP ant A U)
    (hp : U'.Perm U) : UnitsP ant A U' :=
  ⟨fun u hu => h.mem u (hp.mem_iff.mp hu), fun c hc h1 => by
    obtain ⟨u, hu, e⟩ := h.complete c hc h1
    exact ⟨u, hp.mem_iff.mpr hu, e⟩⟩

theorem KInv.kittenShuffleClauses {k : Kitten} (h : KInv k) (hs : k.status = 0) :
    KInv (k.kittenShuffleClauses hs) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hfail := h2 hs
  have hv : k.lits / 2 ≤ 2 ^ 31 := Nat.le_trans (Nat.div_le_div_right h1.lits_le_pow) (by decide)
  have hle := h1.lits_le
  have hN : k.lits / 2 ≤ k.lnext.size := by rw [h1.lnext_size]; omega
  have hP : k.lits / 2 ≤ k.lprev.size := by rw [h1.lprev_size]; omega
  have hS : k.lits / 2 ≤ k.lstamp.size := by rw [h1.lstamp_size]; omega
  obtain ⟨g, f, l, N, P, S, qs, F, e, n1, p1, s1, hF⟩ :=
    shuffleQueueLoop_spec (k.lits / 2) hv _ k 0 (Nat.le_refl _) hN hP hS
  have eq : k.shuffleQueue = { k with
      generator := g, qfirst := f, qlast := l, lnext := N, lprev := P, lstamp := S, qstamp := qs,
      outOfResources := F, qsearch := l } := by
    unfold Kitten.shuffleQueue Kitten.updateSearch
    rw [e]
  unfold Kitten.kittenShuffleClauses
  dsimp only
  rw [eq]
  obtain ⟨gW, W, eW, hWs, hW⟩ := shuffleWatches_spec k.lits _ ({ k with
      generator := g, qfirst := f, qlast := l, lnext := N, lprev := P, lstamp := S, qstamp := qs,
      outOfResources := F, qsearch := l } : Kitten) 0 (Nat.le_refl _)
  rw [eW]
  unfold Kitten.shuffleUnits
  dsimp only
  have hU := shuffleUnsigned_perm _ gW k.units 0 (Nat.le_refl _)
  generalize shuffleUnsigned gW k.units 0 = p at hU ⊢
  obtain ⟨gU, U⟩ := p
  dsimp only at hU ⊢
  have hmemU : ∀ x, x ∈ k.units → x ∈ U := fun x hx =>
    Array.mem_def.mpr (hU.mem_iff.mpr (Array.mem_def.mp hx))
  refine ⟨{ h1 with
    lnext_size := n1.trans h1.lnext_size
    lprev_size := p1.trans h1.lprev_size
    lstamp_size := s1.trans h1.lstamp_size
    watches_size := hWs.trans h1.watches_size
    watch := WatchP.perm h1.watch hW
    units := UnitsP.perm h1.units hU
    failing := Or.inl hfail
    status_flag := fun h => absurd hs h }, fun _ => hfail, fun hf => ?_⟩
  obtain ⟨hk, hq⟩ := hF hf
  have w := h3 hk
  have hq' := hq (by obtain ⟨Q, hL, hS2⟩ := w.qok; exact ⟨Q, hL, hS2.inc, hS2.lt⟩)
  rw [e] at hq'
  obtain ⟨Q, hL, hS'⟩ := hq'
  exact ⟨w.trail_lit, w.trail_nodup, fun v hv1 hv2 => (w.assigned v hv1 hv2).imp id
    fun ⟨a1, a2⟩ => ⟨a1, hmemU _ a2.1, a2.2⟩, w.counter, ⟨Q, hL, qstamp_last hL hS'⟩, w.ant⟩

end Kitten
end LeanKissat
