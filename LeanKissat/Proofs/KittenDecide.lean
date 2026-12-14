import LeanKissat.Proofs.KittenAnalyze

/-!
# Kitten proofs: decisions
-/

namespace LeanKissat
namespace Kitten

/-! ### Counting unassigned variables -/

theorem countU_pos (V : Array Int8) : ∀ n, countU V n ≠ 0 → ∃ v, v < n ∧ V[2 * v]! = 0
  | 0 => fun h => absurd rfl h
  | n + 1 => fun h => by
    simp only [countU] at h
    by_cases e : V[2 * n]! = 0
    · exact ⟨n, by omega, e⟩
    · rw [ite_eq_right e] at h
      obtain ⟨v, hv, ev⟩ := countU_pos V n (by omega)
      exact ⟨v, by omega, ev⟩

/-! ### The decision queue walk -/

section Walk
variable {k : Kitten} {Q : List UInt32}

/-- The walk is at `Q[i]` and all variables after it are assigned. -/
def WalkAt (k : Kitten) (Q : List UInt32) (i : Nat) : Prop :=
  i < Q.length ∧ ∀ j, i < j → j < Q.length → k.values[2 * Q[j]!.toNat]! ≠ 0

theorem walk_step (hL : QListP (k.lits / 2) k.qfirst k.qlast k.lnext k.lprev Q)
    (hv : k.lits / 2 ≤ 2 ^ 31) (hne : ∃ v, v < k.lits / 2 ∧ k.values[2 * v]! = 0) {i : Nat}
    (hi : WalkAt k Q i) (hc : walkCont k Q[i]! = true) :
    0 < i ∧ walkBody k Q[i]! hc = Q[i - 1]! ∧ WalkAt k Q (i - 1) := by
  have hlt : ∀ j, j < Q.length → Q[j]!.toNat < k.lits / 2 := fun j hj =>
    (hL.mem _).mp (list_getElem!_mem hj)
  have hc' : k.values[2 * Q[i]!.toNat]! ≠ 0 := by
    unfold walkCont at hc
    rw [toNat_two_mul (by have := hlt i hi.1; omega)] at hc
    simpa using hc
  have hall : ∀ j, i ≤ j → j < Q.length → k.values[2 * Q[j]!.toNat]! ≠ 0 := fun j h1 h2 => by
    by_cases e : j = i
    · subst e; exact hc'
    · exact hi.2 j (by omega) h2
  have hpos : 0 < i := Classical.byContradiction fun h0 => by
    obtain ⟨v, hv1, hv2⟩ := hne
    have hx : (UInt32.ofNat v) ∈ Q := (hL.mem _).mpr (by rw [toNat_ofNat_lt (by omega)]; exact hv1)
    obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp hx
    have := hall j (by omega) hj
    rw [getElem!_pos Q j hj, ej, toNat_ofNat_lt (by omega)] at this
    exact this hv2
  refine ⟨hpos, ?_, by have := hi.1; omega, fun j h1 h2 => hall j (by omega) h2⟩
  unfold walkBody
  rw [hL.prev' hi.1, ite_eq_right (by omega)]

theorem walk_acc (hL : QListP (k.lits / 2) k.qfirst k.qlast k.lnext k.lprev Q)
    (hv : k.lits / 2 ≤ 2 ^ 31) (hne : ∃ v, v < k.lits / 2 ∧ k.values[2 * v]! = 0) :
    ∀ i, WalkAt k Q i → Acc (WhileR (walkCont k) (walkBody k)) Q[i]! := by
  intro i
  induction i with
  | zero =>
    intro hi
    refine ⟨_, fun t ⟨hc, _⟩ => ?_⟩
    exact absurd (walk_step hL hv hne hi hc).1 (Nat.lt_irrefl 0)
  | succ i ih =>
    intro hi
    refine ⟨_, fun t ⟨hc, et⟩ => ?_⟩
    obtain ⟨_, e2, e3⟩ := walk_step hL hv hne hi hc
    rw [et, e2]
    exact ih e3

end Walk

theorem QOK.walkAt {k : Kitten} (hq : QOK k) :
    ∃ Q, QListP (k.lits / 2) k.qfirst k.qlast k.lnext k.lprev Q ∧
      QStampP k.values k.lstamp k.qstamp k.qsearch Q ∧
      (Q ≠ [] → ∃ i, Q[i]! = k.qsearch ∧ WalkAt k Q i) := by
  obtain ⟨Q, hL, hS⟩ := hq
  refine ⟨Q, hL, hS, fun hQ => ?_⟩
  obtain ⟨s1, s2⟩ := hS.search hQ
  obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.mp s1
  refine ⟨i, by rw [getElem!_pos Q i hi]; exact ei, hi, fun j h1 h2 => ?_⟩
  have := hS.inc i j hi h2 h1
  rw [ei] at this
  exact s2 _ (list_getElem!_mem h2) (by rw [getElem!_pos Q j h2]; exact this)

theorem exists_unassigned {k : Kitten} (hc : k.unassigned.toNat = countU k.values (k.lits / 2))
    (hu : k.unassigned ≠ 0) : ∃ v, v < k.lits / 2 ∧ k.values[2 * v]! = 0 :=
  countU_pos _ _ (by rw [← hc]; intro e; exact hu (UInt32.toNat_inj.mp (by rw [e]; rfl)))

/-- The decision queue walk of `decide` (kitten.c) ends. -/
theorem accWalk {k : Kitten} (hq : QOK k) (hc : k.unassigned.toNat = countU k.values (k.lits / 2))
    (hu : k.unassigned ≠ 0) (hv : k.lits / 2 ≤ 2 ^ 31) :
    Acc (WhileR (walkCont k) (walkBody k)) k.qsearch := by
  obtain ⟨Q, hL, _, hW⟩ := hq.walkAt
  have hne := exists_unassigned hc hu
  have hQ : Q ≠ [] := fun e => by
    obtain ⟨v, hv1, _⟩ := hne
    have := (hL.mem (UInt32.ofNat v)).mpr (by rw [toNat_ofNat_lt (by omega)]; exact hv1)
    rw [e] at this; simp at this
  obtain ⟨i, ei, hi⟩ := hW hQ
  rw [← ei]
  exact walk_acc hL hv hne i hi

/-- The walk ends at an unassigned variable; with it as the search position the queue invariant
  holds. -/
theorem walk_spec {k : Kitten} (hq : QOK k)
    (hc : k.unassigned.toNat = countU k.values (k.lits / 2)) (hu : k.unassigned ≠ 0)
    (hv : k.lits / 2 ≤ 2 ^ 31) (hacc : Acc (WhileR (walkCont k) (walkBody k)) k.qsearch) :
    (kwhile (walkCont k) (walkBody k) k.qsearch hacc).toNat < k.lits / 2 ∧
      k.values[2 * (kwhile (walkCont k) (walkBody k) k.qsearch hacc).toNat]! = 0 ∧
      QOK (k.updateSearch (kwhile (walkCont k) (walkBody k) k.qsearch hacc)) := by
  obtain ⟨Q, hL, hS, hW⟩ := hq.walkAt
  have hne := exists_unassigned hc hu
  have hQ : Q ≠ [] := fun e => by
    obtain ⟨v, hv1, _⟩ := hne
    have := (hL.mem (UInt32.ofNat v)).mpr (by rw [toNat_ofNat_lt (by omega)]; exact hv1)
    rw [e] at this; simp at this
  obtain ⟨i, ei, hi⟩ := hW hQ
  have := kwhile_inv (walkCont k) (walkBody k) (fun idx => ∃ i, Q[i]! = idx ∧ WalkAt k Q i)
    (fun idx hc ⟨i, ei, hi⟩ => by
      subst ei
      obtain ⟨_, e2, e3⟩ := walk_step hL hv hne hi hc
      exact ⟨i - 1, e2.symm, e3⟩) k.qsearch hacc ⟨i, ei, hi⟩
  generalize kwhile (walkCont k) (walkBody k) k.qsearch hacc = idx at this ⊢
  obtain ⟨⟨j, ej, hj⟩, hcf⟩ := this
  subst ej
  have hlt : Q[j]!.toNat < k.lits / 2 := (hL.mem _).mp (list_getElem!_mem hj.1)
  have h0 : k.values[2 * Q[j]!.toNat]! = 0 := by
    unfold walkCont at hcf
    rw [toNat_two_mul (by omega)] at hcf
    simpa using hcf
  refine ⟨hlt, h0, Q, hL, hS.inc, hS.lt, fun _ => ⟨list_getElem!_mem hj.1, fun x hx hst => ?_⟩⟩
  obtain ⟨m, hm, em⟩ := List.mem_iff_getElem.mp hx
  have hjm : j < m := by
    rcases Nat.lt_trichotomy j m with h1 | h1 | h1
    · exact h1
    · subst h1
      rw [getElem!_pos Q j hj.1, em] at hst
      exact absurd hst (UInt64.lt_irrefl _)
    · have := hS.inc m j hm hj.1 h1
      rw [em] at this
      rw [getElem!_pos Q j hj.1] at hst
      exact absurd (UInt64.lt_trans this hst) (UInt64.lt_irrefl _)
  have := hj.2 m hjm hm
  rw [getElem!_pos Q m hm, em] at this
  exact this

/-! ### Bounds on the decision level -/

/-- The decision level is at most the number of assumptions plus the trail length. -/
theorem KT.level_bound {k : Kitten} (hkt : KT k) :
    k.level.toNat ≤ k.assumptions.size + k.trail.size := by
  by_cases hA : k.level.toNat ≤ k.assumptions.size
  · omega
  have hnd : ((List.range (k.level.toNat - k.assumptions.size)).map
      (· + k.assumptions.size + 1)).Nodup :=
    nodup_map_range (fun i j _ _ e => by omega)
  have hsub : ∀ x ∈ (List.range (k.level.toNat - k.assumptions.size)).map (· + k.assumptions.size + 1),
      x ∈ (List.range k.trail.size).map (fun i => (k.levels[k.trail[i]!.toNat / 2]!).toNat) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hi
    obtain ⟨j, hj, ej⟩ := hkt.levels (i + k.assumptions.size + 1) (by omega) (by omega)
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, ej⟩
  have := (List.subperm_of_subset hnd hsub).length_le
  simp only [List.length_map, List.length_range] at this
  omega

/-- With an unassigned variable the trail is shorter than the number of variables. -/
theorem KW.trail_lt {k : Kitten} (h : KS k) (hkw : KW k) {v : Nat} (hv : v < k.lits / 2)
    (h0 : k.values[2 * v]! = 0) : k.trail.size + 1 ≤ k.lits / 2 := by
  have hnd : ((List.range k.trail.size).map (fun i => k.trail[i]!.toNat / 2)).Nodup :=
    nodup_map_range (fun i j hi hj e => Classical.byContradiction fun hij =>
      hkw.trail_nodup i j hi hj hij e)
  have hev : k.lits % 2 = 0 := by rw [h.lits_eq]; omega
  have hsub : ∀ x ∈ (List.range k.trail.size).map (fun i => k.trail[i]!.toNat / 2),
      x ∈ (List.range (k.lits / 2)).erase v := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hi
    obtain ⟨a1, a2⟩ := hkw.trail_lit i hi
    have hne : k.trail[i]!.toNat / 2 ≠ v := fun e => by
      have := (h.vals.var hev a2).2
      rw [e, h0] at this; exact this rfl
    exact (List.mem_erase_of_ne hne).mpr (List.mem_range.mpr (by omega))
  have := (List.subperm_of_subset hnd hsub).length_le
  simp only [List.length_map, List.length_range] at this
  rw [List.length_erase_of_mem (List.mem_range.mpr hv), List.length_range] at this
  omega

/-! ### The assumption loop -/

theorem decideAssumptions_spec (k : Kitten) (h : k.assumptions.size < 2 ^ 31) :
    ∃ L : UInt32, (k.decideAssumptions h).1 = { k with level := L } ∧
      k.level.toNat ≤ L.toNat ∧ (L = k.level ∨ L.toNat ≤ k.assumptions.size) ∧
      ((k.decideAssumptions h).2.1 = true → L.toNat < k.assumptions.size ∧
        k.values[k.assumptions[L.toNat]!.toNat]! < 0) ∧
      ((k.decideAssumptions h).2.1 = false → (k.decideAssumptions h).2.2 ≠ INVALID →
        L.toNat < k.assumptions.size ∧ (k.decideAssumptions h).2.2 = k.assumptions[L.toNat]! ∧
        k.values[(k.decideAssumptions h).2.2.toNat]! = 0) := by
  induction hn : k.assumptions.size - k.level.toNat generalizing k with
  | zero =>
    refine ⟨k.level, ?_, Nat.le_refl _, Or.inl rfl, ?_, ?_⟩ <;>
      (rw [decideAssumptions, dite_eq_right (by omega)]) <;> simp
  | succ n ih =>
    have hl : k.level.toNat < k.assumptions.size := by omega
    have ha : k.assumptions[k.level.toNat] = k.assumptions[k.level.toNat]! := by
      rw [getElem!_pos k.assumptions k.level.toNat hl]
    rw [decideAssumptions, dite_eq_left hl]
    dsimp only
    rw [ha]
    by_cases h1 : k.values[k.assumptions[k.level.toNat]!.toNat]! < 0
    · rw [ite_eq_left h1]
      exact ⟨k.level, rfl, Nat.le_refl _, Or.inl rfl, fun _ => ⟨hl, h1⟩,
        fun h' => absurd h' (by simp)⟩
    · rw [ite_eq_right h1]
      by_cases h2 : k.values[k.assumptions[k.level.toNat]!.toNat]! > 0
      · rw [ite_eq_left h2]
        have hl1 : (k.level + 1).toNat = k.level.toNat + 1 := by
          rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat]; omega
        obtain ⟨L, e, a1, a2, a3, a4⟩ := ih { k with level := k.level + 1 } h
          (by show k.assumptions.size - (k.level + 1).toNat = n; omega)
        refine ⟨L, e, ?_, ?_, a3, a4⟩
        · have : (k.level + 1).toNat ≤ L.toNat := a1
          omega
        · right
          rcases a2 with a2 | a2
          · rw [a2]; show (k.level + 1).toNat ≤ _; omega
          · exact a2
      · rw [ite_eq_right h2]
        refine ⟨k.level, rfl, Nat.le_refl _, Or.inl rfl, fun h' => absurd h' (by simp),
          fun _ _ => ⟨hl, rfl, ?_⟩⟩
        have := (Int8.not_lt.mp h1); have := (Int8.not_lt.mp h2)
        exact Int8.le_antisymm (by assumption) (by assumption)

/-! ### Frames keep the queue invariant and the counter -/

theorem QFrame.qok {k k' : Kitten} (hf : QFrame k k') (hq : QOK k) : QOK k' :=
  hq.values hf.lits hf.qfirst hf.qlast hf.lnext hf.lprev hf.lstamp hf.qstamp hf.qsearch hf.mono

/-! ### Raising the level and flushing the trail -/

theorem KT.setLevel {k : Kitten} (h : KT k) (hp : k.propagated.toNat = k.trail.size) {L : UInt32}
    (hL : k.level ≤ L) (hlev : L = k.level ∨ L.toNat ≤ k.assumptions.size) :
    KT { k with level := L } :=
  { h.toKW with
    trail_true := h.trail_true
    level_le := fun i hi => UInt32.le_trans (h.level_le i hi) hL
    sorted := h.sorted
    pending := fun i hi hi' => absurd hi' (by dsimp only at hi ⊢; omega)
    root := h.root
    reason := h.reason
    decision := h.decision
    levels := fun l h1 h2 => by
      rcases hlev with e | e
      · rw [e] at h2; exact h.levels l h1 h2
      · dsimp only at h1 h2; omega }

theorem KS.setLevel {k : Kitten} (h : KS k) (L : UInt32) : KS { k with level := L } := { h with }

theorem KS.flushTrail {k : Kitten} (h : KS k) : KS k.flushTrail := by
  unfold Kitten.flushTrail
  exact { h with
    propagated := by show (0 : UInt32).toNat ≤ 0; exact Nat.le_refl _
    trail_lt := fun i hi => absurd hi (by show ¬ i < 0; omega)
    trail_bound := by
      show 2 * 0 + zeros k.values ≤ k.size
      have := h.trail_bound; omega }

theorem KT.flushTrail {k : Kitten} (h : KS k) (hkt : KT k) (h0 : k.level = 0) : KT k.flushTrail := by
  unfold Kitten.flushTrail
  refine ⟨⟨fun i hi => absurd hi (by show ¬ i < 0; omega),
    fun i _ hi => absurd hi (by show ¬ i < 0; omega), fun v hv hval => ?_, hkt.counter, hkt.qok,
    hkt.ant⟩, fun i hi => absurd hi (by show ¬ i < 0; omega),
    fun i hi => absurd hi (by show ¬ i < 0; omega), fun i j _ hj => absurd hj (by show ¬ j < 0; omega),
    fun i _ hi => absurd hi (by show ¬ i < 0; omega), hkt.root,
    fun i hi => absurd hi (by show ¬ i < 0; omega), fun i hi => absurd hi (by show ¬ i < 0; omega),
    fun l h1 h2 => absurd h2 (by show ¬ l ≤ k.level.toNat; rw [h0]; simp only [UInt32.toNat_zero]; omega)⟩
  right
  have := hkt.rootOK h0 hv hval
  refine ⟨?_, this⟩
  rcases (hkt.lit_assigned h (l := 2 * v) hval).2 with ⟨i, hi, e⟩ | e
  · have := hkt.level_le i hi
    rw [h0] at this
    rw [show 2 * v / 2 = v by omega] at e
    rw [← e]; exact UInt32.le_zero_iff.mp this
  · rw [show 2 * v / 2 = v by omega] at e; exact e

end Kitten
end LeanKissat
