import LeanKissat.Proofs.ElimFwdSubsumed
import LeanKissat.Proofs.RadixNodup
import LeanKissat.Proofs.ElimG

/-!
# Forward subsumption of all candidates (`forward_subsume_all_clauses`)

The candidate loop keeps the invariant of dense mode; the candidates not processed yet stay live,
irredundant and unconnected (only processed candidates are connected, and the candidates are
distinct).
-/

namespace LeanKissat
namespace Solver

section All
variable {Φ : (Nat → Bool) → Prop}

/-! ### `connect_subsuming` -/

theorem DI.connectLit {S : Solver → Prop} {P : Nat} {t : Solver} (h : DI Φ S P false t) {c : Ref}
    (hc : t.LiveRef c) (hcr : t.arena.redundant c = false) {l : Lit} (hl : l ∈ t.clauseL c) :
    DI Φ S P false (t.connectLiteral l c) ∧
    ∀ l' w, w ∈ ((t.connectLiteral l c).watchesOf l').data.toList → w ∈ (t.watchesOf l').data.toList ∨
      (w = largeWatch c ∧ l' = l) := by
  have hv := validLit_lt ((h.live c hc).2.2 l hl)
  have hlt : l.toNat < t.watches.size := by have := h.watchesSize; omega
  have hmem : ∀ l' w, w ∈ ((t.connectLiteral l c).watchesOf l').data.toList → w ∈ (t.watchesOf l').data.toList ∨
      (w = largeWatch c ∧ l' = l) := by
    intro l' w hw
    unfold connectLiteral at hw
    rw [modifyWatches_watchesOf t l _ hlt l'] at hw
    split at hw
    · rename_i e; subst e
      simp only [WVec.push, Array.toList_push, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | hw
      · exact Or.inl hw
      · exact Or.inr ⟨hw, rfl⟩
    · exact Or.inl hw
  refine ⟨?_, hmem⟩
  have hsh : t.connectLiteral l c = { t with watches := t.watches.modify l.toNat (·.push (largeWatch c)) } := rfl
  rw [hsh]
  refine h.setWatches _ (map_binOnly_modify _ _ _ (fun v _ _ => binOnly_push_large v (largeWatch_not_binary c)))
    (fun l' hl' w hw hb => ?_) (fun l' hl' => ?_) (fun e => by simp at e)
  · rcases hmem l' w hw with h1 | ⟨rfl, rfl⟩
    · exact h.occ l' hl' w h1 hb
    · have hc31 : c.toNat < 2 ^ 31 := by
        have := h.lay.mem_bounds hc.1; have := h.lay.bound; have := Arena.wardsOfClause_pos (t.arena.ext c); omega
      rw [watchRef_largeWatch c hc31]
      exact ⟨hc.1, hcr, fun _ => hl⟩
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    rcases hmem l' w hw with h1 | ⟨-, rfl⟩
    · rw [h.hiw l' hl'] at h1; simp at h1
    · omega

theorem connectSubScan_spec (t : Solver) (c : Ref) : ∀ (i : Nat) (minLit : Lit) (minOccs : Nat),
    (minLit = INVALID_LIT ∧ minOccs = MAX_SIZE_T ∨ minLit ∈ t.clauseL c) →
    ∀ m o, t.connectSubScan c i minLit minOccs = some (m, o) → (m = INVALID_LIT ∧ o = MAX_SIZE_T ∨ m ∈ t.clauseL c) := by
  intro i minLit minOccs
  fun_induction t.connectSubScan c i minLit minOccs
  all_goals intro hI m o he
  all_goals first | (rename_i ih; exact ih hI m o he) | skip
  case case2 => simp at he
  case case4 i minLit minOccs hi lit f hf1 hf2 occs hm ih =>
    exact ih (Or.inr (lit_mem_clauseL' hi)) m o he
  case case5 i minLit minOccs hi =>
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he; exact hI

theorem connectSubsuming_spec {S : Solver → Prop} {P : Nat} {t : Solver} (h : DI Φ S P false t) {c : Ref}
    (hc : t.LiveRef c) (hcr : t.arena.redundant c = false) {occlim : Nat} (hocc : occlim < MAX_SIZE_T) :
    DI Φ S P false (t.connectSubsuming occlim c) ∧
    t.connectSubsuming occlim c = { t with watches := (t.connectSubsuming occlim c).watches } ∧
    ∀ l' w, w ∈ ((t.connectSubsuming occlim c).watchesOf l').data.toList → w ∈ (t.watchesOf l').data.toList ∨
      w = largeWatch c := by
  unfold connectSubsuming
  have hS := connectSubScan_spec t c 0 INVALID_LIT MAX_SIZE_T (Or.inl ⟨rfl, rfl⟩)
  generalize t.connectSubScan c 0 INVALID_LIT MAX_SIZE_T = r at hS ⊢
  cases r with
  | none => exact ⟨h, rfl, fun _ _ hw => Or.inl hw⟩
  | some q =>
    obtain ⟨m, o⟩ := q
    dsimp only
    split
    · exact ⟨h, rfl, fun _ _ hw => Or.inl hw⟩
    · rename_i hle
      rcases hS m o rfl with ⟨-, rfl⟩ | hm
      · exact absurd hocc (by omega)
      · obtain ⟨D1, hmem⟩ := h.connectLit hc hcr hm
        exact ⟨D1, rfl, fun l' w hw => (hmem l' w hw).imp id (fun h' => h'.1)⟩

/-! ### The candidate loop -/

/-- The invariant of the candidate loop at position `p`. -/
structure FCI (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat) (s0 : Solver) (cands : Array Ref) (p : Nat)
    (t : Solver) : Prop where
  unsat : t.inconsistent = true → ¬ ∃ β, Φ β
  di : t.inconsistent = false → DI Φ S P false t
  key : t.inconsistent = false → FKey t = FKey s0
  conn : t.inconsistent = false → ∀ r, Watched t r → r ∈ cands.toList.take p
  fut : t.inconsistent = false → ∀ k (hk : k < cands.size), p ≤ k →
    t.LiveRef cands[k] ∧ t.arena.redundant cands[k] = false

theorem cands_notin {cands : Array Ref} (hnd : cands.toList.Nodup) {p k : Nat} (hk : k < cands.size) (hpk : p ≤ k) :
    cands[k] ∉ cands.toList.take p := by
  intro hm
  obtain ⟨j, hj, e⟩ := List.mem_take_iff_getElem.mp hm
  have hj' : j < cands.toList.length := by omega
  have hk' : k < cands.toList.length := by simpa using hk
  have : cands.toList[j] = cands.toList[k] := by rw [e]; simp
  have := (List.Nodup.getElem_inj hnd).mp this
  omega

theorem cands_in {cands : Array Ref} {p : Nat} (hp : p < cands.size) : cands[p] ∈ cands.toList.take (p + 1) := by
  apply List.mem_take_iff_getElem.mpr
  exact ⟨p, by simp; omega, by simp⟩

/-- The facts of a step of the candidate loop. -/
theorem fcl_step {S : Solver → Prop} {P : Nat} {s0 : Solver} {cands : Array Ref}
    (hnd : cands.toList.Nodup) (hm0 : ∀ j, s0.marks.get! j = 0) {p : Nat} (nb : Array Lit) {t : Solver}
    (hcons : t.inconsistent = false) (hI : FCI Φ S P s0 cands p t) (hp : p < cands.size) :
    DI Φ S P false t ∧ t.LiveRef cands[p] ∧ t.arena.redundant cands[p] = false ∧
      ¬ Watched t cands[p] ∧ (∀ j, t.marks.get! j = 0) ∧
      FSOut Φ S P t cands[p] (t.forwardSubsumedClauseG cands[p] nb) := by
  have D := hI.di hcons
  obtain ⟨hc, hcr⟩ := hI.fut hcons p hp (Nat.le_refl _)
  have hcw : ¬ Watched t cands[p] := fun hw => cands_notin hnd hp (Nat.le_refl _) (hI.conn hcons _ hw)
  have hm : ∀ j, t.marks.get! j = 0 := by
    have := hI.key hcons; simp only [FKey, Prod.mk.injEq] at this; rw [this.2.2.2.2.1]; exact hm0
  exact ⟨D, hc, hcr, hcw, hm, forwardSubsumedClause_spec D hc hcr hcw hm nb⟩

/-- The invariant after a consistent step of the candidate loop. -/
theorem fcl_next {S : Solver → Prop} {P : Nat} {s0 : Solver} {cands : Array Ref}
    (hnd : cands.toList.Nodup) (hm0 : ∀ j, s0.marks.get! j = 0) {occlim : Nat}
    (hocc : occlim < MAX_SIZE_T) {p : Nat} {nb : Array Lit} {t : Solver} (hcons : t.inconsistent = false)
    (hI : FCI Φ S P s0 cands p t) (hp : p < cands.size) {c : Ref} (hc : c = cands[p]) {b1 b2 : Bool} {nb' : Array Lit}
    {t' : Solver} (he : t.forwardSubsumedClauseG c nb = (b1, b2, nb', t')) (hinc : ¬ t'.inconsistent = true) :
    (if (!t'.arena.garbage c) = true then t'.connectSubsuming occlim c else t').inconsistent = false ∧
      FCI Φ S P s0 cands (p + 1) (if (!t'.arena.garbage c) = true then t'.connectSubsuming occlim c else t') := by
  obtain ⟨D, hcL, hcr, hcw, hm, FS⟩ := fcl_step hnd hm0 nb hcons hI hp
  rw [← hc] at FS hcL hcr hcw
  rw [he] at FS
  have FSd : t'.inconsistent = false → DI Φ S P false t' ∧ CFr c t t' := fun e => ⟨FS.di e, FS.fr e⟩
  clear FS
  have hinc' : t'.inconsistent = false := by simpa using hinc
  obtain ⟨D', F'⟩ := FSd hinc'
  -- the connection of `c`
  have hT : ∀ u, u = (if (!t'.arena.garbage c) = true then t'.connectSubsuming occlim c else t') →
      DI Φ S P false u ∧ u = { t' with watches := u.watches } ∧ ∀ r, Watched u r → Watched t' r ∨ r = c := by
    intro u hu
    subst hu
    split
    · rename_i hg
      have hcl : t'.LiveRef c := ⟨by rw [F'.refs]; exact hcL.1, by simpa using hg⟩
      obtain ⟨D1, e1, hmem⟩ := connectSubsuming_spec D' hcl (by rw [F'.credu]; exact hcr) hocc
      refine ⟨D1, e1, fun r ⟨l, w, hw, hb, e⟩ => ?_⟩
      rcases hmem l w hw with h1 | h1
      · exact Or.inl ⟨l, w, h1, hb, e⟩
      · right
        have hc31 : c.toNat < 2 ^ 31 := by
          have := D'.lay.mem_bounds hcl.1; have := D'.lay.bound
          have := Arena.wardsOfClause_pos (t'.arena.ext c); omega
        rw [← e, h1, watchRef_largeWatch c hc31]
    · exact ⟨D', rfl, fun r hr => Or.inl hr⟩
  generalize hu : (if (!t'.arena.garbage c) = true then t'.connectSubsuming occlim c else t') = t''
  obtain ⟨D'', e'', hw''⟩ := hT t'' hu.symm
  have hinc'' : t''.inconsistent = false := by rw [e'']; exact hinc'
  refine ⟨hinc'', ?_⟩
  have hk' := hI.key hcons
  refine ⟨fun e => by rw [hinc''] at e; simp at e, fun _ => D'', fun _ => ?_, fun _ r hr => ?_, fun _ k hk hpk => ?_⟩
  · rw [e'']; show FKey t' = _; rw [F'.key, hk']
  · rcases hw'' r hr with h1 | h1
    · exact List.take_subset_take_left _ (by omega) (hI.conn hcons r (F'.watched r h1))
    · rw [h1, hc]; exact cands_in hp
  · have hne : cands[k] ≠ c := by
      rw [hc]; intro e
      have hk' : k < cands.toList.length := by simpa using hk
      have hp' : p < cands.toList.length := by simpa using hp
      have e' : cands.toList[k] = cands.toList[p] := by simpa using e
      have := (List.Nodup.getElem_inj hnd).mp e'
      omega
    obtain ⟨k1, k2⟩ := hI.fut hcons k hk (by omega)
    have hkw : ¬ Watched t cands[k] := fun hw => cands_notin hnd hk (by omega) (hI.conn hcons _ hw)
    obtain ⟨g1, -, g3⟩ := F'.keep cands[k] hne k1 hkw
    rw [e'']
    exact ⟨g1, by rw [← k2]; exact g3⟩

theorem fwdCandLoop_spec {S : Solver → Prop} {P : Nat} {s0 : Solver} {cands : Array Ref}
    (hnd : cands.toList.Nodup) (hm0 : ∀ j, s0.marks.get! j = 0) (limit : UInt64) {occlim : Nat}
    (hocc : occlim < MAX_SIZE_T) :
    ∀ (p : Nat) (nb : Array Lit) (t : Solver), t.inconsistent = false → FCI Φ S P s0 cands p t →
      FCI Φ S P s0 cands (fwdCandLoopG cands limit occlim p nb t).1 (fwdCandLoopG cands limit occlim p nb t).2.2 := by
  intro p nb t
  fun_induction fwdCandLoopG cands limit occlim p nb t
  all_goals intro hcons hI
  all_goals first | exact hI | skip
  case case3 p nb t hp hl ht c b1 b2 nb' t' he hinc =>
    obtain ⟨-, -, -, -, -, FS⟩ := fcl_step hnd hm0 nb hcons hI hp
    have hc : c = cands[p] := getElem!_pos cands p hp
    rw [← hc, he] at FS
    exact ⟨FS.unsat, fun e => by simp only at e; rw [hinc] at e; simp at e,
      fun e => by simp only at e; rw [hinc] at e; simp at e, fun e => by simp only at e; rw [hinc] at e; simp at e,
      fun e => by simp only at e; rw [hinc] at e; simp at e⟩
  case case4 p nb t hp hl ht c b1 b2 nb' t' he hinc t'' ih =>
    have hc : c = cands[p] := getElem!_pos cands p hp
    obtain ⟨h1, h2⟩ := fcl_next hnd hm0 hocc hcons hI hp hc he hinc
    have ht'' : t'' = (if (!t'.arena.garbage c) = true then t'.connectSubsuming occlim c else t') := dite_eq_ite
    rw [← ht''] at h1 h2
    exact ih h1 h2

end All

end Solver
end LeanKissat
