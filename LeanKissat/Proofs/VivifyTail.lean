import LeanKissat.Proofs.VivifyPre

/-!
# The end of `vivify_clause`

After the outcome of a candidate, the analyzed literals are reset, a conflict on the last level is
backtracked and the watch invariant of the candidate is reestablished (by backtracking). The state
is then again a round state `VC`.
-/

namespace LeanKissat
namespace Solver
open Arena

/-- The state between two candidates of a vivification round. -/
structure VC (Φ : (Nat → Bool) → Prop) (s0 t : Solver) : Prop where
  vb : VB Φ s0 t
  prop : t.propagate = t.trailL.length
  clean : ∀ v b, AnaBit b → t.abit v b = false
  clauseEmpty : t.clause.size = 0
  marks : MarksClean t

/-- The outcome of a candidate before the final resets: stopped, refuted at the root, or the
  vivification invariant with the analyzed literals recorded and a conflict possibly pending on the
  level after the assumptions. -/
def OOut (Φ : (Nat → Bool) → Prop) (s0 : Solver) (levelAfter : UInt32) (u : Solver)
    (R : Solver × Bool × Option CRef) : Prop :=
  (R.2.2.isSome → levelAfter ≠ 0) ∧
  (R.1.notPorted = true ∨
  (R.1.inconsistent = true ∧ (¬ ∃ β, Φ β) ∧ R.1.level = 0) ∨
  (VB Φ s0 R.1 ∧ ANA R.1 ∧ (∀ v b, AnaBit b → b ≠ ABits.analyzed → R.1.abit v b = false) ∧ MarksClean R.1 ∧
    R.1.notPorted = false ∧ R.1.refsL = u.refsL ∧
    (R.1.propagate = R.1.trailL.length ∨ (R.2.2.isSome = true ∧ R.1.level = levelAfter))))

/-- The result of a candidate: stopped, refuted at the root, or a round state. -/
def CRes (Φ : (Nat → Bool) → Prop) (s0 u f : Solver) : Prop :=
  f.notPorted = true ∨ (f.inconsistent = true ∧ (¬ ∃ β, Φ β) ∧ f.level = 0) ∨
  (VC Φ s0 f ∧ f.notPorted = false ∧ f.refsL = u.refsL)

theorem u32_min_le (a b : UInt32) : (min a b).toNat ≤ a.toNat := by
  rcases Nat.le_total a.toNat b.toNat with h | h
  · have : min a b = a := by
      simp only [min]; split
      · rfl
      · rename_i h'; exact absurd (UInt32.le_iff_toNat_le.mpr h) h'
    rw [this]; exact Nat.le_refl _
  · have : min a b = b ∨ min a b = a := by simp only [min]; split <;> simp
    rcases this with e | e <;> rw [e] <;> omega

theorem level'_le {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) {l : Lit} (hv : s.value l ≠ 0) :
    (s.level' l).toNat ≤ s.level.toNat := by
  have hc := hs.core
  have e : (s.level' l).toNat = s.lvl l := rfl
  rw [e]
  rcases hc.domain l.toNat with h | h | h
  · exact absurd h hv
  · exact hs.levelOK.trueLe l h
  · have := hs.levelOK.trueLe _ (not_true_of_false hc h); rw [hc.lvlVar] at this; exact this

/-- `reestablish_watch_invariant_for_candidate` keeps the state, stops, or backtracks. -/
theorem reestablish_cases {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) (c : Ref) :
    s.reestablishWatchInvariant c = s ∨ (s.reestablishWatchInvariant c).notPorted = true ∨
    ∃ L : UInt32, L.toNat < s.level.toNat ∧ s.reestablishWatchInvariant c = s.backtrackWithoutUpdatingPhases L := by
  unfold reestablishWatchInvariant
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  dsimp only
  generalize hf : s.arena.lit c 0 = first
  generalize hs2 : s.arena.lit c 1 = second
  split
  · exact Or.inl rfl
  -- the new level is the level of an assigned watch
  have hfl : s.value first ≠ 0 → (s.level' first).toNat ≤ s.level.toNat := level'_le hs
  have hsl : s.value second ≠ 0 → (s.level' second).toNat ≤ s.level.toNat := level'_le hs
  generalize hN : (if vNeg (s.value first) && s.value second == 0 then some (if s.value first != 0 then s.level' first else 0)
      else if vNeg (s.value first) && vPos (s.value second) then
        (if (if s.value first != 0 then s.level' first else 0) ≥ (if s.value second != 0 then s.level' second else 0) then none
          else some (if s.value first != 0 then s.level' first else 0))
      else if vNeg (s.value second) && s.value first == 0 then some (if s.value second != 0 then s.level' second else 0)
      else if vNeg (s.value second) && vPos (s.value first) then
        (if (if s.value second != 0 then s.level' second else 0) ≥ (if s.value first != 0 then s.level' first else 0) then none
          else some (if s.value second != 0 then s.level' second else 0))
      else some (min (if s.value first != 0 then s.level' first else 0) (if s.value second != 0 then s.level' second else 0))) = nl
  have k1 : (if s.value first != 0 then s.level' first else 0).toNat ≤ s.level.toNat := by
    split
    · exact hfl (by simpa using (by assumption : (s.value first != 0) = true))
    · simp
  have k2 : (if s.value second != 0 then s.level' second else 0).toNat ≤ s.level.toNat := by
    split
    · exact hsl (by simpa using (by assumption : (s.value second != 0) = true))
    · simp
  generalize (if s.value first != 0 then s.level' first else 0) = fl at hN k1
  generalize (if s.value second != 0 then s.level' second else 0) = sl at hN k2
  have hle : ∀ n, nl = some n → n.toNat ≤ s.level.toNat := by
    intro n hn
    rw [← hN] at hn
    repeat' split at hn
    all_goals (try simp only [Option.some.injEq] at hn)
    all_goals (try simp at hn)
    all_goals (try (subst hn; assumption))
    all_goals (subst hn; exact Nat.le_trans (u32_min_le _ _) k1)
  cases nl with
  | none => exact Or.inl rfl
  | some n =>
    dsimp only
    split
    · exact Or.inr (Or.inl rfl)
    · rename_i hn0
      have h1 := hle n rfl
      have h2 : n.toNat ≠ 0 := fun e => hn0 (by simpa using (UInt32.toNat_inj.mp (by simpa using e)))
      refine Or.inr (Or.inr ⟨n - 1, ?_, rfl⟩)
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]
      simp; omega

theorem backtrack_np_refs (t : Solver) (L : UInt32) :
    (t.backtrackWithoutUpdatingPhases L).notPorted = t.notPorted ∧
    (t.backtrackWithoutUpdatingPhases L).clause = t.clause ∧
    (t.backtrackWithoutUpdatingPhases L).inconsistent = t.inconsistent := by
  have := backtrack_anaSide t L
  simp only [anaSide, Prod.mk.injEq] at this
  exact ⟨this.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, this.1, this.2.2.2.2.2.2.2.2.1⟩

theorem reestablish_np (s : Solver) (c : Ref) :
    (s.reestablishWatchInvariant c).notPorted = s.notPorted ∨ (s.reestablishWatchInvariant c).notPorted = true := by
  unfold reestablishWatchInvariant
  dsimp only
  repeat' split
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | (left; exact (backtrack_np_refs s _).1)

theorem VC.stats {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : VC Φ s0 t) (x : Counters) :
    VC Φ s0 { t with stats := x } :=
  ⟨h.vb.of_sfr (by sf_rfl), h.prop, h.clean, h.clauseEmpty, h.marks⟩

/-- Backtracking a round state below the current level. -/
theorem VB.backtrack_lt {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : VB Φ s0 t) {L : UInt32}
    (hL : L.toNat < t.level.toNat) :
    VB Φ s0 (t.backtrackWithoutUpdatingPhases L) ∧ BR t (t.backtrackWithoutUpdatingPhases L) L :=
  h.backtrack (Nat.le_of_lt hL) (fun e => by rw [e] at hL; omega)


theorem reset_np (s : Solver) (h : ANA s) :
    s.resetVivifyAnalyzed.notPorted = s.notPorted ∧ s.resetVivifyAnalyzed.clause.size = 0 ∧
    s.resetVivifyAnalyzed.inconsistent = s.inconsistent ∧ s.resetVivifyAnalyzed.level = s.level := by
  obtain ⟨_, ⟨a, ea⟩, _, _⟩ := reset_spec s h
  rw [ea]; exact ⟨rfl, by simp [U32Vec.clear, U32Vec.size_shrink], rfl, rfl⟩

theorem reset_np' (s : Solver) :
    s.resetVivifyAnalyzed.notPorted = s.notPorted ∧ s.resetVivifyAnalyzed.inconsistent = s.inconsistent ∧
    s.resetVivifyAnalyzed.level = s.level := by
  obtain ⟨_, ⟨a, ea⟩, _, _⟩ := resetFold_spec s.analyzed (List.range s.analyzed.size) s
  unfold resetVivifyAnalyzed; dsimp only
  generalize (List.range s.analyzed.size).foldl (fun s_1 i => s_1.setABit (IDX (s.analyzed.get! i)) ABits.analyzed false) s = f at ea ⊢
  subst ea; exact ⟨rfl, rfl, rfl⟩

/-- The end of `vivify_clause`. -/
theorem vivifyTail_spec {Φ : (Nat → Bool) → Prop} {s0 u : Solver} {levelAfter : UInt32} {cand : Ref}
    {R : Solver × Bool × Option CRef} (h : OOut Φ s0 levelAfter u R) :
    CRes Φ s0 u (let x := R.1.resetVivifyAnalyzed
      let y := if R.2.2.isSome && x.level == levelAfter then x.backtrackWithoutUpdatingPhases (x.level - 1) else x
      let z := y.reestablishWatchInvariant cand
      if R.2.1 then INC! z vivified else z) := by
  obtain ⟨w, res, conf⟩ := R
  obtain ⟨hla, h⟩ := h
  dsimp only at hla h ⊢
  -- the final statistics keep everything
  have hfin : ∀ z : Solver, CRes Φ s0 u z → CRes Φ s0 u (if res = true then INC! z vivified else z) := by
    intro z hz
    split
    · rcases hz with hz | ⟨a, b, c⟩ | ⟨a, b, c⟩
      · exact Or.inl hz
      · exact Or.inr (Or.inl ⟨a, b, c⟩)
      · exact Or.inr (Or.inr ⟨a.stats _, b, c⟩)
    · exact hz
  apply hfin
  rcases h with hnp | ⟨hi, hu, hl0⟩ | ⟨hV, hA, hoth, hmk, hnp, hrefs, hprop⟩
  · -- stopped
    obtain ⟨r1, -, -⟩ := reset_np' w
    generalize w.resetVivifyAnalyzed = x at r1
    have hy : (if conf.isSome && x.level == levelAfter then x.backtrackWithoutUpdatingPhases (x.level - 1) else x).notPorted = true := by
      split
      · rw [(backtrack_np_refs x _).1, r1, hnp]
      · rw [r1, hnp]
    generalize (if conf.isSome && x.level == levelAfter then x.backtrackWithoutUpdatingPhases (x.level - 1) else x) = y at hy
    rcases reestablish_np y cand with e | e
    · exact Or.inl (by rw [e, hy])
    · exact Or.inl e
  · -- refuted at the root
    obtain ⟨r1, r2, r3⟩ := reset_np' w
    generalize w.resetVivifyAnalyzed = x at r1 r2 r3
    have hy : (if conf.isSome && x.level == levelAfter then x.backtrackWithoutUpdatingPhases (x.level - 1) else x) = x := by
      rw [ite_eq_right]
      intro hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact hla hc.1 (by rw [← hc.2, r3, hl0])
    rw [hy]
    have : x.reestablishWatchInvariant cand = x := by
      unfold reestablishWatchInvariant; rw [ite_eq_left (by rw [r3, hl0]; rfl)]
    rw [this]
    exact Or.inr (Or.inl ⟨by rw [r2, hi], hu, by rw [r3, hl0]⟩)
  · -- the round state
    obtain ⟨x1, ⟨a, ea⟩, x3, x4⟩ := reset_spec w hA
    have hVx : VB Φ s0 w.resetVivifyAnalyzed := hV.of_af x1 (by rw [ea]) (by rw [ea])
    have hclx : ∀ v b, AnaBit b → w.resetVivifyAnalyzed.abit v b = false := by
      intro v b hb
      by_cases e : b = ABits.analyzed
      · subst e; exact x3 v
      · rw [x4 v b hb e]; exact hoth v b hb e
    have hcx : w.resetVivifyAnalyzed.clause.size = 0 := by rw [ea]; simp [U32Vec.clear, U32Vec.size_shrink]
    have hmx : MarksClean w.resetVivifyAnalyzed := by rw [ea]; exact hmk
    have hnx : w.resetVivifyAnalyzed.notPorted = false := by rw [ea]; exact hnp
    have hrx : w.resetVivifyAnalyzed.refsL = u.refsL := by rw [x1.refsL]; exact hrefs
    have hpx : w.resetVivifyAnalyzed.propagate = w.resetVivifyAnalyzed.trailL.length ∨
        (conf.isSome = true ∧ w.resetVivifyAnalyzed.level = levelAfter) := by
      rw [x1.propagate, x1.trailL, x1.level]; exact hprop
    generalize w.resetVivifyAnalyzed = x at hVx hclx hcx hmx hnx hrx hpx
    -- the conflict backtracking
    have hY : VC Φ s0 (if conf.isSome && x.level == levelAfter then x.backtrackWithoutUpdatingPhases (x.level - 1) else x) ∧
        (if conf.isSome && x.level == levelAfter then x.backtrackWithoutUpdatingPhases (x.level - 1) else x).notPorted = false ∧
        (if conf.isSome && x.level == levelAfter then x.backtrackWithoutUpdatingPhases (x.level - 1) else x).refsL = u.refsL := by
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have h0 : x.level.toNat ≠ 0 := fun e => hla hc.1 (by rw [← hc.2]; exact UInt32.toNat_inj.mp (by simpa using e))
        have hlt : (x.level - 1).toNat < x.level.toNat := by
          rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]; simp; omega
        obtain ⟨hV', hB⟩ := hVx.backtrack_lt hlt
        obtain ⟨n1, n2, _⟩ := backtrack_np_refs x (x.level - 1)
        refine ⟨⟨hV', hB.prop, fun v b hb => by unfold abit abits; rw [hB.bits]; exact hclx v b hb,
          by rw [n2]; exact hcx, hmx.congr hB.marks (backtrack_vars _ _)⟩, by rw [n1]; exact hnx, ?_⟩
        unfold refsL; rw [hB.arena]; exact hrx
      · rename_i hc
        have hp : x.propagate = x.trailL.length := by
          rcases hpx with e | e
          · exact e
          · exact absurd (by simp [e.1, e.2]) hc
        exact ⟨⟨hVx, hp, hclx, hcx, hmx⟩, hnx, hrx⟩
    generalize (if conf.isSome && x.level == levelAfter then x.backtrackWithoutUpdatingPhases (x.level - 1) else x) = y at hY
    obtain ⟨hVC, hny, hry⟩ := hY
    rcases reestablish_cases hVC.vb.inv cand with e | e | ⟨L, hL, e⟩
    · rw [e]; exact Or.inr (Or.inr ⟨hVC, hny, hry⟩)
    · exact Or.inl e
    · rw [e]
      obtain ⟨hV', hB⟩ := hVC.vb.backtrack_lt hL
      obtain ⟨n1, n2, _⟩ := backtrack_np_refs y L
      refine Or.inr (Or.inr ⟨⟨hV', hB.prop, fun v b hb => by unfold abit abits; rw [hB.bits]; exact hVC.clean v b hb,
        by rw [n2]; exact hVC.clauseEmpty, hVC.marks.congr hB.marks (backtrack_vars _ _)⟩, by rw [n1]; exact hny, ?_⟩)
      unfold refsL; rw [hB.arena]; exact hry

end Solver
end LeanKissat
