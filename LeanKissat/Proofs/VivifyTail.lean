import LeanKissat.Proofs.VivifyPre

/-!
# The end of `vivify_clause`

After the outcome of a candidate, the analyzed literals are reset, a conflict on the last level is
backtracked and the watch invariant of the candidate is reestablished (by backtracking). The state
is then again a round state `VC`, and the other live clauses keep the one-watch property (`CRes`).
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
  anaEmpty : t.analyzed.size = 0

theorem BR.rootTrue {t u : Solver} {L : UInt32} (h : BR t u L) {x : Lit} (hx : u.RootTrue x) : t.RootTrue x :=
  ⟨h.trueTo x hx.1, by unfold lvl at *; rw [← h.aLevel]; exact hx.2⟩

/-- The frame of an outcome `w` of the candidate from `u`: the candidate stays a clause, the other
  live clauses stay live, and a live candidate has no literal true at the root. -/
def OFrame (cand : Ref) (u w : Solver) : Prop :=
  cand ∈ w.refsL ∧ (∀ r, u.LiveRef r → r ≠ cand → w.LiveRef r) ∧
  (w.LiveRef cand → ∀ x ∈ w.clauseL cand, ¬ w.RootTrue x)

/-- The frame of a candidate marked as garbage. -/
theorem OFrame.garbage {cand : Ref} {u w : Solver} (hc : cand ∈ w.refsL)
    (h1 : ∀ r, u.LiveRef r → r ≠ cand → w.LiveRef r) (h2 : ¬ w.LiveRef cand) : OFrame cand u w :=
  ⟨hc, h1, fun h => absurd h h2⟩

/-- The frame of a candidate that stays live. -/
theorem OFrame.of_live {cand : Ref} {u w : Solver} (hc : cand ∈ w.refsL)
    (h1 : ∀ r, u.LiveRef r → r ≠ cand → w.LiveRef r) (hsub : ∀ x ∈ w.clauseL cand, x ∈ u.clauseL cand)
    (hrt : ∀ x, w.RootTrue x → u.RootTrue x) (hnrt : ∀ x ∈ u.clauseL cand, ¬ u.RootTrue x) :
    OFrame cand u w :=
  ⟨hc, h1, fun _ x hx hr => hnrt x (hsub x hx) (hrt x hr)⟩

/-- The frame of a state with the arena of the frame and the root assignments of `w`. -/
theorem OFrame.congr {cand : Ref} {u w w' : Solver} (h : OFrame cand u w) (ha : w'.arena = w.arena)
    (hrt : ∀ x, w'.RootTrue x → w.RootTrue x) : OFrame cand u w' := by
  refine ⟨by unfold refsL at *; rw [ha]; exact h.1, fun r hr hne => (liveRef_congr ha r).mpr (h.2.1 r hr hne),
    fun hl x hx hr => h.2.2 ((liveRef_congr ha cand).mp hl) x ?_ (hrt x hr)⟩
  unfold clauseL at *; rw [← ha]; exact hx

/-- The level bound of the one-watch property of a state: all watches, or with a conflict
  pending (`pend`) the watches below the current level. -/
def owBound (t : Solver) (pend : Bool) : Nat := if pend then t.level.toNat else t.level.toNat + 1

theorem OWB.congr' {t u : Solver} {r : Ref} {B : Nat} (eT : u.IsTrue = t.IsTrue) (eF : u.IsFalse = t.IsFalse)
    (eL : u.lvl = t.lvl) (hc : u.clauseL r = t.clauseL r) (h : t.OWB r B) : u.OWB r B := by
  unfold OWB; rw [eT, eF, eL, hc]; exact h

/-- The one-watch property for all watches at the bound without a pending conflict. -/
theorem OWB.of_bound {t : Solver} {r : Ref} (hc : t.Core) (hL : t.LevelOK) (h : t.OWB r (t.owBound false)) :
    t.OW r := OW.of_top hc hL h

/-- The outcome of a candidate before the final resets: refuted at the root, or the vivification
  invariant with the analyzed literals recorded and a conflict possibly pending on the level after
  the assumptions. A live clause other than the candidate keeps the one-watch property, from the
  bound of `u` (with a conflict pending if `cin`) to the bound of the outcome. -/
def OOut (Φ : (Nat → Bool) → Prop) (s0 : Solver) (cand : Ref) (levelAfter : UInt32) (cin : Bool) (u : Solver)
    (R : Solver × Bool × Option CRef) : Prop :=
  (R.2.2.isSome → levelAfter ≠ 0) ∧
  ((R.1.inconsistent = true ∧ (¬ ∃ β, Φ β) ∧ R.1.level = 0 ∧ R.1.outOfResources = false) ∨
  (VB Φ s0 R.1 ∧ ANA R.1 ∧ (∀ v b, AnaBit b → b ≠ ABits.analyzed → R.1.abit v b = false) ∧ MarksClean R.1 ∧
    R.1.outOfResources = false ∧ R.1.refsL = u.refsL ∧
    (R.1.propagate = R.1.trailL.length ∨ (R.2.2.isSome = true ∧ R.1.level = levelAfter)) ∧
    OFrame cand u R.1 ∧
    ∀ r, u.LiveRef r → r ≠ cand → u.OWB r (u.owBound cin) →
      R.1.OWB r (R.1.owBound (R.2.2.isSome && R.1.level == levelAfter))))

/-- The result of a candidate: refuted at the root, or a round state in which the other live
  clauses stay live and keep the one-watch property (from the bound of `u`). -/
def CRes (Φ : (Nat → Bool) → Prop) (s0 : Solver) (cand : Ref) (cin : Bool) (u f : Solver) : Prop :=
  (f.inconsistent = true ∧ (¬ ∃ β, Φ β) ∧ f.level = 0 ∧ f.outOfResources = false) ∨
  (VC Φ s0 f ∧ f.outOfResources = false ∧ f.refsL = u.refsL ∧ (∀ r, u.LiveRef r → r ≠ cand → f.LiveRef r) ∧
    ∀ r, u.LiveRef r → r ≠ cand → u.OWB r (u.owBound cin) → f.OW r)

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

/-- `reestablish_watch_invariant_for_candidate` keeps the state or backtracks. C asserts that the
  new level is positive: no watch of a live candidate above the root is false at the root. -/
theorem reestablish_cases {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) (c : Ref)
    (hw : s.level ≠ 0 → s.arena.garbage c = false → ∀ w, (w = s.arena.lit c 0 ∨ w = s.arena.lit c 1) →
      s.IsFalse w → s.lvl w ≠ 0) :
    s.reestablishWatchInvariant c = s ∨
    ∃ L : UInt32, L.toNat < s.level.toNat ∧ s.reestablishWatchInvariant c = s.backtrackWithoutUpdatingPhases L := by
  have tri : ∀ l, vNeg (s.value l) = false → (s.value l == 0) = true ∨ vPos (s.value l) = true := by
    intro l
    unfold value
    rcases hs.core.domain l.toNat with e | e | e <;> rw [e] <;> decide
  have nz : ∀ l, vNeg (s.value l) = true → (s.value l != 0) = true := by
    intro l hn
    cases e' : s.value l == 0
    · simp [bne, e']
    · rw [beq_iff_eq.mp e'] at hn; exact absurd hn (by decide)
  unfold reestablishWatchInvariant
  split
  · exact Or.inl rfl
  rename_i hl0
  split
  · exact Or.inl rfl
  rename_i hg0
  have hw' := hw (by simpa using hl0) (by simpa using hg0)
  dsimp only
  generalize hf : s.arena.lit c 0 = first at hw'
  generalize hs2 : s.arena.lit c 1 = second at hw'
  split
  · exact Or.inl rfl
  rename_i hnn
  -- the new level is the level of an assigned watch
  have hfl : s.value first ≠ 0 → (s.level' first).toNat ≤ s.level.toNat := level'_le hs
  have hsl : s.value second ≠ 0 → (s.level' second).toNat ≤ s.level.toNat := level'_le hs
  -- a false watch is not on the root level
  have hf0 : vNeg (s.value first) = true → (if s.value first != 0 then s.level' first else 0) ≠ 0 := by
    intro hn e
    rw [ite_eq_left (nz first hn)] at e
    have h0 : s.lvl first = 0 := by show (s.level' first).toNat = 0; rw [e]; rfl
    exact hw' first (Or.inl rfl) ((vNeg_value hs.core first).mp hn) h0
  have hs0 : vNeg (s.value second) = true → (if s.value second != 0 then s.level' second else 0) ≠ 0 := by
    intro hn e
    rw [ite_eq_left (nz second hn)] at e
    have h0 : s.lvl second = 0 := by show (s.level' second).toNat = 0; rw [e]; rfl
    exact hw' second (Or.inr rfl) ((vNeg_value hs.core second).mp hn) h0
  -- if neither watch is false, the first branch was taken; otherwise both are false at the end
  have hboth : (vNeg (s.value first) && s.value second == 0) = false →
      (vNeg (s.value first) && vPos (s.value second)) = false →
      (vNeg (s.value second) && s.value first == 0) = false →
      (vNeg (s.value second) && vPos (s.value first)) = false →
      vNeg (s.value first) = true ∧ vNeg (s.value second) = true := by
    intro c1 c2 c3 c4
    cases hfn : vNeg (s.value first) <;> cases hsn : vNeg (s.value second)
    · exfalso; apply hnn; simp [hfn, hsn]
    · exfalso
      rcases tri first hfn with h | h
      · rw [hsn, h] at c3; exact absurd c3 (by decide)
      · rw [hsn, h] at c4; exact absurd c4 (by decide)
    · exfalso
      rcases tri second hsn with h | h
      · rw [hfn, h] at c1; exact absurd c1 (by decide)
      · rw [hfn, h] at c2; exact absurd c2 (by decide)
    · exact ⟨rfl, rfl⟩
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
  generalize (if s.value first != 0 then s.level' first else 0) = fl at hN k1 hf0
  generalize (if s.value second != 0 then s.level' second else 0) = sl at hN k2 hs0
  have hle : ∀ n, nl = some n → n.toNat ≤ s.level.toNat ∧ n ≠ 0 := by
    intro n hn
    rw [← hN] at hn
    by_cases c1 : (vNeg (s.value first) && s.value second == 0) = true
    · rw [ite_eq_left c1] at hn; simp only [Option.some.injEq] at hn; subst hn
      simp only [Bool.and_eq_true] at c1; exact ⟨k1, hf0 c1.1⟩
    rw [ite_eq_right c1] at hn
    by_cases c2 : (vNeg (s.value first) && vPos (s.value second)) = true
    · rw [ite_eq_left c2] at hn
      simp only [Bool.and_eq_true] at c2
      split at hn
      · simp at hn
      · simp only [Option.some.injEq] at hn; subst hn; exact ⟨k1, hf0 c2.1⟩
    rw [ite_eq_right c2] at hn
    by_cases c3 : (vNeg (s.value second) && s.value first == 0) = true
    · rw [ite_eq_left c3] at hn; simp only [Option.some.injEq] at hn; subst hn
      simp only [Bool.and_eq_true] at c3; exact ⟨k2, hs0 c3.1⟩
    rw [ite_eq_right c3] at hn
    by_cases c4 : (vNeg (s.value second) && vPos (s.value first)) = true
    · rw [ite_eq_left c4] at hn
      simp only [Bool.and_eq_true] at c4
      split at hn
      · simp at hn
      · simp only [Option.some.injEq] at hn; subst hn; exact ⟨k2, hs0 c4.1⟩
    rw [ite_eq_right c4] at hn
    simp only [Option.some.injEq] at hn; subst hn
    obtain ⟨b1, b2⟩ := hboth (by simpa using c1) (by simpa using c2) (by simpa using c3) (by simpa using c4)
    refine ⟨Nat.le_trans (u32_min_le _ _) k1, ?_⟩
    have a1 := hf0 b1
    have a2 := hs0 b2
    simp only [min]; split <;> assumption
  cases nl with
  | none => exact Or.inl rfl
  | some n =>
    dsimp only
    obtain ⟨h1, hn0⟩ := hle n rfl
    have h2 : n.toNat ≠ 0 := fun e => hn0 (UInt32.toNat_inj.mp (by simpa using e))
    refine Or.inr ⟨n - 1, ?_, rfl⟩
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]
    simp; omega

theorem backtrack_oor_refs (t : Solver) (L : UInt32) :
    (t.backtrackWithoutUpdatingPhases L).outOfResources = t.outOfResources ∧
    (t.backtrackWithoutUpdatingPhases L).clause = t.clause ∧
    (t.backtrackWithoutUpdatingPhases L).inconsistent = t.inconsistent := by
  have := backtrack_anaSide t L
  simp only [anaSide, Prod.mk.injEq] at this
  exact ⟨this.2.2.2.2.2.2.2.2.2.2.2.2.1, this.1, this.2.2.2.2.2.2.2.2.1⟩

theorem VC.stats {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : VC Φ s0 t) (x : Counters) :
    VC Φ s0 { t with stats := x } :=
  ⟨h.vb.of_sfr (by sf_rfl), h.prop, h.clean, h.clauseEmpty, h.marks, h.anaEmpty⟩

/-- Backtracking a round state below the current level. -/
theorem VB.backtrack_lt {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : VB Φ s0 t) {L : UInt32}
    (hL : L.toNat < t.level.toNat) :
    VB Φ s0 (t.backtrackWithoutUpdatingPhases L) ∧ BR t (t.backtrackWithoutUpdatingPhases L) L :=
  h.backtrack (Nat.le_of_lt hL) (fun e => by rw [e] at hL; omega)


theorem reset_oor (s : Solver) (h : ANA s) :
    s.resetVivifyAnalyzed.outOfResources = s.outOfResources ∧ s.resetVivifyAnalyzed.clause.size = 0 ∧
    s.resetVivifyAnalyzed.inconsistent = s.inconsistent ∧ s.resetVivifyAnalyzed.level = s.level := by
  obtain ⟨_, ⟨a, ea⟩, _, _⟩ := reset_spec s h
  rw [ea]; exact ⟨rfl, by simp [U32Vec.clear, U32Vec.size_shrink], rfl, rfl⟩

theorem reset_oor' (s : Solver) :
    s.resetVivifyAnalyzed.outOfResources = s.outOfResources ∧ s.resetVivifyAnalyzed.inconsistent = s.inconsistent ∧
    s.resetVivifyAnalyzed.level = s.level := by
  obtain ⟨_, ⟨a, ea⟩, _, _⟩ := resetFold_spec s.analyzed (List.range s.analyzed.size) s
  unfold resetVivifyAnalyzed; dsimp only
  generalize (List.range s.analyzed.size).foldl (fun s_1 i => s_1.setABit (IDX (s.analyzed.get! i)) ABits.analyzed false) s = f at ea ⊢
  subst ea; exact ⟨rfl, rfl, rfl⟩

/-- The end of `vivify_clause`. -/
theorem vivifyTail_spec {Φ : (Nat → Bool) → Prop} {s0 u : Solver} {levelAfter : UInt32} {cand : Ref} {cin : Bool}
    {R : Solver × Bool × Option CRef} (h : OOut Φ s0 cand levelAfter cin u R) :
    CRes Φ s0 cand cin u (let x := R.1.resetVivifyAnalyzed
      let y := if R.2.2.isSome && x.level == levelAfter then x.backtrackWithoutUpdatingPhases (x.level - 1) else x
      let z := y.reestablishWatchInvariant cand
      if R.2.1 then INC! z vivified else z) := by
  obtain ⟨w, res, conf⟩ := R
  obtain ⟨hla, h⟩ := h
  dsimp only at hla h ⊢
  -- the final statistics keep everything
  have hfin : ∀ z : Solver, CRes Φ s0 cand cin u z → CRes Φ s0 cand cin u (if res = true then INC! z vivified else z) := by
    intro z hz
    split
    · rcases hz with ⟨a, b, c, d⟩ | ⟨a, b, c, d, e⟩
      · exact Or.inl ⟨a, b, c, d⟩
      · exact Or.inr ⟨a.stats _, b, c, d, e⟩
    · exact hz
  apply hfin
  rcases h with ⟨hi, hu, hl0, hoor⟩ | ⟨hV, hA, hoth, hmk, hoor, hrefs, hprop, hF, hW⟩
  · -- refuted at the root
    obtain ⟨r1, r2, r3⟩ := reset_oor' w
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
    exact Or.inl ⟨by rw [r2, hi], hu, by rw [r3, hl0], by rw [r1, hoor]⟩
  · -- the round state
    obtain ⟨x1, ⟨a, ea⟩, x3, x4⟩ := reset_spec w hA
    have hVx : VB Φ s0 w.resetVivifyAnalyzed := hV.of_af x1 (by rw [ea]) (by rw [ea])
    have hclx : ∀ v b, AnaBit b → w.resetVivifyAnalyzed.abit v b = false := by
      intro v b hb
      by_cases e : b = ABits.analyzed
      · subst e; exact x3 v
      · rw [x4 v b hb e]; exact hoth v b hb e
    have hcx : w.resetVivifyAnalyzed.clause.size = 0 := by rw [ea]; simp [U32Vec.clear, U32Vec.size_shrink]
    have hax : w.resetVivifyAnalyzed.analyzed.size = 0 := by rw [ea]; simp [U32Vec.clear, U32Vec.size_shrink]
    have hmx : MarksClean w.resetVivifyAnalyzed := by rw [ea]; exact hmk
    have hnx : w.resetVivifyAnalyzed.outOfResources = false := by rw [ea]; exact hoor
    have hrx : w.resetVivifyAnalyzed.refsL = u.refsL := by rw [x1.refsL]; exact hrefs
    have hpx : w.resetVivifyAnalyzed.propagate = w.resetVivifyAnalyzed.trailL.length ∨
        (conf.isSome = true ∧ w.resetVivifyAnalyzed.level = levelAfter) := by
      rw [x1.propagate, x1.trailL, x1.level]; exact hprop
    have hFx : OFrame cand u w.resetVivifyAnalyzed :=
      hF.congr (by rw [ea]) (fun y hy => by unfold RootTrue IsTrue lvl at *; rw [← x1.values, ← x1.aLevel]; exact hy)
    have hWx : ∀ r, u.LiveRef r → r ≠ cand → u.OWB r (u.owBound cin) →
        w.resetVivifyAnalyzed.OWB r (w.resetVivifyAnalyzed.owBound (conf.isSome && w.resetVivifyAnalyzed.level == levelAfter)) := by
      intro r hr hne hu
      have e1 : w.resetVivifyAnalyzed.IsTrue = w.IsTrue := by funext l; unfold IsTrue; rw [x1.values]
      have e2 : w.resetVivifyAnalyzed.IsFalse = w.IsFalse := by funext l; unfold IsFalse; rw [x1.values]
      have e3 : w.resetVivifyAnalyzed.lvl = w.lvl := by funext l; unfold lvl; rw [x1.aLevel]
      have e4 : w.resetVivifyAnalyzed.clauseL r = w.clauseL r := x1.clauseL r (by rw [hrefs]; exact hr.1)
      have e5 : w.resetVivifyAnalyzed.owBound (conf.isSome && w.resetVivifyAnalyzed.level == levelAfter) =
          w.owBound (conf.isSome && w.level == levelAfter) := by unfold owBound; rw [x1.level]
      rw [e5]; exact (hW r hr hne hu).congr' e1 e2 e3 e4
    generalize w.resetVivifyAnalyzed = x at hVx hclx hcx hax hmx hnx hrx hpx hFx hWx
    -- the conflict backtracking
    have hY : VC Φ s0 (if conf.isSome && x.level == levelAfter then x.backtrackWithoutUpdatingPhases (x.level - 1) else x) ∧
        (if conf.isSome && x.level == levelAfter then x.backtrackWithoutUpdatingPhases (x.level - 1) else x).outOfResources = false ∧
        (if conf.isSome && x.level == levelAfter then x.backtrackWithoutUpdatingPhases (x.level - 1) else x).refsL = u.refsL ∧
        OFrame cand u (if conf.isSome && x.level == levelAfter then x.backtrackWithoutUpdatingPhases (x.level - 1) else x) ∧
        ∀ r, u.LiveRef r → r ≠ cand → u.OWB r (u.owBound cin) →
          (if conf.isSome && x.level == levelAfter then x.backtrackWithoutUpdatingPhases (x.level - 1) else x).OW r := by
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have h0 : x.level.toNat ≠ 0 := fun e => hla hc.1 (by rw [← hc.2]; exact UInt32.toNat_inj.mp (by simpa using e))
        have hlt : (x.level - 1).toNat < x.level.toNat := by
          rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]; simp; omega
        obtain ⟨hV', hB⟩ := hVx.backtrack_lt hlt
        obtain ⟨n1, n2, _⟩ := backtrack_oor_refs x (x.level - 1)
        have hpend : (conf.isSome && x.level == levelAfter) = true := by simp [hc.1, hc.2]
        refine ⟨⟨hV', hB.prop, fun v b hb => by unfold abit abits; rw [hB.bits]; exact hclx v b hb,
          by rw [n2]; exact hcx, hmx.congr hB.marks (backtrack_vars _ _),
          by rw [anaSide_analyzed (backtrack_anaSide _ _)]; exact hax⟩, by rw [n1]; exact hnx, ?_,
          hFx.congr hB.arena (fun y hy => hB.rootTrue hy), fun r hr hne hu => ?_⟩
        · unfold refsL; rw [hB.arena]; exact hrx
        · have := hWx r hr hne hu
          rw [hpend] at this
          exact this.backtrack hB hlt hVx.inv.core hV'.inv.core hV'.inv.levelOK
      · rename_i hc
        have hp : x.propagate = x.trailL.length := by
          rcases hpx with e | e
          · exact e
          · exact absurd (by simp [e.1, e.2]) hc
        have hpend : (conf.isSome && x.level == levelAfter) = false := by simpa using hc
        refine ⟨⟨hVx, hp, hclx, hcx, hmx, hax⟩, hnx, hrx, hFx, fun r hr hne hu => ?_⟩
        have := hWx r hr hne hu
        rw [hpend] at this
        exact this.of_bound hVx.inv.core hVx.inv.levelOK
    generalize (if conf.isSome && x.level == levelAfter then x.backtrackWithoutUpdatingPhases (x.level - 1) else x) = y at hY
    obtain ⟨hVC, hny, hry, hFy, hWy⟩ := hY
    -- no watch of the live candidate is false at the root (the root part of the watch invariant)
    have hw : y.level ≠ 0 → y.arena.garbage cand = false → ∀ v, (v = y.arena.lit cand 0 ∨ v = y.arena.lit cand 1) →
        y.IsFalse v → y.lvl v ≠ 0 := by
      intro _ hg v hv hf h0
      have hly : y.LiveRef cand := ⟨hFy.1, hg⟩
      obtain ⟨h3, -, -⟩ := hVC.vb.inv.ws.live cand hly
      have hlen : 3 ≤ (y.clauseL cand).length := by unfold clauseL; simp; omega
      obtain ⟨w0, w1, x', rest, hc⟩ : ∃ w0 w1 x' rest, y.clauseL cand = w0 :: w1 :: x' :: rest := by
        generalize y.clauseL cand = L at hlen
        match L, hlen with
        | [], h => simp at h
        | [_], h => simp at h
        | [_, _], h => simp at h
        | w0 :: w1 :: x' :: rest, _ => exact ⟨w0, w1, x', rest, rfl⟩
      have g : ∀ k, k < (y.arena.size cand).toNat → (y.clauseL cand)[k]? = some (y.arena.lit cand k) := by
        intro k hk; unfold clauseL; simp [hk]
      have e0 := g 0 (by omega); rw [hc] at e0; simp only [List.getElem?_cons_zero, Option.some.injEq] at e0
      have e1 := g 1 (by omega); rw [hc] at e1; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at e1
      rw [← e0, ← e1] at hv
      obtain ⟨t, ht, htt, htl⟩ := (hVC.vb.r0 _ (Or.inl ⟨cand, hly, rfl⟩)).rootWatch hc hv
        ⟨hf, Or.inr ⟨not_mem_trail_of_lvl0 hVC.vb.inv hVC.vb.unfl h0, h0, rfl⟩⟩ h0
      exact hFy.2.2 hly t ht ⟨htt, by omega⟩
    rcases reestablish_cases hVC.vb.inv cand hw with e | ⟨L, hL, e⟩
    · rw [e]; exact Or.inr ⟨hVC, hny, hry, hFy.2.1, hWy⟩
    · rw [e]
      obtain ⟨hV', hB⟩ := hVC.vb.backtrack_lt hL
      obtain ⟨n1, n2, _⟩ := backtrack_oor_refs y L
      refine Or.inr ⟨⟨hV', hB.prop, fun v b hb => by unfold abit abits; rw [hB.bits]; exact hVC.clean v b hb,
        by rw [n2]; exact hVC.clauseEmpty, hVC.marks.congr hB.marks (backtrack_vars _ _),
        by rw [anaSide_analyzed (backtrack_anaSide _ _)]; exact hVC.anaEmpty⟩, by rw [n1]; exact hny, ?_,
        fun r hr hne => (liveRef_congr hB.arena r).mpr (hFy.2.1 r hr hne),
        fun r hr hne hu => (hWy r hr hne hu).backtrack hB hVC.vb.inv.core hV'.inv.core hV'.inv.levelOK⟩
      unfold refsL; rw [hB.arena]; exact hry

end Solver
end LeanKissat
