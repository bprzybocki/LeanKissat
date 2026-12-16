import LeanKissat.Proofs.RedMain
import LeanKissat.Proofs.SearchTop
import LeanKissat.Proofs.Loop

/-!
# Rephasing (`rephase`)

`kissat_rephase` backtracks to the root level, propagates, and resets the saved phases (best,
walking, inverted or original). Only the saved and target phases, limits and counters change,
except for the walking phase (`walk`), whose specification is a hypothesis here (`WalkOK`).
-/

namespace LeanKissat
namespace Solver

/-! ### Phase-only updates keep the invariants -/

theorem sinv_phase {Φ : (Nat → Bool) → Prop} (s : Solver) (p : ByteArray) (hs : SInv Φ s) :
    SInv Φ { s with asg := { s.asg with phaseSaved := p } } :=
  ⟨⟨hs.core.1, hs.core.2, hs.core.3, hs.core.4, hs.core.5, hs.core.6⟩,
   ⟨hs.levelOK.1, hs.levelOK.2, hs.levelOK.3, hs.levelOK.4, hs.levelOK.5, hs.levelOK.6, hs.levelOK.7,
    hs.levelOK.8, hs.levelOK.9, hs.levelOK.10, hs.levelOK.11, hs.levelOK.12, hs.levelOK.13,
    TPos.of_eq (s := s) hs.levelOK.14.size rfl (fun _ _ => rfl) (fun _ _ => rfl) hs.levelOK.14⟩,
   ⟨hs.ws.1, hs.ws.2, hs.ws.3, hs.ws.4, hs.ws.5, hs.ws.6, hs.ws.7, hs.ws.8, hs.ws.9⟩, hs.layout, hs.reasons, hs.roots, hs.rsizes,
   hs.db, hs.binImp⟩

theorem searchInv_phase {Φ : (Nat → Bool) → Prop} (s : Solver) (p : ByteArray) (hs : SearchInv Φ s) :
    SearchInv Φ { s with asg := { s.asg with phaseSaved := p } } :=
  ⟨sinv_phase s p hs.inv, hs.invS, hs.clean, hs.clauseEmpty, hs.incons, hs.watching, hs.imp, hs.marks,
   hs.ll, ActInv.of_key (s := s) (actKey_eq rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) rfl rfl) hs.act,
   hs.x.congr (s := s) rfl rfl rfl, hs.levelsEmpty, hs.shrinkEmpty, hs.anaEmpty, hs.cap⟩

theorem irrMono_phase (s : Solver) (p : ByteArray) : IrrMono s { s with asg := { s.asg with phaseSaved := p } } :=
  ⟨fun d hd => Or.inr ⟨d, hd, fun _ h => Or.inl h⟩, fun _ h => h⟩

/-- The flags of a stopped search are never cleared. -/
def FlagUp (t s : Solver) : Prop :=
  (s.overflowed = true → t.overflowed = true) ∧ (s.outOfResources = true → t.outOfResources = true) ∧
    (s.notPorted = true → t.notPorted = true)

theorem FlagUp.refl (s : Solver) : FlagUp s s := ⟨id, id, id⟩
theorem FlagUp.trans {a b c : Solver} (h1 : FlagUp a b) (h2 : FlagUp b c) : FlagUp a c :=
  ⟨fun h => h1.1 (h2.1 h), fun h => h1.2.1 (h2.2.1 h), fun h => h1.2.2 (h2.2.2 h)⟩
theorem FlagUp.flagged {s t : Solver} (h : FlagUp t s) (hf : Flagged s) : Flagged t := by
  rcases hf with e | e | e
  · exact Or.inl (h.1 e)
  · exact Or.inr (Or.inl (h.2.1 e))
  · exact Or.inr (Or.inr (h.2.2 e))

macro "fu_rfl" : tactic => `(tactic| exact ⟨id, id, id⟩)

theorem rephaseBest_eq (s : Solver) : ∃ p, s.rephaseBest = { s with asg := { s.asg with phaseSaved := p } } :=
  ⟨_, rfl⟩

theorem rephaseConstant_eq (s : Solver) (v : Value) :
    ∃ p, s.rephaseConstant v = { s with asg := { s.asg with phaseSaved := p } } :=
  ⟨_, rfl⟩

/-- The part of `reset_phases` after the selected rephasing. -/
def rpTail (s : Solver) (isBest : Bool) : Solver := Id.run do
  let saved := s.asg.phaseSaved
  let mut target := s.phaseTarget
  let mut s := { s with phaseTarget := .empty }
  for i in [0:s.vars.toNat] do
    target := target.set! i (saved.get! i)
  s := { s with phaseTarget := target }
  if !s.inconsistent then
    let delta := s.updateConflictLimitDelta s.options.rephaseint s.stats.rephased
      (kNlogpown · 3) false (UInt64.ofNat s.options.rephaseint)
    let (lim, s') := s.conflictsPlus delta
    s := { s' with limits := { s'.limits with rephaseConflicts := lim } }
  s := { s with targetAssigned := 0 }
  if isBest then s := { s with bestAssigned := 0 }
  return s

theorem resetPhases_eq {K W : Solver → Prop} (hk : WarmHooks K W) (s : Solver) (hs : s.stable = true) (hW : W s) :
    s.resetPhasesG hk hs hW =
    if ((s.stats.rephased - 1) % 6 == 0 || (s.stats.rephased - 1) % 6 == 3) = true then rpTail s.rephaseBest true
    else if ((s.stats.rephased - 1) % 6 == 1 || (s.stats.rephased - 1) % 6 == 4) = true then
      rpTail (s.walkG hk hs hW) false
    else if ((s.stats.rephased - 1) % 6 == 2) = true then rpTail (s.rephaseConstant s.initialPhaseValue.neg) false
    else rpTail (s.rephaseConstant s.initialPhaseValue) false := by
  unfold resetPhasesG rpTail
  dsimp only
  by_cases h1 : ((s.stats.rephased - 1) % 6 == 0 || (s.stats.rephased - 1) % 6 == 3) = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte, Bool.false_eq_true]
    by_cases h2 : ((s.stats.rephased - 1) % 6 == 1 || (s.stats.rephased - 1) % 6 == 4) = true
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte, Bool.false_eq_true]
      by_cases h3 : ((s.stats.rephased - 1) % 6 == 2) = true
      · simp only [h3, ↓reduceIte]
      · simp only [h3, ↓reduceIte, Bool.false_eq_true]

theorem FlagM.up {s t : Solver} (h : FlagM t s) : FlagUp t s :=
  ⟨h.1, fun e => by rw [h.2.1]; exact e, fun e => by rw [h.2.2]; exact e⟩

theorem rpTail_spec (u : Solver) (b : Bool) : SFr (rpTail u b) u ∧ FlagUp (rpTail u b) u := by
  unfold rpTail
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun _ => True) (P := fun r => SFr r u ∧ FlagUp r u) trivial ?_
  intro T _
  dsimp only [pure]
  have hfm : ∀ d, FlagUp ({ u with phaseTarget := T }.conflictsPlus d).2 u := fun d =>
    (FlagM.up (conflictsPlus_fm _ d)).trans (by fu_rfl)
  split
  · split
    · refine ⟨by sf_fields, ?_⟩
      have := hfm (({ u with phaseTarget := T }).updateConflictLimitDelta u.options.rephaseint u.stats.rephased
        (fun x => kNlogpown x 3) false (UInt64.ofNat u.options.rephaseint))
      exact ⟨this.1, this.2.1, this.2.2⟩
    · refine ⟨by sf_fields, ?_⟩
      have := hfm (({ u with phaseTarget := T }).updateConflictLimitDelta u.options.rephaseint u.stats.rephased
        (fun x => kNlogpown x 3) false (UInt64.ofNat u.options.rephaseint))
      exact ⟨this.1, this.2.1, this.2.2⟩
  · split
    · exact ⟨by sf_rfl, by fu_rfl⟩
    · exact ⟨by sf_rfl, by fu_rfl⟩

/-- The specification of the walking phase used by rephasing. -/
def WalkOK (Φ : (Nat → Bool) → Prop) {K W : Solver → Prop} (hk : WarmHooks K W) : Prop :=
  ∀ t (hs : t.stable = true) (hW : W t), SearchInv Φ t → t.inconsistent = false → t.level = 0 → t.trailL = [] →
    t.propagate = 0 →
    Flagged (t.walkG hk hs hW) ∨ (SearchInv Φ (t.walkG hk hs hW) ∧ IMono t (t.walkG hk hs hW) ∧
      (t.walkG hk hs hW).inconsistent = false)

/-- Rephasing keeps the search invariants, given the walking phase does. -/
theorem rephase_ok {Φ : (Nat → Bool) → Prop} {I K W : Solver → Prop} (hk : RephaseHooksG I K W)
    (hW : WalkOK Φ hk.warm) :
    ∀ (s : Solver) (hs : s.stable = true) (hI : I s), ProcAt Φ s (s.rephaseG hk hs hI) rephasing := by
  intro s hs hI h hc0 hp hu0 _
  have key : ∀ (v : Solver), (Flagged v ∨ (SearchInv Φ v ∧ IMono s v ∧ v.inconsistent = false)) → ∀ b,
      Flagged (rpTail v b) ∨ (SearchInv Φ (rpTail v b) ∧ IMono s (rpTail v b) ∧
        (rpTail v b).inconsistent = false) := by
    intro v hv b
    obtain ⟨r1, r2⟩ := rpTail_spec v b
    rcases hv with hf | ⟨h1, h2, h3⟩
    · exact Or.inl (r2.flagged hf)
    · exact Or.inr ⟨r1.searchInv h1, h2.trans r1.imono, by rw [Flg.inconsistent r1.flg]; exact h3⟩
  have phase : ∀ (v : Solver) (p : ByteArray), (Flagged v ∨ (SearchInv Φ v ∧ IMono s v ∧ v.inconsistent = false)) →
      Flagged { v with asg := { v.asg with phaseSaved := p } } ∨
      (SearchInv Φ { v with asg := { v.asg with phaseSaved := p } } ∧
        IMono s { v with asg := { v.asg with phaseSaved := p } } ∧
        ({ v with asg := { v.asg with phaseSaved := p } } : Solver).inconsistent = false) := by
    intro v p hv
    rcases hv with hf | ⟨h1, h2, h3⟩
    · exact Or.inl hf
    · exact Or.inr ⟨searchInv_phase v p h1, h2.trans (IMono.of (irrMono_phase v p) rfl), h3⟩
  have main : ∀ (u : Solver) (hsu : u.stable = true) (hWu : W u), (SearchInv Φ u ∧
      IMono s u ∧ u.level = 0 ∧ u.trailL = [] ∧ u.propagate = 0 ∧ u.inconsistent = false) →
      Flagged (u.resetPhasesG hk.warm hsu hWu) ∨ (SearchInv Φ (u.resetPhasesG hk.warm hsu hWu) ∧
        IMono s (u.resetPhasesG hk.warm hsu hWu) ∧ (u.resetPhasesG hk.warm hsu hWu).inconsistent = false) := by
    intro u hsu hWu ⟨h1, h2, h3, h4, h5, h6⟩
    rw [resetPhases_eq]
    have hu' : Flagged u ∨ (SearchInv Φ u ∧ IMono s u ∧ u.inconsistent = false) := Or.inr ⟨h1, h2, h6⟩
    split
    · apply key
      obtain ⟨p, hp'⟩ := rephaseBest_eq u
      rw [hp']; exact phase u p hu'
    · split
      · apply key
        rcases hW u hsu hWu h1 h6 h3 h4 h5 with hf | ⟨k1, k2, k3⟩
        · exact Or.inl hf
        · exact Or.inr ⟨k1, h2.trans k2, k3⟩
      · split
        · apply key
          obtain ⟨p, hp'⟩ := rephaseConstant_eq u u.initialPhaseValue.neg
          rw [hp']; exact phase u p hu'
        · apply key
          obtain ⟨p, hp'⟩ := rephaseConstant_eq u u.initialPhaseValue
          rw [hp']; exact phase u p hu'
  unfold rephaseG
  apply main
  obtain ⟨-, n1, n2, n3, n4⟩ := bpft_spec h hp
  have g := bpft_unflushed h hp hu0
  have g' := bpft_incons h hp
  generalize s.backtrackPropagateAndFlushTrailG = t at n1 n2 n3 n4 g g'
  have hinc : SFr (INC! t rephased) t := by sf_rfl
  generalize (INC! t rephased) = u at hinc
  have hnil : t.trailL = [] := trail_nil_of_unflushed n1.inv n4 (g n4)
  have hut : u.trailL = t.trailL := by unfold trailL; rw [hinc.same.asg]
  refine ⟨hinc.searchInv n1, n2.trans hinc.imono, by rw [hinc.same.level, n4],
    by rw [hut, hnil], ?_, by rw [Flg.inconsistent hinc.flg, g', hc0]⟩
  rw [hinc.same.propagate, n3, hnil]; rfl

end Solver
end LeanKissat
