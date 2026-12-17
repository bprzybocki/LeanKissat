import LeanKissat.Proofs.AnalyzeSpec

/-!
# The lucky analyses on decision level one

Lucky assigns in order, so its trail is in level order (`LvlExact`). Then a conflict on decision
level one has a second literal on level one: a false root watch is propagated, so the root part
of the watch invariant (ROW, `InvSAt`) would give a true literal of the conflict. So the analysis
does not force a literal (`one_literal_on_conflict_level`) but analyzes a failed literal: it
learns the negation of the decision of level one and activates no variable (`analyze_level1E`).
-/

namespace LeanKissat
namespace Solver
open Arena

theorem not_true_and_false {s : Solver} {x : Lit} (ht : s.IsTrue x) (hf : s.IsFalse x) : False := by
  unfold IsTrue at ht; unfold IsFalse at hf; rw [ht] at hf; exact absurd hf (by decide)

/-- With the trail in level order, a false root literal is propagated false with push level `0`
  at a pointer at or past the frame starts (above the root level). -/
theorem propFalse_root {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInvA Φ s) (hE : LvlExact s) {P : Nat}
    (hP : ∀ f ∈ s.framesL, f ≤ P) (hne : s.framesL ≠ []) {w : Lit} (hw : s.IsFalse w) (hl : s.lvl w = 0) :
    s.PropFalseAt P w 0 := by
  by_cases hm : NOT w ∈ s.trailL
  · obtain ⟨p, hp⟩ := List.getElem?_of_mem hm
    have h1 := hE p _ hp
    rw [hs.core.lvlVar, hl] at h1
    have h0 : s.pushLevel p = 0 := by omega
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ hne
    have hfp : ¬ f ≤ p := by
      unfold pushLevel at h0; rw [List.countP_eq_zero] at h0; simpa using h0 f hf
    exact ⟨hw, Or.inl ⟨p, hp, by have := hP f hf; omega, h0.symm⟩⟩
  · exact ⟨hw, Or.inr ⟨hm, hl, rfl⟩⟩

/-- ROW at a conflict on decision level one: with the trail in level order, the conflict has a
  literal above the root besides any given literal `fl`. -/
theorem conflict_level1_other {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (h : CPre Φ s c) (hW : WiAll s)
    (h1 : s.level = 1) (hE : LvlExact s) (fl : Lit) :
    ∃ k, k < s.crefSize c ∧ s.crefLit c k ≠ fl ∧ s.lvl (s.crefLit c k) ≠ 0 := by
  have hs := h.inv
  obtain ⟨P, hPle, hP⟩ := hW
  have hne : s.framesL ≠ [] := by
    intro e; have := hs.levelOK.len; rw [e, h1] at this; simp at this
  -- a false root literal `w` of a false database clause `d`, with ROW on `w`, is impossible
  have key : ∀ d : List Lit, (∀ x ∈ d, s.IsFalse x) → ∀ w, s.IsFalse w → s.lvl w = 0 →
      (s.PropFalseAt P w 0 → ∃ t ∈ d, s.IsTrue t ∧ s.lvl t ≤ 0) → False := by
    intro d hall w hw hl hrow
    obtain ⟨t, ht, htt, _⟩ := hrow (propFalse_root hs hE hPle hne hw hl)
    exact not_true_and_false htt (hall t ht)
  refine Classical.byContradiction fun hno => ?_
  have hno' : ∀ k, k < s.crefSize c → s.crefLit c k ≠ fl → s.lvl (s.crefLit c k) = 0 := by
    intro k hk hne'
    exact Classical.byContradiction fun hl => hno ⟨k, hk, hne', hl⟩
  cases c with
  | binConflict =>
    obtain ⟨hbw, hf0, hf1⟩ := h.conflict
    obtain ⟨hbw', _, _, hne01⟩ := hs.ws.bin _ _ hbw
    by_cases e1 : s.conflictLit1 = fl
    · have hl0 : s.lvl s.conflictLit0 = 0 :=
        hno' 0 (by simp [crefSize]) (by simp only [crefLit]; rw [← e1]; simpa using hne01)
      exact key [s.conflictLit1, s.conflictLit0] (by simp [hf0, hf1]) _ hf0 hl0
        (fun hpf => (hP _ (Or.inr ⟨_, _, hbw', rfl⟩)).binRoot rfl hpf hl0)
    · have hl1 : s.lvl s.conflictLit1 = 0 := hno' 1 (by simp [crefSize]) (by simp only [crefLit]; simpa using e1)
      exact key [s.conflictLit0, s.conflictLit1] (by simp [hf0, hf1]) _ hf1 hl1
        (fun hpf => (hP _ (Or.inr ⟨_, _, hbw, rfl⟩)).binRoot rfl hpf hl1)
  | large r =>
    obtain ⟨hlive, hall⟩ := h.conflict
    obtain ⟨h3, hnd, -⟩ := hs.ws.live r hlive
    have hdb : s.InDB (s.clauseL r) := Or.inl ⟨r, hlive, rfl⟩
    have hnoL : ∀ x ∈ s.clauseL r, x ≠ fl → s.lvl x = 0 := by
      intro x hx hne'
      unfold clauseL at hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      exact hno' k (List.mem_range.mp hk) hne'
    have h3' : 3 ≤ (s.clauseL r).length := by unfold clauseL; simp; omega
    obtain ⟨w0, w1, x, rest, hc⟩ : ∃ w0 w1 x rest, s.clauseL r = w0 :: w1 :: x :: rest := by
      generalize s.clauseL r = L at h3'
      match L, h3' with
      | [], h => simp at h
      | [_], h => simp at h
      | [_, _], h => simp at h
      | w0 :: w1 :: x :: rest, _ => exact ⟨w0, w1, x, rest, rfl⟩
    have h01 : w0 ≠ w1 := by
      rw [hc] at hnd; intro e; rw [e] at hnd; simp at hnd
    have hrow := hP _ hdb
    by_cases e1 : w1 = fl
    · have hm : w0 ∈ s.clauseL r := by rw [hc]; simp
      have hl0 := hnoL w0 hm (by rw [← e1]; exact h01)
      exact key _ hall w0 (hall w0 hm) hl0 (fun hpf => hrow.rootWatch hc (Or.inl rfl) hpf hl0)
    · have hm : w1 ∈ s.clauseL r := by rw [hc]; simp
      have hl1 := hnoL w1 hm e1
      exact key _ hall w1 (hall w1 hm) hl1 (fun hpf => hrow.rootWatch hc (Or.inr rfl) hpf hl1)

theorem moveHighest_keeps (s : Solver) (c : CRef) (n : Nat) (cl : UInt32) (i : Nat) :
    (s.moveHighest c n cl i).asg = s.asg ∧ (s.moveHighest c n cl i).flags = s.flags ∧
    (s.moveHighest c n cl i).frameDecision = s.frameDecision := by
  unfold moveHighest setCrefLit unwatchBlocking watchBlocking modifyWatches
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl⟩

/-- On decision level one with the trail in level order, `one_literal_on_conflict_level` does not
  force a literal, and on a conflict level above the root it keeps the assignment, the flags and
  the decisions. -/
theorem oneLiteral_level1 {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (h : CPre Φ s c) (hW : WiAll s)
    (h1 : s.level = 1) (hE : LvlExact s) :
    (s.oneLiteralOnConflictLevel c).1 = false ∧ ((s.oneLiteralOnConflictLevel c).2.1 ≠ 0 →
      (s.oneLiteralOnConflictLevel c).2.2.asg = s.asg ∧ (s.oneLiteralOnConflictLevel c).2.2.flags = s.flags ∧
      (s.oneLiteralOnConflictLevel c).2.2.frameDecision = s.frameDecision) := by
  have hs := h.inv
  have hsz := crefSize_pos hs.ws h.conflict
  have hall : ∀ k, k < s.crefSize c → s.level' (s.crefLit c k) ≤ s.level := by
    intro k hk
    have := isFalse_lvl_le hs (ConflictOK.lit_false h.conflict hk)
    rw [UInt32.le_iff_toNat_le]; unfold level'; unfold lvl at this; exact this
  obtain ⟨⟨k0, hk0, hfl, hcl⟩, -⟩ := conflictLevelLoop_spec s c (s.crefSize c) h.levelLt hall 0 INVALID_LEVEL
    INVALID_LEVEL 0 INVALID_LIT (Nat.zero_le _) (Or.inl ⟨rfl, rfl⟩) (by omega)
  have hjump := conflictLevelLoop_jump s c (s.crefSize c) h.levelLt hall 0 INVALID_LEVEL INVALID_LEVEL 0 INVALID_LIT
    (Nat.zero_le _) (Or.inl ⟨rfl, rfl⟩) hsz
  unfold oneLiteralOnConflictLevel
  dsimp only
  generalize s.conflictLevelLoop c (s.crefSize c) 0 INVALID_LEVEL INVALID_LEVEL 0 INVALID_LIT = R at hfl hcl hjump ⊢
  obtain ⟨jl, cl, on, fl⟩ := R
  dsimp only at hfl hcl hjump ⊢
  split
  · rename_i h0'; exact ⟨rfl, fun e => absurd (by simpa using h0') e⟩
  rename_i h0
  have hcl1 : cl.toNat ≤ 1 := by
    have := UInt32.le_iff_toNat_le.mp (hall k0 hk0); rw [h1] at this; rw [← hcl, hfl]; simpa using this
  have hcl0 : cl ≠ 0 := by simpa using h0
  have hclE : cl = s.level := by
    rw [h1]; apply UInt32.toNat_inj.mp
    have : cl.toNat ≠ 0 := fun e => hcl0 (UInt32.toNat_inj.mp (by simpa using e))
    simp; omega
  have ht : (if cl < s.level then s.backtrackAfterConflict cl else s) = s :=
    ite_eq_right (by rw [hclE]; exact UInt32.lt_irrefl _)
  rw [ht]
  have hk2 : ∀ t : Solver, (if s.crefSize c > 2 then (t.moveHighest c (s.crefSize c) cl 0).moveHighest c (s.crefSize c) cl 1
      else t).asg = t.asg ∧ (if s.crefSize c > 2 then (t.moveHighest c (s.crefSize c) cl 0).moveHighest c (s.crefSize c) cl 1
      else t).flags = t.flags ∧ (if s.crefSize c > 2 then (t.moveHighest c (s.crefSize c) cl 0).moveHighest c (s.crefSize c) cl 1
      else t).frameDecision = t.frameDecision := by
    intro t
    split
    · obtain ⟨a1, a2, a3⟩ := moveHighest_keeps t c (s.crefSize c) cl 0
      obtain ⟨b1, b2, b3⟩ := moveHighest_keeps (t.moveHighest c (s.crefSize c) cl 0) c (s.crefSize c) cl 1
      exact ⟨b1.trans a1, b2.trans a2, b3.trans a3⟩
    · exact ⟨rfl, rfl, rfl⟩
  have hk := hk2 s
  generalize (if s.crefSize c > 2 then (s.moveHighest c (s.crefSize c) cl 0).moveHighest c (s.crefSize c) cl 1
      else s) = t2 at hk ⊢
  by_cases hon : on > 1
  · rw [ite_eq_left hon]; exact ⟨rfl, fun _ => hk⟩
  exfalso
  have hon1 : on = 1 := by have := hjump.1; simp at hon; omega
  obtain ⟨hjl, hoth⟩ := hjump.2.1 hon1
  obtain ⟨k, hk', hne, hlv⟩ := conflict_level1_other h hW h1 hE fl
  have := hoth k hk' hne
  apply hlv
  show (s.level' (s.crefLit c k)).toNat = 0
  omega

/-- One analysis step on decision level one, with the trail in level order: a failed-literal
  analysis, which learns the negated decision of level one and activates no variable. -/
theorem analyzeStep_level1E {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (h : AStepPre Φ s c) (hW : WiAll s)
    (h1 : s.level = 1) (hE : LvlExact s) :
    (s.analyzeStepP c).1 = .inl 1 → (s.analyzeStepP c).2.RootTrue (NOT (s.frameDecisionAt 1)) ∧
      (ActInv s → NSame s.flags s.asg (s.analyzeStepP c).2.flags (s.analyzeStepP c).2.asg s.vars.toNat) := by
  have hco := oneLiteralOnConflictLevel_spec h.cpre
  obtain ⟨hnf, hk⟩ := oneLiteral_level1 h.cpre hW h1 hE
  unfold analyzeStepP
  generalize s.oneLiteralOnConflictLevel c = R at hco hnf hk ⊢
  obtain ⟨forced, cl, s1⟩ := R
  dsimp only at hco hnf hk ⊢
  subst hnf
  rw [ite_eq_right (by simp)]
  split
  · intro e; simp at e
  rename_i h0
  have hcl0 : cl ≠ 0 := by simpa using h0
  obtain ⟨ka, kf, kd⟩ := hk hcl0
  rcases hco with ⟨_, h0', _⟩ | ⟨hf', _⟩ | ⟨_, hpos, hap, hle⟩
  · exact absurd h0' hcl0
  · simp at hf'
  dsimp only at hpos hap hle
  have h1' : cl = 1 := by
    rw [h1] at hle
    have h2 := UInt32.le_iff_toNat_le.mp hle
    simp only [UInt32.toNat_one] at h2 hpos
    exact UInt32.toNat_inj.mp (by simp only [UInt32.toNat_one]; omega)
  rw [ite_eq_left (by simp [h1'])]
  intro _
  have hcl1 : s1.clause = s.clause := by have := hap.ana; simp only [anaSide, Prod.mk.injEq] at this; exact this.1
  have hclean1 : ∀ i b, AnaBit b → s1.abit i b = false := fun i b hb => by rw [hap.bits]; exact h.clean i b hb
  have hFP : FPre Φ s1 c := by
    refine ⟨hap.inv.toSInv (hap.stale.low (by rw [hap.level, h1']; decide)), by rw [hap.level, h1']; rfl, hap.conflict,
      fun d hd => ?_, hclean1, by rw [hcl1]; exact h.clauseEmpty, listed_of_clean hclean1,
      by obtain ⟨k, hk, e⟩ := hap.hasL; exact ⟨k, hk, by rw [e, h1']; rfl⟩⟩
    have := hap.invP d hd; rw [h1'] at this; exact this
  have fo := analyzeFailedLiteral_spec hFP
  obtain ⟨f1, -⟩ := finishAnalysis_spec (s1.analyzeFailedLiteral c) fo.listed
  generalize (s1.analyzeFailedLiteral c).finishAnalysisP = u at f1
  have hfd : s1.frameDecisionAt 1 = s.frameDecisionAt 1 := by unfold frameDecisionAt; rw [kd]
  refine ⟨?_, fun ha => ?_⟩
  · have := fo.learned; rw [hfd] at this
    unfold RootTrue IsTrue lvl at this ⊢; rw [f1.values, f1.aLevel]; exact this
  · have ha1 : ActInv s1 := hap.act ha
    have n1 := fo.nsame ha1
    have hv1 : s1.vars = s.vars := Flg.vars (flg_of_anaSide hap.ana)
    have e1 : actF u.flags = actF (s1.analyzeFailedLiteral c).flags := f1.act
    have e2 : u.asg.values = (s1.analyzeFailedLiteral c).asg.values := f1.values
    intro v hv
    have := n1 v (by rw [hv1]; exact hv)
    unfold nvF asgF at this ⊢
    rw [e1, e2, this, kf, ka]

/-- The analysis of a conflict on decision level one, with the trail in level order, learns the
  negated decision of level one and activates no variable (`kissat_analyze` in `lucky.c`). -/
theorem analyze_level1E {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (h : AStepPre Φ s c) (hW : WiAll s)
    (h1 : s.level = 1) (hE : LvlExact s) :
    (s.analyzeP c).1 = 0 → (s.analyzeP c).2.RootTrue (NOT (s.frameDecisionAt 1)) ∧
      (ActInv s → NSame s.flags s.asg (s.analyzeP c).2.flags (s.analyzeP c).2.asg s.vars.toNat) := by
  unfold analyzeP
  split
  · intro e; simp at e
  have hq : Quiet (if !s.probing then s.updateAnalysisAverages else s) s := by
    split
    · exact (modifyAverages_quiet _ _).trans ((modifyAverages_quiet _ _).trans (modifyAverages_quiet _ _))
    · exact Quiet.refl _
  have hc01 : (if !s.probing then s.updateAnalysisAverages else s).conflictLit0 = s.conflictLit0 ∧
      (if !s.probing then s.updateAnalysisAverages else s).conflictLit1 = s.conflictLit1 := by
    have := hq.ana; simp only [anaSide, Prod.mk.injEq] at this
    exact ⟨this.2.2.2.2.2.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hlw : (if !s.probing then s.updateAnalysisAverages else s).largeClausesWatchedAfterBinaryClauses =
      s.largeClausesWatchedAfterBinaryClauses := by split <;> rfl
  dsimp only
  generalize (if !s.probing then s.updateAnalysisAverages else s) = s1 at hq hc01 hlw ⊢
  have hA1 := hq.astepPre h hc01
  have hl1 : s1.level = 1 := by rw [hq.same.level]; exact h1
  have hE1 : LvlExact s1 := lvlExact_of hE (by rw [hq.same.asg]) hq.same.frameTrail
    (Or.inl (by unfold trailL; rw [hq.same.asg]))
  have hr := (analyzeStep_level1 hA1 hl1).1
  have hst := analyzeStep_level1E hA1 (hW.of_same hq.same) hl1 hE1
  have hfd : s1.frameDecisionAt 1 = s.frameDecisionAt 1 := by unfold frameDecisionAt; rw [hq.same.frameDecision]
  have hN1 : NSame s.flags s.asg s1.flags s1.asg s.vars.toNat := fun v _ => by
    unfold nvF asgF; rw [hq.act, hq.same.asg]
  have hv1 : s1.vars = s.vars := hq.same.vars
  have key : 0 < (s1.analyzeLoopP c).1 → (s1.analyzeLoopP c).2.RootTrue (NOT (s.frameDecisionAt 1)) ∧
      (ActInv s → NSame s.flags s.asg (s1.analyzeLoopP c).2.flags (s1.analyzeLoopP c).2.asg s.vars.toNat) := by
    rw [analyzeLoopP]
    split
    · rename_i r' t' heq
      rw [heq] at hr hst
      intro e
      rcases hr with hr | hr
      · cases hr
        obtain ⟨a, b⟩ := hst rfl
        refine ⟨by rw [← hfd]; exact a, fun ha => hN1.trans ?_⟩
        have := b (ActInv.of_key hq.actKey ha); rw [hv1] at this; exact this
      · cases hr; simp at e
    · rename_i c' t' heq
      rw [heq] at hr; rcases hr with hr | hr <;> cases hr
  generalize s1.analyzeLoopP c = R at key ⊢
  obtain ⟨r, t⟩ := R
  dsimp only at key ⊢
  intro e
  by_cases hp : r > 0
  · exact key hp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hp)] at e; simp at e

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-! ### The analysis on decision level one returns `0` and keeps the flags

C ignores the result of the analysis of a failed literal in lucky (`luckyFailed`): on decision
level one with the trail in level order, the conflict level is one, so the analysis of a consistent
state takes a single failed-literal round, returns `0` and sets none of the flags that stop the
solver with `unknown` (`analyze_level1_stop`). Propagation, assumption and backtracking keep these
flags as well, so no lucky step sets one (`luckySatLoop_spec`). -/

/-- The flags that stop the solver with `unknown`, and the flag of the watch order
  (`large_clauses_watched_after_binary_clauses`, set only by substitution). -/
def stopFlags (s : Solver) : Bool × Bool × Bool :=
  (s.overflowed, s.outOfResources, s.largeClausesWatchedAfterBinaryClauses)

theorem stop_of_anaSide {s t : Solver} (h : anaSide t = anaSide s)
    (hl : t.largeClausesWatchedAfterBinaryClauses = s.largeClausesWatchedAfterBinaryClauses) :
    stopFlags t = stopFlags s := by
  simp only [anaSide, Prod.mk.injEq] at h; simp only [stopFlags, h, hl]

theorem stop_of_anaSide22 {s t : Solver} (h : (anaSide t).2.2 = (anaSide s).2.2)
    (hl : t.largeClausesWatchedAfterBinaryClauses = s.largeClausesWatchedAfterBinaryClauses) :
    stopFlags t = stopFlags s := by
  simp only [anaSide, Prod.mk.injEq] at h; simp only [stopFlags, h, hl]

theorem markFixedLiteral_stop (s : Solver) (lit : Lit) : stopFlags (s.markFixedLiteral lit) = stopFlags s :=
  stop_of_anaSide (markFixedLiteral_anaSide s lit) (PKey.lcw (markFixedLiteral_pk s lit))

theorem assign_stop (s : Solver) (probing : Bool) (level : UInt32) (binary : Bool) (lit : Lit) (reason : UInt32) :
    stopFlags (s.assign probing level binary lit reason) = stopFlags s := by
  unfold Solver.assign
  split
  · exact markFixedLiteral_stop s lit
  · rfl

theorem backtrack_stop (s : Solver) (l : UInt32) : stopFlags (s.backtrackWithoutUpdatingPhases l) = stopFlags s :=
  stop_of_anaSide (backtrack_anaSide s l) (PKey.lcw (backtrackWithoutUpdatingPhases_pk s l))

theorem internalAssume_stop (s : Solver) (lit : Lit) : stopFlags (s.internalAssume lit) = stopFlags s := by
  have e : s.internalAssume lit = (({ s with level := s.level + 1 } : Solver).pushFrame lit).assign
      (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing
      ({ s with level := s.level + 1 } : Solver).level false lit DECISION_REASON := rfl
  rw [e, assign_stop]; rfl

/-! #### Propagation -/

theorem propLoop_stop (ignore : Option Ref) (beyond probing jump : Bool) (level : UInt32) (notLit : Lit) :
    ∀ (ws : WVec) (p q : Nat) (a : Asg) (arena : Arena) (delayed : U32Vec) (s : Solver) (ticks : UInt64)
      (res : Option CRef),
    stopFlags (propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res).s = stopFlags s := by
  intro ws p q a arena delayed s ticks res
  fun_induction propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res
  all_goals first
    | rfl
    | (rename_i ih; rw [ih]; done)
    | (rename_i ih; rw [ih]; rfl)
    | (rename_i ih; rw [ih]; dsimp (config := {zetaDelta := true}) only; split <;>
        first | rfl | exact markFixedLiteral_stop _ _)

theorem propagateLiteral_stop (s : Solver) (ig : Option Ref) (b : Bool) (lit : Lit) :
    stopFlags (s.propagateLiteral ig b lit).1 = stopFlags s := by
  unfold propagateLiteral
  dsimp only
  exact propLoop_stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem propagateTrailLoop_stop (bound : Nat) (ignore : Option Ref) : ∀ (s : Solver) (i : Nat),
    stopFlags (propagateTrailLoopG bound ignore s i).1 = stopFlags s := by
  intro s i
  fun_induction propagateTrailLoopG bound ignore s i with
  | case1 s i hi lit s' res hpl hs => rw [← propagateLiteral_stop s ignore false lit, hpl]
  | case2 s i hi lit s' res hpl hs ih => rw [ih, ← propagateLiteral_stop s ignore false lit, hpl]
  | case3 => rfl

theorem updateConflictsAndTrail_stop (s : Solver) (c : Option CRef) (f cc : Bool) :
    stopFlags (s.updateConflictsAndTrail c f cc) = stopFlags s := by
  unfold updateConflictsAndTrail
  split
  · dsimp only; split <;> (try split) <;> (try split) <;> rfl
  · split <;> rfl

theorem probingProp_stop (s : Solver) (ignore : Option Ref) (flush : Bool) :
    stopFlags (s.probingPropagateG ignore flush).1 = stopFlags s := by
  unfold probingPropagateG
  dsimp only
  have h := propagateTrailLoop_stop s.vars.toNat ignore { s with ticks := 0 } s.propagate
  generalize propagateTrailLoopG s.vars.toNat ignore { s with ticks := 0 } s.propagate = R at h ⊢
  obtain ⟨u, c, i⟩ := R
  dsimp only
  rw [updateConflictsAndTrail_stop]; exact h

/-! #### The failed-literal analysis -/

theorem failedInit_stop (c : CRef) (nf : Lit) (size : Nat) : ∀ (s : Solver) (i u : Nat),
    stopFlags (s.failedInit c nf size i u).2.2 = stopFlags s := by
  intro s i u
  fun_induction failedInit s c nf size i u
  all_goals first | rfl | (rename_i ih; rw [ih]; rfl) | (rename_i ih; exact ih)

theorem failedLarge_stop (lit unit nf : Lit) (ref : Ref) (n : Nat) : ∀ (s : Solver) (j u : Nat),
    stopFlags (s.failedLarge lit unit nf ref j n u).2.2 = stopFlags s := by
  intro s j u
  fun_induction failedLarge s lit unit nf ref j n u
  all_goals first | rfl | (rename_i ih; rw [ih]; rfl) | (rename_i ih; exact ih)

theorem failedResolve_stop (s : Solver) (nf lit : Lit) (u : Nat) (unit : Lit) :
    stopFlags (resState (s.failedResolve nf lit u unit)) = stopFlags s := by
  unfold failedResolve
  dsimp only
  split
  · split
    · rfl
    · split <;> rfl
  · have := failedLarge_stop lit unit nf (s.reasonIdx (IDX lit)) (s.arena.size (s.reasonIdx (IDX lit))).toNat s 0 u
    generalize s.failedLarge lit unit nf (s.reasonIdx (IDX lit)) 0 (s.arena.size (s.reasonIdx (IDX lit))).toNat u = R at this ⊢
    obtain ⟨stop, u', r⟩ := R
    dsimp only at this ⊢
    split <;> exact this

theorem failedStep_stop (s : Solver) (nf : Lit) (p u : Nat) (unit : Lit) :
    stopFlags (resState (s.failedStep nf p u unit)) = stopFlags s := by
  unfold failedStep
  dsimp only
  split
  · exact failedResolve_stop _ _ _ _ _
  · exact failedResolve_stop _ _ _ _ _

theorem failedWalk_stop (nf : Lit) : ∀ (s : Solver) (t u : Nat) (unit : Lit),
    stopFlags (s.failedWalk nf t u unit) = stopFlags s := by
  intro s t u unit
  fun_induction failedWalk s nf t u unit with
  | case1 => rfl
  | case2 s t u unit p hp s' hs =>
    have := failedStep_stop s nf p u unit
    rw [hs] at this; exact this
  | case3 s t u unit p hp s' u' unit' hs ih =>
    have := failedStep_stop s nf p u unit
    rw [hs] at this; rw [ih]; exact this

theorem failedCollect_stop (s : Solver) (c : CRef) (nf : Lit) :
    stopFlags (s.failedCollect c nf) = stopFlags s := by
  unfold failedCollect
  have := failedInit_stop c nf (s.crefSize c) s 0 0
  generalize s.failedInit c nf (s.crefSize c) 0 0 = R at this ⊢
  obtain ⟨done, u, r⟩ := R
  dsimp only at this ⊢
  split
  · exact this
  · rw [failedWalk_stop]; exact this

theorem learnUnits_stop (n : Nat) : ∀ (s : Solver) (i : Nat), stopFlags (s.learnUnits i n) = stopFlags s := by
  intro s i
  fun_induction learnUnits s i n
  all_goals first
    | rfl
    | (rename_i ih; rw [ih]; exact assign_stop _ _ _ _ _ _)

theorem failedLearn_stop (s : Solver) : stopFlags s.failedLearn = stopFlags s := by
  unfold failedLearn
  dsimp only
  have h1 : stopFlags (if !s.probing then s.updateLearned 0 1 else s) = stopFlags s := by
    split
    · exact stop_of_anaSide (updateLearned_quiet s 0 1).ana
        (by unfold updateLearned modifyAverages; dsimp only; split <;> rfl)
    · rfl
  generalize (if !s.probing then s.updateLearned 0 1 else s) = s1 at h1
  have h2 : stopFlags (s1.backtrackWithoutUpdatingPhases 0) = stopFlags s1 := backtrack_stop s1 0
  generalize s1.backtrackWithoutUpdatingPhases 0 = s2 at h2
  have h3 := learnUnits_stop s2.clause.size s2 0
  generalize s2.learnUnits 0 s2.clause.size = s3 at h3
  split <;> (show stopFlags s3 = stopFlags s; rw [h3, h2, h1])

theorem analyzeFailedLiteral_stop (s : Solver) (c : CRef) :
    stopFlags (s.analyzeFailedLiteral c) = stopFlags s := by
  unfold analyzeFailedLiteral failedFinish
  rw [failedLearn_stop]
  exact failedCollect_stop s c _

theorem clearBitsUp_lcw (v : U32Vec) (b : UInt8) (n : Nat) : ∀ (s : Solver) (i : Nat),
    (s.clearBitsUp v b i n).largeClausesWatchedAfterBinaryClauses = s.largeClausesWatchedAfterBinaryClauses := by
  intro s i
  fun_induction clearBitsUp s v b i n with
  | case1 s i h ih => exact ih
  | case2 => rfl

theorem finishAnalysis_lcw (s : Solver) :
    s.finishAnalysisP.largeClausesWatchedAfterBinaryClauses = s.largeClausesWatchedAfterBinaryClauses := by
  unfold finishAnalysisP
  split
  · have hq : (if (!s.probing && s.options.bump != 0) = true then s.bumpAnalyzedP else s).largeClausesWatchedAfterBinaryClauses =
        s.largeClausesWatchedAfterBinaryClauses := by
      split
      · rcases bumpAnalyzed_cases s with ⟨q, e⟩ | ⟨h, f, e⟩ <;> rw [e]
      · rfl
    generalize (if (!s.probing && s.options.bump != 0) = true then s.bumpAnalyzedP else s) = s1 at hq
    unfold resetOnlyAnalyzedLiterals
    show (s1.clearBitsUp s1.analyzed ABits.analyzed 0 s1.analyzed.size).largeClausesWatchedAfterBinaryClauses = _
    rw [clearBitsUp_lcw, hq]
  · rfl

theorem finishAnalysis_stop (s : Solver) : stopFlags s.finishAnalysisP = stopFlags s := by
  apply stop_of_anaSide22 _ (finishAnalysis_lcw s)
  unfold finishAnalysisP
  split
  · have hq : anaSide (if (!s.probing && s.options.bump != 0) = true then s.bumpAnalyzedP else s) = anaSide s := by
      split
      · exact (bumpAnalyzed_frame s).2.1
      · rfl
    generalize (if (!s.probing && s.options.bump != 0) = true then s.bumpAnalyzedP else s) = s1 at hq
    have := (clearBitsUp_gen s1.analyzed ABits.analyzed anaBit_analyzed s1.analyzed.size s1 0).2.1
    show (anaSide (s1.clearBitsUp s1.analyzed ABits.analyzed 0 s1.analyzed.size)).2.2 = _
    rw [this, hq]
  · rfl

/-! #### The analysis on decision level one -/

/-- On decision level one with the trail in level order, the conflict level is not the root
  level: the conflict has a literal above the root (`conflict_level1_other`). -/
theorem oneLiteral_level1_cl {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (h : CPre Φ s c) (hW : WiAll s)
    (h1 : s.level = 1) (hE : LvlExact s) : (s.oneLiteralOnConflictLevel c).2.1 ≠ 0 := by
  have hs := h.inv
  have hsz := crefSize_pos hs.ws h.conflict
  have hall : ∀ k, k < s.crefSize c → s.level' (s.crefLit c k) ≤ s.level := by
    intro k hk
    have := isFalse_lvl_le hs (ConflictOK.lit_false h.conflict hk)
    rw [UInt32.le_iff_toNat_le]; unfold level'; unfold lvl at this; exact this
  obtain ⟨-, hmax⟩ := conflictLevelLoop_spec s c (s.crefSize c) h.levelLt hall 0 INVALID_LEVEL
    INVALID_LEVEL 0 INVALID_LIT (Nat.zero_le _) (Or.inl ⟨rfl, rfl⟩) (by omega)
  obtain ⟨k, hk, -, hlv⟩ := conflict_level1_other h hW h1 hE INVALID_LIT
  have e : (s.oneLiteralOnConflictLevel c).2.1 =
      (s.conflictLevelLoop c (s.crefSize c) 0 INVALID_LEVEL INVALID_LEVEL 0 INVALID_LIT).2.1 := by
    unfold oneLiteralOnConflictLevel
    dsimp only
    generalize s.conflictLevelLoop c (s.crefSize c) 0 INVALID_LEVEL INVALID_LEVEL 0 INVALID_LIT = R
    obtain ⟨jl, cl, on, fl⟩ := R
    dsimp only
    split
    · rfl
    · generalize (if cl < s.level then s.backtrackAfterConflict cl else s) = s1
      generalize (if s.crefSize c > 2 then (s1.moveHighest c (s.crefSize c) cl 0).moveHighest c (s.crefSize c) cl 1
        else s1) = s2
      split
      · rfl
      · generalize s2.determineNewLevel jl = D
        obtain ⟨nl, s3⟩ := D
        cases c <;> rfl
  rw [e]
  intro h0
  have hle := hmax k hk
  rw [h0] at hle
  apply hlv
  show (s.level' (s.crefLit c k)).toNat = 0
  have := UInt32.le_iff_toNat_le.mp hle
  simp at this; omega

theorem updateTargetAndBestPhases_lcw (t : Solver) :
    t.updateTargetAndBestPhases.largeClausesWatchedAfterBinaryClauses = t.largeClausesWatchedAfterBinaryClauses := by
  unfold updateTargetAndBestPhases
  split
  · rfl
  · dsimp only
    repeat' split
    all_goals rfl

theorem backtrackAfterConflict_lcw (s : Solver) (nl : UInt32) :
    (s.backtrackAfterConflict nl).largeClausesWatchedAfterBinaryClauses = s.largeClausesWatchedAfterBinaryClauses := by
  unfold backtrackAfterConflict
  rw [(PKey.lcw (backtrackWithoutUpdatingPhases_pk _ _)), updateTargetAndBestPhases_lcw]
  split
  · exact (PKey.lcw (backtrackWithoutUpdatingPhases_pk _ _))
  · rfl

theorem moveHighest_lcw (s : Solver) (c : CRef) (n : Nat) (cl : UInt32) (i : Nat) :
    (s.moveHighest c n cl i).largeClausesWatchedAfterBinaryClauses = s.largeClausesWatchedAfterBinaryClauses := by
  unfold moveHighest setCrefLit unwatchBlocking watchBlocking modifyWatches
  dsimp only
  repeat' split
  all_goals rfl

theorem oneLiteralOnConflictLevel_lcw (s : Solver) (c : CRef) :
    (s.oneLiteralOnConflictLevel c).2.2.largeClausesWatchedAfterBinaryClauses =
      s.largeClausesWatchedAfterBinaryClauses := by
  unfold oneLiteralOnConflictLevel
  dsimp only
  generalize s.conflictLevelLoop c (s.crefSize c) 0 INVALID_LEVEL INVALID_LEVEL 0 INVALID_LIT = R
  obtain ⟨jl, cl, on, fl⟩ := R
  dsimp only
  split
  · rfl
  · have h1 : (if cl < s.level then s.backtrackAfterConflict cl else s).largeClausesWatchedAfterBinaryClauses =
        s.largeClausesWatchedAfterBinaryClauses := by
      split
      · exact backtrackAfterConflict_lcw s cl
      · rfl
    generalize (if cl < s.level then s.backtrackAfterConflict cl else s) = s1 at h1
    have h2 : (if s.crefSize c > 2 then (s1.moveHighest c (s.crefSize c) cl 0).moveHighest c (s.crefSize c) cl 1
        else s1).largeClausesWatchedAfterBinaryClauses = s.largeClausesWatchedAfterBinaryClauses := by
      split
      · rw [moveHighest_lcw, moveHighest_lcw]; exact h1
      · exact h1
    generalize (if s.crefSize c > 2 then (s1.moveHighest c (s.crefSize c) cl 0).moveHighest c (s.crefSize c) cl 1
      else s1) = s2 at h2
    split
    · exact h2
    · have h3 : (s2.determineNewLevel jl).2.largeClausesWatchedAfterBinaryClauses =
          s2.largeClausesWatchedAfterBinaryClauses := by
        unfold determineNewLevel; dsimp only; split
        · rfl
        · split <;> rfl
      generalize s2.determineNewLevel jl = D at h3
      obtain ⟨nl, s3⟩ := D
      dsimp only at h3 ⊢
      cases c with
      | binConflict =>
        unfold assignBinary; dsimp only
        split <;> (rw [(PKey.lcw (assign_pk _ _ _ _ _ _)), backtrackAfterConflict_lcw, h3, h2])
      | large ref =>
        unfold assignReference
        rw [(PKey.lcw (assign_pk _ _ _ _ _ _)), backtrackAfterConflict_lcw, h3, h2]

/-- One analysis step on decision level one, with the trail in level order: a failed-literal round,
  which keeps the flags. -/
theorem analyzeStep_level1_stop {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (h : AStepPre Φ s c) (hW : WiAll s)
    (h1 : s.level = 1) (hE : LvlExact s) :
    (s.analyzeStepP c).1 = .inl 1 ∧ stopFlags (s.analyzeStepP c).2 = stopFlags s := by
  have hco := oneLiteralOnConflictLevel_spec h.cpre
  have hnf := (oneLiteral_level1 h.cpre hW h1 hE).1
  have hcl := oneLiteral_level1_cl h.cpre hW h1 hE
  have hlc := oneLiteralOnConflictLevel_lcw s c
  unfold analyzeStepP
  generalize s.oneLiteralOnConflictLevel c = R at hco hnf hcl hlc ⊢
  obtain ⟨forced, cl, s1⟩ := R
  dsimp only at hco hnf hcl hlc ⊢
  subst hnf
  rw [ite_eq_right (by simp), ite_eq_right (by simpa using hcl)]
  rcases hco with ⟨_, h0', _⟩ | ⟨hf', _⟩ | ⟨_, hpos, hap, hle⟩
  · exact absurd h0' hcl
  · simp at hf'
  dsimp only at hpos hap hle
  have h1' : cl = 1 := by
    rw [h1] at hle
    have h2 := UInt32.le_iff_toNat_le.mp hle
    simp only [UInt32.toNat_one] at h2 hpos
    exact UInt32.toNat_inj.mp (by simp only [UInt32.toNat_one]; omega)
  rw [ite_eq_left (by simp [h1'])]
  exact ⟨rfl, (finishAnalysis_stop _).trans ((analyzeFailedLiteral_stop s1 c).trans (stop_of_anaSide hap.ana hlc))⟩

/-- The analysis of a conflict on decision level one of a consistent state, with the trail in
  level order, returns `0` and keeps the flags (`kissat_analyze` in `lucky.c`, whose result C
  ignores). -/
theorem analyze_level1_stop {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (h : AStepPre Φ s c) (hW : WiAll s)
    (h1 : s.level = 1) (hE : LvlExact s) (hi : s.inconsistent = false) :
    (s.analyzeP c).1 = 0 ∧ stopFlags (s.analyzeP c).2 = stopFlags s := by
  unfold analyzeP
  rw [ite_eq_right (by simp [hi])]
  have hq : Quiet (if !s.probing then s.updateAnalysisAverages else s) s := by
    split
    · exact (modifyAverages_quiet _ _).trans ((modifyAverages_quiet _ _).trans (modifyAverages_quiet _ _))
    · exact Quiet.refl _
  have hc01 : (if !s.probing then s.updateAnalysisAverages else s).conflictLit0 = s.conflictLit0 ∧
      (if !s.probing then s.updateAnalysisAverages else s).conflictLit1 = s.conflictLit1 := by
    have := hq.ana; simp only [anaSide, Prod.mk.injEq] at this
    exact ⟨this.2.2.2.2.2.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hlw : (if !s.probing then s.updateAnalysisAverages else s).largeClausesWatchedAfterBinaryClauses =
      s.largeClausesWatchedAfterBinaryClauses := by split <;> rfl
  dsimp only
  generalize (if !s.probing then s.updateAnalysisAverages else s) = s1 at hq hc01 hlw ⊢
  have hA1 := hq.astepPre h hc01
  have hl1 : s1.level = 1 := by rw [hq.same.level]; exact h1
  have hE1 : LvlExact s1 := lvlExact_of hE (by rw [hq.same.asg]) hq.same.frameTrail
    (Or.inl (by unfold trailL; rw [hq.same.asg]))
  obtain ⟨hr, hst⟩ := analyzeStep_level1_stop hA1 (hW.of_same hq.same) hl1 hE1
  have hs1 : stopFlags s1 = stopFlags s := stop_of_anaSide hq.ana hlw
  have key : (s1.analyzeLoopP c).1 = 1 ∧ stopFlags (s1.analyzeLoopP c).2 = stopFlags s := by
    rw [analyzeLoopP]
    split
    · rename_i r' t' heq
      rw [heq] at hr hst
      cases hr
      exact ⟨rfl, hst.trans hs1⟩
    · rename_i c' t' heq
      rw [heq] at hr; cases hr
  generalize s1.analyzeLoopP c = R at key ⊢
  obtain ⟨r, t⟩ := R
  dsimp only at key ⊢
  obtain ⟨rfl, k2⟩ := key
  exact ⟨by simp, k2⟩

end Solver
end LeanKissat
