import LeanKissat.Exec.FrameSubst
import LeanKissat.Exec.FrameVivify

/-!
# The scheduling fields along `probe` (`SKey` frames)
-/

namespace LeanKissat
namespace Solver

/-! ### Shared helpers -/

theorem forIn_array_inv {α β : Type} (P : β → Prop) (f : α → β → Id (ForInStep β))
    (hf : ∀ a b, P b → P (f a b).value) (A : Array α) (b : β) (hb : P b) : P (forIn A b f) := by
  rw [← Array.forIn_toList]; exact forIn_list_inv P f hf _ b hb

theorem learnedUnit_sk (s : Solver) (l : Lit) : SKey (s.learnedUnit l) = SKey s :=
  PKey.sk (assign_pk _ _ _ _ _ _)

theorem setVarFlag_sk (s : Solver) (i b : UInt32) (on : Bool) : SKey (s.setVarFlag i b on) = SKey s := rfl

theorem probingPropagate_sk (s : Solver) (ig : Option Ref) (f : Bool) :
    SKey (s.probingPropagate ig f).1 = SKey s := PKey.sk (probingPropagate_pk s ig f)

theorem clearBitsUp_sk (v : U32Vec) (b : UInt8) (n : Nat) : ∀ (s : Solver) (i : Nat),
    SKey (s.clearBitsUp v b i n) = SKey s := by
  intro s i
  fun_induction clearBitsUp s v b i n with
  | case1 s i h ih => exact ih
  | case2 => rfl

theorem resetOnlyAnalyzedLiterals_sk (s : Solver) : SKey s.resetOnlyAnalyzedLiterals = SKey s := by
  unfold resetOnlyAnalyzedLiterals; exact clearBitsUp_sk _ _ _ _ _

/-! ### `backbone.c` -/

theorem keepBackboneCandidates_sk (s : Solver) (c : Array Lit) : SKey (s.keepBackboneCandidates c) = SKey s := by
  unfold keepBackboneCandidates
  refine id_bind_inv (Q := fun _ => True) (P := fun r => SKey r = SKey s) trivial ?_
  intro R _
  dsimp only
  split
  · rfl
  split
  · rfl
  refine id_bind_inv (Q := fun t => SKey t = SKey s) (P := fun r => SKey r = SKey s) ?_ (fun _ h => h)
  apply forIn_array_inv (fun t => SKey t = SKey s) _ ?_ _ _ rfl
  intro a b hb
  split
  · exact hb
  · exact hb

theorem backboneAssign_sk (s : Solver) (l : Lit) (r : UInt32) : SKey (s.backboneAssign l r) = SKey s := rfl

theorem backbonePropLoop_sk (se : Bool) (ws : WVec) (lit : Lit) : ∀ (p : Nat) (s : Solver),
    SKey (backbonePropLoop se ws lit p s).1 = SKey s := by
  intro p s
  fun_induction backbonePropLoop se ws lit p s
  all_goals first
    | rfl
    | (rename_i ih; exact ih)

theorem backbonePropagateLiteral_sk (s : Solver) (se : Bool) (lit : Lit) :
    SKey (s.backbonePropagateLiteral se lit).1 = SKey s := by
  unfold backbonePropagateLiteral
  have h := backbonePropLoop_sk se (s.watchesOf (NOT lit)) lit 0 s
  generalize backbonePropLoop se (s.watchesOf (NOT lit)) lit 0 s = R at h ⊢
  obtain ⟨u, c, t⟩ := R
  dsimp only at h ⊢
  cases c with
  | none => exact h
  | some p => obtain ⟨a, b⟩ := p; exact h

theorem backbonePropagateLoop_sk (se : Bool) : ∀ (fuel i : Nat) (s : Solver),
    SKey (backbonePropagateLoop se i s fuel).1 = SKey s := by
  intro fuel
  induction fuel with
  | zero => intro i s; rfl
  | succ n ih =>
    intro i s
    unfold backbonePropagateLoop
    split
    · have h := backbonePropagateLiteral_sk s se (s.asg.trail.get! i)
      generalize s.backbonePropagateLiteral se (s.asg.trail.get! i) = R at h ⊢
      obtain ⟨u, c⟩ := R
      dsimp only at h ⊢
      split
      · exact h
      · exact (ih _ _).trans h
    · rfl

theorem backbonePropagate_sk (s : Solver) : SKey s.backbonePropagate.1 = SKey s := by
  unfold backbonePropagate
  have h := backbonePropagateLoop_sk s.largeClausesWatchedAfterBinaryClauses (s.vars.toNat + 1) s.propagate
    { s with ticks := 0 }
  dsimp only
  generalize backbonePropagateLoop s.largeClausesWatchedAfterBinaryClauses s.propagate { s with ticks := 0 }
    (s.vars.toNat + 1) = R at h ⊢
  obtain ⟨u, c, i⟩ := R
  exact h

theorem backboneBacktrack_sk (s : Solver) (sv : Nat) (l : UInt32) : SKey (s.backboneBacktrack sv l) = SKey s := rfl

theorem backboneAnalyzeLoop_sk : ∀ (t : Nat) (s : Solver), SKey (s.backboneAnalyzeLoop t).1 = SKey s := by
  intro t
  induction t with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    unfold backboneAnalyzeLoop
    dsimp only
    split
    · exact ih _
    · split
      · rfl
      · split
        · exact ih _
        · exact resetOnlyAnalyzedLiterals_sk _

theorem backboneAnalyze_sk (s : Solver) : SKey s.backboneAnalyze.1 = SKey s := by
  unfold backboneAnalyze; exact backboneAnalyzeLoop_sk _ _

theorem backboneCandLoop_sk (cands : Array Lit) (tl : UInt64) (i : Nat) (kept : Array Lit) (failed : Nat)
    (units : Array Lit) (s : Solver) : SKey (backboneCandLoop cands tl i kept failed units s).s = SKey s := by
  have hv : ∀ (t : Solver) (l : UInt32), SKey { t with level := l } = SKey t := fun _ _ => rfl
  have hn : ∀ (t : Solver), SKey { t with notPorted := true } = SKey t := fun _ => rfl
  unfold backboneCandLoop
  split
  · dsimp only
    split
    · exact backboneCandLoop_sk cands tl _ _ _ _ _
    split
    · split
      · exact backboneCandLoop_sk cands tl _ _ _ _ _
      · exact backboneCandLoop_sk cands tl _ _ _ _ _
    split
    · rfl
    repeat' split
    all_goals first
      | (simp only [backbonePropagate_sk, backboneAssign_sk, backboneBacktrack_sk, backboneAnalyze_sk, hv, hn]; done)
      | (refine (backboneCandLoop_sk cands tl _ _ _ _ _).trans ?_
         simp only [backbonePropagate_sk, backboneAssign_sk, backboneBacktrack_sk, backboneAnalyze_sk, hv])
  · rfl
termination_by cands.size - i

theorem flushBackboneCandidates_sk (s : Solver) (c : Array Lit) :
    SKey (s.flushBackboneCandidates c).1 = SKey s := by
  unfold flushBackboneCandidates
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun r : Solver × Array Lit => SKey r.1 = SKey s)
    (P := fun r : Solver × Array Lit => SKey r.1 = SKey s) ?_ ?_
  · apply forIn_array_inv (fun r : Solver × Array Lit => SKey r.1 = SKey s) _ ?_ _ _ rfl
    intro a b hb
    split
    · exact hb
    · exact hb
  intro r h; exact h

theorem learnBackboneUnits_sk (units : Array Lit) (n : Nat) : ∀ (s : Solver) (i : Nat),
    SKey (learnBackboneUnits units s i n) = SKey s := by
  intro s i
  fun_induction learnBackboneUnits units s i n with
  | case1 s i h ih => rw [ih, learnedUnit_sk]
  | case2 => rfl

theorem backboneRounds_sk (tl : UInt64) (rl : Nat) (round : Nat) (cands : Array Lit) (failed : Nat)
    (units : Array Lit) (s : Solver) : SKey (backboneRounds tl rl round cands failed units s).1 = SKey s := by
  unfold backboneRounds
  split
  · rfl
  split
  · rfl
  split
  · rfl
  have h1 := backboneCandLoop_sk cands tl 0 #[] failed units s
  generalize backboneCandLoop cands tl 0 #[] failed units s = r at h1 ⊢
  dsimp only
  split
  · exact h1
  have h2 : SKey (if r.inconsistent == INVALID_LIT then flushBackboneCandidates r.s r.cands
      else (r.s, r.cands)).1 = SKey s := by
    split
    · rw [flushBackboneCandidates_sk]; exact h1
    · exact h1
  generalize (if r.inconsistent == INVALID_LIT then flushBackboneCandidates r.s r.cands
      else (r.s, r.cands)) = Q at h2 ⊢
  obtain ⟨u, cs⟩ := Q
  dsimp only at h2 ⊢
  have h3 : SKey (if u.asg.trail.size != 0 then u.backboneBacktrack 0 0 else u) = SKey s := by
    split
    · exact h2
    · exact h2
  generalize (if u.asg.trail.size != 0 then u.backboneBacktrack 0 0 else u) = v at h3 ⊢
  repeat' split
  all_goals first
    | (simp only [probingPropagate_sk, learnBackboneUnits_sk, h3]; done)
    | (refine (backboneRounds_sk tl rl _ _ _ _ _).trans ?_
       simp only [probingPropagate_sk, learnBackboneUnits_sk, h3])
termination_by rl - round

theorem computeBackbone_sk (s : Solver) : SKey s.computeBackbone = SKey s := by
  unfold computeBackbone
  dsimp only
  have h1 := backboneRounds_sk (s.effortLimit s.stats.backbone_ticks s.options.backboneeffort)
    (min (s.options.backbonerounds * s.stats.backbone_computations.toNat) s.options.backbonemaxrounds) 0
    s.scheduleBackboneCandidates 0 #[] s
  generalize backboneRounds _ _ _ _ _ _ _ = R at h1 ⊢
  obtain ⟨u, cs, inc⟩ := R
  dsimp only at h1 ⊢
  split
  · exact h1
  have h2 : SKey (if inc != INVALID_LIT && !u.inconsistent then
      ((u.learnedUnit inc).probingPropagate none true).1 else u) = SKey s := by
    split
    · rw [probingPropagate_sk, learnedUnit_sk]; exact h1
    · exact h1
  generalize (if inc != INVALID_LIT && !u.inconsistent then
      ((u.learnedUnit inc).probingPropagate none true).1 else u) = v at h2 ⊢
  split
  · exact h2
  · rw [keepBackboneCandidates_sk]; exact h2

theorem binaryClausesBackbone_sk (s : Solver) : SKey s.binaryClausesBackbone = SKey s := by
  unfold binaryClausesBackbone
  split
  · rfl
  split
  · rfl
  split
  · rfl
  · exact computeBackbone_sk _

/-! ### `transitive.c` -/

theorem prioritizeBinaries_sk (s : Solver) : SKey s.prioritizeBinaries = SKey s := by
  unfold prioritizeBinaries; rfl

theorem transitiveWatchLoop_sk (src dst notLit : Lit) (pi : Nat) (ws : WVec) : ∀ (j : Nat) (s : Solver),
    SKey (transitiveWatchLoop src dst notLit pi ws j s).1 = SKey s := by
  intro j s
  fun_induction transitiveWatchLoop src dst notLit pi ws j s
  all_goals first
    | rfl
    | (rename_i ih; exact ih)

theorem transitivePropLoop_sk (src dst : Lit) (pi : Nat) : ∀ (fuel i : Nat) (ticks : UInt64) (s : Solver),
    SKey (transitivePropLoop src dst pi i ticks s fuel).1 = SKey s := by
  intro fuel
  induction fuel with
  | zero => intro i ticks s; rfl
  | succ n ih =>
    intro i ticks s
    unfold transitivePropLoop
    split
    · dsimp only
      have h := transitiveWatchLoop_sk src dst (NOT (s.asg.trail.get! i)) pi (s.watchesOf (NOT (s.asg.trail.get! i))) 0 s
      generalize transitiveWatchLoop _ _ _ _ _ _ _ = R at h ⊢
      obtain ⟨u, r⟩ := R
      dsimp only at h ⊢
      split
      · exact (ih _ _ _).trans h
      · exact h
    · rfl

theorem transitiveProbe_sk (src dst : Lit) (pi : Nat) (s : Solver) :
    SKey (transitiveProbe src dst pi s).1 = SKey s := by
  unfold transitiveProbe transitiveProbeEnd
  dsimp only
  have h := transitivePropLoop_sk src dst pi ((transitiveProbeStart src s).vars.toNat + 1)
    (transitiveProbeStart src s).propagate 0 (transitiveProbeStart src s)
  generalize transitivePropLoop _ _ _ _ _ _ _ = R at h ⊢
  obtain ⟨u, r, i, t⟩ := R
  exact h

theorem transitiveRemove_sk (src dst : Lit) (pi : Nat) (s : Solver) :
    SKey (transitiveRemove src dst pi s) = SKey s := by
  unfold transitiveRemove
  exact deleteBinary_sk _ _ _

theorem transitiveSrcLoop_sk (src : Lit) (limit : UInt64) (n : Nat) (pi reduced : Nat) (s : Solver) :
    SKey (transitiveSrcLoop src limit n pi reduced s).s = SKey s := by
  unfold transitiveSrcLoop
  split
  · dsimp only
    split
    · rfl
    split
    · exact transitiveSrcLoop_sk src limit n _ _ _
    split
    · exact transitiveSrcLoop_sk src limit n _ _ _
    have h := transitiveProbe_sk src (watchLit ((s.watchesOf src).get! pi)) pi s
    generalize transitiveProbe _ _ _ _ = R at h ⊢
    obtain ⟨u, r⟩ := R
    dsimp only at h ⊢
    have h2 : SKey (if r == .transitive then (transitiveRemove src (watchLit ((s.watchesOf src).get! pi)) pi u,
        reduced + 1) else (u, reduced)).1 = SKey s := by
      split
      · rw [transitiveRemove_sk]; exact h
      · exact h
    generalize (if r == .transitive then (transitiveRemove src (watchLit ((s.watchesOf src).get! pi)) pi u,
        reduced + 1) else (u, reduced)) = Q at h2 ⊢
    obtain ⟨v, rd⟩ := Q
    dsimp only at h2 ⊢
    split
    · exact h2
    split
    · exact h2
    · exact (transitiveSrcLoop_sk src limit n _ _ _).trans h2
  · rfl
termination_by n - pi

theorem transitiveReduce_sk (s : Solver) (src : Lit) (limit : UInt64) :
    SKey (s.transitiveReduce src limit).1 = SKey s := by
  unfold transitiveReduce
  dsimp only
  have h := transitiveSrcLoop_sk src limit ((transitiveReduceTicks s src).watchesOf src).size 0 0
    (transitiveReduceTicks s src)
  generalize transitiveSrcLoop _ _ _ _ _ _ = r at h ⊢
  have h2 : SKey (if r.reduced != 0 then r.s.modifyWatches src dropIllegalWatches else r.s) = SKey s := by
    split <;> exact h
  generalize (if r.reduced != 0 then r.s.modifyWatches src dropIllegalWatches else r.s) = u at h2 ⊢
  split
  · dsimp only; rw [probingPropagate_sk, learnedUnit_sk]; exact h2
  · exact h2

theorem transitiveSign_sk (limit : UInt64) (idx : UInt32) (sign : Nat) (s : Solver) :
    SKey (transitiveProbeLoop.transitiveSign limit idx sign s).1 = SKey s := by
  unfold transitiveProbeLoop.transitiveSign
  split
  · dsimp only
    split
    · exact transitiveSign_sk limit idx _ _
    have h := transitiveReduce_sk s (2 * idx + UInt32.ofNat sign) limit
    generalize s.transitiveReduce _ _ = R at h ⊢
    obtain ⟨u, b⟩ := R
    dsimp only at h ⊢
    split
    · exact h
    · exact (transitiveSign_sk limit idx _ _).trans h
  · rfl
termination_by 2 - sign

theorem transitiveProbeLoop_sk (limit : UInt64) (probes : Array UInt32) (s : Solver) :
    SKey (transitiveProbeLoop limit probes s).1 = SKey s := by
  unfold transitiveProbeLoop
  split
  · rfl
  dsimp only
  split
  · exact transitiveProbeLoop_sk limit _ _
  have h := transitiveSign_sk limit probes.back! 0 (s.setVarFlag probes.back! VarFlags.transitive false)
  generalize transitiveProbeLoop.transitiveSign _ _ _ _ = R at h ⊢
  obtain ⟨u, b⟩ := R
  dsimp only at h ⊢
  split
  · exact h
  · exact (transitiveProbeLoop_sk limit _ _).trans h
termination_by probes.size
decreasing_by all_goals (simp [Array.size_pop]; omega)

theorem transitiveReduction_sk (s : Solver) : SKey s.transitiveReduction = SKey s := by
  unfold transitiveReduction
  split
  · rfl
  split
  · rfl
  split
  · rfl
  dsimp only
  have h := transitiveProbeLoop_sk (s.prioritizeBinaries.effortLimit s.prioritizeBinaries.stats.transitive_ticks
    s.prioritizeBinaries.options.transitiveeffort) s.prioritizeBinaries.scheduleTransitive s.prioritizeBinaries
  rw [prioritizeBinaries_sk] at h
  generalize transitiveProbeLoop _ _ _ = R at h ⊢
  obtain ⟨u, ps⟩ := R
  dsimp only at h ⊢
  split
  · exact h
  · dsimp only [Id.run]
    apply forIn_array_inv (fun t => SKey t = SKey s) _ ?_ _ _ h
    intro a b hb; exact hb

/-! ### Entries and rounds -/

theorem congruenceEntry_sk (s : Solver) : SKey s.congruenceEntry = SKey s := by
  unfold congruenceEntry; dsimp only
  repeat' split
  all_goals rfl

theorem sweepEntry_sk (s : Solver) : SKey s.sweepEntry = SKey s := by
  unfold sweepEntry; dsimp only
  repeat' split
  all_goals rfl

theorem factorEntry_sk (s : Solver) : SKey s.factorEntry = SKey s := by
  unfold factorEntry
  repeat' split
  all_goals rfl

theorem unlessNP_sk {f : Solver → Solver} (hf : ∀ t, SKey (f t) = SKey t) (s : Solver) :
    SKey (unlessNP f s) = SKey s := by
  unfold unlessNP; split
  · rfl
  · exact hf s

theorem probeRound_sk (s : Solver) :
    SKey s.probeRound = SKey s := by
  unfold probeRound
  simp only [unlessNP_sk (fun t => congrArg Prod.fst (bpft_tk t)), unlessNP_sk congruenceEntry_sk,
    unlessNP_sk (substitute_sk false), unlessNP_sk binaryClausesBackbone_sk, unlessNP_sk vivify_sk,
    unlessNP_sk sweepEntry_sk, unlessNP_sk transitiveReduction_sk, unlessNP_sk factorEntry_sk]

theorem probeRounds_sk (mr : Nat) : ∀ (s : Solver) (round : Nat),
    SKey (s.probeRounds round mr) = SKey s := by
  intro s round
  fun_induction probeRounds s round mr
  all_goals first
    | rfl
    | exact probeRound_sk _
    | (rename_i ih; exact ih.trans (probeRound_sk _))

/-! ### Progress of `probe` -/

theorem probe_prog (s : Solver) (h : LoopInv s)
    (hr : s.probingP = true) (_h0 : s.probe.1 = 0) (hf : ¬ Flagged s.probe.2)
    (hc : s.probe.2.inconsistent = false) : Prog s s.probe.2 := by
  obtain ⟨_, _, o, ho⟩ := h
  have hlt : s.limits.probeConflicts < s.nConflicts := by
    unfold probingP at hr
    split at hr
    · simp at hr
    split at hr
    · simp at hr
    simpa using hr
  unfold probe at hf hc ⊢
  have h2 : SKey (probeRounds s.probeStart 0 s.options.proberounds) = SKey s :=
    (probeRounds_sk _ _ _).trans rfl
  generalize probeRounds s.probeStart 0 s.options.proberounds = s2 at h2 hf hc ⊢
  have h3 : SKey s2.classify = SKey s := by unfold classify; dsimp only; split <;> exact h2
  unfold probeFinish at hf hc ⊢
  generalize s2.classify = s3 at h3 hf hc ⊢
  dsimp only at hf hc ⊢
  generalize hX : s3.updateProbeLimit = X at hf hc ⊢
  have hf' : ¬ Flagged X := hf
  have hP : Prog s X → Prog s { { X with last := { X.last with ticksProbe := X.stats.search_ticks } } with
      probing := false } := id
  apply hP
  clear hP hf
  have hi3 : s3.inconsistent = false := by
    cases hi : s3.inconsistent
    · rfl
    · unfold updateProbeLimit at hX; rw [hi] at hX; simp only [↓reduceIte] at hX; rw [← hX, hi] at hc
      exact hc
  subst hX
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := SKey.fields h3
  have hm1 : 1 ≤ (UInt64.ofNat s3.options.probeint).toNat := by
    rw [e1, ho, ofNat_toNat_of_lt _ (by have := clampOpt_le o.probeint 2 2147483647 (by omega); simp [Options.clamp]; omega)]
    have := clampOpt_ge o.probeint 2 2147483647 (by omega); simp [Options.clamp]; omega
  unfold updateProbeLimit at hf' ⊢
  rw [hi3] at hf' ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hf' ⊢
  have hd := updateConflictLimitDelta_ge s3 s3.options.probeint s3.stats.probings (kNlogpown · 1) true
    (UInt64.ofNat s3.options.probeint)
  generalize s3.updateConflictLimitDelta s3.options.probeint s3.stats.probings (kNlogpown · 1) true
    (UInt64.ofNat s3.options.probeint) = d at hd hf' ⊢
  have hno : (s3.conflictsPlus d).2.overflowed = false := by
    cases hov : (s3.conflictsPlus d).2.overflowed
    · rfl
    · exact absurd (Or.inl hov) hf'
  obtain ⟨c1, c2⟩ := limit_update hm1 hd hno
  generalize s3.conflictsPlus d = R at c1 c2 ⊢
  obtain ⟨lim, s4⟩ := R
  dsimp only at c1 c2 ⊢
  subst c1
  refine ⟨e1, fun hcc => budget_lt_of_rest ?_⟩
  change s4.nConflicts = s.nConflicts at hcc
  unfold budgetRest budgetOther modeTerm restartTerm
  simp only
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e11, hcc]
  have h1 : Decidable.decide (lim < s.nConflicts) = false := by
    simp only [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, Nat.not_lt]
    simp only [UInt64.lt_iff_toNat_lt] at c2; rw [← hcc]; omega
  have h2 : Decidable.decide (s.limits.probeConflicts < s.nConflicts) = true := by simpa using hlt
  simp only [h1, h2, ind, Bool.false_eq_true, ↓reduceIte]
  omega

end Solver
end LeanKissat
