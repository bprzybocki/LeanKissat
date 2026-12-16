import LeanKissat.Exec.FrameSubst
import LeanKissat.Exec.FrameVivify
import LeanKissat.Exec.FrameFactor
import LeanKissat.Exec.FrameSweep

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
    SKey (s.probingPropagateG ig f).1 = SKey s := PKey.sk (probingPropagate_pk s ig f)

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

theorem backbonePropagateLoop_sk (se : Bool) (i : Nat) (s : Solver) (h : BinOK s) :
    SKey (backbonePropagateLoop se i s h).1 = SKey s := by
  rw [backbonePropagateLoop]
  split
  · dsimp only
    split
    · exact backbonePropagateLiteral_sk s se _
    · exact (backbonePropagateLoop_sk se (i + 1) _ _).trans (backbonePropagateLiteral_sk s se _)
  · rfl
termination_by s.freeSlots + (s.asg.trail.size - i)
decreasing_by
  have := backbonePropagateLiteral_meas s h se (s.asg.trail.get! i)
  unfold PMeas at this
  omega

theorem backbonePropagate_sk (s : Solver) (h : BinOK s) : SKey (s.backbonePropagate h).1 = SKey s := by
  unfold backbonePropagate
  have hk := backbonePropagateLoop_sk s.largeClausesWatchedAfterBinaryClauses s.propagate
    { s with ticks := 0 } (h.of_frame ⟨rfl, rfl, rfl⟩)
  dsimp only
  generalize backbonePropagateLoop _ _ _ _ = R at hk ⊢
  obtain ⟨u, c, i⟩ := R
  exact hk

theorem backboneBacktrack_sk (s : Solver) (sv : Nat) (l : UInt32) : SKey (s.backboneBacktrack sv l) = SKey s := rfl

theorem backboneAnalyzeLoop_sk (t : Nat) (s : Solver) (h : BBAnaAt s t) :
    SKey (s.backboneAnalyzeLoop t h).1 = SKey s := by
  rw [backboneAnalyzeLoop]
  dsimp only
  split
  · exact backboneAnalyzeLoop_sk _ _ _
  · split
    · exact backboneAnalyzeLoop_sk _ _ _
    · exact resetOnlyAnalyzedLiterals_sk _
termination_by t
decreasing_by all_goals (have := h.pos; omega)

theorem backboneAnalyze_sk (s : Solver) (h : BBAnaStart s) : SKey (s.backboneAnalyze h).1 = SKey s := by
  unfold backboneAnalyze; exact backboneAnalyzeLoop_sk _ _ _

theorem bbDecide_sk (s : Solver) (probe : Lit) (h : BinOK s) : SKey (bbDecide s probe h).1 = SKey s := by
  unfold bbDecide
  have hv : ∀ (t : Solver) (l : UInt32), SKey { t with level := l } = SKey t := fun _ _ => rfl
  simp only [backbonePropagate_sk, backboneAssign_sk, hv]

theorem bbForced_sk (s : Solver) (saved : Nat) (level : UInt32) (h : BinOK s) (ha : BBAnaStart s) :
    SKey (bbForced s saved level h ha).2.1 = SKey s := by
  unfold bbForced
  simp only [backbonePropagate_sk, backboneAssign_sk, backboneBacktrack_sk, backboneAnalyze_sk]

theorem backboneCandLoop_sk (cands : Array Lit) (tl : UInt64) (i : Nat) (kept : Array Lit) (failed : Nat)
    (units : Array Lit) (s : Solver) (h : BinOK s) (hc : BBCandPre cands s) :
    SKey (backboneCandLoop cands tl i kept failed units s h hc).s = SKey s := by
  unfold backboneCandLoop
  split
  · dsimp only
    split
    · exact backboneCandLoop_sk cands tl _ _ _ _ _ _ _
    split
    · split
      · exact backboneCandLoop_sk cands tl _ _ _ _ _ _ _
      · exact backboneCandLoop_sk cands tl _ _ _ _ _ _ _
    split
    · rfl
    split
    · exact (backboneCandLoop_sk cands tl _ _ _ _ _ _ _).trans (bbDecide_sk _ _ _)
    · split
      · simp only [bbForced_sk, bbDecide_sk]
      · rw [backboneCandLoop_sk]; simp only [bbForced_sk, bbDecide_sk]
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

theorem backboneRoundEnd_sk (failed : Nat) (r : BBRound) : SKey (backboneRoundEndG failed r).1 = SKey r.s := by
  unfold backboneRoundEndG
  have h2 : SKey (if r.inconsistent == INVALID_LIT then flushBackboneCandidates r.s r.cands
      else (r.s, r.cands)).1 = SKey r.s := by
    split
    · rw [flushBackboneCandidates_sk]
    · rfl
  generalize (if r.inconsistent == INVALID_LIT then flushBackboneCandidates r.s r.cands
      else (r.s, r.cands)) = Q at h2 ⊢
  obtain ⟨u, cs⟩ := Q
  dsimp only at h2 ⊢
  have h3 : SKey (if u.asg.trail.size != 0 then u.backboneBacktrack 0 0 else u) = SKey r.s := by
    split
    · exact h2
    · exact h2
  generalize (if u.asg.trail.size != 0 then u.backboneBacktrack 0 0 else u) = v at h3 ⊢
  repeat' split
  all_goals first
    | (simp only [probingPropagate_sk, learnBackboneUnits_sk, h3]; done)

theorem backboneRounds_sk {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooksG K) (tl : UInt64)
    (rl : Nat) (round : Nat) (cands : Array Lit) (failed : Nat) (units : Array Lit) (s : Solver)
    (h : K s cands failed units) : SKey (backboneRoundsG hK tl rl round cands failed units s h).1 = SKey s := by
  rw [backboneRoundsG]
  by_cases c1 : round ≥ rl
  · rw [ite_eq_left c1]
  rw [ite_eq_right c1]
  by_cases c2 : s.stats.backbone_ticks > tl
  · rw [ite_eq_left c2]
  rw [ite_eq_right c2]
  by_cases c3 : s.terminationFlagged = true
  · rw [ite_eq_left c3]
  rw [ite_eq_right c3]
  dsimp only
  have h1 := backboneCandLoop_sk cands tl 0 #[] failed units s (hK.bin h) (hK.ana h)
  have hE := (backboneRoundEnd_sk failed (backboneCandLoop cands tl 0 #[] failed units s (hK.bin h) (hK.ana h))).trans h1
  by_cases hs : (backboneRoundEndG failed (backboneCandLoop cands tl 0 #[] failed units s (hK.bin h)
      (hK.ana h))).2.2 = true
  · rw [dite_eq_left hs]; exact hE
  rw [dite_eq_right hs]
  by_cases hi : ((backboneCandLoop cands tl 0 #[] failed units s (hK.bin h) (hK.ana h)).inconsistent
      != INVALID_LIT) = true
  · rw [dite_eq_left hi]; exact hE
  rw [dite_eq_right hi]
  by_cases he : (backboneRoundEndG failed (backboneCandLoop cands tl 0 #[] failed units s (hK.bin h)
      (hK.ana h))).2.1.isEmpty = true
  · rw [ite_eq_left he]; exact hE
  rw [ite_eq_right he]
  exact (backboneRounds_sk hK tl rl _ _ _ _ _ _).trans hE
termination_by rl - round

theorem computeBackbone_sk {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooksG K) (s : Solver)
    (h : BBStart K s) : SKey (computeBackboneG hK s h) = SKey s := by
  unfold computeBackboneG
  dsimp only
  have h1 := backboneRounds_sk hK (s.effortLimit s.stats.backbone_ticks s.options.backboneeffort)
    (min (UInt64.ofNat s.options.backbonerounds * s.stats.backbone_computations).toNat s.options.backbonemaxrounds) 0
    s.scheduleBackboneCandidates 0 #[] s h
  generalize backboneRoundsG _ _ _ _ _ _ _ _ _ = R at h1 ⊢
  obtain ⟨u, cs, inc⟩ := R
  dsimp only at h1 ⊢
  have h2 : SKey (if inc != INVALID_LIT && !u.inconsistent then
      ((u.learnedUnit inc).probingPropagateG none true).1 else u) = SKey s := by
    split
    · rw [probingPropagate_sk, learnedUnit_sk]; exact h1
    · exact h1
  generalize (if inc != INVALID_LIT && !u.inconsistent then
      ((u.learnedUnit inc).probingPropagateG none true).1 else u) = v at h2 ⊢
  split
  · exact h2
  · rw [keepBackboneCandidates_sk]; exact h2

theorem binaryClausesBackbone_sk {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooksG K) (s : Solver)
    (h : s.inconsistent = false → BBStart K (INC! s backbone_computations)) :
    SKey (binaryClausesBackboneG hK s h) = SKey s := by
  unfold binaryClausesBackboneG
  split
  · rfl
  split
  · rfl
  split
  · rfl
  · exact computeBackbone_sk hK _ _

theorem bbStep_sk {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooksG K) (s : Solver)
    (h : s.notPorted = false → s.inconsistent = false → BBStart K (INC! s backbone_computations)) :
    SKey (bbStepG hK s h) = SKey s := by
  unfold bbStepG
  split
  · rfl
  · exact binaryClausesBackbone_sk hK _ _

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

theorem transitivePropLoop_sk (src dst : Lit) (pi : Nat) (i : Nat) (ticks : UInt32) (s : Solver)
    (h : TBinOK src s) : SKey (transitivePropLoop src dst pi i ticks s h).1 = SKey s := by
  rw [transitivePropLoop]
  split
  · dsimp only
    have hk := transitiveWatchLoop_sk src dst (NOT (s.asg.trail.get! i)) pi (s.watchesOf (NOT (s.asg.trail.get! i))) 0 s
    split
    · exact (transitivePropLoop_sk src dst pi _ _ _ _).trans hk
    · exact hk
  · rfl
termination_by s.freeSlots + (s.asg.trail.size - i)
decreasing_by
  have := transitiveWatchLoop_meas src dst (NOT (s.asg.trail.get! i)) pi (s.watchesOf (NOT (s.asg.trail.get! i))) 0 s
    (h.watch _) h.vsize
  unfold PMeas at this
  omega

theorem transitiveProbe_sk (src dst : Lit) (pi : Nat) (s : Solver) (h : TBinOK src s) :
    SKey (transitiveProbe src dst pi s h).1 = SKey s := by
  unfold transitiveProbe transitiveProbeEnd
  dsimp only
  have hk := transitivePropLoop_sk src dst pi (transitiveProbeStart src s).propagate 0 (transitiveProbeStart src s)
    (h.of_frame (transitiveProbeStart_frame src s))
  generalize transitivePropLoop _ _ _ _ _ _ _ = R at hk ⊢
  obtain ⟨u, r, i, t⟩ := R
  exact hk

theorem transitiveRemove_sk (src dst : Lit) (pi : Nat) (s : Solver) :
    SKey (transitiveRemove src dst pi s) = SKey s := by
  unfold transitiveRemove
  exact deleteBinary_sk _ _ _

theorem transitiveRemoveStep_sk (src dst : Lit) (pi : Nat) (t : Solver) (c : Bool) (rd : Nat) :
    SKey (if c = true then (transitiveRemove src dst pi t, rd + 1) else (t, rd)).1 = SKey t := by
  cases c
  · rfl
  · exact transitiveRemove_sk _ _ _ _

theorem transitiveSrcLoop_sk (src : Lit) (limit : UInt64) (n : Nat) (pi reduced : Nat) (s : Solver)
    (h : TBinOK src s) : SKey (transitiveSrcLoop src limit n pi reduced s h).s = SKey s := by
  rw [transitiveSrcLoop]
  split
  · dsimp only
    split
    · rfl
    split
    · exact transitiveSrcLoop_sk src limit n _ _ _ _
    split
    · exact transitiveSrcLoop_sk src limit n _ _ _ _
    have hp := transitiveProbe_sk src (watchLit ((s.watchesOf src).get! pi)) pi s h
    repeat' split
    all_goals first
      | exact hp
      | exact (transitiveRemove_sk _ _ _ _).trans hp
      | exact (transitiveRemoveStep_sk _ _ _ _ _ _).trans hp
      | exact (transitiveSrcLoop_sk src limit n _ _ _ _).trans hp
      | exact (transitiveSrcLoop_sk src limit n _ _ _ _).trans ((transitiveRemove_sk _ _ _ _).trans hp)
  · rfl
termination_by n - pi

theorem transitiveReduce_sk (s : Solver) (src : Lit) (limit : UInt64) (h : BinOK s) :
    SKey (s.transitiveReduceG src limit h).1 = SKey s := by
  unfold transitiveReduceG
  dsimp only
  have hk := transitiveSrcLoop_sk src limit ((transitiveReduceTicks s src).watchesOf src).size 0 0
    (transitiveReduceTicks s src) ((BinOK.of_frame (t := transitiveReduceTicks s src) h ⟨rfl, rfl, rfl⟩).tbin src)
  generalize transitiveSrcLoop _ _ _ _ _ _ _ = r at hk ⊢
  have h2 : SKey (if r.reduced != 0 then r.s.modifyWatches src dropIllegalWatches else r.s) = SKey s := by
    split <;> exact hk
  generalize (if r.reduced != 0 then r.s.modifyWatches src dropIllegalWatches else r.s) = u at h2 ⊢
  split
  · dsimp only; rw [probingPropagate_sk, learnedUnit_sk]; exact h2
  · exact h2

theorem transitiveSign_sk {K : Solver → Prop} {KS : UInt32 → Solver → Prop} (hT : TRHooksG K KS)
    (limit : UInt64) (idx : UInt32) (sign : Nat) (s : Solver) (h : KS idx s) :
    SKey (transitiveProbeLoopG.transitiveSign hT limit idx sign s h).1 = SKey s := by
  rw [transitiveProbeLoopG.transitiveSign]
  split
  · dsimp only
    split
    · exact transitiveSign_sk hT limit idx _ _ _
    have hk := transitiveReduce_sk s (2 * idx + UInt32.ofNat sign) limit (hT.bin idx s h)
    split
    · exact hk
    · exact (transitiveSign_sk hT limit idx _ _ _).trans hk
  · rfl
termination_by 2 - sign

theorem transitiveProbeLoop_sk {K : Solver → Prop} {KS : UInt32 → Solver → Prop} (hT : TRHooksG K KS)
    (limit : UInt64) (probes : Array UInt32) (s : Solver) (h : K s) :
    SKey (transitiveProbeLoopG hT limit probes s h).1 = SKey s := by
  rw [transitiveProbeLoopG]
  split
  · rfl
  dsimp only
  split
  · exact transitiveProbeLoop_sk hT limit _ _ _
  split
  · exact transitiveSign_sk hT _ _ _ _ _
  · exact (transitiveProbeLoop_sk hT limit _ _ _).trans (transitiveSign_sk hT _ _ _ _ _)
termination_by probes.size
decreasing_by all_goals (simp [Array.size_pop]; omega)

theorem transitiveReduction_sk {K : Solver → Prop} {KS : UInt32 → Solver → Prop} (hT : TRHooksG K KS) (s : Solver)
    (h : s.inconsistent = false → K s.prioritizeBinaries) : SKey (transitiveReductionG hT s h) = SKey s := by
  unfold transitiveReductionG
  split
  · rfl
  split
  · rfl
  split
  · rfl
  rename_i hinc _ _
  dsimp only
  have hk := transitiveProbeLoop_sk hT (s.prioritizeBinaries.effortLimit s.prioritizeBinaries.stats.transitive_ticks
    s.prioritizeBinaries.options.transitiveeffort) s.prioritizeBinaries.scheduleTransitive s.prioritizeBinaries
    (h (by simpa using hinc))
  rw [prioritizeBinaries_sk] at hk
  generalize transitiveProbeLoopG _ _ _ _ _ = R at hk ⊢
  obtain ⟨u, ps⟩ := R
  dsimp only at hk ⊢
  split
  · exact hk
  · dsimp only [Id.run]
    apply forIn_array_inv (fun t => SKey t = SKey s) _ ?_ _ _ hk
    intro a b hb; exact hb

theorem trStep_sk {K : Solver → Prop} {KS : UInt32 → Solver → Prop} (hT : TRHooksG K KS) (s : Solver)
    (h : s.notPorted = false → s.inconsistent = false → K s.prioritizeBinaries) :
    SKey (trStepG hT s h) = SKey s := by
  unfold trStepG
  split
  · rfl
  · exact transitiveReduction_sk hT _ _

/-! ### Entries and rounds -/

theorem congruenceEntry_sk (s : Solver) : SKey s.congruenceEntry.2 = SKey s := by
  unfold congruenceEntry; dsimp only
  repeat' split
  all_goals rfl

theorem swStep_sk (s : Solver) (h : s.notPorted = false → SweepPre s) : SKey (swStep s h) = SKey s := by
  unfold swStep; split
  · rfl
  · exact sweep_sk _ _

theorem facStep_sk (s : Solver) (h : s.notPorted = false → FactorPre s) : SKey (facStep s h) = SKey s := by
  unfold facStep; split
  · rfl
  · exact factor_sk _ _

theorem unlessNP_sk {f : Solver → Solver} (hf : ∀ t, SKey (f t) = SKey t) (s : Solver) :
    SKey (unlessNP f s) = SKey s := by
  unfold unlessNP; split
  · rfl
  · exact hf s

variable {J0 J : Solver → Prop} {Kb : Solver → Array Lit → Nat → Array Lit → Prop} {Kt : Solver → Prop}
  {KSt : UInt32 → Solver → Prop}

theorem probeRound_sk (H : ProbeHooksG J0 J Kb Kt KSt) (s : Solver) (h : J0 s) :
    SKey (probeRoundG H s h) = SKey s := by
  unfold probeRoundG
  simp only [unlessNP_sk (fun t => congrArg Prod.fst (bpft_tk t)), unlessNP_sk congruenceEntry_sk,
    unlessNP_sk (substitute_sk false), bbStep_sk, unlessNP_sk vivify_sk,
    swStep_sk, trStep_sk, facStep_sk]

theorem probeRounds_sk (H : ProbeHooksG J0 J Kb Kt KSt) (mr : Nat) (s : Solver) (h : J0 s) (round : Nat) :
    SKey (probeRoundsG H s h round mr) = SKey s := by
  rw [probeRoundsG]
  split
  · dsimp only
    split
    · exact probeRound_sk H s h
    · exact (probeRounds_sk H mr _ _ _).trans (probeRound_sk H s h)
  · rfl
termination_by mr - round

/-! ### Progress of `probe` -/

theorem probe_prog (H : ProbeHooksG J0 J Kb Kt KSt) (s : Solver) (hj : J0 s.probeStart) (h : LoopInv s)
    (hr : s.probingP = true) (_h0 : (s.probeG H hj).1 = 0) (hf : ¬ Flagged (s.probeG H hj).2)
    (hc : (s.probeG H hj).2.inconsistent = false) : Prog s (s.probeG H hj).2 := by
  obtain ⟨_, _, o, ho⟩ := h
  have hlt : s.limits.probeConflicts < s.nConflicts := by
    unfold probingP at hr
    split at hr
    · simp at hr
    split at hr
    · simp at hr
    simpa using hr
  unfold probeG at hf hc ⊢
  have h2 : SKey (probeRoundsG H s.probeStart hj 0 s.options.proberounds) = SKey s :=
    (probeRounds_sk H _ _ _ _).trans rfl
  generalize probeRoundsG H s.probeStart hj 0 s.options.proberounds = s2 at h2 hf hc ⊢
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
