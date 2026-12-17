import LeanKissat.Proofs.ElimG
import LeanKissat.Proofs.CallGEq

/-!
# The elimination code equals its models

For all certificates, the ports of `Search/ElimDense.lean`, `Search/Forward.lean` and
`Search/Eliminate.lean` compute the same as their models in `Proofs/ElimG.lean`. For the loop of
dense propagation this is where the certificate is used: it bounds the trail by the number of
variables, so the bound `i < vars` of the model never stops the loop early.
-/

namespace LeanKissat
namespace Solver

theorem densePropagateLoop_eqG {K : Solver → Nat → Prop} (hd : DenseHooks K) (bound : Nat) (s : Solver) (i : Nat)
    (hs : K s i) (hb : s.vars.toNat = bound) : densePropagateLoop hd s i hs = densePropagateLoopG bound s i := by
  rw [densePropagateLoop, densePropagateLoopG]
  by_cases h : i < s.asg.trail.size
  · have hib : i < bound := by have := hd.cap s i hs; omega
    rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true (show i < s.asg.trail.size ∧ i < bound from ⟨h, hib⟩))]
    dsimp only
    by_cases hr : (s.densePropagateLiteral (s.asg.trail.get! i)).1 = true
    · rw [dite_eq_left_of_eq_true (eq_true hr)]
      rw [densePropagateLoop_eqG hd bound _ (i + 1) _ (by rw [hd.vars]; exact hb)]
      generalize s.densePropagateLiteral (s.asg.trail.get! i) = q at hr ⊢
      obtain ⟨r1, r2⟩ := q
      simp only at hr
      subst hr
      rfl
    · rw [dite_eq_right_of_eq_false (eq_false hr)]
      generalize s.densePropagateLiteral (s.asg.trail.get! i) = q at hr ⊢
      obtain ⟨r1, r2⟩ := q
      simp only [Bool.not_eq_true] at hr
      subst hr
      rfl
  · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false (fun h' : i < s.asg.trail.size ∧ i < bound => h h'.1))]
termination_by s.vars.toNat - i
decreasing_by
  have := hd.cap s i hs
  have := congrArg UInt32.toNat (hd.vars s (s.asg.trail.get! i))
  omega

theorem densePropagate_eqG {K : Solver → Nat → Prop} (hd : DenseHooks K) (s : Solver) (hs : KAt K s) :
    s.densePropagate hd hs = s.densePropagateG := by
  unfold densePropagate densePropagateG
  simp only [densePropagateLoop_eqG hd s.vars.toNat s s.propagate hs rfl]

theorem flush_eqG {K : Solver → Nat → Prop} (hd : DenseHooks K) (s : Solver) (hs : KAt K s) :
    s.flushUnitsWhileConnected hd hs = s.flushUnitsWhileConnectedG := by
  unfold flushUnitsWhileConnected flushUnitsWhileConnectedG
  simp only [densePropagate_eqG hd s hs]

theorem removeAllDup_eqG {K : Solver → Nat → Prop} {D : Solver → Prop} (hk : DupHooks K D) (s : Solver) (hs : D s) :
    s.removeAllDuplicatedBinaryClauses hk hs = s.removeAllDuplicatedBinaryClausesG := by
  unfold removeAllDuplicatedBinaryClauses removeAllDuplicatedBinaryClausesG
  simp only [flush_eqG]
  rfl

theorem forwardSubsumedClause_eqG {K : Solver → Nat → Prop} {C : Solver → Ref → Prop} (hk : FscHooks K C)
    (s : Solver) (c : Ref) (hc : C s c) (nb : Array Lit) :
    s.forwardSubsumedClause hk c hc nb = s.forwardSubsumedClauseG c nb := by
  unfold forwardSubsumedClause forwardSubsumedClauseG
  simp only [flush_eqG, dite_eq_ite]
  split
  · rename_i m heq; simp only [heq]
  · rename_i m nf u heq; simp only [heq]

theorem fwdCandLoop_eqG {K : Solver → Nat → Prop} {C : Solver → Ref → Prop}
    {L : Array Ref → Nat → Nat → Solver → Prop} (hk : CandHooks K C L) (cands : Array Ref) (limit : UInt64)
    (occlim : Nat) (p : Nat) : ∀ (nb : Array Lit) (s : Solver) (hs : L cands occlim p s),
    fwdCandLoop hk cands limit occlim p nb s hs = fwdCandLoopG cands limit occlim p nb s := by
  intro nb s hs
  rw [fwdCandLoop, fwdCandLoopG]
  by_cases hp : p < cands.size
  · rw [dite_eq_left_of_eq_true (eq_true hp), ite_eq_left hp]
    simp only [forwardSubsumedClause_eqG, fwdCandLoop_eqG hk cands limit occlim (p + 1)]
    rfl
  · rw [dite_eq_right_of_eq_false (eq_false hp), ite_eq_right hp]
termination_by cands.size - p

theorem forwardSubsumeAll_eqG {K : Solver → Nat → Prop} {C : Solver → Ref → Prop}
    {L : Array Ref → Nat → Nat → Solver → Prop} {A D F : Solver → Prop} (hk : FsdeHooks K C L A D F)
    (s : Solver) (hs : A s) : s.forwardSubsumeAllClauses hk hs = s.forwardSubsumeAllClausesG := by
  unfold forwardSubsumeAllClauses forwardSubsumeAllClausesG
  simp only [fwdCandLoop_eqG]

theorem fsde_eqG {K : Solver → Nat → Prop} {C : Solver → Ref → Prop}
    {L : Array Ref → Nat → Nat → Solver → Prop} {A D F : Solver → Prop} (hk : FsdeHooks K C L A D F)
    (s : Solver) (hs : F s) : s.forwardSubsumeDuringElimination hk hs = s.forwardSubsumeDuringEliminationG := by
  unfold forwardSubsumeDuringElimination forwardSubsumeDuringEliminationG
  simp only [removeAllDup_eqG, forwardSubsumeAll_eqG]
  rfl

theorem weakenClauses_eqG {K : Solver → Nat → Prop} {W : Solver → Lit → Prop} {V : Solver → UInt32 → Prop}
    (hk : VarHooks K W V) (s : Solver) (lit : Lit) (hs : W s lit) : s.weakenClauses hk lit hs = s.weakenClausesG lit := by
  unfold weakenClauses weakenClausesG
  simp only [flush_eqG]

theorem eliminateVariable_eqG {K : Solver → Nat → Prop} {W : Solver → Lit → Prop} {V : Solver → UInt32 → Prop}
    (hk : VarHooks K W V) (s : Solver) (idx : UInt32) (hs : V s idx) :
    s.eliminateVariable hk idx hs = s.eliminateVariableG idx := by
  unfold eliminateVariable eliminateVariableG
  simp only [weakenClauses_eqG]
  split
  · rename_i t heq; rw [generateResolvents_eqG] at heq; rw [heq]
  · rename_i lit res t heq; rw [generateResolvents_eqG] at heq; rw [heq]; rfl

theorem elimLoop_eqG {K : Solver → Nat → Prop} {W : Solver → Lit → Prop} {V : Solver → UInt32 → Prop}
    {Lp : Solver → Prop} (hk : LoopHooks K W V Lp) (limit : UInt64) (complete : Bool) (eliminated : Nat)
    (s : Solver) (hs : Lp s) : elimLoop hk limit complete eliminated s hs = elimLoopG limit complete eliminated s := by
  fun_induction elimLoopG limit complete eliminated s
  all_goals rw [elimLoop]; unfold elimLoopStep
  · rename_i h1; rw [dite_eq_left h1]
  · rename_i h1 h2; rw [dite_eq_right h1, ite_eq_left h2]
  · rename_i h1 h2 p idx s1 hce ih
    rw [dite_eq_right h1, ite_eq_right h2]
    dsimp only
    rw [dite_eq_left hce]
    exact ih _
  · rename_i h1 h2 p idx s1 hce hlim
    rw [dite_eq_right h1, ite_eq_right h2]
    dsimp only
    rw [dite_eq_right hce, ite_eq_left hlim]
  · rename_i h1 h2 p idx s1 hce hlim R e hi2
    rw [dite_eq_right h1, ite_eq_right h2]
    dsimp only
    have hi2' : (s1.eliminateVariable hk.var idx
        (hk.v s1 idx (hk.sched _ _ hs) (not_left_of_or h1) (bool_of_not_not hce))).2.inconsistent = true := by
      have hR : s1.eliminateVariableG idx = R := rfl
      rw [eliminateVariable_eqG, hR]; exact hi2
    rw [dite_eq_right hce, ite_eq_right hlim, dite_eq_left hi2']
    simp only [eliminateVariable_eqG]
    rfl
  · -- the test of the model holds (`LoopHooks.dec`)
    rename_i h1 h2 p idx s1 hce hlim R e hi2 t hd ih
    have key : ∀ (e0 : Nat) (X : Solver) (hX : Lp X), X = t → e0 = e →
        elimLoop hk limit complete e0 X hX = elimLoopG limit complete e t := by
      intro e0 X hX hXe he; subst hXe; rw [he]; exact ih hX
    rw [dite_eq_right h1, ite_eq_right h2]
    dsimp only
    have hi2' : ¬ (s1.eliminateVariable hk.var idx
        (hk.v s1 idx (hk.sched _ _ hs) (not_left_of_or h1) (bool_of_not_not hce))).2.inconsistent = true := by
      have hR : s1.eliminateVariableG idx = R := rfl
      rw [eliminateVariable_eqG, hR]; exact hi2
    rw [dite_eq_right hce, ite_eq_right hlim, dite_eq_right hi2']
    have hR : s1.eliminateVariableG idx = R := rfl
    apply key
    · rw [flush_eqG, eliminateVariable_eqG, hR]
    · rw [eliminateVariable_eqG, hR]; exact dite_eq_ite.symm
  · -- the test of the model fails: impossible by `LoopHooks.dec`
    rename_i h1 h2 p idx s1 hce hlim R e hi2 t hd
    exfalso; apply hd
    have hi2' : ¬ (s1.eliminateVariable hk.var idx
        (hk.v s1 idx (hk.sched _ _ hs) (not_left_of_or h1) (bool_of_not_not hce))).2.inconsistent = true := by
      have hR : s1.eliminateVariableG idx = R := rfl
      rw [eliminateVariable_eqG, hR]; exact hi2
    have := hk.dec s1 idx (hk.sched _ _ hs) (not_left_of_or h1) (bool_of_not_not hce) hi2'
    have hR : s1.eliminateVariableG idx = R := rfl
    rw [flush_eqG, eliminateVariable_eqG, hR] at this
    exact this

theorem elimRoundStart_eqG {K : Solver → Nat → Prop} {C : Solver → Ref → Prop} {L : Array Ref → Nat → Nat → Solver → Prop}
    {A D F : Solver → Prop} {W : Solver → Lit → Prop} {V : Solver → UInt32 → Prop} {Lp R : Solver → Prop}
    (hk : RoundHooks K C L A D F W V Lp R) (forward : Bool) (s : Solver) (hs : R s) :
    Sum.map id Subtype.val (elimRoundStart hk forward s hs) = rndPre forward s := by
  unfold elimRoundStart rndPre
  cases forward
  · rfl
  · simp only [ite_true, fsde_eqG, flush_eqG, apply_dite (Sum.map id Subtype.val), Sum.map_inl, Sum.map_inr, id,
      dite_eq_ite]

theorem elimRounds_eqG {K : Solver → Nat → Prop} {C : Solver → Ref → Prop} {L : Array Ref → Nat → Nat → Solver → Prop}
    {A D F : Solver → Prop} {W : Solver → Lit → Prop} {V : Solver → UInt32 → Prop} {Lp R : Solver → Prop}
    (hk : RoundHooks K C L A D F W V Lp R) (limit : UInt64) (forward : Bool) (rounds round : UInt32) (s : Solver)
    (hs : R s) : elimRounds hk limit forward rounds round s hs = elimRoundsG limit forward rounds round s := by
  have ih : ∀ t ht, ¬ (round + 1 == rounds) = true →
      elimRounds hk limit forward rounds (round + 1) t ht = elimRoundsG limit forward rounds (round + 1) t :=
    fun t ht h => elimRounds_eqG hk limit forward rounds (round + 1) t ht
  rw [elimRounds, elimRounds_succ, ← elimRoundStart_eqG hk forward s hs]
  generalize elimRoundStart hk forward s hs = r
  rcases r with t | ⟨⟨c, t⟩, hl⟩
  · rfl
  · simp only [Sum.map_inr, rndPost]
    by_cases hr : (round + 1 == rounds) = true
    · simp only [elimLoop_eqG, dite_eq_ite, hr, ite_true]
    · have ih := fun t ht => ih t ht hr
      simp only [elimLoop_eqG, dite_eq_ite, hr, ih]
termination_by (rounds - (round + 1)).toNat
decreasing_by
  have h' : (round + 1).toNat ≠ rounds.toNat := fun e => h (by simp [UInt32.toNat_inj.mp e])
  simp only [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_one] at h' ⊢
  have := UInt32.toNat_lt rounds; have := UInt32.toNat_lt round
  omega
theorem eliminateVariables_eqG {K : Solver → Nat → Prop} {C : Solver → Ref → Prop}
    {L : Array Ref → Nat → Nat → Solver → Prop} {A D F : Solver → Prop} {W : Solver → Lit → Prop}
    {V : Solver → UInt32 → Prop} {Lp R : Solver → Prop} (hk : RoundHooks K C L A D F W V Lp R) (s : Solver)
    (hs : R s) : s.eliminateVariables hk hs = s.eliminateVariablesG := by
  unfold eliminateVariables eliminateVariablesG
  simp only [elimRounds_eqG]

theorem eliminateCore_eqG {K : Solver → Nat → Prop} {C : Solver → Ref → Prop}
    {L : Array Ref → Nat → Nat → Solver → Prop} {A D F : Solver → Prop} {W : Solver → Lit → Prop}
    {V : Solver → UInt32 → Prop} {Lp R Pc Pe : Solver → Prop} (hk : ElimHooks K C L A D F W V Lp R Pc Pe)
    (s : Solver) (hs : Pc s) : s.eliminateCore hk hs = s.eliminateCoreG := by
  unfold eliminateCore eliminateCoreG
  simp only [eliminateVariables_eqG, backtrackPropagateAndFlushTrail_eqG, resumeSparseModeElim_eqG]

theorem eliminate_eqG {K : Solver → Nat → Prop} {C : Solver → Ref → Prop}
    {L : Array Ref → Nat → Nat → Solver → Prop} {A D F : Solver → Prop} {W : Solver → Lit → Prop}
    {V : Solver → UInt32 → Prop} {Lp R Pc Pe : Solver → Prop} (hk : ElimHooks K C L A D F W V Lp R Pc Pe)
    (s : Solver) (hs : Pe s) : s.eliminate hk hs = s.eliminateG := by
  unfold eliminate eliminateG
  simp only [eliminateCore_eqG]

end Solver
end LeanKissat
