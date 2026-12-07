import LeanKissat.Exec.Loop

/-!
# Progress of the scheduled procedures (`ProcsProg Solver.procedures`)

Each procedure keeps `CONFLICTS`, the options and the limits of the other procedures, and moves
its own limit past `CONFLICTS` (the scheduling deltas are at least the option interval, which is
positive for clamped options).
-/

namespace LeanKissat
namespace Solver

theorem clampOpt_ge (v low high : Nat) (h : low ≤ high) : low ≤ clampOpt v low high := by
  unfold clampOpt; split <;> (try split) <;> omega

theorem clampOpt_le (v low high : Nat) (h : low ≤ high) : clampOpt v low high ≤ high := by
  unfold clampOpt; split <;> (try split) <;> omega

theorem le_max_right' (a b : UInt64) : b ≤ max a b := by
  simp only [max]
  split
  · exact UInt64.le_refl _
  · rename_i h; simp only [UInt64.le_iff_toNat_le] at h ⊢; omega

theorem updateConflictLimitDelta_ge (s : Solver) (int : Nat) (count : UInt64) (scale : UInt64 → Float)
    (sd : Bool) (m : UInt64) : m ≤ s.updateConflictLimitDelta int count scale sd m := by
  unfold updateConflictLimitDelta; exact le_max_right' _ _

/-- A limit `CONFLICTS + d` with `d ≥ 1` is past `CONFLICTS` (unless the addition overflows). -/
theorem conflictsPlus_past (s : Solver) (d : UInt64) (hd : 1 ≤ d.toNat)
    (hno : (s.conflictsPlus d).2.overflowed = false) :
    (s.conflictsPlus d).2 = s ∧ s.nConflicts < (s.conflictsPlus d).1 := by
  rcases conflictsPlus_cases s d with c | ⟨c1, c2⟩
  · rw [c] at hno; simp at hno
  · exact ⟨c1, by rw [UInt64.lt_iff_toNat_lt, c2]; omega⟩

/-! ### `reorder` -/

theorem reorderFocused_mk (s : Solver) : MKey s.reorderFocused = MKey s := by
  unfold reorderFocused; rfl

theorem reorderStable_mk (s : Solver) : MKey s.reorderStable = MKey s := by
  unfold reorderStable; rfl

theorem ofNat_toNat_of_lt (n : Nat) (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

/-- The update of the limit `field` after a procedure: past `CONFLICTS`, unless flagged. -/
theorem limit_update {v : Solver} {m : UInt64} (hm : 1 ≤ m.toNat) {d : UInt64} (hd : m ≤ d)
    (hno : (v.conflictsPlus d).2.overflowed = false) :
    (v.conflictsPlus d).2 = v ∧ v.nConflicts < (v.conflictsPlus d).1 :=
  conflictsPlus_past v d (by simp only [UInt64.le_iff_toNat_le] at hd; omega) hno

theorem reorder_prog (s : Solver) (h : LoopInv s) (hr : s.reordering = true) (hf : ¬ Flagged s.reorder)
    (_hc : s.reorder.inconsistent = false) : Prog s s.reorder := by
  obtain ⟨⟨Φ, hS⟩, hi, o, ho⟩ := h
  have hle : s.limits.reorderConflicts ≤ s.nConflicts := by
    unfold reordering at hr
    split at hr
    · simp at hr
    split at hr
    · simp at hr
    split at hr
    · simp at hr
    simpa using hr
  unfold reorder at hf ⊢
  dsimp only at hf ⊢
  have hm : MKey (if (INC! s reordered).stable = true then (INC! s reordered).reorderStable
      else (INC! s reordered).reorderFocused) = MKey s := by
    split
    · exact reorderStable_mk _
    · exact reorderFocused_mk _
  have hinc : (if (INC! s reordered).stable = true then (INC! s reordered).reorderStable
      else (INC! s reordered).reorderFocused).inconsistent = s.inconsistent := by
    split
    · unfold reorderStable; rfl
    · unfold reorderFocused; rfl
  generalize (if (INC! s reordered).stable = true then (INC! s reordered).reorderStable
      else (INC! s reordered).reorderFocused) = s2 at hm hinc hf ⊢
  rw [ite_eq_right (by rw [hinc, hi]; simp)] at hf ⊢
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := MKey.fields hm
  have hm1 : 1 ≤ (UInt64.ofNat s2.options.reorderint).toNat := by
    rw [e1, ho, ofNat_toNat_of_lt _ (by have := clampOpt_le o.reorderint 1 100000 (by omega); simp [Options.clamp]; omega)]
    have := clampOpt_ge o.reorderint 1 100000 (by omega); simp [Options.clamp]; omega
  have hd := updateConflictLimitDelta_ge s2 s2.options.reorderint s2.stats.reordered kLinear false
    (UInt64.ofNat s2.options.reorderint)
  generalize s2.updateConflictLimitDelta s2.options.reorderint s2.stats.reordered kLinear false
    (UInt64.ofNat s2.options.reorderint) = d at hd hf ⊢
  have hno : (s2.conflictsPlus d).2.overflowed = false := by
    cases hov : (s2.conflictsPlus d).2.overflowed
    · rfl
    · exact absurd (Or.inl hov) hf
  obtain ⟨c1, c2⟩ := limit_update hm1 hd hno
  rw [c1]
  refine ⟨e1, fun _ => ?_⟩
  unfold budget budgetRest budgetOther modeTerm restartTerm
  simp only
  rw [e1, e2, e3, e4, e5, e6, e7, e9, e10, e11, e12, e13]
  have h1 : Decidable.decide ((s2.conflictsPlus d).1 ≤ s.nConflicts) = false := by
    simp only [decide_eq_false_iff_not, UInt64.le_iff_toNat_le, Nat.not_le]
    simp only [UInt64.lt_iff_toNat_lt] at c2; rw [← e13]; omega
  have h2 : Decidable.decide (s.limits.reorderConflicts ≤ s.nConflicts) = true := by simpa using hle
  simp only [h1, h2, ind, Bool.false_eq_true, ↓reduceIte]
  omega

/-! ### Frames: `TKey` (the budget fields besides `CONFLICTS`) -/

/-- The fields of the budget besides `CONFLICTS`. -/
def TKey (s : Solver) := (SKey s, s.iterating)

theorem TKey.of_pk {s t : Solver} (h : PKey t = PKey s) : TKey t = TKey s := by
  have h2 := PKey.sk h
  simp only [PKey, Prod.mk.injEq] at h
  simp only [TKey, h2, h.2.2.1]

theorem TKey.of_strip {s t : Solver} (h : strip t = strip s) : TKey t = TKey s := by
  have := congrArg TKey h; exact this

theorem TKey.of_mk {s t : Solver} (h : MKey t = MKey s) : TKey t = TKey s := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, _⟩ := MKey.fields h
  simp only [TKey, SKey, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]

theorem budget_of_tk {s t : Solver} (h : TKey t = TKey s) (hc : t.nConflicts = s.nConflicts) :
    budget t = budget s := by
  simp only [TKey, Prod.mk.injEq] at h
  exact budget_congr h.1 h.2 hc

theorem propagateTrailLoop_pk (bound : Nat) (ig : Option Ref) : ∀ (s : Solver) (i : Nat),
    PKey (propagateTrailLoop bound ig s i).1 = PKey s := by
  intro s i
  fun_induction propagateTrailLoop bound ig s i with
  | case1 s i h lit s' res hp hr => rw [← propagateLiteral_pk s ig false lit, hp]
  | case2 s i h lit s' res hp hr ih => rw [ih, ← propagateLiteral_pk s ig false lit, hp]
  | case3 s i h => rfl

theorem probingPropagate_pk (s : Solver) (ig : Option Ref) (f : Bool) :
    PKey (s.probingPropagate ig f).1 = PKey s := by
  unfold probingPropagate
  dsimp only
  have h := propagateTrailLoop_pk s.vars.toNat ig { s with ticks := 0 } s.propagate
  generalize propagateTrailLoop s.vars.toNat ig { s with ticks := 0 } s.propagate = R at h ⊢
  obtain ⟨u, c, i⟩ := R
  dsimp only at h ⊢
  rw [updateConflictsAndTrail_pk]; exact h

theorem bpft_tk (s : Solver) : TKey s.backtrackPropagateAndFlushTrail = TKey s := by
  unfold backtrackPropagateAndFlushTrail
  split
  · dsimp only
    have h0 := TKey.of_mk (backtrackInConsistentState_mk s 0)
    generalize s.backtrackInConsistentState 0 = u at h0
    have h1 : PKey (if u.probing = true then u.probingPropagate none true else u.searchPropagate).1 = PKey u := by
      split
      · exact probingPropagate_pk _ _ _
      · exact searchPropagate_pk _
    generalize (if u.probing = true then u.probingPropagate none true else u.searchPropagate) = r at h1
    split
    · exact (TKey.of_pk h1).trans h0
    · exact (TKey.of_pk h1).trans h0
  · rfl

/-! #### Decisions and warm-up -/

theorem decide_tk (s : Solver) (hd : DecPre s) : TKey (s.decide hd) = TKey s := by
  have hs := decide_sk s hd
  have hi : (s.decide hd).iterating = s.iterating := by
    rw [decide_eq]
    have h1 : (s.decideStart.nextDecisionVariable (decPre_decideStart hd)).2.iterating = s.iterating := by
      have := nextDecisionVariable_ik s.decideStart (decPre_decideStart hd)
      simp only [IKey, Prod.mk.injEq] at this
      rw [this.1]; unfold decideStart; split <;> rfl
    generalize s.decideStart.nextDecisionVariable (decPre_decideStart hd) = R at h1
    obtain ⟨idx, u⟩ := R
    dsimp only at h1 ⊢
    unfold decideOn
    split
    · exact h1
    · dsimp only; unfold assignDecision; rw [(assign_facts _ _ _ _ _ _).2.2.2.1]; exact h1
  simp only [TKey, hs, hi]

theorem propagateBeyondLoop_pk (bound : Nat) : ∀ (s : Solver) (i : Nat),
    PKey (propagateBeyondLoop bound s i).1 = PKey s := by
  intro s i
  fun_induction propagateBeyondLoop bound s i with
  | case1 s i h lit s' res hp ih => rw [ih, ← propagateLiteral_pk s none true lit, hp]
  | case2 s i h => rfl

theorem propagateBeyondConflicts_pk (s : Solver) : PKey s.propagateBeyondConflicts = PKey s := by
  unfold propagateBeyondConflicts
  dsimp only
  exact propagateBeyondLoop_pk _ _ _

theorem warmupLoop_tk (hk : WarmKeep) : ∀ (fuel : Nat) (s : Solver) (hw : s.warming = true)
    (hs : s.stable = true), TKey (warmupLoop hk s hw hs fuel) = TKey s := by
  intro fuel
  induction fuel with
  | zero => intro s _ _; rfl
  | succ n ih =>
    intro s hw hs
    unfold warmupLoop
    split
    · rfl
    · rw [ih, TKey.of_pk (propagateBeyondConflicts_pk _), decide_tk]

theorem warmup_tk (hk : WarmKeep) (s : Solver) (hs : s.stable = true) : TKey (s.warmup hk hs) = TKey s := by
  unfold warmup
  dsimp only
  have := TKey.of_mk (backtrackWithoutUpdatingPhases_mk
    (warmupLoop hk (INC! ({ s with warming := true } : Solver) warmups) rfl hs
      ((INC! ({ s with warming := true } : Solver) warmups).asg.unassigned.toNat + 1)) 0)
  exact this.trans (warmupLoop_tk hk _ _ _ _)

/-! #### The walking phase -/

theorem flushLargeWatchesIrredundant_tk (s : Solver) :
    TKey s.flushLargeWatchesIrredundant.2 = TKey s := by
  unfold flushLargeWatchesIrredundant
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun st : U32Vec × ByteArray × Array WVec × Solver => TKey st.2.2.2 = TKey s)
    (P := fun r : U32Vec × Solver => TKey r.2 = TKey s) ?_ (fun st h => h)
  apply forIn_range_inv (fun st : U32Vec × ByteArray × Array WVec × Solver => TKey st.2.2.2 = TKey s) _ _ ?_ _ rfl
  intro l st hst
  refine id_bind_inv (Q := fun _ => True)
    (P := fun r : ForInStep (U32Vec × ByteArray × Array WVec × Solver) => TKey r.value.2.2.2 = TKey s)
    trivial ?_
  intro m _
  exact flwLoop_gen (fun t => TKey t = TKey s)
    (fun t a b h => (TKey.of_strip (strip_deleteBinary t a b)).trans h) _ _ _ _ _ _ _ _ hst

theorem markClauseAsGarbage_tk (s : Solver) (c : Ref) : TKey (s.markClauseAsGarbage c) = TKey s := by
  unfold markClauseAsGarbage
  dsimp only
  have hd : ∀ (t : Solver) (r b : Bool), TKey (t.decClause r b) = TKey t := by
    intro t r b; unfold decClause; split
    · rfl
    · split <;> rfl
  show TKey { (decClause _ _ _) with arena := _ } = _
  rw [show ∀ (u : Solver) (A : Arena), TKey { u with arena := A } = TKey u from fun _ _ => rfl, hd]
  split
  · exact TKey.of_strip (strip_markRemovedLiterals s (s.arena.lits c))
  · rfl

theorem connectLargeCounters_tk (values : ByteArray) (s : Solver) (refs : U32Vec) (wss : Array WVec)
    (counts poss unsat : Array UInt32) (cref : Nat) (wsize : Float) :
    TKey (connectLargeCounters values s refs wss counts poss unsat cref wsize).1 = TKey s := by
  unfold connectLargeCounters
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun st : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 ×
    Nat × Float => TKey st.1 = TKey s)
    (P := fun r : Solver × WConn => TKey r.1 = TKey s) ?_ (fun st h => h)
  rw [← Array.forIn_toList]
  apply forIn_list_inv (fun st : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 ×
    Nat × Float => TKey st.1 = TKey s) _ ?_ _ _ rfl
  intro c st hst
  split
  · exact hst
  split
  · exact hst
  split
  · exact hst
  show (fun st' : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 × Nat × Float =>
    TKey st'.1 = TKey s) (ForInStep.value (if _ = true then _ else _))
  split
  · show TKey (st.1.markClauseAsGarbage c) = _
    rw [markClauseAsGarbage_tk]; exact hst
  · show (fun st' : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 × Nat × Float =>
      TKey st'.1 = TKey s) (ForInStep.value (if _ = true then _ else _))
    split <;> exact hst

theorem walkSearch_tk (u : Solver) (irr : U32Vec) (clauses random : UInt64) (vars : Nat)
    (values bestValues : ByteArray) (lc : WConn) :
    TKey (walkSearch u irr clauses random vars values bestValues lc) = TKey u := by
  obtain ⟨p, ov, st, _, h2⟩ := walkSearch_spec u irr clauses random vars values bestValues lc
  rw [h2]; rfl

theorem walkMid_tk (irr : U32Vec) (s : Solver) : TKey (walkMid irr s) = TKey s := by
  unfold walkMid
  dsimp only
  rw [walkSearch_tk, connectLargeCounters_tk]; rfl

theorem flushLargeConnected_tk (s : Solver) : TKey s.flushLargeConnected = TKey s := by
  unfold flushLargeConnected
  dsimp only [Id.run]
  exact id_bind_inv (Q := fun _ => True) (P := fun r : Solver => TKey r = TKey s) trivial (fun _ _ => rfl)

theorem rwb_tk (s : Solver) (irr : U32Vec) : TKey (s.resumeWatchingIrredundantBinaries irr) = TKey s := by
  unfold resumeWatchingIrredundantBinaries
  dsimp only [Id.run]
  exact id_bind_inv (Q := fun _ => True) (P := fun r : Solver => TKey r = TKey s) trivial (fun _ _ => rfl)

theorem watchLargeClauses_tk (s : Solver) : TKey s.watchLargeClauses = TKey s := by
  unfold watchLargeClauses
  dsimp only [Id.run]
  exact id_bind_inv (Q := fun _ => True) (P := fun r : Solver => TKey r = TKey s) trivial (fun _ _ => rfl)

theorem resumeSparseMode_tk (s : Solver) (irr : U32Vec) : TKey (s.resumeSparseMode irr) = TKey s := by
  unfold resumeSparseMode
  split
  · rfl
  · dsimp only
    have base : TKey ({ (({ s.flushLargeConnected with watching := true } : Solver).resumeWatchingIrredundantBinaries
        irr).watchLargeClauses with propagate := 0 } : Solver) = TKey s := by
      rw [show ∀ u : Solver, TKey ({ u with propagate := 0 } : Solver) = TKey u from fun _ => rfl,
        watchLargeClauses_tk, rwb_tk]
      exact flushLargeConnected_tk s
    split
    · exact (TKey.of_pk (probingPropagate_pk _ _ _)).trans base
    · exact (TKey.of_pk (searchPropagate_pk _)).trans base

theorem walkingPhase_tk (s : Solver) : TKey s.walkingPhase = TKey s := by
  unfold walkingPhase
  dsimp only
  rw [resumeSparseMode_tk, walkMid_tk, flushLargeWatchesIrredundant_tk]; rfl

theorem walk_tk (hk : WarmKeep) (s : Solver) (hs : s.stable = true) : TKey (s.walk hk hs) = TKey s := by
  unfold walk
  split
  · rfl
  · rw [walkingPhase_tk]
    split
    · exact warmup_tk hk s hs
    · rfl

/-! ### `rephase` -/

theorem TKey.fields {s t : Solver} (h : TKey t = TKey s) :
    t.options = s.options ∧ t.stable = s.stable ∧ t.reluctant.trigger = s.reluctant.trigger ∧
    t.limits.reduceConflicts = s.limits.reduceConflicts ∧ t.limits.modeCount = s.limits.modeCount ∧
    t.limits.modeConflicts = s.limits.modeConflicts ∧ t.limits.restartConflicts = s.limits.restartConflicts ∧
    t.limits.reorderConflicts = s.limits.reorderConflicts ∧ t.limits.rephaseConflicts = s.limits.rephaseConflicts ∧
    t.limits.probeConflicts = s.limits.probeConflicts ∧ t.limits.eliminateConflicts = s.limits.eliminateConflicts ∧
    t.iterating = s.iterating := by
  simp only [TKey, SKey, Prod.mk.injEq] at h
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩, b⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, b⟩

theorem budget_rephase_drop {s Y : Solver} (hk : TKey Y = TKey s) (hc : Y.nConflicts = s.nConflicts)
    (hlt : s.limits.rephaseConflicts < s.nConflicts) {lim : UInt64} (hl : Y.nConflicts < lim) :
    budget { Y with limits := { Y.limits with rephaseConflicts := lim } } < budget s := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, _, e10, e11, e12⟩ := TKey.fields hk
  unfold budget budgetRest budgetOther modeTerm restartTerm
  simp only
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e10, e11, e12, hc]
  have h1 : Decidable.decide (lim < s.nConflicts) = false := by
    simp only [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, Nat.not_lt]
    simp only [UInt64.lt_iff_toNat_lt] at hl; rw [← hc]; omega
  have h2 : Decidable.decide (s.limits.rephaseConflicts < s.nConflicts) = true := by simpa using hlt
  simp only [h1, h2, ind, Bool.false_eq_true, ↓reduceIte]
  omega

def rpCopy (X : Solver) : Solver :=
  { X with phaseTarget := Id.run (forIn [:X.vars.toNat] X.phaseTarget fun i t =>
      ForInStep.yield (t.set! i (X.asg.phaseSaved.get! i))) }

def rpLimit (Y : Solver) : Solver :=
  if !Y.inconsistent then
    let delta := Y.updateConflictLimitDelta Y.options.rephaseint Y.stats.rephased
      (kNlogpown · 3) false (UInt64.ofNat Y.options.rephaseint)
    let (lim, s') := Y.conflictsPlus delta
    { s' with limits := { s'.limits with rephaseConflicts := lim } }
  else Y

def rpFinal (Y : Solver) (b : Bool) : Solver :=
  let Z := { rpLimit Y with targetAssigned := 0 }
  if b then { Z with bestAssigned := 0 } else Z

theorem rpTail_eq (X : Solver) (b : Bool) : rpTail X b = rpFinal (rpCopy X) b := by
  unfold rpTail rpFinal rpLimit rpCopy
  simp only [Id.run, bind, pure]
  split <;> split <;> rfl

theorem rpLimit_facts (Y : Solver) (hm1 : 1 ≤ (UInt64.ofNat Y.options.rephaseint).toNat)
    (hc : Y.inconsistent = false) (hno : (rpLimit Y).overflowed = false) :
    ∃ lim, Y.nConflicts < lim ∧ rpLimit Y = { Y with limits := { Y.limits with rephaseConflicts := lim } } := by
  unfold rpLimit at hno ⊢
  rw [ite_eq_left (by simp [hc])] at hno ⊢
  dsimp only at hno ⊢
  have hd := updateConflictLimitDelta_ge Y Y.options.rephaseint Y.stats.rephased (kNlogpown · 3) false
    (UInt64.ofNat Y.options.rephaseint)
  generalize Y.updateConflictLimitDelta Y.options.rephaseint Y.stats.rephased (kNlogpown · 3) false
    (UInt64.ofNat Y.options.rephaseint) = d at hd hno ⊢
  obtain ⟨c1, c2⟩ := limit_update hm1 hd hno
  rw [c1] at hno ⊢
  exact ⟨_, c2, rfl⟩

theorem rpLimit_incons (Y : Solver) : (rpLimit Y).inconsistent = Y.inconsistent := by
  unfold rpLimit; split
  · dsimp only
    rcases conflictsPlus_cases Y (Y.updateConflictLimitDelta Y.options.rephaseint Y.stats.rephased
      (kNlogpown · 3) false (UInt64.ofNat Y.options.rephaseint)) with c | ⟨c, _⟩ <;> rw [c]
  · rfl

theorem rpTail_prog {s : Solver} (X : Solver) (b : Bool) (hk : TKey X = TKey s)
    (hm1 : 1 ≤ (UInt64.ofNat X.options.rephaseint).toNat)
    (hlt : s.limits.rephaseConflicts < s.nConflicts)
    (hf : ¬ Flagged (rpTail X b)) (hc : (rpTail X b).inconsistent = false) : Prog s (rpTail X b) := by
  rw [rpTail_eq] at hf hc ⊢
  have hY : TKey (rpCopy X) = TKey X := rfl
  have hYc : (rpCopy X).nConflicts = X.nConflicts := rfl
  have hYo : (rpCopy X).options = X.options := rfl
  have hYi : (rpCopy X).inconsistent = X.inconsistent := rfl
  generalize rpCopy X = Y at hY hYc hYo hYi hf hc ⊢
  have hfin : ∀ Z : Solver, TKey (rpFinal Y b) = TKey (rpLimit Y) ∧ (rpFinal Y b).nConflicts = (rpLimit Y).nConflicts ∧
      (rpFinal Y b).overflowed = (rpLimit Y).overflowed ∧ (rpFinal Y b).inconsistent = (rpLimit Y).inconsistent ∧
      (rpFinal Y b).options = (rpLimit Y).options := by
    intro _; unfold rpFinal; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨f1, f2, f3, f4, f5⟩ := hfin Y
  have hYi' : Y.inconsistent = false := by rw [← rpLimit_incons, ← f4]; exact hc
  have hno : (rpLimit Y).overflowed = false := by
    cases e : (rpLimit Y).overflowed
    · rfl
    · exact absurd (Or.inl (f3.trans e)) hf
  obtain ⟨lim, hl, e⟩ := rpLimit_facts Y (by rw [hYo]; exact hm1) hYi' hno
  rw [e] at f1 f2 f5
  refine ⟨by rw [f5]; exact hYo.trans (TKey.fields hk).1, fun hcc => ?_⟩
  rw [budget_of_tk f1 f2]
  have hcY : Y.nConflicts = s.nConflicts := by rw [← f2]; exact hcc
  exact budget_rephase_drop (hY.trans hk) hcY hlt hl

theorem rephaseBest_tk (s : Solver) : TKey s.rephaseBest = TKey s := by unfold rephaseBest; rfl

theorem rephaseConstant_tk (s : Solver) (v : Value) : TKey (s.rephaseConstant v) = TKey s := by
  unfold rephaseConstant; rfl

theorem rephase_prog (hk : RephaseHooks) (s : Solver) (h : LoopInv s) (hs : s.stable = true)
    (hr : s.rephasing = true) (hf : ¬ Flagged (s.rephase hk hs))
    (hcons : (s.rephase hk hs).inconsistent = false) : Prog s (s.rephase hk hs) := by
  obtain ⟨⟨Φ, hS⟩, hi, o, ho⟩ := h
  have hlt : s.limits.rephaseConflicts < s.nConflicts := by
    unfold rephasing at hr; simp only [Bool.and_eq_true, decide_eq_true_eq] at hr; exact hr.2
  have hm1 : ∀ X : Solver, X.options = s.options → 1 ≤ (UInt64.ofNat X.options.rephaseint).toNat := by
    intro X hX
    rw [hX, ho, ofNat_toNat_of_lt _ (by have := clampOpt_le o.rephaseint 10 100000 (by omega); simp [Options.clamp]; omega)]
    have := clampOpt_ge o.rephaseint 10 100000 (by omega); simp [Options.clamp]; omega
  have key : ∀ (X : Solver) (bb : Bool), TKey X = TKey s → ¬ Flagged (rpTail X bb) →
      (rpTail X bb).inconsistent = false → Prog s (rpTail X bb) :=
    fun X bb hk' hf' hc' => rpTail_prog X bb hk' (hm1 X (TKey.fields hk').1) hlt hf' hc'
  have main : ∀ (u : Solver) (hsu : u.stable = true), TKey u = TKey s →
      ¬ Flagged (u.resetPhases hk.warm hsu) → (u.resetPhases hk.warm hsu).inconsistent = false →
      Prog s (u.resetPhases hk.warm hsu) := by
    intro u hsu hu hf hcons
    rw [resetPhases_eq] at hf hcons ⊢
    by_cases c1 : ((u.stats.rephased - 1) % 6 == 0 || (u.stats.rephased - 1) % 6 == 3) = true
    · rw [ite_eq_left c1] at hf hcons ⊢; exact key _ _ ((rephaseBest_tk u).trans hu) hf hcons
    rw [ite_eq_right c1] at hf hcons ⊢
    by_cases c2 : ((u.stats.rephased - 1) % 6 == 1 || (u.stats.rephased - 1) % 6 == 4) = true
    · rw [ite_eq_left c2] at hf hcons ⊢; exact key _ _ ((walk_tk hk.warm u hsu).trans hu) hf hcons
    rw [ite_eq_right c2] at hf hcons ⊢
    by_cases c3 : ((u.stats.rephased - 1) % 6 == 2) = true
    · rw [ite_eq_left c3] at hf hcons ⊢; exact key _ _ ((rephaseConstant_tk u _).trans hu) hf hcons
    rw [ite_eq_right c3] at hf hcons ⊢
    exact key _ _ ((rephaseConstant_tk u _).trans hu) hf hcons
  unfold rephase at hf hcons ⊢
  exact main _ _ (show TKey (INC! s.backtrackPropagateAndFlushTrail rephased) = TKey s from bpft_tk s) hf hcons

end Solver
end LeanKissat
