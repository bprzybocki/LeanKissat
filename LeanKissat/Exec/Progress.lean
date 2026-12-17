import LeanKissat.Exec.Loop

/-!
# Progress of the scheduled procedures (`ProcsProg Solver.procedures`)

Each procedure keeps `CONFLICTS`, the options and the limits of the other procedures, and moves
its own limit past `CONFLICTS` (the scheduling deltas are at least the option interval, which is
positive for clamped options). Reduction and reordering scale their delta by their counter
(`sqrt` and linear), which is positive unless its increment wrapped around; that case is paid by
the extra unit of `countedTerm`.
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

/-- The unclamped delta of `UPDATE_CONFLICT_LIMIT` with linear scaling is at least `int` for a
  positive count. -/
theorem conflictLimitDelta_linear_ge (s : Solver) (int : Nat) (h1 : 1 ≤ int) (h2 : int < 2 ^ 53)
    (count : UInt64) (hc : 1 ≤ count.toNat) : int ≤ (s.conflictLimitDelta int count kLinear false).toNat := by
  unfold conflictLimitDelta kLinear
  exact FloatFacts.delta_linear_ge int h1 h2 count hc

/-- The unclamped delta of `UPDATE_CONFLICT_LIMIT` with `sqrt` scaling is at least `int` for a
  positive count. -/
theorem conflictLimitDelta_sqrt_ge (s : Solver) (int : Nat) (h1 : 1 ≤ int) (h2 : int < 2 ^ 53)
    (count : UInt64) (hc : 1 ≤ count.toNat) : int ≤ (s.conflictLimitDelta int count kSqrt false).toNat := by
  unfold conflictLimitDelta kSqrt
  exact FloatFacts.delta_sqrt_ge int h1 h2 count hc

/-- A firing of a counted procedure (its limit `lim` is reached) increments its counter `k` and
  sets the limit `lim'`, past `CONFLICTS` unless the increment wrapped around: its term drops. -/
theorem countedTerm_fire {lim lim' k n : UInt64} (hle : lim ≤ n) (h : k.toNat + 1 < 2 ^ 64 → n < lim') :
    countedTerm lim' (k + 1) n < countedTerm lim k n := by
  have hk := UInt64.toNat_lt k
  have hi : ∀ b, ind b ≤ 1 := fun b => by cases b <;> decide
  have i1 : ind true = 1 := rfl
  have i0 : ind false = 0 := rfl
  unfold countedTerm
  by_cases hw : k.toNat + 1 = 2 ^ 64
  · have e : (k + 1).toNat = 0 := by rw [UInt64.toNat_add, UInt64.toNat_one, hw]
    rw [decide_eq_true (show lim ≤ n from hle), decide_eq_true (show lim ≤ n ∧ k.toNat + 1 = 2 ^ 64 from ⟨hle, hw⟩),
      decide_eq_false (show ¬ (lim' ≤ n ∧ (k + 1).toNat + 1 = 2 ^ 64) from fun hh => by have := hh.2; omega), i1, i0]
    have := hi (Decidable.decide (lim' ≤ n))
    omega
  · have hl := h (by omega)
    have hn : ¬ lim' ≤ n := by
      simp only [UInt64.lt_iff_toNat_lt] at hl; simp only [UInt64.le_iff_toNat_le]; omega
    rw [decide_eq_true (show lim ≤ n from hle), decide_eq_false hn,
      decide_eq_false (show ¬ (lim' ≤ n ∧ (k + 1).toNat + 1 = 2 ^ 64) from fun hh => hn hh.1), i1, i0]
    omega

/-- The counter `k + 1` after a firing is positive unless the increment wrapped around. -/
theorem count_succ_pos {k : UInt64} (h : k.toNat + 1 < 2 ^ 64) : 1 ≤ (k + 1).toNat := by
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt h]; omega

/-- A limit `CONFLICTS + d` with `d ≥ 1` is past `CONFLICTS` (unless the addition overflows). -/
theorem conflictsPlus_past (s : Solver) (d : UInt64) (hd : 1 ≤ d.toNat)
    (hno : (s.conflictsPlus d).2.overflowed = false) :
    (s.conflictsPlus d).2 = s ∧ s.nConflicts < (s.conflictsPlus d).1 := by
  rcases conflictsPlus_cases s d with c | ⟨c1, c2⟩
  · rw [c] at hno; simp at hno
  · exact ⟨c1, by rw [UInt64.lt_iff_toNat_lt, c2]; omega⟩

/-! ### `reorder` -/

theorem reorderFocused_mk (s : Solver) : MKey s.reorderFocusedP = MKey s := by
  unfold reorderFocusedP; rfl

theorem reorderStable_mk (s : Solver) : MKey s.reorderStable = MKey s := by
  unfold reorderStable; rfl

theorem ofNat_toNat_of_lt (n : Nat) (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

/-- The update of the limit `field` after a procedure: past `CONFLICTS`, unless flagged. -/
theorem limit_update {v : Solver} {m : UInt64} (hm : 1 ≤ m.toNat) {d : UInt64} (hd : m ≤ d)
    (hno : (v.conflictsPlus d).2.overflowed = false) :
    (v.conflictsPlus d).2 = v ∧ v.nConflicts < (v.conflictsPlus d).1 :=
  conflictsPlus_past v d (by simp only [UInt64.le_iff_toNat_le] at hd; omega) hno

theorem reorder_prog (s : Solver) (h : LoopInv s) (hr : s.reordering = true) (hf : ¬ Flagged s.reorderP)
    (_hc : s.reorderP.inconsistent = false) : Prog s s.reorderP := by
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
  unfold reorderP at hf ⊢
  dsimp only at hf ⊢
  have hm : MKey (if (INC! s reordered).stable = true then (INC! s reordered).reorderStable
      else (INC! s reordered).reorderFocusedP) = MKey (INC! s reordered) := by
    split
    · exact reorderStable_mk _
    · exact reorderFocused_mk _
  have hinc : (if (INC! s reordered).stable = true then (INC! s reordered).reorderStable
      else (INC! s reordered).reorderFocusedP).inconsistent = s.inconsistent := by
    split
    · unfold reorderStable; rfl
    · unfold reorderFocusedP; rfl
  generalize (if (INC! s reordered).stable = true then (INC! s reordered).reorderStable
      else (INC! s reordered).reorderFocusedP) = s2 at hm hinc hf ⊢
  rw [ite_eq_right (by rw [hinc, hi]; simp)] at hf ⊢
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, _, e9, e10, e11, e12, e13, e14, e15⟩ := MKey.fields hm
  dsimp only at e1 e2 e3 e4 e5 e6 e7 e9 e10 e11 e12 e13 e14 e15
  have hint : 1 ≤ s2.options.reorderint ∧ s2.options.reorderint < 2 ^ 53 := by
    rw [e1, ho]
    have := clampOpt_ge o.reorderint 1 100000 (by omega)
    have := clampOpt_le o.reorderint 1 100000 (by omega)
    simp only [Options.clamp]; omega
  have hd : s.nReordered.toNat + 1 < 2 ^ 64 →
      1 ≤ (s2.conflictLimitDelta s2.options.reorderint s2.nReordered kLinear false).toNat := by
    intro hw
    have := conflictLimitDelta_linear_ge s2 _ hint.1 hint.2 s2.nReordered (by rw [e13]; exact count_succ_pos hw)
    omega
  generalize s2.conflictLimitDelta s2.options.reorderint s2.nReordered kLinear false = d at hd hf ⊢
  rcases conflictsPlus_cases s2 d with c | ⟨c1, c2⟩
  · exfalso; apply hf; rw [c]; exact Or.inl rfl
  rw [c1]
  refine ⟨e1, fun _ => ?_⟩
  rw [e15] at c2
  have hfire := countedTerm_fire (lim' := (s2.conflictsPlus d).1) hle (fun hw => by
    rw [UInt64.lt_iff_toNat_lt, c2]; have := hd hw; omega)
  unfold budget budgetRest budgetOther modeTerm restartTerm
  simp only
  rw [e1, e2, e3, e4, e5, e6, e7, e9, e10, e11, e12, e13, e14, e15]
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
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, _⟩ := MKey.fields h
  simp only [TKey, SKey, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]

theorem budget_of_tk {s t : Solver} (h : TKey t = TKey s) (hc : t.nConflicts = s.nConflicts) :
    budget t = budget s := by
  simp only [TKey, Prod.mk.injEq] at h
  exact budget_congr h.1 h.2 hc

theorem bpft_tk (s : Solver) : TKey s.backtrackPropagateAndFlushTrailG = TKey s := by
  unfold backtrackPropagateAndFlushTrailG
  split
  · dsimp only
    have h0 := TKey.of_mk (backtrackInConsistentState_mk s 0)
    generalize s.backtrackInConsistentState 0 = u at h0
    have h1 : PKey (if u.probing = true then u.probingPropagateG none true else u.searchPropagateG).1 = PKey u := by
      split
      · exact probingPropagate_pk _ _ _
      · exact searchPropagate_pk _
    exact (TKey.of_pk h1).trans h0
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
    dsimp only; unfold assignDecision; rw [(assign_facts _ _ _ _ _ _).2.2.2.1]; exact h1
  simp only [TKey, hs, hi]

theorem propagateBeyondLoop_pk {K : Solver → Prop} (hb : BeyondHooks K) : ∀ (s : Solver) (hs : K s) (i : Nat),
    PKey (propagateBeyondLoop hb s hs i).1 = PKey s := by
  intro s hs i
  fun_induction propagateBeyondLoop hb s hs i with
  | case1 s hs i h lit ih => rw [ih, propagateLiteral_pk s none true lit]
  | case2 s hs i h => rfl

theorem propagateBeyondConflicts_pk {K : Solver → Prop} (hb : BeyondHooks K) (s : Solver) (hs : K s) :
    PKey (s.propagateBeyondConflicts hb hs) = PKey s := by
  unfold propagateBeyondConflicts
  dsimp only
  exact propagateBeyondLoop_pk hb _ _ _

theorem warmupLoop_tk {K W : Solver → Prop} (hk : WarmHooks K W) (s : Solver) (hW : W s)
    (hw : s.warming = true) (hs : s.stable = true) : TKey (warmupLoop hk s hW hw hs) = TKey s :=
  warmupLoop_induct hk (fun t => TKey t = TKey s)
    (fun t hd _ _ h => by rw [TKey.of_pk (propagateBeyondConflicts_pk _ _ _), decide_tk]; exact h) s hW hw hs rfl

theorem warmup_tk {K W : Solver → Prop} (hk : WarmHooks K W) (s : Solver) (hs : s.stable = true) (hW : W s) :
    TKey (s.warmup hk hs hW) = TKey s := by
  unfold warmup
  dsimp only
  have := TKey.of_mk (backtrackWithoutUpdatingPhases_mk
    (warmupLoop hk (INC! ({ s with warming := true } : Solver) warmups) (hk.start s hW) rfl hs) 0)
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
    (values bestValues : ByteArray) (lc : WConn) (hw : FloatFacts.NonNeg (FloatFacts.up lc.wsize)) :
    TKey (walkSearch u irr clauses random vars values bestValues lc hw) = TKey u := by
  obtain ⟨p, ov, st, _, h2⟩ := walkSearch_spec u irr clauses random vars values bestValues lc hw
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

theorem resumeSparseMode_tk (s : Solver) (irr : U32Vec) : TKey (s.resumeSparseModeG irr) = TKey s := by
  unfold resumeSparseModeG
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

theorem walkingPhase_tk (s : Solver) : TKey s.walkingPhaseG = TKey s := by
  unfold walkingPhaseG
  dsimp only
  rw [resumeSparseMode_tk, walkMid_tk, flushLargeWatchesIrredundant_tk]; rfl

theorem walk_tk {K W : Solver → Prop} (hk : WarmHooks K W) (s : Solver) (hs : s.stable = true) (hW : W s) :
    TKey (s.walkG hk hs hW) = TKey s := by
  unfold walkG
  split
  · rfl
  · rw [walkingPhase_tk]
    split
    · exact warmup_tk hk s hs hW
    · rfl

/-! ### `rephase` -/

theorem TKey.fields {s t : Solver} (h : TKey t = TKey s) :
    t.options = s.options ∧ t.stable = s.stable ∧ t.reluctant.trigger = s.reluctant.trigger ∧
    t.limits.reduceConflicts = s.limits.reduceConflicts ∧ t.limits.modeCount = s.limits.modeCount ∧
    t.limits.modeConflicts = s.limits.modeConflicts ∧ t.limits.restartConflicts = s.limits.restartConflicts ∧
    t.limits.reorderConflicts = s.limits.reorderConflicts ∧ t.limits.rephaseConflicts = s.limits.rephaseConflicts ∧
    t.limits.probeConflicts = s.limits.probeConflicts ∧ t.limits.eliminateConflicts = s.limits.eliminateConflicts ∧
    t.nReductions = s.nReductions ∧ t.nReordered = s.nReordered ∧ t.iterating = s.iterating := by
  simp only [TKey, SKey, Prod.mk.injEq] at h
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, b⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, b⟩

theorem budget_rephase_drop {s Y : Solver} (hk : TKey Y = TKey s) (hc : Y.nConflicts = s.nConflicts)
    (hlt : s.limits.rephaseConflicts < s.nConflicts) {lim : UInt64} (hl : Y.nConflicts < lim) :
    budget { Y with limits := { Y.limits with rephaseConflicts := lim } } < budget s := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, _, e10, e11, e12, e13, e14⟩ := TKey.fields hk
  unfold budget budgetRest budgetOther modeTerm restartTerm
  simp only
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e10, e11, e12, e13, e14, hc]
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

theorem rephase_prog {I K W : Solver → Prop} (hk : RephaseHooksG I K W) (s : Solver) (h : LoopInv s)
    (hs : s.stable = true) (hI : I s)
    (hr : s.rephasing = true) (hf : ¬ Flagged (s.rephaseG hk hs hI))
    (hcons : (s.rephaseG hk hs hI).inconsistent = false) : Prog s (s.rephaseG hk hs hI) := by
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
  have main : ∀ (u : Solver) (hsu : u.stable = true) (hWu : W u), TKey u = TKey s →
      ¬ Flagged (u.resetPhasesG hk.warm hsu hWu) → (u.resetPhasesG hk.warm hsu hWu).inconsistent = false →
      Prog s (u.resetPhasesG hk.warm hsu hWu) := by
    intro u hsu hWu hu hf hcons
    rw [resetPhases_eq] at hf hcons ⊢
    by_cases c1 : ((u.stats.rephased - 1) % 6 == 0 || (u.stats.rephased - 1) % 6 == 3) = true
    · rw [ite_eq_left c1] at hf hcons ⊢; exact key _ _ ((rephaseBest_tk u).trans hu) hf hcons
    rw [ite_eq_right c1] at hf hcons ⊢
    by_cases c2 : ((u.stats.rephased - 1) % 6 == 1 || (u.stats.rephased - 1) % 6 == 4) = true
    · rw [ite_eq_left c2] at hf hcons ⊢; exact key _ _ ((walk_tk hk.warm u hsu hWu).trans hu) hf hcons
    rw [ite_eq_right c2] at hf hcons ⊢
    by_cases c3 : ((u.stats.rephased - 1) % 6 == 2) = true
    · rw [ite_eq_left c3] at hf hcons ⊢; exact key _ _ ((rephaseConstant_tk u _).trans hu) hf hcons
    rw [ite_eq_right c3] at hf hcons ⊢
    exact key _ _ ((rephaseConstant_tk u _).trans hu) hf hcons
  unfold rephaseG at hf hcons ⊢
  exact main _ _ _ (show TKey (INC! s.backtrackPropagateAndFlushTrailG rephased) = TKey s from bpft_tk s) hf hcons

end Solver
end LeanKissat
