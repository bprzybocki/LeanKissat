import LeanKissat.Proofs.SchedFrame

/-!
# The search loop (`while (!res)` in `kissat_search`)

The loop recurses on the measure `(2^64 - CONFLICTS, budget, unassigned)`, ordered
lexicographically:
* a conflict increases `CONFLICTS`;
* between conflicts every scheduled procedure fires at most once per limit (its limit moves
  past `CONFLICTS`), which decreases `budget` (`iterating` is cleared, mode switches at most
  twice; reduction and reordering may fire once more after their counter wrapped around,
  `countedTerm`);
* a decision assigns an unassigned variable.

Documented change (C fails here, see `Proofs/README.md`, Termination): when `CONFLICTS` would
wrap around past `2^64` the loop stops with `unknown` (`overflowed`). C would keep running with
wrapped limits (`CONFLICTS + delta` below `CONFLICTS`), after which for example `kissat_reducing`
holds in every iteration and the search never decides again. A limit addition that would wrap
stops in the same way (`conflictsPlus`).
-/

namespace LeanKissat
namespace Solver

@[inline] def ind (b : Bool) : Nat := if b then 1 else 0

/-- Mode switches still possible before the next conflict. -/
def modeTerm (s : Solver) : Nat :=
  if s.options.stable != 1 then 0
  else if s.limits.modeCount &&& 1 != 0 then 1
  else 2 * ind (Decidable.decide (s.limits.modeConflicts ≤ s.nConflicts))

/-- Restarts still possible before the next conflict. -/
def restartTerm (s : Solver) : Nat :=
  if s.stable then ind s.reluctant.trigger
  else ind (Decidable.decide (s.limits.restartConflicts ≤ s.nConflicts))

/-- The firings still possible before the next conflict of a procedure with the limit `lim` and
  the counter `count`: one once the limit is reached, and one more if its `INC (count)` then wraps
  around. The delta of `UPDATE_CONFLICT_LIMIT` is then scaled by the count `0` (as in C), so the
  limit may stay reached; the next firing counts `1` and moves the limit past `CONFLICTS`. -/
def countedTerm (lim count n : UInt64) : Nat :=
  ind (Decidable.decide (lim ≤ n)) + ind (Decidable.decide (lim ≤ n ∧ count.toNat + 1 = 2 ^ 64))

/-- The scheduled procedures other than restarts and mode switches. -/
def budgetOther (s : Solver) : Nat :=
  countedTerm s.limits.reduceConflicts s.nReductions s.nConflicts +
    countedTerm s.limits.reorderConflicts s.nReordered s.nConflicts +
    ind (Decidable.decide (s.limits.rephaseConflicts < s.nConflicts)) +
    ind (Decidable.decide (s.limits.probeConflicts < s.nConflicts)) +
    ind (Decidable.decide (s.limits.eliminateConflicts ≤ s.nConflicts))

/-- The scheduled procedures that can still run before the next conflict (a mode switch may
  re-enable one restart, hence its weight 2). -/
def budgetRest (s : Solver) : Nat := budgetOther s + 2 * modeTerm s + restartTerm s

/-- The scheduled events that can still happen before the next conflict. -/
def budget (s : Solver) : Nat := ind s.iterating + 4 * budgetRest s

/-- The number of unassigned variables. -/
def unasg (s : Solver) : Nat :=
  ((List.range s.vars.toNat).filter (fun i => s.asg.values.get! (2 * i) == 0)).length

/-- The invariant of the search loop. -/
def LoopInv (s : Solver) : Prop :=
  (∃ Φ, SearchInv Φ s) ∧ s.inconsistent = false ∧ ∃ o : Options, s.options = o.clamp

/-- The invariant of the propagated states of the search loop, on which the procedures are
  scheduled. -/
def StepInv (s : Solver) : Prop :=
  LoopInv s ∧ s.propagate = s.trailL.length ∧ (s.level = 0 → s.asg.unflushed = 0) ∧ s.outOfResources = false

/-- The outcome of a scheduled procedure (or another step without conflict) on `s`: the options are
  kept and, unless `CONFLICTS` changed, the budget decreases. -/
def Prog (s t : Solver) : Prop :=
  t.options = s.options ∧ (t.nConflicts = s.nConflicts → budget t < budget s)

/-- Progress of the procedures scheduled by the search loop (on consistent, unflagged results). -/
structure ProcsProg (P : Procedures StepInv) : Prop where
  reduce : ∀ s (h : StepInv s) (hr : s.reducing = true), (P.reduce s h hr).1 = 0 →
    ¬ Flagged (P.reduce s h hr).2 → (P.reduce s h hr).2.inconsistent = false → Prog s (P.reduce s h hr).2
  reorder : ∀ s (h : StepInv s) (hr : s.reordering = true), ¬ Flagged (P.reorder s h hr) →
    (P.reorder s h hr).inconsistent = false → Prog s (P.reorder s h hr)
  rephase : ∀ s (h : StepInv s) (hr : s.rephasing = true), ¬ Flagged (P.rephase s h hr) →
    (P.rephase s h hr).inconsistent = false → Prog s (P.rephase s h hr)
  probe : ∀ s (h : StepInv s) (hr : s.probingP = true), (P.probe s h hr).1 = 0 →
    ¬ Flagged (P.probe s h hr).2 → (P.probe s h hr).2.inconsistent = false → Prog s (P.probe s h hr).2
  eliminate : ∀ s (h : StepInv s) (hr : s.eliminating = true), (P.eliminate s h hr).1 = 0 →
    ¬ Flagged (P.eliminate s h hr).2 → (P.eliminate s h hr).2.inconsistent = false →
    Prog s (P.eliminate s h hr).2

theorem budget_congr {s t : Solver} (hk : SKey t = SKey s) (hi : t.iterating = s.iterating)
    (hc : t.nConflicts = s.nConflicts) : budget t = budget s := by
  simp only [SKey, Prod.mk.injEq] at hk
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hk
  simp only [budget, budgetRest, budgetOther, modeTerm, restartTerm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, hi, hc]

/-- A propagation conflict counts one conflict. -/
theorem prop_conflict_inc {s s1 : Solver} {c : CRef} (hp : s.searchPropagateG = (s1, some c)) :
    s1.nConflicts = s.nConflicts + 1 := by
  have := searchPropagate_nc s
  rw [hp] at this; simpa using this

theorem Flagged.of_bool {s : Solver} (hf : ¬ (s.overflowed || s.outOfResources) = true) :
    ¬ Flagged s := by
  unfold Flagged; intro h; apply hf; rcases h with h | h <;> simp [h]

theorem outOfResources_of_bool {s : Solver} (hf : ¬ (s.overflowed || s.outOfResources) = true) :
    s.outOfResources = false := by
  cases h : s.outOfResources
  · rfl
  · exact absurd (by simp [h]) hf

/-- The certificate of the propagation of the search loop: the trail stays within `vars`. -/
theorem loopPropPre {s : Solver} (h : LoopInv s) : PropPre none s := by
  obtain ⟨⟨Φ, hS⟩, -⟩ := h
  exact propPre_of_sinv hS.inv hS.invS

theorem spG {s : Solver} {r : Solver × Option CRef} (h : LoopInv s) (hp : s.searchPropagate (loopPropPre h) = r) :
    s.searchPropagateG = r := by
  rw [← searchPropagate_eqG s (loopPropPre h)]; exact hp

/-- The bumps of the conflict analysis after a propagation conflict get the queue invariant. -/
theorem anaPre_loop {s s1 : Solver} {c : CRef} (h : LoopInv s) (hp : s.searchPropagateG = (s1, some c)) :
    AnaPre s1 c := by
  obtain ⟨⟨Φ, hS⟩, _, _⟩ := h
  have sp := searchProp_spec hS
  rw [hp] at sp
  obtain ⟨b1, -, -, -, -, b6, -⟩ := sp.2.2 c rfl
  exact anaPre_of b1 b6

theorem inv_after_analyze {s s1 s2 : Solver} {c : CRef} (h : LoopInv s)
    (hp : s.searchPropagateG = (s1, some c)) (ha : s1.analyzeP c = (0, s2))
    (hf : ¬ (s2.overflowed || s2.outOfResources) = true) : LoopInv s2 := by
  obtain ⟨⟨Φ, hS⟩, _, o, ho⟩ := h
  have sp := searchProp_spec hS
  rw [hp] at sp
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := sp.2.2 c rfl
  have a := searchAnalyze_spec b1 b2 b3 b4 b5 b6 b7 b8
  have a0 := analyze_spec b1 b2
  rw [ha] at a a0
  have hnf := Flagged.of_bool hf
  rcases a.2.2 rfl with hfl | ⟨a1, _, a3⟩
  · exact absurd hfl hnf
  · refine ⟨⟨Φ, a1⟩, a3, o, ?_⟩
    rcases a0.2.2 rfl with e | e | e
    · exact absurd (Or.inl e) hnf
    · exact absurd (Or.inr e) hnf
    · have h1 := PKey.sk (searchPropagate_pk s)
      rw [hp] at h1
      simp only [SKey, Prod.mk.injEq] at h1
      rw [Flg.options e.incons, h1.1, ho]

theorem iterate_prog (t : Solver) (hi : t.iterating = true) : Prog t { t with iterating := false } := by
  refine ⟨rfl, fun _ => ?_⟩
  have e : budgetRest { t with iterating := false } = budgetRest t := rfl
  unfold budget; rw [e]; simp only [hi, ind, ite_true, Bool.false_eq_true, ite_false]; omega

theorem conflictsPlus_cases (s : Solver) (d : UInt64) :
    ((s.conflictsPlus d).2 = { s with overflowed := true }) ∨
    ((s.conflictsPlus d).2 = s ∧ (s.conflictsPlus d).1.toNat = s.nConflicts.toNat + d.toNat) := by
  unfold conflictsPlus addOverflow
  dsimp only
  split
  · exact Or.inl rfl
  · rename_i h
    refine Or.inr ⟨rfl, ?_⟩
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, Nat.not_lt] at h ⊢
    have := UInt64.toNat_lt d; have := UInt64.toNat_lt s.nConflicts
    by_cases hm : s.nConflicts.toNat + d.toNat < 2 ^ 64
    · exact Nat.mod_eq_of_lt hm
    · exfalso; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

theorem reuseTrail_mk (s : Solver) (hd : DecPre s) : MKey (s.reuseTrail hd).2 = MKey s := by
  unfold reuseTrail
  simp only [Id.run]
  split
  · rfl
  · have h := nextDecisionVariable_mk s hd
    generalize s.nextDecisionVariable hd = R at h ⊢
    obtain ⟨i, u⟩ := R
    dsimp only at h ⊢
    split <;> simp only [bind, pure] <;> exact h

theorem one_le_max (x : UInt64) : 1 ≤ (max x 1).toNat := by
  simp only [max]
  split
  · simp
  · rename_i hh; simp only [UInt64.le_iff_toNat_le, Nat.not_le] at hh; simp at hh; omega

theorem restarting_true {t t' : Solver} (hr : t.restarting = (true, t')) :
    t.limits.restartConflicts ≤ t.nConflicts ∧
    ((t.stable = true ∧ t.reluctant.trigger = true ∧ t' = { t with reluctant := { t.reluctant with trigger := false } }) ∨
      (t.stable = false ∧ t' = t)) := by
  unfold restarting at hr
  split at hr
  · simp at hr
  split at hr
  · simp at hr
  split at hr
  · simp at hr
  rename_i hlt
  refine ⟨by simp only [UInt64.lt_iff_toNat_lt, Nat.not_lt] at hlt; exact UInt64.le_iff_toNat_le.mpr hlt, ?_⟩
  split at hr
  · rename_i hst
    left
    generalize hT : t.reluctant.triggered = T at hr
    obtain ⟨b, r⟩ := T
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    unfold Reluctant.triggered at hT
    split at hT
    · simp at hT
    · rename_i htr
      simp only [Prod.mk.injEq] at hT
      refine ⟨hst, by simpa using htr, by rw [← hT.2]⟩
  · rename_i hst
    simp only [Prod.mk.injEq] at hr
    exact Or.inr ⟨by simpa using hst, hr.2.symm⟩

theorem MKey.fields {s t : Solver} (h : MKey t = MKey s) :
    t.options = s.options ∧ t.stable = s.stable ∧ t.reluctant.trigger = s.reluctant.trigger ∧
    t.limits.reduceConflicts = s.limits.reduceConflicts ∧ t.limits.modeCount = s.limits.modeCount ∧
    t.limits.modeConflicts = s.limits.modeConflicts ∧ t.limits.restartConflicts = s.limits.restartConflicts ∧
    t.limits.reorderConflicts = s.limits.reorderConflicts ∧ t.limits.rephaseConflicts = s.limits.rephaseConflicts ∧
    t.limits.probeConflicts = s.limits.probeConflicts ∧ t.limits.eliminateConflicts = s.limits.eliminateConflicts ∧
    t.nReductions = s.nReductions ∧ t.nReordered = s.nReordered ∧
    t.iterating = s.iterating ∧ t.nConflicts = s.nConflicts := by
  simp only [MKey, SKey, Prod.mk.injEq] at h
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, b, c⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, b, c⟩

theorem restart_prog {t t' : Solver} (h : LoopInv t) (hr : t.restarting = (true, t')) (hd : DecPre t')
    (hf : ¬ Flagged (t'.restart hd)) : Prog t (t'.restart hd) := by
  obtain ⟨hle, hc⟩ := restarting_true hr
  unfold restart at hf ⊢
  dsimp only at hf ⊢
  have hm := reuseTrail_mk (INC! t' restarts) (decPre_key (s := t') rfl hd)
  generalize (INC! t' restarts).reuseTrail (decPre_key (s := t') rfl hd) = R at hm hf ⊢
  obtain ⟨lvl, u⟩ := R
  dsimp only at hm hf ⊢
  have hb := backtrackInConsistentState_mk u lvl
  generalize u.backtrackInConsistentState lvl = v at hb hf ⊢
  have hv : MKey v = MKey t' := hb.trans (hm.trans rfl)
  rcases hc with ⟨hst, htr, rfl⟩ | ⟨hst, rfl⟩
  · have e := MKey.fields hv
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := e
    simp only at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
    rw [ite_eq_right (by simp [e2, hst])] at hf ⊢
    refine ⟨e1, fun _ => ?_⟩
    unfold budget budgetRest budgetOther modeTerm restartTerm
    rw [e1, e2, e3, e4, e5, e6, e8, e9, e10, e11, e12, e13, e14, e15, hst, htr]
    simp only [ind, ite_true, Bool.false_eq_true, ite_false]
    omega
  · have e := MKey.fields hv
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := e
    rw [ite_eq_left (by simp [e2, hst])] at hf ⊢
    unfold updateFocusedRestartLimit at hf ⊢
    dsimp only at hf ⊢
    generalize hd : max _ (1 : UInt64) = d at hf ⊢
    have hd1 : 1 ≤ d.toNat := by rw [← hd]; exact one_le_max _
    rcases conflictsPlus_cases v d with c | ⟨c1, c2⟩
    · exfalso; apply hf; rw [c]; exact Or.inl rfl
    · rw [c1]
      refine ⟨e1, fun _ => ?_⟩
      unfold budget budgetRest budgetOther modeTerm restartTerm
      simp only
      rw [e1, e2, e4, e5, e6, e8, e9, e10, e11, e12, e13, e14, e15, hst]
      have h1 : Decidable.decide ((v.conflictsPlus d).1 ≤ t'.nConflicts) = false := by
        simp only [decide_eq_false_iff_not, UInt64.le_iff_toNat_le, Nat.not_le]; rw [c2, e15]; omega
      have h2 : Decidable.decide (t'.limits.restartConflicts ≤ t'.nConflicts) = true := by simpa using hle
      simp only [Bool.false_eq_true, h1, h2, ind, ↓reduceIte]
      omega

theorem markFixedLiteral_fields (s : Solver) (lit : Lit) :
    (s.markFixedLiteral lit).vars = s.vars ∧ (s.markFixedLiteral lit).overflowed = s.overflowed := by
  have h : ∀ (t : Solver) (idx : UInt32), (t.deactivateVariable idx).vars = t.vars ∧
      (t.deactivateVariable idx).overflowed = t.overflowed := by
    intro t idx; unfold deactivateVariable; dsimp only; split <;> exact ⟨rfl, rfl⟩
  exact h (s.setVarFlag (IDX lit) VarFlags.fixed true) (IDX lit)

theorem assign_facts (s : Solver) (probing : Bool) (k : UInt32) (b : Bool) (lit : Lit) (r : UInt32) :
    (s.assign probing k b lit r).asg = s.asg.assign probing k b lit r ∧
    (s.assign probing k b lit r).vars = s.vars ∧ (s.assign probing k b lit r).nConflicts = s.nConflicts ∧
    (s.assign probing k b lit r).iterating = s.iterating ∧
    (s.assign probing k b lit r).overflowed = s.overflowed := by
  unfold assign; dsimp only
  split
  · have := markFixedLiteral_pk s lit
    simp only [PKey, Prod.mk.injEq] at this
    exact ⟨by rw [markFixedLiteral_asg], (markFixedLiteral_fields s lit).1, markFixedLiteral_nc _ _, this.2.2.1,
      (markFixedLiteral_fields s lit).2⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem decide_prog (t : Solver) (h : LoopInv t) (hu : t.asg.unassigned ≠ 0) (hdp : DecPre t)
    (hf : ¬ Flagged (t.decide hdp)) :
    (t.decide hdp).nConflicts = t.nConflicts ∧ (t.decide hdp).options = t.options ∧
      budget (t.decide hdp) = budget t ∧ unasg (t.decide hdp) < unasg t := by
  obtain ⟨⟨Φ, hS⟩, _, _⟩ := h
  have hsk := decide_sk t hdp
  have hvs := hS.inv.core.sizes.1
  rw [decide_eq] at hf hsk ⊢
  have h0 : DKey t.decideStart = DKey t := by unfold decideStart; split <;> rfl
  have hd := nextDecisionVariable_dk t.decideStart (decPre_decideStart hdp)
  have hS0 : SFr t.decideStart { t with level := t.level + 1 } := by unfold decideStart; split <;> sf_rfl
  have hg := (decide_parts hS.inv hS.act hu hS0 (decPre_decideStart hdp)).2
  generalize t.decideStart.nextDecisionVariable (decPre_decideStart hdp) = R at hf hsk hd hg ⊢
  obtain ⟨idx, u⟩ := R
  dsimp only at hf hsk hd hg ⊢
  obtain ⟨hidx, hc2, -⟩ := hg
  unfold decideOn at hf hsk ⊢
  dsimp only at hf hsk ⊢
  rcases hd with hd | hd
  · rw [h0] at hd
    simp only [DKey, Prod.mk.injEq] at hd
    obtain ⟨d1, d2, d3, d4, _⟩ := hd
    generalize hl : (if u.decidePhase idx then LIT idx else NOT (LIT idx)) = lit at hf hsk ⊢
    unfold assignDecision at hf hsk ⊢
    obtain ⟨a1, a2, a3, a4, _⟩ := assign_facts (u.pushFrame lit) (u.pushFrame lit).probing
      (u.pushFrame lit).level false lit DECISION_REASON
    have hc' : (u.pushFrame lit |>.assign (u.pushFrame lit).probing (u.pushFrame lit).level false lit
        DECISION_REASON).nConflicts = t.nConflicts := by rw [a3, ← d2]; rfl
    have hi' : (u.pushFrame lit |>.assign (u.pushFrame lit).probing (u.pushFrame lit).level false lit
        DECISION_REASON).iterating = t.iterating := by rw [a4, ← d1]; rfl
    refine ⟨hc', by simp only [SKey, Prod.mk.injEq] at hsk; exact hsk.1, budget_congr hsk hi' hc', ?_⟩
    -- the decision variable becomes assigned
    have hvars : (u.pushFrame lit |>.assign (u.pushFrame lit).probing (u.pushFrame lit).level false lit
        DECISION_REASON).vars = t.vars := by rw [a2, ← d4]; rfl
    have hvb := hS.inv.ws.varsBound
    have hL : (LIT idx).toNat = 2 * idx.toNat := LIT_toNat' idx (by omega)
    have hN : (NOT (LIT idx)).toNat = 2 * idx.toNat + 1 := by
      rw [NOT_toNat_of, hL]; simp
    have hlit : (lit.toNat = 2 * idx.toNat ∧ (NOT lit).toNat = 2 * idx.toNat + 1) ∨
        (lit.toNat = 2 * idx.toNat + 1 ∧ (NOT lit).toNat = 2 * idx.toNat) := by
      rw [← hl]; split
      · exact Or.inl ⟨hL, hN⟩
      · right; refine ⟨hN, ?_⟩; rw [NOT_NOT]; exact hL
    have hval : (u.pushFrame lit).asg = t.asg := by rw [← d3]; rfl
    unfold unasg
    rw [hvars, a1, hval]
    apply filter_len_lt _ _ _ _ idx.toNat (List.mem_range.mpr hidx) List.nodup_range
    · simp only [beq_iff_eq]
      rw [hL] at hc2; exact hc2
    · simp only [beq_eq_false_iff_ne, ne_eq]
      unfold Asg.assign; dsimp only
      rcases hlit with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [ByteArray.get!_set!_ne _ _ _ _ (by omega), ← e1, ByteArray.get!_set!_self _ _ _ (by omega)]
        decide
      · rw [← e2, ByteArray.get!_set!_self _ _ _ (by simp; omega)]; decide
    · intro x hx
      simp only [beq_iff_eq] at hx ⊢
      exact Classical.byContradiction fun hne => Asg.assign_vmono _ _ _ _ _ _ _ hne hx
  · exfalso; apply hf
    unfold assignDecision
    obtain ⟨_, _, _, _, a5⟩ := assign_facts (u.pushFrame (if u.decidePhase idx then LIT idx else NOT (LIT idx)))
      (u.pushFrame (if u.decidePhase idx then LIT idx else NOT (LIT idx))).probing
      (u.pushFrame (if u.decidePhase idx then LIT idx else NOT (LIT idx))).level false
      (if u.decidePhase idx then LIT idx else NOT (LIT idx)) DECISION_REASON
    exact Or.inl (by rw [a5]; exact hd)

/-- The fields of the measure other than the mode limits and the restart limit/trigger. -/
def OKey (s : Solver) :=
  (s.options, s.iterating, s.nConflicts, s.limits.reduceConflicts, s.limits.reorderConflicts,
    s.limits.rephaseConflicts, s.limits.probeConflicts, s.limits.eliminateConflicts, s.nReductions,
    s.nReordered)

theorem budgetOther_congr {s t : Solver} (h : OKey t = OKey s) : budgetOther t = budgetOther s := by
  simp only [OKey, Prod.mk.injEq] at h
  obtain ⟨_, _, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  simp only [budgetOther, h3, h4, h5, h6, h7, h8, h9, h10]

theorem OKey.of_mk {s t : Solver} (h : MKey t = MKey s) : OKey t = OKey s := by
  obtain ⟨e1, _, _, e4, _, _, _, e8, e9, e10, e11, e12, e13, e14, e15⟩ := MKey.fields h
  simp only [OKey, e1, e4, e8, e9, e10, e11, e12, e13, e14, e15]

theorem restartTerm_le (s : Solver) : restartTerm s ≤ 1 := by
  unfold restartTerm ind; split <;> split <;> omega

/-- Flags are only set. -/
def FUp (s t : Solver) : Prop := Flagged s → Flagged t

theorem FUp.trans {a b c : Solver} (h1 : FUp a b) (h2 : FUp b c) : FUp a c := fun h => h2 (h1 h)

theorem conflictsPlus_flagUp (s : Solver) (d : UInt64) : FUp s (s.conflictsPlus d).2 := by
  intro h
  rcases conflictsPlus_cases s d with c | ⟨c, _⟩
  · rw [c]; exact Or.inl rfl
  · rw [c]; exact h

theorem updateModeLimit_facts (s : Solver) (δ : UInt64) :
    OKey (s.updateModeLimit δ) = OKey s ∧ (s.updateModeLimit δ).stable = s.stable ∧
    (s.updateModeLimit δ).limits.modeCount = s.limits.modeCount ∧
    (s.updateModeLimit δ).limits.restartConflicts = s.limits.restartConflicts ∧
    (s.updateModeLimit δ).reluctant = s.reluctant ∧ FUp s (s.updateModeLimit δ) ∧
    ((s.limits.modeCount &&& 1 != 0) = false → ¬ Flagged (s.updateModeLimit δ) →
      s.nConflicts < (s.updateModeLimit δ).limits.modeConflicts) := by
  unfold updateModeLimit initAverages modifyAverages
  dsimp only
  split
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun h => by rename_i hh; simp [hh] at h⟩
    all_goals first | rfl | (intro hf; exact hf)
  · rename_i hm
    dsimp only
    generalize hd : max _ (1 : UInt64) = d
    have hd1 : 1 ≤ d.toNat := by rw [← hd]; exact one_le_max _
    rcases conflictsPlus_cases ({ s with averages := (s.averages.modify (if s.stable = true then 1 else 0) (fun a => a.init s.options.emafast s.options.emaslow)) }) d with c | ⟨c1, c2⟩
    · rw [c]
      exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => Or.inl rfl, fun _ hf => absurd (Or.inl rfl) hf⟩
    · rw [c1]
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun h => h, fun _ _ => ?_⟩
      show s.nConflicts < (Solver.conflictsPlus _ d).1
      rw [UInt64.lt_iff_toNat_lt, c2]; simp only; omega

theorem updateFocusedRestartLimit_facts (s : Solver) :
    OKey s.updateFocusedRestartLimit = OKey s ∧ s.updateFocusedRestartLimit.stable = s.stable ∧
    s.updateFocusedRestartLimit.limits.modeCount = s.limits.modeCount ∧
    s.updateFocusedRestartLimit.limits.modeConflicts = s.limits.modeConflicts ∧
    FUp s s.updateFocusedRestartLimit := by
  unfold updateFocusedRestartLimit
  dsimp only
  generalize max _ (1 : UInt64) = d
  rcases conflictsPlus_cases s d with c | ⟨c1, _⟩
  · rw [c]; exact ⟨rfl, rfl, rfl, rfl, fun _ => Or.inl rfl⟩
  · rw [c1]; exact ⟨rfl, rfl, rfl, rfl, fun h => h⟩

theorem startRandomSequence_flagUp (s : Solver) : FUp s s.startRandomSequence := by
  intro h
  unfold startRandomSequence
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · exact h
  dsimp only
  split
  · exact h
  · exact h

theorem updateScoresLoop_flags (n : Nat) : ∀ (s : Solver) (i : Nat), FUp s (updateScoresLoop n s i) := by
  intro s i
  fun_induction updateScoresLoop n s i with
  | case1 s i h idx s' ih => intro hf; apply ih; dsimp only [s']; split <;> exact hf
  | case2 => exact fun h => h

theorem parity_succ (x : UInt64) : ((x + 1) &&& 1 != 0) = !(x &&& 1 != 0) := by
  have h1 : ∀ y : UInt64, (y &&& 1).toNat = y.toNat % 2 := by
    intro y; rw [UInt64.toNat_and]; simp [Nat.and_one_is_mod]
  have hx := UInt64.toNat_lt x
  cases e : (x &&& 1 != 0) <;> simp only [bne_iff_ne, ne_eq, Bool.not_false, Bool.not_true,
    bne_eq_false_iff_eq, ← UInt64.toNat_inj, h1, UInt64.toNat_add, UInt64.toNat_one] at e ⊢ <;> simp at e ⊢ <;> omega

theorem switchTail_facts (s : Solver) (δ : UInt64) :
    OKey (switchTail s δ) = OKey s ∧ (switchTail s δ).limits.modeCount = s.limits.modeCount ∧
    FUp s (switchTail s δ) ∧
    ((s.limits.modeCount &&& 1 != 0) = false → ¬ Flagged (switchTail s δ) →
      s.nConflicts < (switchTail s δ).limits.modeConflicts) := by
  unfold switchTail
  split
  · dsimp only
    obtain ⟨a1, _, a3, _, _, a6, a7⟩ := updateModeLimit_facts { s with stable := false } δ
    generalize ({ s with stable := false } : Solver).updateModeLimit δ = u at a1 a3 a6 a7
    obtain ⟨b1, _, b3, b4, b5⟩ := updateFocusedRestartLimit_facts ({ u with queue := u.queue.resetSearch } : Solver)
    refine ⟨b1.trans (a1.trans rfl), b3.trans (a3.trans rfl), fun h => b5 (a6 h), fun hp hf => ?_⟩
    rw [b4]; exact a7 hp (fun h => hf (b5 h))
  · obtain ⟨a1, _, a3, _, _, a6, a7⟩ := updateModeLimit_facts { s with stable := true } δ
    generalize ({ s with stable := true } : Solver).updateModeLimit δ = u at a1 a3 a6 a7
    have hm := updateScoresLoop_mk u.initReluctant.vars.toNat u.initReluctant 0
    have hfl := updateScoresLoop_flags u.initReluctant.vars.toNat u.initReluctant 0
    unfold updateScores
    obtain ⟨e1, _, _, _, e5, e6, _, _, _, _, _, _, _, _, _⟩ := MKey.fields hm
    refine ⟨(OKey.of_mk hm).trans (a1.trans rfl), e5.trans (a3.trans rfl), fun h => hfl (a6 h), fun hp hf => ?_⟩
    rw [e6]; exact a7 hp (fun h => hf (hfl h))

theorem mode_prog (t : Solver) (hs : t.switchingSearchMode = true)
    (hf : ¬ Flagged t.switchSearchMode) : Prog t t.switchSearchMode := by
  have hopt : t.options.stable = 1 := by
    unfold switchingSearchMode at hs; split at hs
    · simp at hs
    · rename_i h1; simpa using h1
  rw [switchSearchMode_eq] at hf ⊢
  have k2 : OKey (switchPre t) = OKey t := rfl
  have m2 : (switchPre t).limits.modeCount = t.limits.modeCount + 1 := rfl
  have c2 : (switchPre t).nConflicts = t.nConflicts := rfl
  generalize switchPre t = s2 at hf k2 m2 c2 ⊢
  obtain ⟨g1, g2, g3, g4⟩ := switchTail_facts s2 (s2.stats.search_ticks - s2.mode.ticks)
  generalize switchTail s2 (s2.stats.search_ticks - s2.mode.ticks) = g at hf g1 g2 g3 g4 ⊢
  unfold switchFinish at hf ⊢
  generalize hgg : (g.modifyAverages fun a => { a with savedDecisions := g.stats.decisions }) = g' at hf ⊢
  have gk : MKey g' = MKey g := by rw [← hgg]; rfl
  have hfg : ¬ Flagged g := fun hh => hf (startRandomSequence_flagUp g' (by
    rw [← hgg]; unfold Flagged at hh ⊢; exact hh))
  have fk : MKey g'.startRandomSequence = MKey g' := by
    simp only [MKey, startRandomSequence_sk]
    have := startRandomSequence_ik g'
    simp only [IKey, Prod.mk.injEq] at this; rw [this.1, this.2]
  have fk2 := fk.trans gk
  have ok : OKey g'.startRandomSequence = OKey t := (OKey.of_mk fk2).trans (g1.trans k2)
  obtain ⟨f1, _, _, _, f5, f6, _, _, _, _, _, _, _, f12, f13⟩ := MKey.fields fk2
  simp only [OKey, Prod.mk.injEq] at k2 g1
  refine ⟨f1.trans (g1.1.trans k2.1), fun _ => ?_⟩
  have hO := budgetOther_congr ok
  have hr := restartTerm_le g'.startRandomSequence
  have hit : g'.startRandomSequence.iterating = t.iterating := f12.trans (g1.2.1.trans k2.2.1)
  have hcf : g'.startRandomSequence.nConflicts = t.nConflicts := f13.trans (g1.2.2.1.trans k2.2.2.1)
  have hmode : modeTerm g'.startRandomSequence + 1 ≤ modeTerm t := by
    unfold modeTerm
    rw [f1, g1.1, k2.1, hopt, f5, g2, m2, parity_succ, hcf, f6]
    cases hp : (t.limits.modeCount &&& 1 != 0)
    · have hle : t.limits.modeConflicts ≤ t.nConflicts := by
        unfold switchingSearchMode at hs
        rw [ite_eq_right (by simp [hopt]), ite_eq_right (by simp [hp])] at hs; simpa using hs
      simp [ind, hle]
    · have hlt := g4 (by rw [m2, parity_succ, hp]; rfl) hfg
      rw [c2] at hlt
      have : ¬ g.limits.modeConflicts ≤ t.nConflicts := by
        simp only [UInt64.lt_iff_toNat_lt] at hlt; simp only [UInt64.le_iff_toNat_le]; omega
      simp [ind, this]
  unfold budget budgetRest
  rw [hit, hO]
  omega

theorem Prog.out {s t : Solver} (h : Prog s t) :
    t.options = s.options ∧ (t.nConflicts = s.nConflicts →
      (budget t < budget s ∨ (budget t = budget s ∧ unasg t < unasg s))) :=
  ⟨h.1, fun e => Or.inl (h.2 e)⟩

/-- A step after a propagation without conflict, on the propagated state `t`. -/
theorem stepNone_prog {P : Procedures StepInv} (hP : ∀ Φ, ProcsOK Φ P) (hG : ProcsProg P) {t s2 : Solver}
    (h : StepInv t) (hn : searchStepNone P t h = (none, s2)) (hf : ¬ Flagged s2) :
    s2.options = t.options ∧ (s2.nConflicts = t.nConflicts →
      (budget s2 < budget t ∨ (budget s2 = budget t ∧ unasg s2 < unasg t))) := by
  obtain ⟨-, hpt, hu0, -⟩ := id h
  have hcons : s2.inconsistent = false := by
    obtain ⟨⟨Φ, hS⟩, hi, _⟩ := h.1
    have st := searchStepNone_spec (hP Φ) h hS hi hpt hu0
    rw [hn] at st
    rcases st.2.2 rfl with hfl | ⟨_, _, _, c⟩
    · exact absurd hfl hf
    · exact c
  unfold searchStepNone at hn
  by_cases hi : t.iterating = true
  · rw [ite_eq_left hi] at hn; cases hn; exact (iterate_prog t hi).out
  rw [ite_eq_right hi] at hn
  by_cases hu : (t.asg.unassigned == 0) = true
  · rw [dite_eq_left_of_eq_true (eq_true hu)] at hn; cases hn
  rw [dite_eq_right_of_eq_false (eq_false hu)] at hn
  by_cases ht : t.terminationFlagged = true
  · rw [ite_eq_left ht] at hn; cases hn
  rw [ite_eq_right ht] at hn
  by_cases hr : t.reducing = true
  · rw [dite_eq_left_of_eq_true (eq_true hr)] at hn
    generalize hR : P.reduce t h hr = R at hn
    obtain ⟨res, u⟩ := R
    dsimp only at hn
    by_cases h0 : (res != 0) = true
    · rw [ite_eq_left h0] at hn; cases hn
    · rw [ite_eq_right h0] at hn
      cases hn
      have e : (P.reduce t h hr).1 = 0 := by
        rw [hR]; simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h0; exact h0
      have := hG.reduce t h hr e (by rw [hR]; exact hf) (by rw [hR]; exact hcons)
      rw [hR] at this; exact this.out
  rw [dite_eq_right_of_eq_false (eq_false hr)] at hn
  by_cases hs : t.switchingSearchMode = true
  · rw [ite_eq_left hs] at hn; cases hn; exact (mode_prog t hs hf).out
  rw [ite_eq_right hs] at hn
  generalize P.decPre t h (by simpa using hu) = hdp at hn
  dsimp (config := { etaStruct := .none }) only at hn
  split at hn
  rename_i r t' hRs
  cases r with
  | true =>
    rw [dite_eq_left_of_eq_true (eq_true rfl)] at hn; cases hn
    exact (restart_prog h.1 hRs _ hf).out
  | false =>
  rw [dite_eq_right_of_eq_false (by simp)] at hn
  dsimp only at hn
  generalize restarting_decPre hRs hdp = hd' at hn
  generalize restarting_inv hRs (by simp) h = h' at hn
  have e := restarting_false hRs
  subst e
  by_cases ho : t'.reordering = true
  · rw [dite_eq_left_of_eq_true (eq_true ho)] at hn; cases hn; exact (hG.reorder t' h' ho hf hcons).out
  rw [dite_eq_right_of_eq_false (eq_false ho)] at hn
  by_cases ho2 : t'.rephasing = true
  · rw [dite_eq_left_of_eq_true (eq_true ho2)] at hn; cases hn; exact (hG.rephase t' h' ho2 hf hcons).out
  rw [dite_eq_right_of_eq_false (eq_false ho2)] at hn
  by_cases ho3 : t'.probingP = true
  · rw [dite_eq_left_of_eq_true (eq_true ho3)] at hn
    change (if ((P.probe t' h' ho3).1 != 0) = true then (some (P.probe t' h' ho3).1, (P.probe t' h' ho3).2)
      else (none, (P.probe t' h' ho3).2)) = (none, s2) at hn
    generalize hR : P.probe t' h' ho3 = R at hn
    obtain ⟨res, u⟩ := R
    by_cases h0 : (res != 0) = true
    · rw [ite_eq_left h0] at hn; cases hn
    · rw [ite_eq_right h0] at hn
      cases hn
      have e : (P.probe t' h' ho3).1 = 0 := by
        rw [hR]; simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h0; exact h0
      have := hG.probe t' h' ho3 e (by rw [hR]; exact hf) (by rw [hR]; exact hcons)
      rw [hR] at this; exact this.out
  rw [dite_eq_right_of_eq_false (eq_false ho3)] at hn
  by_cases ho4 : t'.eliminating = true
  · rw [dite_eq_left_of_eq_true (eq_true ho4)] at hn
    change (if ((P.eliminate t' h' ho4).1 != 0) = true then
      (some (P.eliminate t' h' ho4).1, (P.eliminate t' h' ho4).2)
      else (none, (P.eliminate t' h' ho4).2)) = (none, s2) at hn
    generalize hR : P.eliminate t' h' ho4 = R at hn
    obtain ⟨res, u⟩ := R
    by_cases h0 : (res != 0) = true
    · rw [ite_eq_left h0] at hn; cases hn
    · rw [ite_eq_right h0] at hn
      cases hn
      have e : (P.eliminate t' h' ho4).1 = 0 := by
        rw [hR]; simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h0; exact h0
      have := hG.eliminate t' h' ho4 e (by rw [hR]; exact hf) (by rw [hR]; exact hcons)
      rw [hR] at this; exact this.out
  rw [dite_eq_right_of_eq_false (eq_false ho4)] at hn
  by_cases hc : t'.conflictLimitHit = true
  · rw [ite_eq_left hc] at hn; cases hn
  rw [ite_eq_right hc] at hn
  by_cases hd : t'.decisionLimitHit = true
  · rw [ite_eq_left hd] at hn; cases hn
  rw [ite_eq_right hd] at hn
  cases hn
  obtain ⟨_, d2, d3, d4⟩ := decide_prog t' h'.1 (by simpa using hu) hd' hf
  exact ⟨d2, fun _ => Or.inr ⟨d3, d4⟩⟩

theorem filter_len_mono (L : List Nat) (p q : Nat → Bool) (h : ∀ x, p x = true → q x = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.filter_cons]
    by_cases hp : p x = true
    · simp [hp, h x hp]; omega
    · by_cases hq : q x = true
      · simp [hp, hq]; omega
      · simp [hp, hq]; omega

theorem unasg_le {s t : Solver} (hv : t.vars = s.vars) (hm : VMono s.asg.values t.asg.values) :
    unasg t ≤ unasg s := by
  unfold unasg
  rw [hv]
  apply filter_len_mono
  intro x hx
  simp only [beq_iff_eq] at hx ⊢
  exact Classical.byContradiction fun hne => hm _ hne hx

/-- Propagation without conflict keeps the scheduling fields and assigns variables only. -/
theorem prop_none_frame {s s1 : Solver} (h : LoopInv s) (hp : s.searchPropagateG = (s1, none)) :
    SKey s1 = SKey s ∧ s1.iterating = s.iterating ∧ s1.nConflicts = s.nConflicts ∧ unasg s1 ≤ unasg s := by
  obtain ⟨⟨Φ, hS⟩, _, _⟩ := h
  have hk := searchPropagate_pk s
  have hc := searchPropagate_nc s
  have hm := searchPropagate_vmono s
  have hv := (searchPropagate_spec hS.inv hS.invS).vars
  rw [hp] at hk hc hm hv
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at hc
  refine ⟨PKey.sk hk, ?_, hc, unasg_le hv hm⟩
  simp only [PKey, Prod.mk.injEq] at hk; exact hk.2.2.1

/-- The propagated state satisfies the loop invariant. -/
theorem prop_none_inv {s s1 : Solver} (h : LoopInv s) (hoor : s.outOfResources = false)
    (hp : s.searchPropagateG = (s1, none)) : StepInv s1 := by
  obtain ⟨⟨Φ, hS⟩, hi, o, ho⟩ := h
  obtain ⟨_, hn, _⟩ := searchProp_spec hS
  have huf := searchPropagate_unflushed s
  have hic := searchProp_incons hS
  have hk := PKey.sk (searchPropagate_pk s)
  have hoor1 := searchPropagate_oor s
  rw [hp] at hn huf hic hk hoor1
  obtain ⟨hs, hpp⟩ := hn rfl
  simp only [SKey, Prod.mk.injEq] at hk
  exact ⟨⟨⟨Φ, hs⟩, by rw [hic rfl]; exact hi, o, by rw [hk.1, ho]⟩, hpp, huf rfl, hoor1.trans hoor⟩

theorem inv_after_none {P : Procedures StepInv} (hP : ∀ Φ, ProcsOK Φ P) (hG : ProcsProg P) {s s1 s2 : Solver}
    (h : LoopInv s) (hoor : s.outOfResources = false) (hp : s.searchPropagateG = (s1, none))
    (hn : searchStepNone P s1 (prop_none_inv h hoor hp) = (none, s2))
    (hf : ¬ (s2.overflowed || s2.outOfResources) = true) : LoopInv s2 := by
  have hpi := prop_none_inv h hoor hp
  generalize (prop_none_inv h hoor hp) = h1 at hn
  obtain ⟨-, hpp, hu0, -⟩ := hpi
  obtain ⟨⟨Φ, hS⟩, hi, o, ho⟩ := h1.1
  have st := searchStepNone_spec (hP Φ) h1 hS hi hpp hu0
  rw [hn] at st
  rcases st.2.2 rfl with hfl | ⟨Φ', a, _, c⟩
  · exact absurd hfl (Flagged.of_bool hf)
  · obtain ⟨e2, _⟩ := stepNone_prog hP hG h1 hn (Flagged.of_bool hf)
    exact ⟨⟨Φ', a⟩, c, o, by rw [e2, ho]⟩

theorem none_progress {P : Procedures StepInv} (hP : ∀ Φ, ProcsOK Φ P) (hG : ProcsProg P) {s s1 s2 : Solver}
    (h : LoopInv s) (hoor : s.outOfResources = false) (hp : s.searchPropagateG = (s1, none))
    (hn : searchStepNone P s1 (prop_none_inv h hoor hp) = (none, s2))
    (hf : ¬ (s2.overflowed || s2.outOfResources) = true) (hc : s2.nConflicts = s.nConflicts) :
    budget s2 < budget s ∨ (budget s2 = budget s ∧ unasg s2 < unasg s) := by
  have hpi := prop_none_inv h hoor hp
  generalize (prop_none_inv h hoor hp) = h1 at hn
  obtain ⟨-, hpp, hu0, -⟩ := hpi
  obtain ⟨k1, i1, c1, u1⟩ := prop_none_frame h hp
  obtain ⟨_, b2⟩ := stepNone_prog hP hG h1 hn (Flagged.of_bool hf)
  have hb : budget s1 = budget s := budget_congr k1 i1 c1
  rw [← hb]
  rcases b2 (hc.trans c1.symm) with b | ⟨b, u⟩
  · exact Or.inl b
  · exact Or.inr ⟨b, by omega⟩

/-- The search loop (`while (!res)` in `kissat_search`), with the propagation of
  `searchStep` inlined (the measure compares `CONFLICTS` before and after it). -/
def searchLoopN (P : Procedures StepInv) (hP : ∀ Φ, ProcsOK Φ P) (hG : ProcsProg P) (s : Solver)
    (h : ¬ Flagged s → LoopInv s) : UInt32 × Solver :=
  if hfl : s.overflowed || s.outOfResources then (0, s) else
  match hp : s.searchPropagate (loopPropPre (h (Flagged.of_bool hfl))) with
  | (s1, some c) =>
    -- documented change: `CONFLICTS` wraps around past `2^64` (C keeps running)
    if hw : s1.nConflicts < s.nConflicts then (0, { s1 with overflowed := true }) else
    match ha : s1.analyze c (anaPre_loop (h (Flagged.of_bool hfl)) (spG (h (Flagged.of_bool hfl)) hp)) with
    | (res, s2) =>
      if hr : res != 0 then (res, s2)
      else if hf : s2.overflowed || s2.outOfResources then (0, s2)
      -- documented change: `CONFLICTS` wraps around past `2^64` (C keeps running)
      else if hw2 : s2.nConflicts < s1.nConflicts then (0, { s2 with overflowed := true })
      else searchLoopN P hP hG s2 (fun _ => inv_after_analyze (h (Flagged.of_bool hfl)) (spG (h (Flagged.of_bool hfl)) hp) (by
        rw [← analyze_eqP _ _ (anaPre_loop (h (Flagged.of_bool hfl)) (spG (h (Flagged.of_bool hfl)) hp))]
        simpa using ha.trans (by simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hr; rw [hr])) hf)
  | (s1, none) =>
    match hn : searchStepNone P s1 (prop_none_inv (h (Flagged.of_bool hfl)) (outOfResources_of_bool hfl) (spG (h (Flagged.of_bool hfl)) hp)) with
    | (some res, s2) => (res, s2)
    | (none, s2) =>
      if hf : s2.overflowed || s2.outOfResources then (0, s2)
      -- documented change: `CONFLICTS` wraps around past `2^64` (C keeps running)
      else if hw3 : s2.nConflicts < s.nConflicts then (0, { s2 with overflowed := true })
      else searchLoopN P hP hG s2 (fun _ => inv_after_none hP hG (h (Flagged.of_bool hfl)) (outOfResources_of_bool hfl) (spG (h (Flagged.of_bool hfl)) hp) hn hf)
termination_by (2 ^ 64 - s.nConflicts.toNat, budget s, unasg s)
decreasing_by
  · apply Prod.Lex.left
    have e := prop_conflict_inc (spG (h (Flagged.of_bool hfl)) hp)
    simp only [UInt64.lt_iff_toNat_lt, Nat.not_lt] at hw hw2
    have h1 : s1.nConflicts.toNat = s.nConflicts.toNat + 1 := by
      rw [e] at hw ⊢
      rw [UInt64.toNat_add] at hw ⊢
      have := UInt64.toNat_lt s.nConflicts
      by_cases hm : s.nConflicts.toNat + 1 < 2 ^ 64
      · simp only [UInt64.toNat_one] at hw ⊢; rw [Nat.mod_eq_of_lt hm]
      · exfalso; simp only [UInt64.toNat_one] at hw; rw [show s.nConflicts.toNat + 1 = 2 ^ 64 by omega] at hw
        simp at hw; omega
    have := UInt64.toNat_lt s2.nConflicts
    omega
  · by_cases hc : s2.nConflicts = s.nConflicts
    · have hb := none_progress hP hG (h (Flagged.of_bool hfl)) (outOfResources_of_bool hfl) (spG (h (Flagged.of_bool hfl)) hp) hn hf hc
      rw [hc]
      apply Prod.Lex.right
      rcases hb with h1 | ⟨h1, h2⟩
      · exact Prod.Lex.left _ _ h1
      · rw [h1]; exact Prod.Lex.right _ h2
    · apply Prod.Lex.left
      have h1 : s2.nConflicts.toNat ≠ s.nConflicts.toNat := fun e => hc (UInt64.toNat_inj.mp e)
      simp only [UInt64.lt_iff_toNat_lt, Nat.not_lt] at hw3
      have := UInt64.toNat_lt s2.nConflicts
      omega

/-! ### Soundness of the loop -/

/-- The search loop: 20 refutes `Φ`, 10 ends in a satisfying state. -/
theorem searchLoopN_spec {P : Procedures StepInv} (hP : ∀ Φ, ProcsOK Φ P) (hG : ProcsProg P) :
    ∀ (s : Solver) (h : ¬ Flagged s → LoopInv s) (Φ : (Nat → Bool) → Prop), SearchInv Φ s → s.inconsistent = false →
      ((searchLoopN P hP hG s h).1 = 20 → ¬ ∃ β, Φ β) ∧
      ((searchLoopN P hP hG s h).1 = 10 → ∃ Φ', SATState Φ' s (searchLoopN P hP hG s h).2) := by
  intro s h
  fun_induction searchLoopN P hP hG s h with
  | case3 s h hfl s1 c hp hw res s2 ha hr =>
    intro Φ hS hi
    have := stepSome_spec hS (spG (h (Flagged.of_bool hfl)) hp)
    rw [analyze_eqP] at ha
    rw [ha] at this
    dsimp only at this
    rw [ite_eq_left hr] at this
    exact ⟨fun e => this.1 (by simp at e; simp [e]), fun e => ⟨Φ, this.2.1 (by simp at e; simp [e])⟩⟩
  | case6 s h hfl s1 c hp hw res s2 ha hr hf hw2 ih =>
    intro Φ hS hi
    have := stepSome_spec hS (spG (h (Flagged.of_bool hfl)) hp)
    rw [analyze_eqP] at ha
    rw [ha] at this
    dsimp only at this
    rw [ite_eq_right hr] at this
    rcases this.2.2 rfl with hfl' | ⟨Φ', h', m, hc'⟩
    · exact absurd hfl' (Flagged.of_bool hf)
    · obtain ⟨i1, i2⟩ := ih Φ' h' hc'
      exact ⟨fun e => m.unsat (i1 e), fun e => by obtain ⟨Φ'', hS⟩ := i2 e; exact ⟨Φ'', hS.trans_left m.cov⟩⟩
  | case7 s h hfl s1 hp res s2 hn =>
    intro Φ hS hi
    have := stepNone_spec (hP Φ) hS hi (spG (h (Flagged.of_bool hfl)) hp)
      (prop_none_inv (h (Flagged.of_bool hfl)) (outOfResources_of_bool hfl) (spG (h (Flagged.of_bool hfl)) hp))
    rw [hn] at this
    exact ⟨fun e => this.1 (by simp at e; simp [e]), fun e => ⟨Φ, this.2.1 (by simp at e; simp [e])⟩⟩
  | case10 s h hfl s1 hp s2 hn hf hw3 ih =>
    intro Φ hS hi
    have := stepNone_spec (hP Φ) hS hi (spG (h (Flagged.of_bool hfl)) hp)
      (prop_none_inv (h (Flagged.of_bool hfl)) (outOfResources_of_bool hfl) (spG (h (Flagged.of_bool hfl)) hp))
    rw [hn] at this
    rcases this.2.2 rfl with hfl' | ⟨Φ', h', m, hc'⟩
    · exact absurd hfl' (Flagged.of_bool hf)
    · obtain ⟨i1, i2⟩ := ih Φ' h' hc'
      exact ⟨fun e => m.unsat (i1 e), fun e => by obtain ⟨Φ'', hS⟩ := i2 e; exact ⟨Φ'', hS.trans_left m.cov⟩⟩
  | case1 | case2 | case4 | case5 | case8 | case9 =>
    intro _ _ _; exact ⟨fun e => by simp at e, fun e => by simp at e⟩

end Solver
end LeanKissat
