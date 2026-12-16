import LeanKissat.Proofs.KittenSweep

/-!
# Kitten proofs for SAT sweeping: the ticks limit and the termination flag

The loops of `sweep_variable` (sweep.c) stop when `kitten_ticks_limit_hit` holds, and
`kitten_solve` answers 0 only when its own ticks limit is hit or the solver is terminated
(`kittenSolve_zero`). Sweeping sets kitten's limit to at least its own (`set_kitten_ticks_limit`)
and starts with the termination flag unset. Here: every API function used by sweeping, except
`kitten_set_ticks_limit`, keeps kitten's ticks limit and termination flag (`LFr`).
-/

namespace LeanKissat
namespace Kitten

/-- The ticks limit and the termination flag of a kitten. -/
def LV (k : Kitten) := (k.limitTicks, k.kissat.terminated)

/-- `k'` has the ticks limit and the termination flag of `k`. -/
def LFr (k k' : Kitten) : Prop := LV k' = LV k

theorem LFr.refl (k : Kitten) : LFr k k := rfl

theorem LFr.of {k k' : Kitten} (h : LV k' = LV k) : LFr k k' := h

theorem LFr.trans {a b c : Kitten} (h1 : LFr a b) (h2 : LFr b c) : LFr a c := Eq.trans h2 h1

theorem LFr.limit {k k' : Kitten} (h : LFr k k') : k'.limitTicks = k.limitTicks := by
  have := h; simp only [LFr, LV, Prod.mk.injEq] at this; exact this.1

theorem LFr.terminated {k k' : Kitten} (h : LFr k k') : k'.kissat.terminated = k.kissat.terminated := by
  have := h; simp only [LFr, LV, Prod.mk.injEq] at this; exact this.2

/-- A record update of fields other than the limit and the termination flag. -/
macro "lf_upd" : tactic => `(tactic| exact LFr.of rfl)

/-! ### The search -/



theorem watchKlause_ltk (k : Kitten) (lit ref : UInt32) : LFr k (k.watchKlause lit ref) := by
  unfold watchKlause watchKlauseOf; lf_upd

theorem connectNewKlause_ltk (k : Kitten) (ref : UInt32) : LFr k (k.connectNewKlause ref) := by
  unfold connectNewKlause
  dsimp only
  split
  · split
    · lf_upd
    · exact LFr.refl k
  · split
    · lf_upd
    · exact (watchKlause_ltk _ _ _).trans (watchKlause_ltk _ _ _)

theorem newLearnedKlause_ltk (k : Kitten) : LFr k k.newLearnedKlause.2 := by
  rw [newLearnedKlause_eq]
  split
  · lf_upd
  · exact ((LFr.of rfl : LFr k (lState k)).trans (connectNewKlause_ltk (lState k) _)).trans (LFr.of rfl)

theorem pushOtherReasons_ltk (k : Kitten) (c : Nat) (lit : UInt32) (i n : Nat) :
    LFr k (k.pushOtherReasons c lit i n) := by
  obtain ⟨R, e, -⟩ := pushOtherReasons_eq k c lit i n
  rw [e]; lf_upd

theorem rootAntecedents_ltk (k : Kitten) (lit reason : UInt32) :
    LFr k (k.rootAntecedents lit reason) := by
  unfold rootAntecedents
  split
  · have h1 : LFr k { k with resolved := k.resolved.push reason } := LFr.of rfl
    exact h1.trans (pushOtherReasons_ltk _ _ _ _ _)
  · exact LFr.refl k

theorem rootReason_ltk (k : Kitten) (lit reason : UInt32) : LFr k (k.rootReason lit reason).2 := by
  rw [rootReason_snd]
  split
  · have h1 := rootAntecedents_ltk k lit reason
    generalize k.rootAntecedents lit reason = k1 at h1
    have h2 : LFr k1 { k1 with klause := k1.klause.push lit } := LFr.of rfl
    have h3 := newLearnedKlause_ltk { k1 with klause := k1.klause.push lit }
    generalize ({ k1 with klause := k1.klause.push lit } : Kitten).newLearnedKlause.2 = k2 at h3
    have h4 : LFr k2 { k2 with resolved := #[], klause := #[] } := LFr.of rfl
    exact h1.trans (h2.trans (h3.trans h4))
  · exact LFr.refl k

theorem assign_ltk (k : Kitten) (lit reason : UInt32) : LFr k (k.assign lit reason) := by
  rw [assign_eq]
  have h1 : LFr k (assign0 k lit) := LFr.of rfl
  have h2 : LFr k (if k.level == 0 then (assign0 k lit).rootReason lit reason
      else (reason, assign0 k lit)).2 := by
    split
    · exact h1.trans (rootReason_ltk _ _ _)
    · exact h1
  generalize (if k.level == 0 then (assign0 k lit).rootReason lit reason
      else (reason, assign0 k lit)) = rr at h2
  exact h2.trans (LFr.of rfl)

/-! ### Conflict analysis, backtracking and decisions -/

theorem anaLits_ltk (c : Nat) (level : UInt32) (n : Nat) :
    ∀ (k : Kitten) (i : Nat) (op jump size : UInt32), LFr k (k.anaLits c level i n op jump size).1 := by
  intro k i
  induction h : n - i generalizing k i with
  | zero =>
    intro op jump size
    rw [anaLits, ite_eq_right (by omega)]
    exact LFr.refl k
  | succ m ih =>
    intro op jump size
    rw [anaLits, ite_eq_left (by omega)]
    dsimp only
    split
    · exact ih k (i + 1) (by omega) _ _ _
    · split
      · split
        · split
          · exact (LFr.of rfl).trans (ih _ (i + 1) (by omega) _ _ _)
          · exact (LFr.of rfl).trans (ih _ (i + 1) (by omega) _ _ _)
        · exact (LFr.of rfl).trans (ih _ (i + 1) (by omega) _ _ _)
      · exact (LFr.of rfl).trans (ih _ (i + 1) (by omega) _ _ _)

theorem anaLoop_ltk (level : UInt32) :
    ∀ (p : Nat) (k : Kitten) (reason : UInt32) (op jump size : UInt32),
      LFr k (k.anaLoop level reason p op jump size).1 := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro k reason op jump size
    rw [anaLoop]
    dsimp only
    have h1 : LFr k { k with resolved := k.resolved.push reason } := LFr.of rfl
    have h2 := anaLits_ltk reason.toNat level
      (({ k with resolved := k.resolved.push reason } : Kitten).ksize reason.toNat).toNat
      { k with resolved := k.resolved.push reason } 0 op jump size
    generalize ({ k with resolved := k.resolved.push reason } : Kitten).anaLits reason.toNat level 0
      (({ k with resolved := k.resolved.push reason } : Kitten).ksize reason.toNat).toNat op jump size
      = r at h2
    obtain ⟨k1, op1, jump1, size1⟩ := r
    dsimp only at h2 ⊢
    split
    · exact h1.trans h2
    · rename_i hp
      split
      · exact h1.trans h2
      · exact (h1.trans h2).trans (ih _ (findMarked_lt _ p hp) _ _ _ _ _)

theorem enqueue_ltk (k : Kitten) (idx : UInt32) : LFr k (k.enqueue idx) := by
  unfold enqueue
  dsimp only
  split <;> lf_upd

theorem dequeue_ltk (k : Kitten) (idx : UInt32) : LFr k (k.dequeue idx) := by
  unfold dequeue
  dsimp only
  split <;> split <;> lf_upd

theorem bumpLoop_ltk (an : Array UInt32) :
    ∀ (k : Kitten) (i : Nat), LFr k (k.bumpLoop an i) := by
  intro k i
  induction h : an.size - i generalizing k i with
  | zero =>
    rw [bumpLoop, ite_eq_right (by omega)]
    exact LFr.refl k
  | succ m ih =>
    rw [bumpLoop, ite_eq_left (by omega)]
    dsimp only
    have h1 : LFr k { k with marks := k.marks.set! an[i]!.toNat false } := LFr.of rfl
    refine h1.trans (LFr.trans ?_ (ih _ (i + 1) (by omega)))
    unfold moveToFront
    split
    · exact LFr.refl _
    · exact (dequeue_ltk _ _).trans (enqueue_ltk _ _)

theorem unassign_ltk (k : Kitten) (lit : UInt32) : LFr k (k.unassign lit) := by
  unfold unassign updateSearch
  dsimp only
  split <;> lf_upd

theorem backtrackLoop_ltk (jump : UInt32) : ∀ (k : Kitten), LFr k (k.backtrackLoop jump) := by
  intro k
  induction h : k.trail.size generalizing k with
  | zero =>
    rw [backtrackLoop, dite_eq_right (by omega)]
    exact LFr.refl k
  | succ m ih =>
    rw [backtrackLoop, dite_eq_left (by omega)]
    dsimp only
    split
    · exact LFr.refl k
    · have h1 : LFr k { k with trail := k.trail.pop } := LFr.of rfl
      refine h1.trans ((unassign_ltk _ _).trans (ih _ ?_))
      rw [unassign_trail]; simp only [Array.size_pop]; omega

theorem backtrack_ltk (k : Kitten) (jump : UInt32) : LFr k (k.backtrack jump) := by
  unfold backtrack
  exact (backtrackLoop_ltk jump k).trans (LFr.of rfl)

theorem bump_ltk (k : Kitten) : LFr k k.bump := bumpLoop_ltk _ _ _

theorem analyze_ltk (k : Kitten) (conflict : UInt32) : LFr k (k.analyze conflict) := by
  have h1 : LFr k { k with klause := k.klause.push INVALID } := LFr.of rfl
  have h2 := anaLoop_ltk k.level k.trail.size { k with klause := k.klause.push INVALID } conflict 0 0 1
  generalize hr : ({ k with klause := k.klause.push INVALID } : Kitten).anaLoop k.level conflict
    k.trail.size 0 0 1 = r at h2
  obtain ⟨k2, uip, jmp⟩ := r
  rw [analyze_split k conflict hr]
  dsimp only at h2
  have h3 : LFr k2 { k2 with klause := k2.klause.set! 0 (uip ^^^ 1) } := LFr.of rfl
  have h4 := bump_ltk { k2 with klause := k2.klause.set! 0 (uip ^^^ 1) }
  generalize ({ k2 with klause := k2.klause.set! 0 (uip ^^^ 1) } : Kitten).bump = k4 at h4 ⊢
  have h5 : LFr k4 { k4 with analyzed := #[] } := LFr.of rfl
  have h6 := newLearnedKlause_ltk { k4 with analyzed := #[] }
  generalize ({ k4 with analyzed := #[] } : Kitten).newLearnedKlause = r2 at h6 ⊢
  obtain ⟨ref, k6⟩ := r2
  dsimp only at h6 ⊢
  have h7 : LFr k6 { k6 with resolved := #[], klause := #[] } := LFr.of rfl
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans
    ((backtrack_ltk _ _).trans (assign_ltk _ _ _))))))))

theorem incMarkLoop_ltk (c n : Nat) : ∀ (k : Kitten) (i : Nat), LFr k (incMark.incMarkLoop k c i n) := by
  intro k i
  induction h : n - i generalizing k i with
  | zero =>
    rw [incMark.incMarkLoop, ite_eq_right (by omega)]
    exact LFr.refl k
  | succ m ih =>
    rw [incMark.incMarkLoop, ite_eq_left (by omega)]
    dsimp only
    split
    · exact ih k (i + 1) (by omega)
    · exact (LFr.of rfl).trans (ih _ (i + 1) (by omega))

theorem incMark_ltk (k : Kitten) (ref : UInt32) : LFr k (k.incMark ref) := by
  unfold incMark
  exact (LFr.of rfl).trans (incMarkLoop_ltk _ _ _ _)

theorem unmarkAnalyzed_ltk : ∀ (k : Kitten) (i : Nat), LFr k (k.unmarkAnalyzed i) := by
  intro k i
  induction h : k.analyzed.size - i generalizing k i with
  | zero =>
    rw [unmarkAnalyzed, ite_eq_right (by omega)]
    exact LFr.refl k
  | succ m ih =>
    rw [unmarkAnalyzed, ite_eq_left (by omega)]
    exact (LFr.of rfl).trans (ih _ (i + 1) (by simp only; omega))

theorem analyzeInconsistent_ltk (k : Kitten) (ref : UInt32)
    (h : Acc (WhileR incCont incBody) (k.incMark ref, 0)) : LFr k (k.analyzeInconsistent ref h) := by
  unfold analyzeInconsistent
  split
  · lf_upd
  · have hw := (kwhile_inv incCont incBody (fun s => LFr k s.1)
      (fun s _ hs => hs.trans (incMark_ltk _ _)) _ h (incMark_ltk k ref)).1
    generalize kwhile incCont incBody (k.incMark ref, 0) h = r at hw
    obtain ⟨k1, n⟩ := r
    dsimp only at hw ⊢
    have h2 := newLearnedKlause_ltk k1
    generalize k1.newLearnedKlause = r2 at h2
    obtain ⟨ref2, k2⟩ := r2
    dsimp only at h2 ⊢
    have h3 : LFr k2 { k2 with inconsistent := ref2 } := LFr.of rfl
    exact hw.trans (h2.trans (h3.trans ((unmarkAnalyzed_ltk _ _).trans (LFr.of rfl))))


/-! ### `failing` only appends to the arena -/

theorem failingLits_ltk (c n : Nat) :
    ∀ (k : Kitten) (i : Nat) (op : UInt32) (work : Array UInt32), LFr k (k.failingLits c i n op work).1 := by
  intro k i
  induction h : n - i generalizing k i with
  | zero =>
    intro op work
    rw [failingLits, ite_eq_right (by omega)]
    exact LFr.refl k
  | succ m ih =>
    intro op work
    rw [failingLits, ite_eq_left (by omega)]
    dsimp only
    split
    · exact ih k (i + 1) (by omega) _ _
    · split <;> exact (LFr.of rfl).trans (ih _ (i + 1) (by omega) _ _)

theorem failedDecision_ltk (k : Kitten) (idx : UInt32) : LFr k (k.failedDecision idx) := by
  unfold failedDecision; exact LFr.of rfl

theorem failingLoop_ltk :
    ∀ (p : Nat) (k : Kitten) (op : UInt32) (work : Array UInt32), LFr k (k.failingLoop p op work).1 := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro k op work
    rw [failingLoop]
    split
    · exact LFr.refl k
    · dsimp only
      split
      · exact LFr.refl k
      · rename_i hp
        split
        · exact (failedDecision_ltk _ _).trans (ih _ (findMarked_lt _ p hp) _ _ _)
        · have h1 : LFr k { k with resolved := k.resolved.push k.reasons[((k.findMarked p).1 / 2).toNat]! } :=
            LFr.of rfl
          exact (h1.trans (failingLits_ltk _ _ _ _ _ _)).trans (ih _ (findMarked_lt _ p hp) _ _ _)

theorem failingWork_ltk (work : Array UInt32) : ∀ (k : Kitten) (i : Nat), LFr k (k.failingWork work i) := by
  intro k i
  induction h : work.size - i generalizing k i with
  | zero =>
    rw [failingWork, ite_eq_right (by omega)]
    exact LFr.refl k
  | succ m ih =>
    rw [failingWork, ite_eq_left (by omega)]
    dsimp only
    split
    · exact (failedDecision_ltk _ _).trans (ih _ (i + 1) (by omega))
    · exact (LFr.of rfl).trans (ih _ (i + 1) (by omega))

theorem failTail_ltk (k k0 : Kitten) (work : Array UInt32) (h : LFr k k0) :
    LFr k (let k := k0.failingWork work 0
      let k := k.unmarkAnalyzed 0
      let k := { k with analyzed := #[] }
      let (failingRef, k) := if k.resolved.size == 1 then (k.resolved[0]!, k) else k.newLearnedKlause
      { k with failing := failingRef, resolved := #[], klause := #[] }) := by
  have h1 := h.trans ((failingWork_ltk work k0 0).trans (unmarkAnalyzed_ltk _ 0))
  dsimp (config := { etaStruct := .none }) only
  generalize (k0.failingWork work 0).unmarkAnalyzed 0 = k1 at h1 ⊢
  have h2 : LFr k { k1 with analyzed := #[] } := h1.trans (LFr.of rfl)
  split
  next fr k' e =>
  split at e
  · cases e; exact h2.trans (LFr.of rfl)
  · have h3 := newLearnedKlause_ltk { k1 with analyzed := #[] }
    rw [e] at h3
    exact h2.trans (h3.trans (LFr.of rfl))

theorem analyzeFailing_ltk (k : Kitten) : LFr k k.analyzeFailing := by
  unfold analyzeFailing
  generalize k.failingScan 0 INVALID INVALID = sc
  obtain ⟨c, f, u⟩ := sc
  dsimp only
  split
  · exact LFr.of rfl
  split
  · exact LFr.of rfl
  refine failTail_ltk k _ _ ?_
  exact (LFr.of rfl).trans (failingLoop_ltk _ _ _ _)


theorem unitsLoop_ltk (k : Kitten) (next : Nat) : LFr k (k.unitsLoop next).1 := by
  induction k, next using Kitten.unitsLoop.induct with
  | case1 k next hn _ _ _ hv ih =>
    rw [Kitten.unitsLoop, dite_eq_left hn]
    dsimp only
    rw [ite_eq_left hv]
    exact ih
  | case2 k next hn _ _ _ hv hneg =>
    rw [Kitten.unitsLoop, dite_eq_left hn]
    dsimp only
    rw [ite_eq_right hv, ite_eq_left hneg]
    exact LFr.refl k
  | case3 k next hn _ _ _ hv hneg ih =>
    rw [Kitten.unitsLoop, dite_eq_left hn]
    dsimp only
    rw [ite_eq_right hv, ite_eq_right hneg]
    exact (assign_ltk _ _ _).trans ih
  | case4 k next hn =>
    rw [Kitten.unitsLoop, dite_eq_right hn]
    exact LFr.refl k


theorem decideSel_ltk (k2 : Kitten) (a : UInt32) (hq : QOK k2)
    (hc : k2.unassigned.toNat = countU k2.values (k2.lits / 2)) (hu : k2.unassigned ≠ 0)
    (hv : k2.lits / 2 ≤ 2 ^ 31) : LFr k2 (decideSel k2 a hq hc hu hv).1 := by
  unfold decideSel
  split
  · lf_upd
  · exact LFr.refl k2

theorem decideRest_ltk (k2 : Kitten) (a : UInt32) (hq : QOK k2)
    (hc : k2.unassigned.toNat = countU k2.values (k2.lits / 2)) (hv : k2.lits / 2 ≤ 2 ^ 31) :
    LFr k2 (decideRest k2 a hq hc hv).2 := by
  unfold decideRest
  split
  · exact LFr.refl k2
  split
  · exact LFr.refl k2
  split
  · exact LFr.refl k2
  rename_i hu _ _
  have h1 := decideSel_ltk k2 a hq hc (by simpa using hu) hv
  generalize decideSel k2 a hq hc (by simpa using hu) hv = r at h1
  exact h1.trans ((LFr.of rfl).trans (assign_ltk _ _ _))


theorem decide_tail_ltk' (k1 : Kitten) (ha1 : k1.assumptions.size < 2 ^ 31)
    (hq : QOK (k1.decideAssumptions ha1).1)
    (hc : (k1.decideAssumptions ha1).1.unassigned.toNat =
      countU (k1.decideAssumptions ha1).1.values ((k1.decideAssumptions ha1).1.lits / 2))
    (hv : (k1.decideAssumptions ha1).1.lits / 2 ≤ 2 ^ 31) :
    LFr k1 (if (k1.decideAssumptions ha1).2.1 = true then (20, (k1.decideAssumptions ha1).1.analyzeFailing)
      else (k1.decideAssumptions ha1).1.decideRest (k1.decideAssumptions ha1).2.2 hq hc hv).2 := by
  obtain ⟨L, e, -⟩ := decideAssumptions_spec k1 ha1
  have h0 : LFr k1 (k1.decideAssumptions ha1).1 := by rw [e]; exact LFr.of rfl
  split
  · exact h0.trans (analyzeFailing_ltk _)
  · exact h0.trans (decideRest_ltk _ _ hq hc hv)

theorem decide_ltk' (k : Kitten) (hq : QOK k) (hc : k.unassigned.toNat = countU k.values (k.lits / 2))
    (ha : k.assumptions.size < 2 ^ 31) (hv : k.lits / 2 ≤ 2 ^ 31) :
    LFr k (k.decide hq hc ha hv).2 := by
  unfold decide
  dsimp only
  split
  · exact (LFr.of rfl : LFr k k.flushTrail).trans (decide_tail_ltk' k.flushTrail _ _ _ _)
  · exact decide_tail_ltk' _ _ _ _ _


theorem cbTrail_ltk : ∀ (k : Kitten) (i : Nat), LFr k (k.cbTrail i) := by
  intro k i
  induction h : k.trail.size - i generalizing k i with
  | zero =>
    rw [cbTrail, ite_eq_right (by omega)]
    exact LFr.refl k
  | succ m ih =>
    rw [cbTrail, ite_eq_left (by omega)]
    exact (unassign_ltk _ _).trans (ih _ (i + 1) (by rw [unassign_trail]; omega))

theorem cbUnits_ltk : ∀ (k : Kitten) (i : Nat), LFr k (k.cbUnits i) := by
  intro k i
  induction h : k.units.size - i generalizing k i with
  | zero =>
    rw [cbUnits, ite_eq_right (by omega)]
    exact LFr.refl k
  | succ m ih =>
    have hu : ∀ (k : Kitten) (lit : UInt32), (k.unassign lit).units = k.units := by
      intro k lit; unfold unassign updateSearch; dsimp only; split <;> rfl
    rw [cbUnits, ite_eq_left (by omega)]
    dsimp only
    split
    · exact ih _ (i + 1) (by omega)
    · exact (unassign_ltk _ _).trans (ih _ (i + 1) (by rw [hu]; omega))

theorem cb_ltk (k : Kitten) : LFr k k.completelyBacktrackToRootLevel := by
  unfold completelyBacktrackToRootLevel
  dsimp only
  have h1 := cbTrail_ltk k 0
  generalize k.cbTrail 0 = k1 at h1
  have h2 : LFr k1 { k1 with trail := #[] } := LFr.of rfl
  have h3 := cbUnits_ltk { k1 with trail := #[] } 0
  generalize ({ k1 with trail := #[] } : Kitten).cbUnits 0 = k3 at h3
  exact h1.trans (h2.trans (h3.trans (LFr.of rfl)))


/-! ### Propagation -/

theorem propLoop_ltk (nl : UInt32) (n : Nat) :
    ∀ (k : Kitten) (ws : Array Katch) (p q : Nat) (ticks : UInt64), ws.size - p = n →
      LFr k (k.propLoop nl ws p q ticks).k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro k ws p q ticks hn
  rw [propLoop]
  by_cases hp : p < ws.size
  · rw [dite_eq_left hp]
    have hs : (ws.set! q ws[p]).size - (p + 1) < n := by simp only [Array.size_set!]; omega
    dsimp only
    split
    · exact ih _ hs _ _ _ _ _ rfl
    · split
      · split
        · exact LFr.refl k
        · exact (assign_ltk _ _ _).trans (ih _ hs _ _ _ _ _ rfl)
      · split
        · exact ih _ (by simp only [Array.size_set!] at hs ⊢; omega) _ _ _ _ _ rfl
        · generalize k.findReplacement ws[p].ref.toNat 2 (k.ksize ws[p].ref.toNat).toNat INVALID (-1) = fr
          obtain ⟨r, repl, v⟩ := fr
          dsimp only
          split
          · refine LFr.trans ?_ (ih _ hs _ _ _ _ _ rfl)
            rw [moveWatch_watchKlause_eq]; lf_upd
          · split
            · exact LFr.refl k
            · exact (assign_ltk _ _ _).trans (ih _ hs _ _ _ _ _ rfl)
  · rw [dite_eq_right hp]
    exact LFr.refl k

theorem propagateLiteral_ltk (k : Kitten) (lit : UInt32) : LFr k (k.propagateLiteral lit).2 := by
  unfold Kitten.propagateLiteral
  dsimp only
  have h1 := propLoop_ltk (lit ^^^ 1) _ { k with watches := k.watches.set! (lit ^^^ 1).toNat #[] }
    k.watches[(lit ^^^ 1).toNat]! 0 0 (UInt64.ofNat ((8 * k.watches[(lit ^^^ 1).toNat]!.size) >>> 7) + 1) rfl
  generalize propLoop { k with watches := k.watches.set! (lit ^^^ 1).toNat #[] } (lit ^^^ 1)
    k.watches[(lit ^^^ 1).toNat]! 0 0 (UInt64.ofNat ((8 * k.watches[(lit ^^^ 1).toNat]!.size) >>> 7) + 1) = r at h1
  exact ((LFr.of rfl : LFr k { k with watches := k.watches.set! (lit ^^^ 1).toNat #[] }).trans h1).trans
    (LFr.of rfl)

theorem propagate_ltk (k : Kitten) (hp : Acc (WhileR propCont propBody) (k, INVALID, 0)) :
    LFr k (k.propagate hp).2 := by
  have := kwhile_inv propCont propBody (fun s => LFr k s.1)
    (fun s _ hi => by
      obtain ⟨k', conflict, n⟩ := s
      dsimp only at hi ⊢
      unfold propBody
      dsimp only
      have h3 := propagateLiteral_ltk k' k'.trail[k'.propagated.toNat]!
      generalize k'.propagateLiteral k'.trail[k'.propagated.toNat]! = r at h3
      obtain ⟨c, k''⟩ := r
      exact hi.trans (h3.trans (LFr.of rfl)))
    (k, INVALID, 0) hp (LFr.refl k)
  unfold Kitten.propagate
  generalize kwhile propCont propBody (k, INVALID, 0) hp = s at this
  obtain ⟨k', c, n⟩ := s
  exact this.1.trans (LFr.of rfl)

theorem propagateUnits_ltk (k : Kitten) (h : KS k) (hs : k.status = 0) :
    LFr k (k.propagateUnits h hs).2 := by
  unfold propagateUnits
  split
  · exact LFr.refl k
  split
  · exact LFr.refl k
  dsimp only
  have hu := unitsLoop_ltk k 0
  split
  · exact hu.trans (analyzeInconsistent_ltk _ _ _)
  · split
    · exact hu.trans (propagate_ltk _ _)
    · exact hu.trans ((propagate_ltk _ _).trans (analyzeInconsistent_ltk _ _ _))

theorem solveStep_ltk (s : Int × Kitten) (hc : solveCont s = true) (h : SInv s) :
    LFr s.2 (solveStep s hc h).2 := by
  unfold solveStep
  dsimp only
  have hk := propagate_ltk s.2 (KS.accProp h.1 (h.2.2.2.2 (solveCont_true hc).1).1)
  split
  · split
    · exact hk.trans (analyze_ltk _ _)
    · exact hk.trans (analyzeInconsistent_ltk _ _ _)
  · exact hk.trans (decide_ltk' _ _ _ _ _)

theorem resetAssumptionsLoop_ltk (k : Kitten) : LFr k k.resetAssumptionsLoop := by
  induction k using Kitten.resetAssumptionsLoop.induct with
  | case1 k h _ ih =>
    rw [resetAssumptionsLoop, dite_eq_left h]
    exact (LFr.of rfl).trans ih
  | case2 k h =>
    rw [resetAssumptionsLoop, dite_eq_right h]
    exact LFr.refl k

theorem resetAssumptions_ltk (k : Kitten) : LFr k k.resetAssumptions := by
  unfold resetAssumptions
  dsimp only
  have h1 := resetAssumptionsLoop_ltk k
  split
  · exact h1.trans (LFr.of rfl)
  · exact h1.trans (LFr.of rfl)

theorem resetCoreLoop_ltk (stop : Nat) (n : Nat) : ∀ (k : Kitten) (c : Nat), stop - c = n →
    LFr k (k.resetCoreLoop stop c) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro k c hn
  rw [resetCoreLoop]
  by_cases hc : c < stop
  · rw [ite_eq_left hc]
    dsimp only
    have hlt : c < k.nextKlause c := by unfold nextKlause; dsimp only; split <;> omega
    have h1 : LFr k (if k.isCore c then k.unsetCore c else k) := by
      split
      · unfold unsetCore; lf_upd
      · exact LFr.refl k
    exact h1.trans (ih _ (by omega) _ _ rfl)
  · rw [ite_eq_right hc]
    exact LFr.refl k

theorem resetIncremental_ltk (k : Kitten) : LFr k k.resetIncremental := by
  unfold resetIncremental
  dsimp only
  have hc := cb_ltk k
  generalize k.completelyBacktrackToRootLevel = k1 at hc
  have h2 : LFr k1 (if k1.assumptions.size != 0 then k1.resetAssumptions else k1) := by
    split
    · exact resetAssumptions_ltk k1
    · exact LFr.refl k1
  generalize (if k1.assumptions.size != 0 then k1.resetAssumptions else k1) = k2 at h2
  refine (hc.trans h2).trans ?_
  split
  · unfold resetCore
    exact (resetCoreLoop_ltk _ _ k2 0 rfl).trans (LFr.of rfl)
  · exact LFr.of rfl

/-- `kitten_solve` (kitten.c) keeps the ticks limit and the termination flag. -/
theorem kittenSolve_ltk (k : Kitten) (h : KInv k) : LFr k (k.kittenSolve h).2 := by
  have h1 := incSolved_spec (solveStart_spec k h)
  have hk1 : LFr k k.solveStart.incSolved := by
    unfold solveStart incSolved
    split
    · exact (resetIncremental_ltk k).trans (LFr.of rfl)
    · exact (cb_ltk k).trans (LFr.of rfl)
  have hr := solveSearch_spec _ h1.1.ks h1.2.1 h1.2.2
    (fun hf => h1.1.kt (by rw [← h1.1.flag]; exact hf)) h1.1.level
  have hk2 : LFr k (k.solveStart.incSolved.solveSearch h1.1.ks h1.2.1).2 := by
    unfold solveSearch
    split
    · exact hk1
    · exact hk1.trans (propagateUnits_ltk _ _ _)
  have hloop := (kwhileI_inv solveCont SInv solveStep solveStep_inv (fun s => LFr k s.2)
    (fun s hc hp hi => hi.trans (solveStep_ltk s hc hp)) _ hr (solveAcc _) hk2).1
  unfold kittenSolve
  dsimp only
  generalize kwhileI solveCont SInv solveStep solveStep_inv _ hr (solveAcc _) = r at hloop
  unfold solveEnd
  dsimp only
  generalize (if r.1 < 0 || r.2.outOfResources then 0 else r.1) = res
  split
  · exact (hloop.trans (resetAssumptions_ltk _)).trans (LFr.of rfl)
  · exact hloop.trans (LFr.of rfl)

/-! ### The other API functions -/

theorem kittenRandomizePhases_ltk (k : Kitten) : LFr k k.kittenRandomizePhases := by
  obtain ⟨P, G, e⟩ := kittenRandomizePhases_fr k
  rw [e]; lf_upd

theorem flipLoop_ltk (lit : UInt32) (n : Nat) :
    ∀ (k : Kitten) (ws : Array Katch) (p q : Nat) (ticks : UInt64), ws.size - p = n →
      LFr k (flipLoop k lit ws p q ticks).k := by
  induction n with
  | zero =>
    intro k ws p q ticks hn
    have hp : ¬ p < ws.size := by omega
    rw [flipLoop, dite_eq_right hp]
    exact LFr.refl k
  | succ n ih =>
    intro k ws p q ticks hn
    have hp : p < ws.size := by omega
    have hs : (ws.set! q ws[p]).size - (p + 1) = n := by simp only [Array.size_set!]; omega
    rw [flipLoop, dite_eq_left hp]
    dsimp only
    split
    · exact ih _ _ _ _ _ hs
    · split
      · exact ih _ _ _ _ _ hs
      · generalize k.findTrue ws[p].ref.toNat 2 (k.ksize ws[p].ref.toNat).toNat INVALID (-1) = fr
        obtain ⟨r, repl, v⟩ := fr
        dsimp only
        split
        · refine LFr.trans ?_ (ih _ _ _ _ _ hs)
          rw [moveWatch_watchKlause_eq]; lf_upd
        · exact LFr.refl k

theorem kittenFlipLiteral_ltk (k : Kitten) (elit : UInt32) (hs : k.status = 10) :
    LFr k (k.kittenFlipLiteral elit hs).2 := by
  unfold Kitten.kittenFlipLiteral
  split
  · exact LFr.refl k
  · split
    · exact LFr.refl k
    · rename_i ilit _ _
      unfold Kitten.flipLiteral
      split
      · exact LFr.refl k
      · dsimp only
        generalize (if k.values[ilit.toNat]! < 0 then ilit ^^^ 1 else ilit) = l
        have := flipLoop_ltk l (k.watches[l.toNat]!).size { k with watches := k.watches.set! l.toNat #[] }
          (k.watches[l.toNat]!) 0 0 (UInt64.ofNat ((8 * (k.watches[l.toNat]!).size) >>> 7) + 1)
          (Nat.sub_zero _)
        generalize flipLoop { k with watches := k.watches.set! l.toNat #[] } l (k.watches[l.toNat]!) 0 0
          (UInt64.ofNat ((8 * (k.watches[l.toNat]!).size) >>> 7) + 1) = r at this ⊢
        have h0 : LFr k { k with watches := k.watches.set! l.toNat #[] } := LFr.of rfl
        split
        · exact (h0.trans this).trans (LFr.of rfl)
        · exact (h0.trans this).trans (LFr.of rfl)

theorem kittenComputeClausalCore_ltk (k : Kitten) (h : KInv k) (hsem : KSemU k)
    (hs : k.status = 20 ∧ k.antecedents = true) : LFr k (k.kittenComputeClausalCore h hs).2.2 := by
  obtain ⟨⟨A, C, e⟩, -⟩ := computeClausalCore_frame h hsem hs (h.accCore hs)
  show LFr k (k.computeClausalCore (h.accCore hs)).2.2
  rw [e]; lf_upd

theorem initQueueLoop_ltk (newVars : Nat) (n : Nat) : ∀ (k : Kitten) (idx : Nat), newVars - idx = n →
    LFr k (k.initQueueLoop idx newVars) := by
  induction n with
  | zero =>
    intro k idx hn
    rw [initQueueLoop, ite_eq_right (by omega)]
    exact LFr.refl k
  | succ n ih =>
    intro k idx hn
    rw [initQueueLoop, ite_eq_left (by omega)]
    dsimp only
    exact ((LFr.of rfl : LFr k { k with unassigned := k.unassigned + 1 }).trans
      (enqueue_ltk _ (UInt32.ofNat idx))).trans (ih _ (idx + 1) (by omega))

theorem enlargeInternal_ltk (k : Kitten) (newLits : Nat) : LFr k (k.enlargeInternal newLits) := by
  unfold enlargeInternal initQueue updateSearch
  dsimp only
  have h1 : LFr k (if k.size < newLits then k.resizeInternal k.lits
      (growSize (if k.size ≠ 0 then 2 * k.size else 2) newLits (by split <;> omega)) else k) := by
    split
    · unfold resizeInternal; lf_upd
    · exact LFr.refl k
  generalize (if k.size < newLits then k.resizeInternal k.lits
      (growSize (if k.size ≠ 0 then 2 * k.size else 2) newLits (by split <;> omega)) else k) = k1 at h1
  have h2 : LFr k ({ k1 with lits := newLits } : Kitten) := h1.trans (LFr.of rfl)
  have h3 := initQueueLoop_ltk (newLits / 2) _ ({ k1 with lits := newLits } : Kitten) (k.lits / 2) rfl
  generalize ({ k1 with lits := newLits } : Kitten).initQueueLoop (k.lits / 2) (newLits / 2) = k3 at h3
  exact (h2.trans h3).trans (LFr.of rfl)

theorem importLiteral_ltk (k : Kitten) (elit : UInt32) : LFr k (k.importLiteral elit).2 := by
  unfold importLiteral
  dsimp only
  have h1 : LFr k (if (elit / 2).toNat ≥ k.evars then k.enlargeExternal (elit / 2).toNat else k) := by
    split
    · unfold enlargeExternal; dsimp only; split <;> lf_upd
    · exact LFr.refl k
  generalize (if (elit / 2).toNat ≥ k.evars then k.enlargeExternal (elit / 2).toNat else k) = k1 at h1
  split
  · dsimp only
    split
    · exact (h1.trans (LFr.of rfl)).trans (enlargeInternal_ltk _ _)
    · exact h1.trans (LFr.of rfl)
  · dsimp only
    split
    · exact h1.trans (enlargeInternal_ltk _ _)
    · exact h1

theorem kittenAssume_ltk (k : Kitten) (elit : UInt32) (ha : k.assumptions.size + 1 < 2 ^ 31)
    (hb : ExtLitOK elit) : LFr k (k.kittenAssume elit ha hb) := by
  unfold Kitten.kittenAssume
  dsimp only
  have h1 : LFr k (if k.status != 0 then k.resetIncremental else k) := by
    split
    · exact resetIncremental_ltk k
    · exact LFr.refl k
  generalize (if k.status != 0 then k.resetIncremental else k) = k1 at h1
  have h2 := importLiteral_ltk k1 elit
  generalize k1.importLiteral elit = p at h2
  obtain ⟨ilit, k2⟩ := p
  exact (h1.trans h2).trans (LFr.of rfl)

theorem importClause_ltk (elits : Array UInt32) (except : UInt32) (n : Nat) :
    ∀ (k : Kitten) (i : Nat), elits.size - i = n → LFr k (k.importClause elits except i) := by
  induction n with
  | zero =>
    intro k i hn
    rw [importClause, ite_eq_right (by omega)]
    exact LFr.refl k
  | succ n ih =>
    intro k i hn
    rw [importClause, ite_eq_left (by omega)]
    dsimp only
    split
    · exact ih _ _ (by omega)
    · have h1 := importLiteral_ltk k elits[i]!
      generalize k.importLiteral elits[i]! = p at h1
      obtain ⟨ilit, k1⟩ := p
      exact ((h1.trans (LFr.of rfl)).trans (LFr.of rfl)).trans (ih _ _ (by omega))

theorem unmarkKlause_ltk (n : Nat) : ∀ (k : Kitten) (i : Nat), k.klause.size - i = n →
    LFr k (k.unmarkKlause i) := by
  induction n with
  | zero =>
    intro k i hn
    rw [unmarkKlause, ite_eq_right (by omega)]
    exact LFr.refl k
  | succ n ih =>
    intro k i hn
    rw [unmarkKlause, ite_eq_left (by omega)]
    exact (LFr.of rfl).trans (ih _ _ (by simp only; omega))

theorem connectNewKlause_lim (k : Kitten) (ref : UInt32) :
    (k.connectNewKlause ref).limitTicks = k.limitTicks := (connectNewKlause_ltk k ref).limit

theorem connectNewKlause_term (k : Kitten) (ref : UInt32) :
    (k.connectNewKlause ref).kissat.terminated = k.kissat.terminated := (connectNewKlause_ltk k ref).terminated

theorem newOriginalKlause_ltk (k : Kitten) (id : UInt32) : LFr k (k.newOriginalKlause id) := by
  unfold newOriginalKlause
  split
  · lf_upd
  · simp only [newReference, LFr, LV, connectNewKlause_lim, connectNewKlause_term]

/-- `kitten_clause` keeps the ticks limit and the termination flag. -/
theorem kittenClause_ltk (k : Kitten) (elits : Array UInt32) (hd : DistinctVars elits INVALID)
    (hb : ExtLitsOK elits INVALID) : LFr k (k.kittenClause elits hd hb) := by
  unfold kittenClause kittenClauseWithIdAndException
  dsimp only
  have h1 : LFr k (if k.status != 0 then k.resetIncremental else k) := by
    split
    · exact resetIncremental_ltk k
    · exact LFr.refl k
  generalize (if k.status != 0 then k.resetIncremental else k) = k1 at h1
  have h2 := importClause_ltk elits INVALID _ k1 0 rfl
  generalize k1.importClause elits INVALID 0 = k2 at h2
  have h3 := unmarkKlause_ltk _ k2 0 rfl
  generalize k2.unmarkKlause 0 = k3 at h3
  have h4 := newOriginalKlause_ltk k3 INVALID
  generalize k3.newOriginalKlause INVALID = k4 at h4
  exact (((h1.trans h2).trans h3).trans h4).trans (LFr.of rfl)


/-! ### After the answer 10 the assumptions are true -/

/-- An imported literal is found by `internalLit?`. -/
theorem internalLit?_of_imp {k : Kitten} (h : KS k) {elit ilit : UInt32}
    (hi : ImpLit k ilit.toNat elit.toNat) : k.internalLit? elit = some ilit := by
  obtain ⟨i1, i2, i3⟩ := hi
  obtain ⟨x1, x2⟩ := h.imports.exp _ i1
  rw [i2] at x1 x2
  have hd : (elit / 2).toNat = elit.toNat / 2 := toNat_div_two elit
  have hev := h.imports.evars_lt
  unfold Kitten.internalLit?
  dsimp only
  rw [hd, ite_eq_right (by omega)]
  have hne : (k.imports[elit.toNat / 2]! == 0) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro e; rw [e] at x2; simp at x2
  rw [hne]
  simp only [Bool.false_eq_true, ite_false, Option.some.injEq]
  apply UInt32.toNat_inj.mp
  generalize k.imports[elit.toNat / 2]! = I at x2
  have hI : (I - 1).toNat = I.toNat - 1 := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]; simp
  have hlt : ilit.toNat < 2 ^ 32 := ilit.toNat_lt
  rw [UInt32.toNat_add, toNat_two_mul (by omega), hI, toNat_and_one]
  have : elit.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  omega

/-- `kitten_assume`: the assumption is the internal literal of `elit`, and the exports are
  extended. -/
theorem kittenAssume_imp {k : Kitten} (h : KInv k) (hsem : KSem k) (elit : UInt32)
    (ha : k.assumptions.size + 1 < 2 ^ 31) (hb : ExtLitOK elit) :
    ∃ ilit, (k.kittenAssume elit ha hb).assumptions =
        (if k.status = 0 then k.assumptions else #[]).push ilit ∧
      ImpLit (k.kittenAssume elit ha hb) ilit.toNat elit.toNat ∧
      (∀ v, v < k.exports.size → (k.kittenAssume elit ha hb).exports[v]! = k.exports[v]!) ∧
      k.exports.size ≤ (k.kittenAssume elit ha hb).exports.size := by
  obtain ⟨h0, -, -, he0, -, -⟩ := resetIf_sem h hsem
  have hA0 : (if k.status != 0 then k.resetIncremental else k).assumptions =
      if k.status = 0 then k.assumptions else #[] := by
    split
    · rename_i hne
      rw [resetIncremental_assumptionsS k h.1, ite_eq_right (by simpa using hne)]
    · rename_i hne
      rw [ite_eq_left (by simpa using hne)]
  unfold Kitten.kittenAssume
  dsimp only
  generalize (if k.status != 0 then k.resetIncremental else k) = k0 at h0 he0 hA0
  have hI := importLiteral_sem (KS.impS h0.1) elit hb
  generalize k0.importLiteral elit = p at hI
  obtain ⟨ilit, k1⟩ := p
  dsimp only at hI ⊢
  have hcl := congrArg Prod.fst hI.imp
  simp only [impView, clView, Prod.mk.injEq] at hcl
  obtain ⟨-, -, -, -, -, -, -, c8⟩ := hcl
  refine ⟨ilit, by rw [c8, hA0], hI.lit, fun v hv => ?_, ?_⟩
  · rw [← he0] at hv ⊢; exact hI.exports v hv
  · rw [← he0]; exact hI.exports_le

/-- Two assumptions, `kitten_randomize_phases` and `kitten_solve`: after the answer 10 both
  assumptions are true (`kitten_value` is 1). -/
theorem assume2_solve_model {k : Kitten} (h : SKn 0 k) (a b : UInt32) (ha : ExtLitOK a)
    (hb : ExtLitOK b) (h1 : k.assumptions.size + 1 < 2 ^ 31)
    (h2 : (k.kittenAssume a h1 ha).assumptions.size + 1 < 2 ^ 31)
    (hK : KInv ((k.kittenAssume a h1 ha).kittenAssume b h2 hb).kittenRandomizePhases)
    (h10 : (((k.kittenAssume a h1 ha).kittenAssume b h2 hb).kittenRandomizePhases.kittenSolve hK).1 = 10)
    (hs : (((k.kittenAssume a h1 ha).kittenAssume b h2 hb).kittenRandomizePhases.kittenSolve hK).2.status = 10) :
    (((k.kittenAssume a h1 ha).kittenAssume b h2 hb).kittenRandomizePhases.kittenSolve hK).2.kittenValue a hs = 1 ∧
      (((k.kittenAssume a h1 ha).kittenAssume b h2 hb).kittenRandomizePhases.kittenSolve hK).2.kittenValue b hs = 1 := by
  have S1 := h.assume (by decide) a ha
  obtain ⟨ia, ea, ia1, -, -⟩ := kittenAssume_imp h.inv h.sem a h1 ha
  generalize hk1 : k.kittenAssume a h1 ha = k1 at S1 ea ia1 h2 hK h10 hs
  have S2 := S1.1.assume (by decide) b hb
  obtain ⟨ib, eb, ib1, x1, x2⟩ := kittenAssume_imp S1.1.inv S1.1.sem b h2 hb
  have ia2 := ia1.mono x1 x2
  generalize hk2 : k1.kittenAssume b h2 hb = k2 at S2 eb ib1 ia2 hK h10 hs
  have hA : k2.assumptions = #[ia, ib] := by
    rw [eb, ite_eq_left S1.2, ea]
    have h0 : (if k.status = 0 then k.assumptions else #[]) = #[] := by
      split
      · rename_i hst
        rcases h.asm with e | e
        · exact absurd hst e
        · exact Array.eq_empty_of_size_eq_zero (by omega)
      · rfl
    rw [h0]; rfl
  have hsem3 := KSem.kittenRandomizePhases S2.1.sem
  obtain ⟨P, G, eR⟩ := kittenRandomizePhases_fr k2
  have hR : k2.kittenRandomizePhases.assumptions = #[ia, ib] ∧
      k2.kittenRandomizePhases.exports = k2.exports ∧ k2.kittenRandomizePhases.status = 0 := by
    rw [eR]; exact ⟨hA, rfl, S2.2⟩
  generalize k2.kittenRandomizePhases = k3 at hR hK h10 hs hsem3
  obtain ⟨-, eA, -, eE⟩ := kittenSolve_af k3 hK hR.2.2
  have eA' := eA (by rw [h10]; decide)
  have hm := (kittenSolve_model k3 hK hsem3 h10).1.2
  have hks := (kittenSolve_spec k3 hK).1.1
  generalize k3.kittenSolve hK = r at eA' eE hm hks h10 hs
  obtain ⟨res, r⟩ := r
  dsimp only at eA' eE hm hks hs ⊢
  have hE : r.exports = k2.exports := eE.trans hR.2.1
  have ia4 : ImpLit r ia.toNat a.toNat := ia2.mono (fun v _ => by rw [hE]) (by rw [hE]; exact Nat.le_refl _)
  have ib4 : ImpLit r ib.toNat b.toNat := ib1.mono (fun v _ => by rw [hE]) (by rw [hE]; exact Nat.le_refl _)
  rw [kittenValue_some hs (internalLit?_of_imp hks ia4), kittenValue_some hs (internalLit?_of_imp hks ib4)]
  rw [eA', hR.1] at hm
  exact ⟨hm ia (by simp), hm ib (by simp)⟩

/-- `assume2_solve_model` for kittens given by equations. -/
theorem assume2_solve_model' {k k1 k2 : Kitten} (h : SKn 0 k) (a b : UInt32) (ha : ExtLitOK a)
    (hb : ExtLitOK b) (h1 : k.assumptions.size + 1 < 2 ^ 31) (h2 : k1.assumptions.size + 1 < 2 ^ 31)
    (e1 : k1 = k.kittenAssume a h1 ha) (e2 : k2 = k1.kittenAssume b h2 hb)
    (hK : KInv k2.kittenRandomizePhases) (h10 : (k2.kittenRandomizePhases.kittenSolve hK).1 = 10)
    (hs : (k2.kittenRandomizePhases.kittenSolve hK).2.status = 10) :
    (k2.kittenRandomizePhases.kittenSolve hK).2.kittenValue a hs = 1 ∧
      (k2.kittenRandomizePhases.kittenSolve hK).2.kittenValue b hs = 1 := by
  subst e2
  subst e1
  exact assume2_solve_model h a b ha hb h1 h2 hK h10 hs
/-- `kitten_value` of the negation of an assigned literal. -/
theorem kittenValue_xor {k : Kitten} (h : KS k) (hs : k.status = 10) {e : UInt32} {v : Int8}
    (hv : k.kittenValue (e ^^^ 1) hs = v) (h0 : v ≠ 0) : k.kittenValue e hs = -v := by
  cases hi : k.internalLit? (e ^^^ 1) with
  | none => rw [kittenValue_none hs hi] at hv; exact absurd hv.symm h0
  | some i =>
    rw [kittenValue_some hs hi] at hv
    obtain ⟨-, ⟨i1, i2, i3⟩, -⟩ := internalLit?_spec h hi
    rw [toNat_xor_one] at i2 i3
    have hI : ImpLit k (i ^^^ 1).toNat e.toNat := by
      rw [toNat_xor_one]
      refine ⟨by rw [xor_one_div]; exact i1, by rw [xor_one_div, i2, xor_one_div], ?_⟩
      rw [xor_one_mod]; rw [xor_one_mod] at i3; omega
    rw [kittenValue_some hs (internalLit?_of_imp h hI), toNat_xor_one, h.vals.neg, hv]

/-- `kitten_solve` answers 0, 10 or 20. -/
theorem solveEnd_res (s : Int × Kitten) (hI : SInv s) :
    (solveEnd s).1 = 0 ∨ (solveEnd s).1 = 10 ∨ (solveEnd s).1 = 20 := by
  obtain ⟨-, -, hran, -, -⟩ := hI
  unfold solveEnd
  dsimp only
  split
  · exact Or.inl rfl
  · rename_i hz
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hz
    omega

theorem kittenSolve_res (k : Kitten) (h : KInv k) :
    (k.kittenSolve h).1 = 0 ∨ (k.kittenSolve h).1 = 10 ∨ (k.kittenSolve h).1 = 20 := by
  unfold kittenSolve
  dsimp only
  exact solveEnd_res _ (kwhileI_inv solveCont SInv solveStep solveStep_inv SInv
    (fun s hc hp _ => solveStep_inv s hc hp) _ _ _
    (solveSearch_spec _ _ _ (incSolved_spec (solveStart_spec k h)).2.2
      (fun hf => (incSolved_spec (solveStart_spec k h)).1.kt
        (by rw [← (incSolved_spec (solveStart_spec k h)).1.flag]; exact hf))
      (incSolved_spec (solveStart_spec k h)).1.level)).1

end Kitten
end LeanKissat
