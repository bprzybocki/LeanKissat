import LeanKissat.Proofs.SweepPart
import LeanKissat.Proofs.Justify

/-!
# The meaning of the kitten answers during sweeping

During sweeping the original clauses of kitten are clauses implied by the formula `Φ` of the
solver (the clauses of the environment, without their false literals), seen through the exports
of kitten (`intOf`). Then:

* an unsatisfiable answer under the assumptions `a` and `b` implies the clause `¬a ∨ ¬b`
  (`sweepSolve2_unsat`);
* every clause of the clausal core that `save_core` traverses is implied (`saveCore_coreL`).

`KSS Φ P k` collects the invariant of the kitten during sweeping: the original clauses hold in every
model of `Φ` (`KOK`), the exported variables satisfy `P` (`KExpOK`), and the core stack is empty
unless the status is 21 (`CoreE`).
-/

namespace LeanKissat
namespace Kitten

variable {Φ : (Nat → Bool) → Prop} {P : Nat → Prop}

/-- The original clauses of kitten hold in every model of `Φ` through the exports, unless kitten
  is out of resources. -/
def KOK (Φ : (Nat → Bool) → Prop) (k : Kitten) : Prop :=
  k.outOfResources = false → ∀ β, Φ β → SatOrig (intOf k β) k.antecedents k.klauses

/-- The exported variables satisfy `P`. -/
def KExpOK (P : Nat → Prop) (k : Kitten) : Prop := ∀ v, v < k.exports.size → P k.exports[v]!.toNat

/-- The core stack is empty unless the status is 21. -/
def CoreE (k : Kitten) : Prop := k.status ≠ 21 → k.core = #[]

/-- The invariant of the kitten during sweeping. -/
structure KSS (Φ : (Nat → Bool) → Prop) (P : Nat → Prop) (k : Kitten) : Prop where
  ok : KOK Φ k
  exp : KExpOK P k
  core : CoreE k

/-- The lemmas saved in a core stack (`sweeper->core[i]`): every segment terminated by
  `INVALID_LIT`, and a non-empty last segment without it, is implied by `Φ`, and its variables
  satisfy `P` (the lemmas that `add_core` reads). -/
def CoreL (Φ : (Nat → Bool) → Prop) (P : Nat → Prop) (c : Array UInt32) : Prop :=
  ∀ A L B : List UInt32, c.toList = A ++ L ++ B → (A = [] ∨ A.getLast? = some INVALID_LIT) →
    (B.head? = some INVALID_LIT ∨ (B = [] ∧ L ≠ [])) → INVALID_LIT ∉ L →
    Solver.Implied Φ L ∧ ∀ x ∈ L, P (x.toNat / 2)

theorem CoreL.empty : CoreL Φ P #[] := by
  intro A L B e _ hB _
  have e' : A ++ L ++ B = [] := e.symm
  simp only [List.append_eq_nil_iff] at e'
  obtain ⟨⟨-, rfl⟩, rfl⟩ := e'
  simp at hB

/-! ### Frames of the search: the core stack, the exports and the status -/

/-- The core stack, the exports and the status of a kitten. -/
def CEV (k : Kitten) := (k.core, k.exports, k.status)

/-- `k'` has the core stack, the exports and the status of `k`, and if `k'` is not out of
  resources then neither is `k`. -/
def CEFr (k k' : Kitten) : Prop :=
  CEV k' = CEV k ∧ (k'.outOfResources = false → k.outOfResources = false)

theorem CEFr.refl (k : Kitten) : CEFr k k := ⟨rfl, id⟩

theorem CEFr.of {k k' : Kitten} (h : CEV k' = CEV k) (ho : k'.outOfResources = k.outOfResources) :
    CEFr k k' := ⟨h, fun hf => ho.symm.trans hf⟩

theorem CEFr.trans {a b c : Kitten} (h1 : CEFr a b) (h2 : CEFr b c) : CEFr a c :=
  ⟨h2.1.trans h1.1, fun hf => h1.2 (h2.2 hf)⟩

theorem CEFr.core {k k' : Kitten} (h : CEFr k k') : k'.core = k.core := by
  have := h.1; simp only [CEV, Prod.mk.injEq] at this; exact this.1

theorem CEFr.exports {k k' : Kitten} (h : CEFr k k') : k'.exports = k.exports := by
  have := h.1; simp only [CEV, Prod.mk.injEq] at this; exact this.2.1

theorem CEFr.status {k k' : Kitten} (h : CEFr k k') : k'.status = k.status := by
  have := h.1; simp only [CEV, Prod.mk.injEq] at this; exact this.2.2

/-- A record update that sets the exhaustion flag. -/
theorem CEFr.oorT {k k' : Kitten} (h : CEV k' = CEV k) (ho : k'.outOfResources = true) : CEFr k k' :=
  ⟨h, fun hf => absurd (ho.symm.trans hf) (by decide)⟩

/-- A record update of fields other than the core stack, the exports, the status and the
  exhaustion flag. -/
macro "ce_upd" : tactic => `(tactic| exact CEFr.of rfl rfl)


theorem watchKlause_cef (k : Kitten) (lit ref : UInt32) : CEFr k (k.watchKlause lit ref) := by
  unfold watchKlause watchKlauseOf; ce_upd

theorem connectNewKlause_cef (k : Kitten) (ref : UInt32) : CEFr k (k.connectNewKlause ref) := by
  unfold connectNewKlause
  dsimp only
  split
  · split
    · ce_upd
    · exact CEFr.refl k
  · split
    · ce_upd
    · exact (watchKlause_cef _ _ _).trans (watchKlause_cef _ _ _)

theorem newLearnedKlause_cef (k : Kitten) : CEFr k k.newLearnedKlause.2 := by
  rw [newLearnedKlause_eq]
  split
  · exact CEFr.oorT rfl rfl
  · exact ((CEFr.of rfl rfl : CEFr k (lState k)).trans (connectNewKlause_cef (lState k) _)).trans (CEFr.of rfl rfl)

theorem pushOtherReasons_cef (k : Kitten) (c : Nat) (lit : UInt32) (i n : Nat) :
    CEFr k (k.pushOtherReasons c lit i n) := by
  obtain ⟨R, e, -⟩ := pushOtherReasons_eq k c lit i n
  rw [e]; ce_upd

theorem rootAntecedents_cef (k : Kitten) (lit reason : UInt32) :
    CEFr k (k.rootAntecedents lit reason) := by
  unfold rootAntecedents
  split
  · have h1 : CEFr k { k with resolved := k.resolved.push reason } := CEFr.of rfl rfl
    exact h1.trans (pushOtherReasons_cef _ _ _ _ _)
  · exact CEFr.refl k

theorem rootReason_cef (k : Kitten) (lit reason : UInt32) : CEFr k (k.rootReason lit reason).2 := by
  rw [rootReason_snd]
  split
  · have h1 := rootAntecedents_cef k lit reason
    generalize k.rootAntecedents lit reason = k1 at h1
    have h2 : CEFr k1 { k1 with klause := k1.klause.push lit } := CEFr.of rfl rfl
    have h3 := newLearnedKlause_cef { k1 with klause := k1.klause.push lit }
    generalize ({ k1 with klause := k1.klause.push lit } : Kitten).newLearnedKlause.2 = k2 at h3
    have h4 : CEFr k2 { k2 with resolved := #[], klause := #[] } := CEFr.of rfl rfl
    exact h1.trans (h2.trans (h3.trans h4))
  · exact CEFr.refl k

theorem assign_cef (k : Kitten) (lit reason : UInt32) : CEFr k (k.assign lit reason) := by
  rw [assign_eq]
  have h1 : CEFr k (assign0 k lit) := CEFr.of rfl rfl
  have h2 : CEFr k (if k.level == 0 then (assign0 k lit).rootReason lit reason
      else (reason, assign0 k lit)).2 := by
    split
    · exact h1.trans (rootReason_cef _ _ _)
    · exact h1
  generalize (if k.level == 0 then (assign0 k lit).rootReason lit reason
      else (reason, assign0 k lit)) = rr at h2
  exact h2.trans (CEFr.of rfl rfl)

/-! ### Conflict analysis, backtracking and decisions -/

theorem anaLits_cef (c : Nat) (level : UInt32) (n : Nat) :
    ∀ (k : Kitten) (i : Nat) (op jump size : UInt32), CEFr k (k.anaLits c level i n op jump size).1 := by
  intro k i
  induction h : n - i generalizing k i with
  | zero =>
    intro op jump size
    rw [anaLits, ite_eq_right (by omega)]
    exact CEFr.refl k
  | succ m ih =>
    intro op jump size
    rw [anaLits, ite_eq_left (by omega)]
    dsimp only
    split
    · exact ih k (i + 1) (by omega) _ _ _
    · split
      · split
        · split
          · exact (CEFr.of rfl rfl).trans (ih _ (i + 1) (by omega) _ _ _)
          · exact (CEFr.of rfl rfl).trans (ih _ (i + 1) (by omega) _ _ _)
        · exact (CEFr.of rfl rfl).trans (ih _ (i + 1) (by omega) _ _ _)
      · exact (CEFr.of rfl rfl).trans (ih _ (i + 1) (by omega) _ _ _)

theorem anaLoop_cef (level : UInt32) :
    ∀ (p : Nat) (k : Kitten) (reason : UInt32) (op jump size : UInt32),
      CEFr k (k.anaLoop level reason p op jump size).1 := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro k reason op jump size
    rw [anaLoop]
    dsimp only
    have h1 : CEFr k { k with resolved := k.resolved.push reason } := CEFr.of rfl rfl
    have h2 := anaLits_cef reason.toNat level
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

theorem enqueue_cef (k : Kitten) (idx : UInt32) : CEFr k (k.enqueue idx) := by
  unfold enqueue
  dsimp only
  split <;> exact ⟨rfl, fun hf => (Bool.or_eq_false_iff.mp hf).1⟩

theorem dequeue_cef (k : Kitten) (idx : UInt32) : CEFr k (k.dequeue idx) := by
  unfold dequeue
  dsimp only
  split <;> split <;> ce_upd

theorem bumpLoop_cef (an : Array UInt32) :
    ∀ (k : Kitten) (i : Nat), CEFr k (k.bumpLoop an i) := by
  intro k i
  induction h : an.size - i generalizing k i with
  | zero =>
    rw [bumpLoop, ite_eq_right (by omega)]
    exact CEFr.refl k
  | succ m ih =>
    rw [bumpLoop, ite_eq_left (by omega)]
    dsimp only
    have h1 : CEFr k { k with marks := k.marks.set! an[i]!.toNat false } := CEFr.of rfl rfl
    refine h1.trans (CEFr.trans ?_ (ih _ (i + 1) (by omega)))
    unfold moveToFront
    split
    · exact CEFr.refl _
    · exact (dequeue_cef _ _).trans (enqueue_cef _ _)

theorem unassign_cef (k : Kitten) (lit : UInt32) : CEFr k (k.unassign lit) := by
  unfold unassign updateSearch
  dsimp only
  split <;> ce_upd

theorem backtrackLoop_cef (jump : UInt32) : ∀ (k : Kitten), CEFr k (k.backtrackLoop jump) := by
  intro k
  induction h : k.trail.size generalizing k with
  | zero =>
    rw [backtrackLoop, dite_eq_right (by omega)]
    exact CEFr.refl k
  | succ m ih =>
    rw [backtrackLoop, dite_eq_left (by omega)]
    dsimp only
    split
    · exact CEFr.refl k
    · have h1 : CEFr k { k with trail := k.trail.pop } := CEFr.of rfl rfl
      refine h1.trans ((unassign_cef _ _).trans (ih _ ?_))
      rw [unassign_trail]; simp only [Array.size_pop]; omega

theorem backtrack_cef (k : Kitten) (jump : UInt32) : CEFr k (k.backtrack jump) := by
  unfold backtrack
  exact (backtrackLoop_cef jump k).trans (CEFr.of rfl rfl)

theorem bump_cef (k : Kitten) : CEFr k k.bump := bumpLoop_cef _ _ _

theorem analyze_cef (k : Kitten) (conflict : UInt32) : CEFr k (k.analyze conflict) := by
  have h1 : CEFr k { k with klause := k.klause.push INVALID } := CEFr.of rfl rfl
  have h2 := anaLoop_cef k.level k.trail.size { k with klause := k.klause.push INVALID } conflict 0 0 1
  generalize hr : ({ k with klause := k.klause.push INVALID } : Kitten).anaLoop k.level conflict
    k.trail.size 0 0 1 = r at h2
  obtain ⟨k2, uip, jmp⟩ := r
  rw [analyze_split k conflict hr]
  dsimp only at h2
  have h3 : CEFr k2 { k2 with klause := k2.klause.set! 0 (uip ^^^ 1) } := CEFr.of rfl rfl
  have h4 := bump_cef { k2 with klause := k2.klause.set! 0 (uip ^^^ 1) }
  generalize ({ k2 with klause := k2.klause.set! 0 (uip ^^^ 1) } : Kitten).bump = k4 at h4 ⊢
  have h5 : CEFr k4 { k4 with analyzed := #[] } := CEFr.of rfl rfl
  have h6 := newLearnedKlause_cef { k4 with analyzed := #[] }
  generalize ({ k4 with analyzed := #[] } : Kitten).newLearnedKlause = r2 at h6 ⊢
  obtain ⟨ref, k6⟩ := r2
  dsimp only at h6 ⊢
  have h7 : CEFr k6 { k6 with resolved := #[], klause := #[] } := CEFr.of rfl rfl
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans
    ((backtrack_cef _ _).trans (assign_cef _ _ _))))))))

theorem incMarkLoop_cef (c n : Nat) : ∀ (k : Kitten) (i : Nat), CEFr k (incMark.incMarkLoop k c i n) := by
  intro k i
  induction h : n - i generalizing k i with
  | zero =>
    rw [incMark.incMarkLoop, ite_eq_right (by omega)]
    exact CEFr.refl k
  | succ m ih =>
    rw [incMark.incMarkLoop, ite_eq_left (by omega)]
    dsimp only
    split
    · exact ih k (i + 1) (by omega)
    · exact (CEFr.of rfl rfl).trans (ih _ (i + 1) (by omega))

theorem incMark_cef (k : Kitten) (ref : UInt32) : CEFr k (k.incMark ref) := by
  unfold incMark
  exact (CEFr.of rfl rfl).trans (incMarkLoop_cef _ _ _ _)

theorem unmarkAnalyzed_cef : ∀ (k : Kitten) (i : Nat), CEFr k (k.unmarkAnalyzed i) := by
  intro k i
  induction h : k.analyzed.size - i generalizing k i with
  | zero =>
    rw [unmarkAnalyzed, ite_eq_right (by omega)]
    exact CEFr.refl k
  | succ m ih =>
    rw [unmarkAnalyzed, ite_eq_left (by omega)]
    exact (CEFr.of rfl rfl).trans (ih _ (i + 1) (by simp only; omega))

theorem analyzeInconsistent_cef (k : Kitten) (ref : UInt32)
    (h : Acc (WhileR incCont incBody) (k.incMark ref, 0)) : CEFr k (k.analyzeInconsistent ref h) := by
  unfold analyzeInconsistent
  split
  · ce_upd
  · have hw := (kwhile_inv incCont incBody (fun s => CEFr k s.1)
      (fun s _ hs => hs.trans (incMark_cef _ _)) _ h (incMark_cef k ref)).1
    generalize kwhile incCont incBody (k.incMark ref, 0) h = r at hw
    obtain ⟨k1, n⟩ := r
    dsimp only at hw ⊢
    have h2 := newLearnedKlause_cef k1
    generalize k1.newLearnedKlause = r2 at h2
    obtain ⟨ref2, k2⟩ := r2
    dsimp only at h2 ⊢
    have h3 : CEFr k2 { k2 with inconsistent := ref2 } := CEFr.of rfl rfl
    exact hw.trans (h2.trans (h3.trans ((unmarkAnalyzed_cef _ _).trans (CEFr.of rfl rfl))))


/-! ### Failing assumptions -/

theorem failingLits_cef (c n : Nat) :
    ∀ (k : Kitten) (i : Nat) (op : UInt32) (work : Array UInt32), CEFr k (k.failingLits c i n op work).1 := by
  intro k i
  induction h : n - i generalizing k i with
  | zero =>
    intro op work
    rw [failingLits, ite_eq_right (by omega)]
    exact CEFr.refl k
  | succ m ih =>
    intro op work
    rw [failingLits, ite_eq_left (by omega)]
    dsimp only
    split
    · exact ih k (i + 1) (by omega) _ _
    · split <;> exact (CEFr.of rfl rfl).trans (ih _ (i + 1) (by omega) _ _)

theorem failedDecision_cef (k : Kitten) (idx : UInt32) : CEFr k (k.failedDecision idx) := by
  unfold failedDecision; exact CEFr.of rfl rfl

theorem failingLoop_cef :
    ∀ (p : Nat) (k : Kitten) (op : UInt32) (work : Array UInt32), CEFr k (k.failingLoop p op work).1 := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro k op work
    rw [failingLoop]
    split
    · exact CEFr.refl k
    · dsimp only
      split
      · exact CEFr.refl k
      · rename_i hp
        split
        · exact (failedDecision_cef _ _).trans (ih _ (findMarked_lt _ p hp) _ _ _)
        · have h1 : CEFr k { k with resolved := k.resolved.push k.reasons[((k.findMarked p).1 / 2).toNat]! } :=
            CEFr.of rfl rfl
          exact (h1.trans (failingLits_cef _ _ _ _ _ _)).trans (ih _ (findMarked_lt _ p hp) _ _ _)

theorem failingWork_cef (work : Array UInt32) : ∀ (k : Kitten) (i : Nat), CEFr k (k.failingWork work i) := by
  intro k i
  induction h : work.size - i generalizing k i with
  | zero =>
    rw [failingWork, ite_eq_right (by omega)]
    exact CEFr.refl k
  | succ m ih =>
    rw [failingWork, ite_eq_left (by omega)]
    dsimp only
    split
    · exact (failedDecision_cef _ _).trans (ih _ (i + 1) (by omega))
    · exact (CEFr.of rfl rfl).trans (ih _ (i + 1) (by omega))

theorem failTail_cef (k k0 : Kitten) (work : Array UInt32) (h : CEFr k k0) :
    CEFr k (let k := k0.failingWork work 0
      let k := k.unmarkAnalyzed 0
      let k := { k with analyzed := #[] }
      let (failingRef, k) := if k.resolved.size == 1 then (k.resolved[0]!, k) else k.newLearnedKlause
      { k with failing := failingRef, resolved := #[], klause := #[] }) := by
  have h1 := h.trans ((failingWork_cef work k0 0).trans (unmarkAnalyzed_cef _ 0))
  dsimp (config := { etaStruct := .none }) only
  generalize (k0.failingWork work 0).unmarkAnalyzed 0 = k1 at h1 ⊢
  have h2 : CEFr k { k1 with analyzed := #[] } := h1.trans (CEFr.of rfl rfl)
  split
  next fr k' e =>
  split at e
  · cases e; exact h2.trans (CEFr.of rfl rfl)
  · have h3 := newLearnedKlause_cef { k1 with analyzed := #[] }
    rw [e] at h3
    exact h2.trans (h3.trans (CEFr.of rfl rfl))

theorem analyzeFailing_cef (k : Kitten) : CEFr k k.analyzeFailing := by
  unfold analyzeFailing
  generalize k.failingScan 0 INVALID INVALID = sc
  obtain ⟨c, f, u⟩ := sc
  dsimp only
  split
  · exact CEFr.of rfl rfl
  split
  · exact CEFr.of rfl rfl
  refine failTail_cef k _ _ ?_
  exact (CEFr.of rfl rfl).trans (failingLoop_cef _ _ _ _)


theorem unitsLoop_cef (k : Kitten) (next : Nat) : CEFr k (k.unitsLoop next).1 := by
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
    exact CEFr.refl k
  | case3 k next hn _ _ _ hv hneg ih =>
    rw [Kitten.unitsLoop, dite_eq_left hn]
    dsimp only
    rw [ite_eq_right hv, ite_eq_right hneg]
    exact (assign_cef _ _ _).trans ih
  | case4 k next hn =>
    rw [Kitten.unitsLoop, dite_eq_right hn]
    exact CEFr.refl k


theorem decideSel_cef (k2 : Kitten) (a : UInt32) (hq : QOK k2)
    (hc : k2.unassigned.toNat = countU k2.values (k2.lits / 2)) (hu : k2.unassigned ≠ 0)
    (hv : k2.lits / 2 ≤ 2 ^ 31) : CEFr k2 (decideSel k2 a hq hc hu hv).1 := by
  unfold decideSel
  split
  · ce_upd
  · exact CEFr.refl k2

theorem decideRest_cef (k2 : Kitten) (a : UInt32) (hq : QOK k2)
    (hc : k2.unassigned.toNat = countU k2.values (k2.lits / 2)) (hv : k2.lits / 2 ≤ 2 ^ 31) :
    CEFr k2 (decideRest k2 a hq hc hv).2 := by
  unfold decideRest
  split
  · exact CEFr.refl k2
  split
  · exact CEFr.refl k2
  split
  · exact CEFr.refl k2
  rename_i hu _ _
  have h1 := decideSel_cef k2 a hq hc (by simpa using hu) hv
  generalize decideSel k2 a hq hc (by simpa using hu) hv = r at h1
  exact h1.trans ((CEFr.of rfl rfl).trans (assign_cef _ _ _))


theorem decide_tail_cef' (k1 : Kitten) (ha1 : k1.assumptions.size < 2 ^ 31)
    (hq : QOK (k1.decideAssumptions ha1).1)
    (hc : (k1.decideAssumptions ha1).1.unassigned.toNat =
      countU (k1.decideAssumptions ha1).1.values ((k1.decideAssumptions ha1).1.lits / 2))
    (hv : (k1.decideAssumptions ha1).1.lits / 2 ≤ 2 ^ 31) :
    CEFr k1 (if (k1.decideAssumptions ha1).2.1 = true then (20, (k1.decideAssumptions ha1).1.analyzeFailing)
      else (k1.decideAssumptions ha1).1.decideRest (k1.decideAssumptions ha1).2.2 hq hc hv).2 := by
  obtain ⟨L, e, -⟩ := decideAssumptions_spec k1 ha1
  have h0 : CEFr k1 (k1.decideAssumptions ha1).1 := by rw [e]; exact CEFr.of rfl rfl
  split
  · exact h0.trans (analyzeFailing_cef _)
  · exact h0.trans (decideRest_cef _ _ hq hc hv)

theorem decide_cef' (k : Kitten) (hq : QOK k) (hc : k.unassigned.toNat = countU k.values (k.lits / 2))
    (ha : k.assumptions.size < 2 ^ 31) (hv : k.lits / 2 ≤ 2 ^ 31) :
    CEFr k (k.decide hq hc ha hv).2 := by
  unfold decide
  dsimp only
  split
  · exact (CEFr.of rfl rfl : CEFr k k.flushTrail).trans (decide_tail_cef' k.flushTrail _ _ _ _)
  · exact decide_tail_cef' _ _ _ _ _


theorem cbTrail_cef : ∀ (k : Kitten) (i : Nat), CEFr k (k.cbTrail i) := by
  intro k i
  induction h : k.trail.size - i generalizing k i with
  | zero =>
    rw [cbTrail, ite_eq_right (by omega)]
    exact CEFr.refl k
  | succ m ih =>
    rw [cbTrail, ite_eq_left (by omega)]
    exact (unassign_cef _ _).trans (ih _ (i + 1) (by rw [unassign_trail]; omega))

theorem cbUnits_cef : ∀ (k : Kitten) (i : Nat), CEFr k (k.cbUnits i) := by
  intro k i
  induction h : k.units.size - i generalizing k i with
  | zero =>
    rw [cbUnits, ite_eq_right (by omega)]
    exact CEFr.refl k
  | succ m ih =>
    have hu : ∀ (k : Kitten) (lit : UInt32), (k.unassign lit).units = k.units := by
      intro k lit; unfold unassign updateSearch; dsimp only; split <;> rfl
    rw [cbUnits, ite_eq_left (by omega)]
    dsimp only
    split
    · exact ih _ (i + 1) (by omega)
    · exact (unassign_cef _ _).trans (ih _ (i + 1) (by rw [hu]; omega))

theorem cb_cef (k : Kitten) : CEFr k k.completelyBacktrackToRootLevel := by
  unfold completelyBacktrackToRootLevel
  dsimp only
  have h1 := cbTrail_cef k 0
  generalize k.cbTrail 0 = k1 at h1
  have h2 : CEFr k1 { k1 with trail := #[] } := CEFr.of rfl rfl
  have h3 := cbUnits_cef { k1 with trail := #[] } 0
  generalize ({ k1 with trail := #[] } : Kitten).cbUnits 0 = k3 at h3
  exact h1.trans (h2.trans (h3.trans (CEFr.of rfl rfl)))


/-! ### Propagation -/

theorem propLoop_cef (nl : UInt32) (n : Nat) :
    ∀ (k : Kitten) (ws : Array Katch) (p q : Nat) (ticks : UInt64), ws.size - p = n →
      CEFr k (k.propLoop nl ws p q ticks).k := by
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
        · exact CEFr.refl k
        · exact (assign_cef _ _ _).trans (ih _ hs _ _ _ _ _ rfl)
      · split
        · exact ih _ (by simp only [Array.size_set!] at hs ⊢; omega) _ _ _ _ _ rfl
        · generalize k.findReplacement ws[p].ref.toNat 2 (k.ksize ws[p].ref.toNat).toNat INVALID (-1) = fr
          obtain ⟨r, repl, v⟩ := fr
          dsimp only
          split
          · refine CEFr.trans ?_ (ih _ hs _ _ _ _ _ rfl)
            rw [moveWatch_watchKlause_eq]; ce_upd
          · split
            · exact CEFr.refl k
            · exact (assign_cef _ _ _).trans (ih _ hs _ _ _ _ _ rfl)
  · rw [dite_eq_right hp]
    exact CEFr.refl k

theorem propagateLiteral_cef (k : Kitten) (lit : UInt32) : CEFr k (k.propagateLiteral lit).2 := by
  unfold Kitten.propagateLiteral
  dsimp only
  have h1 := propLoop_cef (lit ^^^ 1) _ { k with watches := k.watches.set! (lit ^^^ 1).toNat #[] }
    k.watches[(lit ^^^ 1).toNat]! 0 0 (UInt64.ofNat ((8 * k.watches[(lit ^^^ 1).toNat]!.size) >>> 7) + 1) rfl
  generalize propLoop { k with watches := k.watches.set! (lit ^^^ 1).toNat #[] } (lit ^^^ 1)
    k.watches[(lit ^^^ 1).toNat]! 0 0 (UInt64.ofNat ((8 * k.watches[(lit ^^^ 1).toNat]!.size) >>> 7) + 1) = r at h1
  exact ((CEFr.of rfl rfl : CEFr k { k with watches := k.watches.set! (lit ^^^ 1).toNat #[] }).trans h1).trans
    (CEFr.of rfl rfl)

theorem propagate_cef (k : Kitten) (hp : Acc (WhileR propCont propBody) (k, INVALID, 0)) :
    CEFr k (k.propagate hp).2 := by
  have := kwhile_inv propCont propBody (fun s => CEFr k s.1)
    (fun s _ hi => by
      obtain ⟨k', conflict, n⟩ := s
      dsimp only at hi ⊢
      unfold propBody
      dsimp only
      have h3 := propagateLiteral_cef k' k'.trail[k'.propagated.toNat]!
      generalize k'.propagateLiteral k'.trail[k'.propagated.toNat]! = r at h3
      obtain ⟨c, k''⟩ := r
      exact hi.trans (h3.trans (CEFr.of rfl rfl)))
    (k, INVALID, 0) hp (CEFr.refl k)
  unfold Kitten.propagate
  generalize kwhile propCont propBody (k, INVALID, 0) hp = s at this
  obtain ⟨k', c, n⟩ := s
  exact this.1.trans (CEFr.of rfl rfl)

theorem propagateUnits_cef (k : Kitten) (h : KS k) (hs : k.status = 0) :
    CEFr k (k.propagateUnits h hs).2 := by
  unfold propagateUnits
  split
  · exact CEFr.refl k
  split
  · exact CEFr.refl k
  dsimp only
  have hu := unitsLoop_cef k 0
  split
  · exact hu.trans (analyzeInconsistent_cef _ _ _)
  · split
    · exact hu.trans (propagate_cef _ _)
    · exact hu.trans ((propagate_cef _ _).trans (analyzeInconsistent_cef _ _ _))

theorem solveStep_cef (s : Int × Kitten) (hc : solveCont s = true) (h : SInv s) :
    CEFr s.2 (solveStep s hc h).2 := by
  unfold solveStep
  dsimp only
  have hk := propagate_cef s.2 (KS.accProp h.1 (h.2.2.2.2 (solveCont_true hc).1).1)
  split
  · split
    · exact hk.trans (analyze_cef _ _)
    · exact hk.trans (analyzeInconsistent_cef _ _ _)
  · exact hk.trans (decide_cef' _ _ _ _ _)

theorem resetAssumptionsLoop_cef (k : Kitten) : CEFr k k.resetAssumptionsLoop := by
  induction k using Kitten.resetAssumptionsLoop.induct with
  | case1 k h _ ih =>
    rw [resetAssumptionsLoop, dite_eq_left h]
    exact (CEFr.of rfl rfl).trans ih
  | case2 k h =>
    rw [resetAssumptionsLoop, dite_eq_right h]
    exact CEFr.refl k

theorem resetAssumptions_cef (k : Kitten) : CEFr k k.resetAssumptions := by
  unfold resetAssumptions
  dsimp only
  have h1 := resetAssumptionsLoop_cef k
  split
  · exact h1.trans (CEFr.of rfl rfl)
  · exact h1.trans (CEFr.of rfl rfl)


theorem kittenRandomizePhases_cef (k : Kitten) : CEFr k k.kittenRandomizePhases := by
  obtain ⟨P, G, e⟩ := kittenRandomizePhases_fr k
  rw [e]; ce_upd

theorem flipLoop_cef (lit : UInt32) (n : Nat) :
    ∀ (k : Kitten) (ws : Array Katch) (p q : Nat) (ticks : UInt64), ws.size - p = n →
      CEFr k (flipLoop k lit ws p q ticks).k := by
  induction n with
  | zero =>
    intro k ws p q ticks hn
    have hp : ¬ p < ws.size := by omega
    rw [flipLoop, dite_eq_right hp]
    exact CEFr.refl k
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
        · refine CEFr.trans ?_ (ih _ _ _ _ _ hs)
          rw [moveWatch_watchKlause_eq]; ce_upd
        · exact CEFr.refl k

theorem kittenFlipLiteral_cef (k : Kitten) (elit : UInt32) (hs : k.status = 10) :
    CEFr k (k.kittenFlipLiteral elit hs).2 := by
  unfold Kitten.kittenFlipLiteral
  split
  · exact CEFr.refl k
  · split
    · exact CEFr.refl k
    · rename_i ilit _ _
      unfold Kitten.flipLiteral
      split
      · exact CEFr.refl k
      · dsimp only
        generalize (if k.values[ilit.toNat]! < 0 then ilit ^^^ 1 else ilit) = l
        have := flipLoop_cef l (k.watches[l.toNat]!).size { k with watches := k.watches.set! l.toNat #[] }
          (k.watches[l.toNat]!) 0 0 (UInt64.ofNat ((8 * (k.watches[l.toNat]!).size) >>> 7) + 1)
          (Nat.sub_zero _)
        generalize flipLoop { k with watches := k.watches.set! l.toNat #[] } l (k.watches[l.toNat]!) 0 0
          (UInt64.ofNat ((8 * (k.watches[l.toNat]!).size) >>> 7) + 1) = r at this ⊢
        have h0 : CEFr k { k with watches := k.watches.set! l.toNat #[] } := CEFr.of rfl rfl
        split
        · exact (h0.trans this).trans (CEFr.of rfl rfl)
        · exact (h0.trans this).trans (CEFr.of rfl rfl)


theorem initQueueLoop_cef (newVars : Nat) (n : Nat) : ∀ (k : Kitten) (idx : Nat), newVars - idx = n →
    CEFr k (k.initQueueLoop idx newVars) := by
  induction n with
  | zero =>
    intro k idx hn
    rw [initQueueLoop, ite_eq_right (by omega)]
    exact CEFr.refl k
  | succ n ih =>
    intro k idx hn
    rw [initQueueLoop, ite_eq_left (by omega)]
    dsimp only
    exact ((CEFr.of rfl rfl : CEFr k { k with unassigned := k.unassigned + 1 }).trans
      (enqueue_cef _ (UInt32.ofNat idx))).trans (ih _ (idx + 1) (by omega))

theorem enlargeInternal_cef (k : Kitten) (newLits : Nat) : CEFr k (k.enlargeInternal newLits) := by
  unfold enlargeInternal initQueue updateSearch
  dsimp only
  have h1 : CEFr k (if k.size < newLits then k.resizeInternal k.lits
      (growSize (if k.size ≠ 0 then 2 * k.size else 2) newLits (by split <;> omega)) else k) := by
    split
    · unfold resizeInternal; ce_upd
    · exact CEFr.refl k
  generalize (if k.size < newLits then k.resizeInternal k.lits
      (growSize (if k.size ≠ 0 then 2 * k.size else 2) newLits (by split <;> omega)) else k) = k1 at h1
  have h2 : CEFr k ({ k1 with lits := newLits } : Kitten) := h1.trans (CEFr.of rfl rfl)
  have h3 := initQueueLoop_cef (newLits / 2) _ ({ k1 with lits := newLits } : Kitten) (k.lits / 2) rfl
  generalize ({ k1 with lits := newLits } : Kitten).initQueueLoop (k.lits / 2) (newLits / 2) = k3 at h3
  exact (h2.trans h3).trans (CEFr.of rfl rfl)

theorem unmarkKlause_cef (n : Nat) : ∀ (k : Kitten) (i : Nat), k.klause.size - i = n →
    CEFr k (k.unmarkKlause i) := by
  induction n with
  | zero =>
    intro k i hn
    rw [unmarkKlause, ite_eq_right (by omega)]
    exact CEFr.refl k
  | succ n ih =>
    intro k i hn
    rw [unmarkKlause, ite_eq_left (by omega)]
    exact (CEFr.of rfl rfl).trans (ih _ _ (by simp only; omega))


/-! ### Adding clauses and assumptions -/

theorem connectNewKlause_cef' (k K : Kitten) (ref : UInt32) (h : CEFr k K) :
    CEFr k { K.connectNewKlause ref with endOriginalRef := (K.connectNewKlause ref).klauses.size } :=
  (h.trans (connectNewKlause_cef K ref)).trans (CEFr.of rfl rfl)

theorem newOriginalKlause_cef (k : Kitten) (id : UInt32) : CEFr k (k.newOriginalKlause id) := by
  unfold newOriginalKlause
  split
  · exact CEFr.oorT rfl rfl
  · dsimp only [newReference]
    exact connectNewKlause_cef' _ _ _ (CEFr.of rfl rfl)

/-- `k'` has the core stack and the status of `k`, is only out of resources if `k` is, and its
  exported variables satisfy `P` if those of `k` do. -/
def IFr (P : Nat → Prop) (k k' : Kitten) : Prop :=
  k'.core = k.core ∧ k'.status = k.status ∧ (k'.outOfResources = false → k.outOfResources = false) ∧
    (KExpOK P k → KExpOK P k')

theorem IFr.refl (k : Kitten) : IFr P k k := ⟨rfl, rfl, id, id⟩

theorem IFr.trans {a b c : Kitten} (h1 : IFr P a b) (h2 : IFr P b c) : IFr P a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun hf => h1.2.2.1 (h2.2.2.1 hf),
    fun he => h2.2.2.2 (h1.2.2.2 he)⟩

theorem CEFr.ifr {k k' : Kitten} (h : CEFr k k') : IFr P k k' :=
  ⟨h.core, h.status, h.2, fun he v hv => by rw [h.exports] at hv ⊢; exact he v hv⟩

/-- Exporting a new variable that satisfies `P`. -/
theorem IFr.push (k : Kitten) (x : UInt32) (I : Array UInt32) (hx : P x.toNat) :
    IFr P k { k with exports := k.exports.push x, imports := I } := by
  refine ⟨rfl, rfl, id, fun he v hv => ?_⟩
  have hv' : v < k.exports.size + 1 := by simpa using hv
  show P (k.exports.push x)[v]!.toNat
  rcases Nat.lt_or_ge v k.exports.size with h | h
  · rw [gpush_lt _ _ h]; exact he v h
  · have e : v = k.exports.size := by omega
    rw [e, gpush_eq]; exact hx

theorem importLiteral_ifr (k : Kitten) (elit : UInt32) (hp : P (elit.toNat / 2)) :
    IFr P k (k.importLiteral elit).2 := by
  unfold importLiteral
  dsimp only
  have h1 : CEFr k (if (elit / 2).toNat ≥ k.evars then k.enlargeExternal (elit / 2).toNat else k) := by
    split
    · unfold enlargeExternal; dsimp only; split <;> ce_upd
    · exact CEFr.refl k
  generalize (if (elit / 2).toNat ≥ k.evars then k.enlargeExternal (elit / 2).toNat else k) = k1 at h1
  have hx : P (UInt32.ofNat (elit / 2).toNat).toNat := by
    rw [UInt32.ofNat_toNat, toNat_div_two]; exact hp
  split
  · dsimp only
    have h2 := IFr.trans h1.ifr (IFr.push k1 _
      (k1.imports.set! (elit / 2).toNat (UInt32.ofNat k1.exports.size + 1)) hx)
    split
    · exact h2.trans (enlargeInternal_cef _ _).ifr
    · exact h2
  · dsimp only
    split
    · exact h1.ifr.trans (enlargeInternal_cef _ _).ifr
    · exact h1.ifr

theorem importClause_ifr (elits : Array UInt32) (except : UInt32)
    (hp : ∀ x ∈ elits.toList, P (x.toNat / 2)) (n : Nat) :
    ∀ (k : Kitten) (i : Nat), elits.size - i = n → IFr P k (k.importClause elits except i) := by
  induction n with
  | zero =>
    intro k i hn
    rw [importClause, ite_eq_right (by omega)]
    exact IFr.refl k
  | succ n ih =>
    intro k i hn
    have hi : i < elits.size := by omega
    rw [importClause, ite_eq_left hi]
    dsimp only
    split
    · exact ih _ _ (by omega)
    · have hx : P (elits[i]!.toNat / 2) := by
        rw [getElem!_pos elits i hi]; exact hp _ (Array.getElem_mem_toList hi)
      have h1 := importLiteral_ifr k elits[i]! hx
      generalize k.importLiteral elits[i]! = p at h1
      obtain ⟨ilit, k1⟩ := p
      refine IFr.trans h1 (IFr.trans ?_ (ih _ _ (by omega)))
      exact (CEFr.of rfl rfl).ifr

theorem kittenClause_ifr {k : Kitten} (hs : k.status = 0) (elits : Array UInt32)
    (hd : DistinctVars elits INVALID) (hb : ExtLitsOK elits INVALID)
    (hp : ∀ x ∈ elits.toList, P (x.toNat / 2)) : IFr P k (k.kittenClause elits hd hb) := by
  unfold kittenClause kittenClauseWithIdAndException
  dsimp only
  rw [ite_eq_right (by simp [hs])]
  have h2 := importClause_ifr elits INVALID hp _ k 0 rfl
  generalize k.importClause elits INVALID 0 = k2 at h2
  have h3 := unmarkKlause_cef _ k2 0 rfl
  generalize k2.unmarkKlause 0 = k3 at h3
  have h4 := newOriginalKlause_cef k3 INVALID
  generalize k3.newOriginalKlause INVALID = k4 at h4
  refine IFr.trans (IFr.trans (IFr.trans h2 h3.ifr) h4.ifr) ?_
  exact (CEFr.of rfl rfl).ifr

/-- `reset_incremental` empties the core stack. -/
theorem resetIncremental_core (k : Kitten) (hc : CoreE k) : k.resetIncremental.core = #[] := by
  unfold resetIncremental
  dsimp only
  have h1 := cb_cef k
  generalize k.completelyBacktrackToRootLevel = k1 at h1
  have h2 : CEFr k1 (if k1.assumptions.size != 0 then k1.resetAssumptions else k1) := by
    split
    · exact resetAssumptions_cef k1
    · exact CEFr.refl k1
  generalize (if k1.assumptions.size != 0 then k1.resetAssumptions else k1) = k2 at h2
  have h3 := h1.trans h2
  split
  · rfl
  · rename_i hne
    show k2.core = #[]
    rw [h3.core]
    exact hc (by rw [← h3.status]; simpa using hne)

theorem kittenAssume_oor {k : Kitten} (h : KInv k) (hsem : KSem k) (elit : UInt32)
    (ha : k.assumptions.size + 1 < 2 ^ 31) (hb : ExtLitOK elit) :
    (k.kittenAssume elit ha hb).outOfResources = false → k.outOfResources = false := by
  obtain ⟨-, -, -, -, -, ho0⟩ := resetIf_sem h hsem
  unfold Kitten.kittenAssume
  dsimp only
  generalize (if k.status != 0 then k.resetIncremental else k) = k0 at ho0
  have h2 := importLiteral_ifr (P := fun _ => True) k0 elit trivial
  generalize k0.importLiteral elit = p at h2
  obtain ⟨ilit, k1⟩ := p
  intro hf
  rw [← ho0]
  exact h2.2.2.1 hf

theorem kittenAssume_kss {k : Kitten} (h : KInv k) (hsem : KSem k) (elit : UInt32)
    (ha : k.assumptions.size + 1 < 2 ^ 31) (hb : ExtLitOK elit) (hc : CoreE k) (he : KExpOK P k)
    (hp : P (elit.toNat / 2)) :
    (k.kittenAssume elit ha hb).core = #[] ∧ KExpOK P (k.kittenAssume elit ha hb) := by
  obtain ⟨-, -, -, he0, -, -⟩ := resetIf_sem h hsem
  have hc0 : (if k.status != 0 then k.resetIncremental else k).core = #[] := by
    split
    · exact resetIncremental_core k hc
    · rename_i hne
      have hs : k.status = 0 := by simpa using hne
      exact hc (by rw [hs]; decide)
  have he1 : KExpOK P (if k.status != 0 then k.resetIncremental else k) := by
    intro v hv; rw [he0] at hv ⊢; exact he v hv
  unfold Kitten.kittenAssume
  dsimp only
  generalize (if k.status != 0 then k.resetIncremental else k) = k0 at hc0 he1
  have h2 := importLiteral_ifr k0 elit hp
  generalize k0.importLiteral elit = p at h2
  obtain ⟨ilit, k1⟩ := p
  obtain ⟨i1, -, -, i4⟩ := h2
  exact ⟨by show k1.core = #[]; rw [i1, hc0], i4 he1⟩

/-! ### Solving -/

/-- `kitten_solve` in status 0 keeps the core stack and the exports. -/
theorem kittenSolve_cef (k : Kitten) (h : KInv k) (hs : k.status = 0) :
    (k.kittenSolve h).2.core = k.core ∧ (k.kittenSolve h).2.exports = k.exports ∧
      ((k.kittenSolve h).2.outOfResources = false → k.outOfResources = false) := by
  have h1 := incSolved_spec (solveStart_spec k h)
  have hk1 : CEFr k k.solveStart.incSolved := by
    unfold solveStart incSolved
    rw [ite_eq_right (by simp [hs])]
    exact (cb_cef k).trans (CEFr.of rfl rfl)
  have hr := solveSearch_spec _ h1.1.ks h1.2.1 h1.2.2
    (fun hf => h1.1.kt (by rw [← h1.1.flag]; exact hf)) h1.1.level
  have hk2 : CEFr k (k.solveStart.incSolved.solveSearch h1.1.ks h1.2.1).2 := by
    unfold solveSearch
    split
    · exact hk1
    · exact hk1.trans (propagateUnits_cef _ _ _)
  have hloop := (kwhileI_inv solveCont SInv solveStep solveStep_inv (fun s => CEFr k s.2)
    (fun s hc hp hi => hi.trans (solveStep_cef s hc hp)) _ hr (solveAcc _) hk2).1
  unfold kittenSolve
  dsimp only
  generalize kwhileI solveCont SInv solveStep solveStep_inv _ hr (solveAcc _) = r at hloop
  unfold solveEnd
  dsimp only
  generalize (if r.1 < 0 || r.2.outOfResources then 0 else r.1) = res
  split
  · have h2 := hloop.trans (resetAssumptions_cef _)
    exact ⟨h2.core, h2.exports, h2.2⟩
  · exact ⟨hloop.core, hloop.exports, hloop.2⟩

/-! ### `kitten_clear` -/

theorem clearWatches_core (lits : Nat) : ∀ (n : Nat) (k : Kitten) (lit : Nat), lits - lit ≤ n →
    (k.clearWatches lit lits).core = k.core := by
  intro n
  induction n with
  | zero =>
    intro k lit hn
    rw [Kitten.clearWatches, ite_eq_right (by omega)]
  | succ n ih =>
    intro k lit hn
    by_cases hl : lit < lits
    · rw [Kitten.clearWatches, ite_eq_left hl]; exact ih _ _ (by omega)
    · rw [Kitten.clearWatches, ite_eq_right hl]

theorem clearImports_core : ∀ (n : Nat) (k : Kitten), k.exports.size ≤ n →
    k.clearImports.core = k.core := by
  intro n
  induction n with
  | zero =>
    intro k hn
    rw [Kitten.clearImports, dite_eq_right (by omega)]
  | succ n ih =>
    intro k hn
    by_cases h : 0 < k.exports.size
    · rw [Kitten.clearImports, dite_eq_left h]; exact ih _ (by simp; omega)
    · rw [Kitten.clearImports, dite_eq_right h]

theorem kittenClear_core (k : Kitten) : k.kittenClear.core = #[] := by
  have hK : (({ k with
      assumptions := #[], core := #[], klause := #[], klauses := #[], trail := #[], units := #[] } :
        Kitten).clearWatches 0 k.lits).clearImports.core = #[] := by
    rw [clearImports_core _ _ (Nat.le_refl _), clearWatches_core k.lits _ _ 0 (Nat.le_refl _)]
  unfold kittenClear clearKitten initializeKitten
  dsimp only
  repeat' (first | exact hK | split)

/-! ### `KSS` from frames -/

theorem KSS.of_orig {k k' : Kitten} (h : KSS Φ P k)
    (ho : k'.outOfResources = false → k.outOfResources = false) (he : k'.exports = k.exports)
    (hq : k'.outOfResources = false → OrigEq k k') (hc : CoreE k') : KSS Φ P k' := by
  have hi : ∀ β, intOf k' β = intOf k β := fun β => by unfold intOf; rw [he]
  refine ⟨fun hf β hβ => ?_, fun v hv => ?_, hc⟩
  · rw [hi β]; exact (hq hf _).mpr (h.ok (ho hf) β hβ)
  · rw [he] at hv ⊢; exact h.exp v hv

theorem KSS.cef {k k' : Kitten} (h : KSS Φ P k) (hc : CEFr k k')
    (hq : k'.outOfResources = false → OrigEq k k') : KSS Φ P k' :=
  h.of_orig hc.2 hc.exports hq (fun hs => by rw [hc.core]; exact h.core (by rw [← hc.status]; exact hs))

/-- `kitten_flip_literal`. -/
theorem KSS.flip {k : Kitten} (hk : SKn 0 k) (hs : k.status = 10) (h : KSS Φ P k) (elit : UInt32) :
    KSS Φ P (k.kittenFlipLiteral elit hs).2 :=
  h.cef (kittenFlipLiteral_cef k elit hs) (fun _ => (KSem.kittenFlipLiteral hk.inv hk.sem elit hs).2.1)

/-- `kitten_solve` in status 0. -/
theorem KSS.solve {n : Nat} {k : Kitten} (hk : SKn n k) (hs : k.status = 0) (h : KSS Φ P k) :
    KSS Φ P (k.kittenSolve hk.inv).2 := by
  obtain ⟨c1, c2, c3⟩ := kittenSolve_cef k hk.inv hs
  refine h.of_orig c3 c2 (kittenSolve_sem k hk.inv hk.sem).2.1 (fun _ => ?_)
  rw [c1]; exact h.core (by rw [hs]; decide)

/-- `kitten_assume` of a literal whose variable satisfies `P`. -/
theorem KSS.assume {k : Kitten} (h0 : KInv k) (hsem : KSem k) (h : KSS Φ P k) (elit : UInt32)
    (ha : k.assumptions.size + 1 < 2 ^ 31) (hb : ExtLitOK elit) (hp : P (elit.toNat / 2)) :
    KSS Φ P (k.kittenAssume elit ha hb) := by
  obtain ⟨-, s2, -⟩ := KSem.kittenAssume h0 hsem elit ha hb
  obtain ⟨hc, he⟩ := kittenAssume_kss h0 hsem elit ha hb h.core h.exp hp
  exact ⟨fun hf β hβ => (s2 β).mpr (h.ok (kittenAssume_oor h0 hsem elit ha hb hf) β hβ), he, fun _ => hc⟩

/-! ### Exported clauses -/

theorem litVal_litT (β : Nat → Bool) (l : UInt32) : Solver.litVal β l = true ↔ LitT β l.toNat := by
  unfold Solver.litVal LitT
  rw [Solver.sw_IDX_toNat]
  rcases Nat.mod_two_eq_zero_or_one l.toNat with e | e
  · have h0 : (l &&& 1) = 0 := UInt32.toNat_inj.mp (by rw [toNat_and_one, e]; try decide)
    rw [h0, e]; cases β (l.toNat / 2) <;> decide
  · have h1 : (l &&& 1) = 1 := UInt32.toNat_inj.mp (by rw [toNat_and_one, e]; try decide)
    rw [h1, e]; cases β (l.toNat / 2) <;> decide

theorem last_eq {L L' : List UInt32} {x y : UInt32} (h : L ++ [x] = L' ++ [y]) : L = L' ∧ x = y := by
  have := List.append_inj' h rfl
  exact ⟨this.1, by simpa using this.2⟩

/-- Pushing an implied lemma terminated by `INVALID_LIT` (`save_core_clause`). -/
theorem CoreL.app {c c' : Array UInt32} {E : List UInt32} (h : CoreL Φ P c) (hE : Solver.Implied Φ E)
    (hp : ∀ x ∈ E, P (x.toNat / 2)) (hi : INVALID_LIT ∉ E)
    (e : c'.toList = c.toList ++ E ++ [INVALID_LIT]) : CoreL Φ P c' := by
  intro A L B e2 hA hB hL
  rw [e] at e2
  rcases hB with hB | ⟨rfl, hL0⟩
  · obtain ⟨B', rfl⟩ : ∃ B', B = INVALID_LIT :: B' := by
      cases B with
      | nil => exact absurd hB (by simp)
      | cons y B' =>
        simp only [List.head?_cons, Option.some.injEq] at hB
        exact ⟨B', by rw [hB]⟩
    rcases List.eq_nil_or_concat B' with rfl | ⟨B0, y, rfl⟩
    · have e3 : c.toList ++ E = A ++ L := List.append_cancel_right e2
      rcases List.append_eq_append_iff.mp e3 with ⟨a', h1, h2⟩ | ⟨b', h1, h2⟩
      · rcases List.eq_nil_or_concat a' with rfl | ⟨a0, z, rfl⟩
        · rw [List.nil_append] at h2
          rw [← h2]
          exact ⟨hE, hp⟩
        · exfalso
          subst h1
          rcases hA with hA | hA
          · simp at hA
          · rw [List.concat_eq_append, ← List.append_assoc, List.getLast?_eq_some_iff] at hA
            obtain ⟨ys, hys⟩ := hA
            have hz := (last_eq hys).2
            exact hi (by rw [h2, ← hz]; simp)
      · refine ⟨hE.perm (fun x hx => by rw [h2]; exact List.mem_append_right _ hx), fun x hx => ?_⟩
        rw [h2] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact (h A b' [] (by rw [h1, List.append_nil]) hA (Or.inr ⟨rfl, List.ne_nil_of_mem hx⟩)
            (fun hm => hL (by rw [h2]; exact List.mem_append_left _ hm))).2 x hx
        · exact hp x hx
    · have e3 : c.toList ++ E ++ [INVALID_LIT] = (A ++ L ++ INVALID_LIT :: B0) ++ [y] := by
        rw [e2]; simp only [List.concat_eq_append, List.append_assoc, List.cons_append]
      obtain ⟨e4, -⟩ := last_eq e3
      have e5 : c.toList ++ E = (A ++ L ++ [INVALID_LIT]) ++ B0 := by rw [e4]; simp
      rcases List.append_eq_append_iff.mp e5 with ⟨a', h1, h2⟩ | ⟨b', h1, h2⟩
      · rcases List.eq_nil_or_concat a' with rfl | ⟨a0, z, rfl⟩
        · rw [List.append_nil] at h1
          exact h A L [INVALID_LIT] (by rw [← h1]) hA (Or.inl rfl) hL
        · exfalso
          have h3 : A ++ L ++ [INVALID_LIT] = (c.toList ++ a0) ++ [z] := by
            rw [h1, List.concat_eq_append, List.append_assoc]
          have hz := (last_eq h3).2
          exact hi (by rw [h2, hz]; simp)
      · exact h A L (INVALID_LIT :: b') (by rw [h1]; simp) hA (Or.inl rfl) hL
  · exfalso
    have e3 : c.toList ++ E ++ [INVALID_LIT] = (A ++ L.dropLast) ++ [L.getLast hL0] := by
      rw [e2, List.append_nil, List.append_assoc, List.dropLast_concat_getLast hL0]
    have hm := List.getLast_mem hL0
    rw [← (last_eq e3).2] at hm
    exact hL hm

theorem exportClause_mem (k : Kitten) (c n : Nat) (x : UInt32) : ∀ (m i : Nat) (acc : Array UInt32),
    n - i = m → (x ∈ (k.exportClause c i n acc).toList ↔
      x ∈ acc.toList ∨ ∃ j, i ≤ j ∧ j < n ∧ x = k.exportLiteral (k.klit c j)) := by
  intro m
  induction m with
  | zero =>
    intro i acc hm
    rw [exportClause, ite_eq_right (by omega)]
    exact ⟨Or.inl, fun h => h.elim id (fun ⟨j, h1, h2, _⟩ => absurd h2 (by omega))⟩
  | succ m ih =>
    intro i acc hm
    rw [exportClause, ite_eq_left (by omega), ih (i + 1) _ (by omega), Array.toList_push, List.mem_append,
      List.mem_singleton]
    constructor
    · rintro ((h | h) | ⟨j, h1, h2, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, Nat.le_refl _, by omega, h⟩
      · exact Or.inr ⟨j, by omega, h2, h3⟩
    · rintro (h | ⟨j, h1, h2, h3⟩)
      · exact Or.inl (Or.inl h)
      · by_cases hj : j = i
        · subst hj; exact Or.inl (Or.inr h3)
        · exact Or.inr ⟨j, by omega, h2, h3⟩

/-- The exported literals of a clause that holds in every model of `Φ` (`kitten_traverse_core_clauses`):
  an implied lemma whose variables are exported, without `INVALID_LIT`. -/
theorem eclause_ok {k : Kitten} (h : KS k) (hx : KExpOK P k) {c : Nat} (hc : IsClK k c)
    (hsat : ∀ β, Φ β → SatC (intOf k β) k.klauses c) :
    Solver.Implied Φ (k.exportClause c 0 (k.ksize c).toNat #[]).toList ∧
      (∀ x ∈ (k.exportClause c 0 (k.ksize c).toNat #[]).toList, P (x.toNat / 2)) ∧
      INVALID_LIT ∉ (k.exportClause c 0 (k.ksize c).toNat #[]).toList := by
  have hm := fun x => exportClause_mem k c (k.ksize c).toNat x _ 0 #[] rfl
  have hl : ∀ j, j < (k.ksize c).toNat → (k.klit c j).toNat < k.lits :=
    fun j hj => h.arena.lit_lt c hc j hj
  have hv : ∀ x ∈ (k.exportClause c 0 (k.ksize c).toNat #[]).toList,
      ∃ j, j < (k.ksize c).toNat ∧ x = k.exportLiteral (k.klit c j) := by
    intro x hxm
    rcases (hm x).mp hxm with h0 | ⟨j, -, h2, h3⟩
    · simp at h0
    · exact ⟨j, h2, h3⟩
  have hq : ∀ j, j < (k.ksize c).toNat → (k.exportLiteral (k.klit c j)).toNat / 2 + 1 < 2 ^ 31 ∧
      P ((k.exportLiteral (k.klit c j)).toNat / 2) := by
    intro j hj
    obtain ⟨⟨i1, i2, -⟩, -⟩ := exportLiteral_spec h (hl j hj)
    have h1 := (h.imports.exp _ i1).1
    have hev := h.imports.evars_lt
    rw [i2] at h1
    exact ⟨by omega, by rw [← i2]; exact hx _ i1⟩
  refine ⟨fun β hβ => ?_, fun x hxm => ?_, fun hxm => ?_⟩
  · obtain ⟨j, hj, ht⟩ := hsat β hβ
    have hj' : j < (k.ksize c).toNat := hj
    refine ⟨k.exportLiteral (k.klit c j), (hm _).mpr (Or.inr ⟨j, Nat.zero_le _, hj', rfl⟩), ?_⟩
    rw [litVal_litT]
    exact ((exportLiteral_spec h (hl j hj')).2 β).mp ht
  · obtain ⟨j, hj, rfl⟩ := hv x hxm
    exact (hq j hj).2
  · obtain ⟨j, hj, he⟩ := hv _ hxm
    have := (hq j hj).1
    rw [← he] at this
    exact absurd this (by decide)

/-! ### Two assumptions -/

/-- Two assumptions, `kitten_randomize_phases` and `kitten_solve`: after the answer 20 one of the
  assumptions is false in every model of `Φ`. -/
theorem assume2_solve_unsat {k : Kitten} (h : SKn 0 k) (hok : KOK Φ k) (a b : UInt32) (ha : ExtLitOK a)
    (hb : ExtLitOK b) (h1 : k.assumptions.size + 1 < 2 ^ 31)
    (h2 : (k.kittenAssume a h1 ha).assumptions.size + 1 < 2 ^ 31)
    (hK : KInv ((k.kittenAssume a h1 ha).kittenAssume b h2 hb).kittenRandomizePhases)
    (h20 : (((k.kittenAssume a h1 ha).kittenAssume b h2 hb).kittenRandomizePhases.kittenSolve hK).1 = 20)
    (β : Nat → Bool) (hβ : Φ β) : ¬ LitT β a.toNat ∨ ¬ LitT β b.toNat := by
  have S1 := h.assume (by decide) a ha
  obtain ⟨ia, ea, ia1, -, -⟩ := kittenAssume_imp h.inv h.sem a h1 ha
  have T1 := (KSem.kittenAssume h.inv h.sem a h1 ha).2.1
  have O1 := kittenAssume_oor h.inv h.sem a h1 ha
  generalize hk1 : k.kittenAssume a h1 ha = k1 at S1 ea ia1 h2 hK h20 T1 O1
  have S2 := S1.1.assume (by decide) b hb
  obtain ⟨ib, eb, ib1, x1, x2⟩ := kittenAssume_imp S1.1.inv S1.1.sem b h2 hb
  have T2 := (KSem.kittenAssume S1.1.inv S1.1.sem b h2 hb).2.1
  have O2 := kittenAssume_oor S1.1.inv S1.1.sem b h2 hb
  have ia2 := ia1.mono x1 x2
  generalize hk2 : k1.kittenAssume b h2 hb = k2 at S2 eb ib1 ia2 hK h20 T2 O2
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
  have Q3 := (kittenRandomizePhases_frame k2).1
  obtain ⟨P', G, eR⟩ := kittenRandomizePhases_fr k2
  have hR : k2.kittenRandomizePhases.assumptions = #[ia, ib] ∧ k2.kittenRandomizePhases.status = 0 ∧
      k2.kittenRandomizePhases.outOfResources = k2.outOfResources := by
    rw [eR]; exact ⟨hA, S2.2, rfl⟩
  generalize k2.kittenRandomizePhases = k3 at hR hK h20 hsem3 Q3
  obtain ⟨-, eA, -, -⟩ := kittenSolve_af k3 hK hR.2.1
  have eA' := eA (by rw [h20]; decide)
  have hf := (kittenSolve_sem k3 hK hsem3).2.2.1 (by rw [h20]; decide)
  have hf3 := (kittenSolve_cef k3 hK hR.2.1).2.2 hf
  have hf2 : k2.outOfResources = false := by rw [← hR.2.2]; exact hf3
  have m2 := (T2 β).mpr ((T1 β).mpr (hok (O1 (O2 hf2)) β hβ))
  obtain ⟨x, hx, -, hnx⟩ := kittenSolve_unsat k3 hK hsem3 h20 _ ((Q3 _).mpr m2)
  rw [eA', hR.1] at hx
  simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact Or.inl (fun ht => hnx ((ia2.litT β).mpr ht))
  · exact Or.inr (fun ht => hnx ((ib1.litT β).mpr ht))

/-! ### The kitten operations of sweeping keep `KSS` -/

/-- The fresh kitten of `init_sweeper` (no clauses, no exports, status 0). -/
theorem KSS.embedded (e : Embedding) :
    KSS Φ P ((kittenEmbedded e).kittenTrackAntecedents (kittenEmbedded_track e)) := by
  refine ⟨fun _ β _ c hc => ?_, fun v hv => absurd hv (Nat.not_lt_zero v), fun _ => rfl⟩
  have hc' : c ∈ starts true (#[] : Array UInt32) 0 := hc
  rw [starts] at hc'
  simp at hc'

theorem KSS.clearTrack (k : Kitten) : KSS Φ P (k.kittenClear.kittenTrackAntecedents (kittenClear_track k)) := by
  obtain ⟨e1, -, e3, -⟩ := kittenClear_facts k
  refine ⟨fun _ β _ c hc => ?_, fun v hv => ?_, fun _ => kittenClear_core k⟩
  · have hc' : c ∈ starts true k.kittenClear.klauses 0 := hc
    rw [e1, starts] at hc'
    simp at hc'
  · have hv' : v < k.kittenClear.exports.size := hv
    rw [e3] at hv'
    simp at hv'

theorem KSS.limit {k : Kitten} (h : KSS Φ P k) (L : UInt64) : KSS Φ P { k with limitTicks := L } :=
  h.cef (CEFr.of rfl rfl) (fun _ _ => Iff.rfl)

theorem KSS.setTicks {k : Kitten} (h : KSS Φ P k) (d : UInt64) : KSS Φ P (k.kittenSetTicksLimit d) := by
  unfold kittenSetTicksLimit
  exact h.limit _

/-- `kitten_clause` of an implied clause without `INVALID` (kitten skips that literal) whose variables
  satisfy `P`. -/
theorem KSS.clause {k : Kitten} (hk : SKn 0 k) (hs : k.status = 0) (h : KSS Φ P k)
    (elits : Array UInt32) (hd : DistinctVars elits INVALID) (hb : ExtLitsOK elits INVALID)
    (hv : INVALID ∉ elits.toList) (hi : Solver.Implied Φ elits.toList)
    (hp : ∀ x ∈ elits.toList, P (x.toNat / 2)) : KSS Φ P (k.kittenClause elits hd hb) := by
  obtain ⟨-, s2, -⟩ := KSem.kittenClause hk.inv hk.sem elits hd hb
  obtain ⟨i1, -, i3, i4⟩ := kittenClause_ifr hs elits hd hb hp
  refine ⟨fun hf β hβ => (s2 hf β).mpr ⟨h.ok (i3 hf) β hβ, ?_⟩, i4 h.exp,
    fun _ => by rw [i1]; exact h.core (by rw [hs]; decide)⟩
  obtain ⟨x, hx, hl⟩ := hi β hβ
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hj' : j < elits.size := by simpa using hj
  simp only [Array.getElem_toList] at hl
  refine ⟨j, hj', ?_, ?_⟩
  · rw [getElem!_pos elits j hj']
    intro e
    apply hv
    rw [← e]
    exact Array.getElem_mem_toList hj'
  · rw [getElem!_pos elits j hj']
    exact (litVal_litT β _).mp hl

end Kitten

namespace Solver

open Kitten

variable {Φ : (Nat → Bool) → Prop} {P : Nat → Prop}

theorem setKittenTicksLimit_ksw (sw : Sweeper) (k : SKit) (h : KSS Φ P k.1) :
    KSS Φ P (setKittenTicksLimit sw k).1 := by
  exact KSS.setTicks h _

theorem sweepSolve_ksw (s : Solver) (K : {k : Kitten // Kitten.SKn 2 k ∧ k.status = 0}) (h : KSS Φ P K.1) :
    KSS Φ P (sweepSolve s K).k.1 := by
  have h1 := K.2.1.randomize
  have hr : KSS Φ P K.1.kittenRandomizePhases :=
    h.cef (kittenRandomizePhases_cef _) (fun _ => (kittenRandomizePhases_frame _).1)
  exact KSS.solve h1.1 (h1.2.trans K.2.2) hr

theorem sweepAssume_ksw {n : Nat} (k : {k : Kitten // Kitten.SKn n k}) (hn : n ≤ 1) (lit : Lit)
    (hb : Kitten.ExtLitOK lit) (h : KSS Φ P k.1) (hp : P (lit.toNat / 2)) :
    KSS Φ P (sweepAssume k hn lit hb).1 := by
  exact KSS.assume k.2.inv k.2.sem h lit (k.2.assumePre hn) hb hp

theorem sweepSolve2_ksw (s : Solver) (k : SKit) (a b : Lit) (ha : Kitten.ExtLitOK a) (hb : Kitten.ExtLitOK b)
    (h : KSS Φ P k.1) (hpa : P (a.toNat / 2)) (hpb : P (b.toNat / 2)) :
    KSS Φ P (sweepSolve2 s k a b ha hb).k.1 := by
  have h1 := sweepAssume_ksw (n := 0) ⟨k.1, k.2⟩ (Nat.zero_le _) a ha h hpa
  have h2 := sweepAssume_ksw (n := 1)
    ⟨(sweepAssume (n := 0) ⟨k.1, k.2⟩ (Nat.zero_le _) a ha).1,
      (sweepAssume (n := 0) ⟨k.1, k.2⟩ (Nat.zero_le _) a ha).2.1⟩ (Nat.le_refl _) b hb h1 hpb
  exact sweepSolve_ksw s _ h2

/-- `sweepAssume`: the facts of `kitten_assume` used for the unsatisfiable answer. -/
theorem sweepAssume_sem {n : Nat} (k : {k : Kitten // Kitten.SKn n k}) (hn : n ≤ 1) (lit : Lit)
    (hb : Kitten.ExtLitOK lit) :
    (∃ ilit, (sweepAssume k hn lit hb).1.assumptions =
        (if k.1.status = 0 then k.1.assumptions else #[]).push ilit ∧
      ImpLit (sweepAssume k hn lit hb).1 ilit.toNat lit.toNat) ∧
    (∀ v, v < k.1.exports.size → (sweepAssume k hn lit hb).1.exports[v]! = k.1.exports[v]!) ∧
    k.1.exports.size ≤ (sweepAssume k hn lit hb).1.exports.size ∧
    (∀ E, SatOrig (intOf (sweepAssume k hn lit hb).1 E) (sweepAssume k hn lit hb).1.antecedents
        (sweepAssume k hn lit hb).1.klauses ↔ SatOrig (intOf k.1 E) k.1.antecedents k.1.klauses) ∧
    ((sweepAssume k hn lit hb).1.outOfResources = false → k.1.outOfResources = false) := by
  unfold sweepAssume
  dsimp only
  obtain ⟨ilit, e1, e2, e3, e4⟩ := kittenAssume_imp k.2.inv k.2.sem lit (k.2.assumePre hn) hb
  exact ⟨⟨ilit, e1, e2⟩, e3, e4, (KSem.kittenAssume k.2.inv k.2.sem lit (k.2.assumePre hn) hb).2.1,
    kittenAssume_oor k.2.inv k.2.sem lit (k.2.assumePre hn) hb⟩

/-- `sweep_solve` answering 20: kitten is not out of resources, and in every model of the original
  clauses one of the assumptions is false. -/
theorem sweepSolve_unsat (s : Solver) (K : {k : Kitten // Kitten.SKn 2 k ∧ k.status = 0})
    (h20 : (sweepSolve s K).res = 20) :
    K.1.outOfResources = false ∧ ∀ M, SatOrig M K.1.antecedents K.1.klauses →
      ∃ x ∈ K.1.assumptions, ¬ LitT M x.toNat := by
  have h1 := K.2.1.randomize
  have hsem := KSem.kittenRandomizePhases K.2.1.sem
  have Q := (kittenRandomizePhases_frame K.1).1
  obtain ⟨P', G, eR⟩ := kittenRandomizePhases_fr K.1
  have hR : K.1.kittenRandomizePhases.assumptions = K.1.assumptions ∧
      K.1.kittenRandomizePhases.outOfResources = K.1.outOfResources := by
    rw [eR]; exact ⟨rfl, rfl⟩
  have h0 : K.1.kittenRandomizePhases.status = 0 := h1.2.trans K.2.2
  unfold sweepSolve at h20
  dsimp only at h20
  have h20' : (K.1.kittenRandomizePhases.kittenSolve h1.1.inv).1 = 20 := h20
  clear h20
  generalize K.1.kittenRandomizePhases = k3 at h1 hsem Q hR h0 h20'
  obtain ⟨-, eA, -, -⟩ := kittenSolve_af k3 h1.1.inv h0
  have eA' := eA (by rw [h20']; decide)
  have hf := (kittenSolve_sem k3 h1.1.inv hsem).2.2.1 (by rw [h20']; decide)
  have hf3 := (kittenSolve_cef k3 h1.1.inv h0).2.2 hf
  refine ⟨by rw [← hR.2]; exact hf3, fun M hM => ?_⟩
  obtain ⟨x, hx, -, hnx⟩ := kittenSolve_unsat k3 h1.1.inv hsem h20' M ((Q M).mpr hM)
  rw [eA', hR.1] at hx
  exact ⟨x, hx, hnx⟩

/-- The unsatisfiable answer under the assumptions `a` and `b` implies `¬a ∨ ¬b`. -/
theorem sweepSolve2_unsat (s : Solver) (k : SKit) (a b : Lit) (ha : Kitten.ExtLitOK a) (hb : Kitten.ExtLitOK b)
    (h : KSS Φ P k.1) (h20 : (sweepSolve2 s k a b ha hb).res = 20) : Implied Φ [NOT a, NOT b] := by
  intro β hβ
  have h20' : (sweepSolve s (sweepAssume ⟨(sweepAssume k (Nat.zero_le _) a ha).1,
      (sweepAssume k (Nat.zero_le _) a ha).2.1⟩ (Nat.le_refl _) b hb)).res = 20 := h20
  clear h20
  have A1 := sweepAssume_sem k (Nat.zero_le _) a ha
  generalize sweepAssume k (Nat.zero_le _) a ha = K1 at A1 h20'
  have A2 := sweepAssume_sem ⟨K1.1, K1.2.1⟩ (Nat.le_refl _) b hb
  generalize sweepAssume ⟨K1.1, K1.2.1⟩ (Nat.le_refl _) b hb = K2 at A2 h20'
  obtain ⟨hf2, hU⟩ := sweepSolve_unsat s K2 h20'
  obtain ⟨⟨ia, ea, ia1⟩, -, -, T1, O1⟩ := A1
  obtain ⟨⟨ib, eb, ib1⟩, x1, x2, T2, O2⟩ := A2
  have ia2 := ia1.mono x1 x2
  have hA : K2.1.assumptions = #[ia, ib] := by
    rw [eb]
    show (if K1.1.status = 0 then K1.1.assumptions else #[]).push ib = #[ia, ib]
    rw [ite_eq_left K1.2.2, ea]
    have h0 : (if k.1.status = 0 then k.1.assumptions else #[]) = #[] := by
      split
      · rename_i hst
        rcases k.2.asm with e | e
        · exact absurd hst e
        · exact Array.eq_empty_of_size_eq_zero (by omega)
      · rfl
    rw [h0]; rfl
  have m2 := (T2 β).mpr ((T1 β).mpr (h.ok (O1 (O2 hf2)) β hβ))
  obtain ⟨x, hx, hnx⟩ := hU _ m2
  rw [hA] at hx
  simp at hx
  have hn : litVal β a ≠ true ∨ litVal β b ≠ true := by
    rcases hx with rfl | rfl
    · exact Or.inl (fun e => hnx ((ia2.litT β).mpr ((litVal_litT β _).mp e)))
    · exact Or.inr (fun e => hnx ((ib1.litT β).mpr ((litVal_litT β _).mp e)))
  rcases hn with hn | hn
  · refine ⟨NOT a, by simp, ?_⟩
    rw [litVal_NOT]; simpa using hn
  · refine ⟨NOT b, by simp, ?_⟩
    rw [litVal_NOT]; simpa using hn

theorem sweepFlip1_ksw (k : SKit) (lit : Lit) (h : KSS Φ P k.1) : KSS Φ P (sweepFlip1 k lit).2.1 := by
  unfold sweepFlip1
  split
  · rename_i hs
    exact KSS.flip k.2 hs h lit
  · exact h

theorem sweepFlipPair_ksw (k : SKit) (lit other : Lit) (h : KSS Φ P k.1) :
    KSS Φ P (sweepFlipPair k lit other).2.1 := by
  unfold sweepFlipPair
  split
  · rename_i hs
    have hf := KSS.flip k.2 hs h lit
    have hg := KSS.flip (k.2.flip hs lit).1 (k.2.flip hs lit).2 hf other
    dsimp only
    split
    · exact hf
    · split
      · exact hg
      · exact hg
  · exact h

theorem flipBackboneRound_ksw : ∀ (n : Nat) (bb : Array Lit) (p q flipped : Nat) (k : SKit)
    (hs : k.1.status = 10), bb.size - p = n → KSS Φ P k.1 →
    KSS Φ P (flipBackboneRound bb p q flipped k hs).2.2.2.1.1 := by
  intro n
  induction n with
  | zero =>
    intro bb p q flipped k hs hn h
    rw [flipBackboneRound, ite_eq_right (by omega)]
    exact h
  | succ n ih =>
    intro bb p q flipped k hs hn h
    rw [flipBackboneRound, ite_eq_left (by omega)]
    dsimp only
    have hf := KSS.flip k.2 hs h bb[p]!
    split
    · exact ih _ _ _ _ _ _ (by omega) hf
    · exact ih _ _ _ _ _ _ (by simp; omega) hf

theorem flipBackboneRounds_ksw (s : Solver) (maxRounds : Nat) : ∀ (n round : Nat) (sw : Sweeper)
    (k : SKit) (hs : k.1.status = 10), maxRounds - round = n → KSS Φ P k.1 →
    KSS Φ P (flipBackboneRounds s maxRounds round sw k hs).2.1 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro round sw k hs hn h
  rw [flipBackboneRounds]
  have h1 := flipBackboneRound_ksw _ sw.backbone 0 0 0 k hs rfl h
  generalize flipBackboneRound sw.backbone 0 0 0 k hs = R at h1 ⊢
  obtain ⟨bb, q, flipped, k'⟩ := R
  dsimp only at h1 ⊢
  split
  · exact h1
  split
  · exact h1
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ih (maxRounds - (round + 1)) (by omega) (round + 1) _ k'.1 k'.2 rfl h1
  · exact h1

theorem flipBackboneLiterals_ksw (s : Solver) (sw : Sweeper) (k : SKit) (h : KSS Φ P k.1) :
    KSS Φ P (flipBackboneLiterals s sw k).2.1 := by
  unfold flipBackboneLiterals
  dsimp only
  split
  · exact h
  split
  · exact flipBackboneRounds_ksw s _ _ 0 sw k _ rfl h
  · exact h

theorem flipClass_ksw (e : Nat) : ∀ (n : Nat) (part : Array Lit) (p q size flipped : Nat) (k : SKit)
    (hs : k.1.status = 10), e - p = n → KSS Φ P k.1 →
    KSS Φ P (flipClass part e p q size flipped k hs).2.2.2.2.1.1 := by
  intro n
  induction n with
  | zero =>
    intro part p q size flipped k hs hn h
    rw [flipClass, ite_eq_right (by omega)]
    exact h
  | succ n ih =>
    intro part p q size flipped k hs hn h
    rw [flipClass, ite_eq_left (by omega)]
    dsimp only
    have hf := KSS.flip k.2 hs h part[p]!
    split
    · split
      · exact hf
      · exact ih _ _ _ _ _ _ _ (by omega) hf
    · exact ih _ _ _ _ _ _ _ (by omega) hf

theorem flipPartitionRound_ksw : ∀ (n : Nat) (part : Array Lit) (src dst flipped : Nat) (k : SKit)
    (hs : k.1.status = 10), part.size - src = n → KSS Φ P k.1 →
    KSS Φ P (flipPartitionRound part src dst flipped k hs).2.2.2.1.1 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro part src dst flipped k hs hn h
  by_cases hp : src < part.size
  · rw [flipPartitionRound_cons _ _ _ _ _ _ hp]
    have hf := flipClass_ksw (classEnd part src) _ part src dst (classEnd part src - src) flipped k hs rfl h
    have hsz := flipClass_size (classEnd part src) part src dst (classEnd part src - src) flipped k hs
    have hge := classEnd_ge part src
    generalize flipClass part (classEnd part src) src dst (classEnd part src - src) flipped k hs = F
      at hf hsz ⊢
    obtain ⟨fp, fq, fsize, fflipped, fk⟩ := F
    dsimp only at hf hsz ⊢
    refine ih _ ?_ _ _ _ _ _ _ rfl hf
    split <;> (try simp only [Array.size_set!]) <;> omega
  · rw [flipPartitionRound, ite_eq_right hp]
    exact h

theorem flipPartitionRounds_ksw (s : Solver) (maxRounds : Nat) : ∀ (n round : Nat) (sw : Sweeper)
    (k : SKit) (hs : k.1.status = 10), maxRounds - round = n → KSS Φ P k.1 →
    KSS Φ P (flipPartitionRounds s maxRounds round sw k hs).2.1 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro round sw k hs hn h
  rw [flipPartitionRounds]
  have h1 := flipPartitionRound_ksw _ sw.partition 0 0 0 k hs rfl h
  generalize flipPartitionRound sw.partition 0 0 0 k hs = R at h1 ⊢
  obtain ⟨part, dst, flipped, k'⟩ := R
  dsimp only at h1 ⊢
  split
  · exact h1
  split
  · exact h1
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ih (maxRounds - (round + 1)) (by omega) (round + 1) _ k'.1 k'.2 rfl h1
  · exact h1

theorem flipPartitionLiterals_ksw (s : Solver) (sw : Sweeper) (k : SKit) (h : KSS Φ P k.1) :
    KSS Φ P (flipPartitionLiterals s sw k).2.1 := by
  unfold flipPartitionLiterals
  dsimp only
  split
  · exact h
  split
  · exact flipPartitionRounds_ksw s _ _ 0 sw k _ rfl h
  · exact h

theorem saveCore_ksw (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 20) (i : Nat) (h : KSS Φ P k.1) :
    KSS Φ P (saveCore s sw k hs i).2.1 := by
  have hf : k.1.outOfResources = false := k.2.inv.1.status_flag (by rw [hs]; decide)
  obtain ⟨-, -, c3, c4, -⟩ := kittenComputeClausalCore_sem k.1 k.2.inv k.2.sem ⟨hs, k.2.ant⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, f14, -⟩ :=
    computeClausalCore_frame k.2.inv (k.2.sem hf) ⟨hs, k.2.ant⟩ (k.2.inv.accCore ⟨hs, k.2.ant⟩)
  exact h.of_orig (fun _ => hf) f14 (fun _ => c3) (fun hs' => absurd c4 hs')

theorem setCore_core (sw : Sweeper) (i : Nat) (c : Array Lit) : (sw.setCore i c).core i = c := by
  by_cases h : i = 0
  · subst h; simp [Sweeper.setCore, Sweeper.core]
  · simp [Sweeper.setCore, Sweeper.core, h]

theorem drop_cons_get {a : Array UInt32} {i : Nat} (hi : i < a.size) :
    a.toList.drop i = a[i]! :: a.toList.drop (i + 1) := by
  rw [getElem!_pos a i hi, List.drop_eq_getElem_cons (by simpa using hi), Array.getElem_toList]

theorem saveCoreLits_spec (s : Solver) (learned : Bool) (lits : Array UInt32) : ∀ (n i nf : Nat)
    (core : Array Lit), lits.size - i = n → saveCoreLits s learned lits i nf core = none ∨
      ∃ c', saveCoreLits s learned lits i nf core = some c' ∧ c'.toList = core.toList ++ lits.toList.drop i := by
  intro n
  induction n with
  | zero =>
    intro i nf core hn
    rw [saveCoreLits, ite_eq_right (by omega)]
    exact Or.inr ⟨core, rfl, by rw [List.drop_eq_nil_of_le (by simp; omega), List.append_nil]⟩
  | succ n ih =>
    intro i nf core hn
    have hi : i < lits.size := by omega
    have key : ∀ nf', saveCoreLits s learned lits (i + 1) nf' (core.push lits[i]!) = none ∨
        ∃ c', saveCoreLits s learned lits (i + 1) nf' (core.push lits[i]!) = some c' ∧
          c'.toList = core.toList ++ lits.toList.drop i := by
      intro nf'
      rcases ih (i + 1) nf' (core.push lits[i]!) (by omega) with e | ⟨c', e1, e2⟩
      · exact Or.inl e
      · exact Or.inr ⟨c', e1, by rw [e2, drop_cons_get hi, Array.toList_push]; simp⟩
    rw [saveCoreLits, ite_eq_left hi]
    dsimp only
    split
    · exact Or.inl rfl
    · split
      · exact key nf
      · split
        · exact Or.inl rfl
        · exact key (nf + 1)

theorem saveCoreClause_spec (s : Solver) (core : Array Lit) (learned : Bool) (lits : Array UInt32) :
    saveCoreClause s core learned lits = core ∨
      (saveCoreClause s core learned lits).toList = core.toList ++ lits.toList ++ [INVALID_LIT] := by
  unfold saveCoreClause
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · rename_i c' he
      right
      rcases saveCoreLits_spec s learned lits _ 0 0 core rfl with e | ⟨c'', e1, e2⟩
      · rw [e] at he; exact absurd he (by simp)
      · rw [e1] at he
        cases he
        rw [Array.toList_push, e2, List.drop_zero]

theorem traverse_coreL (s : Solver) (r : Kitten)
    (hcl : ∀ j, j < r.core.size →
      Implied Φ (r.exportClause r.core[j]!.toNat 0 (r.ksize r.core[j]!.toNat).toNat #[]).toList ∧
      (∀ x ∈ (r.exportClause r.core[j]!.toNat 0 (r.ksize r.core[j]!.toNat).toNat #[]).toList,
        P (x.toNat / 2)) ∧
      INVALID_LIT ∉ (r.exportClause r.core[j]!.toNat 0 (r.ksize r.core[j]!.toNat).toNat #[]).toList) :
    ∀ (m j : Nat) (st : Array Lit), r.core.size - j = m → CoreL Φ P st →
      CoreL Φ P (r.traverseClausesLoop (saveCoreClause s) j st) := by
  intro m
  induction m with
  | zero =>
    intro j st hm hst
    rw [traverseClausesLoop, ite_eq_right (by omega)]
    exact hst
  | succ m ih =>
    intro j st hm hst
    have hj : j < r.core.size := by omega
    rw [traverseClausesLoop, ite_eq_left hj]
    dsimp only
    refine ih (j + 1) _ (by omega) ?_
    obtain ⟨h1, h2, h3⟩ := hcl j hj
    rcases saveCoreClause_spec s st (r.isLearned r.core[j]!.toNat)
      (r.exportClause r.core[j]!.toNat 0 (r.ksize r.core[j]!.toNat).toNat #[]) with e | e
    · rw [e]; exact hst
    · exact hst.app h1 h2 h3 e

theorem saveCore_coreL_aux (s : Solver) (k r : Kitten) (C : List UInt32) (st : Array Lit)
    (hk : KSS Φ P k) (hf : k.outOfResources = false) (hr : KS r) (hu : KSemU r) (hq : OrigEq k r)
    (he : r.exports = k.exports) (hcore : r.core = C.toArray) (hcl : ∀ c ∈ C.map (·.toNat), IsClK r c)
    (hst : CoreL Φ P st) : CoreL Φ P (r.traverseClausesLoop (saveCoreClause s) 0 st) := by
  have hi : ∀ β, intOf r β = intOf k β := fun β => by unfold intOf; rw [he]
  have hx : KExpOK P r := fun v hv => by rw [he] at hv ⊢; exact hk.exp v hv
  refine traverse_coreL s r (fun j hj => ?_) _ 0 st rfl hst
  have hc : IsClK r r.core[j]!.toNat := by
    apply hcl
    have hj' : j < C.toArray.size := by rw [← hcore]; exact hj
    rw [hcore, getElem!_pos C.toArray j hj']
    exact List.mem_map.mpr ⟨_, by simp, rfl⟩
  exact eclause_ok hr hx hc (fun β hβ =>
    hu.sound (intOf r β) (by rw [hi β]; exact (hq _).mpr (hk.ok hf β hβ)) _ hc)

/-- The lemmas that `save_core` adds to `sweeper->core[i]` are implied. -/
theorem saveCore_coreL (s : Solver) (sw : Sweeper) (k : SKit) (hs : k.1.status = 20) (i : Nat)
    (h : KSS Φ P k.1) (hc : CoreL Φ P (sw.core i)) : CoreL Φ P ((saveCore s sw k hs i).1.core i) := by
  have hf : k.1.outOfResources = false := k.2.inv.1.status_flag (by rw [hs]; decide)
  have hu0 : KSemU k.1 := k.2.sem hf
  obtain ⟨c1, c2, c3, -⟩ := kittenComputeClausalCore_sem k.1 k.2.inv k.2.sem ⟨hs, k.2.ant⟩
  have hacc := k.2.inv.accCore ⟨hs, k.2.ant⟩
  obtain ⟨A, C, eK, -, -, -, -, hst, -, hmem, -⟩ := KInv.computeClausalCore_spec k.2.inv ⟨hs, k.2.ant⟩
    (fun c hc' => hu0.noCore (by rw [hs]; decide) c
      (by show IsCl k.1.antecedents _ _; rw [k.2.ant]; exact hc')) hacc
  have d1 : KInv (k.1.computeClausalCore hacc).2.2 := c1
  have d2 : KSem (k.1.computeClausalCore hacc).2.2 := c2
  have d3 : OrigEq k.1 (k.1.computeClausalCore hacc).2.2 := c3
  show CoreL Φ P ((sw.setCore i ((k.1.computeClausalCore hacc).2.2.traverseClausesLoop
    (saveCoreClause s) 0 (sw.core i))).core i)
  rw [setCore_core]
  generalize (k.1.computeClausalCore hacc).2.2 = r at eK d1 d2 d3 ⊢
  subst eK
  have hc0 : k.1.core = #[] := h.core (by rw [hs]; decide)
  refine saveCore_coreL_aux s k.1 _ C (sw.core i) h hf d1.1 (d2 hf) d3 rfl
    (by show k.1.core ++ C.toArray = C.toArray; rw [hc0]; simp) (fun c hc' => ?_) hc
  show c ∈ starts k.1.antecedents A 0
  rw [k.2.ant, hst]
  exact hmem c hc'

end Solver
end LeanKissat
