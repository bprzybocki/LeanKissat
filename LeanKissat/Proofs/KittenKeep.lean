import LeanKissat.Proofs.KittenSemMain
import LeanKissat.Proofs.KittenApiInv

/-!
# Kitten proofs: `kitten_solve` keeps the original clauses one by one

`kittenSolve_sem` shows that `kitten_solve` keeps the models of the original clauses. The
definition extraction of `definition.c` needs more: every original clause keeps its identifier
and its literals, so that the identifiers of the clausal core name the exported clauses. Here:

* every step of the search (except moving watches during propagation) only appends words to the
  arena (`AppFr`); moving a watch permutes the literals of a clause (`Keeps.mvA`);
* hence `kitten_solve` keeps every clause of the arena (`Keeps`) with its position among the
  clause starts (`ExtA`), and with the semantic invariant every original clause of the result is
  an original clause of the input (`kittenSolve_origQ`).
-/

namespace LeanKissat
namespace Kitten

/-! ### Appending to the arena -/

/-- The fields of a kitten that the search keeps and that name the original clauses. -/
def AV (k : Kitten) := (k.antecedents, k.exports, k.endOriginalRef, k.assumptions)

/-- `k'` has the fields `AV` of `k`, and its arena is the arena of `k` with words appended. -/
def AppFr (k k' : Kitten) : Prop := AV k' = AV k ∧ ∃ T : Array UInt32, k'.klauses = k.klauses ++ T

theorem AppFr.refl (k : Kitten) : AppFr k k := ⟨rfl, #[], by simp⟩

theorem AppFr.of {k k' : Kitten} (hv : AV k' = AV k) (hk : k'.klauses = k.klauses) : AppFr k k' :=
  ⟨hv, #[], by rw [hk]; simp⟩

theorem AppFr.trans {a b c : Kitten} (h1 : AppFr a b) (h2 : AppFr b c) : AppFr a c := by
  obtain ⟨v1, T1, e1⟩ := h1
  obtain ⟨v2, T2, e2⟩ := h2
  exact ⟨v2.trans v1, T1 ++ T2, by rw [e2, e1, Array.append_assoc]⟩

theorem AppFr.ant {k k' : Kitten} (h : AppFr k k') : k'.antecedents = k.antecedents := by
  have := h.1; simp only [AV, Prod.mk.injEq] at this; exact this.1

theorem AppFr.exports {k k' : Kitten} (h : AppFr k k') : k'.exports = k.exports := by
  have := h.1; simp only [AV, Prod.mk.injEq] at this; exact this.2.1

theorem AppFr.eor {k k' : Kitten} (h : AppFr k k') : k'.endOriginalRef = k.endOriginalRef := by
  have := h.1; simp only [AV, Prod.mk.injEq] at this; exact this.2.2.1

theorem AppFr.assumptions {k k' : Kitten} (h : AppFr k k') : k'.assumptions = k.assumptions := by
  have := h.1; simp only [AV, Prod.mk.injEq] at this; exact this.2.2.2

/-- A record update of fields outside `AV` and the arena. -/
macro "app_upd" : tactic => `(tactic| exact AppFr.of rfl rfl)

theorem watchKlause_app (k : Kitten) (lit ref : UInt32) : AppFr k (k.watchKlause lit ref) := by
  unfold watchKlause watchKlauseOf; app_upd

theorem connectNewKlause_app (k : Kitten) (ref : UInt32) : AppFr k (k.connectNewKlause ref) := by
  unfold connectNewKlause
  dsimp only
  split
  · split
    · app_upd
    · exact AppFr.refl k
  · split
    · app_upd
    · exact (watchKlause_app _ _ _).trans (watchKlause_app _ _ _)

theorem push3_app (A K : Array UInt32) (a b c : UInt32) :
    ((A.push a).push b).push c ++ K = A ++ (#[a] ++ (#[b] ++ (#[c] ++ K))) := by
  simp only [Array.push_eq_append, Array.append_assoc]

theorem newLearnedKlause_app (k : Kitten) : AppFr k k.newLearnedKlause.2 := by
  rw [newLearnedKlause_eq]
  split
  · app_upd
  · refine AppFr.trans ?_ ((connectNewKlause_app (lState k) _).trans (AppFr.of rfl rfl))
    refine ⟨rfl, ?_⟩
    unfold lState lArena app3
    dsimp only
    split <;> split <;> exact ⟨_, by rw [push3_app]; try rw [Array.append_assoc]⟩

theorem pushOtherReasons_app (k : Kitten) (c : Nat) (lit : UInt32) (i n : Nat) :
    AppFr k (k.pushOtherReasons c lit i n) := by
  obtain ⟨R, e, -⟩ := pushOtherReasons_eq k c lit i n
  rw [e]; app_upd

theorem rootAntecedents_app (k : Kitten) (lit reason : UInt32) :
    AppFr k (k.rootAntecedents lit reason) := by
  unfold rootAntecedents
  split
  · have h1 : AppFr k { k with resolved := k.resolved.push reason } := AppFr.of rfl rfl
    exact h1.trans (pushOtherReasons_app _ _ _ _ _)
  · exact AppFr.refl k

theorem rootReason_app (k : Kitten) (lit reason : UInt32) : AppFr k (k.rootReason lit reason).2 := by
  rw [rootReason_snd]
  split
  · have h1 := rootAntecedents_app k lit reason
    generalize k.rootAntecedents lit reason = k1 at h1
    have h2 : AppFr k1 { k1 with klause := k1.klause.push lit } := AppFr.of rfl rfl
    have h3 := newLearnedKlause_app { k1 with klause := k1.klause.push lit }
    generalize ({ k1 with klause := k1.klause.push lit } : Kitten).newLearnedKlause.2 = k2 at h3
    have h4 : AppFr k2 { k2 with resolved := #[], klause := #[] } := AppFr.of rfl rfl
    exact h1.trans (h2.trans (h3.trans h4))
  · exact AppFr.refl k

theorem assign_app (k : Kitten) (lit reason : UInt32) : AppFr k (k.assign lit reason) := by
  rw [assign_eq]
  have h1 : AppFr k (assign0 k lit) := AppFr.of rfl rfl
  have h2 : AppFr k (if k.level == 0 then (assign0 k lit).rootReason lit reason
      else (reason, assign0 k lit)).2 := by
    split
    · exact h1.trans (rootReason_app _ _ _)
    · exact h1
  generalize (if k.level == 0 then (assign0 k lit).rootReason lit reason
      else (reason, assign0 k lit)) = rr at h2
  exact h2.trans (AppFr.of rfl rfl)

/-! ### Conflict analysis, backtracking and decisions -/

theorem anaLits_app (c : Nat) (level : UInt32) (n : Nat) :
    ∀ (k : Kitten) (i : Nat) (op jump size : UInt32), AppFr k (k.anaLits c level i n op jump size).1 := by
  intro k i
  induction h : n - i generalizing k i with
  | zero =>
    intro op jump size
    rw [anaLits, ite_eq_right (by omega)]
    exact AppFr.refl k
  | succ m ih =>
    intro op jump size
    rw [anaLits, ite_eq_left (by omega)]
    dsimp only
    split
    · exact ih k (i + 1) (by omega) _ _ _
    · split
      · split
        · split
          · exact (AppFr.of rfl rfl).trans (ih _ (i + 1) (by omega) _ _ _)
          · exact (AppFr.of rfl rfl).trans (ih _ (i + 1) (by omega) _ _ _)
        · exact (AppFr.of rfl rfl).trans (ih _ (i + 1) (by omega) _ _ _)
      · exact (AppFr.of rfl rfl).trans (ih _ (i + 1) (by omega) _ _ _)

theorem anaLoop_app (level : UInt32) :
    ∀ (p : Nat) (k : Kitten) (reason : UInt32) (op jump size : UInt32),
      AppFr k (k.anaLoop level reason p op jump size).1 := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro k reason op jump size
    rw [anaLoop]
    dsimp only
    have h1 : AppFr k { k with resolved := k.resolved.push reason } := AppFr.of rfl rfl
    have h2 := anaLits_app reason.toNat level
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

theorem enqueue_app (k : Kitten) (idx : UInt32) : AppFr k (k.enqueue idx) := by
  unfold enqueue
  dsimp only
  split <;> app_upd

theorem dequeue_app (k : Kitten) (idx : UInt32) : AppFr k (k.dequeue idx) := by
  unfold dequeue
  dsimp only
  split <;> split <;> app_upd

theorem bumpLoop_app (an : Array UInt32) :
    ∀ (k : Kitten) (i : Nat), AppFr k (k.bumpLoop an i) := by
  intro k i
  induction h : an.size - i generalizing k i with
  | zero =>
    rw [bumpLoop, ite_eq_right (by omega)]
    exact AppFr.refl k
  | succ m ih =>
    rw [bumpLoop, ite_eq_left (by omega)]
    dsimp only
    have h1 : AppFr k { k with marks := k.marks.set! an[i]!.toNat false } := AppFr.of rfl rfl
    refine h1.trans (AppFr.trans ?_ (ih _ (i + 1) (by omega)))
    unfold moveToFront
    split
    · exact AppFr.refl _
    · exact (dequeue_app _ _).trans (enqueue_app _ _)

theorem unassign_app (k : Kitten) (lit : UInt32) : AppFr k (k.unassign lit) := by
  unfold unassign updateSearch
  dsimp only
  split <;> app_upd

theorem backtrackLoop_app (jump : UInt32) : ∀ (k : Kitten), AppFr k (k.backtrackLoop jump) := by
  intro k
  induction h : k.trail.size generalizing k with
  | zero =>
    rw [backtrackLoop, dite_eq_right (by omega)]
    exact AppFr.refl k
  | succ m ih =>
    rw [backtrackLoop, dite_eq_left (by omega)]
    dsimp only
    split
    · exact AppFr.refl k
    · have h1 : AppFr k { k with trail := k.trail.pop } := AppFr.of rfl rfl
      refine h1.trans ((unassign_app _ _).trans (ih _ ?_))
      rw [unassign_trail]; simp only [Array.size_pop]; omega

theorem backtrack_app (k : Kitten) (jump : UInt32) : AppFr k (k.backtrack jump) := by
  unfold backtrack
  exact (backtrackLoop_app jump k).trans (AppFr.of rfl rfl)

theorem bump_app (k : Kitten) : AppFr k k.bump := bumpLoop_app _ _ _

theorem analyze_app (k : Kitten) (conflict : UInt32) : AppFr k (k.analyze conflict) := by
  have h1 : AppFr k { k with klause := k.klause.push INVALID } := AppFr.of rfl rfl
  have h2 := anaLoop_app k.level k.trail.size { k with klause := k.klause.push INVALID } conflict 0 0 1
  generalize hr : ({ k with klause := k.klause.push INVALID } : Kitten).anaLoop k.level conflict
    k.trail.size 0 0 1 = r at h2
  obtain ⟨k2, uip, jmp⟩ := r
  rw [analyze_split k conflict hr]
  dsimp only at h2
  have h3 : AppFr k2 { k2 with klause := k2.klause.set! 0 (uip ^^^ 1) } := AppFr.of rfl rfl
  have h4 := bump_app { k2 with klause := k2.klause.set! 0 (uip ^^^ 1) }
  generalize ({ k2 with klause := k2.klause.set! 0 (uip ^^^ 1) } : Kitten).bump = k4 at h4 ⊢
  have h5 : AppFr k4 { k4 with analyzed := #[] } := AppFr.of rfl rfl
  have h6 := newLearnedKlause_app { k4 with analyzed := #[] }
  generalize ({ k4 with analyzed := #[] } : Kitten).newLearnedKlause = r2 at h6 ⊢
  obtain ⟨ref, k6⟩ := r2
  dsimp only at h6 ⊢
  have h7 : AppFr k6 { k6 with resolved := #[], klause := #[] } := AppFr.of rfl rfl
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans
    ((backtrack_app _ _).trans (assign_app _ _ _))))))))

theorem incMarkLoop_app (c n : Nat) : ∀ (k : Kitten) (i : Nat), AppFr k (incMark.incMarkLoop k c i n) := by
  intro k i
  induction h : n - i generalizing k i with
  | zero =>
    rw [incMark.incMarkLoop, ite_eq_right (by omega)]
    exact AppFr.refl k
  | succ m ih =>
    rw [incMark.incMarkLoop, ite_eq_left (by omega)]
    dsimp only
    split
    · exact ih k (i + 1) (by omega)
    · exact (AppFr.of rfl rfl).trans (ih _ (i + 1) (by omega))

theorem incMark_app (k : Kitten) (ref : UInt32) : AppFr k (k.incMark ref) := by
  unfold incMark
  exact (AppFr.of rfl rfl).trans (incMarkLoop_app _ _ _ _)

theorem unmarkAnalyzed_app : ∀ (k : Kitten) (i : Nat), AppFr k (k.unmarkAnalyzed i) := by
  intro k i
  induction h : k.analyzed.size - i generalizing k i with
  | zero =>
    rw [unmarkAnalyzed, ite_eq_right (by omega)]
    exact AppFr.refl k
  | succ m ih =>
    rw [unmarkAnalyzed, ite_eq_left (by omega)]
    exact (AppFr.of rfl rfl).trans (ih _ (i + 1) (by simp only; omega))

theorem analyzeInconsistent_app (k : Kitten) (ref : UInt32)
    (h : Acc (WhileR incCont incBody) (k.incMark ref, 0)) : AppFr k (k.analyzeInconsistent ref h) := by
  unfold analyzeInconsistent
  split
  · app_upd
  · have hw := (kwhile_inv incCont incBody (fun s => AppFr k s.1)
      (fun s _ hs => hs.trans (incMark_app _ _)) _ h (incMark_app k ref)).1
    generalize kwhile incCont incBody (k.incMark ref, 0) h = r at hw
    obtain ⟨k1, n⟩ := r
    dsimp only at hw ⊢
    have h2 := newLearnedKlause_app k1
    generalize k1.newLearnedKlause = r2 at h2
    obtain ⟨ref2, k2⟩ := r2
    dsimp only at h2 ⊢
    have h3 : AppFr k2 { k2 with inconsistent := ref2 } := AppFr.of rfl rfl
    exact hw.trans (h2.trans (h3.trans ((unmarkAnalyzed_app _ _).trans (AppFr.of rfl rfl))))

/-! ### Appending keeps the clauses -/

section Append
variable {ant : Bool} {A : Array UInt32}

theorem nextK_append (T : Array UInt32) {c : Nat} (h : c + 2 < A.size) :
    nextK ant (A ++ T) c = nextK ant A c := by
  unfold nextK
  rw [gappend_lt _ _ (by omega), gappend_lt _ _ (by omega), gappend_lt _ _ (by omega)]

theorem starts_append' (T : Array UInt32) {c : Nat} {L : List Nat} (h : Parse ant A c L) :
    starts ant (A ++ T) c = L ++ starts ant (A ++ T) A.size := by
  induction h with
  | nil => simp
  | cons hc hp ih =>
    rename_i c' L'
    have hle := hp.le
    have h2 : c' + 2 < A.size := by have := nextK_ge ant A c'; omega
    rw [starts, ite_eq_left (by simp only [Array.size_append]; omega), nextK_append T h2, ih]
    rfl

theorem starts_ge (ant : Bool) (A : Array UInt32) : ∀ n c, A.size - c = n → ∀ d ∈ starts ant A c, c ≤ d := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c hn d hd
    rw [starts] at hd
    split at hd
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact Nat.le_refl _
      · have := nextK_gt ant A c
        have := ih (A.size - nextK ant A c) (by omega) _ rfl d hd
        omega
    · simp at hd

theorem isCl_append' (T : Array UInt32) (hp : Parse ant A 0 (starts ant A 0)) {c : Nat}
    (hc : IsCl ant (A ++ T) c) : IsCl ant A c ∨ A.size ≤ c := by
  unfold IsCl at hc ⊢
  rw [starts_append' T hp] at hc
  rcases List.mem_append.mp hc with h | h
  · exact Or.inl h
  · exact Or.inr (starts_ge ant (A ++ T) _ _ rfl c h)

theorem Keeps.append (T : Array UInt32) (hp : Parse ant A 0 (starts ant A 0)) : Keeps ant A (A ++ T) := by
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun c hc x => ?_,
    fun c hc ha hl j hj => ?_⟩
  · unfold IsCl at hc ⊢
    rw [starts_append' T hp]
    exact List.mem_append_left _ hc
  · exact gappend_lt _ _ (IsCl.bounds hp hc).1
  · have := IsCl.bounds hp hc
    unfold csize; rw [gappend_lt _ _ (by unfold csize at this; omega)]
  · have := IsCl.bounds hp hc
    have := nextK_ge ant A c
    unfold LBit; rw [gappend_lt _ _ (by omega)]
  · have hb := IsCl.bounds hp hc
    have hcs : csize (A ++ T) c = csize A c := by
      have := nextK_ge ant A c
      unfold csize; rw [gappend_lt _ _ (by omega)]
    unfold InCl clit
    rw [hcs]
    constructor
    · rintro ⟨i, hi, e⟩; exact ⟨i, hi, by rw [← e, gappend_lt _ _ (by omega)]⟩
    · rintro ⟨i, hi, e⟩; exact ⟨i, hi, by rw [← e, gappend_lt _ _ (by omega)]⟩
  · have hb := IsCl.bounds hp hc
    have hn : nextK ant A c = c + 3 + csize A c + A[c]!.toNat := by
      unfold nextK csize LBit at *; rw [ha] at *; simp only [Bool.true_and] at *; rw [hl]; simp
    have hcs : csize (A ++ T) c = csize A c := by
      unfold csize; rw [gappend_lt _ _ (by omega)]
    unfold antRef
    rw [hcs, gappend_lt _ _ (by omega)]

/-- Every clause of `A'` that starts before the end of `A` is a clause of `A`. -/
def ExtA (ant : Bool) (A A' : Array UInt32) : Prop := ∀ c, IsCl ant A' c → c < A.size → IsCl ant A c

theorem ExtA.append (T : Array UInt32) (hp : Parse ant A 0 (starts ant A 0)) : ExtA ant A (A ++ T) :=
  fun _ hc hlt => (isCl_append' T hp hc).resolve_right (by omega)

end Append

/-- `k'` keeps the clauses of `k` (`Keeps`), with the fields `AV`, and its clauses before the end
  of the arena of `k` are clauses of `k`. -/
structure KFr (k k' : Kitten) : Prop where
  av : AV k' = AV k
  keeps : Keeps k.antecedents k.klauses k'.klauses
  ext : ExtA k.antecedents k.klauses k'.klauses
  size : k.klauses.size ≤ k'.klauses.size

theorem KFr.refl (k : Kitten) : KFr k k := ⟨rfl, Keeps.refl _ _, fun _ h _ => h, Nat.le_refl _⟩

theorem KFr.ant {k k' : Kitten} (h : KFr k k') : k'.antecedents = k.antecedents := by
  have := h.av; simp only [AV, Prod.mk.injEq] at this; exact this.1

theorem KFr.trans {a b c : Kitten} (h1 : KFr a b) (h2 : KFr b c) : KFr a c := by
  have hab := h1.ant
  have k2 := h2.keeps; rw [hab] at k2
  have e2 := h2.ext; rw [hab] at e2
  exact ⟨h2.av.trans h1.av, h1.keeps.trans k2, fun d hd hlt => h1.ext d (e2 d hd (by
    have := h1.size; omega)) hlt, Nat.le_trans h1.size h2.size⟩

theorem KFr.of_app {k k' : Kitten} (hp : Parse k.antecedents k.klauses 0 (starts k.antecedents k.klauses 0))
    (h : AppFr k k') : KFr k k' := by
  obtain ⟨hv, T, e⟩ := h
  refine ⟨hv, ?_, ?_, ?_⟩ <;> rw [e]
  · exact Keeps.append T hp
  · exact ExtA.append T hp
  · simp

/-! ### Propagation -/

theorem move_kfr {k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat} (h : PS k nl ws p q)
    (hp : p < ws.size) {r : Nat} {repl : UInt32} {v : Int8}
    (hf : k.findReplacement ws[p].ref.toNat 2 (k.ksize ws[p].ref.toNat).toNat INVALID (-1) =
      (r, repl, v)) (hv : v ≥ 0) :
    KFr k ((k.moveWatch ws[p].ref.toNat (otherLit k nl ws[p]) repl nl r).watchKlause repl ws[p].ref) := by
  have hw := h.watch hp
  have hspec := findReplacement_spec k ws[p].ref.toNat 2 (k.ksize ws[p].ref.toNat).toNat
    INVALID (-1) (by decide)
  rw [hf] at hspec
  obtain ⟨_, hr2, hrs, hrep, _⟩ : 0 ≤ v ∧ 2 ≤ r ∧ r < (k.ksize ws[p].ref.toNat).toNat ∧
      repl = k.klit ws[p].ref.toNat r ∧ v = k.values[repl.toNat]! := by
    rcases hspec with h1 | ⟨h1, _⟩
    · exact h1
    · exact absurd h1 (Int8.not_lt.mpr hv)
  rw [moveWatch_watchKlause_eq]
  have hpa := h.ks.arena.parse
  have hrs' : r < csize k.klauses ws[p].ref.toNat := hrs
  obtain ⟨hst, _⟩ := mvA_starts (other := otherLit k nl ws[p]) (replacement := repl) (notLit := nl)
    hpa hw.cl hr2 hrs'
  refine ⟨rfl, Keeps.mvA hpa hw.cl hr2 hrs' (by rw [hrep]; rfl) (otherLit_spec hw), ?_, ?_⟩
  · intro c hc _
    unfold IsCl at hc ⊢
    have : starts k.antecedents (mvA k.klauses ws[p].ref.toNat (otherLit k nl ws[p]) repl nl r) 0 =
      starts k.antecedents k.klauses 0 := hst
    rw [← this]; exact hc
  · show k.klauses.size ≤ (mvA k.klauses ws[p].ref.toNat (otherLit k nl ws[p]) repl nl r).size
    unfold mvA; simp

theorem propLoop_kfr (k : Kitten) (nl : UInt32) (ws : Array Katch) (p q : Nat) (ticks : UInt64)
    (h : PS k nl ws p q) : KFr k (k.propLoop nl ws p q ticks).k := by
  have := propLoop_induct nl (fun k' ws' p' q' => PS k' nl ws' p' q' ∧ KFr k k')
    (fun _ _ _ _ h => h.1.ps)
    (fun _ _ _ _ hp h => ⟨h.1.keep hp, h.2⟩)
    (fun _ _ _ _ hp h _ hv =>
      ⟨(h.1.bin hp hv).1, h.2.trans (KFr.of_app h.1.ks.arena.parse (assign_app _ _ _))⟩)
    (fun _ _ _ _ hp h _ _ => ⟨h.1.blitOther hp, h.2⟩)
    (fun _ _ _ _ hp h hb _ _ _ _ hf hv =>
      ⟨(h.1.move hp hb hf hv).1, h.2.trans (move_kfr h.1 hp hf hv)⟩)
    (fun _ _ _ _ hp h _ hv _ =>
      ⟨(h.1.unit hp hv).1, h.2.trans (KFr.of_app h.1.ks.arena.parse (assign_app _ _ _))⟩)
    k ws p q ticks ⟨h, KFr.refl k⟩
  rcases this with ⟨_, ⟨_, h2⟩, _⟩ | ⟨_, _, _, _, ⟨_, h2⟩, _⟩
  · exact h2
  · exact h2

theorem propagateLiteral_kfr {k : Kitten} (h : KS k) (hs : k.status = 0) {lit : UInt32}
    (hl : lit.toNat < k.lits) : KFr k (k.propagateLiteral lit).2 := by
  have hnl : (lit ^^^ 1).toNat < k.size := by
    rw [toNat_xor_one]; have := h.lits_le; exact xor_one_lt h.size_even (by omega)
  have hnw : (lit ^^^ 1).toNat < k.watches.size := by rw [h.watches_size]; exact hnl
  unfold Kitten.propagateLiteral
  dsimp only
  generalize hws : k.watches[(lit ^^^ 1).toNat]! = ws
  generalize hk0 : ({ k with watches := k.watches.set! (lit ^^^ 1).toNat #[] } : Kitten) = k0
  have hps : PS k0 (lit ^^^ 1) ws 0 0 := by rw [← hk0, ← hws]; exact PS.init h hs hnw
  have hf0 : KFr k k0 := by
    rw [← hk0]; exact KFr.of_app h.arena.parse (AppFr.of rfl rfl)
  generalize UInt64.ofNat ((8 * ws.size) >>> 7) + 1 = ticks
  have h1 := propLoop_kfr k0 (lit ^^^ 1) ws 0 0 ticks hps
  generalize k0.propLoop (lit ^^^ 1) ws 0 0 ticks = r at h1
  refine hf0.trans (h1.trans ?_)
  exact ⟨rfl, Keeps.refl _ _, fun _ h _ => h, Nat.le_refl _⟩

theorem propagate_kfr {k : Kitten} (h : KS k) (hs : k.status = 0)
    (hp : Acc (WhileR propCont propBody) (k, INVALID, 0)) : KFr k (k.propagate hp).2 := by
  have := kwhile_inv propCont propBody (fun s => KS s.1 ∧ s.1.status = 0 ∧ KFr k s.1)
    (fun s hc hi => by
      obtain ⟨h1, h2, _⟩ := KS.prop_step hc hi.1 hi.2.1
      refine ⟨h1, h2.status.trans hi.2.1, hi.2.2.trans ?_⟩
      obtain ⟨k', conflict, n⟩ := s
      simp only [propCont, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      dsimp only at hi ⊢
      have hl := hi.1.trail_lt k'.propagated.toNat hc.2
      unfold propBody
      dsimp only
      have h3 := propagateLiteral_kfr hi.1 hi.2.1 hl
      generalize k'.propagateLiteral k'.trail[k'.propagated.toNat]! = r at h3
      obtain ⟨c, k''⟩ := r
      exact h3.trans ⟨rfl, Keeps.refl _ _, fun _ h _ => h, Nat.le_refl _⟩)
    (k, INVALID, 0) hp ⟨h, hs, KFr.refl k⟩
  unfold Kitten.propagate
  generalize kwhile propCont propBody (k, INVALID, 0) hp = s at this
  obtain ⟨k', c, n⟩ := s
  exact this.1.2.2.trans ⟨rfl, Keeps.refl _ _, fun _ h _ => h, Nat.le_refl _⟩

/-! ### The search -/

theorem unitsLoop_app (k : Kitten) (next : Nat) : AppFr k (k.unitsLoop next).1 := by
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
    exact AppFr.refl k
  | case3 k next hn _ _ _ hv hneg ih =>
    rw [Kitten.unitsLoop, dite_eq_left hn]
    dsimp only
    rw [ite_eq_right hv, ite_eq_right hneg]
    exact (assign_app _ _ _).trans ih
  | case4 k next hn =>
    rw [Kitten.unitsLoop, dite_eq_right hn]
    exact AppFr.refl k

theorem propagateUnits_kfr (k : Kitten) (h : KS k) (hs : k.status = 0) :
    KFr k (k.propagateUnits h hs).2 := by
  unfold propagateUnits
  split
  · exact KFr.refl k
  split
  · exact KFr.refl k
  dsimp only
  have hr := KS.unitsLoop k 0 h hs
  have hu := unitsLoop_app k 0
  split
  · exact KFr.of_app h.arena.parse (hu.trans (analyzeInconsistent_app _ _ _))
  · have hu' := KFr.of_app h.arena.parse hu
    have hs1 : (k.unitsLoop 0).1.status = 0 := hr.2.1.status.trans hs
    have hP := KS.propagate hr.1 hs1 (KS.accProp hr.1 hs1)
    have hk := propagate_kfr hr.1 hs1 (KS.accProp hr.1 hs1)
    split
    · exact hu'.trans hk
    · exact hu'.trans (hk.trans (KFr.of_app hP.1.arena.parse (analyzeInconsistent_app _ _ _)))

theorem decideSel_app (k2 : Kitten) (a : UInt32) (hq : QOK k2)
    (hc : k2.unassigned.toNat = countU k2.values (k2.lits / 2)) (hu : k2.unassigned ≠ 0)
    (hv : k2.lits / 2 ≤ 2 ^ 31) : AppFr k2 (decideSel k2 a hq hc hu hv).1 := by
  unfold decideSel
  split
  · app_upd
  · exact AppFr.refl k2

theorem decideRest_app (k2 : Kitten) (a : UInt32) (hq : QOK k2)
    (hc : k2.unassigned.toNat = countU k2.values (k2.lits / 2)) (hv : k2.lits / 2 ≤ 2 ^ 31) :
    AppFr k2 (decideRest k2 a hq hc hv).2 := by
  unfold decideRest
  split
  · exact AppFr.refl k2
  split
  · exact AppFr.refl k2
  split
  · exact AppFr.refl k2
  rename_i hu _ _
  have h1 := decideSel_app k2 a hq hc (by simpa using hu) hv
  generalize decideSel k2 a hq hc (by simpa using hu) hv = r at h1
  exact h1.trans ((AppFr.of rfl rfl).trans (assign_app _ _ _))

theorem decide_tail_app (k1 : Kitten) (ha1 : k1.assumptions.size < 2 ^ 31) (hA : k1.assumptions = #[])
    (hq : QOK (k1.decideAssumptions ha1).1)
    (hc : (k1.decideAssumptions ha1).1.unassigned.toNat =
      countU (k1.decideAssumptions ha1).1.values ((k1.decideAssumptions ha1).1.lits / 2))
    (hv : (k1.decideAssumptions ha1).1.lits / 2 ≤ 2 ^ 31) :
    AppFr k1 (if (k1.decideAssumptions ha1).2.1 = true then (20, (k1.decideAssumptions ha1).1.analyzeFailing)
      else (k1.decideAssumptions ha1).1.decideRest (k1.decideAssumptions ha1).2.2 hq hc hv).2 := by
  obtain ⟨L, e, -, -, h3, -⟩ := decideAssumptions_spec k1 ha1
  have hf : (k1.decideAssumptions ha1).2.1 = false := by
    cases h : (k1.decideAssumptions ha1).2.1
    · rfl
    · have := (h3 h).1; rw [hA] at this; simp at this
  rw [ite_eq_right_iff.mpr (fun h => absurd (h.symm.trans hf) (by decide))]
  have h0 : AppFr k1 (k1.decideAssumptions ha1).1 := by rw [e]; exact AppFr.of rfl rfl
  exact h0.trans (decideRest_app _ _ hq hc hv)

theorem decide_app (k : Kitten) (hq : QOK k) (hc : k.unassigned.toNat = countU k.values (k.lits / 2))
    (ha : k.assumptions.size < 2 ^ 31) (hv : k.lits / 2 ≤ 2 ^ 31) (hA : k.assumptions = #[]) :
    AppFr k (k.decide hq hc ha hv).2 := by
  unfold decide
  dsimp only
  split
  · exact (AppFr.of rfl rfl : AppFr k k.flushTrail).trans (decide_tail_app k.flushTrail _ hA _ _ _)
  · exact decide_tail_app _ _ hA _ _ _

theorem solveStep_kfr (s : Int × Kitten) (hc : solveCont s = true) (h : SInv s)
    (hA : s.2.assumptions = #[]) : KFr s.2 (solveStep s hc h).2 := by
  have h0 := solveCont_true hc
  have hI := h.2.2.2.2 h0.1
  have hP := KS.propagate h.1 hI.1 (KS.accProp h.1 hI.1)
  have hk := propagate_kfr h.1 hI.1 (KS.accProp h.1 hI.1)
  have hA' : (s.2.propagate (KS.accProp h.1 hI.1)).2.assumptions = #[] := by
    have := hk.av; simp only [AV, Prod.mk.injEq] at this; rw [this.2.2.2]; exact hA
  have hpp := hP.1.arena.parse
  unfold solveStep
  dsimp only
  split
  · split
    · exact hk.trans (KFr.of_app hpp (analyze_app _ _))
    · exact hk.trans (KFr.of_app hpp (analyzeInconsistent_app _ _ _))
  · exact hk.trans (KFr.of_app hpp (decide_app _ _ _ _ _ hA'))

theorem cbTrail_app : ∀ (k : Kitten) (i : Nat), AppFr k (k.cbTrail i) := by
  intro k i
  induction h : k.trail.size - i generalizing k i with
  | zero =>
    rw [cbTrail, ite_eq_right (by omega)]
    exact AppFr.refl k
  | succ m ih =>
    rw [cbTrail, ite_eq_left (by omega)]
    exact (unassign_app _ _).trans (ih _ (i + 1) (by rw [unassign_trail]; omega))

theorem cbUnits_app : ∀ (k : Kitten) (i : Nat), AppFr k (k.cbUnits i) := by
  intro k i
  induction h : k.units.size - i generalizing k i with
  | zero =>
    rw [cbUnits, ite_eq_right (by omega)]
    exact AppFr.refl k
  | succ m ih =>
    have hu : ∀ (k : Kitten) (lit : UInt32), (k.unassign lit).units = k.units := by
      intro k lit; unfold unassign updateSearch; dsimp only; split <;> rfl
    rw [cbUnits, ite_eq_left (by omega)]
    dsimp only
    split
    · exact ih _ (i + 1) (by omega)
    · exact (unassign_app _ _).trans (ih _ (i + 1) (by rw [hu]; omega))

theorem cb_app (k : Kitten) : AppFr k k.completelyBacktrackToRootLevel := by
  unfold completelyBacktrackToRootLevel
  dsimp only
  have h1 := cbTrail_app k 0
  generalize k.cbTrail 0 = k1 at h1
  have h2 : AppFr k1 { k1 with trail := #[] } := AppFr.of rfl rfl
  have h3 := cbUnits_app { k1 with trail := #[] } 0
  generalize ({ k1 with trail := #[] } : Kitten).cbUnits 0 = k3 at h3
  exact h1.trans (h2.trans (h3.trans (AppFr.of rfl rfl)))

/-- `kitten_solve` (kitten.c) in status 0 without assumptions keeps the clauses of the arena
  (`KFr`). -/
theorem kittenSolve_kfr (k : Kitten) (h : KInv k) (hs : k.status = 0) (hA : k.assumptions = #[]) :
    KFr k (k.kittenSolve h).2 := by
  have h1 := incSolved_spec (solveStart_spec k h)
  have hk1 : KFr k k.solveStart.incSolved := by
    unfold solveStart incSolved
    rw [ite_eq_right (by simp [hs])]
    exact KFr.of_app h.1.arena.parse ((cb_app k).trans (AppFr.of rfl rfl))
  have hA1 : k.solveStart.incSolved.assumptions = #[] := by
    have := hk1.av; simp only [AV, Prod.mk.injEq] at this; rw [this.2.2.2]; exact hA
  have hr := solveSearch_spec _ h1.1.ks h1.2.1 h1.2.2
    (fun hf => h1.1.kt (by rw [← h1.1.flag]; exact hf)) h1.1.level
  have hk2 : KFr k (k.solveStart.incSolved.solveSearch h1.1.ks h1.2.1).2 := by
    unfold solveSearch
    split
    · exact hk1
    · exact hk1.trans (propagateUnits_kfr _ _ _)
  have hloop := (kwhileI_inv solveCont SInv solveStep solveStep_inv (fun s => KFr k s.2)
    (fun s hc hp hi => hi.trans (solveStep_kfr s hc hp (by
      have := hi.av; simp only [AV, Prod.mk.injEq] at this; rw [this.2.2.2]; exact hA)))
    _ hr (solveAcc _) hk2).1
  unfold kittenSolve
  dsimp only
  generalize kwhileI solveCont SInv solveStep solveStep_inv _ hr (solveAcc _) = r at hloop
  have hAr : r.2.assumptions = #[] := by
    have := hloop.av; simp only [AV, Prod.mk.injEq] at this; rw [this.2.2.2]; exact hA
  unfold solveEnd
  dsimp only
  rw [ite_eq_right (by simp [hAr])]
  exact hloop.trans ⟨rfl, Keeps.refl _ _, fun _ h _ => h, Nat.le_refl _⟩

end Kitten
end LeanKissat
