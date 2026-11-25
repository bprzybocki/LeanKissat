import LeanKissat.Proofs.Vec
import LeanKissat.Core.Heap
import LeanKissat.Proofs.Justify

/-!
# The score heap (`heap.c`, `inlineheap.h`)

`WF h`: every stack entry is a variable whose position is its index, and every variable with a
non-`DISCONTAIN` position sits at that position. `contains` is then membership in the stack.
The bubbling loops move one element along a path; `Hole` is their loop invariant (the moving
element is "outside" the stack at the hole position).
-/

namespace LeanKissat
namespace Heap

theorem toUInt32_toNat (n : Nat) (h : n < 2 ^ 32) : n.toUInt32.toNat = n := by
  simp [Nat.toUInt32]; omega

theorem discontained_small (n : Nat) (h : n < 2 ^ 31) : DISCONTAINED n.toUInt32 = false := by
  unfold DISCONTAINED
  have : n.toUInt32.toNat = n := toUInt32_toNat n (by omega)
  simp only [decide_eq_false_iff_not, ge_iff_le, UInt32.le_iff_toNat_le, this]
  simp; omega

/-- Positions and stack agree. -/
structure WFc (stack pos : U32Vec) (vars : Nat) : Prop where
  posSize : vars ≤ pos.size
  small : stack.size < 2 ^ 31
  stk : ∀ i, i < stack.size → (stack.get! i).toNat < vars ∧ (pos.get! (stack.get! i).toNat).toNat = i
  pos : ∀ v, v < vars → DISCONTAINED (pos.get! v) = false →
    (pos.get! v).toNat < stack.size ∧ (stack.get! (pos.get! v).toNat).toNat = v

def WF (h : Heap) : Prop := WFc h.stack h.pos h.vars

/-- The invariant of the bubbling loops: `x` belongs at the hole `hp`. -/
structure Hole (stack pos : U32Vec) (vars : Nat) (x : UInt32) (hp : Nat) : Prop where
  hpLt : hp < stack.size
  xLt : x.toNat < vars
  posSize : vars ≤ pos.size
  small : stack.size < 2 ^ 31
  stk : ∀ i, i < stack.size → i ≠ hp →
    (stack.get! i).toNat < vars ∧ stack.get! i ≠ x ∧ (pos.get! (stack.get! i).toNat).toNat = i
  pos : ∀ v, v < vars → v ≠ x.toNat → DISCONTAINED (pos.get! v) = false →
    (pos.get! v).toNat < stack.size ∧ (pos.get! v).toNat ≠ hp ∧ (stack.get! (pos.get! v).toNat).toNat = v

/-- Moving the element at `q ≠ hp` into the hole; the hole moves to `q`. -/
theorem Hole.move {stack pos : U32Vec} {vars : Nat} {x : UInt32} {hp : Nat} (H : Hole stack pos vars x hp)
    {q : Nat} (hq : q < stack.size) (hne : q ≠ hp) :
    Hole (stack.set! hp (stack.get! q)) (pos.set! (stack.get! q).toNat hp.toUInt32) vars x q ∧
    ∀ v, v ≠ x.toNat → DISCONTAINED ((pos.set! (stack.get! q).toNat hp.toUInt32).get! v) =
      DISCONTAINED (pos.get! v) := by
  obtain ⟨y1, y2, y3⟩ := H.stk q hq hne
  generalize hy : stack.get! q = y at y1 y2 y3
  have hpN : hp.toUInt32.toNat = hp := toUInt32_toNat hp (by have := H.small; have := H.hpLt; omega)
  have hyp : y.toNat < pos.size := by have := H.posSize; omega
  have eS : ∀ i, (stack.set! hp y).get! i = if i = hp then y else stack.get! i := by
    intro i; rw [U32Vec.get!_set!]
    by_cases e : i = hp
    · subst e; simp [H.hpLt]
    · simp [Ne.symm e, e]
  have eP : ∀ v, (pos.set! y.toNat hp.toUInt32).get! v = if v = y.toNat then hp.toUInt32 else pos.get! v := by
    intro v; rw [U32Vec.get!_set!]
    by_cases e : v = y.toNat
    · subst e; simp [hyp]
    · simp [Ne.symm e, e]
  refine ⟨⟨by simpa using hq, H.xLt, by simpa using H.posSize, by simpa using H.small, fun i hi hiq => ?_,
    fun v hv hvx hd => ?_⟩, fun v hvx => ?_⟩
  · simp only [U32Vec.size_set!] at hi
    rw [eS]
    by_cases e : i = hp
    · subst e; rw [ite_eq_left rfl, eP, ite_eq_left rfl, hpN]; exact ⟨y1, y2, rfl⟩
    · rw [ite_eq_right e]
      obtain ⟨z1, z2, z3⟩ := H.stk i hi e
      have hzy : (stack.get! i).toNat ≠ y.toNat := by
        intro hz; apply hiq; rw [← z3, hz, y3]
      rw [eP, ite_eq_right hzy]; exact ⟨z1, z2, z3⟩
  · simp only [U32Vec.size_set!]
    rw [eP] at hd ⊢
    by_cases e : v = y.toNat
    · subst e; rw [ite_eq_left rfl, hpN, eS, ite_eq_left rfl]; exact ⟨H.hpLt, Ne.symm hne, rfl⟩
    · rw [ite_eq_right e] at hd ⊢
      obtain ⟨p1, p2, p3⟩ := H.pos v hv hvx hd
      have hpq : (pos.get! v).toNat ≠ q := by intro hz; apply e; rw [← p3, hz, hy]
      rw [eS, ite_eq_right p2]; exact ⟨p1, hpq, p3⟩
  · rw [eP]
    by_cases e : v = y.toNat
    · subst e
      rw [ite_eq_left rfl, discontained_small hp (by have := H.small; have := H.hpLt; omega)]
      have := y3; rw [← hy] at this ⊢
      have hnd : DISCONTAINED (pos.get! (stack.get! q).toNat) = false := by
        rw [show pos.get! (stack.get! q).toNat = (q : Nat).toUInt32 by
          apply UInt32.toNat_inj.mp; rw [this, toUInt32_toNat q (by have := H.small; omega)]]
        exact discontained_small q (by have := H.small; omega)
      rw [hnd]
    · rw [ite_eq_right e]

/-- Placing `x` into the hole. -/
theorem Hole.close {stack pos : U32Vec} {vars : Nat} {x : UInt32} {hp : Nat} (H : Hole stack pos vars x hp) :
    WFc (stack.set! hp x) (pos.set! x.toNat hp.toUInt32) vars ∧
    ∀ v, v ≠ x.toNat → (pos.set! x.toNat hp.toUInt32).get! v = pos.get! v := by
  have hpN : hp.toUInt32.toNat = hp := toUInt32_toNat hp (by have := H.small; have := H.hpLt; omega)
  have hxp : x.toNat < pos.size := by have := H.posSize; have := H.xLt; omega
  have eS : ∀ i, (stack.set! hp x).get! i = if i = hp then x else stack.get! i := by
    intro i; rw [U32Vec.get!_set!]
    by_cases e : i = hp
    · subst e; simp [H.hpLt]
    · simp [Ne.symm e, e]
  have eP : ∀ v, (pos.set! x.toNat hp.toUInt32).get! v = if v = x.toNat then hp.toUInt32 else pos.get! v := by
    intro v; rw [U32Vec.get!_set!]
    by_cases e : v = x.toNat
    · subst e; simp [hxp]
    · simp [Ne.symm e, e]
  refine ⟨⟨by simpa using H.posSize, by simpa using H.small, fun i hi => ?_, fun v hv hd => ?_⟩,
    fun v hv => by rw [eP, ite_eq_right hv]⟩
  · simp only [U32Vec.size_set!] at hi
    rw [eS]
    by_cases e : i = hp
    · subst e; rw [ite_eq_left rfl, eP, ite_eq_left rfl, hpN]; exact ⟨H.xLt, rfl⟩
    · rw [ite_eq_right e]
      obtain ⟨z1, z2, z3⟩ := H.stk i hi e
      have : (stack.get! i).toNat ≠ x.toNat := fun h => z2 (UInt32.toNat_inj.mp h)
      rw [eP, ite_eq_right this]; exact ⟨z1, z3⟩
  · simp only [U32Vec.size_set!]
    rw [eP] at hd ⊢
    by_cases e : v = x.toNat
    · subst e; rw [ite_eq_left rfl, hpN, eS, ite_eq_left rfl]; exact ⟨H.hpLt, rfl⟩
    · rw [ite_eq_right e] at hd ⊢
      obtain ⟨p1, p2, p3⟩ := H.pos v hv e hd
      rw [eS, ite_eq_right p2]; exact ⟨p1, p3⟩

/-- From a consistent heap: `x` at its position is a hole. -/
theorem WFc.hole {stack pos : U32Vec} {vars : Nat} (h : WFc stack pos vars) {x : UInt32} (hx : x.toNat < vars)
    (hd : DISCONTAINED (pos.get! x.toNat) = false) : Hole stack pos vars x (pos.get! x.toNat).toNat := by
  obtain ⟨p1, p2⟩ := h.pos x.toNat hx hd
  refine ⟨p1, hx, h.posSize, h.small, fun i hi hne => ?_, fun v hv hvx hdv => ?_⟩
  · obtain ⟨z1, z2⟩ := h.stk i hi
    refine ⟨z1, fun e => ?_, z2⟩
    apply hne; rw [← z2, e]
  · obtain ⟨q1, q2⟩ := h.pos v hv hdv
    refine ⟨q1, fun e => ?_, q2⟩
    apply hvx; rw [← q2, e, p2]

theorem bubbleUpLoop_spec (score : FloatArray) (s : Float) :
    ∀ (stack pos : U32Vec) (p : Nat) {vars : Nat} {x : UInt32}, Hole stack pos vars x p →
    Hole (bubbleUpLoop stack pos score s p).1 (bubbleUpLoop stack pos score s p).2.1 vars x
      (bubbleUpLoop stack pos score s p).2.2 ∧
    ∀ v, v ≠ x.toNat → DISCONTAINED ((bubbleUpLoop stack pos score s p).2.1.get! v) = DISCONTAINED (pos.get! v) := by
  intro stack pos p
  fun_induction bubbleUpLoop stack pos score s p with
  | case1 => intro vars x H; exact ⟨H, fun _ _ => rfl⟩
  | case2 => intro vars x H; exact ⟨H, fun _ _ => rfl⟩
  | case3 stack pos p h0 pp parent hge ih =>
    intro vars x H
    have hq : (p - 1) / 2 < stack.size := by have := H.hpLt; omega
    obtain ⟨M, hD⟩ := H.move hq (by omega)
    obtain ⟨R, hR⟩ := ih M
    exact ⟨R, fun v hv => (hR v hv).trans (hD v hv)⟩

theorem bubbleDownLoop_spec (score : FloatArray) (stop : Nat) (s : Float) :
    ∀ (stack pos : U32Vec) (p : Nat) {vars : Nat} {x : UInt32}, Hole stack pos vars x p → stop = stack.size →
    Hole (bubbleDownLoop stack pos score stop s p).1 (bubbleDownLoop stack pos score stop s p).2.1 vars x
      (bubbleDownLoop stack pos score stop s p).2.2 ∧
    (bubbleDownLoop stack pos score stop s p).1.size = stack.size ∧
    ∀ v, v ≠ x.toNat → DISCONTAINED ((bubbleDownLoop stack pos score stop s p).2.1.get! v) =
      DISCONTAINED (pos.get! v) := by
  intro stack pos p
  fun_induction bubbleDownLoop stack pos score stop s p with
  | case1 => intro vars x H _; exact ⟨H, rfl, fun _ _ => rfl⟩
  | case2 => intro vars x H _; exact ⟨H, rfl, fun _ _ => rfl⟩
  | case3 stack pos p hc cp child cs hle hbd ih =>
    intro vars x H hst
    have hb' := pickChild_bounds stack score stop (2 * p + 1) (by omega)
    have hq : pickChild stack score stop (2 * p + 1) < stack.size := by omega
    obtain ⟨M, hD⟩ := H.move hq (by omega)
    obtain ⟨R, hsz, hR⟩ := ih M (by simp [hst])
    exact ⟨R, by rw [hsz]; simp, fun v hv => (hR v hv).trans (hD v hv)⟩

/-- Variable `v` is in the heap. -/
def cont (h : Heap) (v : Nat) : Bool := decide (v < h.vars) && !DISCONTAINED (h.pos.get! v)

theorem contains_eq (h : Heap) (idx : UInt32) : h.contains idx = h.cont idx.toNat := rfl

/-- Bubbling a contained element keeps the heap consistent and the contained set. -/
theorem bubbleUp_spec (h : Heap) (hw : WF h) (idx : UInt32) (hc : h.contains idx = true) :
    WF (h.bubbleUp idx) ∧ (h.bubbleUp idx).vars = h.vars ∧ (h.bubbleUp idx).score = h.score ∧
    (h.bubbleUp idx).size = h.size ∧ (h.bubbleUp idx).tainted = h.tainted ∧
    (h.bubbleUp idx).stack.size = h.stack.size ∧ ∀ v, (h.bubbleUp idx).cont v = h.cont v := by
  obtain ⟨tainted, vars, size, stack, score, pos⟩ := h
  simp only [contains, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨hx, hd⟩ := hc
  have H := WFc.hole hw hx hd
  obtain ⟨L, hL⟩ := bubbleUpLoop_spec score (score.get! idx.toNat) stack pos _ H
  have hsz := bubbleUpLoop_size stack pos score (score.get! idx.toNat) (pos.get! idx.toNat).toNat
  unfold bubbleUp
  dsimp only
  generalize bubbleUpLoop stack pos score (score.get! idx.toNat) (pos.get! idx.toNat).toNat = R at L hL hsz
  obtain ⟨st', ps', p⟩ := R
  dsimp only at L hL hsz ⊢
  obtain ⟨W, hW⟩ := L.close
  refine ⟨W, rfl, rfl, rfl, rfl, by simp [hsz], fun v => ?_⟩
  unfold cont
  dsimp only
  by_cases e : v = idx.toNat
  · subst e
    have hp := L.hpLt
    rw [U32Vec.get!_set!, ite_eq_left ⟨rfl, by have := L.posSize; omega⟩,
      discontained_small p (by have := L.small; omega), hd]
  · rw [hW v e, hL v e]

theorem bubbleDown_spec (h : Heap) (hw : WF h) (idx : UInt32) (hc : h.contains idx = true) :
    WF (h.bubbleDown idx) ∧ (h.bubbleDown idx).vars = h.vars ∧ (h.bubbleDown idx).score = h.score ∧
    (h.bubbleDown idx).size = h.size ∧ (h.bubbleDown idx).tainted = h.tainted ∧
    (h.bubbleDown idx).stack.size = h.stack.size ∧ ∀ v, (h.bubbleDown idx).cont v = h.cont v := by
  obtain ⟨tainted, vars, size, stack, score, pos⟩ := h
  simp only [contains, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨hx, hd⟩ := hc
  have H := WFc.hole hw hx hd
  obtain ⟨L, hsz, hL⟩ := bubbleDownLoop_spec score stack.size (score.get! idx.toNat) stack pos _ H rfl
  unfold bubbleDown
  dsimp only
  generalize bubbleDownLoop stack pos score stack.size (score.get! idx.toNat) (pos.get! idx.toNat).toNat = R at L hL hsz
  obtain ⟨st', ps', p⟩ := R
  dsimp only at L hL hsz ⊢
  obtain ⟨W, hW⟩ := L.close
  refine ⟨W, rfl, rfl, rfl, rfl, by simp [hsz], fun v => ?_⟩
  unfold cont
  dsimp only
  by_cases e : v = idx.toNat
  · subst e
    have hp := L.hpLt
    rw [U32Vec.get!_set!, ite_eq_left ⟨rfl, by have := L.posSize; omega⟩,
      discontained_small p (by have := L.small; omega), hd]
  · rw [hW v e, hL v e]

/-! ### Enlarging -/

theorem fillPos_get (pos : U32Vec) (i stop : Nat) : ∀ j, (fillPos pos i stop).get! j =
    if i ≤ j ∧ j < stop ∧ j < pos.size then DISCONTAIN else pos.get! j := by
  fun_induction fillPos pos i stop with
  | case1 pos i hi ih =>
    intro j
    rw [ih, U32Vec.size_set!, U32Vec.get!_set!]
    by_cases e : i = j
    · subst e
      have : ¬ (i + 1 ≤ i ∧ i < stop ∧ i < pos.size) := fun h => by omega
      rw [ite_eq_right this]
      by_cases hs : i < pos.size
      · rw [ite_eq_left ⟨rfl, hs⟩, ite_eq_left ⟨Nat.le_refl _, hi, hs⟩]
      · rw [ite_eq_right (fun h => hs h.2), ite_eq_right (fun h => hs h.2.2)]
    · by_cases h1 : i + 1 ≤ j ∧ j < stop ∧ j < pos.size
      · rw [ite_eq_left h1, ite_eq_left ⟨by omega, h1.2.1, h1.2.2⟩]
      · rw [ite_eq_right h1, ite_eq_right (fun h => e h.1), ite_eq_right (fun h => h1 ⟨by omega, h.2.1, h.2.2⟩)]
  | case2 pos i hi =>
    intro j
    rw [ite_eq_right (fun h => hi (by omega))]

theorem fillPos_size (pos : U32Vec) (i stop : Nat) : (fillPos pos i stop).size = pos.size := by
  fun_induction fillPos pos i stop with
  | case1 pos i hi ih => rw [ih, U32Vec.size_set!]
  | case2 pos i hi => rfl

/-- Importing a variable keeps the heap consistent and the contained set. -/
theorem heapImport_spec (h : Heap) (hw : WF h) (idx : UInt32) (hsz : idx.toNat < h.pos.size) :
    WF (h.heapImport idx) ∧ idx.toNat < (h.heapImport idx).vars ∧ (h.heapImport idx).stack = h.stack ∧
    (h.heapImport idx).pos.size = h.pos.size ∧ h.vars ≤ (h.heapImport idx).vars ∧
    (h.heapImport idx).size = h.size ∧ (∀ v, (h.heapImport idx).cont v = h.cont v) ∧
    (h.heapImport idx).vars ≤ max h.vars (idx.toNat + 1) := by
  unfold heapImport
  split
  · rename_i hle
    obtain ⟨tainted, vars, size, stack, score, pos⟩ := h
    simp only at hle hsz ⊢
    unfold enlarge
    unfold WF at hw ⊢
    dsimp only at hw ⊢
    have eP := fillPos_get pos vars (idx.toNat + 1)
    have hps : vars ≤ pos.size := hw.posSize
    refine ⟨⟨by rw [fillPos_size]; omega, hw.small, fun i hi => ?_, fun v hv hd => ?_⟩, by omega, rfl,
      fillPos_size _ _ _, by omega, rfl, fun v => ?_, by omega⟩
    · obtain ⟨z1, z2⟩ := hw.stk i hi
      refine ⟨by omega, ?_⟩
      rw [eP, ite_eq_right (fun h => by have := h.1; omega)]; exact z2
    · rw [eP] at hd ⊢
      by_cases e : vars ≤ v ∧ v < idx.toNat + 1 ∧ v < pos.size
      · rw [ite_eq_left e] at hd; exact absurd hd (by decide)
      · rw [ite_eq_right e] at hd ⊢
        have hv' : v < vars := by
          apply Classical.byContradiction; intro hc
          exact e ⟨by omega, hv, by omega⟩
        exact hw.pos v hv' hd
    · unfold cont; dsimp only
      rw [eP]
      by_cases e : vars ≤ v ∧ v < idx.toNat + 1 ∧ v < pos.size
      · rw [ite_eq_left e]
        have : ¬ v < vars := by omega
        simp [this, DISCONTAIN, DISCONTAINED]
      · rw [ite_eq_right e]
        by_cases hv : v < vars
        · have : v < idx.toNat + 1 := by omega
          simp [hv, this]
        · have hv2 : ¬ v < idx.toNat + 1 := fun h => e ⟨by omega, h, by omega⟩
          simp [hv, hv2]
  · rename_i hlt
    exact ⟨hw, by omega, rfl, rfl, Nat.le_refl _, rfl, fun _ => rfl, by omega⟩

/-! ### Size bound -/

theorem WFc.size_le {stack pos : U32Vec} {vars : Nat} (h : WFc stack pos vars) : stack.size ≤ vars := by
  have hnd : ((List.range stack.size).map (fun i => (stack.get! i).toNat)).Nodup := by
    have h1 : (List.range stack.size).Pairwise (fun i j => (stack.get! i).toNat ≠ (stack.get! j).toNat) :=
      List.nodup_range.imp_of_mem (fun {i j} hi hj hij e => by
        have a1 := (h.stk i (List.mem_range.mp hi)).2
        have a2 := (h.stk j (List.mem_range.mp hj)).2
        rw [e] at a1; exact hij (a1.symm.trans a2))
    exact List.pairwise_map.mpr h1
  have := Solver.nodup_length_le vars _ hnd (by
    intro y hy; simp only [List.mem_map, List.mem_range] at hy
    obtain ⟨i, hi, rfl⟩ := hy; exact (h.stk i hi).1)
  simpa using this

/-! ### Push -/

theorem get!_pop (a : U32Vec) (j : Nat) : a.pop.get! j = if j + 1 < a.size then a.get! j else 0 := by
  unfold U32Vec.pop; rw [U32Vec.get!_shrink]
  by_cases h : j < a.size - 1
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem size_pop' (a : U32Vec) : a.pop.size = a.size - 1 := by
  unfold U32Vec.pop; rw [U32Vec.size_shrink]; omega

theorem push_raw {stack pos : U32Vec} {vars : Nat} (hw : WFc stack pos vars) {x : UInt32} (hx : x.toNat < vars)
    (hd : DISCONTAINED (pos.get! x.toNat) = true) (hsm : stack.size + 1 < 2 ^ 31) :
    WFc (stack.push x) (pos.set! x.toNat stack.size.toUInt32) vars ∧
    DISCONTAINED ((pos.set! x.toNat stack.size.toUInt32).get! x.toNat) = false ∧
    ∀ v, v ≠ x.toNat → (pos.set! x.toNat stack.size.toUInt32).get! v = pos.get! v := by
  have hxp : x.toNat < pos.size := by have := hw.posSize; omega
  have hnN := toUInt32_toNat stack.size (by omega)
  have eP : ∀ v, (pos.set! x.toNat stack.size.toUInt32).get! v =
      if v = x.toNat then stack.size.toUInt32 else pos.get! v := by
    intro v; rw [U32Vec.get!_set!]
    by_cases e : v = x.toNat
    · subst e; simp [hxp]
    · simp [Ne.symm e, e]
  refine ⟨⟨by simpa using hw.posSize, by simpa using hsm, fun i hi => ?_, fun v hv hdv => ?_⟩, ?_,
    fun v hv => by rw [eP, ite_eq_right hv]⟩
  · simp only [U32Vec.size_push] at hi
    rw [U32Vec.get!_push]
    by_cases hi' : i < stack.size
    · rw [ite_eq_left hi']
      obtain ⟨z1, z2⟩ := hw.stk i hi'
      have hne : (stack.get! i).toNat ≠ x.toNat := by
        intro e
        have := hw.pos x.toNat hx; rw [← e] at hd
        have hnd := discontained_small i (by have := hw.small; omega)
        rw [show pos.get! (stack.get! i).toNat = i.toUInt32 by
          apply UInt32.toNat_inj.mp; rw [z2, toUInt32_toNat i (by have := hw.small; omega)]] at hd
        rw [hnd] at hd; exact absurd hd (by decide)
      rw [eP, ite_eq_right hne]; exact ⟨z1, z2⟩
    · have : i = stack.size := by omega
      subst this
      rw [ite_eq_right hi', ite_eq_left rfl, eP, ite_eq_left rfl, hnN]; exact ⟨hx, rfl⟩
  · simp only [U32Vec.size_push]
    rw [eP] at hdv ⊢
    by_cases e : v = x.toNat
    · subst e; rw [ite_eq_left rfl, hnN, U32Vec.get!_push, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
      exact ⟨Nat.lt_succ_self _, rfl⟩
    · rw [ite_eq_right e] at hdv ⊢
      obtain ⟨p1, p2⟩ := hw.pos v hv hdv
      rw [U32Vec.get!_push, ite_eq_left p1]; exact ⟨by omega, p2⟩
  · rw [eP, ite_eq_left rfl]; exact discontained_small _ (by omega)

theorem bubbleUpLoop_pos_size (stack pos : U32Vec) (score : FloatArray) (s : Float) (p : Nat) :
    (bubbleUpLoop stack pos score s p).2.1.size = pos.size := by
  fun_induction bubbleUpLoop stack pos score s p <;> simp_all [U32Vec.size_set!]

theorem bubbleDownLoop_pos_size (stack pos : U32Vec) (score : FloatArray) (stop : Nat) (s : Float) (p : Nat) :
    (bubbleDownLoop stack pos score stop s p).2.1.size = pos.size := by
  fun_induction bubbleDownLoop stack pos score stop s p <;> simp_all [U32Vec.size_set!]

/-- Pushing a variable that is not in the heap. -/
theorem push_spec (h : Heap) (hw : WF h) (idx : UInt32) (hsz : idx.toNat < h.pos.size)
    (hnc : h.contains idx = false) (hsm : h.stack.size + 1 < 2 ^ 31) :
    WF (h.push idx) ∧ (h.push idx).pos.size = h.pos.size ∧ h.vars ≤ (h.push idx).vars ∧
    (h.push idx).size = h.size ∧ (h.push idx).stack.size = h.stack.size + 1 ∧
    (∀ v, (h.push idx).cont v = (h.cont v || v == idx.toNat)) ∧
    (h.push idx).vars ≤ max h.vars (idx.toNat + 1) := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := heapImport_spec h hw idx hsz
  have hnc' : (h.heapImport idx).cont idx.toNat = false := by rw [i7]; exact hnc
  unfold push
  generalize h.heapImport idx = h1 at i1 i2 i3 i4 i5 i6 i7 i8 hnc'
  obtain ⟨tainted, vars, size, stack, score, pos⟩ := h1
  simp only at i1 i2 i3 i4 i5 i6 i7 i8 hnc' ⊢
  unfold cont at hnc'; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false'] at hnc'
  have hd : DISCONTAINED (pos.get! idx.toNat) = true := by
    rcases hnc' with h' | h'
    · exact absurd i2 h'
    · exact h'
  unfold WF at i1; simp only at i1
  rw [← i3] at hsm
  obtain ⟨R1, R2, R3⟩ := push_raw i1 i2 hd hsm
  have hcont : Heap.contains ⟨tainted, vars, size, stack.push idx, score, pos.set! idx.toNat stack.size.toUInt32⟩ idx = true := by
    simp only [contains, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']; exact ⟨i2, R2⟩
  obtain ⟨b1, b2, _, b4, _, b6, b7⟩ := bubbleUp_spec
    ⟨tainted, vars, size, stack.push idx, score, pos.set! idx.toNat stack.size.toUInt32⟩ R1 idx hcont
  refine ⟨b1, ?_, by rw [b2]; exact i5, by rw [b4, i6], by rw [b6, i3]; simp, fun v => ?_, by rw [b2]; exact i8⟩
  · unfold bubbleUp; simp only [U32Vec.size_set!]
    rw [bubbleUpLoop_pos_size, U32Vec.size_set!, i4]
  · rw [b7, ← i7]
    unfold cont; simp only
    by_cases e : v = idx.toNat
    · subst e; simp [i2, R2]
    · rw [R3 v e]; simp [e]

/-! ### Removing an element -/

theorem setGet (a : U32Vec) (i : Nat) (v : UInt32) (hi : i < a.size) (j : Nat) :
    (a.set! i v).get! j = if j = i then v else a.get! j := by
  rw [U32Vec.get!_set!]
  by_cases e : j = i
  · subst e; simp [hi]
  · simp [Ne.symm e, e]

/-- Removing the last element `x`. -/
theorem remove_last {stack pos : U32Vec} {vars : Nat} (hw : WFc stack pos vars) (hn : 0 < stack.size)
    {x : UInt32} (hx : stack.get! (stack.size - 1) = x) :
    WFc stack.pop (pos.set! x.toNat DISCONTAIN) vars ∧
    ∀ v, (pos.set! x.toNat DISCONTAIN).get! v = if v = x.toNat then DISCONTAIN else pos.get! v := by
  obtain ⟨x1, x2⟩ := hw.stk (stack.size - 1) (by omega)
  rw [hx] at x1 x2
  have hxp : x.toNat < pos.size := by have := hw.posSize; omega
  have eP := setGet pos x.toNat DISCONTAIN hxp
  refine ⟨⟨hw.posSize, by rw [size_pop']; have := hw.small; omega, fun i hi => ?_, fun v hv hd => ?_⟩, eP⟩
  · rw [size_pop'] at hi
    rw [get!_pop, ite_eq_left (by omega)]
    obtain ⟨z1, z2⟩ := hw.stk i (by omega)
    have hne : (stack.get! i).toNat ≠ x.toNat := by intro e; rw [e] at z2; omega
    rw [eP, ite_eq_right hne]; exact ⟨z1, z2⟩
  · rw [eP] at hd ⊢
    by_cases e : v = x.toNat
    · rw [ite_eq_left e] at hd; exact absurd hd (by decide)
    · rw [ite_eq_right e] at hd ⊢
      obtain ⟨p1, p2⟩ := hw.pos v hv hd
      have hp : (pos.get! v).toNat ≠ stack.size - 1 := by intro h'; rw [h', hx] at p2; exact e p2.symm
      rw [size_pop', get!_pop, ite_eq_left (by omega)]; exact ⟨by omega, p2⟩

theorem pos3_get (pos : U32Vec) (last x kv : UInt32) (h1 : last.toNat < pos.size) (h2 : x.toNat < pos.size) (v : Nat) :
    (((pos.set! last.toNat DISCONTAIN).set! x.toNat DISCONTAIN).set! last.toNat kv).get! v =
      if v = last.toNat then kv else if v = x.toNat then DISCONTAIN else pos.get! v := by
  have s1 : (pos.set! last.toNat DISCONTAIN).size = pos.size := U32Vec.size_set! _ _ _
  have s2 : ((pos.set! last.toNat DISCONTAIN).set! x.toNat DISCONTAIN).size = pos.size := by
    rw [U32Vec.size_set!, s1]
  rw [setGet _ _ _ (by rw [s2]; exact h1), setGet _ _ _ (by rw [s1]; exact h2), setGet _ _ _ h1]
  by_cases e1 : v = last.toNat
  · rw [ite_eq_left e1, ite_eq_left e1]
  · rw [ite_eq_right e1, ite_eq_right e1, ite_eq_right e1]

theorem stack2_get (stack : U32Vec) (k : Nat) (last : UInt32) (hk : k + 1 < stack.size) (i : Nat)
    (hi : i + 1 < stack.size) : (stack.pop.set! k last).get! i = if i = k then last else stack.get! i := by
  rw [setGet _ _ _ (by rw [size_pop']; omega), get!_pop, ite_eq_left hi]

/-- Removing `x` at position `k` (not the last one), moving the last element `last` there. -/
theorem remove_mid {stack pos : U32Vec} {vars : Nat} (hw : WFc stack pos vars) {k : Nat}
    (hk : k + 1 < stack.size) {x last : UInt32} (hx : stack.get! k = x)
    (hl : stack.get! (stack.size - 1) = last) (kv : UInt32) (hkv : kv.toNat = k) :
    WFc (stack.pop.set! k last) (((pos.set! last.toNat DISCONTAIN).set! x.toNat DISCONTAIN).set! last.toNat kv) vars ∧
    ∀ v, (((pos.set! last.toNat DISCONTAIN).set! x.toNat DISCONTAIN).set! last.toNat kv).get! v =
      if v = last.toNat then kv else if v = x.toNat then DISCONTAIN else pos.get! v := by
  obtain ⟨x1, x2⟩ := hw.stk k (by omega)
  obtain ⟨l1, l2⟩ := hw.stk (stack.size - 1) (by omega)
  rw [hx] at x1 x2
  rw [hl] at l1 l2
  have hxl : x.toNat ≠ last.toNat := by intro e; rw [e] at x2; omega
  have hp := hw.posSize
  have eP := pos3_get pos last x kv (by omega) (by omega)
  have eS := stack2_get stack k last hk
  have hsm : (stack.pop.set! k last).size < 2 ^ 31 := by
    rw [U32Vec.size_set!, size_pop']; have := hw.small; omega
  have hps : vars ≤ (((pos.set! last.toNat DISCONTAIN).set! x.toNat DISCONTAIN).set! last.toNat kv).size := by
    rw [U32Vec.size_set!, U32Vec.size_set!, U32Vec.size_set!]; exact hp
  refine ⟨⟨hps, hsm, fun i hi => ?_, fun v hv hd => ?_⟩, eP⟩
  · simp only [U32Vec.size_set!, size_pop'] at hi
    rw [eS i (by omega)]
    by_cases e : i = k
    · rw [ite_eq_left e, eP, ite_eq_left rfl, hkv]; exact ⟨l1, e.symm⟩
    · rw [ite_eq_right e]
      obtain ⟨z1, z2⟩ := hw.stk i (by omega)
      have h1 : (stack.get! i).toNat ≠ last.toNat := by intro e'; rw [e'] at z2; omega
      have h2 : (stack.get! i).toNat ≠ x.toNat := by intro e'; rw [e'] at z2; omega
      rw [eP, ite_eq_right h1, ite_eq_right h2]; exact ⟨z1, z2⟩
  · simp only [U32Vec.size_set!, size_pop']
    rw [eP] at hd ⊢
    by_cases e1 : v = last.toNat
    · rw [ite_eq_left e1, hkv, eS k hk, ite_eq_left rfl]; exact ⟨by omega, e1.symm⟩
    · rw [ite_eq_right e1] at hd ⊢
      by_cases e2 : v = x.toNat
      · rw [ite_eq_left e2] at hd; exact absurd hd (by decide)
      · rw [ite_eq_right e2] at hd ⊢
        obtain ⟨p1, p2⟩ := hw.pos v hv hd
        have q1 : (pos.get! v).toNat ≠ k := by intro h'; rw [h', hx] at p2; exact e2 p2.symm
        have q2 : (pos.get! v).toNat ≠ stack.size - 1 := by intro h'; rw [h', hl] at p2; exact e1 p2.symm
        rw [eS _ (by omega), ite_eq_right q1]; exact ⟨by omega, p2⟩

theorem pos_of_contains {h : Heap} (hw : WF h) {idx : UInt32} (hc : h.contains idx = true) :
    idx.toNat < h.vars ∧ DISCONTAINED (h.pos.get! idx.toNat) = false ∧
    (h.pos.get! idx.toNat).toNat < h.stack.size ∧ h.stack.get! (h.pos.get! idx.toNat).toNat = idx := by
  simp only [contains, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨p1, p2⟩ := hw.pos _ hc.1 hc.2
  exact ⟨hc.1, hc.2, p1, UInt32.toNat_inj.mp p2⟩

/-- Popping a contained variable. -/
theorem pop_spec (h : Heap) (hw : WF h) (idx : UInt32) (hc : h.contains idx = true) :
    WF (h.pop idx) ∧ (h.pop idx).vars = h.vars ∧ (h.pop idx).pos.size = h.pos.size ∧
    (h.pop idx).size = h.size ∧ ∀ v, (h.pop idx).cont v = (h.cont v && v != idx.toNat) := by
  obtain ⟨c1, c2, c3, c4⟩ := pos_of_contains hw hc
  obtain ⟨tainted, vars, size, stack, score, pos⟩ := h
  simp only at c1 c2 c3 c4 ⊢
  unfold WF at hw; simp only at hw
  have hn : 0 < stack.size := by omega
  unfold pop
  dsimp only
  generalize hL : stack.back! = last
  have hL' : stack.get! (stack.size - 1) = last := hL
  by_cases e : last = idx
  · rw [ite_eq_left (by simp [e])]
    subst e
    obtain ⟨R1, R2⟩ := remove_last hw hn hL'
    refine ⟨R1, rfl, by simp, rfl, fun v => ?_⟩
    unfold cont; simp only
    rw [R2]
    by_cases ev : v = last.toNat
    · subst ev; simp [DISCONTAIN, DISCONTAINED]
    · rw [ite_eq_right ev]; simp [ev]
  · rw [ite_eq_right (by simpa using e)]
    have hkl : (pos.get! idx.toNat).toNat + 1 < stack.size := by
      have : (pos.get! idx.toNat).toNat ≠ stack.size - 1 := by
        intro h'; rw [h', hL'] at c4; exact e c4
      omega
    have hli : last.toNat ≠ idx.toNat := fun h' => e (UInt32.toNat_inj.mp h')
    have hidx : (pos.set! last.toNat DISCONTAIN).get! idx.toNat = pos.get! idx.toNat := by
      rw [U32Vec.get!_set!, ite_eq_right (fun h' => hli h'.1)]
    rw [hidx]
    obtain ⟨R1, R2⟩ := remove_mid hw hkl c4 hL' (pos.get! idx.toNat) rfl
    obtain ⟨l1, l2⟩ := hw.stk (stack.size - 1) (by omega)
    rw [hL'] at l1 l2
    have hc3 : Heap.contains ⟨tainted, vars, size, stack.pop.set! (pos.get! idx.toNat).toNat last, score,
        ((pos.set! last.toNat DISCONTAIN).set! idx.toNat DISCONTAIN).set! last.toNat (pos.get! idx.toNat)⟩ last = true := by
      simp only [contains, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      rw [R2, ite_eq_left rfl]; exact ⟨l1, c2⟩
    obtain ⟨u1, u2, _, u4, _, _, u7⟩ := bubbleUp_spec ⟨tainted, vars, size, stack.pop.set! (pos.get! idx.toNat).toNat last, score,
        ((pos.set! last.toNat DISCONTAIN).set! idx.toNat DISCONTAIN).set! last.toNat (pos.get! idx.toNat)⟩ R1 last hc3
    have hc4 : (Heap.bubbleUp ⟨tainted, vars, size, stack.pop.set! (pos.get! idx.toNat).toNat last, score,
        ((pos.set! last.toNat DISCONTAIN).set! idx.toNat DISCONTAIN).set! last.toNat (pos.get! idx.toNat)⟩ last).contains
        last = true := by rw [contains_eq, u7, ← contains_eq]; exact hc3
    obtain ⟨d1, d2, _, d4, _, _, d7⟩ := bubbleDown_spec _ u1 last hc4
    refine ⟨d1, by rw [d2, u2], ?_, by rw [d4, u4], fun v => ?_⟩
    · unfold bubbleDown bubbleUp; simp only [U32Vec.size_set!]
      rw [bubbleDownLoop_pos_size, U32Vec.size_set!, bubbleUpLoop_pos_size]; simp
    · rw [d7, u7]
      unfold cont; simp only
      rw [R2]
      by_cases ev : v = last.toNat
      · subst ev; rw [ite_eq_left rfl, c2]
        have : DISCONTAINED (pos.get! last.toNat) = false := by
          rw [show pos.get! last.toNat = (stack.size - 1).toUInt32 by
            apply UInt32.toNat_inj.mp; rw [l2, toUInt32_toNat _ (by have := hw.small; omega)]]
          exact discontained_small _ (by have := hw.small; omega)
        simp [hli, l1, this]
      · rw [ite_eq_right ev]
        by_cases ev2 : v = idx.toNat
        · subst ev2; simp [DISCONTAIN, DISCONTAINED]
        · rw [ite_eq_right ev2]; simp [ev2]

/-- Popping the maximum of a non-empty heap. -/
theorem popMax_spec (h : Heap) (hw : WF h) (hne : 0 < h.stack.size) :
    h.popMax.1 = h.stack.get! 0 ∧ h.contains h.popMax.1 = true ∧ WF h.popMax.2 ∧
    h.popMax.2.vars = h.vars ∧ h.popMax.2.pos.size = h.pos.size ∧ h.popMax.2.size = h.size ∧
    ∀ v, h.popMax.2.cont v = (h.cont v && v != h.popMax.1.toNat) := by
  obtain ⟨tainted, vars, size, stack, score, pos⟩ := h
  simp only at hne ⊢
  unfold WF at hw; simp only at hw
  obtain ⟨x1, x2⟩ := hw.stk 0 hne
  have hx0 : DISCONTAINED (pos.get! (stack.get! 0).toNat) = false := by
    rw [show pos.get! (stack.get! 0).toNat = (0 : Nat).toUInt32 by
      apply UInt32.toNat_inj.mp; rw [x2]; rfl]
    exact discontained_small 0 (by omega)
  have hcx : Heap.contains ⟨tainted, vars, size, stack, score, pos⟩ (stack.get! 0) = true := by
    simp only [contains, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']; exact ⟨x1, hx0⟩
  unfold popMax
  dsimp only
  generalize hX : stack.get! 0 = x at x1 x2 hx0 hcx
  generalize hL : stack.back! = last
  have hL' : stack.get! (stack.size - 1) = last := hL
  by_cases e : last = x
  · rw [ite_eq_left (by simp [e])]
    subst e
    obtain ⟨R1, R2⟩ := remove_last hw hne hL'
    refine ⟨rfl, hcx, R1, rfl, by simp, rfl, fun v => ?_⟩
    unfold cont; simp only
    rw [R2]
    by_cases ev : v = last.toNat
    · subst ev; simp [DISCONTAIN, DISCONTAINED]
    · rw [ite_eq_right ev]; simp [ev]
  · rw [ite_eq_right (by simpa using e)]
    have hk : 0 + 1 < stack.size := by
      have : stack.size - 1 ≠ 0 := by intro h'; rw [h'] at hL'; rw [hX] at hL'; exact e hL'.symm
      omega
    have hli : last.toNat ≠ x.toNat := fun h' => e (UInt32.toNat_inj.mp h')
    obtain ⟨R1, R2⟩ := remove_mid hw hk hX hL' 0 rfl
    obtain ⟨l1, l2⟩ := hw.stk (stack.size - 1) (by omega)
    rw [hL'] at l1 l2
    have hc3 : Heap.contains ⟨tainted, vars, size, stack.pop.set! 0 last, score,
        ((pos.set! last.toNat DISCONTAIN).set! x.toNat DISCONTAIN).set! last.toNat 0⟩ last = true := by
      simp only [contains, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      rw [R2, ite_eq_left rfl]; exact ⟨l1, by decide⟩
    obtain ⟨d1, d2, _, d4, _, _, d7⟩ := bubbleDown_spec ⟨tainted, vars, size, stack.pop.set! 0 last, score,
        ((pos.set! last.toNat DISCONTAIN).set! x.toNat DISCONTAIN).set! last.toNat 0⟩ R1 last hc3
    refine ⟨rfl, hcx, d1, d2, ?_, d4, fun v => ?_⟩
    · unfold bubbleDown; simp only [U32Vec.size_set!]
      rw [bubbleDownLoop_pos_size]; simp
    · rw [d7]
      unfold cont; simp only
      rw [R2]
      by_cases ev : v = last.toNat
      · subst ev; rw [ite_eq_left rfl]
        have : DISCONTAINED (pos.get! last.toNat) = false := by
          rw [show pos.get! last.toNat = (stack.size - 1).toUInt32 by
            apply UInt32.toNat_inj.mp; rw [l2, toUInt32_toNat _ (by have := hw.small; omega)]]
          exact discontained_small _ (by have := hw.small; omega)
        have h0 : DISCONTAINED (0 : UInt32) = false := by decide
        simp [hli, l1, this, h0]
      · rw [ite_eq_right ev]
        by_cases ev2 : v = x.toNat
        · subst ev2; simp [DISCONTAIN, DISCONTAINED]
        · rw [ite_eq_right ev2]; simp [ev2]

/-- Updating a score. -/
theorem update_spec (h : Heap) (hw : WF h) (idx : UInt32) (sc : Float) (hsz : idx.toNat < h.pos.size) :
    WF (h.update idx sc) ∧ (h.update idx sc).pos.size = h.pos.size ∧ h.vars ≤ (h.update idx sc).vars ∧
    (h.update idx sc).size = h.size ∧ (h.update idx sc).stack.size = h.stack.size ∧
    (∀ v, (h.update idx sc).cont v = h.cont v) ∧ (h.update idx sc).vars ≤ max h.vars (idx.toNat + 1) := by
  unfold update
  dsimp only
  split
  · exact ⟨hw, rfl, Nat.le_refl _, rfl, rfl, fun _ => rfl, by omega⟩
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := heapImport_spec h hw idx hsz
  generalize h.heapImport idx = h1 at i1 i2 i3 i4 i5 i6 i7 i8
  obtain ⟨tainted, vars, size, stack, score, pos⟩ := h1
  simp only at i1 i2 i3 i4 i5 i6 i7 i8 ⊢
  have hw2 : WF ⟨true, vars, size, stack, score.set! idx.toNat sc, pos⟩ := i1
  split
  · exact ⟨hw2, i4, i5, i6, by rw [i3], fun v => by rw [← i7]; rfl, i8⟩
  rename_i hc
  have hc' : Heap.contains ⟨true, vars, size, stack, score.set! idx.toNat sc, pos⟩ idx = true := by simpa using hc
  split
  · obtain ⟨b1, b2, _, b4, _, b6, b7⟩ := bubbleUp_spec _ hw2 idx hc'
    refine ⟨b1, ?_, by rw [b2]; exact i5, by rw [b4, i6], by rw [b6, i3], fun v => by rw [b7, ← i7]; rfl,
      by rw [b2]; exact i8⟩
    unfold bubbleUp; simp only [U32Vec.size_set!]; rw [bubbleUpLoop_pos_size]; exact i4
  · obtain ⟨b1, b2, _, b4, _, b6, b7⟩ := bubbleDown_spec _ hw2 idx hc'
    refine ⟨b1, ?_, by rw [b2]; exact i5, by rw [b4, i6], by rw [b6, i3], fun v => by rw [b7, ← i7]; rfl,
      by rw [b2]; exact i8⟩
    unfold bubbleDown; simp only [U32Vec.size_set!]; rw [bubbleDownLoop_pos_size]; exact i4

theorem rescale_eq (h : Heap) (f : Float) :
    (h.rescale f).stack = h.stack ∧ (h.rescale f).pos = h.pos ∧ (h.rescale f).vars = h.vars ∧
    (h.rescale f).size = h.size := by
  cases h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem WF.of_eq {h h' : Heap} (hs : h'.stack = h.stack) (hp : h'.pos = h.pos) (hv : h'.vars = h.vars)
    (hw : WF h) : WF h' := by
  unfold WF; rw [hs, hp, hv]; exact hw

theorem cont_of_eq {h h' : Heap} (hp : h'.pos = h.pos) (hv : h'.vars = h.vars) : h'.cont = h.cont := by
  funext v; unfold cont; rw [hp, hv]

/-- The maximum of a consistent non-empty heap is contained. -/
theorem maxHeap_mem (h : Heap) (hw : WF h) (hne : 0 < h.stack.size) : h.contains h.maxHeap = true := by
  obtain ⟨x1, x2⟩ := hw.stk 0 hne
  simp only [contains, maxHeap, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨decide_eq_true x1, ?_⟩
  rw [show h.pos.get! (h.stack.get! 0).toNat = (0 : Nat).toUInt32 by
    apply UInt32.toNat_inj.mp; rw [x2]; rfl]
  exact discontained_small 0 (by omega)

/-- A contained element makes the stack non-empty. -/
theorem stack_pos_of_cont {h : Heap} (hw : WF h) {v : Nat} (hc : h.cont v = true) : 0 < h.stack.size := by
  unfold cont at hc; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
  have := (hw.pos v hc.1 hc.2).1; omega

/-! ### The empty heap -/

theorem pushN_size (a : U32Vec) (n : Nat) (v : UInt32) : (pushN a n v).size = a.size + n := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih => unfold pushN; rw [ih]; simp; omega

theorem wf_of_empty (h : Heap) (hs : h.stack.size = 0) (hv : h.vars = 0) : WF h :=
  ⟨by rw [hv]; exact Nat.zero_le _, by rw [hs]; decide, fun i hi => absurd hi (by omega),
    fun v hvv => absurd hvv (by omega)⟩

theorem cont_of_empty (h : Heap) (hv : h.vars = 0) (v : Nat) : h.cont v = false := by
  unfold cont; rw [hv]; simp

theorem resize_empty (n : Nat) (hn : 0 < n) :
    (({} : Heap).resize n).stack.size = 0 ∧ (({} : Heap).resize n).vars = 0 ∧
    n ≤ (({} : Heap).resize n).pos.size := by
  unfold resize
  dsimp only
  split
  · omega
  · refine ⟨rfl, rfl, ?_⟩
    show n ≤ (pushN U32Vec.empty (n - 0) DISCONTAIN).size
    rw [pushN_size]; simp

end Heap
end LeanKissat
