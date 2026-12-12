import LeanKissat.Proofs.SubstProp

/-!
# The assignments of propagation with binary watches only

With binary watches only, propagation assigns only other literals of binary watches: when these
satisfy `P`, the assignment grows by trail literals satisfying `P` (`AsgExt`), and the values of all
other literals are unchanged.
-/

namespace LeanKissat
namespace Solver

/-- `a'` extends the trail of `a` by literals satisfying `P`; the values change only at these
  literals and their negations. -/
def AsgExt (P : Lit → Prop) (a a' : Asg) : Prop :=
  ∃ ext, a'.trail.view = a.trail.view ++ ext ∧ (∀ x ∈ ext, P x) ∧
    ∀ j, a'.values.get! j ≠ a.values.get! j → ∃ x ∈ ext, j = x.toNat ∨ j = (NOT x).toNat

theorem AsgExt.refl (P : Lit → Prop) (a : Asg) : AsgExt P a a :=
  ⟨[], by simp, by simp, fun _ h => absurd rfl h⟩

theorem AsgExt.trans {P : Lit → Prop} {a b c : Asg} (h1 : AsgExt P a b) (h2 : AsgExt P b c) : AsgExt P a c := by
  obtain ⟨e1, t1, p1, v1⟩ := h1
  obtain ⟨e2, t2, p2, v2⟩ := h2
  refine ⟨e1 ++ e2, by rw [t2, t1, List.append_assoc], fun x hx => ?_, fun j hj => ?_⟩
  · rcases List.mem_append.mp hx with h | h
    · exact p1 x h
    · exact p2 x h
  · by_cases e : c.values.get! j = b.values.get! j
    · rw [e] at hj
      obtain ⟨x, hx, h⟩ := v1 j hj
      exact ⟨x, List.mem_append_left _ hx, h⟩
    · obtain ⟨x, hx, h⟩ := v2 j e
      exact ⟨x, List.mem_append_right _ hx, h⟩

theorem AsgExt.assign {P : Lit → Prop} (a : Asg) (probing : Bool) (level : UInt32) (binary : Bool) {lit : Lit}
    (hp : P lit) (reason : UInt32) : AsgExt P a (a.assign probing level binary lit reason) := by
  refine ⟨[lit], Asg.assign_trail_view _ _ _ _ _ _, by simpa using hp, fun j hj => ⟨lit, by simp, ?_⟩⟩
  by_cases h1 : j = lit.toNat
  · exact Or.inl h1
  · by_cases h2 : j = (NOT lit).toNat
    · exact Or.inr h2
    · exfalso; apply hj
      show ((a.values.set! lit.toNat VAL_TRUE).set! (NOT lit).toNat VAL_FALSE).get! j = _
      rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm h2), ByteArray.get!_set!_ne _ _ _ _ (Ne.symm h1)]

/-- All words of `ws` are binary watches with other literals satisfying `P`. -/
def WBinP (ws : WVec) (P : Lit → Prop) : Prop := ∀ w ∈ ws.data.toList, watchIsBinary w = true ∧ P (watchLit w)

/-- The watch lists of the literals below `n` are binary watches with other literals satisfying
  `P`. -/
def AllBinP (s : Solver) (n : Nat) (P : Lit → Prop) : Prop := ∀ i : Nat, i < n → WBinP s.watches[i]! P

theorem WBinP.set {ws : WVec} {P : Lit → Prop} (h : WBinP ws P) (q : Nat) {v : UInt32}
    (hv : watchIsBinary v = true ∧ P (watchLit v)) : WBinP (ws.set! q v) P := by
  intro w hw
  unfold WVec.set! at hw
  rw [Array.toList_set!] at hw
  rcases List.mem_or_eq_of_mem_set hw with h' | h'
  · exact h w h'
  · rw [h']; exact hv

theorem WBinP.get {ws : WVec} {P : Lit → Prop} (h : WBinP ws P) {p : Nat} (hp : p < ws.size) :
    watchIsBinary (ws[p]'hp) = true ∧ P (watchLit (ws[p]'hp)) :=
  h _ (Array.getElem_mem_toList hp)

theorem WBinP.shrink {ws : WVec} {P : Lit → Prop} (h : WBinP ws P) (k : Nat) : WBinP (ws.shrink k) P := by
  intro w hw
  unfold WVec.shrink at hw
  rw [Array.toList_shrink] at hw
  exact h w (List.mem_of_mem_take hw)

theorem copyRest_binP {P : Lit → Prop} : ∀ (ws : WVec) (p q : Nat), WBinP ws P → WBinP (copyRest ws p q).1 P := by
  intro ws p q hb
  fun_induction copyRest ws p q with
  | case1 ws p q hp ih => exact ih (hb.set q (hb.get hp))
  | case2 => exact hb

theorem AllBinP.set {wss : Array WVec} {n : Nat} {P : Lit → Prop} (h : ∀ i : Nat, i < n → WBinP wss[i]! P) (j : Nat)
    {ws : WVec} (hw : WBinP ws P) : ∀ i : Nat, i < n → WBinP (wss.set! j ws)[i]! P := by
  intro i hi
  by_cases hij : j = i
  · subst hij
    by_cases hjs : j < wss.size
    · rw [Array.getElem!_set!_self _ _ _ hjs]; exact hw
    · rw [Array.set!_eq_setIfInBounds]; simp [Array.setIfInBounds, hjs]
      intro w hw; simp [default] at hw
      have : (instInhabitedWVec.default : WVec).data = #[] := rfl
      rw [this] at hw; simp at hw
  · rw [Array.getElem!_set!_ne _ _ _ _ hij]; exact h i hi

theorem propLoop_trace (ignore : Option Ref) (beyond probing jump : Bool) (level : UInt32) (notLit : Lit)
    (P : Lit → Prop) (ws : WVec) (p q : Nat) (a : Asg) (A : Arena) (d : U32Vec) (s : Solver) (t : UInt64)
    (r : Option CRef) (hb : WBinP ws P) :
    WBinP (propLoop ignore beyond probing jump level notLit ws p q a A d s t r).ws P ∧
    (propLoop ignore beyond probing jump level notLit ws p q a A d s t r).delayed = d ∧
    AsgExt P a (propLoop ignore beyond probing jump level notLit ws p q a A d s t r).a ∧
    (propLoop ignore beyond probing jump level notLit ws p q a A d s t r).s.level = s.level := by
  rw [propLoop]
  by_cases hp : p < ws.size
  · simp only [hp, dite_true]
    by_cases hres : (r.isSome && !beyond) = true
    · simp only [hres, ite_true]; exact ⟨hb, by first | rfl | trivial, AsgExt.refl P a, by first | rfl | trivial⟩
    · simp only [hres, Bool.false_eq_true, ite_false]
      have hbin := hb.get hp
      simp only [hbin.1, ite_true]
      have hb' := hb.set q hbin
      by_cases h1 : vTrue (a.values.get! (watchLit (ws[p]'hp)).toNat) = true
      · simp only [h1, ite_true]
        exact propLoop_trace _ _ _ _ _ _ P _ _ _ _ _ _ _ _ _ hb'
      · simp only [h1, Bool.false_eq_true, ite_false]
        by_cases h2 : vFalse (a.values.get! (watchLit (ws[p]'hp)).toNat) = true
        · simp only [h2, ite_true]
          obtain ⟨i1, i2, i3, i4⟩ := propLoop_trace ignore beyond probing jump level notLit P _ (p + 1) (q + 1)
            a A d { s with conflictLit0 := notLit, conflictLit1 := watchLit (ws[p]'hp) } t (some .binConflict) hb'
          exact ⟨i1, i2, i3, i4⟩
        · simp only [h2, Bool.false_eq_true, ite_false]
          obtain ⟨i1, i2, i3, i4⟩ := propLoop_trace ignore beyond probing jump level notLit P _ (p + 1) (q + 1)
            (a.assign probing level true (watchLit (ws[p]'hp)) _) A d
            (if level == 0 then s.markFixedLiteral (watchLit (ws[p]'hp)) else s) _ r hb'
          refine ⟨i1, i2, (AsgExt.assign a probing level true hbin.2 _).trans i3, ?_⟩
          rw [i4]; split
          · exact (markFixedLiteral_same s _).level
          · rfl
  · simp only [hp, dite_false]; exact ⟨hb, by first | rfl | trivial, AsgExt.refl P a, by first | rfl | trivial⟩
termination_by ws.size - p
decreasing_by all_goals (simp_all [WVec.size_set!]; try omega)

/-- One propagated literal with binary watches only. -/
theorem propagateLiteral_trace (s : Solver) {n : Nat} {P : Lit → Prop} (hb : AllBinP s n P)
    (hd : s.delayed.size = 0) (ignore : Option Ref) (beyond : Bool) (lit : Lit) (hl : (NOT lit).toNat < n) :
    AllBinP (s.propagateLiteral ignore beyond lit).1 n P ∧
    (s.propagateLiteral ignore beyond lit).1.delayed.size = 0 ∧
    AsgExt P s.asg (s.propagateLiteral ignore beyond lit).1.asg ∧
    (s.propagateLiteral ignore beyond lit).1.level = s.level ∧
    ∀ i, n ≤ i → (s.propagateLiteral ignore beyond lit).1.watches[i]! = s.watches[i]! := by
  unfold propagateLiteral
  dsimp only
  have hws : WBinP s.watches[(NOT lit).toNat]! P := hb _ hl
  obtain ⟨b1, b2, b3, b4⟩ := propLoop_trace ignore beyond s.probing (s.options.jumpreasons != 0 && s.classification.bigbig)
    (s.asg.aLevel.get! (IDX lit).toNat) (NOT lit) P s.watches[(NOT lit).toNat]! 0 0 s.asg s.arena s.delayed
    { s with asg := {}, arena := {}, delayed := .empty, watches := #[] }
    (1 + cacheLines (UInt64.ofNat s.watches[(NOT lit).toNat]!.size)) none hws
  generalize propLoop ignore beyond s.probing (s.options.jumpreasons != 0 && s.classification.bigbig)
    (s.asg.aLevel.get! (IDX lit).toNat) (NOT lit) s.watches[(NOT lit).toNat]! 0 0 s.asg s.arena s.delayed
    { s with asg := {}, arena := {}, delayed := .empty, watches := #[] }
    (1 + cacheLines (UInt64.ofNat s.watches[(NOT lit).toNat]!.size)) none = R at b1 b2 b3 b4
  obtain ⟨ws, p, q, a, ar, dl, s', tk, res⟩ := R
  simp only at b1 b2 b3 b4 ⊢
  subst b2
  refine ⟨?_, by unfold U32Vec.clear; rw [U32Vec.size_shrink]; omega, b3, b4, fun i hi => ?_⟩
  rotate_left
  · show (watchLargeDelayedLoop s.delayed ((s.watches.set! (NOT lit).toNat WVec.empty).set! (NOT lit).toNat
      ((copyRest ws p q).1.shrink (copyRest ws p q).2)) 0)[i]! = _
    rw [watchLargeDelayedLoop_nil _ hd]
    have hne : (NOT lit).toNat ≠ i := by omega
    rw [Array.getElem!_set!_ne _ _ _ _ hne, Array.getElem!_set!_ne _ _ _ _ hne]
  have hc := copyRest_binP ws p q b1
  intro i hi
  show WBinP (watchLargeDelayedLoop s.delayed ((s.watches.set! (NOT lit).toNat WVec.empty).set! (NOT lit).toNat
    ((copyRest ws p q).1.shrink (copyRest ws p q).2)) 0)[i]! P
  rw [watchLargeDelayedLoop_nil _ hd]
  apply AllBinP.set _ _ (hc.shrink _) i hi
  apply AllBinP.set hb
  intro w hw; simp [WVec.empty] at hw

theorem propagateTrailLoop_trace (bound : Nat) (ignore : Option Ref) {n : Nat} (hn : n % 2 = 0) {P : Lit → Prop}
    (hP : ∀ x, P x → x.toNat < n) :
    ∀ (s : Solver) (i : Nat), AllBinP s n P → TrailV s.asg n → s.delayed.size = 0 →
      AllBinP (propagateTrailLoopG bound ignore s i).1 n P ∧ TrailV (propagateTrailLoopG bound ignore s i).1.asg n ∧
      (propagateTrailLoopG bound ignore s i).1.delayed.size = 0 ∧
      AsgExt P s.asg (propagateTrailLoopG bound ignore s i).1.asg ∧
      (propagateTrailLoopG bound ignore s i).1.level = s.level ∧
      ∀ j, n ≤ j → (propagateTrailLoopG bound ignore s i).1.watches[j]! = s.watches[j]! := by
  intro s i hb ht hd
  have htv : ∀ (a a' : Asg), TrailV a n → AsgExt P a a' → TrailV a' n := by
    intro a a' h ⟨ext, he, hp, _⟩ l hl
    rw [he] at hl
    rcases List.mem_append.mp hl with h' | h'
    · exact h l h'
    · exact hP l (hp l h')
  induction s, i using propagateTrailLoopG.induct bound ignore with
  | case1 s i hg lit s1 res hp hres =>
    have hl : (NOT lit).toNat < n := not_lt_even hn (trail_get_lt ht hg.1)
    obtain ⟨e1, e2, e3, e5, e6⟩ := propagateLiteral_trace s hb hd ignore false lit hl
    rw [propagateTrailLoopG, dite_eq_left hg]
    dsimp only
    rw [hp] at e1 e2 e3 e5 e6 ⊢
    simp only [hres, ite_true]
    exact ⟨e1, htv _ _ ht e3, e2, e3, e5, e6⟩
  | case2 s i hg lit s1 res hp hres ih =>
    have hl : (NOT lit).toNat < n := not_lt_even hn (trail_get_lt ht hg.1)
    obtain ⟨e1, e2, e3, e5, e6⟩ := propagateLiteral_trace s hb hd ignore false lit hl
    rw [propagateTrailLoopG, dite_eq_left hg]
    dsimp only
    rw [hp] at e1 e2 e3 e5 e6 ⊢
    simp only [hres, Bool.false_eq_true, ite_false]
    simp only at e1 e2 e3 e5 e6
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih e1 (htv _ _ ht e3) e2
    exact ⟨i1, i2, i3, e3.trans i4, i5.trans e5, fun j hj => (i6 j hj).trans (e6 j hj)⟩
  | case3 s i hg =>
    rw [propagateTrailLoopG, dite_eq_right hg]
    exact ⟨hb, ht, hd, AsgExt.refl P _, rfl, fun _ _ => rfl⟩

/-- Probing propagation without flushing with binary watches only: without a conflict the
  assignment grows by trail literals satisfying `P`; a conflict at the root makes the state
  inconsistent. -/
theorem probingPropagate_trace (s : Solver) {n : Nat} (hn : n % 2 = 0) {P : Lit → Prop}
    (hP : ∀ x, P x → x.toNat < n) (hb : AllBinP s n P) (ht : TrailV s.asg n) (hd : s.delayed.size = 0) :
    ((s.probingPropagateG none false).2 = none → AllBinP (s.probingPropagateG none false).1 n P ∧
      AsgExt P s.asg (s.probingPropagateG none false).1.asg ∧ (s.probingPropagateG none false).1.level = s.level ∧
      ∀ j, n ≤ j → (s.probingPropagateG none false).1.watches[j]! = s.watches[j]!) ∧
    ((s.probingPropagateG none false).2 ≠ none → s.level = 0 → (s.probingPropagateG none false).1.inconsistent = true) := by
  rw [pp_eq]
  obtain ⟨e1, -, -, e4, e5, e6⟩ := propagateTrailLoop_trace s.vars.toNat none hn hP { s with ticks := 0 } s.propagate
    hb ht hd
  generalize propagateTrailLoopG s.vars.toNat none { s with ticks := 0 } s.propagate = R at e1 e4 e5 e6
  obtain ⟨r1, rc, ri⟩ := R
  simp only at e1 e4 e5 e6
  unfold ppTail
  dsimp only
  refine ⟨fun hnone => ?_, fun hsome h0 => ?_⟩
  · subst hnone
    rw [uct_none_false]
    exact ⟨e1, e4, e5, e6⟩
  · obtain ⟨c, rfl⟩ := Option.ne_none_iff_exists'.mp hsome
    unfold updateConflictsAndTrail
    simp only
    rw [ite_eq_left (by simp [e5, h0])]

theorem learnedUnit_trace (s : Solver) {n : Nat} {P : Lit → Prop} (hb : AllBinP s n P) {x : Lit} (hx : P x) :
    AllBinP (s.learnedUnit x) n P ∧ AsgExt P s.asg (s.learnedUnit x).asg ∧
    (s.learnedUnit x).delayed = s.delayed ∧ (s.learnedUnit x).watches = s.watches := by
  refine ⟨?_, ?_, ?_, assign_watches _ _ _ _ _ _⟩
  · intro j hj; show WBinP (s.assign s.probing 0 false x UNIT_REASON).watches[j]! P
    rw [assign_watches]; exact hb j hj
  · show AsgExt P s.asg (s.assign s.probing 0 false x UNIT_REASON).asg
    rw [assign_asg_eq]; exact AsgExt.assign _ _ _ _ hx _
  · show (s.assign s.probing 0 false x UNIT_REASON).delayed = s.delayed
    unfold Solver.assign; split
    · exact (markFixedLiteral_same s _).delayed
    · rfl

/-- The units of `assign_and_propagate_units` with binary watches only: without inconsistency,
  the assignment grows by trail literals satisfying `P`. -/
theorem substituteUnitsLoop_trace (units : Array Lit) {n : Nat} (hn : n % 2 = 0) {P : Lit → Prop}
    (hP : ∀ x, P x → x.toNat < n) :
    ∀ i (s : Solver), AllBinP s n P → TrailV s.asg n → s.delayed.size = 0 → (∀ j < i, P units[j]!) →
      s.level = 0 → (substituteUnitsLoopG units i s).inconsistent = false →
      AllBinP (substituteUnitsLoopG units i s) n P ∧ AsgExt P s.asg (substituteUnitsLoopG units i s).asg ∧
      ∀ j, n ≤ j → (substituteUnitsLoopG units i s).watches[j]! = s.watches[j]! := by
  have htv : ∀ (a a' : Asg), TrailV a n → AsgExt P a a' → TrailV a' n := by
    intro a a' h ⟨ext, he, hp, _⟩ l hl
    rw [he] at hl
    rcases List.mem_append.mp hl with h' | h'
    · exact h l h'
    · exact hP l (hp l h')
  intro i
  induction i with
  | zero => intro s hb _ _ _ _ _; exact ⟨hb, AsgExt.refl P _, fun _ _ => rfl⟩
  | succ i ih =>
    intro s hb ht hd hu hl0 hinc
    rw [substituteUnitsLoopG] at hinc ⊢
    have hu' : ∀ j < i, P units[j]! := fun j hj => hu j (by omega)
    by_cases hi : s.inconsistent = true
    · rw [ite_eq_left hi] at hinc; rw [hinc] at hi; simp at hi
    rw [ite_eq_right hi] at hinc ⊢
    dsimp only at hinc ⊢
    split
    · rename_i h1; rw [ite_eq_left h1] at hinc; exact ih s hb ht hd hu' hl0 hinc
    · rename_i h1
      rw [ite_eq_right h1] at hinc
      split
      · rename_i h2; rw [ite_eq_left h2] at hinc; simp at hinc
      · rename_i h2
        rw [ite_eq_right h2] at hinc
        obtain ⟨l1, l2, l3, l4⟩ := learnedUnit_trace s hb (hu i (by omega))
        have hd1 : (s.learnedUnit units[i]!).delayed.size = 0 := by rw [l3]; exact hd
        have hl1 : (s.learnedUnit units[i]!).level = 0 := by rw [(learnedUnit_frame (s := s) units[i]!).1, hl0]
        obtain ⟨pn, ps⟩ := probingPropagate_trace _ hn hP l1 (htv _ _ ht l2) hd1
        by_cases hnone : ((s.learnedUnit units[i]!).probingPropagateG none false).2 = none
        · obtain ⟨p1, p2, p3, p4⟩ := pn hnone
          have hd2 : ((s.learnedUnit units[i]!).probingPropagateG none false).1.delayed.size = 0 :=
            (probingPropagate_arena _ hn (fun j hj w hw => ⟨(l1 j hj w hw).1, hP _ (l1 j hj w hw).2⟩)
              (htv _ _ ht l2) hd1 none false default).2.2.2.2
          obtain ⟨o1, o2, o3⟩ := ih _ p1 (htv _ _ (htv _ _ ht l2) p2) hd2 hu' (by rw [p3, hl1]) hinc
          exact ⟨o1, l2.trans (p2.trans o2), fun j hj => by rw [o3 j hj, p4 j hj, l4]⟩
        · exfalso
          have hi2 := ps hnone hl1
          have : substituteUnitsLoopG units i ((s.learnedUnit units[i]!).probingPropagateG none false).1 =
              ((s.learnedUnit units[i]!).probingPropagateG none false).1 := by
            cases i with
            | zero => rfl
            | succ i => rw [substituteUnitsLoopG, ite_eq_left hi2]
          rw [this, hi2] at hinc; simp at hinc

end Solver
end LeanKissat
