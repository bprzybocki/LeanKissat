import LeanKissat.Proofs.SubstDR
import LeanKissat.Proofs.ProbeRounds

/-!
# Propagation with binary watches only

During substitution the large clauses are not watched. Propagation then never reads the arena:
running it on the state with any other arena gives the same result (`probingPropagate_arena`).
-/

namespace LeanKissat
namespace Solver

/-- All words of `ws` from position `p` on are binary watches. -/
def BinFrom (ws : WVec) (p : Nat) : Prop := ∀ j, p ≤ j → j < ws.size → watchIsBinary ws[j]! = true

theorem wvec_getElem! (ws : WVec) (j : Nat) : ws[j]! = ws.data[j]! := by
  by_cases h : j < ws.size
  · rw [getElem!_pos ws j h, getElem!_pos ws.data j h]; rfl
  · rw [getElem!_neg ws j h, getElem!_neg ws.data j h]

theorem binFrom_set {ws : WVec} {p q : Nat} (hb : BinFrom ws p) (hp : p < ws.size) :
    BinFrom (ws.set! q (ws[p]'hp)) (p + 1) := by
  intro j hj1 hj2
  rw [WVec.size_set!] at hj2
  rw [wvec_getElem!]
  unfold WVec.set!
  have hj2' : j < ws.data.size := hj2
  rw [Array.set!_eq_setIfInBounds, getElem!_pos _ _ (by simp; exact hj2'), Array.getElem_setIfInBounds]
  split
  · have := hb p (Nat.le_refl _) hp; rw [wvec_getElem!, getElem!_pos ws.data p hp] at this; exact this
  · have := hb j (by omega) hj2; rw [wvec_getElem!, getElem!_pos ws.data j hj2'] at this; exact this

theorem propLoop_arena (ignore : Option Ref) (beyond probing jump : Bool) (level : UInt32) (notLit : Lit)
    (ws : WVec) (p q : Nat) (a : Asg) (A : Arena) (d : U32Vec) (s : Solver) (t : UInt64) (r : Option CRef)
    (hb : BinFrom ws p) (A' : Arena) :
    propLoop ignore beyond probing jump level notLit ws p q a A d s t r =
      { propLoop ignore beyond probing jump level notLit ws p q a A' d s t r with arena := A } := by
  rw [propLoop, propLoop]
  by_cases hp : p < ws.size
  · simp only [hp, dite_true]
    by_cases hres : (r.isSome && !beyond) = true
    · simp only [hres, ite_true]
    · simp only [hres, Bool.false_eq_true, ite_false]
      have hbin : watchIsBinary (ws[p]'hp) = true := by
        have := hb p (Nat.le_refl _) hp; rw [show ws[p]! = ws[p]'hp from getElem!_pos ws p hp] at this; exact this
      simp only [hbin, ite_true]
      by_cases h1 : vTrue (a.values.get! (watchLit (ws[p]'hp)).toNat) = true
      · simp only [h1, ite_true]
        exact propLoop_arena _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (binFrom_set hb hp) A'
      · simp only [h1, Bool.false_eq_true, ite_false]
        by_cases h2 : vFalse (a.values.get! (watchLit (ws[p]'hp)).toNat) = true
        · simp only [h2, ite_true]
          exact propLoop_arena _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (binFrom_set hb hp) A'
        · simp only [h2, Bool.false_eq_true, ite_false]
          exact propLoop_arena _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (binFrom_set hb hp) A'
  · simp only [hp, dite_false]
termination_by ws.size - p
decreasing_by all_goals (simp_all [WVec.size_set!]; try omega)

/-- All words of `ws` are binary watches of literals below `n`. -/
def WAllBin (ws : WVec) (n : Nat) : Prop := ∀ w ∈ ws.data.toList, watchIsBinary w = true ∧ (watchLit w).toNat < n

/-- The watch lists of the literals below `n` consist of binary watches of literals below `n`. -/
def AllBin (s : Solver) (n : Nat) : Prop := ∀ i : Nat, i < n → WAllBin s.watches[i]! n

/-- The trail literals are below `n`. -/
def TrailV (a : Asg) (n : Nat) : Prop := ∀ l ∈ a.trail.view, l.toNat < n

theorem WAllBin.binFrom {ws : WVec} {n : Nat} (h : WAllBin ws n) (p : Nat) : BinFrom ws p := by
  intro j _ hj
  rw [wvec_getElem!, getElem!_pos ws.data j hj]
  exact (h _ (Array.getElem_mem_toList hj)).1

theorem WAllBin.set {ws : WVec} {n : Nat} (h : WAllBin ws n) (q : Nat) {v : UInt32}
    (hv : watchIsBinary v = true ∧ (watchLit v).toNat < n) : WAllBin (ws.set! q v) n := by
  intro w hw
  unfold WVec.set! at hw
  rw [Array.toList_set!] at hw
  rcases List.mem_or_eq_of_mem_set hw with h' | h'
  · exact h w h'
  · rw [h']; exact hv

theorem WAllBin.get {ws : WVec} {n : Nat} (h : WAllBin ws n) {p : Nat} (hp : p < ws.size) :
    watchIsBinary (ws[p]'hp) = true ∧ (watchLit (ws[p]'hp)).toNat < n :=
  h _ (Array.getElem_mem_toList hp)

theorem TrailV.assign {a : Asg} {n : Nat} (h : TrailV a n) (probing : Bool) (level : UInt32) (binary : Bool)
    {lit : Lit} (hl : lit.toNat < n) (reason : UInt32) : TrailV (a.assign probing level binary lit reason) n := by
  intro l hl'
  rw [Asg.assign_trail_view] at hl'
  rcases List.mem_append.mp hl' with h' | h'
  · exact h l h'
  · simp at h'; rw [h']; exact hl

theorem propLoop_bin (ignore : Option Ref) (beyond probing jump : Bool) (level : UInt32) (notLit : Lit) (n : Nat)
    (ws : WVec) (p q : Nat) (a : Asg) (A : Arena) (d : U32Vec) (s : Solver) (t : UInt64) (r : Option CRef)
    (hb : WAllBin ws n) (ht : TrailV a n) :
    WAllBin (propLoop ignore beyond probing jump level notLit ws p q a A d s t r).ws n ∧
    (propLoop ignore beyond probing jump level notLit ws p q a A d s t r).delayed = d ∧
    TrailV (propLoop ignore beyond probing jump level notLit ws p q a A d s t r).a n := by
  rw [propLoop]
  by_cases hp : p < ws.size
  · simp only [hp, dite_true]
    by_cases hres : (r.isSome && !beyond) = true
    · simp only [hres, ite_true]; exact ⟨hb, trivial, ht⟩
    · simp only [hres, Bool.false_eq_true, ite_false]
      have hbin := hb.get hp
      simp only [hbin.1, ite_true]
      have hb' := hb.set q hbin
      by_cases h1 : vTrue (a.values.get! (watchLit (ws[p]'hp)).toNat) = true
      · simp only [h1, ite_true]
        exact propLoop_bin _ _ _ _ _ _ n _ _ _ _ _ _ _ _ _ hb' ht
      · simp only [h1, Bool.false_eq_true, ite_false]
        by_cases h2 : vFalse (a.values.get! (watchLit (ws[p]'hp)).toNat) = true
        · simp only [h2, ite_true]
          exact propLoop_bin _ _ _ _ _ _ n _ _ _ _ _ _ _ _ _ hb' ht
        · simp only [h2, Bool.false_eq_true, ite_false]
          exact propLoop_bin _ _ _ _ _ _ n _ _ _ _ _ _ _ _ _ hb' (ht.assign _ _ _ hbin.2 _)
  · simp only [hp, dite_false]; exact ⟨hb, trivial, ht⟩
termination_by ws.size - p
decreasing_by all_goals (simp_all [WVec.size_set!]; try omega)

theorem copyRest_bin {n : Nat} : ∀ (ws : WVec) (p q : Nat), WAllBin ws n → WAllBin (copyRest ws p q).1 n := by
  intro ws p q hb
  fun_induction copyRest ws p q with
  | case1 ws p q hp ih => exact ih (hb.set q (hb.get hp))
  | case2 => exact hb

theorem WAllBin.shrink {ws : WVec} {n : Nat} (h : WAllBin ws n) (k : Nat) : WAllBin (ws.shrink k) n := by
  intro w hw
  unfold WVec.shrink at hw
  rw [Array.toList_shrink] at hw
  exact h w (List.mem_of_mem_take hw)

theorem watchLargeDelayedLoop_nil (d : U32Vec) (hd : d.size = 0) (wss : Array WVec) :
    watchLargeDelayedLoop d wss 0 = wss := by
  rw [watchLargeDelayedLoop, dite_eq_right (by omega)]

theorem AllBin.set {wss : Array WVec} {n : Nat} (h : ∀ i : Nat, i < n → WAllBin wss[i]! n) (j : Nat) {ws : WVec}
    (hw : WAllBin ws n) : ∀ i : Nat, i < n → WAllBin (wss.set! j ws)[i]! n := by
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

/-- One propagated literal with binary watches only. -/
theorem propagateLiteral_arena (s : Solver) {n : Nat} (hb : AllBin s n) (ht : TrailV s.asg n)
    (hd : s.delayed.size = 0) (ignore : Option Ref) (beyond : Bool) (lit : Lit) (hl : (NOT lit).toNat < n)
    (A' : Arena) :
    (s.propagateLiteral ignore beyond lit).2 = ({ s with arena := A' }.propagateLiteral ignore beyond lit).2 ∧
    (s.propagateLiteral ignore beyond lit).1 =
      { ({ s with arena := A' }.propagateLiteral ignore beyond lit).1 with arena := s.arena } ∧
    AllBin (s.propagateLiteral ignore beyond lit).1 n ∧ TrailV (s.propagateLiteral ignore beyond lit).1.asg n ∧
    (s.propagateLiteral ignore beyond lit).1.delayed.size = 0 := by
  unfold propagateLiteral
  dsimp only
  have hws : WAllBin s.watches[(NOT lit).toNat]! n := hb _ hl
  rw [propLoop_arena _ _ _ _ _ _ _ 0 0 _ s.arena _ _ _ _ (hws.binFrom 0) A']
  obtain ⟨b1, b2, b3⟩ := propLoop_bin ignore beyond s.probing (s.options.jumpreasons != 0 && s.classification.bigbig)
    (s.asg.aLevel.get! (IDX lit).toNat) (NOT lit) n s.watches[(NOT lit).toNat]! 0 0 s.asg A' s.delayed
    { s with asg := {}, arena := {}, delayed := .empty, watches := #[] } (1 + cacheLines (UInt64.ofNat s.watches[(NOT lit).toNat]!.size)) none hws ht
  generalize propLoop ignore beyond s.probing (s.options.jumpreasons != 0 && s.classification.bigbig)
    (s.asg.aLevel.get! (IDX lit).toNat) (NOT lit) s.watches[(NOT lit).toNat]! 0 0 s.asg A' s.delayed
    { s with asg := {}, arena := {}, delayed := .empty, watches := #[] } (1 + cacheLines (UInt64.ofNat s.watches[(NOT lit).toNat]!.size)) none = R at b1 b2 b3
  obtain ⟨ws, p, q, a, ar, dl, s', tk, res⟩ := R
  simp only at b1 b2 b3 ⊢
  subst b2
  refine ⟨trivial, trivial, ?_, b3, by unfold U32Vec.clear; rw [U32Vec.size_shrink]; omega⟩
  have hc := copyRest_bin ws p q b1
  intro i hi
  show WAllBin (watchLargeDelayedLoop s.delayed ((s.watches.set! (NOT lit).toNat WVec.empty).set! (NOT lit).toNat
    ((copyRest ws p q).1.shrink (copyRest ws p q).2)) 0)[i]! n
  rw [watchLargeDelayedLoop_nil _ hd]
  apply AllBin.set _ _ (hc.shrink _) i hi
  apply AllBin.set hb
  intro w hw; simp [WVec.empty] at hw

theorem upd_arena_self {x : Solver} {A : Arena} (h : x.arena = A) : { x with arena := A } = x := by
  cases x; simp only at h; subst h; rfl

theorem upd_arena_twice (x : Solver) (A B : Arena) : { { x with arena := A } with arena := B } = { x with arena := B } := rfl

theorem trail_get_lt {a : Asg} {n : Nat} (ht : TrailV a n) {i : Nat} (hi : i < a.trail.size) :
    (a.trail.get! i).toNat < n := ht _ (U32Vec.get!_mem_view _ _ hi)

theorem propagateTrailLoop_arena (bound : Nat) (ignore : Option Ref) {n : Nat} (hn : n % 2 = 0) :
    ∀ (s : Solver) (i : Nat), AllBin s n → TrailV s.asg n → s.delayed.size = 0 → ∀ A',
      (propagateTrailLoopG bound ignore s i).2 = (propagateTrailLoopG bound ignore { s with arena := A' } i).2 ∧
      (propagateTrailLoopG bound ignore s i).1 =
        { (propagateTrailLoopG bound ignore { s with arena := A' } i).1 with arena := s.arena } ∧
      (propagateTrailLoopG bound ignore s i).2.2 = (propagateTrailLoopG bound ignore { s with arena := A' } i).2.2 ∧
      AllBin (propagateTrailLoopG bound ignore s i).1 n ∧ TrailV (propagateTrailLoopG bound ignore s i).1.asg n ∧
      (propagateTrailLoopG bound ignore s i).1.delayed.size = 0 := by
  intro s i hb ht hd A'
  induction s, i using propagateTrailLoopG.induct bound ignore with
  | case1 s i hg lit s1 res hp hres =>
    have hl : (NOT lit).toNat < n := not_lt_even hn (trail_get_lt ht hg.1)
    obtain ⟨e1, e2, e3, e4, e5⟩ := propagateLiteral_arena s hb ht hd ignore false lit hl A'
    rw [propagateTrailLoopG, dite_eq_left hg, propagateTrailLoopG, dite_eq_left (by exact hg)]
    dsimp only
    rw [hp] at e1 e2 e3 e4 e5
    have hp' : ({ s with arena := A' } : Solver).asg.trail.get! i = lit := rfl
    rw [hp']
    generalize hq : { s with arena := A' }.propagateLiteral ignore false lit = Q at e1 e2
    obtain ⟨q1, q2⟩ := Q
    simp only at e1 e2 ⊢
    subst e1
    rw [hp]; simp only [hres, ite_true]
    exact ⟨trivial, e2, trivial, e3, e4, e5⟩
  | case2 s i hg lit s1 res hp hres ih =>
    have hl : (NOT lit).toNat < n := not_lt_even hn (trail_get_lt ht hg.1)
    obtain ⟨e1, e2, e3, e4, e5⟩ := propagateLiteral_arena s hb ht hd ignore false lit hl A'
    rw [propagateTrailLoopG, dite_eq_left hg, propagateTrailLoopG, dite_eq_left (by exact hg)]
    dsimp only
    rw [hp] at e1 e2 e3 e4 e5
    have hp' : ({ s with arena := A' } : Solver).asg.trail.get! i = lit := rfl
    rw [hp']
    have ha : ({ s with arena := A' }.propagateLiteral ignore false lit).1.arena = A' := by
      have := (propagateLiteral_arena { s with arena := A' } hb ht hd ignore false lit hl A').2.1
      rw [this]
    generalize hq : { s with arena := A' }.propagateLiteral ignore false lit = Q at e1 e2 ha
    obtain ⟨q1, q2⟩ := Q
    simp only at e1 e2 ha ⊢
    subst e1
    rw [hp]; simp only [hres, Bool.false_eq_true, ite_false]
    simp only at e2 e3 e4 e5
    have hq1 : { s1 with arena := A' } = q1 := by rw [e2, upd_arena_twice, upd_arena_self ha]
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih e3 e4 e5
    rw [hq1] at i1 i2 i3
    refine ⟨i1, ?_, i3, i4, i5, i6⟩
    rw [i2, e2]
  | case3 s i hg =>
    rw [propagateTrailLoopG, dite_eq_right hg, propagateTrailLoopG, dite_eq_right (by exact hg)]
    exact ⟨rfl, rfl, rfl, hb, ht, hd⟩

theorem uct_arena (X : Solver) (A : Arena) (c : Option CRef) (fl cc : Bool) :
    ({ X with arena := A }.updateConflictsAndTrail c fl cc) = { X.updateConflictsAndTrail c fl cc with arena := A } := by
  unfold updateConflictsAndTrail flushTrail
  cases c <;> dsimp only <;> repeat' split
  all_goals rfl

/-- The tail of `probingPropagateG` after the loop. -/
def ppTail (saved : Nat) (flush : Bool) (r : Solver × Option CRef × Nat) : Solver × Option CRef :=
  let (s, conflict, i) := r
  let propagated := UInt64.ofNat (i - saved)
  let s := { s with propagate := i }
  let t := s.ticks
  let s := ADD! s propagations propagated
  let s := ADD! s probing_ticks t
  let s := s.updateConflictsAndTrail conflict flush false
  (s, conflict)

theorem pp_eq (s : Solver) (ignore : Option Ref) (flush : Bool) :
    s.probingPropagateG ignore flush =
      ppTail s.propagate flush (propagateTrailLoopG s.vars.toNat ignore { s with ticks := 0 } s.propagate) := rfl

theorem ppTail_arena (saved : Nat) (flush : Bool) (X : Solver) (c : Option CRef) (i : Nat) (A : Arena) :
    ppTail saved flush ({ X with arena := A }, c, i) = ({ (ppTail saved flush (X, c, i)).1 with arena := A }, c) := by
  unfold ppTail; dsimp only
  rw [← uct_arena]

/-- Probing propagation with binary watches only does not depend on the arena. -/
theorem probingPropagate_arena (s : Solver) {n : Nat} (hn : n % 2 = 0) (hb : AllBin s n) (ht : TrailV s.asg n)
    (hd : s.delayed.size = 0) (ignore : Option Ref) (flush : Bool) (A' : Arena) :
    (s.probingPropagateG ignore flush).2 = ({ s with arena := A' }.probingPropagateG ignore flush).2 ∧
    (s.probingPropagateG ignore flush).1 = { ({ s with arena := A' }.probingPropagateG ignore flush).1 with arena := s.arena } ∧
    AllBin (s.probingPropagateG ignore flush).1 n ∧ TrailV (s.probingPropagateG ignore flush).1.asg n ∧
    (s.probingPropagateG ignore flush).1.delayed.size = 0 := by
  rw [pp_eq, pp_eq]
  have h0 : ({ { s with arena := A' } with ticks := 0 } : Solver) = { { s with ticks := 0 } with arena := A' } := rfl
  rw [h0]
  obtain ⟨e1, e2, e3, e4, e6, e5⟩ := propagateTrailLoop_arena s.vars.toNat ignore hn { s with ticks := 0 } s.propagate hb ht hd A'
  have hv : ({ s with arena := A' } : Solver).vars = s.vars := rfl
  have hp : ({ s with arena := A' } : Solver).propagate = s.propagate := rfl
  rw [hv, hp]
  generalize propagateTrailLoopG s.vars.toNat ignore { { s with ticks := 0 } with arena := A' } s.propagate = R at e1 e2 e3
  obtain ⟨r1, rc, ri⟩ := R
  generalize propagateTrailLoopG s.vars.toNat ignore { s with ticks := 0 } s.propagate = L at e1 e2 e3 e4 e5 e6
  obtain ⟨l1, lc, li⟩ := L
  simp only [Prod.mk.injEq] at e1 e2 e3 e4 e5 e6
  obtain ⟨rfl, rfl⟩ := e1
  have hw : ∀ (X : Solver) (c : Option CRef) (j : Nat), (ppTail s.propagate flush (X, c, j)).1.watches = X.watches ∧
      (ppTail s.propagate flush (X, c, j)).1.delayed = X.delayed ∧
      (TrailV X.asg n → TrailV (ppTail s.propagate flush (X, c, j)).1.asg n) := by
    intro X c j; unfold ppTail updateConflictsAndTrail flushTrail; cases c <;> dsimp only <;> repeat' split
    all_goals first
      | exact ⟨rfl, rfl, id⟩
      | exact ⟨rfl, rfl, fun _ l hl => by simp [U32Vec.clear, U32Vec.view_shrink] at hl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e2, ppTail_arena]; try rfl
  · rw [e2, ppTail_arena]
  · intro i hi; rw [(hw _ _ _).1]; exact e4 i hi
  · exact (hw _ _ _).2.2 e6
  · rw [(hw _ _ _).2.1]; exact e5

/-! ### Probing propagation without flushing -/

theorem uct_none_false (X : Solver) : X.updateConflictsAndTrail none false false = X := by
  unfold updateConflictsAndTrail; simp

theorem uct_some_flush (X : Solver) (c : CRef) (f1 f2 : Bool) :
    X.updateConflictsAndTrail (some c) f1 false = X.updateConflictsAndTrail (some c) f2 false := rfl

theorem pp_some_flush (s : Solver) (ignore : Option Ref) (c : CRef)
    (h : (propagateTrailLoopG s.vars.toNat ignore { s with ticks := 0 } s.propagate).2.1 = some c) :
    s.probingPropagateG ignore false = s.probingPropagateG ignore true := by
  rw [pp_eq, pp_eq]
  generalize propagateTrailLoopG s.vars.toNat ignore { s with ticks := 0 } s.propagate = R at h
  obtain ⟨r1, rc, ri⟩ := R
  simp only at h; subst h
  rfl

/-- `kissat_probing_propagate (solver, 0, false)` at the root keeps the search invariants (without
  flushing the trail), or finds the formula unsatisfiable. -/
theorem ppNF_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) (hl : s.level = 0) :
    ((s.probingPropagateG none false).2 = none → SearchInv Φ (s.probingPropagateG none false).1 ∧
      (s.probingPropagateG none false).1.propagate = (s.probingPropagateG none false).1.trailL.length ∧
      IMono s (s.probingPropagateG none false).1 ∧ (s.probingPropagateG none false).1.level = 0 ∧
      (s.probingPropagateG none false).1.vars = s.vars ∧
      (s.probingPropagateG none false).1.outOfResources = s.outOfResources ∧
      (s.probingPropagateG none false).1.inconsistent = s.inconsistent ∧
      NSame s.flags s.asg (s.probingPropagateG none false).1.flags (s.probingPropagateG none false).1.asg s.vars.toNat ∧
      (∀ a b, (s.probingPropagateG none false).1.BinWatched a b ↔ s.BinWatched a b) ∧
      (s.probingPropagateG none false).1.exportMap = s.exportMap) ∧
    ((s.probingPropagateG none false).2 ≠ none → (s.probingPropagateG none false).1.inconsistent = true ∧
      (¬ ∃ β, Φ β) ∧ (s.probingPropagateG none false).1.level = 0) := by
  have hs1 : SInv Φ { s with ticks := 0 } :=
    Same.sinv (t := { s with ticks := 0 }) (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h.inv
  have L := searchPropagateLoop_spec (Φ := Φ) s.vars.toNat { s with ticks := 0 } s.propagate hs1 rfl
    (Nat.le_refl _) h.inv.levelOK.propLe h.invS
  have Lz := searchPropagateLoop_sz (Φ := Φ) s.vars.toNat { s with ticks := 0 } s.propagate hs1 rfl
    (Nat.le_refl _) h.inv.levelOK.propLe h.invS
  have hpe := pp_eq s none false
  rw [propagateTrailLoopG_none] at hpe
  have hsome := fun c (hc : (searchPropagateLoopG s.vars.toNat { s with ticks := 0 } s.propagate).2.1 = some c) =>
    pp_some_flush s none c (by rw [propagateTrailLoopG_none]; exact hc)
  generalize hR : searchPropagateLoopG s.vars.toNat { s with ticks := 0 } s.propagate = R at L Lz hpe hsome
  obtain ⟨s2, conflict, i⟩ := R
  obtain ⟨h1, hfr, hbits, -, hdb, ⟨ext, hext⟩, hge, hnone, hact, -⟩ := L
  simp only at h1 hfr hbits hdb hext hge hnone hact hsome Lz
  cases conflict with
  | none =>
    obtain ⟨hi, hinvi⟩ := hnone rfl
    have hX : ∃ X, s.probingPropagateG none false = (X, none) ∧ Same X { s2 with propagate := i } ∧
        Frame X { s2 with propagate := i } ∧ X.flags = s2.flags ∧ X.queue = s2.queue ∧ X.scores = s2.scores ∧
        X.stable = s2.stable ∧ X.units = s2.units ∧ X.asg = s2.asg ∧ SzMono X s2 := by
      rw [hpe]; unfold ppTail; dsimp only; rw [uct_none_false]
      exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by constructor <;> rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
    obtain ⟨X, hXe, hXS, hXF, hXf, hXq, hXh, hXst, hXu, hXa, hXz⟩ := hX
    rw [hXe]
    refine ⟨fun _ => ?_, fun h' => absurd rfl h'⟩
    have hi' : i = s2.trailL.length := hi
    have hs2p : SInv Φ { s2 with propagate := i } := h1.setProp (by rw [hfr.propagate]; exact hge) (by omega)
    have hXi : SInv Φ X := hXS.sinv hs2p
    have hXp : X.propagate = i := hXS.propagate
    have hXtr : X.trailL = s2.trailL := by unfold trailL; rw [hXa]
    have hdbX : ∀ c, X.InDB c ↔ s2.InDB c := fun c => (hXS.inDB c)
    have hact1 : ActInv ({ s with ticks := 0 } : Solver) := ActInv.of_key (s := s) rfl h.act
    have hact2 : ActInv s2 := hact1.of_step hact hfr.vars hdb hfr.extend hfr.importLit hfr.importBits
    have hactX : ActInv X := hact2.of_key (by
      unfold actKey unitsKey
      rw [hXf, hXa, hXq, hXh, hXst, hXu, hXF.vars, hXF.importLit, hXF.importBits, hXF.exportMap, hXF.extend]
      congr 1; simp only [Prod.mk.injEq, true_and]; exact ⟨funext fun c => propext (hdbX c), trivial⟩)
    have hxX : XInv X := by
      have e1 := probingPropagate_lkey s none false
      rw [hXe] at e1
      have e2 := searchPropagateLoop_li s.vars.toNat { s with ticks := 0 } s.propagate
      rw [hR] at e2
      have x1 : XInv s2 := (h.x.congr (s := s) (t := { s with ticks := 0 }) rfl rfl rfl).of_dbrel hdb e2
      exact (x1.congr (s := s2) (t := { s2 with propagate := i }) rfl rfl rfl).congr hXS.arena hXS.watches (e1.trans e2.symm)
    refine ⟨⟨hXi, fun c hc => ?_, clean_of_bits (by rw [hXa]; exact hbits) h.clean,
      by rw [hXF.clause, hfr.clause]; exact h.clauseEmpty,
      fun e => h.incons (by rw [hXF.inconsistent, hfr.inconsistent] at e; exact e),
      by rw [hXF.watching, hfr.watching]; exact h.watching,
      h.imp.congr (by rw [hXF.importLit, hfr.importLit]) (by rw [hXF.importBits, hfr.importBits])
        (by rw [hXF.vars, hfr.vars]) (by rw [hXF.exportMap, hfr.exportMap]) (by rw [hXF.extend, hfr.extend])
        (by rw [hXF.extended, hfr.extended]) (by rw [hXF.eliminated, hfr.eliminated])
        (by rw [hXF.etrail, hfr.etrail]) (by rw [hXF.options, hfr.options]),
      h.marks.congr (by rw [hXF.marks, hfr.marks]) (by rw [hXF.vars, hfr.vars]),
      h.ll.congr (by rw [hXF.lastLearned, hfr.lastLearned])
        (by unfold refsL; rw [hXS.arena]; exact hdb.refs), hactX, hxX,
      by rw [hXF.levels, hfr.levels]; exact h.levelsEmpty, by rw [hXF.shrinkable, hfr.shrinkable]; exact h.shrinkEmpty, by rw [hXF.analyzed, hfr.analyzed]; exact h.anaEmpty,
      h.cap.mono (hXz.trans (Lz.trans (SzMono.of_eq (t := { s with ticks := 0 }) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)))
        (by rw [hXF.vars, hfr.vars])⟩, by rw [hXp, hXtr, hi'], ?_,
      by rw [hXF.level, hfr.level]; exact hl, by rw [hXF.vars, hfr.vars], by rw [hXF.outOfResources, hfr.outOfResources],
      by rw [hXF.inconsistent, hfr.inconsistent], ?_, fun a b => ?_, by rw [hXF.exportMap, hfr.exportMap]⟩
    · unfold InvS; rw [hXp, invSAt_congr hXa (by rw [hXF.frameTrail])]
      exact hinvi c ((hdbX c).mp hc)
    · refine ⟨(IrrMono.of_eq (s := s) (t := { s with ticks := 0 }) rfl rfl rfl).trans
        (hdb.irrMono.trans (IrrMono.of_eq hXa hXS.arena hXS.watches)), ?_⟩
      exact ⟨by rw [hXF.importLit, hfr.importLit], by rw [hXF.importBits, hfr.importBits],
        by rw [hXF.extend, hfr.extend]⟩
    · intro v hv
      have hN := (hact hact1.db hact1.core hact1.dec hact1.units).2.1
      rw [hXf, hXa]; exact hN v hv
    · have e : X.BinWatched a b ↔ s2.BinWatched a b := by
        unfold BinWatched entries watchesOf; rw [hXS.watches]
      exact e.trans (hdb.bins a b)
  | some c =>
    have he := hsome c rfl
    have h2 : (s.probingPropagateG none false).2 = some c := by rw [hpe]; rfl
    rw [he] at h2 ⊢
    obtain ⟨-, p2, -, -, -, p6⟩ := probingProp_root h hl
    exact ⟨fun h' => by rw [h2] at h'; simp at h', fun h' => ⟨(p6 h').1, (p6 h').2, p2⟩⟩

/-! ### The units of substitution -/

theorem vneg_val {s : Solver} (hc : s.Core) (l : Lit) : vNeg (s.value l) = true ↔ s.IsFalse l := by
  unfold value IsFalse
  rcases hc.domain l.toNat with e | e | e <;> rw [e] <;> decide

theorem vpos_val {s : Solver} (hc : s.Core) (l : Lit) : vPos (s.value l) = true ↔ s.IsTrue l := by
  unfold value IsTrue
  rcases hc.domain l.toNat with e | e | e <;> rw [e] <;> decide

/-- A false implied literal at the root: the formula is unsatisfiable. -/
theorem unsat_of_false_implied {Φ : (Nat → Bool) → Prop} {s : Solver} (hS : SearchInv Φ s) (hl : s.level = 0)
    {x : Lit} (hi : Implied Φ [x]) (hf : s.IsFalse x) : ¬ ∃ β, Φ β := by
  have hc := hS.inv.core
  have ht : s.IsTrue (NOT x) := (hc.valCons (NOT x)).1.mpr (by rw [NOT_NOT]; exact hf)
  have hlv : s.lvl (NOT x) = 0 := by have := hS.inv.levelOK.trueLe _ ht; rw [hl] at this; simpa using this
  have h2 := hS.inv.roots _ ht hlv
  rintro ⟨β, hβ⟩
  obtain ⟨y, hy, hv⟩ := hi β hβ
  obtain ⟨z, hz, hv'⟩ := h2 β hβ
  simp at hy hz; subst hy hz
  rw [litVal_NOT, hv] at hv'; simp at hv'

/-- The facts on the units of `assign_and_propagate_units`: implied literals of variables that are
  not never-activated. -/
def UnitsOK' (Φ : (Nat → Bool) → Prop) (s : Solver) (units : Array Lit) (i : Nat) : Prop :=
  ∀ j < i, Implied Φ [units[j]!] ∧ s.ValidLit units[j]! ∧ nvF s.flags s.asg (IDX units[j]!).toNat = false

theorem learnedUnit_exp (s : Solver) (x : Lit) : (s.learnedUnit x).exportMap = s.exportMap := by
  have hana := assign_anaSide s s.probing 0 false x UNIT_REASON
  simp only [anaSide, Prod.mk.injEq] at hana
  exact hana.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem substituteUnitsLoop_spec {Φ : (Nat → Bool) → Prop} (units : Array Lit) :
    ∀ i s, SearchInv Φ s → s.level = 0 → s.propagate = s.trailL.length → UnitsOK' Φ s units i →
      let r := substituteUnitsLoopG units i s
      (r.inconsistent = true → (¬ ∃ β, Φ β) ∧ r.level = 0) ∧
      (r.inconsistent = false → SearchInv Φ r ∧ r.propagate = r.trailL.length ∧ IMono s r ∧ r.level = 0 ∧
        r.vars = s.vars ∧ r.outOfResources = s.outOfResources ∧ NSame s.flags s.asg r.flags r.asg s.vars.toNat ∧
        (∀ a b, r.BinWatched a b ↔ s.BinWatched a b) ∧ (∀ j < i, r.RootTrue units[j]!) ∧
        r.exportMap = s.exportMap) := by
  intro i
  induction i with
  | zero =>
    intro s hS hl hp _
    exact ⟨fun h => ⟨hS.incons h, hl⟩, fun _ => ⟨hS, hp, IMono.refl s, hl, rfl, rfl, fun _ _ => rfl, fun _ _ => Iff.rfl,
      fun j hj => absurd hj (Nat.not_lt_zero _), rfl⟩⟩
  | succ i ih =>
    intro s hS hl hp hU
    rw [substituteUnitsLoopG]
    cases hinc : s.inconsistent
    · rw [ite_eq_right (by simp)]
      dsimp only
      obtain ⟨u1, u2, u3⟩ := hU i (Nat.lt_succ_self _)
      have hU' : UnitsOK' Φ s units i := fun j hj => hU j (by omega)
      have hc := hS.inv.core
      have hroot : ∀ x, s.IsTrue x → s.RootTrue x := fun x hx =>
        ⟨hx, by have := hS.inv.levelOK.trueLe x hx; rw [hl] at this; simpa using this⟩
      split
      · rename_i hpos
        obtain ⟨o1, o2⟩ := ih s hS hl hp hU'
        refine ⟨o1, fun hc' => ?_⟩
        obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩ := o2 hc'
        refine ⟨w1, w2, w3, w4, w5, w6, w7, w8, fun j hj => ?_, w10⟩
        by_cases hji : j = i
        · subst hji; exact w3.mono.roots _ (hroot _ ((vpos_val hc _).mp hpos))
        · exact w9 j (by omega)
      · rename_i hpos
        split
        · rename_i hneg
          have hf : s.IsFalse units[i]! := (vneg_val hc _).mp hneg
          exact ⟨fun _ => ⟨unsat_of_false_implied hS hl u1 hf, hl⟩, fun h => by simp at h⟩
        · rename_i hneg
          have hun : ¬ s.IsTrue units[i]! ∧ ¬ s.IsFalse units[i]! :=
            ⟨fun h => hpos ((vpos_val hc _).mpr h), fun h => hneg ((vneg_val hc _).mpr h)⟩
          obtain ⟨l1, l2⟩ := learnedUnit_spec hS u2 hun u3 u1
          obtain ⟨f1, f2, f3, f4⟩ := learnedUnit_frame (s := s) units[i]!
          obtain ⟨p1, p2⟩ := ppNF_spec l1 (by rw [f1, hl])
          have hN1 : NSame s.flags s.asg (s.learnedUnit units[i]!).flags (s.learnedUnit units[i]!).asg s.vars.toNat :=
            (actF_solverAssign hS.act.core hc u2 hun u3 s.probing 0 false UNIT_REASON).2
          generalize hR : (s.learnedUnit units[i]!).probingPropagateG none false = R at p1 p2
          obtain ⟨r, c⟩ := R
          simp only at p1 p2 ⊢
          cases c with
          | some c =>
            obtain ⟨q1, q2, q3⟩ := p2 (by simp)
            have hloop : substituteUnitsLoopG units i r = r := by
              cases i with
              | zero => rfl
              | succ i => rw [substituteUnitsLoopG, ite_eq_left q1]
            rw [hloop]
            exact ⟨fun _ => ⟨q2, q3⟩, fun h => by rw [q1] at h; simp at h⟩
          | none =>
            obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := p1 rfl
            have hvr : r.vars = s.vars := by rw [q5, f2]
            have hU2 : UnitsOK' Φ r units i := by
              intro j hj
              obtain ⟨a1, a2, a3⟩ := hU' j hj
              refine ⟨a1, ?_, ?_⟩
              · unfold ValidLit at a2 ⊢; rw [hvr]; exact a2
              · have hv : (IDX units[j]!).toNat < s.vars.toNat := a2
                rw [q8 _ (by rw [f2]; exact hv), hN1 _ hv]; exact a3
            obtain ⟨o1, o2⟩ := ih r q1 q4 q2 hU2
            refine ⟨o1, fun hc' => ?_⟩
            obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩ := o2 hc'
            refine ⟨w1, w2, l2.trans (q3.trans w3), w4, by rw [w5, hvr], by rw [w6, q6, f3], fun v hv => ?_,
              fun a b => (w8 a b).trans ((q9 a b).trans ?_), fun j hj => ?_,
              by rw [w10, q10]; exact learnedUnit_exp s units[i]!⟩
            · rw [w7 v (by rw [hvr]; exact hv), q8 v (by rw [f2]; exact hv), hN1 v hv]
            · show (s.assign s.probing 0 false units[i]! UNIT_REASON).BinWatched a b ↔ _
              unfold BinWatched entries watchesOf; rw [assign_watches]
            · by_cases hji : j = i
              · subst hji
                have hT : (s.learnedUnit units[j]!).IsTrue units[j]! := by
                  show (s.assign s.probing 0 false units[j]! UNIT_REASON).IsTrue units[j]!
                  unfold IsTrue; rw [assign_asg_eq]
                  exact (assign_isTrue (s := s) (probing := s.probing) (level := 0) (binary := false)
                    (reason := UNIT_REASON) hc.sizes u2 units[j]!).mpr (Or.inl rfl)
                have hR1 : (s.learnedUnit units[j]!).RootTrue units[j]! :=
                  ⟨hT, by have := l1.inv.levelOK.trueLe _ hT; rw [f1, hl] at this; simpa using this⟩
                exact w3.mono.roots _ (q3.mono.roots _ hR1)
              · exact w9 j (by omega)
    · rw [ite_eq_left (by simp)]
      exact ⟨fun _ => ⟨hS.incons hinc, hl⟩, fun h => by rw [hinc] at h; simp at h⟩

/-! ### Units with binary watches only -/

theorem deactivate_arena (s : Solver) (idx : UInt32) (A : Arena) :
    ({ s with arena := A } : Solver).deactivateVariable idx = { s.deactivateVariable idx with arena := A } := by
  unfold deactivateVariable
  dsimp only
  split <;> rename_i h1 <;> split <;> rename_i h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1
theorem markFixed_arena (s : Solver) (x : Lit) (A : Arena) :
    ({ s with arena := A } : Solver).markFixedLiteral x = { s.markFixedLiteral x with arena := A } := by
  unfold markFixedLiteral
  dsimp only
  have := deactivate_arena (s.setVarFlag (IDX x) VarFlags.fixed true) (IDX x) A
  rw [show (({ s with arena := A } : Solver).setVarFlag (IDX x) VarFlags.fixed true) =
    { s.setVarFlag (IDX x) VarFlags.fixed true with arena := A } from rfl, this]
  rfl
theorem learnedUnit_arena (s : Solver) (x : Lit) (A : Arena) :
    ({ s with arena := A } : Solver).learnedUnit x = { s.learnedUnit x with arena := A } := by
  unfold learnedUnit assignUnit assign
  dsimp only
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [markFixed_arena]

theorem substituteUnitsLoop_arena (units : Array Lit) {n : Nat} (hn : n % 2 = 0) :
    ∀ i (s : Solver), AllBin s n → TrailV s.asg n → s.delayed.size = 0 → (∀ j < i, units[j]!.toNat < n) → ∀ A',
      substituteUnitsLoopG units i s = { substituteUnitsLoopG units i { s with arena := A' } with arena := s.arena } ∧
      AllBin (substituteUnitsLoopG units i s) n ∧ TrailV (substituteUnitsLoopG units i s).asg n ∧
      (substituteUnitsLoopG units i s).delayed.size = 0 := by
  intro i
  induction i with
  | zero => intro s hb ht hd _ A'; exact ⟨(upd_arena_self (A := s.arena) rfl).symm, hb, ht, hd⟩
  | succ i ih =>
    intro s hb ht hd hu A'
    rw [substituteUnitsLoopG, substituteUnitsLoopG]
    have hi : ({ s with arena := A' } : Solver).inconsistent = s.inconsistent := rfl
    have hv : ∀ u, ({ s with arena := A' } : Solver).value u = s.value u := fun _ => rfl
    rw [hi]
    by_cases hinc : s.inconsistent = true
    · rw [ite_eq_left hinc, ite_eq_left hinc]
      exact ⟨(upd_arena_self (A := s.arena) rfl).symm, hb, ht, hd⟩
    · rw [ite_eq_right hinc, ite_eq_right hinc]
      dsimp only
      rw [hv]
      have hu' : ∀ j < i, units[j]!.toNat < n := fun j hj => hu j (by omega)
      split
      · exact ih s hb ht hd hu' A'
      · split
        · exact ⟨rfl, hb, ht, hd⟩
        · rw [learnedUnit_arena s units[i]! A']
          have hbL : AllBin (s.learnedUnit units[i]!) n := by
            intro j hj; show WAllBin (s.assign s.probing 0 false units[i]! UNIT_REASON).watches[j]! n
            rw [assign_watches]; exact hb j hj
          have htL : TrailV (s.learnedUnit units[i]!).asg n := by
            show TrailV (s.assign s.probing 0 false units[i]! UNIT_REASON).asg n
            rw [assign_asg_eq]; exact ht.assign _ _ _ (hu i (by omega)) _
          have hdL : (s.learnedUnit units[i]!).delayed.size = 0 := by
            show (s.assign s.probing 0 false units[i]! UNIT_REASON).delayed.size = 0
            unfold Solver.assign; split
            · rw [show (s.markFixedLiteral units[i]!).delayed = s.delayed from (markFixedLiteral_same s _).delayed]; exact hd
            · exact hd
          obtain ⟨q1, q2, q3, q4, q5⟩ := probingPropagate_arena (s.learnedUnit units[i]!) hn hbL htL hdL none false A'
          have har : ({ s.learnedUnit units[i]! with arena := A' }.probingPropagateG none false).1.arena = A' := by
            have := (probingPropagate_arena { s.learnedUnit units[i]! with arena := A' } hn hbL htL hdL none false A').2.1
            rw [this]
          obtain ⟨o1, o2, o3, o4⟩ := ih _ q3 q4 q5 hu' A'
          refine ⟨?_, o2, o3, o4⟩
          rw [o1, q2, upd_arena_twice, upd_arena_self har]
          have hLa : (s.learnedUnit units[i]!).arena = s.arena := assign_arena _ _ _ _ _ _
          have key : ∀ (Y : Solver) (Z : Arena), Z = s.arena → ({ Y with arena := Z } : Solver) = { Y with arena := s.arena } := by
            intro Y Z hZ; subst hZ; rfl
          exact key _ _ hLa

end Solver
end LeanKissat
