import LeanKissat.Proofs.CongInv

/-!
# Congruence closure: units, binary clauses and merging during propagation

During the propagation phase (sparse mode at the root, `WIE`) the closure learns units
(`learn_congruence_unit`), adds binary clauses (`add_binary_clause`) and merges classes
(`merge_literals`).

* `reprVal`: at a propagated consistent state a literal and its representative have the same value
  (the two binary clauses of every link are in the database up to root literals). This proves the
  assertion of `merge_literals` that the representatives are unassigned.
* `addBinW_spec` needs that the two literals are not both false: this is the assertion of
  `add_binary_clause` that both literals are unassigned after the unit checks.

The primitives also run on states whose `marks` and `analyzed` are in use by the caller
(`find_units`, `find_equivalences`): they do not touch these fields. The proofs run the
primitives on the state with the caller's scratch fields replaced (`scrSet`), which commutes with
every primitive, and on the plain state of the invariant.
-/

namespace LeanKissat
namespace Solver

/-- The solver with the scratch fields replaced. -/
def scrSet (M : ByteArray) (A : U32Vec) (T : Bool) (x : Solver) : Solver :=
  { x with marks := M, analyzed := A, terminationFlagged := T }

theorem scrSet_self (x : Solver) : scrSet x.marks x.analyzed x.terminationFlagged x = x := rfl

theorem scrSet_term (M : ByteArray) (A : U32Vec) (T : Bool) (x : Solver) :
    (scrSet M A T x).terminationFlagged = T := rfl

theorem scrSet_markFixedLiteral (M : ByteArray) (A : U32Vec) (T : Bool) (x : Solver) (l : Lit) :
    scrSet M A T (x.markFixedLiteral l) = (scrSet M A T x).markFixedLiteral l := by
  unfold markFixedLiteral deactivateVariable setVarFlag
  by_cases h : x.scores.contains (IDX l) = true <;> simp only [h, scrSet, ↓reduceIte, Bool.false_eq_true] <;> rfl

theorem propLoop_map' (g : Solver → Solver)
    (hc : ∀ s l0 l1, g { s with conflictLit0 := l0, conflictLit1 := l1 } =
      { g s with conflictLit0 := l0, conflictLit1 := l1 })
    (hm : ∀ s l, g (s.markFixedLiteral l) = (g s).markFixedLiteral l)
    (probing jump : Bool) (level : UInt32) (notLit : Lit) (ws : WVec) (p q : Nat) (a : Asg)
    (arena : Arena) (dl : U32Vec) (s : Solver) (ticks : UInt64) (res : Option CRef) :
    propLoop none false probing jump level notLit ws p q a arena dl (g s) ticks res =
      { propLoop none false probing jump level notLit ws p q a arena dl s ticks res with
        s := g (propLoop none false probing jump level notLit ws p q a arena dl s ticks res).s } := by
  have hmi : ∀ (c : Bool) s l, g (if c then s.markFixedLiteral l else s) =
      if c then (g s).markFixedLiteral l else g s := by
    intro c s l; cases c <;> simp [hm]
  fun_induction propLoop none false probing jump level notLit ws p q a arena dl s ticks res
  case case1 ws p q a arena dl s ticks res hp hres =>
    rw [propLoop, dite_eq_left hp, ite_eq_left hres]
  case case12 ws p q a arena dl s ticks res hp =>
    rw [propLoop, dite_eq_right hp]
  case case2 ws p q a arena dl s ticks res hp hres head blocking bv hb ws' hv ih =>
    conv => lhs; rw [propLoop]
    rw [dite_eq_left hp, ite_eq_right hres]
    dsimp only
    rw [ite_eq_left hb, ite_eq_left hv]
    exact ih
  case case3 ws p q a arena dl s ticks res hp hres head blocking bv hb ws' hv hf s' ih =>
    conv => lhs; rw [propLoop]
    rw [dite_eq_left hp, ite_eq_right hres]
    dsimp only
    rw [ite_eq_left hb, ite_eq_right hv, ite_eq_left hf, ← hc]
    exact ih
  case case4 ws p q a arena dl s ticks res hp hres head blocking bv hb ws' hv hf oidx reason s' a' ih =>
    conv => lhs; rw [propLoop]
    rw [dite_eq_left hp, ite_eq_right hres]
    dsimp only
    rw [ite_eq_left hb, ite_eq_right hv, ite_eq_right hf, ← hmi]
    exact ih
  case case5 ws p q a arena dl s ticks res hp hres head blocking bv hb tail ws' q' hv ih =>
    conv => lhs; rw [propLoop]
    rw [dite_eq_left hp, ite_eq_right hres]
    dsimp only
    rw [ite_eq_right hb, ite_eq_left hv]
    exact ih
  case case6 ws p q a arena dl s ticks res hp hres head blocking bv hb tail ws' q' hv ref ticks' hg ih =>
    conv => lhs; rw [propLoop]
    rw [dite_eq_left hp, ite_eq_right hres]
    dsimp only
    rw [ite_eq_right hb, ite_eq_right hv, ite_eq_left hg]
    exact ih
  case case7 ws p q a arena dl s ticks res hp hres head blocking bv hb tail ws' q' hv ref ticks' hg
      other ov hov ws'' ih =>
    conv => lhs; rw [propLoop]
    rw [dite_eq_left hp, ite_eq_right hres]
    dsimp only
    rw [ite_eq_right hb, ite_eq_right hv, ite_eq_right hg, ite_eq_left hov]
    exact ih
  case case8 ws p q a arena dl s ticks res hp hres head blocking bv hb tail ws' q' hv ref ticks' hg
      other ov hov size searched r0 r hr replacement arena' dl' ih =>
    conv => lhs; rw [propLoop]
    rw [dite_eq_left hp, ite_eq_right hres]
    dsimp only
    rw [ite_eq_right hb, ite_eq_right hv, ite_eq_right hg, ite_eq_right hov]
    have hr' := hr; simp only [r, r0, size, searched, ref, tail, dite_eq_ite] at hr'
    rw [ite_eq_left hr']; exact ih
  case case9 ws p q a arena dl s ticks res hp hres head blocking bv hb tail ws' q' hv ref ticks' hg
      other ov hov size searched r0 r hr hig ih =>
    exact absurd hig (by simp)
  case case10 ws p q a arena dl s ticks res hp hres head blocking bv hb tail ws' q' hv ref ticks' hg
      other ov hov size searched r0 r hr hig hov0 ih =>
    conv => lhs; rw [propLoop]
    rw [dite_eq_left hp, ite_eq_right hres]
    dsimp only
    rw [ite_eq_right hb, ite_eq_right hv, ite_eq_right hg, ite_eq_right hov]
    have hr' := hr; simp only [r, r0, size, searched, ref, tail, dite_eq_ite] at hr'
    rw [ite_eq_right hr', ite_eq_right hig, ite_eq_left hov0]; exact ih
  case case11 ws p q a arena dl s ticks res hp hres head blocking bv hb tail ws' q' hv ref ticks' hg
      other ov hov size searched r0 r hr hig hov0 alevel s' a' ih =>
    conv => lhs; rw [propLoop]
    rw [dite_eq_left hp, ite_eq_right hres]
    dsimp only
    rw [ite_eq_right hb, ite_eq_right hv, ite_eq_right hg, ite_eq_right hov]
    have hr' := hr; simp only [r, r0, size, searched, ref, tail, dite_eq_ite] at hr'
    rw [ite_eq_right hr', ite_eq_right hig, ite_eq_right hov0, ← hmi]; exact ih

/-- The part of `propagateLiteral` after the watch-list loop. -/
def plTail (wss : Array WVec) (notLit : Lit) (R : PropResult) : Solver × Option CRef :=
  match R with
  | ⟨ws, p, q, a, arena, delayed, s, ticks, res⟩ =>
    let (ws, q) := copyRest ws p q
    let ws := ws.shrink q
    let wss := wss.set! notLit.toNat ws
    let wss := watchLargeDelayedLoop delayed wss 0
    ({ s with watches := wss, ticks := s.ticks + ticks, asg := a, arena := arena,
              delayed := delayed.clear }, res)

theorem pl_eq (x : Solver) (lit : Lit) : x.propagateLiteral none false lit =
    plTail (x.watches.set! (NOT lit).toNat WVec.empty) (NOT lit)
      (propLoop none false x.probing (x.options.jumpreasons != 0 && x.classification.bigbig)
        (x.asg.aLevel.get! (IDX lit).toNat) (NOT lit) x.watches[(NOT lit).toNat]! 0 0 x.asg x.arena x.delayed
        { x with asg := {}, arena := {}, delayed := .empty, watches := #[] }
        (1 + cacheLines (UInt64.ofNat x.watches[(NOT lit).toNat]!.size)) none) := rfl

theorem pl_scr (M : ByteArray) (A : U32Vec) (T : Bool) (x : Solver) (lit : Lit) :
    (scrSet M A T x).propagateLiteral none false lit =
    plTail (x.watches.set! (NOT lit).toNat WVec.empty) (NOT lit)
      (propLoop none false x.probing (x.options.jumpreasons != 0 && x.classification.bigbig)
        (x.asg.aLevel.get! (IDX lit).toNat) (NOT lit) x.watches[(NOT lit).toNat]! 0 0 x.asg x.arena x.delayed
        (scrSet M A T { x with asg := {}, arena := {}, delayed := .empty, watches := #[] })
        (1 + cacheLines (UInt64.ofNat x.watches[(NOT lit).toNat]!.size)) none) := rfl

theorem propagateLiteral_scr (M : ByteArray) (A : U32Vec) (T : Bool) (x : Solver) (lit : Lit) :
    (scrSet M A T x).propagateLiteral none false lit =
      (scrSet M A T (x.propagateLiteral none false lit).1, (x.propagateLiteral none false lit).2) := by
  rw [pl_scr, pl_eq, propLoop_map' (scrSet M A T) (fun _ _ _ => rfl) (scrSet_markFixedLiteral M A T)]
  generalize propLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R
  obtain ⟨ws, p, q, a, arena, delayed, s', ticks, res⟩ := R
  rfl

theorem propagateTrailLoopG_scr (M : ByteArray) (A : U32Vec) (T : Bool) (bound : Nat) :
    ∀ (x : Solver) (i : Nat), propagateTrailLoopG bound none (scrSet M A T x) i =
      (scrSet M A T (propagateTrailLoopG bound none x i).1, (propagateTrailLoopG bound none x i).2) := by
  intro x i
  fun_induction propagateTrailLoopG bound none x i with
  | case1 s i hg lit s' res hp hres =>
    rw [propagateTrailLoopG, dite_eq_left (show i < (scrSet M A T s).asg.trail.size ∧ i < bound from hg)]
    dsimp only
    rw [show (scrSet M A T s).asg.trail.get! i = lit from rfl, propagateLiteral_scr, hp]
    dsimp only
    rw [ite_eq_left hres]
  | case2 s i hg lit s' res hp hres ih =>
    rw [propagateTrailLoopG, dite_eq_left (show i < (scrSet M A T s).asg.trail.size ∧ i < bound from hg)]
    dsimp only
    rw [show (scrSet M A T s).asg.trail.get! i = lit from rfl, propagateLiteral_scr, hp]
    dsimp only
    rw [ite_eq_right hres]
    exact ih
  | case3 s i hg =>
    rw [propagateTrailLoopG, dite_eq_right (show ¬ (i < (scrSet M A T s).asg.trail.size ∧ i < bound) from hg)]

theorem uct_scr (M : ByteArray) (A : U32Vec) (T : Bool) (x : Solver) (c : Option CRef) (f cc : Bool) :
    (scrSet M A T x).updateConflictsAndTrail c f cc = scrSet M A T (x.updateConflictsAndTrail c f cc) := by
  unfold updateConflictsAndTrail
  cases c <;> cases cc <;> (dsimp only; rw [apply_ite (scrSet M A T)]; rfl)

theorem ppTail_scr (M : ByteArray) (A : U32Vec) (T : Bool) (saved : Nat) (flush : Bool) (X : Solver)
    (c : Option CRef) (i : Nat) :
    ppTail saved flush (scrSet M A T X, c, i) = (scrSet M A T (ppTail saved flush (X, c, i)).1, c) := by
  unfold ppTail; dsimp only
  rw [← uct_scr]; rfl

theorem probingPropagateG_scr (M : ByteArray) (A : U32Vec) (T : Bool) (x : Solver) (f : Bool) :
    (scrSet M A T x).probingPropagateG none f =
      (scrSet M A T (x.probingPropagateG none f).1, (x.probingPropagateG none f).2) := by
  rw [pp_eq, pp_eq]
  show ppTail x.propagate f (propagateTrailLoopG x.vars.toNat none (scrSet M A T { x with ticks := 0 }) x.propagate) = _
  rw [propagateTrailLoopG_scr]
  generalize propagateTrailLoopG _ _ _ _ = R
  obtain ⟨t, c, i⟩ := R
  exact ppTail_scr M A T _ f t c i

theorem assign_scr (M : ByteArray) (A : U32Vec) (T : Bool) (x : Solver) (p : Bool) (k : UInt32) (b : Bool)
    (l : Lit) (r : UInt32) : (scrSet M A T x).assign p k b l r = scrSet M A T (x.assign p k b l r) := by
  unfold assign
  by_cases h : (k == 0) = true
  · simp only [h, ↓reduceIte]; rw [← scrSet_markFixedLiteral]; rfl
  · simp only [h, ↓reduceIte, Bool.false_eq_true]; rfl

theorem learnedUnit_scr (M : ByteArray) (A : U32Vec) (T : Bool) (x : Solver) (l : Lit) :
    (scrSet M A T x).learnedUnit l = scrSet M A T (x.learnedUnit l) :=
  assign_scr M A T x x.probing 0 false l UNIT_REASON

theorem propReach_scr (M : ByteArray) (A : U32Vec) (T : Bool) {X : Solver} {i : Nat} {w : Solver} {j : Nat}
    (r : PropReach none X i w j) : ∀ u, X = scrSet M A T u → ∃ w', PropReach none u i w' j ∧ w = scrSet M A T w' := by
  induction r with
  | here s i => intro u hu; exact ⟨u, .here u i, hu⟩
  | @step s i t j hi hn r ih =>
    intro u hu
    subst hu
    have e := propagateLiteral_scr M A T u (u.asg.trail.get! i)
    have hn' : (u.propagateLiteral none false (u.asg.trail.get! i)).2 = none := by
      have := congrArg Prod.snd e; rw [← this]; exact hn
    obtain ⟨w', r', hw⟩ := ih _ (congrArg Prod.fst e)
    exact ⟨w', .step hi hn' r', hw⟩

theorem propPre_scr (M : ByteArray) (A : U32Vec) (T : Bool) {x : Solver} (h : PropPre none x) :
    PropPre none (scrSet M A T x) := by
  intro w j r
  obtain ⟨w', r', rfl⟩ := propReach_scr M A T r { x with ticks := 0 } rfl
  exact h w' j r'

theorem learnPre_scr (M : ByteArray) (A : U32Vec) (T : Bool) {x : Solver} {l : Lit} (h : x.LearnPre l) :
    (scrSet M A T x).LearnPre l := by
  intro h1 h2
  rw [learnedUnit_scr]
  exact propPre_scr M A T (h h1 h2)

theorem learnCongruenceUnit_scr (M : ByteArray) (A : U32Vec) (T : Bool) {x : Solver} {l : Lit} (h : x.LearnPre l)
    (h' : (scrSet M A T x).LearnPre l) :
    (scrSet M A T x).learnCongruenceUnit l h' =
      ((x.learnCongruenceUnit l h).1, scrSet M A T (x.learnCongruenceUnit l h).2) := by
  unfold learnCongruenceUnit
  dsimp only
  by_cases h1 : vTrue (x.value l) = true
  · rw [dite_eq_left (show vTrue ((scrSet M A T x).value l) = true from h1), dite_eq_left h1]
  · rw [dite_eq_right (show ¬ vTrue ((scrSet M A T x).value l) = true from h1), dite_eq_right h1]
    by_cases h2 : vFalse (x.value l) = true
    · rw [dite_eq_left (show vFalse ((scrSet M A T x).value l) = true from h2), dite_eq_left h2]; rfl
    · rw [dite_eq_right (show ¬ vFalse ((scrSet M A T x).value l) = true from h2), dite_eq_right h2]
      rw [probingPropagate_eqG, probingPropagate_eqG]
      rw [show ((scrSet M A T x).learnedUnit l).probingPropagateG none false =
          (scrSet M A T (x.learnedUnit l)).probingPropagateG none false by rw [learnedUnit_scr],
        probingPropagateG_scr]
      generalize (x.learnedUnit l).probingPropagateG none false = R
      obtain ⟨t, c⟩ := R
      dsimp only
      split <;> rfl

theorem newBinaryClauseAux_scr (M : ByteArray) (A : U32Vec) (T : Bool) (x : Solver) (o w : Bool) (a b : Lit) :
    (scrSet M A T x).newBinaryClauseAux o w a b = scrSet M A T (x.newBinaryClauseAux o w a b) := by
  cases w <;> rfl

end Solver

namespace Closure
open Solver

theorem abcPre_scr (M : ByteArray) (A : U32Vec) (T : Bool) {x : Solver} {a b : Lit} (h : AbcPre x a b) :
    AbcPre (scrSet M A T x) a b :=
  fun h1 h2 h3 h4 h5 => learnPre_scr M A T (h h1 h2 h3 h4 h5)

theorem addBinaryClause_scr (M : ByteArray) (A : U32Vec) (T : Bool) (c : Closure) {x : Solver} {a b : Lit}
    (h : AbcPre x a b) (h' : AbcPre (scrSet M A T x) a b) :
    c.addBinaryClause (scrSet M A T x) a b h' =
      ((c.addBinaryClause x a b h).1, scrSet M A T (c.addBinaryClause x a b h).2) := by
  unfold addBinaryClause
  dsimp only
  by_cases h1 : x.inconsistent = true
  · rw [dite_eq_left (show (scrSet M A T x).inconsistent = true from h1), dite_eq_left h1]
  rw [dite_eq_right (show ¬ (scrSet M A T x).inconsistent = true from h1), dite_eq_right h1]
  by_cases h2 : (a == NOT b) = true
  · rw [dite_eq_left h2, dite_eq_left h2]
  rw [dite_eq_right h2, dite_eq_right h2]
  by_cases h3 : vTrue (x.value a) = true
  · rw [dite_eq_left (show vTrue ((scrSet M A T x).value a) = true from h3), dite_eq_left h3]
  rw [dite_eq_right (show ¬ vTrue ((scrSet M A T x).value a) = true from h3), dite_eq_right h3]
  by_cases h4 : vTrue (x.value b) = true
  · rw [dite_eq_left (show vTrue ((scrSet M A T x).value b) = true from h4), dite_eq_left h4]
  rw [dite_eq_right (show ¬ vTrue ((scrSet M A T x).value b) = true from h4), dite_eq_right h4]
  by_cases h5 : (abcUnit x a b != INVALID_LIT) = true
  · rw [dite_eq_left (show (abcUnit (scrSet M A T x) a b != INVALID_LIT) = true from h5), dite_eq_left h5]
    have e := learnCongruenceUnit_scr M A T (h h1 h2 h3 h4 h5) (learnPre_scr M A T (h h1 h2 h3 h4 h5))
    exact congrArg (Prod.mk c) (congrArg Prod.snd e)
  rw [dite_eq_right (show ¬ (abcUnit (scrSet M A T x) a b != INVALID_LIT) = true from h5), dite_eq_right h5]
  by_cases h6 : x.watching = true
  · rw [ite_eq_left (show (scrSet M A T x).watching = true from h6), ite_eq_left h6]
    exact congrArg (Prod.mk c) (newBinaryClauseAux_scr M A T x false true a b)
  · rw [ite_eq_right (show ¬ (scrSet M A T x).watching = true from h6), ite_eq_right h6]
    rw [show (scrSet M A T x).newUnwatchedBinaryClause a b = scrSet M A T (x.newUnwatchedBinaryClause a b) from
      newBinaryClauseAux_scr M A T x false false a b]

theorem mergePre_scr (M : ByteArray) (A : U32Vec) (T : Bool) {c : Closure} {x : Solver} {lit other : Lit}
    (h : c.MergePre x lit other) : c.MergePre (scrSet M A T x) lit other := by
  intro hr
  obtain ⟨m1, m2, m3⟩ := h hr
  refine ⟨fun a b d => learnPre_scr M A T (m1 a b d), fun a b => learnPre_scr M A T (m2 a b), fun a b d => ?_⟩
  obtain ⟨p1, p2⟩ := m3 a b d
  refine ⟨abcPre_scr M A T p1, fun c1 h1 => ?_⟩
  rw [addBinaryClause_scr M A T c1 p1]
  exact abcPre_scr M A T (p2 c1 p1)

theorem addBinaryClause_congr {c c' : Closure} {s s' : Solver} {a b : Lit} (hc : c = c') (hs : s = s')
    (h : AbcPre s a b) (h' : AbcPre s' a b) : c.addBinaryClause s a b h = c'.addBinaryClause s' a b h' := by
  subst hc hs; rfl

theorem two_scr (M : ByteArray) (A : U32Vec) (T : Bool) (c1 : Closure) {x : Solver} {a b a' b' : Lit}
    (q1 : AbcPre x a b) (q2 : AbcPre (c1.addBinaryClause x a b q1).2 a' b') (hp1 : AbcPre (scrSet M A T x) a b)
    (hp2 : AbcPre (c1.addBinaryClause (scrSet M A T x) a b hp1).2 a' b') :
    (c1.addBinaryClause (scrSet M A T x) a b hp1).1.addBinaryClause (c1.addBinaryClause (scrSet M A T x) a b hp1).2
        a' b' hp2 =
      (((c1.addBinaryClause x a b q1).1.addBinaryClause (c1.addBinaryClause x a b q1).2 a' b' q2).1,
        scrSet M A T ((c1.addBinaryClause x a b q1).1.addBinaryClause (c1.addBinaryClause x a b q1).2 a' b' q2).2) := by
  have e1 := addBinaryClause_scr M A T c1 q1 hp1
  rw [addBinaryClause_congr (congrArg Prod.fst e1) (congrArg Prod.snd e1) hp2 (abcPre_scr M A T q2)]
  exact addBinaryClause_scr M A T _ q2 _

theorem mergeLiterals_scr (M : ByteArray) (A : U32Vec) (T : Bool) (c : Closure) {x : Solver} {lit other : Lit}
    (h : c.MergePre x lit other) (h' : c.MergePre (scrSet M A T x) lit other) :
    c.mergeLiterals (scrSet M A T x) lit other h' =
      ((c.mergeLiterals x lit other h).1, (c.mergeLiterals x lit other h).2.1,
        scrSet M A T (c.mergeLiterals x lit other h).2.2) := by
  unfold mergeLiterals
  dsimp only
  by_cases hr : c.findRepr lit = c.findRepr other
  · rw [dite_eq_left hr, dite_eq_left hr]
  rw [dite_eq_right hr, dite_eq_right hr]
  by_cases h1 : (x.value lit != 0) = true
  · rw [dite_eq_left (show ((scrSet M A T x).value lit != 0) = true from h1), dite_eq_left h1]
    by_cases h2 : (x.value lit == x.value other) = true
    · rw [dite_eq_left (show ((scrSet M A T x).value lit == (scrSet M A T x).value other) = true from h2),
        dite_eq_left h2]
    rw [dite_eq_right (show ¬ ((scrSet M A T x).value lit == (scrSet M A T x).value other) = true from h2),
      dite_eq_right h2]
    by_cases h3 : (x.value lit == (x.value other).neg) = true
    · rw [dite_eq_left (show ((scrSet M A T x).value lit == ((scrSet M A T x).value other).neg) = true from h3),
        dite_eq_left h3]; rfl
    rw [dite_eq_right (show ¬ ((scrSet M A T x).value lit == ((scrSet M A T x).value other).neg) = true from h3),
      dite_eq_right h3]
    have e := learnCongruenceUnit_scr M A T ((h hr).1 h1 h2 h3) ((h' hr).1 h1 h2 h3)
    exact congrArg (fun y => (false, c, y)) (congrArg Prod.snd e)
  rw [dite_eq_right (show ¬ ((scrSet M A T x).value lit != 0) = true from h1), dite_eq_right h1]
  by_cases h4 : (x.value other != 0) = true
  · rw [dite_eq_left (show ((scrSet M A T x).value other != 0) = true from h4), dite_eq_left h4]
    have e := learnCongruenceUnit_scr M A T ((h hr).2.1 h1 h4) ((h' hr).2.1 h1 h4)
    exact congrArg (fun y => (false, c, y)) (congrArg Prod.snd e)
  rw [dite_eq_right (show ¬ ((scrSet M A T x).value other != 0) = true from h4), dite_eq_right h4]
  by_cases hn : c.findRepr lit = NOT (c.findRepr other)
  · rw [dite_eq_left hn, dite_eq_left hn, learnedUnit_scr]; rfl
  rw [dite_eq_right hn, dite_eq_right hn]
  rw [two_scr M A T _ ((h hr).2.2 h1 h4 hn).1 (((h hr).2.2 h1 h4 hn).2 _ ((h hr).2.2 h1 h4 hn).1)]
  rfl

end Closure

namespace Solver
/-! ### The counter `unassigned + trail size` -/

/-- `unassigned` plus the size of the trail (modulo `2 ^ 32`): every assignment keeps it. -/
def kv (a : Asg) : UInt32 := a.unassigned + UInt32.ofNat a.trail.size

theorem kv_assign (a : Asg) (p : Bool) (k : UInt32) (b : Bool) (l : Lit) (r : UInt32) :
    kv (a.assign p k b l r) = kv a := by
  unfold kv Asg.assign
  simp only [U32Vec.size_push]
  rw [UInt32.ofNat_add]
  grind

theorem propLoop_kv (ignore : Option Ref) (beyond probing jump : Bool) (level : UInt32)
    (notLit : Lit) (ws : WVec) (p q : Nat) (a : Asg) (arena : Arena) (delayed : U32Vec)
    (s : Solver) (ticks : UInt64) (res : Option CRef) :
    kv (propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res).a = kv a := by
  fun_induction propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res
  all_goals first
    | rfl
    | (rename_i ih; rw [ih]; exact kv_assign _ _ _ _ _ _)
    | (rename_i ih; exact ih)

theorem propagateLiteral_kv (s : Solver) (ignore : Option Ref) (beyond : Bool) (lit : Lit) :
    kv (s.propagateLiteral ignore beyond lit).1.asg = kv s.asg := by
  unfold propagateLiteral
  dsimp only
  have hL := propLoop_kv ignore beyond s.probing (s.options.jumpreasons != 0 && s.classification.bigbig)
    (s.asg.aLevel.get! (IDX lit).toNat) (NOT lit) s.watches[(NOT lit).toNat]! 0 0 s.asg s.arena s.delayed
    { s with asg := {}, arena := {}, delayed := .empty, watches := #[] }
    (1 + cacheLines (UInt64.ofNat s.watches[(NOT lit).toNat]!.size)) none
  generalize propLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R at hL ⊢
  obtain ⟨ws, p, q, a, arena, delayed, s', ticks, res⟩ := R
  exact hL

theorem propagateTrailLoopG_kv (bound : Nat) (ignore : Option Ref) : ∀ (s : Solver) (i : Nat),
    kv (propagateTrailLoopG bound ignore s i).1.asg = kv s.asg := by
  intro s i
  fun_induction propagateTrailLoopG bound ignore s i with
  | case1 s i hg lit s' res hp hres =>
    have := propagateLiteral_kv s ignore false lit
    rw [hp] at this; exact this
  | case2 s i hg lit s' res hp hres ih =>
    rw [ih]
    have := propagateLiteral_kv s ignore false lit
    rw [hp] at this; exact this
  | case3 => rfl

theorem uct_false (s : Solver) (c : Option CRef) (cc : Bool) :
    (s.updateConflictsAndTrail c false cc).asg = s.asg ∧ (s.updateConflictsAndTrail c false cc).options = s.options ∧
      (s.updateConflictsAndTrail c false cc).probing = s.probing ∧
      (s.updateConflictsAndTrail c false cc).watches = s.watches ∧
      (s.updateConflictsAndTrail c false cc).vars = s.vars ∧ (s.updateConflictsAndTrail c false cc).level = s.level ∧
      (s.updateConflictsAndTrail c false cc).arena = s.arena := by
  unfold updateConflictsAndTrail
  split
  · dsimp only; split <;> split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split
    · next h => simp at h
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ppTail_false (saved : Nat) (t : Solver) (c : Option CRef) (i : Nat) :
    (ppTail saved false (t, c, i)).1.asg = t.asg ∧ (ppTail saved false (t, c, i)).1.options = t.options ∧
      (ppTail saved false (t, c, i)).1.probing = t.probing ∧ (ppTail saved false (t, c, i)).1.watches = t.watches ∧
      (ppTail saved false (t, c, i)).1.vars = t.vars ∧ (ppTail saved false (t, c, i)).1.level = t.level ∧
      (ppTail saved false (t, c, i)).1.arena = t.arena := by
  unfold ppTail
  dsimp only
  exact uct_false _ c false

theorem probingPropagateG_kv (s : Solver) : kv (s.probingPropagateG none false).1.asg = kv s.asg := by
  rw [pp_eq]
  have hL := propagateTrailLoopG_kv s.vars.toNat none { s with ticks := 0 } s.propagate
  generalize propagateTrailLoopG _ _ _ _ = R at hL ⊢
  obtain ⟨t, c, i⟩ := R
  rw [(ppTail_false _ t c i).1]; exact hL

end Solver
namespace Closure
open Solver

variable {Φ : (Nat → Bool) → Prop}

/-! ### Values -/

theorem val_dom {s : Solver} (hc : s.Core) (l : Lit) : s.value l = 0 ∨ s.value l = 1 ∨ s.value l = 0xFF :=
  hc.domain l.toNat

theorem val_true {s : Solver} {l : Lit} : s.IsTrue l ↔ s.value l = 1 := Iff.rfl
theorem val_false {s : Solver} {l : Lit} : s.IsFalse l ↔ s.value l = 0xFF := Iff.rfl

theorem isFalse_not {s : Solver} (hc : s.Core) {l : Lit} (h : s.IsTrue l) : s.IsFalse (NOT l) :=
  (hc.valCons l).1.mp h

theorem isTrue_not {s : Solver} (hc : s.Core) {l : Lit} (h : s.IsFalse l) : s.IsTrue (NOT l) :=
  (hc.valCons (NOT l)).1.mpr (by rw [NOT_NOT]; exact h)

theorem isFalse_of_not {s : Solver} (hc : s.Core) {l : Lit} (h : s.IsTrue (NOT l)) : s.IsFalse l := by
  have := (hc.valCons (NOT l)).1.mp h; rwa [NOT_NOT] at this

theorem isTrue_of_not {s : Solver} (hc : s.Core) {l : Lit} (h : s.IsFalse (NOT l)) : s.IsTrue l :=
  (hc.valCons l).1.mpr h

/-- The value of the negation. -/
theorem val_not {s : Solver} (hc : s.Core) (l : Lit) : s.value (NOT l) = (s.value l).neg := by
  rcases val_dom hc l with e | e | e
  · rw [e]
    rcases val_dom hc (NOT l) with e' | e' | e'
    · rw [e']; rfl
    · have := isFalse_of_not hc (val_true.mpr e'); rw [val_false, e] at this; cases this
    · have := isTrue_of_not hc (val_false.mpr e'); rw [val_true, e] at this; cases this
  · rw [e, val_false.mp (isFalse_not hc (val_true.mpr e))]; rfl
  · rw [e, val_true.mp (isTrue_not hc (val_false.mpr e))]; rfl

theorem val_not0 {s : Solver} (hc : s.Core) (l : Lit) : s.value (NOT l) = 0 ↔ s.value l = 0 := by
  rw [val_not hc]
  rcases val_dom hc l with e | e | e <;> rw [e] <;> decide

theorem two_idx (l : Lit) : 2 * (IDX l).toNat = if l.toNat % 2 = 0 then l.toNat else (NOT l).toNat := by
  rw [IDX_toNat, lit_not_toNat]
  by_cases h : l.toNat % 2 = 0 <;> simp only [h, ↓reduceIte] <;> omega

theorem asgF_val {s : Solver} (hc : s.Core) (l : Lit) : asgF s.asg (IDX l).toNat = (s.value l != 0) := by
  unfold asgF
  rw [two_idx]
  split
  · rfl
  · show (s.value (NOT l) != 0) = _
    have := val_not0 hc l
    by_cases e : s.value l = 0
    · rw [this.mpr e, e]
    · have e' : s.value (NOT l) ≠ 0 := fun h => e (this.mp h)
      rw [bne_iff_ne.mpr e', bne_iff_ne.mpr e]

/-! ### The counter of unassigned variables -/

theorem trail_le_cnt {s : Solver} (hS : SInv Φ s) : s.asg.trail.size ≤ cntAF s.asg s.vars.toNat := by
  have hnd := hS.rsizes.nodup
  have hnd' : (s.trailL.map (fun l => (IDX l).toNat)).Nodup := by
    have : ((s.trailL.map IDX).map UInt32.toNat).Nodup :=
      List.Pairwise.map UInt32.toNat (fun a b hab e => hab (UInt32.toNat_inj.mp e)) hnd
    rw [List.map_map] at this; exact this
  have hsub : s.trailL.map (fun l => (IDX l).toNat) ⊆ (List.range s.vars.toNat).filter (asgF s.asg) := by
    intro v hv
    simp only [List.mem_map] at hv
    obtain ⟨l, hl, rfl⟩ := hv
    have ht := hS.core.trailTrue l hl
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (hS.rsizes.valid ht), ?_⟩
    rw [asgF_val hS.core]
    rw [val_true.mp ht]; rfl
  have := (List.subperm_of_subset hnd' hsub).length_le
  rw [List.length_map, length_trailL] at this
  unfold cntAF; rw [List.countP_eq_length_filter]; exact this

theorem cnt_lt {s : Solver} (hS : SearchInv Φ s) : s.asg.unassigned.toNat + s.asg.trail.size < 2 ^ 32 := by
  have h1 := hS.act.core.count
  have h2 := trail_le_cnt hS.inv
  have h3 := UInt32.toNat_lt s.vars
  omega

theorem cnt_of_kv {s t : Solver} (hs : SearchInv Φ s) (ht : SearchInv Φ t) (hk : kv t.asg = kv s.asg) :
    t.asg.unassigned.toNat + t.asg.trail.size = s.asg.unassigned.toNat + s.asg.trail.size := by
  have e := congrArg UInt32.toNat hk
  unfold kv at e
  rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat'] at e
  have h1 := cnt_lt hs
  have h2 := cnt_lt ht
  rw [Nat.mod_eq_of_lt (by omega : s.asg.trail.size < 2 ^ 32), Nat.mod_eq_of_lt (by omega : t.asg.trail.size < 2 ^ 32),
    Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at e
  exact e

/-! ### Representatives at a propagated root state -/

theorem litOf_toNat (l : Lit) : litOf l.toNat = l := UInt32.ofNat_toNat

theorem validLit_le {s : Solver} {x y : Lit} (hx : s.ValidLit x) (h : y.toNat ≤ x.toNat) : s.ValidLit y := by
  unfold ValidLit at *; rw [IDX_toNat] at *; omega

/-- The two binary clauses of a link give its two literals the same value. -/
theorem link_val {s : Solver} (hS : SearchInv Φ s) (hl : s.level = 0) (hp : s.propagate = s.trailL.length)
    {l r : Lit} (h1 : Sub s [NOT l, r]) (h2 : Sub s [l, NOT r]) : s.value r = s.value l := by
  have hc := hS.inv.core
  have i1 : s.IsTrue l → s.IsTrue r := fun ht => Sub.unit hS hl hp h1 (x := r) (fun y hy hne => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact isFalse_not hc ht
    · exact absurd rfl hne)
  have i2 : s.IsFalse r → s.IsFalse l := fun hf => isFalse_of_not hc (Sub.unit hS hl hp h1 (x := NOT l)
    (fun y hy hne => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact absurd rfl hne
      · exact hf))
  have i3 : s.IsFalse l → s.IsFalse r := fun hf => isFalse_of_not hc (Sub.unit hS hl hp h2 (x := NOT r)
    (fun y hy hne => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hf
      · exact absurd rfl hne))
  have i4 : s.IsTrue r → s.IsTrue l := fun ht => Sub.unit hS hl hp h2 (x := l) (fun y hy hne => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact absurd rfl hne
    · exact isFalse_not hc ht)
  rcases val_dom hc l with e | e | e <;> rcases val_dom hc r with e' | e' | e'
  · rw [e, e']
  · rw [val_true.mp (i4 (val_true.mpr e'))] at e; cases e
  · rw [val_false.mp (i2 (val_false.mpr e'))] at e; cases e
  · rw [val_true.mp (i1 (val_true.mpr e))] at e'; cases e'
  · rw [e, e']
  · rw [val_true.mp (i1 (val_true.mpr e))] at e'; cases e'
  · rw [val_false.mp (i3 (val_false.mpr e))] at e'; cases e'
  · rw [val_false.mp (i3 (val_false.mpr e))] at e'; cases e'
  · rw [e, e']

/-- The links of `c` with property `P` along the representative chain of a valid literal. -/
theorem reprLoop_links {s : Solver} {c : Closure} {P : Lit → Lit → Prop} (hL : Links P (2 * s.vars.toNat) c)
    (Q : Lit → Prop) (hQ : ∀ l r, s.ValidLit l → P l r → Q l → Q r) :
    ∀ x : Lit, s.ValidLit x → Q x → Q (reprLoop c.repr c.hrepr x) := by
  intro x
  induction x using reprLoop.induct c.repr c.hrepr with
  | case1 res next hn => intro _ hq; rw [reprLoop_eq, ite_eq_left hn]; exact hq
  | case2 res next hn ih =>
    intro hx hq
    rw [reprLoop_eq, ite_eq_right hn]
    have hle := c.hrepr res.toNat
    have hne : c.repr[res.toNat]! ≠ litOf res.toNat := by rw [litOf_toNat]; exact fun e => hn e.symm
    have hP := hL res.toNat (validLit_lt hx) hne
    rw [litOf_toNat] at hP
    exact ih (validLit_le hx hle) (hQ _ _ hx hP hq)

theorem findRepr_links {s : Solver} {c : Closure} {P : Lit → Lit → Prop} (hL : Links P (2 * s.vars.toNat) c)
    (Q : Lit → Prop) (hQ : ∀ l r, s.ValidLit l → P l r → Q l → Q r) {x : Lit} (hx : s.ValidLit x) (hq : Q x) :
    Q (c.findRepr x) :=
  reprLoop_links hL Q hQ x hx hq

/-- A literal and its representative have the same value. -/
theorem reprVal' {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) (x : Lit)
    (hx : s.ValidLit x) : s.value (c.findRepr x) = s.value x :=
  findRepr_links h.links (fun y => s.value y = s.value x)
    (fun _ _ _ hP hq => (link_val h.inv h.lvl h.prop (SubB.sub hP.2.2.1) (SubB.sub hP.2.2.2)).trans hq) hx rfl

theorem actW_repr {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {x : Lit}
    (hx : ActW s x) : ActW s (c.findRepr x) :=
  findRepr_links h.links (ActW s) (fun _ _ _ hP _ => hP.2.1) hx.1 hx

/-! ### Steps of the solver at the root -/

theorem rootTrue_of {s : Solver} (hS : SInv Φ s) (hl : s.level = 0) {x : Lit} (h : s.IsTrue x) : s.RootTrue x :=
  ⟨h, by have := hS.levelOK.trueLe x h; rw [hl] at this; simpa using this⟩

/-- Root-level values are kept. -/
theorem mono_root {s t : Solver} (hS : SInv Φ s) (hl : s.level = 0) (ht : t.Core) (hm : IrrMono s t) :
    ∀ l, s.value l ≠ 0 → t.value l = s.value l := by
  intro l hv
  have hc := hS.core
  rcases val_dom hc l with e | e | e
  · exact absurd e hv
  · rw [e]; exact val_true.mp (hm.roots l (rootTrue_of hS hl (val_true.mpr e))).1
  · rw [e]
    have h2 := (hm.roots _ (rootTrue_of hS hl (isTrue_not hc (val_false.mpr e)))).1
    exact val_false.mp (isFalse_of_not ht h2)

theorem ActW.mono {s t : Solver} (hcs : s.Core) (hct : t.Core) (hv : t.vars = s.vars)
    (hm : ∀ l, s.value l ≠ 0 → t.value l = s.value l) (hN : NSame s.flags s.asg t.flags t.asg s.vars.toNat)
    {y : Lit} (h : ActW s y) : ActW t y := by
  refine ⟨by unfold ValidLit; rw [hv]; exact h.1, fun h0 => ?_⟩
  have hs0 : s.value y = 0 := by
    apply Decidable.byContradiction
    intro hne
    rw [hm y hne] at h0; exact hne h0
  have e := hN (IDX y).toNat h.1
  unfold nvF at e
  rw [asgF_val hct, asgF_val hcs, h0, hs0, h.2 hs0] at e
  cases ha : actF t.flags (IDX y).toNat
  · rw [ha] at e; cases e
  · rfl

theorem ITEC.imp {Q Q' : List Lit → Prop} {c : Closure} (h : ITEC Q c) (hQ : ∀ C, Q C → Q' C) : ITEC Q' c := by
  intro id hid hg ht C hC
  obtain ⟨C0, h0, hF⟩ := h id hid hg ht C hC
  exact ⟨C0, hQ C0 h0, hF⟩

/-- `kissat_probing_propagate (solver, 0, false)` at the root keeps the frame and the root values and
  extends the trail, also on a conflict. -/
theorem ppNF_frame {s : Solver} (h : SearchInv Φ s) (hl : s.level = 0) :
    (s.probingPropagateG none false).1.options = s.options ∧ (s.probingPropagateG none false).1.probing = s.probing ∧
      (∃ ext, (s.probingPropagateG none false).1.trailL = s.trailL ++ ext) ∧
      (s.probingPropagateG none false).1.vars = s.vars ∧ (s.probingPropagateG none false).1.level = s.level ∧
      (∀ a b, (s.probingPropagateG none false).1.BinWatched a b ↔ s.BinWatched a b) ∧
      (∀ l, s.value l ≠ 0 → (s.probingPropagateG none false).1.value l = s.value l) ∧
      IrrMono s (s.probingPropagateG none false).1 := by
  have hs1 : SInv Φ { s with ticks := 0 } :=
    Same.sinv (t := { s with ticks := 0 }) (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h.inv
  have L := searchPropagateLoop_spec (Φ := Φ) s.vars.toNat { s with ticks := 0 } s.propagate hs1 rfl
    (Nat.le_refl _) h.inv.levelOK.propLe h.invS
  rw [pp_eq, propagateTrailLoopG_none]
  generalize searchPropagateLoopG s.vars.toNat { s with ticks := 0 } s.propagate = R at L ⊢
  obtain ⟨t, c, i⟩ := R
  obtain ⟨h1, hfr, -, -, hdb, ⟨ext, hext⟩, -⟩ := L
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := ppTail_false s.propagate t c i
  have hm : IrrMono s t := (IrrMono.of_eq (s := s) (t := { s with ticks := 0 }) rfl rfl rfl).trans hdb.irrMono
  refine ⟨by rw [e2]; exact hfr.options, by rw [e3]; exact hfr.probing, ⟨ext, ?_⟩, by rw [e5]; exact hfr.vars,
    by rw [e6]; exact hfr.level, fun a b => ?_, ?_, ?_⟩
  · show (ppTail s.propagate false (t, c, i)).1.asg.trail.view = _
    rw [e1]; exact hext
  · have e : (ppTail s.propagate false (t, c, i)).1.BinWatched a b ↔ t.BinWatched a b := by
      unfold BinWatched Solver.entries watchesOf; rw [e4]
    exact e.trans (hdb.bins a b)
  · intro l hv
    show (ppTail s.propagate false (t, c, i)).1.asg.values.get! l.toNat = _
    rw [e1]; exact mono_root h.inv hl h1.core hm l hv
  · exact hm.trans (IrrMono.of_eq e1 e7 e4)

/-- The solver facts kept by the primitives of the propagation phase. -/
structure WStep (s s' : Solver) : Prop where
  vars : s'.vars = s.vars
  options : s'.options = s.options
  level : s'.level = s.level
  term : s'.terminationFlagged = s.terminationFlagged
  probing : s'.probing = s.probing
  mono : ∀ l, s.value l ≠ 0 → s'.value l = s.value l
  trail : s.trailL <+: s'.trailL
  cnt : s'.inconsistent = false →
    s'.asg.unassigned.toNat + s'.asg.trail.size = s.asg.unassigned.toNat + s.asg.trail.size
  bins : ∀ a b, s.BinWatched a b → s'.BinWatched a b

/-- The closure facts kept by merging during propagation. -/
structure MStepW (c c' : Closure) : Prop where
  gates : c'.gates = c.gates
  occ : c'.occurrences = c.occurrences
  table : c'.table = c.table
  lits : c'.lits = c.lits
  units : c'.units = c.units
  head : c'.head = c.head
  roots : c'.roots ≤ c.roots
  meas : c'.roots + c'.schedule.size ≤ c.roots + c.schedule.size

theorem WStep.self (s : Solver) : WStep s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, List.prefix_refl _, fun _ => rfl, fun _ _ h => h⟩

theorem WStep.comp {s t u : Solver} (h1 : WStep s t) (h2 : WStep t u) (hi : u.inconsistent = false → t.inconsistent = false) :
    WStep s u :=
  ⟨h2.vars.trans h1.vars, h2.options.trans h1.options, h2.level.trans h1.level, h2.term.trans h1.term,
    h2.probing.trans h1.probing, fun l hl => by rw [h2.mono l (by rw [h1.mono l hl]; exact hl), h1.mono l hl],
    h1.trail.trans h2.trail, fun e => (h2.cnt e).trans (h1.cnt (hi e)), fun a b h => h2.bins a b (h1.bins a b h)⟩

theorem WStep.scr {s y : Solver} (h : WStep s y) (M : ByteArray) (A : U32Vec) :
    WStep s (scrSet M A s.terminationFlagged y) :=
  ⟨h.vars, h.options, h.level, rfl, h.probing, h.mono, h.trail, h.cnt, h.bins⟩

theorem actW_step {s t : Solver} (hcs : s.Core) (hct : t.Core) (hW : WStep s t)
    (hN : NSame s.flags s.asg t.flags t.asg s.vars.toNat) {y : Lit} (h : ActW s y) : ActW t y :=
  ActW.mono hcs hct hW.vars hW.mono hN h

/-- An old link stays a link after a step of the solver. -/
theorem linkW_old {s t : Solver} (hcs : s.Core) (hct : t.Core) (hm : IMono s t) (hW : WStep s t)
    (hN : NSame s.flags s.asg t.flags t.asg s.vars.toNat) {l r : Lit}
    (h : ActW s l ∧ ActW s r ∧ SubB s [NOT l, r] ∧ SubB s [l, NOT r]) :
    ActW t l ∧ ActW t r ∧ SubB t [NOT l, r] ∧ SubB t [l, NOT r] :=
  ⟨actW_step hcs hct hW hN h.1, actW_step hcs hct hW hN h.2.1, SubB.mono hW.bins hm.mono.roots h.2.2.1,
    SubB.mono hW.bins hm.mono.roots h.2.2.2⟩

/-- A new link from its two binary clauses. -/
theorem linkW_new {t : Solver} {l r : Lit} (hl : ActW t l) (hr : ActW t r) (h1 : t.BinWatched (NOT l) r)
    (h2 : t.BinWatched l (NOT r)) : ActW t l ∧ ActW t r ∧ SubB t [NOT l, r] ∧ SubB t [l, NOT r] :=
  ⟨hl, hr, Or.inr ⟨_, _, h1, Or.inl (by simp), Or.inl (by simp)⟩, Or.inr ⟨_, _, h2, Or.inl (by simp), Or.inl (by simp)⟩⟩

/-- The propagation invariant after a step of the solver that keeps the closure. -/
theorem WIE.of_step {ex : Nat} {s0 : Solver} {c : Closure} {s t : Solver} (h : WIE ex Φ s0 c s)
    (hS : SearchInv Φ t) (hl : t.level = 0) (hp : t.propagate = t.trailL.length) (hi : t.inconsistent = false)
    (hm : IMono s t) (hW : WStep s t) (hN : NSame s.flags s.asg t.flags t.asg s.vars.toNat)
    (ht : t.terminationFlagged = false) : WIE ex Φ s0 c t := by
  have hv := hW.vars
  have AW : ∀ y, ActW s y → ActW t y := fun y hy => actW_step h.inv.inv.core hS.inv.core hW hN hy
  refine ⟨hS, hl, hp, hi, h.cont.trans (hm.cont hS.inv.core), by rw [hv]; exact h.ci,
    fun id hid hg => ⟨AW _ (h.lits id hid hg).1, fun x hx => AW x ((h.lits id hid hg).2 x hx)⟩, h.shape,
    fun i hi' hne => ?_, by rw [hv]; exact h.rneg, h.itec.imp (fun C hC => Sub.mono hm.mono hC), h.occ, h.xnd, ht,
    h.occb, by rw [hv]; exact h.sch, h.hdl, by rw [hv]; exact h.sched, h.schd⟩
  rw [hv] at hi'
  exact linkW_old h.inv.inv.core hS.inv.core hm hW hN (h.links i hi' hne)

theorem scr_back {x : Solver} {M M' : ByteArray} {A A' : U32Vec} {T : Bool} (hm : x.marks = M') (ha : x.analyzed = A')
    (ht : x.terminationFlagged = T) : ({ scrSet M A T x with marks := M', analyzed := A' } : Solver) = x := by
  subst hm ha ht; rfl

theorem lcu_fields {s : Solver} {x : Lit} (hp : s.LearnPre x) :
    (s.learnCongruenceUnit x hp).2.marks = s.marks ∧ (s.learnCongruenceUnit x hp).2.analyzed = s.analyzed ∧
    (s.learnCongruenceUnit x hp).2.terminationFlagged = s.terminationFlagged := by
  have e2 := congrArg Prod.snd (learnCongruenceUnit_scr s.marks s.analyzed s.terminationFlagged hp hp)
  have m1 := congrArg Solver.marks e2
  have m2 := congrArg Solver.analyzed e2
  have m3 := congrArg Solver.terminationFlagged e2
  exact ⟨m1, m2, m3⟩

theorem learnedUnit_term (s : Solver) (x : Lit) : (s.learnedUnit x).terminationFlagged = s.terminationFlagged := by
  have m := congrArg Solver.terminationFlagged (learnedUnit_scr s.marks s.analyzed s.terminationFlagged s x)
  exact m

theorem ppG_term (s : Solver) (f : Bool) : (s.probingPropagateG none f).1.terminationFlagged = s.terminationFlagged := by
  have m := congrArg (fun r => r.1.terminationFlagged) (probingPropagateG_scr s.marks s.analyzed s.terminationFlagged s f)
  exact m

theorem binWatched_of_watches {s t : Solver} (h : t.watches = s.watches) (a b : Lit) :
    t.BinWatched a b ↔ s.BinWatched a b := by
  unfold BinWatched Solver.entries watchesOf; rw [h]

theorem unas_of {s : Solver} (hc : s.Core) {x : Lit} (h1 : ¬ vTrue (s.value x) = true)
    (h2 : ¬ vFalse (s.value x) = true) : s.value x = 0 := by
  rcases val_dom hc x with e | e | e
  · exact e
  · rw [e] at h1; exact absurd rfl h1
  · rw [e] at h2; exact absurd rfl h2

theorem lcwOK_learnedUnit {s : Solver} (h : LcwOK s) (x : Lit) : LcwOK (s.learnedUnit x) := by
  obtain ⟨e1, e2⟩ := learnedUnit_lcw s x
  intro e
  rw [e1, (learnedUnit_frame (s := s) x).2.1]
  exact h (by rw [← e2]; exact e)

/-- `learn_congruence_unit` on an implied unit, on the solver of the propagation invariant. -/
theorem learnUnit_core {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {x : Lit}
    (hx : ActW s x) (himp : Implied Φ [x]) :
    s.LearnPre x ∧ ∀ hp, WOE ex Φ s0 c (s.learnCongruenceUnit x hp).2 ∧ WStep s (s.learnCongruenceUnit x hp).2 ∧
      (s.learnCongruenceUnit x hp).1 = !(s.learnCongruenceUnit x hp).2.inconsistent ∧
      ((s.learnCongruenceUnit x hp).2.inconsistent = false → vTrue ((s.learnCongruenceUnit x hp).2.value x) = true) ∧
      ((s.learnCongruenceUnit x hp).2.inconsistent = false → LcwOK s → LcwOK (s.learnCongruenceUnit x hp).2) := by
  have hS := h.inv
  have hc := hS.inv.core
  have key : ∀ (h1 : ¬ vTrue (s.value x) = true) (h2 : ¬ vFalse (s.value x) = true),
      (¬ s.IsTrue x ∧ ¬ s.IsFalse x) ∧ nvF s.flags s.asg (IDX x).toNat = false := by
    intro h1 h2
    have h0 := unas_of hc h1 h2
    refine ⟨⟨fun ht => (by rw [val_true.mp ht] at h0; cases h0), fun hf => (by rw [val_false.mp hf] at h0; cases h0)⟩, ?_⟩
    unfold nvF; rw [hx.2 h0]; rfl
  refine ⟨fun h1 h2 => ?_, fun hp => ?_⟩
  · obtain ⟨hun, hnv⟩ := key h1 h2
    have l1 := (learnedUnit_spec hS hx.1 hun hnv himp).1
    exact propPre_of_sinv l1.inv l1.invS
  unfold learnCongruenceUnit
  by_cases h1 : vTrue (s.value x) = true
  · rw [dite_eq_left h1]
    exact ⟨⟨fun e => (by rw [h.inc] at e; cases e), fun _ => h⟩, WStep.self s, by rw [h.inc]; rfl, fun _ => h1,
      fun _ hl => hl⟩
  rw [dite_eq_right h1]
  by_cases h2 : vFalse (s.value x) = true
  · rw [dite_eq_left h2]
    refine ⟨⟨fun _ => ⟨unsat_of_false_implied hS h.lvl himp (val_false.mpr (by simpa [vFalse] using h2)), h.lvl,
      h.term⟩, fun e => (by cases e)⟩, ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, List.prefix_refl _,
      fun e => (by cases e), fun _ _ hb => hb⟩, rfl, fun e => (by cases e), fun e => (by cases e)⟩
  rw [dite_eq_right h2]
  obtain ⟨hun, hnv⟩ := key h1 h2
  obtain ⟨l1, l2⟩ := learnedUnit_spec hS hx.1 hun hnv himp
  obtain ⟨f1, f2, -, f4⟩ := learnedUnit_frame (s := s) x
  have hflg : Flg (s.learnedUnit x) = Flg s := flg_of_anaSide (assign_anaSide s s.probing 0 false x UNIT_REASON)
  have hN1 : NSame s.flags s.asg (s.learnedUnit x).flags (s.learnedUnit x).asg s.vars.toNat :=
    (actF_solverAssign hS.act.core hc hx.1 hun hnv s.probing 0 false UNIT_REASON).2
  have hkv : kv (s.learnedUnit x).asg = kv s.asg := by
    show kv (s.assign s.probing 0 false x UNIT_REASON).asg = _
    rw [assign_asg_eq]; exact kv_assign _ _ _ _ _ _
  have htr : (s.learnedUnit x).trailL = s.trailL ++ [x] := by
    show (s.assign s.probing 0 false x UNIT_REASON).asg.trail.view = _
    rw [assign_asg_eq]; exact U32Vec.view_push _ _
  have hT : (s.learnedUnit x).IsTrue x := (learnedUnit_isTrue hc hx.1 x).mpr (Or.inl rfl)
  have hbw : ∀ a b, (s.learnedUnit x).BinWatched a b ↔ s.BinWatched a b :=
    binWatched_of_watches (learnedUnit_lcw s x).1
  have hlc : LcwOK s → LcwOK (s.learnedUnit x) := fun hl => lcwOK_learnedUnit hl x
  rw [probingPropagate_eqG]
  obtain ⟨p1, p2⟩ := ppNF_spec l1 (by rw [f1, h.lvl])
  obtain ⟨g1, g2, ⟨ext, g3⟩, g4, g5, g6, g7, -⟩ := ppNF_frame l1 (by rw [f1, h.lvl])
  have m1 := mono_root hS.inv h.lvl l1.inv.core l2.mono
  have k1 := probingPropagateG_kv (s.learnedUnit x)
  have t1 := ppG_term (s.learnedUnit x) false
  have lc1 := fun hl => probingPropagateG_lcwOK (s.learnedUnit x) none false (hlc hl)
  generalize (s.learnedUnit x).probingPropagateG none false = R at p1 p2 g1 g2 g3 g4 g5 g6 g7 k1 t1 lc1
  obtain ⟨t, cf⟩ := R
  dsimp only at p1 p2 g1 g2 g3 g4 g5 g6 g7 k1 t1 lc1 ⊢
  have hterm : t.terminationFlagged = s.terminationFlagged := t1.trans (learnedUnit_term s x)
  cases cf with
  | none =>
    simp only [Option.isNone_none, ↓reduceIte]
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := p1 rfl
    have hinc : t.inconsistent = false := by rw [q7, f4, h.inc]
    have hv : t.vars = s.vars := q5.trans f2
    have hm : IMono s t := l2.trans q3
    have hN : NSame s.flags s.asg t.flags t.asg s.vars.toNat := hN1.trans (by rw [← f2]; exact q8)
    have hmv := mono_root hS.inv h.lvl q1.inv.core hm.mono
    have hWS : WStep s t := ⟨hv, g1.trans (Flg.options hflg), by rw [q4, h.lvl], hterm, g2.trans (Flg.probing hflg), hmv,
      ⟨[x] ++ ext, by rw [g3, htr, List.append_assoc]⟩, fun _ => cnt_of_kv hS q1 (k1.trans hkv),
      fun a b hab => (q9 a b).mpr ((hbw a b).mpr hab)⟩
    refine ⟨⟨fun e => (by rw [hinc] at e; cases e), fun _ => WIE.of_step h q1 q4 q2 hinc hm hWS hN
      (hterm.trans h.term)⟩, hWS, by rw [hinc]; rfl, fun _ => ?_, fun _ hl => lc1 hl⟩
    have := mono_root l1.inv (by rw [f1, h.lvl]) q1.inv.core q3.mono x (by rw [val_true.mp hT]; decide)
    rw [this, val_true.mp hT]; rfl
  | some cc =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨q1, q2, q3⟩ := p2 (by simp)
    refine ⟨⟨fun _ => ⟨q2, q3, hterm.trans h.term⟩, fun e => (by rw [q1] at e; cases e)⟩, ?_, by rw [q1]; rfl,
      fun e => (by rw [q1] at e; cases e), fun e => (by rw [q1] at e; cases e)⟩
    exact ⟨g4.trans f2, g1.trans (Flg.options hflg), by rw [g5, f1], hterm, g2.trans (Flg.probing hflg),
      fun l hl => by rw [g7 l (by rw [m1 l hl]; exact hl), m1 l hl], ⟨[x] ++ ext, by rw [g3, htr, List.append_assoc]⟩,
      fun e => (by rw [q1] at e; cases e), fun a b hab => (g6 a b).mpr ((hbw a b).mpr hab)⟩

/-- `learn_congruence_unit` on an implied unit, with any marks and analyzed stack. -/
theorem learnUnitW {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s)
    (M : ByteArray) (A : U32Vec) {x : Lit} (hx : ActW s x) (himp : Implied Φ [x]) :
    ({ s with marks := M, analyzed := A } : Solver).LearnPre x ∧ ∀ hp,
      let r := ({ s with marks := M, analyzed := A } : Solver).learnCongruenceUnit x hp
      r.2.marks = M ∧ r.2.analyzed = A ∧
      WOE ex Φ s0 c { r.2 with marks := s.marks, analyzed := s.analyzed } ∧ WStep s r.2 ∧
      r.1 = !r.2.inconsistent ∧ (r.2.inconsistent = false → vTrue (r.2.value x) = true) ∧
      (r.2.inconsistent = false → LcwOK s → LcwOK r.2) := by
  obtain ⟨hp0, H⟩ := learnUnit_core h hx himp
  refine ⟨learnPre_scr M A s.terminationFlagged hp0, fun hp => ?_⟩
  intro r
  have hr : r = ((s.learnCongruenceUnit x hp0).1, scrSet M A s.terminationFlagged (s.learnCongruenceUnit x hp0).2) :=
    learnCongruenceUnit_scr M A s.terminationFlagged hp0 hp
  rw [hr]
  obtain ⟨k1, k2, k3, k4, k5⟩ := H hp0
  obtain ⟨f1, f2, f3⟩ := lcu_fields hp0
  refine ⟨rfl, rfl, ?_, k2.scr M A, k3, k4, k5⟩
  rw [scr_back f1 f2 f3]; exact k1

/-- `kissat_new_binary_clause` on two unassigned active literals keeps the search invariant. -/
theorem newBin_spec {s : Solver} (hS : SearchInv Φ s) {a b : Lit} (ha : s.ValidLit a) (hb : s.ValidLit b)
    (hab : a ≠ b) (hnt : b ≠ NOT a) (himp : Implied Φ [a, b]) (h0a : s.value a = 0) (h0b : s.value b = 0)
    (hfa : actF s.flags (IDX a).toNat = true) (hfb : actF s.flags (IDX b).toNat = true) :
    SearchInv Φ (s.newBinaryClauseAux false true a b) ∧ IMono s (s.newBinaryClauseAux false true a b) ∧
    (s.newBinaryClauseAux false true a b).BinWatched a b ∧ (∀ x y, s.BinWatched x y → (s.newBinaryClauseAux false true a b).BinWatched x y) ∧
    (s.newBinaryClauseAux false true a b).asg = s.asg ∧ Flg (s.newBinaryClauseAux false true a b) = Flg s ∧
    (s.newBinaryClauseAux false true a b).level = s.level ∧ (s.newBinaryClauseAux false true a b).propagate = s.propagate ∧
    (s.newBinaryClauseAux false true a b).vars = s.vars ∧ actF (s.newBinaryClauseAux false true a b).flags = actF s.flags ∧
    (s.newBinaryClauseAux false true a b).terminationFlagged = s.terminationFlagged ∧
    (s.newBinaryClauseAux false true a b).marks = s.marks ∧ (s.newBinaryClauseAux false true a b).analyzed = s.analyzed := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -, n11⟩ := newBinaryClause_spec hS.inv ha hb hab himp
  have nB := newBinaryClauseAux_aux s false true a b
  have nF := actF_newBinaryClauseAux s false true a b
  have nX := fxS_newBinaryClauseAux s false true a b
  have nQ := hq_newBinaryClauseAux s false true a b
  have nK := ukey_newBinaryClauseAux s false true a b
  have nZ := newBinaryClauseAux_szA s false true a b
  have nW := (newBinary_quiet s false a b).same.watches
  have W2 := (watchBinary_ws hS.inv.ws ha hb hab).2.1
  have nT : (s.newBinaryClauseAux false true a b).terminationFlagged = s.terminationFlagged := by
    have e := newBinaryClauseAux_scr s.marks s.analyzed s.terminationFlagged s false true a b
    rw [scrSet_self] at e
    rw [e, scrSet_term]
  have hflg := flg_of_anaSide n5
  generalize s.newBinaryClauseAux false true a b = t at n1 n2 n3 n4 n5 n6 n7 n8 n9 n11 nB nF nX nQ nK nZ nW nT hflg ⊢
  have eF : ∀ l, t.IsFalse l ↔ s.IsFalse l := by intro l; unfold IsFalse; rw [n4]
  have nfa : ¬ t.IsFalse a := fun e => by rw [val_false.mp ((eF a).mp e)] at h0a; cases h0a
  have nfb : ¬ t.IsFalse b := fun e => by rw [val_false.mp ((eF b).mp e)] at h0b; cases h0b
  have hab2 : ∀ x y, t.BinWatched x y ↔ s.BinWatched x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    intro x y; rw [binWatched_of_watches nW]; exact W2 x y
  have hcl : t.clause = s.clause := congrArg (fun x => x.1) n5
  have hrefs : ∀ r ∈ s.refsL, r ∈ t.refsL := fun r hr => by unfold refsL at *; rw [nB.2.2]; exact hr
  refine ⟨⟨n1, fun c hc => ?_, fun i bb hbb => ?_, by rw [hcl]; exact hS.clauseEmpty,
    by rw [Flg.inconsistent hflg]; exact hS.incons, by rw [Flg.watching hflg]; exact hS.watching, hS.imp.flg hflg,
    by unfold MarksClean; rw [nB.1, n9]; exact hS.marks, hS.ll.mono nB.2.1 hrefs,
    hS.act.of_db nF n4 n9 nQ.1 nQ.2.1 nQ.2.2 nX nK (fun c hc => ?_),
    hS.x.of_new (anaSide_li n5) (LiveSub.of_arena nB.2.2) hrefs (fun c hc => ?_) (rsn_of_arena nB.2.2),
    by rw [anaSide_levels n5]; exact hS.levelsEmpty, by rw [anaSide_shrinkable n5]; exact hS.shrinkEmpty,
    by rw [anaSide_analyzed n5]; exact hS.anaEmpty, hS.cap.mono nZ n9⟩,
    IMono.of n11 hflg, n3, fun x y h => (hab2 x y).mpr (Or.inl h), n4, hflg, n6, n7, n9, nF, nT, nB.1,
    anaSide_analyzed n5⟩
  · rcases (n2 c).mp hc with hold | rfl | rfl
    · unfold InvS; rw [n7]; exact (invSAt_congr n4 n8 _ c).mpr (hS.invS c hold)
    · refine ⟨fun w0 w1 rest he k hy => ?_, fun _ _ _ _ he => by simp at he⟩
      simp at he; obtain ⟨rfl, rfl, -⟩ := he
      exact absurd hy.1 nfb
    · refine ⟨fun w0 w1 rest he k hy => ?_, fun _ _ _ _ he => by simp at he⟩
      simp at he; obtain ⟨rfl, rfl, -⟩ := he
      exact absurd hy.1 nfa
  · have e : t.abit i bb = s.abit i bb := by unfold Solver.abit Solver.abits; rw [n4]
    rw [e]; exact hS.clean i bb hbb
  · rcases (n2 c).mp hc with h' | rfl | rfl
    · exact Or.inl h'
    · right; intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact hfa
      · exact hfb
    · right; intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact hfb
      · exact hfa
  · rcases (n2 c).mp hc with h' | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (NoTaut.pair hnt)
    · exact Or.inr (NoTaut.pair (fun e => hnt (by rw [e, NOT_NOT])))

theorem validW_ne {s : Solver} (hS : SearchInv Φ s) {y : Lit} (hy : s.ValidLit y) : y ≠ INVALID_LIT := by
  intro e
  have h1 := hS.inv.ws.varsBound
  have h2 := validLit_lt hy
  rw [e] at h2; unfold INVALID_LIT at h2; simp at h2; omega

theorem implied_not_false {s : Solver} (h : SearchInv Φ s) (hl : s.level = 0) {y : Lit}
    (hf : vFalse (s.value y) = true) : Implied Φ [NOT y] := by
  have ht := isTrue_not h.inv.core (val_false.mpr (by simpa [vFalse] using hf))
  exact h.inv.roots _ ht (rootTrue_of h.inv hl ht).2

/-- The unit of `add_binary_clause` is an active literal implied by the formula. -/
theorem abcUnit_spec {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {a b : Lit}
    (ha : ActW s a) (hb : ActW s b) (himp : Implied Φ [a, b]) (h5 : (abcUnit s a b != INVALID_LIT) = true) :
    ActW s (abcUnit s a b) ∧ Implied Φ [abcUnit s a b] := by
  revert h5
  unfold abcUnit
  by_cases e1 : (a == b) = true
  · rw [ite_eq_left e1]; intro _
    obtain rfl := beq_iff_eq.mp e1
    refine ⟨ha, Implied.unit himp (fun y hy hne => ?_)⟩
    simp at hy; exact absurd hy hne
  rw [ite_eq_right e1]
  by_cases e2 : (vFalse (s.value a) && s.value b == 0) = true
  · rw [ite_eq_left e2]; intro _
    refine ⟨hb, Implied.unit himp (fun y hy hne => ?_)⟩
    simp at hy; rcases hy with rfl | rfl
    · exact implied_not_false h.inv h.lvl (Bool.and_eq_true _ _ ▸ e2).1
    · exact absurd rfl hne
  rw [ite_eq_right e2]
  by_cases e3 : (s.value a == 0 && vFalse (s.value b)) = true
  · rw [ite_eq_left e3]; intro _
    refine ⟨ha, Implied.unit himp (fun y hy hne => ?_)⟩
    simp at hy; rcases hy with rfl | rfl
    · exact absurd rfl hne
    · exact implied_not_false h.inv h.lvl (Bool.and_eq_true _ _ ▸ e3).2
  rw [ite_eq_right e3]; intro h5; simp at h5

theorem abcUnit_invalid' {s : Solver} {l k : Lit} (hlk : l ≠ k) (h0l : s.value l = 0) (h0k : s.value k = 0) :
    abcUnit s l k = INVALID_LIT := by
  unfold abcUnit
  simp [h0l, h0k, hlk, vFalse]

/-- `add_binary_clause` without a unit: both literals are unassigned and distinct. -/
theorem abc_unas {s : Solver} (hS : SearchInv Φ s) {a b : Lit} (ha : s.ValidLit a) (hb : s.ValidLit b)
    (hnf : ¬ (vFalse (s.value a) = true ∧ vFalse (s.value b) = true)) (h3 : ¬ vTrue (s.value a) = true)
    (h4 : ¬ vTrue (s.value b) = true) (h5 : ¬ (abcUnit s a b != INVALID_LIT) = true) :
    a ≠ b ∧ s.value a = 0 ∧ s.value b = 0 := by
  have hc := hS.inv.core
  have hu : abcUnit s a b = INVALID_LIT := by simpa using h5
  have na := validW_ne hS ha
  have nb := validW_ne hS hb
  unfold abcUnit at hu
  have hab : a ≠ b := by
    intro e; rw [ite_eq_left (beq_iff_eq.mpr e)] at hu; exact na hu
  rw [ite_eq_right (fun e => hab (beq_iff_eq.mp e))] at hu
  have hva : s.value a = 0 := by
    rcases val_dom hc a with e | e | e
    · exact e
    · rw [e] at h3; exact absurd rfl h3
    · rcases val_dom hc b with f | f | f
      · rw [ite_eq_left (by rw [e, f]; rfl)] at hu; exact absurd hu nb
      · rw [f] at h4; exact absurd rfl h4
      · exact absurd ⟨by rw [e]; rfl, by rw [f]; rfl⟩ hnf
  have hvb : s.value b = 0 := by
    rcases val_dom hc b with f | f | f
    · exact f
    · rw [f] at h4; exact absurd rfl h4
    · rw [ite_eq_right (by rw [hva]; simp [vFalse]), ite_eq_left (by rw [hva, f]; rfl)] at hu; exact absurd hu na
  exact ⟨hab, hva, hvb⟩

/-- `add_binary_clause` on two distinct unassigned literals of a consistent watching state adds a
  watched binary clause. -/
theorem addBinaryClause_new {c : Closure} {s : Solver} {a b : Lit} (hp : AbcPre s a b)
    (hi : s.inconsistent = false) (hw : s.watching = true) (hn : a ≠ NOT b)
    (h0a : s.value a = 0) (h0b : s.value b = 0) (hu : abcUnit s a b = INVALID_LIT) :
    c.addBinaryClause s a b hp = (c, s.newBinaryClauseAux false true a b) := by
  unfold addBinaryClause
  rw [dite_eq_right (by rw [hi]; decide), dite_eq_right (fun e => hn (beq_iff_eq.mp e))]
  rw [dite_eq_right (by rw [h0a]; decide), dite_eq_right (by rw [h0b]; decide),
    dite_eq_right (by rw [hu]; decide), ite_eq_left hw]
  rfl

/-- The step of a new binary clause on two distinct unassigned literals. -/
theorem newBin_wie {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {a b : Lit}
    (ha : ActW s a) (hb : ActW s b) (himp : Implied Φ [a, b]) (hab : a ≠ b) (hn : a ≠ NOT b)
    (h0a : s.value a = 0) (h0b : s.value b = 0) :
    WIE ex Φ s0 c (s.newBinaryClauseAux false true a b) ∧ WStep s (s.newBinaryClauseAux false true a b) ∧
    (s.newBinaryClauseAux false true a b).BinWatched a b ∧
    (s.newBinaryClauseAux false true a b).marks = s.marks ∧
    (s.newBinaryClauseAux false true a b).analyzed = s.analyzed ∧
    (s.newBinaryClauseAux false true a b).asg = s.asg := by
  have hnt : b ≠ NOT a := fun e => hn (by rw [e, NOT_NOT])
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ :=
    newBin_spec h.inv ha.1 hb.1 hab hnt himp h0a h0b (ha.2 h0a) (hb.2 h0b)
  generalize s.newBinaryClauseAux false true a b = t at n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 ⊢
  have htr : t.trailL = s.trailL := by unfold trailL; rw [n5]
  have hN : NSame s.flags s.asg t.flags t.asg s.vars.toNat := fun v _ => by unfold nvF asgF; rw [n10, n5]
  have hval : ∀ l, t.value l = s.value l := fun l => by unfold Solver.value; rw [n5]
  have hW : WStep s t := ⟨n9, Flg.options n6, n7, n11, Flg.probing n6, fun l _ => hval l,
    by rw [htr]; exact List.prefix_refl _, fun _ => by rw [n5], n4⟩
  exact ⟨WIE.of_step h n1 (by rw [n7, h.lvl]) (by rw [n8, htr, h.prop]) (by rw [Flg.inconsistent n6, h.inc]) n2 hW hN
    (n11.trans h.term), hW, n3, n12, n13, n5⟩

/-- `add_binary_clause` at the propagated root. -/
theorem addBin_core {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {a b : Lit}
    (ha : ActW s a) (hb : ActW s b) (himp : Implied Φ [a, b])
    (hnf : ¬ (vFalse (s.value a) = true ∧ vFalse (s.value b) = true)) :
    AbcPre s a b ∧ ∀ hp, (c.addBinaryClause s a b hp).1 = c ∧
      WOE ex Φ s0 c (c.addBinaryClause s a b hp).2 ∧ WStep s (c.addBinaryClause s a b hp).2 ∧
      (c.addBinaryClause s a b hp).2.marks = s.marks ∧ (c.addBinaryClause s a b hp).2.analyzed = s.analyzed ∧
      (s.value a = 0 → s.value b = 0 → a ≠ b → a ≠ NOT b →
        (c.addBinaryClause s a b hp).2.BinWatched a b ∧ (c.addBinaryClause s a b hp).2.inconsistent = false) := by
  have hS := h.inv
  refine ⟨fun _ _ _ _ h5 => (learnUnit_core h (abcUnit_spec h ha hb himp h5).1 (abcUnit_spec h ha hb himp h5).2).1,
    fun hp => ?_⟩
  have triv : WOE ex Φ s0 c s ∧ WStep s s ∧ s.marks = s.marks ∧ s.analyzed = s.analyzed :=
    ⟨⟨fun e => (by rw [h.inc] at e; cases e), fun _ => h⟩, WStep.self s, rfl, rfl⟩
  by_cases hq : s.value a = 0 ∧ s.value b = 0 ∧ a ≠ b ∧ a ≠ NOT b
  · obtain ⟨h0a, h0b, hab, hn⟩ := hq
    rw [addBinaryClause_new hp h.inc hS.watching hn h0a h0b (abcUnit_invalid' hab h0a h0b)]
    obtain ⟨w1, w2, w3, w4, w5, -⟩ := newBin_wie h ha hb himp hab hn h0a h0b
    exact ⟨rfl, ⟨fun e => (by rw [w1.inc] at e; cases e), fun _ => w1⟩, w2, w4, w5, fun _ _ _ _ => ⟨w3, w1.inc⟩⟩
  have hq' : ∀ (P : Prop), s.value a = 0 → s.value b = 0 → a ≠ b → a ≠ NOT b → P :=
    fun _ h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hq
  unfold addBinaryClause
  by_cases h1 : s.inconsistent = true
  · rw [dite_eq_left h1]; exact ⟨rfl, triv.1, triv.2.1, rfl, rfl, hq' _⟩
  rw [dite_eq_right h1]
  by_cases h2 : (a == NOT b) = true
  · rw [dite_eq_left h2]; exact ⟨rfl, triv.1, triv.2.1, rfl, rfl, hq' _⟩
  rw [dite_eq_right h2]
  by_cases h3 : vTrue (s.value a) = true
  · rw [dite_eq_left h3]; exact ⟨rfl, triv.1, triv.2.1, rfl, rfl, hq' _⟩
  rw [dite_eq_right h3]
  by_cases h4 : vTrue (s.value b) = true
  · rw [dite_eq_left h4]; exact ⟨rfl, triv.1, triv.2.1, rfl, rfl, hq' _⟩
  rw [dite_eq_right h4]
  by_cases h5 : (abcUnit s a b != INVALID_LIT) = true
  · rw [dite_eq_left h5]
    obtain ⟨-, H⟩ := learnUnit_core h (abcUnit_spec h ha hb himp h5).1 (abcUnit_spec h ha hb himp h5).2
    obtain ⟨k1, k2, -⟩ := H (hp h1 h2 h3 h4 h5)
    obtain ⟨f1, f2, -⟩ := lcu_fields (hp h1 h2 h3 h4 h5)
    exact ⟨rfl, k1, k2, f1, f2, hq' _⟩
  obtain ⟨hab, h0a, h0b⟩ := abc_unas hS ha.1 hb.1 hnf h3 h4 h5
  exact absurd ⟨h0a, h0b, hab, fun e => h2 (beq_iff_eq.mpr e)⟩ hq

/-! ### Merging: the closure -/

theorem schedLit_fields (c : Closure) (L : Lit) :
    (c.scheduleLiteral L).repr = c.repr ∧ (c.scheduleLiteral L).gates = c.gates ∧
    (c.scheduleLiteral L).occurrences = c.occurrences ∧ (c.scheduleLiteral L).table = c.table ∧
    (c.scheduleLiteral L).lits = c.lits ∧ (c.scheduleLiteral L).units = c.units ∧
    (c.scheduleLiteral L).head = c.head ∧ (c.scheduleLiteral L).scheduled.size = c.scheduled.size ∧
    (c.scheduleLiteral L).schedule.size ≤ c.schedule.size + 1 ∧
    c.schedule.size ≤ (c.scheduleLiteral L).schedule.size ∧
    (∀ l ∈ (c.scheduleLiteral L).schedule.toList, l ∈ c.schedule.toList ∨ l = L) ∧
    ((∀ i : Nat, c.scheduled[i]! = true → 0 < c.schedule.size) →
      (∀ i : Nat, (c.scheduleLiteral L).scheduled[i]! = true → 0 < (c.scheduleLiteral L).schedule.size) ∧
      0 < (c.scheduleLiteral L).schedule.size) := by
  unfold scheduleLiteral; dsimp only; split
  · next hs => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_succ _, Nat.le_refl _, fun l h => Or.inl h,
      fun H => ⟨H, H _ hs⟩⟩
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Array.size_set! _ _ _, by simp, by simp, fun l h => ?_,
      fun _ => ⟨fun _ _ => by simp, by simp⟩⟩
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h
    exact h

theorem countP_range_drop (p q : Nat → Bool) (j : Nat) (hpq : ∀ i, i ≠ j → q i = p i) (hp : p j = true)
    (hq : q j = false) : ∀ n, j < n → (List.range n).countP q + 1 = (List.range n).countP p
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [List.range_succ, List.countP_append, List.countP_append]
    simp only [List.countP_cons, List.countP_nil]
    by_cases e : j = n
    · subst e
      have : (List.range j).countP q = (List.range j).countP p :=
        List.countP_congr (fun x hx => by rw [hpq x (by simp at hx; omega)])
      rw [this, hp, hq]; simp
    · have := countP_range_drop p q j hpq hp hq n (by omega)
      rw [hpq n (Ne.symm e)]; omega

/-- The roots of a representative array. -/
def rootsA (r : Array Lit) : Nat := (List.range r.size).countP (fun i => r[i]! == UInt32.ofNat i)

theorem roots_eqA (c : Closure) : c.roots = rootsA c.repr := rfl

theorem rootsA_set {r : Array Lit} {j : Nat} {v : Lit} (hj : j < r.size) (hroot : r[j]! = litOf j)
    (hv : v ≠ litOf j) : rootsA (r.set! j v) + 1 = rootsA r := by
  unfold rootsA
  rw [Array.size_set!]
  refine countP_range_drop _ _ j (fun i hi => ?_) ?_ ?_ _ hj
  · rw [getElem!_set!_ite, ite_eq_right (fun h => hi h.1.symm)]
  · rw [hroot]; simp
  · rw [getElem!_set!_ite, ite_eq_left ⟨rfl, hj⟩]; simpa using hv

theorem toNat_litOf' {i : Nat} (hi : i < 2 ^ 32) : (litOf i).toNat = i := by
  unfold litOf; simp [Nat.mod_eq_of_lt hi]

theorem forall₂_imp' {R S : Lit → Lit → Prop} (H : ∀ a b, R a b → S a b) :
    ∀ {l1 l2 : List Lit}, List.Forall₂ R l1 l2 → List.Forall₂ S l1 l2
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (H _ _ h) (forall₂_imp' H t)

theorem set2_get' {a : Array Lit} {i j : Nat} {x y : Lit} (hi : i < a.size) (hj : j < a.size) (k : Nat) :
    ((a.set! i x).set! j y)[k]! = if k = j then y else if k = i then x else a[k]! := by
  rw [getElem!_set!_ite, getElem!_set!_ite, Array.size_set!]
  by_cases e1 : j = k
  · rw [ite_eq_left ⟨e1, hj⟩, ite_eq_left e1.symm]
  · rw [ite_eq_right (fun h => e1 h.1), ite_eq_right (Ne.symm e1)]
    by_cases e2 : i = k
    · rw [ite_eq_left ⟨e2, hi⟩, ite_eq_left e2.symm]
    · rw [ite_eq_right (fun h => e2 h.1), ite_eq_right (Ne.symm e2)]

/-- Changing only roots of the representatives keeps the classes. -/
theorem reprLoop_coarse' (r r' : Array Lit) (h : ∀ i : Nat, (r[i]!).toNat ≤ i) (h' : ∀ i : Nat, (r'[i]!).toNat ≤ i)
    (hag : ∀ y : Lit, r[y.toNat]! ≠ y → r'[y.toNat]! = r[y.toNat]!) (x : Lit) :
    reprLoop r' h' x = reprLoop r' h' (reprLoop r h x) := by
  induction x using reprLoop.induct r h with
  | case1 res next hn => rw [reprLoop_eq r h res, ite_eq_left hn]
  | case2 res next hn ih =>
    rw [reprLoop_eq r h res, ite_eq_right hn, ← ih]
    have e : r'[res.toNat]! = r[res.toNat]! := hag res (fun e => hn e.symm)
    rw [reprLoop_eq r' h' res, ite_eq_right (by rw [e]; exact hn), e]

/-- The facts on the closure after the two `repr` updates of a merge of the root `L` into `S`. -/
structure MergeR (n : Nat) (c C : Closure) (L S : Lit) : Prop where
  repr : C.repr = (c.repr.set! L.toNat S).set! (NOT L).toNat (NOT S)
  size : c.repr.size = n
  n32 : n < 2 ^ 32
  even : n % 2 = 0
  lt : L.toNat < n
  ne : L ≠ S
  nn : L ≠ NOT S
  rL : c.repr[L.toNat]! = L
  rneg : ReprNeg n c

theorem MergeR.nlt {n : Nat} {c C : Closure} {L S : Lit} (h : MergeR n c C L S) : (NOT L).toNat < n := NOT_lt h.even h.lt

theorem MergeR.rNL {n : Nat} {c C : Closure} {L S : Lit} (h : MergeR n c C L S) : c.repr[(NOT L).toNat]! = NOT L := by
  have := h.rneg L.toNat h.lt; rw [litOf_toNat, h.rL] at this; exact this

theorem MergeR.get {n : Nat} {c C : Closure} {L S : Lit} (h : MergeR n c C L S) (k : Nat) :
    C.repr[k]! = if k = (NOT L).toNat then NOT S else if k = L.toNat then S else c.repr[k]! := by
  rw [h.repr]; exact set2_get' (by rw [h.size]; exact h.lt) (by rw [h.size]; exact h.nlt) k

theorem MergeR.hne {n : Nat} {c C : Closure} {L S : Lit} (_h : MergeR n c C L S) : (NOT L).toNat ≠ L.toNat :=
  fun e => NOT_ne L (UInt32.toNat_inj.mp e)

theorem MergeR.gL {n : Nat} {c C : Closure} {L S : Lit} (h : MergeR n c C L S) : C.repr[L.toNat]! = S := by
  rw [h.get, ite_eq_right (Ne.symm h.hne), ite_eq_left rfl]

theorem MergeR.gNL {n : Nat} {c C : Closure} {L S : Lit} (h : MergeR n c C L S) : C.repr[(NOT L).toNat]! = NOT S := by
  rw [h.get, ite_eq_left rfl]

theorem MergeR.gO {n : Nat} {c C : Closure} {L S : Lit} (h : MergeR n c C L S) {k : Nat} (h1 : k ≠ L.toNat)
    (h2 : k ≠ (NOT L).toNat) : C.repr[k]! = c.repr[k]! := by
  rw [h.get, ite_eq_right h2, ite_eq_right h1]

theorem MergeR.rsize {n : Nat} {c C : Closure} {L S : Lit} (h : MergeR n c C L S) : C.repr.size = n := by
  rw [h.repr, Array.size_set!, Array.size_set!]; exact h.size

/-- The merge removes two roots. -/
theorem MergeR.roots {n : Nat} {c C : Closure} {L S : Lit} (h : MergeR n c C L S) : C.roots + 2 = c.roots := by
  have hL : L.toNat < c.repr.size := by rw [h.size]; exact h.lt
  have hNL : (NOT L).toNat < (c.repr.set! L.toNat S).size := by rw [Array.size_set!, h.size]; exact h.nlt
  have e1 := rootsA_set hL (by rw [litOf_toNat]; exact h.rL) (by rw [litOf_toNat]; exact Ne.symm h.ne)
  have e2 := rootsA_set (r := c.repr.set! L.toNat S) (v := NOT S) hNL
    (by rw [getElem!_set!_ite, ite_eq_right (fun e => h.hne e.1.symm), litOf_toNat]; exact h.rNL)
    (by rw [litOf_toNat]; exact fun e => h.ne (NOT_inj e).symm)
  rw [roots_eqA, roots_eqA, h.repr]; omega

theorem MergeR.hag {n : Nat} {c C : Closure} {L S : Lit} (h : MergeR n c C L S) :
    ∀ y : Lit, c.repr[y.toNat]! ≠ y → C.repr[y.toNat]! = c.repr[y.toNat]! := by
  intro y hy
  refine h.gO (fun e => hy ?_) (fun e => hy ?_)
  · rw [UInt32.toNat_inj.mp e]; exact h.rL
  · rw [UInt32.toNat_inj.mp e]; exact h.rNL

theorem MergeR.cls {n : Nat} {c C : Closure} {L S : Lit} (h : MergeR n c C L S) :
    ∀ x y, SameCls c x y → SameCls C x y := by
  intro x y e
  unfold SameCls findRepr at *
  rw [reprLoop_coarse' c.repr C.repr c.hrepr C.hrepr h.hag x, reprLoop_coarse' c.repr C.repr c.hrepr C.hrepr h.hag y, e]

/-- The links after a merge: the old links and the two new ones. -/
theorem MergeR.links {n : Nat} {c C : Closure} {L S : Lit} (h : MergeR n c C L S) {P Q : Lit → Lit → Prop}
    (hl : Links P n c) (hPQ : ∀ l r, P l r → Q l r) (h1 : Q L S) (h2 : Q (NOT L) (NOT S)) : Links Q n C := by
  intro i hi hne'
  by_cases e1 : i = (NOT L).toNat
  · subst e1; rw [h.gNL, litOf_toNat]; exact h2
  · by_cases e2 : i = L.toNat
    · subst e2; rw [h.gL, litOf_toNat]; exact h1
    · rw [h.gO e2 e1] at hne' ⊢
      exact hPQ _ _ (hl i hi hne')

theorem MergeR.reprNeg {n : Nat} {c C : Closure} {L S : Lit} (h : MergeR n c C L S) : ReprNeg n C := by
  intro i hi
  have hx : (litOf i).toNat = i := toNat_litOf' (by have := h.n32; omega)
  by_cases e1 : litOf i = L
  · have ei : i = L.toNat := by rw [← hx, e1]
    rw [e1, h.gNL, ei, h.gL]
  · by_cases e2 : litOf i = NOT L
    · have ei : i = (NOT L).toNat := by rw [← hx, e2]
      rw [e2, NOT_NOT, h.gL, ei, h.gNL, NOT_NOT]
    · have h1 : (NOT (litOf i)).toNat ≠ L.toNat := fun e => e2 (by rw [← UInt32.toNat_inj.mp e, NOT_NOT])
      have h2 : (NOT (litOf i)).toNat ≠ (NOT L).toNat := fun e => e1 (NOT_inj (UInt32.toNat_inj.mp e))
      have h3 : i ≠ L.toNat := fun e => e1 (by rw [e, litOf_toNat])
      have h4 : i ≠ (NOT L).toNat := fun e => e2 (by rw [e, litOf_toNat])
      rw [h.gO h1 h2, h.gO h3 h4]; exact h.rneg i hi

theorem ITEC.coarse {Q Q' : List Lit → Prop} {c C : Closure} (h : ITEC Q c) (hg : C.gates = c.gates)
    (hcls : ∀ x y, SameCls c x y → SameCls C x y) (hQ : ∀ d, Q d → Q' d) : ITEC Q' C := by
  intro id hid hgb ht D hD
  rw [hg] at hid hgb ht hD
  obtain ⟨C0, hq, hf⟩ := h id hid hgb ht D hD
  exact ⟨C0, hQ C0 hq, forall₂_imp' hcls hf⟩

theorem findRepr_of_repr {c c' : Closure} (e : c'.repr = c.repr) (x : Lit) : c'.findRepr x = c.findRepr x := by
  unfold findRepr
  have : ∀ (r : Array Lit) (h1 : ∀ i : Nat, (r[i]!).toNat ≤ i), r = c.repr →
      reprLoop r h1 x = reprLoop c.repr c.hrepr x := by
    intro r h1 e; subst e; rfl
  exact this _ _ e

theorem actW_notW {s : Solver} (hc : s.Core) {x : Lit} (h : ActW s x) : ActW s (NOT x) :=
  ⟨validLit_not h.1, fun h0 => by rw [IDX_NOT]; exact h.2 ((val_not0 hc x).mp h0)⟩

/-- `schedule_literal` after a merge keeps the scheduled literals in the schedule. -/
theorem schd_merge {c C : Closure} (L : Lit) (hsch : ∀ i : Nat, c.scheduled[i]! = true → 0 < c.schedule.size)
    (hs : C.schedule = c.schedule) (hsz : C.scheduled = c.scheduled) :
    ∀ i : Nat, (C.scheduleLiteral L).scheduled[i]! = true → 0 < (C.scheduleLiteral L).schedule.size :=
  ((schedLit_fields C L).2.2.2.2.2.2.2.2.2.2.2 (by rw [hs, hsz]; exact hsch)).1

/-- The propagation invariant after a merge of the root `L` into `S`, on a solver with the two
  binary clauses of the merge. -/
theorem WIE.merge {ex : Nat} {s0 : Solver} {c : Closure} {s t : Solver} (h : WIE ex Φ s0 c s) {L S : Lit}
    (hL : ActW s L) (hSa : ActW s S) (hne : L ≠ S) (hnn : L ≠ NOT S) (hsv : SameVal Φ L S)
    (hrL : c.repr[L.toNat]! = L)
    (hS : SearchInv Φ t) (hl : t.level = 0) (hp : t.propagate = t.trailL.length) (hi : t.inconsistent = false)
    (hm : IMono s t) (hW : WStep s t) (hN : NSame s.flags s.asg t.flags t.asg s.vars.toNat)
    (ht : t.terminationFlagged = false) (hb1 : t.BinWatched (NOT L) S) (hb2 : t.BinWatched L (NOT S))
    {C : Closure} (hr : C.repr = (c.repr.set! L.toNat S).set! (NOT L).toNat (NOT S)) (hg : C.gates = c.gates)
    (ho : C.occurrences = c.occurrences) (htb : C.table = c.table) (hs : C.schedule = c.schedule)
    (hhd : C.head = c.head) (hsz : C.scheduled = c.scheduled) :
    WIE ex Φ s0 (C.scheduleLiteral L) t := by
  have hcs := h.inv.inv.core
  have hct := hS.inv.core
  have hv := hW.vars
  have M : MergeR (2 * s.vars.toNat) c C L S := ⟨hr, h.ci.rsize, by have := h.inv.inv.ws.varsBound; omega,
    by omega, validLit_lt hL.1, hne, hnn, hrL, h.rneg⟩
  obtain ⟨s1, s2, s4, s5, -, -, s10, s11, -, s9, s12, -⟩ := schedLit_fields C L
  have hschd := schd_merge L h.schd hs hsz
  generalize C.scheduleLiteral L = c' at s1 s2 s4 s5 s10 s11 s9 s12 hschd
  have AW : ∀ y, ActW s y → ActW t y := fun y hy => actW_step hcs hct hW hN hy
  have hLC := M.links h.links (fun l r hP => linkW_old hcs hct hm hW hN hP)
    (linkW_new (AW L hL) (AW S hSa) hb1 hb2)
    (linkW_new (AW _ (actW_notW hcs hL)) (AW _ (actW_notW hcs hSa)) (by rw [NOT_NOT]; exact hb2)
      (by rw [NOT_NOT]; exact hb1))
  have hRN := M.reprNeg
  have hcls : ∀ x y, SameCls c x y → SameCls c' x y := fun x y e => by
    have := M.cls x y e; unfold SameCls at *; rw [findRepr_of_repr s1, findRepr_of_repr s1]; exact this
  exact {
    inv := hS, lvl := hl, prop := hp, inc := hi, cont := h.cont.trans (hm.cont hct)
    ci := by
      rw [hv]
      refine ⟨by rw [s1]; exact M.rsize, by rw [s1, hr]; exact (h.ci.repr.set hsv).set hsv.not, ?_, ?_⟩
      · unfold TableOK; rw [s5, s2, htb, hg]; exact h.ci.tab
      · rw [s2, hg]; exact h.ci.gates
    lits := by
      unfold GLits; rw [s2, hg]
      exact fun id hid hgb => ⟨AW _ (h.lits id hid hgb).1, fun x hx => AW x ((h.lits id hid hgb).2 x hx)⟩
    shape := by unfold GShape; rw [s2, hg]; exact h.shape
    links := by rw [hv]; unfold Links at hLC ⊢; rw [s1]; exact hLC
    rneg := by rw [hv]; unfold ReprNeg at hRN ⊢; rw [s1]; exact hRN
    itec := ITEC.coarse h.itec (s2.trans hg) hcls (fun d hd => Sub.mono hm.mono hd)
    occ := by unfold OccITE; rw [s4, s2, ho, hg]; exact h.occ
    xnd := by unfold XorND; rw [s2, hg]; exact h.xnd
    term := ht
    occb := by rw [s4, s2, ho, hg]; exact h.occb
    sch := fun l hl' => by
      rw [hv]
      rcases s12 l hl' with e | e
      · rw [hs] at e; exact h.sch l e
      · rw [e]; exact validLit_lt hL.1
    hdl := by rw [s10, hhd]; exact Nat.le_trans h.hdl (by rw [← hs]; exact s9)
    sched := by rw [s11, hsz, hv]; exact h.sched
    schd := hschd }

/-! ### Merging: the solver -/

/-- The facts on the result of `merge_literals` at the propagated root. -/
abbrev MRes (ex : Nat) (Φ : (Nat → Bool) → Prop) (s0 : Solver) (c : Closure) (s : Solver) (lit other : Lit)
    (m : Bool × Closure × Solver) : Prop :=
  m.2.2.marks = s.marks ∧ m.2.2.analyzed = s.analyzed ∧ WOE ex Φ s0 m.2.1 m.2.2 ∧ WStep s m.2.2 ∧
    MStepW c m.2.1 ∧
    ((∀ i : Nat, c.scheduled[i]! = true → 0 < c.schedule.size) → m.2.2.inconsistent = false → LB c s →
      LB m.2.1 m.2.2) ∧
    (s.value lit = 0 → s.value other = 0 → c.findRepr lit ≠ c.findRepr other → m.2.2.inconsistent = false →
      m.2.1.roots < c.roots) ∧
    (s.value lit = 0 → s.value other ≠ 0 → m.2.2.inconsistent = false → m.2.2.value lit ≠ 0)

theorem MStepW.refl (c : Closure) : MStepW c c := ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩

theorem mres_same {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {lit other : Lit}
    (hv : s.value lit = 0 → s.value other ≠ 0 → False)
    (hrt : s.value lit = 0 → s.value other = 0 → c.findRepr lit ≠ c.findRepr other → False) :
    MRes ex Φ s0 c s lit other (false, c, s) :=
  ⟨rfl, rfl, ⟨fun e => (by rw [h.inc] at e; cases e), fun _ => h⟩, WStep.self s, MStepW.refl c,
    fun _ _ hb => hb, fun a b d _ => (hrt a b d).elim, fun a b _ => (hv a b).elim⟩

theorem mres_incons {ex : Nat} {s0 : Solver} {c : Closure} {s t : Solver} {lit other : Lit}
    (hi : t.inconsistent = true) (hu : ¬ ∃ β, Φ β) (hl : t.level = 0) (ht : t.terminationFlagged = false)
    (hm : t.marks = s.marks) (ha : t.analyzed = s.analyzed) (hW : WStep s t) :
    MRes ex Φ s0 c s lit other (false, c, t) :=
  ⟨hm, ha, ⟨fun _ => ⟨hu, hl, ht⟩, fun e => (by rw [hi] at e; cases e)⟩, hW, MStepW.refl c,
    fun _ e => (by rw [hi] at e; cases e), fun _ _ _ e => (by rw [hi] at e; cases e),
    fun _ _ e => (by rw [hi] at e; cases e)⟩

theorem mres_unit {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {lit other u : Lit}
    (hu : ActW s u) (himp : Implied Φ [u]) (hp : s.LearnPre u)
    (hv : s.value lit = 0 → s.value other ≠ 0 → u = lit ∨ u = NOT lit)
    (hrt : s.value lit = 0 → s.value other = 0 → False) :
    MRes ex Φ s0 c s lit other (false, c, (s.learnCongruenceUnit u hp).2) := by
  obtain ⟨-, H⟩ := learnUnit_core h hu himp
  obtain ⟨k1, k2, -, k4, k5⟩ := H hp
  obtain ⟨f1, f2, -⟩ := lcu_fields hp
  refine ⟨f1, f2, k1, k2, MStepW.refl c, fun _ hi hb e => ?_, fun a b _ _ => (hrt a b).elim, fun a b hi => ?_⟩
  · rcases hb e with hb | hb
    · exact Or.inl (k5 hi hb)
    · exact Or.inr hb
  · have hT := k4 hi
    have hc : (s.learnCongruenceUnit u hp).2.Core := (k1.2 hi).inv.inv.core
    rcases hv a b with rfl | rfl
    · intro e; rw [e] at hT; cases hT
    · intro e; rw [(val_not0 hc lit).mpr e] at hT; cases hT

/-- The merge branch of `merge_literals` after the two binary clauses. -/
theorem mres_merge' {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s)
    {lit other L S : Lit} (hL : ActW s L) (hSa : ActW s S) (hne : L ≠ S) (hnn : L ≠ NOT S) (hsv : SameVal Φ L S)
    (hrL : c.repr[L.toNat]! = L) (hvL : s.value L = 0) (hvS : s.value S = 0)
    (hlit : s.value lit = 0 → s.value other ≠ 0 → False)
    {c2 : Closure} (e2r : c2.repr = (c.repr.set! L.toNat S).set! (NOT L).toNat (NOT S)) (e2g : c2.gates = c.gates)
    (e2o : c2.occurrences = c.occurrences) (e2t : c2.table = c.table) (e2s : c2.schedule = c.schedule)
    (e2h : c2.head = c.head) (e2d : c2.scheduled = c.scheduled) (e2l : c2.lits = c.lits) (e2u : c2.units = c.units) :
    MRes ex Φ s0 c s lit other (true, c2.scheduleLiteral L,
      INC! ((s.newBinaryClauseAux false true (NOT L) S).newBinaryClauseAux false true L (NOT S)) congruent) := by
  have hcs := h.inv.inv.core
  have hNL := actW_notW hcs hL
  have hNS := actW_notW hcs hSa
  have vNL : s.value (NOT L) = 0 := (val_not0 hcs L).mpr hvL
  have vNS : s.value (NOT S) = 0 := (val_not0 hcs S).mpr hvS
  have hne1 : NOT L ≠ S := fun e => hnn (by rw [← e, NOT_NOT])
  have hnt1 : S ≠ NOT (NOT L) := by rw [NOT_NOT]; exact Ne.symm hne
  have hnt2 : NOT S ≠ NOT L := fun e => hne (NOT_inj e).symm
  have M : MergeR (2 * s.vars.toNat) c c2 L S := ⟨e2r, h.ci.rsize, by have := h.inv.inv.ws.varsBound; omega,
    by omega, validLit_lt hL.1, hne, hnn, hrL, h.rneg⟩
  have hroots := M.roots
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ :=
    newBin_spec h.inv hNL.1 hSa.1 hne1 hnt1 hsv.implied1 vNL hvS (hNL.2 vNL) (hSa.2 hvS)
  generalize s.newBinaryClauseAux false true (NOT L) S = s1 at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 ⊢
  have hval1 : ∀ l, s1.value l = s.value l := fun l => by unfold Solver.value; rw [a5]
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ :=
    newBin_spec a1 (by unfold ValidLit; rw [a9]; exact hL.1) (by unfold ValidLit; rw [a9]; exact hNS.1) hnn hnt2
      hsv.implied2 (by rw [hval1]; exact hvL) (by rw [hval1]; exact vNS) (by rw [a10]; exact hL.2 hvL)
      (by rw [a10]; exact hNS.2 vNS)
  generalize s1.newBinaryClauseAux false true L (NOT S) = s2 at b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 ⊢
  have hf : SFr (INC! s2 congruent) s2 := by sf_rfl
  have tw : (INC! s2 congruent).watches = s2.watches := rfl
  have ta : (INC! s2 congruent).asg = s2.asg := rfl
  have tl : (INC! s2 congruent).level = s2.level := rfl
  have tp : (INC! s2 congruent).propagate = s2.propagate := rfl
  have tv : (INC! s2 congruent).vars = s2.vars := rfl
  have tf : (INC! s2 congruent).flags = s2.flags := rfl
  have tF : Flg (INC! s2 congruent) = Flg s2 := rfl
  have tt : (INC! s2 congruent).terminationFlagged = s2.terminationFlagged := rfl
  have tm : (INC! s2 congruent).marks = s2.marks := rfl
  have tn : (INC! s2 congruent).analyzed = s2.analyzed := rfl
  have hS := hf.searchInv b1
  have hm2 := hf.imono
  generalize INC! s2 congruent = t at hf tw ta tl tp tv tf tF tt tm tn hS hm2 ⊢
  have hasg : t.asg = s.asg := ta.trans (b5.trans a5)
  have hval : ∀ l, t.value l = s.value l := fun l => by unfold Solver.value; rw [hasg]
  have htr : t.trailL = s.trailL := by unfold trailL; rw [hasg]
  have hFl : Flg t = Flg s := tF.trans (b6.trans a6)
  have hW : WStep s t := ⟨tv.trans (b9.trans a9), Flg.options hFl, tl.trans (b7.trans a7), tt.trans (b11.trans a11),
    Flg.probing hFl, fun l _ => hval l, by rw [htr]; exact List.prefix_refl _, fun _ => by rw [hasg],
    fun x y hxy => (binWatched_of_watches tw x y).mpr (b4 x y (a4 x y hxy))⟩
  have hN : NSame s.flags s.asg t.flags t.asg s.vars.toNat := fun v _ => by
    unfold nvF asgF; rw [tf, b10, a10, hasg]
  have hi : t.inconsistent = false := by rw [Flg.inconsistent hFl, h.inc]
  have hb1 : t.BinWatched (NOT L) S := (binWatched_of_watches tw _ _).mpr (b4 _ _ a3)
  have hb2 : t.BinWatched L (NOT S) := (binWatched_of_watches tw _ _).mpr b3
  have hwie := WIE.merge h hL hSa hne hnn hsv hrL hS (by rw [tl, b7, a7, h.lvl]) (by rw [tp, b8, a8, htr, h.prop]) hi
    (a2.trans (b2.trans hm2)) hW hN (by rw [tt, b11, a11, h.term]) hb1 hb2 e2r e2g e2o e2t e2s e2h e2d
  obtain ⟨r1, r2, r4, r5, r6, r7, r10, -, r9, -, -, r12⟩ := schedLit_fields c2 L
  have hrC : (c2.scheduleLiteral L).roots = c2.roots := by rw [roots_eqA, roots_eqA, r1]
  refine ⟨tm.trans (b12.trans a12), tn.trans (b13.trans a13), ⟨fun e => (by rw [hi] at e; cases e), fun _ => hwie⟩,
    hW, ⟨r2.trans e2g, r4.trans e2o, r5.trans e2t, r6.trans e2l, r7.trans e2u, r10.trans e2h,
      (show (c2.scheduleLiteral L).roots ≤ c.roots by omega),
      (show (c2.scheduleLiteral L).roots + (c2.scheduleLiteral L).schedule.size ≤ c.roots + c.schedule.size by
        rw [← e2s]; omega)⟩, fun hsch _ _ _ => Or.inr (r12 (by rw [e2s, e2d]; exact hsch)).2,
    fun _ _ _ _ => (show (c2.scheduleLiteral L).roots < c.roots by omega), fun a b _ => (hlit a b).elim⟩

/-- The larger and the smaller representative of a merge. -/
structure LSW (Φ : (Nat → Bool) → Prop) (s : Solver) (c : Closure) (L S : Lit) : Prop where
  aL : ActW s L
  aS : ActW s S
  ne : L ≠ S
  nn : L ≠ NOT S
  sv : SameVal Φ L S
  rL : c.repr[L.toNat]! = L
  vL : s.value L = 0
  vS : s.value S = 0

/-- The merge branch of `merge_literals`. -/
theorem mres_merge {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s)
    {lit other L S : Lit} (F : LSW Φ s c L S) (hlit : s.value lit = 0 → s.value other ≠ 0 → False)
    {c2 : Closure} (e2r : c2.repr = (c.repr.set! L.toNat S).set! (NOT L).toNat (NOT S)) (e2g : c2.gates = c.gates)
    (e2o : c2.occurrences = c.occurrences) (e2t : c2.table = c.table) (e2s : c2.schedule = c.schedule)
    (e2h : c2.head = c.head) (e2d : c2.scheduled = c.scheduled) (e2l : c2.lits = c.lits) (e2u : c2.units = c.units)
    (q1 : AbcPre s (NOT L) S) (q2 : AbcPre (c2.addBinaryClause s (NOT L) S q1).2 L (NOT S)) :
    MRes ex Φ s0 c s lit other (true, ((c2.addBinaryClause s (NOT L) S q1).1.addBinaryClause
      (c2.addBinaryClause s (NOT L) S q1).2 L (NOT S) q2).1.scheduleLiteral L,
      INC! ((c2.addBinaryClause s (NOT L) S q1).1.addBinaryClause (c2.addBinaryClause s (NOT L) S q1).2 L
        (NOT S) q2).2 congruent) := by
  have hcs := h.inv.inv.core
  have hNL := actW_notW hcs F.aL
  have hNS := actW_notW hcs F.aS
  have vNL : s.value (NOT L) = 0 := (val_not0 hcs L).mpr F.vL
  have vNS : s.value (NOT S) = 0 := (val_not0 hcs S).mpr F.vS
  have hne1 : NOT L ≠ S := fun e => F.nn (by rw [← e, NOT_NOT])
  have hn1 : NOT L ≠ NOT S := fun e => F.ne (NOT_inj e)
  have hnt1 : S ≠ NOT (NOT L) := by rw [NOT_NOT]; exact Ne.symm F.ne
  have hn2 : L ≠ NOT (NOT S) := by rw [NOT_NOT]; exact F.ne
  obtain ⟨a1, -, -, -, a5, a6, -, -, a9, -⟩ :=
    newBin_spec h.inv hNL.1 F.aS.1 hne1 hnt1 F.sv.implied1 vNL F.vS (hNL.2 vNL) (F.aS.2 F.vS)
  have e1 := addBinaryClause_new (c := c2) q1 h.inc h.inv.watching hn1 vNL F.vS (abcUnit_invalid' hne1 vNL F.vS)
  have eX : (c2.addBinaryClause s (NOT L) S q1).2 = s.newBinaryClauseAux false true (NOT L) S := by rw [e1]
  have eX1 : (c2.addBinaryClause s (NOT L) S q1).1 = c2 := by rw [e1]
  have hv1 : ∀ l, (s.newBinaryClauseAux false true (NOT L) S).value l = s.value l := fun l => by
    unfold Solver.value; rw [a5]
  have e2 := addBinaryClause_new (c := (c2.addBinaryClause s (NOT L) S q1).1)
    (s := (c2.addBinaryClause s (NOT L) S q1).2) q2 (by rw [eX, Flg.inconsistent a6]; exact h.inc)
    (by rw [eX, Flg.watching a6]; exact h.inv.watching) hn2 (by rw [eX, hv1]; exact F.vL) (by rw [eX, hv1]; exact vNS)
    (by rw [eX]; exact abcUnit_invalid' F.nn (by rw [hv1]; exact F.vL) (by rw [hv1]; exact vNS))
  have e : (c2.addBinaryClause s (NOT L) S q1).1.addBinaryClause (c2.addBinaryClause s (NOT L) S q1).2 L (NOT S) q2 =
      (c2, (s.newBinaryClauseAux false true (NOT L) S).newBinaryClauseAux false true L (NOT S)) := by
    rw [e2, eX1, eX]
  rw [e]
  exact mres_merge' h F.aL F.aS F.ne F.nn F.sv F.rL F.vL F.vS hlit e2r e2g e2o e2t e2s e2h e2d e2l e2u

theorem ls_ofW {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {lit other : Lit}
    (hl : ActW s lit) (ho : ActW s other) (hr : ¬ c.findRepr lit = c.findRepr other)
    (hn : ¬ c.findRepr lit = NOT (c.findRepr other)) (hsr : SameVal Φ (c.findRepr lit) (c.findRepr other))
    (h0l : s.value lit = 0) (h0o : s.value other = 0) :
    LSW Φ s c (if c.findRepr lit < c.findRepr other then c.findRepr other else c.findRepr lit)
      (if c.findRepr lit < c.findRepr other then c.findRepr lit else c.findRepr other) := by
  have vl : s.value (c.findRepr lit) = 0 := (reprVal' h lit hl.1).trans h0l
  have vo : s.value (c.findRepr other) = 0 := (reprVal' h other ho.1).trans h0o
  split
  · exact ⟨actW_repr h ho, actW_repr h hl, Ne.symm hr, fun e => hn (by rw [e, NOT_NOT]), hsr.symm,
      findRepr_fix c other, vo, vl⟩
  · exact ⟨actW_repr h hl, actW_repr h ho, hr, hn, hsr, findRepr_fix c lit, vl, vo⟩

theorem implied_true {s : Solver} (h : SearchInv Φ s) (hl : s.level = 0) {x : Lit} (hx : s.value x = 1) :
    Implied Φ [x] :=
  h.inv.roots x (val_true.mpr hx) (rootTrue_of h.inv hl (val_true.mpr hx)).2

theorem sv_imp {x y : Lit} (hs : SameVal Φ x y) (h : Implied Φ [x]) : Implied Φ [y] := by
  intro β hβ
  obtain ⟨z, hz, hv⟩ := h β hβ
  simp only [List.mem_singleton] at hz; subst hz
  exact ⟨y, List.mem_singleton.mpr rfl, by rw [← hs β hβ]; exact hv⟩

/-- The unit of `merge_literals` when one literal is assigned at the root. -/
theorem unit_of_assigned {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {x y : Lit}
    (hy : ActW s y) (hs : SameVal Φ x y) (h1 : (s.value x != 0) = true) :
    ActW s (if vFalse (s.value x) then NOT y else y) ∧ Implied Φ [if vFalse (s.value x) then NOT y else y] := by
  have hc := h.inv.inv.core
  by_cases hf : vFalse (s.value x) = true
  · rw [ite_eq_left hf]
    exact ⟨actW_notW hc hy, sv_imp hs.not (implied_not_false h.inv h.lvl hf)⟩
  · rw [ite_eq_right hf]
    have ht : s.value x = 1 := by
      rcases val_dom hc x with e | e | e
      · rw [e] at h1; exact absurd h1 (by decide)
      · exact e
      · rw [e] at hf; exact absurd rfl hf
    exact ⟨hy, sv_imp hs (implied_true h.inv h.lvl ht)⟩

/-- Opposite root values of two equivalent literals refute the formula. -/
theorem unsat_opp {s : Solver} (hS : SearchInv Φ s) (hl : s.level = 0) {x y : Lit} (hs : SameVal Φ x y)
    (h1 : s.value x ≠ 0) (h3 : (s.value x == (s.value y).neg) = true) : ¬ ∃ β, Φ β := by
  have hc := hS.inv.core
  have e3 : s.value x = (s.value y).neg := beq_iff_eq.mp h3
  rintro ⟨β, hβ⟩
  rcases val_dom hc x with ex | ex | ex
  · exact h1 ex
  · have hy : s.value y = 0xFF := by
      rcases val_dom hc y with ey | ey | ey
      · rw [ex, ey] at e3; exact absurd e3 (by decide)
      · rw [ex, ey] at e3; exact absurd e3 (by decide)
      · exact ey
    have i1 := implied_true hS hl ex β hβ
    have i2 := implied_not_false hS hl (y := y) (by rw [hy]; rfl) β hβ
    simp only [List.mem_singleton, exists_eq_left] at i1 i2
    rw [hs β hβ] at i1; rw [litVal_NOT, i1] at i2; cases i2
  · have hy : s.value y = 1 := by
      rcases val_dom hc y with ey | ey | ey
      · rw [ex, ey] at e3; exact absurd e3 (by decide)
      · exact ey
      · rw [ex, ey] at e3; exact absurd e3 (by decide)
    have i1 := implied_not_false hS hl (y := x) (by rw [ex]; rfl) β hβ
    have i2 := implied_true hS hl hy β hβ
    simp only [List.mem_singleton, exists_eq_left] at i1 i2
    rw [← hs β hβ] at i2; rw [litVal_NOT, i2] at i1; cases i1

/-- Complementary representatives of two equivalent literals refute the formula. -/
theorem unsat_clash {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {lit other : Lit}
    (hl : ActW s lit) (ho : ActW s other) (hs : SameVal Φ lit other)
    (hn : c.findRepr lit = NOT (c.findRepr other)) : ¬ ∃ β, Φ β := by
  rintro ⟨β, hβ⟩
  have e1 := findRepr_val h.ci.repr (validLit_lt hl.1) β hβ
  have e2 := findRepr_val h.ci.repr (validLit_lt ho.1) β hβ
  rw [hn, litVal_NOT, ← e2, ← hs β hβ] at e1
  cases hb : litVal β lit <;> rw [hb] at e1 <;> simp at e1

theorem wstep_incons (s : Solver) : WStep s { s with inconsistent := true } :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, List.prefix_refl _, fun e => (by cases e),
    fun a b hb => (binWatched_of_watches (t := { s with inconsistent := true }) rfl a b).mpr hb⟩

theorem wstep_incons_lu {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {x : Lit}
    (hx : ActW s x) (h0 : s.value x = 0) (hu : ¬ ∃ β, Φ β) :
    WStep s { s.learnedUnit x with inconsistent := true } := by
  have hS := h.inv
  have hun : ¬ s.IsTrue x ∧ ¬ s.IsFalse x :=
    ⟨fun ht => (by rw [val_true.mp ht] at h0; cases h0), fun hf => (by rw [val_false.mp hf] at h0; cases h0)⟩
  have hnv : nvF s.flags s.asg (IDX x).toNat = false := by unfold nvF; rw [hx.2 h0]; rfl
  obtain ⟨l1, l2⟩ := learnedUnit_spec hS hx.1 hun hnv (fun β hβ => (hu ⟨β, hβ⟩).elim)
  obtain ⟨f1, f2, -, -⟩ := learnedUnit_frame (s := s) x
  have hflg : Flg (s.learnedUnit x) = Flg s := flg_of_anaSide (assign_anaSide s s.probing 0 false x UNIT_REASON)
  have htr : (s.learnedUnit x).trailL = s.trailL ++ [x] := by
    show (s.assign s.probing 0 false x UNIT_REASON).asg.trail.view = _
    rw [assign_asg_eq]; exact U32Vec.view_push _ _
  have m1 := mono_root hS.inv h.lvl l1.inv.core l2.mono
  exact ⟨f2, (Flg.options hflg : (s.learnedUnit x).options = s.options), f1, learnedUnit_term s x,
    (Flg.probing hflg : (s.learnedUnit x).probing = s.probing), m1, ⟨[x], htr.symm⟩,
    fun e => (by cases e),
    fun a b hb => (binWatched_of_watches (t := { s.learnedUnit x with inconsistent := true })
      (learnedUnit_lcw s x).1 a b).mpr hb⟩

theorem abcPre_pairW {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {L S : Lit}
    (F : LSW Φ s c L S) :
    AbcPre s (NOT L) S ∧
      ∀ (c1 : Closure) (h1 : AbcPre s (NOT L) S), AbcPre (c1.addBinaryClause s (NOT L) S h1).2 L (NOT S) := by
  have hcs := h.inv.inv.core
  have hNL := actW_notW hcs F.aL
  have vNL : s.value (NOT L) = 0 := (val_not0 hcs L).mpr F.vL
  have vNS : s.value (NOT S) = 0 := (val_not0 hcs S).mpr F.vS
  have hne1 : NOT L ≠ S := fun e => F.nn (by rw [← e, NOT_NOT])
  have hn1 : NOT L ≠ NOT S := fun e => F.ne (NOT_inj e)
  have hnt1 : S ≠ NOT (NOT L) := by rw [NOT_NOT]; exact Ne.symm F.ne
  have a5 := (newBin_spec h.inv hNL.1 F.aS.1 hne1 hnt1 F.sv.implied1 vNL F.vS (hNL.2 vNL) (F.aS.2 F.vS)).2.2.2.2.1
  have hv1 : ∀ l, (s.newBinaryClauseAux false true (NOT L) S).value l = s.value l := fun l => by
    unfold Solver.value; rw [a5]
  refine ⟨fun _ _ _ _ h5 => ?_, fun c1 h1 => ?_⟩
  · rw [abcUnit_invalid' hne1 vNL F.vS] at h5; exact absurd h5 (by decide)
  · rw [addBinaryClause_new h1 h.inc h.inv.watching hn1 vNL F.vS (abcUnit_invalid' hne1 vNL F.vS)]
    intro _ _ _ _ h5
    have hu := abcUnit_invalid' (s := s.newBinaryClauseAux false true (NOT L) S) F.nn (by rw [hv1]; exact F.vL)
      (by rw [hv1]; exact vNS)
    have h5' : (abcUnit (s.newBinaryClauseAux false true (NOT L) S) L (NOT S) != INVALID_LIT) = true := h5
    rw [hu] at h5'; exact absurd h5' (by decide)

/-- `merge_literals` on two equivalent literals, on the propagation invariant. -/
theorem merge_core {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {lit other : Lit}
    (hl : ActW s lit) (ho : ActW s other) (hs : SameVal Φ lit other) :
    c.MergePre s lit other ∧ ∀ hm, MRes ex Φ s0 c s lit other (c.mergeLiterals s lit other hm) := by
  have hsr : SameVal Φ (c.findRepr lit) (c.findRepr other) :=
    (findRepr_val h.ci.repr (validLit_lt hl.1)).symm.trans (hs.trans (findRepr_val h.ci.repr (validLit_lt ho.1)))
  have hrl := reprVal' h lit hl.1
  have hro := reprVal' h other ho.1
  refine ⟨?_, fun hm => ?_⟩
  · unfold MergePre
    dsimp only
    intro hr
    refine ⟨fun h1 _ _ => (learnUnit_core h (unit_of_assigned h ho hs h1).1 (unit_of_assigned h ho hs h1).2).1,
      fun _ h4 => (learnUnit_core h (unit_of_assigned h hl hs.symm h4).1 (unit_of_assigned h hl hs.symm h4).2).1,
      fun h1 h4 hn => abcPre_pairW h (ls_ofW h hl ho hr hn hsr (by simpa using h1) (by simpa using h4))⟩
  unfold mergeLiterals
  dsimp only
  by_cases hr : c.findRepr lit = c.findRepr other
  · rw [dite_eq_left hr]
    exact mres_same h (fun a b => b (by rw [← hro, ← hr, hrl, a])) (fun _ _ d => d hr)
  rw [dite_eq_right hr]
  by_cases h1 : (s.value lit != 0) = true
  · rw [dite_eq_left h1]
    have hnz : s.value lit ≠ 0 := by simpa using h1
    by_cases h2 : (s.value lit == s.value other) = true
    · rw [dite_eq_left h2]; exact mres_same h (fun a _ => hnz a) (fun a _ _ => hnz a)
    rw [dite_eq_right h2]
    by_cases h3 : (s.value lit == (s.value other).neg) = true
    · rw [dite_eq_left h3]
      exact mres_incons rfl (unsat_opp h.inv h.lvl hs hnz h3) h.lvl h.term rfl rfl (wstep_incons s)
    rw [dite_eq_right h3]
    exact mres_unit h (unit_of_assigned h ho hs h1).1 (unit_of_assigned h ho hs h1).2 _
      (fun a _ => (hnz a).elim) (fun a _ => hnz a)
  rw [dite_eq_right h1]
  have h0l : s.value lit = 0 := by simpa using h1
  by_cases h4 : (s.value other != 0) = true
  · rw [dite_eq_left h4]
    have hnz : s.value other ≠ 0 := by simpa using h4
    refine mres_unit h (unit_of_assigned h hl hs.symm h4).1 (unit_of_assigned h hl hs.symm h4).2 _
      (fun _ _ => ?_) (fun _ b => hnz b)
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  rw [dite_eq_right h4]
  have h0o : s.value other = 0 := by simpa using h4
  by_cases hn : c.findRepr lit = NOT (c.findRepr other)
  · rw [dite_eq_left hn]
    have hu := unsat_clash h hl ho hs hn
    have F0 : ActW s (if c.findRepr lit < c.findRepr other then c.findRepr lit else c.findRepr other) ∧
        s.value (if c.findRepr lit < c.findRepr other then c.findRepr lit else c.findRepr other) = 0 := by
      split
      · exact ⟨actW_repr h hl, (reprVal' h lit hl.1).trans h0l⟩
      · exact ⟨actW_repr h ho, (reprVal' h other ho.1).trans h0o⟩
    exact mres_incons rfl hu (by rw [(learnedUnit_frame _).1, h.lvl]) (by rw [learnedUnit_term, h.term])
      (assign_marks s s.probing 0 false _ UNIT_REASON) (assign_analyzed s s.probing 0 false _ UNIT_REASON)
      (wstep_incons_lu h F0.1 F0.2 hu)
  rw [dite_eq_right hn]
  refine mres_merge h (ls_ofW h hl ho hr hn hsr h0l h0o) (fun _ b => b h0o) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _
  all_goals rfl

/-! ### The primitives -/

/-- A literal and its representative have the same value. -/
theorem reprVal {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) (x : Lit)
    (hx : s.ValidLit x) : s.value (c.findRepr x) = s.value x :=
  reprVal' h x hx

/-- `learn_congruence_unit` on an implied unit. -/
theorem learnUnitW_spec {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s)
    (M : ByteArray) (A : U32Vec) {x : Lit} (hx : ActW s x) (himp : Implied Φ [x]) :
    ({ s with marks := M, analyzed := A } : Solver).LearnPre x ∧ ∀ hp,
      let r := ({ s with marks := M, analyzed := A } : Solver).learnCongruenceUnit x hp
      r.2.marks = M ∧ r.2.analyzed = A ∧
      WOE ex Φ s0 c { r.2 with marks := s.marks, analyzed := s.analyzed } ∧ WStep s r.2 ∧
      r.1 = !r.2.inconsistent ∧ (r.2.inconsistent = false → vTrue (r.2.value x) = true) ∧
      (r.2.inconsistent = false → LcwOK s → LcwOK r.2) :=
  learnUnitW h M A hx himp

/-- `add_binary_clause` on an implied binary clause whose literals are not both false. -/
theorem addBinW_spec {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s) {a b : Lit}
    (ha : ActW s a) (hb : ActW s b) (himp : Implied Φ [a, b])
    (hnf : ¬ (vFalse (s.value a) = true ∧ vFalse (s.value b) = true)) :
    AbcPre s a b ∧ ∀ hp, (c.addBinaryClause s a b hp).1 = c ∧
      WOE ex Φ s0 c (c.addBinaryClause s a b hp).2 ∧ WStep s (c.addBinaryClause s a b hp).2 := by
  obtain ⟨hp0, H⟩ := addBin_core h ha hb himp hnf
  exact ⟨hp0, fun hp => ⟨(H hp).1, (H hp).2.1, (H hp).2.2.1⟩⟩

/-- `merge_literals` on two equivalent literals. -/
theorem mergeW_spec {ex : Nat} {s0 : Solver} {c : Closure} {s : Solver} (h : WIE ex Φ s0 c s)
    (M : ByteArray) (A : U32Vec) {lit other : Lit} (hl : ActW s lit) (ho : ActW s other)
    (hs : SameVal Φ lit other) :
    c.MergePre { s with marks := M, analyzed := A } lit other ∧ ∀ hm,
      let m := c.mergeLiterals { s with marks := M, analyzed := A } lit other hm
      m.2.2.marks = M ∧ m.2.2.analyzed = A ∧
      WOE ex Φ s0 m.2.1 { m.2.2 with marks := s.marks, analyzed := s.analyzed } ∧ WStep s m.2.2 ∧
      MStepW c m.2.1 ∧
      (m.2.2.inconsistent = false → LB c s → LB m.2.1 m.2.2) ∧
      (s.value lit = 0 → s.value other = 0 → c.findRepr lit ≠ c.findRepr other →
        m.2.2.inconsistent = false → m.2.1.roots < c.roots) ∧
      (s.value lit = 0 → s.value other ≠ 0 → m.2.2.inconsistent = false → m.2.2.value lit ≠ 0) := by
  obtain ⟨hp0, H⟩ := merge_core h hl ho hs
  refine ⟨mergePre_scr M A s.terminationFlagged hp0, fun hm => ?_⟩
  intro m
  have hmr : m = ((c.mergeLiterals s lit other hp0).1, (c.mergeLiterals s lit other hp0).2.1,
      scrSet M A s.terminationFlagged (c.mergeLiterals s lit other hp0).2.2) :=
    mergeLiterals_scr M A s.terminationFlagged c hp0 hm
  rw [hmr]
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := H hp0
  refine ⟨rfl, rfl, ?_, k4.scr M A, k5, fun hi hb => k6 h.schd hi hb, k7, k8⟩
  rw [scr_back k1 k2 k4.term]; exact k3

end Closure

end LeanKissat
