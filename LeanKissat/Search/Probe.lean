import LeanKissat.Search.Reorder
import LeanKissat.Search.Search
import LeanKissat.Search.Vivify
import LeanKissat.Search.Substitute
import LeanKissat.Search.ProbeCert
import LeanKissat.Search.Factor
import LeanKissat.Search.Sweep
import LeanKissat.Search.CongruenceMain

/-!
Probing (`probe.c`): the probing rounds with the binary clause backbone (`backbone.c`),
transitive reduction (`transitive.c`), substitution (`substitute.c`, in `Substitute.lean`) and
vivification (`vivify.c`, in `Vivify.lean`), congruence closure (`congruence.c`, in `Congruence.lean`
and `CongruenceMain.lean`), sweeping (`sweep.c`, in `Sweep.lean`) and factorization (`factor.c`, in
`Factor.lean`).

Counters of kind `METRIC` and `STATISTIC` are not kept (as everywhere in the port); only the
`COUNTER`s that steer the search are.
-/
namespace LeanKissat
namespace Solver

/-! ### Shared helpers -/

/-- Unassign the trail literals from position `i` on (`values[lit] = values[not_lit] = 0`; C walks
  down from the end, the result is the same). -/
def unassignFrom (values : ByteArray) (trail : U32Vec) (i : Nat) : ByteArray :=
  if i < trail.size then
    let lit := trail.get! i
    unassignFrom ((values.set! lit.toNat 0).set! (NOT lit).toNat 0) trail (i + 1)
  else values
termination_by trail.size - i

theorem unassignFrom_size (values : ByteArray) (trail : U32Vec) (i : Nat) :
    (unassignFrom values trail i).size = values.size := by
  rw [unassignFrom]
  split
  · rw [unassignFrom_size]; simp
  · rfl
termination_by trail.size - i

/-! ### The entry of congruence closure -/

/-- `kissat_congruence` (congruence.c, `Search/CongruenceMain.lean`). -/
def congruenceEntry (s : Solver) (h : CongPre s) : Bool × Solver := s.congruence h

/-! ### `backbone.c` -/

/-- `schedule_backbone_candidates` (backbone.c). -/
def scheduleBackboneCandidates (s : Solver) : Array Lit := Id.run do
  let mut cands : Array Lit := #[]
  let mut notRescheduled := 0
  for i in [0:s.vars.toNat] do
    let idx := UInt32.ofNat i
    let f := s.varFlags idx
    if f &&& VarFlags.active == 0 then continue
    let lit := LIT idx
    if f &&& VarFlags.backbone0 != 0 then cands := cands.push lit
    else notRescheduled := notRescheduled + 1
    if f &&& VarFlags.backbone1 != 0 then cands := cands.push (NOT lit)
    else notRescheduled := notRescheduled + 1
  if notRescheduled != 0 then
    for i in [0:s.vars.toNat] do
      let idx := UInt32.ofNat i
      let f := s.varFlags idx
      if f &&& VarFlags.active == 0 then continue
      let lit := LIT idx
      if f &&& VarFlags.backbone0 == 0 then cands := cands.push lit
      if f &&& VarFlags.backbone1 == 0 then cands := cands.push (NOT lit)
  return cands

/-- The backbone flag of a candidate literal. -/
@[inline] def backboneBit (lit : Lit) : UInt32 :=
  if NEGATED lit then VarFlags.backbone1 else VarFlags.backbone0

/-- `keep_backbone_candidates` (backbone.c). -/
def keepBackboneCandidates (s : Solver) (cands : Array Lit) : Solver := Id.run do
  let mut prioritized := 0
  let mut remain := 0
  for lit in cands do
    let idx := IDX lit
    if !s.isActive idx then continue
    remain := remain + 1
    if s.varFlags idx &&& backboneBit lit != 0 then prioritized := prioritized + 1
  if remain == 0 then return s
  if prioritized != 0 then return s
  let mut s := s
  for lit in cands do
    let idx := IDX lit
    if !s.isActive idx then continue
    s := s.setVarFlag idx (backboneBit lit) true
  return s

/-- `backbone_assign` (backbone.c): only the values, the trail, and the reason and level of the
  variable are written. -/
def backboneAssign (s : Solver) (lit : Lit) (reason : UInt32) : Solver :=
  let idx := IDX lit
  let level := s.level
  let a := s.asg
  let s := { s with asg := {} }
  { s with asg := { a with
      values := (a.values.set! lit.toNat VAL_TRUE).set! (NOT lit).toNat VAL_FALSE
      trail := a.trail.push lit
      aReason := a.aReason.set! idx.toNat reason
      aLevel := a.aLevel.set! idx.toNat level } }

theorem backboneAssign_frame (s : Solver) (lit : Lit) (reason : UInt32) :
    WFrame s (s.backboneAssign lit reason) := ⟨rfl, rfl, by simp [backboneAssign]⟩

/-- The watch loop of `backbone_propagate_literal` (backbone.c) over the watches `ws` of
  `NOT lit`. Returns the conflicting binary clause, if any, and the number of watch words
  touched. -/
def backbonePropLoop (stopEarly : Bool) (ws : WVec) (lit : Lit) (p : Nat) (s : Solver) :
    Solver × Option (Lit × Lit) × Nat :=
  if h : p < ws.size then
    let w := ws[p]
    if watchIsBinary w then
      let other := watchLit w
      let v := s.value other
      if vPos v then backbonePropLoop stopEarly ws lit (p + 1) s
      else if vNeg v then (s, some (NOT lit, other), p + 1)
      else backbonePropLoop stopEarly ws lit (p + 1) (s.backboneAssign other lit)
    else if stopEarly then (s, none, p + 1)
    else backbonePropLoop stopEarly ws lit (p + 2) s
  else (s, none, p)
termination_by ws.size - p

/-- The watch loop assigns only unassigned literals of binary watches. -/
theorem backbonePropLoop_meas (se : Bool) (ws : WVec) (lit : Lit) (p : Nat) (s : Solver)
    (hb : WBin (2 * s.vars.toNat) ws) (hv : 2 * s.vars.toNat ≤ s.asg.values.size) :
    PMeas s (backbonePropLoop se ws lit p s).1 := by
  rw [backbonePropLoop]
  split
  · rename_i hp
    dsimp only
    split
    · rename_i hbin
      split
      · exact backbonePropLoop_meas se ws lit (p + 1) s hb hv
      split
      · exact PMeas.refl s
      rename_i hpos hneg
      have hm : PMeas s (s.backboneAssign (watchLit ws[p]) lit) :=
        PMeas.assign (watchLit ws[p]) rfl rfl rfl (by simp [backboneAssign]) (hb.get hp hbin) hv
          (vZero (s.value (watchLit ws[p])) (by simpa using hpos) (by simpa using hneg))
      exact hm.trans (backbonePropLoop_meas se ws lit (p + 1) _ hb (by rw [hm.1.2.1, hm.1.2.2]; exact hv))
    · split
      · exact PMeas.refl s
      · exact backbonePropLoop_meas se ws lit (p + 2) s hb hv
  · exact PMeas.refl s
termination_by ws.size - p

/-- `backbone_propagate_literal` (backbone.c). On a conflict the clause is stored in
  `solver->conflict` (`kissat_binary_conflict`) and the ticks are not counted. -/
def backbonePropagateLiteral (s : Solver) (stopEarly : Bool) (lit : Lit) : Solver × Bool :=
  let (s, c, touched) := backbonePropLoop stopEarly (s.watchesOf (NOT lit)) lit 0 s
  match c with
  | some (a, b) => ({ s with conflictLit0 := a, conflictLit1 := b }, true)
  | none => ({ s with ticks := s.ticks + 1 + cacheLines (UInt64.ofNat touched) }, false)

theorem backbonePropagateLiteral_meas (s : Solver) (h : BinOK s) (se : Bool) (lit : Lit) :
    PMeas s (s.backbonePropagateLiteral se lit).1 := by
  unfold backbonePropagateLiteral
  have hm := backbonePropLoop_meas se (s.watchesOf (NOT lit)) lit 0 s (h.bins _) h.vsize
  generalize backbonePropLoop se (s.watchesOf (NOT lit)) lit 0 s = R at hm
  obtain ⟨t, c, touched⟩ := R
  dsimp only at hm ⊢
  cases c with
  | some ab => obtain ⟨a, b⟩ := ab; exact hm.trans (PMeas.of_frame ⟨rfl, rfl, rfl⟩ rfl rfl)
  | none => exact hm.trans (PMeas.of_frame ⟨rfl, rfl, rfl⟩ rfl rfl)

/-- The loop of `backbone_propagate` (backbone.c) from trail position `i`. It stops because every
  assignment fills a free slot of `values` (`BinOK`, `backbonePropagateLiteral_meas`). -/
def backbonePropagateLoop (stopEarly : Bool) (i : Nat) (s : Solver) (h : BinOK s) : Solver × Bool × Nat :=
  if hi : i < s.asg.trail.size then
    let r := s.backbonePropagateLiteral stopEarly (s.asg.trail.get! i)
    if r.2 then (r.1, true, i + 1)
    else backbonePropagateLoop stopEarly (i + 1) r.1 (h.of_frame (backbonePropagateLiteral_meas s h stopEarly _).1)
  else (s, false, i)
termination_by s.freeSlots + (s.asg.trail.size - i)
decreasing_by
  have := backbonePropagateLiteral_meas s h stopEarly (s.asg.trail.get! i)
  unfold PMeas at this
  omega

theorem backbonePropagateLoop_meas (se : Bool) (i : Nat) (s : Solver) (h : BinOK s) :
    PMeas s (backbonePropagateLoop se i s h).1 := by
  rw [backbonePropagateLoop]
  split
  · dsimp only
    split
    · exact backbonePropagateLiteral_meas s h se _
    · exact (backbonePropagateLiteral_meas s h se _).trans (backbonePropagateLoop_meas se (i + 1) _ _)
  · exact PMeas.refl s
termination_by s.freeSlots + (s.asg.trail.size - i)
decreasing_by
  have := backbonePropagateLiteral_meas s h se (s.asg.trail.get! i)
  unfold PMeas at this
  omega

/-- Port of `backbone_propagate` (backbone.c). -/
def backbonePropagate (s : Solver) (h : BinOK s) : Solver × Bool :=
  let stopEarly := s.largeClausesWatchedAfterBinaryClauses
  let s := { s with ticks := 0 }
  let saved := s.propagate
  let (s, c, i) := backbonePropagateLoop stopEarly saved s (h.of_frame ⟨rfl, rfl, rfl⟩)
  let s := { s with propagate := i }
  -- backbone_propagations, probing_propagations: METRIC
  let s := ADD! s propagations (UInt64.ofNat (i - saved))
  let t := s.ticks
  let s := ADD! s backbone_ticks t
  let s := ADD! s probing_ticks t
  -- ticks: STATISTIC
  (s, c)

theorem backbonePropagate_frame (s : Solver) (h : BinOK s) : WFrame s (s.backbonePropagate h).1 := by
  unfold backbonePropagate
  dsimp only
  have hm := backbonePropagateLoop_meas s.largeClausesWatchedAfterBinaryClauses s.propagate { s with ticks := 0 }
    (h.of_frame ⟨rfl, rfl, rfl⟩)
  generalize backbonePropagateLoop _ _ _ _ = R at hm
  obtain ⟨t, c, i⟩ := R
  obtain ⟨⟨h1, h2, h3⟩, -, -⟩ := hm
  exact ⟨h1, h2, h3⟩

/-- Port of `backbone_backtrack` (backbone.c). -/
def backboneBacktrack (s : Solver) (saved : Nat) (level : UInt32) : Solver :=
  let a := s.asg
  let s := { s with asg := {} }
  { s with
    asg := { a with values := unassignFrom a.values a.trail saved, trail := a.trail.shrink saved }
    level := level
    propagate := saved }

theorem backboneBacktrack_frame (s : Solver) (saved : Nat) (level : UInt32) :
    WFrame s (s.backboneBacktrack saved level) := ⟨rfl, rfl, unassignFrom_size _ _ _⟩

theorem clearBitsUp_wframe (v : U32Vec) (b : UInt8) (n : Nat) : ∀ (x : Solver) (k : Nat),
    WFrame x (x.clearBitsUp v b k n) := by
  intro x k
  induction x, k using clearBitsUp.induct v b n with
  | case1 x k hk ih => rw [clearBitsUp, dite_eq_left hk]; exact WFrame.trans ⟨rfl, rfl, rfl⟩ ih
  | case2 x k hk => rw [clearBitsUp, dite_eq_right hk]; exact WFrame.refl x

theorem isAnalyzed_push_self (s : Solver) (i : UInt32) (h : i.toNat < s.asg.aBits.size) :
    (s.pushAnalyzed i).isAnalyzed i = true := by
  show ((s.asg.aBits.set! i.toNat (s.asg.aBits.get! i.toNat ||| ABits.analyzed)).get! i.toNat &&& ABits.analyzed
    != 0) = true
  rw [ByteArray.get!_set!, ite_eq_left (show i.toNat = i.toNat ∧ i.toNat < s.asg.aBits.size from ⟨rfl, h⟩)]
  generalize s.asg.aBits.get! i.toNat = w
  simp only [ABits.analyzed]; bv_k

theorem isAnalyzed_push_mono (s : Solver) (i j : UInt32) (h : s.isAnalyzed j = true) :
    (s.pushAnalyzed i).isAnalyzed j = true := by
  revert h
  show (s.asg.aBits.get! j.toNat &&& ABits.analyzed != 0) = true →
    ((s.asg.aBits.set! i.toNat (s.asg.aBits.get! i.toNat ||| ABits.analyzed)).get! j.toNat &&& ABits.analyzed
      != 0) = true
  rw [ByteArray.get!_set!]
  split
  · rename_i e
    rw [e.1]
    generalize s.asg.aBits.get! j.toNat = w
    simp only [ABits.analyzed]; intro _; bv_k
  · exact id

/-- The certificate of the trail walk of `backbone_analyze` (erased): two analyzed literals at
  positions `d ≤ j1 < j2 < t`, and every literal after `d` below `t` has an earlier reason from `d`
  on. -/
def BBAnaD (s : Solver) (t d : Nat) : Prop :=
  (∃ j1 j2, d ≤ j1 ∧ j1 < j2 ∧ j2 < t ∧ s.isAnalyzed (IDX (s.asg.trail.get! j1)) = true ∧
    s.isAnalyzed (IDX (s.asg.trail.get! j2)) = true) ∧
  ∀ j, d < j → j < t → ∃ k, d ≤ k ∧ k < j ∧
    s.asg.aReason.get! (IDX (s.asg.trail.get! j)).toNat = s.asg.trail.get! k ∧
    (IDX (s.asg.trail.get! k)).toNat < s.asg.aBits.size

def BBAnaAt (s : Solver) (t : Nat) : Prop := ∃ d, BBAnaD s t d

theorem BBAnaD.pos {s : Solver} {t d : Nat} (h : BBAnaD s t d) : 0 < t := by
  obtain ⟨⟨_, _, _, _, h2, _⟩, _⟩ := h; omega

theorem BBAnaD.skip {s : Solver} {t d : Nat} (h : BBAnaD s t d)
    (ha : s.isAnalyzed (IDX (s.asg.trail.get! (t - 1))) = false) : BBAnaD s (t - 1) d := by
  obtain ⟨⟨j1, j2, h0, h1, h2, a1, a2⟩, hr⟩ := h
  have : j2 ≠ t - 1 := fun e => by rw [e, ha] at a2; exact Bool.false_ne_true a2
  exact ⟨⟨j1, j2, h0, h1, by omega, a1, a2⟩, fun j hj1 hj2 => hr j hj1 (by omega)⟩

theorem BBAnaD.push {s : Solver} {t d : Nat} (h : BBAnaD s t d)
    (hr : s.isAnalyzed (IDX (s.asg.aReason.get! (IDX (s.asg.trail.get! (t - 1))).toNat)) = false) :
    BBAnaD (s.pushAnalyzed (IDX (s.asg.aReason.get! (IDX (s.asg.trail.get! (t - 1))).toNat))) (t - 1) d := by
  obtain ⟨⟨j1, j2, h0, h1, h2, a1, a2⟩, hR⟩ := h
  have hd : d < t - 1 := by omega
  obtain ⟨k, k0, k1, k2, k3⟩ := hR (t - 1) hd (by omega)
  rw [k2] at hr ⊢
  have hk : (s.pushAnalyzed (IDX (s.asg.trail.get! k))).isAnalyzed (IDX (s.asg.trail.get! k)) = true :=
    isAnalyzed_push_self s _ k3
  have m1 := isAnalyzed_push_mono s (IDX (s.asg.trail.get! k)) _ a1
  have m2 := isAnalyzed_push_mono s (IDX (s.asg.trail.get! k)) _ a2
  have hkj : k ≠ j1 := fun e => by rw [e, a1] at hr; exact Bool.false_ne_true hr.symm
  refine ⟨?_, fun j hj1 hj2 => ?_⟩
  · by_cases hj : j2 < t - 1
    · exact ⟨j1, j2, h0, h1, hj, m1, m2⟩
    · rcases Nat.lt_or_gt_of_ne hkj with e | e
      · exact ⟨k, j1, k0, e, by omega, hk, m1⟩
      · exact ⟨j1, k, h0, e, k1, m1, hk⟩
  · obtain ⟨k', k0', k1', k2', k3'⟩ := hR j hj1 (by omega)
    exact ⟨k', k0', k1', k2', by simp only [pushAnalyzed, setABit, ByteArray.size_set!']; exact k3'⟩

theorem BBAnaAt.pos {s : Solver} {t : Nat} (h : BBAnaAt s t) : 0 < t := by
  obtain ⟨d, h⟩ := h; exact h.pos

/-- The trail walk of `backbone_analyze` (backbone.c) from trail position `t` down. The certificate
  (`BBAnaAt`, kept by the walk) has two analyzed literals below `t` from some position `d` on whose
  later literals have earlier reasons from `d` on: the walk stays inside the trail and the analyzed
  literals have binary reasons (C asserts both). -/
def backboneAnalyzeLoop (s : Solver) (t : Nat) (h : BBAnaAt s t) : Solver × Lit :=
  let lit := s.asg.trail.get! (t - 1)
  let idx := IDX lit
  if ha : !s.isAnalyzed idx then
    backboneAnalyzeLoop s (t - 1) (by obtain ⟨d, h⟩ := h; exact ⟨d, h.skip (by simpa using ha)⟩)
  else
    let reason := s.asg.aReason.get! idx.toNat
    let ridx := IDX reason
    if hr : !s.isAnalyzed ridx then
      backboneAnalyzeLoop (s.pushAnalyzed ridx) (t - 1)
        (by obtain ⟨d, h⟩ := h; exact ⟨d, h.push (by simpa using hr)⟩)
    else (s.resetOnlyAnalyzedLiterals, reason)
termination_by t
decreasing_by all_goals (have := h.pos; omega)

theorem backboneAnalyzeLoop_frame (t : Nat) (x : Solver) (h : BBAnaAt x t) :
    WFrame x (x.backboneAnalyzeLoop t h).1 := by
  rw [backboneAnalyzeLoop]
  dsimp only
  split
  · exact backboneAnalyzeLoop_frame (t - 1) x _
  split
  · exact WFrame.trans ⟨rfl, rfl, rfl⟩ (backboneAnalyzeLoop_frame (t - 1) _ _)
  · exact (clearBitsUp_wframe _ _ _ x 0).trans ⟨rfl, rfl, rfl⟩
termination_by t
decreasing_by all_goals (have := h.pos; omega)

/-- The certificate of `backbone_analyze` (erased): the walk of the trail after pushing the two
  conflict variables. -/
abbrev BBAnaStart (s : Solver) : Prop :=
  let s := s.pushAnalyzed (IDX s.conflictLit0)
  let s := s.pushAnalyzed (IDX s.conflictLit1)
  BBAnaAt s s.asg.trail.size

/-- Port of `backbone_analyze` (backbone.c): the conflict is the binary clause in
  `solver->conflict`. Returns the backbone UIP. -/
def backboneAnalyze (s : Solver) (h : BBAnaStart s) : Solver × Lit :=
  let s := s.pushAnalyzed (IDX s.conflictLit0)
  let s := s.pushAnalyzed (IDX s.conflictLit1)
  backboneAnalyzeLoop s s.asg.trail.size h

theorem backboneAnalyze_frame (s : Solver) (h : BBAnaStart s) : WFrame s (s.backboneAnalyze h).1 :=
  WFrame.trans ⟨rfl, rfl, rfl⟩ (backboneAnalyzeLoop_frame _ _ _)

/-- The result of the candidate loop of one backbone round. -/
structure BBRound where
  s : Solver
  /-- the remaining candidates (`candidates` after the loop) -/
  cands : Array Lit
  failed : Nat
  units : Array Lit
  /-- the literal whose propagation failed after a failed probe, or `INVALID_LIT` -/
  inconsistent : Lit

/-- A backbone decision of `compute_backbone` (backbone.c): a new decision level, the assignment of
  the probe and its propagation. -/
def bbDecide (s : Solver) (probe : Lit) (h : BinOK s) : Solver × Bool :=
  let s1 := { s with level := s.level + 1 }
  -- backbone_probes: METRIC
  let s2 := s1.backboneAssign probe DECISION_REASON
  s2.backbonePropagate (h.of_frame (WFrame.trans ⟨rfl, rfl, rfl⟩ (backboneAssign_frame s1 _ _)))

theorem bbDecide_frame (s : Solver) (probe : Lit) (h : BinOK s) : WFrame s (bbDecide s probe h).1 := by
  unfold bbDecide
  exact (WFrame.trans ⟨rfl, rfl, rfl⟩ (backboneAssign_frame { s with level := s.level + 1 } probe DECISION_REASON)).trans
    (backbonePropagate_frame _ _)

theorem bbDecide_bin (s : Solver) (probe : Lit) (h : BinOK s) : BinOK (bbDecide s probe h).1 :=
  h.of_frame (bbDecide_frame s probe h)

/-- A backbone decision (`bbDecide`) with the trail position `saved` and the decision level `level`
  from before it, which a failed decision backtracks to. -/
structure BBDec where
  s : Solver
  failed : Bool
  saved : Nat
  level : UInt32

/-- `bbDecide`, passing `saved` and `level` through. PERF: the caller reads them from the state
  before the decision; as arguments of this (not inlined) call they are read before it, while
  reading them after `bbDecide` would keep the old state alive and copy its trail. -/
@[noinline] def bbDecideAt (s : Solver) (probe : Lit) (h : BinOK s) (saved : Nat) (level : UInt32) : BBDec :=
  let r := bbDecide s probe h
  ⟨r.1, r.2, saved, level⟩

/-- A failed backbone decision of `compute_backbone` (backbone.c): the analysis, the backtrack to
  the trail position `saved` and decision level `level`, and the assignment of the negated UIP with
  its propagation. Returns the forced literal. -/
def bbForced (s : Solver) (saved : Nat) (level : UInt32) (h : BinOK s) (ha : BBAnaStart s) : Lit × Solver × Bool :=
  -- backbone_units: STATISTIC
  let a := s.backboneAnalyze ha
  let notUip := NOT a.2
  let s3 := a.1.backboneBacktrack saved level
  let s4 := s3.backboneAssign notUip UNIT_REASON
  (notUip, s4.backbonePropagate (h.of_frame ((backboneAnalyze_frame s ha).trans
    ((backboneBacktrack_frame _ _ _).trans (backboneAssign_frame _ _ _)))))

theorem bbForced_frame (s : Solver) (saved : Nat) (level : UInt32) (h : BinOK s) (ha : BBAnaStart s) :
    WFrame s (bbForced s saved level h ha).2.1 := by
  unfold bbForced
  dsimp only
  refine WFrame.trans ?_ (backbonePropagate_frame _ _)
  refine (backboneAnalyze_frame s ha).trans ?_
  exact (backboneBacktrack_frame _ saved level).trans (backboneAssign_frame _ _ _)

theorem bbForced_bin (s : Solver) (saved : Nat) (level : UInt32) (h : BinOK s) (ha : BBAnaStart s) :
    BinOK (bbForced s saved level h ha).2.1 :=
  h.of_frame (bbForced_frame s saved level h ha)

/-- The states reached by the candidate loop of a backbone round from `s` (proof only). -/
inductive BBCReach (cands : Array Lit) : Solver → Solver → Prop
  | refl (s : Solver) : BBCReach cands s s
  | flag {s u : Solver} (c : Lit) (hc : c ∈ cands.toList) :
      BBCReach cands (s.setVarFlag (IDX c) (backboneBit c) false) u → BBCReach cands s u
  | ok {s u : Solver} (h : BinOK s) (c : Lit) (hc : c ∈ cands.toList) (hp : vPos (s.value c) = false)
      (hn : vNeg (s.value c) = false) (hr : (bbDecide s c h).2 = false) :
      BBCReach cands (bbDecide s c h).1 u → BBCReach cands s u
  | fail {s u : Solver} (h : BinOK s) (c : Lit) (hc : c ∈ cands.toList) (hp : vPos (s.value c) = false)
      (hn : vNeg (s.value c) = false) (hr : (bbDecide s c h).2 = true) (ha : BBAnaStart (bbDecide s c h).1)
      (hf : (bbForced (bbDecide s c h).1 s.asg.trail.size s.level (bbDecide_bin s c h) ha).2.2 = false) :
      BBCReach cands (bbForced (bbDecide s c h).1 s.asg.trail.size s.level (bbDecide_bin s c h) ha).2.1 u →
      BBCReach cands s u

/-- The certificate of the candidate loop of a backbone round (erased): every failed decision in a
  reachable state has an analysis certificate. -/
def BBCandPre (cands : Array Lit) (s : Solver) : Prop :=
  ∀ u (h : BinOK u) (c : Lit), c ∈ cands.toList → BBCReach cands s u → vPos (u.value c) = false →
    vNeg (u.value c) = false → (bbDecide u c h).2 = true → BBAnaStart (bbDecide u c h).1

theorem BBCandPre.flag {cands : Array Lit} {s : Solver} (h : BBCandPre cands s) {c : Lit} (hc : c ∈ cands.toList) :
    BBCandPre cands (s.setVarFlag (IDX c) (backboneBit c) false) :=
  fun u hb c' hc' hR => h u hb c' hc' (.flag c hc hR)

theorem BBCandPre.ok {cands : Array Lit} {s : Solver} (h : BBCandPre cands s) (hb : BinOK s) {c : Lit}
    (hc : c ∈ cands.toList) (hp : vPos (s.value c) = false) (hn : vNeg (s.value c) = false)
    (hr : (bbDecide s c hb).2 = false) : BBCandPre cands (bbDecide s c hb).1 :=
  fun u hb' c' hc' hR => h u hb' c' hc' (.ok hb c hc hp hn hr hR)

theorem BBCandPre.fail {cands : Array Lit} {s : Solver} (h : BBCandPre cands s) (hb : BinOK s) {c : Lit}
    (hc : c ∈ cands.toList) (hp : vPos (s.value c) = false) (hn : vNeg (s.value c) = false)
    (hr : (bbDecide s c hb).2 = true) (ha : BBAnaStart (bbDecide s c hb).1)
    (hf : (bbForced (bbDecide s c hb).1 s.asg.trail.size s.level (bbDecide_bin s c hb) ha).2.2 = false) :
    BBCandPre cands (bbForced (bbDecide s c hb).1 s.asg.trail.size s.level (bbDecide_bin s c hb) ha).2.1 :=
  fun u hb' c' hc' hR => h u hb' c' hc' (.fail hb c hc hp hn hr ha hf hR)

/-- The candidate loop of a backbone round (`compute_backbone`, backbone.c): `kept` are the
  candidates kept so far (`candidates[0..q)`), `i` is the read position `p`. -/
def backboneCandLoop (cands : Array Lit) (ticksLimit : UInt64) (i : Nat) (kept : Array Lit)
    (failed : Nat) (units : Array Lit) (s : Solver) (h : BinOK s) (hc : BBCandPre cands s) : BBRound :=
  if hi : i < cands.size then
    let probe := cands[i]
    have hm : probe ∈ cands.toList := Array.getElem_mem_toList hi
    let v := s.value probe
    if hp : vPos v then
      let s := s.setVarFlag (IDX probe) (backboneBit probe) false
      backboneCandLoop cands ticksLimit (i + 1) kept failed units s (h.of_frame ⟨rfl, rfl, rfl⟩) (hc.flag hm)
    else if hn : vNeg v then
      if s.asg.aLevel.get! (IDX probe).toNat != 0 then
        backboneCandLoop cands ticksLimit (i + 1) (kept.push probe) failed units s h hc
      else backboneCandLoop cands ticksLimit (i + 1) kept failed units s h hc
    else if s.stats.backbone_ticks > ticksLimit || s.terminationFlagged then
      ⟨s, kept ++ cands.extract i cands.size, failed, units, INVALID_LIT⟩
    else
      let r := bbDecideAt s probe h s.asg.trail.size s.level
      if hr : !r.failed then
        have hr' : r.failed = false := by simpa using hr
        backboneCandLoop cands ticksLimit (i + 1) (kept.push probe) failed units r.s (bbDecide_bin s probe h)
          (hc.ok h hm (Bool.eq_false_iff.mpr hp) (Bool.eq_false_iff.mpr hn) hr')
      else
        have hr' : r.failed = true := by simpa using hr
        have ha := hc s h probe hm (.refl s) (Bool.eq_false_iff.mpr hp) (Bool.eq_false_iff.mpr hn) hr'
        let f := bbForced r.s r.saved r.level (bbDecide_bin s probe h) ha
        let units := units.push f.1
        if hf : f.2.2 then ⟨f.2.1, kept ++ cands.extract (i + 1) cands.size, failed + 1, units, f.1⟩
        else backboneCandLoop cands ticksLimit (i + 1) kept (failed + 1) units f.2.1
          (bbForced_bin _ _ _ _ _) (hc.fail h hm (Bool.eq_false_iff.mpr hp) (Bool.eq_false_iff.mpr hn)
            hr' ha (Bool.eq_false_iff.mpr hf))
  else ⟨s, kept, failed, units, INVALID_LIT⟩
termination_by cands.size - i

/-- The flush of the satisfied candidates at the end of a consistent backbone round. -/
def flushBackboneCandidates (s : Solver) (cands : Array Lit) : Solver × Array Lit := Id.run do
  let mut s := s
  let mut kept : Array Lit := #[]
  for probe in cands do
    if vPos (s.value probe) then
      s := s.setVarFlag (IDX probe) (backboneBit probe) false
    else kept := kept.push probe
  return (s, kept)

/-- `kissat_learned_unit` for the backbone units `units[i..n)`. -/
def learnBackboneUnits (units : Array Lit) (s : Solver) (i n : Nat) : Solver :=
  if i < n then learnBackboneUnits units (s.learnedUnit (units[i]!)) (i + 1) n else s
termination_by n - i

/-- The end of a backbone round of `compute_backbone` (backbone.c) after the candidate loop with
  result `r` (`previous` failed probes before the round): the flush of the satisfied candidates,
  the backtrack to the root, and the learned units with their propagation. Returns the solver, the
  remaining candidates and whether the propagation of the units failed. -/
def bbFlush (r : BBRound) : Solver × Array Lit :=
  if r.inconsistent == INVALID_LIT then flushBackboneCandidates r.s r.cands else (r.s, r.cands)

/-- The backtrack to the root at the end of a backbone round (backbone.c). -/
def bbEndBt (s : Solver) : Solver := if s.asg.trail.size != 0 then s.backboneBacktrack 0 0 else s

/-- The certificate of the end of a backbone round (erased): the propagation of the learned units
  stays within the trail capacity. -/
abbrev BBEndPre (previous : Nat) (r : BBRound) : Prop :=
  r.inconsistent = INVALID_LIT → previous < r.failed →
    PropPre none (learnBackboneUnits r.units (bbEndBt (bbFlush r).1) previous r.failed)

def backboneRoundEnd (previous : Nat) (r : BBRound) (h : BBEndPre previous r) : Solver × Array Lit × Bool :=
  let fc := bbFlush r
  let s := bbEndBt fc.1
  if hc : r.inconsistent == INVALID_LIT && previous < r.failed then
    let s := learnBackboneUnits r.units s previous r.failed
    let p := s.probingPropagate none true (by exact h (by simp_all) (by simp_all))
    (p.1, fc.2, p.2.isSome)
  else (s, fc.2, false)

/-- The invariant `K s cands failed units` at the start of the backbone rounds (erased): it gives
  `BinOK` and the certificate of the candidate loop, and is kept by a round that continues. -/
structure BBHooks (K : Solver → Array Lit → Nat → Array Lit → Prop) : Prop where
  bin : ∀ {s c f u}, K s c f u → BinOK s
  ana : ∀ {s c f u}, K s c f u → BBCandPre c s
  endPre : ∀ s c f u tl (hb : BinOK s) (hk : K s c f u), BBEndPre f (backboneCandLoop c tl 0 #[] f u s hb (ana hk))
  round : ∀ s c f u tl (hb : BinOK s) (hk : K s c f u),
    (backboneRoundEnd f (backboneCandLoop c tl 0 #[] f u s hb (ana hk)) (endPre s c f u tl hb hk)).2.2 = false →
    (backboneCandLoop c tl 0 #[] f u s hb (ana hk)).inconsistent = INVALID_LIT →
    K (backboneRoundEnd f (backboneCandLoop c tl 0 #[] f u s hb (ana hk)) (endPre s c f u tl hb hk)).1
      (backboneRoundEnd f (backboneCandLoop c tl 0 #[] f u s hb (ana hk)) (endPre s c f u tl hb hk)).2.1
      (backboneCandLoop c tl 0 #[] f u s hb (ana hk)).failed (backboneCandLoop c tl 0 #[] f u s hb (ana hk)).units
  failed : ∀ s c f u tl (hb : BinOK s) (hk : K s c f u),
    (backboneRoundEnd f (backboneCandLoop c tl 0 #[] f u s hb (ana hk)) (endPre s c f u tl hb hk)).2.2 = false →
    (backboneCandLoop c tl 0 #[] f u s hb (ana hk)).inconsistent ≠ INVALID_LIT →
    (backboneRoundEnd f (backboneCandLoop c tl 0 #[] f u s hb (ana hk)) (endPre s c f u tl hb hk)).1.inconsistent
      = false →
    PropPre none ((backboneRoundEnd f (backboneCandLoop c tl 0 #[] f u s hb (ana hk))
      (endPre s c f u tl hb hk)).1.learnedUnit (backboneCandLoop c tl 0 #[] f u s hb (ana hk)).inconsistent)

/-- The rounds of `compute_backbone` (backbone.c). Returns the solver, the remaining candidates and
  the literal of a failed forced assignment (or `INVALID_LIT`). -/
def backboneRounds {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooks K)
    (ticksLimit : UInt64) (roundLimit : Nat) (round : Nat) (cands : Array Lit)
    (failed : Nat) (units : Array Lit) (s : Solver) (h : K s cands failed units) : Solver × Array Lit × Lit :=
  if round ≥ roundLimit then (s, cands, INVALID_LIT)
  else if s.stats.backbone_ticks > ticksLimit then (s, cands, INVALID_LIT)
  else if s.terminationFlagged then (s, cands, INVALID_LIT)
  else
    let previous := failed
    -- backbone_rounds: METRIC
    let r := backboneCandLoop cands ticksLimit 0 #[] failed units s (hK.bin h) (hK.ana h)
    let e := backboneRoundEnd previous r (hK.endPre s cands failed units ticksLimit (hK.bin h) h)
    -- backbone_implied: METRIC
    if hs : e.2.2 then (e.1, e.2.1, INVALID_LIT)
    else if hi : r.inconsistent != INVALID_LIT then (e.1, e.2.1, r.inconsistent)
    else if e.2.1.isEmpty then (e.1, e.2.1, INVALID_LIT)
    else backboneRounds hK ticksLimit roundLimit (round + 1) e.2.1 r.failed r.units e.1
      (hK.round s cands failed units ticksLimit (hK.bin h) h (by simpa using hs) (by simpa using hi))
termination_by roundLimit - round

theorem backboneRounds_failed {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooks K)
    (ticksLimit : UInt64) (roundLimit : Nat) (round : Nat) (cands : Array Lit)
    (failed : Nat) (units : Array Lit) (s : Solver) (h : K s cands failed units) :
    (backboneRounds hK ticksLimit roundLimit round cands failed units s h).2.2 ≠ INVALID_LIT →
    (backboneRounds hK ticksLimit roundLimit round cands failed units s h).1.inconsistent = false →
    PropPre none ((backboneRounds hK ticksLimit roundLimit round cands failed units s h).1.learnedUnit
      (backboneRounds hK ticksLimit roundLimit round cands failed units s h).2.2) := by
  rw [backboneRounds]
  split
  · intro e; exact absurd rfl e
  split
  · intro e; exact absurd rfl e
  split
  · intro e; exact absurd rfl e
  dsimp only
  split
  · intro e; exact absurd rfl e
  rename_i hs
  split
  · rename_i hi
    intro _ h3
    exact hK.failed s cands failed units ticksLimit (hK.bin h) h (by simpa using hs) (by simpa using hi) h3
  split
  · intro e; exact absurd rfl e
  · exact backboneRounds_failed hK ticksLimit roundLimit (round + 1) _ _ _ _ _
termination_by roundLimit - round

/-- The invariant at the start of `compute_backbone`. -/
abbrev BBStart (K : Solver → Array Lit → Nat → Array Lit → Prop) (s : Solver) : Prop :=
  K s s.scheduleBackboneCandidates 0 #[]

/-- Port of `compute_backbone` (backbone.c). -/
def computeBackbone {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooks K) (s : Solver)
    (h : BBStart K s) : Solver :=
  let cands := s.scheduleBackboneCandidates
  let ticksLimit := s.effortLimit s.stats.backbone_ticks s.options.backboneeffort
  -- C: `size_t round_limit = backbonerounds; round_limit *= backbone_computations;`
  -- (a 64-bit product that wraps like the UInt64 one here).
  let roundLimit := min (UInt64.ofNat s.options.backbonerounds * s.stats.backbone_computations).toNat
    s.options.backbonemaxrounds
  match hR : backboneRounds hK ticksLimit roundLimit 0 cands 0 #[] s h with
  | (t, rest, inconsistent) =>
  let t' :=
    if hc : inconsistent != INVALID_LIT && !t.inconsistent then
      (t.learnedUnit inconsistent).probingPropagate none true (by
        have hf := backboneRounds_failed hK ticksLimit roundLimit 0 cands 0 #[] s h
        rw [hR] at hf
        have hc' := Bool.and_eq_true_iff.mp hc
        exact hf (bne_iff_ne.mp hc'.1) (by simpa using hc'.2)) |>.1
    else t
  if t'.inconsistent then t' else t'.keepBackboneCandidates rest

/-- Port of `kissat_binary_clauses_backbone` (backbone.c). -/
def binaryClausesBackbone {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooks K) (s : Solver)
    (h : s.inconsistent = false → BBStart K (INC! s backbone_computations)) : Solver :=
  if hi : s.inconsistent then s
  else if s.options.backbone == 0 then s
  else if s.terminationFlagged then s
  else computeBackbone hK (INC! s backbone_computations) (h (by simpa using hi))

/-! ### `transitive.c` -/

/-- The loop `while (p != end_watches)` of `prioritize_binaries` (transitive.c) over one watch list
  from position `p`: the binary watches and the large watches in their order. -/
def prioLoop (ws : WVec) (p : Nat) (bin large : Array UInt32) : Array UInt32 × Array UInt32 :=
  if _h : p < ws.size then
    let w := ws.get! p
    if watchIsBinary w then prioLoop ws (p + 1) (bin.push w) large
    else prioLoop ws (p + 2) bin ((large.push w).push (ws.get! (p + 1)))
  else (bin, large)
termination_by ws.size - p

/-- One watch list of `prioritize_binaries` (transitive.c): the binary watches first, then the
  large watches, both in their order. -/
def prioritizeWatches (ws : WVec) : WVec :=
  let (bin, large) := prioLoop ws 0 #[] #[]
  ⟨bin ++ large⟩

/-- Port of `prioritize_binaries` (transitive.c). -/
def prioritizeBinaries (s : Solver) : Solver := Id.run do
  let mut wss := s.watches
  let s := { s with watches := #[] }
  for lit in [0:2 * s.vars.toNat] do
    wss := wss.modify lit prioritizeWatches
  return { s with watches := wss }

/-- `transitive_assign` (transitive.c): only the values and the trail are written. -/
def transitiveAssign (s : Solver) (lit : Lit) : Solver :=
  let a := s.asg
  let s := { s with asg := {} }
  { s with asg := { a with
      values := (a.values.set! lit.toNat VAL_TRUE).set! (NOT lit).toNat VAL_FALSE
      trail := a.trail.push lit } }

/-- Port of `transitive_backtrack` (transitive.c). -/
def transitiveBacktrack (s : Solver) (saved : Nat) : Solver :=
  let a := s.asg
  let s := { s with asg := {} }
  { s with
    asg := { a with values := unassignFrom a.values a.trail saved, trail := a.trail.shrink saved }
    propagate := saved
    level := 0 }

theorem transitiveBacktrack_frame (s : Solver) (saved : Nat) : WFrame s (s.transitiveBacktrack saved) :=
  ⟨rfl, rfl, unassignFrom_size _ _ _⟩

/-- The outcome of visiting one watch list in the propagation of `transitive_reduce`. -/
inductive TStop where
  | none
  | transitive
  | failed
  deriving BEq, Inhabited

/-- The watch loop of the propagation of `transitive_reduce` (transitive.c) over the watches `ws`
  of `notLit`; `pi` is the position of the probed watch in the watches of `src`. -/
def transitiveWatchLoop (src dst notLit : Lit) (pi : Nat) (ws : WVec) (j : Nat) (s : Solver) :
    Solver × TStop :=
  if h : j < ws.size then
    if notLit == src && j == pi then transitiveWatchLoop src dst notLit pi ws (j + 1) s
    else
      let w := ws[j]
      if !watchIsBinary w then (s, .none)
      else if notLit == src && watchLit w == ILLEGAL_LIT then
        transitiveWatchLoop src dst notLit pi ws (j + 1) s
      else
        let other := watchLit w
        if other == dst then (s, .transitive)
        else
          let v := s.value other
          if vNeg v then (s, .failed)
          else if v == 0 then transitiveWatchLoop src dst notLit pi ws (j + 1) (s.transitiveAssign other)
          else transitiveWatchLoop src dst notLit pi ws (j + 1) s
  else (s, .none)
termination_by ws.size - j

/-- The binary watches of `notLit` visited by the watch loop hold literals inside `values`. -/
def TWatch (src notLit : Lit) (n : Nat) (ws : WVec) : Prop :=
  ∀ w ∈ ws.data.toList, watchIsBinary w = true → (notLit == src && watchLit w == ILLEGAL_LIT) = false →
    (watchLit w).toNat < n

theorem TBinOK.watch {src : Lit} {s : Solver} (h : TBinOK src s) (notLit : Lit) :
    TWatch src notLit (2 * s.vars.toNat) (s.watchesOf notLit) := by
  intro w hw hb hi
  by_cases e : notLit = src
  · subst e
    rcases h.srcB w hw hb with h1 | h1
    · exact h1
    · simp [h1] at hi
  · exact h.bins notLit e w hw hb

/-- The watch loop assigns only unassigned literals of binary watches. -/
theorem transitiveWatchLoop_meas (src dst notLit : Lit) (pi : Nat) (ws : WVec) (j : Nat) (s : Solver)
    (hb : TWatch src notLit (2 * s.vars.toNat) ws) (hv : 2 * s.vars.toNat ≤ s.asg.values.size) :
    PMeas s (transitiveWatchLoop src dst notLit pi ws j s).1 := by
  rw [transitiveWatchLoop]
  split
  · rename_i hj
    split
    · exact transitiveWatchLoop_meas src dst notLit pi ws (j + 1) s hb hv
    dsimp only
    split
    · exact PMeas.refl s
    rename_i hbin
    split
    · exact transitiveWatchLoop_meas src dst notLit pi ws (j + 1) s hb hv
    rename_i hill
    split
    · exact PMeas.refl s
    split
    · exact PMeas.refl s
    split
    · rename_i h0
      have hm : PMeas s (s.transitiveAssign (watchLit ws[j])) :=
        PMeas.assign (watchLit ws[j]) rfl rfl rfl (by simp [transitiveAssign])
          (hb _ (WVec.getElem_mem ws j hj) (by simpa using hbin) (by simpa using hill)) hv (eq_of_beq h0)
      exact hm.trans (transitiveWatchLoop_meas src dst notLit pi ws (j + 1) _ hb
        (by rw [hm.1.2.1, hm.1.2.2]; exact hv))
    · exact transitiveWatchLoop_meas src dst notLit pi ws (j + 1) s hb hv
  · exact PMeas.refl s
termination_by ws.size - j

/-- The propagation loop of `transitive_reduce` (transitive.c) from trail position `i`; returns the
  outcome, the next trail position and the inner ticks. It stops because every assignment fills a
  free slot of `values` (`TBinOK`, `transitiveWatchLoop_meas`). -/
def transitivePropLoop (src dst : Lit) (pi : Nat) (i : Nat) (ticks : UInt32) (s : Solver)
    (h : TBinOK src s) : Solver × TStop × Nat × UInt32 :=
  if hi : i < s.asg.trail.size then
    let lit := s.asg.trail.get! i
    let notLit := NOT lit
    let ws := s.watchesOf notLit
    -- C: `unsigned inner_ticks; inner_ticks += 1 + kissat_cache_lines (...)` (32-bit wrap)
    let ticks := ticks + (1 + cacheLines (UInt64.ofNat ws.size)).toUInt32
    let r := transitiveWatchLoop src dst notLit pi ws 0 s
    if r.2 == .none then
      transitivePropLoop src dst pi (i + 1) ticks r.1
        (h.of_frame (transitiveWatchLoop_meas src dst notLit pi ws 0 s (h.watch notLit) h.vsize).1)
    else (r.1, r.2, i + 1, ticks)
  else (s, .none, i, ticks)
termination_by s.freeSlots + (s.asg.trail.size - i)
decreasing_by
  have := transitiveWatchLoop_meas src dst (NOT (s.asg.trail.get! i)) pi (s.watchesOf (NOT (s.asg.trail.get! i))) 0 s
    (h.watch _) h.vsize
  unfold PMeas at this
  omega

theorem transitivePropLoop_frame (src dst : Lit) (pi i : Nat) (ticks : UInt32) (s : Solver) (h : TBinOK src s) :
    WFrame s (transitivePropLoop src dst pi i ticks s h).1 := by
  rw [transitivePropLoop]
  split
  · dsimp only
    split
    · exact (transitiveWatchLoop_meas src dst _ pi _ 0 s (h.watch _) h.vsize).1.trans
        (transitivePropLoop_frame src dst pi (i + 1) _ _ _)
    · exact (transitiveWatchLoop_meas src dst _ pi _ 0 s (h.watch _) h.vsize).1
  · exact WFrame.refl s
termination_by s.freeSlots + (s.asg.trail.size - i)
decreasing_by
  have := transitiveWatchLoop_meas src dst (NOT (s.asg.trail.get! i)) pi (s.watchesOf (NOT (s.asg.trail.get! i))) 0 s
    (h.watch _) h.vsize
  unfold PMeas at this
  omega

/-- The result of `transitive_reduce`. -/
structure TReduce where
  s : Solver
  reduced : Nat
  failed : Bool

/-- The start of a probe of `transitive_reduce` (transitive.c): `NOT src` assigned on level one. -/
def transitiveProbeStart (src : Lit) (s : Solver) : Solver :=
  let s := { s with level := 1 }
  s.transitiveAssign (NOT src)

theorem transitiveProbeStart_frame (src : Lit) (s : Solver) : WFrame s (transitiveProbeStart src s) :=
  ⟨rfl, rfl, by simp [transitiveProbeStart, transitiveAssign]⟩

/-- The end of a probe of `transitive_reduce` (transitive.c): counting the propagations and
  ticks of the propagation result `R`, and backtracking to the saved trail position. -/
def transitiveProbeEnd (saved : Nat) (R : Solver × TStop × Nat × UInt32) : Solver × TStop :=
  let (s, r, i, innerTicks) := R
  -- transitive_propagations, probing_propagations: METRIC
  let s := ADD! s propagations (UInt64.ofNat (i - saved))
  let s := ADD! s transitive_ticks innerTicks.toUInt64
  let s := ADD! s probing_ticks innerTicks.toUInt64
  -- ticks: STATISTIC
  (s.transitiveBacktrack saved, r)

/-- One probe of `transitive_reduce` (transitive.c): assign `NOT src`, propagate the binary
  clauses looking for `dst` (the probed watch at position `pi` of `src` excluded), backtrack. -/
def transitiveProbe (src dst : Lit) (pi : Nat) (s : Solver) (h : TBinOK src s) : Solver × TStop :=
  let saved := s.propagate
  let s1 := transitiveProbeStart src s
  transitiveProbeEnd saved (transitivePropLoop src dst pi s1.propagate 0 s1
    (h.of_frame (transitiveProbeStart_frame src s)))

theorem transitiveProbe_frame (src dst : Lit) (pi : Nat) (s : Solver) (h : TBinOK src s) :
    WFrame s (transitiveProbe src dst pi s h).1 := by
  unfold transitiveProbe
  have hf := transitivePropLoop_frame src dst pi (transitiveProbeStart src s).propagate 0 (transitiveProbeStart src s)
    (h.of_frame (transitiveProbeStart_frame src s))
  have h0 := transitiveProbeStart_frame src s
  dsimp only at hf ⊢
  generalize transitivePropLoop _ _ _ _ _ _ _ = R at hf
  obtain ⟨t, r, i, k⟩ := R
  exact h0.trans (hf.trans (WFrame.trans ⟨rfl, rfl, rfl⟩ (transitiveBacktrack_frame _ _)))

theorem markRemovedLiteral_wframe (s : Solver) (l : Lit) : WFrame s (s.markRemovedLiteral l) := by
  unfold markRemovedLiteral
  dsimp only
  split
  · exact WFrame.refl s
  split
  · exact ⟨rfl, rfl, rfl⟩
  · exact WFrame.refl s

theorem deleteBinary_wframe (s : Solver) (a b : Lit) : WFrame s (s.deleteBinary a b) := by
  unfold deleteBinary
  dsimp only
  refine (markRemovedLiteral_wframe s a).trans ((markRemovedLiteral_wframe _ b).trans ?_)
  unfold decClause
  split
  · exact ⟨rfl, rfl, rfl⟩
  split <;> exact ⟨rfl, rfl, rfl⟩

/-- The removal of the reduced binary clause `src ∨ dst` of `transitive_reduce`: its watch in the
  list of `dst` is removed, the one at position `pi` of `src` is marked `ILLEGAL_LIT`. -/
def transitiveRemove (src dst : Lit) (pi : Nat) (s : Solver) : Solver :=
  let s := s.modifyWatches dst (removeFromVector · (binaryWatch src))
  let s := s.deleteBinary src dst
  s.modifyWatches src (·.set! pi (binaryWatch ILLEGAL_LIT))

theorem transitiveRemove_tbin {src : Lit} (dst : Lit) (pi : Nat) {s : Solver} (h : TBinOK src s) :
    TBinOK src (transitiveRemove src dst pi s) := by
  unfold transitiveRemove
  dsimp only
  have h1 : TBinOK src (s.modifyWatches dst (removeFromVector · (binaryWatch src))) := by
    refine ⟨h.vsize, fun l hl => ?_, ?_⟩
    · rw [watchesOf_modify]
      split
      · rename_i e; obtain ⟨rfl, -⟩ := e; exact (h.bins l hl).remove _
      · exact h.bins l hl
    · rw [watchesOf_modify]
      split
      · rename_i e; obtain ⟨rfl, -⟩ := e; exact h.srcB.remove _
      · exact h.srcB
  have h2 := h1.of_frame (deleteBinary_wframe _ src dst)
  refine ⟨h2.vsize, fun l hl => ?_, ?_⟩
  · rw [watchesOf_modify, ite_eq_right (fun e => hl e.1)]; exact h2.bins l hl
  · rw [watchesOf_modify]
    split
    · exact h2.srcB.set_illegal pi
    · exact h2.srcB

theorem transitiveRemoveStep_tbin {src : Lit} (dst : Lit) (pi : Nat) {t : Solver} (h : TBinOK src t)
    (c : Bool) (reduced : Nat) :
    TBinOK src (if c then (transitiveRemove src dst pi t, reduced + 1) else (t, reduced)).1 := by
  cases c
  · exact h
  · exact transitiveRemove_tbin dst pi h

/-- The loop of `transitive_reduce` (transitive.c) over the binary watches of `src`, from position
  `pi`; `n` is the size of the watches of `src` at the start (C keeps the end pointer). -/
def transitiveSrcLoop (src : Lit) (limit : UInt64) (n : Nat) (pi : Nat) (reduced : Nat) (s : Solver)
    (h : TBinOK src s) : TReduce :=
  if pi < n then
    let w := (s.watchesOf src).get! pi
    if !watchIsBinary w then ⟨s, reduced, false⟩
    else
      let dst := watchLit w
      if dst < src then transitiveSrcLoop src limit n (pi + 1) reduced s h
      else if s.value dst != 0 then transitiveSrcLoop src limit n (pi + 1) reduced s h
      else
        let p := transitiveProbe src dst pi s h
        let q :=
          if p.2 == .transitive then
            -- transitive_reduced: METRIC
            (transitiveRemove src dst pi p.1, reduced + 1)
          else (p.1, reduced)
        if p.2 == .failed then ⟨q.1, q.2, true⟩
        else if q.1.stats.transitive_ticks > limit || q.1.terminationFlagged then ⟨q.1, q.2, false⟩
        else transitiveSrcLoop src limit n (pi + 1) q.2 q.1
          (transitiveRemoveStep_tbin dst pi (h.of_frame (transitiveProbe_frame src dst pi s h)) _ reduced)
  else ⟨s, reduced, false⟩
termination_by n - pi

/-- The loop `for (p = begin_src; p != end_src; p++)` at the end of `transitive_reduce`
  (transitive.c) from position `p`. -/
def dropLoop (ws : WVec) (p : Nat) (out : Array UInt32) : Array UInt32 :=
  if _h : p < ws.size then
    let w := ws.get! p
    if !watchIsBinary w then dropLoop ws (p + 2) ((out.push w).push (ws.get! (p + 1)))
    else dropLoop ws (p + 1) (if watchLit w != ILLEGAL_LIT then out.push w else out)
  else out
termination_by ws.size - p

/-- The compaction at the end of `transitive_reduce` (transitive.c): drop the reduced (illegal)
  binary watches. -/
def dropIllegalWatches (ws : WVec) : WVec := ⟨dropLoop ws 0 #[]⟩

/-- The ticks of the watches of `src` at the start of `transitive_reduce` (transitive.c). -/
def transitiveReduceTicks (s : Solver) (src : Lit) : Solver :=
  -- C: `const unsigned src_ticks = 1 + kissat_cache_lines (...)` (32-bit truncation)
  let srcTicks := (1 + cacheLines (UInt64.ofNat (s.watchesOf src).size)).toUInt32.toUInt64
  let s := ADD! s transitive_ticks srcTicks
  ADD! s probing_ticks srcTicks
  -- ticks: STATISTIC; transitive_probes: METRIC

/-- The loop of `transitive_reduce` (transitive.c) after the start ticks. -/
def trLoop (s : Solver) (src : Lit) (limit : UInt64) (h : BinOK s) : TReduce :=
  let s := transitiveReduceTicks s src
  transitiveSrcLoop src limit (s.watchesOf src).size 0 0 s ((BinOK.of_frame (t := s) h ⟨rfl, rfl, rfl⟩).tbin src)

/-- The compaction of the watches of `src` after the loop of `transitive_reduce` (transitive.c). -/
def trDrop (r : TReduce) (src : Lit) : Solver :=
  if r.reduced != 0 then r.s.modifyWatches src dropIllegalWatches else r.s

/-- The certificate of `transitive_reduce` (erased): the propagation of a failed literal stays
  within the trail capacity. -/
abbrev TRPre (s : Solver) (src : Lit) (limit : UInt64) (h : BinOK s) : Prop :=
  (trLoop s src limit h).failed = true → PropPre none ((trDrop (trLoop s src limit h) src).learnedUnit src)

/-- Port of `transitive_reduce` (transitive.c). Returns the solver and whether it succeeded. -/
def transitiveReduce (s : Solver) (src : Lit) (limit : UInt64) (h : BinOK s) (h2 : TRPre s src limit h) :
    Solver × Bool :=
  let r := trLoop s src limit h
  let s := trDrop r src
  if hf : r.failed then
    -- transitive_units: METRIC
    let s := (s.learnedUnit src).probingPropagate none true (h2 hf) |>.1
    (s, true)
  else (s, r.reduced != 0)

/-- `less_stable_transitive` (transitive.c). The comparator takes `IDX` of the scheduled
  elements, which are variable indices (as in C). -/
def lessStableTransitive (s : Solver) (a b : UInt32) : Bool :=
  let i := IDX a
  let j := IDX b
  let p := s.varFlags i &&& VarFlags.transitive != 0
  let q := s.varFlags j &&& VarFlags.transitive != 0
  if !p && q then true
  else if p && !q then false
  else
    let si := s.scores.getScore i
    let sj := s.scores.getScore j
    if si < sj then true
    else if si > sj then false
    else i < j

theorem lessStableTransitive_asymm (s : Solver) : Sorting.Asymm s.lessStableTransitive := by
  intro a b h
  simp only [lessStableTransitive] at h ⊢
  generalize (s.varFlags (IDX a) &&& VarFlags.transitive != 0) = p at h ⊢
  generalize (s.varFlags (IDX b) &&& VarFlags.transitive != 0) = q at h ⊢
  cases p <;> cases q <;> simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte] at h ⊢
  all_goals first
    | exact absurd h (by decide)
    | exact Float.lex_asymm (fun ht => by
        simp only [decide_eq_true_eq] at ht; simp only [decide_eq_false_iff_not]; exact UInt32.lt_asymm ht) h

/-- `less_focused_transitive` (transitive.c), with the same use of `IDX` as C. -/
def lessFocusedTransitive (s : Solver) (a b : UInt32) : Bool :=
  let i := IDX a
  let j := IDX b
  let p := s.varFlags i &&& VarFlags.transitive != 0
  let q := s.varFlags j &&& VarFlags.transitive != 0
  if !p && q then true
  else if p && !q then false
  else s.queue.stamps.get! i.toNat < s.queue.stamps.get! j.toNat

theorem lessFocusedTransitive_asymm (s : Solver) : Sorting.Asymm s.lessFocusedTransitive := by
  intro a b h
  simp only [lessFocusedTransitive] at h ⊢
  generalize (s.varFlags (IDX a) &&& VarFlags.transitive != 0) = p at h ⊢
  generalize (s.varFlags (IDX b) &&& VarFlags.transitive != 0) = q at h ⊢
  cases p <;> cases q <;> simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte] at h ⊢
  all_goals first
    | exact absurd h (by decide)
    | (simp only [decide_eq_true_eq] at h; simp only [decide_eq_false_iff_not]; exact UInt32.lt_asymm h)

/-- `schedule_transitive` (transitive.c). -/
def scheduleTransitive (s : Solver) : Array UInt32 := Id.run do
  let mut probes : Array UInt32 := #[]
  for i in [0:s.vars.toNat] do
    if s.isActive (UInt32.ofNat i) then probes := probes.push (UInt32.ofNat i)
  return if s.stable then Sorting.sortArray (s.lessStableTransitive) s.lessStableTransitive_asymm probes
    else Sorting.sortArray (s.lessFocusedTransitive) s.lessFocusedTransitive_asymm probes

/-- The invariants of the probing loop of `kissat_transitive_reduction` (erased): `K` between the
  probes, `KS idx` during the probes of the two literals of `idx`. `KS` gives `BinOK` and is kept
  by a reduction that leaves the solver consistent. -/
structure TRHooks (K : Solver → Prop) (KS : UInt32 → Solver → Prop) : Prop where
  flag : ∀ s idx, K s → K (s.setVarFlag idx VarFlags.transitive false)
  start : ∀ s idx, K s → s.isActive idx = true → KS idx s
  bin : ∀ idx s, KS idx s → BinOK s
  pre : ∀ idx sign s limit (hb : BinOK s), KS idx s → sign < 2 →
    s.value (2 * idx + UInt32.ofNat sign) = 0 → TRPre s (2 * idx + UInt32.ofNat sign) limit hb
  step : ∀ idx sign s limit (hb : BinOK s) (hk : KS idx s) (hs : sign < 2)
    (hv : s.value (2 * idx + UInt32.ofNat sign) = 0),
    (s.transitiveReduce (2 * idx + UInt32.ofNat sign) limit hb (pre idx sign s limit hb hk hs hv)).1.inconsistent = false →
    KS idx (s.transitiveReduce (2 * idx + UInt32.ofNat sign) limit hb (pre idx sign s limit hb hk hs hv)).1
  back : ∀ idx s, KS idx s → K s

/-- Both signs of `idx` in the probing loop of `kissat_transitive_reduction` (transitive.c);
  returns whether to terminate. -/
def transitiveProbeLoop.transitiveSign {K : Solver → Prop} {KS : UInt32 → Solver → Prop} (hT : TRHooks K KS)
    (limit : UInt64) (idx : UInt32) (sign : Nat) (s : Solver) (h : KS idx s) : Solver × Bool :=
  if hs : sign < 2 then
    let lit := 2 * idx + UInt32.ofNat sign
    if hv : s.value lit != 0 then transitiveProbeLoop.transitiveSign hT limit idx (sign + 1) s h
    else
      let s' := (s.transitiveReduce lit limit (hT.bin idx s h)
        (hT.pre idx sign s limit (hT.bin idx s h) h hs (by simpa using hv))).1
      if hc : s'.inconsistent || s'.stats.transitive_ticks > limit || s'.terminationFlagged then (s', true)
      else transitiveProbeLoop.transitiveSign hT limit idx (sign + 1) s'
        (hT.step idx sign s limit _ h hs (by simpa using hv) (Bool.or3_left hc))
  else (s, false)
termination_by 2 - sign

theorem transitiveSign_KS {K : Solver → Prop} {KS : UInt32 → Solver → Prop} (hT : TRHooks K KS)
    (limit : UInt64) (idx : UInt32) (sign : Nat) (s : Solver) (h : KS idx s) :
    (transitiveProbeLoop.transitiveSign hT limit idx sign s h).2 = false →
      KS idx (transitiveProbeLoop.transitiveSign hT limit idx sign s h).1 := by
  rw [transitiveProbeLoop.transitiveSign]
  split
  · dsimp only
    split
    · exact transitiveSign_KS hT limit idx (sign + 1) s h
    · split
      · intro e; simp at e
      · exact transitiveSign_KS hT limit idx (sign + 1) _ _
  · intro _; exact h
termination_by 2 - sign

/-- The probing loop of `kissat_transitive_reduction` (transitive.c): pops the probes from the
  end. Returns the solver and the remaining probes. -/
def transitiveProbeLoop {K : Solver → Prop} {KS : UInt32 → Solver → Prop} (hT : TRHooks K KS)
    (limit : UInt64) (probes : Array UInt32) (s : Solver) (h : K s) : Solver × Array UInt32 :=
  if _h : probes.size = 0 then (s, probes)
  else
    let idx := probes.back!
    let probes := probes.pop
    let s := s.setVarFlag idx VarFlags.transitive false
    have h1 : K s := hT.flag _ idx h
    if ha : !s.isActive idx then transitiveProbeLoop hT limit probes s h1
    else
      let r := transitiveProbeLoop.transitiveSign hT limit idx 0 s (hT.start s idx h1 (by simpa using ha))
      if hr : r.2 then (r.1, probes)
      else transitiveProbeLoop hT limit probes r.1 (hT.back idx _ (transitiveSign_KS hT _ _ _ _ _ (by simpa using hr)))
termination_by probes.size
decreasing_by all_goals (simp [Array.size_pop]; omega)

/-- Port of `kissat_transitive_reduction` (transitive.c). -/
def transitiveReduction {K : Solver → Prop} {KS : UInt32 → Solver → Prop} (hT : TRHooks K KS) (s : Solver)
    (h : s.inconsistent = false → K s.prioritizeBinaries) : Solver :=
  if hi : s.inconsistent then s
  else if s.options.transitive == 0 then s
  else if s.terminationFlagged then s
  else
    -- transitive_reductions: METRIC
    let s := s.prioritizeBinaries
    let limit := s.effortLimit s.stats.transitive_ticks s.options.transitiveeffort
    let probes := s.scheduleTransitive
    let (s, probes) := transitiveProbeLoop hT limit probes s (h (by simpa using hi))
    if s.options.transitivekeep != 0 then s
    else Id.run do
      let mut s := s
      for idx in probes do
        s := s.setVarFlag idx VarFlags.transitive false
      return s

/-! ### `probe.c` -/

/-- Run `f` unless the solver is already out of resources (the search then ends with `unknown`;
  C has aborted there). -/
@[inline] def unlessOOR (f : Solver → Solver) (s : Solver) : Solver := if s.outOfResources then s else f s

/-- `unlessOOR` for a technique that also returns a flag (`false` when skipped). -/
@[inline] def unlessOORB (f : Solver → Bool × Solver) (s : Solver) : Bool × Solver :=
  if s.outOfResources then (false, s) else f s

/-- The certificate of the backbone computation on `s` unless stopped (erased). -/
abbrev BBPre (K : Solver → Array Lit → Nat → Array Lit → Prop) (s : Solver) : Prop :=
  s.outOfResources = false → s.inconsistent = false → BBStart K (INC! s backbone_computations)

/-- `binaryClausesBackbone` unless stopped (`unlessOOR`). -/
def bbStep {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooks K) (s : Solver)
    (h : BBPre K s) : Solver :=
  if hn : s.outOfResources then s else binaryClausesBackbone hK s (h (by simpa using hn))

/-- `transitiveReduction` unless stopped (`unlessOOR`). -/
def trStep {K : Solver → Prop} {KS : UInt32 → Solver → Prop} (hT : TRHooks K KS) (s : Solver)
    (h : s.outOfResources = false → s.inconsistent = false → K s.prioritizeBinaries) : Solver :=
  if hn : s.outOfResources then s else transitiveReduction hT s (h (by simpa using hn))

/-- `backtrackPropagateAndFlushTrail` unless stopped (`unlessOOR`). -/
def bpftStep (s : Solver) (h : s.outOfResources = false → BpftPre s) : Solver :=
  if hn : s.outOfResources then s else s.backtrackPropagateAndFlushTrail (h (by simpa using hn))

/-- `substitute complete` unless stopped (`unlessOOR`). -/
def substStep {Ks Kr Ke : Solver → Prop} (hk : SubstHooks Ks Kr Ke) (complete : Bool) (s : Solver)
    (h : s.outOfResources = false → Ks s) : Solver :=
  if hn : s.outOfResources then s else substitute hk complete s (h (by simpa using hn))

/-- `vivify` unless stopped (`unlessOOR`). -/
def vivStep {Kv : Solver → Prop} {Kl : Array Ref → Solver → Prop} {Kc : Ref → Solver → Prop}
    (hk : VivHooks Kv Kl Kc) (s : Solver) (h : s.outOfResources = false → Kv s) : Solver :=
  if hn : s.outOfResources then s else vivify hk s (h (by simpa using hn))

/-- `kissat_sweep` unless stopped (`unlessOOR`); its result is ignored. -/
def swStep (s : Solver) (h : s.outOfResources = false → SweepPre s) : Solver :=
  if hn : s.outOfResources then s else (s.sweep (h (by simpa using hn))).2

/-- `kissat_congruence` unless stopped (`unlessOORB`). -/
def congStepB (s : Solver) (h : s.outOfResources = false → CongPre s) : Bool × Solver :=
  if hn : s.outOfResources then (false, s) else s.congruenceEntry (h (by simpa using hn))

/-- `kissat_congruence` unless stopped (`unlessOOR`); its result is ignored. -/
def congStep (s : Solver) (h : s.outOfResources = false → CongPre s) : Solver := (congStepB s h).2

/-- `kissat_factor` unless stopped (`unlessOOR`). -/
def facStep (s : Solver) (h : s.outOfResources = false → FactorPre s) : Solver :=
  if hn : s.outOfResources then s else s.factor (h (by simpa using hn))

/-- The invariants of the probing rounds (erased): `J0` at the start of a round, `J` between the
  techniques. They give the invariants of the backtrack (`BpftPre`), of substitution (`Ks`), of
  vivification (`Kv`), of the backbone computation (`Kb`) and of transitive reduction (`Kt`, `KSt`),
  and are kept by every technique. -/
structure ProbeHooks (J0 J : Solver → Prop) (Kb : Solver → Array Lit → Nat → Array Lit → Prop)
    (Kt : Solver → Prop) (KSt : UInt32 → Solver → Prop) (Ks Kr Ke : Solver → Prop) (Kv : Solver → Prop)
    (Kl : Array Ref → Solver → Prop) (Kc : Ref → Solver → Prop) : Prop where
  bpre : ∀ t, J0 t → t.outOfResources = false → BpftPre t
  first : ∀ t (ht : J0 t), J (bpftStep t (bpre t ht))
  congPre : ∀ t, J t → t.outOfResources = false → CongPre t
  cong : ∀ t (ht : J t), J (congStep t (congPre t ht))
  hsub : SubstHooks Ks Kr Ke
  subPre : ∀ t, J t → t.outOfResources = false → Ks t
  subst : ∀ t (ht : J t), J (substStep hsub false t (subPre t ht))
  hviv : VivHooks Kv Kl Kc
  vivPre : ∀ t, J t → t.outOfResources = false → Kv t
  viv : ∀ t (ht : J t), J (vivStep hviv t (vivPre t ht))
  swPre : ∀ t, J t → t.outOfResources = false → SweepPre t
  sweep : ∀ t (ht : J t), J (swStep t (swPre t ht))
  facPre : ∀ t, J t → t.outOfResources = false → FactorPre t
  factor : ∀ t (ht : J t), J (facStep t (facPre t ht))
  htr : TRHooks Kt KSt
  tr : ∀ t, J t → t.outOfResources = false → t.inconsistent = false → Kt t.prioritizeBinaries
  trKeep : ∀ t (ht : J t), J (trStep htr t (tr t ht))
  hbb : BBHooks Kb
  /-- the backbone computation after substitution -/
  bbS : ∀ t (ht : J t), BBPre Kb (substStep hsub false t (subPre t ht))
  /-- the backbone computation after substitution and transitive reduction -/
  bbT : ∀ t (ht : J t), BBPre Kb (trStep htr (substStep hsub false t (subPre t ht)) (tr _ (subst t ht)))
  bbKeep : ∀ t (hb : BBPre Kb t), J t → J (bbStep hbb t hb)
  last : ∀ t, J t → J0 t

variable {J0 J : Solver → Prop} {Kb : Solver → Array Lit → Nat → Array Lit → Prop} {Kt : Solver → Prop}
  {KSt : UInt32 → Solver → Prop} {Ks Kr Ke Kv : Solver → Prop} {Kl : Array Ref → Solver → Prop}
  {Kc : Ref → Solver → Prop}

/-- Port of `probe` (probe.c). -/
def probeRound (H : ProbeHooks J0 J Kb Kt KSt Ks Kr Ke Kv Kl Kc) (s : Solver) (h : J0 s) : Solver :=
  let s1 := bpftStep s (H.bpre s h)
  have h1 := H.first s h
  -- STOP_SEARCH_AND_START_SIMPLIFIER and kissat_phase: profiling and output only
  -- the results of `kissat_congruence` and `kissat_sweep` are ignored, as in C
  let s2 := congStep s1 (H.congPre s1 h1)
  have h2 := H.cong s1 h1
  let s3 := substStep H.hsub false s2 (H.subPre s2 h2)
  have h3 := H.subst s2 h2
  let s4 := bbStep H.hbb s3 (H.bbS s2 h2)
  have h4 := H.bbKeep s3 _ h3
  let s5 := vivStep H.hviv s4 (H.vivPre s4 h4)
  have h5 := H.viv s4 h4
  let s6 := swStep s5 (H.swPre s5 h5)
  have h6 := H.sweep s5 h5
  let s7 := substStep H.hsub false s6 (H.subPre s6 h6)
  have h7 := H.subst s6 h6
  let s8 := trStep H.htr s7 (H.tr s7 h7)
  let s9 := bbStep H.hbb s8 (H.bbT s6 h6)
  have h9 := H.bbKeep s8 (H.bbT s6 h6) (H.trKeep s7 h7)
  facStep s9 (H.facPre s9 h9)

theorem probeRound_J (H : ProbeHooks J0 J Kb Kt KSt Ks Kr Ke Kv Kl Kc) (s : Solver) (h : J0 s) :
    J (probeRound H s h) :=
  H.factor _ (H.bbKeep _ _ (H.trKeep _ (H.subst _ (H.sweep _ (H.viv _ (H.bbKeep _ _ (H.subst _ (H.cong _
    (H.first _ h)))))))))

/-- The rounds of `kissat_probe` (probe.c). -/
def probeRounds (H : ProbeHooks J0 J Kb Kt KSt Ks Kr Ke Kv Kl Kc) (s : Solver) (h : J0 s) (round maxRounds : Nat) : Solver :=
  if round < maxRounds then
    let before := s.active
    let s' := probeRound H s h
    if s'.inconsistent || before == s'.active then s'
    else probeRounds H s' (H.last _ (probeRound_J H s h)) (round + 1) maxRounds
  else s
termination_by maxRounds - round

/-- `UPDATE_CONFLICT_LIMIT (probe, probings, NLOGN, true)` (probe.c). -/
def updateProbeLimit (s : Solver) : Solver :=
  if s.inconsistent then s else
  let delta := s.updateConflictLimitDelta s.options.probeint s.stats.probings (kNlogpown · 1) true
    -- CLAMP: `probeint ≥ 2`, `nlogn (probings) ≥ 1` and `scale_delta` scales by at least 25
    (UInt64.ofNat s.options.probeint)
  let (lim, s) := s.conflictsPlus delta
  { s with limits := { s.limits with probeConflicts := lim } }

/-- The start of `kissat_probe` (probe.c). -/
def probeStart (s : Solver) : Solver :=
  let s := INC! s probings
  { s with probing := true }

/-- The end of `kissat_probe` (probe.c). -/
def probeFinish (s : Solver) : UInt32 × Solver :=
  let s := s.classify
  let s := s.updateProbeLimit
  let s := { s with last := { s.last with ticksProbe := s.stats.search_ticks } }
  let s := { s with probing := false }
  -- when out of resources the result is `unknown`
  (if s.inconsistent && !s.outOfResources then 20 else 0, s)

/-- Port of `kissat_probe` (probe.c); `h` is the invariant at the start of the first round
  (erased). -/
def probe (H : ProbeHooks J0 J Kb Kt KSt Ks Kr Ke Kv Kl Kc) (s : Solver) (h : J0 s.probeStart) : UInt32 × Solver :=
  probeFinish (probeRounds H s.probeStart h 0 s.options.proberounds)

end Solver
end LeanKissat
