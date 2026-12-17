import LeanKissat.Search.Reduce
import LeanKissat.Util.Sort
import LeanKissat.Util.FloatFacts

/-
Reordering decisions by clause-size weights (`reorder.c`).
-/
namespace LeanKissat
namespace Solver

/-- The binary watches of `lit` from position `p` in `compute_weights` (reorder.c,
  `all_binary_blocking_watches`): each binary clause adds `w` to the weights of both literals. -/
def binWeightLoop (s : Solver) (lit : Lit) (ws : WVec) (w : Float) (p : Nat) (weights : FloatArray) :
    FloatArray :=
  if _h : p < ws.size then
    let watch := ws.get! p
    if !watchIsBinary watch then binWeightLoop s lit ws w (p + 2) weights
    else
      let other := watchLit watch
      if other < lit then binWeightLoop s lit ws w (p + 1) weights
      else if !s.isActive (IDX other) then binWeightLoop s lit ws w (p + 1) weights
      else
        let weights := weights.set! lit.toNat (weights.get! lit.toNat + w)
        let weights := weights.set! other.toNat (weights.get! other.toNat + w)
        binWeightLoop s lit ws w (p + 1) weights
  else weights
termination_by ws.size - p

/-- Port of `compute_weights` (reorder.c). The result is indexed by literals,
  except that entry `idx` of every active variable `idx` is overwritten by its
  combined variable weight (exactly as in C, which reuses the array). -/
def computeWeights (s : Solver) : FloatArray := Id.run do
  let lits := 2 * s.vars.toNat
  let mut weights := FloatArray.mk (Array.replicate lits 0.0)
  let maxSize := s.options.reordermaxsize
  -- DEVIATION: C leaves `table[0]` and `table[1]` uninitialized; they are never read
  -- since at the root level after propagation every non-satisfied irredundant clause
  -- has at least two unassigned literals.
  let mut table := FloatArray.mk (Array.replicate (maxSize + 1) 0.0)
  let mut weight : Float := 1
  for size in [2:maxSize + 1] do
    table := table.set! size weight
    weight := weight / 2.0
  let last := s.lastIrredundant
  for c in s.arena.clauseRefsFrom 0 do
    if last != INVALID_REF && c > last then break
    if s.arena.redundant c then continue
    if s.arena.garbage c then continue
    let n := (s.arena.size c).toNat
    let mut size := 0
    let mut satisfied := false
    for i in [0:n] do
      let v := s.value (s.arena.lit c i)
      if vTrue v then
        satisfied := true
        break
      if v == 0 && size < maxSize then
        size := size + 1
        if size == maxSize then break
    if satisfied then continue
    let w := table.get! size
    for i in [0:n] do
      let lit := (s.arena.lit c i).toNat
      weights := weights.set! lit (weights.get! lit + w)
  let w := table.get! 2
  for l in [0:lits] do
    let lit := UInt32.ofNat l
    if !s.isActive (IDX lit) then continue
    weights := s.binWeightLoop lit (s.watchesOf lit) w 0 weights
  for i in [0:s.vars.toNat] do
    if !s.isActive (UInt32.ofNat i) then continue
    let pos := weights.get! (2 * i)
    let neg := weights.get! (2 * i + 1)
    -- MAX (A, B) = (A) < (B) ? (B) : (A); MIN (A, B) = (A) < (B) ? (A) : (B)
    let maxPosNeg := if pos < neg then neg else pos
    let minPosNeg := if pos < neg then pos else neg
    let scaledMinPosNeg := 2 * minPosNeg
    weights := weights.set! i (maxPosNeg + scaledMinPosNeg)
  return weights

/-- Port of `less_focused_order` (reorder.c). -/
@[inline] def lessFocusedOrder (q : Queue) (weights : FloatArray) (a b : UInt32) : Bool :=
  let u := weights.get! a.toNat
  let v := weights.get! b.toNat
  if u < v then true
  else if u > v then false
  else q.linkStamp a < q.linkStamp b

theorem lessFocusedOrder_asymm (q : Queue) (weights : FloatArray) :
    Sorting.Asymm (lessFocusedOrder q weights) := by
  intro a b h
  simp only [lessFocusedOrder] at h ⊢
  exact Float.lex_asymm (fun ht => by
    simp only [decide_eq_true_eq] at ht; simp only [decide_eq_false_iff_not]; exact UInt32.lt_asymm ht) h

/-- Port of `less_stable_order` (reorder.c). -/
@[inline] def lessStableOrder (h : Heap) (weights : FloatArray) (a b : UInt32) : Bool :=
  let u := weights.get! a.toNat
  let v := weights.get! b.toNat
  if u < v then true
  else if u > v then false
  else
    let s := h.getScore a
    let t := h.getScore b
    if s < t then true
    else if s > t then false
    else b < a

theorem lessStableOrder_asymm (h : Heap) (weights : FloatArray) :
    Sorting.Asymm (lessStableOrder h weights) := by
  intro a b hab
  simp only [lessStableOrder] at hab ⊢
  exact Float.lex_asymm (Float.lex_asymm (fun ht => by
    simp only [decide_eq_true_eq] at ht; simp only [decide_eq_false_iff_not]; exact UInt32.lt_asymm ht)) hab

/-- Port of `sort_active_variables_by_weight` (reorder.c). -/
def sortActiveVariablesByWeight (s : Solver) (weights : FloatArray) : U32Vec := Id.run do
  let mut sorted := U32Vec.empty
  for i in [0:s.vars.toNat] do
    if s.isActive (UInt32.ofNat i) then sorted := sorted.push (UInt32.ofNat i)
  if s.stable then
    let h := s.scores
    return Sorting.sortU32 (lessStableOrder h weights) (lessStableOrder_asymm h weights) sorted
  else
    let q := s.queue
    return Sorting.sortU32 (lessFocusedOrder q weights) (lessFocusedOrder_asymm q weights) sorted

/-- The moves of `reorder_focused` (reorder.c) from position `i` of the sorted variables. Moving
  needs the queue invariant (`Queue.QL`), which each move keeps, and the sorted variables to be
  active. -/
def reorderMoves (s : Solver) (hb : ∀ v, ((s.flags.get! v &&& VarFlags.active) != 0) = true → v < s.vars.toNat)
    (sorted : U32Vec) (hs : ∀ i < sorted.size, s.isActive (sorted.get! i) = true) (i : Nat) (q : Queue)
    (hq : Queue.QL (fun v => (s.flags.get! v &&& VarFlags.active) != 0) s.vars.toNat q) : Queue :=
  if hi : i < sorted.size then
    let idx := sorted.get! i
    let assigned := s.value (LIT idx) != 0
    s.reorderMoves hb sorted hs (i + 1)
      (q.moveToFront idx assigned (hq.moveToFrontPre (hb _ (hs i hi)) (hs i hi) _))
      (hq.moveToFront (hb _ (hs i hi)) (hs i hi) _ _)
  else q
termination_by sorted.size - i

/-- The precondition of `reorder_focused`: the queue invariant, and the sorted variables are
  active (`sort_active_variables_by_weight`). -/
abbrev ReorderPre (s : Solver) : Prop :=
  QueueOK s ∧ ∀ i < (s.sortActiveVariablesByWeight s.computeWeights).size,
    s.isActive ((s.sortActiveVariablesByWeight s.computeWeights).get! i) = true

/-- Port of `reorder_focused` (reorder.c). INC (reordered_focused): STATISTIC. -/
def reorderFocused (s : Solver) (h : ReorderPre s) : Solver :=
  let weights := s.computeWeights
  let sorted := s.sortActiveVariablesByWeight weights
  let q := s.queue
  let s' := { s with queue := {} }
  { s' with queue := s'.reorderMoves h.1.2 sorted h.2 0 q h.1.1 }

/-- Port of `reorder_stable` (reorder.c). INC (reordered_stable): STATISTIC. -/
def reorderStable (s : Solver) : Solver := Id.run do
  let weights := s.computeWeights
  let mut s := s.rescaleScores
  let sorted := s.sortActiveVariablesByWeight weights
  let n := sorted.size
  let mut h := s.scores
  s := { s with scores := {} }
  for k in [0:n] do
    let idx := sorted.get! (n - 1 - k)
    let oldScore := h.getScore idx
    let weight := weights.get! idx.toNat
    let newScore := oldScore + weight
    h := h.update idx newScore
  return { s with scores := h }

/-- The precondition of `kissat_reorder`: `ReorderPre` in focused mode. -/
abbrev ReorderAt (s : Solver) : Prop :=
  (INC! s reordered).stable = false → ReorderPre (INC! s reordered)

/-- Port of `kissat_reorder` (reorder.c). -/
def reorder (s : Solver) (h : ReorderAt s) : Solver :=
  let t := INC! s reordered
  let s := if hs : t.stable then t.reorderStable else t.reorderFocused (h (by simpa using hs))
  -- UPDATE_CONFLICT_LIMIT (reorder, reordered, LINEAR, false)
  if s.inconsistent then s else
  let delta := s.conflictLimitDelta s.options.reorderint s.nReordered kLinear false
  let (lim, s) := s.conflictsPlus delta
  { s with limits := { s.limits with reorderConflicts := lim } }

end Solver
end LeanKissat
