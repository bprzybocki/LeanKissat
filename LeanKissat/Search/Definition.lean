import LeanKissat.Search.Forward
import LeanKissat.Proofs.KittenDef

/-!
General definitions in variable elimination (`definition.c`).

`kissat_find_definition` exports the occurrences of `lit` and `NOT lit` (without the pivot) to the
kitten sub-solver of the solver (`solver->kitten`, the field `kitten`, created by
`init_map_and_kitten` in `eliminate.c`) with their positions in the watch lists as identifiers. If
they are unsatisfiable, the identifiers of a clausal core (shrunken in up to `definitioncores - 1`
more rounds) name the gate clauses, and if the core has clauses of one side only the other literal
is a unit.

The counters of kitten (`kitten_ticks`, `kitten_propagations`, `kitten_solved`) are counters of
the solver (C: `kitten->kissat`): they are copied into the embedding of the kitten, with the
termination flag, when `kissat_find_definition` starts, and back when it ends.

The certificate `DefPre` gives kitten's preconditions for the exported clauses (distinct
variables, importable literals) and, for its invariant `DK`, a literal other than the exception
in each of them.

The counters `definitions_checked`, `definitions_extracted`, `definition_units` and
`definitions_eliminated` are `METRIC`s and `STATISTIC`s and are not kept. The branch with
`traverse_one_sided_core_lemma` exists only for proof output and internal checking: release Kissat
without proof output learns the unit with `kissat_learned_unit`, as here.
-/

namespace LeanKissat
namespace Solver

/-- The gate clauses found by `kissat_find_gates` (`solver->gates[0]`, `solver->gates[1]`, as
  watches) and `solver->resolve_gate`. -/
structure Gates where
  g0 : Array UInt32 := #[]
  g1 : Array UInt32 := #[]
  resolveGate : Bool := false

/-- Push a gate watch on `gates[negative]`. -/
@[inline] def Gates.push (g : Gates) (negative : Bool) (w : UInt32) : Gates :=
  if negative then { g with g1 := g.g1.push w } else { g with g0 := g.g0.push w }

/-! ### Exporting the occurrences -/

/-- The literals exported for the watch `w` in `kissat_find_definition`: `1, &other` for a binary
  watch, `c->size, c->lits` for a large one. -/
def defLits (s : Solver) (w : UInt32) : Array UInt32 :=
  if watchIsBinary w then #[watchLit w] else s.arena.lits (watchRef w)

/-- The exception of the clause exported for the watch `w` of `except`: `INVALID_LIT` for a binary
  watch. -/
def defExcept (except : Lit) (w : UInt32) : UInt32 :=
  if watchIsBinary w then INVALID_LIT else except

/-- An exported clause meets kitten's preconditions (distinct variables, importable literals) and
  has a literal other than the exception. -/
def ExpOK (elits : Array UInt32) (except : UInt32) : Prop :=
  Kitten.DistinctVars elits except ∧ Kitten.ExtLitsOK elits except ∧ ∃ t, t < elits.size ∧ elits[t]! ≠ except

/-- The certificate of `kissat_find_definition` for `lit`: the clauses exported for the watches of
  `lit` and `NOT lit` meet `ExpOK`, and there are fewer than `2^32` of them (the identifiers are
  `unsigned`). -/
def DefPre (s : Solver) (lit : Lit) : Prop :=
  (∀ w ∈ (s.watchesOf lit).data.toList, ExpOK (s.defLits w) (defExcept lit w)) ∧
    (∀ w ∈ (s.watchesOf (NOT lit)).data.toList, ExpOK (s.defLits w) (defExcept (NOT lit) w)) ∧
    (s.watchesOf lit).size + (s.watchesOf (NOT lit)).size < 2 ^ 32

/-- The loop of `kissat_find_definition` (definition.c) over the watches `ws` of `except` from
  position `p` (`all_binary_large_watches`): the clause of the watch is exported to kitten with
  the identifier `exported` (`kitten_clause_with_id_and_exception`). -/
def exportLoop (s : Solver) (except : Lit) (ws : WVec)
    (hc : ∀ w ∈ ws.data.toList, ExpOK (s.defLits w) (defExcept except w)) (p : Nat) (exported : UInt32)
    (k : Kitten) (hk : Kitten.DK k ∧ k.status = 0) : {k : Kitten // Kitten.DK k ∧ k.status = 0} × UInt32 :=
  if hp : p < ws.size then
    let w := ws.data[p]
    have hw : ExpOK (s.defLits w) (defExcept except w) := hc w (Array.getElem_mem_toList hp)
    let k' := k.kittenClauseWithIdAndException exported (s.defLits w) (defExcept except w) hw.1 hw.2.1
    exportLoop s except ws hc (p + 1) (exported + 1) k' (hk.1.export hk.2 _ _ _ hw.1 hw.2.1 hw.2.2)
  else (⟨k, hk⟩, exported)
termination_by ws.size - p

/-! ### The core rounds -/

/-- Port of `traverse_definition_core` (definition.c): the watch of the core clause `id` is a gate
  clause (`solver->gates[sign]`). C asserts `tmp < SIZE_WATCHES (*watches1)`. -/
def traverseDefinitionCore (ws0 ws1 : WVec) (g : Gates) (id : UInt32) : Gates :=
  if id.toNat < ws0.size then g.push false ws0.data[id.toNat]!
  else
    let tmp := id.toNat - ws0.size
    g.push true ws1.data[tmp]!

/-- The core rounds `i, …, cores` of `kissat_find_definition` (definition.c,
  `i <= GET_OPTION (definitioncores)`): shrink to the clausal core, shuffle, solve with the ticks
  limit `10 * limit` and compute the next core. `inl` is the kitten after an aborted round
  (`kitten_solve` answered 0), `inr` the kitten with the last core. C asserts `!tmp || tmp == 20`
  (`DK.round20`). -/
def defCores (limit : UInt64) (cores : Nat) (i : Nat) (k : Kitten)
    (h : Kitten.DK k ∧ k.status = 21 ∧ k.inconsistent ≠ Kitten.INVALID) :
    {k : Kitten // Kitten.KInv k} ⊕ {k : Kitten // Kitten.DK k ∧ k.status = 21 ∧ k.inconsistent ≠ Kitten.INVALID} :=
  if i ≤ cores then
    have hp := h.1.shrinkPre h.2.1 h.2.2
    let k1 := k.kittenShrinkToClausalCore hp
    have h1 := h.1.shrink hp
    let k2 := k1.kittenShuffleClauses h1.2
    have h2 := h1.1.shuffle h1.2
    let k3 := k2.kittenSetTicksLimit (10 * limit)
    have h3 := h2.1.setTicks (10 * limit)
    let r := k3.kittenSolve h3.1.inv
    if hr : r.1 = 0 then .inl ⟨r.2, (Kitten.kittenSolve_spec k3 h3.1.inv).1⟩
    else
      have h20 : r.1 = 20 := h.1.round20 hp h1.2 (10 * limit) h3.1.inv hr
      have h4 := h3.1.solve (h3.2.trans h2.2) h20
      let c := r.2.kittenComputeClausalCore h4.1.inv ⟨h4.2, h4.1.ant⟩
      defCores limit cores (i + 1) c.2.2 (h4.1.core h4.2)
  else .inr ⟨k, h⟩
termination_by cores + 1 - i

/-! ### `kissat_find_definition` -/

/-- The embedding of the kitten (`kitten->kissat`): the kitten counters of the solver and its
  termination flag. -/
def kittenEmbedding (s : Solver) : Kitten.Embedding :=
  { kitten_ticks := GET! s kitten_ticks, kitten_propagations := GET! s kitten_propagations,
    kitten_solved := GET! s kitten_solved, terminated := s.terminationFlagged }

/-- The end of `kissat_find_definition` (`CLEAR_STACK (solver->analyzed)`): the kitten and its
  counters go back into the solver. -/
def endDefinition (s : Solver) (k : {k : Kitten // Kitten.KInv k}) : Solver :=
  { s with
    stats := ((s.stats.set Counters.idx_kitten_ticks k.1.kissat.kitten_ticks).set
      Counters.idx_kitten_propagations k.1.kissat.kitten_propagations).set Counters.idx_kitten_solved
      k.1.kissat.kitten_solved
    kitten := k
    analyzed := s.analyzed.clear }

/-- The end of `kissat_find_definition` (definition.c) after the core rounds, from
  `INC (definitions_extracted)`: the watches of the core clauses are the gate clauses, and a core
  with clauses of one side only gives a unit (`kissat_learned_unit`). -/
def defExtract (s : Solver) (lit : Lit) (g : Gates)
    (k : {k : Kitten // Kitten.DK k ∧ k.status = 21 ∧ k.inconsistent ≠ Kitten.INVALID}) : Bool × Gates × Solver :=
  let notLit := NOT lit
  -- INC (definitions_extracted): METRIC
  let g := k.1.kittenTraverseCoreIds g (traverseDefinitionCore (s.watchesOf lit) (s.watchesOf notLit)) k.2.2.1
  let size0 := g.g0.size
  let size1 := g.g1.size
  let unit := if size0 == 0 then notLit else if size1 == 0 then lit else INVALID_LIT
  -- INC (definition_units): STATISTIC
  let s := if unit != INVALID_LIT then s.learnedUnit unit else s
  -- `solver->gate_eliminated = GATE_ELIMINATED (definitions)`: statistics only
  (true, { g with resolveGate := true }, s.endDefinition ⟨k.1, k.2.1.inv⟩)

/-- `kissat_find_definition` (definition.c) after exporting the clauses, from
  `INC (definitions_checked)`: solving with the `definitionticks` limit, the core rounds and the
  extraction. -/
def defSolve (s : Solver) (lit : Lit) (g : Gates) (k1 : {k : Kitten // Kitten.DK k ∧ k.status = 0}) :
    Bool × Gates × Solver :=
  -- INC (definitions_checked): METRIC
  let limit : UInt64 := UInt64.ofNat s.options.definitionticks
  let k2 := k1.1.kittenSetTicksLimit limit
  have h2 := k1.2.1.setTicks limit
  let r := k2.kittenSolve h2.1.inv
  if hr : r.1 = 20 then
    have h3 := h2.1.solve (h2.2.trans k1.2.2) hr
    let c := r.2.kittenComputeClausalCore h3.1.inv ⟨h3.2, h3.1.ant⟩
    match defCores limit s.options.definitioncores 2 c.2.2 (h3.1.core h3.2) with
    | .inl k => (false, g, s.endDefinition k)
    | .inr k => s.defExtract lit g k
  else (false, g, s.endDefinition ⟨r.2, (Kitten.kittenSolve_spec k2 h2.1.inv).1⟩)

/-- Port of `kissat_find_definition` (definition.c). -/
def findDefinition (s : Solver) (lit : Lit) (g : Gates) (hc : DefPre s lit) : Bool × Gates × Solver :=
  if s.options.definitions == 0 then (false, g, s) else
  -- START (definition): profiling only
  let k0 := { s.kitten.1 with kissat := s.kittenEmbedding }
  have h0 : Kitten.KInv k0 := s.kitten.2.setKissat _
  let k0 := k0.kittenClear
  let notLit := NOT lit
  let ws0 := s.watchesOf lit
  let ws1 := s.watchesOf notLit
  let k0 := k0.kittenTrackAntecedents (Kitten.kittenClear_track _)
  have h0 := Kitten.DK.clearTrack h0
  let (k1, exported) := exportLoop s lit ws0 hc.1 0 0 k0 h0
  let (k1, _) := exportLoop s notLit ws1 hc.2.1 0 exported k1.1 k1.2
  s.defSolve lit g k1

end Solver
end LeanKissat
