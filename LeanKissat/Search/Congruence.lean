import LeanKissat.Search.Vivify
import LeanKissat.Util.Radix

/-!
# Congruence closure (`congruence.c`): the closure, the gate table and the gate operations

Port of the closure state of `kissat_congruence` (`struct closure`), of the gate hash table
(`find_gate`, `index_gate`, `remove_gate`, `resize_gate_hash_table`), of merging
(`find_repr`, `merge_literals`, `learn_congruence_unit`, `add_binary_clause`, the schedule) and of
the simplification and rewriting of AND, XOR and ITE gates (`simplify_*_gate`,
`rewrite_*_gate`, `update_*_gate`, `shrink_*_gate`).

Representation (C → Lean):
* `gate *` → the position (`id`) of the gate in the gate store `Closure.gates`, which holds all
  gates created by the closure. Gates are never freed before `reset_closure`, so the `garbage`
  stack of C (only used to free gates) is not kept.
* `struct gate` → `Gate`. The bits `marked` and `shrunken` are only used for logging, checking
  and freeing memory in C and are not kept. `shrink_gate` truncates `rhs` (C writes
  `INVALID_LIT` after the new end only to know the allocated size).
* `gate_hash_table` → the array `Closure.table` of slots (`0` empty, `REMOVED_SLOT` for the
  `REMOVED` marker, `id + 2` for gate `id`) and the counter `entries`. `table.size` is
  `hash.size`.
* `gates *occurrences` → `Array (Array Nat)` of gate ids indexed by literal.
* `unsigned_fifo schedule` → the array `schedule` with the position `head` of its first element.
* `unsigned *units` (a pointer into the trail) → the trail position `units`.
* `litpair` → `Lit × Lit`.

The statistics of the closure that are `STATISTIC`s in C (`congruent_ands`, `congruent_lookups`,
`congruent_collisions`, `congruent_units`, `congruent_simplified`, ...) are not kept; the
`COUNTER`s `closures`, `congruent`, `congruent_gates*` and `congruent_matched*` are.
The `check_*` functions and the proof chains (`CHECKING_OR_PROVING`) are not ported: without
checker and proof they do nothing.
-/

namespace LeanKissat

/-- `AND_GATE`, `XOR_GATE`, `ITE_GATE` (congruence.c). -/
def AND_GATE : Nat := 0
def XOR_GATE : Nat := 1
def ITE_GATE : Nat := 2

/-- `MAX_ARITY` (congruence.c). -/
def MAX_ARITY : Nat := (1 <<< 26) - 1
/-- `SIZE_NONCES` (congruence.c). -/
def SIZE_NONCES : Nat := 16
/-- `MAX_HASH_TABLE_SIZE` (congruence.c). -/
def MAX_HASH_TABLE_SIZE : Nat := 1 <<< 32
/-- The slot value of the `REMOVED` marker of the gate table. -/
def REMOVED_SLOT : Nat := 1

/-! ### Array and literal facts -/

theorem getElem!_set!_ite {α} [Inhabited α] (xs : Array α) (i j : Nat) (x : α) :
    (xs.set! i x)[j]! = if i = j ∧ i < xs.size then x else xs[j]! := by
  split
  · next h => obtain ⟨rfl, h⟩ := h; exact Array.getElem!_set!_self _ _ _ h
  · next h =>
    by_cases e : i = j
    · subst e
      have : xs.size ≤ i := by omega
      rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds_eq_of_size_le this]
    · exact Array.getElem!_set!_ne _ _ _ _ e

theorem getElem!_push_ite {α} [Inhabited α] (xs : Array α) (j : Nat) (x : α) :
    (xs.push x)[j]! = if j < xs.size then xs[j]! else if j = xs.size then x else default := by
  split
  · next h => rw [getElem!_pos (xs.push x) j (by simp; omega), getElem!_pos xs j h, Array.getElem_push_lt h]
  · next h =>
    split
    · next e => subst e; rw [getElem!_pos (xs.push x) _ (by simp), Array.getElem_push_eq]
    · next e => rw [getElem!_neg (xs.push x) j (by simp; omega)]

theorem lit_not_toNat (l : Lit) : (NOT l).toNat = if l.toNat % 2 = 0 then l.toNat + 1 else l.toNat - 1 := by
  have h1 : (IDX l).toNat = l.toNat / 2 := by simp [IDX, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have h2 : (IDX (NOT l)).toNat = (NOT l).toNat / 2 := by
    simp only [IDX, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; simp
  rw [IDX_NOT] at h2
  have hne : (NOT l).toNat ≠ l.toNat := fun e => NOT_ne l (UInt32.toNat_inj.mp e)
  split <;> omega

theorem not_le_not {a b : Lit} (h : a.toNat < b.toNat) (hn : a ≠ NOT b) : (NOT a).toNat ≤ (NOT b).toNat := by
  have ha := lit_not_toNat a
  have hb := lit_not_toNat b
  have hne : a.toNat ≠ (NOT b).toNat := fun e => hn (UInt32.toNat_inj.mp e)
  split at ha <;> split at hb <;> omega

theorem merge_order (x y : Lit) (hxy : x ≠ y) (hn : x ≠ NOT y) :
    (if x < y then x else y).toNat ≤ (if x < y then y else x).toNat ∧
    (NOT (if x < y then x else y)).toNat ≤ (NOT (if x < y then y else x)).toNat := by
  have hne : x.toNat ≠ y.toNat := fun e => hxy (UInt32.toNat_inj.mp e)
  split
  · next h =>
    have h' : x.toNat < y.toNat := h
    exact ⟨by omega, not_le_not h' hn⟩
  · next h =>
    have h' : ¬ x.toNat < y.toNat := h
    have hn' : y ≠ NOT x := fun e => hn (by rw [e, NOT_NOT])
    exact ⟨by omega, not_le_not (by omega) hn'⟩

/-- `struct gate` (congruence.c) without `id`, `marked` and `shrunken`. -/
structure Gate where
  lhs : Lit
  hash : UInt32
  tag : Nat
  garbage : Bool
  indexed : Bool
  rhs : Array Lit
  deriving Inhabited

/-- `struct closure` (congruence.c). `hrepr` (every representative is at most the literal) gives
  the termination of `find_repr`, `htab` (every indexed gate is in the table) the termination of
  the search loop of `remove_gate`. -/
structure Closure where
  scheduled : Array Bool
  occurrences : Array (Array Nat)
  gates : Array Gate
  lits : Array Lit
  binaries : Array (Lit × Lit)
  schedule : Array Lit
  head : Nat
  repr : Array Lit
  table : Array Nat
  entries : Nat
  nonces : Array UInt64
  units : Nat
  negbincount : Array Nat
  largecount : Array Nat
  hrepr : ∀ i : Nat, (repr[i]!).toNat ≤ i
  htab : ∀ id : Nat, (gates[id]!).indexed = true → ∃ p, p < table.size ∧ table[p]! = id + 2

namespace Closure

/-! ### `init_closure` -/

/-- The nonces of `init_closure`: `n` values `1 | kissat_next_random64 (&random)`. -/
def initNonces (rng : Generator) : Nat → Array UInt64 → Array UInt64
  | 0, acc => acc
  | n + 1, acc =>
    let (r, rng) := Generator.nextRandom64 rng
    initNonces rng n (acc.push (1 ||| r))

theorem range_repr (n i : Nat) : (((List.range n).toArray.map UInt32.ofNat)[i]!).toNat ≤ i := by
  by_cases h : i < n
  · rw [getElem!_pos _ i (by simpa using h)]
    simp
    exact Nat.mod_le _ _
  · rw [getElem!_neg _ i (by simpa using h)]
    exact Nat.zero_le _

/-- Port of `init_closure` (congruence.c). The nonces are drawn from a copy of the generator of
  the solver, which is not advanced. -/
def init (s : Solver) : Closure :=
  let vars := s.vars.toNat
  let lits := 2 * vars
  { scheduled := Array.replicate vars false
    occurrences := Array.replicate lits #[]
    gates := #[]
    lits := #[]
    binaries := #[]
    schedule := #[]
    head := 0
    repr := (List.range lits).toArray.map UInt32.ofNat
    table := #[]
    entries := 0
    nonces := initNonces s.random SIZE_NONCES #[]
    units := 0
    negbincount := #[]
    largecount := #[]
    hrepr := range_repr lits
    htab := by
      intro id h
      rw [getElem!_neg (#[] : Array Gate) id (by simp)] at h
      cases h }

/-! ### `find_repr` -/

/-- The loop of `find_repr` (congruence.c). -/
def reprLoop (repr : Array Lit) (h : ∀ i : Nat, (repr[i]!).toNat ≤ i) (res : Lit) : Lit :=
  let next := repr[res.toNat]!
  if _hn : res = next then res else reprLoop repr h next
termination_by res.toNat
decreasing_by
  have h1 : (repr[res.toNat]!).toNat ≤ res.toNat := h res.toNat
  have h2 : (repr[res.toNat]!).toNat ≠ res.toNat := fun e => _hn (UInt32.toNat_inj.mp e).symm
  omega

/-- Port of `find_repr` (congruence.c). -/
@[inline] def findRepr (c : Closure) (lit : Lit) : Lit := reprLoop c.repr c.hrepr lit

/-- `repr[i] = v` for a smaller `v`. -/
def setRepr (c : Closure) (i : Nat) (v : Lit) (h : v.toNat ≤ i) : Closure :=
  { c with
    repr := c.repr.set! i v
    hrepr := by
      intro j
      rw [getElem!_set!_ite]
      split
      · next e => rw [← e.1]; exact h
      · exact c.hrepr j }

/-- The number of representatives (`repr[i] = i`): the measure of the merging loops. -/
def roots (c : Closure) : Nat := (List.range c.repr.size).countP (fun i => c.repr[i]! == UInt32.ofNat i)

/-! ### The gate store and the gate table -/

/-- Replace gate `id` by `g` with the same `indexed` bit. -/
def putGate (c : Closure) (id : Nat) (g : Gate) (h : g.indexed = (c.gates[id]!).indexed) : Closure :=
  { c with
    gates := c.gates.set! id g
    htab := by
      intro j hj
      rw [getElem!_set!_ite] at hj
      split at hj
      · next e => rw [← e.1]; rw [h] at hj; exact c.htab id hj
      · exact c.htab j hj }

/-- `g->garbage = true` (`mark_gate_as_garbage` without the `garbage` stack). -/
def markGateGarbage (c : Closure) (id : Nat) : Closure :=
  c.putGate id { c.gates[id]! with garbage := true } rfl

/-- `connect_occurrence` (congruence.c). -/
@[inline] def connectOccurrence (c : Closure) (lit : Lit) (id : Nat) : Closure :=
  { c with occurrences := c.occurrences.modify lit.toNat (·.push id) }

/-- `reduce_hash (hash, size, size)` (congruence.c). -/
@[inline] def reduceHash (hash : UInt32) (size : Nat) : Nat := hash.toNat &&& (size - 1)

theorem reduceHash_lt (hash : UInt32) {size : Nat} (h : 0 < size) : reduceHash hash size < size := by
  unfold reduceHash
  have := @Nat.and_le_right hash.toNat (size - 1)
  omega

/-- `closure_hash_table_is_full` (congruence.c). -/
def isFull (c : Closure) : Bool :=
  if c.table.size == MAX_HASH_TABLE_SIZE then false
  else if 2 * c.entries < c.table.size then false
  else true

/-- The first position `(start + j) % t.size` with `j ≥ k` whose slot satisfies `p` (the probing
  loops `while (...) if (++pos == size) pos = 0;` of the gate table). Such a position exists. -/
def probeSlot (t : Array Nat) (p : Nat → Bool) (start k : Nat)
    (h : ∃ j, k ≤ j ∧ j < t.size ∧ p t[(start + j) % t.size]! = true) : Nat :=
  let pos := (start + k) % t.size
  if hp : p t[pos]! = true then pos
  else probeSlot t p start (k + 1) (by
    obtain ⟨j, h1, h2, h3⟩ := h
    refine ⟨j, ?_, h2, h3⟩
    rcases Nat.lt_or_eq_of_le h1 with h1 | h1
    · exact h1
    · subst h1; exact absurd h3 hp)
termination_by t.size - k
decreasing_by obtain ⟨j, h1, h2, _⟩ := h; omega

theorem probeSlot_spec (t : Array Nat) (p : Nat → Bool) (start k : Nat)
    (h : ∃ j, k ≤ j ∧ j < t.size ∧ p t[(start + j) % t.size]! = true) :
    p t[probeSlot t p start k h]! = true ∧ probeSlot t p start k h < t.size := by
  rw [probeSlot]; dsimp only
  split
  · next hp => exact ⟨hp, Nat.mod_lt _ (by obtain ⟨j, _, h2, _⟩ := h; omega)⟩
  · exact probeSlot_spec t p start (k + 1) _
termination_by t.size - k
decreasing_by obtain ⟨j, h1, h2, _⟩ := h; omega

/-- An offset reaching position `p` from `start`. -/
theorem exists_offset {n start p : Nat} (hs : start < n) (hp : p < n) :
    ∃ j, j < n ∧ (start + j) % n = p := by
  by_cases h : start ≤ p
  · exact ⟨p - start, by omega, by rw [Nat.add_sub_cancel' h]; exact Nat.mod_eq_of_lt hp⟩
  · refine ⟨p + n - start, by omega, ?_⟩
    have : start + (p + n - start) = p + n := by omega
    rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hp

/-- A table with fewer non-empty slots than slots has an empty slot. -/
theorem exists_zero_slot {nt : Array Nat} (h : nt.toList.countP (· != 0) < nt.size) :
    ∃ q, q < nt.size ∧ nt[q]! = 0 := by
  apply Classical.byContradiction
  intro hn
  have : nt.toList.countP (· != 0) = nt.toList.length := by
    rw [List.countP_eq_length]
    intro a ha
    obtain ⟨q, hq, e⟩ := List.getElem_of_mem ha
    have hq' : q < nt.size := by simpa using hq
    have : nt[q]! ≠ 0 := fun e' => hn ⟨q, hq', e'⟩
    rw [getElem!_pos nt q hq'] at this
    simp only [Array.getElem_toList] at e
    rw [e] at this
    simpa using this
  rw [Array.length_toList] at this
  omega

/-- The probing for an empty slot from `start` succeeds. -/
theorem free_slot {nt : Array Nat} (start : Nat) (hs : start < nt.size)
    (h : nt.toList.countP (· != 0) < nt.size) :
    ∃ j, 0 ≤ j ∧ j < nt.size ∧ (nt[(start + j) % nt.size]! == 0) = true := by
  obtain ⟨q, hq, e⟩ := exists_zero_slot h
  obtain ⟨j, hj, ej⟩ := exists_offset hs hq
  exact ⟨j, Nat.zero_le _, hj, by rw [ej, e]; rfl⟩

theorem countP_set!_le (nt : Array Nat) (pos e : Nat) :
    (nt.set! pos e).toList.countP (· != 0) ≤ nt.toList.countP (· != 0) + 1 := by
  rw [Array.toList_set!]
  by_cases hp : pos < nt.toList.length
  · rw [List.countP_set hp]
    split <;> split <;> omega
  · rw [List.set_eq_of_length_le (by omega)]
    omega

/-- The placement loop of `resize_gate_hash_table` over the old slots from `p`: the new table and
  the number of flushed `REMOVED` slots. -/
def resizeLoop (gates : Array Gate) (old : Array Nat) (p : Nat) (nt : Array Nat) (flushed : Nat)
    (h : (nt.toList.countP (· != 0)) ≤ p ∧ old.size < nt.size) : Array Nat × Nat :=
  if hp : p < old.size then
    let e := old[p]!
    if he : e = 0 then resizeLoop gates old (p + 1) nt flushed (by omega)
    else if e = REMOVED_SLOT then resizeLoop gates old (p + 1) nt (flushed + 1) (by omega)
    else
      let g := gates[e - 2]!
      let start := reduceHash g.hash nt.size
      let pos := probeSlot nt (· == 0) start 0
        (free_slot start (reduceHash_lt _ (by omega)) (by omega))
      resizeLoop gates old (p + 1) (nt.set! pos e) flushed
        ⟨by have := countP_set!_le nt pos e; omega, by rw [Array.size_set!]; exact h.2⟩
  else (nt, flushed)
termination_by old.size - p

/-- Every gate slot of the old table from `p` and of the new table is a slot of the result. -/
theorem resizeLoop_keeps (gates : Array Gate) (old : Array Nat) (p : Nat) (nt : Array Nat) (flushed : Nat)
    (h : (nt.toList.countP (· != 0)) ≤ p ∧ old.size < nt.size) (e : Nat) (he : 2 ≤ e)
    (hin : (∃ q, q < nt.size ∧ nt[q]! = e) ∨ (∃ q, p ≤ q ∧ q < old.size ∧ old[q]! = e)) :
    ∃ q, q < (resizeLoop gates old p nt flushed h).1.size ∧ (resizeLoop gates old p nt flushed h).1[q]! = e := by
  rw [resizeLoop]
  split
  · next hp =>
    dsimp only
    have hold : ∀ q, p ≤ q → q < old.size → old[q]! = e → old[p]! = e ∨ p + 1 ≤ q := by
      intro q h1 _ h3
      rcases Nat.lt_or_eq_of_le h1 with h1 | h1
      · exact Or.inr h1
      · subst h1; exact Or.inl h3
    split
    · next h0 =>
      refine resizeLoop_keeps gates old (p + 1) nt flushed _ e he ?_
      rcases hin with hin | ⟨q, h1, h2, h3⟩
      · exact Or.inl hin
      · rcases hold q h1 h2 h3 with h4 | h4
        · omega
        · exact Or.inr ⟨q, h4, h2, h3⟩
    split
    · next h0 h1 =>
      refine resizeLoop_keeps gates old (p + 1) nt (flushed + 1) _ e he ?_
      rcases hin with hin | ⟨q, h1', h2, h3⟩
      · exact Or.inl hin
      · rcases hold q h1' h2 h3 with h4 | h4
        · unfold REMOVED_SLOT at h1; omega
        · exact Or.inr ⟨q, h4, h2, h3⟩
    · next h0 h1 =>
      refine resizeLoop_keeps gates old (p + 1) _ flushed _ e he ?_
      have hspec := probeSlot_spec nt (· == 0) (reduceHash (gates[old[p]! - 2]!).hash nt.size) 0
        (free_slot _ (reduceHash_lt _ (by omega)) (by omega))
      generalize probeSlot nt (· == 0) (reduceHash (gates[old[p]! - 2]!).hash nt.size) 0 _ = pos at hspec ⊢
      have hz : nt[pos]! = 0 := by simpa using hspec.1
      rcases hin with ⟨q, h1', h2⟩ | ⟨q, h1', h2, h3⟩
      · refine Or.inl ⟨q, by rw [Array.size_set!]; exact h1', ?_⟩
        rw [getElem!_set!_ite]
        split
        · next e' => rw [← e'.1] at h2; omega
        · exact h2
      · rcases hold q h1' h2 h3 with h4 | h4
        · refine Or.inl ⟨pos, by rw [Array.size_set!]; exact hspec.2, ?_⟩
          rw [Array.getElem!_set!_self _ _ _ hspec.2]; exact h4
        · exact Or.inr ⟨q, h4, h2, h3⟩
  · next hp =>
    rcases hin with hin | ⟨q, h1, h2, _⟩
    · exact hin
    · omega
termination_by old.size - p

/-- Port of `resize_gate_hash_table` (congruence.c). -/
def resize (c : Closure) : Closure :=
  let oldSize := c.table.size
  let newSize := if oldSize == 0 then 1 else 2 * oldSize
  have h0 : ((Array.replicate newSize 0).toList.countP (· != 0)) ≤ 0 ∧ c.table.size < (Array.replicate newSize 0).size := by
    refine ⟨by simp, ?_⟩
    show c.table.size < (Array.replicate (if c.table.size == 0 then 1 else 2 * c.table.size) 0).size
    rw [Array.size_replicate]
    by_cases e : c.table.size = 0
    · rw [e]; decide
    · have : (c.table.size == 0) = false := by simpa using e
      rw [this]; simp only [Bool.false_eq_true, ite_false]; omega
  let r := resizeLoop c.gates c.table 0 (Array.replicate newSize 0) 0 h0
  { c with
    table := r.1
    entries := c.entries - r.2
    htab := by
      intro id hid
      obtain ⟨q, hq, e⟩ := c.htab id hid
      exact resizeLoop_keeps c.gates c.table 0 _ 0 h0 (id + 2) (by omega) (Or.inr ⟨q, Nat.zero_le _, hq, e⟩) }

/-- The probing loop of `index_gate`: the first empty or `REMOVED` slot from `start`, if any. -/
def indexProbe (t : Array Nat) (start k : Nat) : Option Nat :=
  if k < t.size then
    let pos := (start + k) % t.size
    if t[pos]! ≤ REMOVED_SLOT then some pos else indexProbe t start (k + 1)
  else none
termination_by t.size - k

theorem indexProbe_spec (t : Array Nat) (start k pos : Nat) (h : indexProbe t start k = some pos) :
    pos < t.size ∧ t[pos]! ≤ REMOVED_SLOT := by
  rw [indexProbe] at h
  split at h
  · next hk =>
    dsimp only at h
    split at h
    · next hp => cases h; exact ⟨Nat.mod_lt _ (by omega), hp⟩
    · exact indexProbe_spec t start (k + 1) pos h
  · cases h
termination_by t.size - k

/-- Port of `index_gate` (congruence.c).

  DEVIATION: when the table has reached `MAX_HASH_TABLE_SIZE` (2^32 slots) and every slot holds
  a gate, C searches for a free slot forever. Here the gate is not indexed and `outOfResources`
  is set; the solver then stops with `unknown` after the closure. With fewer slots there is always
  a free one (the table is resized when half full). -/
def indexGate (c : Closure) (s : Solver) (id : Nat) : Closure × Solver :=
  let c := if c.isFull then c.resize else c
  let g := c.gates[id]!
  let start := reduceHash g.hash c.table.size
  -- INC (congruent_indexed) and the collisions are STATISTICs
  match hp : indexProbe c.table start 0 with
  | some pos =>
    ({ c with
        table := c.table.set! pos (id + 2)
        entries := c.entries + 1
        gates := c.gates.set! id { g with indexed := true }
        htab := by
          have hs := indexProbe_spec _ _ _ _ hp
          unfold REMOVED_SLOT at hs
          intro j hj
          rw [getElem!_set!_ite] at hj
          split at hj
          · next e =>
            rw [← e.1]
            exact ⟨pos, by rw [Array.size_set!]; exact hs.1, Array.getElem!_set!_self _ _ _ hs.1⟩
          · obtain ⟨q, hq, eq⟩ := c.htab j hj
            refine ⟨q, by rw [Array.size_set!]; exact hq, ?_⟩
            rw [Array.getElem!_set!_ne _ _ _ _ (fun e => by rw [← e] at eq; omega)]
            exact eq }, s)
  | none => (c, { s with outOfResources := true })

/-- A slot holding gate `id` is found by probing from any start. -/
theorem gate_slot {t : Array Nat} {id : Nat} (start : Nat) (hs : t.size ≠ 0 → start < t.size)
    (h : ∃ p, p < t.size ∧ t[p]! = id + 2) :
    ∃ j, 0 ≤ j ∧ j < t.size ∧ (t[(start + j) % t.size]! == id + 2) = true := by
  obtain ⟨q, hq, e⟩ := h
  obtain ⟨j, hj, ej⟩ := exists_offset (hs (by omega)) hq
  exact ⟨j, Nat.zero_le _, hj, by rw [ej, e]; simp⟩

/-- Removing the slot `pos` of gate `id` and clearing its `indexed` bit keeps every other indexed
  gate in the table. -/
theorem htab_remove (c : Closure) (pos id : Nat) (h : c.table[pos]! = id + 2) :
    ∀ j : Nat, ((c.gates.set! id { c.gates[id]! with indexed := false })[j]!).indexed = true →
      ∃ p, p < (c.table.set! pos REMOVED_SLOT).size ∧ (c.table.set! pos REMOVED_SLOT)[p]! = j + 2 := by
  intro j hj
  rw [getElem!_set!_ite] at hj
  split at hj
  · cases hj
  · next e =>
    obtain ⟨q, hq, eq⟩ := c.htab j hj
    refine ⟨q, by rw [Array.size_set!]; exact hq, ?_⟩
    by_cases hqp : pos = q
    · subst hqp
      have hji : j = id := by omega
      subst hji
      have hge : c.gates.size ≤ j := by omega
      rw [getElem!_neg c.gates j (by omega)] at hj
      cases hj
    · rw [Array.getElem!_set!_ne _ _ _ _ hqp]; exact eq

/-- Port of `remove_gate` (congruence.c). -/
def removeGate (c : Closure) (id : Nat) : Closure :=
  let g := c.gates[id]!
  if hi : g.indexed = true then
    let start := reduceHash g.hash c.table.size
    have hx := gate_slot start (fun h => reduceHash_lt _ (Nat.pos_of_ne_zero h)) (c.htab id hi)
    let pos := probeSlot c.table (· == id + 2) start 0 hx
    -- INC (congruent_lookups), INC (congruent_lookups_removed) and the collisions are STATISTICs
    { c with
      table := c.table.set! pos REMOVED_SLOT
      gates := c.gates.set! id { g with indexed := false }
      htab := htab_remove c pos id (by simpa using (probeSlot_spec c.table (· == id + 2) start 0 hx).1) }
  else c

/-- `match_lits` (congruence.c). -/
@[inline] def matchLits (g : Gate) (tag : Nat) (hash : UInt32) (lits : Array Lit) : Bool :=
  g.tag == tag && g.hash == hash && g.rhs == lits

/-- The lazy removal of a garbage gate in `find_gate`. -/
def lazyRemove (c : Closure) (pos id : Nat) (h : c.table[pos]! = id + 2) : Closure :=
  { c with
    table := c.table.set! pos REMOVED_SLOT
    gates := c.gates.set! id { c.gates[id]! with indexed := false }
    htab := htab_remove c pos id h }

theorem lazyRemove_size (c : Closure) (pos id : Nat) (h : c.table[pos]! = id + 2) :
    (c.lazyRemove pos id h).table.size = c.table.size := by
  simp [lazyRemove]

/-- The search loop of `find_gate` (congruence.c) from the `k`-th slot after `start`. -/
def findLoop (tag : Nat) (hash : UInt32) (lits : Array Lit) (except : Option Nat) (start : Nat)
    (c : Closure) (k : Nat) : Option Nat × Closure :=
  if hk : k < c.table.size then
    let pos := (start + k) % c.table.size
    let e := c.table[pos]!
    if he0 : e = 0 then (none, c)
    else if he1 : e = REMOVED_SLOT then
      if k + 1 < c.table.size then findLoop tag hash lits except start c (k + 1) else (none, c)
    else
      let id := e - 2
      let g := c.gates[id]!
      if g.garbage then
        let c' := c.lazyRemove pos id (by unfold REMOVED_SLOT at he1; omega)
        if k + 1 < c'.table.size then findLoop tag hash lits except start c' (k + 1) else (none, c')
      else if except != some id && matchLits g tag hash lits then (some id, c)
      else if k + 1 < c.table.size then findLoop tag hash lits except start c (k + 1) else (none, c)
  else (none, c)
termination_by c.table.size - k
decreasing_by
  all_goals first
    | omega
    | (simp only [lazyRemove_size] at *; omega)

/-- Port of `find_gate` (congruence.c). -/
def findGate (c : Closure) (s : Solver) (tag : Nat) (hash : UInt32) (lits : Array Lit)
    (except : Option Nat) : Option Nat × Closure × Solver :=
  if c.entries == 0 then (none, c, s)
  else
    let start := reduceHash hash c.table.size
    match findLoop tag hash lits except start c 0 with
    | (some g, c) => (some g, c, INC! s congruent_matched)
    | (none, c) => (none, c, s)

/-! ### `hash_lits` -/

/-- The loop of `hash_lits` (congruence.c) from literal `i` with nonce `n`. -/
def hashLoop (nonces : Array UInt64) (lits : Array Lit) (i n : Nat) (hash : UInt64) : UInt64 :=
  if i < lits.size then
    let hash := hash + lits[i]!.toUInt64
    let hash := hash * nonces[n]!
    let n := n + 1
    let hash := (hash <<< 4) ||| (hash >>> 60)
    let n := if n == SIZE_NONCES then 0 else n
    hashLoop nonces lits (i + 1) n hash
  else hash
termination_by lits.size - i

/-- Port of `hash_lits` (congruence.c). -/
def hashLits (c : Closure) (tag : Nat) (lits : Array Lit) : UInt32 :=
  let hash := hashLoop c.nonces lits 0 tag 0
  (hash ^^^ (hash >>> 32)).toUInt32

/-! ### Units, binary clauses and merging -/

end Closure

namespace Solver

/-- The certificate of the propagation in `learn_congruence_unit` (erased): the propagation after
  assigning an unassigned unit. -/
abbrev LearnPre (s : Solver) (unit : Lit) : Prop :=
  ¬ vTrue (s.value unit) = true → ¬ vFalse (s.value unit) = true → PropPre none (s.learnedUnit unit)

/-- Port of `learn_congruence_unit` (congruence.c). -/
def learnCongruenceUnit (s : Solver) (unit : Lit) (h : LearnPre s unit) : Bool × Solver :=
  let v := s.value unit
  if h1 : vTrue v then (true, s)
  else if h2 : vFalse v then (false, { s with inconsistent := true })
  else
    -- INC (congruent_units) is a STATISTIC
    let (s, conflict) := (s.learnedUnit unit).probingPropagate none false (h h1 h2)
    if conflict.isNone then (true, s) else (false, s)

end Solver

namespace Closure

/-- The unit of `add_binary_clause` (congruence.c), `INVALID_LIT` if there is none. -/
@[inline] def abcUnit (s : Solver) (a b : Lit) : Lit :=
  let av := s.value a
  let bv := s.value b
  if a == b then a
  else if vFalse av && bv == 0 then b
  else if av == 0 && vFalse bv then a
  else INVALID_LIT

/-- The certificate of `add_binary_clause` (erased): the one of the learned unit. -/
abbrev AbcPre (s : Solver) (a b : Lit) : Prop :=
  ¬ s.inconsistent = true → ¬ (a == NOT b) = true → ¬ vTrue (s.value a) = true →
    ¬ vTrue (s.value b) = true → (abcUnit s a b != INVALID_LIT) = true → s.LearnPre (abcUnit s a b)

/-- Port of `add_binary_clause` (congruence.c). -/
def addBinaryClause (c : Closure) (s : Solver) (a b : Lit) (h : AbcPre s a b) : Closure × Solver :=
  if h1 : s.inconsistent then (c, s)
  else if h2 : a == NOT b then (c, s)
  else
    let av := s.value a
    if h3 : vTrue av then (c, s)
    else
      let bv := s.value b
      if h4 : vTrue bv then (c, s)
      else
        let unit := abcUnit s a b
        if h5 : unit != INVALID_LIT then (c, (s.learnCongruenceUnit unit (h h1 h2 h3 h4 h5)).2)
        else if s.watching then (c, s.newBinaryClause a b)
        else
          let s := s.newUnwatchedBinaryClause a b
          ({ c with binaries := c.binaries.push (if a < b then (a, b) else (b, a)) }, s)

/-- Port of `schedule_literal` (congruence.c). -/
def scheduleLiteral (c : Closure) (lit : Lit) : Closure :=
  let idx := (IDX lit).toNat
  if c.scheduled[idx]! then c
  else { c with scheduled := c.scheduled.set! idx true, schedule := c.schedule.push lit }

/-- Port of `dequeue_next_scheduled_literal` (congruence.c). -/
def dequeue (c : Closure) : Lit × Closure :=
  let res := c.schedule[c.head]!
  (res, { c with head := c.head + 1, scheduled := c.scheduled.set! (IDX res).toNat false })

/-- The certificate of `merge_literals` (erased): the ones of the learned units and of the two
  binary clauses of the merge. -/
def MergePre (c : Closure) (s : Solver) (lit other : Lit) : Prop :=
  let reprLit := c.findRepr lit
  let reprOther := c.findRepr other
  let lv := s.value lit
  let ov := s.value other
  ¬ reprLit = reprOther →
  ((lv != 0) = true → ¬ (lv == ov) = true → ¬ (lv == ov.neg) = true →
      s.LearnPre (if vFalse lv then NOT other else other)) ∧
  (¬ (lv != 0) = true → (ov != 0) = true → s.LearnPre (if vFalse ov then NOT lit else lit)) ∧
  (¬ (lv != 0) = true → ¬ (ov != 0) = true → ¬ reprLit = NOT reprOther →
    let smaller := if reprLit < reprOther then reprLit else reprOther
    let larger := if reprLit < reprOther then reprOther else reprLit
    AbcPre s (NOT larger) smaller ∧
      ∀ (c1 : Closure) (h1 : AbcPre s (NOT larger) smaller),
        AbcPre (c1.addBinaryClause s (NOT larger) smaller h1).2 larger (NOT smaller))

/-- Port of `merge_literals` (congruence.c): whether the classes of `lit` and `other` were merged. -/
def mergeLiterals (c : Closure) (s : Solver) (lit other : Lit) (h : MergePre c s lit other) :
    Bool × Closure × Solver :=
  let reprLit := c.findRepr lit
  let reprOther := c.findRepr other
  if hr : reprLit = reprOther then (false, c, s)
  else
    let lv := s.value lit
    let ov := s.value other
    if h1 : lv != 0 then
      if h2 : lv == ov then (false, c, s)
      else if h3 : lv == ov.neg then (false, c, { s with inconsistent := true })
      else
        let unit := if vFalse lv then NOT other else other
        (false, c, (s.learnCongruenceUnit unit ((h hr).1 h1 h2 h3)).2)
    else if h4 : ov != 0 then
      let unit := if vFalse ov then NOT lit else lit
      (false, c, (s.learnCongruenceUnit unit ((h hr).2.1 h1 h4)).2)
    else
      let smaller := if reprLit < reprOther then reprLit else reprOther
      let larger := if reprLit < reprOther then reprOther else reprLit
      if hn : reprLit = NOT reprOther then
        (false, c, { s.learnedUnit smaller with inconsistent := true })
      else
        let notSmaller := NOT smaller
        let notLarger := NOT larger
        have ho := merge_order reprLit reprOther hr hn
        let c := c.setRepr larger.toNat smaller ho.1
        let c := c.setRepr notLarger.toNat notSmaller ho.2
        have hb := (h hr).2.2 h1 h4 hn
        let r1 := c.addBinaryClause s notLarger smaller hb.1
        let r2 := r1.1.addBinaryClause r1.2 larger notSmaller (hb.2 c hb.1)
        let c := r2.1.scheduleLiteral larger
        (true, c, INC! r2.2 congruent)

/-! ### Gate creation and lookup -/

/-- Port of `new_gate` (congruence.c): the id of the new gate. -/
def newGate (c : Closure) (s : Solver) (tag : Nat) (hash : UInt32) (lhs : Lit) (rhs : Array Lit) :
    Nat × Closure × Solver :=
  let id := c.gates.size
  let g : Gate := { lhs, hash, tag, garbage := false, indexed := false, rhs }
  let c : Closure := { c with
    gates := c.gates.push g
    htab := by
      intro j hj
      rw [getElem!_push_ite] at hj
      split at hj
      · exact c.htab j hj
      · split at hj
        · cases hj
        · rw [show (default : Gate).indexed = false from rfl] at hj; cases hj }
  let c := rhs.foldl (fun c lit => c.connectOccurrence lit id) c
  let (c, s) := c.indexGate s id
  -- ADD (congruent_arity, arity) is a STATISTIC
  (id, c, INC! s congruent_gates)

/-- `LESS_LIT` sort of `sort_lits` (congruence.c). -/
theorem lit_lt_asymm : Sorting.Asymm (fun a b : Lit => a < b) := by
  intro a b h
  simp only [decide_eq_true_eq] at h
  simp only [decide_eq_false_iff_not]
  exact UInt32.lt_asymm h

@[inline] def sortLits (lits : Array Lit) : Array Lit := Sorting.sortArray (fun a b => a < b) lit_lt_asymm lits

/-- Port of `find_and_lits` (congruence.c): the sorted literals, their hash and the matching gate. -/
def findAndLits (c : Closure) (s : Solver) (lits : Array Lit) (except : Option Nat) :
    Array Lit × UInt32 × Option Nat × Closure × Solver :=
  let lits := sortLits lits
  let hash := c.hashLits AND_GATE lits
  let (g, c, s) := c.findGate s AND_GATE hash lits except
  let s := if g.isSome then INC! s congruent_matched_ands else s
  (lits, hash, g, c, s)

/-- Port of `find_xor_lits` (congruence.c). -/
def findXorLits (c : Closure) (s : Solver) (lits : Array Lit) (except : Option Nat) :
    Array Lit × UInt32 × Option Nat × Closure × Solver :=
  let lits := sortLits lits
  let hash := c.hashLits XOR_GATE lits
  let (g, c, s) := c.findGate s XOR_GATE hash lits except
  let s := if g.isSome then INC! s congruent_matched_xors else s
  (lits, hash, g, c, s)

/-- Port of `normalize_ite_lits` (congruence.c): the normalized literals and whether the left-hand
  side has to be negated. -/
def normalizeIteLits (lits : Array Lit) : Array Lit × Bool :=
  let lits := if NEGATED lits[0]! then #[NOT lits[0]!, lits[2]!, lits[1]!] else lits
  if !NEGATED lits[1]! then (lits, false)
  else (#[lits[0]!, NOT lits[1]!, NOT lits[2]!], true)

/-- Port of `find_ite_lits` (congruence.c): the normalized literals, whether the left-hand side
  is negated, the hash and the matching gate. -/
def findIteLits (c : Closure) (s : Solver) (lits : Array Lit) (except : Option Nat) :
    Array Lit × Bool × UInt32 × Option Nat × Closure × Solver :=
  let (lits, negateLhs) := normalizeIteLits lits
  let hash := c.hashLits ITE_GATE lits
  let (g, c, s) := c.findGate s ITE_GATE hash lits except
  let s := if g.isSome then INC! s congruent_matched_ites else s
  (lits, negateLhs, hash, g, c, s)

/-- The right-hand side of `new_and_gate` (congruence.c) for the literals `c.lits`. -/
@[inline] def newAndRhs (c : Closure) (lhs : Lit) : Array Lit :=
  c.lits.foldl (fun acc lit => if lhs != lit then acc.push (NOT lit) else acc) #[]

/-- The certificate of `new_and_gate` (erased): the one of merging with the matching gate. -/
def NewAndPre (c : Closure) (s : Solver) (lhs : Lit) : Prop :=
  let r := c.findAndLits s (newAndRhs c lhs) none
  ∀ g, r.2.2.1 = some g → MergePre r.2.2.2.1 r.2.2.2.2 r.2.2.2.1.gates[g]!.lhs lhs

/-- Port of `new_and_gate` (congruence.c) for the literals `c.lits`: the new gate, if any. -/
def newAndGate (c : Closure) (s : Solver) (lhs : Lit) (h : NewAndPre c s lhs) :
    Option Nat × Closure × Solver :=
  let r := c.findAndLits s (newAndRhs c lhs) none
  match hg : r.2.2.1 with
  | some g =>
    let m := r.2.2.2.1.mergeLiterals r.2.2.2.2 r.2.2.2.1.gates[g]!.lhs lhs (h g hg)
    -- INC (congruent_ands) is a STATISTIC
    (none, m.2.1, m.2.2)
  | none =>
    let (g, c, s) := r.2.2.2.1.newGate r.2.2.2.2 AND_GATE r.2.1 lhs r.1
    -- ADD (congruent_arity_ands, arity) is a STATISTIC
    (some g, c, INC! s congruent_gates_ands)

/-- The right-hand side of `new_xor_gate` (congruence.c) for the literals `c.lits`. -/
@[inline] def newXorRhs (c : Closure) (lhs : Lit) : Array Lit :=
  let notLhs := NOT lhs
  c.lits.foldl (fun acc lit => if lit != lhs && lit != notLhs then acc.push lit else acc) #[]

/-- The certificate of `new_xor_gate` (erased). -/
def NewXorPre (c : Closure) (s : Solver) (lhs : Lit) : Prop :=
  let r := c.findXorLits s (newXorRhs c lhs) none
  ∀ g, r.2.2.1 = some g → MergePre r.2.2.2.1 r.2.2.2.2 r.2.2.2.1.gates[g]!.lhs lhs

/-- Port of `new_xor_gate` (congruence.c) for the literals `c.lits`. -/
def newXorGate (c : Closure) (s : Solver) (lhs : Lit) (h : NewXorPre c s lhs) :
    Option Nat × Closure × Solver :=
  let r := c.findXorLits s (newXorRhs c lhs) none
  match hg : r.2.2.1 with
  | some g =>
    let m := r.2.2.2.1.mergeLiterals r.2.2.2.2 r.2.2.2.1.gates[g]!.lhs lhs (h g hg)
    (none, m.2.1, m.2.2)
  | none =>
    let (g, c, s) := r.2.2.2.1.newGate r.2.2.2.2 XOR_GATE r.2.1 lhs r.1
    (some g, c, INC! s congruent_gates_xors)

/-- The certificate of `new_ite_gate` (erased). -/
def NewItePre (c : Closure) (s : Solver) (lhs cond thenLit elseLit : Lit) : Prop :=
  ¬ (elseLit == NOT thenLit) = true →
  ((elseLit == thenLit) = true → MergePre c s lhs thenLit) ∧
  (¬ (elseLit == thenLit) = true →
    let r := c.findIteLits s #[cond, thenLit, elseLit] none
    ∀ g, r.2.2.2.1 = some g →
      MergePre r.2.2.2.2.1 r.2.2.2.2.2 r.2.2.2.2.1.gates[g]!.lhs (if r.2.1 then NOT lhs else lhs))

/-- Port of `new_ite_gate` (congruence.c). -/
def newIteGate (c : Closure) (s : Solver) (lhs cond thenLit elseLit : Lit)
    (h : NewItePre c s lhs cond thenLit elseLit) : Option Nat × Closure × Solver :=
  if h1 : elseLit == NOT thenLit then (none, c, s)
  else if h2 : elseLit == thenLit then
    let m := c.mergeLiterals s lhs thenLit ((h h1).1 h2)
    -- INC (congruent_trivial_ite) is a STATISTIC
    (none, m.2.1, m.2.2)
  else
    let r := c.findIteLits s #[cond, thenLit, elseLit] none
    let lhs := if r.2.1 then NOT lhs else lhs
    match hg : r.2.2.2.1 with
    | some g =>
      let m := r.2.2.2.2.1.mergeLiterals r.2.2.2.2.2 r.2.2.2.2.1.gates[g]!.lhs lhs ((h h1).2 h2 g hg)
      (none, m.2.1, m.2.2)
    | none =>
      let (g, c, s) := r.2.2.2.2.1.newGate r.2.2.2.2.2 ITE_GATE r.2.2.1 lhs r.1
      (some g, c, INC! s congruent_gates_ites)

/-! ### Simplifying and rewriting gates -/

/-- `gate_contains` (congruence.c). -/
@[inline] def gateContains (g : Gate) (lit : Lit) : Bool := g.rhs.contains lit

/-- Store the fields `lhs`, `tag` and `rhs` of gate `id`. -/
@[inline] def setGateLits (c : Closure) (id : Nat) (lhs : Lit) (tag : Nat) (rhs : Array Lit) : Closure :=
  c.putGate id { c.gates[id]! with lhs, tag, rhs } rfl

/-- `g->hash = hash`. -/
@[inline] def setGateHash (c : Closure) (id : Nat) (hash : UInt32) : Closure :=
  c.putGate id { c.gates[id]! with hash } rfl

/-- `g->hash = hash; index_gate (closure, g)` after `remove_gate (closure, g)`. -/
def reindexGate (c : Closure) (s : Solver) (id : Nat) (hash : UInt32) : Closure × Solver :=
  let c := c.removeGate id
  let c := c.putGate id { c.gates[id]! with hash } rfl
  c.indexGate s id

/-- `if (garbage && !solver->inconsistent) mark_gate_as_garbage (closure, g)`. -/
@[inline] def finishGate (c : Closure) (s : Solver) (id : Nat) (garbage : Bool) : Closure :=
  if garbage && !s.inconsistent then c.markGateGarbage id else c

/-- `g->rhs = rhs` for the sorted literals of `find_and_lits` and `find_xor_lits`. -/
@[inline] def setGateRhs (c : Closure) (id : Nat) (rhs : Array Lit) : Closure :=
  c.putGate id { c.gates[id]! with rhs } rfl

/-- Port of `skip_and_gate` (congruence.c). -/
def skipAndGate (c : Closure) (s : Solver) (id : Nat) : Bool × Closure :=
  let g := c.gates[id]!
  if g.garbage then (true, c)
  else if vTrue (s.value g.lhs) then (true, c.markGateGarbage id)
  else (false, c)

/-- The certificate of the gate update after a match: merging the left-hand sides. -/
def MatchPre (r : Array Lit × UInt32 × Option Nat × Closure × Solver) (id : Nat) : Prop :=
  let c1 := r.2.2.2.1.setGateRhs id r.1
  ∀ h, r.2.2.1 = some h → MergePre c1 r.2.2.2.2 c1.gates[id]!.lhs c1.gates[h]!.lhs

/-- The certificate of the updates of a gate with one literal on the right-hand side
  (`update_and_gate`, `update_xor_gate`): the ones of the learned units and of the merge. -/
def UnaryPre (c : Closure) (s : Solver) (id : Nat) : Prop :=
  let g := c.gates[id]!
  (vTrue (s.value g.lhs) = true → s.LearnPre g.rhs[0]!) ∧
  (¬ vTrue (s.value g.lhs) = true → vFalse (s.value g.lhs) = true → s.LearnPre (NOT g.rhs[0]!)) ∧
  (¬ vTrue (s.value g.lhs) = true → ¬ vFalse (s.value g.lhs) = true → MergePre c s g.lhs g.rhs[0]!)

/-- The update of a gate with one literal on the right-hand side (`update_and_gate`,
  `update_xor_gate`). -/
def updateUnary (c : Closure) (s : Solver) (id : Nat) (h : UnaryPre c s id) : Closure × Solver :=
  let g := c.gates[id]!
  let v := s.value g.lhs
  if h1 : vTrue v then
    let s := (s.learnCongruenceUnit g.rhs[0]! (h.1 h1)).2
    (c.finishGate s id true, s)
  else if h2 : vFalse v then
    let s := (s.learnCongruenceUnit (NOT g.rhs[0]!) (h.2.1 h1 h2)).2
    (c.finishGate s id true, s)
  else
    let m := c.mergeLiterals s g.lhs g.rhs[0]! (h.2.2 h1 h2)
    (m.2.1.finishGate m.2.2 id true, m.2.2)

/-- The certificate of `update_and_gate` (erased). -/
def UpdateAndPre (c : Closure) (s : Solver) (id : Nat) (falsifies clashing : Lit) : Prop :=
  let g := c.gates[id]!
  ((falsifies != INVALID_LIT || clashing != INVALID_LIT) = true → s.LearnPre (NOT g.lhs)) ∧
  (¬ (falsifies != INVALID_LIT || clashing != INVALID_LIT) = true → (g.rhs.size == 1) = true →
    UnaryPre c s id) ∧
  (¬ (falsifies != INVALID_LIT || clashing != INVALID_LIT) = true → ¬ (g.rhs.size == 1) = true →
    MatchPre (c.findAndLits s g.rhs (some id)) id)

/-- Port of `update_and_gate` (congruence.c). -/
def updateAndGate (c : Closure) (s : Solver) (id : Nat) (falsifies clashing : Lit)
    (h : UpdateAndPre c s id falsifies clashing) : Closure × Solver :=
  let g := c.gates[id]!
  if h1 : falsifies != INVALID_LIT || clashing != INVALID_LIT then
    let s := (s.learnCongruenceUnit (NOT g.lhs) (h.1 h1)).2
    (c.finishGate s id true, s)
  else if h2 : g.rhs.size == 1 then c.updateUnary s id (h.2.1 h1 h2)
  else
    let r := c.findAndLits s g.rhs (some id)
    let c1 := r.2.2.2.1.setGateRhs id r.1
    match hh : r.2.2.1 with
    | some hid =>
      let m := c1.mergeLiterals r.2.2.2.2 c1.gates[id]!.lhs c1.gates[hid]!.lhs (h.2.2 h1 h2 hid hh)
      (m.2.1.finishGate m.2.2 id true, m.2.2)
    | none => c1.reindexGate r.2.2.2.2 id r.2.1

/-- The shrunken right-hand side of `shrink_and_gate` (congruence.c). -/
@[inline] def shrinkAndRhs (kept : Array Lit) (falsifies clashing : Lit) : Array Lit :=
  if falsifies != INVALID_LIT then #[falsifies]
  else if clashing != INVALID_LIT then #[clashing, NOT clashing]
  else kept

/-- The literal loop of `simplify_and_gate` (congruence.c): the kept literals and the last false
  literal. -/
def simplifyAndLoop (s : Solver) (rhs : Array Lit) (i : Nat) (kept : Array Lit) (falsifies : Lit) :
    Array Lit × Lit :=
  if i < rhs.size then
    let lit := rhs[i]!
    let v := s.value lit
    if vTrue v then simplifyAndLoop s rhs (i + 1) kept falsifies
    else if vFalse v then simplifyAndLoop s rhs (i + 1) kept lit
    else simplifyAndLoop s rhs (i + 1) (kept.push lit) falsifies
  else (kept, falsifies)
termination_by rhs.size - i

/-- The certificate of `simplify_and_gate` (erased). -/
def SimplifyAndPre (c : Closure) (s : Solver) (id : Nat) : Prop :=
  let sk := c.skipAndGate s id
  ¬ sk.1 = true →
    let g := sk.2.gates[id]!
    let kf := simplifyAndLoop s g.rhs 0 #[] INVALID_LIT
    UpdateAndPre (sk.2.setGateLits id g.lhs g.tag (shrinkAndRhs kf.1 kf.2 INVALID_LIT)) s id kf.2
      INVALID_LIT

/-- Port of `simplify_and_gate` (congruence.c). -/
def simplifyAndGate (c : Closure) (s : Solver) (id : Nat) (h : SimplifyAndPre c s id) :
    Closure × Solver :=
  let sk := c.skipAndGate s id
  if hs : sk.1 then (sk.2, s)
  else
    let g := sk.2.gates[id]!
    let kf := simplifyAndLoop s g.rhs 0 #[] INVALID_LIT
    let c := sk.2.setGateLits id g.lhs g.tag (shrinkAndRhs kf.1 kf.2 INVALID_LIT)
    -- INC (congruent_simplified), INC (congruent_simplified_ands) are STATISTICs
    c.updateAndGate s id kf.2 INVALID_LIT (h hs)

/-- The literal loop of `rewrite_and_gate` (congruence.c): the kept literals, `falsifies`,
  `clashing`, `dst_count` and `not_dst_count`. -/
def rewriteAndLoop (s : Solver) (rhs : Array Lit) (dst src notLhs : Lit) (i : Nat) (kept : Array Lit)
    (dstCount notDstCount : Nat) : Array Lit × Lit × Lit :=
  if i < rhs.size then
    let lit := rhs[i]!
    let lit := if lit == src then dst else lit
    let notDst := NOT dst
    if lit == notLhs then (kept, INVALID_LIT, lit)
    else
      let v := s.value lit
      if vTrue v then rewriteAndLoop s rhs dst src notLhs (i + 1) kept dstCount notDstCount
      else if vFalse v then (kept, lit, INVALID_LIT)
      else if lit == dst then
        if notDstCount != 0 then (kept, INVALID_LIT, notDst)
        else if dstCount != 0 then rewriteAndLoop s rhs dst src notLhs (i + 1) kept (dstCount + 1) notDstCount
        else rewriteAndLoop s rhs dst src notLhs (i + 1) (kept.push lit) (dstCount + 1) notDstCount
      else if lit == notDst then
        if dstCount != 0 then (kept, INVALID_LIT, dst)
        else rewriteAndLoop s rhs dst src notLhs (i + 1) (kept.push lit) dstCount (notDstCount + 1)
      else rewriteAndLoop s rhs dst src notLhs (i + 1) (kept.push lit) dstCount notDstCount
  else (kept, INVALID_LIT, INVALID_LIT)
termination_by rhs.size - i

/-- The certificate of `rewrite_and_gate` (erased). -/
def RewriteAndPre (c : Closure) (s : Solver) (id : Nat) (dst src : Lit) : Prop :=
  let sk := c.skipAndGate s id
  ¬ sk.1 = true → ¬ (!gateContains sk.2.gates[id]! src) = true →
    let g := sk.2.gates[id]!
    let r := rewriteAndLoop s g.rhs dst src (NOT g.lhs) 0 #[] 0 0
    UpdateAndPre (sk.2.setGateLits id g.lhs g.tag (shrinkAndRhs r.1 r.2.1 r.2.2)) s id r.2.1 r.2.2

/-- Port of `rewrite_and_gate` (congruence.c). -/
def rewriteAndGate (c : Closure) (s : Solver) (id : Nat) (dst src : Lit) (h : RewriteAndPre c s id dst src) :
    Closure × Solver :=
  let sk := c.skipAndGate s id
  if hs : sk.1 then (sk.2, s)
  else
    let g := sk.2.gates[id]!
    if hc : !gateContains g src then (sk.2, s)
    else
      let r := rewriteAndLoop s g.rhs dst src (NOT g.lhs) 0 #[] 0 0
      let c := sk.2.setGateLits id g.lhs g.tag (shrinkAndRhs r.1 r.2.1 r.2.2)
      -- INC (congruent_rewritten), INC (congruent_rewritten_ands) are STATISTICs
      c.updateAndGate s id r.2.1 r.2.2 (h hs hc)

/-- The certificate of `update_xor_gate` (erased). -/
def UpdateXorPre (c : Closure) (s : Solver) (id : Nat) : Prop :=
  let g := c.gates[id]!
  ((g.rhs.size == 0) = true → s.LearnPre (NOT g.lhs)) ∧
  (¬ (g.rhs.size == 0) = true → (g.rhs.size == 1) = true → UnaryPre c s id) ∧
  (¬ (g.rhs.size == 0) = true → ¬ (g.rhs.size == 1) = true → MatchPre (c.findXorLits s g.rhs (some id)) id)

/-- Port of `update_xor_gate` (congruence.c). -/
def updateXorGate (c : Closure) (s : Solver) (id : Nat) (h : UpdateXorPre c s id) : Closure × Solver :=
  let g := c.gates[id]!
  if h1 : g.rhs.size == 0 then
    let s := (s.learnCongruenceUnit (NOT g.lhs) (h.1 h1)).2
    (c.finishGate s id true, s)
  else if h2 : g.rhs.size == 1 then c.updateUnary s id (h.2.1 h1 h2)
  else
    let r := c.findXorLits s g.rhs (some id)
    let c1 := r.2.2.2.1.setGateRhs id r.1
    match hh : r.2.2.1 with
    | some hid =>
      let m := c1.mergeLiterals r.2.2.2.2 c1.gates[id]!.lhs c1.gates[hid]!.lhs (h.2.2 h1 h2 hid hh)
      (m.2.1.finishGate m.2.2 id true, m.2.2)
    | none => c1.reindexGate r.2.2.2.2 id r.2.1

/-- The literal loop of `simplify_xor_gate` (congruence.c): the kept literals and the parity of
  the true literals. -/
def simplifyXorLoop (s : Solver) (rhs : Array Lit) (i : Nat) (kept : Array Lit) (negate : Bool) :
    Array Lit × Bool :=
  if i < rhs.size then
    let lit := rhs[i]!
    let v := s.value lit
    let negate := if vTrue v then !negate else negate
    simplifyXorLoop s rhs (i + 1) (if v == 0 then kept.push lit else kept) negate
  else (kept, negate)
termination_by rhs.size - i

/-- The certificate of `simplify_xor_gate` (erased). -/
def SimplifyXorPre (c : Closure) (s : Solver) (id : Nat) : Prop :=
  let g := c.gates[id]!
  ¬ g.garbage = true →
    let kn := simplifyXorLoop s g.rhs 0 #[] false
    UpdateXorPre (c.setGateLits id (if kn.2 then NOT g.lhs else g.lhs) g.tag kn.1) s id

/-- Port of `simplify_xor_gate` (congruence.c). -/
def simplifyXorGate (c : Closure) (s : Solver) (id : Nat) (h : SimplifyXorPre c s id) : Closure × Solver :=
  let g := c.gates[id]!
  if hg : g.garbage then (c, s)
  else
    let kn := simplifyXorLoop s g.rhs 0 #[] false
    let lhs := if kn.2 then NOT g.lhs else g.lhs
    let c := c.setGateLits id lhs g.tag kn.1
    c.updateXorGate s id (h hg)

/-- The literal loop of `rewrite_xor_gate` (congruence.c): the kept literals, the parity and
  `dst_count`. -/
def rewriteXorLoop (s : Solver) (rhs : Array Lit) (dst src : Lit) (i : Nat) (kept : Array Lit)
    (negate : Bool) (dstCount : Nat) : Array Lit × Bool × Nat :=
  if i < rhs.size then
    let lit := rhs[i]!
    let lit := if lit == src then dst else lit
    let v := s.value lit
    let negate := if vTrue v then !negate else negate
    if v != 0 then rewriteXorLoop s rhs dst src (i + 1) kept negate dstCount
    else
      let dstCount := if lit == dst then dstCount + 1 else dstCount
      rewriteXorLoop s rhs dst src (i + 1) (kept.push lit) negate dstCount
  else (kept, negate, dstCount)
termination_by rhs.size - i

/-- The gate of `rewrite_xor_gate` (congruence.c) after the literal loop: the gate with the new
  left-hand side and the kept literals. -/
def rewriteXorSet (c : Closure) (s : Solver) (id : Nat) (dst src : Lit) : Closure × Nat :=
  let g := c.gates[id]!
  let r := rewriteXorLoop s g.rhs (STRIP dst) src 0 #[] (NEGATED dst) 0
  let lhs := if r.2.1 then NOT g.lhs else g.lhs
  let kept := if r.2.2 == 2 then r.1.filter (· != STRIP dst) else r.1
  (c.setGateLits id lhs g.tag kept, r.2.2)

/-- The certificate of `rewrite_xor_gate` (erased). -/
def RewriteXorPre (c : Closure) (s : Solver) (id : Nat) (dst src : Lit) : Prop :=
  let g := c.gates[id]!
  ¬ g.garbage = true → ¬ (dst == g.lhs || dst == NOT g.lhs) = true → ¬ (!gateContains g src) = true →
    UpdateXorPre (c.rewriteXorSet s id dst src).1 s id

/-- Port of `rewrite_xor_gate` (congruence.c). -/
def rewriteXorGate (c : Closure) (s : Solver) (id : Nat) (dst src : Lit) (h : RewriteXorPre c s id dst src) :
    Closure × Solver :=
  let g := c.gates[id]!
  if h1 : g.garbage then (c, s)
  else if h2 : dst == g.lhs || dst == NOT g.lhs then (c.markGateGarbage id, s)
  else if h3 : !gateContains g src then (c, s)
  else
    let originalDstNegated := NEGATED dst
    let x := c.rewriteXorSet s id dst src
    let u := x.1.updateXorGate s id (h h1 h2 h3)
    let c := if !u.1.gates[id]!.garbage && !u.2.inconsistent && originalDstNegated && x.2 == 1 then
        u.1.connectOccurrence (STRIP dst) id
      else u.1
    -- INC (congruent_rewritten), INC (congruent_rewritten_xors) are STATISTICs
    (c, u.2)

/-- The AND gate of `simplify_ite_gate` (congruence.c) when one of the branches is assigned:
  `lhs`, `rhs[0]`, `rhs[1]` after the case distinction, before sorting. -/
def iteToAnd (g : Gate) (thenValue elseValue : Value) : Lit × Lit × Lit :=
  let cond := g.rhs[0]!
  let thenLit := g.rhs[1]!
  let elseLit := g.rhs[2]!
  if vTrue thenValue then (NOT g.lhs, NOT cond, NOT elseLit)
  else if vFalse thenValue then (g.lhs, NOT cond, elseLit)
  else if vTrue elseValue then (NOT g.lhs, NOT thenLit, cond)
  else (g.lhs, cond, thenLit)

/-- The AND gate of `simplify_ite_gate` with its two literals sorted, stored in gate `id`. -/
def iteAndSet (c : Closure) (s : Solver) (id : Nat) : Closure × Lit × Lit :=
  let g := c.gates[id]!
  let t := iteToAnd g (s.value g.rhs[1]!) (s.value g.rhs[2]!)
  let r0 := if t.2.1 > t.2.2 then t.2.2 else t.2.1
  let r1 := if t.2.1 > t.2.2 then t.2.1 else t.2.2
  (c.setGateLits id t.1 AND_GATE #[r0, r1], r0, r1)

/-- The certificate of `simplify_ite_gate` (erased). -/
def SimplifyItePre (c : Closure) (s : Solver) (id : Nat) : Prop :=
  let g := c.gates[id]!
  let lhs := g.lhs
  let cond := g.rhs[0]!
  let thenLit := g.rhs[1]!
  let elseLit := g.rhs[2]!
  let cv := s.value cond
  let tv := s.value thenLit
  let ev := s.value elseLit
  ¬ g.garbage = true →
  (vTrue cv = true → MergePre c s lhs thenLit) ∧
  (¬ vTrue cv = true → vFalse cv = true → MergePre c s lhs elseLit) ∧
  (¬ vTrue cv = true → ¬ vFalse cv = true →
    ((vTrue tv && vTrue ev) = true → s.LearnPre lhs) ∧
    (¬ (vTrue tv && vTrue ev) = true → (vFalse tv && vFalse ev) = true → s.LearnPre (NOT lhs)) ∧
    (¬ (vTrue tv && vTrue ev) = true → ¬ (vFalse tv && vFalse ev) = true →
      (vTrue tv && vFalse ev) = true → MergePre c s lhs cond) ∧
    (¬ (vTrue tv && vTrue ev) = true → ¬ (vFalse tv && vFalse ev) = true →
      ¬ (vTrue tv && vFalse ev) = true → (vFalse tv && vTrue ev) = true → MergePre c s lhs (NOT cond)) ∧
    (¬ (vTrue tv && vTrue ev) = true → ¬ (vFalse tv && vFalse ev) = true →
      ¬ (vTrue tv && vFalse ev) = true → ¬ (vFalse tv && vTrue ev) = true →
      let a := c.iteAndSet s id
      MatchPre (a.1.findAndLits s #[a.2.1, a.2.2] (some id)) id))

/-- Port of `simplify_ite_gate` (congruence.c). -/
def simplifyIteGate (c : Closure) (s : Solver) (id : Nat) (h : SimplifyItePre c s id) : Closure × Solver :=
  let g := c.gates[id]!
  if hg : g.garbage then (c, s)
  else
    let lhs := g.lhs
    let cond := g.rhs[0]!
    let thenLit := g.rhs[1]!
    let elseLit := g.rhs[2]!
    let condValue := s.value cond
    if h1 : vTrue condValue then
      let m := c.mergeLiterals s lhs thenLit ((h hg).1 h1)
      (m.2.1.finishGate m.2.2 id true, m.2.2)
    else if h2 : vFalse condValue then
      let m := c.mergeLiterals s lhs elseLit ((h hg).2.1 h1 h2)
      (m.2.1.finishGate m.2.2 id true, m.2.2)
    else
      have h' := (h hg).2.2 h1 h2
      let thenValue := s.value thenLit
      let elseValue := s.value elseLit
      let notLhs := NOT lhs
      if h3 : vTrue thenValue && vTrue elseValue then
        let s := (s.learnCongruenceUnit lhs (h'.1 h3)).2
        (c.finishGate s id true, s)
      else if h4 : vFalse thenValue && vFalse elseValue then
        let s := (s.learnCongruenceUnit notLhs (h'.2.1 h3 h4)).2
        (c.finishGate s id true, s)
      else if h5 : vTrue thenValue && vFalse elseValue then
        let m := c.mergeLiterals s lhs cond (h'.2.2.1 h3 h4 h5)
        (m.2.1.finishGate m.2.2 id true, m.2.2)
      else if h6 : vFalse thenValue && vTrue elseValue then
        let m := c.mergeLiterals s lhs (NOT cond) (h'.2.2.2.1 h3 h4 h5 h6)
        (m.2.1.finishGate m.2.2 id true, m.2.2)
      else
        let a := c.iteAndSet s id
        let r := a.1.findAndLits s #[a.2.1, a.2.2] (some id)
        let c1 := r.2.2.2.1.setGateRhs id r.1
        match hh : r.2.2.1 with
        | some hid =>
          let m := c1.mergeLiterals r.2.2.2.2 c1.gates[id]!.lhs c1.gates[hid]!.lhs
            (h'.2.2.2.2 h3 h4 h5 h6 hid hh)
          (m.2.1.finishGate m.2.2 id true, m.2.2)
        | none =>
          let (c, s) := c1.reindexGate r.2.2.2.2 id r.2.1
          let c := (c.gates[id]!.rhs).foldl (fun c lit =>
            if lit != cond && lit != thenLit && lit != elseLit then c.connectOccurrence lit id else c) c
          (c, s)

/-- The case distinction of `rewrite_ite_gate` (congruence.c) on `src` and `dst`: the new
  left-hand side, the right-hand side, the new tag, `garbage` and `shrink`, or the literal
  `lhs` merged with the second literal (`some`). -/
def iteRewriteCases (g : Gate) (dst src : Lit) :
    Lit × Array Lit × Nat × Bool × Bool × Option Lit :=
  let lhs := g.lhs
  let cond := g.rhs[0]!
  let thenLit := g.rhs[1]!
  let elseLit := g.rhs[2]!
  let notLhs := NOT lhs
  let notDst := NOT dst
  let notCond := NOT cond
  let notThenLit := NOT thenLit
  let notElseLit := NOT elseLit
  if src == cond then
    if dst == thenLit then (notLhs, #[notThenLit, notElseLit, elseLit], AND_GATE, false, true, none)
    else if notDst == thenLit then (lhs, #[elseLit, thenLit, elseLit], AND_GATE, false, true, none)
    else if dst == elseLit then (lhs, #[elseLit, thenLit, elseLit], AND_GATE, false, true, none)
    else if notDst == elseLit then (notLhs, #[notThenLit, notElseLit, elseLit], AND_GATE, false, true, none)
    else (lhs, #[dst, thenLit, elseLit], AND_GATE, false, false, none)
  else if src == thenLit then
    if dst == cond then (notLhs, #[notCond, notElseLit, elseLit], AND_GATE, false, true, none)
    else if notDst == cond then (lhs, #[notCond, elseLit, elseLit], AND_GATE, false, true, none)
    else if dst == elseLit then (lhs, #[cond, thenLit, elseLit], AND_GATE, true, true, some elseLit)
    else if notDst == elseLit then (lhs, #[cond, elseLit, elseLit], XOR_GATE, false, true, none)
    else (lhs, #[cond, dst, elseLit], AND_GATE, false, false, none)
  else
    if dst == cond then (lhs, #[cond, thenLit, elseLit], AND_GATE, false, true, none)
    else if notDst == cond then (notLhs, #[cond, notThenLit, elseLit], AND_GATE, false, true, none)
    else if dst == thenLit then (lhs, #[cond, thenLit, elseLit], AND_GATE, true, true, some thenLit)
    else if notDst == thenLit then (notLhs, #[cond, thenLit, elseLit], XOR_GATE, false, true, none)
    else (lhs, #[cond, thenLit, dst], AND_GATE, false, false, none)

/-- Connect gate `id` to the literals of its right-hand side other than `dst`, `cond`, `then_lit`
  and `else_lit` (`rewrite_ite_gate`, congruence.c). -/
def connectNewIteLits (c : Closure) (id : Nat) (dst cond thenLit elseLit : Lit) : Closure :=
  (c.gates[id]!.rhs).foldl (fun c lit =>
    if lit != dst && lit != cond && lit != thenLit && lit != elseLit then c.connectOccurrence lit id
    else c) c

/-- The certificate of `add_binary_clause (closure, a, lit)` for the literals `lits` (erased). -/
def AabPre (a : Lit) : List Lit → Solver → Prop
  | [], _ => True
  | x :: xs, s => AbcPre s a x ∧ ∀ (c : Closure) (h : AbcPre s a x), AabPre a xs (c.addBinaryClause s a x h).2

/-- `add_binary_clause (closure, a, lit)` for the literals `lits`. -/
def aabLoop (a : Lit) : (lits : List Lit) → (c : Closure) → (s : Solver) → AabPre a lits s → Closure × Solver
  | [], c, s, _ => (c, s)
  | x :: xs, c, s, h =>
    let r := c.addBinaryClause s a x h.1
    aabLoop a xs r.1 r.2 (h.2 c h.1)

/-- `add_binary_clause (closure, NOT (g->lhs), lit)` for the literals of the AND gate `id`
  (`rewrite_ite_gate`, congruence.c). -/
def addAndBinaries (c : Closure) (s : Solver) (id : Nat)
    (h : AabPre (NOT c.gates[id]!.lhs) c.gates[id]!.rhs.toList s) : Closure × Solver :=
  aabLoop (NOT c.gates[id]!.lhs) c.gates[id]!.rhs.toList c s h

/-- The shrunken gate of `rewrite_ite_gate` (congruence.c): the gate `id` with the new left-hand
  side, tag and two sorted (for XOR gates positive) literals. -/
def iteShrinkSet (c : Closure) (id : Nat) (newLhs : Lit) (rhs : Array Lit) (newTag : Nat) :
    Closure × Lit × Lit :=
  let r0 := if rhs[0]! > rhs[1]! then rhs[1]! else rhs[0]!
  let r1 := if rhs[0]! > rhs[1]! then rhs[0]! else rhs[1]!
  let x : Lit × Lit × Lit :=
    if newTag == XOR_GATE then
      let n0 := NEGATED r0
      let n1 := NEGATED r1
      let r0 := if n0 then NOT r0 else r0
      let r1 := if n1 then NOT r1 else r1
      ((if n0 != n1 then NOT newLhs else newLhs), r0, r1)
    else (newLhs, r0, r1)
  (c.setGateLits id x.1 newTag #[x.2.1, x.2.2], x.2.1, x.2.2)

/-- The lookup of the shrunken gate (`find_and_lits` or `find_xor_lits`). -/
def iteShrinkFind (c : Closure) (s : Solver) (id : Nat) (newTag : Nat) (r0 r1 : Lit) :
    Array Lit × UInt32 × Option Nat × Closure × Solver :=
  if newTag == AND_GATE then c.findAndLits s #[r0, r1] (some id) else c.findXorLits s #[r0, r1] (some id)

/-- The certificate of the end of the shrinking case of `rewrite_ite_gate` (erased). -/
def IteShrinkNonePre (ri : Closure × Solver) (id : Nat) (dst cond thenLit elseLit : Lit) : Prop :=
  let c3 := ri.1.connectNewIteLits id dst cond thenLit elseLit
  (c3.gates[id]!.tag == AND_GATE) = true → AabPre (NOT c3.gates[id]!.lhs) c3.gates[id]!.rhs.toList ri.2

/-- The end of the shrinking case of `rewrite_ite_gate` (congruence.c): connect the new literals
  and, for an AND gate, add its binary clauses. -/
def rewriteIteShrinkNone (ri : Closure × Solver) (id : Nat) (dst cond thenLit elseLit : Lit)
    (h : IteShrinkNonePre ri id dst cond thenLit elseLit) : Closure × Solver :=
  let c3 := ri.1.connectNewIteLits id dst cond thenLit elseLit
  if ht : c3.gates[id]!.tag == AND_GATE then c3.addAndBinaries ri.2 id (h ht) else (c3, ri.2)

/-- The certificate of the shrinking case of `rewrite_ite_gate` (erased). -/
def IteShrinkPre (c : Closure) (s : Solver) (id : Nat) (dst newLhs : Lit) (rhs : Array Lit) (newTag : Nat)
    (cond thenLit elseLit : Lit) : Prop :=
  let x := c.iteShrinkSet id newLhs rhs newTag
  let r := x.1.iteShrinkFind s id newTag x.2.1 x.2.2
  MatchPre r id ∧
  (r.2.2.1 = none →
    IteShrinkNonePre ((r.2.2.2.1.setGateRhs id r.1).reindexGate r.2.2.2.2 id r.2.1) id dst cond thenLit elseLit)

/-- The shrinking case of `rewrite_ite_gate` (congruence.c): the gate becomes an AND or XOR gate
  with two literals. -/
def rewriteIteShrink (c : Closure) (s : Solver) (id : Nat) (dst newLhs : Lit) (rhs : Array Lit) (newTag : Nat)
    (cond thenLit elseLit : Lit) (h : IteShrinkPre c s id dst newLhs rhs newTag cond thenLit elseLit) :
    Closure × Solver :=
  let x := c.iteShrinkSet id newLhs rhs newTag
  let r := x.1.iteShrinkFind s id newTag x.2.1 x.2.2
  let c1 := r.2.2.2.1.setGateRhs id r.1
  match hh : r.2.2.1 with
  | some hid =>
    let m := c1.mergeLiterals r.2.2.2.2 c1.gates[id]!.lhs c1.gates[hid]!.lhs (h.1 hid hh)
    (m.2.1.finishGate m.2.2 id true, m.2.2)
  | none => rewriteIteShrinkNone (c1.reindexGate r.2.2.2.2 id r.2.1) id dst cond thenLit elseLit (h.2 hh)

/-- The certificate of the non-shrinking case of `rewrite_ite_gate` (erased). -/
def IteKeepPre (c : Closure) (s : Solver) (id : Nat) (lhs : Lit) (rhs : Array Lit) : Prop :=
  let r := (c.setGateLits id lhs ITE_GATE rhs).findIteLits s rhs (some id)
  let c2 := r.2.2.2.2.1.setGateRhs id r.1
  ∀ h, r.2.2.2.1 = some h → MergePre c2 r.2.2.2.2.2 c2.gates[h]!.lhs (if r.2.1 then NOT lhs else lhs)

/-- The non-shrinking case of `rewrite_ite_gate` (congruence.c): the gate stays an ITE gate. -/
def rewriteIteKeep (c : Closure) (s : Solver) (id : Nat) (dst lhs : Lit) (rhs : Array Lit)
    (cond thenLit elseLit : Lit) (h : IteKeepPre c s id lhs rhs) : Closure × Solver :=
  let notLhs := NOT lhs
  let r := (c.setGateLits id lhs ITE_GATE rhs).findIteLits s rhs (some id)
  let c2 := r.2.2.2.2.1.setGateRhs id r.1
  match hh : r.2.2.2.1 with
  | some hid =>
    let normalizedLhs := if r.2.1 then notLhs else lhs
    let m := c2.mergeLiterals r.2.2.2.2.2 c2.gates[hid]!.lhs normalizedLhs (h hid hh)
    (m.2.1.finishGate m.2.2 id true, m.2.2)
  | none =>
    let c := c2.removeGate id
    let c := if r.2.1 then c.setGateLits id notLhs ITE_GATE c.gates[id]!.rhs else c
    let c := c.setGateHash id r.2.2.1
    let x := c.indexGate r.2.2.2.2.2 id
    (x.1.connectNewIteLits id dst cond thenLit elseLit, x.2)

/-- The certificate of `rewrite_ite_gate` (erased). -/
def RewriteItePre (c : Closure) (s : Solver) (id : Nat) (dst src : Lit) : Prop :=
  let g := c.gates[id]!
  let k := iteRewriteCases g dst src
  ¬ g.garbage = true → ¬ (!gateContains g src) = true →
  (∀ other, k.2.2.2.2.2 = some other → MergePre c s g.lhs other) ∧
  (k.2.2.2.2.2 = none → k.2.2.2.2.1 = true →
    IteShrinkPre c s id dst k.1 k.2.1 k.2.2.1 g.rhs[0]! g.rhs[1]! g.rhs[2]!) ∧
  (k.2.2.2.2.2 = none → ¬ k.2.2.2.2.1 = true → IteKeepPre c s id g.lhs k.2.1)

/-- Port of `rewrite_ite_gate` (congruence.c). -/
def rewriteIteGate (c : Closure) (s : Solver) (id : Nat) (dst src : Lit) (h : RewriteItePre c s id dst src) :
    Closure × Solver :=
  let g := c.gates[id]!
  if h1 : g.garbage then (c, s)
  else if h2 : !gateContains g src then (c, s)
  else
    let k := iteRewriteCases g dst src
    match hm : k.2.2.2.2.2 with
    | some other =>
      let m := c.mergeLiterals s g.lhs other ((h h1 h2).1 other hm)
      (m.2.1.finishGate m.2.2 id k.2.2.2.1, m.2.2)
    | none =>
      if hs : k.2.2.2.2.1 then
        c.rewriteIteShrink s id dst k.1 k.2.1 k.2.2.1 g.rhs[0]! g.rhs[1]! g.rhs[2]! ((h h1 h2).2.1 hm hs)
      else c.rewriteIteKeep s id dst g.lhs k.2.1 g.rhs[0]! g.rhs[1]! g.rhs[2]! ((h h1 h2).2.2 hm hs)

/-- The certificate of `simplify_gate` (erased). -/
def SimplifyGatePre (c : Closure) (s : Solver) (id : Nat) : Prop :=
  let tag := c.gates[id]!.tag
  ((tag == AND_GATE) = true → SimplifyAndPre c s id) ∧
  (¬ (tag == AND_GATE) = true → (tag == XOR_GATE) = true → SimplifyXorPre c s id) ∧
  (¬ (tag == AND_GATE) = true → ¬ (tag == XOR_GATE) = true → SimplifyItePre c s id)

/-- Port of `simplify_gate` (congruence.c): whether the solver is still consistent. -/
def simplifyGate (c : Closure) (s : Solver) (id : Nat) (h : SimplifyGatePre c s id) : Bool × Closure × Solver :=
  let tag := c.gates[id]!.tag
  let r :=
    if h1 : tag == AND_GATE then c.simplifyAndGate s id (h.1 h1)
    else if h2 : tag == XOR_GATE then c.simplifyXorGate s id (h.2.1 h1 h2)
    else c.simplifyIteGate s id (h.2.2 h1 h2)
  (!r.2.inconsistent, r.1, r.2)

/-- The certificate of `rewrite_gate` (erased). -/
def RewriteGatePre (c : Closure) (s : Solver) (id : Nat) (dst src : Lit) : Prop :=
  let tag := c.gates[id]!.tag
  ((tag == AND_GATE) = true → RewriteAndPre c s id dst src) ∧
  (¬ (tag == AND_GATE) = true → (tag == XOR_GATE) = true → RewriteXorPre c s id dst src) ∧
  (¬ (tag == AND_GATE) = true → ¬ (tag == XOR_GATE) = true → RewriteItePre c s id dst src)

/-- Port of `rewrite_gate` (congruence.c): whether the solver is still consistent. -/
def rewriteGate (c : Closure) (s : Solver) (id : Nat) (dst src : Lit) (h : RewriteGatePre c s id dst src) :
    Bool × Closure × Solver :=
  let tag := c.gates[id]!.tag
  let r :=
    if h1 : tag == AND_GATE then c.rewriteAndGate s id dst src (h.1 h1)
    else if h2 : tag == XOR_GATE then c.rewriteXorGate s id dst src (h.2.1 h1 h2)
    else c.rewriteIteGate s id dst src (h.2.2 h1 h2)
  (!r.2.inconsistent, r.1, r.2)

end Closure
end LeanKissat
