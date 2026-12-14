import LeanKissat.Proofs.KittenApiInv

/-!
Differential test driver for the kitten port: reads the same scripts as `test/kitten/driver.c`
(see `test/kitten/gen.py`) and prints the same output (see `test/kitten/run.sh`). Status
preconditions are checked as in the C driver (`skip`); the remaining preconditions of the Lean
API are checked on the state and reported as `PRECONDITION` (never expected).
-/

open LeanKissat Kitten

namespace KittenTest

structure DState where
  k : Kitten
  h : KInv k
  antecedents : Bool := false
  assumed : Bool := false
  badEmpty : Bool := false
  clauses : Nat := 0

def fresh : DState := { k := kittenEmbedded {}, h := KInv.kittenEmbedded {} }

def num (ws : Array String) (i : Nat) : Nat := (ws[i]?.getD "0").toNat!

def step (st : DState) (ws : Array String) : IO DState := do
  let cmd := ws[0]!
  let k := st.k
  let h := st.h
  match cmd with
  | "new" => IO.println "new"; return fresh
  | "pick" =>
    let (res, g) := pickRandom (UInt64.ofNat (num ws 1)) (UInt32.ofNat (num ws 2))
      (UInt32.ofNat (num ws 3))
    IO.println s!"pick {res} {g}"; return st
  | "clear" =>
    return { k := k.kittenClear, h := h.kittenClear }
  | "track" =>
    if hs : k.status = 0 ∧ k.learned = false then
      return { st with k := k.kittenTrackAntecedents hs, h := h.kittenTrackAntecedents hs,
                       antecedents := true }
    else IO.println "PRECONDITION track"; return st
  | "clause" =>
    let id := UInt32.ofNat (num ws 1)
    let except := UInt32.ofNat (num ws 2)
    let n := num ws 3
    let lits := (Array.range n).map fun i => UInt32.ofNat (num ws (4 + i))
    let size := (lits.filter (· != except)).size
    let badEmpty := st.badEmpty || (size == 0 && st.clauses != 0)
    if hd : DistinctVars lits except ∧ ExtLitsOK lits except then
      return { st with k := k.kittenClauseWithIdAndException id lits except hd.1 hd.2,
                       h := h.kittenClauseWithIdAndException id lits except hd.1 hd.2,
                       badEmpty := badEmpty, clauses := st.clauses + 1 }
    else IO.println "PRECONDITION clause"; return st
  | "assume" =>
    let lit := UInt32.ofNat (num ws 1)
    if ha : k.assumptions.size + 1 < 2 ^ 31 ∧ ExtLitOK lit then
      return { st with k := k.kittenAssume lit ha.1 ha.2, h := h.kittenAssume lit ha.1 ha.2,
                       assumed := true }
    else IO.println "PRECONDITION assume"; return st
  | "limit" =>
    let d := UInt64.ofNat (num ws 1)
    return { st with k := k.kittenSetTicksLimit d, h := h.kittenSetTicksLimit d }
  | "nolimit" => return { st with k := k.kittenNoTicksLimit, h := h.kittenNoTicksLimit }
  | "terminate" =>
    let e := { k.kissat with terminated := num ws 1 != 0 }
    return { st with k := { k with kissat := e }, h := h.setKissat e }
  | "solve" =>
    let r := k.kittenSolve h
    let e := r.2.kissat
    IO.println s!"solve {r.1} {e.kitten_ticks} {e.kitten_propagations} {e.kitten_solved}"
    return { st with k := r.2, h := h.kittenSolve }
  | "core" =>
    if k.status != 20 || !st.antecedents then IO.println "skip"; return st
    else if hs : k.status = 20 ∧ k.antecedents = true then
      let r := k.kittenComputeClausalCore h hs
      IO.println s!"core {r.1} {r.2.1}"
      return { st with k := r.2.2, h := h.kittenComputeClausalCore hs }
    else IO.println "PRECONDITION core"; return st
  | "coreids" =>
    if hs : k.status = 21 then
      let ids := k.kittenTraverseCoreIds #[] (fun a id => a.push id) hs
      IO.println (ids.foldl (fun s id => s ++ s!" {id}") s!"ids {ids.size}")
    else IO.println "skip"
    return st
  | "coreclauses" =>
    if hs : k.status = 21 then
      let cs := k.kittenTraverseCoreClauses #[] (fun a l c => a.push (l, c)) hs
      for (l, c) in cs do
        IO.println (c.foldl (fun s x => s ++ s!" {x}") s!"c {if l then 1 else 0}")
      IO.println s!"clauses {cs.size}"
    else IO.println "skip"
    return st
  | "shrink" =>
    if k.status != 21 || st.assumed || st.badEmpty then IO.println "skip"; return st
    else if hs : k.status = 21 ∧ k.inconsistent ≠ INVALID ∧
        (k.isLearned k.inconsistent.toNat ∨ k.ksize k.inconsistent.toNat ≠ 0 ∨
          k.inconsistent = 0) then
      if hkeep : k.isLearned k.inconsistent.toNat = false → k.ksize k.inconsistent.toNat = 0 →
          k.isCore k.inconsistent.toNat = true ∧ k.inconsistent.toNat < k.endOriginalRef then
        IO.println "shrink"
        return { st with k := k.kittenShrinkToClausalCore hs,
                         h := h.kittenShrinkToClausalCore hs hkeep }
      else IO.println "PRECONDITION shrink"; return st
    else IO.println "PRECONDITION shrink"; return st
  | "shuffle" =>
    if hs : k.status = 0 then
      IO.println "shuffle"
      return { st with k := k.kittenShuffleClauses hs, h := h.kittenShuffleClauses hs }
    else IO.println "skip"; return st
  | "randomize" => return { st with k := k.kittenRandomizePhases, h := h.kittenRandomizePhases }
  | "flipphases" => return { st with k := k.kittenFlipPhases, h := h.kittenFlipPhases }
  | "value" =>
    if hs : k.status = 10 then
      let lit := UInt32.ofNat (num ws 1)
      IO.println s!"value {lit} {(k.kittenValue lit hs).toInt}"
    else IO.println "skip"
    return st
  | "model" =>
    if hs : k.status = 10 then
      let vars := num ws 1
      let s := (List.range vars).foldl
        (fun s idx => s ++ s!" {(k.kittenValue (UInt32.ofNat (2 * idx)) hs).toInt}") "model"
      IO.println s
    else IO.println "skip"
    return st
  | "fixed" =>
    let lit := UInt32.ofNat (num ws 1)
    IO.println s!"fixed {lit} {(k.kittenFixed lit).toInt}"
    return st
  | "flip" =>
    if hs : k.status = 10 then
      if hu : k.unassigned = 0 then
        let lit := UInt32.ofNat (num ws 1)
        let r := k.kittenFlipLiteral lit hs
        IO.println s!"flip {lit} {if r.1 then 1 else 0}"
        return { st with k := r.2, h := h.kittenFlipLiteral lit hs hu }
      else IO.println "PRECONDITION flip"; return st
    else IO.println "skip"; return st
  | "failed" =>
    if hs : k.status = 20 then
      let lit := UInt32.ofNat (num ws 1)
      IO.println s!"failed {lit} {if k.kittenFailed lit hs then 1 else 0}"
    else IO.println "skip"
    return st
  | "status" => IO.println s!"status {k.kittenStatus}"; return st
  | "ticks" => IO.println s!"ticks {k.kissat.kitten_ticks}"; return st
  | _ => throw (IO.userError s!"driver: unknown command '{cmd}'")

end KittenTest

open KittenTest in
def main (args : List String) : IO Unit := do
  let lines ← match args with
    | [path] => IO.FS.lines path
    | _ => throw (IO.userError "usage: kittentest <script>")
  let mut st := fresh
  for line in lines do
    let ws := (line.splitOn " ").filter (· ≠ "") |>.toArray
    if ws.size != 0 then st ← step st ws
