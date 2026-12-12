import LeanKissat.Frontend.Parse
import LeanKissat.Frontend.Options
import LeanKissat.Frontend.Output
import LeanKissat.Frontend.SolverInterface
import LeanKissat.Exec.Solve

/-!
# `lkissat` — port of `application.c` (`kissat_application`, `run_application`)

Generic over the solver (`SolverInterface`); `main` instantiates the stub.
-/

open LeanKissat LeanKissat.Frontend

/-- Seconds since `start` (DEVIATION: wall-clock instead of process time). -/
def elapsed (start : Nat) : IO Float := do
  return ((← IO.monoNanosNow) - start).toFloat / 1.0e9

/-- Sleep `ms` milliseconds, in chunks that fit `IO.sleep`'s `UInt32` argument. -/
def sleepMs (ms : Nat) : BaseIO Unit :=
  if h : ms ≤ 2 ^ 31 then IO.sleep ms.toUInt32
  else do
    IO.sleep (2 ^ 31 : Nat).toUInt32
    sleepMs (ms - 2 ^ 31)
termination_by ms
decreasing_by omega

/-- Wait for `t` until the monotonic clock passes `deadline`; `none` on timeout. A timer task
  sleeps until the deadline (C: `alarm`) and the main thread waits for whichever of the two
  tasks finishes first. -/
def waitUntil {α} (t : Task (Except IO.Error α)) (deadline : Nat) : IO (Option α) := do
  let now ← IO.monoNanosNow
  -- remaining time in milliseconds, rounded up
  let ms := (deadline - now + 999999) / 1000000
  let timer ← BaseIO.asTask (sleepMs ms) .dedicated
  let r ← IO.waitAny [t.map (fun r => some r), timer.map (fun _ => none)]
  match r with
  | some r => return some (← IO.ofExcept r)
  | none => return none

/-- Port of `run_application` (application.c). Returns the exit code. Specialised for
  the concrete solver so that `SolverInterface.add` is inlined into the parser loop. -/
@[specialize] def runApplication (σ : Type) [SolverInterface σ] (args : List String) : IO UInt32 := do
  let start ← IO.monoNanosNow
  let out ← IO.getStdout
  if let [arg] := args then
    if let some ls := singleOptionOutput arg then
      out.putStr (String.join (ls.map (· ++ "\n")))
      return 0
  let app ← match ← parseOptions args with
    | .error e => printError e; return 1
    | .ok app => pure app
  let o := app.options
  let p ← Printer.new o
  p.section "banner"
  if o.quiet == 0 then
    out.putStr (String.join ((bannerLines true).map (· ++ "\n")))
    out.flush
  -- parse_input
  let entered ← elapsed start
  let path := app.inputPath.getD "<stdin>"
  let stream? : Option IO.FS.Stream ← match app.inputPath with
    | none => pure (some (← IO.getStdin))
    | some ip =>
      try pure (some (IO.FS.Stream.ofHandle (← IO.FS.Handle.mk ip .read)))
      catch _ => pure none
  let some stream := stream?
    | printError s!"failed to open '{path}' for reading"; return 1
  p.section "parsing"
  p.message "opened and reading DIMACS file:"
  p.line
  p.message s!"  {path}"
  p.line
  let sink : DimacsSink σ :=
    -- the parser calls `header` once, before any literal (`headerDone`), so the state is still
    -- the one of `SolverInterface.init o`: start again from `kissat_init` and reserve
    { header := fun _ vars _ => SolverInterface.initReserve o vars.toNat
      add := SolverInterface.add }
  let outcome ← parseStream stream app.strict sink (SolverInterface.init o)
  let printHeader (h : DimacsHeader) : IO Unit :=
    p.message s!"parsed 'p cnf {h.variables} {h.clauses}' header"
  let r ← match outcome with
    | .error e header _ =>
      if let some h := header then printHeader h
      printError (e.render path)
      return 1
    | .ok r => printHeader r.header; pure r
  p.message s!"closing input after reading {formatBytes r.bytes}"
  p.message s!"finished parsing after {fmtFixed ((← elapsed start) - entered) 2} seconds"
  printOptions p o
  printLimits p app
  p.section "solving"
  let limits : Frontend.Limits :=
    { conflicts := if app.conflicts ≥ 0 then some app.conflicts.toNat else none
      decisions := if app.decisions ≥ 0 then some app.decisions.toNat else none
      time := if app.time > 0 then some app.time else none }
  -- `--time`: C arms `alarm` and `kissat_terminate`s the search. The search here is pure, so it
  -- runs on a dedicated thread and the main thread stops waiting at the deadline (DEVIATION:
  -- on timeout no statistics are printed, and the process exits without the final messages).
  let some (res, solver) ← (match limits.time with
    | none => some <$> SolverInterface.solve r.sink limits
    | some secs => do
      let solveTask ← IO.asTask (SolverInterface.solve r.sink limits) .dedicated
      let deadline := start + secs * 1000000000
      waitUntil solveTask deadline)
    | do
      p.section "result"
      out.putStr (statusLine .unknown ++ "\n")
      out.flush
      p.message "terminated by time limit"
      IO.Process.exit 0
  p.section "result"
  out.putStr (statusLine res ++ "\n")
  out.flush
  if res == .sat && app.witness then
    printWitness (SolverInterface.value solver) r.header.variables.toNat app.partialWitness
  printStatistics p o (SolverInterface.statistics solver) (← elapsed start)
  p.section "shutting down"
  p.message s!"exit {res.code}"
  return res.code.toUInt32

def main (args : List String) : IO UInt32 := do
  let code ← runApplication LeanKissat.ISolver args
  -- exit explicitly: with `--time`, a solver thread may still be running
  (← IO.getStdout).flush
  IO.Process.exit code.toUInt8
