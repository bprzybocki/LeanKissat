import LeanKissat.Proofs.Warmup
import LeanKissat.Proofs.ProbeSpec
import LeanKissat.Proofs.ElimSpec

/-!
# Soundness of `solveCNF`

For every option setting (clamped to the option ranges by `solveCNF`, as by `kissat_set_option`):
* result 20 (UNSAT) implies that `F` is unsatisfiable;
* result 10 (SAT) implies that the reported model satisfies `F`.

The hypotheses on the reduce, rephase, probe and eliminate procedures of `Main.lean` are
discharged by `reduce_ok`, `rephase_ok` (with `walk_ok`), `probe_ok` and `eliminate_ok`.
-/

namespace LeanKissat
open Std.Sat
open Solver

theorem solveCNF_unsat_sound {opts : Options} {F : CNF Nat} (hv : CNF.ValidVars F) :
    (solveCNF opts F).1 = 20 → F.Unsat :=
  solveCNF_unsat hv reduce_ok (fun Φ => rephase_ok (walk_ok Φ) walk_np) probe_ok eliminate_ok

theorem solveCNF_sat_sound {opts : Options} {F : CNF Nat} (hv : CNF.ValidVars F) :
    (solveCNF opts F).1 = 10 → F.Sat (modelOf (solveCNF opts F).2) :=
  solveCNF_sat hv reduce_ok (fun Φ => rephase_ok (walk_ok Φ) walk_np) probe_ok eliminate_ok

/-- The `--plain` configuration (`setPlainOptions` applied to the defaults). -/
def plainOptions : Options :=
  { bumpreasons := 0, chrono := 0, compact := 0, eagersubsume := 0, jumpreasons := 0, otfs := 0,
    preprocess := 0, reorder := 0, rephase := 0, restartreusetrail := 0, simplify := 0, stable := 2,
    tumble := 0 }

end LeanKissat
