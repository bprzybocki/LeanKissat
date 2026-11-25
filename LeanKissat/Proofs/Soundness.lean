import LeanKissat.Proofs.Warmup

/-!
# Soundness of `solveCNF` in the `--plain` configuration

* result 20 (UNSAT) implies that `F` is unsatisfiable;
* result 10 (SAT) implies that the reported model satisfies `F`.

The hypotheses on the reduce and rephase procedures of `Main.lean` are discharged by `reduce_ok` and
`rephase_ok` (with `walk_ok`).
-/

namespace LeanKissat
open Std.Sat
open Solver

theorem solveCNF_unsat_sound {opts : Options} {F : CNF Nat} (hc : PlainConfig opts) (hv : CNF.ValidVars F) :
    (solveCNF opts F).1 = 20 → F.Unsat :=
  solveCNF_unsat hc hv reduce_ok (fun Φ => rephase_ok (walk_ok Φ) walk_np)

theorem solveCNF_sat_sound {opts : Options} {F : CNF Nat} (hc : PlainConfig opts) (hv : CNF.ValidVars F) :
    (solveCNF opts F).1 = 10 → F.Sat (modelOf (solveCNF opts F).2) :=
  solveCNF_sat hc hv reduce_ok (fun Φ => rephase_ok (walk_ok Φ) walk_np)

/-- The `--plain` configuration (`setPlainOptions` applied to the defaults). -/
def plainOptions : Options :=
  { bumpreasons := 0, chrono := 0, compact := 0, eagersubsume := 0, jumpreasons := 0, otfs := 0,
    preprocess := 0, reorder := 0, rephase := 0, restartreusetrail := 0, simplify := 0, stable := 2,
    tumble := 0 }

theorem plainOptions_config : PlainConfig plainOptions :=
  ⟨⟨rfl⟩⟩

end LeanKissat
