import LeanKissat.Proofs.Warmup
import LeanKissat.Proofs.ProbeSpec
import LeanKissat.Proofs.ElimSpec

/-!
# The invariants of the scheduled procedures

`reduce_ok`, `rephase_ok` (with `walk_ok`), `probe_ok` and `eliminate_ok` discharge the
hypotheses on the procedures of the search (`ProcsOK`); the main theorems are in
`Exec/Solve.lean`.
-/
