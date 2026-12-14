import LeanKissat.Search.Reduce
import LeanKissat.Search.Rephase
import LeanKissat.Search.Reorder
import LeanKissat.Search.Probe
import LeanKissat.Search.Preprocess
import LeanKissat.Search.Eliminate

/-
The `kissat.h` API used by the application (`internal.c`).
-/
namespace LeanKissat
namespace Solver

/-- Port of `kissat_set_conflict_limit` (internal.c). -/
def setConflictLimit (s : Solver) (limit : Nat) : Solver :=
  { s with limited := { s.limited with conflicts := true },
           limits := { s.limits with conflicts := s.nConflicts + UInt64.ofNat limit } }

/-- Port of `kissat_set_decision_limit` (internal.c). -/
def setDecisionLimit (s : Solver) (limit : Nat) : Solver :=
  { s with limited := { s.limited with decisions := true },
           limits := { s.limits with decisions := s.stats.decisions + UInt64.ofNat limit } }

/-- Port of `kissat_value` (internal.c). Eliminated variables take their value
  from the `eliminated` stack (filled by `kissat_extend`). -/
def valueOf (s : Solver) (elit : Int) : Int :=
  let eidx := elit.natAbs
  if eidx ≥ s.importLit.size then 0 else
  let bits := s.importBits.get! eidx
  if bits &&& ImportBits.imported == 0 then 0 else
  let tmp : Value :=
    if bits &&& ImportBits.eliminated != 0 then
      s.eliminated.get! (s.importLit.get! eidx).toNat
    else s.value (s.importLit.get! eidx)
  if tmp == 0 then 0 else
  let tmp := if elit < 0 then tmp.neg else tmp
  if vFalse tmp then -elit else elit

theorem rephasing_stable {s : Solver} (h : s.rephasing = true) : s.stable = true := by
  unfold rephasing at h; simp only [Bool.and_eq_true] at h; exact h.1.2

/-- The scheduled procedures and the initial preprocessing, given the hooks of the rephasing chain,
  of `kissat_reduce`, of the probing rounds, of elimination and of preprocessing, and the
  preconditions of `kissat_reduce`, of the decision heuristics, of `kissat_reorder`, of
  `kissat_probe` and of `kissat_eliminate` for the invariant `I` (all erased). -/
def mkProcedures {I K W : Solver → Prop} (hk : RephaseHooks I K W) (hrk : ReduceHooks) (hr : ∀ s, I s → ReducePre s)
    (hd : ∀ s, I s → s.asg.unassigned ≠ 0 → DecPre s) (ho : ∀ s, I s → ReorderAt s)
    {J0 J : Solver → Prop} {Kb : Solver → Array Lit → Nat → Array Lit → Prop} {Kt : Solver → Prop}
    {KSt : UInt32 → Solver → Prop} {Ks Kr Ks' Kv : Solver → Prop} {Kl : Array Ref → Solver → Prop}
    {Kc : Ref → Solver → Prop} (hph : ProbeHooks J0 J Kb Kt KSt Ks Kr Ks' Kv Kl Kc)
    (hp : ∀ s, I s → J0 s.probeStart)
    {Ke : Solver → Nat → Prop} {C : Solver → Ref → Prop} {L : Array Ref → Nat → Nat → Solver → Prop}
    {A D F : Solver → Prop} {We : Solver → Lit → Prop} {V : Solver → UInt32 → Prop} {Lp R Pc Pe : Solver → Prop}
    (heh : ElimHooks Ke C L A D F We V Lp R Pc Pe) (he : ∀ s, I s → Pe s)
    {PJ0 PJ : Solver → Prop} {PKb : Solver → Array Lit → Nat → Array Lit → Prop} {PKs PKr PKe : Solver → Prop}
    (hpp : PreHooks PJ0 PJ PKb PKs PKr PKe) :
    Procedures I :=
  { reduce := fun s h _ => s.reduce hrk (hr s h), reorder := fun s h _ => s.reorder (ho s h),
    rephase := fun s h hr => s.rephase hk (rephasing_stable hr) h,
    probe := fun s h _ => s.probe hph (hp s h), eliminate := fun s h _ => s.eliminate heh (he s h),
    preIn := PJ0, preprocess := fun s h => s.preprocess hpp h, decPre := hd }

end Solver

end LeanKissat
