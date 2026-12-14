import LeanKissat.Search.KittenApi
import LeanKissat.Proofs.KittenClause
import LeanKissat.Proofs.KittenCoreShrink
import LeanKissat.Proofs.KittenMisc
import LeanKissat.Proofs.KittenFlip

/-!
# Every kitten API function keeps the invariant `KInv`

`KInv` (`Proofs/KittenDefs.lean`) is the invariant of the kitten state between API calls. The
theorems for the remaining API functions are in the files imported here:
`KInv.kittenEmbedded`, `KInv.kittenClear`, `KInv.kittenTrackAntecedents`,
`KInv.kittenSetTicksLimit`, `KInv.kittenNoTicksLimit`, `KInv.kittenRandomizePhases`,
`KInv.kittenFlipPhases`, `KInv.kittenShuffleClauses` (`KittenMisc.lean`),
`KInv.kittenShrinkToClausalCore` (`KittenCoreShrink.lean`), `KInv.kittenFlipLiteral`
(`KittenFlip.lean`) and `KInv.setKissat` (`KittenReset.lean`). The functions that only read the
state (`kitten_status`, `kitten_value`, `kitten_fixed`, `kitten_failed`, the traversals) keep it
trivially.
-/

namespace LeanKissat
namespace Kitten

/-- The start of the functions that add to the kitten: `reset_incremental` if the status is not
  0. -/
theorem KInv.resetIfSolved {k : Kitten} (h : KInv k) :
    KInv (if k.status != 0 then k.resetIncremental else k) ∧
      (if k.status != 0 then k.resetIncremental else k).status = 0 := by
  split
  · exact ⟨h.resetIncremental, (resetIncremental_spec k h).2.1⟩
  · rename_i hne
    exact ⟨h, by simpa using hne⟩

theorem KInv.kittenClauseWithIdAndException {k : Kitten} (h : KInv k) (id : UInt32)
    (elits : Array UInt32) (except : UInt32) (hd : DistinctVars elits except)
    (hb : ExtLitsOK elits except) :
    KInv (k.kittenClauseWithIdAndException id elits except hd hb) := by
  have key : ∀ k1 : Kitten, KInv k1 → k1.status = 0 →
      KInv { ((k1.importClause elits except 0).unmarkKlause 0).newOriginalKlause id with
        klause := #[] } := fun k1 h1 hs1 =>
    (KInv.addClause h1 hs1 h1.1.imports.zero id elits except hd hb).1
  exact key _ h.resetIfSolved.1 h.resetIfSolved.2

theorem KInv.kittenClause {k : Kitten} (h : KInv k) (elits : Array UInt32)
    (hd : DistinctVars elits INVALID) (hb : ExtLitsOK elits INVALID) :
    KInv (k.kittenClause elits hd hb) :=
  h.kittenClauseWithIdAndException INVALID elits INVALID hd hb

theorem resetIncremental_assumptions (k : Kitten) (h : KS k) :
    k.resetIncremental.assumptions.size ≤ k.assumptions.size := by
  have h1 := KS.cb h
  have ha1 : k.completelyBacktrackToRootLevel.assumptions = k.assumptions := by
    obtain ⟨V, u, s, e, -⟩ := cb_spec k h
    rw [e]
  unfold resetIncremental
  dsimp only
  generalize k.completelyBacktrackToRootLevel = k1 at h1 ha1
  have h2 : KS (if k1.assumptions.size != 0 then k1.resetAssumptions else k1) ∧
      (if k1.assumptions.size != 0 then k1.resetAssumptions else k1).assumptions.size ≤
        k.assumptions.size := by
    split
    · obtain ⟨F, e, _⟩ := resetAssumptions_eq k1
      refine ⟨KS.resetAssumptions h1, ?_⟩
      rw [e]; exact Nat.zero_le _
    · exact ⟨h1, Nat.le_of_eq (by rw [ha1])⟩
  generalize (if k1.assumptions.size != 0 then k1.resetAssumptions else k1) = k2 at h2
  show (if k2.status == 21 then k2.resetCore else k2).assumptions.size ≤ k.assumptions.size
  split
  · obtain ⟨B, e, _⟩ := resetCore_eq k2 h2.1.arena.parse
    rw [e]; exact h2.2
  · exact h2.2

theorem KInv.kittenAssume {k : Kitten} (h : KInv k) (elit : UInt32)
    (ha : k.assumptions.size + 1 < 2 ^ 31) (hb : ExtLitOK elit) :
    KInv (k.kittenAssume elit ha hb) := by
  have key : ∀ k1 : Kitten, KInv k1 → k1.status = 0 → k1.assumptions.size + 1 < 2 ^ 31 →
      KInv { (k1.importLiteral elit).2 with
        assumptions := (k1.importLiteral elit).2.assumptions.push (k1.importLiteral elit).1 } :=
    fun k1 h1 hs1 ha1 => (KInv.assumeTail h1 hs1 h1.1.imports.zero elit ha1 hb).1
  have ha1 : (if k.status != 0 then k.resetIncremental else k).assumptions.size + 1 < 2 ^ 31 := by
    split
    · have := resetIncremental_assumptions k h.1
      omega
    · exact ha
  exact key _ h.resetIfSolved.1 h.resetIfSolved.2 ha1

theorem KInv.kittenSolve {k : Kitten} (h : KInv k) : KInv (k.kittenSolve h).2 :=
  (kittenSolve_spec k h).1

/-- `kitten_solve` sets the status to its result, and after the result 10 all variables are
  assigned (as `kitten_flip_literal` needs). -/
theorem kittenSolve_status {k : Kitten} (h : KInv k) :
    (k.kittenSolve h).2.status = (k.kittenSolve h).1 ∧
      ((k.kittenSolve h).1 = 10 → (k.kittenSolve h).2.unassigned = 0) :=
  (kittenSolve_spec k h).2

theorem KInv.kittenComputeClausalCore {k : Kitten} (h : KInv k)
    (hs : k.status = 20 ∧ k.antecedents = true) :
    KInv (k.kittenComputeClausalCore h hs).2.2 :=
  (KInv.computeClausalCore h hs).1

end Kitten
end LeanKissat
