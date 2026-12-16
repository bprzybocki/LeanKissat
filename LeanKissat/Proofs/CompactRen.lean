import LeanKissat.Proofs.CompactFinal

/-!
# The renaming of compaction

`RenMap`: the kept old variables `K`, their new indices `ρ` and the inverse `σ`.
`Ren R a b`: the state `b` is the state `a` renamed by `R` (on the kept variables).
-/

namespace LeanKissat
namespace Solver
open Arena

structure RenMap where
  n : Nat
  n' : Nat
  ρ : Nat → Nat
  σ : Nat → Nat
  K : Nat → Prop
  kρ : ∀ v, K v → v < n ∧ ρ v < n' ∧ σ (ρ v) = v
  sσ : ∀ y, y < n' → K (σ y) ∧ ρ (σ y) = y
  small : n < 2 ^ 30
  le : n' ≤ n
  /-- the old variables that are fixed (at most one of them is kept: the first) -/
  fx : Nat → Prop
  /-- the literal map of the compaction (`kissat_map_literal`), used for binary reasons -/
  M : Lit → Lit

namespace RenMap

/-- The literal map on literals of kept variables. -/
def rL (R : RenMap) (x : Lit) : Lit := UInt32.ofNat (2 * R.ρ (x.toNat / 2) + x.toNat % 2)
/-- The inverse literal map on new literals. -/
def sL (R : RenMap) (y : Lit) : Lit := UInt32.ofNat (2 * R.σ (y.toNat / 2) + y.toNat % 2)

/-- `x` is a literal of a kept variable. -/
def KL (R : RenMap) (x : Lit) : Prop := R.K (IDX x).toNat

/-- `x` is a literal of a kept unfixed variable. -/
def KA (R : RenMap) (x : Lit) : Prop := R.K (IDX x).toNat ∧ ¬ R.fx (IDX x).toNat

theorem KA.kl {R : RenMap} {x : Lit} (h : R.KA x) : R.KL x := h.1

theorem rL_toNat (R : RenMap) {x : Lit} (hx : R.KL x) : (R.rL x).toNat = 2 * R.ρ (x.toNat / 2) + x.toNat % 2 := by
  have h := R.kρ _ hx
  have := R.small; have := R.le
  unfold rL; rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; rw [IDX_toNat] at h; omega)]

theorem sL_toNat (R : RenMap) {y : Lit} (hy : (IDX y).toNat < R.n') :
    (R.sL y).toNat = 2 * R.σ (y.toNat / 2) + y.toNat % 2 := by
  have h := R.sσ _ hy
  have h2 := R.kρ _ h.1
  have := R.small
  unfold sL; rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; rw [IDX_toNat] at hy h2; omega)]

theorem idx_rL (R : RenMap) {x : Lit} (hx : R.KL x) : (IDX (R.rL x)).toNat = R.ρ (IDX x).toNat := by
  rw [IDX_toNat, rL_toNat R hx, IDX_toNat]; omega

theorem idx_sL (R : RenMap) {y : Lit} (hy : (IDX y).toNat < R.n') : (IDX (R.sL y)).toNat = R.σ (IDX y).toNat := by
  rw [IDX_toNat, sL_toNat R hy, IDX_toNat]; omega

theorem rL_lt (R : RenMap) {x : Lit} (hx : R.KL x) : (IDX (R.rL x)).toNat < R.n' := by
  rw [idx_rL R hx]; exact (R.kρ _ hx).2.1

theorem sL_K (R : RenMap) {y : Lit} (hy : (IDX y).toNat < R.n') : R.KL (R.sL y) := by
  unfold KL; rw [idx_sL R hy]; exact (R.sσ _ hy).1

theorem sL_rL (R : RenMap) {x : Lit} (hx : R.KL x) : R.sL (R.rL x) = x := by
  apply UInt32.toNat_inj.mp
  rw [sL_toNat R (rL_lt R hx), rL_toNat R hx]
  have h := R.kρ _ hx
  rw [IDX_toNat] at h
  have e1 : (2 * R.ρ (x.toNat / 2) + x.toNat % 2) / 2 = R.ρ (x.toNat / 2) := by omega
  have e2 : (2 * R.ρ (x.toNat / 2) + x.toNat % 2) % 2 = x.toNat % 2 := by omega
  rw [e1, e2, h.2.2]; omega

theorem rL_sL (R : RenMap) {y : Lit} (hy : (IDX y).toNat < R.n') : R.rL (R.sL y) = y := by
  apply UInt32.toNat_inj.mp
  rw [rL_toNat R (sL_K R hy), sL_toNat R hy]
  have h := R.sσ _ hy
  rw [IDX_toNat] at h
  have e1 : (2 * R.σ (y.toNat / 2) + y.toNat % 2) / 2 = R.σ (y.toNat / 2) := by omega
  have e2 : (2 * R.σ (y.toNat / 2) + y.toNat % 2) % 2 = y.toNat % 2 := by omega
  rw [e1, e2, h.2]; omega

theorem rL_inj (R : RenMap) {x x' : Lit} (hx : R.KL x) (hx' : R.KL x') (h : R.rL x = R.rL x') : x = x' := by
  rw [← sL_rL R hx, ← sL_rL R hx', h]

theorem KL_not (R : RenMap) {x : Lit} : R.KL (NOT x) ↔ R.KL x := by unfold KL; rw [IDX_NOT]

theorem rL_not (R : RenMap) {x : Lit} (hx : R.KL x) : R.rL (NOT x) = NOT (R.rL x) := by
  apply UInt32.toNat_inj.mp
  have hNx : (NOT x).toNat / 2 = x.toNat / 2 := by rw [NOT_toNat_of]; split <;> omega
  have hNm : (NOT x).toNat % 2 = 1 - x.toNat % 2 := by rw [NOT_toNat_of]; split <;> omega
  rw [rL_toNat R ((KL_not R).mpr hx), hNx, hNm, NOT_toNat_of, rL_toNat R hx]
  split <;> omega

end RenMap


/-- The fields that compaction renames or recomputes, erased. -/
def stripRen (s : Solver) : Solver :=
  { s with asg := default, arena := default, watches := #[], flags := default, vars := 0, queue := {}, scores := {}, importLit := U32Vec.empty, importBits := ByteArray.empty, exportMap := U32Vec.empty, stats := default, size := 0, phaseBest := ByteArray.empty, phaseTarget := ByteArray.empty, frameDecision := ⟨ByteArray.mk (Array.replicate (4 * s.frameDecision.size) 0), s.frameDecision.size, by
    show 4 * s.frameDecision.size ≤ (Array.replicate (4 * s.frameDecision.size) (0:UInt8)).size; simp⟩, marks := ByteArray.empty, bestAssigned := 0, targetAssigned := 0, sweepSchedule := #[] }

/-- The arena of `b` is the arena of `a` with the literals of the chain clauses renamed. -/
structure ArenaRen (R : RenMap) (a b : Arena) : Prop where
  wsize : b.words.size = a.words.size
  chain : b.chain 0 b.sizeWards = a.chain 0 a.sizeWards
  cl : ∀ r ∈ a.chain 0 a.sizeWards, b.word0 r = a.word0 r ∧ b.searched r = a.searched r ∧ b.size r = a.size r ∧
    ∀ i < (a.size r).toNat, b.lit r i = R.rL (a.lit r i)
  kept : ∀ r ∈ a.chain 0 a.sizeWards, ∀ i < (a.size r).toNat, R.KA (a.lit r i)

/-- `b` is `a` renamed by `R`. -/
structure Ren (R : RenMap) (a b : Solver) : Prop where
  strip : stripRen b = stripRen a
  vars : a.vars.toNat = R.n ∧ b.vars.toNat = R.n'
  val : ∀ y : Lit, b.asg.values.get! y.toNat = if (IDX y).toNat < R.n' then a.asg.values.get! (R.sL y).toNat else 0
  lvl : ∀ v < R.n', b.asg.aLevel.get! v = a.asg.aLevel.get! (R.σ v)
  atrail : ∀ v < R.n', ¬ R.fx (R.σ v) → b.asg.aTrail.get! v = a.asg.aTrail.get! (R.σ v)
  bits : ∀ v < R.n', ¬ R.fx (R.σ v) → b.asg.aBits.get! v = a.asg.aBits.get! (R.σ v)
  bitsF : ∀ i : UInt32, b.asg.aBits.get! i.toNat = 0 ∨ ∃ j : UInt32, b.asg.aBits.get! i.toNat = a.asg.aBits.get! j.toNat
  reason : ∀ v < R.n', ¬ R.fx (R.σ v) →
    ((a.asg.aBits.get! (R.σ v) &&& ABits.binary != 0) = false → b.asg.aReason.get! v = a.asg.aReason.get! (R.σ v)) ∧
    ((a.asg.aBits.get! (R.σ v) &&& ABits.binary != 0) = true → asgF a.asg (R.σ v) = true →
      b.asg.aReason.get! v = R.M (a.asg.aReason.get! (R.σ v)))
  trail : b.trailL = a.trailL.map R.rL
  trailK : ∀ x ∈ a.trailL, R.KA x
  asz : 2 * R.n' ≤ b.asg.values.size ∧ R.n' ≤ b.asg.aLevel.size ∧ R.n' ≤ b.asg.aReason.size ∧ R.n' ≤ b.asg.aBits.size
  unassigned : b.asg.unassigned = a.asg.unassigned
  unflushed : b.asg.unflushed = a.asg.unflushed
  arena : ArenaRen R a.arena b.arena
  ent : ∀ y : Lit, b.entries y = if (IDX y).toNat < R.n' then (a.entries (R.sL y)).map (renE R.rL) else []
  entK : ∀ y : Lit, (IDX y).toNat < R.n' → ∀ e ∈ a.entries (R.sL y), match e with
    | .bin o => R.KA o
    | .large bl _ => R.KA bl
  words : ∀ l, WordsOK (b.watchesOf l).data.toList
  wsz : 2 * R.n' ≤ b.watches.size
  flags : ∀ v < R.n', actF b.flags v = actF a.flags (R.σ v) ∧ fxK b.flags v = fxK a.flags (R.σ v)
  fsize : R.n' ≤ b.flags.size
  fhi : ∀ v, R.n' ≤ v → fxK b.flags v = (false, false)
  vz : ∀ j, 2 * R.n' ≤ j → b.asg.values.get! j = 0
  ahi : ∀ v, R.n' ≤ v → actF b.flags v = false
  entA : ∀ x : Lit, ¬ R.KA x → a.entries x = []
  /-- the decisions of kept unfixed variables are renamed (`compact_frames`) -/
  fdec : ∀ L, 0 < L → L < a.frameDecision.size → R.KA (a.frameDecision.get! L) →
    b.frameDecision.get! L = R.rL (a.frameDecision.get! L)
  tsz : b.asg.aLevel.size ≤ b.asg.aTrail.size


/-- `Ren` without the arena. -/
structure RenX (R : RenMap) (a b : Solver) : Prop where
  strip : stripRen b = stripRen a
  vars : a.vars.toNat = R.n ∧ b.vars.toNat = R.n'
  val : ∀ y : Lit, b.asg.values.get! y.toNat = if (IDX y).toNat < R.n' then a.asg.values.get! (R.sL y).toNat else 0
  lvl : ∀ v < R.n', b.asg.aLevel.get! v = a.asg.aLevel.get! (R.σ v)
  atrail : ∀ v < R.n', ¬ R.fx (R.σ v) → b.asg.aTrail.get! v = a.asg.aTrail.get! (R.σ v)
  bits : ∀ v < R.n', ¬ R.fx (R.σ v) → b.asg.aBits.get! v = a.asg.aBits.get! (R.σ v)
  bitsF : ∀ i : UInt32, b.asg.aBits.get! i.toNat = 0 ∨ ∃ j : UInt32, b.asg.aBits.get! i.toNat = a.asg.aBits.get! j.toNat
  reason : ∀ v < R.n', ¬ R.fx (R.σ v) →
    ((a.asg.aBits.get! (R.σ v) &&& ABits.binary != 0) = false → b.asg.aReason.get! v = a.asg.aReason.get! (R.σ v)) ∧
    ((a.asg.aBits.get! (R.σ v) &&& ABits.binary != 0) = true → asgF a.asg (R.σ v) = true →
      b.asg.aReason.get! v = R.M (a.asg.aReason.get! (R.σ v)))
  trail : b.trailL = a.trailL.map R.rL
  trailK : ∀ x ∈ a.trailL, R.KA x
  asz : 2 * R.n' ≤ b.asg.values.size ∧ R.n' ≤ b.asg.aLevel.size ∧ R.n' ≤ b.asg.aReason.size ∧ R.n' ≤ b.asg.aBits.size
  unassigned : b.asg.unassigned = a.asg.unassigned
  unflushed : b.asg.unflushed = a.asg.unflushed
  ent : ∀ y : Lit, b.entries y = if (IDX y).toNat < R.n' then (a.entries (R.sL y)).map (renE R.rL) else []
  entK : ∀ y : Lit, (IDX y).toNat < R.n' → ∀ e ∈ a.entries (R.sL y), match e with
    | .bin o => R.KA o
    | .large bl _ => R.KA bl
  words : ∀ l, WordsOK (b.watchesOf l).data.toList
  wsz : 2 * R.n' ≤ b.watches.size
  flags : ∀ v < R.n', actF b.flags v = actF a.flags (R.σ v) ∧ fxK b.flags v = fxK a.flags (R.σ v)
  fsize : R.n' ≤ b.flags.size
  fhi : ∀ v, R.n' ≤ v → fxK b.flags v = (false, false)
  vz : ∀ j, 2 * R.n' ≤ j → b.asg.values.get! j = 0
  ahi : ∀ v, R.n' ≤ v → actF b.flags v = false
  entA : ∀ x : Lit, ¬ R.KA x → a.entries x = []
  /-- the decisions of kept unfixed variables are renamed (`compact_frames`) -/
  fdec : ∀ L, 0 < L → L < a.frameDecision.size → R.KA (a.frameDecision.get! L) →
    b.frameDecision.get! L = R.rL (a.frameDecision.get! L)
  tsz : b.asg.aLevel.size ≤ b.asg.aTrail.size

theorem Ren.toX {R : RenMap} {a b : Solver} (h : Ren R a b) : RenX R a b :=
  ⟨h.strip, h.vars, h.val, h.lvl, h.atrail, h.bits, h.bitsF, h.reason, h.trail, h.trailK, h.asz, h.unassigned, h.unflushed,
    h.ent, h.entK, h.words, h.wsz, h.flags, h.fsize, h.fhi, h.vz, h.ahi, h.entA, h.fdec, h.tsz⟩

theorem RenX.toRen {R : RenMap} {a b : Solver} (h : RenX R a b) (ha : ArenaRen R a.arena b.arena) : Ren R a b :=
  ⟨h.strip, h.vars, h.val, h.lvl, h.atrail, h.bits, h.bitsF, h.reason, h.trail, h.trailK, h.asz, h.unassigned, h.unflushed,
    ha, h.ent, h.entK, h.words, h.wsz, h.flags, h.fsize, h.fhi, h.vz, h.ahi, h.entA, h.fdec, h.tsz⟩

/-- `RenX` only depends on the non-arena fields. -/
theorem RenX.arena {R : RenMap} {a b : Solver} (h : RenX R a b) (A B : Arena) :
    RenX R { a with arena := A } { b with arena := B } :=
  ⟨h.strip, h.vars, h.val, h.lvl, h.atrail, h.bits, h.bitsF, h.reason, h.trail, h.trailK, h.asz, h.unassigned, h.unflushed,
    h.ent, h.entK, h.words, h.wsz, h.flags, h.fsize, h.fhi, h.vz, h.ahi, h.entA, h.fdec, h.tsz⟩

end Solver
end LeanKissat
