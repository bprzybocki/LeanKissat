import LeanKissat.Proofs.KittenDef

/-!
# Kitten proofs for definition extraction: the core names exported clauses

The original clauses of the kitten of `kissat_find_definition` are exported clauses (`KC`: the
clause with identifier `a` has the imported literals of the exported clause `ex a`); the API
functions keep this, and with the unsatisfiable core every external assignment falsifies the
exported clause (without its exception) of an identifier of the core (`defCore_falsified`).
-/

namespace LeanKissat
namespace Kitten

/-- The internal literal `x` is the external literal `e` for the exports `X` (`ImpLit` with the
  exports of a kitten). -/
def ImpX (X : Array UInt32) (x e : Nat) : Prop := x / 2 < X.size ∧ X[x / 2]!.toNat = e / 2 ∧ x % 2 = e % 2

/-- The original clause with identifier `a` is the exported clause `ex a` (literals and
  exception), one of the first `n`: every exported literal other than the exception is imported in
  it. -/
def Corr (X : Array UInt32) (n : Nat) (ex : Nat → Array UInt32 × UInt32) (a : UInt32) (P : Nat → Prop) : Prop :=
  a.toNat < n ∧ ∀ t, t < (ex a.toNat).1.size → (ex a.toNat).1[t]! ≠ (ex a.toNat).2 →
    ∃ x, P x ∧ ImpX X x (ex a.toNat).1[t]!.toNat

theorem Corr.mono {X X' : Array UInt32} {n n' : Nat} {ex : Nat → Array UInt32 × UInt32} {a : UInt32}
    {P : Nat → Prop} (h : Corr X n ex a P) (hX : ∀ v, v < X.size → X'[v]! = X[v]!) (hXs : X.size ≤ X'.size)
    (hn : n ≤ n') : Corr X' n' ex a P := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by omega, fun t ht hne => ?_⟩
  obtain ⟨x, hx, i1, i2, i3⟩ := h2 t ht hne
  exact ⟨x, hx, by omega, by rw [hX _ i1]; exact i2, i3⟩

/-- Adding the clause `ex n` with identifier `n`: the correspondence of the original clauses. -/
theorem OrigQ.corr_new {k r : Kitten} {id : UInt32} {elits : Array UInt32} {except : UInt32}
    {n : Nat} {ex : Nat → Array UInt32 × UInt32} (hN : NewP k id elits except r) (hid : id.toNat = n)
    (hex : ex n = (elits, except)) (hq : OrigQ (Corr k.exports n ex) k) :
    OrigQ (Corr r.exports (n + 1) ex) r := by
  obtain ⟨n1, -, -, n4, n5, n6⟩ := hN
  rcases n6 with e | ⟨K, hcl, haux, -, -, hall⟩
  · intro c hc hl
    have hc' : IsClK k c := by unfold IsClK at hc ⊢; rw [n1, e] at hc; exact hc
    rw [e] at hl ⊢
    exact (hq c hc' hl).mono n4 n5 (by omega)
  · intro c hc hl
    rcases (hcl c).mp hc with hc' | rfl
    · have hin : InCl r.klauses c = InCl k.klauses c := funext fun x => propext (K.lits c hc' x)
      rw [K.aux c hc', hin]
      exact (hq c hc' (by rw [← K.lbit c hc']; exact hl)).mono n4 n5 (by omega)
    · rw [haux]
      unfold Corr
      rw [hid, hex]
      exact ⟨by omega, fun t ht hne => hall t ht hne⟩

/-! ### The exported clauses through the core rounds -/

/-- Every original clause of `k` is one of the first `n` exported clauses `ex` (for the exports
  of `k`). -/
def KC (n : Nat) (ex : Nat → Array UInt32 × UInt32) (k : Kitten) : Prop := OrigQ (Corr k.exports n ex) k

theorem KC.setTicks {n : Nat} {ex : Nat → Array UInt32 × UInt32} {k : Kitten} (h : KC n ex k) (d : UInt64) :
    KC n ex (k.kittenSetTicksLimit d) := by
  have e := (kittenSetTicksLimit_fields k d).2.2.1
  unfold KC; rw [e]; exact OrigQ.kittenSetTicksLimit d h

theorem KC.solve {n : Nat} {ex : Nat → Array UInt32 × UInt32} {k : Kitten} (hq : KC n ex k) (h : DK k)
    (hs : k.status = 0) (h20 : (k.kittenSolve h.inv).1 = 20) : KC n ex (k.kittenSolve h.inv).2 := by
  have F := kittenSolve_kfr k h.inv hs h.asm
  have hav := F.av
  simp only [AV, Prod.mk.injEq] at hav
  have hf := (kittenSolve_sem k h.inv h.sem).2.2.1 (by rw [h20]; decide)
  unfold KC; rw [hav.2.1]
  exact OrigQ.kittenSolve h.inv h.sem hs h.asm hq hf

theorem KC.core {n : Nat} {ex : Nat → Array UInt32 × UInt32} {k : Kitten} (hq : KC n ex k) (h : DK k)
    (hs : k.status = 20) : KC n ex (k.kittenComputeClausalCore h.inv ⟨hs, h.ant⟩).2.2 := by
  have hf : k.outOfResources = false := h.inv.1.status_flag (by rw [hs]; decide)
  have Fr := computeClausalCore_frame h.inv (h.sem hf) ⟨hs, h.ant⟩ (h.inv.accCore ⟨hs, h.ant⟩)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, f14, -⟩ := Fr
  have e : (k.kittenComputeClausalCore h.inv ⟨hs, h.ant⟩).2.2.exports = k.exports := f14
  unfold KC; rw [e]
  exact OrigQ.kittenComputeClausalCore h.inv h.sem ⟨hs, h.ant⟩ hq

theorem KC.shrink {n : Nat} {ex : Nat → Array UInt32 × UInt32} {k : Kitten} (hq : KC n ex k) (h : DK k)
    (hs : k.status = 21 ∧ k.inconsistent ≠ INVALID ∧
      (k.isLearned k.inconsistent.toNat ∨ k.ksize k.inconsistent.toNat ≠ 0 ∨ k.inconsistent = 0)) :
    KC n ex (k.kittenShrinkToClausalCore hs) := by
  have hf : k.outOfResources = false := h.inv.1.status_flag (by rw [hs.1]; decide)
  have K := kittenShrinkToClausalCore_keeps h.inv (h.sem hf) hs
  obtain ⟨-, -, -, k4, -⟩ := K
  unfold KC; rw [k4]
  exact OrigQ.kittenShrinkToClausalCore h.inv (h.sem hf) hs hq

theorem KC.shuffle {n : Nat} {ex : Nat → Array UInt32 × UInt32} {k : Kitten} (hq : KC n ex k)
    (hs : k.status = 0) : KC n ex (k.kittenShuffleClauses hs) := by
  have e := (kittenShuffleClauses_arena k hs).2.2.1
  unfold KC; rw [e]; exact OrigQ.kittenShuffleClauses hs hq

theorem KC.setKissat {n : Nat} {ex : Nat → Array UInt32 × UInt32} {k : Kitten} (hq : KC n ex k)
    (e : Embedding) : KC n ex { k with kissat := e } := fun c hc hl => hq c hc hl

/-- After a core computation (from status 20), the core clauses are unsatisfiable. -/
theorem DK.core_unsat {k : Kitten} (h : DK k) (hs : k.status = 20) :
    ∀ M, (∀ c ∈ coreRefs (k.kittenComputeClausalCore h.inv ⟨hs, h.ant⟩).2.2,
      SatC M (k.kittenComputeClausalCore h.inv ⟨hs, h.ant⟩).2.2.klauses c) → False := by
  have hinc := (h.core hs).2.2
  obtain ⟨-, -, -, -, -, -, hc⟩ := kittenComputeClausalCore_sem k h.inv h.sem ⟨hs, h.ant⟩
  exact fun M hM => (hc M hM).1 hinc

/-- Every external assignment `E` falsifies the exported clause (without its exception) of an
  identifier of the core, if the core clauses are unsatisfiable. -/
theorem defCore_falsified {n : Nat} {ex : Nat → Array UInt32 × UInt32} {k : Kitten}
    (hcore : ∀ M, (∀ c ∈ coreRefs k, SatC M k.klauses c) → False) (hq : KC n ex k) (E : Nat → Bool) :
    ∃ id ∈ coreIds k, id.toNat < n ∧ ∀ t, t < (ex id.toNat).1.size → (ex id.toNat).1[t]! ≠ (ex id.toNat).2 →
      ¬ LitT E (ex id.toNat).1[t]!.toNat := by
  apply Classical.byContradiction
  intro hno
  apply hcore (intOf k E)
  intro c hc
  have hid : k.klauses[c]! ∈ coreIds k := List.mem_map_of_mem hc
  unfold coreRefs at hc
  obtain ⟨hc1, hc2⟩ := List.mem_filter.mp hc
  have hl : LBit k.klauses c = false := by
    cases e : LBit k.klauses c
    · rfl
    · rw [e] at hc2; simp at hc2
  obtain ⟨hlt, hall⟩ := hq c hc1 hl
  have hex : ∃ t, t < (ex k.klauses[c]!.toNat).1.size ∧ (ex k.klauses[c]!.toNat).1[t]! ≠ (ex k.klauses[c]!.toNat).2 ∧
      LitT E (ex k.klauses[c]!.toNat).1[t]!.toNat := by
    apply Classical.byContradiction
    intro hn
    exact hno ⟨_, hid, hlt, fun t ht hne hT => hn ⟨t, ht, hne, hT⟩⟩
  obtain ⟨t, ht, hne, hT⟩ := hex
  obtain ⟨x, hx, hi⟩ := hall t ht hne
  exact (satC_iff _ _ _).mpr ⟨x, hx, ((show ImpLit k x _ from hi).litT E).mpr hT⟩

end Kitten
end LeanKissat
