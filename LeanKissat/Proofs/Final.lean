import LeanKissat.Proofs.SearchTop

/-!
# From the search invariants to models and refutations of the input CNF

CNF variable `v` is the external variable `v + 1`. The solver imports it as an internal variable;
`cnfLit s l` is the internal literal of the CNF literal `l` under the import map of `s`, and
`impLit ι l` the internal literal for a fixed map `ι` (`Agree ι s` relates the two). `PhiF ι F`
is the set of assignments of the internal variables satisfying `F` through `ι`.
-/

namespace LeanKissat
namespace Solver
open Std.Sat

/-- The internal literal of a CNF literal for the import map `ι`. -/
def impLit (ι : Nat → Nat) (l : Literal Nat) : Lit :=
  if l.2 then LIT (UInt32.ofNat (ι l.1)) else NOT (LIT (UInt32.ofNat (ι l.1)))

/-- The models of `F` as assignments of the internal variables. -/
def PhiF (ι : Nat → Nat) (F : CNF Nat) (β : Nat → Bool) : Prop :=
  ∀ c ∈ F.clauses.toList, ∃ l ∈ c.literals, litVal β (impLit ι l) = true

/-- The import map of `s` on CNF variables. -/
def mapOf (s : Solver) (v : Nat) : Nat := (IDX (s.importLit.get! (v + 1))).toNat

/-- The imported variables of `s` are mapped by `ι`. -/
def Agree (ι : Nat → Nat) (s : Solver) : Prop :=
  ∀ v, s.Imported (v + 1) → s.importLit.get! (v + 1) = LIT (UInt32.ofNat (ι v))

theorem agree_mapOf {s : Solver} (h : ImportOKS s) : Agree s.mapOf s := by
  intro v hi
  obtain ⟨_, h2, h3, _⟩ := h.1 _ hi
  unfold mapOf
  rw [show UInt32.ofNat (IDX (s.importLit.get! (v + 1))).toNat = IDX (s.importLit.get! (v + 1)) by simp]
  exact h3

theorem cnfLit_of_agree {ι : Nat → Nat} {s : Solver} (h : Agree ι s) {l : Literal Nat} (hi : s.Imported (l.1 + 1)) :
    s.cnfLit l = impLit ι l := by
  unfold cnfLit impLit; rw [h _ hi]

/-- Coverage of the input clauses by the irredundant database. -/
def CoveredI (s : Solver) (F : CNF Nat) : Prop :=
  ∀ c ∈ F.clauses.toList,
    (∃ v, (v, true) ∈ c.literals ∧ (v, false) ∈ c.literals) ∨
    (∃ l ∈ c.literals, s.RootTrue (s.cnfLit l)) ∨
    (∃ d, s.InIrrDB d ∧ ∀ x ∈ d, (∃ l ∈ c.literals, x = s.cnfLit l) ∨ s.RootFalse x)

theorem IDX_impLit (ι : Nat → Nat) (l : Literal Nat) (h : ι l.1 < 2 ^ 31) : (IDX (impLit ι l)).toNat = ι l.1 := by
  unfold impLit
  have : (UInt32.ofNat (ι l.1)).toNat = ι l.1 := by simp; omega
  split
  · rw [IDX_LIT_toNat _ (by rw [this]; exact h), this]
  · rw [IDX_NOT, IDX_LIT_toNat _ (by rw [this]; exact h), this]

theorem sign_LIT (x : UInt32) : (LIT x &&& 1 != 0) = false := by
  unfold LIT; simp only [bne_eq_false_iff_eq]; bv_k

theorem litVal_impLit (β : Nat → Bool) (ι : Nat → Nat) (l : Literal Nat) (h : ι l.1 < 2 ^ 31) :
    litVal β (impLit ι l) = (β (ι l.1) == l.2) := by
  have hi := IDX_impLit ι l h
  unfold litVal; rw [hi]
  unfold impLit
  cases hb : l.2
  · simp only [Bool.false_eq_true, ite_false]; rw [sign_NOT, sign_LIT]; cases β (ι l.1) <;> rfl
  · simp only [ite_true]; rw [sign_LIT]; cases β (ι l.1) <;> rfl

/-- A refutation of `PhiF ι F` refutes `F` when `ι` is injective on the variables of `F`. -/
theorem unsat_of_phiF {F : CNF Nat} {ι : Nat → Nat} (hF : ∀ c ∈ F.clauses.toList, ∀ l ∈ c.literals, ι l.1 < 2 ^ 31)
    (hinj : ∀ c ∈ F.clauses.toList, ∀ l ∈ c.literals, ∀ c' ∈ F.clauses.toList, ∀ l' ∈ c'.literals,
      ι l.1 = ι l'.1 → l.1 = l'.1)
    (h : ¬ ∃ β, PhiF ι F β) : F.Unsat := by
  classical
  intro a
  cases he : CNF.eval a F
  · rfl
  · exfalso; apply h
    let β : Nat → Bool := fun i =>
      Decidable.decide (∃ c ∈ F.clauses.toList, ∃ l ∈ c.literals, ι l.1 = i ∧ a l.1 = true)
    have hβ : ∀ c ∈ F.clauses.toList, ∀ l ∈ c.literals, β (ι l.1) = a l.1 := by
      intro c hc l hl
      cases ha : a l.1
      · simp only [β, decide_eq_false_iff_not]
        rintro ⟨c', hc', l', hl', e, ha'⟩
        rw [hinj c' hc' l' hl' c hc l hl e, ha] at ha'; exact absurd ha' (by simp)
      · simp only [β, decide_eq_true_eq]; exact ⟨c, hc, l, hl, rfl, ha⟩
    refine ⟨β, fun c hc => ?_⟩
    have hs : CNF.Sat a F := he
    rw [CNF.sat_iff_all_mem_sat] at hs
    have hcs := hs c (by simpa [CNF.Internal.mem_iff] using hc)
    rw [CNF.Clause.sat_iff_exists_mem_eq] at hcs
    obtain ⟨l, hl, hal⟩ := hcs
    refine ⟨l, hl, ?_⟩
    rw [litVal_impLit β ι l (hF c hc l hl), hβ c hc l hl, hal]; simp

/-- With `unassigned = 0` every variable that is not never-activated is assigned. -/
theorem assigned_of_complete {Φ : (Nat → Bool) → Prop} {t : Solver} (hs : SInv Φ t) (ha : ActInv t)
    (hu : t.asg.unassigned = 0) {l : Lit} (hv : t.ValidLit l)
    (hN : nvF t.flags t.asg (IDX l).toNat = false) : t.IsTrue l ∨ t.IsFalse l := by
  have hc := ha.core.count
  rw [hu] at hc; simp only [UInt32.toNat_zero, Nat.zero_add] at hc
  have hv' : (IDX l).toNat < t.vars.toNat := hv
  have h2 : asgF t.asg (IDX l).toNat = true := by
    cases e : asgF t.asg (IDX l).toNat
    · have := countP_disj_lt (asgF t.asg) (nvF t.flags t.asg) (asgF_nvF t.flags t.asg) _ e hN _ hv'
      unfold cntAF cntNF at hc; omega
    · rfl
  unfold asgF at h2
  simp only [bne_iff_ne, ne_eq] at h2
  have hcore := hs.core
  have hdom := hcore.domain (2 * (IDX l).toNat)
  -- the positive literal of the variable is assigned
  have hpos : t.IsTrue (LIT (IDX l)) ∨ t.IsFalse (LIT (IDX l)) := by
    have e : (LIT (IDX l)).toNat = 2 * (IDX l).toNat := by
      unfold LIT; rw [UInt32.toNat_shiftLeft]; have := hs.ws.varsBound; simp; omega
    unfold IsTrue IsFalse; rw [e]
    rcases hdom with h0 | h0 | h0
    · exact absurd h0 h2
    · exact Or.inl h0
    · exact Or.inr h0
  rcases (IDX_eq_iff l (LIT (IDX l))).mp (by
    rw [show IDX (LIT (IDX l)) = IDX l from UInt32.toNat_inj.mp (IDX_LIT_toNat _ (by
      have := hs.ws.varsBound; omega))]) with e | e
  · rw [e]; exact hpos
  · rw [e]
    rcases hpos with h' | h'
    · right; exact (hcore.valCons _).1.mp h'
    · left; have := (hcore.valCons (NOT (LIT (IDX l)))).1; rw [NOT_NOT] at this; exact this.mpr h'

/-- Database literals are valid. -/
theorem db_valid {Φ : (Nat → Bool) → Prop} {t : Solver} (hs : SInv Φ t) {c : List Lit}
    (hc : t.InDB c) {l : Lit} (hl : l ∈ c) : t.ValidLit l := by
  rcases (inDB_iff _ c).mp hc with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
  · exact (hs.ws.live r hr).2.2.2.2.2.2 l hl
  · obtain ⟨_, ha, hb, _⟩ := hs.ws.bin a b hab
    simp at hl; rcases hl with rfl | rfl
    · exact ha
    · exact hb

/-- With `unassigned = 0` every database literal is assigned (variables that were never
  activated may stay unassigned). -/
theorem dbAssigned_of_complete {Φ : (Nat → Bool) → Prop} {t : Solver} (hs : SInv Φ t) (ha : ActInv t)
    (hu : t.asg.unassigned = 0) : DBAssigned t := by
  intro c hc l hl
  have hv := db_valid hs hc hl
  exact assigned_of_complete hs ha hu hv (ha.nv hc hl hv)

theorem dbLen_of_sinv {Φ : (Nat → Bool) → Prop} {t : Solver} (hs : SInv Φ t) : DBLen t := by
  intro c hc
  rcases (inDB_iff _ c).mp hc with ⟨r, hr, rfl⟩ | ⟨a, b, _, rfl⟩
  · have := (hs.ws.live r hr).1; rw [Arena.length_litsL]; omega
  · simp

/-- The reported model agrees with the internal assignment. -/
theorem modelOf_of_true {Φ : (Nat → Bool) → Prop} {t : Solver} (hs : SInv Φ t) (himp : ImportOK t)
    {l : Literal Nat} (hi : t.Imported (l.1 + 1)) (ht : t.IsTrue (t.cnfLit l)) : modelOf t l.1 = l.2 := by
  obtain ⟨hsz, _, e3⟩ := himp.1 _ hi
  have hcore := hs.core
  unfold modelOf valueOf
  have hn : ((l.1 : Int) + 1).natAbs = l.1 + 1 := by omega
  rw [hn]
  have c1 : ¬ (l.1 + 1 ≥ t.importLit.size) := by omega
  have c2 : (t.importBits.get! (l.1 + 1) &&& ImportBits.imported == 0) = false := by
    have : (t.importBits.get! (l.1 + 1) &&& ImportBits.imported) ≠ 0 := hi
    simpa using this
  have c3 : (t.importBits.get! (l.1 + 1) &&& ImportBits.eliminated != 0) = false := by simp [e3]
  have hpos : ¬ ((l.1 : Int) + 1 < 0) := by omega
  simp only [c1, c2, c3, hpos, ite_false, Bool.false_eq_true]
  unfold cnfLit at ht
  generalize t.importLit.get! (l.1 + 1) = x at ht ⊢
  cases hb : l.2
  · rw [hb] at ht; simp only [Bool.false_eq_true, ite_false] at ht
    have hf : t.IsFalse x := by
      have := (hcore.valCons (NOT x)).1.mp ht; rwa [NOT_NOT] at this
    unfold IsFalse at hf
    simp only [value, hf, VAL_FALSE, vFalse]
    simp; omega
  · rw [hb] at ht; simp only [ite_true] at ht
    unfold IsTrue at ht
    simp only [value, ht, VAL_TRUE, vFalse]
    simp

/-- The coverage of the input after the import, in terms of root-true literals. -/
theorem covS_of_coveredI {Φ : (Nat → Bool) → Prop} {F : CNF Nat} {s0 : Solver} (h0 : SInv Φ s0)
    (hcov : CoveredI s0 F) (hall : ∀ c ∈ F.clauses.toList, ∀ l ∈ c.literals, s0.Imported (l.1 + 1)) :
    CovS F s0 := by
  intro c hc
  have rt : ∀ x, s0.RootFalse x → s0.RootTrue (NOT x) := fun x hf =>
    ⟨by have := (h0.core.valCons (NOT x)).1; rw [NOT_NOT] at this; exact this.mpr hf.1,
      by rw [h0.core.lvlVar]; exact hf.2⟩
  rcases hcov c hc with h1 | ⟨l, hl, hr⟩ | ⟨d, hd, hsub⟩
  · exact Or.inl h1
  · exact Or.inr fun τ hτ => ⟨l, hl, hall c hc l hl, hτ.roots _ hr⟩
  · refine Or.inr fun τ hτ => ?_
    obtain ⟨x, hx, htx⟩ := hτ.irr d hd
    rcases hsub x hx with ⟨l, hl, e⟩ | hf
    · exact ⟨l, hl, hall c hc l hl, by rw [← e]; exact htx⟩
    · have := hτ.roots _ (rt x hf); rw [hτ.neg, htx] at this; simp at this

/-- The model value of a CNF literal whose imported internal literal is unassigned. -/
theorem modelOf_of_unassigned {t : Solver} (himp : ImportOK t) {l : Literal Nat}
    (hi : t.Imported (l.1 + 1)) (hv : t.value (t.importLit.get! (l.1 + 1)) = 0) : modelOf t l.1 = false := by
  obtain ⟨hsz, _, e3⟩ := himp.1 _ hi
  unfold modelOf valueOf
  have hn : ((l.1 : Int) + 1).natAbs = l.1 + 1 := by omega
  rw [hn]
  have c1 : ¬ (l.1 + 1 ≥ t.importLit.size) := by omega
  have c2 : (t.importBits.get! (l.1 + 1) &&& ImportBits.imported == 0) = false := by
    have : (t.importBits.get! (l.1 + 1) &&& ImportBits.imported) ≠ 0 := hi
    simpa using this
  have c3 : (t.importBits.get! (l.1 + 1) &&& ImportBits.eliminated != 0) = false := by simp [e3]
  simp only [c1, c2, c3, ite_false, Bool.false_eq_true, hv]
  simp

/-- The assignment read off a state: assigned literals by their value, unassigned positive
  literals false. -/
def tauOf (t : Solver) (x : Lit) : Bool :=
  if t.asg.values.get! x.toNat == VAL_TRUE then true
  else if t.asg.values.get! (NOT x).toNat == VAL_TRUE then false else NEGATED x

theorem tauOf_true {t : Solver} {x : Lit} (h : t.IsTrue x) : tauOf t x = true := by
  unfold tauOf IsTrue at *; simp [h]

theorem tauOf_neg {t : Solver} (hvc : ValCons t) (x : Lit) : tauOf t (NOT x) = !tauOf t x := by
  have hb : ∀ y : Lit, (t.asg.values.get! y.toNat == VAL_TRUE) = true ↔ t.IsTrue y := fun y => by
    unfold IsTrue; simp
  unfold tauOf
  rw [NOT_NOT]
  cases h1 : (t.asg.values.get! x.toNat == VAL_TRUE) <;> cases h2 : (t.asg.values.get! (NOT x).toNat == VAL_TRUE)
  · simp only [Bool.false_eq_true, ite_false]
    exact NEGATED_NOT' x
  · simp
  · simp
  · exfalso
    have a1 := (hb x).mp h1
    have a2 := (hvc (NOT x)).1.mp ((hb _).mp h2)
    rw [NOT_NOT] at a2
    exact (hvc x).2 ⟨a1, a2⟩

/-- A satisfying end state yields a model of every covered input. -/
theorem sat_final {Φ : (Nat → Bool) → Prop} {F : CNF Nat} {s0 t : Solver} (h : SATState Φ s0 t)
    (hcov : CovS F s0) : F.Sat (modelOf t) := by
  have hcv := h.cov F hcov
  rw [CNF.sat_iff_all_mem_sat]
  intro c hcF
  have hc : c ∈ F.clauses.toList := by simpa [CNF.Internal.mem_iff] using hcF
  rw [CNF.Clause.sat_iff_exists_mem_eq]
  have ht := h.inv
  have hcore := ht.core
  have hτ : TauOK t (tauOf t) := by
    refine ⟨tauOf_neg hcore.valCons, fun d hd => ?_, fun x hx => tauOf_true hx.1⟩
    obtain ⟨x, hx, hxt⟩ := db_satisfied hcore.valCons hcore.trueOnTrail hcore.lvlVar h.prop h.invS
      (dbAssigned_of_complete ht h.act h.unassigned) (dbLen_of_sinv ht) (InDB_of_InIrrDB hd)
    exact ⟨x, hx, tauOf_true hxt⟩
  rcases hcv c hc with ⟨v, hp, hn⟩ | h2
  · by_cases hm : modelOf t v = true
    · exact ⟨(v, true), hp, hm⟩
    · exact ⟨(v, false), hn, by simpa using hm⟩
  · obtain ⟨l, hl, hi, hτl⟩ := h2 _ hτ
    by_cases htl : t.IsTrue (t.cnfLit l)
    · exact ⟨l, hl, modelOf_of_true ht h.imp hi htl⟩
    · have hnt : ¬ t.IsTrue (NOT (t.cnfLit l)) := by
        intro hn; unfold tauOf at hτl
        have : (t.asg.values.get! (NOT (t.cnfLit l)).toNat == VAL_TRUE) = true := by unfold IsTrue at hn; simp [hn]
        have h0 : (t.asg.values.get! (t.cnfLit l).toNat == VAL_TRUE) = false := by
          unfold IsTrue at htl; simpa using htl
        rw [h0, this] at hτl; simp at hτl
      have hneg : NEGATED (t.cnfLit l) = true := by
        unfold tauOf at hτl
        have h0 : (t.asg.values.get! (t.cnfLit l).toNat == VAL_TRUE) = false := by
          unfold IsTrue at htl; simpa using htl
        have h1 : (t.asg.values.get! (NOT (t.cnfLit l)).toNat == VAL_TRUE) = false := by
          unfold IsTrue at hnt; simpa using hnt
        rw [h0, h1] at hτl; simpa using hτl
      have hunI : ¬ t.IsTrue (t.importLit.get! (l.1 + 1)) ∧ ¬ t.IsTrue (NOT (t.importLit.get! (l.1 + 1))) := by
        unfold cnfLit at htl hnt
        cases e2 : l.2
        · rw [e2] at htl hnt; simp only [Bool.false_eq_true, ite_false] at htl hnt
          rw [NOT_NOT] at hnt; exact ⟨hnt, htl⟩
        · rw [e2] at htl hnt; simp only [ite_true] at htl hnt; exact ⟨htl, hnt⟩
      have hpos := importLit_pos hcore h.act.units hi hunI
      have hl2 : l.2 = false := by
        unfold cnfLit at hneg
        cases e2 : l.2
        · rfl
        · rw [e2] at hneg; simp only [ite_true] at hneg; rw [hpos] at hneg; simp at hneg
      have hv0 : t.value (t.importLit.get! (l.1 + 1)) = 0 := by
        rcases hcore.domain (t.importLit.get! (l.1 + 1)).toNat with e | e | e
        · exact e
        · exact absurd e hunI.1
        · exfalso; apply hunI.2
          have := (hcore.valCons (NOT (t.importLit.get! (l.1 + 1)))).1.mpr (by rw [NOT_NOT]; exact e)
          exact this
      exact ⟨l, hl, by rw [hl2]; exact modelOf_of_unassigned h.imp hi hv0⟩

end Solver
end LeanKissat
