import LeanKissat.Proofs.Active

/-!
# The external unit literals

`UnitsOK s`: the invariant on `solver->units`, the external literals pushed by
`kissat_mark_fixed_literal`, that compaction needs to remap the import map (`compact_units`).
`UnitsOK.step`: a step that may fix one literal (an assignment at level 0) preserves it.
-/

namespace LeanKissat
namespace Solver

/-- External index `e` has the `imported` bit (it may be eliminated). -/
def ImpBit (s : Solver) (e : Nat) : Prop := (s.importBits.get! e &&& ImportBits.imported) ≠ 0

/-- External index `e` is imported and not eliminated: it maps to an internal literal. -/
def Imported (s : Solver) (e : Nat) : Prop :=
  (s.importBits.get! e &&& ImportBits.imported) ≠ 0 ∧ (s.importBits.get! e &&& ImportBits.eliminated) = 0

/-- External index `e` is imported and eliminated. -/
def ElimImp (s : Solver) (e : Nat) : Prop :=
  (s.importBits.get! e &&& ImportBits.imported) ≠ 0 ∧ (s.importBits.get! e &&& ImportBits.eliminated) ≠ 0

/-- The export map inverts the import map on the internal variables: every internal variable
  `v` is the import of the external variable `exportMap[v]`, unless that external variable is
  eliminated. -/
def ExportOK (s : Solver) : Prop :=
  ∀ v < s.vars.toNat, 0 < (s.exportMap.get! v).toNat ∧ (s.ElimImp (s.exportMap.get! v).toNat ∨
    s.Imported (s.exportMap.get! v).toNat ∧ s.importLit.get! (s.exportMap.get! v).toNat = LIT (UInt32.ofNat v))

theorem ExportOK.live {s : Solver} (h : ExportOK s) {v : Nat} (hv : v < s.vars.toNat)
    (hne : ¬ s.ElimImp (s.exportMap.get! v).toNat) :
    s.Imported (s.exportMap.get! v).toNat ∧ s.importLit.get! (s.exportMap.get! v).toNat = LIT (UInt32.ofNat v) := by
  rcases (h v hv).2 with h' | h'
  · exact absurd h' hne
  · exact h'

theorem not_elimImp_of_imported {s : Solver} {e : Nat} (h : s.Imported e) : ¬ s.ElimImp e :=
  fun h' => h'.2 h.2

/-- The import of an internal variable exporting a live external variable. -/
theorem ExportOK.lit {s : Solver} (h : ExportOK s) {v : Nat} (hv : v < s.vars.toNat)
    (hi : s.Imported (s.exportMap.get! v).toNat) :
    s.importLit.get! (s.exportMap.get! v).toNat = LIT (UInt32.ofNat v) :=
  (h.live hv (not_elimImp_of_imported hi)).2

theorem ExportOK.congr {s t : Solver} (h1 : t.importLit = s.importLit) (h2 : t.importBits = s.importBits)
    (h3 : t.exportMap = s.exportMap) (h4 : t.vars = s.vars) (h : ExportOK s) : ExportOK t := by
  unfold ExportOK Imported ElimImp at *; rw [h1, h2, h3, h4]; exact h

/-- An internal variable is eliminated exactly if its external variable is eliminated. -/
def ElimLink (s : Solver) : Prop :=
  ∀ v < s.vars.toNat, elimF s.flags v = true ↔ s.ElimImp (s.exportMap.get! v).toNat

theorem ElimLink.of_eqs {s t : Solver} (h : ElimLink s) (hx : ∀ v, elimF t.flags v = elimF s.flags v)
    (he : t.exportMap = s.exportMap) (hb : t.importBits = s.importBits) (hv : t.vars = s.vars) : ElimLink t := by
  intro v hv'
  rw [hv] at hv'
  rw [hx, he]
  unfold ElimImp; rw [hb]; exact h v hv'

theorem ElimLink.of_ukey {s t : Solver} (h : ElimLink s) (hx : fxS t.flags = fxS s.flags)
    (hk : unitsKey t = unitsKey s) (hv : t.vars = s.vars) : ElimLink t := by
  obtain ⟨-, -, h3, h4, -⟩ := unitsKey_parts hk
  exact h.of_eqs (fxK_elim (fxS_fxK hx)) h4 h3 hv

/-- The external unit literals: the export map inverts the import map, the variables of the
  units are imported and their internal literals are true at the root, every imported external
  variable is exported by an unfixed internal variable or is a unit (compaction maps the units to
  the one remaining fixed variable), the imported external variables fit into `int`, and the export
  map has one entry per variable (C asserts it in `compact_export`). -/
def UnitsOK (s : Solver) : Prop :=
  ExportOK s ∧
  (∀ i < s.units.size, s.Imported (u32ToInt (s.units.get! i)).natAbs ∧
    s.RootTrue (s.intLit (u32ToInt (s.units.get! i)))) ∧
  (∀ e, s.Imported e → (∃ x < s.vars.toNat, (s.exportMap.get! x).toNat = e ∧ fixF s.flags x = false) ∨
    ∃ i < s.units.size, (u32ToInt (s.units.get! i)).natAbs = e) ∧
  (∀ e, s.Imported e → e < 2 ^ 31) ∧
  s.exportMap.size = s.vars.toNat ∧ ElimLink s

theorem rootTrue_congr {s t : Solver} (h : t.asg = s.asg) (l : Lit) : t.RootTrue l ↔ s.RootTrue l := by
  unfold RootTrue IsTrue lvl; rw [h]

/-- `UnitsOK` is preserved when the units and the import data stay, the fixed variables stay
  and root-true literals stay root-true. -/
theorem UnitsOK.mono {s t : Solver} (h : UnitsOK s) (h1 : t.units = s.units) (h2 : t.importLit = s.importLit)
    (h3 : t.importBits = s.importBits) (h4 : t.exportMap = s.exportMap) (h5 : t.vars = s.vars)
    (h6 : ∀ x, fxK t.flags x = fxK s.flags x) (h7 : ∀ l, s.RootTrue l → t.RootTrue l) : UnitsOK t := by
  obtain ⟨u0, u1, u2, u3, u4, u5⟩ := h
  have hI : ∀ e, t.Imported e ↔ s.Imported e := fun e => by unfold Imported; rw [h3]
  have hIL : ∀ e, t.intLit e = s.intLit e := fun e => by unfold intLit; rw [h2]
  have h6' : ∀ x, fixF t.flags x = fixF s.flags x := fun x => fxK_fixP (h6 x)
  refine ⟨u0.congr h2 h3 h4 h5, fun i hi => ?_, fun e he => ?_, fun e he => u3 e ((hI e).mp he),
    by rw [h4, h5]; exact u4, u5.of_eqs (fun x => fxK_elimP (h6 x)) h4 h3 h5⟩
  · rw [h1] at hi ⊢; rw [hI, hIL]; exact ⟨(u1 i hi).1, h7 _ (u1 i hi).2⟩
  · rw [h1, h4, h5]; simp only [h6']; exact u2 e ((hI e).mp he)

/-- `UnitsOK` only depends on the activity key. -/
theorem UnitsOK.of_key {s t : Solver} (hk : actKey t = actKey s) (h : UnitsOK s) : UnitsOK t := by
  obtain ⟨-, hv, -, hl, hn, -⟩ := actKey_parts hk
  obtain ⟨u1, u2, u3, u4, -⟩ := unitsKey_parts (actKey_ukey hk)
  exact h.mono u1 u2 u3 u4 hn (congrFun (fxS_fxK (actKey_fxS hk)))
    (fun l hr => by unfold RootTrue IsTrue lvl at *; rw [hv, hl]; exact hr)

theorem UnitsOK.of_ukey {s t : Solver} (hk : unitsKey t = unitsKey s) (hv : t.vars = s.vars)
    (hf : fxS t.flags = fxS s.flags) (hr : ∀ l, s.RootTrue l → t.RootTrue l) (h : UnitsOK s) : UnitsOK t := by
  obtain ⟨u1, u2, u3, u4, -⟩ := unitsKey_parts hk
  exact h.mono u1 u2 u3 u4 hv (congrFun (fxS_fxK hf)) hr

theorem UnitsOK.congr {s t : Solver} (h1 : t.units = s.units) (h2 : t.importLit = s.importLit)
    (h3 : t.importBits = s.importBits) (h4 : t.exportMap = s.exportMap) (h5 : t.vars = s.vars)
    (h6 : t.asg = s.asg) (h7 : ∀ x, fxK t.flags x = fxK s.flags x) (h : UnitsOK s) : UnitsOK t :=
  h.mono h1 h2 h3 h4 h5 h7 (fun l hl => (rootTrue_congr h6 l).mpr hl)

theorem u32ToInt_intToU32 {i : Int} (h1 : -2^31 ≤ i) (h2 : i < 2^31) : u32ToInt (intToU32 i) = i := by
  unfold u32ToInt intToU32
  rw [Int32.toInt32_toUInt32]
  exact Int32.toInt_ofInt_of_le h1 h2

theorem lit_of_idx (x : Lit) : (if NEGATED x then NOT (LIT (IDX x)) else LIT (IDX x)) = x := by
  unfold NEGATED NOT LIT IDX
  split
  · next h => simp at h; bv_k
  · next h => simp at h; bv_k

/-- The external literal of `x` maps back to `x`. -/
theorem exportLiteral_spec {s : Solver} (hE : ExportOK s) (hB : ∀ e, s.Imported e → e < 2 ^ 31) {x : Lit}
    (hx : (IDX x).toNat < s.vars.toNat) (hnel : ¬ s.ElimImp (s.exportMap.get! (IDX x).toNat).toNat) :
    u32ToInt (intToU32 (s.exportLiteral x)) = s.exportLiteral x ∧
    (s.exportLiteral x).natAbs = (s.exportMap.get! (IDX x).toNat).toNat ∧
    s.Imported (s.exportLiteral x).natAbs ∧ s.intLit (s.exportLiteral x) = x := by
  have e1 := (hE _ hx).1
  obtain ⟨e2, e3⟩ := hE.live hx hnel
  have hb := hB _ e2
  have hne : (s.exportMap.get! (IDX x).toNat == 0) = false := by
    simp only [beq_eq_false_iff_ne]; intro h; rw [h] at e1; simp at e1
  have hab : (s.exportLiteral x).natAbs = (s.exportMap.get! (IDX x).toNat).toNat := by
    unfold exportLiteral; simp only [hne, Bool.false_eq_true, ite_false]; split <;> simp
  refine ⟨u32ToInt_intToU32 ?_ ?_, hab, by rw [hab]; exact e2, ?_⟩
  · unfold exportLiteral; simp only [hne, Bool.false_eq_true, ite_false]; split <;> omega
  · unfold exportLiteral; simp only [hne, Bool.false_eq_true, ite_false]; split <;> omega
  · unfold intLit; dsimp only; rw [hab, e3, UInt32.ofNat_toNat]
    unfold exportLiteral; simp only [hne, Bool.false_eq_true, ite_false]
    conv => rhs; rw [← lit_of_idx x]
    split
    · next h => rw [ite_eq_left (by omega)]
    · next h => rw [ite_eq_right (by omega)]

/-- The units after a step that may fix `x` (`kissat_mark_fixed_literal` at level `k = 0`). -/
theorem UnitsOK.step {s t : Solver} {x : Lit} {k : UInt32} (h : UnitsOK s)
    (hx : (IDX x).toNat < s.vars.toNat)
    (hT : ∀ l, s.RootTrue l → t.RootTrue l) (hTx : k = 0 → t.RootTrue x)
    (h1 : t.importLit = s.importLit) (h2 : t.importBits = s.importBits) (h3 : t.exportMap = s.exportMap)
    (h4 : t.vars = s.vars)
    (h5 : t.units = if k == 0 then s.units.push (intToU32 (s.exportLiteral x)) else s.units)
    (h6 : ∀ v, (v ≠ (IDX x).toNat ∨ k ≠ 0) → fixF t.flags v = fixF s.flags v)
    (h7 : ∀ v, elimF t.flags v = elimF s.flags v) (hxe : elimF s.flags (IDX x).toNat = false) : UnitsOK t := by
  obtain ⟨u0, u1, u2, u3, u4, u5⟩ := h
  obtain ⟨x1, x2, x3, x4⟩ := exportLiteral_spec u0 u3 hx (fun he => by rw [(u5 _ hx).mpr he] at hxe; simp at hxe)
  have hI : ∀ e, t.Imported e ↔ s.Imported e := fun e => by unfold Imported; rw [h2]
  have hIL : ∀ e, t.intLit e = s.intLit e := fun e => by unfold intLit; rw [h1]
  have old : ∀ i < s.units.size, i < t.units.size ∧ t.units.get! i = s.units.get! i := by
    intro i hi; rw [h5]; split
    · rw [U32Vec.get!_push, ite_eq_left hi, U32Vec.size_push]; exact ⟨by omega, rfl⟩
    · exact ⟨hi, rfl⟩
  refine ⟨u0.congr h1 h2 h3 h4, fun i hi => ?_, fun e he => ?_, fun e he => u3 e ((hI e).mp he),
    by rw [h3, h4]; exact u4, u5.of_eqs h7 h3 h2 h4⟩
  · by_cases hi' : i < s.units.size
    · obtain ⟨_, eg⟩ := old i hi'
      rw [eg, hI, hIL]; exact ⟨(u1 i hi').1, hT _ (u1 i hi').2⟩
    · have hk : k = 0 := by
        apply Classical.byContradiction; intro hk
        rw [h5, ite_eq_right (by simpa using hk)] at hi; exact hi' hi
      rw [h5, ite_eq_left (by simpa using hk)] at hi ⊢
      rw [U32Vec.size_push] at hi
      rw [U32Vec.get!_push, ite_eq_right hi', ite_eq_left (by omega), x1, hI, hIL, x4]
      exact ⟨x3, hTx hk⟩
  · rcases u2 e ((hI e).mp he) with ⟨v, hv, ev, fv⟩ | ⟨i, hi, ei⟩
    · by_cases hc : v ≠ (IDX x).toNat ∨ k ≠ 0
      · left; exact ⟨v, by rw [h4]; exact hv, by rw [h3]; exact ev, by rw [h6 v hc]; exact fv⟩
      · right
        have hv' : v = (IDX x).toNat := by omega
        have hk : k = 0 := by simp at hc; exact hc.2
        refine ⟨s.units.size, by rw [h5, ite_eq_left (by simpa using hk), U32Vec.size_push]; omega, ?_⟩
        rw [h5, ite_eq_left (by simpa using hk), U32Vec.get!_push, ite_eq_right (by omega), ite_eq_left rfl, x1, x2,
          ← hv', ev]
    · right; obtain ⟨hi2, eg⟩ := old i hi; exact ⟨i, hi2, by rw [eg]; exact ei⟩

/-- Assigning an unassigned literal keeps the root-true literals; at level 0 it is root-true. -/
theorem withAssign_roots {s : Solver} (hs : s.Sizes) {x : Lit} (hx : s.ValidLit x)
    (hv : s.asg.values.get! x.toNat = 0) (hnv : s.asg.values.get! (NOT x).toNat = 0)
    (probing : Bool) (k : UInt32) (bb : Bool) (rr : UInt32) :
    (∀ l, s.RootTrue l → (withAssign s probing k bb x rr).RootTrue l) ∧
    (k = 0 → (withAssign s probing k bb x rr).RootTrue x) := by
  constructor
  · intro l ⟨ht, hl⟩
    have hT : s.asg.values.get! l.toNat = VAL_TRUE := ht
    have n1 : l ≠ x := fun e => by rw [e, hv] at hT; simp [VAL_TRUE] at hT
    have n2 : l ≠ NOT x := fun e => by rw [e, hnv] at hT; simp [VAL_TRUE] at hT
    refine ⟨(assign_isTrue hs hx l).mpr (Or.inr ⟨n2, ht⟩), ?_⟩
    rw [assign_lvl hs hx, ite_eq_right (fun e => by rcases (IDX_eq_iff l x).mp e with e | e <;> contradiction)]
    exact hl
  · intro hk
    refine ⟨(assign_isTrue hs hx x).mpr (Or.inl rfl), ?_⟩
    rw [assign_lvl hs hx, ite_eq_left rfl, hk]; rfl

theorem values_zero_of_unassigned {s : Solver} (hc : s.Core) {x : Lit} (hun : ¬ s.IsTrue x ∧ ¬ s.IsFalse x) :
    s.asg.values.get! x.toNat = 0 ∧ s.asg.values.get! (NOT x).toNat = 0 := by
  constructor
  · rcases hc.domain x.toNat with e | e | e
    · exact e
    · exact absurd e hun.1
    · exact absurd e hun.2
  · have hnt : ¬ s.IsTrue (NOT x) := by
      intro h; have := (hc.valCons (NOT x)).1.mp h; rw [NOT_NOT] at this; exact hun.2 this
    have hnf : ¬ s.IsFalse (NOT x) := by
      intro h; have := (hc.valCons x).1.mpr h; exact hun.1 this
    rcases hc.domain (NOT x).toNat with e | e | e
    · exact e
    · exact absurd e hnt
    · exact absurd e hnf

theorem markFixedLiteral_units (s : Solver) (x : Lit) :
    (s.markFixedLiteral x).units = s.units.push (intToU32 (s.exportLiteral x)) := by
  unfold markFixedLiteral deactivateVariable; simp only [setVarFlag]; split <;> rfl

theorem markFixedLiteral_imports (s : Solver) (x : Lit) :
    (s.markFixedLiteral x).importLit = s.importLit ∧ (s.markFixedLiteral x).importBits = s.importBits ∧
    (s.markFixedLiteral x).exportMap = s.exportMap := by
  unfold markFixedLiteral deactivateVariable; simp only [setVarFlag]; split <;> exact ⟨rfl, rfl, rfl⟩

/-- The fields of `UnitsOK` after the optional `kissat_mark_fixed_literal`. -/
theorem fixIf_units (s : Solver) (x : Lit) (k : UInt32) (hl : (IDX x).toNat < s.flags.size) :
    (if k == 0 then s.markFixedLiteral x else s).importLit = s.importLit ∧
    (if k == 0 then s.markFixedLiteral x else s).importBits = s.importBits ∧
    (if k == 0 then s.markFixedLiteral x else s).exportMap = s.exportMap ∧
    (if k == 0 then s.markFixedLiteral x else s).vars = s.vars ∧
    (if k == 0 then s.markFixedLiteral x else s).units =
      (if k == 0 then s.units.push (intToU32 (s.exportLiteral x)) else s.units) ∧
    (∀ v, (v ≠ (IDX x).toNat ∨ k ≠ 0) → fixF (if k == 0 then s.markFixedLiteral x else s).flags v = fixF s.flags v) := by
  obtain ⟨-, g1, -, g3, -⟩ := fxK_fix' s x k hl
  refine ⟨?_, ?_, ?_, ?_, ?_, fun v hv => ?_⟩
  · split
    · exact (markFixedLiteral_imports s x).1
    · rfl
  · split
    · exact (markFixedLiteral_imports s x).2.1
    · rfl
  · split
    · exact (markFixedLiteral_imports s x).2.2
    · rfl
  · split
    · exact markFixedLiteral_vars s x
    · rfl
  · split
    · exact markFixedLiteral_units s x
    · rfl
  · rcases hv with hv | hv
    · exact congrArg Prod.fst (g1 v hv)
    · rw [ite_eq_right (by simpa using hv)]

/-- An assignment of an unassigned literal (`kissat_assign`) preserves `UnitsOK`. -/
theorem UnitsOK.assign {W : Solver} (h : UnitsOK W) (hc : W.Core) {x : Lit} (hx : W.ValidLit x)
    (hun : ¬ W.IsTrue x ∧ ¬ W.IsFalse x) (hfs : W.vars.toNat ≤ W.flags.size)
    (hxe : elimF W.flags (IDX x).toNat = false)
    (probing : Bool) (k : UInt32) (bb : Bool) (rr : UInt32) : UnitsOK (W.assign probing k bb x rr) := by
  obtain ⟨v1, v2⟩ := values_zero_of_unassigned hc hun
  obtain ⟨r1, r2⟩ := withAssign_roots hc.sizes hx v1 v2 probing k bb rr
  have hxv : (IDX x).toNat < W.vars.toNat := hx
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fixIf_units W x k (by omega)
  have ha : (W.assign probing k bb x rr).asg = (withAssign W probing k bb x rr).asg := assign_asg W _ _ _ _ _
  have e1 : (W.assign probing k bb x rr).importLit = (if k == 0 then W.markFixedLiteral x else W).importLit := rfl
  have e2 : (W.assign probing k bb x rr).importBits = (if k == 0 then W.markFixedLiteral x else W).importBits := rfl
  have e3 : (W.assign probing k bb x rr).exportMap = (if k == 0 then W.markFixedLiteral x else W).exportMap := rfl
  have e5 : (W.assign probing k bb x rr).units = (if k == 0 then W.markFixedLiteral x else W).units := rfl
  have e6 : (W.assign probing k bb x rr).flags = (if k == 0 then W.markFixedLiteral x else W).flags := rfl
  have hfx := fxK_fix' W x k (by omega)
  refine h.step hxv (fun l hl => (rootTrue_congr ha l).mpr (r1 l hl))
    (fun hk => (rootTrue_congr ha x).mpr (r2 hk)) (e1.trans f1) (e2.trans f2) (e3.trans f3)
    (assign_vars W _ _ _ _ _) (e5.trans f5) (fun v hv => by rw [e6]; exact f6 v hv) (fun v => ?_) hxe
  rw [e6]
  by_cases e : v = (IDX x).toNat
  · rw [e]; exact hfx.2.2.2.2.1
  · exact fxK_elimP (hfx.2.1 v e)

end Solver
end LeanKissat
