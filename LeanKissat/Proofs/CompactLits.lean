import LeanKissat.Proofs.RedCollect

/-!
# `kissat_compact_literals`: the new import map

The renaming chosen by compaction, as functions of the flags (`keepV`, `cntK`, `tgt`), and the
specification of the loop of `compactLiterals`.
-/

namespace LeanKissat
namespace Solver

/-- A loop over `[:n]` whose body always yields. -/
theorem forIn_range_yield {β : Type} (P : Nat → β → Prop) (n : Nat) (f : Nat → β → Id (ForInStep β))
    (hf : ∀ j b, j < n → P j b → ∃ c, f j b = ForInStep.yield c ∧ P (j + 1) c) (b : β) (hb : P 0 b) :
    P n (forIn [:n] b f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have key : ∀ (m a : Nat) (b : β), a + m = n → P a b → P n (forIn (List.range' a m) b f) := by
    intro m
    induction m with
    | zero => intro a b h hb; simp only [Nat.add_zero] at h; subst h; exact hb
    | succ m ih =>
      intro a b h hb
      rw [List.range'_succ, List.forIn_cons]
      obtain ⟨c, hc, hP⟩ := hf a b (by omega) hb
      rw [hc]
      exact ih (a + 1) c (by omega) hP
  exact key _ 0 b (by simp [Std.Legacy.Range.size]) hb

/-! ### The renaming -/

/-- Variable `j` is dropped by compaction: neither fixed nor active. -/
def dropV (f : U32Vec) (j : Nat) : Bool := !fixF f j && !actF f j

/-- Variable `j` is dropped and not eliminated: compaction clears its import entry (eliminated
  variables keep their import entries). -/
def clrV (f : U32Vec) (j : Nat) : Bool := dropV f j && !elimF f j

theorem dropV_of_clrV {f : U32Vec} {j : Nat} (h : clrV f j = true) : dropV f j = true := by
  unfold clrV at h; simp only [Bool.and_eq_true] at h; exact h.1

theorem clrV_of_dropV {f : U32Vec} {j : Nat} (h : dropV f j = true) (he : elimF f j = false) : clrV f j = true := by
  unfold clrV; rw [h, he]; rfl

/-- Some variable below `i` is fixed. -/
def anyFixed (f : U32Vec) (i : Nat) : Bool := (List.range i).any (fixF f)

/-- `j` is the first fixed variable. -/
def firstF (f : U32Vec) (j : Nat) : Bool := fixF f j && !anyFixed f j

/-- Variable `j` gets its own new index: the first fixed variable or an active unfixed one. -/
def keepV (f : U32Vec) (j : Nat) : Bool := firstF f j || (!fixF f j && actF f j)

/-- The number of kept variables below `i` (the counter `vars` of `compactLiterals`). -/
def cntK (f : U32Vec) (i : Nat) : Nat := (List.range i).countP (keepV f)

/-- The first fixed variable below `n` (or `0`). -/
def ff0 (f : U32Vec) (n : Nat) : Nat := ((List.range n).find? (fixF f)).getD 0

/-- The new literal representing all true fixed literals (`mfixed`). -/
def mfx (s : Solver) : Lit :=
  let j := ff0 s.flags s.vars.toNat
  let L := LIT (UInt32.ofNat (cntK s.flags j))
  if vFalse (s.fixedValue (LIT (UInt32.ofNat j))) then NOT L else L

/-- The new literal of the positive literal of variable `j` (for a variable that is not dropped). -/
def tgt (s : Solver) (j : Nat) : Lit :=
  if firstF s.flags j then LIT (UInt32.ofNat (cntK s.flags j))
  else if fixF s.flags j then (if vFalse (s.fixedValue (LIT (UInt32.ofNat j))) then NOT (mfx s) else mfx s)
  else LIT (UInt32.ofNat (cntK s.flags j))

theorem cntK_succ (f : U32Vec) (i : Nat) : cntK f (i + 1) = cntK f i + (if keepV f i then 1 else 0) := by
  unfold cntK; rw [List.range_succ, List.countP_append]; simp

theorem cntK_le (f : U32Vec) (i : Nat) : cntK f i ≤ i := by
  unfold cntK; have := List.countP_le_length (p := keepV f) (l := List.range i); simpa using this

theorem cntK_mono (f : U32Vec) {i j : Nat} (h : i ≤ j) : cntK f i ≤ cntK f j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hl | hl
    · have := ih (by omega); rw [cntK_succ]; omega
    · have : i = j + 1 := by omega
      subst this; exact Nat.le_refl _

/-- Kept variables get strictly increasing new indices. -/
theorem cntK_lt (f : U32Vec) {i j : Nat} (h : i < j) (hk : keepV f i = true) : cntK f i < cntK f j := by
  have h1 := cntK_mono f (Nat.succ_le_of_lt h)
  rw [cntK_succ, ite_eq_left hk] at h1; omega

theorem anyFixed_succ (f : U32Vec) (i : Nat) : anyFixed f (i + 1) = (anyFixed f i || fixF f i) := by
  unfold anyFixed; rw [List.range_succ, List.any_append]; simp

theorem anyFixed_iff (f : U32Vec) (i : Nat) : anyFixed f i = true ↔ ∃ k < i, fixF f k = true := by
  unfold anyFixed; simp

theorem find_range_of (p : Nat → Bool) {j : Nat} (hp : p j = true) (hlt : ∀ k < j, p k = false) :
    ∀ n, j < n → (List.range n).find? p = some j := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    rw [List.range_succ, List.find?_append]
    rcases Nat.lt_or_ge j n with hl | hl
    · rw [ih hl]; rfl
    · have hjn : j = n := by omega
      subst hjn
      have : (List.range j).find? p = none := by
        rw [List.find?_eq_none]; intro x hx; have := hlt x (by simpa using hx); simp [this]
      rw [this]; simp [hp]

theorem find_fixF_of {f : U32Vec} {n j : Nat} (hj : j < n) (hf : fixF f j = true) (hfirst : anyFixed f j = false) :
    ff0 f n = j := by
  unfold ff0
  rw [find_range_of (fixF f) hf (fun k hk => by
    cases e : fixF f k
    · rfl
    · have := (anyFixed_iff f j).mpr ⟨k, hk, e⟩; rw [hfirst] at this; simp at this) n hj]
  rfl

theorem firstF_of {f : U32Vec} {j : Nat} (hf : fixF f j = true) (hfirst : anyFixed f j = false) :
    firstF f j = true := by unfold firstF; rw [hf, hfirst]; rfl

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-! ### Literal arithmetic -/

theorem NOT_toNat_of (l : Lit) : (NOT l).toNat = if l.toNat % 2 = 0 then l.toNat + 1 else l.toNat - 1 := by
  have h1 : (IDX l).toNat = l.toNat / 2 := IDX_toNat l
  have h2 : (IDX (NOT l)).toNat = (NOT l).toNat / 2 := IDX_toNat (NOT l)
  rw [IDX_NOT] at h2
  have hne : (NOT l).toNat ≠ l.toNat := fun e => NOT_ne l (UInt32.toNat_inj.mp e)
  split <;> omega

theorem LIT_ofNat_toNat (k : Nat) (h : k < 2 ^ 31) : (LIT (UInt32.ofNat k)).toNat = 2 * k := by
  rw [LIT_toNat' _ (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; exact h)]
  rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]

theorem NOT_LIT_ofNat_toNat (k : Nat) (h : k < 2 ^ 31) : (NOT (LIT (UInt32.ofNat k))).toNat = 2 * k + 1 := by
  rw [NOT_toNat_of, LIT_ofNat_toNat k h]; simp

theorem LIT_ofNat_inj {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31)
    (h : LIT (UInt32.ofNat a) = LIT (UInt32.ofNat b)) : a = b := by
  have := congrArg UInt32.toNat h
  rw [LIT_ofNat_toNat a ha, LIT_ofNat_toNat b hb] at this; omega

theorem LIT_ne_NOT_LIT {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    LIT (UInt32.ofNat a) ≠ NOT (LIT (UInt32.ofNat b)) := by
  intro h; have := congrArg UInt32.toNat h
  rw [LIT_ofNat_toNat a ha, NOT_LIT_ofNat_toNat b hb] at this; omega

theorem LIT_ofNat_ne_invalid {a : Nat} (ha : a < 2 ^ 31) : LIT (UInt32.ofNat a) ≠ INVALID_LIT := by
  intro h; have := congrArg UInt32.toNat h
  rw [LIT_ofNat_toNat a ha, show INVALID_LIT.toNat = 4294967295 from rfl] at this; omega

theorem NOT_LIT_ofNat_ne_invalid {a : Nat} (ha : a < 2 ^ 30) : NOT (LIT (UInt32.ofNat a)) ≠ INVALID_LIT := by
  intro h; have := congrArg UInt32.toNat h
  rw [NOT_LIT_ofNat_toNat a (by omega), show INVALID_LIT.toNat = 4294967295 from rfl] at this; omega

theorem ofNat_succ (k : Nat) : UInt32.ofNat k + 1 = UInt32.ofNat (k + 1) := by
  apply UInt32.toNat.inj; rw [UInt32.toNat_add]; simp only [UInt32.toNat_ofNat']; simp

/-! ### The loop of `compactLiterals` -/

/-- The state of the loop of `compactLiterals` after the variables `[0, i)`. -/
structure CLInv (s : Solver) (i : Nat) (st : U32Vec × ByteArray × U32Vec × Lit × UInt32) : Prop where
  vars : st.2.2.2.2 = UInt32.ofNat (cntK s.flags i)
  mf : st.2.2.2.1 = if anyFixed s.flags i then mfx s else INVALID_LIT
  em : ∀ j, st.2.2.1.get! j = if j < i ∧ clrV s.flags j = true then 0 else s.exportMap.get! j
  emsz : st.2.2.1.size = s.exportMap.size
  ibA : ∀ j < i, clrV s.flags j = true →
    st.2.1.get! (s.exportMap.get! j).toNat = s.importBits.get! (s.exportMap.get! j).toNat &&& ~~~ImportBits.imported
  ibB : ∀ e, (∀ j < i, clrV s.flags j = true → (s.exportMap.get! j).toNat ≠ e) → st.2.1.get! e = s.importBits.get! e
  ibsz : st.2.1.size = s.importBits.size
  ilA : ∀ j < i, dropV s.flags j = false → st.1.get! (s.exportMap.get! j).toNat = tgt s j
  ilB : ∀ e, (∀ j < i, dropV s.flags j = false → (s.exportMap.get! j).toNat ≠ e) → st.1.get! e = s.importLit.get! e
  ilsz : st.1.size = s.importLit.size


/-- The facts about the export map used by the loop: a variable that is not eliminated is the
  import of its external variable, which no other variable exports; eliminated variables are
  neither fixed nor active. -/
structure EMFacts (s : Solver) : Prop where
  pos : ∀ j < s.vars.toNat, 0 < (s.exportMap.get! j).toNat
  inj : ∀ j < s.vars.toNat, ∀ j' < s.vars.toNat, elimF s.flags j = false →
    (s.exportMap.get! j).toNat = (s.exportMap.get! j').toNat → j = j'
  ilsz : ∀ j < s.vars.toNat, (s.exportMap.get! j).toNat < s.importLit.size
  ibsz : ∀ j < s.vars.toNat, (s.exportMap.get! j).toNat < s.importBits.size
  emsz : s.vars.toNat ≤ s.exportMap.size
  lit : ∀ j < s.vars.toNat, elimF s.flags j = false →
    s.importLit.get! (s.exportMap.get! j).toNat = LIT (UInt32.ofNat j)
  elim : ∀ j < s.vars.toNat, elimF s.flags j = true → fixF s.flags j = false ∧ actF s.flags j = false
  small : s.vars.toNat < 2 ^ 30

/-- A variable that is not dropped is not eliminated. -/
theorem EMFacts.nelim {s : Solver} (hF : EMFacts s) {j : Nat} (hj : j < s.vars.toNat) (hd : dropV s.flags j = false) :
    elimF s.flags j = false := by
  cases e : elimF s.flags j
  · rfl
  · obtain ⟨h1, h2⟩ := hF.elim j hj e
    unfold dropV at hd; rw [h1, h2] at hd; simp at hd

theorem ByteArray.lt_size_of_get!_ne {b : ByteArray} {e : Nat} (h : b.get! e ≠ 0) : e < b.size := by
  apply Classical.byContradiction; intro hc
  exact h (ByteArray.get!_oob b e (by omega))

theorem U32Vec.lt_size_of_get!_ne {a : U32Vec} {j : Nat} (h : a.get! j ≠ 0) : j < a.size := by
  apply Classical.byContradiction; intro hc
  apply h; rw [U32Vec.get!_eq, dite_eq_right (by omega)]

theorem CLInv.zero (s : Solver) : CLInv s 0 (s.importLit, s.importBits, s.exportMap, INVALID_LIT, 0) := by
  refine ⟨by simp [cntK], by simp [anyFixed], fun j => by simp, rfl, fun j hj => by omega, fun e _ => rfl, rfl,
    fun j hj => by omega, fun e _ => rfl, rfl⟩

/-- One non-dropped variable: the import literal of its external variable becomes `tgt s j`. -/
theorem CLInv.keep {s : Solver} (hF : EMFacts s) {j : Nat} (hj : j < s.vars.toNat) {IL : U32Vec} {IB : ByteArray}
    {EM : U32Vec} {mf : Lit} {vs : UInt32} (h : CLInv s j (IL, IB, EM, mf, vs)) (hd : dropV s.flags j = false)
    (IL' : U32Vec) (hIL : IL' = IL.set! (EM.get! j).toNat (tgt s j) ∨ (IL' = IL ∧ tgt s j = LIT (UInt32.ofNat j)))
    (mf' : Lit) (hmf : mf' = if anyFixed s.flags (j + 1) then mfx s else INVALID_LIT)
    (vs' : UInt32) (hvs : vs' = UInt32.ofNat (cntK s.flags (j + 1))) :
    CLInv s (j + 1) (IL', IB, EM, mf', vs') := by
  have hEMj : EM.get! j = s.exportMap.get! j := by rw [h.em j]; simp
  have hne := hF.nelim hj hd
  have hnot : ∀ j' < j, (s.exportMap.get! j').toNat ≠ (s.exportMap.get! j).toNat := by
    intro j' hj' e; have := hF.inj j hj j' (by omega) hne e.symm; omega
  have hIL0 : IL.get! (s.exportMap.get! j).toNat = LIT (UInt32.ofNat j) := by
    rw [h.ilB _ (fun j' hj' _ => hnot j' hj'), hF.lit j hj hne]
  have hILj : IL'.get! (s.exportMap.get! j).toNat = tgt s j := by
    rcases hIL with e | ⟨e, ht⟩
    · rw [e, hEMj, U32Vec.get!_set!_self _ _ _ (by rw [h.ilsz]; exact hF.ilsz j hj)]
    · rw [e, hIL0, ht]
  have hILo : ∀ e, e ≠ (s.exportMap.get! j).toNat → IL'.get! e = IL.get! e := by
    intro e he
    rcases hIL with e' | ⟨e', _⟩
    · rw [e', hEMj, U32Vec.get!_set!_ne _ _ _ _ (Ne.symm he)]
    · rw [e']
  have hsz : IL'.size = IL.size := by rcases hIL with e | ⟨e, _⟩ <;> rw [e]; simp
  have hdj : ∀ j', j' < j + 1 → clrV s.flags j' = true → j' < j := by
    intro j' hj' hd'; rcases Nat.lt_or_ge j' j with h1 | h1
    · exact h1
    · have : j' = j := by omega
      subst this; have := dropV_of_clrV hd'; rw [hd] at this; simp at this
  refine ⟨hvs, hmf, fun j' => ?_, h.emsz, fun j' hj' hd' => h.ibA j' (hdj j' hj' hd') hd',
    fun e he => h.ibB e (fun j' hj' hd' => he j' (by omega) hd'), h.ibsz, fun j' hj' hd' => ?_, fun e he => ?_,
    by rw [hsz, h.ilsz]⟩
  · rw [h.em j']
    by_cases e1 : j' < j ∧ clrV s.flags j' = true
    · rw [ite_eq_left e1, ite_eq_left ⟨by omega, e1.2⟩]
    · rw [ite_eq_right e1, ite_eq_right]; intro ⟨a, b⟩; exact e1 ⟨hdj j' a b, b⟩
  · rcases Nat.lt_or_ge j' j with h1 | h1
    · rw [hILo _ (hnot j' h1), h.ilA j' h1 hd']
    · have : j' = j := by omega
      subst this; exact hILj
  · rw [hILo e (fun h' => he j (by omega) hd h'.symm)]
    exact h.ilB e (fun j' hj' hd' => he j' (by omega) hd')

/-- One dropped variable: its external variable is not imported anymore. -/
theorem CLInv.drop {s : Solver} (hF : EMFacts s) {j : Nat} (hj : j < s.vars.toNat) {IL : U32Vec} {IB : ByteArray}
    {EM : U32Vec} {mf : Lit} {vs : UInt32} (h : CLInv s j (IL, IB, EM, mf, vs)) (hc : clrV s.flags j = true) :
    CLInv s (j + 1) (IL, IB.set! (EM.get! j).toNat (IB.get! (EM.get! j).toNat &&& ~~~ImportBits.imported),
      EM.set! j 0, mf, vs) := by
  have hd := dropV_of_clrV hc
  have hel : elimF s.flags j = false := by unfold clrV at hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc; exact hc.2
  have hEMj : EM.get! j = s.exportMap.get! j := by rw [h.em j]; simp
  have hnot : ∀ j' < j, (s.exportMap.get! j').toNat ≠ (s.exportMap.get! j).toNat := by
    intro j' hj' e; have := hF.inj j hj j' (by omega) hel e.symm; omega
  have hfx : fixF s.flags j = false := by unfold dropV at hd; simp at hd; exact hd.1
  have hac : actF s.flags j = false := by unfold dropV at hd; simp at hd; exact hd.2
  have hk : keepV s.flags j = false := by unfold keepV firstF; rw [hfx, hac]; simp
  have hIBj : IB.get! (s.exportMap.get! j).toNat = s.importBits.get! (s.exportMap.get! j).toNat :=
    h.ibB _ (fun j' hj' _ => hnot j' hj')
  rw [hEMj]
  refine ⟨by rw [h.vars, cntK_succ, hk]; rfl, by rw [h.mf, anyFixed_succ, hfx]; simp, fun j' => ?_,
    by rw [U32Vec.size_set!]; exact h.emsz, fun j' hj' hd' => ?_, fun e he => ?_, by rw [ByteArray.size_set!']; exact h.ibsz, fun j' hj' hd' => ?_,
    fun e he => h.ilB e (fun j' hj' hd' => he j' (by omega) hd'), h.ilsz⟩
  · rw [U32Vec.get!_set!]
    by_cases e1 : j = j'
    · subst e1
      have : j < EM.size := by rw [h.emsz]; exact Nat.lt_of_lt_of_le hj hF.emsz
      rw [ite_eq_left ⟨rfl, this⟩, ite_eq_left ⟨by omega, hc⟩]
    · rw [ite_eq_right (fun h' => e1 h'.1), h.em j']
      by_cases e2 : j' < j ∧ clrV s.flags j' = true
      · rw [ite_eq_left e2, ite_eq_left ⟨by omega, e2.2⟩]
      · rw [ite_eq_right e2, ite_eq_right]; intro ⟨a, b⟩; exact e2 ⟨by omega, b⟩
  · rw [ByteArray.get!_set!]
    rcases Nat.lt_or_ge j' j with h1 | h1
    · rw [ite_eq_right (fun h' => hnot j' h1 h'.1.symm)]; exact h.ibA j' h1 hd'
    · have : j' = j := by omega
      subst this
      rw [ite_eq_left ⟨rfl, by rw [h.ibsz]; exact hF.ibsz j' hj⟩, hIBj]
  · rw [ByteArray.get!_set!, ite_eq_right (fun h' => he j (by omega) hc h'.1)]
    exact h.ibB e (fun j' hj' hd' => he j' (by omega) hd')
  · rcases Nat.lt_or_ge j' j with h1 | h1
    · exact h.ilA j' h1 hd'
    · have : j' = j := by omega
      subst this; rw [hd] at hd'; simp at hd'

/-- One eliminated variable: nothing changes. -/
theorem CLInv.elim {s : Solver} (hF : EMFacts s) {j : Nat} (hj : j < s.vars.toNat)
    {st : U32Vec × ByteArray × U32Vec × Lit × UInt32} (h : CLInv s j st) (he : elimF s.flags j = true) :
    CLInv s (j + 1) st := by
  obtain ⟨hfx, hac⟩ := hF.elim j hj he
  have hd : dropV s.flags j = true := by unfold dropV; rw [hfx, hac]; rfl
  have hc : clrV s.flags j = false := by unfold clrV; rw [he]; simp
  have hk : keepV s.flags j = false := by unfold keepV firstF; rw [hfx, hac]; simp
  have hdj : ∀ j', j' < j + 1 → clrV s.flags j' = true → j' < j := by
    intro j' hj' hd'; rcases Nat.lt_or_ge j' j with h1 | h1
    · exact h1
    · have : j' = j := by omega
      subst this; rw [hc] at hd'; simp at hd'
  have hdj' : ∀ j', j' < j + 1 → dropV s.flags j' = false → j' < j := by
    intro j' hj' hd'; rcases Nat.lt_or_ge j' j with h1 | h1
    · exact h1
    · have : j' = j := by omega
      subst this; rw [hd] at hd'; simp at hd'
  refine ⟨by rw [h.vars, cntK_succ, hk]; rfl, by rw [h.mf, anyFixed_succ, hfx]; simp, fun j' => ?_, h.emsz,
    fun j' hj' hd' => h.ibA j' (hdj j' hj' hd') hd', fun e he' => h.ibB e (fun j' hj' hd' => he' j' (by omega) hd'),
    h.ibsz, fun j' hj' hd' => h.ilA j' (hdj' j' hj' hd') hd',
    fun e he' => h.ilB e (fun j' hj' hd' => he' j' (by omega) hd'), h.ilsz⟩
  rw [h.em j']
  by_cases e1 : j' < j ∧ clrV s.flags j' = true
  · rw [ite_eq_left e1, ite_eq_left ⟨by omega, e1.2⟩]
  · rw [ite_eq_right e1, ite_eq_right]; intro ⟨a, b⟩; exact e1 ⟨hdj j' a b, b⟩


theorem mfx_ne_invalid (s : Solver) (hn : s.vars.toNat < 2 ^ 30) : mfx s ≠ INVALID_LIT := by
  have h1 : cntK s.flags (ff0 s.flags s.vars.toNat) < 2 ^ 30 := by
    have := cntK_le s.flags (ff0 s.flags s.vars.toNat)
    have : ff0 s.flags s.vars.toNat < 2 ^ 30 ∨ ff0 s.flags s.vars.toNat = 0 := by
      unfold ff0
      cases e : (List.range s.vars.toNat).find? (fixF s.flags) with
      | none => right; rfl
      | some k => left; have := List.mem_of_find?_eq_some e; simp at this; simp; omega
    rcases this with h | h <;> omega
  unfold mfx; dsimp only
  split
  · exact NOT_LIT_ofNat_ne_invalid h1
  · exact LIT_ofNat_ne_invalid (by omega)

/-- The result of `compactLiterals`. -/
def CLOut (s : Solver) (r : UInt32 × Lit × Solver) : Prop :=
  ∃ st, CLInv s s.vars.toNat st ∧ r = (st.2.2.2.2, st.2.2.2.1,
    { s with importLit := st.1, importBits := st.2.1, exportMap := st.2.2.1 })

/-- `compactLiterals`: the loop state satisfies `CLInv` for all variables. -/
theorem compactLiterals_spec (s : Solver) (hF : EMFacts s) :
    CLOut s s.compactLiterals := by
  have hn := hF.small
  have hfv : ∀ x, ({ s with importLit := .empty, importBits := .empty, exportMap := .empty } : Solver).fixedValue x =
      s.fixedValue x := fun _ => rfl
  unfold compactLiterals
  dsimp only [Id.run]
  refine id_bind_inv (Q := CLInv s s.vars.toNat) (P := CLOut s) ?_ (fun st h => ⟨st, h, rfl⟩)
  refine forIn_range_yield (CLInv s) _ _ (fun j b hj hb => ?_) _ (CLInv.zero s)
  obtain ⟨IL, IB, EM, mf, vs⟩ := b
  have hjn : (UInt32.ofNat j).toNat = j := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  dsimp only
  simp only [varFlags, hfv, hjn]
  by_cases hel : elimF s.flags j = true
  · have e1 : (s.flags.get! j &&& VarFlags.eliminated != 0) = true := hel
    simp only [e1, ite_true]
    exact ⟨_, rfl, hb.elim hF hj hel⟩
  have hel : elimF s.flags j = false := by simpa using hel
  have e1 : (s.flags.get! j &&& VarFlags.eliminated != 0) = false := hel
  simp only [e1, Bool.false_eq_true, ite_false]
  have hEMj : EM.get! j = s.exportMap.get! j := by rw [hb.em j]; simp
  have hvs : vs = UInt32.ofNat (cntK s.flags j) := hb.vars
  have hmf : mf = if anyFixed s.flags j then mfx s else INVALID_LIT := hb.mf
  have hj31 : cntK s.flags j < 2 ^ 30 := by have := cntK_le s.flags j; omega
  by_cases hfx : fixF s.flags j = true
  · have e2 : (s.flags.get! j &&& VarFlags.fixed != 0) = true := hfx
    simp only [e2, ite_true]
    have hd : dropV s.flags j = false := by unfold dropV; rw [hfx]; rfl
    by_cases hfirst : anyFixed s.flags j = true
    · -- a fixed variable after the first one
      have hmf' : mf = mfx s := by rw [hmf, hfirst]; rfl
      have e3 : (mf == INVALID_LIT) = false := by rw [hmf']; simpa using mfx_ne_invalid s hn
      simp only [e3, Bool.false_eq_true, ite_false]
      have hk : keepV s.flags j = false := by unfold keepV firstF; rw [hfx, hfirst]; rfl
      have hvs' : vs = UInt32.ofNat (cntK s.flags (j + 1)) := by rw [hvs, cntK_succ, hk]; rfl
      have hmf2 : mf = if anyFixed s.flags (j + 1) then mfx s else INVALID_LIT := by
        rw [hmf', anyFixed_succ, hfirst]; rfl
      have htg : tgt s j = if vFalse (s.fixedValue (LIT (UInt32.ofNat j))) then NOT mf else mf := by
        unfold tgt; rw [show firstF s.flags j = false by unfold firstF; rw [hfirst]; simp, hfx, hmf']; rfl
      split
      · rename_i hv
        rw [hv] at htg; simp only [ite_true] at htg
        split
        · rename_i he; have he' : NOT mf = LIT (UInt32.ofNat j) := by simpa using he
          exact ⟨_, rfl, hb.keep hF hj hd _ (Or.inr ⟨rfl, htg.trans he'⟩) _ hmf2 _ hvs'⟩
        · exact ⟨_, rfl, hb.keep hF hj hd _ (Or.inl (by rw [htg])) _ hmf2 _ hvs'⟩
      · rename_i hv
        rw [show vFalse (s.fixedValue (LIT (UInt32.ofNat j))) = false by simpa using hv] at htg
        simp only [Bool.false_eq_true, ite_false] at htg
        split
        · rename_i he; have he' : mf = LIT (UInt32.ofNat j) := by simpa using he
          exact ⟨_, rfl, hb.keep hF hj hd _ (Or.inr ⟨rfl, htg.trans he'⟩) _ hmf2 _ hvs'⟩
        · exact ⟨_, rfl, hb.keep hF hj hd _ (Or.inl (by rw [htg])) _ hmf2 _ hvs'⟩
    · -- the first fixed variable
      have hfirst' : anyFixed s.flags j = false := by simpa using hfirst
      have hmf' : mf = INVALID_LIT := by rw [hmf, hfirst']; rfl
      have e3 : (mf == INVALID_LIT) = true := by rw [hmf']; simp
      simp only [e3, ite_true]
      have hfF := firstF_of hfx hfirst'
      have hk : keepV s.flags j = true := by unfold keepV; rw [hfF]; rfl
      have hvs' : vs + 1 = UInt32.ofNat (cntK s.flags (j + 1)) := by
        rw [hvs, cntK_succ, hk, ofNat_succ]; rfl
      have htg : tgt s j = LIT vs := by unfold tgt; rw [hfF, hvs]; rfl
      have h0 : ff0 s.flags s.vars.toNat = j := find_fixF_of hj hfx hfirst'
      have hmfx : mfx s = if vFalse (s.fixedValue (LIT (UInt32.ofNat j))) then NOT (LIT vs) else LIT vs := by
        unfold mfx; dsimp only; rw [h0, hvs]
      have hany : anyFixed s.flags (j + 1) = true := by rw [anyFixed_succ, hfx]; simp
      split
      · rename_i hv
        have hm2 : NOT (LIT vs) = if anyFixed s.flags (j + 1) then mfx s else INVALID_LIT := by
          rw [hany, hmfx, hv]; rfl
        split
        · rename_i he; have he' : LIT vs = LIT (UInt32.ofNat j) := by simpa using he
          exact ⟨_, rfl, hb.keep hF hj hd _ (Or.inr ⟨rfl, htg.trans he'⟩) _ hm2 _ hvs'⟩
        · exact ⟨_, rfl, hb.keep hF hj hd _ (Or.inl (by rw [htg, hEMj])) _ hm2 _ hvs'⟩
      · rename_i hv
        have hm2 : LIT vs = if anyFixed s.flags (j + 1) then mfx s else INVALID_LIT := by
          rw [hany, hmfx, show vFalse (s.fixedValue (LIT (UInt32.ofNat j))) = false by simpa using hv]; rfl
        split
        · rename_i he; have he' : LIT vs = LIT (UInt32.ofNat j) := by simpa using he
          exact ⟨_, rfl, hb.keep hF hj hd _ (Or.inr ⟨rfl, htg.trans he'⟩) _ hm2 _ hvs'⟩
        · exact ⟨_, rfl, hb.keep hF hj hd _ (Or.inl (by rw [htg, hEMj])) _ hm2 _ hvs'⟩
  · have hfx' : fixF s.flags j = false := by simpa using hfx
    have e2 : (s.flags.get! j &&& VarFlags.fixed != 0) = false := hfx'
    simp only [e2, Bool.false_eq_true, ite_false]
    have hmf2 : mf = if anyFixed s.flags (j + 1) then mfx s else INVALID_LIT := by
      rw [hmf, anyFixed_succ, hfx']; simp
    by_cases hac : actF s.flags j = true
    · have e4 : (s.flags.get! j &&& VarFlags.active != 0) = true := hac
      simp only [e4, ite_true]
      have hd : dropV s.flags j = false := by unfold dropV; rw [hac]; simp
      have hk : keepV s.flags j = true := by unfold keepV; rw [hfx', hac]; simp
      have hvs' : vs + 1 = UInt32.ofNat (cntK s.flags (j + 1)) := by
        rw [hvs, cntK_succ, hk, ofNat_succ]; rfl
      have htg : tgt s j = LIT vs := by
        unfold tgt; rw [show firstF s.flags j = false by unfold firstF; rw [hfx']; rfl, hfx', hvs]; rfl
      split
      · rename_i he; have he' : LIT vs = LIT (UInt32.ofNat j) := by simpa using he
        exact ⟨_, rfl, hb.keep hF hj hd _ (Or.inr ⟨rfl, htg.trans he'⟩) _ hmf2 _ hvs'⟩
      · exact ⟨_, rfl, hb.keep hF hj hd _ (Or.inl (by rw [htg, hEMj])) _ hmf2 _ hvs'⟩
    · have hac' : actF s.flags j = false := by simpa using hac
      have e4 : (s.flags.get! j &&& VarFlags.active != 0) = false := hac'
      simp only [e4, Bool.false_eq_true, ite_false]
      have hd : dropV s.flags j = true := by unfold dropV; rw [hfx', hac']; rfl
      have e5 : (EM.get! j != 0) = true := by
        rw [hEMj]; have := hF.pos j hj; simp only [bne_iff_ne, ne_eq]; intro h0; rw [h0] at this; simp at this
      simp only [e5, ite_true]
      exact ⟨_, rfl, hb.drop hF hj (clrV_of_dropV hd hel)⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-! ### The bijection between kept variables and new indices -/

theorem cntK_surj (f : U32Vec) : ∀ n y, y < cntK f n → ∃ j < n, keepV f j = true ∧ cntK f j = y := by
  intro n
  induction n with
  | zero => intro y h; simp [cntK] at h
  | succ n ih =>
    intro y h
    rw [cntK_succ] at h
    by_cases hk : keepV f n = true
    · rw [ite_eq_left hk] at h
      rcases Nat.lt_or_ge y (cntK f n) with h1 | h1
      · obtain ⟨j, hj, h2, h3⟩ := ih y h1; exact ⟨j, by omega, h2, h3⟩
      · exact ⟨n, by omega, hk, by omega⟩
    · rw [ite_eq_right hk] at h
      obtain ⟨j, hj, h2, h3⟩ := ih y (by omega); exact ⟨j, by omega, h2, h3⟩

theorem cntK_inj (f : U32Vec) {i j : Nat} (hi : keepV f i = true) (hj : keepV f j = true)
    (h : cntK f i = cntK f j) : i = j := by
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · have := cntK_lt f h1 hi; omega
  · exact h1
  · have := cntK_lt f h1 hj; omega

/-- The old variable of the new index `y` (for `y < cntK f n`). -/
def sigV (f : U32Vec) (n y : Nat) : Nat := ((List.range n).find? (fun j => keepV f j && cntK f j == y)).getD 0

theorem sigV_spec (f : U32Vec) {n y : Nat} (hy : y < cntK f n) :
    sigV f n y < n ∧ keepV f (sigV f n y) = true ∧ cntK f (sigV f n y) = y := by
  obtain ⟨j, hj, hk, hc⟩ := cntK_surj f n y hy
  have hs : (List.range n).find? (fun j => keepV f j && cntK f j == y) = some j := by
    apply find_range_of
    · simp [hk, hc]
    · intro k hk'
      cases e : keepV f k
      · rfl
      · simp only [Bool.true_and, beq_eq_false_iff_ne, ne_eq]
        intro hc'; have := cntK_inj f e hk (hc'.trans hc.symm); omega
    · exact hj
  unfold sigV; rw [hs]; exact ⟨hj, hk, hc⟩

theorem sigV_cntK (f : U32Vec) {n j : Nat} (hj : j < n) (hk : keepV f j = true) : sigV f n (cntK f j) = j := by
  have hy : cntK f j < cntK f n := cntK_lt f hj hk
  obtain ⟨_, h2, h3⟩ := sigV_spec f hy
  exact cntK_inj f h2 hk h3

end Solver
end LeanKissat
