import LeanKissat.Proofs.SubstFinal

/-!
# A substitution round

After `determine_representatives` (with large watches in the first round, binary watches only in
the later ones), `substitute_binaries`, `substitute_clauses` and
`remove_representative_equivalences` refute the formula or give a state with binary watches only
(`BSt`) whose large clauses have no unflushed false literal (`NoFF`) and which keeps the coverage
(`round_after`).
-/

namespace LeanKissat
namespace Solver
open Arena

section Helpers
variable {Φ : (Nat → Bool) → Prop}

/-- An assignment extension by literals of `P` leaves a variable unchanged when neither of its
  literals satisfies `P`. -/
theorem asgExt_asgF {P : Lit → Prop} {a a' : Asg} (h : AsgExt P a a') {l : Lit}
    (hP : ∀ x, P x → x ≠ l ∧ x ≠ NOT l) : asgF a' (IDX l).toNat = asgF a (IDX l).toNat := by
  obtain ⟨ext, -, hPx, hv⟩ := h
  unfold asgF
  by_cases e : a'.values.get! (2 * (IDX l).toNat) = a.values.get! (2 * (IDX l).toNat)
  · rw [e]
  · exfalso
    obtain ⟨x, hx, hxe⟩ := hv _ e
    obtain ⟨n1, n2⟩ := hP x (hPx x hx)
    rcases two_mul_idx l with e2 | e2 <;> rw [e2] at hxe <;> rcases hxe with h1 | h1
    · exact n1 (UInt32.toNat_inj.mp h1).symm
    · exact n2 (by rw [UInt32.toNat_inj.mp h1, NOT_NOT])
    · exact n2 (UInt32.toNat_inj.mp h1).symm
    · exact n1 (NOT_inj (UInt32.toNat_inj.mp h1).symm)

/-- A literal false after an assignment extension and not before has its negation on the new
  trail. -/
theorem asgExt_false {P : Lit → Prop} {s t : Solver} (hc : t.Core) (h : AsgExt P s.asg t.asg) {y : Lit}
    (hy : t.IsFalse y) (hn : ¬ s.IsFalse y) : NOT y ∈ t.trailL := by
  obtain ⟨ext, hext, -, hv⟩ := h
  have e : t.asg.values.get! y.toNat ≠ s.asg.values.get! y.toNat := by
    intro e; apply hn; unfold IsFalse at hy ⊢; rw [← e]; exact hy
  obtain ⟨x, hx, hxy⟩ := hv _ e
  have hxt : x ∈ t.trailL := by unfold trailL; rw [hext]; exact List.mem_append_right _ hx
  rcases hxy with h1 | h1
  · exfalso
    have hxe : y = x := UInt32.toNat_inj.mp h1
    rw [← hxe] at hxt
    exact (hc.valCons y).2 ⟨hc.trailTrue y hxt, hy⟩
  · have hxe : y = NOT x := UInt32.toNat_inj.mp h1
    rw [hxe, NOT_NOT]; exact hxt

/-- At the root, active variables are unassigned. -/
theorem act_unassigned {s : Solver} (hc : s.Core) (hL : s.LevelOK) (h0 : s.level = 0)
    (hA : ActF s.flags s.asg s.vars.toNat) {l : Lit} (hl : l.toNat < 2 * s.vars.toNat)
    (ha : actF s.flags (IDX l).toNat = true) : asgF s.asg (IDX l).toNat = false := by
  cases e : asgF s.asg (IDX l).toNat
  · rfl
  · exfalso
    have hv : (IDX l).toNat < s.vars.toNat := by rw [IDX_toNat]; omega
    have hlv : ∀ y, s.IsTrue y → (s.asg.aLevel.get! (IDX y).toNat) = 0 := by
      intro y hy
      have := hL.trueLe y hy; rw [h0] at this
      have h' : (s.asg.aLevel.get! (IDX y).toNat).toNat = 0 := by unfold lvl at this; simpa using this
      exact UInt32.toNat_inj.mp (by rw [h']; rfl)
    have h0' : s.asg.aLevel.get! (IDX l).toNat = 0 := by
      by_cases h1 : s.IsTrue l
      · exact hlv l h1
      · by_cases h2 : s.IsFalse l
        · have := hlv (NOT l) ((hc.valCons (NOT l)).1.mpr (by rw [NOT_NOT]; exact h2))
          rw [IDX_NOT] at this; exact this
        · have := asgF_of_unassigned hc ⟨h1, h2⟩; rw [e] at this; simp at this
    have hfx := (hA.fixd _ hv).mpr ⟨e, h0'⟩
    have := hA.fna _ hfx
    rw [ha] at this; simp at this

/-- Literals fixed by the representatives are not literals of a substituted variable. -/
theorem rep_var_ne {repr : Array UInt32} {n : Nat}
    (hd : ∀ l : Lit, l.toNat < n → rpA repr (NOT l) = NOT (rpA repr l)) {l : Lit} (hl : l.toNat < n)
    (hr : rpA repr l ≠ l) : ∀ x : Lit, (x.toNat < n ∧ rpA repr x = x) → x ≠ l ∧ x ≠ NOT l := by
  intro x ⟨_, hx⟩
  refine ⟨fun e => hr (by rw [← e]; exact hx), fun e => hr ?_⟩
  rw [e, hd l hl] at hx
  exact NOT_inj hx

/-- A representative is not the negation of its literal. -/
theorem rep_ne_not {Φ : (Nat → Bool) → Prop} {s1 : Solver} {repr : Array UInt32} {n : Nat} (hev : n % 2 = 0)
    (hR : RepOK Φ s1 n repr) {l : Lit} (hl : l.toNat < n) : rpA repr l ≠ NOT l := by
  intro e
  have h1 := hR.le l hl
  have h2 := hR.le (NOT l) (not_lt_even hev hl)
  rw [hR.dual l hl, e, NOT_NOT] at h2
  rw [e] at h1
  have : l = NOT l := UInt32.le_antisymm h2 h1
  exact NOT_ne_self l this.symm

/-- Assignments of the internal literals satisfying the state without large clauses satisfy its
  binary clauses. -/
theorem tauOK_sh {t : Solver} (hlay : t.arena.Layout) {τ : Lit → Bool} (h : TauOK t τ) : TauOK (sh t) τ := by
  refine ⟨h.neg, fun d hd => h.irr d ?_, fun x hx => h.roots x hx⟩
  rcases hd with ⟨r, hr, -, -⟩ | hb
  · exact absurd hr (sh_noLive hlay r)
  · exact Or.inr hb

/-- `IrrMono` transfers the assignments satisfying the later state back. -/
theorem IrrMono.tau {s t : Solver} (h : IrrMono s t) {τ : Lit → Bool} (hτ : TauOK t τ) : TauOK s τ := by
  refine ⟨hτ.neg, fun d hd => ?_, fun x hx => hτ.roots x (h.roots _ hx)⟩
  have nb : ∀ x, t.RootTrue (NOT x) → τ x = true → False := fun x hn hx => by
    have := hτ.roots _ hn; rw [hτ.neg, hx] at this; simp at this
  rcases h.irr d hd with ⟨x, hrx, hx⟩ | ⟨d', hd', hsub'⟩
  · rcases hx with hx | hx
    · exact ⟨x, hx, hτ.roots x hrx⟩
    · exact absurd (nb x hx (hτ.roots x hrx)) id
  · obtain ⟨y, hy, hty⟩ := hτ.irr d' hd'
    rcases hsub' y hy with hy' | hy'
    · exact ⟨y, hy', hty⟩
    · exact absurd (nb y hy' hty) id

/-- Coverage through a step that keeps the arena and is monotone on the states without large
  clauses. -/
theorem cov_of_sh {s t : Solver} (hlay : t.arena.Layout) (ha : t.arena = s.arena) (hm : IMono (sh s) (sh t)) :
    CovRel s t := by
  refine CovRel.of_tau (fun τ hτ => ?_) hm.imap.1 hm.imap.2.1 hm.imap.2.2
  have hs := hm.mono.tau (tauOK_sh hlay hτ)
  refine ⟨hτ.neg, fun d hd => ?_, fun x hx => hs.roots x hx⟩
  rcases hd with ⟨r, hr, hred, rfl⟩ | hb
  · have hr' : t.LiveRef r := by unfold LiveRef refsL; rw [ha]; exact hr
    have := hτ.irr _ (Or.inl ⟨r, hr', by rw [ha]; exact hred, rfl⟩)
    unfold clauseL at this ⊢; rw [ha] at this; exact this
  · exact hs.irr _ (Or.inr hb)

end Helpers

section After
variable {Φ : (Nat → Bool) → Prop}

/-- The state after `determine_representatives`: with the arena `A` (its own arena in the first
  round, all large clauses garbage in the later ones) it has the search invariants. -/
structure S1Pre (Φ : (Nat → Bool) → Prop) (s1 : Solver) (A : Arena) : Prop where
  shd : SearchInv Φ { s1 with arena := A }
  refs : A.chain 0 A.sizeWards = s1.arena.chain 0 s1.arena.sizeWards
  lay : s1.arena.Layout
  level : s1.level = 0
  prop : s1.propagate = s1.trailL.length
  hi : ∀ l b r, WEntry.large b r ∈ s1.entries l → ¬ l.toNat < 2 * s1.vars.toNat →
    r ∈ s1.refsL ∧ s1.arena.garbage r = true
  large : LargeOK Φ s1

/-- The result of the steps of a round after `determine_representatives`. -/
def RAOut (Φ : (Nat → Bool) → Prop) (s1 t : Solver) : Prop :=
  (t.inconsistent = true ∧ (¬ ∃ β, Φ β) ∧ t.level = 0) ∨
  (t.inconsistent = false ∧ t.notPorted = false ∧ BSt Φ t ∧ NoFF t ∧ CovRel s1 t)

/-- The steps of a round after `determine_representatives`. -/
def roundTail (s1 : Solver) (repr : Array UInt32) : Solver :=
  ((s1.substituteBinariesG repr).substituteClausesG repr).removeRepresentativeEquivalences repr
    (s1.substituteEliminate repr)

theorem rre_incons (s : Solver) (repr : Array UInt32) (e : Option (Array Bool)) (h : s.inconsistent = true) :
    s.removeRepresentativeEquivalences repr e = s := by
  unfold removeRepresentativeEquivalences; rw [ite_eq_left h]

theorem sC_incons (s : Solver) (repr : Array UInt32) (h : s.inconsistent = true) :
    s.substituteClausesG repr = s := by
  unfold substituteClausesG; rw [ite_eq_left h]

theorem round_after {s s1 : Solver} {repr : Array UInt32} {A : Arena} (hP : S1Pre Φ s1 A)
    (hD : DRes s (2 * s.vars.toNat) (rpA repr)) (hv : s1.vars = s.vars)
    (hdb : ∀ a b, s.BinWatched a b → Implied Φ [a, b]) (hsym : ∀ a b, s.BinWatched a b → s.BinWatched b a)
    (hbins : ∀ a b, s1.BinWatched a b ↔ s.BinWatched a b) (hN : NSame s.flags s.asg s1.flags s1.asg s.vars.toNat)
    (hinc : s1.inconsistent = false) (hnp : s1.notPorted = false) :
    RAOut Φ s1 (roundTail s1 repr) := by
  have hY := hP.shd
  have hc1 : s1.Core := core_congr (t := s1) (v := { s1 with arena := A }) rfl rfl hY.inv.core
  have hT1 : s1.TPos := TPos.congr (s := { s1 with arena := A }) rfl hY.inv.levelOK.tpos
  have hL1 : s1.LevelOK := { hY.inv.levelOK with tpos := hT1 }
  have hU1 : UnitsOK s1 := hY.act.units
  have hI1 : ImportOK s1 := hY.imp
  have hA1 : ActF s1.flags s1.asg s1.vars.toNat := hY.act.core
  have hv30 : s1.vars.toNat < 2 ^ 30 := hY.inv.ws.varsBound
  have hev : (2 * s1.vars.toNat) % 2 = 0 := by omega
  have hBC : ∀ a b, s1.BinWatched a b → s1.IsFalse b → s1.IsTrue a := fun a b hab hf =>
    binComp_of (Y := { s1 with arena := A }) hY hP.level hP.prop hab hf
  have hR : RepOK Φ s1 (2 * s1.vars.toNat) repr := by
    rw [hv]; exact repOK_of rfl hD hdb hsym hbins hc1 hBC hN
  have hbin1 : ∀ l o, s1.BinWatched l o → l.toNat < 2 * s1.vars.toNat ∧ o.toNat < 2 * s1.vars.toNat :=
    fun l o h => ⟨validLit_lt (hY.inv.ws.bin l o h).2.1, validLit_lt (hY.inv.ws.bin l o h).2.2.1⟩
  obtain ⟨B1, B2⟩ := sb_spec hY hP.refs hP.lay hP.level hP.prop hR hinc hP.hi hP.large
  unfold roundTail
  generalize hs2 : s1.substituteBinariesG repr = s2 at B1 B2
  cases hi2 : s2.inconsistent
  case true =>
    rw [sC_incons _ _ hi2, rre_incons _ _ _ hi2]
    exact Or.inl ⟨hi2, (B1 hi2).1, (B1 hi2).2⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := B2 hi2
  have hRB : RepB Φ s2 (2 * s2.vars.toNat) repr := by
    rw [b3]
    refine ⟨hR.lt, hR.idem, hR.equiv, fun l hl hne => ?_⟩
    have hlt := hR.lt l hl
    rw [b9 _ (by rw [IDX_toNat]; omega)]; exact hR.nv l hl hne
  have hrep2 : ∀ a b, s2.BinWatched a b → rpA repr a = a ∧ rpA repr b = b := by
    intro a b hab
    obtain ⟨-, l, o, hlo, hla, hk⟩ := (b5 a b).mp hab
    obtain ⟨-, hob, -, -⟩ := keepO_rev hk
    exact ⟨by rw [← hla]; exact hR.idem l (hbin1 l o hlo).1, by rw [← hob]; exact hR.idem o (hbin1 l o hlo).2⟩
  obtain ⟨C1, C2⟩ := sC_spec b1 hRB hi2 (fun a b hab => (hrep2 a b hab).2)
  generalize hs3 : s2.substituteClausesG repr = s3 at C1 C2
  cases hi3 : s3.inconsistent
  case true =>
    rw [rre_incons _ _ _ hi3]
    exact Or.inl ⟨hi3, (C1 hi3).1, (C1 hi3).2⟩
  have hSC := C2 hi3
  have hv3 : s3.vars = s1.vars := by rw [hSC.vars, b3]
  have hB3 := hSC.bst
  have hc3 : s3.Core := core_congr (t := s3) (v := sh s3) rfl rfl hB3.shd.inv.core
  -- the variables to eliminate
  have hE : s1.substituteEliminate repr = some ((Array.range s1.vars.toNat).map fun idx =>
      s1.isActive (UInt32.ofNat idx) && repr[(LIT (UInt32.ofNat idx)).toNat]! != LIT (UInt32.ofNat idx)) := by
    unfold substituteEliminate; rw [ite_eq_right (by simp [hinc])]
  generalize hedef : (Array.range s1.vars.toNat).map (fun idx =>
      s1.isActive (UInt32.ofNat idx) && repr[(LIT (UInt32.ofNat idx)).toNat]! != LIT (UInt32.ofNat idx)) = e at hE
  have hesz : e.size = s1.vars.toNat := by rw [← hedef]; simp
  have hej : ∀ j < e.size, e[j]! = (s1.isActive (UInt32.ofNat j) &&
      rpA repr (LIT (UInt32.ofNat j)) != LIT (UInt32.ofNat j)) := by
    intro j hj
    rw [hesz] at hj
    rw [← hedef, getElem!_pos _ j (by simp; omega)]
    simp
  have hof : ∀ j, j < e.size → (UInt32.ofNat j).toNat = j := fun j hj =>
    UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  have hLj : ∀ j, j < e.size → (LIT (UInt32.ofNat j)).toNat < 2 * s1.vars.toNat := fun j hj => by
    rw [LIT_toNat' _ (by rw [hof j hj]; omega), hof j hj]; omega
  have hIj : ∀ j, j < e.size → IDX (LIT (UInt32.ofNat j)) = UInt32.ofNat j := fun j hj =>
    IDX_LIT' _ (by rw [hof j hj]; omega)
  have hej1 : ∀ j < e.size, e[j]! = true → actF s1.flags j = true ∧ rpA repr (LIT (UInt32.ofNat j)) ≠ LIT (UInt32.ofNat j) := by
    intro j hj he
    rw [hej j hj] at he
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at he
    refine ⟨?_, he.2⟩
    have := he.1; rw [isActive_actF, hof j hj] at this; exact this
  -- the representatives that may be assigned
  let P : Lit → Prop := fun x => x.toNat < 2 * s1.vars.toNat ∧ rpA repr x = x
  have hX23 : AsgExt P s2.asg s3.asg := by have := hSC.asg; rw [b3] at this; exact this
  have hX13 : AsgExt P s1.asg s3.asg := b8.trans hX23
  have hN23 : NSame s2.flags s2.asg s3.flags s3.asg s1.vars.toNat := by have := hSC.nsame; rw [b3] at this; exact this
  have hN13 : NSame s1.flags s1.asg s3.flags s3.asg s1.vars.toNat := b9.trans hN23
  have hPne : ∀ j < e.size, e[j]! = true → ∀ x, P x → x ≠ LIT (UInt32.ofNat j) ∧ x ≠ NOT (LIT (UInt32.ofNat j)) :=
    fun j hj he => rep_var_ne hR.dual (hLj j hj) (hej1 j hj he).2
  have hPidx : ∀ j < e.size, e[j]! = true → ∀ x, P x → (IDX x).toNat ≠ (UInt32.ofNat j).toNat := by
    intro j hj he x hx eq
    have : IDX x = IDX (LIT (UInt32.ofNat j)) := by rw [hIj j hj]; exact UInt32.toNat_inj.mp eq
    rcases (IDX_eq_iff _ _).mp this with h1 | h1
    · exact (hPne j hj he x hx).1 h1
    · exact (hPne j hj he x hx).2 h1
  have hun3 : ∀ j < e.size, e[j]! = true → asgF s3.asg j = false := by
    intro j hj he
    have h1 := asgExt_asgF hX13 (hPne j hj he)
    rw [hIj j hj, hof j hj] at h1
    rw [h1]
    have := act_unassigned hc1 hL1 hP.level hA1 (hLj j hj) (by rw [hIj j hj, hof j hj]; exact (hej1 j hj he).1)
    rw [hIj j hj, hof j hj] at this; exact this
  have hun1 : ∀ j < e.size, e[j]! = true → asgF s1.asg j = false := by
    intro j hj he
    have := act_unassigned hc1 hL1 hP.level hA1 (hLj j hj) (by rw [hIj j hj, hof j hj]; exact (hej1 j hj he).1)
    rw [hIj j hj, hof j hj] at this; exact this
  have hact3 : ∀ j < e.size, e[j]! = true → actF s3.flags j = true := by
    intro j hj he
    have h1 := hN13 j (by rw [← hesz]; exact hj)
    unfold nvF at h1
    rw [hun3 j hj he, hun1 j hj he, (hej1 j hj he).1] at h1
    simpa using h1
  -- the binary clauses after `substitute_clauses` are on representatives
  have hbin3 : ∀ a b, s3.BinWatched a b → P a ∧ P b := by
    intro a b hab
    have hw := hB3.shd.inv.ws.bin a b hab
    have ha := validLit_lt hw.2.1; have hb := validLit_lt hw.2.2.1
    simp only [sh] at ha hb; rw [hv3] at ha hb
    rcases hSC.breps a b hab with h1 | h1
    · exact ⟨⟨ha, (hrep2 a b h1).1⟩, ⟨hb, (hrep2 a b h1).2⟩⟩
    · exact ⟨⟨ha, h1.1⟩, ⟨hb, h1.2⟩⟩
  have hefalse : ∀ y : Lit, y.toNat < 2 * s1.vars.toNat → rpA repr y = y → e[(IDX y).toNat]! = false := by
    intro y hy hfix
    have hk : (IDX y).toNat < e.size := by rw [hesz, IDX_toNat]; omega
    rw [hej _ hk, UInt32.ofNat_toNat]
    have : rpA repr (LIT (IDX y)) = LIT (IDX y) := by
      rcases lit_cases y with ⟨-, h⟩ | ⟨-, h⟩
      · rw [← h]; exact hfix
      · have h1 : NOT y = LIT (IDX y) := calc
          NOT y = NOT (NOT (LIT (IDX y))) := congrArg NOT h
          _ = LIT (IDX y) := NOT_NOT _
        rw [← h1, hR.dual y hy, hfix]
    rw [this]; simp
  have hC : RECtx Φ s3 repr e := by
    refine ⟨hB3, by rw [hesz, hv3], fun j hj he => ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩, fun j hj he => ?_, fun r hr l hl => ?_⟩
    · show (UInt32.ofNat j).toNat < s3.vars.toNat
      rw [hof j hj, hv3, ← hesz]; exact hj
    · show actF s3.flags (UInt32.ofNat j).toNat = true
      rw [hof j hj]; exact hact3 j hj he
    · show asgF s3.asg (UInt32.ofNat j).toNat = false
      rw [hof j hj]; exact hun3 j hj he
    · intro c hc' l hl
      rcases hc' with ⟨r, hr, -⟩ | ⟨a, b, hab, rfl⟩
      · exact absurd hr (sh_noLive hB3.lay r)
      · have hP2 := hbin3 a b hab
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact hPidx j hj he _ hP2.1
        · exact hPidx j hj he _ hP2.2
    · have := hR.lt _ (hLj j hj)
      show (IDX (rpA repr (LIT (UInt32.ofNat j)))).toNat < s3.vars.toNat
      rw [IDX_toNat, hv3]; omega
    · intro eq
      have : IDX (rpA repr (LIT (UInt32.ofNat j))) = IDX (LIT (UInt32.ofNat j)) := by
        rw [hIj j hj]; exact UInt32.toNat_inj.mp eq
      rcases (IDX_eq_iff _ _).mp this with h1 | h1
      · exact (hej1 j hj he).2 h1
      · exact rep_ne_not hev hR (hLj j hj) h1
    · have := hR.lt _ (hLj j hj)
      show nvF s3.flags s3.asg (IDX (rpA repr (LIT (UInt32.ofNat j)))).toNat = false
      rw [hN13 _ (by rw [IDX_toNat]; omega)]
      exact hR.nv _ (hLj j hj) (hej1 j hj he).2
    · exact hefalse _ (hR.lt _ (hLj j hj)) (hR.idem _ (hLj j hj))
    · have hl' := validLit_lt ((hB3.live r hr).2.2 l hl)
      rw [hv3] at hl'
      exact hefalse l hl' ((hSC.live r hr).2 l hl).2.2
  -- the loop
  have L := re_loop hC (e.size - 0) 0 s3 rfl (Nat.zero_le _) (REInv.start hC)
  rw [hE]
  unfold removeRepresentativeEquivalences
  rw [ite_eq_right (by simp [hi3])]
  dsimp only
  generalize removeEquivalences repr e 0 s3 = s4 at L
  obtain ⟨L1, L2⟩ := L
  obtain ⟨Fa, Fw, Fv, -, -, Fval, Ftr, -, -, -, -⟩ := stR_fields L1.fr
  have hi4 : s4.inconsistent = s3.inconsistent := by have := congrArg Solver.inconsistent L1.fr; exact this
  have hnp4 : s4.notPorted = s3.notPorted := by have := congrArg Solver.notPorted L1.fr; exact this
  have hRF : RoundF Φ s1 s2 s3 s4 repr e := by
    refine ⟨hR, fun l hl hne => ?_, hesz, hun1, fun j hj he => (hej1 j hj he).1, hA1, hc1, hL1, hP.level, hU1, hI1,
      hv30, fun r hr x hx => validLit_lt ((hP.large.live r hr).2.2 x hx), hbin1,
      fun x hx => validLit_lt (hY.inv.rsizes.valid hx), b2, b5, b6, b7, b8,
      core_congr (t := s2) (v := sh s2) rfl rfl b1.shd.inv.core, { b1.shd.inv.levelOK with tpos := (TPos.congr (s := sh s2) rfl b1.shd.inv.levelOK.tpos : s2.TPos) }, b1.level, b10, b11,
      hSC, hSC.exp, L1, hC⟩
    have hk : (IDX l).toNat < e.size := by rw [hesz, IDX_toNat]; omega
    have hLl : rpA repr (LIT (IDX l)) ≠ LIT (IDX l) := by
      rcases lit_cases l with ⟨-, h⟩ | ⟨-, h⟩
      · rw [← h]; exact hne
      · have h1 : NOT l = LIT (IDX l) := calc
          NOT l = NOT (NOT (LIT (IDX l))) := congrArg NOT h
          _ = LIT (IDX l) := NOT_NOT _
        rw [← h1, hR.dual l hl]; exact fun e' => hne (NOT_inj e')
    cases ha : actF s1.flags (IDX l).toNat
    · cases hs : asgF s1.asg (IDX l).toNat
      · exfalso
        have hnv : nvF s1.flags s1.asg (IDX l).toNat = true := by unfold nvF; rw [ha, hs]; rfl
        rw [hN _ (by rw [← hv, IDX_toNat]; omega)] at hnv
        have hia : s.isActive (IDX l) = false := by
          rw [isActive_actF]
          cases h' : actF s.flags (IDX l).toNat
          · rfl
          · unfold nvF at hnv; rw [h'] at hnv; simp at hnv
        exact hne (hD.inact l (by rw [← hv]; exact hl) hia)
      · right
        have hT : s1.IsTrue l ∨ s1.IsTrue (NOT l) := by
          by_cases h1 : s1.IsTrue l
          · exact Or.inl h1
          · by_cases h2 : s1.IsFalse l
            · exact Or.inr ((hc1.valCons (NOT l)).1.mpr (by rw [NOT_NOT]; exact h2))
            · have := asgF_of_unassigned hc1 ⟨h1, h2⟩; rw [hs] at this; simp at this
        rcases hT with h | h
        · exact Or.inl (rootTrue_of_true hL1 hP.level h)
        · exact Or.inr (rootTrue_of_true hL1 hP.level h)
    · left
      rw [hej _ hk, UInt32.ofNat_toNat, isActive_actF, ha]
      simpa using hLl
  right
  refine ⟨by rw [hi4, hi3], by rw [hnp4, hSC.np, b4, hnp], L1.bst, fun r hr y hy hf => ?_, fun F hF => ?_⟩
  · unfold LiveRef refsL at hr; unfold clauseL at hy; unfold IsFalse at hf
    rw [Fa] at hr hy; rw [Fval] at hf
    have := asgExt_false hc3 hX23 (y := y) hf ((hSC.live r hr).2 y hy).2.1
    unfold trailL at this ⊢; rw [Ftr]; exact this
  · have hext : s3.extTop = s1.extTop := by unfold extTop; rw [hSC.imap.2.2, b10.2.2]
    exact L2 F (GS s4) (baseOK_gs hC L1) (by rw [hext]; exact Ext.Rec.mono hF (gs_back hRF))

end After

section Rounds
variable {Φ : (Nat → Bool) → Prop}

/-- The result of a substitution round from `S`: stopped (without more rounds), refuted, or a state
  with binary watches only that keeps the coverage of `S`. -/
def RoundOut (Φ : (Nat → Bool) → Prop) (S : Solver) (R : Bool × Solver) : Prop :=
  (R.2.notPorted = true ∧ R.1 = false) ∨ (R.2.inconsistent = true ∧ (¬ ∃ β, Φ β) ∧ R.2.level = 0) ∨
  (R.2.inconsistent = false ∧ R.2.notPorted = false ∧ BSt Φ R.2 ∧ NoFF R.2 ∧ CovRel S R.2)

theorem substituteRound_eq (S : Solver) :
    S.substituteRoundG = if S.determineRepresentativesG.2.notPorted then (false, S.determineRepresentativesG.2) else
      (!(roundTail S.determineRepresentativesG.2 S.determineRepresentativesG.1).inconsistent &&
        S.active - (roundTail S.determineRepresentativesG.2 S.determineRepresentativesG.1).active != 0,
        roundTail S.determineRepresentativesG.2 S.determineRepresentativesG.1) := by
  unfold substituteRoundG roundTail
  generalize S.determineRepresentativesG = D
  obtain ⟨repr, s1⟩ := D
  rfl

theorem substituteRound_more (S : Solver) (h : S.substituteRoundG.1 = true) :
    S.substituteRoundG.2.inconsistent = false := by
  rw [substituteRound_eq] at h ⊢
  by_cases hn : S.determineRepresentativesG.2.notPorted = true
  · rw [ite_eq_left hn] at h; simp at h
  · rw [ite_eq_right hn] at h ⊢
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1

theorem sb_incons (s : Solver) (repr : Array UInt32) (h : s.inconsistent = true) :
    s.substituteBinariesG repr = s := by
  unfold substituteBinariesG; rw [ite_eq_left h]

theorem roundTail_incons (s : Solver) (repr : Array UInt32) (h : s.inconsistent = true) :
    roundTail s repr = s := by
  unfold roundTail; rw [sb_incons _ _ h, sC_incons _ _ h, rre_incons _ _ _ h]

/-- The large watches of a live clause in a search state point to its first literals. -/
theorem searchInv_hi {s : Solver} (hS : SearchInv Φ s) :
    ∀ l b r, WEntry.large b r ∈ s.entries l → ¬ l.toNat < 2 * s.vars.toNat →
      r ∈ s.refsL ∧ s.arena.garbage r = true := by
  intro l b r hm hl
  obtain ⟨h1, h2⟩ := hS.inv.ws.refOK l b r hm
  refine ⟨h1, ?_⟩
  cases hg : s.arena.garbage r
  · exfalso
    obtain ⟨l3, -, -, -, -, -, lv⟩ := hS.inv.ws.live r ⟨h1, hg⟩
    rcases (h2 hg).1 with e | e
    · exact hl (by rw [e]; exact validLit_lt (lv _ (lit_mem_litsL' _ r 0 (by omega))))
    · exact hl (by rw [e]; exact validLit_lt (lv _ (lit_mem_litsL' _ r 1 (by omega))))
  · rfl

/-- The first round, with large watches. -/
theorem round_W {S : Solver} (hS : SearchInv Φ S) (hl : S.level = 0) (hp : S.propagate = S.trailL.length)
    (hnp : S.notPorted = false) : RoundOut Φ S S.substituteRoundG := by
  have D := dr_W hS hl hp
  have hdb : ∀ a b, S.BinWatched a b → Implied Φ [a, b] := fun a b h => hS.inv.db [a, b] (Or.inr ⟨a, b, h, rfl⟩)
  have hsym : ∀ a b, S.BinWatched a b → S.BinWatched b a := fun a b h => (hS.inv.ws.bin a b h).1
  rw [substituteRound_eq]
  generalize S.determineRepresentativesG = DR at D
  obtain ⟨repr, s1⟩ := DR
  dsimp only at D ⊢
  by_cases hn1 : s1.notPorted = true
  · rw [ite_eq_left hn1]; exact Or.inl ⟨hn1, rfl⟩
  rw [ite_eq_right hn1]
  rcases D with D | ⟨d1, d2, d3⟩ | ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩
  · exact absurd D hn1
  · rw [roundTail_incons _ _ d1]; exact Or.inr (Or.inl ⟨d1, d2, d3⟩)
  · have hP : S1Pre Φ s1 s1.arena :=
      ⟨by rw [upd_arena_self rfl]; exact d4, rfl, d4.inv.layout, d5, d6, searchInv_hi d4, LargeOK.of_searchInv d4⟩
    rcases round_after hP d3 d8 hdb hsym d10 d9 d1 (by rw [d2, hnp]) with h | ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h1, h2, h3, h4, (d7.cov d4.inv.core).trans h5⟩)

/-- The later rounds, with binary watches only. -/
theorem round_B {S : Solver} (hB : BSt Φ S) (hnp : S.notPorted = false) : RoundOut Φ S S.substituteRoundG := by
  have D := dr_B hB
  have hdb : ∀ a b, S.BinWatched a b → Implied Φ [a, b] := fun a b h => hB.shd.inv.db [a, b] (Or.inr ⟨a, b, h, rfl⟩)
  have hsym : ∀ a b, S.BinWatched a b → S.BinWatched b a := fun a b h => (hB.shd.inv.ws.bin a b h).1
  rw [substituteRound_eq]
  generalize S.determineRepresentativesG = DR at D
  obtain ⟨repr, s1⟩ := DR
  dsimp only at D ⊢
  by_cases hn1 : s1.notPorted = true
  · rw [ite_eq_left hn1]; exact Or.inl ⟨hn1, rfl⟩
  rw [ite_eq_right hn1]
  rcases D with D | ⟨d1, d2, d3⟩ | ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩
  · exact absurd D hn1
  · rw [roundTail_incons _ _ d1]; exact Or.inr (Or.inl ⟨d1, d2, d3⟩)
  · have hP : S1Pre Φ s1 (gAll s1.arena) :=
      ⟨d4.shd, sh_refsL d4.lay, d4.lay, d4.level, d4.prop, fun l b r hm _ => d4.large l b r hm, LargeOK.of_bst d4⟩
    rcases round_after hP d3 d7 hdb hsym d9 d8 d1 (by rw [d2, hnp]) with h | ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h1, h2, h3, h4, (cov_of_sh d4.lay d5 d6).trans h5⟩)

/-- The state after the rounds. -/
def SLOut (Φ : (Nat → Bool) → Prop) (S0 t : Solver) : Prop :=
  t.notPorted = true ∨ (t.inconsistent = true ∧ (¬ ∃ β, Φ β) ∧ t.level = 0) ∨
  (t.inconsistent = false ∧ t.notPorted = false ∧ BSt Φ t ∧ NoFF t ∧ CovRel S0 t)

theorem RoundOut.lout {S0 S : Solver} {R : Bool × Solver} (h : RoundOut Φ S R) (hc : CovRel S0 S) : SLOut Φ S0 R.2 := by
  rcases h with h | h | ⟨h1, h2, h3, h4, h5⟩
  · exact Or.inl h.1
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h1, h2, h3, h4, hc.trans h5⟩)

/-- A step of the rounds loop. -/
theorem loop_step {S0 s : Solver} {complete : Bool} {round maxRounds : Nat} (hr : round ≤ maxRounds)
    (hc : CovRel S0 s) (RO : RoundOut Φ s s.substituteRoundG)
    (ih : ∀ t, t.inconsistent = false → t.notPorted = false → BSt Φ t → NoFF t → CovRel S0 t →
      SLOut Φ S0 (substituteRoundsLoopG complete (round + 1) maxRounds t)) :
    SLOut Φ S0 (substituteRoundsLoopG complete round maxRounds s) := by
  have hmore := substituteRound_more s
  rw [substituteRoundsLoopG, ite_eq_left hr]
  dsimp only
  generalize s.substituteRoundG = R at RO hmore
  obtain ⟨more, s'⟩ := R
  dsimp only at RO hmore ⊢
  cases more
  · exact RO.lout hc
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    split
    · exact RO.lout hc
    · rcases RO with h | h | ⟨h1, h2, h3, h4, h5⟩
      · simp at h
      · rw [hmore rfl] at h; simp at h
      · exact ih s' h1 h2 h3 h4 (hc.trans h5)

theorem roundsLoop_spec {S0 : Solver} (complete : Bool) (maxRounds : Nat) :
    ∀ k round s, maxRounds + 1 - round = k → s.inconsistent = false → s.notPorted = false → BSt Φ s → NoFF s →
      CovRel S0 s → SLOut Φ S0 (substituteRoundsLoopG complete round maxRounds s) := by
  intro k
  induction k with
  | zero =>
    intro round s hk h1 h2 h3 h4 h5
    rw [substituteRoundsLoopG, ite_eq_right (by omega)]
    exact Or.inr (Or.inr ⟨h1, h2, h3, h4, h5⟩)
  | succ k ih =>
    intro round s hk h1 h2 h3 h4 h5
    by_cases hr : round ≤ maxRounds
    · exact loop_step hr h5 (round_B h3 h2) (fun t t1 t2 t3 t4 t5 => ih (round + 1) t (by omega) t1 t2 t3 t4 t5)
    · rw [substituteRoundsLoopG, ite_eq_right hr]
      exact Or.inr (Or.inr ⟨h1, h2, h3, h4, h5⟩)

/-- The rounds from a search state. -/
theorem roundsTop {S : Solver} (complete : Bool) (hS : SearchInv Φ S) (hl : S.level = 0)
    (hp : S.propagate = S.trailL.length) (hnp : S.notPorted = false) (h1 : 1 ≤ S.options.substituterounds) :
    SLOut Φ S (substituteRoundsLoopG complete 1 S.options.substituterounds S) :=
  loop_step h1 (CovRel.refl S) (round_W hS hl hp hnp)
    (fun t t1 t2 t3 t4 t5 => roundsLoop_spec complete _ _ 2 t rfl t1 t2 t3 t4 t5)

end Rounds

section Wrapper
variable {Φ : (Nat → Bool) → Prop}

/-- Watching the large clauses only changes the watches and the arena. -/
theorem wlc_frame {t : Solver} (hB : BSt Φ t) : ∃ W A, t.watchLargeClauses = { t with watches := W, arena := A } := by
  have hws : (sh t).WatchStruct := hB.shd.inv.ws
  have hval : ∀ n ∈ t.arena.chain 0 t.arena.sizeWards, t.arena.garbage n = false → ∀ x ∈ t.arena.litsL n,
      x.toNat < t.watches.size ∧ x.toNat < 2 ^ 31 := by
    intro n hn hg x hx
    have := validLit_lt ((hB.live n ⟨hn, hg⟩).2.2 x hx)
    have := hws.watchesSize; have := hws.varsBound
    constructor <;> (simp only [sh] at *; omega)
  have h2 : ∀ n ∈ t.arena.chain 0 t.arena.sizeWards, t.arena.garbage n = false → 2 ≤ (t.arena.size n).toNat :=
    fun n hn hg => by have := (hB.live n ⟨hn, hg⟩).1; omega
  have hI := watchLargeClauses_spec hB.lay hval h2 hws.words
  exact ⟨_, _, (eq_of_stripRW hI.frame).symm⟩

/-- `kissat_substitute` keeps the probing invariants. -/
theorem substitute_ok' (Φ : (Nat → Bool) → Prop) (s0 : Solver) : PStepOK Φ s0 (substituteG false) := by
  intro t hn h
  unfold substituteG
  by_cases hinc' : t.inconsistent = true
  · rw [ite_eq_left hinc']; exact Or.inr h
  rw [ite_eq_right hinc']
  have hinc : t.inconsistent = false := by simpa using hinc'
  dsimp only
  have hu : PRes Φ s0 { t with largeClausesWatchedAfterBinaryClauses := false } :=
    PStepOK.of_sfr (f := fun t => { t with largeClausesWatchedAfterBinaryClauses := false })
      (fun t => Or.inl (by sf_rfl)) t hn h
  split
  · exact hu
  split
  · exact hu
  obtain ⟨hS, hC, hl, hp, -⟩ := h.2 hinc
  have hfr : SFr { t with largeClausesWatchedAfterBinaryClauses := false } t := by sf_rfl
  have hnu : ({ t with largeClausesWatchedAfterBinaryClauses := false } : Solver).notPorted = false := hn
  generalize { t with largeClausesWatchedAfterBinaryClauses := false } = u at hu hfr hnu ⊢
  have hSu := hfr.searchInv hS
  have hlu : u.level = 0 := by rw [hfr.same.level]; exact hl
  have hpu : u.propagate = u.trailL.length := by rw [hfr.same.propagate, hp]; unfold trailL; rw [hfr.same.asg]
  have hCu : Cont Φ s0 Φ u := hC.trans (hfr.imono.cont hSu.inv.core)
  have LO := roundsTop false hSu hlu hpu hnu hSu.imp.2.2.2.2.substituterounds
  unfold substituteRoundsG
  dsimp only
  generalize substituteRoundsLoopG false 1 u.options.substituterounds u = L at LO
  rcases LO with h1 | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩
  · rw [ite_eq_left (by simp [h1])]; exact Or.inl h1
  · rw [ite_eq_left (by simp [h1])]; exact Or.inr ⟨fun _ => ⟨h2, h3⟩, fun e => by rw [h1] at e; simp at e⟩
  rw [ite_eq_right (by simp [h1, h2])]
  have hF := bst_final h3 h4
  have hCF := cov_final h3
  obtain ⟨W, A, hWA⟩ := wlc_frame h3
  generalize hT : ({ L.watchLargeClauses with largeClausesWatchedAfterBinaryClauses := true, propagate := 0 } : Solver) = T
    at hF hCF
  have hlT : T.level = 0 := by rw [← hT, hWA]; exact h3.level
  have hiT : T.inconsistent = false := by rw [← hT, hWA]; exact h1
  obtain ⟨p1, p2, -, -, p5, p6⟩ := probingProp_root hF hlT
  right
  refine ⟨fun e => ?_, fun e => ?_⟩
  · cases hc : (T.probingPropagateG none true).2
    · rw [(p5 hc).2.2.2, hiT] at e; simp at e
    · exact ⟨(p6 (by rw [hc]; simp)).2, p2⟩
  · cases hc : (T.probingPropagateG none true).2
    · obtain ⟨q1, q2, q3, -⟩ := p5 hc
      exact ⟨q1, ((hCu.trans ⟨id, h5⟩).trans ⟨id, hCF⟩).trans (p1.cont q1.inv.core), p2, q2, q3⟩
    · rw [(p6 (by rw [hc]; simp)).1] at e; simp at e

end Wrapper

end Solver
end LeanKissat
