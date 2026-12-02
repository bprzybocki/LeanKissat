import LeanKissat.Proofs.SubstCov

/-!
# The loop of `remove_representative_equivalences`

`REInv`: the state of the loop from `s3` (binary watches only): the eliminated variables below the
current index are eliminated, all other fields of `s3` are unchanged (`stR`).
-/

namespace LeanKissat
namespace Solver

section RE
variable {Φ : (Nat → Bool) → Prop}

/-- The solver without the fields written by the elimination of a variable. -/
def stR (s : Solver) : Solver :=
  { s with
    stats := default, flags := default, active := 0, queue := default, scores := default
    importLit := default, importBits := default, eliminated := default, extend := #[]
    asg := { s.asg with unassigned := 0 } }

theorem stR_meF (s : Solver) (x : UInt32) : stR (meF s x) = stR s := by
  unfold meF deactivateVariable stR
  simp only [setVarFlag]
  split <;> rfl

theorem stR_markElim (s : Solver) (x : UInt32) : stR (s.markEliminatedVariable x) = stR s := by
  rw [markElim_eq, ← stR_meF s x]
  have : (meF s x).asg = s.asg := (meF_same s x).asg
  unfold stR; rw [this]
  try rfl

theorem stR_ext (s : Solver) (E : Array Extension) : stR { s with extend := E } = stR s := rfl

theorem reBody_frame (repr : Array UInt32) (idx : Nat) (s : Solver) :
    reBody repr idx s = { (INC! s substituted).markEliminatedVariable (UInt32.ofNat idx) with
      extend := (reBody repr idx s).extend } := by
  unfold reBody
  dsimp only
  generalize (INC! s substituted).markEliminatedVariable (UInt32.ofNat idx) = M
  have W : ∀ (N : Solver) (a b : Lit), N = { M with extend := N.extend } →
      N.weakenBinary a b = { M with extend := (N.weakenBinary a b).extend } := by
    intro N a b hN
    have b1 := (weakenBinary_ext N a b).1
    generalize N.weakenBinary a b = Q at b1 ⊢
    rw [hN] at b1; exact b1
  have U : ∀ (N : Solver) (a : Lit), N = { M with extend := N.extend } →
      N.weakenUnit a = { M with extend := (N.weakenUnit a).extend } := by
    intro N a hN
    have b1 := (weakenUnit_ext N a).1
    generalize N.weakenUnit a = Q at b1 ⊢
    rw [hN] at b1; exact b1
  split
  · split <;> split
    · exact W _ _ _ (W M _ _ rfl)
    · exact W M _ _ rfl
    · exact W M _ _ rfl
    · rfl
  · exact U _ _ (W M _ _ rfl)

theorem stR_reBody (repr : Array UInt32) (idx : Nat) (s : Solver) : stR (reBody repr idx s) = stR s := by
  rw [reBody_frame, stR_ext, stR_markElim]; rfl

/-- The facts on the state before the loop. -/
structure RECtx (Φ : (Nat → Bool) → Prop) (s3 : Solver) (repr : Array UInt32) (e : Array Bool) : Prop where
  bst : BSt Φ s3
  esz : e.size = s3.vars.toNat
  pre : ∀ j < e.size, e[j]! = true → ElimPre (sh s3) (UInt32.ofNat j) ∧
    RepPre (sh s3) (UInt32.ofNat j) (rpA repr (LIT (UInt32.ofNat j)))
  repv : ∀ j < e.size, e[j]! = true → e[(IDX (rpA repr (LIT (UInt32.ofNat j)))).toNat]! = false
  live : ∀ r, s3.LiveRef r → ∀ l ∈ s3.clauseL r, e[(IDX l).toNat]! = false

/-- The state of the loop before index `idx`. -/
structure REInv (Φ : (Nat → Bool) → Prop) (s3 : Solver) (repr : Array UInt32) (e : Array Bool) (idx : Nat)
    (t : Solver) : Prop where
  bst : BSt Φ t
  fr : stR t = stR s3
  fl : ∀ v, (idx ≤ v ∨ e[v]! = false) → t.flags.get! v = s3.flags.get! v
  imp : ∀ e', t.Imported e' ↔ s3.Imported e' ∧ ∀ j < idx, j < e.size → e[j]! = true → e' ≠ eOf s3 (UInt32.ofNat j)
  elim : ∀ e', t.ElimImp e' ↔ s3.ElimImp e' ∨ ∃ j < idx, j < e.size ∧ e[j]! = true ∧ e' = eOf s3 (UInt32.ofNat j)
  lits : ∀ e', t.Imported e' → t.importLit.get! e' = s3.importLit.get! e'

theorem REInv.start {s3 : Solver} {repr : Array UInt32} {e : Array Bool} (h : RECtx Φ s3 repr e) :
    REInv Φ s3 repr e 0 s3 :=
  ⟨h.bst, rfl, fun _ _ => rfl, fun _ => ⟨fun h => ⟨h, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩, fun h => h.1⟩,
    fun _ => ⟨fun h => Or.inl h, fun h => h.elim id (fun ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _))⟩,
    fun _ _ => rfl⟩

theorem stR_fields {t u : Solver} (h : stR t = stR u) :
    t.arena = u.arena ∧ t.watches = u.watches ∧ t.vars = u.vars ∧ t.level = u.level ∧ t.propagate = u.propagate ∧
    t.asg.values = u.asg.values ∧ t.asg.trail = u.asg.trail ∧ t.exportMap = u.exportMap ∧ t.delayed = u.delayed ∧
    t.asg.aLevel = u.asg.aLevel ∧ t.options = u.options := by
  have g : ∀ {α : Type} (f : Solver → α), (∀ y, f (stR y) = f y) → f t = f u := by
    intro α f hf; rw [← hf t, ← hf u, h]
  exact ⟨g (·.arena) (fun _ => rfl), g (·.watches) (fun _ => rfl), g (·.vars) (fun _ => rfl),
    g (·.level) (fun _ => rfl), g (·.propagate) (fun _ => rfl), g (·.asg.values) (fun _ => rfl),
    g (·.asg.trail) (fun _ => rfl), g (·.exportMap) (fun _ => rfl), g (·.delayed) (fun _ => rfl),
    g (·.asg.aLevel) (fun _ => rfl), g (·.options) (fun _ => rfl)⟩

theorem inDB_congr' {t u : Solver} (ha : t.arena = u.arena) (hw : t.watches = u.watches) (c : List Lit) :
    t.InDB c ↔ u.InDB c := by
  unfold InDB LiveRef refsL clauseL BinWatched entries watchesOf; rw [ha, hw]

/-- One eliminated variable of the loop. -/
theorem re_step {s3 t : Solver} {repr : Array UInt32} {e : Array Bool} {idx : Nat} (hC : RECtx Φ s3 repr e)
    (hI : REInv Φ s3 repr e idx t) (hidx : idx < e.size) (he : e[idx]! = true) :
    REInv Φ s3 repr e (idx + 1) (reBody repr idx t) ∧ ElimPre (sh t) (UInt32.ofNat idx) ∧
    RepPre (sh t) (UInt32.ofNat idx) (rpA repr (LIT (UInt32.ofNat idx))) := by
  obtain ⟨hEP, hRP⟩ := hC.pre idx hidx he
  obtain ⟨Fa, Fw, Fv, Fl, Fp, Fval, Ftr, Fexp, -, -, -⟩ := stR_fields hI.fr
  have hv30 : t.vars.toNat < 2 ^ 30 := hI.bst.shd.inv.ws.varsBound
  have hvs : s3.vars.toNat < 2 ^ 30 := by rw [← Fv]; exact hv30
  have hidL : idx < 2 ^ 30 := by have := hC.esz; omega
  have hidx' : (UInt32.ofNat idx).toNat = idx := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  have hx31 : (UInt32.ofNat idx).toNat < 2 ^ 31 := by rw [hidx']; omega
  have hflx : t.flags.get! (UInt32.ofNat idx).toNat = s3.flags.get! (UInt32.ofNat idx).toNat :=
    hI.fl _ (Or.inl (by rw [hidx']; exact Nat.le_refl _))
  have hasgF : ∀ v, asgF t.asg v = asgF s3.asg v := fun v => by unfold asgF; rw [Fval]
  have hdbS : ∀ c, (sh t).InDB c ↔ (sh s3).InDB c :=
    inDB_congr' (by show gAll t.arena = gAll s3.arena; rw [Fa]) Fw
  have hEP' : ElimPre (sh t) (UInt32.ofNat idx) :=
    ⟨by show _ < t.vars.toNat; rw [Fv]; exact hEP.lt,
     by show actF t.flags _ = true; unfold actF; rw [hflx]; exact hEP.act,
     by show asgF t.asg _ = false; rw [hasgF]; exact hEP.un,
     fun c hc => hEP.db c ((hdbS c).mp hc)⟩
  have hrv := hC.repv idx hidx he
  have hRP' : RepPre (sh t) (UInt32.ofNat idx) (rpA repr (LIT (UInt32.ofNat idx))) := by
    refine ⟨by unfold ValidLit; show _ < t.vars.toNat; rw [Fv]; exact hRP.valid, hRP.ne, ?_⟩
    show nvF t.flags t.asg _ = false
    have := hRP.nv
    unfold nvF at this ⊢; unfold actF at this ⊢
    rw [hI.fl _ (Or.inr hrv), hasgF]; exact this
  refine ⟨?_, hEP', hRP'⟩
  -- the state after the step
  have hY := hI.bst.shd
  have hsh : SearchInv Φ (sh (reBody repr idx t)) := by
    rw [sh_reBody]; exact reBody_searchInv hY repr idx hEP' hRP'
  have hfr2 : stR (reBody repr idx t) = stR t := stR_reBody repr idx t
  obtain ⟨Ga, Gw, Gv, Gl, Gp, Gval, Gtr, Gexp, -, -, -⟩ := stR_fields hfr2
  have hframe := reBody_frame repr idx t
  have hMe := markElim_eq (INC! t substituted) (UInt32.ofNat idx)
  have hfl2 : ∀ v, v ≠ (UInt32.ofNat idx).toNat → (reBody repr idx t).flags.get! v = t.flags.get! v := by
    intro v hv
    rw [hframe]
    show ((INC! t substituted).markEliminatedVariable (UInt32.ofNat idx)).flags.get! v = _
    rw [hMe]; exact meF_flag_ne _ _ v hv
  -- the import data
  have hImpT : ImportOK (INC! t substituted) := hY.imp.congr rfl rfl rfl rfl
  obtain ⟨M0, MI, ML, -, -, MImpB, MImp, MEl, MLne, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    markElim_imp (Y := INC! t substituted) hImpT hY.act.units hY.act.core hEP'.lt hx31 hEP'.act
  have hIB : (reBody repr idx t).importBits = ((INC! t substituted).markEliminatedVariable (UInt32.ofNat idx)).importBits := by
    rw [hframe]
  have hIL : (reBody repr idx t).importLit = ((INC! t substituted).markEliminatedVariable (UInt32.ofNat idx)).importLit := by
    rw [hframe]
  have heOf : eOf (INC! t substituted) (UInt32.ofNat idx) = eOf s3 (UInt32.ofNat idx) := by
    unfold eOf; show (t.exportMap.get! _).toNat = _; rw [Fexp]
  have hImpE : ∀ e', (reBody repr idx t).Imported e' ↔ (INC! t substituted).Imported e' ∧
      e' ≠ eOf s3 (UInt32.ofNat idx) := by
    intro e'; rw [← heOf, ← MImp e']; unfold Imported; rw [hIB]
  have hElE : ∀ e', (reBody repr idx t).ElimImp e' ↔ (INC! t substituted).ElimImp e' ∨
      e' = eOf s3 (UInt32.ofNat idx) := by
    intro e'; rw [← heOf, ← MEl e']; unfold ElimImp; rw [hIB]
  refine ⟨⟨hsh, by rw [Ga]; exact hI.bst.lay, by rw [Gl]; exact hI.bst.level,
      by rw [Gp, hI.bst.prop]; unfold trailL; rw [Gtr],
      by show ∀ i, i < 2 * (reBody repr idx t).vars.toNat → WAllBin (reBody repr idx t).watches[i]! _
         rw [Gw, Gv]; exact hI.bst.allBin,
      fun l b r hm => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr y hy => ?_,
      hI.bst.xl.congr Ga (by have := congrArg LKey hfr2; exact this)⟩,
    hfr2.trans hI.fr, fun v hv => ?_, fun e' => ?_, fun e' => ?_, fun e' he' => ?_⟩
  · have hm' : WEntry.large b r ∈ t.entries l := by unfold entries watchesOf at hm ⊢; rw [← Gw]; exact hm
    obtain ⟨g1, g2⟩ := hI.bst.large l b r hm'
    exact ⟨by unfold refsL; rw [Ga]; exact g1, by rw [Ga]; exact g2⟩
  · have hr' : t.LiveRef r := by unfold LiveRef refsL at hr ⊢; rw [← Ga]; exact hr
    obtain ⟨l1, l2, l3⟩ := hI.bst.live r hr'
    refine ⟨by rw [Ga]; exact l1, by unfold clauseL; rw [Ga]; exact l2, fun x hx => ?_⟩
    unfold clauseL at hx; rw [Ga] at hx
    have := l3 x hx; unfold ValidLit at this ⊢; rw [Gv]; exact this
  · have hr' : t.LiveRef r := by unfold LiveRef refsL at hr ⊢; rw [← Ga]; exact hr
    have := hI.bst.db r hr'; unfold clauseL at this ⊢; rw [Ga]; exact this
  · have hr' : t.LiveRef r := by unfold LiveRef refsL at hr ⊢; rw [← Ga]; exact hr
    unfold clauseL at hy; rw [Ga] at hy
    have hy' : y ∈ t.clauseL r := hy
    have hold := hI.bst.act r hr' y hy'
    have hr3 : s3.LiveRef r := by unfold LiveRef refsL at hr' ⊢; rw [← Fa]; exact hr'
    have hel := hC.live r hr3 y (by unfold clauseL at hy' ⊢; rw [← Fa]; exact hy')
    have hne : (IDX y).toNat ≠ (UInt32.ofNat idx).toNat := by
      intro h; rw [h, hidx'] at hel; rw [hel] at he; simp at he
    unfold nvF at hold ⊢; unfold actF at hold ⊢; unfold asgF at hold ⊢
    rw [hfl2 _ hne, Gval]; exact hold
  · have hvx : v ≠ (UInt32.ofNat idx).toNat := by
      rw [hidx']; intro h; subst h
      rcases hv with h | h
      · omega
      · rw [h] at he; simp at he
    rw [hfl2 v hvx]
    exact hI.fl v (hv.imp (fun h => by omega) id)
  · have hII : (INC! t substituted).Imported e' ↔ t.Imported e' := Iff.rfl
    rw [hImpE, hII, hI.imp]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun j hj hje hej => ?_⟩
      by_cases hjx : j = idx
      · subst hjx; exact h3
      · exact h2 j (by omega) hje hej
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun j hj hje hej => h2 j (by omega) hje hej⟩, h2 idx (by omega) hidx he⟩
  · have hII : (INC! t substituted).ElimImp e' ↔ t.ElimImp e' := Iff.rfl
    rw [hElE, hII, hI.elim]
    constructor
    · rintro ((h | ⟨j, hj, hje, hej, rfl⟩) | rfl)
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, hje, hej, rfl⟩
      · exact Or.inr ⟨idx, by omega, hidx, he, rfl⟩
    · rintro (h | ⟨j, hj, hje, hej, rfl⟩)
      · exact Or.inl (Or.inl h)
      · by_cases hjx : j = idx
        · subst hjx; exact Or.inr rfl
        · exact Or.inl (Or.inr ⟨j, by omega, hje, hej, rfl⟩)
  · obtain ⟨h1, h2⟩ := (hImpE e').mp he'
    rw [hIL, MLne e' (by rw [heOf]; exact h2)]
    exact hI.lits e' h1

/-- The external literal of the eliminated literal `LIT j` and of its representative. -/
abbrev wlj (s3 : Solver) (j : Nat) : Int := s3.exportLiteral (LIT (UInt32.ofNat j))
abbrev rlj (s3 : Solver) (repr : Array UInt32) (j : Nat) : Int := s3.exportLiteral (rpA repr (LIT (UInt32.ofNat j)))

/-- The constraint on the assignments before the eliminations from `idx` on. -/
def HC (s3 : Solver) (repr : Array UInt32) (e : Array Bool) (idx : Nat) (Base : (Nat → Bool) → Prop)
    (α : Nat → Bool) : Prop :=
  Base α ∧ ∀ j, idx ≤ j → j < e.size → e[j]! = true → Ext.tval α (wlj s3 j) = Ext.tval α (rlj s3 repr j)

/-- The assignments after the loop: independent of the eliminated variables, and with the values of
  the fixed representatives. -/
structure BaseOK (s3 : Solver) (repr : Array UInt32) (e : Array Bool) (Base : (Nat → Bool) → Prop) : Prop where
  ind : ∀ j < e.size, e[j]! = true → ∀ α b, Base α → Base (Ext.upd α (eOf s3 (UInt32.ofNat j)) b)
  tr : ∀ j < e.size, e[j]! = true → s3.IsTrue (rpA repr (LIT (UInt32.ofNat j))) → ∀ α, Base α →
    Ext.tval α (rlj s3 repr j) = true
  fa : ∀ j < e.size, e[j]! = true → s3.IsFalse (rpA repr (LIT (UInt32.ofNat j))) → ∀ α, Base α →
    Ext.tval α (rlj s3 repr j) = false

/-- The export map is injective on the variables that are not eliminated. -/
theorem exp_inj {Y : Solver} (hU : UnitsOK Y) (hv30 : Y.vars.toNat < 2 ^ 30) {v w : Nat} (hv : v < Y.vars.toNat)
    (hw : w < Y.vars.toNat) (hev : elimF Y.flags v = false) (hew : elimF Y.flags w = false)
    (h : Y.exportMap.get! v = Y.exportMap.get! w) : v = w := by
  have nE : ∀ u, u < Y.vars.toNat → elimF Y.flags u = false → ¬ Y.ElimImp (Y.exportMap.get! u).toNat := by
    intro u hu he hE; have := (hU.2.2.2.2.2 u hu).mpr hE; rw [he] at this; simp at this
  have hl : ∀ u, u < Y.vars.toNat → elimF Y.flags u = false →
      Y.importLit.get! (Y.exportMap.get! u).toNat = LIT (UInt32.ofNat u) := by
    intro u hu he
    rcases (hU.1 u hu).2 with h1 | h1
    · exact absurd h1 (nE u hu he)
    · exact h1.2
  have e1 := hl v hv hev
  rw [h, hl w hw hew] at e1
  have := LIT_inj (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega)
    (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega) e1
  have := congrArg UInt32.toNat this
  rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega), UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]
    at this
  exact this.symm

/-- The export facts of the eliminated variables of the loop. -/
theorem re_exports {s3 : Solver} {repr : Array UInt32} {e : Array Bool} (hC : RECtx Φ s3 repr e) {j : Nat}
    (hj : j < e.size) (hej : e[j]! = true) :
    (UInt32.ofNat j).toNat = j ∧ (UInt32.ofNat j).toNat < 2 ^ 31 ∧ 0 < eOf s3 (UInt32.ofNat j) ∧
    0 < (s3.exportMap.get! (IDX (rpA repr (LIT (UInt32.ofNat j)))).toNat).toNat ∧
    (∀ k < e.size, e[k]! = true → eOf s3 (UInt32.ofNat k) = eOf s3 (UInt32.ofNat j) → k = j) ∧
    (∀ k < e.size, e[k]! = true →
      (s3.exportMap.get! (IDX (rpA repr (LIT (UInt32.ofNat k)))).toNat).toNat ≠ eOf s3 (UInt32.ofNat j)) := by
  have hY := hC.bst.shd
  have hU : UnitsOK s3 := hY.act.units
  have hA : ActF s3.flags s3.asg s3.vars.toNat := hY.act.core
  have hv30 : s3.vars.toNat < 2 ^ 30 := hY.inv.ws.varsBound
  have hof : ∀ k, k < e.size → (UInt32.ofNat k).toNat = k := fun k hk =>
    UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; have := hC.esz; omega)
  have hel : ∀ k < e.size, e[k]! = true → elimF s3.flags k = false := by
    intro k hk hek
    have := (hC.pre k hk hek).1
    have hnv : nvF s3.flags s3.asg k = false := by
      unfold nvF; have h1 := this.act; rw [hof k hk] at h1; rw [show actF s3.flags k = true from h1]; rfl
    exact hA.elim_of_nv (by have := hC.esz; omega) hnv
  have helr : ∀ k < e.size, e[k]! = true → elimF s3.flags (IDX (rpA repr (LIT (UInt32.ofNat k)))).toNat = false := by
    intro k hk hek
    have hR := (hC.pre k hk hek).2
    exact hA.elim_of_nv hR.valid hR.nv
  have hlt : ∀ k < e.size, k < s3.vars.toNat := fun k hk => by have := hC.esz; omega
  refine ⟨hof j hj, by rw [hof j hj]; have := hC.esz; omega, ?_, ?_, fun k hk hek heq => ?_, fun k hk hek heq => ?_⟩
  · have := (hU.1 j (hlt j hj)).1; unfold eOf; rw [hof j hj]; exact this
  · exact (hU.1 _ (hC.pre j hj hej).2.valid).1
  · unfold eOf at heq; rw [hof k hk, hof j hj] at heq
    exact exp_inj hU hv30 (hlt k hk) (hlt j hj) (hel k hk hek) (hel j hj hej) (UInt32.toNat_inj.mp heq)
  · unfold eOf at heq; rw [hof j hj] at heq
    have := exp_inj hU hv30 (hC.pre k hk hek).2.valid (hlt j hj) (helr k hk hek) (hel j hj hej) (UInt32.toNat_inj.mp heq)
    have hr := hC.repv k hk hek
    rw [this] at hr; rw [hr] at hej; simp at hej

/-- The loop of `remove_representative_equivalences`. -/
theorem re_loop {s3 : Solver} {repr : Array UInt32} {e : Array Bool} (hC : RECtx Φ s3 repr e) :
    ∀ k idx t, e.size - idx = k → idx ≤ e.size → REInv Φ s3 repr e idx t →
      REInv Φ s3 repr e e.size (removeEquivalences repr e idx t) ∧
      ∀ (F : Std.Sat.CNF Nat) Base, BaseOK s3 repr e Base → Ext.Rec F t.extTop (HC s3 repr e idx Base) →
        Ext.Rec F (removeEquivalences repr e idx t).extTop Base := by
  intro k
  induction k with
  | zero =>
    intro idx t hk hle hI
    have hidx : idx = e.size := by omega
    subst hidx
    rw [removeEquivalences_eq, ite_eq_right (Nat.lt_irrefl _)]
    refine ⟨hI, fun F Base _ hR => hR.mono (fun α h => ⟨h, fun j hj hj' => absurd hj' (by omega)⟩)⟩
  | succ k ih =>
    intro idx t hk hle hI
    have hidx : idx < e.size := by omega
    rw [removeEquivalences_eq, ite_eq_left hidx]
    by_cases he : e[idx]! = true
    · rw [ite_eq_right (by simp [he])]
      obtain ⟨hI', hEP, hRP⟩ := re_step hC hI hidx he
      obtain ⟨o1, o2⟩ := ih (idx + 1) _ (by omega) (by omega) hI'
      refine ⟨o1, fun F Base hB hR => o2 F Base hB ?_⟩
      obtain ⟨Fa, Fw, Fv, Fl, Fp, Fval, Ftr, Fexp, -, -, -⟩ := stR_fields hI.fr
      have hc : t.Core := core_congr (t := t) (v := sh t) rfl rfl hI.bst.shd.inv.core
      obtain ⟨x1, x2, x3, x4, x5, x6⟩ := re_exports hC hidx he
      have hel : ∀ l, t.exportLiteral l = s3.exportLiteral l := fun l => by unfold exportLiteral; rw [Fexp]
      have heOf : ∀ y, eOf t y = eOf s3 y := fun y => by unfold eOf; rw [Fexp]
      have hT : ∀ l, t.IsTrue l ↔ s3.IsTrue l := fun l => by unfold IsTrue; rw [Fval]
      have hF : ∀ l, t.IsFalse l ↔ s3.IsFalse l := fun l => by unfold IsFalse; rw [Fval]
      have hexpm : t.exportMap.get! (IDX (rpA repr (LIT (UInt32.ofNat idx)))).toNat =
          s3.exportMap.get! (IDX (rpA repr (LIT (UInt32.ofNat idx)))).toNat := by rw [Fexp]
      refine reBody_cov hc repr idx x2 (by rw [heOf]; exact x3) (by rw [hexpm]; exact x4)
        (by rw [hexpm, heOf]; exact x6 idx hidx he) (fun α b hG => ⟨?_, fun j hj hj' hej => ?_⟩)
        (fun ht α hG => by rw [hel]; exact hB.tr idx hidx he ((hT _).mp ht) α hG.1)
        (fun hf α hG => by rw [hel]; exact hB.fa idx hidx he ((hF _).mp hf) α hG.1) ?_
      · rw [heOf]; exact hB.ind idx hidx he α b hG.1
      · obtain ⟨-, y2, y3, y4, -, -⟩ := re_exports hC hj' hej
        have hjx : j ≠ idx := by omega
        have n1 : (wlj s3 j).natAbs ≠ eOf t (UInt32.ofNat idx) := by
          rw [exportLiteral_LIT s3 _ y2 y3, heOf]
          intro h; exact hjx (x5 j hj' hej h)
        have n2 : (rlj s3 repr j).natAbs ≠ eOf t (UInt32.ofNat idx) := by
          rw [exportLiteral_natAbs s3 _ y4, heOf]; exact x6 j hj' hej
        rw [Ext.tval_upd_ne α b n1, Ext.tval_upd_ne α b n2]
        exact hG.2 j hj hj' hej
      · refine hR.mono (fun α ⟨hG, heq⟩ => ⟨hG.1, fun j hj hj' hej => ?_⟩)
        by_cases hjx : j = idx
        · subst hjx; rw [hel, hel] at heq; exact heq
        · exact hG.2 j (by omega) hj' hej
    · rw [ite_eq_left (by simp [he])]
      have he' : e[idx]! = false := by simpa using he
      have hI' : REInv Φ s3 repr e (idx + 1) t := by
        refine ⟨hI.bst, hI.fr, fun v hv => hI.fl v (hv.imp (fun h => by omega) id), fun e' => ?_, fun e' => ?_,
          hI.lits⟩
        · rw [hI.imp]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1, fun j hj hje hej => ?_⟩
            by_cases hjx : j = idx
            · subst hjx; rw [he'] at hej; simp at hej
            · exact h2 j (by omega) hje hej
          · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj hje hej => h2 j (by omega) hje hej⟩
        · rw [hI.elim]
          constructor
          · rintro (h | ⟨j, hj, hje, hej, rfl⟩)
            · exact Or.inl h
            · exact Or.inr ⟨j, by omega, hje, hej, rfl⟩
          · rintro (h | ⟨j, hj, hje, hej, rfl⟩)
            · exact Or.inl h
            · by_cases hjx : j = idx
              · subst hjx; rw [he'] at hej; simp at hej
              · exact Or.inr ⟨j, by omega, hje, hej, rfl⟩
      obtain ⟨o1, o2⟩ := ih (idx + 1) t (by omega) (by omega) hI'
      refine ⟨o1, fun F Base hB hR => o2 F Base hB (hR.mono (fun α hα => ⟨hα.1, fun j hj hj' hej => ?_⟩))⟩
      by_cases hjx : j = idx
      · subst hjx; rw [he'] at hej; simp at hej
      · exact hα.2 j (by omega) hj' hej

end RE

end Solver
end LeanKissat
