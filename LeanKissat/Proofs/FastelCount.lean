import LeanKissat.Proofs.FastelElim

/-!
# Counting the resolvents (`resolvents_limited`, `can_fast_resolve`)

The counting of the resolvents of a pivot can learn units, find the formula unsatisfiable, delete
satisfied clauses and strengthen clauses (add a resolvent that subsumes an antecedent and delete the
antecedent). It keeps the invariant `FA` and the frame `CRF`: the watches of the literals of the
pivot, the eliminated flags, the active flag of the pivot and the clause references.
-/

namespace LeanKissat
namespace Solver
section FastelCount
variable {Φ : (Nat → Bool) → Prop}

/-- The frame of a counting step on `x` from `t` to `t'`. -/
structure CRF (x : UInt32) (t t' : Solver) : Prop where
  wx : ∀ l, IDX l = x → t'.watchesOf l = t.watchesOf l
  elim : ∀ v, elimF t'.flags v = elimF t.flags v
  act : actF t'.flags x.toNat = actF t.flags x.toNat
  vars : t'.vars = t.vars
  refs : ∀ r ∈ t.refsL, r ∈ t'.refsL

theorem CRF.refl (x : UInt32) (t : Solver) : CRF x t t := ⟨fun _ _ => rfl, fun _ => rfl, rfl, rfl, fun _ h => h⟩

theorem CRF.trans {x : UInt32} {a b c : Solver} (h1 : CRF x a b) (h2 : CRF x b c) : CRF x a c :=
  ⟨fun l hl => (h2.wx l hl).trans (h1.wx l hl), fun v => (h2.elim v).trans (h1.elim v), h2.act.trans h1.act,
    h2.vars.trans h1.vars, fun r hr => h2.refs r (h1.refs r hr)⟩

theorem XRF.crf {x : UInt32} {t t' : Solver} (h : XRF x t t') : CRF x t t' := ⟨h.wx, h.elim, h.act, h.vars, h.refs⟩

theorem CRF.setClause {x : UInt32} {t t' : Solver} (h : CRF x t t') (C : U32Vec) : CRF x t { t' with clause := C } :=
  ⟨h.wx, h.elim, h.act, h.vars, h.refs⟩

theorem CRF.setMarks {x : UInt32} {t t' : Solver} (h : CRF x t t') (m : ByteArray) : CRF x t { t' with marks := m } :=
  ⟨h.wx, h.elim, h.act, h.vars, h.refs⟩

theorem CRF.setStats {x : UInt32} {t t' : Solver} (h : CRF x t t') (st : Counters) :
    CRF x t { t' with stats := st } :=
  ⟨h.wx, h.elim, h.act, h.vars, h.refs⟩

/-- The outcome of a counting step from `t` to `t'`: an inconsistency at level zero (the formula is
  unsatisfiable), or `FA` and the frame. -/
def CntOut (Φ : (Nat → Bool) → Prop) (E : Solver) (T0 : List Lit) (x : UInt32) (t t' : Solver) : Prop :=
  (t'.inconsistent = true → (¬ ∃ β, Φ β) ∧ t'.level = 0) ∧ (t'.inconsistent = false → FA Φ E T0 t' ∧ CRF x t t')

theorem SOut.cout {E t t' : Solver} {T0 : List Lit} {x : UInt32} {K : Solver → List (List Lit) → Prop}
    (h : SOut Φ E T0 x t t' K) : CntOut Φ E T0 x t t' :=
  ⟨h.1, fun e => let ⟨F, X, _⟩ := h.2 e; ⟨F, X.crf⟩⟩

theorem CntOut.of {E t t' : Solver} {T0 : List Lit} {x : UInt32} (F : FA Φ E T0 t') (X : CRF x t t') :
    CntOut Φ E T0 x t t' :=
  ⟨fun e => absurd (F.incons.symm.trans e) (by simp), fun _ => ⟨F, X⟩⟩

theorem CntOut.keep {E t : Solver} {T0 : List Lit} {x : UInt32} (h : FA Φ E T0 t) : CntOut Φ E T0 x t t :=
  CntOut.of h (CRF.refl x t)

theorem CntOut.pre {E t t1 t' : Solver} {T0 : List Lit} {x : UInt32} (X : CRF x t t1) (h : CntOut Φ E T0 x t1 t') :
    CntOut Φ E T0 x t t' :=
  ⟨h.1, fun e => let ⟨F, X2⟩ := h.2 e; ⟨F, X.trans X2⟩⟩

theorem CntOut.inc {E t : Solver} {T0 : List Lit} {x : UInt32} (h : FA Φ E T0 t) (hu : ¬ ∃ β, Φ β) (t' : Solver)
    (hi : t'.inconsistent = true) (hl : t'.level = t.level) : CntOut Φ E T0 x t t' :=
  ⟨fun _ => ⟨hu, hl.trans h.di.level⟩, fun e => absurd (hi.symm.trans e) (by simp)⟩

theorem mcg_incons (s : Solver) (r : Ref) : (s.markClauseAsGarbage r).inconsistent = s.inconsistent := by
  rw [markClauseAsGarbage_shape]

theorem FA.setStats {E t : Solver} {T0 : List Lit} (h : FA Φ E T0 t) (st : Counters) :
    FA Φ E T0 { t with stats := st } :=
  FA.step2 h (fun _ D => by rw [fv_stats]; exact D.stats st) id h.marks rfl h.trail h.ns

/-- Deleting an irredundant clause that is satisfied or subsumed (up to false literals) by another
  clause, unless out of resources. -/
theorem FA.drop {E t : Solver} {T0 : List Lit} (h : FA Φ E T0 t) (x : UInt32) {c : Ref} (hc : c ∈ t.refsL)
    (hsub : t.outOfResources = false → (∃ z ∈ t.clauseL c, t.IsTrue z) ∨
      ∃ D, FInW (fv t) c D ∧ ∀ y ∈ D, y ∈ t.clauseL c ∨ t.IsFalse y) :
    FA Φ E T0 (t.markClauseAsGarbage c) ∧ CRF x t (t.markClauseAsGarbage c) := by
  have hlay : t.arena.Layout := h.di.lay
  obtain ⟨-, -, m3, m4⟩ := markClauseAsGarbage_lf t c
  have ha := mcg_asg t c
  have htr : (t.markClauseAsGarbage c).trailL = t.trailL := by unfold trailL; rw [ha]
  have hns : ∀ r, (t.markClauseAsGarbage c).LiveRef r → (t.markClauseAsGarbage c).arena.redundant r = false →
      ∀ z ∈ (t.markClauseAsGarbage c).clauseL r, (t.markClauseAsGarbage c).IsTrue z →
        z ∈ (t.markClauseAsGarbage c).trailL.drop T0.length := by
    intro r hr hred z hz hzt
    obtain ⟨-, k2, k3, k4⟩ := mcg_live hlay hc hr
    rw [htr]
    rw [k3] at hz
    exact h.ns r k2 (by rw [← k4]; exact hred) z hz (by unfold IsTrue at hzt ⊢; rw [← ha]; exact hzt)
  have X : CRF x t (t.markClauseAsGarbage c) := ⟨fun l _ => by unfold watchesOf; rw [m3], elimF_mcg t c,
    by rw [m4], mcg_vars t c, fun r hr => by rw [mcg_refsL hlay hc]; exact hr⟩
  refine ⟨?_, X⟩
  cases ho : t.outOfResources
  · rcases hsub ho with hsat | ⟨D, hD, hDc⟩
    · exact (FA.garbageSat h x hc hsat).1
    · exact FA.step2 h (fun S D' => by rw [fv_mcg]; exact D'.garbage hc (D'.cov_sub hc hD hDc))
        (fun e => by rw [← mcg_oor t c]; exact e) (fun j => by rw [mcg_marks]; exact h.marks j) (mcg_prop' t c)
        (by rw [htr]; exact h.trail) hns
  · refine ⟨?_, fun e => by rw [mcg_oor, ho] at e; simp at e, fun j => by rw [mcg_marks]; exact h.marks j,
      by rw [mcg_prop']; exact h.prop, by rw [htr]; exact h.trail, hns⟩
    rw [mcg_prop', fv_mcg]
    exact h.di.garbage hc (CovP.of trivial)

theorem sub_mcg_ne {V : Solver} (hlay : V.arena.Layout) {c : Ref} (hc : c ∈ V.refsL)
    {R : List Lit} (hcR : ∃ z ∈ V.clauseL c, z ∉ R) (h : Sub V R) : Sub (V.markClauseAsGarbage c) R := by
  have ha : (V.markClauseAsGarbage c).asg = V.asg := mcg_asg V c
  have hT : ∀ y, V.IsTrue y → (V.markClauseAsGarbage c).IsTrue y := fun y hy => by unfold IsTrue; rw [ha]; exact hy
  rcases h with ⟨y, hy, ht⟩ | ⟨d, hd, hsub⟩
  · exact Or.inl ⟨y, hy, hT y ht⟩
  · have hw : (V.markClauseAsGarbage c).watches = V.watches := (markClauseAsGarbage_lf V c).2.2.1
    rcases hd with ⟨r, hr, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
    · have hr' : V.LiveRef r := hr
      have hred' : V.arena.redundant r = false := hred
      have hsub' : ∀ y ∈ V.clauseL r, y ∈ R := hsub
      by_cases e : r = c
      · subst e
        obtain ⟨z, hz, hzR⟩ := hcR
        exact absurd (hsub' z hz) hzR
      · obtain ⟨k1, k2, k3⟩ := mcg_live_fwd hlay hc hr' e
        generalize V.markClauseAsGarbage c = M at k1 k2 k3 hT hw ⊢
        refine Or.inr ⟨M.clauseL r, Or.inl ⟨r, k1, k3.trans hred', rfl⟩, ?_⟩
        show ∀ y ∈ M.clauseL r, y ∈ R
        rw [k2]; exact hsub'
    · have hab' : DBin V a b := (bv_bin V a b).mp hab
      generalize V.markClauseAsGarbage c = M at hT hw ⊢
      refine Or.inr ⟨[a, b], Or.inr ⟨a, b, (bv_bin M a b).mpr ?_, rfl⟩, hsub⟩
      unfold DBin watchesOf at hab' ⊢; rw [hw]; exact hab'

/-- Deleting an irredundant clause `c` that contains the clause `R` of the database and a literal
  `L` not in `R`. -/
theorem FA.dropSub {E t : Solver} {T0 : List Lit} (h : FA Φ E T0 t) (x : UInt32) {c : Ref} (hc : c ∈ t.refsL)
    {R : List Lit} {L : Lit} (hS : t.outOfResources = false → Sub (fv t) R)
    (hRc : ∀ y ∈ R, y ∈ t.clauseL c ∨ t.IsFalse y)
    (hLc : L ∈ t.clauseL c) (hLR : L ∉ R) :
    FA Φ E T0 (t.markClauseAsGarbage c) ∧ CRF x t (t.markClauseAsGarbage c) ∧
      ((t.markClauseAsGarbage c).outOfResources = false → Sub (fv (t.markClauseAsGarbage c)) R) := by
  refine ⟨(FA.drop h x hc (fun e => ?_)).1, (FA.drop h x hc (fun e => ?_)).2, fun e => ?_⟩
  rotate_right
  · rw [mcg_oor] at e
    rw [fv_mcg]
    exact sub_mcg_ne (V := fv t) h.di.lay hc ⟨L, hLc, hLR⟩ (hS e)
  all_goals
    rcases hS e with ⟨y, hy, ht⟩ | ⟨d, hd, hsub⟩
    · rcases hRc y hy with a | a
      · exact Or.inl ⟨y, a, ht⟩
      · exact absurd ht (isFalse_not_true (s := fv t) a)
    · refine Or.inr ⟨d, ?_, fun y hy => hRc y (hsub y hy)⟩
      rcases hd with ⟨r, hr, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
      · refine Or.inr ⟨r, fun e' => ?_, hr, hred, rfl⟩
        subst e'
        exact hLR (hsub L hLc)
      · exact Or.inl ⟨a, b, (bv_bin _ a b).mp hab, rfl⟩

/-! ### Two binary clauses -/

theorem cfrBB_eq (t : Solver) (clit dlit : Lit) :
    (t.canFastResolveBinaryBinary clit dlit).2 = t.doFastResolveBinaryBinary clit dlit ∨
    (t.canFastResolveBinaryBinary clit dlit).2 = t := by
  unfold canFastResolveBinaryBinary doFastResolveBinaryBinary
  dsimp only
  by_cases h1 : (clit == NOT dlit) = true
  · rw [ite_eq_left h1, ite_eq_left h1]; exact Or.inl rfl
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : vPos (t.value clit) = true
  · rw [ite_eq_left h2, ite_eq_left h2]; exact Or.inl rfl
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : vPos (t.value dlit) = true
  · rw [ite_eq_left h3, ite_eq_left h3]; exact Or.inl rfl
  rw [ite_eq_right h3, ite_eq_right h3]
  by_cases h4 : (vNeg (t.value clit) && vNeg (t.value dlit)) = true
  · rw [ite_eq_left h4, ite_eq_left h4]; exact Or.inl rfl
  rw [ite_eq_right h4, ite_eq_right h4]
  by_cases h5 : vNeg (t.value clit) = true
  · rw [ite_eq_left h5, ite_eq_left h5]; exact Or.inl rfl
  rw [ite_eq_right h5, ite_eq_right h5]
  by_cases h6 : vNeg (t.value dlit) = true
  · rw [ite_eq_left h6, ite_eq_left h6]; exact Or.inl rfl
  rw [ite_eq_right h6, ite_eq_right h6]
  by_cases h7 : (clit == dlit) = true
  · rw [ite_eq_left h7, ite_eq_left h7]; exact Or.inl rfl
  rw [ite_eq_right h7]
  exact Or.inr rfl

theorem cfrBB_spec {E t : Solver} {T0 : List Lit} (h : FA Φ E T0 t) {x : UInt32} {L clit dlit : Lit}
    (hL : IDX L = x) (hcb : DBin (fv t) L clit) (hdb : DBin (fv t) (NOT L) dlit) :
    CntOut Φ E T0 x t (t.canFastResolveBinaryBinary clit dlit).2 := by
  rcases cfrBB_eq t clit dlit with e | e <;> rw [e]
  · exact (dfrBB_spec h hL hcb hdb).cout
  · exact CntOut.keep h

/-! ### A binary and a large clause -/

/-- The outcome of the scan of `can_fast_resolve_binary_large` over the literals `Q`. -/
def CBLO (s0 : Solver) (lit : Lit) (c : Ref) (Q : List Lit) (f : Bool) (r : Option Bool × Solver) : Prop :=
  (r.1 = none ∧ (r.2 = s0 ∨ (r.2 = s0.markClauseAsGarbage c ∧ ∃ o ∈ Q, s0.IsTrue o))) ∨
  (∃ b, r = (some b, s0) ∧ (b = true → f = true ∨ lit ∈ Q) ∧ ∀ o ∈ Q, ¬ s0.IsTrue o)

theorem cfrScan_loop (s0 : Solver) (hc : s0.Core) (lit : Lit) (c : Ref) :
    ∀ k i f, (s0.arena.size c).toNat - i = k →
      CBLO s0 lit c ((s0.clauseL c).drop i) f (cfrBinLargeScan lit c (s0.arena.size c).toNat i f s0) := by
  intro k
  induction k with
  | zero =>
    intro i f hk
    rw [cfrBinLargeScan, ite_eq_right (by omega)]
    have hQ : (s0.clauseL c).drop i = [] := List.drop_eq_nil_of_le (by rw [clauseL_length]; omega)
    rw [hQ]
    exact Or.inr ⟨f, rfl, fun e => Or.inl e, by simp⟩
  | succ k ih =>
    intro i f hk
    have hi : i < (s0.arena.size c).toNat := by omega
    have hQ : (s0.clauseL c).drop i = s0.arena.lit c i :: (s0.clauseL c).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [clauseL_length]; exact hi), clauseL_getElem]
    have IH := fun f' => ih (i + 1) f' (by omega)
    rw [hQ, cfrBinLargeScan, ite_eq_left hi]
    generalize s0.arena.lit c i = o
    generalize (s0.clauseL c).drop (i + 1) = Q at IH
    dsimp only
    split
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    split
    · rename_i e
      exact Or.inl ⟨rfl, Or.inr ⟨rfl, o, List.mem_cons_self .., (vPos_value hc o).mp e⟩⟩
    rename_i e2
    rcases IH (f || o == lit) with ⟨h1, h2⟩ | ⟨b, h1, h2, h3⟩
    · refine Or.inl ⟨h1, ?_⟩
      rcases h2 with h2 | ⟨h2, o', ho', ht⟩
      · exact Or.inl h2
      · exact Or.inr ⟨h2, o', List.mem_cons_of_mem _ ho', ht⟩
    · refine Or.inr ⟨b, h1, fun eb => ?_, fun o' ho' => ?_⟩
      · rcases h2 eb with h | h
        · have : f = true ∨ o = lit := by simpa using h
          rcases this with h' | h'
          · exact Or.inl h'
          · exact Or.inr (h' ▸ List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp ho' with rfl | ho'
        · exact fun ht => e2 ((vPos_value hc _).mpr ht)
        · exact h3 o' ho'

theorem cfrStr_loop (s0 : Solver) (pivot : UInt32) (c : Ref) :
    ∀ k i (clause : U32Vec), (s0.arena.size c).toNat - i = k →
      (s0.cfrStrengthenLoop pivot c (s0.arena.size c).toNat i clause).view =
        clause.view ++ ((s0.clauseL c).drop i).filter (dlfP s0 pivot) := by
  intro k
  induction k with
  | zero =>
    intro i clause hk
    rw [cfrStrengthenLoop, ite_eq_right (by omega), List.drop_eq_nil_of_le (by rw [clauseL_length]; omega)]
    simp
  | succ k ih =>
    intro i clause hk
    have hi : i < (s0.arena.size c).toNat := by omega
    have hQ : (s0.clauseL c).drop i = s0.arena.lit c i :: (s0.clauseL c).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [clauseL_length]; exact hi), clauseL_getElem]
    have IH := fun cl => ih (i + 1) cl (by omega)
    rw [cfrStrengthenLoop, ite_eq_left hi, hQ]
    generalize s0.arena.lit c i = o at IH ⊢
    dsimp only
    split
    · rename_i e
      rw [IH, List.filter_cons_of_neg (by unfold dlfP; rw [e]; simp)]
    split
    · rename_i e
      rw [IH, List.filter_cons_of_neg (by unfold dlfP; rw [e]; simp)]
    rename_i e1 e2
    have p : dlfP s0 pivot o = true := by
      unfold dlfP; rw [Bool.eq_false_iff.mpr e1, Bool.eq_false_iff.mpr e2]; rfl
    rw [IH, List.filter_cons_of_pos p, U32Vec.view_push]; simp

theorem lu_cl_eq {t : Solver} {C : U32Vec} {st : Counters} {G : Solver}
    (hG : ({ t with clause := C, stats := st } : Solver).learnedUnit (C.get! 0) = G) :
    G = { (({ t with stats := st } : Solver).learnedUnit (C.get! 0)) with clause := C } := by
  rw [← hG]; exact learnedUnit_cl ({ t with stats := st } : Solver) (C.get! 0) C

theorem lu_clauseL (t : Solver) (u : Lit) (C : U32Vec) (c : Ref) :
    ({ t.learnedUnit u with clause := C } : Solver).clauseL c = t.clauseL c := by
  show (t.learnedUnit u).clauseL c = t.clauseL c
  unfold clauseL; rw [(learnedUnit_fields t u).1]

/-- The end of `canFastResolveBinaryLarge` once the strengthened clause is in `solver->clause`. -/
def blMid (s : Solver) : Solver :=
  if s.clause.size == 0 then { s with inconsistent := true }
  else if s.clause.size == 1 then s.learnedUnit (s.clause.get! 0)
  else (s.newIrredundantClause).2

theorem cfrBL_garbage {t : Solver} {pivot : UInt32} {lit : Lit} {c : Ref} (hg : t.arena.garbage c = true) :
    (t.canFastResolveBinaryLarge pivot lit c).2 = t := by
  unfold canFastResolveBinaryLarge; rw [ite_eq_left hg]

theorem cfrBL_vpos {t : Solver} {pivot : UInt32} {lit : Lit} {c : Ref} (hg : t.arena.garbage c = false)
    (hv : vPos (t.value lit) = true) : (t.canFastResolveBinaryLarge pivot lit c).2 = t := by
  unfold canFastResolveBinaryLarge; rw [ite_eq_right (by simp [hg]), ite_eq_left hv]

theorem cfrBL_none {t : Solver} {pivot : UInt32} {lit : Lit} {c : Ref} (hg : t.arena.garbage c = false)
    (hv : vPos (t.value lit) = false) (hs : (cfrBinLargeScan lit c (t.arena.size c).toNat 0 false t).1 = none) :
    (t.canFastResolveBinaryLarge pivot lit c).2 = (cfrBinLargeScan lit c (t.arena.size c).toNat 0 false t).2 := by
  unfold canFastResolveBinaryLarge; rw [ite_eq_right (by simp [hg]), ite_eq_right (by simp [hv])]
  generalize cfrBinLargeScan lit c (t.arena.size c).toNat 0 false t = r at hs ⊢
  obtain ⟨r1, r2⟩ := r
  dsimp only at hs
  subst hs
  rfl

theorem cfrBL_false {t : Solver} {pivot : UInt32} {lit : Lit} {c : Ref} (hg : t.arena.garbage c = false)
    (hv : vPos (t.value lit) = false) (hs : cfrBinLargeScan lit c (t.arena.size c).toNat 0 false t = (some false, t)) :
    (t.canFastResolveBinaryLarge pivot lit c).2 = t := by
  unfold canFastResolveBinaryLarge; rw [ite_eq_right (by simp [hg]), ite_eq_right (by simp [hv]), hs]

/-- `blMid`, then the clause is cleared and `c` is garbage. -/
def blFin (s : Solver) (c : Ref) : Solver :=
  let m := blMid s
  ({ m with clause := m.clause.clear } : Solver).markClauseAsGarbage c

theorem cfrBL_true {t : Solver} {pivot : UInt32} {lit : Lit} {c : Ref} (hg : t.arena.garbage c = false)
    (hv : vPos (t.value lit) = false) (hs : cfrBinLargeScan lit c (t.arena.size c).toNat 0 false t = (some true, t)) :
    ∃ st, (t.canFastResolveBinaryLarge pivot lit c).2 =
      blFin { t with clause := (({ t with clause := U32Vec.empty } : Solver).cfrStrengthenLoop pivot c
            (({ t with clause := U32Vec.empty } : Solver).arena.size c).toNat 0 t.clause), stats := st } c := by
  unfold canFastResolveBinaryLarge; rw [ite_eq_right (by simp [hg]), ite_eq_right (by simp [hv]), hs]
  exact ⟨_, rfl⟩

theorem blMid_0 {s : Solver} (h : s.clause.size = 0) : blMid s = { s with inconsistent := true } := by
  unfold blMid; rw [ite_eq_left (by simp [h])]

theorem blMid_1 {s : Solver} (h : s.clause.size = 1) : blMid s = s.learnedUnit (s.clause.get! 0) := by
  unfold blMid; rw [ite_eq_right (by simp [h]), ite_eq_left (by simp [h])]

theorem blMid_2 {s : Solver} (h0 : s.clause.size ≠ 0) (h1 : s.clause.size ≠ 1) :
    blMid s = (s.newIrredundantClause).2 := by
  unfold blMid; rw [ite_eq_right (by simp [h0]), ite_eq_right (by simp [h1])]

/-- `can_fast_resolve_binary_large` on the binary clause `(P ∨ lit)` and the large clause `c` of
  `NOT P`. -/
theorem cfrBL_spec {E t : Solver} {T0 : List Lit} (h : FA Φ E T0 t) {x : UInt32} {P lit : Lit} (hP : IDX P = x)
    (hb : DBin (fv t) P lit) {c : Ref} (hcr : c ∈ t.refsL) (hred : t.arena.redundant c = false)
    (hcP : t.arena.garbage c = false → NOT P ∈ t.clauseL c) :
    CntOut Φ E T0 x t (t.canFastResolveBinaryLarge x lit c).2 := by
  have hc := h.core
  obtain ⟨-, -, hvl, hPl, hIb, -, hnl⟩ := h.di.dbin hb
  have htl : lit ≠ NOT P := h.di.btaut _ _ hb
  have hxl : IDX lit ≠ x := by rw [← hP]; exact idx_ne_of (Ne.symm hPl) htl
  by_cases hg : t.arena.garbage c = true
  · rw [cfrBL_garbage hg]; exact CntOut.keep h
  have hg' : t.arena.garbage c = false := by simpa using hg
  have hlive : t.LiveRef c := ⟨hcr, hg'⟩
  have hNP := hcP hg'
  obtain ⟨-, hcnd, hcv⟩ := h.di.live c hlive
  have hcI : Implied Φ (t.clauseL c) := h.di.db c hlive
  have hcA := h.di.act c hlive hred
  have hcT : NoTaut (t.clauseL c) := h.di.taut c hlive
  have hPc : P ∉ t.clauseL c := fun e => hcT (NOT P) hNP (by rw [NOT_NOT]; exact e)
  by_cases hv : vPos (t.value lit) = true
  · rw [cfrBL_vpos hg' hv]; exact CntOut.keep h
  have hv' : vPos (t.value lit) = false := by simpa using hv
  have S := cfrScan_loop t hc lit c _ 0 false rfl
  rw [List.drop_zero] at S
  rcases S with ⟨h1, h2 | ⟨h2, o, ho, hot⟩⟩ | ⟨b, h1, h2, h3⟩
  · rw [cfrBL_none hg' hv' h1, h2]
    exact CntOut.keep h
  · rw [cfrBL_none hg' hv' h1, h2]
    obtain ⟨F, X⟩ := FA.garbageSat h x hcr ⟨o, ho, hot⟩
    exact CntOut.of F X.crf
  cases b
  · rw [cfrBL_false hg' hv' h1]; exact CntOut.keep h
  have hlc : lit ∈ t.clauseL c := by
    rcases h2 rfl with e | e
    · exact absurd e (by simp)
    · exact e
  obtain ⟨st, e⟩ := cfrBL_true (pivot := x) hg' hv' h1
  rw [e]
  have hCv0 := cfrStr_loop ({ t with clause := U32Vec.empty } : Solver) x c _ 0 t.clause rfl
  generalize Solver.cfrStrengthenLoop _ _ _ _ _ _ = C at hCv0 ⊢
  have hCv : C.view = (t.clauseL c).filter (dlfP ({ t with clause := U32Vec.empty } : Solver) x) := by
    rw [hCv0, List.drop_zero, view_nil h.clause0, List.nil_append]; rfl
  obtain ⟨R, hRdef⟩ : ∃ R, R = (t.clauseL c).filter (fun o => !(IDX o == x)) := ⟨_, rfl⟩
  have hmemR : ∀ y, y ∈ R ↔ y ∈ t.clauseL c ∧ IDX y ≠ x := fun y => by rw [hRdef]; simp [List.mem_filter]
  have hRx : ∀ y ∈ R, IDX y ≠ x := fun y hy => ((hmemR y).mp hy).2
  have hRc : ∀ y ∈ R, y ∈ t.clauseL c := fun y hy => ((hmemR y).mp hy).1
  have hNPR : NOT P ∉ R := fun e => hRx _ e (by rw [IDX_NOT, hP])
  have hnt : ∀ y ∈ R, ¬ t.IsTrue y := fun y hy => h3 y (hRc y hy)
  have hRV : ResV Φ (fv t) P R := by
    refine ⟨Implied.perm (implied_resolve (lit := P) hIb hcI) (fun y hy => ?_), ?_,
      fun y hy hn => hcT y (hRc y hy) (hRc _ hn), fun y hy => hcv y (hRc y hy), fun y hy => hcA y (hRc y hy),
      fun y hy => by rw [hP]; exact hRx y hy⟩
    · rw [hmemR]
      rcases List.mem_append.mp hy with hy | hy
      · rw [List.mem_filter] at hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy.1 with rfl | rfl
        · exact absurd hy.2 (by simp)
        · exact ⟨hlc, hxl⟩
      · rw [List.mem_filter] at hy
        have hne : y ≠ NOT P := by simpa using hy.2
        refine ⟨hy.1, fun e => ?_⟩
        rcases (IDX_eq_iff y P).mp (by rw [e, hP]) with e' | e'
        · exact hPc (e' ▸ hy.1)
        · exact hne e'
    · rw [hRdef]; exact hcnd.filter _
  have hCR : C.view = rfilt (fv t) R := by
    rw [hCv, hRdef]
    unfold rfilt
    rw [List.filter_filter]
    exact List.filter_congr (fun a _ => by
      unfold dlfP
      show (!(IDX a == x) && !vNeg (t.value a)) = (!vNeg (t.value a) && !(IDX a == x))
      cases (IDX a == x) <;> cases vNeg (t.value a) <;> rfl)
  have hfR : ∀ y ∈ R, y ∉ C.view → (fv t).IsFalse y := fun y hy hn => by
    rcases rfilt_or h.di.core R y hy with a | a
    · rw [← hCR] at a; exact absurd a hn
    · exact a
  unfold blFin
  by_cases e3' : C.size = 0
  · rw [blMid_0 (s := { t with clause := C, stats := st }) e3']
    exact CntOut.inc h (h.di.unsat_of hRV.imp (fun y hy => hfR y hy (by rw [view_nil e3']; simp))) _
      (by rw [mcg_incons]) (by rw [mcg_level])
  by_cases e4' : C.size = 1
  · rw [blMid_1 (s := { t with clause := C, stats := st }) e4']
    have hv1 := view_one C e4'
    have hu : C.get! 0 ∈ C.view := by rw [hv1]; simp
    have huR : C.get! 0 ∈ R ∧ ¬ (fv t).IsFalse (C.get! 0) := by
      rw [hCR] at hu; exact (mem_rfilt h.di.core).mp hu
    have hi : Implied Φ [C.get! 0] :=
      h.di.unit_of hRV.imp (fun y hy hne => hfR y hy (by rw [hv1]; simpa using hne))
    have key : ∀ st : Counters, CntOut Φ E T0 x t
        (({ (({ t with stats := st } : Solver).learnedUnit (C.get! 0)) with clause := C.clear } : Solver).markClauseAsGarbage c) := by
      intro st
      have F1 := FA.setStats h st
      obtain ⟨F2, X2, T2⟩ := FA.unit F1 (x := x) (hRx _ huR.1) (hRV.valid _ huR.1) ⟨hnt _ huR.1, huR.2⟩
        (hRV.act _ huR.1) hi
      have F3 := F2.setClause C.clear (clear_size' _)
      have X3 := X2.setClause C.clear
      obtain ⟨F4, X4⟩ := FA.garbageSat F3 x (X3.refs c hcr) ⟨C.get! 0, by rw [lu_clauseL]; exact hRc _ huR.1, T2⟩
      exact CntOut.of F4 (((CRF.refl x t).setStats st).trans (X3.crf.trans X4.crf))
    generalize hG : Solver.learnedUnit _ _ = G
    have eG := lu_cl_eq hG
    subst eG
    exact key _
  · rw [blMid_2 (s := { t with clause := C, stats := st }) e3' e4']
    have h2 : 2 ≤ C.size := by omega
    have F1 := FA.setStats h st
    have NC := FA.newClause F1 hP (hRV.congr rfl (fun _ _ => rfl)) hnt hCR h2
        (({ t with clause := C, stats := st } : Solver).newIrredundantClause.2.clause.clear) (clear_size' _)
    have eq : ({ ({ t with stats := st } : Solver) with clause := C } : Solver) = { t with clause := C, stats := st } := rfl
    rw [eq] at NC
    obtain ⟨F2, X2, S2, L2⟩ := NC
    obtain ⟨-, l2⟩ := L2 c hlive
    obtain ⟨F3, X3, -⟩ := FA.dropSub F2 x (X2.refs c hcr) S2 (fun y hy => Or.inl (by rw [l2]; exact hRc y hy))
      (by rw [l2]; exact hNP) hNPR
    exact CntOut.of F3 (((CRF.refl x t).setStats st).trans (X2.crf.trans X3))

end FastelCount
end Solver
end LeanKissat
