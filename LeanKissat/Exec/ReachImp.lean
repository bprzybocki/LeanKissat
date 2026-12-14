import LeanKissat.Exec.ReachGrow

/-!
# Clause addition from any reachable state

Generalized copies of the add-phase lemmas of `Proofs/ImportBase.lean`, `Proofs/ImportAct.lean` and
`Proofs/ImportAdd.lean`: they need only the facts `AS` (and the import map) of the base state instead
of `ImpStruct N` (array capacity for a declared number of variables).
-/

namespace LeanKissat
namespace Solver
open Std.Sat

/-- The facts on the base state that activating the clause literals needs. -/
structure AS (s : Solver) : Prop where
  flags : s.vars.toNat ≤ s.flags.size
  noElim : ∀ e, ¬ s.ElimImp e
  small : s.vars.toNat < 2 ^ 30

theorem AS.of_afr {s t : Solver} (hs : AS s) (hA : AFr t s) (hsz : SzMono t s) : AS t :=
  ⟨by rw [hA.vars]; exact Nat.le_trans hs.flags hsz.flags,
    fun e he => hs.noElim e (by unfold ElimImp at *; rw [← hA.importBits]; exact he),
    by rw [hA.vars]; exact hs.small⟩

/-- Marking an imported literal of the clause. -/
theorem LitPhase.markStepG {Φ : (Nat → Bool) → Prop} {base s : Solver} {P : List (Literal Nat)}
    (hb : ImpBase Φ base) (himp : ImportOKS base) (hms : 2 * base.vars.toNat ≤ base.marks.size) (h : LitPhase base s P) (l : Literal Nat)
    (hi : base.Imported (l.1 + 1)) : LitPhase base (s.addMark (base.cnfLit l)) (l :: P) := by
  obtain ⟨ea, ev, eil, eib, eo, el⟩ := h.eqs
  have himpP : ∀ l' ∈ l :: P, base.Imported (l'.1 + 1) := by
    intro l' hl'; rcases List.mem_cons.mp hl' with rfl | hl'
    · exact hi
    · exact h.imp l' hl'
  unfold addMark
  generalize hx : base.cnfLit l = x
  have hxv : base.ValidLit x := by rw [← hx]; exact cnfLit_validS himp hi
  have hxlt := validLit_lt hxv
  have hnxlt := validLit_lt (validLit_not hxv)
  have hcore := hb.search.inv.core
  have hmsz : 2 * base.vars.toNat ≤ s.marks.size := by rw [h.msize]; exact hms
  have hxx : x ≠ NOT x := by intro e; have := congrArg (· &&& 1) e; simp [NOT] at this; bv_k
  have toN : ∀ a b : Lit, a.toNat = b.toNat → a = b := fun a b e => UInt32.toNat_inj.mp e
  -- the value of `x` and its level
  have hval : s.value x = base.asg.values.get! x.toNat := by unfold value; rw [ea]
  have hlvl0 : (base.asg.values.get! x.toNat ≠ 0) → base.lvl x = 0 := by
    intro hv
    rcases hcore.domain x.toNat with e | e | e
    · exact absurd e hv
    · have := hb.search.inv.levelOK.trueLe x e; rw [hb.level] at this; simp at this; exact this
    · have ht : base.IsTrue (NOT x) := by
        have := (hcore.valCons (NOT x)).1; rw [NOT_NOT] at this; exact this.mpr e
      have := hb.search.inv.levelOK.trueLe _ ht; rw [hb.level, hcore.lvlVar] at this; simp at this; exact this
  have hfix : s.fixedValue x = base.asg.values.get! x.toNat := by
    unfold fixedValue; dsimp only; rw [hval]
    by_cases hv : base.asg.values.get! x.toNat = 0
    · simp [hv]
    · rw [ite_eq_right (by simpa using hv)]
      have h0 := hlvl0 hv
      have : s.level' x = 0 := by unfold level'; rw [ea]; unfold lvl at h0; exact UInt32.toNat_inj.mp (by simpa using h0)
      simp [this]
  have hcfr := h.cfr
  -- flags-only updates
  have upd : ∀ (cs ct csh : Bool), (s.clauseSatisfied = true → cs = true) → (s.clauseTrivial = true → ct = true) →
      (cs = true → ∃ l' ∈ l :: P, base.RootTrue (base.cnfLit l')) → (ct = true → ∃ v, (v, true) ∈ l :: P ∧ (v, false) ∈ l :: P) →
      (base.cnfLit l ∈ s.clause.view ∨ base.RootFalse (base.cnfLit l) ∨ cs = true ∨ ct = true) →
      LitPhase base { s with clauseSatisfied := cs, clauseTrivial := ct, clauseShrink := csh } (l :: P) := by
    intro cs ct csh hcs hct hsat htriv hcov
    refine ⟨by rw [hcfr], himpP, fun y hy => ?_, h.nodup, h.unas, h.m1, h.m2, h.msize, hsat, htriv, fun l' hl' => ?_⟩
    · obtain ⟨l'', hl'', e⟩ := h.buf y hy; exact ⟨l'', List.mem_cons_of_mem _ hl'', e⟩
    · rcases List.mem_cons.mp hl' with rfl | hl'
      · exact hcov
      · rcases h.cover l' hl' with e | e | e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr (Or.inl (hcs e)))
        · exact Or.inr (Or.inr (Or.inr (hct e)))
  by_cases hm0 : (s.mark x == 0) = true
  · rw [ite_eq_left hm0]
    have hm0' : s.marks.get! x.toNat = 0 := by simpa [mark] using hm0
    have hxL : x ∉ s.clause.view := fun hm => by have := (h.m1 x hm).1; rw [hm0'] at this; simp at this
    have hnxL : NOT x ∉ s.clause.view := fun hm => by
      have := (h.m1 _ hm).2; rw [NOT_NOT, hm0'] at this; simp at this
    try dsimp only
    rw [hfix]
    rcases hcore.domain x.toNat with hv | hv | hv
    · -- unassigned: push the literal
      rw [hv]
      simp only [show vTrue 0 = false by rfl, show vFalse 0 = false by rfl, Bool.false_eq_true, ite_false]
      have hT : ¬ base.IsTrue x := by unfold IsTrue; rw [hv]; decide
      have hF : ¬ base.IsFalse x := by unfold IsFalse; rw [hv]; decide
      have hview : (s.clause.push x).view = s.clause.view ++ [x] := U32Vec.view_push _ _
      have hmk : ∀ j, ((s.marks.set! x.toNat 1).set! (NOT x).toNat 0xFF).get! j =
          if j = (NOT x).toNat then 0xFF else if j = x.toNat then 1 else s.marks.get! j := by
        intro j
        rw [ByteArray.get!_set!, ByteArray.get!_set!]
        by_cases e1 : j = (NOT x).toNat
        · simp [e1, show (NOT x).toNat < s.marks.size by omega]
        · simp only [e1, ite_false]
          by_cases e2 : j = x.toNat
          · subst e2; simp [show x.toNat < s.marks.size by omega]; intro e; exact absurd e.symm e1
          · simp [e2, show ¬ (NOT x).toNat = j by omega, show ¬ x.toNat = j by omega]
      refine ⟨by rw [hcfr], himpP, fun y hy => ?_, ?_, fun y hy => ?_, fun y hy => ?_, fun j hj => ?_, by simp [h.msize],
        fun e => ?_, fun e => ?_, fun l' hl' => ?_⟩
      · rw [hview] at hy; rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨l'', hl'', e⟩ := h.buf y hy; exact ⟨l'', List.mem_cons_of_mem _ hl'', e⟩
        · simp at hy; exact ⟨l, List.mem_cons_self .., by rw [hy, hx]⟩
      · rw [hview]; exact List.nodup_append.mpr ⟨h.nodup, by simp, fun a ha b hb e => by
          simp at hb; subst hb; subst e; exact hxL ha⟩
      · rw [hview] at hy; rcases List.mem_append.mp hy with hy | hy
        · exact h.unas y hy
        · simp at hy; rw [hy]; exact ⟨hT, hF⟩
      · rw [hview] at hy; rw [hmk, hmk]
        rcases List.mem_append.mp hy with hy | hy
        · have hyx : y ≠ x := fun e => hxL (e ▸ hy)
          have hynx : y ≠ NOT x := fun e => hnxL (e ▸ hy)
          have hnyx : NOT y ≠ x := fun e => hnxL (by rw [← e, NOT_NOT]; exact hy)
          have hnynx : NOT y ≠ NOT x := fun e => hyx (by rw [← NOT_NOT y, e, NOT_NOT])
          rw [ite_eq_right (fun e => hynx (toN _ _ e)), ite_eq_right (fun e => hyx (toN _ _ e)),
            ite_eq_right (fun e => hnynx (toN _ _ e)), ite_eq_right (fun e => hnyx (toN _ _ e))]
          exact h.m1 y hy
        · simp at hy; subst hy
          rw [ite_eq_right (fun e => hxx (toN _ _ e)), ite_eq_left rfl, ite_eq_left rfl]; exact ⟨rfl, rfl⟩
      · rw [hmk] at hj
        rw [hview]
        by_cases e1 : j = (NOT x).toNat
        · exact ⟨x, by simp, Or.inr e1⟩
        · by_cases e2 : j = x.toNat
          · exact ⟨x, by simp, Or.inl e2⟩
          · rw [ite_eq_right e1, ite_eq_right e2] at hj
            obtain ⟨y, hy, hj'⟩ := h.m2 j hj
            exact ⟨y, List.mem_append_left _ hy, hj'⟩
      · obtain ⟨l', hl', hr⟩ := h.sat e; exact ⟨l', List.mem_cons_of_mem _ hl', hr⟩
      · obtain ⟨v, h1, h2⟩ := h.triv e; exact ⟨v, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
      · rw [hview]
        rcases List.mem_cons.mp hl' with rfl | hl'
        · left; rw [hx]; simp
        · rcases h.cover l' hl' with e | e | e | e
          · exact Or.inl (List.mem_append_left _ e)
          · exact Or.inr (Or.inl e)
          · exact Or.inr (Or.inr (Or.inl e))
          · exact Or.inr (Or.inr (Or.inr e))
    · -- root-true: satisfied
      rw [hv]
      simp only [show vTrue VAL_TRUE = true by rfl, ite_true]
      have hr : base.RootTrue x := ⟨hv, hlvl0 (by rw [hv]; decide)⟩
      exact upd true s.clauseTrivial s.clauseShrink (fun _ => rfl) id (fun _ => ⟨l, List.mem_cons_self .., by rw [hx]; exact hr⟩)
        (fun e => by obtain ⟨v, h1, h2⟩ := h.triv e; exact ⟨v, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩)
        (Or.inr (Or.inr (Or.inl rfl)))
    · -- root-false: dropped
      rw [hv]
      simp only [show vTrue VAL_FALSE = false by rfl, show vFalse VAL_FALSE = true by rfl, Bool.false_eq_true, ite_false,
        ite_true]
      have hr : base.RootFalse x := ⟨hv, hlvl0 (by rw [hv]; decide)⟩
      exact upd s.clauseSatisfied s.clauseTrivial true id id
        (fun e => by obtain ⟨l', hl', hr'⟩ := h.sat e; exact ⟨l', List.mem_cons_of_mem _ hl', hr'⟩)
        (fun e => by obtain ⟨v, h1, h2⟩ := h.triv e; exact ⟨v, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩)
        (Or.inr (Or.inl (by rw [hx]; exact hr)))
  · rw [ite_eq_right hm0]
    have hm0' : s.marks.get! x.toNat ≠ 0 := by simpa [mark] using hm0
    obtain ⟨y, hy, hj⟩ := h.m2 _ hm0'
    by_cases hmf : vFalse (s.mark x) = true
    · rw [ite_eq_left hmf]
      have hmf' : s.marks.get! x.toNat = 0xFF := by simpa [mark, vFalse] using hmf
      -- `x = NOT y` for a literal `y` of the clause
      have hxy : x = NOT y := by
        rcases hj with e | e
        · have := (h.m1 y hy).1; rw [← toN _ _ e, hmf'] at this; simp at this
        · exact toN _ _ e
      obtain ⟨l', hl', hy'⟩ := h.buf y hy
      have hll : l' = (l.1, !l.2) := by
        apply cnfLit_inj himp (h.imp l' hl') (l' := (l.1, !l.2)) hi
        rw [← hy', ← NOT_cnfLit, hx, hxy, NOT_NOT]
      exact upd s.clauseSatisfied true s.clauseShrink id (fun _ => rfl)
        (fun e => by obtain ⟨l'', hl'', hr'⟩ := h.sat e; exact ⟨l'', List.mem_cons_of_mem _ hl'', hr'⟩)
        (fun _ => ⟨l.1, by
          cases hb2 : l.2
          · exact List.mem_cons_of_mem _ (by rw [hll, hb2] at hl'; exact hl')
          · exact List.mem_cons.mpr (Or.inl (by rw [← hb2]))
          , by
          cases hb2 : l.2
          · exact List.mem_cons.mpr (Or.inl (by rw [← hb2]))
          · exact List.mem_cons_of_mem _ (by rw [hll, hb2] at hl'; exact hl')⟩)
        (Or.inr (Or.inr (Or.inr rfl)))
    · rw [ite_eq_right hmf]
      have hxy : x = y := by
        rcases hj with e | e
        · exact toN _ _ e
        · exfalso; apply hmf
          have := (h.m1 y hy).2; rw [← toN _ _ e] at this; simp [mark, vFalse, this]
      exact upd s.clauseSatisfied s.clauseTrivial true id id
        (fun e => by obtain ⟨l'', hl'', hr'⟩ := h.sat e; exact ⟨l'', List.mem_cons_of_mem _ hl'', hr'⟩)
        (fun e => by obtain ⟨v, h1, h2⟩ := h.triv e; exact ⟨v, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩)
        (Or.inl (by rw [hx, hxy]; exact hy))

/-- Activating the variables of unassigned valid literals. -/
theorem activate_foldG {Φ : (Nat → Bool) → Prop} :
    ∀ (L : List Lit) (s : Solver), ImpBase Φ s → AS s →
      (∀ x ∈ L, s.ValidLit x ∧ asgF s.asg (IDX x).toNat = false) →
      ImpBase Φ (L.foldl activateLiteralP s) ∧ AS (L.foldl activateLiteralP s) ∧
      AFr (L.foldl activateLiteralP s) s ∧ (∀ x ∈ L, actF (L.foldl activateLiteralP s).flags (IDX x).toNat = true) ∧
      (∀ v, actF s.flags v = true → actF (L.foldl activateLiteralP s).flags v = true) ∧
      (L.foldl activateLiteralP s).asg = { s.asg with unassigned := (L.foldl activateLiteralP s).asg.unassigned } := by
  intro L
  induction L with
  | nil => intro s hb hs _; exact ⟨hb, hs, AFr.refl _, fun x hx => by simp at hx, fun _ h => h, rfl⟩
  | cons x xs ih =>
    intro s hb hs hL
    obtain ⟨hxv, hxu⟩ := hL x (List.mem_cons_self ..)
    have hfs : (IDX x).toNat < s.flags.size := by
      have := hs.flags; unfold ValidLit at hxv; omega
    have hne : elimF s.flags (IDX x).toNat = false := by
      cases e : elimF s.flags (IDX x).toNat
      · rfl
      · exact absurd ((hb.search.act.units.2.2.2.2.2 _ hxv).mp e) (hs.noElim _)
    obtain ⟨b1, b2, b3, b4⟩ := activateLiteral_actInv hb.search.act hxv hfs hxu hs.small hne
    have hb1 : ImpBase Φ (s.activateLiteralP x) := hb.of_afr b4 (activateLiteral_asg s x) b1 (activateLiteral_sz s x)
    have hs1 : AS (s.activateLiteralP x) := hs.of_afr b4 (activateLiteral_sz s x)
    have hA : asgF (s.activateLiteralP x).asg = asgF s.asg := by funext v; unfold asgF; rw [b4.values]
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := ih (s.activateLiteralP x) hb1 hs1 (fun y hy => by
      obtain ⟨h1, h2⟩ := hL y (List.mem_cons_of_mem _ hy)
      exact ⟨by unfold ValidLit at *; rw [b4.vars]; exact h1, by rw [hA]; exact h2⟩)
    simp only [List.foldl_cons]
    refine ⟨c1, c2, c3.trans b4, fun y hy => ?_, fun v hv => c5 v (b3 v hv), ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact c5 _ b2
      · exact c4 y hy
    · rw [c6, activateLiteral_asg s x]


theorem addClauseBody_specG {Φ : (Nat → Bool) → Prop} {base s : Solver} {c : CNF.Clause Nat}
    (hb : ImpBase Φ base) (hst : AS base) (h : LitPhase base s c.literals.reverse)
    (himp : s.clauseSatisfied = false → s.clauseTrivial = false → Implied Φ s.clause.view) :
    BodyOut Φ base s s.addClauseBodyP c := by
  have hS := h.same
  obtain ⟨_, eo, eoor, enp, ei⟩ := h.flags
  have hnf : ¬ Flagged s := by intro hf; apply hb.flags; unfold Flagged at *; rw [← eo, ← eoor, ← enp]; exact hf
  have hi : s.inconsistent = false := by rw [ei, hb.incons]
  by_cases hsat : s.clauseSatisfied = true
  · unfold addClauseBodyP
    rw [ite_eq_right (by simp [hi]), ite_eq_right (by intro hf; apply hnf; unfold Flagged; simpa [or_assoc] using hf),
      ite_eq_left hsat]
    obtain ⟨l, hl, hr⟩ := h.sat hsat
    refine ⟨rfl, rfl, rfl, rfl, Or.inr (Or.inr ⟨h.good hb c (Or.inr (Or.inl ⟨l, List.mem_reverse.mp hl, ?_⟩)),
      SzMono.refl _⟩)⟩
    rw [cnfLit_congr h.eqs.2.2.1]; unfold RootTrue IsTrue lvl at *; rw [hS.asg]; exact hr
  by_cases htr : s.clauseTrivial = true
  · unfold addClauseBodyP
    rw [ite_eq_right (by simp [hi]), ite_eq_right (by intro hf; apply hnf; unfold Flagged; simpa [or_assoc] using hf),
      ite_eq_right hsat, ite_eq_left htr]
    obtain ⟨v, h1, h2⟩ := h.triv htr
    exact ⟨rfl, rfl, rfl, rfl, Or.inr (Or.inr ⟨h.good hb c (Or.inl ⟨v, List.mem_reverse.mp h1, List.mem_reverse.mp h2⟩),
      SzMono.refl _⟩)⟩
  have hns : s.clauseSatisfied = false ∧ s.clauseTrivial = false := ⟨by simpa using hsat, by simpa using htr⟩
  rw [addClauseBody_eq s hi hnf hns.1 hns.2]
  have himp' := himp hns.1 hns.2
  -- the clause literals are valid and unassigned
  have hL : ∀ x ∈ s.clause.toArray.toList, base.ValidLit x ∧ asgF base.asg (IDX x).toNat = false := by
    intro x hx
    have hxv : x ∈ s.clause.view := by
      have e : s.clause.toArray.toList = s.clause.view := by simp [U32Vec.toArray, U32Vec.view]
      rw [← e]; exact hx
    obtain ⟨hT, hF⟩ := h.unas x hxv
    obtain ⟨l, hl, hxl⟩ := h.buf x hxv
    exact ⟨by rw [hxl]; exact cnfLit_valid hb.search.imp (h.imp l hl), asgF_of_unassigned hb.search.inv.core ⟨hT, hF⟩⟩
  have hLv : ∀ x, x ∈ s.clause.toArray.toList ↔ x ∈ s.clause.view := by
    intro x
    have e : s.clause.toArray.toList = s.clause.view := by simp [U32Vec.toArray, U32Vec.view]
    rw [e]
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := activate_foldG s.clause.toArray.toList base hb hst hL
  -- activation commutes with the clause buffer
  obtain ⟨M, C, a, b, cc, hsE⟩ : ∃ M C a b cc, s = cfrU base M C a b cc := ⟨_, _, _, _, _, h.cfr⟩
  unfold activateLiteralsP
  rw [← Array.foldl_toList]
  generalize s.clause.toArray.toList = LL at hL hLv k1 k2 k3 k4 k5 k6
  generalize hB1 : LL.foldl activateLiteralP base = base1 at k1 k2 k3 k4 k5 k6
  have e1 : LL.foldl activateLiteralP s = cfrU base1 M C a b cc := by rw [hsE, activateLiterals_cfr, hB1]
  rw [e1]
  have h1 : LitPhase base1 (cfrU base1 M C a b cc) c.literals.reverse :=
    h.rebase (MapExt.of_eq k3.importLit k3.importBits) k3.values k3.aLevel (by rw [k3.marks])
      (by rw [hsE])
  have hcl1 : (cfrU base1 M C a b cc).clause = s.clause := by rw [hsE]
  have himp1 : Implied Φ (cfrU base1 M C a b cc).clause.view := by rw [hcl1]; exact himp'
  have hactC1 : ∀ x ∈ (cfrU base1 M C a b cc).clause.view, actF base1.flags (IDX x).toNat = true := by
    intro x hx; rw [hcl1] at hx; exact k4 x ((hLv x).mpr hx)
  obtain ⟨o1, o2, o3, o4, o5⟩ := body_main k1 h1 himp1 hactC1
  have hflg1 : Flg base1 = Flg base := by
    simp only [Flg, k3.options, k3.inconsistent, k3.watching, k3.probing, k3.importLit, k3.importBits, k3.vars,
      k3.exportMap, k3.extend, k3.extended, k3.eliminated, k3.etrail]
  have hmono1 : IrrMono base base1 :=
    IrrMono.of_keep k3.arena k3.watches k3.aLevel (fun l hl _ => by unfold IsTrue at *; rw [k3.values]; exact hl)
  have hsz1 : SzMono (cfrU base1 M C a b cc) s := by
    have hz := activateLiterals_sz LL base
    rw [hB1] at hz
    rw [hsE]
    exact ⟨hz.size, hz.values, hz.aLevel, hz.aReason, hz.aBits, hz.watches, Nat.le_refl _, hz.flags, hz.qprev,
      hz.qnext, hz.hpos, hz.hsize⟩
  refine ⟨by rw [o1, hsE], by rw [o2, hsE], by rw [o3, hsE]; exact k3.importLit, by rw [o4, hsE]; exact k3.importBits, ?_⟩
  rcases o5 with o | o | ⟨g, gz⟩
  · exact Or.inl o
  · exact Or.inr (Or.inl o)
  · exact Or.inr (Or.inr ⟨g.rebase hflg1 hmono1 k3.ll (fun hx => hx.congr k3.arena k3.watches k3.li)
      (congrArg Prod.snd k3.li), gz.trans hsz1⟩)



/-- The certificate of propagating an original unit: the unit is valid and unassigned, so
  the state after assigning it has the invariant. -/
theorem unit_pre {Φ : (Nat → Bool) → Prop} {base s : Solver} {P : List (Literal Nat)} (hb : ImpBase Φ base)
    (h : LitPhase base s P) (himp0 : Implied Φ s.clause.view) (h1 : s.clause.size = 1) :
    PropPre none (s.originalUnit s.clause.back!) := by
  have hS := h.same
  have hs : SInv Φ s := hS.sinv hb.search.inv
  have hview : s.clause.view = [s.clause.back!] := by
    apply List.ext_getElem (by simp [h1])
    intro i h1' h2'; simp at h1' h2'; subst h2'
    simp [U32Vec.back!, h1, U32Vec.get!_eq_view]
  generalize hx : s.clause.back! = x at hview ⊢
  have hxm : x ∈ s.clause.view := by rw [hview]; simp
  obtain ⟨hxT, hxF⟩ := h.unas x hxm
  obtain ⟨l, hl, hxl⟩ := h.buf x hxm
  have hxv : base.ValidLit x := by rw [hxl]; exact cnfLit_valid hb.search.imp (h.imp l hl)
  have hxv' : s.ValidLit x := by unfold ValidLit at *; rw [hS.vars]; exact hxv
  have hun : ¬ s.IsTrue x ∧ ¬ s.IsFalse x := by unfold IsTrue IsFalse; rw [hS.asg]; exact ⟨hxT, hxF⟩
  have himp : Implied Φ [x] := by rw [← hview]; exact himp0
  have hu_eq : s.originalUnit x = s.assign s.probing 0 false x UNIT_REASON := rfl
  rw [hu_eq]
  obtain ⟨a1, a2, a3, a4⟩ := assign_sinv hs (probing := s.probing) (k := 0) (bb := false) (rr := UNIT_REASON)
    (hnd := fun h0 => absurd rfl h0)
    hxv' hun (by simp) (fun h0 => absurd rfl h0) (fun _ => himp)
  have hsinvS : ∀ d, s.InDB d → s.InvS d := fun d hd => by
    unfold InvS; rw [hS.invSAt, hS.propagate]; exact hb.search.invS d ((hS.inDB d).mp hd)
  refine propPre_of_sinv a1 (fun d hd => ?_)
  have hd' : s.InDB d := (inDB_congr (by rw [a3.watches]; rfl) (by rw [a3.arena]; rfl) d).mp hd
  unfold InvS; rw [a4]; exact a2 _ d hs.levelOK.propLe (hsinvS d hd')

/-- The certificate of propagating an original unit after activating the clause literals. -/
theorem activated_unit_pre {Φ : (Nat → Bool) → Prop} {base s : Solver} {P : List (Literal Nat)}
    (hb : ImpBase Φ base) (hst : AS base) (h : LitPhase base s P) (himp : Implied Φ s.clause.view)
    (h1 : (s.activateLiteralsP s.clause.toArray).clause.size = 1) :
    PropPre none ((s.activateLiteralsP s.clause.toArray).originalUnit
      (s.activateLiteralsP s.clause.toArray).clause.back!) := by
  have hL : ∀ x ∈ s.clause.toArray.toList, base.ValidLit x ∧ asgF base.asg (IDX x).toNat = false := by
    intro x hx
    have hxv : x ∈ s.clause.view := by
      have e : s.clause.toArray.toList = s.clause.view := by simp [U32Vec.toArray, U32Vec.view]
      rw [← e]; exact hx
    obtain ⟨hT, hF⟩ := h.unas x hxv
    obtain ⟨l, hl, hxl⟩ := h.buf x hxv
    exact ⟨by rw [hxl]; exact cnfLit_valid hb.search.imp (h.imp l hl), asgF_of_unassigned hb.search.inv.core ⟨hT, hF⟩⟩
  obtain ⟨k1, -, k3, -, -, -⟩ := activate_foldG s.clause.toArray.toList base hb hst hL
  obtain ⟨M, C, a, b, cc, hsE⟩ : ∃ M C a b cc, s = cfrU base M C a b cc := ⟨_, _, _, _, _, h.cfr⟩
  revert h1
  unfold activateLiteralsP
  rw [← Array.foldl_toList]
  generalize s.clause.toArray.toList = LL at hL k1 k3
  generalize hB1 : LL.foldl activateLiteralP base = base1 at k1 k3
  have e1 : LL.foldl activateLiteralP s = cfrU base1 M C a b cc := by rw [hsE, activateLiterals_cfr, hB1]
  rw [e1]
  intro h1
  have h1' : LitPhase base1 (cfrU base1 M C a b cc) P :=
    h.rebase (MapExt.of_eq k3.importLit k3.importBits) k3.values k3.aLevel (by rw [k3.marks])
      (by rw [hsE])
  have hcl1 : (cfrU base1 M C a b cc).clause = s.clause := by rw [hsE]
  exact unit_pre k1 h1' (by rw [hcl1]; exact himp) h1

theorem addClauseEnd_specG {Φ : (Nat → Bool) → Prop} {base s : Solver} {c : CNF.Clause Nat}
    (hb : ImpBase Φ base) (hst : AS base) (h : LitPhase base s c.literals.reverse)
    (himp : s.clauseSatisfied = false → s.clauseTrivial = false → Implied Φ s.clause.view) :
    EndOut Φ base s s.addClauseEndP c := by
  obtain ⟨o1, o2, o3, o4, o5⟩ := addClauseBody_specG hb hst h himp
  unfold addClauseEndP
  generalize s.addClauseBodyP = u at o1 o2 o3 o4 o5
  obtain ⟨M, e1, e2, e3⟩ := clearClauseMarks_zero u 0 (fun j hj => by
    rw [o2] at hj
    obtain ⟨x, hx, hjx⟩ := h.m2 j hj
    rw [← o1] at hx
    obtain ⟨q, hq, hqx⟩ := U32Vec.mem_view_pos _ _ hx
    exact ⟨q, Nat.zero_le _, hq, by rw [hqx]; exact hjx⟩)
  rw [e1]
  dsimp only
  generalize ht : ({ ({ u with marks := M } : Solver) with clause := u.clause.clear, clauseSatisfied := false, clauseTrivial := false, clauseShrink := false } : Solver) = t
  have hS : Same t u := by rw [← ht]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have tI : t.inconsistent = u.inconsistent := by rw [← ht]
  have tFl : (t.overflowed = u.overflowed ∧ t.outOfResources = u.outOfResources ∧ t.notPorted = u.notPorted) := by
    rw [← ht]; exact ⟨rfl, rfl, rfl⟩
  have tFlg : Flg t = Flg u := by rw [← ht]; rfl
  have til : t.importLit = u.importLit := by rw [← ht]
  have tib : t.importBits = u.importBits := by rw [← ht]
  refine ⟨by rw [til, o3], by rw [tib, o4], ?_⟩
  rcases o5 with hi | ⟨hf, hi⟩ | ⟨g, gz⟩
  · exact Or.inl ⟨by rw [tI]; exact hi.1, hi.2⟩
  · refine Or.inr (Or.inl ⟨?_, by rw [tI]; exact hi⟩)
    unfold Flagged at *; rw [tFl.1, tFl.2.1, tFl.2.2]; exact hf
  · right; right
    have hflg : Flg t = Flg base := tFlg.trans g.flg
    have hmono : IrrMono u t := IrrMono.of_eq hS.asg hS.arena hS.watches
    have hllt : ∀ i, i < t.lastLearned.size → t.lastLearned[i]! = INVALID_REF := by
      have e : t.lastLearned = base.lastLearned := by rw [← ht]; exact g.ll
      rw [e]; exact hb.llInv
    have hszT : SzMono t u := by rw [← ht]; exact SzMono.of_eq rfl rfl rfl rfl rfl rfl e2 rfl rfl rfl rfl
    refine ⟨⟨⟨hS.sinv g.inv, fun d hd => ?_, fun i b hb' => ?_, ?_, fun e => ?_, ?_, ?_,
        ⟨fun j => by rw [← ht]; exact e3 j, by
          rw [Flg.vars hflg, show t.marks = M by rw [← ht], e2, o2, h.msize]; exact hb.search.marks.2⟩,
        fun i hi hne => absurd (hllt i hi) hne,
        ActInv.of_key (s := u) (by rw [← ht]; exact actKey_eq rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) rfl rfl) g.act,
        (g.x hb.search.x).congr (s := u) (by rw [← ht]) (by rw [← ht]) (by rw [← ht]),
        by rw [← ht]; exact g.levelsEmpty, by rw [← ht]; exact g.shrinkEmpty, by rw [← ht]; exact g.anaEmpty,
        (h.cap hb).mono (hszT.trans gz) ((Flg.vars hflg).trans h.eqs.2.1.symm)⟩,
      by rw [hS.level]; exact g.level, by rw [hS.propagate, g.prop]; simp [trailL, hS.asg],
      fun j => by rw [← ht]; exact e3 j, by rw [← ht], by rw [← ht], by rw [← ht],
      by rw [tI]; exact Flg.inconsistent g.flg ▸ hb.incons, ?_, hllt, by rw [← ht]; exact g.fr.trans hb.fr⟩, g.mono.trans hmono,
      g.cov.mono hmono g.inv.core (hS.sinv g.inv).core (fun l _ => by rw [cnfLit_congr til]), hszT.trans gz, hflg⟩
    · unfold InvS; rw [hS.invSAt, hS.propagate]; exact g.invS d ((hS.inDB d).mp hd)
    · unfold abit abits; rw [hS.asg]; exact g.clean i b hb'
    · rw [← ht]; simp [U32Vec.clear, U32Vec.size_shrink]
    · rw [tI, Flg.inconsistent g.flg, hb.incons] at e; simp at e
    · rw [Flg.watching hflg]; exact hb.search.watching
    · exact hb.search.imp.flg hflg
    · intro hf; apply g.notFlagged; unfold Flagged at *; rw [tFl.1, tFl.2.1, tFl.2.2] at hf; exact hf


end Solver
end LeanKissat
