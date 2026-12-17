import LeanKissat.Proofs.CompactP
import LeanKissat.Proofs.CompactFinRen

/-!
# The compacting garbage collection against the non-compacting one

From the invariants of the state before the collection (`CmpPre`): the hypotheses of the
compacting flush and sweep, and the chain of couplings up to the renamed end state.
-/
namespace LeanKissat
namespace Solver
open Arena

/-- A binary clause with a root-false literal has a root-true other literal (the trail is flushed). -/
theorem bin_rootFalse {Φ : (Nat → Bool) → Prop} {u : Solver} (hS : SInv Φ u)
    (hinv : ∀ c, u.InDB c → u.InvS c) (huf : u.asg.unflushed = 0) {a b : Lit} (hab : u.BinWatched a b)
    (hb : u.IsFalse b) (hbl : u.lvl b = 0) : u.IsTrue a ∧ u.lvl a = 0 := by
  have hI := hinv [a, b] (Or.inr ⟨a, b, hab, rfl⟩)
  have hnb : u.IsTrue (NOT b) := by
    have := (hS.core.valCons (NOT b)).1; rw [NOT_NOT] at this; exact this.mpr hb
  have hnl : u.lvl (NOT b) = 0 := by rw [hS.core.lvlVar]; exact hbl
  have hnt : NOT b ∉ u.trailL := by
    intro hm
    have hc := (ufCount_iff u).mp hS.rsizes.2.2.2.2
    rw [huf] at hc
    have := List.countP_eq_zero.mp hc (NOT b) hm
    simp [hnl] at this
  obtain ⟨t, ht, htt, htl⟩ := hI.binRoot rfl (k := 0) ⟨hb, Or.inr ⟨hnt, hbl, rfl⟩⟩ hbl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨htt, by omega⟩
  · exact absurd ⟨htt, hb⟩ (hS.core.valCons t).2


/-- The literal map after `compactLiterals`. -/
theorem mapLiteral_u1 {u : Solver} {st : U32Vec × ByteArray × U32Vec × Lit × UInt32}
    (hI : CLInv u u.vars.toNat st) (hF : EMFacts u)
    (hel : ∀ j < u.vars.toNat, (u.importBits.get! (u.exportMap.get! j).toNat &&& ImportBits.eliminated) = 0 ↔
      elimF u.flags j = false)
    (x : Lit) (hxn : (IDX x).toNat < u.vars.toNat) :
    ({ u with importLit := st.1, importBits := st.2.1, exportMap := st.2.2.1 } : Solver).mapLiteral x =
      if dropV u.flags (IDX x).toNat then INVALID_LIT
      else if NEGATED x then NOT (tgt u (IDX x).toNat) else tgt u (IDX x).toNat := by
  generalize hj : (IDX x).toNat = j at hxn ⊢
  have he := hI.em j
  unfold mapLiteral mapLit
  dsimp only
  rw [hj]
  show (if (st.2.2.1.get! j == 0) = true then INVALID_LIT else
    if (st.2.1.get! (st.2.2.1.get! j).toNat &&& ImportBits.eliminated != 0) = true then INVALID_LIT
    else if NEGATED x = true then NOT (st.1.get! (st.2.2.1.get! j).toNat)
    else st.1.get! (st.2.2.1.get! j).toNat) = _
  rw [he]
  have hpos := hF.pos j hxn
  have hne : ¬ (u.exportMap.get! j == 0) = true := by
    intro e; simp only [beq_iff_eq] at e; rw [e] at hpos; simp at hpos
  have hcl : ∀ j', clrV u.flags j' = true → elimF u.flags j' = false := by
    intro j' h; unfold clrV at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2
  by_cases hd : dropV u.flags j = true
  · rw [ite_eq_left hd]
    by_cases hc : clrV u.flags j = true
    · rw [ite_eq_left (show j < u.vars.toNat ∧ clrV u.flags j = true from ⟨hxn, hc⟩)]
      rfl
    · rw [ite_eq_right (show ¬ (j < u.vars.toNat ∧ clrV u.flags j = true) from fun h => hc h.2), ite_eq_right hne]
      have hE : elimF u.flags j = true := by
        cases e : elimF u.flags j
        · exact absurd (clrV_of_dropV hd e) hc
        · rfl
      have hib : st.2.1.get! (u.exportMap.get! j).toNat = u.importBits.get! (u.exportMap.get! j).toNat := by
        apply hI.ibB
        intro j' hj' hc' e
        have := hF.inj j' hj' j hxn (hcl j' hc') e
        subst this; exact hc hc'
      have h0 : (u.importBits.get! (u.exportMap.get! j).toNat &&& ImportBits.eliminated) ≠ 0 := fun h0 => by
        rw [(hel j hxn).mp h0] at hE; simp at hE
      rw [hib, ite_eq_left (by simpa using h0)]
  · have hnd : ¬ (j < u.vars.toNat ∧ clrV u.flags j = true) := fun h => hd (dropV_of_clrV h.2)
    rw [ite_eq_right hnd, ite_eq_right hd]
    rw [ite_eq_right hne]
    have hib : st.2.1.get! (u.exportMap.get! j).toNat = u.importBits.get! (u.exportMap.get! j).toNat := by
      apply hI.ibB
      intro j' hj' hd' e
      have := hF.inj j' hj' j hxn (hcl j' hd') e
      subst this; exact hd (dropV_of_clrV hd')
    rw [hib, (hel j hxn).mpr (hF.nelim hxn (by simpa using hd)), hI.ilA j hxn (Bool.eq_false_iff.mpr hd)]
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]

theorem NOT_small {x : Lit} (h : x.toNat < 2 ^ 31) : (NOT x).toNat < 2 ^ 31 := by
  rw [NOT_toNat_of]; split <;> omega

theorem tgt_small (u : Solver) (hn : u.vars.toNat < 2 ^ 30) (j : Nat) (hj : j < u.vars.toNat) :
    (tgt u j).toNat < 2 ^ 31 := by
  have hc : cntK u.flags j < 2 ^ 30 := by have := cntK_le u.flags j; omega
  have hL : (LIT (UInt32.ofNat (cntK u.flags j))).toNat < 2 ^ 31 := by rw [LIT_ofNat_toNat _ (by omega)]; omega
  have hm : (mfx u).toNat < 2 ^ 31 := by
    unfold mfx; dsimp only
    have hc0 : cntK u.flags (ff0 u.flags u.vars.toNat) < 2 ^ 30 := by
      have := cntK_le u.flags (ff0 u.flags u.vars.toNat)
      have : ff0 u.flags u.vars.toNat < 2 ^ 30 ∨ ff0 u.flags u.vars.toNat = 0 := by
        unfold ff0
        cases e : (List.range u.vars.toNat).find? (fixF u.flags) with
        | none => right; rfl
        | some k => left; have := List.mem_of_find?_eq_some e; simp at this; simp; omega
      rcases this with h | h <;> omega
    have hL0 : (LIT (UInt32.ofNat (cntK u.flags (ff0 u.flags u.vars.toNat)))).toNat < 2 ^ 31 := by
      rw [LIT_ofNat_toNat _ (by omega)]; omega
    split
    · exact NOT_small hL0
    · exact hL0
  unfold tgt
  split
  · exact hL
  · split
    · split
      · exact NOT_small hm
      · exact hm
    · exact hL


/-! ### The state before compaction -/

/-- The facts about the state before the compacting garbage collection. -/
structure CmpPre (Φ : (Nat → Bool) → Prop) (u : Solver) : Prop where
  sinv : SInv Φ u
  invS : ∀ c, u.InDB c → u.InvS c
  act : ActF u.flags u.asg u.vars.toNat
  fna : ∀ v < u.vars.toNat, fixF u.flags v = true → actF u.flags v = false
  db : DBAct u
  imp : ImportOK u
  uf : u.asg.unflushed = 0
  empty : ∀ l, ¬ (IDX l).toNat < u.vars.toNat → u.entries l = []
  elink : ElimLink u
  ext : ExtAct u

/-- A variable that is not eliminated exports a live external variable. -/
theorem CmpPre.live {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u) {j : Nat} (hj : j < u.vars.toNat)
    (he : elimF u.flags j = false) :
    u.Imported (u.exportMap.get! j).toNat ∧ u.importLit.get! (u.exportMap.get! j).toNat = LIT (UInt32.ofNat j) :=
  h.imp.2.1.live hj (fun hE => by rw [(h.elink j hj).mpr hE] at he; simp at he)

theorem CmpPre.impBit {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u) {j : Nat} (hj : j < u.vars.toNat) :
    u.ImpBit (u.exportMap.get! j).toNat := by
  rcases (h.imp.2.1 j hj).2 with e | e
  · exact e.1
  · exact e.1.1

theorem CmpPre.em {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u) : EMFacts u := by
  have hE := h.imp.2.1
  have hn := h.sinv.ws.varsBound
  refine ⟨fun j hj => (hE j hj).1, fun j hj j' hj' hne e => ?_, fun j hj => h.imp.2.2.1.size _ (h.impBit hj),
    fun j hj => ByteArray.lt_size_of_get!_ne (fun e => h.impBit hj (by rw [e]; rfl)), ?_,
    fun j hj hne => (h.live hj hne).2, fun j hj he => ?_, hn⟩
  · obtain ⟨i1, e1⟩ := h.live hj hne
    have hne' : elimF u.flags j' = false := by
      cases e3 : elimF u.flags j'
      · rfl
      · have := (h.elink j' hj').mp e3; rw [← e] at this; exact absurd this (not_elimImp_of_imported i1)
    have e2 := (h.live hj' hne').2
    rw [e, e2] at e1
    exact (LIT_ofNat_inj (by omega) (by omega) e1).symm
  · cases hv : u.vars.toNat with
    | zero => exact Nat.zero_le _
    | succ k =>
      have := (hE k (by omega)).1
      have := U32Vec.lt_size_of_get!_ne (a := u.exportMap) (j := k) (fun e => by rw [e] at this; simp at this)
      omega
  · obtain ⟨a1, a2, -⟩ := h.act.elim j hj he; exact ⟨a2, a1⟩

theorem CmpPre.el {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u) :
    ∀ j < u.vars.toNat, (u.importBits.get! (u.exportMap.get! j).toNat &&& ImportBits.eliminated) = 0 ↔
      elimF u.flags j = false := by
  intro j hj
  constructor
  · intro h0
    cases e : elimF u.flags j
    · rfl
    · exact absurd h0 ((h.elink j hj).mp e).2
  · intro he; exact (h.live hj he).1.2

theorem asgF_of_true {s : Solver} (hc : s.Core) {x : Lit} (ht : s.IsTrue x) : asgF s.asg (IDX x).toNat = true := by
  have := asgF_of_false hc ((hc.valCons x).1.mp ht); rw [IDX_NOT] at this; exact this

theorem assigned_of_asgF {s : Solver} (hc : s.Core) {x : Lit} (h : asgF s.asg (IDX x).toNat = true) :
    s.IsTrue x ∨ s.IsFalse x := by
  apply Classical.byContradiction; intro hn
  have := asgF_of_unassigned hc ⟨fun ht => hn (Or.inl ht), fun hf => hn (Or.inr hf)⟩
  rw [h] at this; simp at this

/-- The kept unfixed literals: active and not fixed. -/
theorem ka_iff (f : U32Vec) (n : Nat) (hn : n < 2 ^ 30) (M : Lit → Lit) (x : Lit) :
    (compactRen f n hn M).KA x ↔ (IDX x).toNat < n ∧ actF f (IDX x).toNat = true ∧ fixF f (IDX x).toNat = false := by
  show ((IDX x).toNat < n ∧ keepV f (IDX x).toNat = true) ∧ ¬ fixF f (IDX x).toNat = true ↔ _
  unfold keepV firstF
  cases h1 : fixF f (IDX x).toNat <;> cases h2 : actF f (IDX x).toNat <;> simp

/-- A literal of an active variable that is not assigned at the root is kept and unfixed. -/
theorem CmpPre.ka {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u) (M : Lit → Lit) {x : Lit}
    (hx : (IDX x).toNat < u.vars.toNat) (hnv : nvF u.flags u.asg (IDX x).toNat = false)
    (hnr : ¬ ((u.IsTrue x ∨ u.IsFalse x) ∧ u.lvl x = 0)) :
    (compactRen u.flags u.vars.toNat h.sinv.ws.varsBound M).KA x := by
  rw [ka_iff]
  have hc := h.sinv.core
  by_cases ha : asgF u.asg (IDX x).toNat = true
  · have hasg := assigned_of_asgF hc ha
    have hl : u.asg.aLevel.get! (IDX x).toNat ≠ 0 := by
      intro e; apply hnr; refine ⟨hasg, ?_⟩; unfold lvl; rw [e]; rfl
    refine ⟨hx, h.act.shape _ hx ha hl, ?_⟩
    cases e : fixF u.flags (IDX x).toNat
    · rfl
    · exact absurd ((h.act.fixd _ hx).mp e).2 hl
  · have hact : actF u.flags (IDX x).toNat = true := by
      unfold nvF at hnv; simp only [Bool.and_eq_false_iff, Bool.not_eq_false'] at hnv
      rcases hnv with e | e
      · simpa using e
      · exact absurd (by simpa using e) ha
    refine ⟨hx, hact, ?_⟩
    cases e : fixF u.flags (IDX x).toNat
    · rfl
    · exact absurd ((h.act.fixd _ hx).mp e).1 ha


theorem CmpPre.fv_ka {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u) (M : Lit → Lit) {x : Lit}
    (hx : (compactRen u.flags u.vars.toNat h.sinv.ws.varsBound M).KA x) : u.fixedValue x = 0 := by
  rw [ka_iff] at hx
  obtain ⟨hxn, _, hf⟩ := hx
  have hc := h.sinv.core
  unfold fixedValue
  dsimp only
  by_cases ha : asgF u.asg (IDX x).toNat = true
  · have hl : u.asg.aLevel.get! (IDX x).toNat ≠ 0 := by
      intro e; have := (h.act.fixd _ hxn).mpr ⟨ha, e⟩; rw [hf] at this; simp at this
    split
    · rfl
    · rw [ite_eq_left (by simpa [level'] using hl)]
  · have hv : u.value x = 0 := by
      rcases hc.domain x.toNat with e | e | e
      · exact e
      · exact absurd (asgF_of_true hc e) ha
      · exact absurd (asgF_of_false hc e) ha
    rw [hv]; rfl

theorem CmpPre.root_of_fix {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u) {x : Lit}
    (hxn : (IDX x).toNat < u.vars.toNat) (hf : fixF u.flags (IDX x).toNat = true) :
    (u.IsTrue x ∨ u.IsFalse x) ∧ u.lvl x = 0 ∧ u.fixedValue x = u.value x := by
  obtain ⟨ha, hl⟩ := (h.act.fixd _ hxn).mp hf
  have hasg := assigned_of_asgF h.sinv.core ha
  refine ⟨hasg, by unfold lvl; rw [hl]; rfl, ?_⟩
  unfold fixedValue
  dsimp only
  have hv : u.value x ≠ 0 := by
    rcases hasg with e | e <;> (unfold value; rw [e]; decide)
  rw [ite_eq_right (by simpa using hv), ite_eq_right (by simp [level', hl])]

theorem CmpPre.dropV_nv {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u) {j : Nat}
    (hj : j < u.vars.toNat) (hd : dropV u.flags j = true) : nvF u.flags u.asg j = true := by
  unfold dropV at hd; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hd
  unfold nvF
  rw [hd.2]
  have : asgF u.asg j = false := by
    cases e : asgF u.asg j
    · rfl
    · exfalso
      by_cases hl : u.asg.aLevel.get! j = 0
      · have := (h.act.fixd _ hj).mpr ⟨e, hl⟩; rw [hd.1] at this; simp at this
      · have := h.act.shape _ hj e hl; rw [hd.2] at this; simp at this
  rw [this]; rfl

/-- The literals of database clauses are not dropped. -/
theorem CmpPre.db_not_drop {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u) {c : List Lit} (hc : u.InDB c)
    {x : Lit} (hx : x ∈ c) (hxn : (IDX x).toNat < u.vars.toNat) : dropV u.flags (IDX x).toNat = false := by
  cases e : dropV u.flags (IDX x).toNat
  · rfl
  · have := h.db c hc x hx hxn; rw [h.dropV_nv hxn e] at this; simp at this


/-- The state after `compactLiterals`. -/
abbrev cu1 (u : Solver) (st : U32Vec × ByteArray × U32Vec × Lit × UInt32) : Solver :=
  { u with importLit := st.1, importBits := st.2.1, exportMap := st.2.2.1 }

theorem CmpPre.u1_ka {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u)
    {st : U32Vec × ByteArray × U32Vec × Lit × UInt32} (hI : CLInv u u.vars.toNat st) (M : Lit → Lit) {x : Lit}
    (hx : (compactRen u.flags u.vars.toNat h.sinv.ws.varsBound M).KA x) :
    (cu1 u st).mapLiteral x = (compactRen u.flags u.vars.toNat h.sinv.ws.varsBound M).rL x := by
  have hx' := (ka_iff _ _ _ _ _).mp hx
  have hd : dropV u.flags (IDX x).toNat = false := by unfold dropV; rw [hx'.2.1, hx'.2.2]; rfl
  rw [mapLiteral_u1 hI h.em h.el x hx'.1, ite_eq_right (by rw [hd]; simp), rL_compact _ _ _ _ hx'.1]
  have ht : tgt u (IDX x).toNat = LIT (UInt32.ofNat (cntK u.flags (IDX x).toNat)) := by
    unfold tgt
    have hnf : firstF u.flags (IDX x).toNat = false := by unfold firstF; rw [hx'.2.2]; rfl
    rw [ite_eq_right (by rw [hnf]; simp), ite_eq_right (by rw [hx'.2.2]; simp)]
  rw [ht]; rfl

theorem CmpPre.u1_valid {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u)
    {st : U32Vec × ByteArray × U32Vec × Lit × UInt32} (hI : CLInv u u.vars.toNat st) {x : Lit}
    (hxn : (IDX x).toNat < u.vars.toNat) (hd : dropV u.flags (IDX x).toNat = false) :
    (cu1 u st).mapLiteral x ≠ INVALID_LIT := by
  have hn := h.sinv.ws.varsBound
  rw [mapLiteral_u1 hI h.em h.el x hxn, ite_eq_right (by rw [hd]; simp)]
  have hs := tgt_small u hn _ hxn
  have hI' : INVALID_LIT.toNat = 4294967295 := rfl
  split
  · intro e; have := congrArg UInt32.toNat e; rw [hI'] at this; have := NOT_small hs; omega
  · intro e; have := congrArg UInt32.toNat e; rw [hI'] at this; omega

theorem newLit_le (f : U32Vec) (x : Lit) (hx : (IDX x).toNat < 2 ^ 30) : (newLit f x).toNat ≤ x.toNat := by
  have hc := cntK_le f (IDX x).toNat
  rw [IDX_toNat] at hc hx
  unfold newLit
  rw [NEGATED_eq, IDX_toNat]
  by_cases h : x.toNat % 2 = 1
  · simp only [h, decide_true, ite_true]; rw [NOT_LIT_ofNat_toNat _ (by omega)]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; rw [LIT_ofNat_toNat _ (by omega)]; omega

/-- The hypotheses of the compacting flush. -/
theorem CmpPre.faHyp {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u)
    {st : U32Vec × ByteArray × U32Vec × Lit × UInt32} (hI : CLInv u u.vars.toNat st) (M : Lit → Lit) :
    FAHyp (cu1 u st) (compactRen u.flags u.vars.toNat h.sinv.ws.varsBound M).KA := by
  have hn := h.sinv.ws.varsBound
  have hws := h.sinv.ws
  have hle : ∀ L, (compactRen u.flags u.vars.toNat hn M).KA L → ((cu1 u st).mapLiteral L).toNat ≤ L.toNat := by
    intro L hL
    rw [h.u1_ka hI M hL, rL_compact _ _ _ _ ((ka_iff _ _ _ _ _).mp hL).1]
    exact newLit_le _ _ (by have := ((ka_iff _ _ _ _ _).mp hL).1; omega)
  refine ⟨fun L hL => ?_, hle, fun L L' hL hL' e => ?_, fun L hL => ((ka_iff _ _ _ _ _).mp hL).1,
    fun L hL hnk => ?_, hws.words, hws.watchesSize, hn⟩
  · -- the destination of the watches
    unfold fdst
    by_cases hk : (compactRen u.flags u.vars.toNat hn M).KA L
    · rw [ite_eq_left hk]
      have hd : dropV u.flags (IDX L).toNat = false := by
        have := (ka_iff _ _ _ _ _).mp hk; unfold dropV; rw [this.2.1, this.2.2]; rfl
      rw [ite_eq_right (by simpa using h.u1_valid hI hL hd)]
      have hfv : (cu1 u st).fixedValue L = 0 := h.fv_ka M hk
      rw [ite_eq_right (by rw [hfv]; simp)]
      split
      · rfl
      · rename_i hlt
        have := hle L hk
        have : ¬ ((cu1 u st).mapLiteral L).toNat < L.toNat := fun h' => hlt (UInt32.lt_iff_toNat_lt.mpr h')
        exact UInt32.toNat_inj.mp (by omega)
    · rw [ite_eq_right hk]
      by_cases hf : fixF u.flags (IDX L).toNat = true
      · obtain ⟨hasg, _, hfv⟩ := h.root_of_fix hL hf
        have hv : (cu1 u st).fixedValue L ≠ 0 := by
          show u.fixedValue L ≠ 0
          rw [hfv]; rcases hasg with e | e <;> (unfold value; rw [e]; decide)
        split
        · rfl
        · rw [ite_eq_left (by simpa using hv)]
      · have hd : dropV u.flags (IDX L).toNat = true := by
          rw [ka_iff] at hk
          unfold dropV
          cases e1 : fixF u.flags (IDX L).toNat <;> cases e2 : actF u.flags (IDX L).toNat <;> simp_all
        rw [mapLiteral_u1 hI h.em h.el L hL, ite_eq_left hd, ite_eq_left (by rfl)]
  · -- injectivity
    have k1 := (h.u1_ka hI M hL); have k2 := (h.u1_ka hI M hL')
    rw [k1, k2] at e
    exact RenMap.rL_inj _ hL.kl hL'.kl e
  · -- the watches of the other literals are dropped
    unfold flushedMapWords
    have hnil : (u.entries L).filter (keepM (cu1 u st) ((cu1 u st).fixedValue L)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he
      cases e with
      | large bl r => simp [keepM]
      | bin o =>
        have hbw : u.BinWatched L o := he
        by_cases hf : fixF u.flags (IDX L).toNat = true
        · obtain ⟨hasg, hl0, hfv⟩ := h.root_of_fix hL hf
          show ¬ (!(vTrue (u.fixedValue L) || vTrue (u.fixedValue o) || (cu1 u st).mapLiteral o == INVALID_LIT)) = true
          rcases hasg with ht | hfl
          · rw [hfv, show vTrue (u.value L) = true from (isTrue_iff_vTrue u L).mp ht]; simp
          · obtain ⟨hot, hol⟩ := bin_rootFalse h.sinv h.invS h.uf (hws.bin L o hbw).1 hfl hl0
            have hon : (IDX o).toNat < u.vars.toNat := (hws.bin L o hbw).2.2.1
            have hfo : fixF u.flags (IDX o).toNat = true := by
              apply (h.act.fixd _ hon).mpr
              exact ⟨asgF_of_true h.sinv.core hot, by unfold lvl at hol; exact UInt32.toNat_inj.mp (by rw [hol]; rfl)⟩
            obtain ⟨_, _, hfvo⟩ := h.root_of_fix hon hfo
            rw [hfvo, show vTrue (u.value o) = true from (isTrue_iff_vTrue u o).mp hot]; simp
        · exfalso
          have hd : dropV u.flags (IDX L).toNat = true := by
            rw [ka_iff] at hnk
            unfold dropV
            cases e1 : fixF u.flags (IDX L).toNat <;> cases e2 : actF u.flags (IDX L).toNat <;> simp_all
          have := h.db_not_drop (c := [L, o]) (Or.inr ⟨L, o, hbw, rfl⟩) (by simp) hL
          rw [hd] at this; simp at this
    show encodeWatches ((((cu1 u st).entries L).filter _).map _) = []
    rw [show (cu1 u st).entries L = u.entries L from rfl, hnil]; rfl

theorem CmpPre.u1_small {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u)
    {st : U32Vec × ByteArray × U32Vec × Lit × UInt32} (hI : CLInv u u.vars.toNat st) {x : Lit}
    (hxn : (IDX x).toNat < u.vars.toNat) (hd : dropV u.flags (IDX x).toNat = false) :
    ((cu1 u st).mapLiteral x).toNat < 2 ^ 31 := by
  have hn := h.sinv.ws.varsBound
  rw [mapLiteral_u1 hI h.em h.el x hxn, ite_eq_right (by rw [hd]; simp)]
  have hs := tgt_small u hn _ hxn
  split
  · exact NOT_small hs
  · exact hs

/-- The binary entries kept by the two flushes agree on the moved literals. -/
theorem CmpPre.keep_eq {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u)
    {st : U32Vec × ByteArray × U32Vec × Lit × UInt32} (hI : CLInv u u.vars.toNat st) (M : Lit → Lit) {L : Lit}
    (hL : (compactRen u.flags u.vars.toNat h.sinv.ws.varsBound M).KA L) :
    (u.entries L).filter (keepM (cu1 u st) ((cu1 u st).fixedValue L)) =
      (u.entries L).filter (flushKeep u (u.fixedValue L) 0) := by
  have hfv : u.fixedValue L = 0 := h.fv_ka M hL
  have hLn := ((ka_iff _ _ _ _ _).mp hL).1
  apply List.filter_congr
  intro e he
  cases e with
  | large bl r =>
    show false = Decidable.decide (r < 0)
    simp
  | bin o =>
    have hbw : u.BinWatched L o := he
    have hon : (IDX o).toNat < u.vars.toNat := (h.sinv.ws.bin L o hbw).2.2.1
    have hd := h.db_not_drop (c := [L, o]) (Or.inr ⟨L, o, hbw, rfl⟩) (by simp) hon
    have hv := h.u1_valid hI hon hd
    show (!(vTrue ((cu1 u st).fixedValue L) || vTrue ((cu1 u st).fixedValue o) ||
      (cu1 u st).mapLiteral o == INVALID_LIT)) = !(vTrue (u.fixedValue L) || vTrue (u.fixedValue o))
    rw [show ((cu1 u st).mapLiteral o == INVALID_LIT) = false by simpa using hv]
    simp only [Bool.or_false]; rfl


/-- The non-compacting flush keeps no watch of the literals that are not moved. -/
theorem CmpPre.flush_nmv {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u) (M : Lit → Lit) {L : Lit}
    (hL : (IDX L).toNat < u.vars.toNat) (hnk : ¬ (compactRen u.flags u.vars.toNat h.sinv.ws.varsBound M).KA L) :
    (u.entries L).filter (flushKeep u (u.fixedValue L) 0) = [] := by
  have hws := h.sinv.ws
  apply List.filter_eq_nil_iff.mpr
  intro e he
  cases e with
  | large bl r => simp [flushKeep]
  | bin o =>
    have hbw : u.BinWatched L o := he
    by_cases hf : fixF u.flags (IDX L).toNat = true
    · obtain ⟨hasg, hl0, hfv⟩ := h.root_of_fix hL hf
      show ¬ (!(vTrue (u.fixedValue L) || vTrue (u.fixedValue o))) = true
      rcases hasg with ht | hfl
      · rw [hfv, show vTrue (u.value L) = true from (isTrue_iff_vTrue u L).mp ht]; simp
      · obtain ⟨hot, hol⟩ := bin_rootFalse h.sinv h.invS h.uf (hws.bin L o hbw).1 hfl hl0
        have hon : (IDX o).toNat < u.vars.toNat := (hws.bin L o hbw).2.2.1
        have hfo : fixF u.flags (IDX o).toNat = true := by
          apply (h.act.fixd _ hon).mpr
          exact ⟨asgF_of_true h.sinv.core hot, by unfold lvl at hol; exact UInt32.toNat_inj.mp (by rw [hol]; rfl)⟩
        obtain ⟨_, _, hfvo⟩ := h.root_of_fix hon hfo
        rw [hfvo, show vTrue (u.value o) = true from (isTrue_iff_vTrue u o).mp hot]; simp
    · exfalso
      have hd : dropV u.flags (IDX L).toNat = true := by
        rw [ka_iff] at hnk
        unfold dropV
        cases e1 : fixF u.flags (IDX L).toNat <;> cases e2 : actF u.flags (IDX L).toNat <;> simp_all
      have := h.db_not_drop (c := [L, o]) (Or.inr ⟨L, o, hbw, rfl⟩) (by simp) hL
      rw [hd] at this; simp at this

/-- The two flushes are related as required by the coupled sweep. -/
theorem CmpPre.swR0 {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u)
    {st : U32Vec × ByteArray × U32Vec × Lit × UInt32} (hI : CLInv u u.vars.toNat st) (M : Lit → Lit) :
    SwR (cu1 u st).mapLiteral (compactRen u.flags u.vars.toNat h.sinv.ws.varsBound M).KA [] 0 0
      (u.flushAllWatchedClauses 0) ((cu1 u st).flushAllWatchedClausesMap 0) := by
  have hn := h.sinv.ws.varsBound
  have hws := h.sinv.ws
  obtain ⟨F1, F2, F3, F4, _, _⟩ := flushAllMap_spec (h.faHyp hI M)
  obtain ⟨E1, E2, E3, E4⟩ := flush_entries u 0 hn hws.words
  generalize hu2 : (cu1 u st).flushAllWatchedClausesMap 0 = u2 at F1 F2 F3 F4
  generalize ha1 : u.flushAllWatchedClauses 0 = a1 at E1 E2 E3 E4
  have eA2 : u2.arena = u.arena := by have := congrArg Solver.arena F1; exact this
  have eA1 : a1.arena = u.arena := by have := congrArg Solver.arena E1; exact this
  have hKAn : ∀ L, (compactRen u.flags u.vars.toNat hn M).KA L → (IDX L).toNat < u.vars.toNat :=
    fun L hL => ((ka_iff _ _ _ _ _).mp hL).1
  have hfree : ∀ l, (∀ L, (compactRen u.flags u.vars.toNat hn M).KA L → (cu1 u st).mapLiteral L ≠ l) →
      u2.entries l = [] := by
    intro l hl
    have := F4 l (fun L _ hL => hl L hL)
    unfold entries; rw [this]
    split
    · rfl
    · rename_i hnl
      exact h.empty l hnl
  refine ⟨?_, by rw [eA2, eA1], fun j _ => by rw [eA2, eA1], fun x hx => absurd hx (List.not_mem_nil),
    fun x hx => absurd hx (List.not_mem_nil), ⟨fun L hL => ?_, hfree, fun L hL => ?_, fun l => ?_, E3, by
      rw [F2, E2], fun L hL e he => ?_⟩, fun x hx => absurd hx (List.not_mem_nil)⟩
  · -- the frame
    have e1 : stripC u2 = stripC (cu1 u st) := by have := congrArg stripC F1; exact this
    have e2 : stripC a1 = stripC u := by have := congrArg stripC E1; exact this
    rw [e1, e2]; rfl
  · -- the watches of the moved literals
    have hLn := hKAn L hL
    unfold entries
    rw [F3 L hLn hL]
    unfold flushedMapWords
    rw [show (cu1 u st).entries L = u.entries L from rfl, h.keep_eq hI M hL]
    show parseWatches (encodeWatches _) = (a1.entries L).map _
    rw [E4 L, ite_eq_left hLn]
    apply (parse_encode _ _).1
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    have hm := (List.mem_filter.mp he').1
    have hk := (List.mem_filter.mp he').2
    cases e' with
    | large bl r => simp [flushKeep] at hk
    | bin o =>
      have hbw : u.BinWatched L o := hm
      have hon : (IDX o).toNat < u.vars.toNat := (hws.bin L o hbw).2.2.1
      exact h.u1_small hI hon (h.db_not_drop (c := [L, o]) (Or.inr ⟨L, o, hbw, rfl⟩) (by simp) hon)
  · -- the other literals have no watches in the non-compacting run
    rw [E4 L]
    split
    · rename_i hLn; exact h.flush_nmv M hLn hL
    · rename_i hLn; exact h.empty L hLn
  · -- the words of the compacting run
    by_cases hl : ∃ L, (compactRen u.flags u.vars.toNat hn M).KA L ∧ (cu1 u st).mapLiteral L = l
    · obtain ⟨L, hL, rfl⟩ := hl
      rw [F3 L (hKAn L hL) hL]
      unfold flushedMapWords
      apply (parse_encode _ _).2
      intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      have hm := (List.mem_filter.mp he').1
      have hk := (List.mem_filter.mp he').2
      cases e' with
      | large bl r => simp [keepM] at hk
      | bin o =>
        have hbw : u.BinWatched L o := hm
        have hon : (IDX o).toNat < u.vars.toNat := (hws.bin L o hbw).2.2.1
        exact h.u1_small hI hon (h.db_not_drop (c := [L, o]) (Or.inr ⟨L, o, hbw, rfl⟩) (by simp) hon)
    · have := F4 l (fun L _ hL e => hl ⟨L, hL, e⟩)
      rw [this]
      split
      · trivial
      · exact hws.words l
  · -- the watches of the non-compacting run on moved literals use moved literals
    have hLn := hKAn L hL
    rw [E4 L, ite_eq_left hLn] at he
    have hm := (List.mem_filter.mp he).1
    have hk := (List.mem_filter.mp he).2
    cases e with
    | large bl r => simp [flushKeep] at hk
    | bin o =>
      have hbw : u.BinWatched L o := hm
      have hon : (IDX o).toNat < u.vars.toNat := (hws.bin L o hbw).2.2.1
      have hnv := h.db [L, o] (Or.inr ⟨L, o, hbw, rfl⟩) o (by simp) hon
      apply h.ka M hon hnv
      rintro ⟨hv | hv, hl⟩
      · have hfo : fixF u.flags (IDX o).toNat = true :=
          (h.act.fixd _ hon).mpr ⟨asgF_of_true h.sinv.core hv, by unfold lvl at hl; exact UInt32.toNat_inj.mp (by rw [hl]; rfl)⟩
        obtain ⟨_, _, hfvo⟩ := h.root_of_fix hon hfo
        simp only [flushKeep, Bool.not_eq_true', Bool.or_eq_false_iff] at hk
        rw [hfvo, show vTrue (u.value o) = true from (isTrue_iff_vTrue u o).mp hv] at hk
        simp at hk
      · obtain ⟨hLt, hLl⟩ := bin_rootFalse h.sinv h.invS h.uf hbw hv hl
        have hfL : fixF u.flags (IDX L).toNat = true :=
          (h.act.fixd _ hLn).mpr ⟨asgF_of_true h.sinv.core hLt, by unfold lvl at hLl; exact UInt32.toNat_inj.mp (by rw [hLl]; rfl)⟩
        have := ((ka_iff _ _ _ _ _).mp hL).2.2
        rw [hfL] at this; simp at this


theorem CmpPre.mvMap {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u)
    {st : U32Vec × ByteArray × U32Vec × Lit × UInt32} (hI : CLInv u u.vars.toNat st) (M : Lit → Lit) {W : Nat}
    (hW : 2 * u.vars.toNat ≤ W) :
    MvMap (cu1 u st).mapLiteral (compactRen u.flags u.vars.toNat h.sinv.ws.varsBound M).KA W := by
  have hn := h.sinv.ws.varsBound
  refine ⟨fun L L' hL hL' e => ?_, fun L hL => ?_⟩
  · rw [h.u1_ka hI M hL, h.u1_ka hI M hL'] at e
    exact RenMap.rL_inj _ hL.kl hL'.kl e
  · have hLn := ((ka_iff _ _ _ _ _).mp hL).1
    have hr := RenMap.rL_lt _ hL.kl
    have hle := (compactRen u.flags u.vars.toNat hn M).le
    have hn' : (compactRen u.flags u.vars.toNat hn M).n = u.vars.toNat := rfl
    rw [h.u1_ka hI M hL]
    rw [IDX_toNat] at hLn hr
    omega

/-- The hypotheses of the coupled sweep on the clauses. -/
theorem CmpPre.swMapH {Φ : (Nat → Bool) → Prop} {u : Solver} (h : CmpPre Φ u)
    {st : U32Vec × ByteArray × U32Vec × Lit × UInt32} (hI : CLInv u u.vars.toNat st) (M : Lit → Lit)
    {Q : List Ref} (hQ : ∀ r ∈ Q, r ∈ u.refsL) :
    SwMapH (u.flushAllWatchedClauses 0) Q (cu1 u st).mapLiteral
      (compactRen u.flags u.vars.toNat h.sinv.ws.varsBound M).KA := by
  have hn := h.sinv.ws.varsBound
  have hws := h.sinv.ws
  obtain ⟨E1, E2, _, _⟩ := flush_entries u 0 hn hws.words
  generalize u.flushAllWatchedClauses 0 = a1 at E1 E2 ⊢
  have eA : a1.arena = u.arena := by have := congrArg Solver.arena E1; exact this
  have eS : a1.asg = u.asg := by have := congrArg Solver.asg E1; exact this
  have hlive : ∀ r ∈ Q, a1.arena.garbage r = false → u.LiveRef r := fun r hr hg => ⟨hQ r hr, by rw [← eA]; exact hg⟩
  have hcl : ∀ r, a1.clauseL r = u.clauseL r := fun r => by unfold clauseL; rw [eA]
  refine ⟨fun r hr hg x hx => ?_, fun r hr hg x hx hf ht => ?_, h.mvMap hI M (by rw [E2]; exact hws.watchesSize)⟩
  · rw [hcl] at hx
    have hL := hlive r hr hg
    have hxv : (IDX x).toNat < u.vars.toNat := (hws.live r hL).2.2.2.2.2.2 x hx
    have hd := h.db_not_drop (Or.inl ⟨r, hL, rfl⟩) hx hxv
    refine ⟨h.u1_valid hI hxv hd, fun e => ?_⟩
    rw [e] at hxv; simp [IDX, INVALID_LIT] at hxv; omega
  · rw [hcl] at hx
    have hL := hlive r hr hg
    have hxv : (IDX x).toNat < u.vars.toNat := (hws.live r hL).2.2.2.2.2.2 x hx
    have hnv := h.db (u.clauseL r) (Or.inl ⟨r, hL, rfl⟩) x hx hxv
    have hrf : u.rootF x = false := by
      have : a1.rootF x = u.rootF x := by unfold rootF value level'; rw [eS]
      rw [← this]; exact hf
    have hrt : u.rootT x = false := by
      have : a1.rootT x = u.rootT x := by unfold rootT value level'; rw [eS]
      rw [← this]; exact ht
    apply h.ka M hxv hnv
    rintro ⟨hv | hv, hl⟩
    · have := (rootT_iff x).mpr ⟨hv, hl⟩; rw [hrt] at this; simp at this
    · have := (rootF_iff x).mpr ⟨hv, hl⟩; rw [hrf] at this; simp at this


/-! ### The whole collection -/

/-- The facts about the non-compacting sweep output used by the finalization. -/
theorem CmpPre.swout {Φ : (Nat → Bool) → Prop} {u : Solver} {Q : List Ref} {t : Solver} {N : List Ref}
    (h : CmpPre Φ u) (hO : SwOut (u.flushAllWatchedClauses 0) 0 Q t N) (M : Lit → Lit) :
    t.vars = u.vars ∧ actF t.flags = actF u.flags ∧ fxS t.flags = fxS u.flags ∧
    t.arena.chain 0 t.arena.sizeWards = N ∧
    (∀ x ∈ t.trailL, (compactRen u.flags u.vars.toNat h.sinv.ws.varsBound M).KA x) ∧ (t.trailL.map IDX).Nodup ∧
    (∀ j < u.vars.toNat, fixF u.flags j = false → asgF t.asg j = true →
      ∃ i < t.asg.trail.size, (IDX (t.asg.trail.get! i)).toNat = j) ∧
    (2 * u.vars.toNat ≤ t.asg.values.size ∧ u.vars.toNat ≤ t.asg.aLevel.size ∧
      u.vars.toNat ≤ t.asg.aReason.size ∧ u.vars.toNat ≤ t.asg.aBits.size) ∧
    2 * u.vars.toNat ≤ t.watches.size ∧ (∀ j, 2 * u.vars.toNat ≤ j → t.asg.values.get! j = 0) ∧
    t.asg.aLevel.size ≤ t.asg.aTrail.size := by
  have hn := h.sinv.ws.varsBound
  have hws := h.sinv.ws
  have hc := h.sinv.core
  have hrs := h.sinv.rsizes
  obtain ⟨E1, E2, _, _⟩ := flush_entries u 0 hn hws.words
  have eA1 : (u.flushAllWatchedClauses 0).asg = u.asg := by have := congrArg Solver.asg E1; exact this
  have eV1 : (u.flushAllWatchedClauses 0).vars = u.vars := by have := congrArg Solver.vars E1; exact this
  have hfA : actF (u.flushAllWatchedClauses 0).flags = actF u.flags := actF_flushAllLoop _ _ _ _
  have hfX : fxS (u.flushAllWatchedClauses 0).flags = fxS u.flags := fxS_flushAllLoop _ _ _ _
  have eV : t.vars = u.vars := by
    have := congrArg Solver.vars hO.frame; rw [← eV1]; exact this
  have eF : t.flags = (u.flushAllWatchedClauses 0).flags := by
    have := congrArg Solver.flags hO.frame; exact this
  have eT : t.asg.trail = u.asg.trail := by rw [hO.asg, eA1]
  have eVal : t.asg.values = u.asg.values := by rw [hO.asg, eA1]
  have eL : t.asg.aLevel = u.asg.aLevel := by rw [hO.asg, eA1]
  have eTL : t.trailL = u.trailL := by unfold trailL; rw [eT]
  have huf : ∀ x ∈ u.trailL, u.lvl x ≠ 0 := by
    intro x hx e
    have hcnt := (ufCount_iff u).mp hrs.2.2.2.2
    rw [h.uf] at hcnt
    have := List.countP_eq_zero.mp hcnt x hx
    simp [e] at this
  have hlt : ∀ x, u.IsTrue x → (IDX x).toNat < u.vars.toNat := by
    intro x hx
    apply Classical.byContradiction; intro hge
    have := hrs.2.2.1 x.toNat (by rw [IDX_toNat] at hge; omega)
    unfold IsTrue at hx; rw [hx] at this; exact absurd this (by decide)
  have hs1 : 2 * u.vars.toNat ≤ t.asg.values.size := by rw [eVal]; exact hc.sizes.1
  have hs2 : u.vars.toNat ≤ t.asg.aLevel.size := by rw [eL]; exact hc.sizes.2
  have hs3 : u.vars.toNat ≤ t.asg.aReason.size := by rw [hO.rsz.1, eA1]; exact hrs.1
  have hs4 : u.vars.toNat ≤ t.asg.aBits.size := by rw [hO.rsz.2, eA1]; exact hrs.2.1
  have hs5 : 2 * u.vars.toNat ≤ t.watches.size := by rw [hO.wsz, E2]; exact hws.watchesSize
  refine ⟨eV, by rw [eF, hfA], by rw [eF, hfX], ?_, fun x hx => ?_, by rw [eTL]; exact hrs.2.2.2.1,
    fun j hj hf ha => ?_, ⟨hs1, hs2, hs3, hs4⟩, hs5, fun j hj => by rw [eVal]; exact hrs.2.2.1 j hj,
    by rw [hO.asg, eA1]; exact h.sinv.levelOK.tpos.size⟩
  · obtain ⟨P, hP, _, hT, _⟩ := hO.chain
    rw [LayoutTo_zero hP, List.nil_append] at hT
    exact hT
  · rw [eTL] at hx
    have ht := hc.trailTrue x hx
    apply h.ka M (hlt x ht) ?_ (fun ⟨_, hl⟩ => huf x hx hl)
    unfold nvF; rw [asgF_of_true hc ht]; simp
  · have ha' : asgF u.asg j = true := by unfold asgF at ha ⊢; rw [← eVal]; exact ha
    have hl : u.asg.aLevel.get! j ≠ 0 := by
      intro e; have := (h.act.fixd _ hj).mpr ⟨ha', e⟩; rw [hf] at this; simp at this
    have hj30 : j < 2 ^ 30 := by omega
    have hIL : (IDX (LIT (UInt32.ofNat j))).toNat = j := by
      rw [IDX_LIT_toNat _ (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega)]
      exact UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
    have hasg := assigned_of_asgF hc (x := LIT (UInt32.ofNat j)) (by rw [hIL]; exact ha')
    have hx : ∃ x, u.IsTrue x ∧ (IDX x).toNat = j := by
      rcases hasg with ht | hfl
      · exact ⟨_, ht, hIL⟩
      · exact ⟨NOT (LIT (UInt32.ofNat j)), (hc.valCons _).1.mpr (by rw [NOT_NOT]; exact hfl), by rw [IDX_NOT, hIL]⟩
    obtain ⟨x, hxt, hxj⟩ := hx
    rcases hc.trueOnTrail x hxt with hm | hm
    · rw [← eTL] at hm
      obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hm
      refine ⟨i, by simpa [trailL] using hi, ?_⟩
      rw [get!_eq_view_getElem _ (by simpa [trailL] using hi)]
      show (IDX t.trailL[i]).toNat = j
      rw [hix, hxj]
    · exfalso; apply hl; unfold lvl at hm; rw [hxj] at hm; exact UInt32.toNat_inj.mp (by rw [hm]; rfl)

/-- The binary reasons of the non-compacting sweep output are literals of variables. -/
theorem CmpPre.swout_br {Φ : (Nat → Bool) → Prop} {u : Solver} {Q : List Ref} {t : Solver} {N : List Ref}
    (h : CmpPre Φ u) (hO : SwOut (u.flushAllWatchedClauses 0) 0 Q t N) :
    ∀ v < u.vars.toNat, fixF u.flags v = false → (t.asg.aBits.get! v &&& ABits.binary != 0) = true →
      asgF t.asg v = true → (IDX (t.asg.aReason.get! v)).toNat < u.vars.toNat := by
  intro v hv hf hb ha
  have hn := h.sinv.ws.varsBound
  have hws := h.sinv.ws
  have hc := h.sinv.core
  have hrs := h.sinv.rsizes
  obtain ⟨E1, _, _, _⟩ := flush_entries u 0 hn hws.words
  have eA1 : (u.flushAllWatchedClauses 0).asg = u.asg := by have := congrArg Solver.asg E1; exact this
  have eVal : t.asg.values = u.asg.values := by rw [hO.asg, eA1]
  have ha' : asgF u.asg v = true := by unfold asgF at ha ⊢; rw [← eVal]; exact ha
  have hl : u.asg.aLevel.get! v ≠ 0 := by
    intro e; have := (h.act.fixd _ hv).mpr ⟨ha', e⟩; rw [hf] at this; simp at this
  have hIL : (IDX (LIT (UInt32.ofNat v))).toNat = v := by
    rw [IDX_LIT_toNat _ (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega)]
    exact UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  have hasg := assigned_of_asgF hc (x := LIT (UInt32.ofNat v)) (by rw [hIL]; exact ha')
  have hx : ∃ x, u.IsTrue x ∧ (IDX x).toNat = v := by
    rcases hasg with ht | hfl
    · exact ⟨_, ht, hIL⟩
    · exact ⟨NOT (LIT (UInt32.ofNat v)), (hc.valCons _).1.mpr (by rw [NOT_NOT]; exact hfl), by rw [IDX_NOT, hIL]⟩
  obtain ⟨x, hxt, hxv⟩ := hx
  have hxl : 0 < u.lvl x := by
    unfold lvl; rw [hxv]; exact Nat.pos_of_ne_zero (fun e => hl (UInt32.toNat_inj.mp (by rw [e]; rfl)))
  have hval : ∀ y : Lit, u.IsFalse y → (IDX y).toNat < u.vars.toNat := by
    intro y hy
    apply Classical.byContradiction; intro hge
    have := hrs.2.2.1 y.toNat (by rw [IDX_toNat] at hge; omega)
    unfold IsFalse at hy; rw [hy] at this; exact absurd this (by decide)
  have hRS := hO.reasons x (by unfold IsTrue at hxt ⊢; rw [eA1]; exact hxt) (by unfold lvl at hxl ⊢; rw [eA1]; exact hxl)
  have hbt : t.binOf x = true := by
    unfold binOf isBinaryReason abit abits; rw [hxv]; exact hb
  have heR : t.reasonOf x = t.asg.aReason.get! v := by unfold reasonOf reasonIdx; rw [hxv]
  rw [← heR]
  have hRA := h.sinv.reasons x hxt hxl
  have eW : (u.flushAllWatchedClauses 0).reasonOf x = u.reasonOf x := by unfold reasonOf reasonIdx; rw [eA1]
  have eWb : (u.flushAllWatchedClauses 0).binOf x = u.binOf x := by
    unfold binOf isBinaryReason abit abits; rw [eA1]
  have eWc : ∀ r, (u.flushAllWatchedClauses 0).clauseL r = u.clauseL r := by
    intro r; unfold clauseL; have := congrArg Solver.arena E1; rw [show (u.flushAllWatchedClauses 0).arena = u.arena from this]
  unfold RS at hRS
  rw [eW, eWb] at hRS
  split at hRS
  · rename_i hcond
    rcases hRS with ⟨hm, _⟩ | ⟨hb', _⟩ | ⟨_, _, hm, _⟩
    · simp at hm
    · rw [hbt] at hb'; simp at hb'
    · rcases hRA with ⟨_, e⟩ | ⟨e, _⟩ | ⟨_, hlive, _, _⟩
      · exact absurd e hcond.2.1
      · rw [hcond.1] at e; simp at e
      · exact (hws.live _ hlive).2.2.2.2.2.2 _ (by rw [← eWc]; exact filt_sub hm)
  · obtain ⟨hr, hbb⟩ := hRS
    rw [hr]
    rw [hbt] at hbb
    rcases hRA with ⟨e, _⟩ | ⟨_, hante⟩ | ⟨e, _⟩
    · rw [← hbb] at e; simp at e
    · exact hval _ hante.1.1
    · rw [← hbb] at e; simp at e

/-- The facts used by the coupled rewatch. -/
theorem CmpPre.swout_rw {Φ : (Nat → Bool) → Prop} {u : Solver} {Q : List Ref} {t : Solver} {N : List Ref}
    (h : CmpPre Φ u) (hO : SwOut (u.flushAllWatchedClauses 0) 0 Q t N) :
    (∀ r ∈ t.arena.chain 0 t.arena.sizeWards, t.arena.shrunken r = false) ∧
    (∀ r ∈ t.arena.chain 0 t.arena.sizeWards, 2 ≤ (t.arena.size r).toNat) ∧
    2 * u.vars.toNat ≤ t.watches.size := by
  have hws := h.sinv.ws
  obtain ⟨_, E2, _, _⟩ := flush_entries u 0 hws.varsBound hws.words
  obtain ⟨P, hP, _, hT, _⟩ := hO.chain
  rw [LayoutTo_zero hP, List.nil_append] at hT
  have hch : t.arena.chain 0 t.arena.sizeWards = N := hT
  refine ⟨fun r hr => hO.shr r (hch ▸ hr), fun r hr => ?_, by rw [hO.wsz, E2]; exact hws.watchesSize⟩
  obtain ⟨_, _, _, _, _, _, _, h3⟩ := hO.newCl r (hch ▸ hr)
  omega

/-- The compacting collection with projections instead of tuple patterns. -/
theorem sparseCollectCompact_eq (s : Solver) (start : Ref) :
    s.sparseCollectCompactP start =
      ((if ((s.compactLiterals.2.2.flushAllWatchedClausesMap start).sparseSweepGarbageClauses start
            (s.compactLiterals.2.2.flushAllWatchedClausesMap start).mapLiteral).1 != INVALID_REF then
          (((s.compactLiterals.2.2.flushAllWatchedClausesMap start).sparseSweepGarbageClauses start
            (s.compactLiterals.2.2.flushAllWatchedClausesMap start).mapLiteral).2.finalizeCompactingP
            s.compactLiterals.1 s.compactLiterals.2.1).moveRedundantClausesToTheEnd
            ((s.compactLiterals.2.2.flushAllWatchedClausesMap start).sparseSweepGarbageClauses start
              (s.compactLiterals.2.2.flushAllWatchedClausesMap start).mapLiteral).1
        else (((s.compactLiterals.2.2.flushAllWatchedClausesMap start).sparseSweepGarbageClauses start
            (s.compactLiterals.2.2.flushAllWatchedClausesMap start).mapLiteral).2.finalizeCompactingP
            s.compactLiterals.1 s.compactLiterals.2.1)).rewatchClauses start) := rfl

theorem finalize_oor (X : Solver) (v : UInt32) (m : Lit) : (X.finalizeCompactingP v m).outOfResources = X.outOfResources := by
  by_cases hne : v = X.vars
  · rw [hne, finalize_eq_self]
  · rw [finalize_eq _ _ _ hne]
    have := congrArg Solver.outOfResources (finTail_fields { X with exportMap := clearExport X } v m).2.2.2.2.2.2
    exact this

theorem collect_ren {Φ : (Nat → Bool) → Prop} {u : Solver} {Q : List Ref} (h : CmpPre Φ u)
    (hC : ColPre Φ u 0 [] Q)
    (hfu : ∀ j < u.vars.toNat, keepV u.flags j = true → fixF u.flags j = false →
      ∀ i < u.units.size, (u32ToInt (u.units.get! i)).natAbs ≠ (u.exportMap.get! j).toNat) :
    (u.sparseCollectP true 0).outOfResources = true ∨
    ∃ M : Lit → Lit, (∀ x, (IDX x).toNat < u.vars.toNat →
        M x = if keepV u.flags (IDX x).toNat then newLit u.flags x else INVALID_LIT) ∧
      Ren (compactRen u.flags u.vars.toNat h.sinv.ws.varsBound M) (u.sparseCollectP false 0) (u.sparseCollectP true 0) := by
  have hn := h.sinv.ws.varsBound
  have hp := swPre_of hC
  obtain ⟨st, hI, hcl⟩ := compactLiterals_spec u h.em
  unfold sparseCollectP
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [sparseCollectCompact_eq]
  have e1 : u.compactLiterals.2.2 = cu1 u st := by rw [hcl]
  have e2 : u.compactLiterals.1 = st.2.2.2.2 := by rw [hcl]
  have e3 : u.compactLiterals.2.1 = st.2.2.2.1 := by rw [hcl]
  rw [e1, e2, e3]
  -- the flushes and the sweeps
  have hm : ((cu1 u st).flushAllWatchedClausesMap 0).mapLiteral = (cu1 u st).mapLiteral := by
    obtain ⟨F1, _⟩ := flushAllMap_spec (h.faHyp hI id)
    exact stripW_mapLiteral F1
  rw [hm]
  have hQ : ∀ r ∈ Q, r ∈ u.refsL := fun r hr => by rw [hC.refs]; simpa using hr
  have hcp := sparseSweep_couple hp (mapOK_noCompact hp) (h.swMapH hI id hQ) (h.swR0 hI id)
  have hsw := sweep_spec hp (Or.inl rfl)
  have hiK := sweep_impK ((cu1 u st).flushAllWatchedClausesMap 0) 0 (cu1 u st).mapLiteral
  obtain ⟨F1, _, _, _, F5, F6⟩ := flushAllMap_spec (h.faHyp hI id)
  have u2L : ((cu1 u st).flushAllWatchedClausesMap 0).importLit = st.1 := by
    have := congrArg Solver.importLit F1; exact this
  have u2B : ((cu1 u st).flushAllWatchedClausesMap 0).importBits = st.2.1 := by
    have := congrArg Solver.importBits F1; exact this
  have u2E : ((cu1 u st).flushAllWatchedClausesMap 0).exportMap = st.2.2.1 := by
    have := congrArg Solver.exportMap F1; exact this
  have u2U : ((cu1 u st).flushAllWatchedClausesMap 0).units = u.units := by
    have := congrArg Solver.units F1; exact this
  generalize (cu1 u st).flushAllWatchedClausesMap 0 = u2 at hcp hiK F5 F6 u2L u2B u2E u2U ⊢
  generalize (u.flushAllWatchedClauses 0).sparseSweepGarbageClauses 0 mapLiteralNoCompact = ra at hcp hsw ⊢
  generalize u2.sparseSweepGarbageClauses 0 (cu1 u st).mapLiteral = rb at hcp hiK ⊢
  obtain ⟨res, a2⟩ := ra
  obtain ⟨resb, u3⟩ := rb
  have hoorL : ∀ t : Solver, t.outOfResources = true →
      ((if (res != INVALID_REF) = true then t.moveRedundantClausesToTheEnd res else t).rewatchClauses 0).outOfResources
        = true := by
    intro t ht; rw [rewatchClauses_oor]; split
    · exact move_oor _ _ ht
    · exact ht
  have hoorLb : ∀ X : Solver, X.outOfResources = true → ((if (resb != INVALID_REF) = true then
      (X.finalizeCompactingP st.2.2.2.2 st.2.2.2.1).moveRedundantClausesToTheEnd resb
      else X.finalizeCompactingP st.2.2.2.2 st.2.2.2.1).rewatchClauses 0).outOfResources = true := by
    intro X hX; rw [rewatchClauses_oor]; split
    · exact move_oor _ _ (by rw [finalize_oor]; exact hX)
    · rw [finalize_oor]; exact hX
  rcases hcp with ⟨_, hoorb⟩ | ⟨hres, hPost⟩
  · left; exact hoorLb u3 hoorb
  rcases hsw with hoora | ⟨N, ⟨hO, hK⟩, hrN⟩
  · left; exact hoorLb u3 (by rw [stripC_oor hPost.strip]; exact hoora)
  simp only at hres hPost hO hrN hiK ⊢
  subst hres
  obtain ⟨sV, sA, sX, sCh, sTr, sNd, sOn, sSz, sWs, sV0, sTs⟩ := h.swout hO id
  have hPost' := hPost
  unfold refsL at hPost'
  rw [sCh] at hPost'
  -- the compacting state after the sweep
  have hik1 : u3.importLit = st.1 := by have := congrArg (fun p => p.1) hiK; simpa [impK] using this.trans u2L
  have hik2 : u3.importBits = st.2.1 := by have := congrArg (fun p => p.2.1) hiK; simpa [impK] using this.trans u2B
  have hik3 : u3.exportMap = st.2.2.1 := by have := congrArg (fun p => p.2.2.1) hiK; simpa [impK] using this.trans u2E
  have hik4 : u3.flags = u2.flags := by have := congrArg (fun p => p.2.2.2.1) hiK; simpa [impK] using this
  have hik5 : u3.units = u.units := by
    have := congrArg (fun p => p.2.2.2.2.2) hiK; simp only [impK] at this; rw [this, u2U]
  have hfa : actF u3.flags = actF u.flags := by rw [hik4, F5]
  have hfx : fxS u3.flags = fxS u.flags := by rw [hik4, F6]
  have hfs : u.vars.toNat ≤ u3.flags.size := by
    have := congrArg Prod.snd hfx; simp only [fxS] at this; rw [this]; exact h.act.fsize
  have hhi : ∀ v, u.vars.toNat ≤ v → fxK u.flags v = (false, false) := by
    intro v hv; obtain ⟨e1, e2⟩ := h.act.hi v hv; unfold fxK; rw [e1, e2]
  -- the finalization
  have hRen4 : Ren (compactRen u.flags u.vars.toNat hn ({ u3 with exportMap := clearExport u3 } : Solver).mapLiteral)
      a2 (u3.finalizeCompactingP st.2.2.2.2 st.2.2.2.1) := by
    by_cases hall : cntK u.flags u.vars.toNat = u.vars.toNat
    · exact finalize_ren_same hI h.em rfl h.el h.fna hik1 hik2 hik3 hfa hfx hPost' sV sA sX sCh hO.shr sTr sSz sTs hfs sWs
        sV0 (h.swout_br hO) hhi h.act.bound hall
    · exact finalize_ren hI h.em rfl h.el h.fna hik1 hik2 hik3 hfa hfx hPost' sV sA sX sCh hO.shr sTr sNd sOn sSz sTs
        hfs sWs hall (by rw [hik5]; exact hfu)
  have hMc : ∀ x, (IDX x).toNat < u.vars.toNat → ({ u3 with exportMap := clearExport u3 } : Solver).mapLiteral x =
      if keepV u.flags (IDX x).toNat then newLit u.flags x else INVALID_LIT :=
    fun x hx => mapLiteral_clear hI h.em h.el h.fna hik1 hik2 hik3 ((stripC_vars hPost.strip).trans sV) hfa hfx x hx
  by_cases hmv : (res != INVALID_REF) = true
  · rw [ite_eq_left hmv, ite_eq_left hmv]
    have hrN' : res ∈ N ∧ res = a2.firstReducible := by
      rcases hrN with e | e
      · rw [e] at hmv; simp at hmv
      · exact e
    rcases move_ren hp hO hrN'.1 hRen4 with hoor | hRen5
    · left; rw [rewatchClauses_oor]; exact hoor.2
    rcases move_spec hp hO hrN'.1 hK hrN'.2 with hoor | ⟨N', hO', -⟩
    · left; rw [rewatchClauses_oor, hRen5.toX.oor_eq]; exact hoor
    obtain ⟨r1, r2, r3⟩ := h.swout_rw hO'
    exact Or.inr ⟨_, hMc, rewatch_ren hRen5 hO'.lay r1 r2 hO'.words r3⟩
  · rw [ite_eq_right hmv, ite_eq_right hmv]
    obtain ⟨r1, r2, r3⟩ := h.swout_rw hO
    exact Or.inr ⟨_, hMc, rewatch_ren hRen4 hO.lay r1 r2 hO.words r3⟩

end Solver
end LeanKissat
