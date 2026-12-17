import LeanKissat.Proofs.ConflictLevel

/-!
# `analyzeFailedLiteral` (conflicts on decision level one)
-/

namespace LeanKissat
namespace Solver
open Arena

/-- The invariant of the failed-literal resolution walk. -/
structure FInv (Φ : (Nat → Bool) → Prop) (s0 : Solver) (c : CRef) (m : Nat) (s : Solver) (t u : Nat) : Prop where
  af : AF s s0
  ana : ∀ y, s0.IsFalse y → 0 < s0.lvl y → s.isAnalyzed (IDX y) = true →
    (∃ p < t, s0.trailL[p]? = some (NOT y)) ∨ Resolved s0 s (NOT y)
  anaAssigned : ∀ i, s.isAnalyzed i = true → ∃ y, IDX y = i ∧ s0.IsFalse y ∧ 0 < s0.lvl y
  count : u = pendCount s0 s 1 t
  tle : t ≤ s0.trailL.length
  conf : ∀ k, k < m → s0.lvl (s0.crefLit c k) = 0 ∨ s.isAnalyzed (IDX (s0.crefLit c k)) = true
  units : ∀ x ∈ s.clause.view, Implied Φ [x] ∧ s0.ValidLit x ∧ s0.IsFalse x
  listed : Listed s
  others : ∀ i b, (b = ABits.poisoned ∨ b = ABits.removable ∨ b = ABits.shrinkable) → s.abit i b = false
  /-- the variable of the decision of level one (`failed`) is not analyzed -/
  nfa : ∀ f, s0.framesL[0]? = some f → ∀ l, s0.trailL[f]? = some l → s.isAnalyzed (IDX l) = false

/-- `notFailed` is the negation of the decision of level one. -/
def NF1 (s0 : Solver) (notFailed : Lit) : Prop :=
  ∀ f, s0.framesL[0]? = some f → ∀ l, s0.trailL[f]? = some l → notFailed = NOT l

/-- The decision of level one starts the level (`DecOK`). -/
theorem DBase.dec1 {Φ : (Nat → Bool) → Prop} {s0 : Solver} (hb : DBase Φ s0 1) :
    ∃ f, s0.framesL[0]? = some f ∧ s0.trailL[f]? = some (s0.frameDecisionAt 1) := by
  obtain ⟨f, hf1, hf2, _⟩ := hb.inv.levelOK.dec.2 1 (by omega) (by rw [hb.level]; exact Nat.le_refl _)
  exact ⟨f, hf1, hf2⟩

theorem DBase.nf1 {Φ : (Nat → Bool) → Prop} {s0 : Solver} (hb : DBase Φ s0 1) :
    NF1 s0 (NOT (s0.frameDecisionAt 1)) := by
  intro f hf l hl
  obtain ⟨f', h1, h2⟩ := hb.dec1
  have ef : f = f' := Option.some.inj (hf.symm.trans h1)
  subst ef
  have el : l = s0.frameDecisionAt 1 := Option.some.inj (hl.symm.trans h2)
  rw [el]

/-- With one pending literal `lit` at position `p`, every analyzed literal is derivable from `NOT lit`. -/
theorem failed_derive {Φ : (Nat → Bool) → Prop} {s0 : Solver} {c : CRef} (hb : DBase Φ s0 1)
    {s : Solver} {t : Nat} (h : FInv Φ s0 c (s0.crefSize c) s t 1) {lit : Lit} {p : Nat} (hpt : p < t)
    (hp : s0.trailL[p]? = some lit) (hcount : pendCount s0 s 1 p = 0)
    (hgap : ∀ q, p < q → q < t → ∀ l, s0.trailL[q]? = some l → anaP s0 s 1 l = false) :
    ∀ y, s0.IsFalse y → 0 < s0.lvl y → s.isAnalyzed (IDX y) = true → DerFalse s0 [NOT lit] y := by
  have hnd := hb.trail_nodup
  suffices H : ∀ n, ∀ y, s0.trailL[n]? = some (NOT y) → s0.IsFalse y → 0 < s0.lvl y →
      s.isAnalyzed (IDX y) = true → DerFalse s0 [NOT lit] y by
    intro y hf hl ha
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp (hb.true_on_trail hf hl)
    exact H n y hn hf hl ha
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro y hn hf hl ha
  have hle : s0.lvl y ≤ 1 := by
    have := hb.inv.levelOK.trueLe (NOT y) (by
      have := (hb.inv.core.valCons (NOT y)).1; rw [NOT_NOT] at this; exact this.mpr hf)
    rw [hb.inv.core.lvlVar, hb.level] at this; exact this
  have heq : s0.lvl y = 1 := by omega
  by_cases hu : NOT y = lit
  · have : y = NOT lit := by rw [← hu, NOT_NOT]
    subst this; exact .inK (List.mem_singleton_self _)
  rcases h.ana y hf hl ha with ⟨q, hq, hqy⟩ | ⟨A, hA, hA'⟩
  · exfalso
    have hqn := nodup_pos_unique hnd hqy hn
    subst hqn
    have hana : anaP s0 s 1 (NOT y) = true := by
      unfold anaP; rw [IDX_NOT, ha, hb.inv.core.lvlVar, heq]; simp
    rcases Nat.lt_trichotomy q p with hlt | heq' | hgt
    · rw [pendCount, List.countP_eq_zero] at hcount
      have hmem : NOT y ∈ s0.trailL.take p := by
        rw [List.mem_iff_getElem?]; exact ⟨q, by rw [List.getElem?_take]; simp [hlt, hqy]⟩
      exact absurd hana (by simpa using hcount _ hmem)
    · subst heq'; rw [hp] at hqy; exact hu (Option.some.inj hqy).symm
    · rw [hgap q hgt hq _ hqy] at hana; exact absurd hana (by simp)
  · apply DerFalse.reason hA
    intro x hx
    have hante := hb.ante_of_antecedents hA hx
    rcases hA' x hx with h0 | hax
    · exact .root hante.1 h0
    · have hxl : 0 < s0.lvl x := by
        obtain ⟨y', hy', hf', hl'⟩ := h.anaAssigned _ hax
        have := hb.false_same_var hante.1 hf' hy'
        subst this; exact hl'
      obtain ⟨q, hq, hqx⟩ := hb.ante_before hn hante hxl
      exact ih q hq x hqx hante.1 hxl hax

/-- The conflict implies the unit `NOT lit` when `lit` is the only pending literal. -/
theorem failed_unit {Φ : (Nat → Bool) → Prop} {s0 : Solver} {c : CRef} (hb : DBase Φ s0 1)
    (hc : ConflictOK s0 s0 c) {s : Solver} {t : Nat} (h : FInv Φ s0 c (s0.crefSize c) s t 1) {lit : Lit} {p : Nat} (hpt : p < t)
    (hp : s0.trailL[p]? = some lit) (hcount : pendCount s0 s 1 p = 0)
    (hgap : ∀ q, p < q → q < t → ∀ l, s0.trailL[q]? = some l → anaP s0 s 1 l = false) :
    Implied Φ [NOT lit] := by
  apply implied_of_derFalse hb.inv.db hb.inv.binImp hb.inv.roots hb.inv.core.valCons hb.inv.core.lvlVar (hc.implied hb.inv.db)
  intro y hy
  simp only [List.mem_map, List.mem_range] at hy
  obtain ⟨k, hk, rfl⟩ := hy
  have hf := ConflictOK.lit_false hc hk
  rcases h.conf k hk with h0 | ha
  · exact .root hf h0
  · have hl : 0 < s0.lvl (s0.crefLit c k) := by
      obtain ⟨y', hy', hf', hl'⟩ := h.anaAssigned _ ha
      have := hb.false_same_var hf hf' hy'
      subst this; exact hl'
    exact failed_derive hb h hpt hp hcount hgap _ hf hl ha

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem antecedents_of_reasonAt {s : Solver} {x : Lit} (ht : s.IsTrue x) (hl : 0 < s.lvl x) (hr : s.ReasonAtA x)
    (hnd : s.reasonOf x ≠ DECISION_REASON) :
    ∃ A, s.Antecedents x A ∧ ∀ a ∈ A, s.Ante x a := by
  rcases hr with ⟨_, e⟩ | ⟨b1, b3, _⟩ | ⟨b1, b2, bd, b4, _⟩
  · exact absurd e hnd
  · exact ⟨[s.reasonOf x], ⟨ht, hl, Or.inl ⟨b1, rfl⟩⟩, fun a ha => by simp at ha; subst ha; exact b3⟩
  · refine ⟨(s.clauseL (s.reasonOf x)).filter (fun a => a != x), ⟨ht, hl, Or.inr ⟨b1, hnd, b2, bd, fun a => ?_⟩⟩,
      fun a ha => ?_⟩
    · simp [List.mem_filter]
    · obtain ⟨h1, h2⟩ := List.mem_filter.mp ha
      exact b4 a h1 (by simpa using h2)

/-- The negation of the decision of level one is implied: it is the only decision of the level
  (`DecOK`), so every other literal of the level has a reason (`reason_ne_decision`). -/
theorem failed_notFailed {Φ : (Nat → Bool) → Prop} {s0 : Solver} {c : CRef} (hb : DBase Φ s0 1)
    (hc : ConflictOK s0 s0 c) : Implied Φ [NOT (s0.frameDecisionAt 1)] := by
  have hs := hb.inv
  obtain ⟨f0, hf0, hd0⟩ := hb.dec1
  suffices H : ∀ n, ∀ y, s0.trailL[n]? = some (NOT y) → s0.IsFalse y → 0 < s0.lvl y →
      DerFalse s0 [NOT (s0.frameDecisionAt 1)] y by
    apply implied_of_derFalse hs.db hs.binImp hs.roots hs.core.valCons hs.core.lvlVar (hc.implied hs.db)
    intro y hy
    simp only [List.mem_map, List.mem_range] at hy
    obtain ⟨k, hk, rfl⟩ := hy
    have hf := ConflictOK.lit_false hc hk
    by_cases h0 : s0.lvl (s0.crefLit c k) = 0
    · exact .root hf h0
    · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp (hb.true_on_trail hf (by omega))
      exact H n _ hn hf (by omega)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro y hn hf hl
  have ht : s0.IsTrue (NOT y) := hs.core.trailTrue _ (List.mem_of_getElem? hn)
  have hle : s0.lvl y ≤ 1 := by
    have := hs.levelOK.trueLe (NOT y) ht
    rw [hs.core.lvlVar, hb.level] at this; exact this
  have hl1 : s0.lvl (NOT y) = 1 := by rw [hs.core.lvlVar]; omega
  by_cases hfn : f0 = n
  · subst hfn
    have e : s0.frameDecisionAt 1 = NOT y := Option.some.inj (hd0.symm.trans hn)
    have : y = NOT (s0.frameDecisionAt 1) := by rw [e, NOT_NOT]
    rw [this]; exact .inK (List.mem_singleton_self _)
  · have hr := reason_ne_decision hb hn hl1 (fun f hf e => hfn ((Option.some.inj (hf0.symm.trans hf)).trans e))
    obtain ⟨A, hA, hA'⟩ := antecedents_of_reasonAt ht (by rw [hl1]; omega) (hs.reasons _ ht (by rw [hl1]; omega)) hr
    apply DerFalse.reason hA
    intro x hx
    have hax := hA' x hx
    by_cases hx0 : s0.lvl x = 0
    · exact .root hax.1 hx0
    · obtain ⟨q, hq, hqx⟩ := hb.ante_before hn hax (by omega)
      exact ih q hq x hqx hax.1 (by omega)

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem Resolved.mono {s0 s t : Solver} {l : Lit} (h : Resolved s0 s l)
    (hm : ∀ i, s.isAnalyzed i = true → t.isAnalyzed i = true) : Resolved s0 t l := by
  obtain ⟨A, hA, hA'⟩ := h
  exact ⟨A, hA, fun x hx => (hA' x hx).imp_right (hm _)⟩

theorem FInv.push {Φ : (Nat → Bool) → Prop} {s0 : Solver} {c : CRef} {m : Nat} (hb : DBase Φ s0 1) {s : Solver} {t u : Nat}
    (h : FInv Φ s0 c m s t u) {x : Lit} (hx : s0.IsFalse x) (hxl : s0.lvl x = 1)
    (hna : s.isAnalyzed (IDX x) = false) (hpos : ∃ q < t, s0.trailL[q]? = some (NOT x))
    (hnf : ∀ f, s0.framesL[0]? = some f → ∀ l, s0.trailL[f]? = some l → x ≠ NOT l) :
    FInv Φ s0 c m (s.pushAnalyzed (IDX x)) t (u + 1) ∧
    (∀ i, s.isAnalyzed i = true → (s.pushAnalyzed (IDX x)).isAnalyzed i = true) ∧
    (s.pushAnalyzed (IDX x)).isAnalyzed (IDX x) = true ∧ (s.pushAnalyzed (IDX x)).clause = s.clause := by
  have hv := hb.valid_false hx
  have hsz : (IDX x).toNat < s.asg.aBits.size := by
    rw [h.af.bitsSize]; have := hb.inv.rsizes.2.1; unfold ValidLit at hv; omega
  have hab : ∀ i, (s.pushAnalyzed (IDX x)).isAnalyzed i = (if IDX x = i then true else s.isAnalyzed i) := by
    intro i; show (s.pushAnalyzed (IDX x)).abit i ABits.analyzed = _
    rw [pushAnalyzed_abit s _ i hsz _ (Or.inl rfl)]; simp; rfl
  have hmono : ∀ i, s.isAnalyzed i = true → (s.pushAnalyzed (IDX x)).isAnalyzed i = true := by
    intro i hi; rw [hab]; split <;> simp_all
  have hnew : (s.pushAnalyzed (IDX x)).isAnalyzed (IDX x) = true := by rw [hab]; simp
  refine ⟨⟨(pushAnalyzed_af s _).trans h.af, fun y hy hyl hya => ?_, fun i hi => ?_, ?_, h.tle,
    fun k hk => (h.conf k hk).imp_right (hmono _), h.units, pushAnalyzed_listed s _ hsz h.listed,
    fun i b hb' => ?_, fun f hf l hl => ?_⟩, hmono, hnew, rfl⟩
  · rw [hab] at hya
    by_cases e : IDX x = IDX y
    · have := hb.false_same_var hx hy e.symm
      subst this; exact Or.inl hpos
    · rw [ite_eq_right e] at hya
      exact (h.ana y hy hyl hya).imp_right (fun hr => hr.mono hmono)
  · rw [hab] at hi
    by_cases e : IDX x = i
    · subst e; exact ⟨x, rfl, hx, by omega⟩
    · rw [ite_eq_right e] at hi; exact h.anaAssigned i hi
  · rw [h.count]
    unfold pendCount
    obtain ⟨q, hq, hqx⟩ := hpos
    have hmem : NOT x ∈ s0.trailL.take t := by
      rw [List.mem_iff_getElem?]; exact ⟨q, by rw [List.getElem?_take]; simp [hq, hqx]⟩
    have hnd : (s0.trailL.take t).Nodup := hb.trail_nodup.sublist (List.take_sublist _ _)
    symm
    apply countP_succ_of_unique _ _ _ (NOT x) hmem hnd
    · unfold anaP; rw [IDX_NOT, hnew, hb.inv.core.lvlVar, hxl]; simp
    · unfold anaP; rw [IDX_NOT, hna]; simp
    · intro z hz hne
      unfold anaP
      rw [hab]
      have : IDX x ≠ IDX z := by
        intro e
        exact hne (hb.idx_unique (List.mem_of_mem_take hz) (List.mem_of_mem_take hmem) (by rw [IDX_NOT, e]))
      rw [ite_eq_right this]
  · rw [pushAnalyzed_abit s _ i hsz _ (by rcases hb' with rfl | rfl | rfl <;> simp)]
    have : b ≠ ABits.analyzed := by rcases hb' with rfl | rfl | rfl <;> decide
    simp [this]; exact h.others i b hb'
  · rw [hab]
    have hlT : s0.IsTrue l := hb.inv.core.trailTrue _ (List.mem_of_getElem? hl)
    have hne : IDX x ≠ IDX l := by
      intro e
      have hnl : s0.IsFalse (NOT l) := (hb.inv.core.valCons l).1.mp hlT
      exact hnf f hf l hl (hb.false_same_var hx hnl (by rw [IDX_NOT]; exact e.symm)).symm
    rw [ite_eq_right hne]; exact h.nfa f hf l hl

/-- Moving the trail pointer to the resolved literal at `p`. -/
theorem FInv.move {Φ : (Nat → Bool) → Prop} {s0 : Solver} {c : CRef} {m : Nat} (hb : DBase Φ s0 1) {s : Solver} {t u : Nat}
    (h : FInv Φ s0 c m s t u) {lit : Lit} {p : Nat} (hpt : p < t) (hp : s0.trailL[p]? = some lit)
    (hlit : s.isAnalyzed (IDX lit) = true) (hres : Resolved s0 s lit)
    (hgap : ∀ q, p < q → q < t → ∀ l, s0.trailL[q]? = some l → s.isAnalyzed (IDX l) = false) :
    FInv Φ s0 c m s p (u - 1) := by
  have hlt : s0.IsTrue lit := hb.inv.core.trailTrue _ (List.mem_of_getElem? hp)
  have hll : s0.lvl lit = 1 := by
    obtain ⟨y, hy, hf, hl⟩ := h.anaAssigned _ hlit
    have hnty := hb.true_on_trail hf hl
    have : NOT y = lit := hb.idx_unique hnty (List.mem_of_getElem? hp) (by rw [IDX_NOT, hy])
    rw [← this, hb.inv.core.lvlVar]
    have := hb.inv.levelOK.trueLe (NOT y) (by rw [this]; exact hlt)
    rw [hb.inv.core.lvlVar, hb.level] at this; omega
  have hana : anaP s0 s 1 lit = true := by unfold anaP; rw [hlit, hll]; simp
  have hsplit := pendCount_split hpt h.tle hp hana (fun q h1 h2 l hl => by
    unfold anaP; rw [hgap q h1 h2 l hl]; simp)
  refine ⟨h.af, fun y hy hyl hya => ?_, h.anaAssigned, by rw [h.count, hsplit]; omega, by have := h.tle; omega,
    h.conf, h.units, h.listed, h.others, h.nfa⟩
  rcases h.ana y hy hyl hya with ⟨q, hq, hqy⟩ | hr
  · rcases Nat.lt_trichotomy q p with hlt' | heq | hgt
    · exact Or.inl ⟨q, hlt', hqy⟩
    · subst heq; rw [hp] at hqy
      have : NOT y = lit := (Option.some.inj hqy).symm
      rw [this]; exact Or.inr hres
    · have := hgap q hgt hq _ hqy; rw [IDX_NOT, hya] at this; simp at this
  · exact Or.inr hr

/-- An analyzed level-one literal whose negation is before `t` is pending: `0 < u`. -/
theorem FInv.pos {Φ : (Nat → Bool) → Prop} {s0 : Solver} {c : CRef} {m : Nat} (hb : DBase Φ s0 1) {s : Solver}
    {t u : Nat} (h : FInv Φ s0 c m s t u) {x : Lit} (hxl : s0.lvl x = 1) (ha : s.isAnalyzed (IDX x) = true)
    {q : Nat} (hq : q < t) (hqx : s0.trailL[q]? = some (NOT x)) : 0 < u := by
  rw [h.count]; unfold pendCount
  apply List.countP_pos_iff.mpr
  refine ⟨NOT x, ?_, ?_⟩
  · rw [List.mem_iff_getElem?]; exact ⟨q, by rw [List.getElem?_take]; simp [hq, hqx]⟩
  · unfold anaP; rw [IDX_NOT, ha, hb.inv.core.lvlVar, hxl]; simp

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem conflict_distinct {Φ : (Nat → Bool) → Prop} {s0 : Solver} {L : Nat} (hb : DBase Φ s0 L) {c : CRef}
    (hc : ConflictOK s0 s0 c) : ∀ j k, j < s0.crefSize c → k < s0.crefSize c → j ≠ k →
      IDX (s0.crefLit c j) ≠ IDX (s0.crefLit c k) := by
  intro j k hj hk hjk e
  have hfj := ConflictOK.lit_false hc hj
  have hfk := ConflictOK.lit_false hc hk
  have heq := hb.false_same_var hfk hfj e
  cases c with
  | binConflict =>
    obtain ⟨hbw, _, _⟩ := hc
    have hne := (hb.inv.ws.bin _ _ hbw).2.2.2
    simp [crefSize] at hj hk
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact hjk rfl
    · simp [crefLit] at heq; exact hne heq
    · simp [crefLit] at heq; exact hne heq.symm
    · exact hjk rfl
  | large r =>
    have hnd := (hb.inv.ws.live r hc.1).2.1
    rw [List.Nodup, List.pairwise_iff_getElem] at hnd
    have hlen : (s0.clauseL r).length = (s0.arena.size r).toNat := length_litsL _ _
    simp only [crefSize] at hj hk
    have gj : (s0.clauseL r)[j]'(by omega) = s0.crefLit (.large r) j := getElem_litsL _ _ _ _
    have gk : (s0.clauseL r)[k]'(by omega) = s0.crefLit (.large r) k := getElem_litsL _ _ _ _
    rcases Nat.lt_or_gt_of_ne hjk with h' | h'
    · exact hnd j k (by omega) (by omega) h' (by rw [gj, gk]; exact heq)
    · exact hnd k j (by omega) (by omega) h' (by rw [gj, gk]; exact heq.symm)

/-- The collected units `L`: negations of trail literals at positions `≥ t` on distinct variables,
  not on the root level and not on the variable of the decision of level one. -/
structure UPos (s0 : Solver) (L : List Lit) (t : Nat) : Prop where
  pos : ∀ x ∈ L, ∃ q, t ≤ q ∧ s0.trailL[q]? = some (NOT x)
  nodup : (L.map IDX).Nodup
  lvl : ∀ x ∈ L, 0 < s0.lvl x
  nf : ∀ f, s0.framesL[0]? = some f → ∀ l, s0.trailL[f]? = some l → ∀ x ∈ L, IDX x ≠ IDX l

theorem UPos.nil {s0 : Solver} {t : Nat} : UPos s0 [] t :=
  ⟨fun _ h => absurd h (by simp), by simp, fun _ h => absurd h (by simp), fun _ _ _ _ _ h => absurd h (by simp)⟩

theorem UPos.mono {s0 : Solver} {L : List Lit} {t t' : Nat} (h : UPos s0 L t) (ht : t' ≤ t) : UPos s0 L t' :=
  ⟨fun x hx => by obtain ⟨q, hq, hqx⟩ := h.pos x hx; exact ⟨q, by omega, hqx⟩, h.nodup, h.lvl, h.nf⟩

theorem UPos.push {Φ : (Nat → Bool) → Prop} {s0 : Solver} {L : List Lit} {t p : Nat} {lit : Lit}
    (hb : DBase Φ s0 1) (h : UPos s0 L t) (hpt : p < t) (hp : s0.trailL[p]? = some lit) (hl : 0 < s0.lvl lit)
    (hnf : ∀ f, s0.framesL[0]? = some f → ∀ l, s0.trailL[f]? = some l → IDX lit ≠ IDX l) :
    UPos s0 (L ++ [NOT lit]) p := by
  refine ⟨fun x hx => ?_, ?_, fun x hx => ?_, fun f hf l hl x hx => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨q, hq, hqx⟩ := h.pos x hx; exact ⟨q, by omega, hqx⟩
    · simp at hx; subst hx; exact ⟨p, Nat.le_refl _, by rw [NOT_NOT]; exact hp⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨h.nodup, by simp, fun a ha b hb' e => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q, hq, hqx⟩ := h.pos x hx
    have e' : NOT x = lit := hb.idx_unique (List.mem_of_getElem? hqx) (List.mem_of_getElem? hp)
      (by rw [IDX_NOT, e, hb', IDX_NOT])
    rw [e'] at hqx
    have := nodup_pos_unique hb.trail_nodup hqx hp
    omega
  · rcases List.mem_append.mp hx with hx | hx
    · exact h.lvl x hx
    · simp at hx; subst hx; rw [hb.inv.core.lvlVar]; exact hl
  · rcases List.mem_append.mp hx with hx | hx
    · exact h.nf f hf l hl x hx
    · simp at hx; subst hx; rw [IDX_NOT]; exact hnf f hf l hl

/-- Facts kept by every step of the failed-literal analysis. -/
structure FPost (Φ : (Nat → Bool) → Prop) (s0 : Solver) (s : Solver) : Prop where
  af : AF s s0
  units : ∀ x ∈ s.clause.view, Implied Φ [x] ∧ s0.ValidLit x ∧ s0.IsFalse x
  listed : Listed s
  others : ∀ i b, (b = ABits.poisoned ∨ b = ABits.removable ∨ b = ABits.shrinkable) → s.abit i b = false
  upos : UPos s0 s.clause.view 0

theorem FInv.post {Φ : (Nat → Bool) → Prop} {s0 : Solver} {c : CRef} {m : Nat} {s : Solver} {t u : Nat}
    (h : FInv Φ s0 c m s t u) {t' : Nat} (hU : UPos s0 s.clause.view t') : FPost Φ s0 s :=
  ⟨h.af, h.units, h.listed, h.others, hU.mono (Nat.zero_le _)⟩

theorem failedInit_spec {Φ : (Nat → Bool) → Prop} {s0 : Solver} {c : CRef} (hb : DBase Φ s0 1)
    (hc : ConflictOK s0 s0 c) (notFailed : Lit) (hN : NF1 s0 notFailed) :
    ∀ (s : Solver) (i u : Nat), FInv Φ s0 c i s s0.trailL.length u → i ≤ s0.crefSize c →
      (∀ k, i ≤ k → k < s0.crefSize c → s.isAnalyzed (IDX (s0.crefLit c k)) = false) →
      (∀ k, s.crefLit c k = s0.crefLit c k) → UPos s0 s.clause.view s0.trailL.length →
      FPost Φ s0 (s.failedInit c notFailed (s0.crefSize c) i u).2.2 ∧
      ((s.failedInit c notFailed (s0.crefSize c) i u).1 = false →
        FInv Φ s0 c (s0.crefSize c) (s.failedInit c notFailed (s0.crefSize c) i u).2.2 s0.trailL.length
          (s.failedInit c notFailed (s0.crefSize c) i u).2.1 ∧
        (∀ k, (s.failedInit c notFailed (s0.crefSize c) i u).2.2.crefLit c k = s0.crefLit c k) ∧
        UPos s0 (s.failedInit c notFailed (s0.crefSize c) i u).2.2.clause.view s0.trailL.length) := by
  intro s i u
  fun_induction failedInit s c notFailed (s0.crefSize c) i u with
  | case1 s i u hi lit hnf =>
    intro h _ _ _ hU
    exact ⟨h.post hU, fun hf => absurd hf (by simp)⟩
  | case2 s i u hi lit hnf idx h0 ih =>
    intro h _ hna hcl hU
    have hc' : FInv Φ s0 c (i + 1) s s0.trailL.length u := by
      refine ⟨h.af, h.ana, h.anaAssigned, h.count, h.tle, fun k hk => ?_, h.units, h.listed, h.others, h.nfa⟩
      by_cases e : k = i
      · subst e; left
        have : (s.levelIdx (IDX (s.crefLit c k)) == 0) = true := h0
        rw [hcl] at this
        rw [← h.af.lvl]; exact (levelIdx_eq_zero s _).mp this
      · exact h.conf k (by omega)
    exact ih hc' (by omega) (fun k hk1 hk2 => hna k (by omega) hk2) hcl hU
  | case3 s i u hi lit hnf idx h0 ih =>
    intro h _ hna hcl hU
    have hlit : lit = s0.crefLit c i := hcl i
    have hf := ConflictOK.lit_false hc hi
    have hl1 : s0.lvl (s0.crefLit c i) = 1 := by
      have hne : s.levelIdx (IDX lit) ≠ 0 := by simpa using h0
      have hpos : 0 < s0.lvl (s0.crefLit c i) := by
        rw [← h.af.lvl, ← hlit]
        apply Nat.pos_of_ne_zero; intro e; exact hne (by have := (levelIdx_eq_zero s lit).mpr e; simpa using this)
      have := hb.inv.levelOK.trueLe (NOT (s0.crefLit c i)) (by
        have := (hb.inv.core.valCons (NOT (s0.crefLit c i))).1; rw [NOT_NOT] at this; exact this.mpr hf)
      rw [hb.inv.core.lvlVar, hb.level] at this; omega
    obtain ⟨p1, p2, p3, p4⟩ := h.push hb hf hl1 (hna i (Nat.le_refl _) hi)
      (by
        obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp (hb.true_on_trail hf (by omega))
        exact ⟨q, (List.getElem?_eq_some_iff.mp hq).1, hq⟩)
      (fun f hf l hl e => hnf (by rw [hlit, e, ← hN f hf l hl]; simp))
    have hidx : idx = IDX (s0.crefLit c i) := by show IDX (s.crefLit c i) = _; rw [hcl]
    rw [← hidx] at p1 p2 p3 p4
    have hc' : FInv Φ s0 c (i + 1) (s.pushAnalyzed idx) s0.trailL.length (u + 1) := by
      refine ⟨p1.af, p1.ana, p1.anaAssigned, p1.count, p1.tle, fun k hk => ?_, p1.units, p1.listed, p1.others,
        p1.nfa⟩
      by_cases e : k = i
      · subst e; rw [← hidx]; exact Or.inr p3
      · exact p1.conf k (by omega)
    have hdist := conflict_distinct hb hc
    have hsz : idx.toNat < s.asg.aBits.size := by
      rw [hidx, h.af.bitsSize]; have := hb.inv.rsizes.2.1; have := hb.valid_false hf; unfold ValidLit at this; omega
    refine ih hc' (by omega) (fun k hk1 hk2 => ?_) (fun k => by rw [← hcl k]; rfl) (by rw [p4]; exact hU)
    show (s.pushAnalyzed idx).abit _ ABits.analyzed = false
    rw [pushAnalyzed_abit s idx _ hsz _ (Or.inl rfl)]
    have hne : idx ≠ IDX (s0.crefLit c k) := by rw [hidx]; exact hdist i k hi hk2 (by omega)
    simp only [hne, false_and, ite_false]
    exact hna k (by omega) hk2
  | case4 s i u hi =>
    intro h hle _ hcl hU
    have : i = s0.crefSize c := by omega
    subst this
    exact ⟨h.post hU, fun _ => ⟨h, hcl, hU⟩⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem prevAnalyzed_spec (s : Solver) : ∀ t p, s.prevAnalyzed t = some p →
    p < t ∧ s.isAnalyzed (IDX (s.asg.trail.get! p)) = true ∧
    ∀ q, p < q → q < t → s.isAnalyzed (IDX (s.asg.trail.get! q)) = false := by
  intro t
  induction t with
  | zero => intro p h; simp [prevAnalyzed] at h
  | succ t ih =>
    intro p h
    unfold prevAnalyzed at h
    split at h
    · rename_i ha; simp at h; subst h
      exact ⟨by omega, ha, fun q h1 h2 => by omega⟩
    · rename_i hna
      obtain ⟨a1, a2, a3⟩ := ih p h
      refine ⟨by omega, a2, fun q h1 h2 => ?_⟩
      by_cases e : q = t
      · subst e; simpa using hna
      · exact a3 q h1 (by omega)

theorem prevAnalyzed_none (s : Solver) : ∀ t, s.prevAnalyzed t = none →
    ∀ q, q < t → s.isAnalyzed (IDX (s.asg.trail.get! q)) = false := by
  intro t
  induction t with
  | zero => intro _ q hq; omega
  | succ t ih =>
    intro h q hq
    unfold prevAnalyzed at h
    split at h
    · simp at h
    · rename_i hna
      by_cases e : q = t
      · subst e; simpa using hna
      · exact ih h q (by omega)

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem DBase.invalid_not_false' {Φ : (Nat → Bool) → Prop} {s0 : Solver} {L : Nat} (hb : DBase Φ s0 L) :
    ¬ s0.IsFalse INVALID_LIT := by
  intro h
  have := hb.valid_false h
  have hv := hb.inv.ws.varsBound
  unfold ValidLit at this; rw [IDX_toNat] at this
  simp [INVALID_LIT] at this; omega

theorem FInv.lvl_one {Φ : (Nat → Bool) → Prop} {s0 : Solver} {c : CRef} {m : Nat} (hb : DBase Φ s0 1)
    {s : Solver} {t u : Nat} (_h : FInv Φ s0 c m s t u) {x : Lit} (hx : s0.IsFalse x) (h0 : s0.lvl x ≠ 0) :
    s0.lvl x = 1 := by
  have := hb.inv.levelOK.trueLe (NOT x) (by
    have := (hb.inv.core.valCons (NOT x)).1; rw [NOT_NOT] at this; exact this.mpr hx)
  rw [hb.inv.core.lvlVar, hb.level] at this; omega

/-- The large-reason loop of the failed-literal walk. -/
theorem failedLarge_spec {Φ : (Nat → Bool) → Prop} {s0 : Solver} {c : CRef} {m : Nat} (hb : DBase Φ s0 1)
    {t : Nat} (lit unit notFailed : Lit) (hN : NF1 s0 notFailed) (ref : Ref) (n : Nat)
    (hr : ref ∈ s0.arena.chain 0 s0.arena.sizeWards) (hn : n ≤ (s0.arena.size ref).toNat)
    {p : Nat} (hp : s0.trailL[p]? = some lit) (hpt : p < t)
    (hante : ∀ k, k < n → s0.arena.lit ref k ≠ lit → s0.Ante lit (s0.arena.lit ref k)) {T : Nat} :
    ∀ (s : Solver) (j u : Nat), FInv Φ s0 c m s t u → UPos s0 s.clause.view T →
      (unit = INVALID_LIT ∨ s.isAnalyzed (IDX unit) = true) →
      (∀ k, k < j → s0.arena.lit ref k ≠ lit → s0.lvl (s0.arena.lit ref k) = 0 ∨
        s.isAnalyzed (IDX (s0.arena.lit ref k)) = true) →
      FPost Φ s0 (s.failedLarge lit unit notFailed ref j n u).2.2 ∧
      (∀ i, s.isAnalyzed i = true → (s.failedLarge lit unit notFailed ref j n u).2.2.isAnalyzed i = true) ∧
      (∀ i, (s.failedLarge lit unit notFailed ref j n u).2.2.isAnalyzed i = true → s.isAnalyzed i = true ∨
        ∃ k, k < n ∧ s0.arena.lit ref k ≠ lit ∧ IDX (s0.arena.lit ref k) = i) ∧
      (s.failedLarge lit unit notFailed ref j n u).2.2.clause = s.clause ∧
      ((s.failedLarge lit unit notFailed ref j n u).1 = false →
        FInv Φ s0 c m (s.failedLarge lit unit notFailed ref j n u).2.2 t (s.failedLarge lit unit notFailed ref j n u).2.1 ∧
        ∀ k, k < n → s0.arena.lit ref k ≠ lit → s0.lvl (s0.arena.lit ref k) = 0 ∨
          (s.failedLarge lit unit notFailed ref j n u).2.2.isAnalyzed (IDX (s0.arena.lit ref k)) = true) := by
  intro s j u
  fun_induction failedLarge s lit unit notFailed ref j n u with
  | case1 s j u hj other hskip ih =>
    intro h hU hu hdone
    have ho : other = s0.arena.lit ref j := h.af.lit_eq hr (by omega)
    obtain ⟨a1, a2, a2', a3, a4⟩ := ih h hU hu (fun k hk hne => by
      by_cases e : k = j
      · subst e
        rw [← ho] at hne ⊢
        simp only [Bool.or_eq_true, beq_iff_eq] at hskip
        rcases hskip with e1 | e2
        · exact absurd e1 hne
        · rcases hu with hu | hu
          · -- `unit = INVALID_LIT` is not a literal of a live clause
            exfalso
            have hf := (hante k (by omega) (by rw [← ho]; exact hne)).1
            rw [← ho, e2, hu] at hf; exact hb.invalid_not_false' hf
          · right; rw [e2]; exact hu
      · exact hdone k (by omega) hne)
    exact ⟨a1, a2, a2', a3, a4⟩
  | case2 s j u hj other hskip hnf =>
    intro h hU _ _
    exact ⟨h.post hU, fun _ h => h, fun _ h => Or.inl h, rfl, fun hf => absurd hf (by simp)⟩
  | case3 s j u hj other hskip hnf oidx hc ih =>
    intro h hU hu hdone
    have ho : other = s0.arena.lit ref j := h.af.lit_eq hr (by omega)
    obtain ⟨a1, a2, a2', a3, a4⟩ := ih h hU hu (fun k hk hne => by
      by_cases e : k = j
      · subst e
        rw [← ho] at hne ⊢
        simp only [Bool.or_eq_true, beq_iff_eq] at hc
        rcases hc with e1 | e2
        · left; rw [← h.af.lvl]; exact (levelIdx_eq_zero s _).mp (by simpa using e1)
        · right; exact e2
      · exact hdone k (by omega) hne)
    exact ⟨a1, a2, a2', a3, a4⟩
  | case4 s j u hj other hskip hnf oidx hc ih =>
    intro h hU hu hdone
    have ho : other = s0.arena.lit ref j := h.af.lit_eq hr (by omega)
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hskip
    have hne : s0.arena.lit ref j ≠ lit := by rw [← ho]; exact hskip.1
    have hA := hante j hj hne
    simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at hc
    have hl0 : s0.lvl (s0.arena.lit ref j) ≠ 0 := by
      intro e; apply hc.1
      have := (levelIdx_eq_zero s (s0.arena.lit ref j)).mpr (by rw [h.af.lvl]; exact e)
      show s.levelIdx (IDX other) = 0
      rw [ho]; simpa using this
    have hl1 := h.lvl_one hb hA.1 hl0
    obtain ⟨q, hq, hqx⟩ := hb.ante_before hp hA (by omega)
    obtain ⟨p1, p2, p3, p4⟩ := h.push hb hA.1 hl1 (by rw [← ho]; exact hc.2) ⟨q, by omega, hqx⟩
      (fun f hf l hl e => hnf (by rw [ho, e, ← hN f hf l hl]; simp))
    rw [← ho] at p1 p2 p3 p4
    obtain ⟨a1, a2, a2', a3, a4⟩ := ih p1 (by rw [p4]; exact hU) (hu.imp_right (p2 _)) (fun k hk hne' => by
      by_cases e : k = j
      · subst e; right; rw [← ho]; exact p3
      · exact (hdone k (by omega) hne').imp_right (p2 _))
    have hsz : oidx.toNat < s.asg.aBits.size := by
      show (IDX other).toNat < _
      rw [ho, h.af.bitsSize]; have := hb.inv.rsizes.2.1; have := hb.valid_false hA.1; unfold ValidLit at this; omega
    refine ⟨a1, fun i hi => a2 i (p2 i hi), fun i hi => ?_, by rw [a3, p4], a4⟩
    rcases a2' i hi with h' | h'
    · have : (s.pushAnalyzed oidx).abit i ABits.analyzed = true := h'
      rw [pushAnalyzed_abit s oidx i hsz _ (Or.inl rfl)] at this
      by_cases e : oidx = i
      · right; exact ⟨j, hj, hne, by rw [← e]; show IDX (s0.arena.lit ref j) = IDX other; rw [ho]⟩
      · simp [e] at this; exact Or.inl this
    · exact Or.inr h'
  | case5 s j u hj =>
    intro h hU _ hdone
    exact ⟨h.post hU, fun _ h => h, fun _ h => Or.inl h, rfl, fun _ => ⟨h, fun k hk hne => hdone k (by omega) hne⟩⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- The walk invariant survives the optional unit push. -/
theorem walk_unit_step {Φ : (Nat → Bool) → Prop} {s0 : Solver} {c : CRef} (hb : DBase Φ s0 1)
    (hc : ConflictOK s0 s0 c) {s : Solver} {t u : Nat} (h : FInv Φ s0 c (s0.crefSize c) s t u) {unit lit : Lit}
    (hun : unit = INVALID_LIT ∨ s.isAnalyzed (IDX unit) = true) {p : Nat} (hpt : p < t)
    (hp : s0.trailL[p]? = some lit) (hla : s.isAnalyzed (IDX lit) = true)
    (hgap : ∀ q, p < q → q < t → ∀ l, s0.trailL[q]? = some l → s.isAnalyzed (IDX l) = false) :
    FInv Φ s0 c (s0.crefSize c) (if u == 1 then ({ s with clause := s.clause.push (NOT lit) } : Solver) else s) t u ∧
    ((if u == 1 then NOT lit else unit) = INVALID_LIT ∨
      (if u == 1 then ({ s with clause := s.clause.push (NOT lit) } : Solver) else s).isAnalyzed
        (IDX (if u == 1 then NOT lit else unit)) = true) ∧
    (∀ i b, (if u == 1 then ({ s with clause := s.clause.push (NOT lit) } : Solver) else s).abit i b = s.abit i b) ∧
    (if u == 1 then ({ s with clause := s.clause.push (NOT lit) } : Solver) else s).asg = s.asg ∧
    (if u == 1 then ({ s with clause := s.clause.push (NOT lit) } : Solver) else s).arena = s.arena := by
  by_cases hu1 : u = 1
  · have hb1 : (u == 1) = true := by simp [hu1]
    repeat rw [ite_eq_left hb1]
    have hlt : s0.IsTrue lit := hb.inv.core.trailTrue _ (List.mem_of_getElem? hp)
    have hana : anaP s0 s 1 lit = true := by
      unfold anaP; rw [hla]
      obtain ⟨y, hy, hf, hl⟩ := h.anaAssigned _ hla
      have hnty := hb.true_on_trail hf hl
      have : NOT y = lit := hb.idx_unique hnty (List.mem_of_getElem? hp) (by rw [IDX_NOT, hy])
      have hl' := h.lvl_one hb hf (by omega)
      rw [← this, hb.inv.core.lvlVar, hl']; simp
    have hsplit := pendCount_split hpt h.tle hp hana (fun q h1 h2 l hl => by
      unfold anaP; rw [hgap q h1 h2 l hl]; simp)
    have hzero : pendCount s0 s 1 p = 0 := by rw [h.count] at hu1; omega
    have himp := failed_unit hb hc (hu1 ▸ h) hpt hp hzero (fun q h1 h2 l hl => by
      unfold anaP; rw [hgap q h1 h2 l hl]; simp)
    have hvl : s0.ValidLit (NOT lit) := by
      have := hb.inv.rsizes.valid hlt; unfold ValidLit at *; rw [IDX_NOT]; exact this
    generalize hs1 : ({ s with clause := s.clause.push (NOT lit) } : Solver) = s1
    have hcl1 : s1.clause = s.clause.push (NOT lit) := by rw [← hs1]
    have hab1 : ∀ i b, s1.abit i b = s.abit i b := by intro i b; rw [← hs1]; rfl
    have hana1 : ∀ i, s1.isAnalyzed i = s.isAnalyzed i := fun i => hab1 i _
    refine ⟨⟨by rw [← hs1]; exact AF.trans_left h.af af_rfl, fun y hy hyl hya => ?_, fun i hi => h.anaAssigned i (by rw [← hana1]; exact hi),
      by rw [h.count]; unfold pendCount anaP; congr 1; funext l; rw [hana1], h.tle,
      fun k hk => by rw [hana1]; exact h.conf k hk, fun x hx => ?_, by rw [← hs1]; exact h.listed,
      fun i b hb' => by rw [hab1]; exact h.others i b hb', fun f hf l hl => by rw [hana1]; exact h.nfa f hf l hl⟩,
      Or.inr (by rw [hana1, IDX_NOT]; exact hla), hab1,
      by rw [← hs1], by rw [← hs1]⟩
    · rw [hana1] at hya
      rcases h.ana y hy hyl hya with h' | ⟨A, hA, hA'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨A, hA, fun x hx => (hA' x hx).imp_right (fun e => by rw [hana1]; exact e)⟩
    · rw [hcl1, U32Vec.view_push] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h.units x hx
      · simp at hx; subst hx
        exact ⟨himp, hvl, (hb.inv.core.valCons lit).1.mp hlt⟩
  · have hb1 : ¬ (u == 1) = true := by simpa using hu1
    repeat rw [ite_eq_right hb1]
    exact ⟨h, hun, fun _ _ => rfl, rfl, rfl⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- The outcome of one resolution step. -/
def StepOK (Φ : (Nat → Bool) → Prop) (s0 : Solver) (c : CRef) (p : Nat) : Solver ⊕ (Solver × Nat × Lit) → Prop
  | .inl s => FPost Φ s0 s
  | .inr (s, u, unit) => FInv Φ s0 c (s0.crefSize c) s p u ∧ (unit = INVALID_LIT ∨ s.isAnalyzed (IDX unit) = true) ∧
    UPos s0 s.clause.view p ∧ 0 < u

theorem failedResolve_spec {Φ : (Nat → Bool) → Prop} {s0 : Solver} {c : CRef} (hb : DBase Φ s0 1)
    (notFailed : Lit) (hN : NF1 s0 notFailed) {s : Solver} {t u : Nat} (h : FInv Φ s0 c (s0.crefSize c) s t u) {unit lit : Lit}
    (hun : unit = INVALID_LIT ∨ s.isAnalyzed (IDX unit) = true) {p : Nat} (hpt : p < t)
    (hp : s0.trailL[p]? = some lit) (hla : s.isAnalyzed (IDX lit) = true)
    (hgap : ∀ q, p < q → q < t → ∀ l, s0.trailL[q]? = some l → s.isAnalyzed (IDX l) = false)
    (hU : UPos s0 s.clause.view p) :
    StepOK Φ s0 c p (s.failedResolve notFailed lit u unit) := by
  have hlt : s0.IsTrue lit := hb.inv.core.trailTrue _ (List.mem_of_getElem? hp)
  have hll : s0.lvl lit = 1 := by
    obtain ⟨y, hy, hf, hl⟩ := h.anaAssigned _ hla
    have hnty := hb.true_on_trail hf hl
    have : NOT y = lit := hb.idx_unique hnty (List.mem_of_getElem? hp) (by rw [IDX_NOT, hy])
    rw [← this, hb.inv.core.lvlVar]; exact h.lvl_one hb hf (by omega)
  have hreas := hb.inv.reasons lit hlt (by omega)
  have eR : s.reasonIdx (IDX lit) = s0.reasonOf lit := by show s.reasonOf lit = _; rw [h.af.reasonOf]
  have eB : s.isBinaryReason (IDX lit) = s0.binOf lit := by show s.binOf lit = _; rw [h.af.binOf]
  -- the gap survives pushing literals whose negation is before `p`
  have gapPush : ∀ (s' : Solver), (∀ i, s'.isAnalyzed i = true → s.isAnalyzed i = true ∨
      ∃ x, s0.IsFalse x ∧ (∃ q < p, s0.trailL[q]? = some (NOT x)) ∧ IDX x = i) →
      ∀ q, p < q → q < t → ∀ l, s0.trailL[q]? = some l → s'.isAnalyzed (IDX l) = false := by
    intro s' hs' q h1 h2 l hl
    cases hx : s'.isAnalyzed (IDX l)
    · rfl
    · exfalso
      rcases hs' _ hx with h' | ⟨x, hxf, ⟨q', hq', hq'x⟩, hxi⟩
      · rw [hgap q h1 h2 l hl] at h'; simp at h'
      · have : l = NOT x := hb.idx_unique (List.mem_of_getElem? hl) (List.mem_of_getElem? hq'x) (by rw [IDX_NOT, hxi])
        subst this
        have := nodup_pos_unique hb.trail_nodup hl hq'x
        omega
  unfold failedResolve
  dsimp only
  have hnd : s0.reasonOf lit ≠ DECISION_REASON := reason_ne_decision hb hp hll (fun f hf e => by
    have := h.nfa f hf lit (by rw [e]; exact hp); rw [hla] at this; exact absurd this (by simp))
  split
  · -- binary reason
    rename_i hbin
    rw [eB] at hbin
    rcases hreas with ⟨_, e⟩ | ⟨b1, b3, b5⟩ | ⟨b1, _⟩
    · exact absurd e hnd
    · rw [eR]
      split
      · exact h.post hU
      rename_i hnfo
      have hl0' : s0.lvl (s0.reasonOf lit) ≠ 0 := by omega
      have hl1 := h.lvl_one hb b3.1 hl0'
      obtain ⟨q, hq, hqx⟩ := hb.ante_before hp b3 (by omega)
      have hres : ∀ (s' : Solver), s'.isAnalyzed (IDX (s0.reasonOf lit)) = true → Resolved s0 s' lit :=
        fun s' ha => ⟨[s0.reasonOf lit], ⟨hlt, by omega, Or.inl ⟨b1, rfl⟩⟩, fun x hx => by
          simp at hx; subst hx; exact Or.inr ha⟩
      split
      · rename_i hna
        have hna' : s.isAnalyzed (IDX (s0.reasonOf lit)) = false := by simpa using hna
        obtain ⟨p1, p2, p3, p4⟩ := h.push hb b3.1 hl1 hna' ⟨q, by omega, hqx⟩
          (fun f hf l hl e => hnfo (by rw [e, ← hN f hf l hl]; simp))
        have hga := gapPush (s.pushAnalyzed (IDX (s0.reasonOf lit))) (fun i hi => by
          have hsz : (IDX (s0.reasonOf lit)).toNat < s.asg.aBits.size := by
            rw [h.af.bitsSize]; have := hb.inv.rsizes.2.1; have := hb.valid_false b3.1; unfold ValidLit at this; omega
          have : (s.pushAnalyzed (IDX (s0.reasonOf lit))).abit i ABits.analyzed = true := hi
          rw [pushAnalyzed_abit s _ i hsz _ (Or.inl rfl)] at this
          by_cases e : IDX (s0.reasonOf lit) = i
          · exact Or.inr ⟨_, b3.1, ⟨q, hq, hqx⟩, e⟩
          · simp [e] at this; exact Or.inl this)
        have hm := p1.move hb hpt hp (p2 _ hla) (hres _ p3) hga
        exact ⟨hm, hun.imp_right (p2 _), by rw [p4]; exact hU, hm.pos hb hl1 p3 hq hqx⟩
      · rename_i hna
        have ha : s.isAnalyzed (IDX (s0.reasonOf lit)) = true := by simpa using hna
        have hm := h.move hb hpt hp hla (hres _ ha) hgap
        exact ⟨hm, hun, hU, hm.pos hb hl1 ha hq hqx⟩
    · rw [b1] at hbin; exact absurd hbin (by simp)
  · -- large reason
    rename_i hbin
    rw [eB] at hbin
    rcases hreas with ⟨_, e⟩ | ⟨b1, _⟩ | ⟨b1, b2, bd, b4, b5⟩
    · exact absurd e hnd
    · rw [b1] at hbin; exact absurd hbin (by simp)
    rw [eR]
    have hr : s0.reasonOf lit ∈ s0.arena.chain 0 s0.arena.sizeWards := b2
    have hsz : (s.arena.size (s0.reasonOf lit)).toNat = (s0.arena.size (s0.reasonOf lit)).toNat := by
      rw [h.af.arena.size _ hr]
    rw [hsz]
    have hante : ∀ k, k < (s0.arena.size (s0.reasonOf lit)).toNat → s0.arena.lit (s0.reasonOf lit) k ≠ lit →
        s0.Ante lit (s0.arena.lit (s0.reasonOf lit) k) :=
      fun k hk hne => b4 _ (lit_mem_litsL _ _ _ hk) hne
    obtain ⟨a1, a2, a2', a3, a4⟩ := failedLarge_spec hb lit unit notFailed hN (s0.reasonOf lit)
      (s0.arena.size (s0.reasonOf lit)).toNat hr (Nat.le_refl _) hp hpt hante s 0 u h hU hun
      (fun k hk => absurd hk (by omega))
    generalize s.failedLarge lit unit notFailed (s0.reasonOf lit) 0 (s0.arena.size (s0.reasonOf lit)).toNat u = R
      at a1 a2 a2' a3 a4 ⊢
    obtain ⟨stop, u', s'⟩ := R
    dsimp only at a1 a2 a2' a3 a4 ⊢
    split
    · exact a1
    rename_i hstop
    have hstop' : stop = false := by simpa using hstop
    obtain ⟨k1, k2⟩ := a4 hstop'
    have hga := gapPush s' (fun i hi => by
      rcases a2' i hi with h' | ⟨k, hk, hne, hki⟩
      · exact Or.inl h'
      · have hA := hante k hk hne
        have hl0 : 0 < s0.lvl (s0.arena.lit (s0.reasonOf lit) k) := by
          obtain ⟨y', hy', hf', hl'⟩ := k1.anaAssigned _ hi
          have := hb.false_same_var hA.1 hf' (hy'.trans hki.symm); subst this; exact hl'
        obtain ⟨q, hq, hqx⟩ := hb.ante_before hp hA hl0
        exact Or.inr ⟨_, hA.1, ⟨q, hq, hqx⟩, hki⟩)
    have hres : Resolved s0 s' lit := by
      refine ⟨(s0.clauseL (s0.reasonOf lit)).filter (fun x => x != lit),
        ⟨hlt, by omega, Or.inr ⟨b1, hnd, b2, bd, fun x => by simp [List.mem_filter]⟩⟩, fun x hx => ?_⟩
      obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
      obtain ⟨k, hk, rfl⟩ := mem_litsL_iff.mp hx1
      exact k2 k hk (by simpa using hx2)
    have hm := k1.move hb hpt hp (a2 _ hla) hres hga
    -- the reason has another literal on level one (`Tight`), which is analyzed now
    obtain ⟨x, hx, hxne, hxl⟩ := b5
    obtain ⟨k, hk, rfl⟩ := mem_litsL_iff.mp hx
    have hA := hante k hk hxne
    have hxl1 : s0.lvl (s0.arena.lit (s0.reasonOf lit) k) = 1 := by rw [hxl, hll]
    have hxa : s'.isAnalyzed (IDX (s0.arena.lit (s0.reasonOf lit) k)) = true := by
      rcases k2 k hk hxne with e | e
      · omega
      · exact e
    obtain ⟨q, hq, hqx⟩ := hb.ante_before hp hA (by omega)
    exact ⟨hm, hun.imp_right (a2 _), by rw [a3]; exact hU, hm.pos hb hxl1 hxa hq hqx⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem failedStep_spec {Φ : (Nat → Bool) → Prop} {s0 : Solver} {c : CRef} (hb : DBase Φ s0 1)
    (hc : ConflictOK s0 s0 c) (notFailed : Lit) (hN : NF1 s0 notFailed) {s : Solver} {t u : Nat} (h : FInv Φ s0 c (s0.crefSize c) s t u)
    {unit : Lit} (hun : unit = INVALID_LIT ∨ s.isAnalyzed (IDX unit) = true) {p : Nat}
    (hpa : s.prevAnalyzed t = some p) (hU : UPos s0 s.clause.view t) :
    StepOK Φ s0 c p (s.failedStep notFailed p u unit) := by
  obtain ⟨hpt, hla, hgap⟩ := prevAnalyzed_spec s t p hpa
  have hplen : p < s0.trailL.length := by have := h.tle; omega
  have htr : s.asg.trail = s0.asg.trail := h.af.trail
  have hp : s0.trailL[p]? = some (s.asg.trail.get! p) := by
    unfold trailL at hplen ⊢
    rw [List.getElem?_eq_getElem hplen, U32Vec.get!_eq_view, htr, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hplen, Option.getD_some]
  have hgap' : ∀ q, p < q → q < t → ∀ l, s0.trailL[q]? = some l → s.isAnalyzed (IDX l) = false := by
    intro q h1 h2 l hl
    have hq : q < s0.trailL.length := (List.getElem?_eq_some_iff.mp hl).1
    have : s.asg.trail.get! q = l := by
      unfold trailL at hq hl
      rw [U32Vec.get!_eq_view, htr, List.getD_eq_getElem?_getD, hl]; rfl
    rw [← this]; exact hgap q h1 h2
  obtain ⟨w1, w2, w3, _, _⟩ := walk_unit_step hb hc h hun hpt hp hla hgap'
  unfold failedStep
  dsimp only
  by_cases hu1 : (u == 1) = true
  · rw [ite_eq_left hu1] at w1 w3 ⊢
    rw [ite_eq_left hu1, ite_eq_left hu1] at w2
    -- the new unit is the negation of the analyzed trail literal at `p`
    have hl0 : 0 < s0.lvl (s.asg.trail.get! p) := by
      obtain ⟨y, hy, hf, hl⟩ := h.anaAssigned _ hla
      have hnty := hb.true_on_trail hf hl
      have : NOT y = s.asg.trail.get! p := hb.idx_unique hnty (List.mem_of_getElem? hp) (by rw [IDX_NOT, hy])
      rw [← this, hb.inv.core.lvlVar]; exact hl
    have hnf : ∀ f, s0.framesL[0]? = some f → ∀ l, s0.trailL[f]? = some l → IDX (s.asg.trail.get! p) ≠ IDX l := by
      intro f hf l hl e
      have := h.nfa f hf l hl; rw [← e, hla] at this; exact absurd this (by simp)
    have hU' : UPos s0 ({ s with clause := s.clause.push (NOT (s.asg.trail.get! p)) } : Solver).clause.view p := by
      show UPos s0 (s.clause.push _).view p
      rw [U32Vec.view_push]; exact hU.push hb hpt hp hl0 hnf
    exact failedResolve_spec hb notFailed hN w1 w2 hpt hp (by unfold Solver.isAnalyzed; rw [w3]; exact hla)
      (fun q h1 h2 l hl => by unfold Solver.isAnalyzed; rw [w3]; exact hgap' q h1 h2 l hl) hU'
  · rw [ite_eq_right hu1] at w1 w3 ⊢
    rw [ite_eq_right hu1, ite_eq_right hu1] at w2
    exact failedResolve_spec hb notFailed hN w1 w2 hpt hp hla hgap' (hU.mono (Nat.le_of_lt hpt))

theorem failedWalk_spec {Φ : (Nat → Bool) → Prop} {s0 : Solver} {c : CRef} (hb : DBase Φ s0 1)
    (hc : ConflictOK s0 s0 c) (notFailed : Lit) (hN : NF1 s0 notFailed) :
    ∀ (t : Nat) (s : Solver) (u : Nat) (unit : Lit), FInv Φ s0 c (s0.crefSize c) s t u →
      (unit = INVALID_LIT ∨ s.isAnalyzed (IDX unit) = true) → UPos s0 s.clause.view t → 0 < u →
      FPost Φ s0 (s.failedWalk notFailed t u unit) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
  intro s u unit h hun hU hu
  rw [failedWalk]
  split
  · -- a pending literal remains before `t`
    rename_i hpa
    exfalso
    rw [h.count] at hu; unfold pendCount at hu
    obtain ⟨l, hl, hla⟩ := List.countP_pos_iff.mp hu
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hl
    rw [List.getElem?_take] at hq
    by_cases hqt : q < t
    · rw [ite_eq_left hqt] at hq
      have hql : q < s0.trailL.length := (List.getElem?_eq_some_iff.mp hq).1
      have : s.asg.trail.get! q = l := by
        unfold trailL at hql hq
        rw [U32Vec.get!_eq_view, h.af.trail, List.getD_eq_getElem?_getD, hq]; rfl
      have := prevAnalyzed_none s t hpa q hqt
      unfold anaP at hla
      rw [← ‹s.asg.trail.get! q = l›, this] at hla; simp at hla
    · rw [ite_eq_right hqt] at hq; simp at hq
  · rename_i p hpa
    have hst := failedStep_spec hb hc notFailed hN h hun hpa hU
    generalize s.failedStep notFailed p u unit = R at hst ⊢
    cases R with
    | inl s' => exact hst
    | inr x =>
      obtain ⟨s', u', unit'⟩ := x
      obtain ⟨k1, k2, k3, k4⟩ := hst
      exact ih p (prevAnalyzed_lt s t p hpa) s' u' unit' k1 k2 k3 k4

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- The facts after the root-level units have been assigned. -/
structure UOut (Φ : (Nat → Bool) → Prop) (s t : Solver) : Prop where
  inv : SInv Φ t
  invS : ∀ c, t.InDB c → t.InvS c
  bits : ∀ i b, AnaBit b → t.abit i b = true → s.abit i b = true
  ana : anaSide t = anaSide s
  level : t.level = s.level
  mono : IrrMono s t

/-- The units `s.clause[i..n)` are not never-activated. -/
def UnitsNV (s : Solver) (i n : Nat) : Prop :=
  ∀ j, i ≤ j → j < n → nvF s.flags s.asg (IDX (s.clause.get! j)).toNat = false

theorem learnUnits_spec {Φ : (Nat → Bool) → Prop} (n : Nat) :
    ∀ (s : Solver) (i : Nat), SInv Φ s → (∀ c, s.InDB c → s.InvS c) → s.level = 0 →
      (∀ j, i ≤ j → j < n → Implied Φ [s.clause.get! j] ∧ s.ValidLit (s.clause.get! j) ∧
        ¬ s.IsTrue (s.clause.get! j) ∧ ¬ s.IsFalse (s.clause.get! j)) →
      (∀ j k, i ≤ j → j < k → k < n → IDX (s.clause.get! j) ≠ IDX (s.clause.get! k)) →
      UOut Φ s (s.learnUnits i n) ∧ (∀ j, i ≤ j → j < n → (s.learnUnits i n).RootTrue (s.clause.get! j)) ∧
      (UnitsNV s i n → ActInv s → ActInv (s.learnUnits i n) ∧
        NSame s.flags s.asg (s.learnUnits i n).flags (s.learnUnits i n).asg s.vars.toNat) := by
  intro s i
  fun_induction learnUnits s i n with
  | case1 s i hi ih =>
    intro hs hinv hl0 hu hd
    obtain ⟨hi1, hi2, hi3, hi4⟩ := hu i (Nat.le_refl _) hi
    have hdi : ∀ j, i < j → j < n → IDX (s.clause.get! i) ≠ IDX (s.clause.get! j) :=
      fun j h1 h2 => hd i j (Nat.le_refl _) h1 h2
    have hN' : UnitsNV s i n → nvF s.flags s.asg (IDX (s.clause.get! i)).toNat = false :=
      fun hN => hN i (Nat.le_refl _) hi
    generalize hlit : s.clause.get! i = lit at hi1 hi2 hi3 hi4 hdi hN' ih ⊢
    have hun : ¬ s.IsTrue lit ∧ ¬ s.IsFalse lit := ⟨hi3, hi4⟩
    obtain ⟨a1, a2, a3, a4⟩ := assign_sinv hs (probing := s.probing) (k := 0) (bb := false) (rr := UNIT_REASON)
      (hnd := fun h0 => absurd rfl h0)
      hi2 hun (by simp) (fun h0 => absurd rfl h0) (fun _ => hi1)
    have hana : anaSide (s.learnedUnit lit) = anaSide s := assign_anaSide _ _ _ _ _ _
    have hcl : (s.learnedUnit lit).clause = s.clause := by
      have := hana; simp only [anaSide, Prod.mk.injEq] at this; exact this.1
    have hlev : (s.learnedUnit lit).level = s.level := by
      show (s.assign s.probing 0 false lit UNIT_REASON).level = _
      rw [assign_eq]; split
      · exact (markFixedLiteral_same s lit).level
      · rfl
    have hvars : (s.learnedUnit lit).vars = s.vars := by
      show (s.assign s.probing 0 false lit UNIT_REASON).vars = _
      rw [assign_eq]; split
      · exact (markFixedLiteral_same s lit).vars
      · rfl
    have hinv' : ∀ c, (s.learnedUnit lit).InDB c → (s.learnedUnit lit).InvS c := by
      intro c hc
      have hc' : s.InDB c := by
        have e := inDB_congr (t := s.learnedUnit lit) (s := s) (by
          show (s.assign s.probing 0 false lit UNIT_REASON).watches = _
          rw [assign_eq]; split
          · exact (markFixedLiteral_same s lit).watches
          · rfl) (by
          show (s.assign s.probing 0 false lit UNIT_REASON).arena = _
          rw [assign_eq]; split
          · exact (markFixedLiteral_same s lit).arena
          · rfl) c
        exact e.mp hc
      unfold InvS
      have := a4; show (s.assign s.probing 0 false lit UNIT_REASON).InvSAt (s.assign s.probing 0 false lit UNIT_REASON).propagate c
      rw [a4]; exact a2 _ c hs.levelOK.propLe (hinv c hc')
    -- the other units stay unassigned (their variables differ)
    have hT : ∀ l, IDX l ≠ IDX lit → ¬ s.IsTrue l → ¬ (s.learnedUnit lit).IsTrue l := by
      intro l hne hl ht
      have ht' : (s.withAssign s.probing 0 false lit UNIT_REASON).IsTrue l := by
        have h' : (s.assign s.probing 0 false lit UNIT_REASON).IsTrue l := ht
        unfold IsTrue at h' ⊢; rw [← a3.asg]; exact h'
      rcases (assign_isTrue hs.core.sizes hi2 l).mp ht' with e | ⟨_, e⟩
      · exact hne (by rw [e])
      · exact hl e
    have hF : ∀ l, IDX l ≠ IDX lit → ¬ s.IsFalse l → ¬ (s.learnedUnit lit).IsFalse l := by
      intro l hne hl ht
      have ht' : (s.withAssign s.probing 0 false lit UNIT_REASON).IsFalse l := by
        have h' : (s.assign s.probing 0 false lit UNIT_REASON).IsFalse l := ht
        unfold IsFalse at h' ⊢; rw [← a3.asg]; exact h'
      rcases (assign_isFalse hs.core.sizes hi2 l).mp ht' with e | ⟨_, e⟩
      · exact hne (by rw [e, IDX_NOT])
      · exact hl e
    -- the unit is true on the root level
    have hRT : (s.learnedUnit lit).RootTrue lit := by
      refine ⟨?_, ?_⟩
      · have ht' : (s.withAssign s.probing 0 false lit UNIT_REASON).IsTrue lit :=
          (assign_isTrue hs.core.sizes hi2 lit).mpr (Or.inl rfl)
        show (s.assign s.probing 0 false lit UNIT_REASON).IsTrue lit
        unfold IsTrue at ht' ⊢; rw [a3.asg]; exact ht'
      · have hl' := assign_lvl (s := s) (probing := s.probing) (level := 0) (binary := false)
          (reason := UNIT_REASON) hs.core.sizes hi2 lit
        rw [ite_eq_left rfl] at hl'
        show (s.assign s.probing 0 false lit UNIT_REASON).lvl lit = 0
        unfold lvl at hl' ⊢; rw [a3.asg]; exact hl'
    obtain ⟨h', hRT', hact'⟩ := ih a1 hinv' (by rw [hlev, hl0]) (fun j hj1 hj2 => by
      rw [hcl]; obtain ⟨u1, u2, u3, u4⟩ := hu j (by omega) hj2
      have hne := (hdi j (by omega) hj2).symm
      exact ⟨u1, by unfold ValidLit at *; rw [hvars]; exact u2, hT _ hne u3, hF _ hne u4⟩)
      (fun j k hj hjk hk => by rw [hcl]; exact hd j k (by omega) hjk hk)
    refine ⟨⟨h'.inv, h'.invS, fun j b hb hj => assign_abit_le _ _ _ _ _ _ j b hb (h'.bits j b hb hj),
      by rw [h'.ana, hana], by rw [h'.level, hlev],
      (show IrrMono s (s.learnedUnit lit) from assign_irrMono hs.core hi2 hun).trans h'.mono⟩, fun j hj1 hj2 => ?_, ?_⟩
    · by_cases e : j = i
      · subst e; rw [hlit]; exact h'.mono.roots _ hRT
      · have := hRT' j (by omega) hj2; rw [hcl] at this; exact this
    intro hN ha
    have hN0 := hN' hN
    have hNS := (actF_solverAssign ha.core hs.core hi2 hun hN0 s.probing 0 false UNIT_REASON).2
    have hNV : UnitsNV (s.learnedUnit lit) (i + 1) n := by
      intro j hj1 hj2
      rw [hcl]
      have hvj := (hu j (by omega) hj2).2.1
      show nvF (s.assign s.probing 0 false lit UNIT_REASON).flags (s.assign s.probing 0 false lit UNIT_REASON).asg _ = false
      rw [hNS _ hvj]; exact hN j (by omega) hj2
    obtain ⟨r1, r2⟩ := hact' hNV (ha.assign hs.core hi2 hun hN0 _ _ _ _)
    refine ⟨r1, NSame.trans (f' := (s.learnedUnit lit).flags) (a' := (s.learnedUnit lit).asg) hNS ?_⟩
    rw [hvars] at r2; exact r2
  | case2 s i hi =>
    intro hs hinv _ _ _
    exact ⟨⟨hs, hinv, fun _ _ _ h => h, rfl, rfl, IrrMono.refl _⟩, fun j h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) hi,
      fun _ h => ⟨h, NSame.refl _ _ _⟩⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- Preconditions of the failed-literal analysis. -/
structure FPre (Φ : (Nat → Bool) → Prop) (s : Solver) (c : CRef) : Prop where
  inv : SInv Φ s
  level : s.level.toNat = 1
  conflict : ConflictOK s s c
  invP : ∀ d, s.InDB d → s.InvSAt (s.framesL[0]!) d
  clean : ∀ i b, AnaBit b → s.abit i b = false
  clauseEmpty : s.clause.size = 0
  listed : Listed s
  /-- the conflict has a literal on level one (`onLevel > 1` before the call) -/
  hasL : ∃ k, k < s.crefSize c ∧ s.lvl (s.crefLit c k) = 1

/-- The result of the failed-literal analysis (unless flagged). -/
structure FOut (Φ : (Nat → Bool) → Prop) (s t : Solver) : Prop where
  inv : SInv Φ t
  invS : ∀ c, t.InDB c → t.InvS c
  listed : Listed t
  others : ∀ i b, (b = ABits.poisoned ∨ b = ABits.removable ∨ b = ABits.shrinkable) → t.abit i b = false
  clauseEmpty : t.clause.size = 0
  incons : Flg t = Flg s
  mono : IrrMono s t
  marks : t.marks = s.marks
  ll : t.lastLearned = s.lastLearned
  refs : t.refsL = s.refsL
  act : ActInv s → ActInv t
  x : XInv s → XInv t
  stable : t.stable = s.stable
  /-- no variable is activated -/
  nsame : ActInv s → NSame s.flags s.asg t.flags t.asg s.vars.toNat
  /-- the negated decision of level one is learned -/
  learned : t.RootTrue (NOT (s.frameDecisionAt 1))

theorem learnUnits_stable (n : Nat) : ∀ (s : Solver) (i : Nat), (s.learnUnits i n).stable = s.stable := by
  intro s i
  fun_induction learnUnits s i n
  all_goals first
    | rfl
    | (rename_i ih; rw [ih]; exact assign_stable _ _ _ _ _ _)

theorem learnUnits_wl (n : Nat) : ∀ (s : Solver) (i : Nat),
    (s.learnUnits i n).watches = s.watches ∧ LKey (s.learnUnits i n) = LKey s := by
  intro s i
  fun_induction learnUnits s i n with
  | case1 s i hi ih =>
    obtain ⟨a, b⟩ := ih
    exact ⟨a.trans (assign_watches _ _ _ _ _ _), b.trans (assign_lkey _ _ _ _ _ _)⟩
  | case2 => exact ⟨rfl, rfl⟩

theorem learnUnits_aux (n : Nat) : ∀ (s : Solver) (i : Nat),
    (s.learnUnits i n).marks = s.marks ∧ (s.learnUnits i n).lastLearned = s.lastLearned ∧
    (s.learnUnits i n).arena = s.arena := by
  intro s i
  fun_induction learnUnits s i n with
  | case1 s i hi ih =>
    obtain ⟨a, b, c⟩ := ih
    exact ⟨a.trans (assign_marks _ _ _ _ _ _), b.trans (assign_lastLearned _ _ _ _ _ _),
      c.trans (assign_arena _ _ _ _ _ _)⟩
  | case2 => exact ⟨rfl, rfl, rfl⟩

theorem failedCollect_spec {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (h : FPre Φ s c) (notFailed : Lit)
    (hN : NF1 s notFailed) :
    FPost Φ s (s.failedCollect c notFailed) := by
  have hb : DBase Φ s 1 := ⟨h.inv.toA, h.level, by omega⟩
  have hcv : s.clause.view = [] := List.eq_nil_of_length_eq_zero (by simp [h.clauseEmpty])
  have hF0 : FInv Φ s c 0 s s.trailL.length 0 := by
    refine ⟨AF.refl _, fun y _ _ hy => ?_, fun i hi => ?_, ?_, Nat.le_refl _, fun k hk => absurd hk (by omega),
      fun x hx => by rw [hcv] at hx; simp at hx, h.listed, fun i b hb' => h.clean i b
        (by rcases hb' with rfl | rfl | rfl <;> simp [AnaBit]), fun _ _ _ _ => h.clean _ _ anaBit_analyzed⟩
    · rw [show s.isAnalyzed (IDX y) = false from h.clean _ _ anaBit_analyzed] at hy; simp at hy
    · rw [show s.isAnalyzed i = false from h.clean _ _ anaBit_analyzed] at hi; simp at hi
    · unfold pendCount; symm; rw [List.countP_eq_zero]; intro l _
      unfold anaP; rw [show s.isAnalyzed (IDX l) = false from h.clean _ _ anaBit_analyzed]; simp
  obtain ⟨i1, i2⟩ := failedInit_spec hb h.conflict notFailed hN s 0 0 hF0 (Nat.zero_le _)
    (fun k _ _ => h.clean _ _ anaBit_analyzed) (fun _ => rfl) (by rw [hcv]; exact UPos.nil)
  unfold failedCollect
  generalize s.failedInit c notFailed (s.crefSize c) 0 0 = R at i1 i2 ⊢
  obtain ⟨done, u, s1⟩ := R
  dsimp only at i1 i2 ⊢
  split
  · exact i1
  · rename_i hd
    obtain ⟨k1, _, k3⟩ := i2 (by simpa using hd)
    have htr : s1.asg.trail.size = s.trailL.length := by
      unfold trailL; rw [k1.af.trail]; simp
    rw [htr]
    -- the level-one conflict literal is pending
    have hu : 0 < u := by
      obtain ⟨k, hk, hkl⟩ := h.hasL
      have hf := ConflictOK.lit_false h.conflict hk
      have hka : s1.isAnalyzed (IDX (s.crefLit c k)) = true := by
        rcases k1.conf k hk with e | e
        · omega
        · exact e
      obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp (hb.true_on_trail hf (by omega))
      exact k1.pos hb hkl hka (List.getElem?_eq_some_iff.mp hq).1 hq
    exact failedWalk_spec hb h.conflict _ hN _ s1 u INVALID_LIT k1 (Or.inl rfl) k3 hu

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem Listed.of_le {s t : Solver} (h : Listed s) (hb : ∀ i b, AnaBit b → t.abit i b = true → s.abit i b = true)
    (hl : anaRest t = anaRest s) : Listed t := by
  intro b hbit i hi
  have := h b hbit i (hb i b hbit hi)
  have hl' := hl; unfold anaRest at hl'; simp only [Prod.mk.injEq] at hl'
  obtain ⟨e1, e2, e3, e4, _⟩ := hl'
  unfold anaList at this ⊢
  rw [e1, e2, e3, e4]; exact this

theorem idx_get!_ne {v : U32Vec} (hn : (v.view.map IDX).Nodup) {j k : Nat} (hjk : j < k) (hk : k < v.size) :
    IDX (v.get! j) ≠ IDX (v.get! k) := by
  have hj' : j < v.view.length := by simp; omega
  have hk' : k < v.view.length := by simp; omega
  rw [U32Vec.get!_eq_view, U32Vec.get!_eq_view, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hk', Option.getD_some, Option.getD_some]
  intro e
  have e2 : (v.view.map IDX)[j]'(by simp; omega) = (v.view.map IDX)[k]'(by simp; omega) := by simp [e]
  have := hn.getElem_inj.mp e2
  omega

theorem failedFinish_spec {Φ : (Nat → Bool) → Prop} {s0 : Solver} {c : CRef} (h : FPre Φ s0 c) {s : Solver}
    (hp : FPost Φ s0 s) : FOut Φ s0 (s.failedFinish (s0.frameDecisionAt 1)) := by
  have hb : DBase Φ s0 1 := ⟨h.inv.toA, h.level, by omega⟩
  generalize hfd : s0.frameDecisionAt 1 = failed
  unfold failedFinish
  have himp : Implied Φ [NOT failed] := by rw [← hfd]; exact failed_notFailed hb h.conflict
  have hft0 : s0.IsTrue failed := by
    rw [← hfd]; obtain ⟨_, _, hd0⟩ := hb.dec1; exact hb.inv.core.trailTrue _ (List.mem_of_getElem? hd0)
  have hvf : s0.ValidLit (NOT failed) := by
    have := hb.inv.rsizes.valid hft0; unfold ValidLit at *; rw [IDX_NOT]; exact this
  have hs1 : SInv Φ s := hp.af.sinv h.inv
  generalize hs2 : ({ s with clause := s.clause.push (NOT failed) } : Solver) = s2
  unfold failedLearn
  dsimp only
  have hS2 : Same s2 s := by rw [← hs2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hcl2 : s2.clause = s.clause.push (NOT failed) := by rw [← hs2]
  have hab2 : ∀ i b, s2.abit i b = s.abit i b := by intro i b; rw [← hs2]; rfl
  have hrest2 : anaRest s2 = anaRest s := by rw [← hs2]; rfl
  have hq3 : Quiet (if !s2.probing then s2.updateLearned 0 1 else s2) s2 := by
    split
    · exact updateLearned_quiet _ _ _
    · exact Quiet.refl _
  generalize (if !s2.probing then s2.updateLearned 0 1 else s2) = s3 at hq3
  have hS3 : Same s3 s := ⟨hq3.same.asg.trans hS2.asg, hq3.same.arena.trans hS2.arena, hq3.same.watches.trans hS2.watches,
    hq3.same.delayed.trans hS2.delayed, hq3.same.vars.trans hS2.vars, hq3.same.level.trans hS2.level,
    hq3.same.frameTrail.trans hS2.frameTrail, hq3.same.propagate.trans hS2.propagate, hq3.same.options.trans hS2.options, hq3.same.frameDecision.trans hS2.frameDecision, hq3.same.frameUsed.trans hS2.frameUsed, hq3.same.levels.trans hS2.levels, hq3.same.shrinkable.trans hS2.shrinkable, hq3.same.analyzed.trans hS2.analyzed⟩
  have hs3 : SInv Φ s3 := hS3.sinv hs1
  have hlev3 : s3.level.toNat = 1 := by rw [hS3.level, hp.af.level, h.level]
  have hlt3 : (0 : UInt32) < s3.level := by rw [UInt32.lt_iff_toNat_lt, hlev3]; decide
  have hfr3 : s3.framesL = s0.framesL := by unfold framesL; rw [hS3.frameTrail, hp.af.frameTrail]
  have hlen0 : 0 < s0.framesL.length := by rw [h.inv.levelOK.len, h.level]; omega
  have hP3 : ∀ d, s3.InDB d → s3.InvSAt (s3.framesL[0]'(by rw [hfr3]; exact hlen0)) d := by
    intro d hd
    have hd0 : s0.InDB d := (hp.af.inDB d).mp ((hS3.inDB d).mp hd)
    have := h.invP d hd0
    rw [getElem!_pos s0.framesL 0 hlen0] at this
    have e1 : s3.InvSAt (s0.framesL[0]'hlen0) d ↔ s.InvSAt (s0.framesL[0]'hlen0) d :=
      invSAt_congr hS3.asg hS3.frameTrail _ d
    simp only [hfr3]
    exact e1.mpr ((hp.af.invSAt _ d).mpr this)
  obtain ⟨b1, b2, _, b4, b5⟩ := backtrack_spec hs3 hlt3 hP3 (Nat.le_refl _)
  have ba := backtrack_anaSide s3 0
  have bx := backtrack_auxSide s3 0
  have bxx := backtrack_xSide s3 0
  have hst4 : (s3.backtrackWithoutUpdatingPhases 0).stable = s3.stable :=
    stable_of_pk (backtrackWithoutUpdatingPhases_pk _ _)
  generalize s3.backtrackWithoutUpdatingPhases 0 = s4 at b1 b2 b4 b5 ba bx bxx hst4
  have hmk4 : s4.marks = s0.marks :=
    (auxSide_marks bx).trans (hq3.marks.trans ((show s2.marks = s.marks by rw [← hs2]).trans hp.af.marks))
  have hll4 : s4.lastLearned = s0.lastLearned :=
    (auxSide_ll bx).trans (hq3.ll.trans ((show s2.lastLearned = s.lastLearned by rw [← hs2]).trans hp.af.ll))
  have hrf4 : s4.refsL = s0.refsL := by
    unfold refsL; rw [auxSide_arena bx, hq3.same.arena, show s2.arena = s.arena by rw [← hs2]]
    exact hp.af.refsL
  have hcl4 : s4.clause = s.clause.push (NOT failed) := by
    have := ba; simp only [anaSide, Prod.mk.injEq] at this; rw [this.1, hq3.clause, hcl2]
  -- after backtracking to the root, the literals of positive level are unassigned
  have hlvl4 : ∀ x, s4.lvl x = s0.lvl x := by intro x; unfold lvl; rw [b5.aLevel, hS3.asg, hp.af.aLevel]
  have hun4 : ∀ x, 0 < s0.lvl x → ¬ s4.IsTrue x ∧ ¬ s4.IsFalse x := by
    have hT : ∀ y, 0 < s0.lvl y → ¬ s4.IsTrue y := fun y hy ht => by
      have := b1.levelOK.trueLe y ht; rw [b2, hlvl4] at this; simp at this; omega
    intro x hx
    exact ⟨hT x hx, fun hf => hT (NOT x) (by rw [h.inv.core.lvlVar]; exact hx)
      ((b1.core.valCons (NOT x)).1.mpr (by rw [NOT_NOT]; exact hf))⟩
  have hlf : 0 < s0.lvl (NOT failed) := by
    obtain ⟨_, _, _, hl1⟩ := hb.inv.levelOK.dec.2 1 (by omega) (by rw [hb.level]; exact Nat.le_refl _)
    have hl1' : s0.lvl (s0.frameDecisionAt 1) = 1 := hl1
    rw [h.inv.core.lvlVar, ← hfd, hl1']; omega
  have hunits : ∀ j, 0 ≤ j → j < s4.clause.size → Implied Φ [s4.clause.get! j] ∧ s4.ValidLit (s4.clause.get! j) ∧
      ¬ s4.IsTrue (s4.clause.get! j) ∧ ¬ s4.IsFalse (s4.clause.get! j) := by
    intro j _ hj
    have hm := U32Vec.get!_mem_view _ _ hj
    generalize s4.clause.get! j = x at hm ⊢
    rw [hcl4, U32Vec.view_push] at hm
    have hv4 : s4.vars = s0.vars := by rw [b5.vars, hS3.vars, hp.af.vars]
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨u1, u2, _⟩ := hp.units _ hm
      exact ⟨u1, by unfold ValidLit at *; rw [hv4]; exact u2, hun4 x (hp.upos.lvl x hm)⟩
    · simp at hm; rw [hm]; exact ⟨himp, by unfold ValidLit at *; rw [hv4]; exact hvf, hun4 _ hlf⟩
  -- the units are on distinct variables, none of them the variable of `failed`
  have hnd4 : (s4.clause.view.map IDX).Nodup := by
    rw [hcl4, U32Vec.view_push, List.map_append, List.nodup_append]
    refine ⟨hp.upos.nodup, by simp, fun a ha b hb' e => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨f, hf1, hf2⟩ := hb.dec1
    exact hp.upos.nf f hf1 _ hf2 x hx (by rw [e, hb', IDX_NOT, hfd])
  obtain ⟨hU, hUr, hUa⟩ := learnUnits_spec s4.clause.size s4 0 b1 b4 b2 hunits
    (fun j k _ hjk hk => idx_get!_ne hnd4 hjk hk)
  · have lx := learnUnits_aux s4.clause.size s4 0
    have lw := learnUnits_wl s4.clause.size s4 0
    have hst5 := learnUnits_stable s4.clause.size s4 0
    -- `NOT failed` is the last unit
    have hRf : (s4.learnUnits 0 s4.clause.size).RootTrue (NOT failed) := by
      have hsz : s4.clause.size = s.clause.size + 1 := by rw [hcl4]; simp
      have e : s4.clause.get! s.clause.size = NOT failed := by
        rw [hcl4, U32Vec.get!_push, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
      have := hUr s.clause.size (Nat.zero_le _) (by omega)
      rw [e] at this; exact this
    generalize s4.learnUnits 0 s4.clause.size = s5 at hU hUa lx lw hst5 hRf ⊢
    have hv4 : s4.vars = s0.vars := by rw [b5.vars, hS3.vars, hp.af.vars]
    have hact5 : ActInv s0 → ActInv s5 ∧ NSame s0.flags s0.asg s5.flags s5.asg s0.vars.toNat := fun ha => by
      have ha3 : ActInv s3 := ActInv.of_key hq3.actKey (ActInv.of_key (t := s2) (by rw [← hs2]; rfl)
        (ActInv.of_key hp.af.actKey ha))
      have ha4 : ActInv s4 := b5.actInv (ukey_of_sides ba bx) ha3
      have hf4 : actF s4.flags = actF s0.flags := by
        rw [b5.flags, hq3.act, show s2.flags = s.flags by rw [← hs2], hp.af.act]
      have n03 : NSame s0.flags s0.asg s3.flags s3.asg s0.vars.toNat := fun v _ => by
        unfold nvF asgF
        rw [show actF s3.flags = actF s0.flags by rw [hq3.act, show s2.flags = s.flags by rw [← hs2], hp.af.act],
          hS3.asg, hp.af.values]
      have n34 : NSame s3.flags s3.asg s4.flags s4.asg s0.vars.toNat := by
        have := (b5.act _ ha3.core).2; rw [b5.flags]; rw [hS3.vars, hp.af.vars] at this; exact this
      have key5 := hUa (fun j _ hj => ?_) ha4
      · refine ⟨key5.1, n03.trans (n34.trans ?_)⟩
        have := key5.2; rw [hv4] at this; exact this
      have hm := U32Vec.get!_mem_view _ _ hj
      generalize s4.clause.get! j = x at hm ⊢
      have hx : s0.IsFalse x ∧ s0.ValidLit x := by
        rw [hcl4, U32Vec.view_push] at hm
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨_, u2, u3⟩ := hp.units _ hm; exact ⟨u3, u2⟩
        · simp at hm; rw [hm]; exact ⟨(h.inv.core.valCons failed).1.mp hft0, hvf⟩
      by_cases hl : s0.lvl x = 0
      · apply nv_of_false b1.core
        have ht3 : s3.IsTrue (NOT x) := by
          unfold IsTrue; rw [hS3.asg, hp.af.values]
          exact (h.inv.core.valCons (NOT x)).1.mpr (by rw [NOT_NOT]; exact hx.1)
        have hl3 : s3.lvl (NOT x) ≤ (0 : UInt32).toNat := by
          unfold lvl; rw [hS3.asg, hp.af.aLevel]; show s0.lvl (NOT x) ≤ 0; rw [h.inv.core.lvlVar]; omega
        have := (b1.core.valCons (NOT x)).1.mp (b5.keep _ ht3 hl3)
        rwa [NOT_NOT] at this
      · unfold nvF; rw [hf4, act_of_false ha.core h.inv.core hx.2 hx.1 (by omega)]; rfl
    have key : ∀ t : Solver, Same t s5 → anaRest t = anaRest s5 → (∀ i b, t.abit i b = s5.abit i b) →
        t.clause.size = 0 → t.marks = s5.marks → t.lastLearned = s5.lastLearned → FQ t s5 →
        LKey t = LKey s5 → FOut Φ s0 t := by
      intro t hS7 hr7 hb7 hc7 hm7 hl7 hf7 hli7
      have hbits7 : ∀ i b, AnaBit b → t.abit i b = true → s.abit i b = true := by
        intro i b hb' h7
        rw [hb7] at h7
        have h4 := hU.bits i b hb' h7
        have e2 : s4.abit i b = s3.abit i b := by unfold Solver.abit Solver.abits; rw [b5.aBits]
        rw [e2, hq3.abit, hab2] at h4; exact h4
      have hrest7 : anaRest t = anaRest s := by
        rw [hr7, anaRest_of_ana hU.ana, anaRest_of_ana ba, anaRest_of_ana hq3.ana]; exact hrest2
      have hinc : Flg t = Flg s0 := (flg_of_anaRest hrest7).trans hp.af.flg
      have hxt : XInv s0 → XInv t := fun hx => by
        have x3 : XInv s3 := hq3.xinv ((XInv.of_af hp.af hx).congr (s := s) (by rw [← hs2]) (by rw [← hs2])
          (by rw [← hs2]))
        have x4 : XInv s4 := x3.congr (auxSide_arena bx) (xSide_watches bxx) (anaSide_li ba)
        exact (x4.congr lx.2.2 lw.1 lw.2).congr (s := s5) hS7.arena hS7.watches hli7
      refine ⟨hS7.sinv hU.inv, fun d hd => ?_, hp.listed.of_le hbits7 hrest7, fun i b hb' => ?_, hc7, hinc,
        (((hp.af.irrMono.trans (IrrMono.of_eq hS3.asg hS3.arena hS3.watches)).trans b5.irrMono).trans
          hU.mono).trans (IrrMono.of_eq hS7.asg hS7.arena hS7.watches), hm7.trans (lx.1.trans hmk4),
        hl7.trans (lx.2.1.trans hll4), by unfold refsL at *; rw [hS7.arena, lx.2.2]; exact hrf4,
        fun ha => ActInv.of_key (hf7.actKey hS7.asg hS7.vars hS7.inDB) (hact5 ha).1, hxt,
        hf7.stable.trans (hst5.trans (hst4.trans (hq3.hq.2.2.1.trans (by rw [← hs2]; exact hp.af.stable)))),
        fun ha => by
          have := (hact5 ha).2; unfold NSame nvF asgF at this ⊢; rw [hf7.flags, hS7.asg]; exact this,
        by rw [hfd]; unfold RootTrue IsTrue lvl at hRf ⊢; rw [hS7.asg]; exact hRf⟩
      · unfold InvS; rw [invSAt_congr hS7.asg hS7.frameTrail, hS7.propagate]
        exact hU.invS d ((hS7.inDB d).mp hd)
      · cases e : t.abit i b
        · rfl
        · exfalso
          have := hbits7 i b (by rcases hb' with rfl | rfl | rfl <;> simp [AnaBit]) e
          rw [hp.others i b hb'] at this; simp at this
    split
    · exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ _ => rfl)
        (by simp [U32Vec.clear, U32Vec.size_shrink]) rfl rfl ⟨rfl, rfl, rfl, rfl, unitsKey_eq rfl rfl rfl rfl⟩ rfl
    · exact key _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ _ => rfl)
        (by simp [U32Vec.clear, U32Vec.size_shrink]) rfl rfl ⟨rfl, rfl, rfl, rfl, unitsKey_eq rfl rfl rfl rfl⟩ rfl

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

theorem analyzeFailedLiteral_spec {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (h : FPre Φ s c) :
    FOut Φ s (s.analyzeFailedLiteral c) :=
  failedFinish_spec h (failedCollect_spec h _ (DBase.nf1 ⟨h.inv.toA, h.level, by omega⟩))

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-! ### The failed-literal analysis keeps `levels` -/

theorem failedInit_levels (c : CRef) (nf : Lit) (size : Nat) : ∀ (s : Solver) (i u : Nat),
    (s.failedInit c nf size i u).2.2.levels = s.levels := by
  intro s i u
  fun_induction failedInit s c nf size i u
  all_goals first | rfl | (rename_i ih; rw [ih]; rfl) | (rename_i ih; exact ih)
theorem failedInit_shrinkable (c : CRef) (nf : Lit) (size : Nat) : ∀ (s : Solver) (i u : Nat),
    (s.failedInit c nf size i u).2.2.shrinkable = s.shrinkable := by
  intro s i u
  fun_induction failedInit s c nf size i u
  all_goals first | rfl | (rename_i ih; rw [ih]; rfl) | (rename_i ih; exact ih)

theorem failedLarge_levels (lit unit nf : Lit) (ref : Ref) (n : Nat) : ∀ (s : Solver) (j u : Nat),
    (s.failedLarge lit unit nf ref j n u).2.2.levels = s.levels := by
  intro s j u
  fun_induction failedLarge s lit unit nf ref j n u
  all_goals first | rfl | (rename_i ih; rw [ih]; rfl) | (rename_i ih; exact ih)
theorem failedLarge_shrinkable (lit unit nf : Lit) (ref : Ref) (n : Nat) : ∀ (s : Solver) (j u : Nat),
    (s.failedLarge lit unit nf ref j n u).2.2.shrinkable = s.shrinkable := by
  intro s j u
  fun_induction failedLarge s lit unit nf ref j n u
  all_goals first | rfl | (rename_i ih; rw [ih]; rfl) | (rename_i ih; exact ih)

/-- The state of a `failedResolve` / `failedStep` result. -/
def resState : Solver ⊕ (Solver × Nat × Lit) → Solver
  | .inl r => r
  | .inr (r, _, _) => r

theorem failedResolve_levels (s : Solver) (nf lit : Lit) (u : Nat) (unit : Lit) :
    (resState (s.failedResolve nf lit u unit)).levels = s.levels := by
  unfold failedResolve
  dsimp only
  split
  · split
    · rfl
    · split <;> rfl
  · have := failedLarge_levels lit unit nf (s.reasonIdx (IDX lit)) (s.arena.size (s.reasonIdx (IDX lit))).toNat s 0 u
    generalize s.failedLarge lit unit nf (s.reasonIdx (IDX lit)) 0 (s.arena.size (s.reasonIdx (IDX lit))).toNat u = R at this ⊢
    obtain ⟨stop, u', r⟩ := R
    dsimp only at this ⊢
    split <;> exact this
theorem failedResolve_shrinkable (s : Solver) (nf lit : Lit) (u : Nat) (unit : Lit) :
    (resState (s.failedResolve nf lit u unit)).shrinkable = s.shrinkable := by
  unfold failedResolve
  dsimp only
  split
  · split
    · rfl
    · split <;> rfl
  · have := failedLarge_shrinkable lit unit nf (s.reasonIdx (IDX lit)) (s.arena.size (s.reasonIdx (IDX lit))).toNat s 0 u
    generalize s.failedLarge lit unit nf (s.reasonIdx (IDX lit)) 0 (s.arena.size (s.reasonIdx (IDX lit))).toNat u = R at this ⊢
    obtain ⟨stop, u', r⟩ := R
    dsimp only at this ⊢
    split <;> exact this

theorem failedStep_levels (s : Solver) (nf : Lit) (p u : Nat) (unit : Lit) :
    (resState (s.failedStep nf p u unit)).levels = s.levels := by
  unfold failedStep
  dsimp only
  split
  · exact failedResolve_levels _ _ _ _ _
  · exact failedResolve_levels _ _ _ _ _
theorem failedStep_shrinkable (s : Solver) (nf : Lit) (p u : Nat) (unit : Lit) :
    (resState (s.failedStep nf p u unit)).shrinkable = s.shrinkable := by
  unfold failedStep
  dsimp only
  split
  · exact failedResolve_shrinkable _ _ _ _ _
  · exact failedResolve_shrinkable _ _ _ _ _

theorem failedWalk_levels (nf : Lit) : ∀ (s : Solver) (t u : Nat) (unit : Lit),
    (s.failedWalk nf t u unit).levels = s.levels := by
  intro s t u unit
  fun_induction failedWalk s nf t u unit with
  | case1 => rfl
  | case2 s t u unit p hp s' hs =>
    have := failedStep_levels s nf p u unit
    rw [hs] at this; exact this
  | case3 s t u unit p hp s' u' unit' hs ih =>
    have := failedStep_levels s nf p u unit
    rw [hs] at this; rw [ih]; exact this
theorem failedWalk_shrinkable (nf : Lit) : ∀ (s : Solver) (t u : Nat) (unit : Lit),
    (s.failedWalk nf t u unit).shrinkable = s.shrinkable := by
  intro s t u unit
  fun_induction failedWalk s nf t u unit with
  | case1 => rfl
  | case2 s t u unit p hp s' hs =>
    have := failedStep_shrinkable s nf p u unit
    rw [hs] at this; exact this
  | case3 s t u unit p hp s' u' unit' hs ih =>
    have := failedStep_shrinkable s nf p u unit
    rw [hs] at this; rw [ih]; exact this

theorem failedCollect_levels (s : Solver) (c : CRef) (nf : Lit) :
    (s.failedCollect c nf).levels = s.levels := by
  unfold failedCollect
  have := failedInit_levels c nf (s.crefSize c) s 0 0
  generalize s.failedInit c nf (s.crefSize c) 0 0 = R at this ⊢
  obtain ⟨done, u, r⟩ := R
  dsimp only at this ⊢
  split
  · exact this
  · rw [failedWalk_levels]; exact this
theorem failedCollect_shrinkable (s : Solver) (c : CRef) (nf : Lit) :
    (s.failedCollect c nf).shrinkable = s.shrinkable := by
  unfold failedCollect
  have := failedInit_shrinkable c nf (s.crefSize c) s 0 0
  generalize s.failedInit c nf (s.crefSize c) 0 0 = R at this ⊢
  obtain ⟨done, u, r⟩ := R
  dsimp only at this ⊢
  split
  · exact this
  · rw [failedWalk_shrinkable]; exact this

theorem learnUnits_levels (n : Nat) : ∀ (s : Solver) (i : Nat), (s.learnUnits i n).levels = s.levels := by
  intro s i
  fun_induction learnUnits s i n
  all_goals first
    | rfl
    | (rename_i ih; rw [ih]; exact assign_levels _ _ _ _ _ _)
theorem learnUnits_shrinkable (n : Nat) : ∀ (s : Solver) (i : Nat), (s.learnUnits i n).shrinkable = s.shrinkable := by
  intro s i
  fun_induction learnUnits s i n
  all_goals first
    | rfl
    | (rename_i ih; rw [ih]; exact assign_shrinkable _ _ _ _ _ _)

theorem failedLearn_levels (s : Solver) : s.failedLearn.levels = s.levels := by
  unfold failedLearn
  dsimp only
  have h1 : (if !s.probing then s.updateLearned 0 1 else s).levels = s.levels := by
    split
    · exact (updateLearned_quiet s 0 1).same.levels
    · rfl
  generalize (if !s.probing then s.updateLearned 0 1 else s) = s1 at h1
  have h2 : (s1.backtrackWithoutUpdatingPhases 0).levels = s1.levels := anaSide_levels (backtrack_anaSide s1 0)
  generalize s1.backtrackWithoutUpdatingPhases 0 = s2 at h2
  have h3 := learnUnits_levels s2.clause.size s2 0
  generalize s2.learnUnits 0 s2.clause.size = s3 at h3
  split <;> (show s3.levels = s.levels; rw [h3, h2, h1])
theorem failedLearn_shrinkable (s : Solver) : s.failedLearn.shrinkable = s.shrinkable := by
  unfold failedLearn
  dsimp only
  have h1 : (if !s.probing then s.updateLearned 0 1 else s).shrinkable = s.shrinkable := by
    split
    · exact (updateLearned_quiet s 0 1).same.shrinkable
    · rfl
  generalize (if !s.probing then s.updateLearned 0 1 else s) = s1 at h1
  have h2 : (s1.backtrackWithoutUpdatingPhases 0).shrinkable = s1.shrinkable := anaSide_shrinkable (backtrack_anaSide s1 0)
  generalize s1.backtrackWithoutUpdatingPhases 0 = s2 at h2
  have h3 := learnUnits_shrinkable s2.clause.size s2 0
  generalize s2.learnUnits 0 s2.clause.size = s3 at h3
  split <;> (show s3.shrinkable = s.shrinkable; rw [h3, h2, h1])

theorem analyzeFailedLiteral_levels (s : Solver) (c : CRef) :
    (s.analyzeFailedLiteral c).levels = s.levels := by
  unfold analyzeFailedLiteral failedFinish
  rw [failedLearn_levels]
  exact failedCollect_levels s c _
theorem analyzeFailedLiteral_shrinkable (s : Solver) (c : CRef) :
    (s.analyzeFailedLiteral c).shrinkable = s.shrinkable := by
  unfold analyzeFailedLiteral failedFinish
  rw [failedLearn_shrinkable]
  exact failedCollect_shrinkable s c _

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-! ### The failed-literal analysis keeps `first_reducible` (it learns units only) -/

theorem failedInit_fr (c : CRef) (nf : Lit) (size : Nat) : ∀ (s : Solver) (i u : Nat),
    (s.failedInit c nf size i u).2.2.firstReducible = s.firstReducible := by
  intro s i u
  fun_induction failedInit s c nf size i u
  all_goals first | rfl | (rename_i ih; rw [ih]; rfl) | (rename_i ih; exact ih)

theorem failedLarge_fr (lit unit nf : Lit) (ref : Ref) (n : Nat) : ∀ (s : Solver) (j u : Nat),
    (s.failedLarge lit unit nf ref j n u).2.2.firstReducible = s.firstReducible := by
  intro s j u
  fun_induction failedLarge s lit unit nf ref j n u
  all_goals first | rfl | (rename_i ih; rw [ih]; rfl) | (rename_i ih; exact ih)

theorem failedResolve_fr (s : Solver) (nf lit : Lit) (u : Nat) (unit : Lit) :
    (resState (s.failedResolve nf lit u unit)).firstReducible = s.firstReducible := by
  unfold failedResolve
  dsimp only
  split
  · split
    · rfl
    · split <;> rfl
  · have := failedLarge_fr lit unit nf (s.reasonIdx (IDX lit)) (s.arena.size (s.reasonIdx (IDX lit))).toNat s 0 u
    generalize s.failedLarge lit unit nf (s.reasonIdx (IDX lit)) 0 (s.arena.size (s.reasonIdx (IDX lit))).toNat u = R at this ⊢
    obtain ⟨stop, u', r⟩ := R
    dsimp only at this ⊢
    split <;> exact this

theorem failedStep_fr (s : Solver) (nf : Lit) (p u : Nat) (unit : Lit) :
    (resState (s.failedStep nf p u unit)).firstReducible = s.firstReducible := by
  unfold failedStep
  dsimp only
  split
  · exact failedResolve_fr _ _ _ _ _
  · exact failedResolve_fr _ _ _ _ _

theorem failedWalk_fr (nf : Lit) : ∀ (s : Solver) (t u : Nat) (unit : Lit),
    (s.failedWalk nf t u unit).firstReducible = s.firstReducible := by
  intro s t u unit
  fun_induction failedWalk s nf t u unit with
  | case1 => rfl
  | case2 s t u unit p hp s' hs =>
    have := failedStep_fr s nf p u unit
    rw [hs] at this; exact this
  | case3 s t u unit p hp s' u' unit' hs ih =>
    have := failedStep_fr s nf p u unit
    rw [hs] at this; rw [ih]; exact this

theorem failedCollect_fr (s : Solver) (c : CRef) (nf : Lit) :
    (s.failedCollect c nf).firstReducible = s.firstReducible := by
  unfold failedCollect
  have := failedInit_fr c nf (s.crefSize c) s 0 0
  generalize s.failedInit c nf (s.crefSize c) 0 0 = R at this ⊢
  obtain ⟨done, u, r⟩ := R
  dsimp only at this ⊢
  split
  · exact this
  · rw [failedWalk_fr]; exact this

theorem failedLearn_fr (s : Solver) : s.failedLearn.firstReducible = s.firstReducible := by
  unfold failedLearn
  dsimp only
  have h1 : (if !s.probing then s.updateLearned 0 1 else s).firstReducible = s.firstReducible := by
    split
    · exact congrArg Prod.snd (anaSide_li (updateLearned_quiet s 0 1).ana)
    · rfl
  generalize (if !s.probing then s.updateLearned 0 1 else s) = s1 at h1
  have h2 : (s1.backtrackWithoutUpdatingPhases 0).firstReducible = s1.firstReducible :=
    congrArg Prod.snd (anaSide_li (backtrack_anaSide s1 0))
  generalize s1.backtrackWithoutUpdatingPhases 0 = s2 at h2
  have h3 := congrArg Prod.snd (learnUnits_wl s2.clause.size s2 0).2
  generalize s2.learnUnits 0 s2.clause.size = s3 at h3
  split <;> (show s3.firstReducible = s.firstReducible; rw [show s3.firstReducible = s2.firstReducible from h3, h2, h1])

theorem analyzeFailedLiteral_fr (s : Solver) (c : CRef) :
    (s.analyzeFailedLiteral c).firstReducible = s.firstReducible := by
  unfold analyzeFailedLiteral failedFinish
  rw [failedLearn_fr]
  exact failedCollect_fr s c _

end Solver
end LeanKissat
