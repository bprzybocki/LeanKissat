import LeanKissat.Proofs.OtfsCount

/-!
# The resolvent of on-the-fly strengthening

After resolving the conflict-level literal at trail position `p`, the resolvent consists of the
clause tail (analyzed literals below the conflict level) and the analyzed conflict-level
literals before `p` (`resolventL`). Every analyzed literal is derivable from it (`derive_mid`), so
it is implied. When `resolvent_size < antecedent_size`, the non-root antecedents of the
resolved literal contain the whole resolvent (`subset_of_count`): the reason clause without the
resolved literal is implied.
-/

namespace LeanKissat
namespace Solver

/-- The pending conflict-level literals before trail position `p` (as false literals). -/
def pendL (s0 s : Solver) (L p : Nat) : List Lit := ((s0.trailL.take p).filter (anaP s0 s L)).map NOT

/-- The resolvent: the clause tail and the pending literals. -/
def resolventL (s0 s : Solver) (L p : Nat) : List Lit := s.clause.view.drop 1 ++ pendL s0 s L p

theorem mem_pendL {s0 s : Solver} {L p : Nat} {y : Lit} :
    y ∈ pendL s0 s L p ↔ NOT y ∈ s0.trailL.take p ∧ anaP s0 s L (NOT y) = true := by
  unfold pendL
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
    rw [NOT_NOT]; exact List.mem_filter.mp hz
  · intro h
    exact List.mem_map.mpr ⟨NOT y, List.mem_filter.mpr h, NOT_NOT y⟩

theorem length_pendL (s0 s : Solver) (L p : Nat) : (pendL s0 s L p).length = pendCount s0 s L p := by
  unfold pendL pendCount; rw [List.length_map, List.countP_eq_length_filter]

theorem NOT_inj {a b : Lit} (h : NOT a = NOT b) : a = b := by
  rw [← NOT_NOT a, h, NOT_NOT]

theorem pendL_nodup {Φ : (Nat → Bool) → Prop} {s0 : Solver} {L : Nat} (hb : DBase Φ s0 L) (s : Solver) (p : Nat) :
    (pendL s0 s L p).Nodup := by
  unfold pendL
  exact List.Pairwise.map NOT (fun a b hab e => hab (NOT_inj e))
    (((List.take_sublist _ _).nodup hb.trail_nodup).filter _)

/-- At the first UIP-free point every analyzed literal is derivable from the resolvent. -/
theorem derive_mid {Φ : (Nat → Bool) → Prop} {s0 : Solver} {L : Nat} (hb : DBase Φ s0 L)
    {s : Solver} {p u : Nat} (h : DInv s0 L s p u) :
    ∀ y, s0.IsFalse y → 0 < s0.lvl y → s.isAnalyzed (IDX y) = true →
      DerFalse s0 (resolventL s0 s L p) y := by
  suffices H : ∀ n, ∀ y, s0.trailL[n]? = some (NOT y) → s0.IsFalse y → 0 < s0.lvl y →
      s.isAnalyzed (IDX y) = true → DerFalse s0 (resolventL s0 s L p) y by
    intro y hf hl ha
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp (hb.true_on_trail hf hl)
    exact H n y hn hf hl ha
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro y hn hf hl ha
  obtain ⟨a1, a2⟩ := h.ana y hf hl ha
  have hle : s0.lvl y ≤ L := by
    have := hb.inv.levelOK.trueLe (NOT y) (by
      have := (hb.inv.core.valCons (NOT y)).1; rw [NOT_NOT] at this; exact this.mpr hf)
    rw [hb.inv.core.lvlVar, hb.level] at this; exact this
  rcases Nat.lt_or_ge (s0.lvl y) L with hlt | hge
  · exact .inK (List.mem_append_left _ (a1 hlt))
  have heq : s0.lvl y = L := by omega
  rcases a2 heq with ⟨q, hq, hqy⟩ | ⟨A, hA, hA'⟩
  · refine .inK (List.mem_append_right _ (mem_pendL.mpr ⟨?_, ?_⟩))
    · rw [List.mem_iff_getElem?]; exact ⟨q, by rw [List.getElem?_take]; simp [hq, hqy]⟩
    · unfold anaP; rw [IDX_NOT, ha, hb.inv.core.lvlVar, heq]; simp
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

/-- A nodup list containing a nodup list that is at least as long is contained in it. -/
theorem subset_of_count {A K : List Lit} (hA : A.Nodup) (hsub : ∀ x ∈ A, x ∈ K)
    (hlen : K.length ≤ A.length) : ∀ x ∈ K, x ∈ A := by
  intro x hx
  apply Classical.byContradiction; intro hn
  have h1 : ∀ y ∈ A, y ∈ K.erase x := fun y hy =>
    (List.mem_erase_of_ne (fun e : y = x => hn (by rw [← e]; exact hy))).mpr (hsub y hy)
  have h2 := List.Nodup.length_le_of_subset hA h1
  rw [List.length_erase_of_mem hx] at h2
  have : 0 < K.length := List.length_pos_of_mem hx
  omega

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-- The number of non-root literals other than `uip` at positions `[i, n)` of `ref`. -/
def nrc (s0 : Solver) (ref : Ref) (uip : Lit) (i n : Nat) : Nat :=
  ((List.range' i (n - i)).filter (fun k => s0.arena.lit ref k != uip && s0.lvl (s0.arena.lit ref k) != 0)).length

theorem nrc_succ (s0 : Solver) (ref : Ref) (uip : Lit) {i n : Nat} (hi : i < n) :
    nrc s0 ref uip i n = (if s0.arena.lit ref i ≠ uip ∧ s0.lvl (s0.arena.lit ref i) ≠ 0 then 1 else 0) +
      nrc s0 ref uip (i + 1) n := by
  unfold nrc
  rw [show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ, List.filter_cons]
  by_cases h : s0.arena.lit ref i ≠ uip ∧ s0.lvl (s0.arena.lit ref i) ≠ 0
  · rw [ite_eq_left h, ite_eq_left (by simpa using h)]; simp; omega
  · rw [ite_eq_right h, ite_eq_right (by simpa using h)]; simp

theorem nrc_end (s0 : Solver) (ref : Ref) (uip : Lit) {i n : Nat} (hi : ¬ i < n) : nrc s0 ref uip i n = 0 := by
  unfold nrc; rw [show n - i = 0 by omega]; rfl

theorem u32_ite_ofNat (c : Prop) [Decidable c] : (if c then (1 : UInt32) else 0) = UInt32.ofNat (if c then 1 else 0) := by
  split <;> rfl

/-- The counters through the literal loop over a large reason. -/
theorem analyzeReasonLits_cnt {Φ : (Nat → Bool) → Prop} {s0 : Solver} {L : Nat} (hb : DBase Φ s0 L)
    {t : Nat} (ref : Ref) (hr : ref ∈ s0.arena.chain 0 s0.arena.sizeWards) (uip : Lit) (n : Nat)
    (hn : n ≤ (s0.arena.size ref).toNat)
    (hpre : ∀ k, k < n → s0.arena.lit ref k ≠ uip → PreA s0 L t (s0.arena.lit ref k)) :
    ∀ (s : Solver) (i u : Nat), DInv s0 L s t u → DCnt s u →
    let r := s.analyzeReasonLits ref uip i n u
    DCnt r.2 r.1 ∧ r.2.antecedentSize = s.antecedentSize + UInt32.ofNat (nrc s0 ref uip i n) := by
  intro s i u
  fun_induction analyzeReasonLits s ref uip i n u with
  | case1 s i u hi lit hlu ih =>
    intro h hc
    have hlit : lit = s0.arena.lit ref i := h.af.lit_eq hr (by omega)
    obtain ⟨h1, h2⟩ := ih h hc
    refine ⟨h1, ?_⟩
    rw [h2, nrc_succ s0 ref uip hi, ite_eq_right (fun hh => hh.1 (by rw [← hlit]; exact beq_iff_eq.mp hlu))]
    simp
  | case2 s i u hi lit hlu bb s2 heq ih =>
    intro h hc
    have hlit : lit = s0.arena.lit ref i := h.af.lit_eq hr (by omega)
    have hne : s0.arena.lit ref i ≠ uip := by
      rw [← hlit]; intro e; exact hlu (beq_iff_eq.mpr e)
    obtain ⟨p1, p2, p3⟩ := hpre i hi hne
    rw [← hlit] at p1 p2 p3
    obtain ⟨a1, _, _, _⟩ := DInv.analyze hb h p1 p2 p3
    obtain ⟨c1, c2⟩ := DCnt.analyze hb h hc p1
    rw [heq] at a1 c1 c2
    simp only at a1 c1 c2
    simp only [dite_eq_ite] at ih
    have e : (u + if bb = true then 1 else 0) = (if bb = true then u + 1 else u) := by
      split <;> rfl
    rw [e] at a1 c1
    obtain ⟨h1, h2⟩ := ih a1 c1
    refine ⟨h1, ?_⟩
    rw [h2, c2, nrc_succ s0 ref uip hi, ← hlit, UInt32.ofNat_add, UInt32.add_assoc, u32_ite_ofNat]
    congr 3
    have hne' : lit ≠ uip := by rw [hlit]; exact hne
    by_cases hl0 : s0.lvl lit = 0 <;> simp [hl0, hne']
  | case3 s i u hi =>
    intro h hc
    refine ⟨hc, ?_⟩
    rw [nrc_end s0 ref uip hi]
    show s.antecedentSize = s.antecedentSize + UInt32.ofNat 0
    rw [show UInt32.ofNat 0 = 0 from rfl, UInt32.add_zero]

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Std.Do
set_option linter.deprecated.syntax false

theorem recomputeGlue_sizes (s : Solver) (ref : Ref) (limit : UInt32) :
    (s.recomputeGlue ref limit).2.antecedentSize = s.antecedentSize ∧
    (s.recomputeGlue ref limit).2.resolventSize = s.resolventSize := by
  generalize h : s.recomputeGlue ref limit = r
  apply Id.of_wp_run_eq h
  mvcgen invariants
  · ⇓⟨_, st⟩ => ⌜st.1.antecedentSize = s.antecedentSize ∧ st.1.resolventSize = s.resolventSize⌝
  · ⇓⟨_, st⟩ => ⌜st.antecedentSize = s.antecedentSize ∧ st.resolventSize = s.resolventSize⌝

theorem markClauseAsUsed_sizes (s : Solver) (ref : Ref) :
    (s.markClauseAsUsed ref).antecedentSize = s.antecedentSize ∧
    (s.markClauseAsUsed ref).resolventSize = s.resolventSize := by
  unfold markClauseAsUsed recomputeAndPromote promoteClause
  split
  · exact ⟨rfl, rfl⟩
  · dsimp only
    split <;> (try split) <;> (try split) <;> simp [recomputeGlue_sizes]

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

theorem DCnt.markUsed {s : Solver} {u : Nat} (h : DCnt s u) (ref : Ref) : DCnt (s.markClauseAsUsed ref) u := by
  unfold DCnt at *
  rw [(markClauseAsUsed_sizes s ref).2, markClauseAsUsed_clause]; exact h

/-- The counters when resolving the reason of `uip`. -/
theorem resolveReason_cnt {Φ : (Nat → Bool) → Prop} {s0 : Solver} {L : Nat} (hb : DBase Φ s0 L)
    {s : Solver} {t unres : Nat} (h : DInv s0 L s t unres) (hc : DCnt s unres) {uip : Lit} {p : Nat}
    (hp : s0.trailL[p]? = some uip) (hpt : p < t) (hL : s0.lvl uip = L)
    (hdec : ¬ (s.reasonIdx (IDX uip) == DECISION_REASON) = true) :
    DCnt (s.resolveReason uip unres).2 (s.resolveReason uip unres).1 ∧
    (s0.binOf uip = true → (s.resolveReason uip unres).2.antecedentSize.toNat ≤ s.antecedentSize.toNat + 1) ∧
    (s0.binOf uip = false → (s.resolveReason uip unres).2.antecedentSize =
      s.antecedentSize + UInt32.ofNat (nrc s0 (s0.reasonOf uip) uip 0 (s0.arena.size (s0.reasonOf uip)).toNat)) := by
  have huT : s0.IsTrue uip := hb.inv.core.trailTrue _ (List.mem_of_getElem? hp)
  have hLpos := hb.pos
  have hra := hb.inv.reasons uip huT (by omega)
  have eB : s.isBinaryReason (IDX uip) = s0.binOf uip := by
    show s.binOf uip = s0.binOf uip; rw [h.af.binOf]
  have eR : s.reasonIdx (IDX uip) = s0.reasonOf uip := by
    show s.reasonOf uip = s0.reasonOf uip; rw [h.af.reasonOf]
  unfold resolveReason
  simp only
  rw [eR] at hdec
  have hndec : s0.reasonOf uip ≠ DECISION_REASON := fun e => hdec (by rw [e]; rfl)
  have hpre : ∀ x, s0.Ante uip x → PreA s0 L t x := by
    intro x hx
    refine ⟨hx.1, by rw [← hL]; exact hx.2.1, fun hxL => ?_⟩
    obtain ⟨q, hq, hqx⟩ := hb.ante_before hp hx (by omega)
    exact ⟨q, by omega, hqx⟩
  split
  · rename_i hbin
    rw [eB] at hbin
    rw [eR]
    refine ⟨?_, fun _ => ?_, fun e => by rw [hbin] at e; exact absurd e (by simp)⟩
    · rcases hra with ⟨_, e⟩ | ⟨b1, b3, _⟩ | ⟨b1, _⟩
      · exact absurd e hndec
      · have := (DCnt.analyze hb h hc b3.1).1
        generalize s.analyzeLiteral (s0.reasonOf uip) = R at this ⊢
        obtain ⟨b, s'⟩ := R
        simp only at this ⊢
        have e : (unres + if b = true then 1 else 0) = (if b = true then unres + 1 else unres) := by
          split <;> rfl
        rw [e] at this; exact this
      · rw [b1] at hbin; exact absurd hbin (by simp)
    · obtain ⟨c1, _⟩ := analyzeLiteral_counters s (s0.reasonOf uip)
      generalize s.analyzeLiteral (s0.reasonOf uip) = R at c1 ⊢
      obtain ⟨b, s'⟩ := R
      simp only at c1 ⊢
      rw [c1]
      split
      · rw [UInt32.toNat_add]; simp; omega
      · simp
  · rename_i hbin
    rw [eB] at hbin
    rw [eR]
    rcases hra with ⟨_, e⟩ | ⟨b1, _⟩ | ⟨b1, b2, bd, b4, _⟩
    · exact absurd e hndec
    · rw [b1] at hbin; exact absurd hbin (by simp)
    generalize hrf : s0.reasonOf uip = ref at b2 bd b4 hndec
    have hr : ref ∈ s0.arena.chain 0 s0.arena.sizeWards := b2
    have hsz : (s.arena.size ref).toNat = (s0.arena.size ref).toNat := by rw [h.af.arena.size ref hr]
    rw [hsz]
    have spec := analyzeReasonLits_cnt hb ref hr uip (s0.arena.size ref).toNat (Nat.le_refl _)
      (fun k hk hne => hpre _ (b4 _ (lit_mem_litsL _ _ _ hk) hne)) s 0 unres h hc
    generalize s.analyzeReasonLits ref uip 0 (s0.arena.size ref).toNat unres = R at spec ⊢
    obtain ⟨u, s'⟩ := R
    simp only at spec ⊢
    obtain ⟨c1, c2⟩ := spec
    refine ⟨c1.markUsed ref, fun e => absurd e hbin, fun _ => ?_⟩
    rw [(markClauseAsUsed_sizes s' ref).1, c2]

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

theorem SInvA.trail_le {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SInvA Φ s) :
    s.trailL.length ≤ s.vars.toNat := by
  have hnd := h.rsizes.nodup
  have := nodup_length_le s.vars.toNat ((s.trailL.map IDX).map UInt32.toNat)
    (List.Pairwise.map UInt32.toNat (fun a b hab e => hab (UInt32.toNat_inj.mp e)) hnd)
    (by
      intro x hx
      simp only [List.map_map, List.mem_map, Function.comp] at hx
      obtain ⟨l, hl, rfl⟩ := hx
      exact h.rsizes.valid (h.core.trailTrue l hl))
  simpa using this

/-- The non-root literals of the reason of `uip` other than `uip`. -/
def antL (s0 : Solver) (uip : Lit) : List Lit :=
  (s0.clauseL (s0.reasonOf uip)).filter (fun x => x != uip && s0.lvl x != 0)

theorem nrc_eq_length (s0 : Solver) (uip : Lit) :
    nrc s0 (s0.reasonOf uip) uip 0 (s0.arena.size (s0.reasonOf uip)).toNat = (antL s0 uip).length := by
  unfold nrc antL clauseL
  rw [Nat.sub_zero, ← List.range_eq_range', List.filter_map, List.length_map]
  rfl

theorem length_tail_le {Φ : (Nat → Bool) → Prop} {s0 : Solver} {L : Nat} (hb : DBase Φ s0 L)
    {s : Solver} {t u : Nat} (h : DInv s0 L s t u) (hc : (s.clause.view.drop 1).Nodup) :
    (s.clause.view.drop 1).length ≤ s0.trailL.length := by
  have hnd : ((s.clause.view.drop 1).map NOT).Nodup :=
    List.Pairwise.map NOT (fun a b hab e => hab (NOT_inj e)) hc
  have := List.Nodup.length_le_of_subset hnd (fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨t1, t2, _, _⟩ := h.tail x hx
    exact hb.true_on_trail t1 t2)
  simpa using this

theorem pendCount_le (s0 s : Solver) (L p : Nat) : pendCount s0 s L p ≤ p := by
  unfold pendCount
  exact Nat.le_trans List.countP_le_length (List.length_take_le _ _)

/-- The state at the strengthening check (after resolving `uip` at trail position `p`). -/
structure OPoint (s0 : Solver) (L : Nat) (s3 : Solver) (uip : Lit) (p u : Nat) : Prop where
  dinv : DInv s0 L s3 p u
  upos : 1 ≤ u
  pos : s0.trailL[p]? = some uip
  lvl : s0.lvl uip = L
  bin : s0.binOf uip = false
  live : s0.LiveRef (s0.reasonOf uip)
  watch : uip ∈ (s0.clauseL (s0.reasonOf uip)).take 2
  ante : ∀ x ∈ s0.clauseL (s0.reasonOf uip), x ≠ uip → s0.Ante uip x
  aSize : s3.antecedentSize.toNat = (antL s0 uip).length + 1
  rSize : s3.resolventSize.toNat = (resolventL s0 s3 L p).length
  big : 2 ≤ (antL s0 uip).length
  eq : ∀ x, x ∈ resolventL s0 s3 L p ↔ x ∈ antL s0 uip

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

theorem clauseL_length_bound {s : Solver} (hW : s.WatchStruct) {r : Ref} (hl : s.LiveRef r) :
    (s.clauseL r).length < 2 ^ 31 := by
  obtain ⟨_, hnd, _, _, _, _, hv⟩ := hW.live r hl
  have := nodup_length_le (2 * s.vars.toNat) ((s.clauseL r).map UInt32.toNat)
    (List.Pairwise.map UInt32.toNat (fun a b hab e => hab (UInt32.toNat_inj.mp e)) hnd)
    (by
      intro x hx; simp only [List.mem_map] at hx; obtain ⟨l, hl', rfl⟩ := hx
      have := hv l hl'; unfold ValidLit at this; rw [IDX_toNat] at this; omega)
  have := hW.varsBound
  rw [List.length_map] at *; omega

theorem antL_nodup {Φ : (Nat → Bool) → Prop} {s0 : Solver} (hs : SInvA Φ s0) {uip : Lit}
    (hl : s0.LiveRef (s0.reasonOf uip)) : (antL s0 uip).Nodup :=
  (hs.ws.live _ hl).2.1.filter _

theorem DCnt.ante {s : Solver} {u : Nat} (h : DCnt s u) (a : UInt32) : DCnt { s with antecedentSize := a } u := h

/-- The facts at the strengthening check. -/
theorem otfs_point {Φ : (Nat → Bool) → Prop} {s0 : Solver} {L : Nat} (hb : DBase Φ s0 L)
    {s : Solver} {t unres : Nat} (h : DInv s0 L s t unres) (hc : DCnt s unres) (hu : 2 ≤ unres)
    {uip : Lit} {p : Nat} (hpt : p < t) (hp : s0.trailL[p]? = some uip)
    (hana : s.isAnalyzed (IDX uip) = true ∧ s0.lvl uip = L)
    (hgap : ∀ q, p < q → q < t → ∀ l, s0.trailL[q]? = some l → anaP s0 s L l = false)
    (hdec : ¬ (s.reasonIdx (IDX uip) == DECISION_REASON) = true) (hRA : s0.ReasonAt uip)
    {u2 : Nat} {s2 : Solver} (hR : ({ s with antecedentSize := 1 } : Solver).resolveReason uip unres = (u2, s2))
    (ha2 : 2 < s2.antecedentSize) (hra : s2.resolventSize - 1 < s2.antecedentSize) :
    OPoint s0 L { s2 with resolventSize := s2.resolventSize - 1 } uip p (u2 - 1) ∧
    (∀ i, s.isAnalyzed i = true → s2.isAnalyzed i = true) ∧
    (∀ i, s2.isAnalyzed i = true → s.isAnalyzed i = true ∨ ∃ x, s0.Ante uip x ∧ i = IDX x) := by
  have h1i : DInv s0 L { s with antecedentSize := 1 } t unres := h.ante 1
  have hc1 : DCnt { s with antecedentSize := 1 } unres := hc.ante 1
  have spec := resolveReason_spec hb h1i hp hpt hana.2 hdec
  have cnt := resolveReason_cnt hb h1i hc1 hp hpt hana.2 hdec
  rw [hR] at spec cnt
  simp only at spec cnt
  obtain ⟨r1, r2, r3, r4, r5⟩ := spec
  obtain ⟨k1, k2, k3⟩ := cnt
  -- no analyzed conflict-level literal strictly between `p` and `t`
  have hgap2 : ∀ q, p < q → q < t → ∀ l, s0.trailL[q]? = some l → anaP s0 s2 L l = false := by
    intro q hq1 hq2 l hl
    have hg := hgap q hq1 hq2 l hl
    unfold anaP at hg ⊢
    cases hlv : (s0.lvl l == L)
    · simp
    · rw [hlv] at hg
      have hna : s.isAnalyzed (IDX l) = false := by simpa using hg
      cases h2 : s2.isAnalyzed (IDX l)
      · rfl
      · exfalso
        rcases r5 _ h2 with h3 | ⟨x, hx, hxe⟩
        · have : s.isAnalyzed (IDX l) = true := h3
          rw [hna] at this; exact absurd this (by simp)
        · obtain ⟨y, hy, hf, hl0⟩ := r1.anaAssigned _ h2
          have hyx := hb.false_same_var hx.1 hf (by rw [hy, hxe])
          subst hyx
          obtain ⟨q', hq', hq'x⟩ := hb.ante_before hp hx hl0
          have hlx : l = NOT y := by
            apply hb.idx_unique (List.mem_of_getElem? hl) (List.mem_of_getElem? hq'x)
            rw [IDX_NOT, hy, hxe]
          subst hlx
          have := nodup_pos_unique hb.trail_nodup hl hq'x
          omega
  have hana2 : s2.isAnalyzed (IDX uip) = true := r4 _ hana.1
  have hD : DInv s0 L s2 p (u2 - 1) := r1.switch hb hpt hp r3 hana.2 hana2 hgap2
  have hD3 := hD.resol (s2.resolventSize - 1)
  have ha2' : 2 < s2.antecedentSize.toNat := UInt32.lt_iff_toNat_lt.mp ha2
  -- the reason is large
  have hbin : s0.binOf uip = false := by
    cases e : s0.binOf uip
    · rfl
    · have := k2 e; simp at this; omega
  have eR : s.reasonIdx (IDX uip) = s0.reasonOf uip := by
    show s.reasonOf uip = s0.reasonOf uip; rw [h.af.reasonOf]
  rw [eR] at hdec
  obtain ⟨hlive, hwatch, hante⟩ : s0.LiveRef (s0.reasonOf uip) ∧ uip ∈ (s0.clauseL (s0.reasonOf uip)).take 2 ∧
      ∀ x ∈ s0.clauseL (s0.reasonOf uip), x ≠ uip → s0.Ante uip x := by
    rcases hRA with ⟨_, e⟩ | ⟨b1, _⟩ | ⟨_, b2, b3, b4, _⟩
    · exact absurd (by rw [e]; rfl) hdec
    · rw [hbin] at b1; exact absurd b1 (by simp)
    · exact ⟨b2, b3, b4⟩
  have hA := k3 hbin
  rw [nrc_eq_length] at hA
  have hAlen : (antL s0 uip).length < 2 ^ 31 :=
    Nat.lt_of_le_of_lt (List.length_filter_le _ _) (clauseL_length_bound hb.inv.ws hlive)
  have haN : s2.antecedentSize.toNat = (antL s0 uip).length + 1 := by
    rw [hA, UInt32.toNat_add]; simp; omega
  -- the resolvent size
  have htl := length_tail_le hb hD k1.2
  have htr := hb.inv.trail_le
  have hvb := hb.inv.ws.varsBound
  have hu2 : 2 ≤ u2 := Nat.le_trans hu r2
  have hpc : u2 - 1 = pendCount s0 s2 L p := hD.count
  have hpcle := pendCount_le s0 s2 L p
  have hpl : p < s0.trailL.length := by have := h.tle; omega
  have hrN : (s2.resolventSize - 1).toNat = (s2.clause.view.drop 1).length + (u2 - 1) := by
    rw [k1.1]
    have hlt : (s2.clause.view.drop 1).length + u2 < 2 ^ 32 := by omega
    have hx : (UInt32.ofNat ((s2.clause.view.drop 1).length + u2)).toNat =
        (s2.clause.view.drop 1).length + u2 := UInt32.toNat_ofNat_of_lt hlt
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, hx]; simp; omega), hx]
    simp; omega
  have hK : (resolventL s0 { s2 with resolventSize := s2.resolventSize - 1 } L p).length =
      (s2.clause.view.drop 1).length + (u2 - 1) := by
    unfold resolventL; rw [List.length_append, length_pendL, hpc]; rfl
  have hra' : (s2.resolventSize - 1).toNat < s2.antecedentSize.toNat := UInt32.lt_iff_toNat_lt.mp hra
  -- the antecedents are in the resolvent
  have hsubA : ∀ x ∈ antL s0 uip, x ∈ resolventL s0 { s2 with resolventSize := s2.resolventSize - 1 } L p := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hx2
    have hax := hante x hx1 hx2.1
    obtain ⟨A', hA', hA''⟩ := r3
    have hxA' : x ∈ A' := by
      rcases hA'.2.2 with ⟨b1, _⟩ | ⟨_, _, _, _, hiff⟩
      · rw [hbin] at b1; exact absurd b1 (by simp)
      · exact (hiff x).mpr ⟨hx1, hx2.1⟩
    have hxa : s2.isAnalyzed (IDX x) = true := by
      rcases hA'' x hxA' with h0 | h0
      · exact absurd h0 hx2.2
      · exact h0
    have hxl : 0 < s0.lvl x := Nat.pos_of_ne_zero hx2.2
    obtain ⟨a1, _⟩ := hD.ana x hax.1 hxl hxa
    rcases Nat.lt_or_ge (s0.lvl x) L with hlt | hge
    · exact List.mem_append_left _ (a1 hlt)
    · have hxL : s0.lvl x = L := by have := hax.2.1; rw [hana.2] at this; omega
      obtain ⟨q, hq, hqx⟩ := hb.ante_before hp hax hxl
      refine List.mem_append_right _ (mem_pendL.mpr ⟨?_, ?_⟩)
      · rw [List.mem_iff_getElem?]; exact ⟨q, by rw [List.getElem?_take]; simp [hq, hqx]⟩
      · unfold anaP; rw [IDX_NOT]
        show s2.isAnalyzed (IDX x) && (s0.lvl (NOT x) == L) = true
        rw [hxa, hb.inv.core.lvlVar, hxL]; simp
  have hAnd := antL_nodup hb.inv hlive
  refine ⟨⟨hD3, by omega, hp, hana.2, hbin, hlive, hwatch, hante, haN, by rw [hrN, hK], by omega,
    fun x => ⟨fun hx => subset_of_count hAnd hsubA (by rw [hK]; omega) x hx, fun hx => hsubA x hx⟩⟩,
    fun i hi => r4 i hi, r5⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-- The conflict as a list. -/
def confL (s0 : Solver) (c : CRef) : List Lit := (List.range (s0.crefSize c)).map (s0.crefLit c)

/-- Analyzed conflict-level literals are before trail position `P`. -/
def DPos (s0 : Solver) (L : Nat) (s : Solver) (P : Nat) : Prop :=
  ∀ y, s0.IsFalse y → s0.lvl y = L → s.isAnalyzed (IDX y) = true → ∃ q < P, s0.trailL[q]? = some (NOT y)

/-- The strengthening branch of a deduction round (after the check). -/
def otfsTail (s : Solver) (conflict : CRef) (conflictSize resolved : Nat) (uip : Lit) : Option CRef × Solver :=
  let (res, s) := s.onTheFlyStrengthen (s.reasonIdx (IDX uip)) uip
  let s :=
    if resolved == 1 && s.resolventSize.toNat < conflictSize then
      match conflict with
      | .large d => s.onTheFlySubsume res d
      | .binConflict => s
    else s
  (some res, s)

/-- The outcome of the deduction loop with on-the-fly strengthening. -/
def DOutO (s0 : Solver) (L : Nat) (c : CRef) (cs : Nat) (P : Nat) (s : Solver) (r : Option CRef × Solver) : Prop :=
  (r.1 = none ∧ (r.2.overflowed = true ∨ (DFinal s0 L r.2 ∧ ∀ i, s.isAnalyzed i = true → r.2.isAnalyzed i = true))) ∨
  (∃ s3 uip p u rr, OPoint s0 L s3 uip p u ∧ p < P ∧ (∀ i, s.isAnalyzed i = true → s3.isAnalyzed i = true) ∧
    (rr = 1 → s3.resolventSize.toNat < cs → ∀ x ∈ antL s0 uip, x ∈ confL s0 c) ∧
    r = otfsTail s3 c cs rr uip)

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

theorem DBase.lvl_le {Φ : (Nat → Bool) → Prop} {s0 : Solver} {L : Nat} (hb : DBase Φ s0 L) {y : Lit}
    (hf : s0.IsFalse y) : s0.lvl y ≤ L := by
  have := hb.inv.levelOK.trueLe (NOT y) (by
    have := (hb.inv.core.valCons (NOT y)).1; rw [NOT_NOT] at this; exact this.mpr hf)
  rw [hb.inv.core.lvlVar, hb.level] at this; exact this

theorem DBase.not_uip_false {Φ : (Nat → Bool) → Prop} {s0 : Solver} {L : Nat} (hb : DBase Φ s0 L) {uip : Lit}
    (ht : s0.IsTrue uip) : s0.IsFalse (NOT uip) := by
  have := (hb.inv.core.valCons uip).1; exact this.mp ht

/-- In the first round, a strengthened clause smaller than the conflict is contained in it. -/
theorem first_sub {Φ : (Nat → Bool) → Prop} {s0 : Solver} {L : Nat} (hb : DBase Φ s0 L) {c : CRef} {cs : Nat}
    (hcs : cs = ((confL s0 c).filter (fun x => s0.lvl x != 0)).length) (hcnd : (confL s0 c).Nodup)
    (hcf : ∀ x ∈ confL s0 c, s0.IsFalse x)
    {s : Solver} (honly : ∀ i, s.isAnalyzed i = true → ∃ x ∈ confL s0 c, i = IDX x)
    (hcov : ∀ x ∈ confL s0 c, s0.lvl x = 0 ∨ s.isAnalyzed (IDX x) = true)
    {uip : Lit} {p : Nat} (hp : s0.trailL[p]? = some uip) (hana : s.isAnalyzed (IDX uip) = true ∧ s0.lvl uip = L)
    (hgap : ∀ q, p < q → q < s0.trailL.length → ∀ l, s0.trailL[q]? = some l → anaP s0 s L l = false)
    {s3 : Solver} {u : Nat} (hO : OPoint s0 L s3 uip p u) (hmono : ∀ i, s.isAnalyzed i = true → s3.isAnalyzed i = true)
    (hlt : s3.resolventSize.toNat < cs) : ∀ x ∈ antL s0 uip, x ∈ confL s0 c := by
  have huT : s0.IsTrue uip := hb.inv.core.trailTrue _ (List.mem_of_getElem? hp)
  have hnu : s0.IsFalse (NOT uip) := hb.not_uip_false huT
  have hpos := hb.pos
  -- `NOT uip` is a conflict literal
  have hnuc : NOT uip ∈ confL s0 c := by
    obtain ⟨x, hx, hxi⟩ := honly _ hana.1
    have := hb.false_same_var hnu (hcf x hx) (by rw [IDX_NOT]; exact hxi.symm)
    rw [← this]; exact hx
  generalize hN : (confL s0 c).filter (fun x => s0.lvl x != 0) = N at hcs
  have hNnd : N.Nodup := by rw [← hN]; exact hcnd.filter _
  have hnuN : NOT uip ∈ N := by
    rw [← hN]; refine List.mem_filter.mpr ⟨hnuc, ?_⟩
    rw [hb.inv.core.lvlVar, hana.2]; simp; omega
  have hC'nd : (N.erase (NOT uip)).Nodup := hNnd.erase _
  have hC'len : (N.erase (NOT uip)).length = cs - 1 := by rw [List.length_erase_of_mem hnuN, hcs]
  -- the conflict without `NOT uip` is in the resolvent
  have hsub : ∀ x ∈ N.erase (NOT uip), x ∈ resolventL s0 s3 L p := by
    intro x hx
    obtain ⟨hxne, hxN⟩ := (List.Nodup.mem_erase_iff hNnd).mp hx
    rw [← hN] at hxN
    obtain ⟨hxc, hxl⟩ := List.mem_filter.mp hxN
    have hxl' : s0.lvl x ≠ 0 := by simpa using hxl
    have hf := hcf x hxc
    have hax : s.isAnalyzed (IDX x) = true := (hcov x hxc).resolve_left hxl'
    have hax3 := hmono _ hax
    have hxpos : 0 < s0.lvl x := Nat.pos_of_ne_zero hxl'
    obtain ⟨a1, _⟩ := hO.dinv.ana x hf hxpos hax3
    rcases Nat.lt_or_ge (s0.lvl x) L with hlt' | hge
    · exact List.mem_append_left _ (a1 hlt')
    · have hxL : s0.lvl x = L := by have := hb.lvl_le hf; omega
      obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp (hb.true_on_trail hf hxpos)
      have hql : q < s0.trailL.length := (List.getElem?_eq_some_iff.mp hq).1
      have hanaq : anaP s0 s L (NOT x) = true := by
        unfold anaP; rw [IDX_NOT, hax, hb.inv.core.lvlVar, hxL]; simp
      rcases Nat.lt_trichotomy q p with hqp | hqp | hqp
      · refine List.mem_append_right _ (mem_pendL.mpr ⟨?_, ?_⟩)
        · rw [List.mem_iff_getElem?]; exact ⟨q, by rw [List.getElem?_take]; simp [hqp, hq]⟩
        · unfold anaP; rw [IDX_NOT, hax3, hb.inv.core.lvlVar, hxL]; simp
      · subst hqp; rw [hp] at hq
        have : x = NOT uip := by rw [Option.some.inj hq, NOT_NOT]
        exact absurd this hxne
      · rw [hgap q hqp hql _ hq] at hanaq; exact absurd hanaq (by simp)
  have hKle : (resolventL s0 s3 L p).length ≤ (N.erase (NOT uip)).length := by
    rw [hC'len, ← hO.rSize]; omega
  have hK := subset_of_count hC'nd hsub hKle
  intro x hx
  have hxK := (hO.eq x).mpr hx
  have hxC := hK x hxK
  have hxN := ((List.Nodup.mem_erase_iff hNnd).mp hxC).2
  rw [← hN] at hxN
  exact (List.mem_filter.mp hxN).1

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-- Resolving `uip`: the invariants for the next round. -/
theorem round_next {Φ : (Nat → Bool) → Prop} {s0 : Solver} {L : Nat} (hb : DBase Φ s0 L)
    {s : Solver} {t unres : Nat} (h : DInv s0 L s t unres) (hc : DCnt s unres) (hu : 2 ≤ unres)
    {uip : Lit} {p : Nat} (hpt : p < t) (hp : s0.trailL[p]? = some uip)
    (hana : s.isAnalyzed (IDX uip) = true ∧ s0.lvl uip = L)
    (hgap : ∀ q, p < q → q < t → ∀ l, s0.trailL[q]? = some l → anaP s0 s L l = false)
    (hdec : ¬ (s.reasonIdx (IDX uip) == DECISION_REASON) = true)
    {u2 : Nat} {s2 : Solver} (hR : ({ s with antecedentSize := 1 } : Solver).resolveReason uip unres = (u2, s2)) :
    DInv s0 L s2 p (u2 - 1) ∧ DCnt { s2 with resolventSize := s2.resolventSize - 1 } (u2 - 1) ∧ 2 ≤ u2 ∧
    (∀ i, s.isAnalyzed i = true → s2.isAnalyzed i = true) ∧
    (∀ i, s2.isAnalyzed i = true → s.isAnalyzed i = true ∨ ∃ x, s0.Ante uip x ∧ i = IDX x) := by
  have h1i : DInv s0 L { s with antecedentSize := 1 } t unres := h.ante 1
  have hc1 : DCnt { s with antecedentSize := 1 } unres := hc.ante 1
  have spec := resolveReason_spec hb h1i hp hpt hana.2 hdec
  have cnt := resolveReason_cnt hb h1i hc1 hp hpt hana.2 hdec
  rw [hR] at spec cnt
  simp only at spec cnt
  obtain ⟨r1, r2, r3, r4, r5⟩ := spec
  obtain ⟨k1, _, _⟩ := cnt
  have hgap2 : ∀ q, p < q → q < t → ∀ l, s0.trailL[q]? = some l → anaP s0 s2 L l = false := by
    intro q hq1 hq2 l hl
    have hg := hgap q hq1 hq2 l hl
    unfold anaP at hg ⊢
    cases hlv : (s0.lvl l == L)
    · simp
    · rw [hlv] at hg
      have hna : s.isAnalyzed (IDX l) = false := by simpa using hg
      cases h2 : s2.isAnalyzed (IDX l)
      · rfl
      · exfalso
        rcases r5 _ h2 with h3 | ⟨x, hx, hxe⟩
        · have : s.isAnalyzed (IDX l) = true := h3
          rw [hna] at this; exact absurd this (by simp)
        · obtain ⟨y, hy, hf, hl0⟩ := r1.anaAssigned _ h2
          have hyx := hb.false_same_var hx.1 hf (by rw [hy, hxe])
          subst hyx
          obtain ⟨q', hq', hq'x⟩ := hb.ante_before hp hx hl0
          have hlx : l = NOT y := by
            apply hb.idx_unique (List.mem_of_getElem? hl) (List.mem_of_getElem? hq'x)
            rw [IDX_NOT, hy, hxe]
          subst hlx
          have := nodup_pos_unique hb.trail_nodup hl hq'x
          omega
  have hD : DInv s0 L s2 p (u2 - 1) := r1.switch hb hpt hp r3 hana.2 (r4 _ hana.1) hgap2
  have hu2 : 2 ≤ u2 := Nat.le_trans hu r2
  have htl := length_tail_le hb r1 k1.2
  have htr := hb.inv.trail_le
  have hvb := hb.inv.ws.varsBound
  have hpcle := pendCount_le s0 s2 L t
  have hc2 : u2 = pendCount s0 s2 L t := r1.count
  have htle := r1.tle
  refine ⟨hD, ⟨?_, k1.2⟩, hu2, r4, r5⟩
  show s2.resolventSize - 1 = UInt32.ofNat ((s2.clause.view.drop 1).length + (u2 - 1))
  rw [k1.1, show (s2.clause.view.drop 1).length + u2 = ((s2.clause.view.drop 1).length + (u2 - 1)) + 1 by omega,
    ← u32_ofNat_succ, UInt32.add_sub_cancel]

/-- The position bound carries over to the next round. -/
theorem DPos.next {Φ : (Nat → Bool) → Prop} {s0 : Solver} {L : Nat} (hb : DBase Φ s0 L) {s s2 : Solver} {P : Nat}
    (hd : DPos s0 L s P) {uip : Lit} {p : Nat} (hp : s0.trailL[p]? = some uip) (hpP : p < P)
    (hnew : ∀ i, s2.isAnalyzed i = true → s.isAnalyzed i = true ∨ ∃ x, s0.Ante uip x ∧ i = IDX x) :
    DPos s0 L s2 P := by
  intro y hf hl ha
  rcases hnew _ ha with h | ⟨x, hx, hxe⟩
  · exact hd y hf hl h
  · have hyx := hb.false_same_var hx.1 hf hxe
    subst hyx
    obtain ⟨q, hq, hqx⟩ := hb.ante_before hp hx (by rw [hl]; exact hb.pos)
    exact ⟨q, by omega, hqx⟩

/-- The resolved literal is before `P`, so it has a strict reason. -/
theorem uip_strict {Φ : (Nat → Bool) → Prop} {s0 : Solver} {L : Nat} (hb : DBase Φ s0 L) {s : Solver} {P : Nat}
    (hd : DPos s0 L s P) (hP : ∀ l, s0.IsTrue l → 0 < s0.lvl l → ¬ s0.ReasonAt l → ∀ q, s0.trailL[q]? = some l → P ≤ q)
    {uip : Lit} {p : Nat} (hp : s0.trailL[p]? = some uip) (hana : s.isAnalyzed (IDX uip) = true ∧ s0.lvl uip = L) :
    p < P ∧ s0.ReasonAt uip := by
  have huT : s0.IsTrue uip := hb.inv.core.trailTrue _ (List.mem_of_getElem? hp)
  have hnu : s0.IsFalse (NOT uip) := hb.not_uip_false huT
  obtain ⟨q, hq, hqu⟩ := hd (NOT uip) hnu (by rw [hb.inv.core.lvlVar, hana.2]) (by rw [IDX_NOT]; exact hana.1)
  rw [NOT_NOT] at hqu
  have e := nodup_pos_unique hb.trail_nodup hqu hp
  subst e
  refine ⟨hq, Classical.byContradiction fun hn => ?_⟩
  have := hP uip huT (by rw [hana.2]; exact hb.pos) hn q hp
  omega

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

theorem deduceLoop_specO {Φ : (Nat → Bool) → Prop} {s0 : Solver} {L : Nat} (hb : DBase Φ s0 L)
    (conflict : CRef) (otfs : Bool) (cs P : Nat)
    (hP : ∀ l, s0.IsTrue l → 0 < s0.lvl l → ¬ s0.ReasonAt l → ∀ q, s0.trailL[q]? = some l → P ≤ q)
    (hcs : cs = ((confL s0 conflict).filter (fun x => s0.lvl x != 0)).length) (hcnd : (confL s0 conflict).Nodup)
    (hcf : ∀ x ∈ confL s0 conflict, s0.IsFalse x) :
    ∀ t (s : Solver) (unres resolved : Nat), DInv s0 L s t unres → DCnt s unres → 1 ≤ unres →
    DPos s0 L s P → (∀ x ∈ confL s0 conflict, s0.lvl x = 0 ∨ s.isAnalyzed (IDX x) = true) →
    (resolved = 0 → t = s0.trailL.length ∧ ∀ i, s.isAnalyzed i = true → ∃ x ∈ confL s0 conflict, i = IDX x) →
    DOutO s0 L conflict cs P s (s.deduceLoop conflict otfs cs unres resolved t) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro s unres resolved h hc hu hd hcov hfirst
    rw [deduceLoop_pos _ _ _ _ _ _ _ (h.t_ne hu)]
    unfold deduceRound
    have hfu := findUip_spec hb s h.af t h.tle (by rw [← h.count]; exact hu)
    generalize s.findUip t = r at hfu ⊢
    obtain ⟨uip, p⟩ := r
    obtain ⟨hpt, hp, hana, hcnt, hgap⟩ := hfu
    simp only at hpt hp hana hcnt hgap ⊢
    have huip : s.isAnalyzed (IDX uip) = true ∧ s0.lvl uip = L := by
      unfold anaP at hana; simp at hana; exact hana
    have huT : s0.IsTrue uip := hb.inv.core.trailTrue _ (List.mem_of_getElem? hp)
    split
    · -- the first UIP
      rename_i h1
      have h1' : unres = 1 := by simpa using h1
      subst h1'
      refine Or.inl ⟨rfl, Or.inr ⟨⟨AF.trans_left h.af af_rfl, ⟨uip, ?_, huT, huip.2, huip.1⟩, ?_, ?_,
        h.others, h.list, fun y hy => by rw [view_set_drop_one] at hy; exact h.cin y hy⟩, fun i hi => hi⟩⟩
      · rw [U32Vec.view_set!]
        have : 0 < s.clause.view.length := by have := h.csize; simp; omega
        rw [List.getElem?_set_self this]
      · intro y hy; rw [view_set_drop_one] at hy; exact h.tail y hy
      · exact derive_final hb h hpt hp (by rw [h.count] at hcnt; omega) hgap
    rename_i h1
    have hu2 : 2 ≤ unres := by
      have : unres ≠ 1 := by intro e; apply h1; simp [e]
      omega
    have hdec : ¬ (s.reasonIdx (IDX uip) == DECISION_REASON) = true := by
      have e : s.reasonIdx (IDX uip) = s0.reasonOf uip := by
        show s.reasonOf uip = s0.reasonOf uip; rw [h.af.reasonOf]
      rw [e]
      have := uip_reason hb hp huip.2 (s := s) (by rw [h.count] at hu2; omega)
      simpa using this
    have hUS := uip_strict hb hd hP hp huip
    have hpP := hUS.1
    have hRA := hUS.2
    generalize hR : ({ s with antecedentSize := 1 } : Solver).resolveReason uip unres = R
    obtain ⟨u2, s2⟩ := R
    obtain ⟨n1, n2, n3, n4, n5⟩ := round_next hb h hc hu2 hpt hp huip hgap hdec hR
    simp only
    split
    · -- on-the-fly strengthening
      rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨_, ha2⟩, hra⟩ := hcond
      obtain ⟨O, _, _⟩ := otfs_point hb h hc hu2 hpt hp huip hgap hdec hRA hR ha2 hra
      refine Or.inr ⟨_, uip, p, u2 - 1, resolved + 1, O, hpP, fun i hi => n4 i hi, fun e1 hlt => ?_, rfl⟩
      have hr0 : resolved = 0 := by omega
      obtain ⟨ht, honly⟩ := hfirst hr0
      subst ht
      exact first_sub hb hcs hcnd hcf honly hcov hp huip hgap O (fun i hi => n4 i hi) hlt
    · -- the next round
      have hD3 := n1.resol (s2.resolventSize - 1)
      obtain ⟨o⟩ := (⟨ih p hpt _ (u2 - 1) (resolved + 1) hD3 n2 (by omega)
        (fun y hf hl ha => (hd.next hb hp hpP n5) y hf hl ha)
        (fun x hx => (hcov x hx).imp_right (n4 _)) (fun e => absurd e (by omega))⟩ : Nonempty _)
      rcases o with ⟨o1, o2⟩ | ⟨s3', uip', p', u', rr, O', hp', hm', hs', he'⟩
      · refine Or.inl ⟨o1, ?_⟩
        rcases o2 with o2 | ⟨o2, o3⟩
        · exact Or.inl o2
        · exact Or.inr ⟨o2, fun i hi => o3 i (n4 i hi)⟩
      · exact Or.inr ⟨s3', uip', p', u', rr, O', hp', fun i hi => hm' i (n4 i hi), hs', he'⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-- The number of non-root conflict literals at positions `[i, n)`. -/
def ncc (s0 : Solver) (c : CRef) (i n : Nat) : Nat :=
  ((List.range' i (n - i)).filter (fun k => s0.lvl (s0.crefLit c k) != 0)).length

theorem ncc_succ (s0 : Solver) (c : CRef) {i n : Nat} (hi : i < n) :
    ncc s0 c i n = (if s0.lvl (s0.crefLit c i) ≠ 0 then 1 else 0) + ncc s0 c (i + 1) n := by
  unfold ncc
  rw [show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ, List.filter_cons]
  by_cases h : s0.lvl (s0.crefLit c i) ≠ 0
  · rw [ite_eq_left h, ite_eq_left (by simpa using h)]; simp; omega
  · rw [ite_eq_right h, ite_eq_right (by simpa using h)]; simp

theorem ncc_end (s0 : Solver) (c : CRef) {i n : Nat} (hi : ¬ i < n) : ncc s0 c i n = 0 := by
  unfold ncc; rw [show n - i = 0 by omega]; rfl

theorem ncc_eq_length (s0 : Solver) (c : CRef) :
    ncc s0 c 0 (s0.crefSize c) = ((confL s0 c).filter (fun x => s0.lvl x != 0)).length := by
  unfold ncc confL
  rw [Nat.sub_zero, ← List.range_eq_range', List.filter_map, List.length_map]
  rfl

theorem level'_eq_lvl (s : Solver) (l : Lit) : (s.level' l).toNat = s.lvl l := rfl

/-- The counters through the conflict loop. -/
theorem analyzeConflictLits_cnt {Φ : (Nat → Bool) → Prop} {s0 : Solver} {L : Nat} (hb : DBase Φ s0 L)
    (c : CRef) (hc : ∀ r, c = .large r → r ∈ s0.arena.chain 0 s0.arena.sizeWards) (n : Nat)
    (hn : n ≤ s0.crefSize c) (hpre : ∀ k, k < n → PreA s0 L s0.trailL.length (s0.crefLit c k)) :
    ∀ (s : Solver) (i u cs : Nat), DInv s0 L s s0.trailL.length u → DCnt s u →
    (∀ j, s.isAnalyzed j = true → ∃ k < n, j = IDX (s0.crefLit c k)) →
    let r := s.analyzeConflictLits c i n u cs
    DCnt r.2.2 r.1 ∧ (∀ j, r.2.2.isAnalyzed j = true → ∃ k < n, j = IDX (s0.crefLit c k)) ∧
    r.2.1 = cs + ncc s0 c i n := by
  intro s i u cs
  fun_induction analyzeConflictLits s c i n u cs with
  | case1 s i u cs hi lit cs' bb s2 heq ih =>
    intro h hcn honly
    have hlit : lit = s0.crefLit c i := h.af.crefLit c hc (by omega)
    obtain ⟨p1, p2, p3⟩ := hpre i hi
    rw [← hlit] at p1 p2 p3
    obtain ⟨a1, _, _, a4⟩ := DInv.analyze hb h p1 p2 p3
    obtain ⟨c1, _⟩ := DCnt.analyze hb h hcn p1
    rw [heq] at a1 a4 c1
    simp only at a1 a4 c1
    simp only [dite_eq_ite] at ih
    have e : (u + if bb = true then 1 else 0) = (if bb = true then u + 1 else u) := by split <;> rfl
    rw [e] at a1 c1
    obtain ⟨h1, h2, h3⟩ := ih a1 c1 (fun j hj => by
      rcases a4 j hj with h' | h'
      · exact honly j h'
      · exact ⟨i, hi, by rw [h', hlit]⟩)
    refine ⟨h1, h2, ?_⟩
    rw [h3, ncc_succ s0 c hi]
    have el : s.lvl lit = s0.lvl lit := by rw [h.af.lvl]
    have hcs' : cs' = if s.level' lit != 0 then cs + 1 else cs := rfl
    rw [hcs', ← hlit]
    by_cases hl0 : s0.lvl lit = 0
    · have : (s.level' lit != 0) = false := by
        have : s.level' lit = 0 := by
          apply UInt32.toNat_inj.mp; rw [level'_eq_lvl, el, hl0]; rfl
        rw [this]; rfl
      rw [this]; simp [hl0]
    · have : (s.level' lit != 0) = true := by
        have : s.level' lit ≠ 0 := by
          intro e'; apply hl0; rw [← el, ← level'_eq_lvl, e']; rfl
        simpa using this
      rw [this]; simp [hl0]; omega
  | case2 s i u cs hi =>
    intro h hcn honly
    exact ⟨hcn, honly, by rw [ncc_end s0 c hi]; rfl⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-- Preconditions of the first-UIP deduction (any `otfs`). -/
structure APreO (Φ : (Nat → Bool) → Prop) (s : Solver) (c : CRef) (L : Nat) : Prop where
  base : DBase Φ s L
  conflict : ConflictOK s s c
  clean : ∀ i b, (b = ABits.analyzed ∨ b = ABits.poisoned ∨ b = ABits.removable ∨ b = ABits.shrinkable) →
    s.abit i b = false
  clauseEmpty : s.clause.size = 0
  hasL : ∃ k, k < s.crefSize c ∧ s.lvl (s.crefLit c k) = L
  stp : StaleC s c

theorem APreO.pre {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} {L : Nat} (h : APreO Φ s c L) :
    ∀ k, k < s.crefSize c → PreA s L s.trailL.length (s.crefLit c k) := by
  intro k hk
  have hf := h.conflict.lit_false hk
  have hb := h.base
  refine ⟨hf, hb.lvl_le hf, fun hL => ?_⟩
  have := hb.true_on_trail hf (by rw [hL]; exact hb.pos)
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp this
  exact ⟨p, (List.getElem?_eq_some_iff.mp hp).1, hp⟩

theorem confL_nodup {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInvA Φ s) {c : CRef} (h : ConflictOK s s c) :
    (confL s c).Nodup := by
  cases c with
  | binConflict =>
    obtain ⟨hb, _, _⟩ := h
    obtain ⟨_, _, _, hne⟩ := hs.ws.bin _ _ hb
    show [s.crefLit .binConflict 0, s.crefLit .binConflict 1].Nodup
    simp [crefLit, hne]
  | large r =>
    have : confL s (.large r) = s.clauseL r := rfl
    rw [this]; exact (hs.ws.live r h.1).2.1

theorem mem_confL {s : Solver} {c : CRef} {x : Lit} : x ∈ confL s c ↔ ∃ k < s.crefSize c, s.crefLit c k = x := by
  unfold confL; simp

theorem deduceFirstUip_specO {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} {L : Nat} (h : APreO Φ s c L) :
    ∃ P, StaleP s P ∧
    (((s.deduceFirstUipClause c).1 = none ∧ ((s.deduceFirstUipClause c).2.overflowed = true ∨
      (DFinal s L (s.deduceFirstUipClause c).2 ∧
        ∀ k, k < s.crefSize c → DerFalse s (s.deduceFirstUipClause c).2.clause.view (s.crefLit c k)))) ∨
    (∃ s3 uip p u rr, OPoint s L s3 uip p u ∧ p < P ∧
      (∀ x ∈ confL s c, s.lvl x = 0 ∨ s3.isAnalyzed (IDX x) = true) ∧
      (rr = 1 → s3.resolventSize.toNat < ((confL s c).filter (fun x => s.lvl x != 0)).length →
        ∀ x ∈ antL s uip, x ∈ confL s c) ∧
      s.deduceFirstUipClause c = otfsTail s3 c ((confL s c).filter (fun x => s.lvl x != 0)).length rr uip)) := by
  have hb := h.base
  obtain ⟨P, hP, hcP⟩ := h.stp
  refine ⟨P, hP, ?_⟩
  obtain ⟨f1, c1, a1, l1⟩ := deduce_s1 hb.inv.layout h.conflict
  rw [deduceFirstUip_eq]
  generalize dfuS1 s c = s1 at f1 c1 a1 l1 ⊢
  generalize hs2 : ({ s1 with clause := s1.clause.push INVALID_LIT, antecedentSize := 0, resolventSize := 0 } : Solver) = s2
  have f2 : AF s2 s := by rw [← hs2]; exact AF.trans_left f1 af_rfl
  have c2 : s2.clause = s1.clause.push INVALID_LIT := by rw [← hs2]
  have a2 : ∀ i b, s2.abit i b = s.abit i b := by intro i b; rw [← hs2, ← a1 i b]; rfl
  have hcl : s2.clause.view = [INVALID_LIT] := by
    rw [c2, U32Vec.view_push, c1]
    have : s.clause.view = [] := List.eq_nil_of_length_eq_zero (by simp [h.clauseEmpty])
    rw [this]; rfl
  have hna : ∀ i, s2.isAnalyzed i = false := by
    intro i; show s2.abit i ABits.analyzed = false; rw [a2]; exact h.clean i _ (Or.inl rfl)
  have hD2 : DInv s L s2 s.trailL.length 0 := by
    refine ⟨f2, by rw [c2]; simp, ?_, ?_, ?_, ?_, Nat.le_refl _, ?_, ?_, ?_⟩
    · intro y hy; rw [hcl] at hy; simp at hy
    · intro y _ _ ha; rw [hna] at ha; exact absurd ha (by simp)
    · intro i ha; rw [hna] at ha; exact absurd ha (by simp)
    · unfold pendCount; symm; rw [List.countP_eq_zero]; intro x _; unfold anaP; rw [hna]; simp
    · intro i b hb'; rw [a2]; exact h.clean i b (Or.inr hb')
    · intro i ha; rw [hna] at ha; exact absurd ha (by simp)
    · intro y hy; rw [hcl] at hy; simp at hy
  have hC2 : DCnt s2 0 := by
    refine ⟨?_, by rw [hcl]; simp⟩
    rw [hcl, ← hs2]; rfl
  have hn2 : s2.crefSize c = s.crefSize c := f2.crefSize c h.conflict.chain
  have spec := analyzeConflictLits_spec hb c h.conflict.chain (s.crefSize c) (Nat.le_refl _) h.pre s2 0 0 0 hD2
  have cnt := analyzeConflictLits_cnt hb c h.conflict.chain (s.crefSize c) (Nat.le_refl _) h.pre s2 0 0 0 hD2 hC2
    (fun j hj => by rw [hna] at hj; exact absurd hj (by simp))
  unfold dfuTail
  rw [hn2]
  generalize s2.analyzeConflictLits c 0 (s.crefSize c) 0 0 = R at spec cnt ⊢
  obtain ⟨unres, cs, s3⟩ := R
  simp only at spec cnt ⊢
  obtain ⟨d1, d2, d3⟩ := spec
  obtain ⟨e1, e2, e3⟩ := cnt
  have htr : s3.asg.trail.size = s.trailL.length := by rw [← length_trailL, d1.af.trailL]
  rw [htr]
  have hcs : cs = ((confL s c).filter (fun x => s.lvl x != 0)).length := by
    rw [e3, Nat.zero_add, ncc_eq_length]
  have hcf : ∀ x ∈ confL s c, s.IsFalse x := by
    intro x hx; obtain ⟨k, hk, rfl⟩ := mem_confL.mp hx; exact h.conflict.lit_false hk
  have hcov : ∀ x ∈ confL s c, s.lvl x = 0 ∨ s3.isAnalyzed (IDX x) = true := by
    intro x hx; obtain ⟨k, hk, rfl⟩ := mem_confL.mp hx; exact d2 k (Nat.zero_le _) hk
  have honly : ∀ i, s3.isAnalyzed i = true → ∃ x ∈ confL s c, i = IDX x := by
    intro i hi; obtain ⟨k, hk, he⟩ := e2 i hi; exact ⟨_, mem_confL.mpr ⟨k, hk, rfl⟩, he⟩
  have hdpos : DPos s L s3 P := by
    intro y hf hl ha
    obtain ⟨x, hx, hxe⟩ := honly _ ha
    have hyx := hb.false_same_var (hcf x hx) hf hxe
    subst hyx
    obtain ⟨k, hk, rfl⟩ := mem_confL.mp hx
    exact hcP k hk (by rw [hl]; exact hb.pos) (by rw [hl, hb.level])
  obtain ⟨k, hk, hkL⟩ := h.hasL
  have hu : 1 ≤ unres := by
    rw [d1.count]
    unfold pendCount
    rw [List.take_of_length_le (Nat.le_refl _)]
    have hf := h.conflict.lit_false hk
    have hmem := hb.true_on_trail hf (by rw [hkL]; exact hb.pos)
    rcases d2 k (Nat.zero_le _) hk with h0 | ha
    · rw [hkL] at h0; have := hb.pos; omega
    · apply List.countP_pos_iff.mpr
      refine ⟨_, hmem, ?_⟩
      unfold anaP; rw [IDX_NOT, ha, hb.inv.core.lvlVar, hkL]; simp
  have hO := deduceLoop_specO hb c (s3.options.otfs != 0) cs P hP hcs (confL_nodup hb.inv h.conflict) hcf
    s.trailL.length s3 unres 0 d1 e1 hu hdpos hcov (fun _ => ⟨rfl, honly⟩)
  rcases hO with ⟨o1, o2⟩ | ⟨s4, uip, p, u, rr, O, hpP, hm, hsub, he⟩
  · refine Or.inl ⟨o1, ?_⟩
    rcases o2 with o2 | ⟨o2, o3⟩
    · exact Or.inl o2
    · refine Or.inr ⟨o2, fun k hk => ?_⟩
      rcases d2 k (Nat.zero_le _) hk with h0 | ha
      · exact .root (h.conflict.lit_false hk) h0
      · have hf := h.conflict.lit_false hk
        have hl : 0 < s.lvl (s.crefLit c k) := by
          obtain ⟨y, hy, hfy, hly⟩ := d1.anaAssigned _ ha
          have := hb.false_same_var hf hfy hy; rw [← this]; exact hly
        exact o2.der _ hf hl (o3 _ ha)
  · refine Or.inr ⟨s4, uip, p, u, rr, O, hpP, fun x hx => (hcov x hx).imp_right (hm _), ?_, ?_⟩
    · rw [← hcs]; exact hsub
    · rw [he, hcs]

end Solver
end LeanKissat
