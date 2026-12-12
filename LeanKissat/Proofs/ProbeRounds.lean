import LeanKissat.Proofs.ProbeBackbone

/-!
# The rounds of the backbone computation (`compute_backbone`, backbone.c)

`bbCandLoop_spec`: the candidate loop keeps the temporary-trail invariant `BBI`; the units it
finds are implied and stay on the temporary trail. The rounds return to the root, learn the units
and propagate them (`backboneRounds_spec`); `backbone_ok`: the backbone computation keeps the probing
invariant `PGood`.
-/

namespace LeanKissat
namespace Solver
open Arena

section
variable {Φ : (Nat → Bool) → Prop} {S x : Solver}

theorem backboneBit_cases (l : Lit) : backboneBit l = VarFlags.backbone0 ∨ backboneBit l = VarFlags.backbone1 := by
  unfold backboneBit; split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem bb_mask (w : UInt32) (on : Bool) {b : UInt32} (hb : b = VarFlags.backbone0 ∨ b = VarFlags.backbone1)
    {m : UInt32} (hm : m = VarFlags.active ∨ m = VarFlags.fixed ∨ m = VarFlags.eliminated) :
    ((if on then w ||| b else w &&& ~~~b) &&& m) = (w &&& m) := by
  cases on <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    rcases hb with rfl | rfl <;> rcases hm with rfl | rfl | rfl <;>
    simp only [VarFlags.backbone0, VarFlags.backbone1, VarFlags.active, VarFlags.fixed, VarFlags.eliminated] <;> bv_k

/-- Setting a backbone flag keeps the activity and the fixed/eliminated flags. -/
theorem setVarFlag_bb (s : Solver) (idx : UInt32) (l : Lit) (on : Bool) :
    actF (s.setVarFlag idx (backboneBit l) on).flags = actF s.flags ∧
    fxS (s.setVarFlag idx (backboneBit l) on).flags = fxS s.flags := by
  have hb := backboneBit_cases l
  constructor
  · funext v
    unfold actF
    simp only [setVarFlag, varFlags]
    rw [U32Vec.get!_set!]
    split
    · rename_i h; rw [h.1, bb_mask _ on hb (Or.inl rfl)]
    · rfl
  · unfold fxS fxK fixF elimF
    simp only [setVarFlag, varFlags, U32Vec.size_set!, Prod.mk.injEq, and_true]
    funext v
    rw [U32Vec.get!_set!]
    split
    · rename_i h; rw [h.1, bb_mask _ on hb (Or.inr (Or.inl rfl)), bb_mask _ on hb (Or.inr (Or.inr rfl))]
    · rfl

theorem BBI.setFlag (h : BBI Φ S x) (idx : UInt32) (l : Lit) (on : Bool) :
    BBI Φ S (x.setVarFlag idx (backboneBit l) on) := by
  obtain ⟨ha, hf⟩ := setVarFlag_bb x idx l on
  exact ⟨h.strip, h.vals, h.vsize, h.lsize, h.rsize, h.bsize, h.bbin, h.bclean, by rw [ha]; exact h.act,
    by rw [hf]; exact h.fx, h.nodup, h.valid, h.unas, h.nv, h.rsn, h.prop, h.lkeep, h.rkeep, h.aempty⟩

theorem mem_extract_toList {a : Array Lit} {i j : Nat} {c : Lit} (h : c ∈ (a.extract i j).toList) : c ∈ a.toList := by
  rw [Array.toList_extract] at h
  simp [List.extract] at h
  exact List.mem_of_mem_drop (List.mem_of_mem_take h)

/-- The candidates: valid literals of variables that are not never-activated. -/
def CandOK (S : Solver) (cands : Array Lit) : Prop :=
  ∀ c ∈ cands.toList, S.ValidLit c ∧ nvF S.flags S.asg (IDX c).toNat = false

theorem CandOK.push {S : Solver} {a : Array Lit} (h : CandOK S a) {c : Lit}
    (hc : S.ValidLit c ∧ nvF S.flags S.asg (IDX c).toNat = false) : CandOK S (a.push c) := by
  intro d hd
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd
  rcases hd with hd | rfl
  · exact h d hd
  · exact hc

theorem CandOK.append_extract {S : Solver} {a b : Array Lit} (ha : CandOK S a) (hb : CandOK S b) (i j : Nat) :
    CandOK S (a ++ b.extract i j) := by
  intro d hd
  simp only [Array.toList_append, List.mem_append] at hd
  rcases hd with hd | hd
  · exact ha d hd
  · exact hb d (mem_extract_toList hd)

/-- The units found so far are implied, one per failed literal; those of the current round (from
  position `u0`) are on the temporary trail. -/
structure UnI (Φ : (Nat → Bool) → Prop) (x : Solver) (u0 : Nat) (units : Array Lit) (failed : Nat) : Prop where
  imp : ∀ u ∈ units.toList, Implied Φ [u]
  cnt : failed = units.size
  le : u0 ≤ units.size
  cur : ∀ (k : Nat) (hk : k < units.size), u0 ≤ k → units[k] ∈ x.trailL
  nd : ∀ (j k : Nat) (hj : j < units.size) (hk : k < units.size), u0 ≤ j → u0 ≤ k → j ≠ k →
    IDX units[j] ≠ IDX units[k]

theorem UnI.mono {u0 : Nat} {units : Array Lit} {failed : Nat} {x' : Solver} (h : UnI Φ x u0 units failed)
    (ht : ∀ y ∈ x.trailL, y ∈ x'.trailL) : UnI Φ x' u0 units failed :=
  ⟨h.imp, h.cnt, h.le, fun k hk hk0 => ht _ (h.cur k hk hk0), h.nd⟩

theorem UnI.push {u0 : Nat} {units : Array Lit} {failed : Nat} (h : UnI Φ x u0 units failed) {u : Lit}
    (hu : Implied Φ [u]) (hm : u ∈ x.trailL) (hd : ∀ (k : Nat) (hk : k < units.size), u0 ≤ k → IDX units[k] ≠ IDX u) :
    UnI Φ x u0 (units.push u) (failed + 1) := by
  refine ⟨fun v hv => ?_, by rw [h.cnt, Array.size_push], by rw [Array.size_push]; have := h.le; omega,
    fun k hk hk0 => ?_, fun j k hj hk hj0 hk0 hjk => ?_⟩
  · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact h.imp v hv
    · exact hu
  · rw [Array.size_push] at hk
    by_cases hlt : k < units.size
    · rw [Array.getElem_push_lt hlt]; exact h.cur k hlt hk0
    · have : k = units.size := by omega
      subst this
      rw [Array.getElem_push_eq]; exact hm
  · rw [Array.size_push] at hj hk
    by_cases hj' : j < units.size <;> by_cases hk' : k < units.size
    · rw [Array.getElem_push_lt hj', Array.getElem_push_lt hk']; exact h.nd j k hj' hk' hj0 hk0 hjk
    · have : k = units.size := by omega
      subst this
      rw [Array.getElem_push_lt hj', Array.getElem_push_eq]; exact hd j hj' hj0
    · have : j = units.size := by omega
      subst this
      rw [Array.getElem_push_lt hk', Array.getElem_push_eq]; exact fun e => hd k hk' hk0 e.symm
    · omega

/-- The result of the candidate loop. -/
def BBCRes (Φ : (Nat → Bool) → Prop) (S : Solver) (u0 : Nat) (r : BBRound) : Prop :=
  r.s.notPorted = true ∨ (BBI Φ S r.s ∧ UnI Φ r.s u0 r.units r.failed ∧ CandOK S r.cands ∧
    (r.s.trailL = [] → r.s.level = 0) ∧
    (r.inconsistent ≠ INVALID_LIT → Implied Φ [r.inconsistent] ∧ r.inconsistent ∈ r.s.trailL))

theorem unas_of_value {x : Solver} {l : Lit} (h : x.value l = 0) : ¬ x.IsTrue l ∧ ¬ x.IsFalse l := by
  unfold IsTrue IsFalse; unfold value at h; rw [h]; decide

/-- The candidate loop of a backbone round. -/
theorem bbCandLoop_spec (hS : SearchInv Φ S) (hl0 : S.level = 0) (cands : Array Lit) (hC : CandOK S cands)
    (tl : UInt64) (u0 : Nat) :
    ∀ (n i : Nat) (kept : Array Lit) (failed : Nat) (units : Array Lit) (x : Solver) (hb : BinOK x),
      cands.size - i < n →
      BBI Φ S x → CandOK S kept → UnI Φ x u0 units failed → (x.trailL = [] → x.level = 0) →
      BBCRes Φ S u0 (backboneCandLoop cands tl i kept failed units x hb) := by
  have hc := hS.inv.core
  intro n
  induction n with
  | zero => intro i kept failed units x hb h; omega
  | succ n ih =>
    intro i kept failed units x hb hn hx hK hU hL0
    rw [backboneCandLoop]
    split
    · rename_i hi
      have hci : cands[i] ∈ cands.toList := Array.getElem_mem_toList hi
      have hcc := hC _ hci
      have hn' : cands.size - (i + 1) < n := by omega
      dsimp only
      split
      · exact ih _ _ _ _ _ _ hn' (hx.setFlag _ _ _) hK (hU.mono fun _ h => h) hL0
      split
      · split
        · exact ih _ _ _ _ _ _ hn' hx (hK.push hcc) hU hL0
        · exact ih _ _ _ _ _ _ hn' hx hK hU hL0
      split
      · exact Or.inr ⟨hx, hU, hK.append_extract hC _ _, hL0, fun h => absurd rfl h⟩
      rename_i hv1 hv2 _
      have hval : x.value cands[i] = 0 := vZero _ (by simpa using hv1) (by simpa using hv2)
      have hun := unas_of_value hval
      have hx1 : BBI Φ S ({ x with level := x.level + 1 } : Solver) := hx.of_strip rfl rfl rfl rfl
      have hx2 := hx1.assign hc hS.inv.rsizes hcc.1 hun hcc.2 (Or.inl rfl)
      have eT2 := backboneAssign_trailL ({ x with level := x.level + 1 } : Solver) cands[i] DECISION_REASON
      have hb2 := hb.of_frame (hx.frame hx2)
      obtain ⟨g1, ⟨U, hU1⟩, g3, -⟩ := bbPropagate_spec hS hb2 hx2
      -- the intermediate states are named in the facts only: the certificates in the goal mention them
      obtain ⟨y1, hy1⟩ : ∃ y1, (Solver.backbonePropagate _ hb2).1 = y1 := ⟨_, rfl⟩
      obtain ⟨c, hcy⟩ : ∃ c, (Solver.backbonePropagate _ hb2).2 = c := ⟨_, rfl⟩
      rw [hy1] at g1 hU1 g3
      rw [hcy] at g3
      have eT1 : y1.trailL = x.trailL ++ ([cands[i]] ++ U) := by
        rw [hU1, eT2]; simp; rfl
      have hsub1 : ∀ z ∈ x.trailL, z ∈ y1.trailL := fun z hz => by rw [eT1]; exact List.mem_append_left _ hz
      -- each leaf substitutes the names back and selects its branch of the code
      cases c
      · subst hy1
        rw [ite_eq_left (show (!(Solver.backbonePropagate _ hb2).2) = true by rw [hcy]; rfl)]
        exact ih _ _ _ _ _ _ hn' g1 (hK.push hcc) (hU.mono hsub1) (fun h => by rw [eT1] at h; simp at h)
      have h1 : ¬ (!(Solver.backbonePropagate _ hb2).2) = true := by rw [hcy]; decide
      have hcf := g3 rfl
      have hA := bbAnalyze_spec hS hl0 g1 hcf
      obtain ⟨y2, hy2⟩ : ∃ y2, y1.backboneAnalyze.1 = y2 := ⟨_, rfl⟩
      obtain ⟨uip, hu⟩ : ∃ uip, y1.backboneAnalyze.2 = uip := ⟨_, rfl⟩
      rw [hy2, hu] at hA
      by_cases hnp : y2.notPorted = true
      · subst hy1 hy2 hu
        rw [ite_eq_right h1, ite_eq_left hnp]
        exact Or.inl hnp
      rcases hA with hA | ⟨a1, a2, _, a4, a5⟩
      · exact absurd hA hnp
      have eT2' : y2.trailL = y1.trailL := by unfold trailL; rw [a2]
      have hsl : x.asg.trail.size ≤ y2.trailL.length := by
        rw [eT2', eT1]; unfold trailL; simp
      have hx3 := a1.backtrack hS hsl x.level
      have eT3 : (y2.backboneBacktrack x.asg.trail.size x.level).trailL = x.trailL := by
        rw [backboneBacktrack_trailL, eT2', eT1]
        have : x.asg.trail.size = x.trailL.length := by unfold trailL; simp
        rw [this, List.take_left]
      obtain ⟨y3, hy3⟩ : ∃ y3, y2.backboneBacktrack x.asg.trail.size x.level = y3 := ⟨_, rfl⟩
      rw [hy3] at hx3 eT3
      have huT : uip ∈ y2.trailL := by rw [eT2']; exact a5
      have hvu : S.ValidLit (NOT uip) := validLit_not (a1.valid _ huT)
      have hnu : nvF S.flags S.asg (IDX (NOT uip)).toNat = false := by rw [IDX_NOT]; exact a1.nv _ huT
      by_cases hv : (y3.value (NOT uip) != 0) = true
      · subst hy1 hy2 hu hy3
        rw [ite_eq_right h1, ite_eq_right hnp, ite_eq_left hv]
        exact Or.inl rfl
      have hv3 : y3.value (NOT uip) = 0 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hv)
      have hun3 := unas_of_value hv3
      have hx4 := hx3.assign hc hS.inv.rsizes hvu hun3 hnu (Or.inr (Or.inl ⟨rfl, a4⟩))
      have eT4 := backboneAssign_trailL y3 (NOT uip) UNIT_REASON
      have hb4 := hb.of_frame (hx.frame hx4)
      obtain ⟨k1, ⟨V, hV⟩, -, -⟩ := bbPropagate_spec hS hb4 hx4
      obtain ⟨y5, hy5⟩ : ∃ y5, (Solver.backbonePropagate _ hb4).1 = y5 := ⟨_, rfl⟩
      obtain ⟨c2, hc2⟩ : ∃ c2, (Solver.backbonePropagate _ hb4).2 = c2 := ⟨_, rfl⟩
      rw [hy5] at k1 hV
      have hsub5 : ∀ z ∈ x.trailL, z ∈ y5.trailL := fun z hz => by
        rw [hV, eT4, eT3]; simp [hz]
      have hmem5 : NOT uip ∈ y5.trailL := by rw [hV, eT4]; simp
      have hd : ∀ (k : Nat) (hk : k < units.size), u0 ≤ k → IDX units[k] ≠ IDX (NOT uip) := by
        intro k hk hk0 e
        have hkT : units[k] ∈ y3.trailL := by rw [eT3]; exact hU.cur k hk hk0
        have hkt : y3.IsTrue units[k] := (hx3.isTrue hc _).mpr (Or.inl hkT)
        rcases (IDX_eq_iff _ _).mp e with e' | e'
        · rw [e'] at hkt; exact hun3.1 hkt
        · rw [e', NOT_NOT] at hkt
          exact hun3.2 ((hx3.isFalse hc _).mpr (by
            rcases (hx3.isTrue hc _).mp hkt with h' | h'
            · left; rw [NOT_NOT]; exact h'
            · right; exact (hc.valCons _).1.mp h'))
      have hU5 := (hU.mono hsub5).push a4 hmem5 hd
      subst hy1 hy2 hu hy3 hy5
      rw [ite_eq_right h1, ite_eq_right hnp, ite_eq_right hv]
      cases c2
      · rw [ite_eq_right (show ¬ (Solver.backbonePropagate _ hb4).2 = true by rw [hc2]; decide)]
        exact ih _ _ _ _ _ _ hn' k1 hK hU5 (fun h => by rw [h] at hmem5; simp at hmem5)
      · rw [ite_eq_left hc2]
        exact Or.inr ⟨k1, hU5, hK.append_extract hC _ _, (fun h => by rw [h] at hmem5; simp at hmem5),
          fun _ => ⟨a4, hmem5⟩⟩
    · exact Or.inr ⟨hx, hU, hK, hL0, fun h => absurd rfl h⟩

end

/-! ### Back at the root -/

section
variable {Φ : (Nat → Bool) → Prop} {S x : Solver}

theorem bbFlush_spec (hx : BBI Φ S x) (cands : Array Lit) (hC : CandOK S cands) :
    BBI Φ S (flushBackboneCandidates x cands).1 ∧ (flushBackboneCandidates x cands).1.asg = x.asg ∧
    (flushBackboneCandidates x cands).1.level = x.level ∧ CandOK S (flushBackboneCandidates x cands).2 := by
  unfold flushBackboneCandidates
  simp only [Id.run]
  rw [← Array.forIn_toList]
  refine id_bind_inv (Q := fun st : Solver × Array Lit => BBI Φ S st.1 ∧ st.1.asg = x.asg ∧ st.1.level = x.level ∧
    CandOK S st.2) (P := fun st : Solver × Array Lit => BBI Φ S st.1 ∧ st.1.asg = x.asg ∧ st.1.level = x.level ∧
    CandOK S st.2) ?_ (fun a ha => ha)
  refine forIn_list_inv_mem (fun st : Solver × Array Lit => BBI Φ S st.1 ∧ st.1.asg = x.asg ∧
    st.1.level = x.level ∧ CandOK S st.2) _ _ ?_ _ ⟨hx, rfl, rfl, fun _ h => by simp at h⟩
  intro a ha b hb
  split
  · exact ⟨hb.1.setFlag _ _ _, hb.2.1, hb.2.2.1, hb.2.2.2⟩
  · exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.push (hC a ha)⟩

/-- The root state `S` with the scratch fields of `x` (except the assignment). -/
abbrev scratchOf (S x : Solver) : Solver :=
  { S with
    level := x.level
    propagate := x.propagate
    ticks := x.ticks
    conflictLit0 := x.conflictLit0
    conflictLit1 := x.conflictLit1
    stats := x.stats
    flags := x.flags
    analyzed := x.analyzed }

theorem eq_withLR_of_strip {x S : Solver} (h : stripBB x = stripBB S) (hv : x.asg.values = S.asg.values) :
    x = withLR (scratchOf S x) x.asg.trail x.asg.aLevel x.asg.aReason x.asg.aBits := by
  have e1 : ∀ T : Solver, stripBB x = T → x = { T with
      asg := { T.asg with
        values := x.asg.values
        trail := x.asg.trail
        aLevel := x.asg.aLevel
        aReason := x.asg.aReason
        aBits := x.asg.aBits }
      level := x.level
      propagate := x.propagate
      ticks := x.ticks
      conflictLit0 := x.conflictLit0
      conflictLit1 := x.conflictLit1
      stats := x.stats
      flags := x.flags
      analyzed := x.analyzed } := by
    intro T hT; subst hT; rfl
  refine (e1 _ h).trans ?_
  rw [hv]
  rfl

/-- Back at the root: a temporary state with an empty trail and level zero satisfies the search
  invariants (its stale levels and reasons belong to unassigned variables). -/
theorem BBI.root (hS : SearchInv Φ S) (hz : BBI Φ S x) (hT : x.trailL = []) (hl : x.level = 0)
    (hST : S.trailL = []) (hSl : S.level = 0) (hSp : S.propagate = 0) :
    SearchInv Φ x ∧ IMono S x := by
  have hv : x.asg.values = S.asg.values :=
    ByteArray.ext_get! _ _ hz.vsize (fun j => by rw [hz.vals, hT]; unfold ovl; simp)
  have hp : x.propagate = 0 := by have := hz.prop; rw [hT] at this; simpa using this
  have hF : SFr (scratchOf S x) S :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, by show x.level = S.level; rw [hl, hSl], rfl, by show x.propagate = S.propagate; rw [hp, hSp], rfl, rfl, rfl, rfl, rfl,
      by show x.analyzed.size = S.analyzed.size; rw [hz.aempty, hS.anaEmpty]⟩,
      rfl, rfl, rfl, rfl, rfl, hz.act, hz.fx, DecStep.of_eq rfl rfl rfl, rfl, rfl⟩
  have hS1 := hF.searchInv hS
  have e := eq_withLR_of_strip hz.strip hv
  have hT' : x.asg.trail.view = (scratchOf S x).asg.trail.view := by
    show x.trailL = S.trailL; rw [hT, hST]
  obtain ⟨a, b⟩ := withLR_searchInv (s := scratchOf S x) hT' hS1.inv.core (fun v hv' => hz.lkeep v hv')
    (fun v hv' => hz.rkeep v hv') (fun i => by have := hz.bbin i; unfold abit abits at this; exact this) hS1
    hz.lsize hz.rsize hz.bsize (fun i b hb => by have := hz.bclean i b hb; unfold abit abits at this; exact this)
  rw [e]
  exact ⟨a, hF.imono.trans b⟩

section
variable {s : Solver}

/-- `kissat_learned_unit` of an implied unassigned literal at the root. -/
theorem learnedUnit_spec (hS : SearchInv Φ s) {x : Lit} (hx : s.ValidLit x)
    (hun : ¬ s.IsTrue x ∧ ¬ s.IsFalse x) (hnv : nvF s.flags s.asg (IDX x).toNat = false) (hi : Implied Φ [x]) :
    SearchInv Φ (s.learnedUnit x) ∧ IMono s (s.learnedUnit x) := by
  have hc := hS.inv.core
  show SearchInv Φ (s.assign s.probing 0 false x UNIT_REASON) ∧ IMono s (s.assign s.probing 0 false x UNIT_REASON)
  obtain ⟨a1, a2, a3, a4⟩ := assign_sinv hS.inv (probing := s.probing) (k := 0) (bb := false) (rr := UNIT_REASON)
    (hnd := fun h0 => absurd rfl h0)
    hx hun (by simp) (fun h0 => absurd rfl h0) (fun _ => hi)
  have hana := assign_anaSide s s.probing 0 false x UNIT_REASON
  have hflg : Flg (s.assign s.probing 0 false x UNIT_REASON) = Flg s := flg_of_anaSide hana
  have hasg : (s.assign s.probing 0 false x UNIT_REASON).asg = s.asg.assign s.probing 0 false x UNIT_REASON :=
    assign_asg_eq _ _ _ _ _ _
  refine ⟨⟨a1, fun c hc' => ?_, clean_of_bits (by rw [hasg]; exact assign_bitsShrink _ _ _ _ _ _) hS.clean, ?_,
    fun e => hS.incons (by rw [← Flg.inconsistent hflg]; exact e), by rw [Flg.watching hflg]; exact hS.watching,
    hS.imp.flg hflg, hS.marks.congr (assign_marks _ _ _ _ _ _) (Flg.vars hflg),
    hS.ll.congr (assign_lastLearned _ _ _ _ _ _) (by unfold refsL; rw [assign_arena]),
    hS.act.assign hc hx hun hnv _ _ _ _,
    hS.x.congr (assign_arena _ _ _ _ _ _) (assign_watches _ _ _ _ _ _) (assign_lkey _ _ _ _ _ _),
    by rw [anaSide_levels hana]; exact hS.levelsEmpty, by rw [anaSide_shrinkable hana]; exact hS.shrinkEmpty, by rw [anaSide_analyzed hana]; exact hS.anaEmpty⟩,
    ⟨assign_irrMono hc hx hun, IMap.of_flg hflg⟩⟩
  · have hc'' : s.InDB c := (inDB_congr (assign_watches _ _ _ _ _ _) (assign_arena _ _ _ _ _ _) c).mp hc'
    unfold InvS; rw [a4]; exact a2 _ c hS.inv.levelOK.propLe (hS.invS c hc'')
  · have := hana; simp only [anaSide, Prod.mk.injEq] at this; rw [this.1]; exact hS.clauseEmpty

theorem learnedUnit_isTrue (hc : s.Core) {x : Lit} (hx : s.ValidLit x) (l : Lit) :
    (s.learnedUnit x).IsTrue l ↔ (l = x ∨ (l ≠ NOT x ∧ s.IsTrue l)) := by
  have := assign_isTrue (s := s) (probing := s.probing) (level := 0) (binary := false) (reason := UNIT_REASON)
    hc.sizes hx l
  unfold IsTrue at this ⊢
  show ((s.assign s.probing 0 false x UNIT_REASON).asg.values.get! _ = _) ↔ _
  rw [assign_asg_eq]; exact this

theorem learnedUnit_isFalse (hc : s.Core) {x : Lit} (hx : s.ValidLit x) (l : Lit) :
    (s.learnedUnit x).IsFalse l ↔ (l = NOT x ∨ (l ≠ x ∧ s.IsFalse l)) := by
  have := assign_isFalse (s := s) (probing := s.probing) (level := 0) (binary := false) (reason := UNIT_REASON)
    hc.sizes hx l
  unfold IsFalse at this ⊢
  show ((s.assign s.probing 0 false x UNIT_REASON).asg.values.get! _ = _) ↔ _
  rw [assign_asg_eq]; exact this

theorem learnedUnit_unas (hc : s.Core) {x : Lit} (hx : s.ValidLit x) {u : Lit} (hu : ¬ s.IsTrue u ∧ ¬ s.IsFalse u)
    (hne : IDX u ≠ IDX x) : ¬ (s.learnedUnit x).IsTrue u ∧ ¬ (s.learnedUnit x).IsFalse u := by
  have h1 : u ≠ x := fun e => hne (by rw [e])
  have h2 : u ≠ NOT x := fun e => hne (by rw [e, IDX_NOT])
  rw [learnedUnit_isTrue hc hx, learnedUnit_isFalse hc hx]
  exact ⟨fun h => h.elim h1 (fun h => hu.1 h.2), fun h => h.elim h2 (fun h => hu.2 h.2)⟩

theorem learnedUnit_frame (x : Lit) : (s.learnedUnit x).level = s.level ∧ (s.learnedUnit x).vars = s.vars ∧
    (s.learnedUnit x).notPorted = s.notPorted ∧ (s.learnedUnit x).inconsistent = s.inconsistent := by
  have hana := assign_anaSide s s.probing 0 false x UNIT_REASON
  simp only [anaSide, Prod.mk.injEq] at hana
  refine ⟨?_, assign_vars _ _ _ _ _ _, hana.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hana.2.2.2.2.2.2.2.2.1⟩
  show (s.assign s.probing 0 false x UNIT_REASON).level = _
  rw [assign_eq]; split
  · exact (markFixedLiteral_same s x).level
  · rfl

end

end

/-! ### Learning the units -/

section
variable {Φ : (Nat → Bool) → Prop}

/-- The facts on the units `units[i..n)` to learn. -/
def LUnits (Φ : (Nat → Bool) → Prop) (s : Solver) (units : Array Lit) (i n : Nat) : Prop :=
  (∀ j, i ≤ j → j < n → Implied Φ [units[j]!] ∧ s.ValidLit units[j]! ∧ (¬ s.IsTrue units[j]! ∧ ¬ s.IsFalse units[j]!) ∧
    nvF s.flags s.asg (IDX units[j]!).toNat = false) ∧
  (∀ j k, i ≤ j → j < n → i ≤ k → k < n → j ≠ k → IDX units[j]! ≠ IDX units[k]!)

/-- Learning the backbone units. -/
theorem learnBB_spec (units : Array Lit) (n : Nat) : ∀ (s : Solver) (i : Nat),
    SearchInv Φ s → s.level = 0 → LUnits Φ s units i n →
    SearchInv Φ (learnBackboneUnits units s i n) ∧ IMono s (learnBackboneUnits units s i n) ∧
    (learnBackboneUnits units s i n).level = 0 ∧ (learnBackboneUnits units s i n).notPorted = s.notPorted ∧
    (learnBackboneUnits units s i n).inconsistent = s.inconsistent ∧ (learnBackboneUnits units s i n).vars = s.vars ∧
    NSame s.flags s.asg (learnBackboneUnits units s i n).flags (learnBackboneUnits units s i n).asg s.vars.toNat := by
  intro s i
  induction s, i using learnBackboneUnits.induct units n with
  | case1 s i hi ih =>
    intro hS hl hU
    rw [learnBackboneUnits, ite_eq_left hi]
    have hc := hS.inv.core
    obtain ⟨u1, u2, u3, u4⟩ := hU.1 i (Nat.le_refl _) hi
    obtain ⟨a1, a2⟩ := learnedUnit_spec hS u2 u3 u4 u1
    obtain ⟨f1, f2, f3, f4⟩ := learnedUnit_frame (s := s) units[i]!
    have hN := (actF_solverAssign hS.act.core hc u2 u3 u4 s.probing 0 false UNIT_REASON).2
    have hU' : LUnits Φ (s.learnedUnit units[i]!) units (i + 1) n := by
      refine ⟨fun j hj1 hj2 => ?_, fun j k hj1 hj2 hk1 hk2 hjk => hU.2 j k (by omega) hj2 (by omega) hk2 hjk⟩
      obtain ⟨v1, v2, v3, v4⟩ := hU.1 j (by omega) hj2
      refine ⟨v1, by unfold ValidLit; rw [f2]; exact v2,
        learnedUnit_unas hc u2 v3 (hU.2 j i (by omega) hj2 (Nat.le_refl _) hi (by omega)), ?_⟩
      show nvF (s.assign s.probing 0 false units[i]! UNIT_REASON).flags (s.assign s.probing 0 false units[i]! UNIT_REASON).asg _ = false
      rw [hN _ v2]; exact v4
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := ih a1 (by rw [f1, hl]) hU'
    refine ⟨b1, a2.trans b2, b3, b4.trans f3, b5.trans f4, b6.trans f2, fun v hv => ?_⟩
    rw [b7 v (by rw [f2]; exact hv)]
    exact hN v hv
  | case2 s i hi =>
    intro hS hl _
    rw [learnBackboneUnits, ite_eq_right hi]
    exact ⟨hS, IMono.refl s, hl, rfl, rfl, rfl, NSame.refl _ _ _⟩

/-- Probing propagation at the root. -/
theorem probingProp_root {s : Solver} (hS : SearchInv Φ s) (hl : s.level = 0) :
    IMono s (s.probingPropagateG none true).1 ∧ (s.probingPropagateG none true).1.level = 0 ∧
    (s.probingPropagateG none true).1.vars = s.vars ∧
    NSame s.flags s.asg (s.probingPropagateG none true).1.flags (s.probingPropagateG none true).1.asg s.vars.toNat ∧
    ((s.probingPropagateG none true).2 = none → SearchInv Φ (s.probingPropagateG none true).1 ∧
      (s.probingPropagateG none true).1.propagate = (s.probingPropagateG none true).1.trailL.length ∧
      (s.probingPropagateG none true).1.asg.unflushed = 0 ∧
      (s.probingPropagateG none true).1.inconsistent = s.inconsistent) ∧
    ((s.probingPropagateG none true).2 ≠ none → (s.probingPropagateG none true).1.inconsistent = true ∧ ¬ ∃ β, Φ β) := by
  obtain ⟨e1, e2, _, _⟩ := probingPropagate_sf s
  have sp := searchPropagate_spec hS.inv hS.invS
  have sd := searchPropagate_side hS.inv hS.invS
  have pp := probingProp_spec hS
  have hlev := probingPropagate_level hS
  have hN := (sp.act hS.act.db hS.act.core hS.act.dec hS.act.units).2.1
  refine ⟨pp.1, by rw [hlev, hl], by rw [e2.same.vars, sp.vars], fun v hv => ?_,
    fun h => ⟨(pp.2.1 h).1, (pp.2.1 h).2, probingPropagate_unflushed s none h (by rw [hlev, hl]), ?_⟩, fun h => ?_⟩
  · unfold nvF asgF; rw [e2.act, e2.same.asg]; exact hN v hv
  · rw [Flg.inconsistent e2.flg]; exact sd.2.2.2.2.1 (by rw [← e1]; exact h)
  · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h
    have hi : (s.probingPropagateG none true).1.inconsistent = true := by
      rw [Flg.inconsistent e2.flg]
      exact (sp.some c (by rw [← e1]; exact hc)).2.2.2.2.1 (by rw [sp.level, hl])
    exact ⟨hi, ((pp.2.2 c hc).2.1) hi⟩

/-! ### The rounds -/

/-- The state at the start of a backbone round. -/
structure RStart (Φ : (Nat → Bool) → Prop) (s0 s : Solver) : Prop where
  inc : s.inconsistent = false
  inv : SearchInv Φ s
  cont : Cont Φ s0 Φ s
  level : s.level = 0
  prop : s.propagate = s.trailL.length
  unfl : s.asg.unflushed = 0

theorem RStart.pgood {s0 s : Solver} (h : RStart Φ s0 s) : PGood Φ s0 s :=
  ⟨fun e => by rw [h.inc] at e; simp at e, fun _ => ⟨h.inv, h.cont, h.level, h.prop, h.unfl⟩⟩

/-- The result of the rounds: the state and the literal of a failed forced assignment. -/
def BBRRes (Φ : (Nat → Bool) → Prop) (s0 : Solver) (res : Solver × Array Lit × Lit) : Prop :=
  res.1.notPorted = true ∨ (PGood Φ s0 res.1 ∧ (res.2.2 ≠ INVALID_LIT → res.1.inconsistent = false ∧
    Implied Φ [res.2.2] ∧ res.1.ValidLit res.2.2 ∧ (¬ res.1.IsTrue res.2.2 ∧ ¬ res.1.IsFalse res.2.2) ∧
    nvF res.1.flags res.1.asg (IDX res.2.2).toNat = false))

theorem CandOK.of_nsame {s t : Solver} {c : Array Lit} (h : CandOK s c) (hv : t.vars = s.vars)
    (hN : NSame s.flags s.asg t.flags t.asg s.vars.toNat) : CandOK t c :=
  fun d hd => ⟨by unfold ValidLit; rw [hv]; exact (h d hd).1, by rw [hN _ (h d hd).1]; exact (h d hd).2⟩

/-- The end of a backbone round (`backboneRoundEnd`) after a candidate loop that did not stop. -/
theorem roundEnd_spec {s0 s : Solver} (hR : RStart Φ s0 s) (failed : Nat) (r : BBRound)
    (hL : BBCRes Φ s failed r) (hnp : ¬ r.s.notPorted = true) :
    ((backboneRoundEndG failed r).2.2 = true → (backboneRoundEndG failed r).1.inconsistent = true ∧
      (¬ ∃ β, Φ β) ∧ (backboneRoundEndG failed r).1.level = 0) ∧
    ((backboneRoundEndG failed r).2.2 = false → RStart Φ s0 (backboneRoundEndG failed r).1 ∧
      CandOK (backboneRoundEndG failed r).1 (backboneRoundEndG failed r).2.1 ∧
      (∀ u ∈ r.units.toList, Implied Φ [u]) ∧ r.failed = r.units.size ∧
      (r.inconsistent ≠ INVALID_LIT → (backboneRoundEndG failed r).1.inconsistent = false ∧
        Implied Φ [r.inconsistent] ∧ (backboneRoundEndG failed r).1.ValidLit r.inconsistent ∧
        (¬ (backboneRoundEndG failed r).1.IsTrue r.inconsistent ∧
          ¬ (backboneRoundEndG failed r).1.IsFalse r.inconsistent) ∧
        nvF (backboneRoundEndG failed r).1.flags (backboneRoundEndG failed r).1.asg (IDX r.inconsistent).toNat
          = false)) := by
  have hS := hR.inv
  have hST := trail_nil_of_unflushed hS.inv hR.level hR.unfl
  have hSp : s.propagate = 0 := by rw [hR.prop, hST]; rfl
  unfold backboneRoundEndG
  dsimp only
  rcases hL with hL | ⟨l1, l2, l3, l4, l5⟩
  · exact absurd hL hnp
  have hq : BBI Φ s (if (r.inconsistent == INVALID_LIT) = true then flushBackboneCandidates r.s r.cands
        else (r.s, r.cands)).1 ∧
      (if (r.inconsistent == INVALID_LIT) = true then flushBackboneCandidates r.s r.cands else (r.s, r.cands)).1.asg
        = r.s.asg ∧
      (if (r.inconsistent == INVALID_LIT) = true then flushBackboneCandidates r.s r.cands else (r.s, r.cands)).1.level
        = r.s.level ∧
      CandOK s (if (r.inconsistent == INVALID_LIT) = true then flushBackboneCandidates r.s r.cands
        else (r.s, r.cands)).2 := by
    split
    · exact bbFlush_spec l1 r.cands l3
    · exact ⟨l1, rfl, rfl, l3⟩
  generalize (if (r.inconsistent == INVALID_LIT) = true then flushBackboneCandidates r.s r.cands
    else (r.s, r.cands)) = q at hq
  obtain ⟨z1, cands1⟩ := q
  obtain ⟨q1, q2, q3, q4⟩ := hq
  dsimp only at q1 q2 q3 q4 ⊢
  have eT1 : z1.trailL = r.s.trailL := by unfold trailL; rw [q2]
  have hz : BBI Φ s (if (z1.asg.trail.size != 0) = true then z1.backboneBacktrack 0 0 else z1) ∧
      (if (z1.asg.trail.size != 0) = true then z1.backboneBacktrack 0 0 else z1).trailL = [] ∧
      (if (z1.asg.trail.size != 0) = true then z1.backboneBacktrack 0 0 else z1).level = 0 := by
    split
    · exact ⟨q1.backtrack hS (Nat.zero_le _) 0, by rw [backboneBacktrack_trailL]; simp, rfl⟩
    · rename_i h0
      have h0' : z1.trailL = [] := by
        have : z1.asg.trail.size = 0 := by simpa using h0
        unfold trailL; exact List.eq_nil_of_length_eq_zero (by rw [U32Vec.length_view]; exact this)
      exact ⟨q1, h0', by rw [q3]; exact l4 (by rw [← eT1]; exact h0')⟩
  generalize (if (z1.asg.trail.size != 0) = true then z1.backboneBacktrack 0 0 else z1) = z2 at hz
  obtain ⟨hz1, hz2, hz3⟩ := hz
  obtain ⟨w1, w2⟩ := hz1.root hS hz2 hz3 hST hR.level hSp
  have hv2 : ∀ j, z2.asg.values.get! j = s.asg.values.get! j := fun j => by
    rw [hz1.vals, hz2]; unfold ovl; simp
  have hT2 : ∀ l, z2.IsTrue l ↔ s.IsTrue l := fun l => by unfold IsTrue; rw [hv2]
  have hF2 : ∀ l, z2.IsFalse l ↔ s.IsFalse l := fun l => by unfold IsFalse; rw [hv2]
  have hN2 : NSame s.flags s.asg z2.flags z2.asg s.vars.toNat := fun v _ => by unfold nvF asgF; rw [hz1.act, hv2]
  have hV2 : z2.vars = s.vars := hz1.vars
  have hU2 : z2.asg.unflushed = s.asg.unflushed := by
    have := congrArg (fun t : Solver => t.asg.unflushed) hz1.strip; exact this
  have hR2 : RStart Φ s0 z2 := ⟨by rw [hz1.inconsistent]; exact hR.inc, w1, hR.cont.trans (w2.cont w1.inv.core), hz3,
    by have := hz1.prop; rw [hz2] at this ⊢; simpa using this, by rw [hU2]; exact hR.unfl⟩
  have hLU : LUnits Φ z2 r.units failed r.failed := by
    refine ⟨fun j hj1 hj2 => ?_, fun j k hj1 hj2 hk1 hk2 hjk => ?_⟩
    · have hjs : j < r.units.size := by rw [← l2.cnt]; exact hj2
      rw [getElem!_pos r.units j hjs]
      have hm : r.units[j] ∈ z1.trailL := by rw [eT1]; exact l2.cur j hjs hj1
      refine ⟨l2.imp _ (Array.getElem_mem_toList hjs), by unfold ValidLit; rw [hV2]; exact q1.valid _ hm, ?_, ?_⟩
      · rw [hT2, hF2]; exact q1.unas _ hm
      · rw [hN2 _ (q1.valid _ hm)]; exact q1.nv _ hm
    · have hjs : j < r.units.size := by rw [← l2.cnt]; exact hj2
      have hks : k < r.units.size := by rw [← l2.cnt]; exact hk2
      rw [getElem!_pos r.units j hjs, getElem!_pos r.units k hks]
      exact l2.nd j k hjs hks hj1 hk1 hjk
  have hQ : ∀ Q, (if (r.inconsistent == INVALID_LIT && Decidable.decide (failed < r.failed)) = true then
        (((learnBackboneUnits r.units z2 failed r.failed).probingPropagateG none true).snd.isSome,
          ((learnBackboneUnits r.units z2 failed r.failed).probingPropagateG none true).fst)
      else (false, z2)) = Q →
      (Q.1 = true → Q.2.inconsistent = true ∧ (¬ ∃ β, Φ β) ∧ Q.2.level = 0) ∧
      (Q.1 = false → RStart Φ s0 Q.2 ∧ CandOK Q.2 cands1 ∧ (r.inconsistent ≠ INVALID_LIT → Q.2 = z2)) := by
    intro Q hQ
    subst hQ
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨b1, b2, b3, _, b5, b6, b7⟩ := learnBB_spec r.units r.failed z2 failed w1 hz3 hLU
      generalize learnBackboneUnits r.units z2 failed r.failed = z3 at b1 b2 b3 b5 b6 b7
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := probingProp_root b1 b3
      generalize z3.probingPropagateG none true = P at p1 p2 p3 p4 p5 p6
      obtain ⟨z4, c⟩ := P
      dsimp only at p1 p2 p3 p4 p5 p6 ⊢
      cases c with
      | none =>
        refine ⟨fun h => by simp at h, fun _ => ?_⟩
        obtain ⟨a, b, d, e⟩ := p5 rfl
        refine ⟨⟨by rw [e, b5]; exact hR2.inc, a, hR2.cont.trans ((b2.trans p1).cont a.inv.core), p2, b, d⟩, ?_,
          fun h => absurd hc.1 h⟩
        exact ((q4.of_nsame hV2 hN2).of_nsame b6 b7).of_nsame p3 p4
      | some c =>
        obtain ⟨i1, i2⟩ := p6 (by simp)
        exact ⟨fun _ => ⟨i1, i2, p2⟩, fun h => by simp at h⟩
    · exact ⟨fun h => by simp at h, fun _ => ⟨hR2, q4.of_nsame hV2 hN2, fun _ => rfl⟩⟩
  have hQf := hQ _ rfl
  generalize (if (r.inconsistent == INVALID_LIT && Decidable.decide (failed < r.failed)) = true then
        (((learnBackboneUnits r.units z2 failed r.failed).probingPropagateG none true).snd.isSome,
          ((learnBackboneUnits r.units z2 failed r.failed).probingPropagateG none true).fst)
      else (false, z2)) = Q at hQf ⊢
  obtain ⟨stop, z3⟩ := Q
  dsimp only at hQf ⊢
  refine ⟨fun hs => hQf.1 hs, fun hs => ?_⟩
  obtain ⟨t1, t2, t3⟩ := hQf.2 hs
  refine ⟨t1, t2, l2.imp, l2.cnt, fun hi' => ?_⟩
  have e := t3 hi'
  obtain ⟨k1, k2⟩ := l5 hi'
  have hm : r.inconsistent ∈ z1.trailL := by rw [eT1]; exact k2
  refine ⟨t1.inc, k1, ?_, ?_, ?_⟩
  · rw [e]; unfold ValidLit; rw [hV2]; exact q1.valid _ hm
  · rw [e, hT2, hF2]; exact q1.unas _ hm
  · rw [e, hN2 _ (q1.valid _ hm)]; exact q1.nv _ hm

theorem backboneRounds_spec {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooksG K) {s0 : Solver}
    (tl : UInt64) (rl : Nat) : ∀ (n round : Nat) (cands : Array Lit) (failed : Nat) (units : Array Lit)
    (s : Solver) (h : K s cands failed units), rl - round < n → RStart Φ s0 s → CandOK s cands →
    (∀ u ∈ units.toList, Implied Φ [u]) → failed = units.size →
    BBRRes Φ s0 (backboneRoundsG hK tl rl round cands failed units s h) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ h; omega
  | succ n ih =>
  intro round cands failed units s h hn hR hC hu hf
  have stay : BBRRes Φ s0 (s, cands, INVALID_LIT) := Or.inr ⟨hR.pgood, fun h => absurd rfl h⟩
  rw [backboneRoundsG]
  by_cases c1 : round ≥ rl
  · rw [ite_eq_left c1]; exact stay
  rw [ite_eq_right c1]
  by_cases c2 : s.stats.backbone_ticks > tl
  · rw [ite_eq_left c2]; exact stay
  rw [ite_eq_right c2]
  by_cases c3 : s.terminationFlagged = true
  · rw [ite_eq_left c3]; exact stay
  rw [ite_eq_right c3]
  dsimp only
  have hS := hR.inv
  have hST := trail_nil_of_unflushed hS.inv hR.level hR.unfl
  have hSp : s.propagate = 0 := by rw [hR.prop, hST]; rfl
  have hL := bbCandLoop_spec hS hR.level cands hC tl failed (cands.size + 1) 0 #[] failed units s (hK.bin h)
    (by omega) (BBI.init hST hSp hS.clean hS.anaEmpty) (fun _ h => by simp at h)
    ⟨hu, hf, by omega, fun k hk hk0 => by omega, fun j k hj hk hj0 _ _ => by omega⟩ (fun _ => hR.level)
  by_cases hn : (backboneCandLoop cands tl 0 #[] failed units s (hK.bin h)).s.notPorted = true
  · rw [dite_eq_left hn]; exact Or.inl hn
  rw [dite_eq_right hn]
  obtain ⟨e1, e2⟩ := roundEnd_spec hR failed _ hL hn
  by_cases hs : (backboneRoundEndG failed (backboneCandLoop cands tl 0 #[] failed units s (hK.bin h))).2.2 = true
  · rw [dite_eq_left hs]
    obtain ⟨i1, i2, i3⟩ := e1 hs
    exact Or.inr ⟨⟨fun _ => ⟨i2, i3⟩, fun e => by rw [i1] at e; simp at e⟩, fun h => absurd rfl h⟩
  rw [dite_eq_right hs]
  obtain ⟨t1, t2, t3, t4, t5⟩ := e2 (by simpa using hs)
  by_cases hi : ((backboneCandLoop cands tl 0 #[] failed units s (hK.bin h)).inconsistent != INVALID_LIT) = true
  · rw [dite_eq_left hi]
    exact Or.inr ⟨t1.pgood, fun _ => t5 (by simpa using hi)⟩
  rw [dite_eq_right hi]
  by_cases he : (backboneRoundEndG failed (backboneCandLoop cands tl 0 #[] failed units s (hK.bin h))).2.1.isEmpty = true
  · rw [ite_eq_left he]; exact Or.inr ⟨t1.pgood, fun h => absurd rfl h⟩
  rw [ite_eq_right he]
  exact ih (round + 1) _ _ _ _ _ (by omega) t1 t2 t3 t4


/-! ### The computation -/

theorem schedule_candOK {s : Solver} (hsm : s.vars.toNat < 2 ^ 30) : CandOK s s.scheduleBackboneCandidates := by
  have hlit : ∀ i, i < s.vars.toNat → ¬ (s.varFlags (UInt32.ofNat i) &&& VarFlags.active == 0) = true →
      ∀ b : Bool, s.ValidLit (if b then LIT (UInt32.ofNat i) else NOT (LIT (UInt32.ofNat i))) ∧
        nvF s.flags s.asg (IDX (if b then LIT (UInt32.ofNat i) else NOT (LIT (UInt32.ofNat i)))).toNat = false := by
    intro i hi ha b
    have hi' : (UInt32.ofNat i).toNat = i := by
      exact UInt32.toNat_ofNat_of_lt' (by show i < 4294967296; omega)
    have e : (IDX (if b then LIT (UInt32.ofNat i) else NOT (LIT (UInt32.ofNat i)))).toNat = i := by
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, IDX_NOT] <;>
        rw [IDX_LIT' _ (by rw [hi']; omega), hi']
    refine ⟨by unfold ValidLit; rw [e]; exact hi, ?_⟩
    rw [e]
    have : actF s.flags i = true := by
      unfold actF; simp only [varFlags, hi'] at ha; simpa using ha
    unfold nvF; rw [this]; rfl
  unfold scheduleBackboneCandidates
  simp only [Id.run]
  refine id_bind_inv (Q := fun st : Array Lit × Nat => CandOK s st.1) (P := CandOK s)
    (forIn_range_inv' (fun st : Array Lit × Nat => CandOK s st.1) _ _ ?_ _ (fun _ h => by simp at h)) ?_
  · intro a b ha hb
    have h1 := hlit a ha
    have h2 := fun hA => h1 hA true
    have h3 := fun hA => h1 hA false
    simp only [ite_true, Bool.false_eq_true, ite_false] at h2 h3
    split
    · exact hb
    rename_i hA
    split
    · split
      · exact (hb.push (h2 hA)).push (h3 hA)
      · exact hb.push (h2 hA)
    · split
      · exact hb.push (h3 hA)
      · exact hb
  · intro a ha
    split
    · refine id_bind_inv (Q := CandOK s) (P := CandOK s) (forIn_range_inv' (CandOK s) _ _ ?_ _ ha) (fun _ h => h)
      intro i b hi hb
      have h1 := hlit i hi
      have h2 := fun hA => h1 hA true
      have h3 := fun hA => h1 hA false
      simp only [ite_true, Bool.false_eq_true, ite_false] at h2 h3
      split
      · exact hb
      rename_i hA
      split
      · split
        · exact (hb.push (h2 hA)).push (h3 hA)
        · exact hb.push (h2 hA)
      · split
        · exact hb.push (h3 hA)
        · exact hb
    · exact ha

theorem sfr_setBB (t : Solver) (idx : UInt32) (l : Lit) (on : Bool) : SFr (t.setVarFlag idx (backboneBit l) on) t :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, (setVarFlag_bb t idx l on).1,
    (setVarFlag_bb t idx l on).2, DecStep.of_eq rfl rfl rfl, rfl, rfl⟩

theorem keep_sfr (s : Solver) (cands : Array Lit) : SFr (s.keepBackboneCandidates cands) s := by
  unfold keepBackboneCandidates
  simp only [Id.run]
  refine id_bind_inv (Q := fun _ : Nat × Nat => True) (P := fun t => SFr t s) trivial ?_
  intro a _
  split
  · exact SFr.refl s
  split
  · exact SFr.refl s
  refine id_bind_inv (Q := fun t => SFr t s) (P := fun t => SFr t s) ?_ (fun a ha => ha)
  rw [← Array.forIn_toList]
  refine forIn_list_inv (fun t => SFr t s) _ (fun a b hb => ?_) _ s (SFr.refl s)
  split
  · exact hb
  · exact (sfr_setBB b _ _ _).trans hb

theorem RStart.of_sfr {s0 s t : Solver} (h : RStart Φ s0 s) (hs : SFr t s) : RStart Φ s0 t :=
  ⟨by rw [Flg.inconsistent hs.flg]; exact h.inc, hs.searchInv h.inv,
    h.cont.trans (hs.imono.cont (hs.searchInv h.inv).inv.core), by rw [hs.same.level]; exact h.level,
    by rw [hs.same.propagate, h.prop]; simp [trailL, hs.same.asg], by rw [hs.same.asg]; exact h.unfl⟩

theorem CandOK.of_sfr {s t : Solver} {c : Array Lit} (h : CandOK s c) (hs : SFr t s) : CandOK t c :=
  h.of_nsame hs.same.vars (fun v _ => by unfold nvF asgF; rw [hs.act, hs.same.asg])

theorem PGood.of_sfr {s0 t t' : Solver} (h : PGood Φ s0 t) (hs : SFr t' t) : PGood Φ s0 t' := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [Flg.inconsistent hs.flg] at e
    obtain ⟨a, b⟩ := h.1 e
    exact ⟨a, by rw [hs.same.level]; exact b⟩
  · rw [Flg.inconsistent hs.flg] at e
    obtain ⟨a, b, c, d, g⟩ := h.2 e
    exact ⟨hs.searchInv a, b.trans (hs.imono.cont (hs.searchInv a).inv.core), by rw [hs.same.level]; exact c,
      by rw [hs.same.propagate, d]; simp [trailL, hs.same.asg], by rw [hs.same.asg]; exact g⟩

/-- `compute_backbone`. -/
theorem computeBackbone_spec {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooksG K) {s0 s : Solver}
    (h : BBStart K s) (hR : RStart Φ s0 s) : PRes Φ s0 (computeBackboneG hK s h) := by
  have hsm : s.vars.toNat < 2 ^ 30 := hR.inv.inv.ws.varsBound
  have hC := schedule_candOK hsm
  unfold computeBackboneG
  unfold BBStart at h
  generalize s.scheduleBackboneCandidates = cands at hC h ⊢
  generalize s.effortLimit s.stats.backbone_ticks s.options.backboneeffort = tl
  dsimp only
  have hR1 : RStart Φ s0 s ∧ CandOK s cands := ⟨hR, hC⟩
  generalize s = s1 at hR1 h ⊢
  have hRR := backboneRounds_spec hK tl (min (UInt64.ofNat s1.options.backbonerounds * s1.stats.backbone_computations).toNat
    s1.options.backbonemaxrounds) _ 0 cands 0 #[] s1 h (Nat.lt_succ_self _) hR1.1 hR1.2 (by simp) rfl
  generalize backboneRoundsG hK tl _ 0 cands 0 #[] s1 h = res at hRR
  obtain ⟨s2, cands2, inc⟩ := res
  dsimp only at hRR ⊢
  split
  · exact Or.inl (by assumption)
  rename_i hnp
  rcases hRR with hRR | ⟨hP, hI⟩
  · exact absurd hRR hnp
  have hP3 : PGood Φ s0 (if (inc != INVALID_LIT && !s2.inconsistent) = true then
      ((s2.learnedUnit inc).probingPropagateG none true).1 else s2) := by
    split
    · rename_i hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hc
      obtain ⟨i1, i2, i3, i4, i5⟩ := hI hc.1
      obtain ⟨a, b, c, _, _⟩ := hP.2 i1
      obtain ⟨u1, u2⟩ := learnedUnit_spec a i3 i4 i5 i2
      obtain ⟨f1, _, _, f4⟩ := learnedUnit_frame (s := s2) inc
      obtain ⟨p1, p2, _, _, p5, p6⟩ := probingProp_root u1 (by rw [f1, c])
      generalize (s2.learnedUnit inc).probingPropagateG none true = P at p1 p2 p5 p6
      obtain ⟨z, cf⟩ := P
      dsimp only at p1 p2 p5 p6 ⊢
      cases cf with
      | none =>
        obtain ⟨g1, g2, g3, g4⟩ := p5 rfl
        refine ⟨fun e => by rw [g4, f4, i1] at e; simp at e, fun _ => ⟨g1, b.trans ((u2.trans p1).cont g1.inv.core), p2, g2, g3⟩⟩
      | some cf =>
        obtain ⟨j1, j2⟩ := p6 (by simp)
        exact ⟨fun _ => ⟨j2, p2⟩, fun e => by rw [j1] at e; simp at e⟩
    · exact hP
  generalize (if (inc != INVALID_LIT && !s2.inconsistent) = true then
      ((s2.learnedUnit inc).probingPropagateG none true).1 else s2) = s3 at hP3
  split
  · exact Or.inr hP3
  · exact Or.inr (hP3.of_sfr (keep_sfr s3 cands2))

/-- `kissat_binary_clauses_backbone` keeps the probing invariant. -/
theorem backbone_ok {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooksG K) (Φ : (Nat → Bool) → Prop)
    (s0 : Solver) (t : Solver) (hc : t.inconsistent = false → BBStart K (INC! t backbone_computations))
    (h : PGood Φ s0 t) : PRes Φ s0 (binaryClausesBackboneG hK t hc) := by
  unfold binaryClausesBackboneG
  split
  · exact Or.inr h
  split
  · exact Or.inr h
  split
  · exact Or.inr h
  rename_i hinc _ _
  have hinc' : t.inconsistent = false := by simpa using hinc
  obtain ⟨a, b, c, d, e⟩ := h.2 hinc'
  have hR : RStart Φ s0 t := ⟨hinc', a, b, c, d, e⟩
  exact computeBackbone_spec hK _ (hR.of_sfr (by sf_rfl))

/-- `binaryClausesBackbone` unless stopped. -/
theorem bbStep_res {K : Solver → Array Lit → Nat → Array Lit → Prop} (hK : BBHooksG K) {Φ : (Nat → Bool) → Prop}
    {s0 t : Solver} (hc : t.notPorted = false → t.inconsistent = false → BBStart K (INC! t backbone_computations))
    (h : PRes Φ s0 t) : PRes Φ s0 (bbStepG hK t hc) := by
  unfold bbStepG
  split
  · exact h
  · rename_i hn
    rcases h with h | h
    · exact absurd h hn
    · exact backbone_ok hK Φ s0 t _ h

end

end Solver
end LeanKissat
