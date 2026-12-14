import LeanKissat.Proofs.Walk
import LeanKissat.Proofs.PropBeyond
import LeanKissat.Proofs.SizesSearch

/-!
# Warming up the saved phases (`warmup.c`)

`kissat_warmup` decides and propagates beyond conflicts until all variables are assigned, then
backtracks to the root level. Starting from a fully propagated root with an empty trail, every
assignment is above the root level, so the watch invariant is only needed at pointer `0`
(root-level literals), which survives conflicts; the final backtrack restores an empty trail.
-/

namespace LeanKissat
namespace Solver
open Arena

/-- A state during warming up, relative to the state `u` before it. -/
structure WS (Φ : (Nat → Bool) → Prop) (u s : Solver) : Prop where
  inv : SInv Φ s
  inv0 : ∀ c, s.InDB c → s.InvSAt 0 c
  unfl : s.asg.unflushed = 0
  mono : IrrMono u s
  bits : BitsShrink s.asg u.asg
  clause : s.clause = u.clause
  flg : Flg s = Flg u
  marks : s.marks = u.marks
  ll : s.lastLearned = u.lastLearned
  refs : s.refsL = u.refsL
  act : ActInv s
  x : XInv s
  levels : s.levels = u.levels
  shrinkable : s.shrinkable = u.shrinkable
  analyzed : s.analyzed.size = u.analyzed.size
  sz : SzMono s u

theorem WS.sfr {Φ : (Nat → Bool) → Prop} {u s t : Solver} (h : WS Φ u s) (hf : SFr t s) : WS Φ u t :=
  ⟨hf.same.sinv h.inv, fun c hc => by
      rw [hf.same.invSAt]; exact h.inv0 c ((hf.same.inDB c).mp hc),
    by rw [hf.same.asg]; exact h.unfl, h.mono.trans hf.irrMono, fun j => by rw [hf.bits]; exact h.bits j,
    hf.clause.trans h.clause, hf.flg.trans h.flg, hf.marks.trans h.marks, hf.ll.trans h.ll,
    by unfold refsL; rw [hf.same.arena]; exact h.refs, h.act.of_dec hf.act hf.same.asg hf.same.vars hf.same.inDB hf.dec hf.fx hf.ukey,
    h.x.congr hf.same.arena hf.same.watches hf.li, hf.same.levels.trans h.levels, hf.same.shrinkable.trans h.shrinkable, hf.same.analyzed.trans h.analyzed,
    hf.sz.trans h.sz⟩

theorem propagateBeyondLoop_lkey {K : Solver → Prop} (hb : BeyondHooks K) : ∀ (s : Solver) (hs : K s) (i : Nat),
    LKey (propagateBeyondLoop hb s hs i).1 = LKey s := by
  intro s hs i
  fun_induction propagateBeyondLoop hb s hs i with
  | case1 s hs i hi lit ih => rw [ih, propagateLiteral_li s none true lit]
  | case2 => rfl

theorem solver_assign_unflushed (s : Solver) (probing : Bool) (k : UInt32) (bb : Bool) (x : Lit) (rr : UInt32)
    (hk : k ≠ 0) : (s.assign probing k bb x rr).asg.unflushed = s.asg.unflushed := by
  rw [assign_eq, ite_eq_right (by simpa using hk)]
  exact asg_assign_unflushed _ _ _ _ _ _ hk

theorem decideOnW_spec {Φ : (Nat → Bool) → Prop} {u s W : Solver} (h : WS Φ u s)
    (hp : s.propagate = s.trailL.length) (hS : SFr W { s with level := s.level + 1 }) (idx : UInt32)
    (hg : idx.toNat < s.vars.toNat ∧ s.asg.values.get! (LIT idx).toNat = 0 ∧
      nvF s.flags s.asg idx.toNat = false) :
    WS Φ u (W.decideOn idx) := by
  obtain ⟨hidx', hval', hg⟩ := hg
  unfold decideOn
  show WS Φ u ((W.pushFrame (if W.decidePhase idx then LIT idx else NOT (LIT idx))).assign W.probing W.level
      false (if W.decidePhase idx then LIT idx else NOT (LIT idx)) DECISION_REASON)
  have ha : W.asg = s.asg := hS.same.asg
  have hv : W.vars = s.vars := hS.same.vars
  have hsmall := h.inv.ws.varsBound
  have hvalid : ∀ b : Bool, s.ValidLit (if b then LIT idx else NOT (LIT idx)) := by
    intro b; unfold ValidLit; cases b
    · simp only [Bool.false_eq_true, ite_false]; rw [IDX_NOT, IDX_LIT_toNat _ (by omega)]; exact hidx'
    · simp only [ite_true]; rw [IDX_LIT_toNat _ (by omega)]; exact hidx'
  have hun := unassigned_of_value h.inv.core hval' (W.decidePhase idx)
  obtain ⟨p1, p2, p3, p4, _, p6, p7, _, _, _⟩ := pushAssign_spec (W := W) h.inv (Nat.zero_le _) h.inv0 hp ha
    hS.same.arena hS.same.watches hS.same.delayed hv hS.same.options hS.same.propagate hS.same.frameTrail
    hS.same.level hS.same.frameDecision (hvalid (W.decidePhase idx)) hun W.probing (hfu := hS.same.frameUsed)
    (hlvs := hS.same.levels)
  have hk0 : W.level ≠ 0 := by
    have hsl := h.inv.level_small
    rw [hS.same.level]; intro e
    have := congrArg UInt32.toNat e
    rw [show ({ s with level := s.level + 1 } : Solver).level = s.level + 1 from rfl, UInt32.toNat_add] at this
    simp at this; omega
  have hsz0 : SzMono (W.pushFrame (if W.decidePhase idx then LIT idx else NOT (LIT idx))) s := sz_cast hS.sz
  have hsz1 := (assign_sz (W.pushFrame (if W.decidePhase idx then LIT idx else NOT (LIT idx))) W.probing W.level
    false (if W.decidePhase idx then LIT idx else NOT (LIT idx)) DECISION_REASON).trans (hsz0.trans h.sz)
  refine ⟨p1, p2, ?_, h.mono.trans p3, h.bits.trans p4, by rw [p6, hS.clause]; exact h.clause,
    by rw [p7, hS.flg]; exact h.flg, by rw [assign_marks]; exact hS.marks.trans h.marks,
    by rw [assign_lastLearned]; exact hS.ll.trans h.ll, ?_, ?_, ?_,
    by rw [assign_levels]; exact hS.same.levels.trans h.levels, by rw [assign_shrinkable]; exact hS.same.shrinkable.trans h.shrinkable, by rw [assign_analyzed]; exact hS.same.analyzed.trans h.analyzed,
    hsz1⟩
  rotate_left 2
  · have hWf : actF W.flags = actF s.flags := hS.act
    have hs1 : ActInv ({ s with level := s.level + 1 } : Solver) :=
      ActInv.of_key (s := s) (actKey_eq rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) rfl rfl) h.act
    have hW : ActInv W := hs1.of_dec hS.act hS.same.asg hS.same.vars hS.same.inDB hS.dec hS.fx hS.ukey
    have hvL := hvalid (W.decidePhase idx)
    generalize hL : (if W.decidePhase idx then LIT idx else NOT (LIT idx)) = L at hun hvL ⊢
    have hP : ActInv (W.pushFrame L) :=
      ActInv.of_key (s := W) (actKey_eq rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) rfl rfl) hW
    have hIL : (IDX L).toNat = idx.toNat := by
      rw [← hL]; split
      · exact IDX_LIT_toNat _ (by omega)
      · rw [IDX_NOT]; exact IDX_LIT_toNat _ (by omega)
    have hPa : (W.pushFrame L).asg = s.asg := ha
    have hPv : (W.pushFrame L).vars = s.vars := hv
    have hN : nvF (W.pushFrame L).flags (W.pushFrame L).asg (IDX L).toNat = false := by
      rw [hIL, hPa]
      have := hg
      unfold nvF at this ⊢
      rw [show (W.pushFrame L).flags = W.flags from rfl, hWf]; exact this
    exact hP.assign (core_congr hPa hPv h.inv.core) (by unfold ValidLit; rw [hPv]; exact hvL)
      ⟨fun e => hun.1 (by unfold IsTrue at e ⊢; rw [hPa] at e; exact e),
       fun e => hun.2 (by unfold IsFalse at e ⊢; rw [hPa] at e; exact e)⟩ hN _ _ _ _
  · have h1 : XInv ({ s with level := s.level + 1 } : Solver) := h.x.congr (s := s) rfl rfl rfl
    have h2 : XInv W := h1.congr hS.same.arena hS.same.watches hS.li
    exact h2.congr (s := W) (by rw [assign_arena]; rfl) (by rw [assign_watches]; rfl) (by rw [assign_lkey]; rfl)
  · rw [solver_assign_unflushed _ _ _ _ _ _ hk0]
    show W.asg.unflushed = 0
    rw [ha]; exact h.unfl
  · unfold refsL; rw [assign_arena]
    show W.arena.chain 0 W.arena.sizeWards = _
    rw [hS.same.arena]; exact h.refs

theorem decideW_spec {Φ : (Nat → Bool) → Prop} {u s : Solver} (h : WS Φ u s)
    (hp : s.propagate = s.trailL.length) (hu : s.asg.unassigned ≠ 0) (hd : DecPre s) :
    WS Φ u (s.decide hd) := by
  rw [decide_eq]
  have hS0 : SFr s.decideStart { s with level := s.level + 1 } := by unfold decideStart; split <;> sf_rfl
  obtain ⟨d1, d2⟩ := decide_parts h.inv h.act hu hS0 (decPre_decideStart hd)
  exact decideOnW_spec h hp d1 _ d2

theorem frame_flg {s t : Solver} (h : Frame t s) : Flg t = Flg s := by
  simp [Flg, h.options, h.inconsistent, h.watching, h.probing, h.importLit, h.importBits, h.vars, h.exportMap,
    h.extend, h.extended, h.eliminated, h.etrail]

theorem pbc_spec {Φ : (Nat → Bool) → Prop} {K : Solver → Prop} (hb : BeyondHooks K) {u s : Solver} (hs : K s)
    (h : WS Φ u s) :
    WS Φ u (s.propagateBeyondConflicts hb hs) ∧
      (s.propagateBeyondConflicts hb hs).propagate = (s.propagateBeyondConflicts hb hs).trailL.length := by
  unfold propagateBeyondConflicts
  dsimp only
  have h0 : SFr ({ s with ticks := 0 } : Solver) s := by sf_rfl
  have hw0 := h.sfr h0
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ := propagateBeyondLoop_spec (Φ := Φ) hb
    { s with ticks := 0 } (hb.ticks s hs) s.propagate (hw0.inv.setProp hw0.inv.levelOK.propLe (Nat.le_refl _))
    hw0.inv0 hw0.inv.levelOK.propLe
  have hlk := propagateBeyondLoop_lkey hb { s with ticks := 0 } (hb.ticks s hs) s.propagate
  generalize hR : propagateBeyondLoop hb { s with ticks := 0 } (hb.ticks s hs) s.propagate = R
    at l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 hlk ⊢
  obtain ⟨r, i⟩ := R
  dsimp only at l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 hlk ⊢
  subst l8
  have l10' : SzMono { r with propagate := r.trailL.length } { s with ticks := 0 } := sz_cast l10
  have hW : WS Φ u { r with propagate := r.trailL.length } :=
    ⟨l1, l5, l6 hw0.unfl, (hw0.mono.trans l4.irrMono).trans (IrrMono.of_eq rfl rfl rfl), hw0.bits.trans l3, l2.clause.trans hw0.clause,
      (frame_flg l2).trans hw0.flg, l2.marks.trans hw0.marks, l2.lastLearned.trans hw0.ll, l4.refs.trans hw0.refs,
      ActInv.of_key (s := r) (actKey_eq rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) rfl rfl) (hw0.act.of_step l9 l2.vars l4 l2.extend l2.importLit l2.importBits),
      (hw0.x.of_dbrel l4 hlk).congr (s := r) rfl rfl rfl, l2.levels.trans hw0.levels, l2.shrinkable.trans hw0.shrinkable, (congrArg U32Vec.size l2.analyzed).trans hw0.analyzed,
      l10'.trans hw0.sz⟩
  exact ⟨hW.sfr (by sf_rfl), rfl⟩

theorem warmupLoop_spec {Φ : (Nat → Bool) → Prop} {u : Solver} {K W : Solver → Prop} (hk : WarmHooks K W)
    (s : Solver) (hW : W s) (hw : s.warming = true) (hs : s.stable = true) (h : WS Φ u s)
    (hp : s.propagate = s.trailL.length) :
    WS Φ u (warmupLoop hk s hW hw hs) ∧
      (warmupLoop hk s hW hw hs).propagate = (warmupLoop hk s hW hw hs).trailL.length :=
  warmupLoop_induct hk (fun t => WS Φ u t ∧ t.propagate = t.trailL.length)
    (fun _ hd _ hu ⟨h, hp⟩ => pbc_spec hk.beyond _ (decideW_spec h hp hu hd)) s hW hw hs ⟨h, hp⟩

theorem WS.searchInv {Φ : (Nat → Bool) → Prop} {u t : Solver} (h : WS Φ u t) (hS : SearchInv Φ u)
    (hinv : ∀ c, t.InDB c → t.InvS c) : SearchInv Φ t :=
  ⟨h.inv, hinv, clean_of_bits h.bits hS.clean, by rw [h.clause]; exact hS.clauseEmpty,
    fun e => hS.incons (by rw [← Flg.inconsistent h.flg]; exact e), by rw [Flg.watching h.flg]; exact hS.watching,
    hS.imp.flg h.flg, hS.marks.congr h.marks (Flg.vars h.flg), hS.ll.congr h.ll h.refs,
    h.act, h.x, by rw [h.levels]; exact hS.levelsEmpty, by rw [h.shrinkable]; exact hS.shrinkEmpty, by rw [h.analyzed]; exact hS.anaEmpty,
    hS.cap.mono h.sz (Flg.vars h.flg)⟩

/-- Without unflushed units the first decision level starts at trail position `0`. -/
theorem frames0_zero {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) (hu : s.asg.unflushed = 0)
    (h : 0 < s.framesL.length) : s.framesL[0] = 0 := by
  apply Classical.byContradiction; intro hf
  have hL := hs.levelOK
  have hle : s.framesL[0] ≤ s.trailL.length :=
    Nat.le_trans (hL.framesLe _ (List.getElem_mem _)) hL.propLe
  have ht : 0 < s.trailL.length := by omega
  obtain ⟨l, hl⟩ : ∃ l, s.trailL[0]? = some l := ⟨_, List.getElem?_eq_getElem ht⟩
  have hpl := hL.pushLe 0 l hl
  have hp0 : s.pushLevel 0 = 0 := by
    unfold pushLevel
    rw [List.countP_eq_zero]
    intro f hfm hf0
    have hsort := hL.sorted
    obtain ⟨f0, rest, e⟩ : ∃ f0 rest, s.framesL = f0 :: rest := by
      cases hc : s.framesL with
      | nil => rw [hc] at h; simp at h
      | cons f0 rest => exact ⟨f0, rest, rfl⟩
    have hf0' : s.framesL[0] = f0 := by simp [e]
    rw [e] at hfm hsort
    have hfle : f ≤ 0 := by simpa using hf0
    rcases List.mem_cons.mp hfm with rfl | hm
    · exact hf (by rw [hf0']; omega)
    · have := (List.pairwise_cons.mp hsort).1 f hm
      exact hf (by rw [hf0']; omega)
  rw [hp0] at hpl
  exact trail_lvl_pos hs hu (List.mem_of_getElem? hl) (by omega)

/-- `kissat_warmup` from the root level with an empty trail. -/
theorem warmup_spec {Φ : (Nat → Bool) → Prop} {u : Solver} {K W : Solver → Prop} (hk : WarmHooks K W)
    (hst : u.stable = true) (hWc : W u)
    (hS : SearchInv Φ u) (hc : u.inconsistent = false) (ht : u.trailL = []) (hp : u.propagate = 0) :
    SearchInv Φ (u.warmup hk hst hWc) ∧ IMono u (u.warmup hk hst hWc) ∧
      (u.warmup hk hst hWc).inconsistent = false ∧
      (u.warmup hk hst hWc).level = 0 ∧ (u.warmup hk hst hWc).trailL = [] ∧
      (u.warmup hk hst hWc).propagate = 0 := by
  have hu0 : u.asg.unflushed = 0 := by
    have hcnt := (ufCount_iff u).mp hS.inv.rsizes.ufc
    rw [ht] at hcnt
    exact UInt32.toNat_inj.mp (by rw [← hcnt]; rfl)
  have hWu : WS Φ u u :=
    ⟨hS.inv, fun c hc => by have := hS.invS c hc; unfold InvS at this; rw [hp] at this; exact this, hu0,
      IrrMono.refl _, BitsShrink.refl _, rfl, rfl, rfl, rfl, rfl, hS.act, hS.x, rfl, rfl, rfl, SzMono.refl _⟩
  unfold warmup
  dsimp only
  have hs1 : SFr (INC! ({ u with warming := true } : Solver) warmups) u := by sf_rfl
  have hW1 := hWu.sfr hs1
  have hp1 : (INC! ({ u with warming := true } : Solver) warmups).propagate =
      (INC! ({ u with warming := true } : Solver) warmups).trailL.length := by
    rw [hs1.same.propagate, hp]; unfold trailL; rw [hs1.same.asg]; rw [← trailL, ht]; rfl
  obtain ⟨hw, hpw⟩ :=
    warmupLoop_spec hk (INC! ({ u with warming := true } : Solver) warmups) (hk.start u hWc) rfl hst hW1 hp1
  generalize warmupLoop hk (INC! ({ u with warming := true } : Solver) warmups) (hk.start u hWc) rfl hst = w
    at hw hpw ⊢
  have hfin : ∀ t : Solver, SearchInv Φ t → IMono u t → t.inconsistent = false → t.level = 0 →
      t.trailL = [] → t.propagate = 0 →
      SearchInv Φ ({ t with warming := false } : Solver) ∧ IMono u ({ t with warming := false } : Solver) ∧
      ({ t with warming := false } : Solver).inconsistent = false ∧ ({ t with warming := false } : Solver).level = 0 ∧
      ({ t with warming := false } : Solver).trailL = [] ∧ ({ t with warming := false } : Solver).propagate = 0 := by
    intro t a1 a2 a3 a4 a5 a6
    have hf : SFr ({ t with warming := false } : Solver) t := by sf_rfl
    exact ⟨hf.searchInv a1, a2.trans hf.imono, a3, a4, a5, a6⟩
  have hwc : w.inconsistent = false := by rw [Flg.inconsistent hw.flg]; exact hc
  by_cases hl : w.level = 0
  · have he : w.backtrackWithoutUpdatingPhases 0 = w := by
      unfold backtrackWithoutUpdatingPhases; simp [hl]
    rw [he]
    have htw := trail_nil_of_unflushed hw.inv hl hw.unfl
    have hpw0 : w.propagate = 0 := by rw [hpw, htw]; rfl
    refine hfin w (hw.searchInv hS (fun c hc => ?_)) (IMono.of hw.mono hw.flg) hwc hl htw hpw0
    unfold InvS; rw [hpw0]; exact hw.inv0 c hc
  · have hlt : (0 : UInt32) < w.level := by
      rw [UInt32.lt_iff_toNat_lt]
      have : w.level.toNat ≠ 0 := fun e => hl (UInt32.toNat_inj.mp (by simpa using e))
      simp; omega
    have hfl : 0 < w.framesL.length := by rw [hw.inv.levelOK.len]; exact UInt32.lt_iff_toNat_lt.mp hlt
    have e0 : ∀ h', w.framesL[(0 : UInt32).toNat]'h' = 0 := fun _ => frames0_zero hw.inv hw.unfl hfl
    obtain ⟨b1, b2, b3, b4, b5⟩ := backtrack_spec hw.inv hlt (P := 0) hw.inv0 (Nat.le_of_eq (e0 _))
    have ba := backtrack_anaSide w 0
    have bx := backtrack_auxSide w 0
    have by' := backtrack_xSide w 0
    have bz := backtrackWUP_sz w 0
    generalize w.backtrackWithoutUpdatingPhases 0 = t at b1 b2 b3 b4 b5 ba bx by' bz ⊢
    have htt := trail_nil_of_unflushed b1 b2 (b5.unflushed.trans hw.unfl)
    have hp0 : t.propagate = 0 := by rw [b3, e0]
    have hinv0 : ∀ c, t.InDB c → t.InvSAt 0 c := by
      intro c hc; have := b4 c hc; unfold InvS at this; rw [hp0] at this; exact this
    have hWt : WS Φ u t :=
      ⟨b1, hinv0, b5.unflushed.trans hw.unfl, hw.mono.trans b5.irrMono,
        fun j => by rw [b5.aBits]; exact hw.bits j,
        (anaSide_clause ba).trans hw.clause, (flg_of_anaSide ba).trans hw.flg,
        (auxSide_marks bx).trans hw.marks, (auxSide_ll bx).trans hw.ll,
        by unfold refsL; rw [auxSide_arena bx]; exact hw.refs, b5.actInv (ukey_of_sides ba bx) hw.act,
        hw.x.congr (auxSide_arena bx) (xSide_watches by') (xSide_li by'), (anaSide_levels ba).trans hw.levels, (anaSide_shrinkable ba).trans hw.shrinkable, (congrArg U32Vec.size (anaSide_analyzed ba)).trans hw.analyzed,
        bz.trans hw.sz⟩
    exact hfin t (hWt.searchInv hS b4) (IMono.of hWt.mono hWt.flg) (by rw [Flg.inconsistent hWt.flg]; exact hc) b2 htt hp0

/-- `kissat_walk` (with or without warming up). -/
theorem walk_ok (Φ : (Nat → Bool) → Prop) {K W : Solver → Prop} (hk : WarmHooks K W) : WalkOK Φ hk := by
  intro t hst hWt hS hc h0 ht hp
  unfold walkG
  split
  · exact Or.inr ⟨hS, IMono.refl _, hc⟩
  · split
    · obtain ⟨w1, w2, w3, w4, w5, w6⟩ := warmup_spec hk hst hWt hS hc ht hp
      obtain ⟨a1, a2, a3⟩ := walkingPhase_spec w1 w3 w4 w5 w6
      exact Or.inr ⟨a1, w2.trans a2, a3⟩
    · exact Or.inr (walkingPhase_spec hS hc h0 ht hp)

end Solver
end LeanKissat
