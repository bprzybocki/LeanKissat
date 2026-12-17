import LeanKissat.Proofs.Decide
import LeanKissat.Proofs.ExtSem
import LeanKissat.Proofs.SizesSearch

/-!
# Restarts, propagation and analysis at the search level
-/

namespace LeanKissat
namespace Solver

theorem updateFocusedRestartLimit_sf (s : Solver) : SFr s.updateFocusedRestartLimit s := by
  unfold updateFocusedRestartLimit; dsimp only; sf_fields

theorem updateTargetAndBestPhases_sf (s : Solver) : SFr s.updateTargetAndBestPhases s := by
  have h : ∀ f : Solver → Prop, (∀ t : Solver, SFr t s → f t) → f s.updateTargetAndBestPhases := by
    intro f hf
    unfold updateTargetAndBestPhases saveTargetPhases saveBestPhases
    split
    · exact hf s (SFr.refl _)
    · dsimp only
      split <;> split <;> exact hf _ (by sf_rfl)
  exact h (fun t => SFr t s) (fun t ht => ht)

/-! ### The clause database facts through backtracking and propagation -/

theorem XInv.of_dbrel {s t : Solver} (h : DBRel s t) (hl : LKey t = LKey s) (hx : XInv s) :
    XInv t := by
  have hL : LiveSub s t := fun r hr => ⟨(h.live r).mp hr, by
    unfold Arena.redundant Arena.flag; rw [h.word0 r ((h.live r).mp hr)]⟩
  refine ⟨hx.li.mono (LKey.li hl) hL, hx.fr.mono (LKey.fr hl) hL (fun x hx => by rw [h.refs]; exact hx),
    fun r hr => ?_, fun a b hab => hx.btaut a b ((h.bins a b).mp hab),
    hx.rclr.of_word0 (fun r hr => ⟨(h.live r).mp hr, h.word0 r ((h.live r).mp hr)⟩)⟩
  · have hr' := (h.live r).mp hr
    exact (hx.taut r hr').perm (h.perm r hr')

theorem propLoop_li (ignore : Option Ref) (beyond probing jump : Bool) (level : UInt32) (notLit : Lit) :
    ∀ (ws : WVec) (p q : Nat) (a : Asg) (arena : Arena) (delayed : U32Vec) (s : Solver) (ticks : UInt64)
      (res : Option CRef),
    LKey (propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res).s = LKey s := by
  intro ws p q a arena delayed s ticks res
  fun_induction propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res
  all_goals first
    | rfl
    | (rename_i ih; rw [ih]; done)
    | (rename_i ih; rw [ih]; dsimp (config := {zetaDelta := true}) only; split <;>
        first | rfl | exact markFixedLiteral_lkey _ _)

theorem propagateLiteral_li (s : Solver) (ig : Option Ref) (b : Bool) (lit : Lit) :
    LKey (s.propagateLiteral ig b lit).1 = LKey s := by
  unfold propagateLiteral
  dsimp only
  exact propLoop_li _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem searchPropagateLoop_li (bound : Nat) : ∀ (s : Solver) (i : Nat),
    LKey (searchPropagateLoopG bound s i).1 = LKey s := by
  intro s i
  fun_induction searchPropagateLoopG bound s i with
  | case1 s i h lit s' res hp hr => rw [← propagateLiteral_li s none false lit, hp]
  | case2 s i h lit s' res hp hr ih => rw [ih, ← propagateLiteral_li s none false lit, hp]
  | case3 s i h => rfl

theorem updateConflictsAndTrail_li (s : Solver) (c : Option CRef) (f cc : Bool) :
    LKey (s.updateConflictsAndTrail c f cc) = LKey s := by
  unfold updateConflictsAndTrail
  split
  · dsimp only; split <;> (try split) <;> (try split) <;> rfl
  · split <;> rfl

theorem searchPropagate_li (s : Solver) : LKey s.searchPropagateG.1 = LKey s := by
  rw [searchPropagate_eq]
  have h := searchPropagateLoop_li s.vars.toNat { s with ticks := 0 } s.propagate
  generalize searchPropagateLoopG s.vars.toNat { s with ticks := 0 } s.propagate = R at h
  obtain ⟨u, c, i⟩ := R
  rw [searchPropFinish_eq]
  unfold spTail
  dsimp only
  have e := updateConflictsAndTrail_li ({ u with propagate := i }.updateSearchPropagationStatistics s.propagate) c
    true true
  split
  · exact e.trans h
  · exact e.trans h

theorem probingPropagate_li (s : Solver) :
    LKey (s.probingPropagateG none true).1 = LKey s := by
  unfold probingPropagateG
  dsimp only
  rw [propagateTrailLoopG_none]
  have h := searchPropagateLoop_li s.vars.toNat { s with ticks := 0 } s.propagate
  generalize searchPropagateLoopG s.vars.toNat { s with ticks := 0 } s.propagate = R at h ⊢
  obtain ⟨u, c, i⟩ := R
  dsimp only
  rw [updateConflictsAndTrail_li]; exact h

theorem propagateTrailLoop_lkey (bound : Nat) (ignore : Option Ref) : ∀ (s : Solver) (i : Nat),
    LKey (propagateTrailLoopG bound ignore s i).1 = LKey s := by
  intro s i
  fun_induction propagateTrailLoopG bound ignore s i with
  | case1 s i hi lit s' res hpl hs => rw [← propagateLiteral_li s ignore false lit, hpl]
  | case2 s i hi lit s' res hpl hs ih => rw [ih, ← propagateLiteral_li s ignore false lit, hpl]
  | case3 => rfl

theorem probingPropagate_lkey (s : Solver) (ignore : Option Ref) (flush : Bool) :
    LKey (s.probingPropagateG ignore flush).1 = LKey s := by
  unfold probingPropagateG
  dsimp only
  have h := propagateTrailLoop_lkey s.vars.toNat ignore { s with ticks := 0 } s.propagate
  generalize propagateTrailLoopG s.vars.toNat ignore { s with ticks := 0 } s.propagate = R at h ⊢
  obtain ⟨u, c, i⟩ := R
  dsimp only
  rw [updateConflictsAndTrail_li]; exact h

/-- Backtracking to the root level (restarts, `reduce`). -/
theorem backtrack0_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s)
    (hl : s.level ≠ 0) :
    SearchInv Φ (s.backtrackWithoutUpdatingPhases 0) ∧ IrrMono s (s.backtrackWithoutUpdatingPhases 0) ∧
    (s.backtrackWithoutUpdatingPhases 0).level = 0 := by
  have hlt : (0 : UInt32) < s.level := by
    rw [UInt32.lt_iff_toNat_lt]
    have : s.level.toNat ≠ 0 := fun e => hl (UInt32.toNat_inj.mp (by simpa using e))
    simp; omega
  have hfl : 0 < s.framesL.length := by rw [h.inv.levelOK.len]; exact UInt32.lt_iff_toNat_lt.mp hlt
  obtain ⟨b1, b2, _, b4, b5⟩ := backtrack_spec h.inv hlt (P := s.framesL[0]'hfl)
    (fun c hc => invSAt_mono (h.invS c hc) (h.inv.levelOK.framesLe _ (List.getElem_mem _))) (Nat.le_refl _)
  have ba := backtrack_anaSide s 0
  have bx := backtrack_auxSide s 0
  have by' := backtrack_xSide s 0
  have bz := backtrackWUP_sz s 0
  generalize s.backtrackWithoutUpdatingPhases 0 = t at bz b1 b2 b4 b5 ba bx by' ⊢
  have hcl : t.clause = s.clause := by have := ba; simp only [anaSide, Prod.mk.injEq] at this; exact this.1
  have hflg : Flg t = Flg s := flg_of_anaSide ba
  refine ⟨⟨b1, b4, fun i b hb => ?_, by rw [hcl]; exact h.clauseEmpty,
    fun e => h.incons (by rw [← Flg.inconsistent hflg]; exact e), by rw [Flg.watching hflg]; exact h.watching,
    h.imp.flg hflg, h.marks.congr (auxSide_marks bx) (Flg.vars hflg),
    h.ll.congr (auxSide_ll bx) (by unfold refsL; rw [auxSide_arena bx]), b5.actInv (ukey_of_sides ba bx) h.act,
    h.x.congr (auxSide_arena bx) (xSide_watches by') (xSide_li by'), by rw [anaSide_levels ba]; exact h.levelsEmpty, by rw [anaSide_shrinkable ba]; exact h.shrinkEmpty, by rw [anaSide_analyzed ba]; exact h.anaEmpty,
    h.cap.mono bz (Flg.vars hflg)⟩,
    b5.irrMono, b2⟩
  unfold abit abits; rw [b5.aBits]; exact h.clean i b hb

theorem backtrack_incons (s : Solver) (L : UInt32) :
    (s.backtrackWithoutUpdatingPhases L).inconsistent = s.inconsistent :=
  Flg.inconsistent (flg_of_anaSide (backtrack_anaSide s L))

theorem reuseTrail_spec (s : Solver) (hd : DecPre s) (hl : s.level.toNat < 2 ^ 32) (hu : s.asg.unassigned ≠ 0)
    (hsm : s.vars.toNat < 2 ^ 31) (hv : s.asg.values.get! (LIT DISCONNECT).toNat = 0) :
    SFr (s.reuseTrail hd).2 s ∧ (s.reuseTrail hd).1.toNat ≤ s.level.toNat := by
  unfold reuseTrail
  dsimp only [Id.run]
  split
  · exact ⟨SFr.refl _, Nat.zero_le _⟩
  · have h1 := nextDecisionVariable_sf s hd hu hsm hv
    generalize s.nextDecisionVariable hd = R at h1 ⊢
    obtain ⟨nx, s1⟩ := R
    have hl1 : s1.level = s.level := h1.same.level
    dsimp only at h1 ⊢
    split
    · exact ⟨h1, by rw [← hl1]; exact forIn_range_inc_le _ _ (by rw [hl1]; exact hl)⟩
    · exact ⟨h1, by rw [← hl1]; exact forIn_range_inc_le _ _ (by rw [hl1]; exact hl)⟩

/-- Backtracking to a level at most the current one. -/
theorem backtrackLe_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) {L : UInt32}
    (hL : L.toNat ≤ s.level.toNat) :
    SearchInv Φ (s.backtrackWithoutUpdatingPhases L) ∧ IrrMono s (s.backtrackWithoutUpdatingPhases L) := by
  by_cases he : s.level = L
  · have : s.backtrackWithoutUpdatingPhases L = s := by unfold backtrackWithoutUpdatingPhases; simp [he]
    rw [this]; exact ⟨h, IrrMono.refl _⟩
  have hlt : L < s.level := by
    rw [UInt32.lt_iff_toNat_lt]
    have : L.toNat ≠ s.level.toNat := fun e => he (UInt32.toNat_inj.mp e).symm
    omega
  have hfl : L.toNat < s.framesL.length := by rw [h.inv.levelOK.len]; exact UInt32.lt_iff_toNat_lt.mp hlt
  obtain ⟨b1, _, _, b4, b5⟩ := backtrack_spec h.inv hlt (P := s.framesL[L.toNat]'hfl)
    (fun c hc => invSAt_mono (h.invS c hc) (h.inv.levelOK.framesLe _ (List.getElem_mem _))) (Nat.le_refl _)
  have ba := backtrack_anaSide s L
  have bx := backtrack_auxSide s L
  have by' := backtrack_xSide s L
  have bz := backtrackWUP_sz s L
  generalize s.backtrackWithoutUpdatingPhases L = t at bz b1 b4 b5 ba bx by' ⊢
  have hcl : t.clause = s.clause := by have := ba; simp only [anaSide, Prod.mk.injEq] at this; exact this.1
  have hflg : Flg t = Flg s := flg_of_anaSide ba
  refine ⟨⟨b1, b4, fun i b hb => ?_, by rw [hcl]; exact h.clauseEmpty,
    fun e => h.incons (by rw [← Flg.inconsistent hflg]; exact e), by rw [Flg.watching hflg]; exact h.watching,
    h.imp.flg hflg, h.marks.congr (auxSide_marks bx) (Flg.vars hflg),
    h.ll.congr (auxSide_ll bx) (by unfold refsL; rw [auxSide_arena bx]), b5.actInv (ukey_of_sides ba bx) h.act,
    h.x.congr (auxSide_arena bx) (xSide_watches by') (xSide_li by'), by rw [anaSide_levels ba]; exact h.levelsEmpty, by rw [anaSide_shrinkable ba]; exact h.shrinkEmpty, by rw [anaSide_analyzed ba]; exact h.anaEmpty,
    h.cap.mono bz (Flg.vars hflg)⟩,
    b5.irrMono⟩
  unfold abit abits; rw [b5.aBits]; exact h.clean i b hb

theorem restart_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) (hu : s.asg.unassigned ≠ 0)
    (hd : DecPre s) :
    SearchInv Φ (s.restart hd) ∧ IMono s (s.restart hd) ∧ (s.restart hd).inconsistent = s.inconsistent := by
  unfold restart
  have h1 : SFr (INC! s restarts) s := by sf_rfl
  have hd1 : DecPre (INC! s restarts) := decPre_key (s := s) rfl hd
  dsimp only
  have hs1 := h1.searchInv h
  obtain ⟨r1, r2⟩ := reuseTrail_spec (INC! s restarts) hd1 (by have := hs1.inv.level_small; omega)
    (by rw [h1.same.asg]; exact hu) (by have := hs1.inv.ws.varsBound; omega) (values_disconnect hs1.inv)
  generalize (INC! s restarts).reuseTrail hd1 = R at r1 r2 ⊢
  obtain ⟨L, s2⟩ := R
  dsimp only at r1 r2 ⊢
  have h2 := (updateTargetAndBestPhases_sf s2).trans r1
  unfold backtrackInConsistentState
  have hs2 := h2.searchInv hs1
  obtain ⟨b1, b2⟩ := backtrackLe_spec hs2 (L := L) (by rw [h2.same.level]; exact r2)
  generalize ht : s2.updateTargetAndBestPhases.backtrackWithoutUpdatingPhases L = t at b1 b2 ⊢
  have hm : IMono s t := (h1.imono.trans h2.imono).trans
    ⟨b2, IMap.of_flg (by rw [← ht]; exact flg_of_anaSide (backtrack_anaSide _ L))⟩
  have hi : t.inconsistent = s.inconsistent := by
    rw [← ht, backtrack_incons, Flg.inconsistent h2.flg, Flg.inconsistent h1.flg]
  split
  · exact ⟨(updateFocusedRestartLimit_sf t).searchInv b1, hm.trans (updateFocusedRestartLimit_sf t).imono,
      by rw [Flg.inconsistent (updateFocusedRestartLimit_sf t).flg, hi]⟩
  · exact ⟨b1, hm, hi⟩

theorem updateScoresLoop_spec {f : U32Vec} {a : Asg} {n : Nat} {q : Queue} (hn : n < 2 ^ 30)
    (hb : ∀ v, actF f v = true → v < n) : ∀ (s : Solver) (i : Nat), actF s.flags = actF f →
    DecW f a n q s.scores → (∀ v, v < i → actF f v = true → s.scores.cont v = true) →
    updateScoresLoop n s i = { s with scores := (updateScoresLoop n s i).scores } ∧
    DecW f a n q (updateScoresLoop n s i).scores ∧
    (∀ v, v < n → actF f v = true → (updateScoresLoop n s i).scores.cont v = true) := by
  intro s i
  fun_induction updateScoresLoop n s i with
  | case1 s i hi idx s' ih =>
    intro hf hw hc
    have hidx : idx.toNat = i := by
      simp only [idx]; exact UInt32.toNat_ofNat_of_lt' (by show i < 4294967296; omega)
    have hact : s.isActive idx = actF f i := by
      show actF s.flags idx.toNat = _; rw [hf, hidx]
    have key : s' = { s with scores := s'.scores } ∧ actF s'.flags = actF f ∧ DecW f a n q s'.scores ∧
        (∀ v, v < i + 1 → actF f v = true → s'.scores.cont v = true) := by
      simp only [s']
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        have hsz := Heap.WFc.size_le hw.wf
        have hv := hw.hvars
        obtain ⟨u1, u2, _, _, _, u6, u7⟩ := Heap.push_spec s.scores hw.wf idx
          (by rw [hidx]; have := hw.hsize; omega) hcond.2 (by omega)
        rw [hidx] at u7
        refine ⟨rfl, hf, ⟨hw.queue, hw.qsize, u1, by rw [u2]; exact hw.hsize, by show (s.scores.push idx).vars ≤ n; omega, fun v hv' => ?_, hw.ql, hw.ssize⟩, ?_⟩
        · rw [u6] at hv'
          simp only [Bool.or_eq_true, beq_iff_eq] at hv'
          rcases hv' with hv' | rfl
          · exact hw.sound v hv'
          · rw [hidx]
            have ha : actF f i = true := by rw [← hact]; exact hcond.1
            exact ⟨hb i ha, by unfold nvF; rw [ha]; rfl⟩
        · intro v hv' ha
          show (s.scores.push idx).cont v = true
          rw [u6, hidx]
          simp only [Bool.or_eq_true, beq_iff_eq]
          by_cases e : v = i
          · exact Or.inr e
          · exact Or.inl (hc v (by omega) ha)
      · rename_i hcond
        refine ⟨rfl, hf, hw, fun v hv' ha => ?_⟩
        by_cases e : v = i
        · subst e
          have h1 : s.isActive idx = true := by rw [hact]; exact ha
          rw [h1] at hcond
          simp only [Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at hcond
          rw [← hidx, ← Heap.contains_eq]; simpa using hcond
        · exact hc v (by omega) ha
    obtain ⟨k1, k2, k3, k4⟩ := key
    obtain ⟨r1, r2, r3⟩ := ih k2 k3 k4
    refine ⟨?_, r2, r3⟩
    rw [r1]
    generalize (updateScoresLoop n s' (i + 1)).scores = H
    rw [k1]
  | case2 s i hi =>
    intro _ hw hc
    exact ⟨rfl, hw, fun v hv ha => hc v (by omega) ha⟩

/-- `kissat_update_scores` puts every active variable on the heap. -/
theorem updateScores_spec (s : Solver) (hn : s.vars.toNat < 2 ^ 30) {f : U32Vec} {a : Asg} {q : Queue}
    (hf : actF s.flags = actF f) (hb : ∀ v, actF f v = true → v < s.vars.toNat)
    (hw : DecW f a s.vars.toNat q s.scores) (st : Bool) (hv : Queue.QVA (actF f) s.vars.toNat (asgF a) st q) :
    s.updateScores = { s with scores := s.updateScores.scores } ∧
    DecF f a s.vars.toNat q s.updateScores.scores st := by
  obtain ⟨r1, r2, r3⟩ := updateScoresLoop_spec hn hb s 0 hf hw (fun v hv => absurd hv (by omega))
  exact ⟨r1, r2.toF st (fun _ v hv ha _ => r3 v hv ha) hv⟩

theorem updateScoresLoop_eq (n : Nat) : ∀ (s : Solver) (i : Nat),
    updateScoresLoop n s i = { s with scores := (updateScoresLoop n s i).scores } := by
  intro s i
  fun_induction updateScoresLoop n s i with
  | case1 s i hi idx s' ih =>
    rw [ih]
    have k1 : s' = { s with scores := s'.scores } := by simp only [s']; split <;> rfl
    generalize (updateScoresLoop n s' (i + 1)).scores = H
    rw [k1]
  | case2 s i hi => rfl

theorem updateScoresLoop_pos (n : Nat) : ∀ (s : Solver) (i : Nat),
    (updateScoresLoop n s i).scores.pos.size = s.scores.pos.size := by
  intro s i
  fun_induction updateScoresLoop n s i with
  | case1 s i hi idx s' ih =>
    rw [ih]; simp only [s']; split
    · exact Heap.push_pos_size _ _
    · rfl
  | case2 s i hi => rfl

theorem updateScoresLoop_hsize (n : Nat) : ∀ (s : Solver) (i : Nat),
    (updateScoresLoop n s i).scores.size = s.scores.size := by
  intro s i
  fun_induction updateScoresLoop n s i with
  | case1 s i hi idx s' ih =>
    rw [ih]; simp only [s']; split
    · exact Heap.push_hsize _ _
    · rfl
  | case2 s i hi => rfl

theorem updateScores_sf (s : Solver) (hn : s.vars.toNat < 2 ^ 30) : SFr s.updateScores s := by
  have e : s.updateScores = { s with scores := s.updateScores.scores } := updateScoresLoop_eq _ s 0
  have hd : DecStep s.updateScores s := fun hA hD => by
    have := (updateScores_spec s hn rfl hA.bound hD.toW s.stable hD.vq).2
    rw [e]; exact this
  have hp := updateScoresLoop_pos s.vars.toNat s 0
  have hh := updateScoresLoop_hsize s.vars.toNat s 0
  have hf : SFrF s.updateScores s := by
    rw [e]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp hh⟩
  exact hf.sfr hd

theorem initAverages_sf (u : Solver) : SFr u.initAverages u := by unfold initAverages; sf_rfl
theorem initReluctant_sf (u : Solver) : SFr u.initReluctant u := by unfold initReluctant; sf_rfl

theorem conflictsPlus_sf (s : Solver) (d : UInt64) : SFr (s.conflictsPlus d).2 s := by sf_fields

theorem modifyAverages_sf (s : Solver) (f : Averages → Averages) : SFr (s.modifyAverages f) s := by
  unfold modifyAverages; sf_rfl

theorem updateModeLimit_sf (s : Solver) (d : UInt64) : SFr (s.updateModeLimit d) s := by
  unfold updateModeLimit
  refine SFr.trans (b := (if s.initAverages.limits.modeCount &&& 1 != 0 then _ else _)) (by sf_rfl) ?_
  refine SFr.trans ?_ (initAverages_sf s)
  split
  · dsimp only; sf_rfl
  · dsimp only; sf_fields

theorem updateModeLimit_q (s : Solver) (d : UInt64) :
    (s.updateModeLimit d).queue = s.queue ∧ (s.updateModeLimit d).scores = s.scores ∧
    (s.updateModeLimit d).flags = s.flags ∧ (s.updateModeLimit d).asg = s.asg ∧
    (s.updateModeLimit d).vars = s.vars ∧ (s.updateModeLimit d).stable = s.stable := by
  unfold updateModeLimit
  generalize hI : s.initAverages = u
  have hu : u.queue = s.queue ∧ u.scores = s.scores ∧ u.flags = s.flags ∧ u.asg = s.asg ∧ u.vars = s.vars ∧
      u.stable = s.stable := by
    rw [← hI]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  split
  · exact hu
  · dsimp only
    simp only [conflictsPlus_queue, conflictsPlus_scores, conflictsPlus_flags, conflictsPlus_asg, conflictsPlus_vars,
      conflictsPlus_stable]
    exact hu

/-- Resetting the search cursor (`kissat_reset_search_of_queue`, on a non-empty queue). -/
theorem resetSearch_sf (s : Solver) (hu : s.asg.unassigned ≠ 0) : SFr { s with queue := s.queue.resetSearch } s :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hA hD => by
    obtain ⟨v, hv, h1, _⟩ := hA.exists_active hu
    exact ⟨Queue.resetSearch_ok hD.queue, hD.qsize, hD.wf, hD.hsize, hD.hvars, hD.sound, hD.complete,
      hD.vq.resetSearch ⟨v, hv, h1⟩ s.vars.toNat_lt, hD.ssize⟩, rfl, rfl, SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩

/-- Staying in focused mode. -/
theorem toFocused_sf {s t : Solver} (h : SFrF t s) (hq : t.queue = s.queue) (hh : t.scores = s.scores)
    (hs : t.stable = false) (hs0 : s.stable = false) : SFr t s :=
  h.sfr (fun _ hD => by rw [hq, hh, hs]; rw [hs0] at hD; exact hD)

/-- `kissat_update_scores` on a stable-mode state re-establishes the heap completeness. -/
theorem stableScores_sf (s0 Y : Solver) (hY : SFrF Y s0) (yq : Y.queue = s0.queue)
    (yh : Y.scores = s0.scores) (yf : Y.flags = s0.flags) (yv : Y.vars = s0.vars) (ys : Y.stable = true)
    (hn : s0.vars.toNat < 2 ^ 30) : SFr Y.updateScores s0 := by
  have hnY : Y.vars.toNat < 2 ^ 30 := by rw [yv]; exact hn
  refine ((updateScores_sf _ hnY).fields.trans hY).sfr (fun hA hD => ?_)
  have e := updateScoresLoop_eq Y.vars.toNat Y 0
  obtain ⟨_, hd⟩ := updateScores_spec Y hnY (f := s0.flags) (a := s0.asg) (q := s0.queue) (by rw [yf])
    (fun v hv => by rw [yv]; exact hA.bound v hv) (by rw [yv, yh]; exact hD.toW) true (by rw [yv]; exact hD.vq.stable)
  have eq' : Y.updateScores.queue = s0.queue := by unfold updateScores; rw [e]; exact yq
  have es : Y.updateScores.stable = true := by unfold updateScores; rw [e]; exact ys
  rw [eq', es]; rw [yv] at hd; exact hd

/-- Switching to stable mode: `kissat_update_scores` re-establishes the heap completeness. -/
theorem toStable_sf (s0 Z : Solver) (d : UInt64) (hZ : SFrF Z s0) (hZq : Z.queue = s0.queue)
    (hZh : Z.scores = s0.scores) (hZf : Z.flags = s0.flags) (hZv : Z.vars = s0.vars) (hZs : Z.stable = true)
    (hn : s0.vars.toNat < 2 ^ 30) :
    SFr ((Z.updateModeLimit d).initReluctant.updateScores) s0 := by
  obtain ⟨q1, q2, q3, _, q5, q6⟩ := updateModeLimit_q Z d
  exact stableScores_sf s0 _ ((initReluctant_sf _).fields.trans ((updateModeLimit_sf _ _).fields.trans hZ))
    (q1.trans hZq) (q2.trans hZh) (q3.trans hZf) (q5.trans hZv) (q6.trans hZs) hn

/-- The mode-dependent part of `kissat_switch_search_mode`. -/
def switchTail (s : Solver) (δ : UInt64) : Solver :=
  if s.stable then
    let u := { s with stable := false }.updateModeLimit δ
    ({ u with queue := u.queue.resetSearch } : Solver).updateFocusedRestartLimit
  else ({ s with stable := true }.updateModeLimit δ).initReluctant.updateScores

/-- The start of `kissat_switch_search_mode`. -/
def switchPre (t : Solver) : Solver :=
  { INC! t switched with
    limits := { (INC! t switched).limits with modeCount := (INC! t switched).limits.modeCount + 1 } }

/-- The end of `kissat_switch_search_mode`. -/
def switchFinish (g : Solver) : Solver :=
  (g.modifyAverages fun a => { a with savedDecisions := g.stats.decisions }).startRandomSequence

theorem switchSearchMode_eq (t : Solver) :
    t.switchSearchMode =
      switchFinish (switchTail (switchPre t) ((switchPre t).stats.search_ticks - (switchPre t).mode.ticks)) := by
  unfold switchSearchMode switchTail switchPre switchFinish; rfl

/-- Switching from stable to focused mode resets the search cursor (`kissat_reset_search_of_queue`). -/
theorem toFocusedSwitch_sf (s : Solver) (d : UInt64) (hu : s.asg.unassigned ≠ 0) :
    SFr ({ (({ s with stable := false } : Solver).updateModeLimit d) with
      queue := (({ s with stable := false } : Solver).updateModeLimit d).queue.resetSearch } : Solver) s := by
  obtain ⟨q1, q2, -, -, -, q6⟩ := updateModeLimit_q ({ s with stable := false } : Solver) d
  have h1 : SFrF ({ s with stable := false } : Solver) s :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
  have h2 : SFrF (({ s with stable := false } : Solver).updateModeLimit d) s := (updateModeLimit_sf _ d).fields.trans h1
  have h3 : SFrF ({ (({ s with stable := false } : Solver).updateModeLimit d) with
      queue := (({ s with stable := false } : Solver).updateModeLimit d).queue.resetSearch } : Solver)
      (({ s with stable := false } : Solver).updateModeLimit d) :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
  have hF := h3.trans h2
  refine hF.sfr (fun hA hD => ?_)
  change DecF s.flags s.asg s.vars.toNat ((({ s with stable := false } : Solver).updateModeLimit d).queue.resetSearch)
    (({ s with stable := false } : Solver).updateModeLimit d).scores
    (({ s with stable := false } : Solver).updateModeLimit d).stable
  rw [q1, q2, q6]
  obtain ⟨v, hv, h1, _⟩ := hA.exists_active hu
  exact ⟨Queue.resetSearch_ok hD.queue, hD.qsize, hD.wf, hD.hsize, hD.hvars, hD.sound, fun e => by simp at e,
    hD.vq.resetSearch ⟨v, hv, h1⟩ s.vars.toNat_lt, hD.ssize⟩

theorem switchPre_sf (s : Solver) : SFr (switchPre s) s :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, DecStep.of_eq rfl rfl rfl,
    rfl, rfl, SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩

theorem switchSearchMode_sf (s : Solver) (hn : s.vars.toNat < 2 ^ 30) (hu : s.asg.unassigned ≠ 0) :
    SFr s.switchSearchMode s := by
  rw [switchSearchMode_eq]
  unfold switchFinish
  refine (startRandomSequence_sf _).trans ((modifyAverages_sf _ _).trans ?_)
  unfold switchTail
  split
  · exact (updateFocusedRestartLimit_sf _).trans ((toFocusedSwitch_sf (switchPre s) _ hu).trans (switchPre_sf s))
  · -- to stable mode: `kissat_update_scores` puts every active variable on the heap
    refine toStable_sf s _ _ ?_ ?_ ?_ ?_ ?_ ?_ hn
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
    all_goals rfl


theorem U32Vec.toList_eq_view (a : U32Vec) : a.toList = a.view := by
  apply List.ext_getElem
  · simp [U32Vec.toList, (Sorting.U32Vec.toArray_spec a).1]
  · intro i h1 h2
    simp [U32Vec.toList, U32Vec.getElem_view]

/-- The reordering only lists active variables. -/
theorem sortActive_act (s : Solver) (w : FloatArray) :
    ∀ i, i < (s.sortActiveVariablesByWeight w).size →
      actF s.flags ((s.sortActiveVariablesByWeight w).get! i).toNat = true := by
  have key : ∀ x ∈ (s.sortActiveVariablesByWeight w).view, s.isActive x = true := by
    unfold sortActiveVariablesByWeight
    dsimp only [Id.run]
    refine id_bind_inv (Q := fun r : U32Vec => ∀ x ∈ r.view, s.isActive x = true)
      (P := fun r : U32Vec => ∀ x ∈ r.view, s.isActive x = true) ?_ ?_
    · apply forIn_range_inv (fun r : U32Vec => ∀ x ∈ r.view, s.isActive x = true)
      · intro i r hr
        try dsimp only
        split
        · rename_i ha
          intro x hx
          change x ∈ (r.push (UInt32.ofNat i)).view at hx
          rw [U32Vec.view_push] at hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hr x hx
          · simp at hx; rw [hx]; exact ha
        · exact hr
      · intro x hx
        have : U32Vec.empty.view = [] := List.eq_nil_of_length_eq_zero (by simp [U32Vec.length_view]; rfl)
        rw [this] at hx; simp at hx
    · intro r hr
      have perm : ∀ less hirr, ∀ x ∈ (Sorting.sortU32 less hirr r).view, x ∈ r.view := fun less hirr x hx => by
        rw [← U32Vec.toList_eq_view] at hx ⊢; exact (Sorting.sortU32_perm less hirr r).mem_iff.mp hx
      split
      · exact fun x hx => hr x (perm _ _ x hx)
      · exact fun x hx => hr x (perm _ _ x hx)
  exact fun i hi => key _ (U32Vec.get!_mem_view _ _ hi)

theorem dec_of_queue2 {f : U32Vec} {a : Asg} {n : Nat} {q q' : Queue} {h : Heap} {st : Bool}
    (hd : DecF f a n q h st)
    (hq : Queue.QOK (goodV f a n) q' ∧ q'.prev.size = q.prev.size ∧ q'.next.size = q.next.size ∧
      Queue.QVA (actF f) n (asgF a) st q' ∧ q'.stamps.size = q.stamps.size) :
    DecF f a n q' h st :=
  dec_of_queue hd hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2

/-- An invariant kept by each move of `reorderMovesP` holds after the moves. -/
theorem reorderMovesP_inv (s : Solver) (sorted : U32Vec) (P : Queue → Prop)
    (step : ∀ i q, i < sorted.size → P q →
      P (q.moveToFrontP (sorted.get! i) (s.value (LIT (sorted.get! i)) != 0))) (i : Nat) (q : Queue)
    (hq : P q) : P (s.reorderMovesP sorted i q) := by
  rw [reorderMovesP]
  by_cases hi : i < sorted.size
  · rw [ite_eq_left hi]; exact reorderMovesP_inv s sorted P step (i + 1) _ (step i q hi hq)
  · rw [ite_eq_right hi]; exact hq
termination_by sorted.size - i

theorem reorderFocused_sf (s : Solver) : SFr s.reorderFocusedP s := by
  have hact := sortActive_act s s.computeWeights
  unfold reorderFocusedP
  dsimp only
  have hsz := reorderMovesP_inv _ (s.sortActiveVariablesByWeight s.computeWeights)
    (fun q : Queue => q.prev.size = s.queue.prev.size ∧ q.next.size = s.queue.next.size)
    (fun i q _ hq => by
      obtain ⟨m1, m2⟩ := Queue.moveToFrontP_sizes q ((s.sortActiveVariablesByWeight s.computeWeights).get! i)
        (({ s with queue := {} } : Solver).value (LIT ((s.sortActiveVariablesByWeight s.computeWeights).get! i)) != 0)
      exact ⟨m1.trans hq.1, m2.trans hq.2⟩) 0 s.queue ⟨rfl, rfl⟩
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hA hD => ?_, rfl, rfl,
    SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl hsz.1 hsz.2 rfl⟩
  refine dec_of_queue2 hD ?_
  refine reorderMovesP_inv _ _ (fun q : Queue => Queue.QOK (goodV s.flags s.asg s.vars.toNat) q ∧
    q.prev.size = s.queue.prev.size ∧ q.next.size = s.queue.next.size ∧
    Queue.QVA (actF s.flags) s.vars.toNat (asgF s.asg) s.stable q ∧ q.stamps.size = s.queue.stamps.size)
    ?_ 0 _ ⟨hD.queue, rfl, rfl, hD.vq, rfl⟩
  intro i q hi hq
  have hg : goodV s.flags s.asg s.vars.toNat ((s.sortActiveVariablesByWeight s.computeWeights).get! i) := by
    have h1 := hact i hi
    exact ⟨hA.bound _ h1, by unfold nvF; rw [show actF s.flags _ = true from h1]; rfl⟩
  obtain ⟨m1, m2⟩ := Queue.moveToFrontP_sizes q ((s.sortActiveVariablesByWeight s.computeWeights).get! i)
    (({ s with queue := {} } : Solver).value (LIT ((s.sortActiveVariablesByWeight s.computeWeights).get! i)) != 0)
  exact ⟨Queue.moveToFrontP_ok hq.1 hg _, m1.trans hq.2.1, m2.trans hq.2.2.1,
    hq.2.2.2.1.moveToFrontP hg.1 (hact i hi) (value_asgF _ _ (hq.2.2.2.1.small hg.1 (hact i hi))),
    (Queue.moveToFrontP_ssize _ _ _).trans hq.2.2.2.2⟩

theorem update_hok {n : Nat} {h0 h : Heap} (hh : HOK n h0 h) {idx : UInt32} (hi : idx.toNat < n) (sc : Float) :
    HOK n h0 (h.update idx sc) := by
  obtain ⟨u1, u2, _, _, _, u6, u7⟩ := Heap.update_spec h hh.1 idx sc (by have := hh.2.1; omega)
  exact ⟨u1, by rw [u2]; exact hh.2.1, by have := hh.2.2.1; omega, by funext v; rw [u6]; exact congrFun hh.2.2.2 v⟩

theorem dec_of_heap {f : U32Vec} {a : Asg} {n : Nat} {q : Queue} {h h' : Heap} {st : Bool}
    (hd : DecF f a n q h st) (hh : HOK n h h') : DecF f a n q h' st :=
  ⟨hd.queue, hd.qsize, hh.1, hh.2.1, hh.2.2.1, fun v hv => hd.sound v (by rw [← hh.2.2.2]; exact hv),
    fun hst v hv h1 h2 => by rw [hh.2.2.2]; exact hd.complete hst v hv h1 h2, hd.vq, hd.ssize⟩

theorem reorderStable_pos (s : Solver) : s.reorderStable.scores.pos.size = s.scores.pos.size := by
  unfold reorderStable rescaleScores
  dsimp only [Id.run]
  have e0 : (rescalePair s.scores s.scinc).1.pos.size = s.scores.pos.size := by
    unfold rescalePair; dsimp only; rw [(Heap.rescale_eq _ _).2.1]
  refine id_bind_inv (Q := fun h : Heap => h.pos.size = s.scores.pos.size)
    (P := fun h : Heap => h.pos.size = s.scores.pos.size) ?_ (fun _ h => h)
  apply forIn_range_inv' (fun h : Heap => h.pos.size = s.scores.pos.size)
  · intro k h hk hh
    try dsimp only
    exact (Heap.update_pos_size _ _ _).trans hh
  · exact e0

theorem reorderStable_hsize (s : Solver) : s.reorderStable.scores.size = s.scores.size := by
  unfold reorderStable rescaleScores
  dsimp only [Id.run]
  have e0 : (rescalePair s.scores s.scinc).1.size = s.scores.size := by
    unfold rescalePair; dsimp only; rw [(Heap.rescale_eq _ _).2.2.2]
  refine id_bind_inv (Q := fun h : Heap => h.size = s.scores.size)
    (P := fun h : Heap => h.size = s.scores.size) ?_ (fun _ h => h)
  apply forIn_range_inv' (fun h : Heap => h.size = s.scores.size)
  · intro k h hk hh
    try dsimp only
    exact (Heap.update_hsize _ _ _).trans hh
  · exact e0

theorem reorderStable_sf (s : Solver) : SFr s.reorderStable s := by
  have hpos := reorderStable_pos s
  have hhs := reorderStable_hsize s
  have e : s.reorderStable = { s with scores := s.reorderStable.scores, scinc := s.reorderStable.scinc } := by
    unfold reorderStable rescaleScores; rfl
  have hsz : SzMono s.reorderStable s := by
    rw [e]; exact SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpos hhs
  unfold reorderStable rescaleScores at hsz ⊢
  dsimp only [Id.run] at hsz ⊢
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hA hD => ?_, rfl, rfl, hsz⟩
  refine dec_of_heap hD ?_
  have hYf : ({ s with scores := (rescalePair s.scores s.scinc).1, scinc := (rescalePair s.scores s.scinc).2 } : Solver).flags = s.flags := rfl
  have hact := sortActive_act ({ s with scores := (rescalePair s.scores s.scinc).1, scinc := (rescalePair s.scores s.scinc).2 } : Solver) s.computeWeights
  generalize ({ s with scores := (rescalePair s.scores s.scinc).1, scinc := (rescalePair s.scores s.scinc).2 } : Solver) = Y at hYf hact ⊢
  generalize Y.sortActiveVariablesByWeight s.computeWeights = V at hact ⊢
  rw [hYf] at hact
  refine id_bind_inv (Q := fun h : Heap => HOK s.vars.toNat s.scores h)
    (P := fun h : Heap => HOK s.vars.toNat s.scores h) ?_ (fun _ h => h)
  apply forIn_range_inv' (fun h : Heap => HOK s.vars.toNat s.scores h)
  · intro k h hk hh
    try dsimp only
    exact update_hok hh (hA.bound _ (hact _ (by omega))) _
  · exact rescalePair_hok ⟨hD.wf, hD.hsize, hD.hvars, rfl⟩ s.scinc

theorem reorder_sf (s : Solver) : SFr s.reorderP s := by
  unfold reorderP
  dsimp only
  have h1 : SFr (if (INC! s reordered).stable then (INC! s reordered).reorderStable
      else (INC! s reordered).reorderFocusedP) s := by
    split
    · exact (reorderStable_sf _).trans (by sf_rfl)
    · exact (reorderFocused_sf _).trans (by sf_rfl)
  generalize (if (INC! s reordered).stable then (INC! s reordered).reorderStable
      else (INC! s reordered).reorderFocusedP) = u at h1 ⊢
  split
  · exact h1
  · exact (show SFr _ (u.conflictsPlus _).2 by sf_rfl).trans ((conflictsPlus_sf _ _).trans h1)

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-- The solver stopped with `unknown` (flags checked by the search loop). -/
def Flagged (t : Solver) : Prop := t.overflowed = true ∨ t.outOfResources = true

theorem searchProp_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) :
    IMono s s.searchPropagateG.1 ∧
    (s.searchPropagateG.2 = none → SearchInv Φ s.searchPropagateG.1 ∧
      s.searchPropagateG.1.propagate = s.searchPropagateG.1.trailL.length) ∧
    (∀ c, s.searchPropagateG.2 = some c → AStepPre Φ s.searchPropagateG.1 c ∧
      (s.searchPropagateG.1.inconsistent = true → ¬ ∃ β, Φ β) ∧
      ImportOK s.searchPropagateG.1 ∧ MarksClean s.searchPropagateG.1 ∧ LLOK s.searchPropagateG.1 ∧
      ActInv s.searchPropagateG.1 ∧ XInv s.searchPropagateG.1 ∧ CapS s.searchPropagateG.1) := by
  have sp := searchPropagate_spec h.inv h.invS
  have hli := searchPropagate_li s
  have hib := searchPropagate_importBits h.inv h.invS
  have hex := searchPropagate_exportMap h.inv h.invS
  have hxt := searchPropagate_extend h.inv h.invS
  obtain ⟨hx1, hx2, hx3⟩ := searchPropagate_ext4 h.inv h.invS
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := searchPropagate_side h.inv h.invS
  obtain ⟨-, -, nf1, nf2, nf3⟩ := searchPropagate_nf h.inv h.invS
  have hlvs := searchPropagate_levels h.inv h.invS
  have hshv := searchPropagate_shrinkable h.inv h.invS
  have hanv := searchPropagate_analyzed h.inv h.invS
  have hsz := searchPropagate_sz h.inv h.invS
  generalize s.searchPropagateG = R at hsz sp q1 q2 q3 q4 q5 q6 hib hex hxt hx1 hx2 hx3 nf1 nf2 nf3 hli hlvs hshv hanv ⊢
  obtain ⟨t, res⟩ := R
  dsimp only at hsz sp q1 q2 q3 q4 q5 q6 hib hex hxt hx1 hx2 hx3 nf1 nf2 nf3 hli hlvs hshv hanv ⊢
  have hX : XInv t := h.x.of_dbrel sp.db hli
  have himp : ImportOK t := h.imp.congr sp.importLit hib sp.vars hex (h9 := sp.options)
  have hmk : MarksClean t := h.marks.congr nf1 sp.vars
  have hll : LLOK t := h.ll.congr nf2 nf3
  have hact : ActInv t := h.act.of_step sp.act sp.vars sp.db hxt sp.importLit hib
  refine ⟨⟨sp.db.irrMono, ⟨sp.importLit, hib, hxt⟩⟩, fun hn => ?_, fun c hc => ?_⟩
  · obtain ⟨n1, n2⟩ := sp.none hn
    refine ⟨⟨sp.inv, n2, clean_of_bits q4 h.clean, by rw [q1]; exact h.clauseEmpty,
      fun e => h.incons (by rw [← q5 hn]; exact e), by rw [q2]; exact h.watching, himp, hmk, hll, hact, hX,
      by rw [hlvs]; exact h.levelsEmpty, by rw [hshv]; exact h.shrinkEmpty, by rw [hanv]; exact h.anaEmpty,
      h.cap.mono hsz sp.vars⟩, n1⟩
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := sp.some c hc
    have hfr : t.framesL = s.framesL := by unfold framesL; rw [sp.frameTrail]
    refine ⟨⟨⟨sp.inv.toA, StaleOK.of_sinv sp.inv,
      StaleC.of_strict sp.inv.core sp.inv.reasons c (fun k hk => ConflictOK.lit_false g1 hk), g1, ⟨_, fun f hf => ?_, fun d hd => g4 d hd.inDB⟩, sp.inv.levelLt, by rw [q2]; exact h.watching⟩,
      clean_of_bits q4 h.clean, by rw [q1]; exact h.clauseEmpty, hmk, hll, by rw [hlvs]; exact h.levelsEmpty, by rw [hshv]; exact h.shrinkEmpty, by rw [hanv]; exact h.anaEmpty⟩,
      fun e => ?_, himp, hmk, hll, hact, hX, h.cap.mono hsz sp.vars⟩
    · rw [hfr] at hf; have := h.inv.levelOK.framesLe f hf; omega
    · rcases q6 e with e' | e'
      · exact h.incons e'
      · exact root_conflict_unsat sp.inv g1 e'

/-- At a conflict of `search_propagate`, every clause, the conflict too, has the watch invariant. -/
theorem searchProp_wiAll {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) (c : CRef)
    (hc : s.searchPropagateG.2 = some c) : WiAll s.searchPropagateG.1 := by
  have sp := searchPropagate_spec h.inv h.invS
  generalize s.searchPropagateG = R at sp hc ⊢
  obtain ⟨t, res⟩ := R
  dsimp only at sp hc ⊢
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := sp.some c hc
  have hfr : t.framesL = s.framesL := by unfold framesL; rw [sp.frameTrail]
  refine ⟨_, fun f hf => ?_, g4⟩
  rw [hfr] at hf; have := h.inv.levelOK.framesLe f hf; omega

theorem analyze_cons (s : Solver) (c : CRef) (h : (s.analyzeP c).1 = 0) : s.inconsistent = false := by
  unfold analyzeP at h
  cases hs : s.inconsistent
  · rfl
  · rw [ite_eq_left hs] at h; simp at h

theorem searchProp_incons {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s)
    (hn : s.searchPropagateG.2 = none) : s.searchPropagateG.1.inconsistent = s.inconsistent := by
  obtain ⟨_, _, _, _, q5, _⟩ := searchPropagate_side h.inv h.invS
  exact q5 hn

theorem searchAnalyze_spec {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (hA : AStepPre Φ s c)
    (hinc : s.inconsistent = true → ¬ ∃ β, Φ β) (himp : ImportOK s)
    (hmk : MarksClean s) (hll : LLOK s) (hact : ActInv s) (hx : XInv s) (hcap : CapS s) :
    ((s.analyzeP c).1 = 20 → ¬ ∃ β, Φ β) ∧ ((s.analyzeP c).1 = 0 ∨ (s.analyzeP c).1 = 20) ∧
    ((s.analyzeP c).1 = 0 → Flagged (s.analyzeP c).2 ∨
      (SearchInv Φ (s.analyzeP c).2 ∧ IMono s (s.analyzeP c).2 ∧ (s.analyzeP c).2.inconsistent = false)) := by
  obtain ⟨a1, a2, a3⟩ := analyze_spec hA hinc
  refine ⟨a1, a2, fun h0 => ?_⟩
  rcases a3 h0 with h' | h' | co
  · exact Or.inl (Or.inl h')
  · exact Or.inl (Or.inr h')
  · right
    refine ⟨⟨co.inv, co.invS, co.clean, co.clauseEmpty, fun e => hinc (by rw [← Flg.inconsistent co.incons]; exact e),
      by rw [Flg.watching co.incons]; exact hA.cpre.watching, 
      himp.flg co.incons, hmk.congr co.marks (Flg.vars co.incons), co.ll hll, co.act hact, co.x hx, co.levelsEmpty, co.shrinkEmpty, co.anaEmpty,
      hcap.mono co.sz (Flg.vars co.incons)⟩,
      ⟨co.mono, IMap.of_flg co.incons⟩,
      by rw [Flg.inconsistent co.incons]; exact analyze_cons s c h0⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-! ### Coverage of the input and continuation of the search -/

/-- The internal literal of a CNF literal under the import map of `s`. -/
def cnfLit (s : Solver) (l : Std.Sat.Literal Nat) : Lit :=
  if l.2 then s.importLit.get! (l.1 + 1) else NOT (s.importLit.get! (l.1 + 1))

/-- An assignment of the internal literals that is consistent and satisfies the irredundant clauses
  and the root-level true literals of `s`. -/
structure TauOK (s : Solver) (τ : Lit → Bool) : Prop where
  neg : ∀ x, τ (NOT x) = !τ x
  irr : ∀ d, s.InIrrDB d → ∃ x ∈ d, τ x = true
  roots : ∀ x, s.RootTrue x → τ x = true

/-- Every clause of the input `F` is a tautology or, under every assignment satisfying the
  irredundant clauses and the root-level units of `s`, has an imported literal whose internal literal
  (under the import map of `s`) is true (the coverage of the input before any variable is
  eliminated). -/
def CovI (F : Std.Sat.CNF Nat) (s : Solver) : Prop :=
  ∀ c ∈ F.clauses.toList,
    (∃ v, (v, true) ∈ c.literals ∧ (v, false) ∈ c.literals) ∨
    ∀ τ, TauOK s τ → ∃ l ∈ c.literals, s.Imported (l.1 + 1) ∧ τ (s.cnfLit l) = true

/-- The external variable `e` is imported and not eliminated. -/
abbrev LiveImp (s : Solver) (e : Nat) : Prop := s.Imported e

/-- The assignment `α` of the external variables agrees with the assignment `τ` of the internal
  literals on the imported variables that are not eliminated. -/
def AgreeE (s : Solver) (τ : Lit → Bool) (α : Nat → Bool) : Prop :=
  ∀ e, s.LiveImp e → α e = τ (s.importLit.get! e)

/-- The assignments of the external variables that satisfy the irredundant clauses and the
  root-level units of `s` (on the variables that are not eliminated). -/
def GS (s : Solver) (α : Nat → Bool) : Prop := ∃ τ, TauOK s τ ∧ s.AgreeE τ α

/-- The extension stack of `s`, from the top. -/
def extTop (s : Solver) : List Extension := s.extend.toList.reverse

/-- The coverage of the input `F`: running the extension stack on a partial assignment all of whose
  completions satisfy the irredundant clauses and the root-level units yields a partial assignment
  all of whose completions satisfy `F`. -/
def CovS (F : Std.Sat.CNF Nat) (s : Solver) : Prop := Ext.Rec F s.extTop s.GS

theorem NEGATED_NOT' (x : UInt32) : NEGATED (NOT x) = !NEGATED x := by
  unfold NEGATED NOT
  by_cases h : x &&& 1 = 0
  · have e : (x ^^^ 1) &&& 1 = 1 := by revert h; bv_k
    rw [e, h]; decide
  · have e1 : x &&& 1 = 1 := by revert h; bv_k
    have e : (x ^^^ 1) &&& 1 = 0 := by revert h; bv_k
    rw [e, e1]; decide

theorem NEGATED_LIT' (v : UInt32) : NEGATED (LIT v) = false := by
  unfold NEGATED LIT
  have : (v <<< 1) &&& 1 = 0 := by bv_k
  rw [this]; decide

/-- The internal literal of an imported external variable whose internal variable is unassigned is
  positive. -/
theorem importLit_pos {t : Solver} (_hc : t.Core) (hU : UnitsOK t) {e : Nat} (he : t.Imported e)
    (hun : ¬ t.IsTrue (t.importLit.get! e) ∧ ¬ t.IsTrue (NOT (t.importLit.get! e))) :
    NEGATED (t.importLit.get! e) = false := by
  rcases hU.2.2.1 e he with ⟨x, hx, ex, _⟩ | ⟨i, hi, ei⟩
  · rw [← ex, hU.1.lit hx (by rw [ex]; exact he)]; exact NEGATED_LIT' _
  · exfalso
    have hr := (hU.2.1 i hi).2.1
    unfold intLit at hr
    dsimp only at hr
    rw [ei] at hr
    split at hr
    · exact hun.2 hr
    · exact hun.1 hr

/-- Two imported literals of unassigned internal variables with complementary internal literals
  belong to the same external variable with opposite signs. -/
theorem cnfLit_compl {t : Solver} (hU : UnitsOK t) (hsm : t.vars.toNat < 2 ^ 30) {l1 l2 : Std.Sat.Literal Nat}
    (h1 : t.Imported (l1.1 + 1)) (h2 : t.Imported (l2.1 + 1)) (hx : t.cnfLit l2 = NOT (t.cnfLit l1))
    (hun : ¬ t.IsTrue (t.cnfLit l1) ∧ ¬ t.IsTrue (NOT (t.cnfLit l1))) : l1.1 = l2.1 ∧ l1.2 ≠ l2.2 := by
  have hpu : ∀ l : Std.Sat.Literal Nat, ¬ t.IsTrue (t.cnfLit l) ∧ ¬ t.IsTrue (NOT (t.cnfLit l)) →
      ¬ t.IsTrue (t.importLit.get! (l.1 + 1)) ∧ ¬ t.IsTrue (NOT (t.importLit.get! (l.1 + 1))) := by
    intro l hl
    unfold cnfLit at hl
    cases e2 : l.2
    · rw [e2] at hl; simp only [Bool.false_eq_true, ite_false] at hl; rw [NOT_NOT] at hl; exact ⟨hl.2, hl.1⟩
    · rw [e2] at hl; simp only [ite_true] at hl; exact hl
  have hun2 : ¬ t.IsTrue (t.cnfLit l2) ∧ ¬ t.IsTrue (NOT (t.cnfLit l2)) := by
    rw [hx, NOT_NOT]; exact ⟨hun.2, hun.1⟩
  -- both imports are positive literals of unfixed variables exporting them
  have hexp : ∀ l : Std.Sat.Literal Nat, t.Imported (l.1 + 1) →
      ¬ t.IsTrue (t.importLit.get! (l.1 + 1)) ∧ ¬ t.IsTrue (NOT (t.importLit.get! (l.1 + 1))) →
      ∃ x < t.vars.toNat, (t.exportMap.get! x).toNat = l.1 + 1 ∧ t.importLit.get! (l.1 + 1) = LIT (UInt32.ofNat x) := by
    intro l hi hn
    rcases hU.2.2.1 _ hi with ⟨x, hxv, ex, _⟩ | ⟨i, hi', ei⟩
    · exact ⟨x, hxv, ex, by rw [← ex]; exact hU.1.lit hxv (by rw [ex]; exact hi)⟩
    · exfalso
      have hr := (hU.2.1 i hi').2.1
      unfold intLit at hr; dsimp only at hr; rw [ei] at hr
      split at hr
      · exact hn.2 hr
      · exact hn.1 hr
  obtain ⟨x1, hx1, ex1, il1⟩ := hexp l1 h1 (hpu l1 hun)
  obtain ⟨x2, hx2, ex2, il2⟩ := hexp l2 h2 (hpu l2 hun2)
  have hidx : IDX (t.cnfLit l2) = IDX (t.cnfLit l1) := by rw [hx, IDX_NOT]
  have hI : ∀ l : Std.Sat.Literal Nat, IDX (t.cnfLit l) = IDX (t.importLit.get! (l.1 + 1)) := fun l => by
    unfold cnfLit; split
    · rfl
    · rw [IDX_NOT]
  rw [hI, hI, il1, il2, UInt32.toNat_inj.mp (IDX_LIT_toNat _ (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega)),
    UInt32.toNat_inj.mp (IDX_LIT_toNat _ (by rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; omega))] at hidx
  have hxe : x1 = x2 := by
    have := congrArg UInt32.toNat hidx
    rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega),
      UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)] at this
    exact this.symm
  subst hxe
  have he : l1.1 = l2.1 := by omega
  refine ⟨he, fun e2 => ?_⟩
  have : t.cnfLit l2 = t.cnfLit l1 := by unfold cnfLit; rw [← he, e2]
  rw [this] at hx
  revert hx; unfold NOT; generalize t.cnfLit l1 = y; intro hx
  have : y ^^^ 1 ≠ y := by bv_k
  exact this hx.symm

/-- Coverage carries over from `s` to `t`. -/
def CovRel (s t : Solver) : Prop := ∀ F, CovS F s → CovS F t

theorem CovRel.refl (s : Solver) : CovRel s s := fun _ h => h

theorem CovRel.trans {a b c : Solver} (h1 : CovRel a b) (h2 : CovRel b c) : CovRel a c :=
  fun F h => h2 F (h1 F h)

/-- Coverage carries over when every assignment satisfying `t` satisfies `s`, and the import maps
  agree. -/
theorem CovRel.of_tau {s t : Solver} (hτ : ∀ τ, TauOK t τ → TauOK s τ) (hl : t.importLit = s.importLit)
    (hb : t.importBits = s.importBits) (he : t.extend = s.extend) : CovRel s t := by
  intro F hF
  unfold CovS extTop at *
  rw [he]
  refine hF.mono (fun α hα => ?_)
  obtain ⟨τ, hτt, hag⟩ := hα
  refine ⟨τ, hτ τ hτt, fun e he' => ?_⟩
  have : t.LiveImp e := by unfold LiveImp Imported at *; rw [hb]; exact he'
  rw [hag e this, hl]

theorem IMono.cov {s t : Solver} (h : IMono s t) (_ht : t.Core) : CovRel s t := by
  refine CovRel.of_tau (fun τ hτ => ⟨hτ.neg, fun d hd => ?_, fun x hx => hτ.roots x (h.mono.roots _ hx)⟩)
    h.imap.1 h.imap.2.1 h.imap.2.2
  have nb : ∀ x, t.RootTrue (NOT x) → τ x = true → False := fun x hn hx => by
    have := hτ.roots _ hn; rw [hτ.neg, hx] at this; simp at this
  rcases h.mono.irr d hd with ⟨x, hrx, hx⟩ | ⟨d', hd', hsub'⟩
  · rcases hx with hx | hx
    · exact ⟨x, hx, hτ.roots x hrx⟩
    · exact absurd (nb x hx (hτ.roots x hrx)) id
  · obtain ⟨y, hy, hty⟩ := hτ.irr d' hd'
    rcases hsub' y hy with hy' | hy'
    · exact ⟨y, hy', hty⟩
    · exact absurd (nb y hy' hty) id

/-- The search state `t` with formula `Φ'` continues the state `s` with formula `Φ`: refuting
  `Φ'` refutes `Φ`, and the coverage of every input carries over. -/
structure Cont (Φ : (Nat → Bool) → Prop) (s : Solver) (Φ' : (Nat → Bool) → Prop) (t : Solver) : Prop where
  unsat : (¬ ∃ β, Φ' β) → ¬ ∃ β, Φ β
  cov : CovRel s t

theorem Cont.refl (Φ : (Nat → Bool) → Prop) (s : Solver) : Cont Φ s Φ s := ⟨id, CovRel.refl s⟩

theorem Cont.trans {Φ Φ' Φ'' : (Nat → Bool) → Prop} {a b c : Solver} (h1 : Cont Φ a Φ' b) (h2 : Cont Φ' b Φ'' c) :
    Cont Φ a Φ'' c := ⟨fun h => h1.unsat (h2.unsat h), h1.cov.trans h2.cov⟩

theorem IMono.cont {Φ : (Nat → Bool) → Prop} {s t : Solver} (h : IMono s t) (ht : t.Core) : Cont Φ s Φ t :=
  ⟨id, h.cov ht⟩

/-- A satisfying end state of the search. -/
structure SATState (Φ : (Nat → Bool) → Prop) (s0 t : Solver) : Prop where
  inv : SInv Φ t
  invS : ∀ c, t.InDB c → t.InvS c
  prop : t.propagate = t.trailL.length
  unassigned : t.asg.unassigned = 0
  cov : CovRel s0 t
  imp : ImportOK t
  act : ActInv t

theorem SATState.trans_left {Φ : (Nat → Bool) → Prop} {a b t : Solver} (h1 : CovRel a b) (h2 : SATState Φ b t) :
    SATState Φ a t := ⟨h2.inv, h2.invS, h2.prop, h2.unassigned, h1.trans h2.cov, h2.imp, h2.act⟩

/-- The specification required from the result `r` of the `reduce` procedure on `s` (compaction
  renames the internal variables, so the formula may change). -/
def ReduceAt (Φ : (Nat → Bool) → Prop) (s : Solver) (r : UInt32 × Solver) : Prop :=
  SearchInv Φ s → s.propagate = s.trailL.length → (s.level = 0 → s.asg.unflushed = 0) →
    s.reducing = true → (r.1 = 20 → ¬ ∃ β, Φ β) ∧ (r.1 = 0 ∨ r.1 = 20) ∧
    (r.1 = 0 → Flagged r.2 ∨ ∃ Φ', SearchInv Φ' r.2 ∧ Cont Φ s Φ' r.2 ∧ r.2.inconsistent = false)

def ReduceOK (Φ : (Nat → Bool) → Prop) (red : Solver → UInt32 × Solver) : Prop :=
  ∀ s, ReduceAt Φ s (red s)

theorem updateConflictsAndTrail_unflushed (s : Solver) (f cc : Bool) (hf : f = true) (hl : s.level = 0) :
    (s.updateConflictsAndTrail none f cc).asg.unflushed = 0 := by
  subst hf
  show (if (true && s.level == 0 && s.asg.unflushed != 0) = true then s.flushTrail else s).asg.unflushed = 0
  by_cases h : s.asg.unflushed = 0
  · rw [ite_eq_right (by simp [h])]; exact h
  · rw [ite_eq_left (by simp [h, hl])]; rfl

theorem updateConflictsAndTrail_level (s : Solver) (c : Option CRef) (f cc : Bool) :
    (s.updateConflictsAndTrail c f cc).level = s.level := by
  unfold updateConflictsAndTrail
  split
  · dsimp only; split <;> (try split) <;> (try split) <;> rfl
  · split <;> rfl

/-- After a conflict-free search propagation at the root level the trail is flushed. -/
theorem searchPropagate_unflushed (s : Solver) (hn : s.searchPropagateG.2 = none)
    (hl : s.searchPropagateG.1.level = 0) : s.searchPropagateG.1.asg.unflushed = 0 := by
  unfold searchPropagateG at *
  dsimp only at *
  generalize searchPropagateLoopG _ _ _ = R at hn hl ⊢
  obtain ⟨u, c, i⟩ := R
  dsimp only at hn hl ⊢
  subst hn
  rw [ite_eq_right (by simp)] at hl ⊢
  rw [updateConflictsAndTrail_level] at hl
  exact updateConflictsAndTrail_unflushed _ true true rfl hl

theorem trail_nil_of_unflushed {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) (h0 : s.level = 0)
    (hu : s.asg.unflushed = 0) : s.trailL = [] := by
  have hc := (ufCount_iff s).mp hs.rsizes.ufc
  rw [hu] at hc
  have : s.trailL.countP (fun l => s.lvl l == 0) = s.trailL.length := by
    rw [List.countP_eq_length]
    intro l hl
    have := hs.levelOK.trueLe l (hs.core.trailTrue l hl)
    rw [h0] at this; simp at this; simp [this]
  rw [this] at hc
  exact List.eq_nil_of_length_eq_zero hc

theorem probingPropagate_unflushed (s : Solver) (ig : Option Ref) (hn : (s.probingPropagateG ig true).2 = none)
    (hl : (s.probingPropagateG ig true).1.level = 0) : (s.probingPropagateG ig true).1.asg.unflushed = 0 := by
  unfold probingPropagateG at *
  dsimp only at *
  generalize propagateTrailLoopG _ _ _ _ = R at hn hl ⊢
  obtain ⟨u, c, i⟩ := R
  dsimp only at hn hl ⊢
  subst hn
  rw [updateConflictsAndTrail_level] at hl
  exact updateConflictsAndTrail_unflushed _ true false rfl hl

/-- The specification required from a scheduled procedure without a result value
  (`reorder`, `rephase`), called when its scheduling condition `g` holds. -/
def ProcAt (Φ : (Nat → Bool) → Prop) (s : Solver) (t : Solver) (g : Solver → Bool) : Prop :=
  SearchInv Φ s → s.inconsistent = false → s.propagate = s.trailL.length →
    (s.level = 0 → s.asg.unflushed = 0) → g s = true →
    Flagged t ∨ (SearchInv Φ t ∧ IMono s t ∧ t.inconsistent = false)

def ProcOK (Φ : (Nat → Bool) → Prop) (f : Solver → Solver) (g : Solver → Bool) : Prop :=
  ∀ s, ProcAt Φ s (f s) g

/-- The specification of the probing procedure (`kissat_probe`), called when `probingP` holds. -/
def ProbeAt (Φ : (Nat → Bool) → Prop) (s : Solver) (r : UInt32 × Solver) : Prop :=
  SearchInv Φ s → s.inconsistent = false → s.propagate = s.trailL.length →
    (s.level = 0 → s.asg.unflushed = 0) →
    (r.1 = 20 → ¬ ∃ β, Φ β) ∧ (r.1 = 0 ∨ r.1 = 20) ∧
    (r.1 = 0 → Flagged r.2 ∨ ∃ Φ', SearchInv Φ' r.2 ∧ Cont Φ s Φ' r.2 ∧ r.2.inconsistent = false)

def ProbeOK (Φ : (Nat → Bool) → Prop) (pr : Solver → UInt32 × Solver) : Prop :=
  ∀ s, ProbeAt Φ s (pr s)

/-- The specifications of the procedures scheduled by the search loop. -/
structure ProcsOK (Φ : (Nat → Bool) → Prop) {I : Solver → Prop} (P : Procedures I) : Prop where
  reduce : ∀ s (h : I s) (hr : s.reducing = true), ReduceAt Φ s (P.reduce s h hr)
  reorder : ∀ s (h : I s) (hr : s.reordering = true), ProcAt Φ s (P.reorder s h hr) reordering
  rephase : ∀ s (h : I s) (hr : s.rephasing = true), ProcAt Φ s (P.rephase s h hr) rephasing
  probe : ∀ s (h : I s) (hr : s.probingP = true), ProbeAt Φ s (P.probe s h hr)
  eliminate : ∀ s (h : I s) (hr : s.eliminating = true), ProbeAt Φ s (P.eliminate s h hr)

theorem reorder_ok (Φ : (Nat → Bool) → Prop) : ProcOK Φ Solver.reorderP reordering :=
  fun s h hc _ _ _ => Or.inr ⟨(reorder_sf s).searchInv h, (reorder_sf s).imono,
    by rw [Flg.inconsistent (reorder_sf s).flg]; exact hc⟩

/-- The outcome of one search step. -/
def StepOut (Φ : (Nat → Bool) → Prop) (s : Solver) (r : Option UInt32 × Solver) : Prop :=
  (r.1 = some 20 → ¬ ∃ β, Φ β) ∧ (r.1 = some 10 → SATState Φ s r.2) ∧
  (r.1 = none → Flagged r.2 ∨ ∃ Φ', SearchInv Φ' r.2 ∧ Cont Φ s Φ' r.2 ∧ r.2.inconsistent = false)

theorem restarting_spec (s : Solver) : SFr s.restarting.2 s ∧ (s.restarting.1 = true → s.level ≠ 0) := by
  unfold restarting
  split
  · exact ⟨SFr.refl _, fun h => by simp at h⟩
  · split
    · exact ⟨SFr.refl _, fun h => by simp at h⟩
    · rename_i h0
      split
      · exact ⟨SFr.refl _, fun h => by simp at h⟩
      · split
        · exact ⟨by sf_rfl, fun _ => by simpa using h0⟩
        · exact ⟨SFr.refl _, fun _ => by simpa using h0⟩

/-- The steps after a conflict-free propagation. -/
theorem searchStepNone_spec {Φ : (Nat → Bool) → Prop} {I : Solver → Prop} {P : Procedures I}
    (hP : ProcsOK Φ P) {t : Solver} (ht : I t) (h : SearchInv Φ t) (hc0 : t.inconsistent = false)
    (hp : t.propagate = t.trailL.length) (hu0 : t.level = 0 → t.asg.unflushed = 0) :
    StepOut Φ t (searchStepNone P t ht) := by
  unfold searchStepNone
  unfold StepOut
  by_cases hi : t.iterating = true
  · rw [ite_eq_left hi]
    have : SFr { t with iterating := false } t := by sf_rfl
    exact ⟨fun e => by simp at e, fun e => by simp at e, fun _ => Or.inr ⟨Φ, this.searchInv h,
      this.imono.cont (this.searchInv h).inv.core, by rw [Flg.inconsistent this.flg]; exact hc0⟩⟩
  rw [ite_eq_right hi]
  by_cases hu : (t.asg.unassigned == 0) = true
  · rw [dite_eq_left_of_eq_true (eq_true hu)]
    exact ⟨fun e => by simp at e, fun _ => ⟨h.inv, h.invS, hp, by simpa using hu, CovRel.refl _, h.imp, h.act⟩,
      fun e => by simp at e⟩
  rw [dite_eq_right_of_eq_false (eq_false hu)]
  have hun : t.asg.unassigned ≠ 0 := by simpa using hu
  by_cases htf : t.terminationFlagged = true
  · rw [ite_eq_left htf]
    exact ⟨fun e => by simp at e, fun e => by simp at e, fun e => by simp at e⟩
  rw [ite_eq_right htf]
  by_cases hrd : t.reducing = true
  · rw [dite_eq_left_of_eq_true (eq_true hrd)]
    obtain ⟨r1, r2, r3⟩ := hP.reduce t ht hrd h hp hu0 hrd
    generalize P.reduce t ht hrd = R at r1 r2 r3 ⊢
    obtain ⟨res, u⟩ := R
    dsimp only at r1 r2 r3 ⊢
    by_cases hz : res = 0
    · rw [ite_eq_right (by simp [hz])]
      exact ⟨fun e => by simp at e, fun e => by simp at e, fun _ => r3 hz⟩
    · rw [ite_eq_left (by simpa using hz)]
      refine ⟨fun e => r1 (by simpa using e), fun e => ?_, fun e => by simp at e⟩
      have : res = 10 := by simpa using e
      rcases r2 with r | r <;> rw [r] at this <;> simp at this
  rw [dite_eq_right_of_eq_false (eq_false hrd)]
  by_cases hsw : t.switchingSearchMode = true
  · rw [ite_eq_left hsw]
    have := switchSearchMode_sf t (by have := h.inv.ws.varsBound; omega) hun
    exact ⟨fun e => by simp at e, fun e => by simp at e, fun _ => Or.inr ⟨Φ, this.searchInv h,
      this.imono.cont (this.searchInv h).inv.core, by rw [Flg.inconsistent this.flg]; exact hc0⟩⟩
  rw [ite_eq_right hsw]
  generalize P.decPre t ht (by simpa using hu) = hd
  dsimp (config := { etaStruct := .none }) only
  have q1 := (restarting_spec t).1
  split
  rename_i r u heq
  rw [heq] at q1
  dsimp only at q1 ⊢
  have hu := q1.searchInv h
  have hpu : u.propagate = u.trailL.length := by
    rw [q1.same.propagate, hp]; simp [trailL, q1.same.asg]
  have huu : u.level = 0 → u.asg.unflushed = 0 := by
    rw [q1.same.level, q1.same.asg]; exact hu0
  have huc : u.inconsistent = false := by rw [Flg.inconsistent q1.flg]; exact hc0
  by_cases hr : r = true
  · rw [dite_eq_left_of_eq_true (by simpa using hr)]
    obtain ⟨g1, g2, g3⟩ := restart_spec hu (by rw [q1.same.asg]; exact hun) (restarting_decPre heq hd)
    exact ⟨fun e => by simp at e, fun e => by simp at e, fun _ => Or.inr ⟨Φ, g1, (q1.imono.trans g2).cont g1.inv.core,
      by rw [g3]; exact huc⟩⟩
  rw [dite_eq_right_of_eq_false (by simpa using hr)]
  generalize restarting_inv heq hr ht = hu'
  by_cases hro : u.reordering = true
  · rw [dite_eq_left_of_eq_true (eq_true hro)]
    refine ⟨fun e => by simp at e, fun e => by simp at e, fun _ => ?_⟩
    rcases hP.reorder u hu' hro hu huc hpu huu hro with f | ⟨g1, g2, g3⟩
    · exact Or.inl f
    · exact Or.inr ⟨Φ, g1, (q1.imono.trans g2).cont g1.inv.core, g3⟩
  rw [dite_eq_right_of_eq_false (eq_false hro)]
  by_cases hrp : u.rephasing = true
  · rw [dite_eq_left_of_eq_true (eq_true hrp)]
    refine ⟨fun e => by simp at e, fun e => by simp at e, fun _ => ?_⟩
    rcases hP.rephase u hu' hrp hu huc hpu huu hrp with f | ⟨g1, g2, g3⟩
    · exact Or.inl f
    · exact Or.inr ⟨Φ, g1, (q1.imono.trans g2).cont g1.inv.core, g3⟩
  rw [dite_eq_right_of_eq_false (eq_false hrp)]
  by_cases hpb : u.probingP = true
  · rw [dite_eq_left_of_eq_true (eq_true hpb)]
    obtain ⟨r1, r2, r3⟩ := hP.probe u hu' hpb hu huc hpu huu
    suffices key : ∀ R : UInt32 × Solver, R = P.probe u hu' hpb →
        StepOut Φ t (if (R.1 != 0) = true then (some R.1, R.2) else (none, R.2)) from key _ rfl
    intro R hR
    rw [← hR] at r1 r2 r3
    obtain ⟨res, v⟩ := R
    dsimp only at r1 r2 r3 ⊢
    by_cases hz : res = 0
    · rw [ite_eq_right (by simp [hz])]
      refine ⟨fun e => by simp at e, fun e => by simp at e, fun _ => ?_⟩
      rcases r3 hz with f | ⟨Φ', a, b, c⟩
      · exact Or.inl f
      · exact Or.inr ⟨Φ', a, (q1.imono.cont hu.inv.core).trans b, c⟩
    · rw [ite_eq_left (by simpa using hz)]
      refine ⟨fun e => (q1.imono.cont hu.inv.core).unsat (r1 (by simpa using e)), fun e => ?_,
        fun e => by simp at e⟩
      have : res = 10 := by simpa using e
      rcases r2 with r | r <;> rw [r] at this <;> simp at this
  rw [dite_eq_right_of_eq_false (eq_false hpb)]
  by_cases hel : u.eliminating = true
  · rw [dite_eq_left_of_eq_true (eq_true hel)]
    obtain ⟨r1, r2, r3⟩ := hP.eliminate u hu' hel hu huc hpu huu
    suffices key : ∀ R : UInt32 × Solver, R = P.eliminate u hu' hel →
        StepOut Φ t (if (R.1 != 0) = true then (some R.1, R.2) else (none, R.2)) from key _ rfl
    intro R hR
    rw [← hR] at r1 r2 r3
    obtain ⟨res, v⟩ := R
    dsimp only at r1 r2 r3 ⊢
    by_cases hz : res = 0
    · rw [ite_eq_right (by simp [hz])]
      refine ⟨fun e => by simp at e, fun e => by simp at e, fun _ => ?_⟩
      rcases r3 hz with f | ⟨Φ', a, b, c⟩
      · exact Or.inl f
      · exact Or.inr ⟨Φ', a, (q1.imono.cont hu.inv.core).trans b, c⟩
    · rw [ite_eq_left (by simpa using hz)]
      refine ⟨fun e => (q1.imono.cont hu.inv.core).unsat (r1 (by simpa using e)), fun e => ?_,
        fun e => by simp at e⟩
      have : res = 10 := by simpa using e
      rcases r2 with r | r <;> rw [r] at this <;> simp at this
  rw [dite_eq_right_of_eq_false (eq_false hel)]
  by_cases hcl : u.conflictLimitHit = true
  · rw [ite_eq_left hcl]; exact ⟨fun e => by simp at e, fun e => by simp at e, fun e => by simp at e⟩
  rw [ite_eq_right hcl]
  by_cases hdl : u.decisionLimitHit = true
  · rw [ite_eq_left hdl]; exact ⟨fun e => by simp at e, fun e => by simp at e, fun e => by simp at e⟩
  rw [ite_eq_right hdl]
  · refine ⟨fun e => by simp at e, fun e => by simp at e, fun _ => ?_⟩
    obtain ⟨d1, d2, d3⟩ := decide_spec hu hpu (by rw [q1.same.asg]; exact hun) (restarting_decPre heq hd)
    exact Or.inr ⟨Φ, d1, (q1.imono.trans d2).cont d1.inv.core, by rw [d3]; exact huc⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

theorem StepOut.trans_left {Φ : (Nat → Bool) → Prop} {s t : Solver} {r : Option UInt32 × Solver}
    (m : IMono s t) (ht : t.Core) (h : StepOut Φ t r) : StepOut Φ s r :=
  ⟨h.1, fun e => (h.2.1 e).trans_left (m.cov ht), fun e => by
    rcases h.2.2 e with h' | ⟨Φ', h1, h2, h3⟩
    · exact Or.inl h'
    · exact Or.inr ⟨Φ', h1, (m.cont ht).trans h2, h3⟩⟩

/-- A search step with a propagation conflict: the analysis. -/
theorem stepSome_spec {Φ : (Nat → Bool) → Prop} {s t : Solver} {c : CRef} (h : SearchInv Φ s)
    (hp : s.searchPropagateG = (t, some c)) :
    StepOut Φ s (if ((t.analyzeP c).fst != 0) = true then (some (t.analyzeP c).fst, (t.analyzeP c).snd)
      else (none, (t.analyzeP c).snd)) := by
  obtain ⟨m, _, hc⟩ := searchProp_spec h
  rw [hp] at m hc
  obtain ⟨a, hinc, himp, hmk, hll, hact, hx, hcap⟩ := hc c rfl
  obtain ⟨a1, a2, a3⟩ := searchAnalyze_spec a hinc himp hmk hll hact hx hcap
  unfold StepOut
  by_cases hz : (t.analyzeP c).1 = 0
  · rw [ite_eq_right (by simp [hz])]
    refine ⟨fun e => by simp at e, fun e => by simp at e, fun _ => ?_⟩
    rcases a3 hz with h' | ⟨h1, h2, h3⟩
    · exact Or.inl h'
    · exact Or.inr ⟨Φ, h1, (m.trans h2).cont h1.inv.core, h3⟩
  · rw [ite_eq_left (by simpa using hz)]
    refine ⟨fun e => a1 (by simpa using e), fun e => ?_, fun e => by simp at e⟩
    have : (t.analyzeP c).1 = 10 := by simpa using e
    rcases a2 with r | r <;> rw [r] at this <;> simp at this

/-- A search step without a propagation conflict. -/
theorem stepNone_spec {Φ : (Nat → Bool) → Prop} {I : Solver → Prop} {P : Procedures I} (hP : ProcsOK Φ P)
    {s t : Solver} (h : SearchInv Φ s) (hi : s.inconsistent = false) (hp : s.searchPropagateG = (t, none))
    (ht : I t) : StepOut Φ s (searchStepNone P t ht) := by
  obtain ⟨m, hn, _⟩ := searchProp_spec h
  have huf := searchPropagate_unflushed s
  have hic := searchProp_incons h
  rw [hp] at m hn huf hic
  obtain ⟨hs, hp'⟩ := hn rfl
  exact (searchStepNone_spec hP ht hs (by rw [hic rfl]; exact hi) hp' (huf rfl)).trans_left m hs.inv.core

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

theorem flushTrail_sfr {x y : Solver} (h : SFr x y) : SFr x.flushTrail y.flushTrail := by
  have ha := h.same.asg
  refine ⟨⟨by simp [flushTrail, ha], h.same.arena, h.same.watches, h.same.delayed, h.same.vars, h.same.level,
    h.same.frameTrail, rfl, h.same.options, h.same.frameDecision, h.same.frameUsed, h.same.levels, h.same.shrinkable, h.same.analyzed⟩, h.clause, ?_, by simp [flushTrail, ha], h.marks, h.ll, h.act, h.fx,
    h.dec.congr (actKey_eq (s := y) rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) rfl rfl) rfl rfl rfl, h.units, h.li,
    sz_cast h.sz⟩
  have := h.flg; simp only [Flg, flushTrail] at this ⊢; exact this

theorem uct_sfr {x y : Solver} (h : SFr x y) (c : Option CRef) (f cc cc' : Bool) :
    SFr (x.updateConflictsAndTrail c f cc) (y.updateConflictsAndTrail c f cc') := by
  have hl := h.same.level
  have ha := h.same.asg
  unfold updateConflictsAndTrail
  cases c with
  | none =>
    dsimp only
    by_cases hc : (f && x.level == 0 && x.asg.unflushed != 0) = true
    · rw [ite_eq_left hc, ite_eq_left (by rw [← hl, ← ha]; exact hc)]
      exact flushTrail_sfr h
    · rw [ite_eq_right hc, ite_eq_right (by rw [← hl, ← ha]; exact hc)]; exact h
  | some c =>
    dsimp only
    have h1 : SFr (if cc then INC! x conflicts else x) (if cc' then INC! y conflicts else y) := by
      have hx : SFr (if cc then INC! x conflicts else x) x := by split <;> sf_rfl
      have hy : SFr y (if cc' then INC! y conflicts else y) := by split <;> sf_rfl
      exact hx.trans (h.trans hy)
    generalize (if cc then INC! x conflicts else x) = x' at h1
    generalize (if cc' then INC! y conflicts else y) = y' at h1
    have hl' := h1.same.level
    by_cases hz : (x'.level == 0) = true
    · rw [ite_eq_left hz, ite_eq_left (by rw [← hl']; exact hz)]
      refine ⟨⟨h1.same.asg, h1.same.arena, h1.same.watches, h1.same.delayed, h1.same.vars, h1.same.level,
        h1.same.frameTrail, h1.same.propagate, h1.same.options, h1.same.frameDecision, h1.same.frameUsed, h1.same.levels, h1.same.shrinkable, h1.same.analyzed⟩, h1.clause, ?_, h1.bits, h1.marks, h1.ll, h1.act,
        h1.fx, h1.dec, h1.units, h1.li, sz_cast h1.sz⟩
      have := h1.flg; simp only [Flg, Prod.mk.injEq] at this ⊢; exact ⟨this.1, trivial, this.2.2⟩
    · rw [ite_eq_right hz, ite_eq_right (by rw [← hl']; exact hz)]; exact h1

theorem uct_c01 (x : Solver) (c : Option CRef) (f cc : Bool) :
    (x.updateConflictsAndTrail c f cc).conflictLit0 = x.conflictLit0 ∧
    (x.updateConflictsAndTrail c f cc).conflictLit1 = x.conflictLit1 := by
  unfold updateConflictsAndTrail; cases c <;> dsimp only <;> repeat' split
  all_goals exact ⟨rfl, rfl⟩

/-- Probing propagation (no ignored clause, flushing) agrees with search propagation up to
  statistics. -/
theorem probingPropagate_sf (s : Solver) :
    (s.probingPropagateG none true).2 = s.searchPropagateG.2 ∧
    SFr (s.probingPropagateG none true).1 s.searchPropagateG.1 ∧
    (s.probingPropagateG none true).1.conflictLit0 = s.searchPropagateG.1.conflictLit0 ∧
    (s.probingPropagateG none true).1.conflictLit1 = s.searchPropagateG.1.conflictLit1 := by
  unfold probingPropagateG searchPropagateG
  dsimp only
  rw [propagateTrailLoopG_none]
  generalize searchPropagateLoopG s.vars.toNat { s with ticks := 0 } s.propagate = R
  obtain ⟨t, c, i⟩ := R
  dsimp only
  have hr : ∀ (b : Bool) (u : Solver), SFr u (if b then { u with randec := u.randec - 1 } else u) := by
    intro b u; split <;> sf_rfl
  have hr0 : ∀ (b : Bool) (u : Solver), (if b then { u with randec := u.randec - 1 } else u).conflictLit0 =
      u.conflictLit0 ∧ (if b then { u with randec := u.randec - 1 } else u).conflictLit1 = u.conflictLit1 := by
    intro b u; split <;> exact ⟨rfl, rfl⟩
  refine ⟨rfl, (uct_sfr ?_ c true false true).trans (hr _ _), ?_, ?_⟩
  · sf_rfl
  · rw [(hr0 _ _).1, (uct_c01 _ _ _ _).1, (uct_c01 _ _ _ _).1]; rfl
  · rw [(hr0 _ _).2, (uct_c01 _ _ _ _).2, (uct_c01 _ _ _ _).2]; rfl

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

theorem SFr.astepPre {Φ : (Nat → Bool) → Prop} {s t : Solver} {c : CRef} (h : AStepPre Φ s c) (hq : SFr t s)
    (hc01 : t.conflictLit0 = s.conflictLit0 ∧ t.conflictLit1 = s.conflictLit1) : AStepPre Φ t c := by
  have hS := hq.same
  have hopt : t.options = s.options := hS.options
  have hw : t.watching = s.watching := Flg.watching hq.flg
  have hcp := h.cpre
  have hconf : ConflictOK t t c := by
    cases c with
    | binConflict =>
      obtain ⟨hb, h0, h1⟩ := hcp.conflict
      refine ⟨?_, ?_, ?_⟩
      · rw [hc01.1, hc01.2]; unfold BinWatched entries watchesOf at *; rw [hS.watches]; exact hb
      · rw [hc01.1]; unfold IsFalse at *; rw [hS.asg]; exact h0
      · rw [hc01.2]; unfold IsFalse at *; rw [hS.asg]; exact h1
    | large r =>
      obtain ⟨hl, hf⟩ := hcp.conflict
      refine ⟨by unfold LiveRef refsL at *; rw [hS.arena]; exact hl, fun x hx => ?_⟩
      rw [clauseL_eq_litsL, hS.arena] at hx
      have := hf x hx; unfold IsFalse at *; rw [hS.asg]; exact this
  obtain ⟨P, hPle, hPinv⟩ := hcp.wi
  refine ⟨⟨hS.sinvA hcp.inv, hS.staleOK hcp.stale, hcp.stp.same hS.same' hc01, hconf, ⟨P, ?_, fun d hd => ?_⟩,
    by rw [hS.level]; exact hcp.levelLt, by rw [hw]; exact hcp.watching⟩,
    fun i b hb => by unfold abit abits; rw [hq.bits]; exact h.clean i b hb, by rw [hq.clause]; exact h.clauseEmpty,
    h.marks.congr hq.marks hS.vars, h.ll.congr hq.ll (by unfold refsL; rw [hS.arena]),
    by rw [hS.levels]; exact h.levelsEmpty, by rw [hS.shrinkable]; exact h.shrinkEmpty, by rw [hS.analyzed]; exact h.anaEmpty⟩
  · rw [show t.framesL = s.framesL by unfold framesL; rw [hS.frameTrail]]; exact hPle
  · rw [invSAt_congr hS.asg hS.frameTrail]; exact hPinv d ((inDBx_congr hS.watches hS.arena hc01.1 hc01.2 c d).mp hd)

/-- At a conflict of `probing_propagate`, every clause, the conflict too, has the watch invariant. -/
theorem probingProp_wiAll {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) (c : CRef)
    (hc : (s.probingPropagateG none true).2 = some c) : WiAll (s.probingPropagateG none true).1 := by
  obtain ⟨e1, e2, -, -⟩ := probingPropagate_sf s
  obtain ⟨P, hPle, hPinv⟩ := searchProp_wiAll h c (by rw [← e1]; exact hc)
  have hS := e2.same
  refine ⟨P, ?_, fun d hd => ?_⟩
  · rw [show (s.probingPropagateG none true).1.framesL = s.searchPropagateG.1.framesL by
      unfold framesL; rw [hS.frameTrail]]
    exact hPle
  · rw [invSAt_congr hS.asg hS.frameTrail]; exact hPinv d ((hS.inDB d).mp hd)

theorem probingProp_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) :
    IMono s (s.probingPropagateG none true).1 ∧
    ((s.probingPropagateG none true).2 = none → SearchInv Φ (s.probingPropagateG none true).1 ∧
      (s.probingPropagateG none true).1.propagate = (s.probingPropagateG none true).1.trailL.length) ∧
    (∀ c, (s.probingPropagateG none true).2 = some c → AStepPre Φ (s.probingPropagateG none true).1 c ∧
      ((s.probingPropagateG none true).1.inconsistent = true → ¬ ∃ β, Φ β) ∧
      ImportOK (s.probingPropagateG none true).1 ∧
      MarksClean (s.probingPropagateG none true).1 ∧ LLOK (s.probingPropagateG none true).1 ∧
      ActInv (s.probingPropagateG none true).1 ∧ XInv (s.probingPropagateG none true).1 ∧
      CapS (s.probingPropagateG none true).1) := by
  obtain ⟨e1, e2, e3, e4⟩ := probingPropagate_sf s
  obtain ⟨m, hn, hc⟩ := searchProp_spec h
  rw [e1]
  refine ⟨m.trans e2.imono, fun hr => ?_, fun c hr => ?_⟩
  · obtain ⟨a, b⟩ := hn hr
    exact ⟨e2.searchInv a, by rw [e2.same.propagate, b]; simp [trailL, e2.same.asg]⟩
  · obtain ⟨a, b, i, mk, ll, ac, xx, cp⟩ := hc c hr
    exact ⟨e2.astepPre a ⟨e3, e4⟩, fun e => b (by rw [← Flg.inconsistent e2.flg]; exact e),
      i.flg e2.flg, mk.congr e2.marks e2.same.vars,
      ll.congr e2.ll (by unfold refsL; rw [e2.same.arena]), ac.of_dec e2.act e2.same.asg e2.same.vars e2.same.inDB e2.dec e2.fx e2.ukey,
      xx.congr e2.same.arena e2.same.watches e2.li, cp.mono e2.sz e2.same.vars⟩

end Solver
end LeanKissat
