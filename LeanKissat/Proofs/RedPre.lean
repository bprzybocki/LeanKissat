import LeanKissat.Proofs.RedCollect
import LeanKissat.Proofs.RadixNodup

/-!
# `reduce`: marking reasons, collecting candidates, marking garbage
-/

namespace LeanKissat
namespace Solver
open Arena

/-- The solver without arena and statistics. -/
def stripRF (s : Solver) : Solver := { s with arena := default, stats := default }

/-- Only header bits other than garbage/redundant/shrunken and statistics changed. -/
structure RF (t s : Solver) : Prop where
  strip : stripRF t = stripRF s
  arena : Arena.Same s.arena t.arena

theorem RF.refl (s : Solver) : RF s s := ⟨rfl, Arena.Same.refl _⟩

theorem RF.trans {a b c : Solver} (h1 : RF a b) (h2 : RF b c) : RF a c :=
  ⟨h1.strip.trans h2.strip, h2.arena.trans h1.arena⟩

theorem RF.af {t s : Solver} (h : RF t s) : AF0 t s := by
  have e : ∀ {α : Type} (g : Solver → α), (∀ x, g (stripRF x) = g x) → g t = g s := by
    intro α g hg; rw [← hg t, ← hg s, h.strip]
  refine ⟨e (fun x => x.asg.values) (fun _ => rfl), e (fun x => x.asg.trail) (fun _ => rfl),
    e (fun x => x.asg.aLevel) (fun _ => rfl), e (fun x => x.asg.aReason) (fun _ => rfl),
    e (fun x => x.asg.aBits.size) (fun _ => rfl), fun i => by rw [e (fun x => x.asg.aBits) (fun _ => rfl)],
    e (fun x => x.asg.unassigned) (fun _ => rfl), h.arena, e (fun x => x.watches) (fun _ => rfl),
    e (fun x => x.delayed) (fun _ => rfl), e (fun x => x.vars) (fun _ => rfl), e (fun x => x.level) (fun _ => rfl),
    e (fun x => x.frameTrail) (fun _ => rfl), e (fun x => x.propagate) (fun _ => rfl),
    e (fun x => x.options) (fun _ => rfl), e (fun x => x.importLit) (fun _ => rfl),
    e (fun x => x.inconsistent) (fun _ => rfl), e (fun x => x.conflictLit0) (fun _ => rfl),
    e (fun x => x.conflictLit1) (fun _ => rfl), e (fun x => x.watching) (fun _ => rfl),
    e (fun x => x.probing) (fun _ => rfl), e (fun x => x.importBits) (fun _ => rfl),
    e (fun x => x.marks) (fun _ => rfl), e (fun x => x.lastLearned) (fun _ => rfl),
    e (fun x => x.asg.unflushed) (fun _ => rfl), e (fun x => actF x.flags) (fun _ => rfl),
    e (fun x => x.queue) (fun _ => rfl), e (fun x => x.scores) (fun _ => rfl), e (fun x => x.stable) (fun _ => rfl),
    e (fun x => x.exportMap) (fun _ => rfl), e (fun x => fxS x.flags) (fun _ => rfl), e (fun x => x.units) (fun _ => rfl),
    e (fun x => x.frameDecision) (fun _ => rfl), e (fun x => x.extend) (fun _ => rfl),
    e (fun x => x.extended) (fun _ => rfl), e (fun x => x.eliminated) (fun _ => rfl),
    e (fun x => x.etrail) (fun _ => rfl), e (fun x => LKey x) (fun _ => rfl),
    e (fun x => x.frameUsed.size) (fun _ => rfl),
    UsedIn.congr (e (fun x => x.frameUsed) (fun _ => rfl)) (e (fun x => x.levels) (fun _ => rfl)),
    e (fun x => x.asg.aTrail) (fun _ => rfl), e (fun x => x.size) (fun _ => rfl)⟩

theorem RF.fields {t s : Solver} (h : RF t s) : t.asg = s.asg ∧ t.clause = s.clause ∧ t.notPorted = s.notPorted ∧
    t.overflowed = s.overflowed ∧ t.outOfResources = s.outOfResources ∧ t.watches = s.watches ∧
    t.level = s.level ∧ t.propagate = s.propagate ∧ t.vars = s.vars := by
  have e : ∀ {α : Type} (g : Solver → α), (∀ x, g (stripRF x) = g x) → g t = g s := by
    intro α g hg; rw [← hg t, ← hg s, h.strip]
  exact ⟨e (fun x => x.asg) (fun _ => rfl), e (fun x => x.clause) (fun _ => rfl),
    e (fun x => x.notPorted) (fun _ => rfl), e (fun x => x.overflowed) (fun _ => rfl),
    e (fun x => x.outOfResources) (fun _ => rfl), e (fun x => x.watches) (fun _ => rfl),
    e (fun x => x.level) (fun _ => rfl), e (fun x => x.propagate) (fun _ => rfl), e (fun x => x.vars) (fun _ => rfl)⟩

theorem RF.cap {t s : Solver} (h : RF t s) (hc : CapS s) : CapS t := by
  have : CapS (stripRF s) := hc
  rw [← h.strip] at this
  exact this

theorem RF.searchInvW {Φ : (Nat → Bool) → Prop} {t s : Solver} (h : RF t s) (hs : SearchInvW Φ s) :
    SearchInvW Φ t := by
  have hA := h.af
  obtain ⟨f1, f2, _, _, _, _, _, f8, _⟩ := h.fields
  have hflg := hA.flg
  refine ⟨hA.sinv hs.inv, fun c hc => ?_, fun i b hb => ?_, by rw [f2]; exact hs.clauseEmpty,
    fun e => hs.incons (by rw [← Flg.inconsistent hflg]; exact e), by rw [Flg.watching hflg]; exact hs.watching,
    hs.imp.flg hflg, hs.marks.congr hA.marks hA.vars,
    hs.ll.congr hA.ll hA.refsL, ActInv.of_key hA.actKey hs.act, XInv0.of_af0 hA hs.x,
    by have e : (stripRF t).levels = (stripRF s).levels := congrArg Solver.levels h.strip
       exact (show t.levels = s.levels from e) ▸ hs.levelsEmpty,
    by have e : (stripRF t).shrinkable = (stripRF s).shrinkable := congrArg Solver.shrinkable h.strip
       exact (show t.shrinkable = s.shrinkable from e) ▸ hs.shrinkEmpty,
    by have e : (stripRF t).analyzed = (stripRF s).analyzed := congrArg Solver.analyzed h.strip
       exact (show t.analyzed = s.analyzed from e) ▸ hs.anaEmpty, h.cap hs.cap⟩
  · unfold InvS; rw [hA.invSAt, f8]; exact hs.invS c ((hA.inDB c).mp hc)
  · unfold abit abits; rw [f1]; exact hs.clean i b hb

/-- `RF` keeping the reason bits keeps the search invariants. -/
theorem RF.searchInv {Φ : (Nat → Bool) → Prop} {t s : Solver} (h : RF t s)
    (hr : ∀ x ∈ s.arena.chain 0 s.arena.sizeWards, t.arena.reason x = s.arena.reason x) (hs : SearchInv Φ s) :
    SearchInv Φ t :=
  (h.searchInvW hs.w).full (hs.x.rclr.of_af ⟨h.af, hr⟩)

theorem SFr.searchInvW {Φ : (Nat → Bool) → Prop} {s t : Solver} (h : SFr t s) (hs : SearchInvW Φ s) :
    SearchInvW Φ t := by
  refine ⟨h.same.sinv hs.inv, fun c hc => ?_, fun i b hb => ?_, by rw [h.clause]; exact hs.clauseEmpty,
    fun e => hs.incons (by rw [← (Flg.inconsistent h.flg)]; exact e), by rw [(Flg.watching h.flg)]; exact hs.watching,
    hs.imp.flg h.flg, hs.marks.congr h.marks h.same.vars,
    hs.ll.congr h.ll (by unfold refsL; rw [h.same.arena]), hs.act.of_dec h.act h.same.asg h.same.vars h.same.inDB h.dec h.fx h.ukey,
    hs.x.congr h.same.arena h.same.watches h.li, by rw [h.same.levels]; exact hs.levelsEmpty, by rw [h.same.shrinkable]; exact hs.shrinkEmpty, by rw [h.same.analyzed]; exact hs.anaEmpty,
    hs.cap.mono h.sz h.same.vars⟩
  · unfold InvS; rw [h.same.invSAt, h.same.propagate]; exact hs.invS c ((h.same.inDB c).mp hc)
  · unfold abit abits; rw [h.bits]; exact hs.clean i b hb

theorem RF.flagged {t s : Solver} (h : RF t s) (hf : Flagged s) : Flagged t := by
  obtain ⟨_, _, f3, f4, f5, _⟩ := h.fields
  unfold Flagged at *; rw [f3, f4, f5]; exact hf

/-- `RF` up to `notPorted`. -/
def stripRFN (s : Solver) : Solver := { s with arena := default, stats := default, notPorted := false }

structure RFN (t s : Solver) : Prop where
  strip : stripRFN t = stripRFN s
  arena : Arena.Same s.arena t.arena

theorem RFN.refl (s : Solver) : RFN s s := ⟨rfl, Arena.Same.refl _⟩

theorem flg_stripRFN (t : Solver) : Flg (stripRFN t) = Flg t := rfl

theorem RFN.trans {a b c : Solver} (h1 : RFN a b) (h2 : RFN b c) : RFN a c :=
  ⟨h1.strip.trans h2.strip, h2.arena.trans h1.arena⟩

theorem RF.rfn {t s : Solver} (h : RF t s) : RFN t s := by
  refine ⟨?_, h.arena⟩
  have := congrArg (fun x : Solver => { x with notPorted := false }) h.strip
  exact this

/-- Clearing `notPorted` turns `RFN` into `RF`. -/
theorem RFN.rf {t s : Solver} (h : RFN t s) : RF { t with notPorted := s.notPorted } s := by
  refine ⟨?_, h.arena⟩
  have := congrArg (fun x : Solver => { x with notPorted := s.notPorted }) h.strip
  exact this

theorem sfr_notPorted (t : Solver) (b : Bool) : SFr t { t with notPorted := b } := by sf_rfl

theorem RFN.searchInvW {Φ : (Nat → Bool) → Prop} {t s : Solver} (h : RFN t s) (hs : SearchInvW Φ s) :
    SearchInvW Φ t :=
  (sfr_notPorted t s.notPorted).searchInvW (h.rf.searchInvW hs)

theorem RFN.irrMono {t s : Solver} (h : RFN t s) : IrrMono s t :=
  h.rf.af.irrMono.trans (sfr_notPorted t s.notPorted).irrMono

theorem RF.imono {t s : Solver} (h : RF t s) : IMono s t := by
  refine IMono.of h.af.irrMono ?_
  have e : ∀ x : Solver, Flg (stripRF x) = Flg x := fun _ => rfl
  rw [← e t, ← e s, h.strip]

theorem RFN.imono {t s : Solver} (h : RFN t s) : IMono s t := by
  refine IMono.of h.irrMono ?_
  rw [← flg_stripRFN t, ← flg_stripRFN s, h.strip]

theorem RFN.asg {t s : Solver} (h : RFN t s) : t.asg = s.asg := by
  have := congrArg Solver.asg h.strip; exact this

/-! ### Marking reasons -/

theorem markedR_chain {s0 : Solver} {Φ : (Nat → Bool) → Prop} (hs : SInv Φ s0) {start : Ref} {l : Lit}
    (hl : l ∈ s0.trailL) (hm : MarkedR s0 start l) : s0.reasonOf l ∈ s0.arena.chain 0 s0.arena.sizeWards :=
  (reason_live hs.reasons (hs.core.trailTrue l hl) hm.1 hm.2.1 hm.2.2.1).1

theorem markReasonLoop_spec {Φ : (Nat → Bool) → Prop} (start : Ref) (mark : Bool) (n : Nat) (s0 : Solver)
    (hs : SInv Φ s0) (hn : n ≤ s0.asg.trail.size) (hpos : ∀ l ∈ s0.trailL, 0 < s0.lvl l) :
    ∀ s i, RFN s s0 → (∀ j l, j < i → s0.trailL[j]? = some l → MarkedR s0 start l →
      s.arena.reason (s0.reasonOf l) = mark) →
    (∀ x ∈ s0.arena.chain 0 s0.arena.sizeWards, s.arena.reason x = s0.arena.reason x ∨
      ∃ (j : Nat) (l : Lit), s0.trailL[j]? = some l ∧ MarkedR s0 start l ∧ s0.reasonOf l = x) →
    RFN (markReasonLoop start mark n s i) s0 ∧
    (∀ j l, j < n → s0.trailL[j]? = some l → MarkedR s0 start l →
      (markReasonLoop start mark n s i).arena.reason (s0.reasonOf l) = mark) ∧
    (∀ x ∈ s0.arena.chain 0 s0.arena.sizeWards, (markReasonLoop start mark n s i).arena.reason x = s0.arena.reason x ∨
      ∃ (j : Nat) (l : Lit), s0.trailL[j]? = some l ∧ MarkedR s0 start l ∧ s0.reasonOf l = x) := by
  intro s i
  induction s, i using markReasonLoop.induct start mark n with
  | case1 s i hi idx ref s' ih =>
    intro hR hP hQ
    rw [markReasonLoop, ite_eq_left hi]
    dsimp only
    have ha := hR.asg
    have hlit : s0.trailL[i]? = some (s.asg.trail.get! i) := by
      rw [ha]; exact trailL_getElem? s0 i (by omega)
    have hrf : s.reasonIdx idx = s0.reasonOf (s.asg.trail.get! i) := by
      show s.asg.aReason.get! (IDX (s.asg.trail.get! i)).toNat = s0.asg.aReason.get! (IDX (s.asg.trail.get! i)).toNat
      rw [ha]
    have hrf' : ref = s0.reasonOf (s.asg.trail.get! i) := hrf
    have hbf : s.isBinaryReason idx = s0.binOf (s.asg.trail.get! i) := by
      show (s.asg.aBits.get! (IDX (s.asg.trail.get! i)).toNat &&& _ != 0) =
        (s0.asg.aBits.get! (IDX (s.asg.trail.get! i)).toNat &&& _ != 0)
      rw [ha]
    -- the state after the step
    have hQw := hQ
    have hstep : RFN s' s0 ∧ (∀ j l, j < i + 1 → s0.trailL[j]? = some l → MarkedR s0 start l →
        s'.arena.reason (s0.reasonOf l) = mark) ∧
        (∀ x ∈ s0.arena.chain 0 s0.arena.sizeWards, s'.arena.reason x = s0.arena.reason x ∨
          ∃ (j : Nat) (l : Lit), s0.trailL[j]? = some l ∧ MarkedR s0 start l ∧ s0.reasonOf l = x) := by
      simp only [s']
      split
      · rename_i hc
        refine ⟨hR, fun j l hj hjl hm => ?_, hQw⟩
        by_cases e : j = i
        · subst e; rw [hlit] at hjl; cases hjl
          exfalso
          obtain ⟨_, hb, hd, hst⟩ := hm
          rw [hbf, hrf'] at hc
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          rcases hc with (hc | hc) | hc
          · rw [hb] at hc; simp at hc
          · exact hd hc
          · exact absurd hst (by rw [UInt32.le_iff_toNat_le]; rw [UInt32.lt_iff_toNat_lt] at hc; omega)
        · exact hP j l (by omega) hjl hm
      · rename_i hc
        -- a genuine reason clause
        have hmem : s.asg.trail.get! i ∈ s0.trailL := List.mem_of_getElem? hlit
        have hmi : MarkedR s0 start (s.asg.trail.get! i) := by
          rw [hbf, hrf'] at hc
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hc
          exact ⟨hpos _ hmem, by simpa using hc.1.1, hc.1.2,
            by rw [UInt32.le_iff_toNat_le]; rw [UInt32.lt_iff_toNat_lt] at hc; omega⟩
        have hch := markedR_chain hs hmem hmi
        have hlayS : s.arena.Layout := hR.arena.layout hs.layout
        have hchS : s.reasonIdx idx ∈ s.arena.chain 0 s.arena.sizeWards := by rw [hR.arena.chain, hrf]; exact hch
        refine ⟨⟨by rw [← hR.strip]; rfl, hR.arena.trans (setReason_same hlayS hchS mark)⟩,
          fun j l hj hjl hm => ?_, fun x hx => ?_⟩
        rotate_left
        · have hx' : x ∈ s.arena.chain 0 s.arena.sizeWards := by rw [hR.arena.chain]; exact hx
          show (s.arena.setReason (s.reasonIdx idx) mark).reason x = _ ∨ _
          rw [setReason_reason _ hlayS hchS hx']
          split
          · rename_i e
            exact Or.inr ⟨i, s.asg.trail.get! i, hlit, hmi, by rw [← hrf]; exact e.symm⟩
          · exact hQw x hx
        have hmemj : l ∈ s0.trailL := List.mem_of_getElem? hjl
        have hchj : s0.reasonOf l ∈ s.arena.chain 0 s.arena.sizeWards := by
          rw [hR.arena.chain]; exact markedR_chain hs hmemj hm
        show (s.arena.setReason (s.reasonIdx idx) mark).reason _ = mark
        rw [setReason_reason _ hlayS hchS hchj]
        split
        · rfl
        · rename_i hne
          by_cases e : j = i
          · subst e; rw [hlit] at hjl; cases hjl; exact absurd hrf.symm hne
          · exact hP j l (by omega) hjl hm
    exact ih hstep.1 hstep.2.1 hstep.2.2
  | case2 s i hi =>
    intro hR hP hQ
    rw [markReasonLoop, ite_eq_right hi]
    exact ⟨hR, fun j l hj hjl hm => hP j l (by omega) hjl hm, hQ⟩

theorem markReasonClauses_spec {Φ : (Nat → Bool) → Prop} (s : Solver) (start : Ref) (mark : Bool)
    (hs : SInv Φ s) (huf : s.asg.unflushed = 0) :
    RFN (s.markReasonClauses start mark) s ∧
    (∀ l, s.IsTrue l → MarkedR s start l → (s.markReasonClauses start mark).arena.reason (s.reasonOf l) = mark) ∧
    (∀ x ∈ s.arena.chain 0 s.arena.sizeWards, (s.markReasonClauses start mark).arena.reason x = s.arena.reason x ∨
      ∃ l, s.IsTrue l ∧ MarkedR s start l ∧ s.reasonOf l = x) := by
  obtain ⟨h1, h2, h3⟩ := markReasonLoop_spec start mark s.asg.trail.size s hs (Nat.le_refl _)
    (flushed_lvl_pos hs.rsizes huf) s 0 (RFN.refl s)
    (fun j l hj => absurd hj (by omega)) (fun x _ => Or.inl rfl)
  refine ⟨h1, fun l ht hm => ?_, fun x hx => ?_⟩
  rotate_left
  · rcases h3 x hx with h | ⟨j, l, hjl, hm, e⟩
    · exact Or.inl h
    · exact Or.inr ⟨l, hs.core.trailTrue l (List.mem_of_getElem? hjl), hm, e⟩
  rcases hs.core.trueOnTrail l ht with hl | hl
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hl
    have hb : j < s.trailL.length := (List.getElem?_eq_some_iff.mp hj).1
    exact h2 j l (by simpa [trailL] using hb) hj hm
  · have := hm.1; omega

/-! ### Collecting the candidates -/

theorem setUsed_reason (a : Arena) (h : a.Layout) {c x : Ref} (hc : c ∈ a.chain 0 a.sizeWards)
    (hx : x ∈ a.chain 0 a.sizeWards) (u : UInt32) : (a.setUsed c u).reason x = a.reason x := by
  have hb := h.mem_bounds hc
  have hm := h.mult4
  have hw := wardsOfClause_pos (a.ext c)
  unfold reason flag setUsed setWord0
  by_cases e : x = c
  · subst e
    show ((a.words.set! (base x) _).get! (base x) &&& _ != 0) = (a.word0 x &&& _ != 0)
    rw [U32Vec.get!_set!_self _ _ _ (by unfold base; omega)]
    have key : ∀ (w : UInt32), ((w &&& ((1 <<< ClauseHeader.usedShift) - 1)) |||
        ((u &&& MAX_USED) <<< ClauseHeader.usedShift)) &&& ClauseHeader.reasonBit = w &&& ClauseHeader.reasonBit := by
      intro w; simp only [ClauseHeader.usedShift, MAX_USED, ClauseHeader.reasonBit]; bv_k
    rw [key]
  · show ((a.words.set! (base c) _).get! (base x) &&& _ != 0) = (a.word0 x &&& _ != 0)
    rw [U32Vec.get!_set!_ne _ _ _ _ ((header_ne h hc hx).2.2.2 (Ne.symm e))]
    rfl

/-- The candidate loop of `collect_reducibles`. -/
theorem collectLoop_spec (refs : Array Ref) (tier1 tier2 : UInt32) (s0 : Solver) (hlay : s0.arena.Layout)
    (hrefs : ∀ x ∈ refs.toList, x ∈ s0.arena.chain 0 s0.arena.sizeWards) :
    ∀ s reds i, RF s s0 → (∀ x ∈ s0.arena.chain 0 s0.arena.sizeWards, s.arena.reason x = s0.arena.reason x) →
    (∀ x ∈ reds, x.ref ∈ refs.toList ∧ s0.arena.redundant x.ref = true ∧ s0.arena.reason x.ref = false) →
    RF (collectLoop refs tier1 tier2 s reds i).1 s0 ∧
    (∀ x ∈ s0.arena.chain 0 s0.arena.sizeWards,
      (collectLoop refs tier1 tier2 s reds i).1.arena.reason x = s0.arena.reason x) ∧
    (∀ x ∈ (collectLoop refs tier1 tier2 s reds i).2,
      x.ref ∈ refs.toList ∧ s0.arena.redundant x.ref = true ∧ s0.arena.reason x.ref = false) := by
  -- the `used` update
  have hU : ∀ (s : Solver) (c : Ref) (u : UInt32), RF s s0 → c ∈ refs.toList →
      (∀ x ∈ s0.arena.chain 0 s0.arena.sizeWards, s.arena.reason x = s0.arena.reason x) →
      let s' := if u != 0 then { s with arena := s.arena.setUsed c (u - 1) } else s
      RF s' s0 ∧ (∀ x ∈ s0.arena.chain 0 s0.arena.sizeWards, s'.arena.reason x = s0.arena.reason x) := by
    intro s c u h1 hc h2 s'
    simp only [s']
    split
    · have hl : s.arena.Layout := h1.arena.layout hlay
      have hc' : c ∈ s.arena.chain 0 s.arena.sizeWards := by rw [h1.arena.chain]; exact hrefs c hc
      refine ⟨⟨by rw [← h1.strip]; rfl, h1.arena.trans (setUsed_same hl hc' _)⟩, fun x hx => ?_⟩
      have hx' : x ∈ s.arena.chain 0 s.arena.sizeWards := by rw [h1.arena.chain]; exact hx
      show (s.arena.setUsed c (u - 1)).reason x = _
      rw [setUsed_reason _ hl hc' hx']; exact h2 x hx
    · exact ⟨h1, h2⟩
  intro s reds i
  induction s, reds, i using collectLoop.induct refs tier1 tier2 with
  | case1 s reds i hi c hc ih =>
    intro h1 h2 h3; rw [collectLoop, dite_eq_left hi]; dsimp only; rw [ite_eq_left hc]; exact ih h1 h2 h3
  | case2 s reds i hi c hc used s' hr ih =>
    intro h1 h2 h3
    rw [collectLoop, dite_eq_left hi]; dsimp only; rw [ite_eq_right hc]
    have hcm : c ∈ refs.toList := by simp [c]
    obtain ⟨k1, k2⟩ := hU s c used h1 hcm h2
    have hr' : (if used != 0 then { s with arena := s.arena.setUsed c (used - 1) } else s).arena.reason c = true := hr
    rw [ite_eq_left hr']
    exact ih k1 k2 h3
  | case3 s reds i hi c hc used s' hr glue hg ih =>
    intro h1 h2 h3
    rw [collectLoop, dite_eq_left hi]; dsimp only; rw [ite_eq_right hc]
    have hcm : c ∈ refs.toList := by simp [c]
    obtain ⟨k1, k2⟩ := hU s c used h1 hcm h2
    have hr' : ¬ (if used != 0 then { s with arena := s.arena.setUsed c (used - 1) } else s).arena.reason c = true := hr
    rw [ite_eq_right hr']; try dsimp only
    have hg' := hg; simp only [glue, s', used, c, dite_eq_ite] at hg'
    rw [ite_eq_left hg']
    exact ih k1 k2 h3
  | case4 s reds i hi c hc used s' hr glue hg negSize negGlue ih =>
    intro h1 h2 h3
    rw [collectLoop, dite_eq_left hi]; dsimp only; rw [ite_eq_right hc]
    have hcm : c ∈ refs.toList := by simp [c]
    obtain ⟨k1, k2⟩ := hU s c used h1 hcm h2
    have hr' : ¬ (if used != 0 then { s with arena := s.arena.setUsed c (used - 1) } else s).arena.reason c = true := hr
    rw [ite_eq_right hr']; try dsimp only
    have hg' := hg; simp only [glue, s', used, c, dite_eq_ite] at hg'
    rw [ite_eq_right hg']
    simp only [negSize, negGlue, glue, s', used, c, dite_eq_ite] at ih
    apply ih k1 k2
    intro x hx
    rcases Array.mem_push.mp hx with hx | hx
    · exact h3 x hx
    · subst hx
      refine ⟨hcm, ?_, ?_⟩
      · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
        have := (h1.arena.flags (hrefs c hcm)).2.1; rw [← this]; exact hc.1
      · rw [← k2 c (hrefs c hcm)]; simpa using hr'
  | case5 s reds i hi => intro h1 h2 h3; rw [collectLoop, dite_eq_right hi]; exact ⟨h1, h2, h3⟩

theorem collectFrom_spec (refs : Array Ref) (k : Nat) (s0 s : Solver) (hlay : s0.arena.Layout)
    (hrefs : ∀ x ∈ refs.toList, x ∈ s0.arena.chain 0 s0.arena.sizeWards) (hs : RF s s0) (ha : s.arena = s0.arena) :
    RF (collectFrom refs k s).2 s0 ∧
    (∀ x ∈ s0.arena.chain 0 s0.arena.sizeWards, (collectFrom refs k s).2.arena.reason x = s0.arena.reason x) ∧
    ∀ reds, (collectFrom refs k s).1 = some reds → reds.size ≠ 0 ∧
      ∀ x ∈ reds, x.ref ∈ refs.toList ∧ s0.arena.redundant x.ref = true ∧ s0.arena.reason x.ref = false := by
  have hr0 : ∀ x ∈ s0.arena.chain 0 s0.arena.sizeWards, s.arena.reason x = s0.arena.reason x := by
    intro x _; rw [ha]
  unfold collectFrom
  dsimp only
  generalize s.tier1Limit = t1
  generalize max t1 s.tier2Limit = t2
  obtain ⟨c1, c2, c3⟩ := collectLoop_spec refs t1 t2 s0 hlay hrefs s #[] k hs hr0 (fun x hx => by simp at hx)
  generalize collectLoop refs t1 t2 s #[] k = R at c1 c2 c3 ⊢
  obtain ⟨u, reds⟩ := R
  dsimp only at c1 c2 c3 ⊢
  split
  · exact ⟨c1, c2, fun reds h => by simp at h⟩
  · rename_i hne
    refine ⟨c1, c2, fun reds' h => ?_⟩
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨by simpa using hne, c3⟩

/-- `first_reducible` as set by `collect_reducibles`: the first redundant clause from `start`. -/
def cfr (s : Solver) (start : Ref) : Ref :=
  if skipIrredundant s.arena (s.arena.clauseRefsFrom start) 0 ≥ (s.arena.clauseRefsFrom start).size then INVALID_REF
  else (s.arena.clauseRefsFrom start)[skipIrredundant s.arena (s.arena.clauseRefsFrom start) 0]!

theorem skipIrredundant_spec (a : Arena) (refs : Array Ref) : ∀ k, k ≤ refs.size →
    k ≤ skipIrredundant a refs k ∧ skipIrredundant a refs k ≤ refs.size ∧
    (∀ j (hj : j < refs.size), k ≤ j → j < skipIrredundant a refs k → a.redundant refs[j] = false) ∧
    (∀ (hk : skipIrredundant a refs k < refs.size), a.redundant refs[skipIrredundant a refs k] = true) := by
  intro k
  fun_induction skipIrredundant a refs k with
  | case1 k hk hr => intro _; exact ⟨Nat.le_refl _, by omega, fun j _ h1 h2 => by omega, fun _ => hr⟩
  | case2 k hk hr ih =>
    intro _
    obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
    refine ⟨by omega, i2, fun j hj h1 h2 => ?_, i4⟩
    by_cases e : j = k
    · subst e; simpa using hr
    · exact i3 j hj (by omega) h2
  | case3 k hk => intro _; exact ⟨Nat.le_refl _, by omega, fun j hj h1 h2 => by omega, fun h => by omega⟩

theorem _root_.LeanKissat.Arena.LayoutTo.pairwise {a : Arena} : ∀ {r : Ref} {e : Nat} {refs : List Ref},
    LayoutTo a r e refs → refs.Pairwise (fun x y => x.toNat < y.toNat) := by
  intro r e refs
  induction refs generalizing r with
  | nil => intro _; exact List.Pairwise.nil
  | cons r' rs ih =>
    intro h
    obtain ⟨rfl, _, _, hnext, hrest⟩ := h
    refine List.Pairwise.cons (fun y hy => ?_) (ih hrest)
    have := (LayoutTo.mem_bounds hrest y hy).1
    have := wardsOfClause_pos (a.ext r')
    omega

/-- The value set by `collect_reducibles` bounds the live redundant clauses if they all are at or after
  `start`. -/
theorem cfr_frok {s : Solver} {start : Ref} {P Q : List Ref} (hlay : s.arena.Layout)
    (hP : LayoutTo s.arena 0 start.toNat P) (hPQ : s.refsL = P ++ Q)
    (hQ : LayoutTo s.arena start s.arena.sizeWards Q)
    (hst : ∀ c, s.LiveRef c → s.arena.redundant c = true → start ≤ c) :
    FROK { s with firstReducible := cfr s start } := by
  have hQc : (s.arena.clauseRefsFrom start).toList = Q := by
    rw [clauseRefsFrom_eq hQ]; simp only
    exact hQ.chain_eq _ (by have := hQ.length_le; omega)
  have hsz : (s.arena.clauseRefsFrom start).size = Q.length := by rw [← hQc]; simp
  obtain ⟨k0, k1, k2, k3⟩ := skipIrredundant_spec s.arena (s.arena.clauseRefsFrom start) 0 (Nat.zero_le _)
  generalize hk : skipIrredundant s.arena (s.arena.clauseRefsFrom start) 0 = k at k0 k1 k2 k3
  have hcfr : cfr s start = if k ≥ (s.arena.clauseRefsFrom start).size then INVALID_REF
      else (s.arena.clauseRefsFrom start)[k]! := by unfold cfr; rw [hk]
  have hget : ∀ j (hj : j < Q.length), (s.arena.clauseRefsFrom start)[j]'(by omega) = Q[j] := by
    intro j hj; simp only [← hQc, Array.getElem_toList]
  have hpw := hQ.pairwise
  have hb : s.arena.sizeWards ≤ 2 ^ 31 := hlay.bound
  refine ⟨fun c hc hcr => ?_, ?_⟩
  · have hcQ : c ∈ Q := by
      have h1 : c ∈ P ++ Q := by rw [← hPQ]; exact hc.1
      rcases List.mem_append.mp h1 with h1 | h1
      · have := (hP.mem_bounds c h1).2.1
        have := wardsOfClause_pos (s.arena.ext c)
        have := UInt32.le_iff_toNat_le.mp (hst c hc hcr); omega
      · exact h1
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcQ
    have hjk : k ≤ j := by
      apply Classical.byContradiction; intro hlt
      have := k2 j (by omega) (Nat.zero_le _) (by omega)
      rw [hget j hj] at this; rw [this] at hcr; exact absurd hcr (by simp)
    have hkq : k < Q.length := by omega
    show cfr s start ≠ INVALID_REF ∧ cfr s start ≤ Q[j]
    rw [hcfr, ite_eq_right (by omega), getElem!_pos _ _ (by omega), hget k hkq]
    have hlt : Q[k].toNat < 2 ^ 31 := by
      have := (hQ.mem_bounds _ (List.getElem_mem hkq)).2.1; have := wardsOfClause_pos (s.arena.ext Q[k]); omega
    refine ⟨fun e => ?_, ?_⟩
    · have : Q[k].toNat = 4294967295 := by rw [e]; rfl
      omega
    · rcases Nat.lt_or_eq_of_le hjk with h | h
      · exact UInt32.le_iff_toNat_le.mpr (Nat.le_of_lt (List.pairwise_iff_getElem.mp hpw k j hkq hj h))
      · subst h; exact UInt32.le_refl _
  · show cfr s start = INVALID_REF ∨ cfr s start ∈ s.refsL
    rw [hcfr]
    split
    · exact Or.inl rfl
    · right
      rw [getElem!_pos _ _ (by omega), hget k (by omega), hPQ]
      exact List.mem_append_right _ (List.getElem_mem _)

theorem collectReducibles_spec (s : Solver) (start : Ref) (hlay : s.arena.Layout)
    (hQ : ∀ x ∈ s.arena.chain start s.arena.sizeWards, x ∈ s.arena.chain 0 s.arena.sizeWards) :
    RF (s.collectReducibles start).2 { s with firstReducible := cfr s start } ∧
    (∀ x ∈ s.arena.chain 0 s.arena.sizeWards, (s.collectReducibles start).2.arena.reason x = s.arena.reason x) ∧
    ∀ reds, (s.collectReducibles start).1 = some reds → reds.size ≠ 0 ∧
      ∀ x ∈ reds, x.ref ∈ s.arena.chain start s.arena.sizeWards ∧ s.arena.redundant x.ref = true ∧
        s.arena.reason x.ref = false := by
  unfold collectReducibles
  dsimp only
  have hrefs : ∀ x ∈ (s.arena.clauseRefsFrom start).toList, x ∈ s.arena.chain 0 s.arena.sizeWards := by
    intro x hx; exact hQ x (mem_clauseRefsFrom hx)
  split
  · rename_i hge
    rw [show cfr s start = INVALID_REF from by unfold cfr; exact ite_eq_left hge]
    exact ⟨⟨rfl, Arena.Same.refl _⟩, fun _ _ => rfl, fun reds h => by simp at h⟩
  · rename_i hlt
    rw [show cfr s start = (s.arena.clauseRefsFrom start)[skipIrredundant s.arena (s.arena.clauseRefsFrom start) 0]!
      from by unfold cfr; exact ite_eq_right hlt]
    generalize skipIrredundant s.arena (s.arena.clauseRefsFrom start) 0 = k
    obtain ⟨c1, c2, c3⟩ := collectFrom_spec (s.arena.clauseRefsFrom start) k
      ({ s with firstReducible := (s.arena.clauseRefsFrom start)[k]! } : Solver)
      ({ s with firstReducible := (s.arena.clauseRefsFrom start)[k]! } : Solver) hlay hrefs (RF.refl _) rfl
    refine ⟨c1, c2, fun reds h => ?_⟩
    obtain ⟨k1, k2⟩ := c3 reds h
    exact ⟨k1, fun x hx => by obtain ⟨a, b, c⟩ := k2 x hx; exact ⟨mem_clauseRefsFrom a, b, c⟩⟩

/-! ### Marking garbage -/

/-- `b` is `a` with garbage bits set on some redundant non-reason clauses at or after `start`. -/
structure GSame (a b : Arena) (start : Ref) : Prop where
  wsize : b.words.size = a.words.size
  other : ∀ j, (∀ x ∈ a.chain 0 a.sizeWards, j ≠ base x) → b.words.get! j = a.words.get! j
  hdr : ∀ x ∈ a.chain 0 a.sizeWards, b.word0 x = a.word0 x ∨
    (b.word0 x = a.word0 x ||| ClauseHeader.garbageBit ∧ start ≤ x ∧ a.redundant x = true ∧ a.reason x = false)

theorem garbage_or_flags (w : UInt32) :
    ((w ||| ClauseHeader.garbageBit) &&& ClauseHeader.redundantBit != 0) = (w &&& ClauseHeader.redundantBit != 0) ∧
    ((w ||| ClauseHeader.garbageBit) &&& ClauseHeader.shrunkenBit != 0) = (w &&& ClauseHeader.shrunkenBit != 0) ∧
    ((w ||| ClauseHeader.garbageBit) &&& ClauseHeader.reasonBit != 0) = (w &&& ClauseHeader.reasonBit != 0) ∧
    ((w ||| ClauseHeader.garbageBit) &&& ClauseHeader.garbageBit != 0) = true ∧
    (w ||| ClauseHeader.garbageBit) ||| ClauseHeader.garbageBit = w ||| ClauseHeader.garbageBit := by
  simp only [ClauseHeader.shrunkenBit, ClauseHeader.redundantBit, ClauseHeader.garbageBit, ClauseHeader.reasonBit]
  have k : ∀ (x y : UInt32), (x = 0 ↔ y = 0) → (x != 0) = (y != 0) := by
    intro x y h; cases h1 : (x != 0) <;> cases h2 : (y != 0) <;> simp_all
  refine ⟨k _ _ (by constructor <;> intro h <;> bv_k), k _ _ (by constructor <;> intro h <;> bv_k),
    k _ _ (by constructor <;> intro h <;> bv_k), ?_, by bv_k⟩
  have : (w ||| ((1 : UInt32) <<< 19)) &&& ((1 : UInt32) <<< 19) = (1 : UInt32) <<< 19 := by bv_k
  rw [this]; decide

section G
variable {a b : Arena} {start : Ref}

theorem GSame.flags (h : GSame a b start) {x : Ref} (hx : x ∈ a.chain 0 a.sizeWards) :
    b.redundant x = a.redundant x ∧ b.shrunken x = a.shrunken x ∧ b.reason x = a.reason x ∧
    (a.garbage x = true → b.garbage x = true) ∧
    (b.garbage x = true → a.garbage x = true ∨ (start ≤ x ∧ a.redundant x = true ∧ a.reason x = false)) := by
  unfold redundant shrunken reason garbage flag
  rcases h.hdr x hx with e | ⟨e, h1, h2, h3⟩
  · rw [e]; exact ⟨rfl, rfl, rfl, id, Or.inl⟩
  · obtain ⟨f1, f2, f3, f4, _⟩ := garbage_or_flags (a.word0 x)
    rw [e, f1, f2, f3, f4]
    exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => Or.inr ⟨h1, h2, h3⟩⟩

theorem GSame.size (h : GSame a b start) (hl : a.Layout) {x : Ref} (hx : x ∈ a.chain 0 a.sizeWards) :
    b.size x = a.size x ∧ b.searched x = a.searched x ∧ b.litsL x = a.litsL x := by
  have hne : ∀ y ∈ a.chain 0 a.sizeWards, base y ≠ base x + 1 ∧ base y ≠ base x + 2 ∧
      (∀ k, k < (a.size x).toNat → base y ≠ litPos x k) ∧ (y ≠ x → base y ≠ base x) :=
    fun y hy => header_ne hl hy hx
  have hs : b.size x = a.size x := h.other _ (fun y hy => Ne.symm (hne y hy).2.1)
  refine ⟨hs, h.other _ (fun y hy => Ne.symm (hne y hy).1), ?_⟩
  unfold litsL; rw [hs]
  apply List.map_congr_left; intro k hk; simp at hk
  exact h.other _ (fun y hy => Ne.symm ((hne y hy).2.2.1 k hk))

theorem GSame.chain (h : GSame a b start) (hl : a.Layout) : b.chain 0 b.sizeWards = a.chain 0 a.sizeWards :=
  (chain_of_hdr hl h.wsize h.other (fun _ hx => (h.flags hx).2.1)).1

theorem GSame.gset (h : GSame a b start) : GSet a b :=
  ⟨h.wsize, h.other, fun x hx => (h.hdr x hx).imp id (fun h => h.1)⟩

theorem GSame.layout (h : GSame a b start) (hl : a.Layout) : b.Layout :=
  (chain_of_hdr hl h.wsize h.other (fun _ hx => (h.flags hx).2.1)).2

theorem GSame.ext (h : GSame a b start) (hl : a.Layout) :
    ∀ x ∈ a.chain 0 a.sizeWards, b.ext x = a.ext x ∧ b.TermOK x :=
  ext_of_hdr hl h.other (fun _ hx => (h.flags hx).2.1)

theorem GSame.refl (a : Arena) (start : Ref) : GSame a a start := ⟨rfl, fun _ _ => rfl, fun _ _ => Or.inl rfl⟩

theorem GSame.trans {c : Arena} (h1 : GSame a b start) (h2 : GSame b c start) (hl : a.Layout) :
    GSame a c start := by
  have hch := h1.chain hl
  refine ⟨h2.wsize.trans h1.wsize, fun j hj => ?_, fun x hx => ?_⟩
  · rw [h2.other j (by rw [hch]; exact hj), h1.other j hj]
  · have hxb : x ∈ b.chain 0 b.sizeWards := by rw [hch]; exact hx
    obtain ⟨f1, _, f3, _⟩ := h1.flags hx
    rcases h2.hdr x hxb with e2 | ⟨e2, k1, k2, k3⟩ <;> rcases h1.hdr x hx with e1 | ⟨e1, m1, m2, m3⟩
    · exact Or.inl (e2.trans e1)
    · exact Or.inr ⟨e2.trans e1, m1, m2, m3⟩
    · exact Or.inr ⟨by rw [e2, e1], k1, by rw [← f1]; exact k2, by rw [← f3]; exact k3⟩
    · exact Or.inr ⟨by rw [e2, e1, (garbage_or_flags _).2.2.2.2], m1, m2, m3⟩

theorem setGarbage_gsame (hl : a.Layout) {r : Ref} (hr : r ∈ a.chain 0 a.sizeWards) (hs : start ≤ r)
    (hred : a.redundant r = true) (hreas : a.reason r = false) : GSame a (a.setGarbage r true) start := by
  have hb := hl.mem_bounds hr
  have hm := hl.mult4
  have hw := wardsOfClause_pos (a.ext r)
  have hget : ∀ j, (a.setGarbage r true).words.get! j = if base r = j then a.word0 r ||| ClauseHeader.garbageBit
      else a.words.get! j := by
    intro j
    show (a.words.set! (base r) (if true = true then a.word0 r ||| _ else _)).get! j = _
    rw [U32Vec.get!_set!]
    by_cases e : base r = j
    · rw [ite_eq_left ⟨e, by rw [← e]; unfold base; omega⟩, ite_eq_left e]; rfl
    · rw [ite_eq_right (fun h => e h.1), ite_eq_right e]
  refine ⟨by simp [setGarbage, setFlag, setWord0], fun j hj => ?_, fun x hx => ?_⟩
  · rw [hget, ite_eq_right (fun e => hj r hr e.symm)]
  · by_cases e : x = r
    · subst e; right
      refine ⟨by unfold word0; rw [hget, ite_eq_left rfl]; rfl, hs, hred, hreas⟩
    · left; unfold word0; rw [hget, ite_eq_right ((header_ne hl hr hx).2.2.2 (Ne.symm e))]

end G

theorem markClauseAsGarbage_red (s : Solver) (r : Ref) (hred : s.arena.redundant r = true) :
    stripRFN (s.markClauseAsGarbage r) = stripRFN s ∧ (s.markClauseAsGarbage r).arena = s.arena.setGarbage r true := by
  unfold markClauseAsGarbage decClause
  rw [hred]
  exact ⟨rfl, rfl⟩

/-- The candidates marked as garbage are redundant clauses at or after `start` that are not reasons
  (C asserts it in `mark_less_useful_clauses_as_garbage`). -/
theorem markGarbageLoop_spec (start : Ref) (reds : Array Reducible) (n : Nat) (s0 : Solver) (hl : s0.arena.Layout)
    (hreds : ∀ i : Nat, i < n → start ≤ (reds[i]!).ref ∧ (reds[i]!).ref ∈ s0.arena.chain 0 s0.arena.sizeWards ∧
      s0.arena.redundant (reds[i]!).ref = true ∧ s0.arena.reason (reds[i]!).ref = false) :
    ∀ s i, stripRFN s = stripRFN s0 → GSame s0.arena s.arena start →
    stripRFN (markGarbageLoop reds n s i) = stripRFN s0 ∧
      GSame s0.arena (markGarbageLoop reds n s i).arena start := by
  intro s i
  induction s, i using markGarbageLoop.induct reds n with
  | case1 s i hi ih =>
    intro h1 h2
    rw [markGarbageLoop, ite_eq_left hi]
    obtain ⟨k1, k2, k3, k4⟩ := hreds i hi
    obtain ⟨f1, -, f3, -⟩ := h2.flags k2
    have hred : s.arena.redundant (reds[i]!).ref = true := by rw [f1]; exact k3
    have hreas : s.arena.reason (reds[i]!).ref = false := by rw [f3]; exact k4
    apply ih
    · rw [(markClauseAsGarbage_red s _ hred).1]; exact h1
    · rw [(markClauseAsGarbage_red s _ hred).2]
      have hls : s.arena.Layout := h2.layout hl
      have hch : (reds[i]!).ref ∈ s.arena.chain 0 s.arena.sizeWards := by rw [h2.chain hl]; exact k2
      exact h2.trans (setGarbage_gsame hls hch k1 hred hreas) hl
  | case2 s i hi =>
    intro h1 h2; rw [markGarbageLoop, ite_eq_right hi]; exact ⟨h1, h2⟩

/-- The sorted candidates of `collect_reducibles` meet the precondition of `markGarbageLoop_spec`. -/
theorem sorted_cands {x c : Solver} {start : Ref} {Q : List Ref} (reds : Array Reducible)
    (hQ : LayoutTo x.arena start x.arena.sizeWards Q) (hQc : x.arena.chain start x.arena.sizeWards = Q)
    (hQsub : ∀ y ∈ Q, y ∈ c.arena.chain 0 c.arena.sizeWards)
    (hreds : ∀ y ∈ reds, y.ref ∈ x.arena.chain start x.arena.sizeWards ∧ x.arena.redundant y.ref = true ∧
      x.arena.reason y.ref = false)
    (hred : ∀ y ∈ Q, c.arena.redundant y = x.arena.redundant y)
    (hrea : ∀ y ∈ Q, c.arena.reason y = x.arena.reason y) (n : Nat)
    (hn : n ≤ (Radix.radixSortArray64 (·.rank) reds).size) :
    ∀ i : Nat, i < n → start ≤ ((Radix.radixSortArray64 (·.rank) reds)[i]!).ref ∧
      ((Radix.radixSortArray64 (·.rank) reds)[i]!).ref ∈ c.arena.chain 0 c.arena.sizeWards ∧
      c.arena.redundant ((Radix.radixSortArray64 (·.rank) reds)[i]!).ref = true ∧
      c.arena.reason ((Radix.radixSortArray64 (·.rank) reds)[i]!).ref = false := by
  intro i hi
  have hp := Radix.radixSortArray64_perm (·.rank) reds
  have hi' : i < (Radix.radixSortArray64 (·.rank) reds).size := by omega
  have hmem : (Radix.radixSortArray64 (·.rank) reds)[i]! ∈ reds := by
    rw [getElem!_pos _ i hi']
    exact Array.mem_def.mpr (hp.subset (Array.getElem_mem_toList hi'))
  obtain ⟨k1, k2, k3⟩ := hreds _ hmem
  rw [hQc] at k1
  refine ⟨UInt32.le_iff_toNat_le.mpr (hQ.mem_bounds _ k1).1, hQsub _ k1, by rw [hred _ k1]; exact k2,
    by rw [hrea _ k1]; exact k3⟩

theorem _root_.LeanKissat.Arena.LayoutTo.congr_ss {a b : Arena} : ∀ {r : Ref} {e : Nat} {refs : List Ref},
    LayoutTo a r e refs → (∀ x ∈ refs, b.ext x = a.ext x ∧ b.TermOK x) → LayoutTo b r e refs := by
  intro r e refs
  induction refs generalizing r with
  | nil => intro h _; exact h
  | cons r' rs ih =>
    intro h hq
    obtain ⟨rfl, hlt, _, hnext, hrest⟩ := h
    obtain ⟨e2, hshb⟩ := hq r' (List.mem_cons_self ..)
    have hn : a.nextClause r' = b.nextClause r' := nextClause_congr e2.symm
    refine ⟨rfl, hlt, hshb, by rw [← hn, hnext, e2], ?_⟩
    rw [← hn]
    exact ih hrest (fun x hx => hq x (List.mem_cons_of_mem _ hx))

/-- Marking redundant non-reason clauses as garbage keeps the collection precondition. -/
theorem gsame_colPre {Φ : (Nat → Bool) → Prop} {u v : Solver} {start : Ref} {P Q : List Ref}
    (h : ColPre Φ u start P Q) (h1 : stripRFN v = stripRFN u) (h2 : GSame u.arena v.arena start) :
    ColPre Φ v start P Q ∧ IrrMono u v ∧ (∀ i b, AnaBit b → v.abit i b = u.abit i b) ∧ v.clause = u.clause ∧
      Flg v = Flg u ∧ (∀ c, v.InDB c → u.InDB c) := by
  have e : ∀ {α : Type} (g : Solver → α), (∀ x, g (stripRFN x) = g x) → g v = g u := by
    intro α g hg; rw [← hg v, ← hg u, h1]
  have ea : v.asg = u.asg := e (fun x => x.asg) (fun _ => rfl)
  have ew : v.watches = u.watches := e (fun x => x.watches) (fun _ => rfl)
  have ev : v.vars = u.vars := e (fun x => x.vars) (fun _ => rfl)
  have hs := h.sinv
  have hl := hs.layout
  have hch := h2.chain hl
  have hflg : Flg v = Flg u := by rw [← flg_stripRFN v, ← flg_stripRFN u, h1]
  have eFT : v.frameTrail = u.frameTrail := e (fun x => x.frameTrail) (fun _ => rfl)
  have eFD : v.frameDecision = u.frameDecision := e (fun x => x.frameDecision) (fun _ => rfl)
  have eFU : v.frameUsed = u.frameUsed := e (fun x => x.frameUsed) (fun _ => rfl)
  have eLvs : v.levels = u.levels := e (fun x => x.levels) (fun _ => rfl)
  have eLv : v.level = u.level := e (fun x => x.level) (fun _ => rfl)
  have eP : v.propagate = u.propagate := e (fun x => x.propagate) (fun _ => rfl)
  have eD : v.delayed = u.delayed := e (fun x => x.delayed) (fun _ => rfl)
  have eCl : v.clause = u.clause := e (fun x => x.clause) (fun _ => rfl)
  have eRefs : v.refsL = u.refsL := hch
  have eE : v.entries = u.entries := by funext l; simp [entries, watchesOf, ew]
  have eB : ∀ a b, v.BinWatched a b ↔ u.BinWatched a b := by intro a b; simp [BinWatched, eE]
  -- clause views
  have hview : ∀ r ∈ u.refsL, v.clauseL r = u.clauseL r ∧ v.arena.size r = u.arena.size r ∧
      v.arena.searched r = u.arena.searched r ∧ v.arena.redundant r = u.arena.redundant r ∧
      (2 ≤ (u.arena.size r).toNat → v.lit0 r = u.lit0 r ∧ v.lit1 r = u.lit1 r) := by
    intro r hr
    obtain ⟨s1, s2, s3⟩ := h2.size hl hr
    refine ⟨s3, s1, s2, (h2.flags hr).1, fun h2' => ⟨lit_eq_of_litsL s1 s3 (by rw [s1]; omega),
      lit_eq_of_litsL s1 s3 (by rw [s1]; omega)⟩⟩
  have hliveV : ∀ r, v.LiveRef r → u.LiveRef r := by
    intro r ⟨h1r, h2r⟩
    rw [eRefs] at h1r
    refine ⟨h1r, ?_⟩
    cases hg : u.arena.garbage r
    · rfl
    · have := (h2.flags h1r).2.2.2.1 hg; rw [this] at h2r; simp at h2r
  have hdbV : ∀ c, v.InDB c → u.InDB c := by
    intro c hc
    rcases hc with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact Or.inl ⟨r, hliveV r hr, (hview r (hliveV r hr).1).1⟩
    · exact Or.inr ⟨a, b, (eB a b).mp hab, rfl⟩
  have hT : v.IsTrue = u.IsTrue := by funext l; simp [IsTrue, ea]
  have hL : v.lvl = u.lvl := by funext l; simp [lvl, ea]
  have hTr : v.trailL = u.trailL := by simp [trailL, ea]
  have hFr : v.framesL = u.framesL := by simp [framesL, eFT]
  have hPL : v.pushLevel = u.pushLevel := by funext p; simp [pushLevel, hFr]
  have hRo : v.reasonOf = u.reasonOf := by funext l; simp [reasonOf, reasonIdx, ea]
  have hBo : v.binOf = u.binOf := by funext l; simp [binOf, isBinaryReason, abit, abits, ea]
  have hInvS : ∀ Pp c, v.InvSAt Pp c ↔ u.InvSAt Pp c := by
    intro Pp c
    have : v.PropFalseAt = u.PropFalseAt := by
      funext Pp w k; simp [PropFalseAt, IsFalse, trailL, lvl, pushLevel, framesL, ea, eFT]
    simp only [InvSAt, this, IsTrue, lvl, ea]
  have hW := hs.ws
  have hws : v.WatchStruct := by
    refine ⟨fun l => by unfold watchesOf; rw [ew]; exact hW.words l, fun l b r hm => ?_, fun r hr => ?_,
      fun a b hab => ?_, by rw [eD]; exact hW.delayed, by rw [ew, ev]; exact hW.watchesSize,
      by rw [ev]; exact hW.varsBound, by rw [eE]; exact hW.binCnt,
      fun l hl => by rw [eE]; rw [ev] at hl; exact hW.high l hl⟩
    · rw [eE] at hm
      obtain ⟨k1, k2⟩ := hW.refOK l b r hm
      refine ⟨by rw [eRefs]; exact k1, fun hg => ?_⟩
      have hgu : u.arena.garbage r = false := hliveV r ⟨by rw [eRefs]; exact k1, hg⟩ |>.2
      obtain ⟨k3, k4⟩ := k2 hgu
      have hlu : u.LiveRef r := ⟨k1, hgu⟩
      obtain ⟨h3, _⟩ := hW.live r hlu
      obtain ⟨v1, _, _, _, v5⟩ := hview r k1
      obtain ⟨l0, l1⟩ := v5 (by omega)
      exact ⟨by rw [l0, l1]; exact k3, by rw [v1]; exact k4⟩
    · have hlu := hliveV r hr
      obtain ⟨h3, hnd, hs1, hs2, c0, c1, hv⟩ := hW.live r hlu
      obtain ⟨v1, v2, v3, _, v5⟩ := hview r hlu.1
      obtain ⟨l0, l1⟩ := v5 (by omega)
      refine ⟨by rw [v2]; exact h3, by rw [v1]; exact hnd, by rw [v3]; exact hs1, by rw [v3, v2]; exact hs2,
        by rw [eE, l0]; exact c0, by rw [eE, l1]; exact c1, fun x hx => ?_⟩
      rw [v1] at hx; have := hv x hx; unfold ValidLit at *; rw [ev]; exact this
    · rw [eB] at hab
      obtain ⟨k1, k2, k3, k4⟩ := hW.bin a b hab
      exact ⟨(eB b a).mpr k1, by unfold ValidLit at *; rw [ev]; exact k2, by unfold ValidLit at *; rw [ev]; exact k3, k4⟩
  have hcore : v.Core := core_congr ea ev hs.core
  have hlev : v.LevelOK := by
    have hl := hs.levelOK
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, DecOK.congr ea eFT eFD eLv hl.dec,
      by rw [eFU, eFT]; exact hl.usz, UsedIn.congr eFU eLvs hl.uin, TPos.congr ea hl.tpos⟩
    · rw [hT, hL, eLv]; exact hl.trueLe
    · rw [hTr, hL, hPL]; exact hl.pushLe
    · rw [hFr]; exact hl.sorted
    · rw [hFr, eLv]; exact hl.len
    · rw [hFr, eP]; exact hl.framesLe
    · rw [hTr, eP]; exact hl.propLe
    · rw [hFr]; exact hl.strict
    · rw [hFr, hTr]; exact hl.framesLt
    · rw [eFT]; exact hl.frames0
    · rw [eFD, eFT]; exact hl.fsz
  have hreas : v.ReasonOK := by
    intro l ht hl'
    rw [hT] at ht; rw [hL] at hl'
    have hR := hs.reasons l ht hl'
    unfold ReasonAt at hR ⊢
    rw [hRo, hBo]
    rcases hR with h0 | ⟨b1, b3⟩ | ⟨b1, b2, b3, b4, b6⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨b1, binAnte_congr ea b3⟩)
    · refine Or.inr (Or.inr ⟨b1, ⟨by rw [eRefs]; exact b2.1, ?_⟩, by rw [(hview _ b2.1).1]; exact b3,
        fun x hx hne => (ante_congr ea).mpr (b4 x (by rw [← (hview _ b2.1).1]; exact hx) hne),
        tight_congr ea (fun x hx => by rw [(hview _ b2.1).1]; exact hx) b6⟩)
      cases hg : v.arena.garbage (u.reasonOf l)
      · rfl
      · exfalso
        rcases (h2.flags b2.1).2.2.2.2 hg with hg' | ⟨hst, _, hre⟩
        · rw [b2.2] at hg'; simp at hg'
        · have hdec : u.reasonOf l ≠ DECISION_REASON := by
            intro e
            have hb := hl.mem_bounds b2.1
            have hbd := hl.bound
            have := wardsOfClause_pos (u.arena.ext (u.reasonOf l))
            have h4 : (u.reasonOf l).toNat < 2 ^ 31 := by omega
            rw [e] at h4; simp [DECISION_REASON] at h4
          have := h.rb l ht hl' b1 hdec hst
          rw [hre] at this; simp at this
  have hsv : SInv Φ v := ⟨hcore, hlev, hws, h2.layout hl, hreas,
    fun l ht hl' => by rw [hT] at ht; rw [hL] at hl'; exact hs.roots l ht hl',
    by have := hs.rsizes; unfold ReasonSizes at *; rw [ea, ev, hTr]; exact this,
    fun c hc => hs.db c (hdbV c hc), hs.binImp.congr ea⟩
  have hwP := fun x (hx : x ∈ P) => (show x ∈ u.refsL by rw [h.refs]; simp [hx])
  have hwQ := fun x (hx : x ∈ Q) => (show x ∈ u.refsL by rw [h.refs]; simp [hx])
  refine ⟨⟨hsv, fun c hc => ?_, by rw [eP, hTr]; exact h.prop,
    h.lp.congr_ss (fun x hx => h2.ext hl x (hwP x hx)), by rw [eRefs]; exact h.refs,
    ?_, fun l ht hl' hb hd hst => ?_, fun l hl' => by rw [eE]; exact h.empty l (by rw [← ev]; exact hl'),
    by rw [ea]; exact h.uf, fun r hr hg hre => ?_, fun r hr hg => ?_⟩,
    ?_, fun i b _ => by unfold abit abits; rw [ea], eCl, hflg, hdbV⟩
  · unfold InvS; rw [hInvS, eP]; exact h.invS c (hdbV c hc)
  · have hsw : v.arena.sizeWards = u.arena.sizeWards := by simp [sizeWards, h2.wsize]
    rw [hsw]
    exact h.lq.congr_ss (fun x hx => h2.ext hl x (hwQ x hx))
  · rw [hT] at ht; rw [hL] at hl'; rw [hBo] at hb; rw [hRo] at hd hst ⊢
    have := h.rb l ht hl' hb hd hst
    have hm := (reason_live hs.reasons ht hl' hb hd).1
    rw [(h2.flags hm).2.2.1]; exact this
  · have hy := hwQ r hr
    have hgu : u.arena.garbage r = false := by
      cases e : u.arena.garbage r
      · rfl
      · rw [(h2.flags hy).2.2.2.1 e] at hg; exact absurd hg (by simp)
    rw [(h2.flags hy).2.2.1] at hre
    rw [hT, hL, hBo, hRo]; exact h.rbr r hr hgu hre
  · have hy := hwP r hr
    have hgu : u.arena.garbage r = false := by
      cases e : u.arena.garbage r
      · rfl
      · rw [(h2.flags hy).2.2.2.1 e] at hg; exact absurd hg (by simp)
    rw [(h2.flags hy).2.2.1]; exact h.rbP r hr hgu
  · refine ⟨fun d hd => Or.inr ⟨d, ?_, fun _ h => Or.inl h⟩, fun l hl' => ?_⟩
    · rcases hd with ⟨r, hr, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
      · refine Or.inl ⟨r, ⟨by rw [eRefs]; exact hr.1, ?_⟩, by rw [(hview r hr.1).2.2.2.1]; exact hred,
          (hview r hr.1).1.symm⟩
        cases hg : v.arena.garbage r
        · rfl
        · exfalso
          rcases (h2.flags hr.1).2.2.2.2 hg with hg' | ⟨_, hrd, _⟩
          · rw [hr.2] at hg'; simp at hg'
          · rw [hred] at hrd; simp at hrd
      · exact Or.inr ⟨a, b, (eB a b).mpr hab, rfl⟩
    · unfold RootTrue at *; rw [hT, hL]; exact hl'

end Solver
end LeanKissat
