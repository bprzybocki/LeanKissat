import LeanKissat.Proofs.ElimFwdTop

/-!
# The rounds of variable elimination (`eliminate_variables`)

A round starts in dense mode with only binary watches: optional forward subsumption, connecting the
irredundant large clauses (with the propagation position rewound), the elimination loop, and the
dense garbage collection.
-/

namespace LeanKissat
namespace Solver

section Round
variable {Φ : (Nat → Bool) → Prop}

theorem SearchInv.lowerProp {s : Solver} (hs : SearchInv Φ s) (hl0 : s.level = 0) {q : Nat}
    (hq : q ≤ s.propagate) : SearchInv Φ { s with propagate := q } :=
  ⟨hs.inv.lowerProp hl0 (Nat.le_trans hq hs.inv.levelOK.propLe), fun c hc => invSAt_mono (hs.invS c hc) hq,
    hs.clean, hs.clauseEmpty, hs.incons, hs.watching, hs.imp, hs.marks, hs.ll,
    ActInv.of_key (s := s) (actKey_eq rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) rfl rfl) hs.act,
    XInv.congr (s := s) rfl rfl rfl hs.x, hs.levelsEmpty, hs.shrinkEmpty, hs.anaEmpty⟩

/-- Rewinding the propagation position to the base of the invariant once all irredundant large
  clauses are connected. -/
theorem DI.rewind {S : Solver → Prop} {P : Nat} {t : Solver} (h : DI Φ S P false t) (hc : ConnL t t.refsL) :
    DI Φ S P true { t with propagate := P } := by
  have hshd : SearchInv Φ (dsh { t with propagate := P }) :=
    SearchInv.lowerProp (s := dsh t) h.shd h.level h.p0
  have D1 := h.setProp (q := P) (P' := P) hshd (Nat.le_refl _) (fun _ => rfl) h.good
  exact D1.toConn rfl hc

theorem connectIrrLoop_fkey (last : Ref) : ∀ (cs : List Ref) (t : Solver), FKey (connectIrrLoop last cs t) = FKey t := by
  intro cs
  induction cs with
  | nil => intro t; rfl
  | cons c cs ih =>
    intro t
    unfold connectIrrLoop
    split
    · rfl
    split
    · exact ih t
    split
    · exact ih t
    split
    · exact (ih _).trans (mcg_fkey t c)
    · rw [ih, connectClause_eq]; rfl

theorem connectIrr_fkey (t : Solver) : FKey t.connectIrredundantLargeClauses = FKey t :=
  connectIrrLoop_fkey _ _ t

theorem OptsOK.subsumeocclim {s : Solver} (h : OptsOK s) : s.options.subsumeocclim < MAX_SIZE_T := by
  obtain ⟨o, ho⟩ := h
  rw [ho]
  show clampOpt o.subsumeocclim 0 2147483647 < MAX_SIZE_T
  unfold clampOpt MAX_SIZE_T
  split
  · omega
  · split <;> omega

/-- The block of a round before the elimination loop. -/
def rndPre (forward : Bool) (s : Solver) : Solver ⊕ (Bool × Solver) :=
  if forward then
    let propagate := s.propagate
    let (complete, s) := s.forwardSubsumeDuringElimination
    if s.inconsistent then .inl s else
    let s := s.flushLargeConnected
    let s := s.connectIrredundantLargeClauses
    let s := { s with propagate := propagate }
    let s := s.flushUnitsWhileConnected
    if s.inconsistent then .inl s else .inr (complete, s)
  else .inr (true, s.connectIrredundantLargeClauses)

/-- The outcome of the block before the elimination loop. -/
def RPOut (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (t : Solver) : Solver ⊕ (Bool × Solver) → Prop
  | .inl s => s.inconsistent = true ∧ ¬ ∃ β, Φ β
  | .inr (_, s) => DI Φ S s.propagate true s ∧ FKey s = FKey t ∧ s.propagate = s.trailL.length

theorem rndPre_spec {S : Solver → Prop} {t : Solver} (D : DI Φ S t.propagate false t) (hB : AllBinW t)
    (hm0 : ∀ j, t.marks.get! j = 0) (hocc : t.options.subsumeocclim < MAX_SIZE_T)
    (hpt : t.propagate = t.trailL.length) (forward : Bool) :
    RPOut Φ S t (rndPre forward t) := by
  unfold rndPre
  split
  · dsimp only
    have FW := forwardSubsume_spec D hB hm0 hocc
    generalize t.forwardSubsumeDuringElimination = R at FW ⊢
    obtain ⟨complete, s1⟩ := R
    dsimp only at FW ⊢
    split
    · rename_i hc; exact ⟨hc, FW.unsat hc⟩
    · rename_i hc
      have hc' : s1.inconsistent = false := by simpa using hc
      have D1 := FW.di hc'
      obtain ⟨D2, e2, -⟩ := D1.flushLarge
      have he : [] ++ (s1.flushLargeConnected.arena.clauseRefsFrom 0).toList = s1.flushLargeConnected.refsL := by
        rw [Arena.clauseRefsFrom_eq0 D2.lay]; simp; rfl
      obtain ⟨D3, hC3, -, -, -⟩ := connectIrrLoop_spec s1.flushLargeConnected.lastIrredundant _ [] _ he D2 rfl
        (fun r hr => by simp at hr)
      have D4 := D3.rewind hC3
      have hk4 : FKey ({ s1.flushLargeConnected.connectIrredundantLargeClauses with propagate := t.propagate } : Solver) =
          FKey t := by
        show FKey s1.flushLargeConnected.connectIrredundantLargeClauses = _
        rw [connectIrr_fkey, e2]; exact FW.key hc'
      obtain ⟨FL, FU⟩ := flushUnits_spec D4
      split
      · rename_i hc5; exact ⟨hc5, FU hc5⟩
      · rename_i hc5
        have hc5' := Bool.eq_false_iff.mpr hc5
        obtain ⟨⟨P', DF, -⟩, hpr, -⟩ := FL hc5'
        refine ⟨?_, (flush_fkey _).trans hk4, hpr⟩
        have e := DF.pconn rfl
        subst e; exact DF
  · obtain ⟨D1, hp, ha, -⟩ := connectIrredundant_spec D rfl
    refine ⟨by rw [hp]; exact D1, connectIrr_fkey t, by rw [hp, hpt]; unfold trailL; rw [ha]⟩

/-- The block of a round after the block `rndPre`. -/
def rndPost (limit : UInt64) (forward : Bool) (rounds round : UInt32) (r : Solver ⊕ (Bool × Solver)) : Solver :=
  match r with
  | .inl s => s
  | .inr (complete, s) =>
    let s := s.scheduleVariables
    let (complete, eliminated, s) := elimLoop limit complete 0 s (elimFuel s)
    let complete := if eliminated != 0 then false else complete
    let s := if !s.inconsistent then s.flushLargeConnected.denseCollect else s
    if s.inconsistent then s else
    let s := { s with schedule := s.schedule.release }
    if complete then s
    else if _h : round + 1 == rounds then s
    else if s.stats.eliminate_resolutions > limit then s
    else if s.terminationFlagged then s
    else elimRounds limit forward rounds (round + 1) s

theorem elimRounds_succ (limit : UInt64) (forward : Bool) (rounds round : UInt32) (s : Solver) :
    elimRounds limit forward rounds round s = rndPost limit forward rounds round (rndPre forward s) := by
  rw [elimRounds]; rfl

/-- The measure of the rounds decreases. -/
theorem rounds_dec {rounds round : UInt32} (h : ¬ (round + 1 == rounds) = true) :
    (rounds - (round + 1 + 1)).toNat < (rounds - (round + 1)).toNat := by
  have h' : (round + 1).toNat ≠ rounds.toNat := fun e => h (by simp [UInt32.toNat_inj.mp e])
  simp only [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_one] at h' ⊢
  have := UInt32.toNat_lt rounds; have := UInt32.toNat_lt round
  omega

/-! ### The elimination loop ends propagated -/

theorem elimLoop_prop {S0 s0 : Solver} (hocc : s0.options.eliminateocclim < 2 ^ 31) (limit : UInt64) :
    ∀ fuel complete eliminated t, ELInv Φ S0 s0 t → (t.inconsistent = false → t.propagate = t.trailL.length) →
      (elimLoop limit complete eliminated t fuel).2.2.inconsistent = false →
      (elimLoop limit complete eliminated t fuel).2.2.propagate = (elimLoop limit complete eliminated t fuel).2.2.trailL.length := by
  intro fuel
  induction fuel with
  | zero => intro complete eliminated t _ hp hc; exact hp hc
  | succ fuel ih =>
    intro complete eliminated t h hp
    unfold elimLoop
    split
    · exact hp
    split
    · exact hp
    rename_i h1 _
    have hc : t.inconsistent = false := by simp at h1; cases e : t.inconsistent <;> simp_all
    dsimp only
    generalize t.schedule.popMax = ph
    obtain ⟨idx, hpq⟩ := ph
    dsimp only
    have h2 := h.schedule hpq
    have hp2 : ({ t with schedule := hpq } : Solver).inconsistent = false →
        ({ t with schedule := hpq } : Solver).propagate = ({ t with schedule := hpq } : Solver).trailL.length := hp
    split
    · exact ih _ _ _ h2 hp2
    split
    · exact hp2
    rename_i hce _
    have hce' : ({ t with schedule := hpq } : Solver).canEliminateVariable idx = true := by simpa using hce
    have D2 := h2.di hc
    have hact := canEliminate_act hce'
    have hidx : idx.toNat < ({ t with schedule := hpq } : Solver).vars.toNat := D2.shd.act.core.bound _ hact
    have E := eliminateVariable_spec (S0 := S0) D2 (h2.cov hc) (h2.clean hc)
      (by rw [h2.opts hc]; exact hocc) hidx hact
    generalize ({ t with schedule := hpq } : Solver).eliminateVariable idx = re at E
    obtain ⟨r, t2⟩ := re
    dsimp only at E ⊢
    have I2 : ELInv Φ S0 s0 t2 := by
      refine ⟨E.unsat, E.di, E.cov, E.clean, fun e => (E.vars e).trans (h2.vars hc),
        fun e => (E.opts e).trans (h2.opts hc), fun e o => E.oor e (h2.oor hc o)⟩
    split
    · rename_i hc2; intro e; rw [hc2] at e; simp at e
    · rename_i hc2
      have hc2' : t2.inconsistent = false := by simpa using hc2
      apply ih _ _ _ (I2.flush hc2')
      intro e
      obtain ⟨FL, -⟩ := flushUnits_spec (E.di hc2')
      exact (FL e).2.1

/-! ### The rounds -/

/-- The invariant between rounds: refuted, or dense mode with only binary watches. -/
structure RInv (Φ : (Nat → Bool) → Prop) (S0 s0 t : Solver) : Prop where
  unsat : t.inconsistent = true → ¬ ∃ β, Φ β
  di : t.inconsistent = false → DI Φ (fun _ => True) t.propagate false t
  bin : t.inconsistent = false → AllBinW t
  cov : t.inconsistent = false → t.outOfResources = false → CovRel S0 (bv t)
  clean : t.inconsistent = false → ∀ j, t.marks.get! j = 0
  vars : t.inconsistent = false → t.vars = s0.vars
  opts : t.inconsistent = false → t.options = s0.options
  oor : t.inconsistent = false → s0.outOfResources = true → t.outOfResources = true
  prop : t.inconsistent = false → t.propagate = t.trailL.length

theorem RInv.incons {S0 s0 t : Solver} (h : ¬ ∃ β, Φ β) (ht : t.inconsistent = true) : RInv Φ S0 s0 t :=
  ⟨fun _ => h, fun e => by rw [ht] at e; simp at e, fun e => by rw [ht] at e; simp at e,
    fun e => by rw [ht] at e; simp at e, fun e => by rw [ht] at e; simp at e, fun e => by rw [ht] at e; simp at e,
    fun e => by rw [ht] at e; simp at e, fun e => by rw [ht] at e; simp at e, fun e => by rw [ht] at e; simp at e⟩

/-- The coverage carried by the invariant of dense mode with the target `S0` once not out of
  resources at `t`. -/
def OCov (S0 t : Solver) (w : Solver) : Prop := t.outOfResources = false → CovRel S0 w

theorem ocov_out {S0 t u : Solver} (h : CovP (OCov S0 t) (bv u)) (hmono : u.outOfResources = false → t.outOfResources = false) :
    u.outOfResources = false → CovRel S0 (bv u) := by
  intro hu
  obtain ⟨w, hw, htr⟩ := h
  exact (hw (hmono hu)).trans htr.covRel

theorem RInv.notPorted {S0 s0 t : Solver} (h : RInv Φ S0 s0 t) : RInv Φ S0 s0 { t with notPorted := true } :=
  ⟨h.unsat, fun e => (h.di e).notPorted true, h.bin, fun e o => (h.cov e o).trans (CovRel.of_tau (fun _ hτ =>
    ⟨hτ.neg, fun d hd => hτ.irr d hd, fun y hy => hτ.roots y hy⟩) rfl rfl rfl), h.clean, h.vars, h.opts, h.oor, h.prop⟩

theorem fkey_parts {s t : Solver} (h : FKey t = FKey s) : t.options = s.options ∧ t.marks = s.marks ∧
    t.outOfResources = s.outOfResources ∧ t.vars = s.vars := by
  simp only [FKey, Prod.mk.injEq] at h
  exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- After the elimination loop: dense garbage collection and the release of the schedule. -/
theorem rnd_after {S0 s0 s2 u : Solver} (hE : ELInv Φ S0 s2 u) (hcu : u.inconsistent = false)
    (hv : s2.vars = s0.vars) (ho : s2.options = s0.options)
    (hoor : s0.outOfResources = true → s2.outOfResources = true) (hpu : u.propagate = u.trailL.length) :
    RInv Φ S0 s0 { u.flushLargeConnected.denseCollect with schedule := u.flushLargeConnected.denseCollect.schedule.release } ∧
    u.flushLargeConnected.denseCollect.inconsistent = false := by
  have Du := (hE.di hcu).recov (S' := OCov S0 u) ⟨bv u, hE.cov hcu, TRel.refl _⟩
  obtain ⟨Df, ef, hbinf⟩ := Du.flushLarge
  obtain ⟨Dd, -, A, fr, li, ed⟩ := Df.denseCollect hbinf
  have Ds := Dd.schedule u.flushLargeConnected.denseCollect.schedule.release
  generalize hd : u.flushLargeConnected.denseCollect = d at Dd Ds ed ⊢
  have hdu : d.propagate = u.propagate ∧ d.inconsistent = u.inconsistent ∧ d.watches = u.flushLargeConnected.watches ∧
      d.marks = u.marks ∧ d.vars = u.vars ∧ d.options = u.options ∧ d.outOfResources = u.outOfResources ∧
      d.asg = u.asg := by
    rw [ed, ef]; exact ⟨rfl, rfl, by rw [← ef], rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hdu
  refine ⟨⟨fun e => by simp only at e; rw [h2, hcu] at e; simp at e, fun _ => ?_, fun _ l w hw => hbinf l w (by
      unfold watchesOf at hw ⊢; rw [← h3]; exact hw), fun _ => ?_, fun _ => by simp only; rw [h4]; exact hE.clean hcu,
    fun _ => by simp only; rw [h5, hE.vars hcu, hv], fun _ => by simp only; rw [h6, hE.opts hcu, ho],
    fun _ e => by simp only; rw [h7]; exact hE.oor hcu (hoor e),
    fun _ => by show d.propagate = d.trailL.length; rw [h1, hpu]; unfold trailL; rw [h8]⟩, by rw [h2, hcu]⟩
  · have := Ds.recov (S' := fun _ => True) (CovP.of trivial)
    rw [show ({ d with schedule := d.schedule.release } : Solver).propagate = u.propagate from h1]; exact this
  · exact ocov_out Ds.cov (fun e => by simp only at e; rw [h7] at e; exact e)

theorem elimRounds_spec {S0 s0 : Solver} (hocc : s0.options.eliminateocclim < 2 ^ 31)
    (hsub : s0.options.subsumeocclim < MAX_SIZE_T) (limit : UInt64) (forward : Bool) (rounds : UInt32) :
    ∀ (round : UInt32) (t : Solver), t.inconsistent = false → RInv Φ S0 s0 t →
      RInv Φ S0 s0 (elimRounds limit forward rounds round t) := by
  suffices H : ∀ n (round : UInt32), (rounds - (round + 1)).toNat = n → ∀ t : Solver, t.inconsistent = false →
      RInv Φ S0 s0 t → RInv Φ S0 s0 (elimRounds limit forward rounds round t) from
    fun round t hc hI => H _ round rfl t hc hI
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro round hn t hc hI
    rw [elimRounds_succ]
    have DS := (hI.di hc).recov (S' := OCov S0 t) ⟨bv t, hI.cov hc, TRel.refl _⟩
    have RP := rndPre_spec DS (hI.bin hc) (hI.clean hc) (by rw [hI.opts hc]; exact hsub) (hI.prop hc) forward
    generalize rndPre forward t = r at RP ⊢
    cases r with
    | inl s1 => exact RInv.incons RP.2 RP.1
    | inr q =>
      obtain ⟨c, s1⟩ := q
      obtain ⟨D1, k1, hp1⟩ := RP
      obtain ⟨ko1, km1, kr1, kv1⟩ := fkey_parts k1
      unfold rndPost
      dsimp only
      obtain ⟨hp, hS⟩ := scheduleVariables_sched s1
      have D2 := D1.schedule hp
      rw [← hS] at D2
      generalize hs2 : s1.scheduleVariables = s2 at D2 hS ⊢
      have e2 : s2.options = s1.options ∧ s2.marks = s1.marks ∧ s2.outOfResources = s1.outOfResources ∧
          s2.vars = s1.vars ∧ s2.propagate = s1.propagate := by rw [hS]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨o2, m2, r2, v2, p2⟩ := e2
      rw [← p2] at D2
      have EL : ELInv Φ S0 s2 s2 := ⟨fun e => by rw [D2.incons] at e; simp at e,
        fun _ => D2.recov (S' := fun _ => True) (CovP.of trivial),
        fun _ => ocov_out D2.cov (fun e => by rw [r2, kr1] at e; exact e),
        fun _ => by rw [m2, km1]; exact hI.clean hc, fun _ => rfl, fun _ => rfl, fun _ h => h⟩
      have hocc2 : s2.options.eliminateocclim < 2 ^ 31 := by rw [o2, ko1, hI.opts hc]; exact hocc
      have EL2 := elimLoop_spec hocc2 limit (elimFuel s2) c 0 s2 EL
      have hps2 : s2.propagate = s2.trailL.length := by
        rw [p2, hp1, hS]; rfl
      have EP := elimLoop_prop hocc2 limit (elimFuel s2) c 0 s2 EL (fun _ => hps2)
      generalize elimLoop limit c 0 s2 (elimFuel s2) = R at EL2 EP ⊢
      obtain ⟨c2, e2, u⟩ := R
      dsimp only at EL2 ⊢
      have hv : s2.vars = s0.vars := by rw [v2, kv1, hI.vars hc]
      have ho : s2.options = s0.options := by rw [o2, ko1, hI.opts hc]
      have hoor : s0.outOfResources = true → s2.outOfResources = true := fun e => by
        rw [r2, kr1]; exact hI.oor hc e
      cases hcu : u.inconsistent
      · simp only [Bool.not_false, ite_true]
        obtain ⟨RI, hd⟩ := rnd_after EL2 hcu hv ho hoor (EP hcu)
        rw [ite_eq_right (show ¬ (u.flushLargeConnected.denseCollect.inconsistent = true) by rw [hd]; simp)]
        repeat' split
        all_goals first | exact RI | exact ih _ (hn ▸ rounds_dec ‹_›) _ rfl _ (by simp only; exact hd) RI
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false, hcu, ite_true]
        exact RInv.incons (EL2.unsat hcu) hcu

/-! ### `eliminate_variables` -/

theorem DI.limits {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) (L : Limits) :
    DI Φ S P conn { t with limits := L } := by
  have hf : SFr ({ dsh t with limits := L } : Solver) (dsh t) := by sf_rfl
  refine ⟨hf.searchInv h.shd, h.lay, h.level, h.incons, h.dense, h.p0, h.pconn, h.occ, h.hiw, h.live, h.db, h.act,
    h.ract, h.conn, h.good, h.red, h.cov.trans (TRel.of_tau (fun _ hτ => ⟨hτ.neg, fun d hd => hτ.irr d hd,
      fun y hy => hτ.roots y hy⟩) rfl rfl rfl), h.li, h.fr, h.taut, h.btaut⟩

theorem DI.bounds {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) (B : Bounds) :
    DI Φ S P conn { t with bounds := B } := by
  have hf : SFr ({ dsh t with bounds := B } : Solver) (dsh t) := by sf_rfl
  refine ⟨hf.searchInv h.shd, h.lay, h.level, h.incons, h.dense, h.p0, h.pconn, h.occ, h.hiw, h.live, h.db, h.act,
    h.ract, h.conn, h.good, h.red, h.cov.trans (TRel.of_tau (fun _ hτ => ⟨hτ.neg, fun d hd => hτ.irr d hd,
      fun y hy => hτ.roots y hy⟩) rfl rfl rfl), h.li, h.fr, h.taut, h.btaut⟩

/-- A state differing from `t` in fields outside the invariant of dense mode (keeping the dense
  invariant, the watches, the coverage and the frame). -/
theorem RInv.of_di {S0 s0 t t' : Solver} (h : RInv Φ S0 s0 t) (hc : t.inconsistent = false)
    (hi : t'.inconsistent = t.inconsistent) (hD : DI Φ (fun _ => True) t.propagate false t → DI Φ (fun _ => True) t'.propagate false t')
    (hw : t'.watches = t.watches) (hb : bv t' = bv t ∨ TRel (bv t) (bv t')) (hk : FKey t' = FKey t)
    (hp : t.propagate = t.trailL.length → t'.propagate = t'.trailL.length) :
    RInv Φ S0 s0 t' := by
  obtain ⟨ko, km, kr, kv⟩ := fkey_parts hk
  refine ⟨fun e => by rw [hi, hc] at e; simp at e, fun _ => hD (h.di hc), fun _ l w hw' => h.bin hc l w (by
      unfold watchesOf at hw' ⊢; rw [← hw]; exact hw'), fun _ o => ?_, fun _ => by rw [km]; exact h.clean hc,
    fun _ => by rw [kv]; exact h.vars hc, fun _ => by rw [ko]; exact h.opts hc, fun _ e => by rw [kr]; exact h.oor hc e,
    fun _ => hp (h.prop hc)⟩
  have hct := h.cov hc (by rw [← kr]; exact o)
  rcases hb with e | e
  · rw [e]; exact hct
  · exact hct.trans e.covRel

theorem setVarFlag_elim_fo (t : Solver) (idx : UInt32) (on : Bool) :
    FO (t.setVarFlag idx VarFlags.eliminate on) t := by
  refine ⟨_, rfl, ?_, ?_⟩
  · cases on
    · exact actF_set_and _ _ _ (by decide)
    · exact actF_set_or _ _ _ (by decide)
  · cases on
    · exact fxS_set_and _ _ _ (by decide)
    · exact fxS_set_or _ _ _ (by decide)

theorem RInv.fo {S0 s0 t t' : Solver} (h : RInv Φ S0 s0 t) (hc : t.inconsistent = false) (hf : FO t' t) :
    RInv Φ S0 s0 t' := by
  obtain ⟨F, rfl, e1, e2⟩ := hf
  exact h.of_di hc rfl (fun D => D.flagsStats F t.stats e1 e2) rfl
    (Or.inr (TRel.of_tau (fun _ hτ => ⟨hτ.neg, fun d hd => hτ.irr d hd, fun y hy => hτ.roots y hy⟩) rfl rfl rfl)) rfl
    (fun h => h)

theorem setNextEliminationBound_frame (t : Solver) (complete : Bool) :
    ∃ L B, FO (t.setNextEliminationBound complete) { t with limits := L, bounds := B } := by
  unfold setNextEliminationBound
  dsimp only
  split
  · exact ⟨t.limits, t.bounds, FO.refl _⟩
  split
  · exact ⟨_, _, FO.refl _⟩
  · unfold tryToEliminateAllVariablesAgain
    dsimp only
    generalize hB : ({ t.bounds with eliminateAdditionalClauses := _ } : Bounds) = B
    have := foldl_fo (fun s i => s.setVarFlag (UInt32.ofNat i) VarFlags.eliminate true)
      (fun t i => setVarFlag_elim_fo t _ true) (List.range t.vars.toNat) ({ t with bounds := B } : Solver)
    generalize List.foldl (fun s i => s.setVarFlag (UInt32.ofNat i) VarFlags.eliminate true)
      ({ t with bounds := B } : Solver) (List.range t.vars.toNat) = u at this ⊢
    obtain ⟨F, rfl, h1, h2⟩ := this
    exact ⟨{ t.limits with eliminateVariablesEliminate := 0 }, B, F, rfl, h1, h2⟩

theorem RInv.trivFrame {S0 s0 t : Solver} (h : RInv Φ S0 s0 t) (hc : t.inconsistent = false) :
    (∀ b, RInv Φ S0 s0 { t with overflowed := b }) ∧ (∀ hp, RInv Φ S0 s0 { t with schedule := hp }) ∧
    (∀ L B, RInv Φ S0 s0 { t with limits := L, bounds := B }) := by
  have tr : ∀ t' : Solver, t'.asg = t.asg → t'.arena = t.arena → t'.watches = t.watches →
      t'.importLit = t.importLit → t'.importBits = t.importBits → t'.extend = t.extend → TRel (bv t) (bv t') :=
    fun t' ha hr hw hi hb he => TRel.of_tau (fun τ hτ => ⟨hτ.neg, fun d hd => by
      have : (bv t').InIrrDB d := by
        unfold InIrrDB LiveRef refsL clauseL BinWatched entries watchesOf at hd ⊢
        show _; rw [show (bv t').arena = t.arena from hr, show (bv t').watches = (bv t).watches by
          show t'.watches.map binOnly = t.watches.map binOnly; rw [hw]]; exact hd
      exact hτ.irr d this, fun y hy => hτ.roots y (by
        unfold RootTrue IsTrue lvl at hy ⊢; show _ ∧ _; rw [show (bv t').asg = t.asg from ha]; exact hy)⟩)
      (by show t'.importLit = _; exact hi) (by show t'.importBits = _; exact hb) (by show t'.extend = _; exact he)
  refine ⟨fun b => h.of_di hc rfl (fun D => D.overflowed b) rfl (Or.inr (tr _ rfl rfl rfl rfl rfl rfl)) rfl (fun h => h),
    fun hp => h.of_di hc rfl (fun D => D.schedule hp) rfl (Or.inr (tr _ rfl rfl rfl rfl rfl rfl)) rfl (fun h => h),
    fun L B => h.of_di hc rfl (fun D => (D.limits L).bounds B) rfl (Or.inr (tr _ rfl rfl rfl rfl rfl rfl)) rfl
      (fun h => h)⟩

theorem eliminateVariables_spec {S0 s0 : Solver} (hocc : s0.options.eliminateocclim < 2 ^ 31)
    (hsub : s0.options.subsumeocclim < MAX_SIZE_T) (t : Solver) (hc : t.inconsistent = false)
    (hI : RInv Φ S0 s0 t) : RInv Φ S0 s0 t.eliminateVariables := by
  unfold eliminateVariables
  generalize t.effortLimit t.stats.eliminate_resolutions t.options.eliminateeffort = limit
  dsimp only
  have hI2 := elimRounds_spec hocc hsub limit (t.options.forward != 0) (UInt32.ofNat t.options.eliminaterounds) 0 t hc hI
  generalize elimRounds limit (t.options.forward != 0) (UInt32.ofNat t.options.eliminaterounds) 0 t = s2 at hI2 ⊢
  by_cases hc2t : s2.inconsistent = true
  · split
    · exact RInv.incons (hI2.unsat hc2t) (by simp only; exact hc2t)
    · rename_i h; exact absurd hc2t h
  · have hc2 : s2.inconsistent = false := by simpa using hc2t
    have hI3 := (hI2.trivFrame hc2).2.1 s2.schedule.release
    have hc3 : ({ s2 with schedule := s2.schedule.release } : Solver).inconsistent = false := hc2
    have tail : ∀ complete, RInv Φ S0 s0 (({ s2 with schedule := s2.schedule.release } : Solver).setNextEliminationBound
        complete) := by
      intro complete
      obtain ⟨L, B, hf⟩ := setNextEliminationBound_frame ({ s2 with schedule := s2.schedule.release } : Solver) complete
      exact ((hI3.trivFrame hc3).2.2 L B).fo hc3 hf
    split
    · rename_i h; exact absurd h hc2t
    · split
      · exact tail _
      · rename_i hcomp
        have hfalse : (s2.schedule.sizeHeap == 0) = false := by simpa using hcomp
        obtain ⟨L, B, hf⟩ := setNextEliminationBound_frame ({ s2 with schedule := s2.schedule.release } : Solver) false
        have hc4' : (({ s2 with schedule := s2.schedule.release } : Solver).setNextEliminationBound false).inconsistent =
            false := by obtain ⟨F, e, -⟩ := hf; rw [e]; exact hc3
        rw [hfalse]
        exact (tail false).fo hc4' (foldl_fo (fun s i => s.setVarFlag (UInt32.ofNat i) VarFlags.eliminate false)
          (fun t i => setVarFlag_elim_fo t _ false) _ _)

end Round

end Solver
end LeanKissat
