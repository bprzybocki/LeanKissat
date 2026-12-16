import LeanKissat.Proofs.SweepInv
import LeanKissat.Proofs.ElimHooks
import LeanKissat.Proofs.FactorStart
import LeanKissat.Proofs.FastelFlush
import LeanKissat.Proofs.FastelUnits
import LeanKissat.Proofs.FastelStep

/-!
# The start of sweeping, the dense propagation after a round, and frames

`sweepBegin_b`: after `INC (sweep)`, `init_sweeper` (`kissat_enter_dense_mode`,
`kissat_connect_irredundant_large_clauses`) and `schedule_sweeping`, the solver is in dense mode
with the irredundant large clauses connected, each once in the watch list of each of its literals.

`sdk_of`: the certificate of `kissat_dense_propagate` during sweeping holds for every dense state
(non-strict). `sweepDense_b`: the dense propagation after a round keeps the invariant.
-/

namespace LeanKissat
namespace Solver

variable {Φ : (Nat → Bool) → Prop}

/-- The active variables are variables of a dense state. -/
theorem DI.activeLt {S : Solver → Prop} {P : Nat} {conn sb : Bool} {t : Solver} (D : DI Φ S P conn t sb) :
    ∀ i, t.isActive i = true → i.toNat < t.vars.toNat :=
  fun i hi => D.shd.act.core.bound i.toNat hi

/-! ### Frames of the schedule -/

/-- `u` is `t` with other flags (with the same `active`, `fixed` and `eliminated` bits), other
  statistics, another schedule of sweeping and another `sweep_incomplete`. -/
def SchF (u t : Solver) : Prop :=
  ∃ f st A b, u = { t with flags := f, stats := st, sweepSchedule := A, sweepIncomplete := b } ∧
    actF f = actF t.flags ∧ fxS f = fxS t.flags

theorem SchF.refl (t : Solver) : SchF t t := ⟨t.flags, t.stats, t.sweepSchedule, t.sweepIncomplete, rfl, rfl, rfl⟩

theorem SchF.trans {a b c : Solver} (h1 : SchF a b) (h2 : SchF b c) : SchF a c := by
  obtain ⟨f, st, A, x, rfl, e1, e2⟩ := h1
  obtain ⟨f', st', A', x', rfl, e1', e2'⟩ := h2
  exact ⟨f, st, A, x, rfl, e1.trans e1', e2.trans e2'⟩

theorem schF_stats (t : Solver) (st : Counters) : SchF { t with stats := st } t :=
  ⟨t.flags, st, t.sweepSchedule, t.sweepIncomplete, rfl, rfl, rfl⟩

theorem schF_sched (t : Solver) (A : Array UInt32) : SchF { t with sweepSchedule := A } t :=
  ⟨t.flags, t.stats, A, t.sweepIncomplete, rfl, rfl, rfl⟩

theorem schF_incomplete (t : Solver) (b : Bool) : SchF { t with sweepIncomplete := b } t :=
  ⟨t.flags, t.stats, t.sweepSchedule, b, rfl, rfl, rfl⟩

theorem schF_ite {c : Prop} [Decidable c] {a b t : Solver} (ha : SchF a t) (hb : SchF b t) :
    SchF (if c then a else b) t := by
  split
  · exact ha
  · exact hb

theorem setVarFlag_sweep_schF (t : Solver) (idx : UInt32) (b : Bool) :
    SchF (t.setVarFlag idx VarFlags.sweep b) t := by
  refine ⟨_, t.stats, t.sweepSchedule, t.sweepIncomplete, rfl, ?_, ?_⟩
  · cases b
    · exact actF_set_and _ _ _ (by decide)
    · exact actF_set_or _ _ _ (by decide)
  · cases b
    · exact fxS_set_and _ _ _ (by decide)
    · exact fxS_set_or _ _ _ (by decide)

theorem rescheduleLoop_schF (rem : Array UInt32) (i : Nat) (s : Solver) (sw : Sweeper) :
    SchF (rescheduleLoop rem i s sw).1 s := by
  fun_induction rescheduleLoop rem i s sw
  · rename_i ih; exact ih
  · rename_i ih; exact ih
  · rename_i ih; exact ih.trans (setVarFlag_sweep_schF _ _ _)
  · rename_i ih; exact ih
  · exact SchF.refl _

theorem scheduleFreshLoop_schF (incomplete : Bool) (sw : Sweeper) (idx : Nat) (s : Solver)
    (fresh : Array SweepCandidate) : SchF (scheduleFreshLoop incomplete sw idx s fresh).1 s := by
  fun_induction scheduleFreshLoop incomplete sw idx s fresh
  · rename_i ih; exact ih
  · rename_i ih; exact ih
  · rename_i ih; exact ih
  · rename_i ih; exact ih.trans (setVarFlag_sweep_schF _ _ _)
  · rename_i ih; exact ih
  · exact SchF.refl _

theorem scheduleAll_schF (s : Solver) (sw : Sweeper) : SchF (scheduleAll s sw).1 s := by
  unfold scheduleAll scheduleAllOtherNotScheduledYet reschedulePreviouslyRemaining
  exact (scheduleFreshLoop_schF _ _ _ _ _).trans ((schF_sched _ _).trans (rescheduleLoop_schF _ _ _ _))

theorem allScheduled_schF (sw : Sweeper) (f : Solver → UInt32 → Solver) (hf : ∀ t i, SchF (f t i) t)
    (idx : UInt32) (a : Solver) (h : SchedChain sw idx) : SchF (allScheduled sw f idx a h) a := by
  fun_induction allScheduled sw f idx a h
  · exact SchF.refl _
  · rename_i ih; exact ih.trans (hf _ _)

theorem markIncomplete_schF (s : Solver) (sw : Sweeper) (h : SchedChain sw sw.first) :
    SchF (markIncomplete s sw h) s := by
  unfold markIncomplete
  exact (schF_incomplete _ _).trans
    (allScheduled_schF _ _ (fun _ _ => schF_ite (setVarFlag_sweep_schF _ _ _) (SchF.refl _)) _ _ _)

theorem scheduleSweeping_schF (s : Solver) (sw : Sweeper)
    (h : SchedChain (scheduleAll s sw).2 (scheduleAll s sw).2.first) : SchF (scheduleSweeping s sw h).1 s := by
  unfold scheduleSweeping
  dsimp only
  split
  · exact scheduleAll_schF _ _
  · exact (markIncomplete_schF _ _ _).trans
      ((schF_ite (schF_stats _ _) (SchF.refl _)).trans (scheduleAll_schF _ _))

theorem unscheduleSweeping_schF (s : Solver) (sw : Sweeper) (h : SchedChain sw sw.first) :
    SchF (unscheduleSweeping s sw h) s := by
  unfold unscheduleSweeping
  dsimp only
  split
  · exact schF_sched _ _
  · exact (schF_incomplete _ _).trans ((schF_stats _ _).trans (schF_sched _ _))

/-- The schedule of sweeping is not part of the invariant of dense mode. -/
theorem DI.schF {S : Solver → Prop} {P : Nat} {conn sb : Bool} {t u : Solver} (h : DI Φ S P conn t sb)
    (hf : SchF u t) : DI Φ S P conn u sb := by
  obtain ⟨f, st, A, b, rfl, e1, e2⟩ := hf
  have D := h.flagsStats f st e1 e2
  have hs : SFr ({ dsh { t with flags := f, stats := st } with sweepSchedule := A, sweepIncomplete := b } : Solver)
      (dsh { t with flags := f, stats := st }) := by sf_rfl
  exact ⟨hs.searchInv D.shd, D.lay, D.level, D.incons, D.dense, D.p0, D.pconn, D.occ, D.hiw, D.live, D.db, D.act,
    D.ract, D.conn, D.good, D.red, D.cov.trans (TRel.of_tau (fun _ hτ => ⟨hτ.neg, fun d hd => hτ.irr d hd,
      fun y hy => hτ.roots y hy⟩) rfl rfl rfl), D.li, D.fr, D.taut, D.btaut, D.rclr⟩

theorem SwB.schF {S : Solver → Prop} {N : Lit → Prop} {t u : Solver} (h : SwB Φ S N t) (hf : SchF u t) :
    SwB Φ S N u := by
  have D := h.di.schF hf
  obtain ⟨f, st, A, b, rfl, e1, -⟩ := hf
  refine ⟨D, h.plen, h.env.frame rfl rfl (fun _ _ => rfl) (fun _ _ _ _ => rfl), fun r hr x hx => ?_, h.marks,
    h.stale, h.uniq⟩
  show nvF f t.asg _ = false
  rw [nvF_congr t.asg e1]; exact h.nv r hr x hx

/-- `FLAGS (idx)->sweep = false` keeps the invariant between rounds. -/
theorem SwB.setSweep {S : Solver → Prop} {N : Lit → Prop} {t : Solver} (h : SwB Φ S N t) (idx : UInt32) (b : Bool) :
    SwB Φ S N (t.setVarFlag idx VarFlags.sweep b) :=
  h.schF (setVarFlag_sweep_schF t idx b)

/-! ### The start of sweeping -/

/-- Literals of distinct variables. -/
theorem swf_div2_ne {a b : Lit} (h1 : a ≠ b) (h2 : a ≠ NOT b) : a / 2 ≠ b / 2 := by
  intro e
  have e' : IDX a = IDX b := by
    apply UInt32.toNat_inj.mp
    rw [sw_IDX_toNat, sw_IDX_toNat, ← sw_div2_toNat, ← sw_div2_toNat, e]
  rcases (IDX_eq_iff a b).mp e' with h | h
  · exact h1 h
  · exact h2 h

/-- The invariant of `kissat_connect_irredundant_large_clauses` (watch.c) from the dense state `d`
  with only binary watches, after the clauses `done`: the large watches are of live clauses among
  `done`, at most once in each list, and only garbage bits and the flags other than `active`
  change. -/
structure CLW (d : Solver) (done : List Ref) (s : Solver) : Prop where
  occ : ∀ (l : Lit), ∀ w ∈ (s.watchesOf l).data.toList, watchIsBinary w = false →
    watchRef w ∈ done ∧ s.LiveRef (watchRef w)
  nodup : ∀ (l : Lit), ((s.watchesOf l).data.toList.filter (fun w => !watchIsBinary w)).Nodup
  gset : GSet d.arena s.arena
  act : actF s.flags = actF d.flags

theorem CLW.mono {d s : Solver} {done done' : List Ref} (h : CLW d done s) (hd : ∀ r ∈ done, r ∈ done') :
    CLW d done' s :=
  ⟨fun l w hw hb => ⟨hd _ (h.occ l w hw hb).1, (h.occ l w hw hb).2⟩, h.nodup, h.gset, h.act⟩

theorem connectIrrLoop_clw {S : Solver → Prop} {P : Nat} (d : Solver) (hld : d.arena.Layout) (last : Ref) :
    ∀ (cs done : List Ref) (t : Solver), done ++ cs = t.refsL → DI Φ S P false t → t.lastIrredundant = last →
      CLW d done t → CLW d (connectIrrLoop last cs t).refsL (connectIrrLoop last cs t) := by
  intro cs
  induction cs with
  | nil =>
    intro done t he D hl hC
    simp only [List.append_nil] at he
    rw [connectIrrLoop, ← he]; exact hC
  | cons c cs ih =>
    intro done t he D hl hC
    have hnd : (done ++ c :: cs).Nodup := by rw [he]; exact (Arena.layoutFrom_iff.mp D.lay.chain).nodup
    have hcd : c ∉ done := fun hc => (List.nodup_append.mp hnd).2.2 c hc c List.mem_cons_self rfl
    have hcm : c ∈ t.refsL := by rw [← he]; simp
    have step : ∀ t1 : Solver, DI Φ S P false t1 → t1.refsL = t.refsL → t1.lastIrredundant = last →
        CLW d (done ++ [c]) t1 → CLW d (connectIrrLoop last cs t1).refsL (connectIrrLoop last cs t1) :=
      fun t1 D1 hr1 hl1 hC1 => ih (done ++ [c]) t1 (by rw [hr1, ← he]; simp) D1 hl1 hC1
    have hsub : ∀ r ∈ done, r ∈ done ++ [c] := fun r hr => List.mem_append_left _ hr
    unfold connectIrrLoop
    split
    · exact hC.mono (fun r hr => by rw [← he]; exact List.mem_append_left _ hr)
    split
    · exact step t D rfl hl (hC.mono hsub)
    split
    · exact step t D rfl hl (hC.mono hsub)
    split
    · rename_i hred hg ht
      have hr : t.LiveRef c := ⟨hcm, by simpa using hg⟩
      have D1 := D.garbageSat hr.1 (hasTrueLit_spec D.core c _ 0 rfl ht)
      have hlay := D.lay
      obtain ⟨-, m2, m3, m4⟩ := markClauseAsGarbage_lf t c
      obtain ⟨G, -, -⟩ := setGarbage_gset hlay hcm
      have hli : (t.markClauseAsGarbage c).lastIrredundant = t.lastIrredundant := by
        rw [markClauseAsGarbage_shape]
      have hwo : ∀ l, (t.markClauseAsGarbage c).watchesOf l = t.watchesOf l := fun l => by
        unfold watchesOf; rw [m3]
      refine step _ D1 (mcg_refsL hlay hcm) (hli.trans hl) ⟨fun l w hw hb => ?_, fun l => ?_, ?_, ?_⟩
      · rw [hwo] at hw
        obtain ⟨h1, h2⟩ := hC.occ l w hw hb
        exact ⟨List.mem_append_left _ h1, (mcg_live_fwd hlay hcm h2 (fun e => hcd (e ▸ h1))).1⟩
      · rw [hwo]; exact hC.nodup l
      · rw [m2]; exact hC.gset.trans' G hld
      · rw [m4]; exact hC.act
    · rename_i hred hg ht
      have hr : t.LiveRef c := ⟨hcm, by simpa using hg⟩
      have hred' : t.arena.redundant c = false := by simpa using hred
      obtain ⟨D1, e1, -⟩ := D.connect hr hred'
      have hW := D.watchesSize
      have hval := (D.live c hr).2.2
      have hv : ∀ i < (t.arena.size c).toNat, (t.arena.lit c i).toNat < t.watches.size := fun i hi => by
        have := validLit_lt (hval _ (mem_clauseL_iff.mpr ⟨i, hi, rfl⟩)); omega
      have hinj : ∀ i < (t.arena.size c).toNat, ∀ j < (t.arena.size c).toNat,
          t.arena.lit c i = t.arena.lit c j → i = j := fun i hi j hj e =>
        inj_of_nodup_map (t.arena.lit c) _ (D.live c hr).2.1 i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) e
      have hc31 : watchRef (largeWatch c) = c := watchRef_largeWatch c (ref_lt_of_mem D.lay hr.1)
      obtain ⟨-, -, hL⟩ := connectClause_list t c hv hinj
      have ha : (t.connectClause c).arena = t.arena := by rw [e1]
      have hrefs : (t.connectClause c).refsL = t.refsL := by unfold refsL; rw [ha]
      have hli : (t.connectClause c).lastIrredundant = t.lastIrredundant := by rw [e1]
      have hlv : ∀ r, t.LiveRef r → (t.connectClause c).LiveRef r := fun r h => by
        unfold LiveRef refsL; rw [ha]; exact h
      refine step _ D1 hrefs (hli.trans hl) ⟨fun l w hw hb => ?_, fun l => ?_, ?_, ?_⟩
      · rw [hL l] at hw
        rcases List.mem_append.mp hw with hw | hw
        · obtain ⟨h1, h2⟩ := hC.occ l w hw hb
          exact ⟨List.mem_append_left _ h1, hlv _ h2⟩
        · split at hw
          · rw [List.mem_singleton] at hw
            subst hw
            rw [hc31]
            exact ⟨List.mem_append_right _ (List.mem_singleton_self c), hlv _ hr⟩
          · simp at hw
      · rw [hL l, List.filter_append, List.nodup_append]
        refine ⟨hC.nodup l, List.Nodup.sublist List.filter_sublist (by split <;> simp), ?_⟩
        intro a ha b hb e
        have hb' := (List.mem_filter.mp hb).1
        split at hb'
        · rw [List.mem_singleton] at hb'
          obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
          have h1 := (hC.occ l a ha1 (by simpa using ha2)).1
          rw [e, hb', hc31] at h1
          exact hcd h1
        · simp at hb'
      · rw [ha]; exact hC.gset
      · rw [e1]; exact hC.act

theorem connectIrredundant_clw {S : Solver → Prop} {P : Nat} {d : Solver} (D : DI Φ S P false d)
    (hB : AllBinW d) : CLW d d.connectIrredundantLargeClauses.refsL d.connectIrredundantLargeClauses := by
  unfold connectIrredundantLargeClauses
  have he : [] ++ (d.arena.clauseRefsFrom 0).toList = d.refsL := by
    rw [Arena.clauseRefsFrom_eq0 D.lay]; simp; rfl
  refine connectIrrLoop_clw d D.lay d.lastIrredundant _ [] d he D rfl
    ⟨fun l w hw hb => absurd (hB l w hw) (by rw [hb]; simp), fun l => ?_, GSet.refl' _, rfl⟩
  have e : (d.watchesOf l).data.toList.filter (fun w => !watchIsBinary w) = [] := by
    rw [List.filter_eq_nil_iff]; intro w hw; simp [hB l w hw]
  rw [e]; exact List.nodup_nil

/-- The state after `INC (sweep)` and `init_sweeper` (`kissat_enter_dense_mode` and
  `kissat_connect_irredundant_large_clauses`). -/
theorem sweepStart_b {s0 t : Solver} (h : PGood Φ s0 t) (hc : t.inconsistent = false) :
    SwB Φ (CovRel t) (fun _ => False) t.incSweep.sweepStart ∧ t.incSweep.sweepStart.vars = t.vars ∧
      t.incSweep.sweepStart.notPorted = t.notPorted ∧ t.incSweep.sweepStart.inconsistent = false := by
  obtain ⟨hS, -, hl, hp, hu⟩ := h.2 hc
  have hS1 : SFr t.incSweep t := by sf_rfl
  have hT1 := hS1.searchInv hS
  obtain ⟨D0, -, -⟩ := di_entry hT1 hl hp hu hc hT1.x
  obtain ⟨F0, -, -, -, F4, -⟩ := flushLargeWatches_spec hT1.inv hT1.marks
  have ht := trail_empty_root hS.inv hu hl
  have hcov1 : CovRel t t.incSweep := hS1.imono.cov hT1.inv.core
  have hB : AllBinW ({ t.incSweep.flushLargeWatches with watching := false } : Solver) :=
    flushLargeWatches_bin hT1
  generalize hd : ({ t.incSweep.flushLargeWatches with watching := false } : Solver) = d at D0 hB
  have hdE : d = { t.incSweep with
      watches := t.incSweep.flushLargeWatches.watches, flags := t.incSweep.flushLargeWatches.flags,
      stats := t.incSweep.flushLargeWatches.stats, watching := false } := by
    rw [← hd]; conv => lhs; rw [F0]
  have hdp : d.propagate = 0 := by
    rw [hdE]; show t.propagate = 0; rw [hp, ht] <;> rfl
  have hda : d.arena = t.arena := by rw [hdE] <;> rfl
  have hdact : actF d.flags = actF t.flags := by rw [hdE]; exact F4
  obtain ⟨D1, h1, h2, h3⟩ := connectIrredundant_spec D0 hdp.symm
  have C := connectIrredundant_clw D0 hB
  have hk := connectIrr_fkey d
  have hld := D0.lay
  have hst : t.incSweep.sweepStart = d.connectIrredundantLargeClauses := by unfold sweepStart; rw [hd]
  rw [hst]
  generalize d.connectIrredundantLargeClauses = u at D1 h1 h2 h3 C hk ⊢
  simp only [FKey, Prod.mk.injEq] at hk
  have hup : u.propagate = 0 := h1.trans hdp
  have hua : u.asg = t.asg := by rw [h2, hdE] <;> rfl
  have huv : u.vars = t.vars := by rw [h3, hdE] <;> rfl
  have hmk : u.marks = t.marks := by rw [hk.2.2.2.2.1, hdE] <;> rfl
  have hnp : u.notPorted = t.notPorted := by rw [hk.2.2.2.2.2.2.1, hdE] <;> rfl
  have htr : u.trailL = [] := by unfold trailL; rw [hua]; exact ht
  have hlive : ∀ c, EnvWatched u c → u.LiveRef c := fun c hc => by
    obtain ⟨l, -, w, hw, hb, rfl⟩ := hc
    exact (C.occ l w hw hb).2
  have Dn : DI Φ (CovRel t) u.propagate true u false := by
    rw [hup]
    exact { D1 with
      occ := fun l hl w hw hb => ⟨(D1.occ l hl w hw hb).1, (D1.occ l hl w hw hb).2.1, trivial⟩
      cov := by obtain ⟨w, hw, hw1⟩ := D1.cov; exact ⟨w, hcov1.trans hw, hw1⟩ }
  refine ⟨⟨Dn, by rw [hup, htr] <;> rfl, ⟨D1.shd.inv.ws.varsBound, fun l _ w hw hb => ?_, fun c hc i hi => ?_,
    fun c hc => ?_, fun c r hc hr i hi => ?_⟩, fun r hr x hx => ?_, fun j => by rw [hmk]; exact hS.marks.1 j,
    fun l hl w hw hb hg => Or.inl ((D1.occ l hl w hw hb).2.2 hg), fun l _ _ _ => ?_⟩, huv, hnp, D1.incons⟩
  · -- the binary watches
    obtain ⟨-, -, hv2, hne, -⟩ := D1.dbin (a := l) (b := watchLit w) ⟨w, hw, hb, rfl⟩
    exact ⟨validLit_lt hv2, swf_div2_ne (Ne.symm hne) (D1.btaut l (watchLit w) ⟨w, hw, hb, rfl⟩)⟩
  · -- the literals of the watched clauses
    exact validLit_lt ((D1.live c (hlive c hc)).2.2 _ (mem_clauseL_iff.mpr ⟨i, hi, rfl⟩))
  · -- their variables are distinct
    have hr := hlive c hc
    have hn : (u.clauseL c).Nodup := (D1.live c hr).2.1
    have hT := D1.taut c hr
    show (u.clauseL c).Pairwise _
    exact List.Pairwise.imp_of_mem (fun {a b} ha hb hab => swf_div2_ne hab (fun e => hT b hb (by rw [← e]; exact ha))) hn
  · -- the headers
    exact Ne.symm ((Arena.header_ne D1.lay (hlive r hr).1 (hlive c hc).1).2.2.1 i hi)
  · -- the variables of the live clauses are active or assigned
    have hrd : r ∈ d.refsL := by
      have := hr.1; unfold refsL at this ⊢; rw [C.gset.chain hld] at this; exact this
    have hgd : d.arena.garbage r = false := by
      cases hg : d.arena.garbage r
      · rfl
      · exact absurd ((C.gset.flags hrd).2.2 hg) (by rw [hr.2]; simp)
    have hcl : u.clauseL r = d.clauseL r := by
      rw [clauseL_eq_litsL, clauseL_eq_litsL]; exact (C.gset.size hld hrd).2.2
    have hrt : t.LiveRef r := by unfold LiveRef refsL; rw [← hda]; exact ⟨hrd, hgd⟩
    have hxt : x ∈ t.clauseL r := by
      rw [hcl] at hx; unfold clauseL at hx ⊢; rw [← hda]; exact hx
    have hval : (IDX x).toNat < t.vars.toNat := by rw [← huv]; exact (D1.live r hr).2.2 x hx
    rw [nvF_congr u.asg (C.act.trans hdact), hua]
    exact hS.act.db _ (Or.inl ⟨r, hrt, rfl⟩) x hxt hval
  · -- the live large watches are unique
    have e : (u.watchesOf l).data.toList.filter (fun w => !watchIsBinary w && !u.arena.garbage (watchRef w)) =
        ((u.watchesOf l).data.toList.filter (fun w => !watchIsBinary w)).filter
          (fun w => !watchIsBinary w && !u.arena.garbage (watchRef w)) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro w _
      cases watchIsBinary w <;> cases u.arena.garbage (watchRef w) <;> rfl
    rw [e]; exact List.Nodup.sublist List.filter_sublist (C.nodup l)

/-- The start of the main loop of `kissat_sweep`. -/
theorem sweepBegin_b {s0 t : Solver} (h : PGood Φ s0 t) (hc : t.inconsistent = false)
    (ch : SchedChain (sweepSched t).2 (sweepSched t).2.first) :
    SwB Φ (CovRel t) (fun _ => False) (sweepBegin t ch).1 ∧ (sweepBegin t ch).1.vars = t.vars ∧
      (sweepBegin t ch).1.notPorted = t.notPorted ∧ (sweepBegin t ch).1.inconsistent = false := by
  obtain ⟨B, hv, hnp, hc'⟩ := sweepStart_b h hc
  have hf : SchF (sweepBegin t ch).1 t.incSweep.sweepStart := by
    unfold sweepBegin initSweeper; exact scheduleSweeping_schF _ _ _
  obtain ⟨f, st, A, b, e, e1, e2⟩ := hf
  rw [e]
  exact ⟨B.schF ⟨f, st, A, b, rfl, e1, e2⟩, hv, hnp, hc'⟩

/-! ### The certificate of dense propagation during sweeping -/

/-- The certificate of dense propagation at trail position `i` during sweeping: the dense
  invariant, with or without stale large watches. -/
def KDS (s : Solver) (i : Nat) : Prop :=
  ∃ (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat) (conn sb : Bool), DI Φ S P conn { s with propagate := i } sb

theorem kds_step {S : Solver → Prop} {P : Nat} {conn sb : Bool} (s : Solver) (i : Nat)
    (D : DI Φ S P conn { s with propagate := i } sb) (hc : i < s.asg.trail.size)
    (hr : (s.densePropagateLiteral (s.asg.trail.get! i)).1 = true) :
    ∃ P', DI Φ S P' conn { (s.densePropagateLiteral (s.asg.trail.get! i)).2 with propagate := i + 1 } sb := by
  have hn := trail_get!_some s hc
  have hi' : i < s.trailL.length := by rw [trailL_length]; exact hc
  have W : WOut Φ S P conn i (s.watchesOf (NOT (s.asg.trail.get! i))) s
      (s.densePropagateLiteral (s.asg.trail.get! i)) sb :=
    denseWatchLoop_spec _ 0 s rfl D rfl hi' (by rw [NOT_NOT]; exact hn) (fun k _ hk => absurd hk (by omega))
  generalize s.densePropagateLiteral (s.asg.trail.get! i) = r at W hr ⊢
  obtain ⟨res, s1⟩ := r
  simp only at hr
  subst hr
  obtain ⟨D1, hW1⟩ := W.ok rfl
  obtain ⟨L, hL⟩ := W.trail
  have hws1 : s1.watchesOf (NOT (s.asg.trail.get! i)) = s.watchesOf (NOT (s.asg.trail.get! i)) := by
    unfold watchesOf; rw [W.watches]
  have hi1 : i < s1.trailL.length := by
    show i < (s1 : Solver).trailL.length
    rw [hL, List.length_append]; omega
  have hn1 : s1.trailL[i]? = some (NOT (NOT (s.asg.trail.get! i))) := by
    show (s1 : Solver).trailL[i]? = _
    rw [hL, List.getElem?_append_left hi', NOT_NOT]; exact hn
  exact ⟨_, D1.advance hws1 hi1 hn1 hW1⟩

theorem denseHooks_KDS : DenseHooks KDS where
  cap s i := by
    rintro ⟨Φ, S, P, conn, sb, D⟩
    have := D.shd.inv.trail_le
    rw [trailL_length] at this
    exact this
  step s i := by
    rintro ⟨Φ, S, P, conn, sb, D⟩ hc hr
    obtain ⟨P', D'⟩ := kds_step s i D hc hr
    exact ⟨Φ, S, P', conn, sb, D'⟩
  vars s lit := by
    have := dwl_fkey (NOT lit) (s.watchesOf (NOT lit)) 0 s
    unfold densePropagateLiteral
    simp only [FKey, Prod.mk.injEq] at this
    exact this.2.2.2.2.2.2.2.1

/-- The certificate of dense propagation during sweeping holds for every dense state. -/
theorem sdk_of {S : Solver → Prop} {P : Nat} {conn sb : Bool} {t : Solver} (D : DI Φ S P conn t sb) :
    KAt SDK t :=
  ⟨KDS, denseHooks_KDS, Φ, S, P, conn, sb, D⟩

/-! ### The dense propagation after a round -/

/-- A watched large clause of a dense state is a clause of the arena. -/
theorem DI.envRef {S : Solver → Prop} {P : Nat} {conn sb : Bool} {t : Solver} (h : DI Φ S P conn t sb)
    {c : Ref} (hc : EnvWatched t c) : c ∈ t.refsL := by
  obtain ⟨l, hl, w, hw, hb, rfl⟩ := hc
  exact (h.occ l hl w hw hb).1


/-- Assigning a literal that is not false keeps the false literals. -/
theorem swf_assign_isFalse (s : Solver) (p : Bool) (k : UInt32) (b : Bool) (x : Lit) (r : UInt32) {l : Lit}
    (hx : vNeg (s.value x) = false) (hl : s.IsFalse l) : (s.assign p k b x r).IsFalse l := by
  unfold IsFalse at hl ⊢
  rw [assign_asg_eq]
  simp only [Asg.assign]
  rw [ByteArray.get!_set!, ByteArray.get!_set!]
  split
  · rfl
  · split
    · rename_i _ h
      exfalso
      unfold value at hx
      rw [h.1, hl] at hx
      exact absurd hx (by decide)
    · exact hl

theorem swf_fba_isFalse (s : Solver) (p : Bool) (k : UInt32) (x o : Lit) {l : Lit}
    (hx : vNeg (s.value x) = false) (hl : s.IsFalse l) : (s.fastBinaryAssign p k x o).IsFalse l := by
  unfold fastBinaryAssign; split <;> exact swf_assign_isFalse _ _ _ _ _ _ hx hl

/-- The unit found by the scan of a clause is not false. -/
theorem swf_denseScan_unit (s : Solver) (c : Ref) (n : Lit) (i nf : Nat) (u : Lit)
    (h : nf = 1 → vNeg (s.value u) = false) {u' : Lit} (he : s.denseScan c n i nf u = .cnt 1 u') :
    vNeg (s.value u') = false := by
  revert h he
  fun_induction s.denseScan c n i nf u with
  | case1 _ _ _ _ _ _ ih => exact ih
  | case2 _ _ _ _ _ _ _ _ ih => exact ih
  | case3 => intro _ he; cases he
  | case4 _ _ _ _ _ _ _ hn _ _ ih => intro _ he; exact ih (fun _ => by simpa using hn) he
  | case5 => intro _ he; simp at he
  | case6 => intro h he; simp only [DScan.cnt.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact h rfl

/-- The watch loop of dense propagation marks clauses of the arena garbage and keeps the false
  literals. -/
theorem swf_dwlL (t : Solver) (hlay : t.arena.Layout) (n : Lit) :
    ∀ (L : List UInt32) (s : Solver), (∀ w ∈ L, watchIsBinary w = false → watchRef w ∈ t.refsL) →
      GSet t.arena s.arena → GSet t.arena (dwlL n L s).2.arena ∧ (∀ l, s.IsFalse l → (dwlL n L s).2.IsFalse l) := by
  intro L
  induction L with
  | nil => intro s _ hG; exact ⟨hG, fun _ h => h⟩
  | cons w L ih =>
    intro s hL hG
    have hL' : ∀ w ∈ L, watchIsBinary w = false → watchRef w ∈ t.refsL := fun w' h' => hL w' (List.mem_cons_of_mem _ h')
    have k : ∀ u : Solver, GSet t.arena u.arena → (∀ l, s.IsFalse l → u.IsFalse l) →
        GSet t.arena (dwlL n L u).2.arena ∧ (∀ l, s.IsFalse l → (dwlL n L u).2.IsFalse l) :=
      fun u h1 h2 => ⟨(ih u hL' h1).1, fun l hl => (ih u hL' h1).2 l (h2 l hl)⟩
    unfold dwlL
    split
    · dsimp only
      split
      · exact ih s hL' hG
      split
      · exact ⟨hG, fun _ h => h⟩
      split
      · exact ih s hL' hG
      · rename_i _ _ hv _
        refine k _ (by rw [(fastBinaryAssign_wa _ _ _ _ _).2]; exact hG) (fun l hl => ?_)
        exact swf_fba_isFalse _ _ _ _ _ (by simpa using hv) hl
    · dsimp only
      rename_i hb
      have hr : watchRef w ∈ t.refsL := hL w List.mem_cons_self (by simpa using hb)
      have hr' : watchRef w ∈ s.arena.chain 0 s.arena.sizeWards := by rw [hG.chain hlay]; exact hr
      split
      · exact ih s hL' hG
      split
      · obtain ⟨-, m2, -, -⟩ := markClauseAsGarbage_lf s (watchRef w)
        refine k _ (by rw [m2]; exact hG.trans' (setGarbage_gset (hG.layout hlay) hr').1 hlay) (fun l hl => ?_)
        unfold IsFalse; rw [mcg_asg]; exact hl
      · exact ⟨hG, fun _ h => h⟩
      · rename_i u heq
        refine k _ (by rw [(assignReference_wa _ _ _).2]; exact hG) (fun l hl => ?_)
        exact swf_assign_isFalse _ _ _ _ _ _ (swf_denseScan_unit s _ n 0 0 _ (fun h => absurd h (by simp)) heq) hl
      · exact ih s hL' hG

theorem swf_dpl (t : Solver) (hlay : t.arena.Layout)
    (hw : ∀ (l : Lit), ∀ w ∈ (t.watchesOf l).data.toList, watchIsBinary w = false → watchRef w ∈ t.refsL)
    (bound : Nat) (s : Solver) (i : Nat) :
    s.watches = t.watches → GSet t.arena s.arena →
    GSet t.arena (densePropagateLoopG bound s i).2.1.arena ∧
      (∀ l, s.IsFalse l → (densePropagateLoopG bound s i).2.1.IsFalse l) := by
  have key : ∀ (s s' : Solver) (lit : Lit) (res : Bool), s.watches = t.watches → GSet t.arena s.arena →
      s.densePropagateLiteral lit = (res, s') → s'.watches = t.watches ∧ GSet t.arena s'.arena ∧
        (∀ l, s.IsFalse l → s'.IsFalse l) := by
    intro s s' lit res hs hG he
    have hf := (densePropagateLiteral_frame s lit).1
    have := swf_dwlL t hlay (NOT lit) ((s.watchesOf (NOT lit)).data.toList.drop 0) s (fun w hw' hb => by
      have h2 : w ∈ (s.watchesOf (NOT lit)).data.toList := by simpa using hw'
      have : w ∈ (t.watchesOf (NOT lit)).data.toList := by
        unfold watchesOf at h2 ⊢; rw [← hs]; exact h2
      exact hw _ w this hb) hG
    unfold densePropagateLiteral at he hf
    rw [dwl_eq] at he hf
    rw [he] at this hf
    exact ⟨hf.trans hs, this.1, this.2⟩
  fun_induction densePropagateLoopG bound s i
  all_goals intro hs hG
  all_goals first | exact ⟨hG, fun _ h => h⟩ | skip
  case case1 s i h lit res s' he hh =>
    obtain ⟨-, b, c⟩ := key s s' lit res hs hG he
    exact ⟨b, c⟩
  case case2 s i h lit res s' he hh ih =>
    obtain ⟨a, b, c⟩ := key s s' lit res hs hG he
    obtain ⟨d, e⟩ := ih a b
    exact ⟨d, fun l hl => e l (c l hl)⟩

/-- Dense propagation marks clauses of the arena garbage and keeps the false literals. -/
theorem swf_dp {S : Solver → Prop} {P : Nat} {conn sb : Bool} {t : Solver} (D : DI Φ S P conn t sb) :
    GSet t.arena t.densePropagateG.2.arena ∧ (∀ l, t.IsFalse l → t.densePropagateG.2.IsFalse l) := by
  have hw : ∀ (l : Lit), ∀ w ∈ (t.watchesOf l).data.toList, watchIsBinary w = false → watchRef w ∈ t.refsL := by
    intro l w hw hb
    by_cases hl : l.toNat < 2 * t.vars.toNat
    · exact (D.occ l hl w hw hb).1
    · rw [D.hiw l (by omega)] at hw; simp at hw
  have := swf_dpl t D.lay hw t.vars.toNat t t.propagate rfl (GSet.refl' _)
  unfold densePropagateG
  dsimp only
  generalize densePropagateLoopG t.vars.toNat t t.propagate = r at this
  obtain ⟨res, X, i⟩ := r
  cases res <;> exact this

theorem swf_sweepDense_cases (t : Solver) (hk : t.inconsistent = false → t.propagated = false → KAt SDK t) :
    (sweepDense t hk = t ∧ (t.inconsistent = true ∨ t.propagated = true)) ∨
    (sweepDense t hk = t.densePropagateG.2 ∧ t.inconsistent = false ∧ t.propagated = false) := by
  unfold sweepDense
  split
  · rename_i hi; exact Or.inl ⟨rfl, Or.inl hi⟩
  split
  · rename_i _ hp; exact Or.inl ⟨rfl, Or.inr hp⟩
  rename_i hi hp
  exact Or.inr ⟨by rw [densePropagate_eqG], by simpa using hi, by simpa using hp⟩

/-- The dense propagation after a round (`sweepDense`). -/
theorem sweepDense_b {S : Solver → Prop} {N : Lit → Prop} {t : Solver}
    (hk : t.inconsistent = false → t.propagated = false → KAt SDK t)
    (hu : t.inconsistent = true → (¬ ∃ β, Φ β) ∧ t.level = 0)
    (hd : t.inconsistent = false → DI Φ S t.propagate true t false ∧ EnvOK t ∧ NV t ∧
      (∀ j, t.marks.get! j = 0) ∧ Stale t N ∧ Uniq t N) :
    ((sweepDense t hk).inconsistent = true → (¬ ∃ β, Φ β) ∧ (sweepDense t hk).level = 0) ∧
    ((sweepDense t hk).inconsistent = false → SwB Φ S N (sweepDense t hk)) ∧
    (sweepDense t hk).vars = t.vars ∧ (sweepDense t hk).notPorted = t.notPorted := by
  rcases swf_sweepDense_cases t hk with ⟨e, hcase⟩ | ⟨e, hc, -⟩
  · rw [e]
    refine ⟨hu, fun hc => ?_, rfl, rfl⟩
    obtain ⟨D, E, hnv, hm, hst, huq⟩ := hd hc
    rcases hcase with h1 | h1
    · rw [hc] at h1; exact absurd h1 (by simp)
    · refine ⟨D, ?_, E, hnv, hm, hst, huq⟩
      rw [trailL_length]
      exact beq_iff_eq.mp h1
  · rw [e]
    obtain ⟨D, E, hnv, hm, hst, huq⟩ := hd hc
    have R := densePropagate_spec D
    have hfr := densePropagateG_frame t
    have hkey := densePropagate_fkey t
    have hX := swf_dp D
    have hlv := (densePropagateG_tl t).2.1
    generalize t.densePropagateG = r at R hfr hkey hX hlv
    obtain ⟨res, u⟩ := r
    simp only [FKey, Prod.mk.injEq] at hkey
    have hnp : u.notPorted = t.notPorted := hkey.2.2.2.2.2.2.1
    have hmk : u.marks = t.marks := hkey.2.2.2.2.1
    obtain ⟨hwt, hel, hv⟩ := hfr
    obtain ⟨hG, hF⟩ := hX
    dsimp only at R hwt hel hv hG hF hnp hmk hlv ⊢
    cases res
    · obtain ⟨hun, hinc⟩ := R.2 rfl
      exact ⟨fun _ => ⟨hun, hlv.trans D.level⟩, fun h => absurd (hinc.symm.trans h) (by simp), hv, hnp⟩
    obtain ⟨⟨P', D', -⟩, hpl, -⟩ := R.1 rfl
    refine ⟨fun h => absurd (D'.incons.symm.trans h) (by simp), fun _ => ?_, hv, hnp⟩
    have hP : P' = u.propagate := D'.pconn rfl
    have hlay := D.lay
    have hrefs : u.refsL = t.refsL := hG.chain hlay
    have hgb : ∀ r ∈ t.refsL, u.arena.garbage r = false → t.arena.garbage r = false := fun r hr h => by
      cases hg : t.arena.garbage r
      · rfl
      · rw [(hG.flags hr).2.2 hg] at h; exact h
    have hcl : ∀ r ∈ t.refsL, u.clauseL r = t.clauseL r := fun r hr => by
      rw [clauseL_eq_litsL, clauseL_eq_litsL]; exact (hG.size hlay hr).2.2
    have hwo : ∀ l, u.watchesOf l = t.watchesOf l := fun l => by unfold watchesOf; rw [hwt]
    have hwr : ∀ (l : Lit), l.toNat < 2 * t.vars.toNat → ∀ w ∈ (t.watchesOf l).data.toList,
        watchIsBinary w = false → watchRef w ∈ t.refsL := fun l hl w hw hb => (D.occ l hl w hw hb).1
    refine ⟨hP ▸ D', hpl, E.frame hv hwt (fun c hc => (hG.size hlay (D.envRef hc)).1)
      (fun c hc i hi => lit_eq_of_litsL_eq (hG.size hlay (D.envRef hc)).2.2
        (by rw [(hG.size hlay (D.envRef hc)).1]; exact hi)), fun r hr x hx => ?_,
      fun j => by rw [hmk]; exact hm j, fun l hl w hw hb hg => ?_, fun l hl hf hn => ?_⟩
    · -- the variables of the live clauses are not never-activated
      have hrt : r ∈ t.refsL := by rw [← hrefs]; exact hr.1
      have hlt : t.LiveRef r := ⟨hrt, hgb r hrt hr.2⟩
      have hx' : x ∈ t.clauseL r := by rw [← hcl r hrt]; exact hx
      have h0 := hnv r hlt x hx'
      rcases D'.ract r hr x hx with h1 | h1
      · exact h1
      · exfalso
        rw [hel] at h1
        have hvx : (IDX x).toNat < t.vars.toNat := (D.live r hlt).2.2 x hx'
        obtain ⟨e1, -, e3⟩ := D.shd.act.core.elim _ hvx h1
        have e1' : actF t.flags (IDX x).toNat = false := e1
        have e3' : asgF t.asg (IDX x).toNat = false := e3
        unfold nvF at h0; rw [e1', e3'] at h0; simp at h0
    · -- stale watches
      rw [hv] at hl
      rw [hwo] at hw
      have hr := hwr l hl w hw hb
      rcases hst l hl w hw hb (hgb _ hr hg) with h1 | h1 | h1
      · exact Or.inl (by rw [hcl _ hr]; exact h1)
      · exact Or.inr (Or.inl (hF l h1))
      · exact Or.inr (Or.inr h1)
    · -- the live large watches are unique
      rw [hv] at hl
      have hf' : ¬ t.IsFalse l := fun h => hf (hF l h)
      have hN := huq l hl hf' hn
      rw [hwo]
      have e : ((t.watchesOf l).data.toList.filter (fun w => !watchIsBinary w && !u.arena.garbage (watchRef w))) =
          (((t.watchesOf l).data.toList.filter (fun w => !watchIsBinary w && !t.arena.garbage (watchRef w))).filter
            (fun w => !watchIsBinary w && !u.arena.garbage (watchRef w))) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro w hw
        cases hb : watchIsBinary w
        · cases hg : u.arena.garbage (watchRef w)
          · rw [hgb _ (hwr l hl w hw hb) hg]; rfl
          · rfl
        · rfl
      rw [e]
      exact List.Nodup.sublist (List.filter_sublist) hN

/-! ### Header bits other than garbage, redundant and shrunken -/

/-- An arena with the same clauses (layout, sizes, literals, garbage and redundancy), with or
  without stale large watches. -/
theorem DI.arenaHdrF {S : Solver → Prop} {P : Nat} {conn sb : Bool} {t : Solver} (h : DI Φ S P conn t sb)
    {A : Arena} (hlay : A.Layout) (hch : A.chain 0 A.sizeWards = t.arena.chain 0 t.arena.sizeWards)
    (hx : ∀ x ∈ t.arena.chain 0 t.arena.sizeWards, A.size x = t.arena.size x ∧ A.litsL x = t.arena.litsL x ∧
      A.garbage x = t.arena.garbage x ∧ A.redundant x = t.arena.redundant x)
    (hrs : ∀ x ∈ t.arena.chain 0 t.arena.sizeWards, A.reason x = t.arena.reason x) :
    DI Φ S P conn { t with arena := A } sb := by
  generalize hu : ({ t with arena := A } : Solver) = u
  have hua : u.arena = A := by rw [← hu]
  have hsh : u = { t with arena := u.arena } := by rw [← hu]
  have hrefs : u.refsL = t.refsL := by unfold refsL; rw [hua, hch]
  have hasg : u.asg = t.asg := by rw [hsh]
  have hv : u.vars = t.vars := by rw [hsh]
  have hwt : u.watches = t.watches := by rw [hsh]
  have hfl : u.flags = t.flags := by rw [hsh]
  have hT : ∀ y, u.IsTrue y ↔ t.IsTrue y := fun y => by unfold IsTrue; rw [hasg]
  have hF : ∀ y, u.IsFalse y ↔ t.IsFalse y := fun y => by unfold IsFalse; rw [hasg]
  have hTr : u.trailL = t.trailL := by unfold trailL; rw [hasg]
  have hO : ∀ x ∈ t.refsL, u.arena.garbage x = t.arena.garbage x ∧ u.arena.redundant x = t.arena.redundant x ∧
      u.clauseL x = t.clauseL x ∧ u.arena.size x = t.arena.size x := by
    intro x hx'
    obtain ⟨e1, e2, e3, e4⟩ := hx x hx'
    exact ⟨by rw [hua]; exact e3, by rw [hua]; exact e4, by rw [clauseL_eq_litsL, clauseL_eq_litsL, hua, e2],
      by rw [hua, e1]⟩
  have hlive : ∀ x, u.LiveRef x ↔ t.LiveRef x := by
    intro x
    constructor
    · intro ⟨h1, h2⟩; rw [hrefs] at h1; exact ⟨h1, by rw [← (hO x h1).1]; exact h2⟩
    · intro ⟨h1, h2⟩; exact ⟨by rw [hrefs]; exact h1, by rw [(hO x h1).1]; exact h2⟩
  have hshd : SearchInv Φ (dsh u) := by
    have hlu : u.arena.Layout := by rw [hua]; exact hlay
    refine searchInv_sh_congr h.shd h.level (by rw [hsh]; rfl) (gAll_spec _ hlu).2.1 (sh_noLive (s := u) hlu) ?_
    show (gAll u.arena).chain 0 (gAll u.arena).sizeWards = (gAll t.arena).chain 0 (gAll t.arena).sizeWards
    rw [(gAll_spec _ hlu).2.2.1, (gAll_spec _ h.lay).2.2.1, hua, hch]
  have hTR : TRel (bv t) (bv u) := by
    refine TRel.of_tau (fun τ hτ => ⟨hτ.neg, fun d hd => ?_, fun y hy => hτ.roots y (by
        unfold RootTrue IsTrue lvl at hy ⊢; show _ ∧ _; rw [show (bv u).asg = t.asg from hasg]; exact hy)⟩)
      (by rw [hsh]; rfl) (by rw [hsh]; rfl) (by rw [hsh]; rfl)
    rcases hd with ⟨x, hx', hred, rfl⟩ | ⟨a, b, hab, rfl⟩
    · obtain ⟨-, k2, k3, -⟩ := hO x hx'.1
      have := hτ.irr ((bv u).clauseL x) (Or.inl ⟨x, (hlive x).mpr hx', by
        show u.arena.redundant x = false; rw [k2]; exact hred, rfl⟩)
      have e' : (bv u).clauseL x = t.clauseL x := k3
      rw [e'] at this; exact this
    · refine hτ.irr [a, b] (Or.inr ⟨a, b, ?_, rfl⟩)
      unfold BinWatched entries watchesOf at hab ⊢
      show WEntry.bin b ∈ parseWatches ((u.watches.map binOnly)[a.toNat]!).data.toList
      rw [hwt]; exact hab
  refine ⟨hshd, by rw [hua]; exact hlay, by rw [hsh]; exact h.level, by rw [hsh]; exact h.incons,
    by rw [hsh]; exact h.dense, by rw [hsh]; exact h.p0, fun e => by rw [hsh]; exact h.pconn e,
    fun l hl w hw hb => ?_, fun l hl => by unfold watchesOf; rw [hwt]; rw [hv] at hl; exact h.hiw l hl,
    fun x hx' => ?_, fun x hx' => ?_, fun x hx' hrd y hy => ?_, fun x hx' y hy => ?_, fun e x hx' hrd y hy => ?_,
    fun x hx' hrd => ?_, fun x hx' hrd => ?_, h.cov.trans hTR, fun x hx' hrd => ?_,
    h.fr.mono (t := u) (by rw [hsh]) (fun r hr => ⟨(hlive r).mp hr, (hO r ((hlive r).mp hr).1).2.1⟩), fun x hx' => ?_,
    fun a b hab => h.btaut a b (by unfold DBin watchesOf at hab ⊢; rw [hwt] at hab; exact hab),
    h.rclr.mono (fun x hx => ⟨(hlive x).mp hx, by rw [hua]; exact hrs x ((hlive x).mp hx).1⟩)⟩
  · rw [hv] at hl
    have hw' : w ∈ (t.watchesOf l).data.toList := by unfold watchesOf at hw ⊢; rw [← hwt]; exact hw
    obtain ⟨o1, o2, o3⟩ := h.occ l hl w hw' hb
    obtain ⟨k1, k2, k3, -⟩ := hO _ o1
    exact ⟨by rw [hrefs]; exact o1, by rw [k2]; exact o2,
      o3.imp (fun f hg => by rw [k3]; exact f (by rw [← k1]; exact hg))⟩
  · have hx := (hlive x).mp hx'
    obtain ⟨-, -, k3, k4⟩ := hO x hx.1
    obtain ⟨a1, a2, a3⟩ := h.live x hx
    exact ⟨by rw [k4]; exact a1, by rw [k3]; exact a2, fun y hy => by
      rw [k3] at hy; unfold ValidLit; rw [hv]; exact a3 y hy⟩
  · have hx := (hlive x).mp hx'
    rw [(hO x hx.1).2.2.1]; exact h.db x hx
  · have hx := (hlive x).mp hx'
    obtain ⟨-, k2, k3, -⟩ := hO x hx.1
    rw [k3] at hy; rw [k2] at hrd; rw [hfl, hasg]; exact h.act x hx hrd y hy
  · have hx := (hlive x).mp hx'
    rw [(hO x hx.1).2.2.1] at hy; rw [hfl, hasg]; exact h.ract x hx y hy
  · have hx := (hlive x).mp hx'
    obtain ⟨-, k2, k3, -⟩ := hO x hx.1
    rw [k3] at hy; rw [k2] at hrd; unfold watchesOf; rw [hwt]; exact h.conn e x hx hrd y hy
  · have hx := (hlive x).mp hx'
    obtain ⟨-, k2, k3, -⟩ := hO x hx.1
    rw [k2] at hrd
    exact DGood.congr hasg k3 (h.good x hx hrd)
  · have hx := (hlive x).mp hx'
    obtain ⟨-, k2, k3, k4⟩ := hO x hx.1
    rw [k2] at hrd
    have h3' := (h.live x hx).1
    have hlits : u.arena.litsL x = t.arena.litsL x := by
      rw [← clauseL_eq_litsL, ← clauseL_eq_litsL]; exact k3
    have e0 : u.arena.lit x 0 = t.arena.lit x 0 := lit_eq_of_litsL_eq hlits (by rw [k4]; omega)
    have e1 : u.arena.lit x 1 = t.arena.lit x 1 := lit_eq_of_litsL_eq hlits (by rw [k4]; omega)
    have hFF : ∀ y, FF u y ↔ FF t y := fun y => by unfold FF; rw [hF, hTr]
    rcases h.red x hx hrd with ⟨y, hy, hyt⟩ | hnff
    · exact Or.inl ⟨y, by rw [k3]; exact hy, (hT y).mpr hyt⟩
    · right
      rw [e0, e1, hFF, hFF]; exact hnff
  · exact h.li.mono (t := u) (by rw [hsh]) (fun r hr => ⟨(hlive r).mp hr, (hO r ((hlive r).mp hr).1).2.1⟩) x hx' hrd
  · have hx := (hlive x).mp hx'
    rw [(hO x hx.1).2.2.1]; exact h.taut x hx

/-- Setting or clearing the `swept` bit keeps the clauses. -/
theorem swf_setSwept_same {a : Arena} (hl : a.Layout) {r : Ref} (hr : r ∈ a.chain 0 a.sizeWards) (b : Bool) :
    Arena.Same a (a.setSwept r b) := by
  show Arena.Same a (a.setWord0 r (if b then a.word0 r ||| ClauseHeader.sweptBit else a.word0 r &&& ~~~ClauseHeader.sweptBit))
  apply Arena.setWord0_same hl hr
  generalize a.word0 r = w
  cases b <;> simp only [Arena.keyMask, ClauseHeader.sweptBit, ClauseHeader.garbageBit, ClauseHeader.redundantBit,
    ClauseHeader.shrunkenBit, Bool.false_eq_true, ite_true, ite_false] <;> bv_k

theorem swf_setSwept_reason (a : Arena) (r x : Ref) (b : Bool) : (a.setSwept r b).reason x = a.reason x :=
  Arena.setFlag_reason a r (by simp only [ClauseHeader.sweptBit, ClauseHeader.reasonBit]; decide) b x

/-- The round invariant for an arena with the same clauses. -/
theorem SwRI.arenaSame {S : Solver → Prop} {t0 : Solver} {N : Lit → Prop} {s : Solver} (h : SwRI Φ S t0 N s)
    {A : Arena} (hA : Arena.Same s.arena A)
    (hrs : ∀ x ∈ s.arena.chain 0 s.arena.sizeWards, A.reason x = s.arena.reason x) :
    SwRI Φ S t0 N { s with arena := A } := by
  have hlay := h.di.lay
  have hD := h.di.arenaHdrF (hA.layout hlay) hA.chain
    (fun x hx => ⟨hA.size x hx, hA.lits x hx, (hA.flags hx).1, (hA.flags hx).2.1⟩) hrs
  have hcl : ∀ r ∈ s.refsL, ({ s with arena := A } : Solver).clauseL r = s.clauseL r := fun r hr => by
    rw [clauseL_eq_litsL, clauseL_eq_litsL]; exact hA.lits r hr
  have hg : ∀ r ∈ s.refsL, A.garbage r = s.arena.garbage r := fun r hr => (hA.flags hr).1
  have hrefs : ({ s with arena := A } : Solver).refsL = s.refsL := hA.chain
  have hlv : ∀ r, ({ s with arena := A } : Solver).LiveRef r → s.LiveRef r ∧
      ({ s with arena := A } : Solver).clauseL r = s.clauseL r := by
    intro r ⟨h1, h2⟩
    rw [hrefs] at h1
    exact ⟨⟨h1, by rw [← hg r h1]; exact h2⟩, hcl r h1⟩
  have hwr : ∀ (l : Lit), l.toNat < 2 * s.vars.toNat → ∀ w ∈ (s.watchesOf l).data.toList,
      watchIsBinary w = false → watchRef w ∈ s.refsL := fun l hl w hw hb => (h.di.occ l hl w hw hb).1
  refine ⟨hD, h.env.frame rfl rfl (fun c hc => hA.size c (h.di.envRef hc))
    (fun c hc i hi => lit_eq_of_litsL_eq (hA.lits c (h.di.envRef hc)) (by rw [hA.size c (h.di.envRef hc)]; exact hi)),
    fun r hr x hx => ?_, h.marks, fun l hl w hw hb hgb => ?_, fun l hl hf hn => ?_, h.prop, h.trail, h.tnew,
    h.tmono, h.nsame, h.vars⟩
  · obtain ⟨h1, h2⟩ := hlv r hr
    rw [h2] at hx; exact h.nv r h1 x hx
  · have hr := hwr l hl w hw hb
    have := h.stale l hl w hw hb (by rw [← hg _ hr]; exact hgb)
    rw [hcl _ hr]; exact this
  · have e : ((s.watchesOf l).data.toList.filter (fun w => !watchIsBinary w && !A.garbage (watchRef w))) =
        ((s.watchesOf l).data.toList.filter (fun w => !watchIsBinary w && !s.arena.garbage (watchRef w))) := by
      apply List.filter_congr
      intro w hw
      cases hb : watchIsBinary w
      · rw [hg _ (hwr l hl w hw hb)]
      · rfl
    show ((s.watchesOf l).data.toList.filter (fun w => !watchIsBinary w && !A.garbage (watchRef w))).Nodup
    rw [e]; exact h.uniq l hl hf hn

/-- `clear_sweeper` unsets the `swept` bits of clauses of the arena. -/
theorem clearSwept_rs {S : Solver → Prop} {t0 : Solver} {N : Lit → Prop} (refs : Array Ref) (i : Nat) (s : Solver)
    (hs : SwRS Φ S t0 N s) (hr : s.inconsistent = false → ∀ r ∈ refs.toList, r ∈ s.refsL) :
    SwRS Φ S t0 N (clearSwept refs i s) ∧ (clearSwept refs i s).notPorted = s.notPorted ∧
      (clearSwept refs i s).inconsistent = s.inconsistent ∧ (clearSwept refs i s).vars = s.vars := by
  revert hs hr
  fun_induction clearSwept refs i s with
  | case1 i s hi ih =>
    intro hs hr
    have step : SwRS Φ S t0 N { s with arena := s.arena.setSwept refs[i] false } ∧
        (({ s with arena := s.arena.setSwept refs[i] false } : Solver).inconsistent = false →
          ∀ r ∈ refs.toList, r ∈ ({ s with arena := s.arena.setSwept refs[i] false } : Solver).refsL) := by
      rcases Bool.eq_false_or_eq_true s.inconsistent with hc | hc
      · exact ⟨⟨fun _ => hs.1 hc, fun e => absurd e (by show s.inconsistent ≠ false; rw [hc]; simp)⟩,
          fun e => absurd e (by show s.inconsistent ≠ false; rw [hc]; simp)⟩
      · have hR := hr hc
        have hm : refs[i] ∈ s.arena.chain 0 s.arena.sizeWards := hR _ (by simp)
        have hA := swf_setSwept_same (hs.2 hc).di.lay hm false
        refine ⟨⟨fun e => absurd e (by show s.inconsistent ≠ true; rw [hc]; simp),
          fun _ => (hs.2 hc).arenaSame hA (fun x _ => swf_setSwept_reason _ _ _ _)⟩, fun _ r hr' => ?_⟩
        show r ∈ (s.arena.setSwept refs[i] false).chain 0 (s.arena.setSwept refs[i] false).sizeWards
        rw [hA.chain]; exact hR r hr'
    obtain ⟨a, b, c, d⟩ := ih step.1 step.2
    exact ⟨a, b, c, d⟩
  | case2 i s hi =>
    intro hs _
    exact ⟨hs, rfl, rfl, rfl⟩

/-- `unschedule_sweeping` keeps the invariant between rounds. -/
theorem unscheduleSweeping_b {S : Solver → Prop} {N : Lit → Prop} {t : Solver} (sw : Sweeper)
    (ch : SchedChain sw sw.first) :
    ((unscheduleSweeping t sw ch).inconsistent = t.inconsistent) ∧
    (unscheduleSweeping t sw ch).notPorted = t.notPorted ∧
    (unscheduleSweeping t sw ch).outOfResources = t.outOfResources ∧
    (unscheduleSweeping t sw ch).vars = t.vars ∧
    (SwB Φ S N t → SwB Φ S N (unscheduleSweeping t sw ch)) := by
  have hf := unscheduleSweeping_schF t sw ch
  refine ⟨?_, ?_, ?_, ?_, fun h => h.schF hf⟩ <;>
  · obtain ⟨f, st, A, b, e, -, -⟩ := hf
    rw [e]

end Solver
end LeanKissat
