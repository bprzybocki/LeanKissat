import LeanKissat.Proofs.SweepBB
import LeanKissat.Proofs.SweepEqc
import LeanKissat.Proofs.SweepEnv
import LeanKissat.Proofs.SweepFrames

/-!
# A round of `kissat_sweep`

`sweepVariableCore_rs`: `sweep_variable` (up to `clear_sweeper`) keeps the round invariant: the
environment is exported to kitten (`envLoop_rs`), the candidates keep `CI`
(`sweepCandidates_ci`), and `clear_sweeper` only clears the `swept` bits.
-/

namespace LeanKissat
namespace Solver

open Kitten Sweep

variable {Φ : (Nat → Bool) → Prop}

/-! ### Active variables -/

/-- An active variable of a dense state is unassigned (assigned variables are at the root, hence
  fixed and inactive). -/
theorem DI.active_asgF {S : Solver → Prop} {P : Nat} {conn sb : Bool} {t : Solver} (D : DI Φ S P conn t sb)
    {i : UInt32} (ha : t.isActive i = true) : asgF t.asg i.toNat = false := by
  have A : ActF t.flags t.asg t.vars.toNat := D.shd.act.core
  have hlt : i.toNat < t.vars.toNat := A.bound _ ha
  cases e : asgF t.asg i.toNat
  · rfl
  · exfalso
    have hc := D.core
    have hvb : t.vars.toNat < 2 ^ 30 := D.shd.inv.ws.varsBound
    have hi2 : (LIT i).toNat = 2 * i.toNat := sw_LIT_toNat i (by omega)
    have hidx : IDX (LIT i) = i := by
      apply UInt32.toNat_inj.mp; rw [IDX_toNat, hi2]; omega
    have hv : t.asg.values.get! (LIT i).toNat ≠ 0 := by
      rw [hi2]; unfold asgF at e; simpa using e
    have hl : t.lvl (LIT i) = 0 := by
      rcases hc.domain (LIT i).toNat with h0 | h0 | h0
      · exact absurd h0 hv
      · exact D.lvl0 h0
      · exact D.lvl0F h0
    have hl0 : t.asg.aLevel.get! i.toNat = 0 := by
      unfold lvl at hl; rw [hidx] at hl
      exact UInt32.toNat_inj.mp (by rw [hl]; rfl)
    have hfx := (A.fixd _ hlt).mpr ⟨e, hl0⟩
    have hna := A.fna _ hfx
    rw [← isActive_actF] at hna
    rw [hna] at ha
    exact absurd ha (by decide)

/-- A literal whose variable is active in a state of the round is a candidate: kitten may see its
  variable and it is unassigned at the start of the round. -/
theorem SwRI.active_ok {S : Solver → Prop} {t0 : Solver} {N : Lit → Prop} {t : Solver} (h : SwRI Φ S t0 N t)
    (c0 : t0.Core) {x : Lit} (ha : t.isActive (IDX x) = true) : PV t0 (x.toNat / 2) ∧ U0 t0 x := by
  have D := h.di
  have A : ActF t.flags t.asg t.vars.toNat := D.shd.act.core
  have hlt : (IDX x).toNat < t.vars.toNat := A.bound _ ha
  have hasg := D.active_asgF ha
  have hnv : nvF t.flags t.asg (IDX x).toNat = false := by
    unfold nvF; rw [hasg, ← isActive_actF, ha]; rfl
  refine ⟨h.pv_of hlt hnv, ?_⟩
  have hc := D.core
  -- `x` is unassigned in `t`
  have h0 : t.asg.values.get! (2 * (IDX x).toNat) = 0 := by
    unfold asgF at hasg; simpa using hasg
  have hnT : ¬ t.IsTrue x ∧ ¬ t.IsFalse x := by
    rw [IDX_toNat] at h0
    rcases Nat.mod_two_eq_zero_or_one x.toNat with hm | hm
    · have e : 2 * (x.toNat / 2) = x.toNat := by omega
      rw [e] at h0
      unfold IsTrue IsFalse; rw [h0]; exact ⟨by decide, by decide⟩
    · have e : 2 * (x.toNat / 2) = (NOT x).toNat := by
        rw [NOT_toNat_of]; split <;> omega
      rw [e] at h0
      have hnT' : ¬ t.IsTrue (NOT x) ∧ ¬ t.IsFalse (NOT x) := by
        unfold IsTrue IsFalse; rw [h0]; exact ⟨by decide, by decide⟩
      refine ⟨fun hx => hnT'.2 ((hc.valCons x).1.mp hx), fun hx => hnT'.1 ?_⟩
      exact (hc.valCons (NOT x)).1.mpr (by rw [NOT_NOT]; exact hx)
  refine ⟨fun hx => hnT.1 (h.tmono x hx), fun hx => hnT.2 ?_⟩
  have hT : t0.IsTrue (NOT x) := (c0.valCons (NOT x)).1.mpr (by rw [NOT_NOT]; exact hx)
  have := (hc.valCons (NOT x)).1.mp (h.tmono _ hT)
  rwa [NOT_NOT] at this

/-! ### The candidates -/

section Cand

variable {S : Solver → Prop} {t0 : Solver}

/-- `init_backbone_and_partition` (sweep.c): the new candidates are literals of variables that are
  active in the current state. -/
theorem CI.init {s : Solver} {sw : Sweeper} {k : SKit} (h : CI Φ S t0 s sw k) (hc : s.inconsistent = false)
    (sw' : Sweeper) (hreprs : sw'.reprs = sw.reprs) (hrefs : sw'.refs = sw.refs) (hc0 : sw'.core0 = sw.core0)
    (hc1 : sw'.core1 = sw.core1)
    (hbb : ∀ x ∈ sw'.backbone.toList, x ∈ sw.backbone.toList ∨ s.isActive (IDX x) = true)
    (hpart : ∀ x ∈ sw'.partition.toList, x ≠ INVALID_LIT → s.isActive (IDX x) = true)
    (hroots : PartRoots sw') : CI Φ S t0 s sw' k where
  rs := by
    have e : NR sw' = NR sw := by funext l; unfold NR; rw [hreprs]
    rw [e]; exact h.rs
  ks := h.ks
  core := fun e => by rw [hc0, hc1]; exact h.core e
  bb := fun x hx => (hbb x hx).elim (h.bb x) (fun ha => ((h.rs.2 hc).active_ok h.c0 ha).1)
  part := fun x hx hn => (h.rs.2 hc).active_ok h.c0 (hpart x hx hn)
  roots := hroots
  rsz := by rw [hreprs]; exact h.rsz
  refs := fun e => by rw [hrefs]; exact h.refs e
  p0 := h.p0
  c0 := h.c0

theorem sweepSolve_s (s : Solver) (K : {k : Kitten // Kitten.SKn 2 k ∧ k.status = 0}) :
    ∃ st, (sweepSolve s K).s = { s with stats := st } := ⟨_, rfl⟩

/-- `sweep_solve` keeps the invariant of the candidates. -/
theorem CI.solve {s : Solver} {sw : Sweeper} {k : SKit} (h : CI Φ S t0 s sw k)
    (K : {k : Kitten // Kitten.SKn 2 k ∧ k.status = 0}) (hK : K.1 = k.1) :
    CI Φ S t0 (sweepSolve s K).s sw (sweepSolve s K).k := by
  obtain ⟨st, e⟩ := sweepSolve_s s K
  rw [e]
  exact (h.stats st).frameK _ (sweepSolve_ksw s K (by rw [hK]; exact h.ks))

end Cand

/-! ### The sweeper along the environment -/

/-- `add_literal_to_environment` keeps the size and the cores of the sweeper, only loses
  representatives, and keeps the variables of the environment representatives. -/
theorem addLit_rfacts (sw : Sweeper) (d : UInt32) (l : Lit) :
    (addLiteralToEnvironment sw d l).reprs.1.size = sw.reprs.1.size ∧
    (∀ x : UInt32, (addLiteralToEnvironment sw d l).reprs.1[x.toNat]! = x → sw.reprs.1[x.toNat]! = x) ∧
    (addLiteralToEnvironment sw d l).core0 = sw.core0 ∧ (addLiteralToEnvironment sw d l).core1 = sw.core1 ∧
    (addLiteralToEnvironment sw d l).refs = sw.refs ∧
    ((∀ idx ∈ sw.vars.toList, sw.reprs.1[(LIT idx).toNat]! = LIT idx) →
      ∀ idx ∈ (addLiteralToEnvironment sw d l).vars.toList,
        (addLiteralToEnvironment sw d l).reprs.1[(LIT idx).toNat]! = LIT idx) :=
  ⟨(addLit_step sw d l).reprs.1, fun x h => ((addLit_step sw d l).reprs.2 x).mp h, (addLit_step sw d l).core0,
    (addLit_step sw d l).core1, (addLit_fields sw d l).2.2.2.2, (addLit_step sw d l).vroots⟩

/-- The environment loop keeps the size and the cores of the sweeper, only loses representatives,
  and keeps the variables of the environment representatives. -/
theorem envLoop_rfacts {V : Nat} (expand next : Nat) (depth : UInt32) (hd : depth.toNat < 2 ^ 31) (e : EnvSt V)
    (h : expand ≤ next ∧ next ≤ e.sw.vars.size) :
    (envLoop expand next depth hd e h).1.sw.reprs.1.size = e.sw.reprs.1.size ∧
    (∀ x : UInt32, (envLoop expand next depth hd e h).1.sw.reprs.1[x.toNat]! = x → e.sw.reprs.1[x.toNat]! = x) ∧
    (envLoop expand next depth hd e h).1.sw.core0 = e.sw.core0 ∧
    (envLoop expand next depth hd e h).1.sw.core1 = e.sw.core1 ∧
    ((∀ idx ∈ e.sw.vars.toList, e.sw.reprs.1[(LIT idx).toNat]! = LIT idx) →
      ∀ idx ∈ (envLoop expand next depth hd e h).1.sw.vars.toList,
        (envLoop expand next depth hd e h).1.sw.reprs.1[(LIT idx).toNat]! = LIT idx) :=
  ⟨(envLoop_step expand next depth hd e h).reprs.1, fun x hx => ((envLoop_step expand next depth hd e h).reprs.2 x).mp hx,
    (envLoop_step expand next depth hd e h).core0, (envLoop_step expand next depth hd e h).core1,
    (envLoop_step expand next depth hd e h).vroots⟩

/-! ### The candidates of a round -/

/-- The kitten of the environment: adding implied clauses over the variables of the round keeps
  the kitten invariant. -/
theorem envQOK_kss {t0 : Solver} (hvb : t0.vars.toNat < 2 ^ 30) : EnvQOK Φ t0 (KSS Φ (PV t0)) := by
  intro k hk hs hq elits hd hb hi hp
  refine KSS.clause hk hs hq elits hd hb (fun hx => ?_) hi hp
  have := (hp _ hx).1
  have e : (Kitten.INVALID : UInt32).toNat = 2 ^ 32 - 1 := rfl
  rw [e] at this
  omega



section Cand2

variable {S : Solver → Prop} {t0 : Solver}

/-- `sweep_variable` (sweep.c) after the environment keeps the invariant of the candidates. -/
theorem sweepCandidates_ci {s : Solver} {sw : Sweeper} {k : SKit} (h : CI Φ S t0 s sw k)
    (hc : s.inconsistent = false) (hk : k.1.status = 0) (hb : BbLt sw.backbone)
    (hv : ∀ x ∈ sw.vars.toList, x.toNat < 2 ^ 30) (hn : sw.vars.toList.Nodup) (hp0 : sw.partition = #[])
    (hlim : sw.limTicks ≤ k.1.limitTicks) (hterm : k.1.kissat.terminated = false)
    (hr : ∀ idx ∈ sw.vars.toList, sw.reprs.1[(LIT idx).toNat]! = LIT idx) (hz : 0 < sw.reprs.1.size) :
    CI Φ S t0 (sweepCandidates s sw k hk hb hv hn hp0 hlim hterm).1
      (sweepCandidates s sw k hk hb hv hn hp0 hlim hterm).2.1
      (sweepCandidates s sw k hk hb hv hn hp0 hlim hterm).2.2 := by
  have hS := h.solve ⟨k.1, k.2.mono (Nat.zero_le _), hk⟩ rfl
  have hSc : (sweepSolve s ⟨k.1, k.2.mono (Nat.zero_le _), hk⟩).s.inconsistent = false := by
    obtain ⟨st, e⟩ := sweepSolve_s s ⟨k.1, k.2.mono (Nat.zero_le _), hk⟩; rw [e]; exact hc
  unfold sweepCandidates
  dsimp only
  split
  · rename_i hr10
    have hs10 := (sweepSolve s ⟨k.1, k.2.mono (Nat.zero_le _), hk⟩).hs.trans hr10
    obtain ⟨f1, f2, f3, f4, -⟩ := initBackboneAndPartition_fields _ sw _ hs10
    obtain ⟨m1, m2, -⟩ := initBackboneAndPartition_mem _ sw _ hs10 hp0 (fun x hx => by have := hv x hx; omega)
    obtain ⟨-, hroots⟩ := initBackboneAndPartition_roots _ sw _ hs10 hr hp0 hz
    have hI := CI.init hS hSc _ f1 f2 f3 f4 (fun x hx => (m2 x hx).imp id (fun a => a.1))
      (fun x hx hn => (m1 x hx hn).1) hroots
    have hB := sweepBackboneLoop_ci (initBackboneAndPartition_bb _ sw _ hs10 hb hv) hI
    split
    · exact hB
    · exact sweepPartitionLoop_ci _ hB
  · split
    · exact saveAddClearCore_ci hS hSc _
    · exact hS

/-- `sweep_variable` (sweep.c) after the environment, with `clear_sweeper`: the round invariant
  with the representatives of the final sweeper, and empty cores if consistent. -/
theorem candClear_rs {N : Lit → Prop} (hvb : t0.vars.toNat < 2 ^ 30)
    (p0 : t0.propagate = t0.trailL.length) (c0 : t0.Core) (E : EnvSt t0.vars.toNat)
    (hI : EnvI Φ S t0 N (KSS Φ (PV t0)) E) (hN : ∀ l, N l → NR E.sw l)
    (hrsz : E.sw.reprs.1.size = 2 * t0.vars.toNat) (hpos : 0 < t0.vars.toNat)
    (hcore : E.sw.core0 = #[] ∧ E.sw.core1 = #[]) (hbb0 : E.sw.backbone = #[])
    (hvr : ∀ idx ∈ E.sw.vars.toList, E.sw.reprs.1[(LIT idx).toNat]! = LIT idx)
    (hbb : BbLt E.sw.backbone) (hvv : ∀ x ∈ E.sw.vars.toList, x.toNat < 2 ^ 30)
    (hp0 : E.sw.partition = #[]) (hlim : E.sw.limTicks ≤ E.k.1.limitTicks)
    (hterm : E.k.1.kissat.terminated = false) (R : Solver × Sweeper × SKit)
    (hR : R = sweepCandidates E.s E.sw E.k E.k0 hbb hvv E.nodup hp0 hlim hterm) :
    SwRS Φ S t0 (NR (clearSweeper R.1 R.2.1 R.2.2).2.1) (clearSweeper R.1 R.2.1 R.2.2).1 ∧
      ((clearSweeper R.1 R.2.1 R.2.2).1.inconsistent = false →
        (clearSweeper R.1 R.2.1 R.2.2).2.1.core0 = #[] ∧ (clearSweeper R.1 R.2.1 R.2.2).2.1.core1 = #[]) := by
  have hci : CI Φ S t0 E.s E.sw E.k :=
    { rs := (hI.ri.rs).mono hN
      ks := hI.q
      core := fun _ => hcore
      bb := fun x hx => by rw [hbb0] at hx; simp at hx
      part := fun x hx => by rw [hp0] at hx; simp at hx
      roots := fun x hx => by rw [hp0] at hx; simp at hx
      rsz := hrsz
      refs := fun _ => hI.refs
      p0 := p0
      c0 := c0 }
  have hC := sweepCandidates_ci hci hI.inc E.k0 hbb hvv E.nodup hp0 hlim hterm hvr (by omega)
  rw [← hR] at hC
  obtain ⟨c1, -, c3, -⟩ := clearSwept_rs R.2.1.refs 0 R.1 hC.rs (fun hc => hC.refs hc)
  exact ⟨c1, fun hc => hC.core (by rw [← c3]; exact hc)⟩

end Cand2

/-! ### A round -/

/-- `sweep_variable` (sweep.c) up to `clear_sweeper` keeps the round invariant, and the cores are
  empty when the solver stays consistent. -/
theorem sweepVariableCore_rs {S : Solver → Prop} {t0 : Solver} {sw : Sweeper} {k : SKit} {idx : UInt32}
    (hb : SwB Φ S (NR sw) t0) (hc : t0.inconsistent = false) (h : VarPre t0 sw k)
    (hk : KSS Φ (PV t0) k.1) (hrefs : sw.refs = #[]) (hbb : sw.backbone = #[])
    (hcore : sw.core0 = #[] ∧ sw.core1 = #[]) (hrsz : sw.reprs.1.size = 2 * t0.vars.toNat) :
    SwRS Φ S t0 (NR (sweepVariableCore t0 sw k idx h).2.1) (sweepVariableCore t0 sw k idx h).1 ∧
      ((sweepVariableCore t0 sw k idx h).1.inconsistent = false →
        (sweepVariableCore t0 sw k idx h).2.1.core0 = #[] ∧ (sweepVariableCore t0 sw k idx h).2.1.core1 = #[]) := by
  have hri : SwRI Φ S t0 (NR sw) t0 := hb.ri
  have hvb : t0.vars.toNat < 2 ^ 30 := hb.di.shd.inv.ws.varsBound
  unfold sweepVariableCore
  split
  · exact ⟨hri.rs, fun _ => hcore⟩
  dsimp only
  split
  · exact ⟨hri.rs, fun _ => hcore⟩
  rename_i ha hrt
  have ha' : t0.isActive idx = true := by simpa using ha
  have hidx : idx.toNat < t0.vars.toNat := h.act idx ha'
  have hLi : (LIT idx).toNat = 2 * idx.toNat := sw_LIT_toNat idx (by omega)
  have hIL : IDX (LIT idx) = idx := by
    apply UInt32.toNat_inj.mp; rw [sw_IDX_toNat, hLi]; omega
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := addLit_rfacts sw 0 (LIT idx)
  have hv1 : (addLiteralToEnvironment sw 0 (LIT idx)).vars = #[idx] := by
    rw [addLit_start sw idx (by omega) (by simpa using hrt) (h.depth0 _), h.vars0]; rfl
  have hc0 : t0.Core := hb.di.core
  refine candClear_rs (N := NR sw) hvb hb.plen hc0 _
    (EnvI.loop (envQOK_kss hvb) 0 1 1 _ _ _ ⟨hri, hc, hk, ?_, ?_⟩).1 ?_ ?_ (by omega) ?_ ?_ ?_ _ _ _ _ _ _ rfl
  · intro x hx
    have hx' : x ∈ (addLiteralToEnvironment sw 0 (LIT idx)).vars.toList := hx
    rw [hv1] at hx'
    simp at hx'
    rw [hx']
    have := (hri.active_ok hc0 (x := LIT idx) (by rw [hIL]; exact ha')).1
    rwa [hLi, show 2 * idx.toNat / 2 = idx.toNat by omega] at this
  · intro r hr
    have hr' : r ∈ (addLiteralToEnvironment sw 0 (LIT idx)).refs.toList := hr
    rw [a5, hrefs] at hr'
    simp at hr'
  · intro l hl he
    exact hl (a2 l ((envLoop_rfacts _ _ _ _ _ _).2.1 l he))
  · exact (envLoop_rfacts _ _ _ _ _ _).1.trans (a1.trans hrsz)
  · exact ⟨(envLoop_rfacts _ _ _ _ _ _).2.2.1.trans (a3.trans hcore.1),
      (envLoop_rfacts _ _ _ _ _ _).2.2.2.1.trans (a4.trans hcore.2)⟩
  · exact (envLoop _ _ _ _ _ _).2.backbone.trans ((addLit_backbone _ _ _).trans hbb)
  · exact (envLoop_rfacts _ _ _ _ _ _).2.2.2.2 (a6 (fun x hx => by rw [h.vars0] at hx; simp at hx))

/-- The kitten after `sweep_variable` is cleared (or unchanged when the variable is skipped). -/
theorem sweepVariableCore_k {s : Solver} {sw : Sweeper} {k : SKit} {idx : UInt32} (h : VarPre s sw k)
    (hk : ∀ P, KSS Φ P k.1) : ∀ P, KSS Φ P (sweepVariableCore s sw k idx h).2.2.1 := by
  intro P
  unfold sweepVariableCore
  split
  · exact hk P
  dsimp only
  split
  · exact hk P
  unfold clearSweeper
  exact setKittenTicksLimit_ksw _ _ (KSS.clearTrack _)

end Solver
end LeanKissat
