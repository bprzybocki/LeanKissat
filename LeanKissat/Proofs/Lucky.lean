import LeanKissat.Proofs.LuckySem
import LeanKissat.Proofs.LuckyAna
import LeanKissat.Proofs.PropCert

/-!
# Lucky phases (`lucky.c`)
-/

namespace LeanKissat
namespace Solver

theorem internalAssume_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s)
    (hp : s.propagate = s.trailL.length) {lit : Lit} (hx : s.ValidLit lit)
    (hun : ¬ s.IsTrue lit ∧ ¬ s.IsFalse lit) (hN : nvF s.flags s.asg (IDX lit).toNat = false) :
    SearchInv Φ (s.internalAssume lit) ∧ IMono s (s.internalAssume lit) ∧
    (s.internalAssume lit).vars = s.vars ∧ (s.internalAssume lit).level = s.level + 1 ∧
    (s.internalAssume lit).inconsistent = s.inconsistent ∧ (s.internalAssume lit).options = s.options ∧
    (s.internalAssume lit).stable = s.stable := by
  have e : s.internalAssume lit = (({ s with level := s.level + 1 } : Solver).pushFrame lit).assign
      (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing
      ({ s with level := s.level + 1 } : Solver).level false lit DECISION_REASON := rfl
  rw [e]
  obtain ⟨p1, p2', p3, p4, p5, p6, p7, p8, p9, p10⟩ := pushAssign_spec (W := { s with level := s.level + 1 }) h.inv
    (Nat.le_refl _) h.invS
    hp rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hx hun (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing
  have xm := assign_marks (({ s with level := s.level + 1 } : Solver).pushFrame lit)
    (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing ({ s with level := s.level + 1 } : Solver).level
    false lit DECISION_REASON
  have xl := assign_lastLearned (({ s with level := s.level + 1 } : Solver).pushFrame lit)
    (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing ({ s with level := s.level + 1 } : Solver).level
    false lit DECISION_REASON
  have xa := assign_arena (({ s with level := s.level + 1 } : Solver).pushFrame lit)
    (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing ({ s with level := s.level + 1 } : Solver).level
    false lit DECISION_REASON
  have xw := assign_watches (({ s with level := s.level + 1 } : Solver).pushFrame lit)
    (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing ({ s with level := s.level + 1 } : Solver).level
    false lit DECISION_REASON
  have xli := assign_lkey (({ s with level := s.level + 1 } : Solver).pushFrame lit)
    (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing ({ s with level := s.level + 1 } : Solver).level
    false lit DECISION_REASON
  have hs1 : ActInv ({ s with level := s.level + 1 } : Solver) :=
    ActInv.of_key (s := s) (actKey_eq rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) rfl rfl) h.act
  have hP : ActInv (({ s with level := s.level + 1 } : Solver).pushFrame lit) :=
    ActInv.of_key (s := { s with level := s.level + 1 }) (actKey_eq rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) rfl rfl) hs1
  have hact := hP.assign (core_congr (v := s) rfl rfl h.inv.core) hx hun hN
    (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing ({ s with level := s.level + 1 } : Solver).level
    false DECISION_REASON
  have xst := assign_stable (({ s with level := s.level + 1 } : Solver).pushFrame lit)
    (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing ({ s with level := s.level + 1 } : Solver).level
    false lit DECISION_REASON
  have xlv := assign_levels (({ s with level := s.level + 1 } : Solver).pushFrame lit)
    (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing ({ s with level := s.level + 1 } : Solver).level
    false lit DECISION_REASON
  have xshv := assign_shrinkable (({ s with level := s.level + 1 } : Solver).pushFrame lit)
    (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing ({ s with level := s.level + 1 } : Solver).level
    false lit DECISION_REASON
  have xanv := assign_analyzed (({ s with level := s.level + 1 } : Solver).pushFrame lit)
    (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing ({ s with level := s.level + 1 } : Solver).level
    false lit DECISION_REASON
  have xsz : CapS ((({ s with level := s.level + 1 } : Solver).pushFrame lit).assign
      (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing
      ({ s with level := s.level + 1 } : Solver).level false lit DECISION_REASON) :=
    CapS.mono (s := ({ s with level := s.level + 1 } : Solver).pushFrame lit) h.cap (assign_sz _ _ _ _ _ _)
      (assign_vars _ _ _ _ _ _)
  generalize (({ s with level := s.level + 1 } : Solver).pushFrame lit).assign
      (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing
      ({ s with level := s.level + 1 } : Solver).level false lit DECISION_REASON = t at p1 p2' p3 p4 p5 p6 p7 p8 p9 p10 xm xl xa xw xli hact xst xlv xshv xanv xsz
  have p2 : ∀ c, t.InDB c → t.InvS c := fun c hc => by unfold InvS; rw [p9]; exact p2' c hc
  refine ⟨⟨p1, p2, clean_of_bits p4 h.clean, by rw [p6]; exact h.clauseEmpty,
    fun e => h.incons (by rw [← Flg.inconsistent p7]; exact e), by rw [Flg.watching p7]; exact h.watching,
    h.imp.flg p7, h.marks.congr xm (Flg.vars p7), h.ll.congr xl
      (by unfold refsL; rw [xa]), ?_, h.x.congr (s := s) xa xw xli, by rw [xlv]; exact h.levelsEmpty, by rw [xshv]; exact h.shrinkEmpty, by rw [xanv]; exact h.anaEmpty, xsz⟩, IMono.of p3 p7, p8, p5, Flg.inconsistent p7,
    Flg.options p7, xst.trans rfl⟩
  exact hact

/-- `SearchInv` does not depend on the `probing` flag. -/
theorem SearchInv.setProbing {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) (b : Bool) :
    SearchInv Φ { s with probing := b } :=
  have hS : Same { s with probing := b } s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  ⟨hS.sinv h.inv, fun c hc => by unfold InvS; exact h.invS c hc, h.clean, h.clauseEmpty, h.incons, h.watching,
    h.imp, h.marks, h.ll, ActInv.of_key (s := s) (actKey_eq rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) rfl rfl) h.act,
    h.x.congr (s := s) rfl rfl rfl, h.levelsEmpty, h.shrinkEmpty, h.anaEmpty, h.cap⟩

/-- `IrrMono` that also keeps a consistent state consistent. Lucky learns units only, so it keeps
  `first_reducible` (no redundant large clause appears, which the uniform assignment relies on,
  `luckyModel_sat`), and it sets no flag (`stopFlags`; the analysis on decision level one keeps
  them, `analyze_level1_stop`). -/
def IrrMonoI (s t : Solver) : Prop :=
  IMono s t ∧ (s.inconsistent = false → t.inconsistent = false) ∧ t.options = s.options ∧ t.stable = s.stable ∧
    t.firstReducible = s.firstReducible ∧ stopFlags t = stopFlags s

theorem IrrMonoI.refl (s : Solver) : IrrMonoI s s := ⟨IMono.refl s, id, rfl, rfl, rfl, rfl⟩

theorem IrrMonoI.trans {a b c : Solver} (h1 : IrrMonoI a b) (h2 : IrrMonoI b c) : IrrMonoI a c :=
  ⟨h1.1.trans h2.1, fun e => h2.2.1 (h1.2.1 e), h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩

theorem IrrMonoI.of_eq' {s t : Solver} (m : IMono s t) (e : t.inconsistent = s.inconsistent)
    (o : t.options = s.options) (st : t.stable = s.stable) (fr : t.firstReducible = s.firstReducible)
    (sf : stopFlags t = stopFlags s) : IrrMonoI s t :=
  ⟨m, fun h => by rw [e]; exact h, o, st, fr, sf⟩

/-- None of the flags that stop the solver with `unknown` is set (`kissat_lucky` checks it on
  entry). -/
def Unflagged (s : Solver) : Prop := stopFlags s = (false, false, false, s.largeClausesWatchedAfterBinaryClauses)

theorem not_flagged_of {s : Solver} (h : Unflagged s) : ¬ Flagged s := by
  unfold Unflagged stopFlags at h; simp only [Prod.mk.injEq] at h
  rintro (e | e | e) <;> simp [h] at e

theorem unflagged_of {s : Solver} (h : ¬ (s.overflowed || s.outOfResources || s.notPorted) = true) :
    Unflagged s := by
  unfold Unflagged stopFlags
  cases a : s.overflowed <;> cases b : s.outOfResources <;> cases c : s.notPorted <;> simp_all

theorem stopFlags_lcw {s t : Solver} (h : stopFlags t = stopFlags s) :
    t.largeClausesWatchedAfterBinaryClauses = s.largeClausesWatchedAfterBinaryClauses :=
  congrArg (fun x => x.2.2.2) h

theorem Unflagged.of_stop {s t : Solver} (h : stopFlags t = stopFlags s) (hu : Unflagged s) : Unflagged t := by
  unfold Unflagged at *; rw [h, hu, stopFlags_lcw h]

theorem IrrMonoI.unflagged {s t : Solver} (m : IrrMonoI s t) (h : Unflagged s) : Unflagged t :=
  h.of_stop m.2.2.2.2.2

theorem internalAssume_fr (s : Solver) (lit : Lit) : (s.internalAssume lit).firstReducible = s.firstReducible := by
  have e : s.internalAssume lit = (({ s with level := s.level + 1 } : Solver).pushFrame lit).assign
      (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing
      ({ s with level := s.level + 1 } : Solver).level false lit DECISION_REASON := rfl
  rw [e, assign_firstReducible]; rfl

theorem backtrack_fr (s : Solver) (l : UInt32) :
    (s.backtrackWithoutUpdatingPhases l).firstReducible = s.firstReducible :=
  congrArg Prod.snd (xSide_li (backtrack_xSide s l))

/-! ### The lucky invariant: the trail is propagated and in order -/

/-- Lucky assigns in order: every literal propagated on a decision level `L ≥ 1` is implied by a
  literal of level `L` (`searchPropagate_lvlExact`), so backtracking keeps no literal of the trail
  and leaves it propagated (`backtrackConflict_luckyI`). This is why C can assume literals without
  checking that the trail is propagated (`kissat_internal_assume`). -/
def LuckyI (s : Solver) : Prop := s.propagate = s.trailL.length ∧ LvlExact s

/-- The states between lucky steps: the search invariants, `LuckyI`, consistent and unflagged
  (`kissat_lucky` checks both on entry and no lucky step changes them unless it stops). -/
def LState (Φ : (Nat → Bool) → Prop) (s : Solver) : Prop :=
  SearchInv Φ s ∧ LuckyI s ∧ s.inconsistent = false ∧ Unflagged s

theorem LState.next {Φ : (Nat → Bool) → Prop} {s t : Solver} (h : LState Φ s) (ht : SearchInv Φ t)
    (m : IrrMonoI s t) (hI : LuckyI t) : LState Φ t :=
  ⟨ht, hI, m.2.1 h.2.2.1, m.unflagged h.2.2.2⟩

theorem lvlExact_level0 {s : Solver} (hL : s.LevelOK) (h0 : s.level = 0) : LvlExact s := by
  intro p l _
  have : s.framesL = [] := List.eq_nil_of_length_eq_zero (by rw [hL.len, h0]; rfl)
  unfold pushLevel; rw [this]; simp

/-- The assumed literal is true at the new level. -/
theorem internalAssume_true {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) {lit : Lit}
    (hx : s.ValidLit lit) :
    (s.internalAssume lit).IsTrue lit ∧ (s.internalAssume lit).lvl lit = s.level.toNat + 1 := by
  have hsmall := hs.level_small
  have hk0 : ({ s with level := s.level + 1 } : Solver).level ≠ 0 := by
    show s.level + 1 ≠ 0
    intro e; have := congrArg UInt32.toNat e; rw [UInt32.toNat_add] at this; simp at this; omega
  have e : s.internalAssume lit = (({ s with level := s.level + 1 } : Solver).pushFrame lit).assign
      (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing ({ s with level := s.level + 1 } : Solver).level
      false lit DECISION_REASON := rfl
  rw [e, assign_eq]
  split
  · rename_i hk; exact absurd (beq_iff_eq.mp hk) hk0
  have hsz : (({ s with level := s.level + 1 } : Solver).pushFrame lit).Sizes := hs.core.sizes
  have hx' : (({ s with level := s.level + 1 } : Solver).pushFrame lit).ValidLit lit := hx
  refine ⟨(assign_isTrue hsz hx' lit).mpr (Or.inl rfl), ?_⟩
  rw [assign_lvl hsz hx' lit, ite_eq_left rfl]
  show (s.level + 1).toNat = s.level.toNat + 1
  rw [UInt32.toNat_add]; simp; omega

/-- Assuming a literal on a propagated trail keeps the trail in order. -/
theorem internalAssume_lvlExact {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s)
    (hp : s.propagate = s.trailL.length) {lit : Lit} (hx : s.ValidLit lit)
    (hun : ¬ s.IsTrue lit ∧ ¬ s.IsFalse lit) (hE : LvlExact s) : LvlExact (s.internalAssume lit) := by
  have hsmall := hs.level_small
  have hL := hs.levelOK
  have hk0 : ({ s with level := s.level + 1 } : Solver).level ≠ 0 := by
    show s.level + 1 ≠ 0
    intro e; have := congrArg UInt32.toNat e; rw [UInt32.toNat_add] at this; simp at this; omega
  have hkN : (s.level + 1).toNat = s.level.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
  have e : s.internalAssume lit = (({ s with level := s.level + 1 } : Solver).pushFrame lit).withAssign
      (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing (s.level + 1) false lit
      DECISION_REASON := by
    show (({ s with level := s.level + 1 } : Solver).pushFrame lit).assign
      (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing ({ s with level := s.level + 1 } : Solver).level
      false lit DECISION_REASON = _
    rw [assign_eq, ite_eq_right (by simpa using hk0)]
  rw [e]
  have hsz : (({ s with level := s.level + 1 } : Solver).pushFrame lit).Sizes := hs.core.sizes
  have hx' : (({ s with level := s.level + 1 } : Solver).pushFrame lit).ValidLit lit := hx
  have hT : s.asg.trail.size < 2 ^ 32 := trail_size_lt hs.core hs.rsizes
  have hft : ((({ s with level := s.level + 1 } : Solver).pushFrame lit).withAssign
      (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing (s.level + 1) false lit
      DECISION_REASON).framesL = s.framesL ++ [s.asg.trail.size] :=
    framesL_pushFrame ({ s with level := s.level + 1 } : Solver) lit hL.frames0 hT
  have htr : ((({ s with level := s.level + 1 } : Solver).pushFrame lit).withAssign
      (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing (s.level + 1) false lit
      DECISION_REASON).trailL = s.trailL ++ [lit] := assign_trailL
  have hlv : ∀ l, ((({ s with level := s.level + 1 } : Solver).pushFrame lit).withAssign
      (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing (s.level + 1) false lit
      DECISION_REASON).lvl l = if IDX l = IDX lit then (s.level + 1).toNat else s.lvl l :=
    fun l => assign_lvl hsz hx' l
  generalize (({ s with level := s.level + 1 } : Solver).pushFrame lit).withAssign
      (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing (s.level + 1) false lit
      DECISION_REASON = t at hft htr hlv
  intro p l hl
  unfold pushLevel; rw [hft, List.countP_append]
  rw [htr] at hl
  rw [hlv]
  by_cases hpl : p < s.trailL.length
  · rw [List.getElem?_append_left hpl] at hl
    have hlt : s.IsTrue l := hs.core.trailTrue l (List.mem_of_getElem? hl)
    have hne : IDX l ≠ IDX lit := by
      intro e
      rcases (IDX_eq_iff l lit).mp e with e | e
      · subst e; exact hun.1 hlt
      · subst e
        have := (hs.core.valCons (NOT lit)).1.mp hlt
        rw [NOT_NOT] at this; exact hun.2 this
    rw [ite_eq_right_iff.mpr (fun e => absurd e hne)]
    have h0 : [s.asg.trail.size].countP (· ≤ p) = 0 := by
      have := length_trailL s; simp; omega
    rw [h0, Nat.add_zero]; exact hE p l hl
  · have hlen := (List.getElem?_eq_some_iff.mp hl).1
    simp only [List.length_append, List.length_singleton] at hlen
    have hpe : p = s.trailL.length := by omega
    subst hpe
    rw [List.getElem?_append_right (Nat.le_refl _)] at hl
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hl
    subst hl
    rw [ite_eq_left rfl, hkN]
    have h1 : s.framesL.countP (· ≤ s.trailL.length) = s.level.toNat := by
      rw [List.countP_eq_length.mpr, hL.len]
      intro f hf; have := hL.framesLe f hf; simp; omega
    have h2 : [s.asg.trail.size].countP (· ≤ s.trailL.length) = 1 := by
      simp [length_trailL]
    rw [h1, h2]; exact Nat.le_refl _

/-- `kissat_internal_assume` on a lucky state. -/
theorem luckyAssume_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) (hI : LuckyI s)
    {lit : Lit} (hx : s.ValidLit lit) (hun : ¬ s.IsTrue lit ∧ ¬ s.IsFalse lit)
    (hN : nvF s.flags s.asg (IDX lit).toNat = false) :
    SearchInv Φ (s.internalAssume lit) ∧ IMono s (s.internalAssume lit) ∧
    (s.internalAssume lit).vars = s.vars ∧ (s.internalAssume lit).level = s.level + 1 ∧
    (s.internalAssume lit).inconsistent = s.inconsistent ∧ (s.internalAssume lit).options = s.options ∧
    (s.internalAssume lit).stable = s.stable ∧ LvlExact (s.internalAssume lit) ∧
    (s.internalAssume lit).IsTrue lit ∧ (s.internalAssume lit).lvl lit = s.level.toNat + 1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := internalAssume_spec h hI.1 hx hun hN
  exact ⟨a1, a2, a3, a4, a5, a6, a7, internalAssume_lvlExact h.inv hI.1 hx hun hI.2,
    internalAssume_true h.inv hx⟩

/-- Probing propagation keeps the trail in order. -/
theorem probingProp_lvlExact {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) (hE : LvlExact s) :
    LvlExact (s.probingPropagateG none true).1 := by
  obtain ⟨_, e2, _, _⟩ := probingPropagate_sf s
  exact lvlExact_of (searchPropagate_lvlExact h.inv h.invS hE) (by rw [e2.same.asg]) e2.same.frameTrail
    (Or.inl (by unfold trailL; rw [e2.same.asg]))

/-- Backtracking an in-order trail keeps no literal, so the trail is propagated. -/
theorem backtrackConflict_luckyI {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (hA : AStepPre Φ s c)
    (hW : WiAll s) {nl : UInt32} (hlt : nl < s.level) (hE : LvlExact s) : LuckyI (s.backtrackWithoutUpdatingPhases nl) := by
  have hcp := hA.cpre
  obtain ⟨P, hPle, hPinv⟩ := hW
  have hL := hcp.inv.levelOK
  have hk : nl.toNat < s.framesL.length := by rw [hL.len]; exact UInt32.lt_iff_toNat_lt.mp hlt
  obtain ⟨_, _, b3, _, b5⟩ := backtrack_specA hcp.inv hcp.stale hlt (P := P) hPinv (hPle _ (List.getElem_mem _))
  generalize s.backtrackWithoutUpdatingPhases nl = t at b3 b5
  have hN : s.framesL[nl.toNat] ≤ s.trailL.length :=
    Nat.le_trans (hL.framesLe _ (List.getElem_mem _)) hL.propLe
  -- the trail positions from the start of level `nl + 1` on have push level above `nl`
  have hge : ∀ q, s.framesL[nl.toNat] ≤ q → nl.toNat + 1 ≤ s.pushLevel q := by
    intro q hq
    unfold pushLevel
    have e1 : s.framesL.take (nl.toNat + 1) = s.framesL.take nl.toNat ++ [s.framesL[nl.toNat]] :=
      List.take_succ_eq_append_getElem hk
    have h1 := (List.take_sublist (nl.toNat + 1) s.framesL).countP_le (p := (· ≤ q))
    rw [e1, List.countP_append, countP_take_sorted _ _ _ hL.sorted hk hq] at h1
    simp [hq] at h1
    omega
  obtain ⟨K, hK, hKm⟩ := b5.trailK
  have hK0 : K = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨hxd, hxl⟩ := hKm x hx
    rw [b3] at hxd
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hxd
    rw [List.getElem?_drop] at hj
    have h1 := hE _ _ hj
    have h2 := hge (s.framesL[nl.toNat] + j) (Nat.le_add_right _ _)
    omega
  rw [hK0, List.append_nil, b3] at hK
  have hlen : t.trailL.length = s.framesL[nl.toNat] := by rw [hK]; simp; omega
  refine ⟨by rw [b3, hlen], ?_⟩
  intro p l hl
  have hp : p < s.framesL[nl.toNat] := by have := (List.getElem?_eq_some_iff.mp hl).1; omega
  rw [hK, List.getElem?_take, ite_eq_left hp] at hl
  have e1 : t.framesL = s.framesL.take nl.toNat := by
    unfold framesL; rw [b5.frameT, U32Vec.view_shrink, List.drop_take, List.map_take]; simp
  have e2 : t.lvl l = s.lvl l := by unfold lvl; rw [b5.aLevel]
  have h3 : t.pushLevel p ≤ s.pushLevel p := by
    unfold pushLevel; rw [e1]; exact (List.take_sublist _ _).countP_le
  rw [e2]; exact Nat.le_trans h3 (hE p l hl)

/-- The outcome of one lucky step. -/
def LStepOut (Φ : (Nat → Bool) → Prop) (s : Solver) (r : Option UInt32 × Solver) : Prop :=
  (r.1 = none → SearchInv Φ r.2 ∧ IrrMonoI s r.2 ∧ LuckyI r.2) ∧
  (r.1 = some 20 → ¬ ∃ β, Φ β) ∧ (∀ x, r.1 = some x → x = 0 ∨ x = 20) ∧
  (r.1 = some 0 → SearchInv Φ r.2 ∧ IrrMonoI s r.2 ∧ LuckyI r.2 ∧ r.2.level = 0)

theorem LStepOut.none {Φ : (Nat → Bool) → Prop} {s t : Solver} (h : SearchInv Φ t)
    (m : IrrMonoI s t) (hI : LuckyI t) : LStepOut Φ s (none, t) :=
  ⟨fun _ => ⟨h, m, hI⟩, fun e => by simp at e, fun _ e => by simp at e, fun e => by simp at e⟩

theorem LStepOut.zeroI {Φ : (Nat → Bool) → Prop} {s t : Solver} (h : SearchInv Φ t) (m : IrrMonoI s t)
    (hI : LuckyI t) (h0 : t.level = 0) : LStepOut Φ s (some 0, t) :=
  ⟨fun e => by simp at e, fun e => by simp at e, fun x e => by simp at e; exact Or.inl e.symm,
    fun _ => ⟨h, m, hI, h0⟩⟩

theorem LStepOut.twenty {Φ : (Nat → Bool) → Prop} {s t : Solver} (h : ¬ ∃ β, Φ β) : LStepOut Φ s (some 20, t) :=
  ⟨fun e => by simp at e, fun _ => h, fun x e => by simp at e; exact Or.inr e.symm, fun e => by simp at e⟩

theorem LStepOut.trans_left {Φ : (Nat → Bool) → Prop} {s t : Solver} {r : Option UInt32 × Solver}
    (m : IrrMonoI s t) (h : LStepOut Φ t r) : LStepOut Φ s r :=
  ⟨fun e => by obtain ⟨x, z, y⟩ := h.1 e; exact ⟨x, m.trans z, y⟩, h.2.1, h.2.2.1, fun e => by
    obtain ⟨x, y, z⟩ := h.2.2.2 e; exact ⟨x, m.trans y, z⟩⟩

theorem notPorted_flagged (s : Solver) : Flagged { s with notPorted := true } := Or.inr (Or.inr rfl)

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-- Backtracking below the level of a conflict. -/
theorem backtrackConflict_spec {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (hA : AStepPre Φ s c) (hW : WiAll s)
    (hinc : s.inconsistent = true → ¬ ∃ β, Φ β) (himp : ImportOK s)
    (hmk : MarksClean s) (hll : LLOK s) (hact : ActInv s) (hx : XInv s) (hcap : CapS s)
    {nl : UInt32} (hlt : nl < s.level) :
    SearchInv Φ (s.backtrackWithoutUpdatingPhases nl) ∧ IMono s (s.backtrackWithoutUpdatingPhases nl) ∧
    (s.backtrackWithoutUpdatingPhases nl).level = nl ∧ (s.backtrackWithoutUpdatingPhases nl).vars = s.vars ∧
    (s.backtrackWithoutUpdatingPhases nl).inconsistent = s.inconsistent ∧
    (s.backtrackWithoutUpdatingPhases nl).options = s.options ∧
    (s.backtrackWithoutUpdatingPhases nl).stable = s.stable := by
  have hcp := hA.cpre
  obtain ⟨P, hPle, hPinv⟩ := hW
  obtain ⟨b1, b2, _, b4, b5⟩ := backtrack_specA hcp.inv hcp.stale hlt (P := P) hPinv
    (hPle _ (List.getElem_mem _))
  have ba := backtrack_anaSide s nl
  have bx := backtrack_auxSide s nl
  have by' := backtrack_xSide s nl
  have bst := stable_of_pk (backtrackWithoutUpdatingPhases_pk s nl)
  have bz := backtrackWUP_sz s nl
  generalize s.backtrackWithoutUpdatingPhases nl = t at b1 b2 b4 b5 ba bx by' bst bz ⊢
  have hcl : t.clause = s.clause := by have := ba; simp only [anaSide, Prod.mk.injEq] at this; exact this.1
  have hflg : Flg t = Flg s := flg_of_anaSide ba
  refine ⟨⟨b1, b4, fun i b hb => ?_, by rw [hcl]; exact hA.clauseEmpty,
    fun e => hinc (by rw [← Flg.inconsistent hflg]; exact e), by rw [Flg.watching hflg]; exact hcp.watching,
    himp.flg hflg, hmk.congr (auxSide_marks bx) (Flg.vars hflg),
    hll.congr (auxSide_ll bx) (by unfold refsL; rw [auxSide_arena bx]), b5.actInv (ukey_of_sides ba bx) hact,
    hx.congr (auxSide_arena bx) (xSide_watches by') (xSide_li by'), by rw [anaSide_levels ba]; exact hA.levelsEmpty, by rw [anaSide_shrinkable ba]; exact hA.shrinkEmpty, by rw [anaSide_analyzed ba]; exact hA.anaEmpty,
    hcap.mono bz (Flg.vars hflg)⟩,
    IMono.of b5.irrMono hflg, b2, b5.vars,
    Flg.inconsistent hflg, Flg.options hflg, bst⟩
  unfold abit abits; rw [b5.aBits]; exact hA.clean i b hb

/-- A literal true above the root level has an active variable. -/
theorem act_of_true {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInvA Φ s) (ha : ActInv s) {x : Lit}
    (ht : s.IsTrue x) (hl : 0 < s.lvl x) : actF s.flags (IDX x).toNat = true := by
  have hf : s.IsFalse (NOT x) := (hs.core.valCons x).1.mp ht
  have := act_of_false ha.core hs.core (validLit_not (hs.rsizes.valid ht)) hf (by rw [hs.core.lvlVar]; exact hl)
  rwa [IDX_NOT] at this

theorem probingProp_persist {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) :
    ∀ l, s.IsTrue l → (s.probingPropagateG none true).1.IsTrue l ∧
      (s.probingPropagateG none true).1.lvl l = s.lvl l := by
  obtain ⟨_, e2, _, _⟩ := probingPropagate_sf s
  have sp := searchPropagate_spec h.inv h.invS
  intro l hl
  obtain ⟨a, b⟩ := sp.db.persist l hl
  refine ⟨?_, ?_⟩
  · unfold IsTrue at a ⊢; rw [e2.same.asg]; exact a
  · unfold lvl at b ⊢; rw [e2.same.asg]; exact b

theorem probingPropagate_level {Φ : (Nat → Bool) → Prop} {u : Solver} (h : SearchInv Φ u) :
    (u.probingPropagateG none true).1.level = u.level :=
  ((probingPropagate_sf u).2.1.same.level).trans (searchPropagate_spec h.inv h.invS).level

theorem probingProp_irrMonoI {Φ : (Nat → Bool) → Prop} {u : Solver} (h : SearchInv Φ u)
    (hl : u.level ≠ 0 ∨ (u.probingPropagateG none true).2 = none) :
    IrrMonoI u (u.probingPropagateG none true).1 := by
  obtain ⟨e1, e2, _, _⟩ := probingPropagate_sf u
  obtain ⟨_, _, _, _, q5, q6⟩ := searchPropagate_side h.inv h.invS
  have hlev := probingPropagate_level h
  refine ⟨(probingProp_spec h).1, fun hc => ?_, e2.same.options.trans (searchPropagate_spec h.inv h.invS).options,
    stable_of_pk (probingPropagate_pk u none true), congrArg Prod.snd (probingPropagate_lkey u none true),
    probingProp_stop u none true⟩
  rw [Flg.inconsistent e2.flg]
  rcases hl with hl | hn
  · cases e : u.searchPropagateG.1.inconsistent
    · rfl
    · rcases q6 e with e' | e'
      · rw [hc] at e'; exact absurd e' (by simp)
      · exfalso; apply hl; rw [← hlev, (probingPropagate_sf u).2.1.same.level]; exact e'
  · rw [q5 (by rw [← e1]; exact hn)]; exact hc

theorem level_succ_pos {Φ : (Nat → Bool) → Prop} {t : Solver} (h : SInv Φ t) : (0 : UInt32) < t.level + 1 := by
  have := h.level_small
  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add]; simp; omega

theorem spTail_trailL (saved : Nat) (c : Option CRef) (s : Solver) (h0 : s.level ≠ 0) :
    (spTail saved c s).1.trailL = s.trailL := by
  unfold spTail updateConflictsAndTrail
  cases c <;> dsimp only <;> (repeat' split) <;> simp_all [flushTrail, trailL, updateSearchPropagationStatistics]

/-- Search propagation above the root level extends the trail. -/
theorem searchPropagate_trailExt {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s)
    (hinv : ∀ c, s.InDB c → s.InvS c) (h0 : s.level ≠ 0) :
    ∃ ext, s.searchPropagateG.1.trailL = s.trailL ++ ext := by
  rw [searchPropagate_eq]
  have hs1 : SInv Φ { s with ticks := 0 } :=
    Same.sinv (t := { s with ticks := 0 }) (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hs
  have L := searchPropagateLoop_spec (Φ := Φ) s.vars.toNat { s with ticks := 0 } s.propagate hs1 rfl
    (Nat.le_refl _) hs.levelOK.propLe hinv
  generalize searchPropagateLoopG s.vars.toNat { s with ticks := 0 } s.propagate = r at L
  obtain ⟨s2, conflict, i⟩ := r
  obtain ⟨-, hfr, -, -, -, ⟨ext, hext⟩, -⟩ := L
  rw [searchPropFinish_eq, spTail_trailL _ _ _ (by show s2.level ≠ 0; rw [hfr.level]; exact h0)]
  exact ⟨ext, hext⟩

/-! ### Lucky assignments are complete

C answers `SAT` after the lucky phases without checking that every variable is assigned. Each step
of the phases assigns the variable of its import or skips it as inactive or assigned, and no step
activates a variable or unassigns one assigned before the step (`LStepDone`). The import map
covers the active variables (`ExportOK`, `ElimLink`), so all variables are assigned when a phase
succeeds (`unassigned_zero_of`). A failed literal gets assigned by its analysis, since ROW
excludes a forced literal on decision level one (`analyze_level1E`). -/

/-- Variable `v` is assigned (one of its literals is true) or never activated. -/
def DoneV (s : Solver) (v : Nat) : Prop :=
  (∃ l, (IDX l).toNat = v ∧ s.IsTrue l) ∨ nvF s.flags s.asg v = true

/-- Variable `v` is assigned on a level at most `k`, or never activated. -/
def DoneAt (s : Solver) (k v : Nat) : Prop :=
  (∃ l, (IDX l).toNat = v ∧ s.IsTrue l ∧ s.lvl l ≤ k) ∨ nvF s.flags s.asg v = true

theorem DoneV.at {s : Solver} (hL : s.LevelOK) {v : Nat} (h : DoneV s v) : DoneAt s s.level.toNat v := by
  rcases h with ⟨l, e, ht⟩ | h
  · exact Or.inl ⟨l, e, ht, hL.trueLe l ht⟩
  · exact Or.inr h

theorem DoneAt.to {s t : Solver} {k v : Nat} (hT : ∀ l, s.IsTrue l → s.lvl l ≤ k → t.IsTrue l)
    (hN : nvF s.flags s.asg v = true → nvF t.flags t.asg v = true) (h : DoneAt s k v) : DoneV t v := by
  rcases h with ⟨l, e, ht, hl⟩ | h
  · exact Or.inl ⟨l, e, hT l ht hl⟩
  · exact Or.inr (hN h)

theorem DoneAt.toAt {s t : Solver} {k v : Nat} (hT : ∀ l, s.IsTrue l → t.IsTrue l ∧ t.lvl l = s.lvl l)
    (hN : nvF s.flags s.asg v = true → nvF t.flags t.asg v = true) (h : DoneAt s k v) : DoneAt t k v := by
  rcases h with ⟨l, e, ht, hl⟩ | h
  · obtain ⟨a, b⟩ := hT l ht; exact Or.inl ⟨l, e, a, by rw [b]; exact hl⟩
  · exact Or.inr (hN h)

theorem DoneV.to {s t : Solver} {v : Nat} (hT : ∀ l, s.IsTrue l → t.IsTrue l)
    (hN : nvF s.flags s.asg v = true → nvF t.flags t.asg v = true) (h : DoneV s v) : DoneV t v := by
  rcases h with ⟨l, e, ht⟩ | h
  · exact Or.inl ⟨l, e, hT l ht⟩
  · exact Or.inr (hN h)

theorem nvF_of_nsame {f f' : U32Vec} {a a' : Asg} {n v : Nat} (h : NSame f a f' a' n) (hv : v < n)
    (hn : nvF f a v = true) : nvF f' a' v = true := by rw [h v hv]; exact hn

theorem doneV_lit {s : Solver} {x : Lit} (ht : s.IsTrue x) : DoneV s (IDX x).toNat := Or.inl ⟨x, rfl, ht⟩

theorem doneV_of_assigned {s : Solver} (hc : s.Core) {x : Lit} (h : s.IsTrue x ∨ s.IsFalse x) :
    DoneV s (IDX x).toNat := by
  rcases h with ht | hf
  · exact doneV_lit ht
  · have := doneV_lit (s := s) (x := NOT x) ((hc.valCons (NOT x)).1.mpr (by rw [NOT_NOT]; exact hf))
    rw [IDX_NOT] at this; exact this

theorem assigned_of_value {s : Solver} (hc : s.Core) {x : Lit} (h : (s.value x != 0) = true) :
    s.IsTrue x ∨ s.IsFalse x := by
  rcases hc.domain x.toNat with e | e | e
  · exfalso; unfold value at h; rw [e] at h; simp at h
  · exact Or.inl e
  · exact Or.inr e

theorem doneV_of_inactive {s : Solver} (hc : s.Core) {x : Lit} (h : actF s.flags (IDX x).toNat = false) :
    DoneV s (IDX x).toNat := by
  cases ha : asgF s.asg (IDX x).toNat
  · right; unfold nvF; rw [h, ha]; rfl
  · apply doneV_of_assigned hc
    refine Classical.byContradiction fun hn => ?_
    have := asgF_of_unassigned hc ⟨fun ht => hn (Or.inl ht), fun hf => hn (Or.inr hf)⟩
    rw [ha] at this; exact absurd this (by decide)

theorem asgF_of_trueL {s : Solver} (hc : s.Core) {x : Lit} (ht : s.IsTrue x) : asgF s.asg (IDX x).toNat = true := by
  have := asgF_of_false hc ((hc.valCons x).1.mp ht); rw [IDX_NOT] at this; exact this

/-- With every variable done, all variables are assigned. -/
theorem unassigned_zero_of_done {s : Solver} (ha : ActF s.flags s.asg s.vars.toNat) (hc : s.Core)
    (hD : ∀ v, v < s.vars.toNat → DoneV s v) : s.asg.unassigned = 0 := by
  refine Classical.byContradiction fun hu => ?_
  obtain ⟨v, hv, hact, hasg⟩ := ha.exists_active hu
  rcases hD v hv with ⟨l, e, ht⟩ | hn
  · have := asgF_of_trueL hc ht; rw [e, hasg] at this; exact absurd this (by decide)
  · unfold nvF at hn; rw [hact] at hn; simp at hn

/-- With the variable of every imported external variable done, all variables are assigned: an
  active variable is not eliminated, so it is imported (`ElimLink`, `ExportOK`). -/
theorem unassigned_zero_of {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s)
    (hD : ∀ e, e < s.importLit.size → s.Imported e → DoneV s (IDX (s.importLit.get! e)).toNat) :
    s.asg.unassigned = 0 := by
  refine unassigned_zero_of_done h.act.core h.inv.core fun v hv => ?_
  have hv' : (IDX (LIT (UInt32.ofNat v))).toNat = v := IDX_LIT_ofNat v (by have := h.inv.ws.varsBound; omega)
  cases hact : actF s.flags v
  · have := doneV_of_inactive h.inv.core (x := LIT (UInt32.ofNat v)) (by rw [hv']; exact hact)
    rw [hv'] at this; exact this
  · obtain ⟨hexp, -, -, -, -, hlink⟩ := h.act.units
    have hne : ¬ s.ElimImp (s.exportMap.get! v).toNat := by
      intro hi
      have := (h.act.core.elim v hv ((hlink v hv).mpr hi)).1
      rw [hact] at this; exact absurd this (by decide)
    obtain ⟨himp, hlit⟩ := hexp.live hv hne
    have := hD _ (h.imp.1 _ himp).1 himp
    rw [hlit, hv'] at this; exact this

/-- Assuming an unassigned literal keeps the true literals with their levels and activates no
  variable; it starts a frame at the end of the trail and pushes the literal. -/
theorem internalAssume_keep {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s)
    (ha : ActF s.flags s.asg s.vars.toNat) {lit : Lit} (hx : s.ValidLit lit)
    (hun : ¬ s.IsTrue lit ∧ ¬ s.IsFalse lit) (hN : nvF s.flags s.asg (IDX lit).toNat = false) :
    (∀ l, s.IsTrue l → (s.internalAssume lit).IsTrue l ∧ (s.internalAssume lit).lvl l = s.lvl l) ∧
    NSame s.flags s.asg (s.internalAssume lit).flags (s.internalAssume lit).asg s.vars.toNat ∧
    (s.internalAssume lit).framesL = s.framesL ++ [s.trailL.length] ∧
    (s.internalAssume lit).trailL = s.trailL ++ [lit] := by
  have hNS : NSame s.flags s.asg (s.internalAssume lit).flags (s.internalAssume lit).asg s.vars.toNat :=
    (actF_solverAssign (W := (({ s with level := s.level + 1 } : Solver).pushFrame lit)) ha
      (core_congr (v := s) rfl rfl hs.core) hx hun hN _ _ _ _).2
  have hsmall := hs.level_small
  have hL := hs.levelOK
  have hk0 : ({ s with level := s.level + 1 } : Solver).level ≠ 0 := by
    show s.level + 1 ≠ 0
    intro e; have := congrArg UInt32.toNat e; rw [UInt32.toNat_add] at this; simp at this; omega
  have e : s.internalAssume lit = (({ s with level := s.level + 1 } : Solver).pushFrame lit).withAssign
      (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing (s.level + 1) false lit
      DECISION_REASON := by
    show (({ s with level := s.level + 1 } : Solver).pushFrame lit).assign
      (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing ({ s with level := s.level + 1 } : Solver).level
      false lit DECISION_REASON = _
    rw [assign_eq, ite_eq_right (by simpa using hk0)]
  have hsz : (({ s with level := s.level + 1 } : Solver).pushFrame lit).Sizes := hs.core.sizes
  have hx' : (({ s with level := s.level + 1 } : Solver).pushFrame lit).ValidLit lit := hx
  have hT : s.asg.trail.size < 2 ^ 32 := trail_size_lt hs.core hs.rsizes
  refine ⟨fun l hl => ?_, hNS, ?_, ?_⟩
  · rw [e]
    have hne : IDX l ≠ IDX lit := by
      intro e'
      rcases (IDX_eq_iff l lit).mp e' with e' | e'
      · subst e'; exact hun.1 hl
      · subst e'
        have := (hs.core.valCons (NOT lit)).1.mp hl
        rw [NOT_NOT] at this; exact hun.2 this
    refine ⟨(assign_isTrue hsz hx' l).mpr (Or.inr ⟨fun e' => ?_, hl⟩), ?_⟩
    · subst e'
      have := (hs.core.valCons (NOT lit)).1.mp hl
      rw [NOT_NOT] at this; exact hun.2 this
    · rw [assign_lvl hsz hx' l, ite_eq_right_iff.mpr (fun e => absurd e hne)]; rfl
  · rw [e]
    have h1 : ((({ s with level := s.level + 1 } : Solver).pushFrame lit).withAssign
        (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing (s.level + 1) false lit
        DECISION_REASON).framesL = s.framesL ++ [s.asg.trail.size] :=
      framesL_pushFrame ({ s with level := s.level + 1 } : Solver) lit hL.frames0 hT
    rw [h1, length_trailL]
  · rw [e]; exact assign_trailL

/-- Probing propagation activates no variable and keeps the variables and the frames. -/
theorem probingProp_keep {Φ : (Nat → Bool) → Prop} {u : Solver} (h : SearchInv Φ u) :
    NSame u.flags u.asg (u.probingPropagateG none true).1.flags (u.probingPropagateG none true).1.asg u.vars.toNat ∧
    (u.probingPropagateG none true).1.vars = u.vars ∧
    (u.probingPropagateG none true).1.framesL = u.framesL := by
  obtain ⟨_, e2, _, _⟩ := probingPropagate_sf u
  have sp := searchPropagate_spec h.inv h.invS
  have hN := (sp.act h.act.db h.act.core h.act.dec h.act.units).2.1
  refine ⟨fun v hv => ?_, by rw [e2.same.vars, sp.vars], ?_⟩
  · unfold nvF asgF; rw [e2.act, e2.same.asg]; exact hN v hv
  · unfold framesL; rw [e2.same.frameTrail, sp.frameTrail]

/-- Probing propagation above the root level extends the trail. -/
theorem probingProp_trailExt {Φ : (Nat → Bool) → Prop} {u : Solver} (h : SearchInv Φ u) (h0 : u.level ≠ 0) :
    ∃ ext, (u.probingPropagateG none true).1.trailL = u.trailL ++ ext := by
  obtain ⟨_, e2, _, _⟩ := probingPropagate_sf u
  obtain ⟨ext, hext⟩ := searchPropagate_trailExt h.inv h.invS h0
  exact ⟨ext, by unfold trailL at hext ⊢; rw [e2.same.asg]; exact hext⟩

/-- The none-outcome of a conflict branch of a lucky step from the conflict state `s`, for the
  assumed literal `lit`: the variables stay, the variables done on level at most `k` stay done,
  and the variable of `lit` is assigned. -/
def LDone (s : Solver) (k : Nat) (lit : Lit) (t : Solver) : Prop :=
  t.vars = s.vars ∧ (∀ v, v < s.vars.toNat → DoneAt s k v → DoneV t v) ∧ DoneV t (IDX lit).toNat

/-- The none-outcome of a lucky step on import `eidx`: the variables stay, done variables stay
  done, and the variable of an imported `eidx` is done. -/
def LStepDone (s : Solver) (eidx : Nat) (t : Solver) : Prop :=
  t.vars = s.vars ∧ (∀ v, v < s.vars.toNat → DoneV s v → DoneV t v) ∧
    (s.Imported eidx → DoneV t (IDX (s.importLit.get! eidx)).toNat)

theorem luckyFlip_spec {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (hA : AStepPre Φ s c) (hW : WiAll s)
    (hinc : s.inconsistent = true → ¬ ∃ β, Φ β) (himp : ImportOK s)
    (hmk : MarksClean s) (hll : LLOK s) (hact : ActInv s) (hx : XInv s) (hcap : CapS s)
    (hl : 1 < s.level) (first : Lit) (hfa : actF s.flags (IDX first).toNat = true)
    (hE : LvlExact s) (hft : s.IsTrue first) (hfl : s.lvl first = s.level.toNat) :
    LStepOut Φ s (s.luckyFlipP first) ∧
      ((s.luckyFlipP first).1 = none → LDone s (s.level.toNat - 1) first (s.luckyFlipP first).2) := by
  unfold luckyFlipP
  dsimp only
  have hl' : 1 < s.level.toNat := by have := UInt32.lt_iff_toNat_lt.mp hl; simpa using this
  have hlt : s.level - 1 < s.level := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]
    simp; omega
  have hlt1 : (s.level - 1).toNat = s.level.toNat - 1 := by
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]; simp
  have hI := backtrackConflict_luckyI hA hW hlt hE
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := backtrackConflict_spec hA hW hinc himp hmk hll hact hx hcap hlt
  have hvf : s.ValidLit first := hA.cpre.inv.rsizes.valid hft
  obtain ⟨P, hPle, hPinv⟩ := hW
  obtain ⟨_, _, _, _, b5⟩ := backtrack_specA hA.cpre.inv hA.cpre.stale hlt (P := P) hPinv
    (hPle _ (List.getElem_mem _))
  have hflg : (s.backtrackWithoutUpdatingPhases (s.level - 1)).flags = s.flags := b5.flags
  have hlvt : (s.backtrackWithoutUpdatingPhases (s.level - 1)).lvl first = s.lvl first := by
    unfold lvl; rw [b5.aLevel]
  have hkeep : ∀ l, s.IsTrue l → s.lvl l ≤ s.level.toNat - 1 →
      (s.backtrackWithoutUpdatingPhases (s.level - 1)).IsTrue l :=
    fun l h1 h2 => b5.keep l h1 (by rw [hlt1]; exact h2)
  have hNt : NSame s.flags s.asg (s.backtrackWithoutUpdatingPhases (s.level - 1)).flags
      (s.backtrackWithoutUpdatingPhases (s.level - 1)).asg s.vars.toNat := by
    rw [hflg]; exact (b5.act s.flags hact.core).2
  have tF := backtrack_fr s (s.level - 1)
  have tS := backtrack_stop s (s.level - 1)
  generalize s.backtrackWithoutUpdatingPhases (s.level - 1) = t at t1 t2 t3 t4 t5 t6 t7 hI hflg hlvt hkeep hNt tF tS
  have hxN : t.ValidLit (NOT first) := by unfold ValidLit at hvf ⊢; rw [IDX_NOT, t4]; exact hvf
  have hun : ¬ t.IsTrue (NOT first) ∧ ¬ t.IsFalse (NOT first) := by
    have key : ¬ t.IsTrue first := by
      intro ht; have := t1.inv.levelOK.trueLe _ ht; rw [hlvt, hfl, t3, hlt1] at this; omega
    refine ⟨fun ht => ?_, fun hf => key (by have := (t1.inv.core.valCons first).1.mpr hf; exact this)⟩
    have := t1.inv.levelOK.trueLe _ ht
    rw [t1.inv.core.lvlVar, hlvt, hfl, t3, hlt1] at this; omega
  have hNf : nvF t.flags t.asg (IDX (NOT first)).toNat = false := by
    unfold nvF; rw [IDX_NOT, hflg, hfa]; rfl
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, uE, uT, -⟩ := luckyAssume_spec t1 hI hxN hun hNf
  obtain ⟨uK, uN, -, -⟩ := internalAssume_keep t1.inv t1.act.core hxN hun hNf
  have uF := internalAssume_fr t (NOT first)
  have uS := internalAssume_stop t (NOT first)
  generalize t.internalAssume (NOT first) = u at u1 u2 u3 u4 u5 u6 u7 uE uT uK uN uF uS
  have hu0 : u.level ≠ 0 := by
    have := level_succ_pos t1.inv; rw [← u4] at this; intro e; rw [e] at this; exact absurd this (by decide)
  have mI := probingProp_irrMonoI u1 (Or.inl hu0)
  have vE := probingProp_lvlExact u1 uE
  have vK := probingProp_keep u1
  have vP := probingProp_persist u1
  obtain ⟨m, hn, hc⟩ := probingProp_spec u1
  have hwi := probingProp_wiAll u1
  have hlev := probingPropagate_level u1
  generalize u.probingPropagateG none true = R at m hn hc hwi hlev mI vE vK vP
  obtain ⟨v, d⟩ := R
  have m0 : IrrMonoI s u := (IrrMonoI.of_eq' t2 t5 t6 t7 tF tS).trans (IrrMonoI.of_eq' u2 u5 u6 u7 uF uS)
  cases d with
  | none =>
    obtain ⟨v1, vp⟩ := hn rfl
    refine ⟨LStepOut.none v1 (m0.trans mI) ⟨vp, vE⟩, fun _ => ?_⟩
    obtain ⟨vN, vV, -⟩ := vK
    have hvs : u.vars = s.vars := u3.trans t4
    refine ⟨vV.trans hvs, fun x hx hd => ?_, ?_⟩
    · refine hd.to (fun l h1 h2 => (vP l (uK l (hkeep l h1 h2)).1).1) (fun hnv => ?_)
      exact nvF_of_nsame vN (by rw [hvs]; exact hx) (nvF_of_nsame uN (by rw [t4]; exact hx) (nvF_of_nsame hNt hx hnv))
    · have := doneV_lit (vP _ uT).1; rw [IDX_NOT] at this; exact this
  | some d =>
    obtain ⟨a, ai, aim, amk, all, aac, ax, acp⟩ := hc d rfl
    have hv0 : (0 : UInt32) < v.level := by rw [hlev, u4]; exact level_succ_pos t1.inv
    obtain ⟨w1, w2, w3, _, w5, w6, w7⟩ := backtrackConflict_spec a (hwi d rfl) ai aim amk all aac ax acp hv0
    exact ⟨LStepOut.zeroI w1 ((m0.trans mI).trans (IrrMonoI.of_eq' w2 w5 w6 w7 (backtrack_fr _ _) (backtrack_stop _ _)))
      (backtrackConflict_luckyI a (hwi d rfl) hv0 vE) w3, fun e => by simp at e⟩

theorem luckyFailedRoot_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) (h0 : s.level = 0) :
    LStepOut Φ s s.luckyFailedRootP ∧ (s.luckyFailedRootP.1 = none → s.luckyFailedRootP.2.vars = s.vars ∧
      NSame s.flags s.asg s.luckyFailedRootP.2.flags s.luckyFailedRootP.2.asg s.vars.toNat ∧
      ∀ l, s.IsTrue l → s.luckyFailedRootP.2.IsTrue l) := by
  unfold luckyFailedRootP
  obtain ⟨m, hn, hc⟩ := probingProp_spec h
  have mI : (s.probingPropagateG none true).2 = none → IrrMonoI s (s.probingPropagateG none true).1 :=
    fun e => probingProp_irrMonoI h (Or.inr e)
  have hlev := probingPropagate_level h
  have hinc : ∀ d, (s.probingPropagateG none true).2 = some d → (s.probingPropagateG none true).1.inconsistent = true := by
    intro d hd
    obtain ⟨e1, e2, _, _⟩ := probingPropagate_sf s
    have sp := searchPropagate_spec h.inv h.invS
    rw [e1] at hd
    obtain ⟨-, -, -, -, h5, -⟩ := sp.some d hd
    rw [Flg.inconsistent e2.flg]; exact h5 (by rw [sp.level, h0])
  have vK := probingProp_keep h
  have vP := probingProp_persist h
  generalize s.probingPropagateG none true = R at m hn hc mI hlev hinc vK vP
  obtain ⟨v, d⟩ := R
  cases d with
  | none =>
    obtain ⟨v1, vp⟩ := hn rfl
    exact ⟨LStepOut.none v1 (mI rfl) ⟨vp, lvlExact_level0 v1.inv.levelOK (by rw [hlev, h0])⟩,
      fun _ => ⟨vK.2.1, vK.1, fun l hl => (vP l hl).1⟩⟩
  | some d =>
    obtain ⟨-, ai, -⟩ := hc d rfl
    exact ⟨LStepOut.twenty (ai (hinc d rfl)), fun e => by simp at e⟩

/-- A failed literal on decision level one: the analysis of the consistent unflagged state returns
  `0` without a flag (`analyze_level1_stop`), learns the negated decision of level one and activates
  no variable (`analyze_level1E`), so `luckyFailed` ignores its result as C does. -/
theorem luckyFailed_spec {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (hA : AStepPre Φ s c) (hW : WiAll s)
    (hinc : s.inconsistent = true → ¬ ∃ β, Φ β) (himp : ImportOK s)
    (hmk : MarksClean s) (hll : LLOK s) (hact : ActInv s) (hx : XInv s) (hcap : CapS s) (hl1 : s.level = 1)
    (hE : LvlExact s) (hi : s.inconsistent = false) (hu : Unflagged s) {first : Lit}
    (hd : s.frameDecisionAt 1 = first) :
    LStepOut Φ s (s.luckyFailedP c) ∧ ((s.luckyFailedP c).1 = none → LDone s 0 first (s.luckyFailedP c).2) := by
  unfold luckyFailedP
  obtain ⟨-, -, a3⟩ := searchAnalyze_spec hA hinc himp hmk hll hact hx hcap
  have a0 := analyze_spec hA hinc
  have aL := analyze_level1 hA hl1
  have aE := analyze_level1E hA hW hl1 hE
  have aS := analyze_level1_stop hA hW hl1 hE hi
  generalize s.analyzeP c = A at a0 a3 aL aE aS
  obtain ⟨r, w⟩ := A
  dsimp only at a0 a3 aL aE aS ⊢
  obtain ⟨h0, hS⟩ := aS
  subst h0
  have hwu : Unflagged w := hu.of_stop hS
  rcases a3 rfl with hfl | ⟨w1, w2, w3⟩
  · exact absurd hfl (not_flagged_of hwu)
  obtain ⟨this, hR⟩ := luckyFailedRoot_spec w1 (aL rfl).1
  have co : CleanOut Φ s w := by
    rcases a0.2.2 rfl with e | e | e
    · exact absurd (Or.inl e) (not_flagged_of hwu)
    · exact absurd (Or.inr (Or.inl e)) (not_flagged_of hwu)
    · exact e
  have wv : w.vars = s.vars := Flg.vars co.incons
  have wI : IrrMonoI s w := ⟨w2, fun _ => w3, Flg.options co.incons, co.stable, (aL rfl).2, hS⟩
  obtain ⟨hRT, hNS⟩ := aE rfl
  refine ⟨this.trans_left wI, fun e => ?_⟩
  obtain ⟨rv, rN, rT⟩ := hR e
  refine ⟨rv.trans wv, fun v hv hdv => ?_, ?_⟩
  · refine hdv.to (fun l hl hl0 => rT l (wI.1.mono.roots l ⟨hl, by omega⟩).1) (fun hnv => ?_)
    exact nvF_of_nsame rN (by rw [wv]; exact hv) (nvF_of_nsame (hNS hact) hv hnv)
  · rw [hd] at hRT
    have := doneV_lit (rT _ hRT.1); rw [IDX_NOT] at this; exact this

theorem luckyConflict_spec {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (hA : AStepPre Φ s c) (hW : WiAll s)
    (hinc : s.inconsistent = true → ¬ ∃ β, Φ β) (himp : ImportOK s)
    (hmk : MarksClean s) (hll : LLOK s) (hact : ActInv s) (hx : XInv s) (hcap : CapS s) (first : Lit)
    (hfa : actF s.flags (IDX first).toNat = true) (hE : LvlExact s) (hft : s.IsTrue first)
    (hfl : s.lvl first = s.level.toNat) (hpos : 0 < s.level.toNat)
    (hd : s.level = 1 → s.frameDecisionAt 1 = first) (hi : s.inconsistent = false) (hu : Unflagged s) :
    LStepOut Φ s (s.luckyConflictP first c) ∧
      ((s.luckyConflictP first c).1 = none → LDone s (s.level.toNat - 1) first (s.luckyConflictP first c).2) := by
  unfold luckyConflictP
  split
  · exact luckyFlip_spec hA hW hinc himp hmk hll hact hx hcap ‹_› first hfa hE hft hfl
  · rename_i hn
    have h1 : s.level = 1 := by
      apply UInt32.toNat_inj.mp
      have := (not_congr UInt32.lt_iff_toNat_lt).mp hn; simp at this; simp; omega
    have r := luckyFailed_spec hA hW hinc himp hmk hll hact hx hcap h1 hE hi hu (hd h1)
    have e : s.level.toNat - 1 = 0 := by rw [h1]; rfl
    rw [e]; exact r

theorem luckyStep_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) (hI : LuckyI s)
    (hi : s.inconsistent = false) (hu : Unflagged s)
    (eidx : Nat) (fp : Bool) : LStepOut Φ s (s.luckyStepP eidx fp) ∧
      ((s.luckyStepP eidx fp).1 = none → LStepDone s eidx (s.luckyStepP eidx fp).2) := by
  have hself : ∀ v, v < s.vars.toNat → DoneV s v → DoneV s v := fun _ _ h => h
  unfold luckyStepP
  dsimp only
  split
  · rename_i h1
    exact ⟨LStepOut.none h (IrrMonoI.refl _) hI, fun _ => ⟨rfl, hself, fun hi => (hi.1 (by simpa using h1)).elim⟩⟩
  split
  · rename_i h2
    exact ⟨LStepOut.none h (IrrMonoI.refl _) hI, fun _ => ⟨rfl, hself, fun hi => absurd hi.2 (by simpa using h2)⟩⟩
  split
  · rename_i hna
    refine ⟨LStepOut.none h (IrrMonoI.refl _) hI, fun _ => ⟨rfl, hself, fun _ => doneV_of_inactive h.inv.core ?_⟩⟩
    simpa [isActive, varFlags, actF] using hna
  rename_i hna
  split
  · rename_i hval
    exact ⟨LStepOut.none h (IrrMonoI.refl _) hI,
      fun _ => ⟨rfl, hself, fun _ => doneV_of_assigned h.inv.core (assigned_of_value h.inv.core hval)⟩⟩
  rename_i hval
  have hval' : s.value (s.importLit.get! eidx) = 0 := by simpa using hval
  have hidx : IDX (if fp then s.importLit.get! eidx else NOT (s.importLit.get! eidx)) = IDX (s.importLit.get! eidx) := by
    split
    · rfl
    · exact IDX_NOT _
  have hia : actF s.flags (IDX (s.importLit.get! eidx)).toNat = true := by simpa [isActive, varFlags, actF] using hna
  have hvx : s.ValidLit (if fp then s.importLit.get! eidx else NOT (s.importLit.get! eidx)) := by
    unfold ValidLit; rw [hidx]; exact h.act.core.bound _ hia
  have hun := unassigned_of_value h.inv.core hval' fp
  have hN : nvF s.flags s.asg (IDX (if fp then s.importLit.get! eidx else NOT (s.importLit.get! eidx))).toNat = false := by
    unfold nvF; rw [hidx, hia]; rfl
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, uE, uT, uL⟩ := luckyAssume_spec h hI hvx hun hN
  obtain ⟨uK, uN, uFr, uTr⟩ := internalAssume_keep h.inv h.act.core hvx hun hN
  have uF := internalAssume_fr s (if fp then s.importLit.get! eidx else NOT (s.importLit.get! eidx))
  have uS := internalAssume_stop s (if fp then s.importLit.get! eidx else NOT (s.importLit.get! eidx))
  generalize s.internalAssume (if fp then s.importLit.get! eidx else NOT (s.importLit.get! eidx)) = u
    at u1 u2 u3 u4 u5 u6 u7 uE uT uL uF uS uK uN uFr uTr
  have hu0 : u.level ≠ 0 := by
    have := level_succ_pos h.inv; rw [← u4] at this; intro e; rw [e] at this; exact absurd this (by decide)
  have uL' : u.lvl (if fp then s.importLit.get! eidx else NOT (s.importLit.get! eidx)) = u.level.toNat := by
    rw [uL, u4, UInt32.toNat_add]; have := h.inv.level_small; simp; omega
  have mI := probingProp_irrMonoI u1 (Or.inl hu0)
  have vE := probingProp_lvlExact u1 uE
  have hlev := probingPropagate_level u1
  obtain ⟨m, hn, hc⟩ := probingProp_spec u1
  have hpe := probingProp_persist u1 _ uT
  have vP := probingProp_persist u1
  have vK := probingProp_keep u1
  have vX := probingProp_trailExt u1 hu0
  have hwi := probingProp_wiAll u1
  generalize u.probingPropagateG none true = R at m hn hc hwi mI hpe vE hlev vP vK vX
  obtain ⟨v, d⟩ := R
  dsimp only at hlev vP vK vX hpe
  obtain ⟨vN, vV, vFr⟩ := vK
  have hvs : v.vars = s.vars := vV.trans u3
  -- literals true in `s` stay true in `v` with their levels, and no variable is activated
  have hTs : ∀ l, s.IsTrue l → v.IsTrue l ∧ v.lvl l = s.lvl l := fun l hl => by
    obtain ⟨a, b⟩ := uK l hl; obtain ⟨c, d⟩ := vP l a; exact ⟨c, d.trans b⟩
  have hNs : ∀ x, x < s.vars.toNat → nvF s.flags s.asg x = true → nvF v.flags v.asg x = true :=
    fun x hx hnv => nvF_of_nsame vN (by rw [u3]; exact hx) (nvF_of_nsame uN hx hnv)
  have hfirst : DoneV v (IDX (s.importLit.get! eidx)).toNat := by
    have := doneV_lit hpe.1; rw [hidx] at this; exact this
  cases d with
  | none =>
    obtain ⟨v1, vp⟩ := hn rfl
    exact ⟨LStepOut.none v1 ((IrrMonoI.of_eq' u2 u5 u6 u7 uF uS).trans mI) ⟨vp, vE⟩,
      fun _ => ⟨hvs, fun x hx hd => hd.to (fun l hl => (hTs l hl).1) (hNs x hx), fun _ => hfirst⟩⟩
  | some d =>
    obtain ⟨a, ai, aim, amk, all, aac, ax, acp⟩ := hc d rfl
    have hpos : 0 < v.level.toNat := by
      rw [hlev]; have := UInt32.lt_iff_toNat_lt.mp (level_succ_pos h.inv); rw [← u4] at this
      simpa using this
    have hfa := act_of_true a.cpre.inv aac hpe.1 (by rw [hpe.2, uL', ← hlev]; exact hpos)
    -- on decision level one, the assumed literal is the decision of level one
    have hd1 : v.level = 1 → v.frameDecisionAt 1 = (if fp then s.importLit.get! eidx else NOT (s.importLit.get! eidx)) := by
      intro e1
      have hs0 : s.level = 0 := by
        have h2 : (s.level + 1).toNat = 1 := by rw [← u4, ← hlev, e1]; rfl
        rw [UInt32.toNat_add] at h2; have := h.inv.level_small
        apply UInt32.toNat_inj.mp; simp at h2 ⊢; omega
      have hf0 : s.framesL = [] := List.eq_nil_of_length_eq_zero (by rw [h.inv.levelOK.len, hs0]; rfl)
      obtain ⟨ext, hext⟩ := vX
      obtain ⟨f, hf1, hf2, -⟩ := a.cpre.inv.levelOK.dec.2 1 (by omega) (by rw [e1]; decide)
      dsimp only at hf1 hf2
      rw [vFr, uFr, hf0] at hf1
      simp only [List.nil_append, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hf1
      subst hf1
      rw [hext, uTr, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)] at hf2
      simp only [Nat.sub_self, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hf2
      exact hf2.symm
    have M : IrrMonoI s v := (IrrMonoI.of_eq' u2 u5 u6 u7 uF uS).trans mI
    obtain ⟨r1, r2⟩ := luckyConflict_spec a (hwi d rfl) ai aim amk all aac ax acp _ hfa vE hpe.1
      (by rw [hpe.2, uL', hlev]) hpos hd1 (M.2.1 hi) (M.unflagged hu)
    refine ⟨r1.trans_left M, fun e => ?_⟩
    obtain ⟨w1, w2, w3⟩ := r2 e
    have hk : v.level.toNat - 1 = s.level.toNat := by
      rw [hlev, u4, UInt32.toNat_add]; have := h.inv.level_small; simp; omega
    rw [hk] at w2
    refine ⟨w1.trans hvs, fun x hx hd => w2 x (by rw [hvs]; exact hx) ((hd.at h.inv.levelOK).toAt hTs (hNs x hx)), ?_⟩
    intro _; have := w3; rw [hidx] at this; exact this

/-- The outcome of a lucky phase. -/
def LSatOut (Φ : (Nat → Bool) → Prop) (s : Solver) (r : UInt32 × Solver) : Prop :=
  (r.1 = 10 → SearchInv Φ r.2 ∧ IrrMonoI s r.2 ∧ LuckyI r.2 ∧ r.2.asg.unassigned = 0) ∧ (r.1 = 20 → ¬ ∃ β, Φ β) ∧
  (r.1 = 0 → SearchInv Φ r.2 ∧ IrrMonoI s r.2 ∧ LuckyI r.2 ∧ r.2.level = 0) ∧
  (r.1 = 0 ∨ r.1 = 10 ∨ r.1 = 20)

theorem LSatOut.trans_left {Φ : (Nat → Bool) → Prop} {s t : Solver} {r : UInt32 × Solver}
    (m : IrrMonoI s t) (h : LSatOut Φ t r) : LSatOut Φ s r :=
  ⟨fun e => by obtain ⟨x, z, y, u⟩ := h.1 e; exact ⟨x, m.trans z, y, u⟩, h.2.1, fun e => by
    obtain ⟨x, y, z⟩ := h.2.2.1 e; exact ⟨x, m.trans y, z⟩, h.2.2.2⟩

/-- The imports processed by the loop of a lucky phase up to position `k` have done variables. -/
def PD (fw : Bool) (n : Nat) (s : Solver) (k : Nat) : Prop :=
  ∀ j, j < k → s.Imported (if fw then j else n - 1 - j) →
    DoneV s (IDX (s.importLit.get! (if fw then j else n - 1 - j))).toNat

theorem PD.step {Φ : (Nat → Bool) → Prop} {fw : Bool} {n : Nat} {s s' : Solver} {k : Nat} (h : SearchInv Φ s)
    (hP : PD fw n s k) (hm : IMap s' s) (hd : LStepDone s (if fw then k else n - 1 - k) s') :
    PD fw n s' (k + 1) := by
  intro j hj hi
  have hiS : s.Imported (if fw then j else n - 1 - j) := by unfold Imported at hi ⊢; rw [hm.2.1] at hi; exact hi
  rw [hm.1]
  by_cases e : j = k
  · subst e; exact hd.2.2 hiS
  · exact hd.2.1 _ (h.imp.1 _ hiS).2.1 (hP j (by omega) hiS)

theorem PD.all {fw : Bool} {n : Nat} {s : Solver} {k : Nat} (h : PD fw n s k) (hk : n ≤ k) :
    ∀ e, e < n → s.Imported e → DoneV s (IDX (s.importLit.get! e)).toNat := by
  intro e he hi
  cases fw
  · have e' : n - 1 - (n - 1 - e) = e := by omega
    have := h (n - 1 - e) (by omega) (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [e']; exact hi)
    simp only [Bool.false_eq_true, ↓reduceIte] at this; rw [e'] at this; exact this
  · have := h e (by omega) (by simp only [↓reduceIte]; exact hi)
    simp only [↓reduceIte] at this; exact this

/-- The loop of a lucky phase. Every step that continues keeps `LState`, so the state stays
  unflagged and C's loop needs no flag test. -/
theorem luckySatLoop_spec {Φ : (Nat → Bool) → Prop} (fw fp : Bool) (n : Nat) :
    ∀ (s : Solver) (k : Nat), LState Φ s → n = s.importLit.size → PD fw n s k →
      LSatOut Φ s (luckySatLoopP fw fp n s k) := by
  intro s k
  fun_induction luckySatLoopP fw fp n s k with
  | case1 s k hk eidx r s' hst =>
    intro h _ _
    have := (luckyStep_spec h.1 h.2.1 h.2.2.1 h.2.2.2 eidx fp).1
    rw [hst] at this
    obtain ⟨o1, o2, o3, o4⟩ := this
    refine ⟨fun e => ?_, fun e => o2 (by simp at e; simp [e]), fun e => o4 (by simp at e; simp [e]), ?_⟩
    · rcases o3 r rfl with e' | e' <;> rw [e'] at e <;> simp at e
    · rcases o3 r rfl with e' | e'
      · exact Or.inl e'
      · exact Or.inr (Or.inr e')
  | case2 s k hk eidx s' hst ih =>
    intro h hn hP
    have := luckyStep_spec h.1 h.2.1 h.2.2.1 h.2.2.2 eidx fp
    rw [hst] at this
    obtain ⟨h1, m, hI⟩ := this.1.1 rfl
    have hD := this.2 rfl
    exact (ih (h.next h1 m hI) (by rw [m.1.imap.1]; exact hn) (hP.step h.1 m.1.imap hD)).trans_left m
  | case3 s k hk =>
    intro h hn hP
    have hu : s.asg.unassigned = 0 := unassigned_zero_of h.1 (fun e he hi =>
      hP.all (by omega) e (by rw [hn]; exact he) hi)
    exact ⟨fun _ => ⟨h.1, IrrMonoI.refl _, h.2.1, hu⟩, fun e => by simp at e, fun e => by simp at e,
      Or.inr (Or.inl rfl)⟩

/-! ### The uniform assignment (`no_all_negative_clauses` / `no_all_positive_clauses`) -/

/-- Search propagation above the root level keeps the decisions. -/
theorem searchPropagate_decT {Φ : (Nat → Bool) → Prop} {u : Solver} (hs : SInv Φ u)
    (hinv : ∀ c, u.InDB c → u.InvS c) (h0 : u.level ≠ 0) {β : Nat → Bool} (hD : DecT β u) :
    DecT β u.searchPropagateG.1 := by
  have sp := searchPropagate_spec hs hinv
  obtain ⟨ext, hext⟩ := searchPropagate_trailExt hs hinv h0
  have hfr : u.searchPropagateG.1.framesL = u.framesL := by unfold framesL; rw [sp.frameTrail]
  intro L f l hL hLe hf hl
  rw [sp.level] at hLe; rw [hfr] at hf; rw [hext] at hl
  have hflt : f < u.trailL.length := hs.levelOK.framesLt f (List.mem_of_getElem? hf)
  rw [List.getElem?_append_left hflt] at hl
  exact hD L f l hL hLe hf hl

theorem DecT.congr {β : Nat → Bool} {s t : Solver} (ha : t.asg = s.asg) (hf : t.frameTrail = s.frameTrail)
    (hl : t.level = s.level) (h : DecT β s) : DecT β t := by
  intro L f l hL hLe e1 e2
  have a : t.framesL = s.framesL := by unfold framesL; rw [hf]
  have b : t.trailL = s.trailL := by unfold trailL; rw [ha]
  rw [hl] at hLe; rw [a] at e1; rw [b] at e2
  exact h L f l hL hLe e1 e2

theorem probingProp_decT {Φ : (Nat → Bool) → Prop} {u : Solver} (h : SearchInv Φ u) (h0 : u.level ≠ 0)
    {β : Nat → Bool} (hD : DecT β u) : DecT β (u.probingPropagateG none true).1 := by
  obtain ⟨_, e2, _, _⟩ := probingPropagate_sf u
  exact (searchPropagate_decT h.inv h.invS h0 hD).congr e2.same.asg e2.same.frameTrail e2.same.level

/-- The assumed literal is the decision of the new level. -/
theorem internalAssume_decT {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) (lit : Lit)
    {β : Nat → Bool} (hD : DecT β s) (hβ : litVal β lit = true) : DecT β (s.internalAssume lit) := by
  have hsmall := hs.level_small
  have hL := hs.levelOK
  have hk0 : ({ s with level := s.level + 1 } : Solver).level ≠ 0 := by
    show s.level + 1 ≠ 0
    intro e; have := congrArg UInt32.toNat e; rw [UInt32.toNat_add] at this; simp at this; omega
  have hkN : (s.level + 1).toNat = s.level.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
  have e : s.internalAssume lit = (({ s with level := s.level + 1 } : Solver).pushFrame lit).withAssign
      (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing (s.level + 1) false lit
      DECISION_REASON := by
    show (({ s with level := s.level + 1 } : Solver).pushFrame lit).assign
      (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing ({ s with level := s.level + 1 } : Solver).level
      false lit DECISION_REASON = _
    rw [assign_eq, ite_eq_right (by simpa using hk0)]
  rw [e]
  have hT : s.asg.trail.size < 2 ^ 32 := trail_size_lt hs.core hs.rsizes
  have hft : ((({ s with level := s.level + 1 } : Solver).pushFrame lit).withAssign
      (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing (s.level + 1) false lit
      DECISION_REASON).framesL = s.framesL ++ [s.asg.trail.size] :=
    framesL_pushFrame ({ s with level := s.level + 1 } : Solver) lit hL.frames0 hT
  have htr : ((({ s with level := s.level + 1 } : Solver).pushFrame lit).withAssign
      (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing (s.level + 1) false lit
      DECISION_REASON).trailL = s.trailL ++ [lit] := assign_trailL
  have hlev : ((({ s with level := s.level + 1 } : Solver).pushFrame lit).withAssign
      (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing (s.level + 1) false lit
      DECISION_REASON).level = s.level + 1 := rfl
  generalize (({ s with level := s.level + 1 } : Solver).pushFrame lit).withAssign
      (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing (s.level + 1) false lit
      DECISION_REASON = t at hft htr hlev
  intro L f l hL0 hLe hf hl
  rw [hlev, hkN] at hLe
  rw [hft] at hf
  rw [htr] at hl
  by_cases hLs : L ≤ s.level.toNat
  · rw [List.getElem?_append_left (by rw [hL.len]; omega)] at hf
    have hflt : f < s.trailL.length := hL.framesLt f (List.mem_of_getElem? hf)
    rw [List.getElem?_append_left hflt] at hl
    exact hD L f l hL0 hLs hf hl
  · have hLe' : L - 1 = s.framesL.length := by rw [hL.len]; omega
    rw [hLe', List.getElem?_append_right (Nat.le_refl _)] at hf
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hf
    subst hf
    rw [← length_trailL, List.getElem?_append_right (Nat.le_refl _)] at hl
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hl
    subst hl; exact hβ

/-- The uniform assignment of polarity `pos` from the root state `s0`: no conflict occurs (C
  asserts it), since `luckyModel s0 pos` satisfies the database (`LModels s0`) and every decision. -/
theorem luckyAssignLoop_spec {Φ : (Nat → Bool) → Prop} (pos : Bool) (n : Nat) {s0 : Solver}
    (hM : LModels s0 (luckyModel s0 pos)) (hc0 : s0.Core) (hl0 : s0.level = 0) (hL0 : s0.LevelOK) :
    ∀ (s : Solver) (i : Nat), SearchInv Φ s → SearchInv (LModels s0) s → LuckyI s →
      DecT (luckyModel s0 pos) s → (∀ l, s0.RootTrue l → s.RootTrue l) →
      SearchInv Φ (luckyAssignLoopP pos n s i) ∧ IrrMonoI s (luckyAssignLoopP pos n s i) ∧
        LuckyI (luckyAssignLoopP pos n s i) ∧
        (n = s.vars.toNat → (∀ v, v < i → DoneV s v) → (luckyAssignLoopP pos n s i).asg.unassigned = 0) := by
  intro s i
  fun_induction luckyAssignLoopP pos n s i with
  | case1 s i hi idx hact ih =>
    intro h hM' hI hD hT
    obtain ⟨r1, r2, r3, r4⟩ := ih h hM' hI hD hT
    refine ⟨r1, r2, r3, fun hn hd => r4 hn (fun v hv => ?_)⟩
    by_cases e : v = i
    · subst e
      have hi' : (IDX (LIT idx)).toNat = v := IDX_LIT_ofNat v (by have := h.inv.ws.varsBound; omega)
      have hia : actF s.flags (IDX (LIT idx)).toNat = false := by
        rw [hi']; have : actF s.flags idx.toNat = false := by simpa [isActive, varFlags, actF] using hact
        have hti : idx.toNat = v := by
          have := IDX_LIT_toNat idx (by show (UInt32.ofNat v).toNat < 2 ^ 31; simp; have := h.inv.ws.varsBound; omega)
          rw [hi'] at this; exact this.symm
        rw [hti] at this; exact this
      have := doneV_of_inactive h.inv.core hia; rw [hi'] at this; exact this
    · exact hd v (by omega)
  | case2 s i hi idx hact hval ih =>
    intro h hM' hI hD hT
    obtain ⟨r1, r2, r3, r4⟩ := ih h hM' hI hD hT
    refine ⟨r1, r2, r3, fun hn hd => r4 hn (fun v hv => ?_)⟩
    by_cases e : v = i
    · subst e
      have hi' : (IDX (LIT idx)).toNat = v := IDX_LIT_ofNat v (by have := h.inv.ws.varsBound; omega)
      have := doneV_of_assigned h.inv.core (assigned_of_value h.inv.core hval); rw [hi'] at this; exact this
    · exact hd v (by omega)
  | case3 s i hi idx hact hval u ih =>
    intro h hM' hI hD hT
    have hia : actF s.flags idx.toNat = true := by simpa [isActive, varFlags, actF] using hact
    have hsm : idx.toNat < 2 ^ 31 := by have := h.act.core.bound _ hia; have := h.inv.ws.varsBound; omega
    have hidx : (IDX (if pos then LIT idx else NOT (LIT idx))).toNat = idx.toNat := by
      split
      · rw [IDX_LIT_toNat _ hsm]
      · rw [IDX_NOT, IDX_LIT_toNat _ hsm]
    have hval' : s.value (LIT idx) = 0 := by simpa using hval
    have hun := unassigned_of_value h.inv.core hval' pos
    have hvx : s.ValidLit (if pos then LIT idx else NOT (LIT idx)) := by
      unfold ValidLit; rw [hidx]; exact h.act.core.bound _ hia
    have hN : nvF s.flags s.asg (IDX (if pos then LIT idx else NOT (LIT idx))).toNat = false := by
      unfold nvF; rw [hidx, hia]; rfl
    obtain ⟨u1, u2, u3, u4, u5, u6, u7, uE, uT, -⟩ := luckyAssume_spec h hI hvx hun hN
    obtain ⟨uK, uN, -, -⟩ := internalAssume_keep h.inv h.act.core hvx hun hN
    obtain ⟨m1, -⟩ := luckyAssume_spec hM' hI hvx hun hN
    -- the assumed literal has polarity `pos` and is not false at the root, so it is true under the model
    have hpol : PolOK pos (if pos then LIT idx else NOT (LIT idx)) := by
      unfold PolOK; cases pos <;> simp [NEGATED_LIT', NEGATED_NOT']
    have hnf0 : ¬ s0.IsFalse (if pos then LIT idx else NOT (LIT idx)) := by
      intro hf
      have ht0 : s0.IsTrue (NOT (if pos then LIT idx else NOT (LIT idx))) := by
        have := (hc0.valCons (NOT (if pos then LIT idx else NOT (LIT idx)))).1; rw [NOT_NOT] at this
        exact this.mpr hf
      have hr := hT _ ⟨ht0, by have := hL0.trueLe _ ht0; rw [hl0] at this; simpa using this⟩
      have := (h.inv.core.valCons (NOT (if pos then LIT idx else NOT (LIT idx)))).1.mp hr.1
      rw [NOT_NOT] at this; exact hun.2 this
    have hD1 : DecT (luckyModel s0 pos) u :=
      internalAssume_decT h.inv _ hD (luckyModel_pol hc0 hpol hnf0)
    have uF : u.firstReducible = s.firstReducible := internalAssume_fr s _
    have u1' : SearchInv Φ u := u1
    have m1' : SearchInv (LModels s0) u := m1
    have u4' : u.level = s.level + 1 := u4
    have hu0 : u.level ≠ 0 := by
      have := level_succ_pos h.inv; rw [← u4'] at this; intro e; rw [e] at this; exact absurd this (by decide)
    -- no conflict
    have hnone : (u.probingPropagateG none true).2 = none := by
      obtain ⟨e1, -, -, -⟩ := probingPropagate_sf u
      have sp := searchPropagate_spec m1'.inv m1'.invS
      cases e : (u.probingPropagateG none true).2 with
      | none => rfl
      | some c =>
        exfalso
        rw [e1] at e
        exact no_conflict sp.inv hM (searchPropagate_decT m1'.inv m1'.invS hu0 hD1) (sp.some c e).1
    have mI := probingProp_irrMonoI u1' (Or.inl hu0)
    have vE := probingProp_lvlExact u1' uE
    obtain ⟨-, hn, -⟩ := probingProp_spec u1'
    obtain ⟨v1, vp⟩ := hn hnone
    obtain ⟨-, hn', -⟩ := probingProp_spec m1'
    obtain ⟨w1, -⟩ := hn' hnone
    have uS : stopFlags u = stopFlags s := internalAssume_stop s _
    have M : IrrMonoI s (u.probingPropagateG none true).1 := (IrrMonoI.of_eq' u2 u5 u6 u7 uF uS).trans mI
    obtain ⟨vN, vV, -⟩ := probingProp_keep u1'
    have vP := probingProp_persist u1'
    obtain ⟨r1, r2, r3, r4⟩ := ih v1 w1 ⟨vp, vE⟩ (probingProp_decT u1' hu0 hD1)
      (fun l hl => M.1.1.roots l (hT l hl))
    have u3' : u.vars = s.vars := u3
    refine ⟨r1, M.trans r2, r3, fun hn hd => r4 (by rw [vV, u3']; exact hn) (fun x hx => ?_)⟩
    by_cases e : x = i
    · subst e
      have hti : idx.toNat = x := by
        have h1 := IDX_LIT_toNat idx hsm
        have h2 : (IDX (LIT idx)).toNat = x := IDX_LIT_ofNat x (by have := h.inv.ws.varsBound; omega)
        rw [h1] at h2; exact h2
      have := doneV_lit (vP _ uT).1; rw [hidx, hti] at this; exact this
    · refine (hd x (by omega)).to (fun l hl => (vP l (uK l hl).1).1) (fun hnv => ?_)
      exact nvF_of_nsame vN (by rw [u3']; omega) (nvF_of_nsame uN (by omega) hnv)
  | case4 s i hi =>
    intro h _ hI _ _
    exact ⟨h, IrrMonoI.refl _, hI, fun hn hd => unassigned_zero_of_done h.act.core h.inv.core
      (fun v hv => hd v (by omega))⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-- The uniform phases. With no live redundant large clause (`first_reducible` invalid), the
  checks guarantee that the uniform assignment satisfies the database (`luckyModel_sat`). -/
theorem luckyAssignPhase_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) (hI : LuckyI s)
    (h0 : s.level = 0) (hi : s.inconsistent = false) (hfr : s.firstReducible = INVALID_REF) :
    (SearchInv Φ s.luckyAssignPhaseP.2 ∧ IrrMonoI s s.luckyAssignPhaseP.2 ∧ LuckyI s.luckyAssignPhaseP.2) ∧
    (s.luckyAssignPhaseP.1 = 0 ∨ s.luckyAssignPhaseP.1 = 10) ∧
    (s.luckyAssignPhaseP.1 = 0 → s.luckyAssignPhaseP.2 = s) ∧
    (s.luckyAssignPhaseP.1 = 10 → s.luckyAssignPhaseP.2.asg.unassigned = 0) := by
  have hnr : ∀ r, s.LiveRef r → s.arena.redundant r = false := by
    intro r hr; cases e : s.arena.redundant r
    · rfl
    · exact absurd hfr (h.x.fr.le r hr e).1
  have key : ∀ b, s.existsLargeAllPolarity b = false → s.luckyBinAny b s.vars.toNat 0 = false →
      (SearchInv Φ (s.luckyAssignAllP b) ∧ IrrMonoI s (s.luckyAssignAllP b) ∧ LuckyI (s.luckyAssignAllP b)) ∧
        (s.luckyAssignAllP b).asg.unassigned = 0 := by
    intro b hL hB
    obtain ⟨r1, r2, r3, r4⟩ := luckyAssignLoop_spec b s.vars.toNat (luckyModel_sat h h0 hI.1 hnr hL hB) h.inv.core h0
      h.inv.levelOK s 0 h (h.lmodels h0 hi) hI (fun L _ _ hL hLe _ _ => by rw [h0] at hLe; simp at hLe; omega)
      (fun _ hl => hl)
    exact ⟨⟨r1, r2, r3⟩, r4 rfl (fun v hv => absurd hv (Nat.not_lt_zero _))⟩
  unfold luckyAssignPhaseP
  split
  · rename_i hc
    unfold noAllNegativeClauses at hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact ⟨(key true hc.1 hc.2).1, Or.inr rfl, fun e => by simp at e, fun _ => (key true hc.1 hc.2).2⟩
  split
  · rename_i hc
    unfold noAllPositiveClauses at hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact ⟨(key false hc.1 hc.2).1, Or.inr rfl, fun e => by simp at e, fun _ => (key false hc.1 hc.2).2⟩
  · exact ⟨⟨h, IrrMonoI.refl _, hI⟩, Or.inl rfl, fun _ => rfl, fun e => by simp at e⟩

theorem luckySatisfiable_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (h : LState Φ s) (fw fp : Bool) :
    LSatOut Φ s (s.luckySatisfiableP fw fp) :=
  luckySatLoop_spec fw fp _ s 0 h rfl (fun _ hj => absurd hj (Nat.not_lt_zero _))

theorem LSatOut.chain {Φ : (Nat → Bool) → Prop} {s : Solver} {r1 : UInt32} {t : Solver} (hs : LState Φ s)
    (h : LSatOut Φ s (r1, t)) (f : Solver → UInt32 × Solver) (hf : ∀ t, LState Φ t → LSatOut Φ t (f t)) :
    LSatOut Φ s (match (r1, t) with | (0, t) => f t | r => r) := by
  by_cases e : r1 = 0
  · subst e
    show LSatOut Φ s (f t)
    obtain ⟨h1, m, hI, -⟩ := h.2.2.1 rfl
    exact (hf t (hs.next h1 m hI)).trans_left m
  · have : (match (r1, t) with | (0, t) => f t | r => r) = (r1, t) := by
      split
      · rename_i heq; simp at heq; exact absurd heq.1 e
      · rfl
    rw [this]; exact h

theorem lsat_step {Φ : (Nat → Bool) → Prop} (fw fp : Bool) (f : Solver → UInt32 × Solver)
    (hf : ∀ t, LState Φ t → LSatOut Φ t (f t)) :
    ∀ u, LState Φ u → LSatOut Φ u (match u.luckySatisfiableP fw fp with | (0, s) => f s | r => r) := by
  intro u hu
  have h1 := luckySatisfiable_spec (Φ := Φ) hu fw fp
  generalize u.luckySatisfiableP fw fp = R at h1
  obtain ⟨r1, t⟩ := R
  exact LSatOut.chain hu h1 f hf

theorem luckySatPhases_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (h : LState Φ s) :
    LSatOut Φ s s.luckySatPhasesP := by
  have l3 := lsat_step (Φ := Φ) false false (fun y => y.luckySatisfiableP false true)
    (fun y hy => luckySatisfiable_spec hy false true)
  have l2 := lsat_step (Φ := Φ) true true _ l3
  have l1 := lsat_step (Φ := Φ) true false _ l2
  exact l1 s h

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-- The outcome of `kissat_lucky`. -/
def LuckyOut (Φ : (Nat → Bool) → Prop) (s : Solver) (r : UInt32 × Solver) : Prop :=
  (r.1 = 10 → SATState Φ s r.2) ∧ (r.1 = 20 → ¬ ∃ β, Φ β) ∧
  (r.1 = 0 → Flagged r.2 ∨ (SearchInv Φ r.2 ∧ IMono s r.2 ∧ (s.inconsistent = false → r.2.inconsistent = false) ∧
    r.2.options = s.options ∧ r.2.stable = s.stable ∧ r.2.level = 0 ∧ r.2.propagate = r.2.trailL.length ∧
    r.2.firstReducible = s.firstReducible ∧
    r.2.largeClausesWatchedAfterBinaryClauses = s.largeClausesWatchedAfterBinaryClauses))

theorem Flagged.setProbing {t : Solver} (h : Flagged t) (b : Bool) : Flagged { t with probing := b } := h

/-- `kissat_lucky` on a propagated root state without live redundant large clauses (`first_reducible`
  invalid: before the search only units are learned). -/
theorem lucky_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) (hp : s.propagate = s.trailL.length)
    (h0 : s.level = 0) (hfr : s.firstReducible = INVALID_REF) : LuckyOut Φ s s.luckyP := by
  unfold luckyP
  by_cases hi : s.inconsistent = true
  · rw [ite_eq_left hi]
    exact ⟨fun e => by simp at e, fun e => by simp at e, fun _ => Or.inr ⟨h, IMono.refl _, id, rfl, rfl, h0, hp, rfl, rfl⟩⟩
  rw [ite_eq_right hi]
  by_cases hf : (s.overflowed || s.outOfResources || s.notPorted) = true
  · rw [ite_eq_left hf]
    exact ⟨fun e => by simp at e, fun e => by simp at e, fun _ => Or.inr ⟨h, IMono.refl _, id, rfl, rfl, h0, hp, rfl, rfl⟩⟩
  rw [ite_eq_right hf]
  by_cases hl : (s.options.lucky == 0) = true
  · rw [ite_eq_left hl]
    exact ⟨fun e => by simp at e, fun e => by simp at e, fun _ => Or.inr ⟨h, IMono.refl _, id, rfl, rfl, h0, hp, rfl, rfl⟩⟩
  rw [ite_eq_right hl]
  have h0' := h.setProbing true
  have m0 : IMono s { s with probing := true } := ⟨IrrMono.of_eq rfl rfl rfl, ⟨rfl, rfl, rfl⟩⟩
  have hI0 : LuckyI ({ s with probing := true } : Solver) := ⟨hp, lvlExact_level0 h0'.inv.levelOK h0⟩
  obtain ⟨a1, a2, -, a4⟩ := luckyAssignPhase_spec h0' hI0 h0 (by simpa using hi) hfr
  dsimp only
  generalize ({ s with probing := true } : Solver).luckyAssignPhaseP = R at a1 a2 a4
  obtain ⟨res, u⟩ := R
  dsimp only at a1 a2 a4 ⊢
  have hu : SearchInv Φ u ∧ IrrMonoI s u ∧ LuckyI u :=
    ⟨a1.1, (IrrMonoI.of_eq' m0 rfl rfl rfl rfl rfl).trans a1.2.1, a1.2.2⟩
  have hL : LSatOut Φ u (if res == 0 then u.luckySatPhasesP else (res, u)) := by
    split
    · exact luckySatPhases_spec ⟨hu.1, hu.2.2, hu.2.1.2.1 (by simpa using hi), hu.2.1.unflagged (unflagged_of hf)⟩
    · rename_i hz
      have : res = 10 := by rcases a2 with e | e; simp [e] at hz; exact e
      subst this
      exact ⟨fun _ => ⟨hu.1, IrrMonoI.refl _, hu.2.2, a4 rfl⟩, fun e => by simp at e, fun e => by simp at e,
        Or.inr (Or.inl rfl)⟩
  generalize (if res == 0 then u.luckySatPhasesP else (res, u)) = R at hL
  obtain ⟨r, v⟩ := R
  obtain ⟨l1, l2, l3, l4⟩ := hL
  dsimp only at l1 l2 l3 l4 ⊢
  refine ⟨fun e => ?_, fun e => l2 e, fun e => ?_⟩
  · obtain ⟨v1, v2, v3, v4⟩ := l1 e
    have hv := v1.setProbing false
    exact ⟨hv.inv, hv.invS, v3.1, v4, ((hu.2.1.trans v2).1.trans (⟨IrrMono.of_eq rfl rfl rfl, ⟨rfl, rfl, rfl⟩⟩ :
        IMono v { v with probing := false })).cov hv.inv.core, hv.imp, hv.act⟩
  · obtain ⟨v1, v2, v3, v4⟩ := l3 e
    exact Or.inr ⟨v1.setProbing false, (hu.2.1.trans v2).1.trans ⟨IrrMono.of_eq rfl rfl rfl, ⟨rfl, rfl, rfl⟩⟩,
      fun e => (hu.2.1.trans v2).2.1 e, (hu.2.1.trans v2).2.2.1, (hu.2.1.trans v2).2.2.2.1, v4, v3.1,
      (hu.2.1.trans v2).2.2.2.2.1, stopFlags_lcw (hu.2.1.trans v2).2.2.2.2.2⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-! ### The preconditions of the lucky analyses (`LuckyPre`)

Every analysis of lucky starts from a conflict found by propagation, so it gets `AStepPre` and the
activity invariant from `probingProp_spec`, hence `AnaPre` (`anaPre_of`). -/

theorem luckyRootPre_of {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) : LuckyRootPre s := by
  refine ⟨propPre_of_sinv h.inv h.invS, fun hc0 t d hp => ?_⟩
  rw [probingPropagate_eqG] at hp
  obtain ⟨-, -, hc⟩ := probingProp_spec h
  obtain ⟨a, -, -, -, -, aac, -⟩ := hc d (by rw [hp])
  rw [hp] at a aac
  exact anaPre_of a aac

theorem luckyFailedPre_of {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (hA : AStepPre Φ s c) (hW : WiAll s)
    (hinc : s.inconsistent = true → ¬ ∃ β, Φ β) (himp : ImportOK s)
    (hmk : MarksClean s) (hll : LLOK s) (hact : ActInv s) (hx : XInv s) (hcap : CapS s) (hl1 : s.level = 1)
    (hE : LvlExact s) (hi : s.inconsistent = false) (hu : Unflagged s) : LuckyFailedPre s c := by
  refine ⟨anaPre_of hA hact, fun h => ?_⟩
  rw [analyze_eqP]
  obtain ⟨-, -, a3⟩ := searchAnalyze_spec hA hinc himp hmk hll hact hx hcap
  obtain ⟨h0, hS⟩ := analyze_level1_stop hA hW hl1 hE hi
  rcases a3 h0 with hfl | ⟨w1, -, -⟩
  · exact absurd hfl (not_flagged_of (hu.of_stop hS))
  · exact luckyRootPre_of w1

/-- The certificate of the propagation of `luckyFlip`, under the hypotheses of `luckyFlip_spec`. -/
theorem luckyFlip_pre {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (hA : AStepPre Φ s c) (hW : WiAll s)
    (hinc : s.inconsistent = true → ¬ ∃ β, Φ β) (himp : ImportOK s)
    (hmk : MarksClean s) (hll : LLOK s) (hact : ActInv s) (hx : XInv s) (hcap : CapS s)
    (hl : 1 < s.level) (first : Lit) (hfa : actF s.flags (IDX first).toNat = true)
    (hE : LvlExact s) (hft : s.IsTrue first) (hfl : s.lvl first = s.level.toNat) : FlipPre s first := by
  show PropPre none ((s.backtrackWithoutUpdatingPhases (s.level - 1)).internalAssume (NOT first))
  have hl' : 1 < s.level.toNat := by have := UInt32.lt_iff_toNat_lt.mp hl; simpa using this
  have hlt : s.level - 1 < s.level := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]
    simp; omega
  have hlt1 : (s.level - 1).toNat = s.level.toNat - 1 := by
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]; simp
  have hI := backtrackConflict_luckyI hA hW hlt hE
  obtain ⟨t1, -, t3, t4, -, -, -⟩ := backtrackConflict_spec hA hW hinc himp hmk hll hact hx hcap hlt
  have hvf : s.ValidLit first := hA.cpre.inv.rsizes.valid hft
  obtain ⟨P, hPle, hPinv⟩ := hW
  obtain ⟨_, _, _, _, b5⟩ := backtrack_specA hA.cpre.inv hA.cpre.stale hlt (P := P) hPinv
    (hPle _ (List.getElem_mem _))
  have hflg : (s.backtrackWithoutUpdatingPhases (s.level - 1)).flags = s.flags := b5.flags
  have hlvt : (s.backtrackWithoutUpdatingPhases (s.level - 1)).lvl first = s.lvl first := by
    unfold lvl; rw [b5.aLevel]
  generalize s.backtrackWithoutUpdatingPhases (s.level - 1) = t at t1 t3 t4 hI hflg hlvt ⊢
  have hxN : t.ValidLit (NOT first) := by unfold ValidLit at hvf ⊢; rw [IDX_NOT, t4]; exact hvf
  have hun : ¬ t.IsTrue (NOT first) ∧ ¬ t.IsFalse (NOT first) := by
    have key : ¬ t.IsTrue first := by
      intro ht; have := t1.inv.levelOK.trueLe _ ht; rw [hlvt, hfl, t3, hlt1] at this; omega
    refine ⟨fun ht => ?_, fun hf => key (by have := (t1.inv.core.valCons first).1.mpr hf; exact this)⟩
    have := t1.inv.levelOK.trueLe _ ht
    rw [t1.inv.core.lvlVar, hlvt, hfl, t3, hlt1] at this; omega
  have hNf : nvF t.flags t.asg (IDX (NOT first)).toNat = false := by
    unfold nvF; rw [IDX_NOT, hflg, hfa]; rfl
  obtain ⟨u1, -⟩ := luckyAssume_spec t1 hI hxN hun hNf
  exact propPre_of_sinv u1.inv u1.invS

theorem luckyStepPre_of {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) (hI : LuckyI s)
    (hi : s.inconsistent = false) (hu : Unflagged s) (eidx : Nat) (fp : Bool) : LuckyStepPre s eidx fp := by
  intro _ _ hna hval
  have hval' : s.value (s.importLit.get! eidx) = 0 := by simpa using hval
  have hidx : IDX (if fp then s.importLit.get! eidx else NOT (s.importLit.get! eidx)) = IDX (s.importLit.get! eidx) := by
    split
    · rfl
    · exact IDX_NOT _
  have hia : actF s.flags (IDX (s.importLit.get! eidx)).toNat = true := by simpa [isActive, varFlags, actF] using hna
  have hvx : s.ValidLit (if fp then s.importLit.get! eidx else NOT (s.importLit.get! eidx)) := by
    unfold ValidLit; rw [hidx]; exact h.act.core.bound _ hia
  obtain ⟨u1, -, -, u4, u5, -, -, uE, uT, uL⟩ := luckyAssume_spec h hI hvx
    (unassigned_of_value h.inv.core hval' fp) (by unfold nvF; rw [hidx, hia]; rfl)
  have uS := internalAssume_stop s (if fp then s.importLit.get! eidx else NOT (s.importLit.get! eidx))
  refine ⟨propPre_of_sinv u1.inv u1.invS, fun hpc t c hp => ?_⟩
  rw [probingPropagate_eqG] at hp
  generalize s.internalAssume (if fp then s.importLit.get! eidx else NOT (s.importLit.get! eidx)) = u
    at u1 u4 u5 uE uT uL uS hp
  have uL' : u.lvl (if fp then s.importLit.get! eidx else NOT (s.importLit.get! eidx)) = u.level.toNat := by
    rw [uL, u4, UInt32.toNat_add]; have := h.inv.level_small; simp; omega
  have hu0 : u.level ≠ 0 := by
    have := level_succ_pos h.inv; rw [← u4] at this; intro e; rw [e] at this; exact absurd this (by decide)
  have mI := probingProp_irrMonoI u1 (Or.inl hu0)
  have vE := probingProp_lvlExact u1 uE
  have hlev := probingPropagate_level u1
  obtain ⟨-, -, hc⟩ := probingProp_spec u1
  have hpe := probingProp_persist u1 _ uT
  have hwi := probingProp_wiAll u1
  generalize u.probingPropagateG none true = R at hp hc hwi vE hlev hpe mI
  subst hp
  dsimp only at hlev hpe vE mI
  obtain ⟨a, ai, aim, amk, all, aac, ax, acp⟩ := hc c rfl
  have hpos : 0 < t.level.toNat := by
    rw [hlev]; have := UInt32.lt_iff_toNat_lt.mp (level_succ_pos h.inv); rw [← u4] at this
    simpa using this
  have hfa := act_of_true a.cpre.inv aac hpe.1 (by rw [hpe.2, uL', ← hlev]; exact hpos)
  refine ⟨fun hl => luckyFlip_pre a (hwi c rfl) ai aim amk all aac ax acp hl _ hfa vE hpe.1 (by rw [hpe.2, uL', hlev]),
    fun hn => luckyFailedPre_of a (hwi c rfl) ai aim amk all aac ax acp ?_ vE (mI.2.1 (by rw [u5]; exact hi))
      (mI.unflagged (hu.of_stop uS))⟩
  apply UInt32.toNat_inj.mp
  have := (not_congr UInt32.lt_iff_toNat_lt).mp hn; simp at this; simp; omega

theorem satPre_of {Φ : (Nat → Bool) → Prop} (fw fp : Bool) (n : Nat) {s : Solver} {k : Nat} {t : Solver} {j : Nat}
    (hr : SatReach fw fp n s k t j) : LState Φ s → j < n → LuckyStepPre t (if fw then j else n - 1 - j) fp := by
  induction hr with
  | here s k =>
    intro hs _
    exact luckyStepPre_of hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 _ _
  | @step s0 k0 _ _ _ _ h e _ ih =>
    intro hs
    have := luckyStep_spec hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 (if fw then k0 else n - 1 - k0) fp
    rw [← luckyStep_eqP _ _ _ h, e] at this
    obtain ⟨x, m, y⟩ := this.1.1 rfl
    exact ih (hs.next x m y)

theorem satisfiablePre_of {Φ : (Nat → Bool) → Prop} (fw fp : Bool) {s : Solver} (hs : LState Φ s) :
    SatisfiablePre fw fp s :=
  fun _ _ hr => satPre_of fw fp _ hr hs

theorem thenPre_of {Φ : (Nat → Bool) → Prop} (fw fp : Bool) {Q : Solver → Prop}
    (hQ : ∀ t, LState Φ t → Q t) {s : Solver} (hs : LState Φ s) : ThenPre fw fp Q s := by
  refine ⟨satisfiablePre_of fw fp hs, fun h e => hQ _ ?_⟩
  rw [luckySatisfiable_eqP] at e ⊢
  obtain ⟨x, m, y, -⟩ := (luckySatisfiable_spec (Φ := Φ) hs fw fp).2.2.1 e
  exact hs.next x m y

theorem phasesPre_of {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : LState Φ s) : PhasesPre s :=
  thenPre_of true false (fun _ h1 => thenPre_of true true (fun _ h2 => thenPre_of false false
    (fun _ h3 => satisfiablePre_of false true h3) h2) h1) hs

/-- The invariant of the loop of the uniform phases on the states it reaches (`luckyAssignLoop_spec`). -/
def AssignInv (Φ : (Nat → Bool) → Prop) (pos : Bool) (s0 s : Solver) : Prop :=
  SearchInv Φ s ∧ SearchInv (LModels s0) s ∧ LuckyI s ∧ DecT (luckyModel s0 pos) s ∧
    (∀ l, s0.RootTrue l → s.RootTrue l)

/-- An assignment step of the loop of the uniform phases keeps `AssignInv` (the third case of
  `luckyAssignLoop_spec`). -/
theorem luckyAssign_step {Φ : (Nat → Bool) → Prop} (pos : Bool) {s0 : Solver}
    (hM : LModels s0 (luckyModel s0 pos)) (hc0 : s0.Core) (hl0 : s0.level = 0) (hL0 : s0.LevelOK)
    {s : Solver} (i : Nat) (hs : AssignInv Φ pos s0 s) (hact : (!s.isActive (UInt32.ofNat i)) = false)
    (hval : (s.value (LIT (UInt32.ofNat i)) != 0) = false) :
    AssignInv Φ pos s0 ((s.internalAssume (luckyLit pos i)).probingPropagateG none true).1 := by
  obtain ⟨h, hM', hI, hD, hT⟩ := hs
  show AssignInv Φ pos s0 ((s.internalAssume (if pos then LIT (UInt32.ofNat i) else NOT (LIT (UInt32.ofNat i)))).probingPropagateG none true).1
  generalize UInt32.ofNat i = idx at hact hval ⊢
  have hia : actF s.flags idx.toNat = true := by simpa [isActive, varFlags, actF] using hact
  have hsm : idx.toNat < 2 ^ 31 := by have := h.act.core.bound _ hia; have := h.inv.ws.varsBound; omega
  have hidx : (IDX (if pos then LIT idx else NOT (LIT idx))).toNat = idx.toNat := by
    split
    · rw [IDX_LIT_toNat _ hsm]
    · rw [IDX_NOT, IDX_LIT_toNat _ hsm]
  have hval' : s.value (LIT idx) = 0 := by simpa using hval
  have hun := unassigned_of_value h.inv.core hval' pos
  have hvx : s.ValidLit (if pos then LIT idx else NOT (LIT idx)) := by
    unfold ValidLit; rw [hidx]; exact h.act.core.bound _ hia
  have hN : nvF s.flags s.asg (IDX (if pos then LIT idx else NOT (LIT idx))).toNat = false := by
    unfold nvF; rw [hidx, hia]; rfl
  obtain ⟨u1, u2, -, u4, u5, u6, u7, uE, -, -⟩ := luckyAssume_spec h hI hvx hun hN
  obtain ⟨m1, -⟩ := luckyAssume_spec hM' hI hvx hun hN
  have hpol : PolOK pos (if pos then LIT idx else NOT (LIT idx)) := by
    unfold PolOK; cases pos <;> simp [NEGATED_LIT', NEGATED_NOT']
  have hnf0 : ¬ s0.IsFalse (if pos then LIT idx else NOT (LIT idx)) := by
    intro hf
    have ht0 : s0.IsTrue (NOT (if pos then LIT idx else NOT (LIT idx))) := by
      have := (hc0.valCons (NOT (if pos then LIT idx else NOT (LIT idx)))).1; rw [NOT_NOT] at this
      exact this.mpr hf
    have hr := hT _ ⟨ht0, by have := hL0.trueLe _ ht0; rw [hl0] at this; simpa using this⟩
    have := (h.inv.core.valCons (NOT (if pos then LIT idx else NOT (LIT idx)))).1.mp hr.1
    rw [NOT_NOT] at this; exact hun.2 this
  have hD1 : DecT (luckyModel s0 pos) (s.internalAssume (if pos then LIT idx else NOT (LIT idx))) :=
    internalAssume_decT h.inv _ hD (luckyModel_pol hc0 hpol hnf0)
  have uF := internalAssume_fr s (if pos then LIT idx else NOT (LIT idx))
  have uS := internalAssume_stop s (if pos then LIT idx else NOT (LIT idx))
  generalize s.internalAssume (if pos then LIT idx else NOT (LIT idx)) = u at u1 u2 u4 u5 u6 u7 uE m1 hD1 uF uS ⊢
  have hu0 : u.level ≠ 0 := by
    have := level_succ_pos h.inv; rw [← u4] at this; intro e; rw [e] at this; exact absurd this (by decide)
  have hnone : (u.probingPropagateG none true).2 = none := by
    obtain ⟨e1, -, -, -⟩ := probingPropagate_sf u
    have sp := searchPropagate_spec m1.inv m1.invS
    cases e : (u.probingPropagateG none true).2 with
    | none => rfl
    | some c =>
      exfalso
      rw [e1] at e
      exact no_conflict sp.inv hM (searchPropagate_decT m1.inv m1.invS hu0 hD1) (sp.some c e).1
  have mI := probingProp_irrMonoI u1 (Or.inl hu0)
  have vE := probingProp_lvlExact u1 uE
  obtain ⟨-, hn, -⟩ := probingProp_spec u1
  obtain ⟨v1, vp⟩ := hn hnone
  obtain ⟨-, hn', -⟩ := probingProp_spec m1
  obtain ⟨w1, -⟩ := hn' hnone
  have M : IrrMonoI s (u.probingPropagateG none true).1 := (IrrMonoI.of_eq' u2 u5 u6 u7 uF uS).trans mI
  exact ⟨v1, w1, ⟨vp, vE⟩, probingProp_decT u1 hu0 hD1, fun l hl => M.1.1.roots l (hT l hl)⟩

/-- The states the loop of the uniform phases reaches keep `AssignInv`. -/
theorem assignReach_inv {Φ : (Nat → Bool) → Prop} (pos : Bool) (n : Nat) {s0 : Solver}
    (hM : LModels s0 (luckyModel s0 pos)) (hc0 : s0.Core) (hl0 : s0.level = 0) (hL0 : s0.LevelOK) :
    ∀ {s : Solver} {i : Nat} {t : Solver} {j : Nat}, AssignReach pos n s i t j →
      AssignInv Φ pos s0 s → AssignInv Φ pos s0 t := by
  intro s i t j r
  induction r with
  | here => exact id
  | skip _ _ _ ih => exact ih
  | @assign s i t j hi ha hv hp _ ih =>
    intro hs; apply ih
    rw [probingPropagate_eqG]; exact luckyAssign_step pos hM hc0 hl0 hL0 i hs ha hv

/-- The certificate of the loop of the uniform phases. -/
theorem assignPre_of {Φ : (Nat → Bool) → Prop} (pos : Bool) {s0 : Solver}
    (hM : LModels s0 (luckyModel s0 pos)) (hc0 : s0.Core) (hl0 : s0.level = 0) (hL0 : s0.LevelOK)
    {s : Solver} (n : Nat) (hs : AssignInv Φ pos s0 s) : AssignPre pos n s 0 := by
  intro t j r _ ha hv
  obtain ⟨h, -, hI, -, -⟩ := assignReach_inv pos n hM hc0 hl0 hL0 r hs
  show PropPre none (t.internalAssume (if pos then LIT (UInt32.ofNat j) else NOT (LIT (UInt32.ofNat j))))
  generalize UInt32.ofNat j = idx at ha hv ⊢
  have hia : actF t.flags idx.toNat = true := by simpa [isActive, varFlags, actF] using ha
  have hsm : idx.toNat < 2 ^ 31 := by have := h.act.core.bound _ hia; have := h.inv.ws.varsBound; omega
  have hidx : (IDX (if pos then LIT idx else NOT (LIT idx))).toNat = idx.toNat := by
    split
    · rw [IDX_LIT_toNat _ hsm]
    · rw [IDX_NOT, IDX_LIT_toNat _ hsm]
  have hval' : t.value (LIT idx) = 0 := by simpa using hv
  have hun := unassigned_of_value h.inv.core hval' pos
  have hvx : t.ValidLit (if pos then LIT idx else NOT (LIT idx)) := by
    unfold ValidLit; rw [hidx]; exact h.act.core.bound _ hia
  have hN : nvF t.flags t.asg (IDX (if pos then LIT idx else NOT (LIT idx))).toNat = false := by
    unfold nvF; rw [hidx, hia]; rfl
  obtain ⟨u1, -⟩ := luckyAssume_spec h hI hvx hun hN
  exact propPre_of_sinv u1.inv u1.invS

/-- The certificate of the uniform phases (`luckyAssignPhase_spec`). -/
theorem assignPhasePre_of {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) (hI : LuckyI s)
    (h0 : s.level = 0) (hi : s.inconsistent = false) (hfr : s.firstReducible = INVALID_REF) :
    AssignPhasePre s := by
  have hnr : ∀ r, s.LiveRef r → s.arena.redundant r = false := by
    intro r hr; cases e : s.arena.redundant r
    · rfl
    · exact absurd hfr (h.x.fr.le r hr e).1
  have key : ∀ b, s.existsLargeAllPolarity b = false → s.luckyBinAny b s.vars.toNat 0 = false →
      AssignPre b s.vars.toNat s 0 := fun b hL hB =>
    assignPre_of (Φ := Φ) b (luckyModel_sat h h0 hI.1 hnr hL hB) h.inv.core h0 h.inv.levelOK _
      ⟨h, h.lmodels h0 hi, hI, (fun L _ _ hL hLe _ _ => by rw [h0] at hLe; simp at hLe; omega), fun _ hl => hl⟩
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · unfold noAllNegativeClauses at hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact key true hc.1 hc.2
  · unfold noAllPositiveClauses at hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact key false hc.1 hc.2

/-- The precondition of `kissat_lucky` from the search invariants. -/
theorem luckyPre_of {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) (hp : s.propagate = s.trailL.length)
    (h0 : s.level = 0) (hfr : s.firstReducible = INVALID_REF) : LuckyPre s := by
  intro hi hf _
  have h0' := h.setProbing true
  have hI0 : LuckyI ({ s with probing := true } : Solver) := ⟨hp, lvlExact_level0 h0'.inv.levelOK h0⟩
  refine ⟨assignPhasePre_of h0' hI0 h0 hi hfr, fun ha _ => ?_⟩
  rw [luckyAssignPhase_eqP]
  obtain ⟨a1, -, -, -⟩ := luckyAssignPhase_spec h0' hI0 h0 hi hfr
  exact phasesPre_of (Φ := Φ) ⟨a1.1, a1.2.2, a1.2.1.2.1 hi, a1.2.1.unflagged (unflagged_of (by simp [hf]))⟩

end Solver
end LeanKissat
