import LeanKissat.Proofs.LuckySem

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
  generalize (({ s with level := s.level + 1 } : Solver).pushFrame lit).assign
      (({ s with level := s.level + 1 } : Solver).pushFrame lit).probing
      ({ s with level := s.level + 1 } : Solver).level false lit DECISION_REASON = t at p1 p2' p3 p4 p5 p6 p7 p8 p9 p10 xm xl xa xw xli hact xst xlv xshv
  have p2 : ∀ c, t.InDB c → t.InvS c := fun c hc => by unfold InvS; rw [p9]; exact p2' c hc
  refine ⟨⟨p1, p2, clean_of_bits p4 h.clean, by rw [p6]; exact h.clauseEmpty,
    fun e => h.incons (by rw [← Flg.inconsistent p7]; exact e), by rw [Flg.watching p7]; exact h.watching,
    h.imp.flg p7, h.marks.congr xm (Flg.vars p7), h.ll.congr xl
      (by unfold refsL; rw [xa]), ?_, h.x.congr (s := s) xa xw xli, by rw [xlv]; exact h.levelsEmpty, by rw [xshv]; exact h.shrinkEmpty⟩, IMono.of p3 p7, p8, p5, Flg.inconsistent p7,
    Flg.options p7, xst.trans rfl⟩
  exact hact

/-- `SearchInv` does not depend on the `probing` flag. -/
theorem SearchInv.setProbing {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) (b : Bool) :
    SearchInv Φ { s with probing := b } :=
  have hS : Same { s with probing := b } s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  ⟨hS.sinv h.inv, fun c hc => by unfold InvS; exact h.invS c hc, h.clean, h.clauseEmpty, h.incons, h.watching,
    h.imp, h.marks, h.ll, ActInv.of_key (s := s) (actKey_eq rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) rfl rfl) h.act,
    h.x.congr (s := s) rfl rfl rfl, h.levelsEmpty, h.shrinkEmpty⟩

/-- `IrrMono` that also keeps a consistent state consistent. Lucky learns units only, so it keeps
  `first_reducible` (no redundant large clause appears, which the uniform assignment relies on,
  `luckyModel_sat`). -/
def IrrMonoI (s t : Solver) : Prop :=
  IMono s t ∧ (s.inconsistent = false → t.inconsistent = false) ∧ t.options = s.options ∧ t.stable = s.stable ∧
    t.firstReducible = s.firstReducible

theorem IrrMonoI.refl (s : Solver) : IrrMonoI s s := ⟨IMono.refl s, id, rfl, rfl, rfl⟩

theorem IrrMonoI.trans {a b c : Solver} (h1 : IrrMonoI a b) (h2 : IrrMonoI b c) : IrrMonoI a c :=
  ⟨h1.1.trans h2.1, fun e => h2.2.1 (h1.2.1 e), h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.trans h1.2.2.2.2⟩

theorem IrrMonoI.of_eq' {s t : Solver} (m : IMono s t) (e : t.inconsistent = s.inconsistent)
    (o : t.options = s.options) (st : t.stable = s.stable) (fr : t.firstReducible = s.firstReducible) :
    IrrMonoI s t :=
  ⟨m, fun h => by rw [e]; exact h, o, st, fr⟩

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
    LvlExact (s.probingPropagate none true).1 := by
  obtain ⟨_, e2, _, _⟩ := probingPropagate_sf s
  exact lvlExact_of (searchPropagate_lvlExact h.inv h.invS hE) (by rw [e2.same.asg]) e2.same.frameTrail
    (Or.inl (by unfold trailL; rw [e2.same.asg]))

/-- Backtracking an in-order trail keeps no literal, so the trail is propagated. -/
theorem backtrackConflict_luckyI {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (hA : AStepPre Φ s c)
    {nl : UInt32} (hlt : nl < s.level) (hE : LvlExact s) : LuckyI (s.backtrackWithoutUpdatingPhases nl) := by
  have hcp := hA.cpre
  obtain ⟨P, hPle, hPinv⟩ := hcp.wi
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
  (r.1 = some 0 → Flagged r.2 ∨ (SearchInv Φ r.2 ∧ IrrMonoI s r.2 ∧ LuckyI r.2 ∧ r.2.level = 0))

theorem LStepOut.none {Φ : (Nat → Bool) → Prop} {s t : Solver} (h : SearchInv Φ t)
    (m : IrrMonoI s t) (hI : LuckyI t) : LStepOut Φ s (none, t) :=
  ⟨fun _ => ⟨h, m, hI⟩, fun e => by simp at e, fun _ e => by simp at e, fun e => by simp at e⟩

theorem LStepOut.zeroF {Φ : (Nat → Bool) → Prop} {s t : Solver} (h : Flagged t) : LStepOut Φ s (some 0, t) :=
  ⟨fun e => by simp at e, fun e => by simp at e, fun x e => by simp at e; exact Or.inl e.symm,
    fun _ => Or.inl h⟩

theorem LStepOut.zeroI {Φ : (Nat → Bool) → Prop} {s t : Solver} (h : SearchInv Φ t) (m : IrrMonoI s t)
    (hI : LuckyI t) (h0 : t.level = 0) : LStepOut Φ s (some 0, t) :=
  ⟨fun e => by simp at e, fun e => by simp at e, fun x e => by simp at e; exact Or.inl e.symm,
    fun _ => Or.inr ⟨h, m, hI, h0⟩⟩

theorem LStepOut.twenty {Φ : (Nat → Bool) → Prop} {s t : Solver} (h : ¬ ∃ β, Φ β) : LStepOut Φ s (some 20, t) :=
  ⟨fun e => by simp at e, fun _ => h, fun x e => by simp at e; exact Or.inr e.symm, fun e => by simp at e⟩

theorem notPorted_flagged (s : Solver) : Flagged { s with notPorted := true } := Or.inr (Or.inr rfl)

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-- Backtracking below the level of a conflict. -/
theorem backtrackConflict_spec {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (hA : AStepPre Φ s c)
    (hinc : s.inconsistent = true → ¬ ∃ β, Φ β) (himp : ImportOK s)
    (hmk : MarksClean s) (hll : LLOK s) (hact : ActInv s) (hx : XInv s)
    {nl : UInt32} (hlt : nl < s.level) :
    SearchInv Φ (s.backtrackWithoutUpdatingPhases nl) ∧ IMono s (s.backtrackWithoutUpdatingPhases nl) ∧
    (s.backtrackWithoutUpdatingPhases nl).level = nl ∧ (s.backtrackWithoutUpdatingPhases nl).vars = s.vars ∧
    (s.backtrackWithoutUpdatingPhases nl).inconsistent = s.inconsistent ∧
    (s.backtrackWithoutUpdatingPhases nl).options = s.options ∧
    (s.backtrackWithoutUpdatingPhases nl).stable = s.stable := by
  have hcp := hA.cpre
  obtain ⟨P, hPle, hPinv⟩ := hcp.wi
  obtain ⟨b1, b2, _, b4, b5⟩ := backtrack_specA hcp.inv hcp.stale hlt (P := P) hPinv
    (hPle _ (List.getElem_mem _))
  have ba := backtrack_anaSide s nl
  have bx := backtrack_auxSide s nl
  have by' := backtrack_xSide s nl
  have bst := stable_of_pk (backtrackWithoutUpdatingPhases_pk s nl)
  generalize s.backtrackWithoutUpdatingPhases nl = t at b1 b2 b4 b5 ba bx by' bst ⊢
  have hcl : t.clause = s.clause := by have := ba; simp only [anaSide, Prod.mk.injEq] at this; exact this.1
  have hflg : Flg t = Flg s := flg_of_anaSide ba
  refine ⟨⟨b1, b4, fun i b hb => ?_, by rw [hcl]; exact hA.clauseEmpty,
    fun e => hinc (by rw [← Flg.inconsistent hflg]; exact e), by rw [Flg.watching hflg]; exact hcp.watching,
    himp.flg hflg, hmk.congr (auxSide_marks bx) (Flg.vars hflg),
    hll.congr (auxSide_ll bx) (by unfold refsL; rw [auxSide_arena bx]), b5.actInv (ukey_of_sides ba bx) hact,
    hx.congr (auxSide_arena bx) (xSide_watches by') (xSide_li by'), by rw [anaSide_levels ba]; exact hA.levelsEmpty, by rw [anaSide_shrinkable ba]; exact hA.shrinkEmpty⟩,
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
    ∀ l, s.IsTrue l → (s.probingPropagate none true).1.IsTrue l ∧
      (s.probingPropagate none true).1.lvl l = s.lvl l := by
  obtain ⟨_, e2, _, _⟩ := probingPropagate_sf s
  have sp := searchPropagate_spec h.inv h.invS
  intro l hl
  obtain ⟨a, b⟩ := sp.db.persist l hl
  refine ⟨?_, ?_⟩
  · unfold IsTrue at a ⊢; rw [e2.same.asg]; exact a
  · unfold lvl at b ⊢; rw [e2.same.asg]; exact b

theorem probingPropagate_level {Φ : (Nat → Bool) → Prop} {u : Solver} (h : SearchInv Φ u) :
    (u.probingPropagate none true).1.level = u.level :=
  ((probingPropagate_sf u).2.1.same.level).trans (searchPropagate_spec h.inv h.invS).level

theorem probingProp_irrMonoI {Φ : (Nat → Bool) → Prop} {u : Solver} (h : SearchInv Φ u)
    (hl : u.level ≠ 0 ∨ (u.probingPropagate none true).2 = none) :
    IrrMonoI u (u.probingPropagate none true).1 := by
  obtain ⟨e1, e2, _, _⟩ := probingPropagate_sf u
  obtain ⟨_, _, _, _, q5, q6⟩ := searchPropagate_side h.inv h.invS
  have hlev := probingPropagate_level h
  refine ⟨(probingProp_spec h).1, fun hc => ?_, e2.same.options.trans (searchPropagate_spec h.inv h.invS).options,
    stable_of_pk (probingPropagate_pk u none true), congrArg Prod.snd (probingPropagate_lkey u none true)⟩
  rw [Flg.inconsistent e2.flg]
  rcases hl with hl | hn
  · cases e : u.searchPropagate.1.inconsistent
    · rfl
    · rcases q6 e with e' | e'
      · rw [hc] at e'; exact absurd e' (by simp)
      · exfalso; apply hl; rw [← hlev, (probingPropagate_sf u).2.1.same.level]; exact e'
  · rw [q5 (by rw [← e1]; exact hn)]; exact hc

theorem level_succ_pos {Φ : (Nat → Bool) → Prop} {t : Solver} (h : SInv Φ t) : (0 : UInt32) < t.level + 1 := by
  have := h.level_small
  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add]; simp; omega

theorem luckyFlip_spec {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (hA : AStepPre Φ s c)
    (hinc : s.inconsistent = true → ¬ ∃ β, Φ β) (himp : ImportOK s)
    (hmk : MarksClean s) (hll : LLOK s) (hact : ActInv s) (hx : XInv s)
    (hl : 1 < s.level) (first : Lit) (hfa : actF s.flags (IDX first).toNat = true)
    (hE : LvlExact s) (hft : s.IsTrue first) (hfl : s.lvl first = s.level.toNat) :
    LStepOut Φ s (s.luckyFlip first) := by
  unfold luckyFlip
  dsimp only
  have hl' : 1 < s.level.toNat := by have := UInt32.lt_iff_toNat_lt.mp hl; simpa using this
  have hlt : s.level - 1 < s.level := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]
    simp; omega
  have hlt1 : (s.level - 1).toNat = s.level.toNat - 1 := by
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]; simp
  have hI := backtrackConflict_luckyI hA hlt hE
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := backtrackConflict_spec hA hinc himp hmk hll hact hx hlt
  have hvf : s.ValidLit first := hA.cpre.inv.rsizes.valid hft
  have hfl' : (s.backtrackWithoutUpdatingPhases (s.level - 1)).flags = s.flags ∧
      (s.backtrackWithoutUpdatingPhases (s.level - 1)).lvl first = s.lvl first := by
    obtain ⟨P, hPle, hPinv⟩ := hA.cpre.wi
    obtain ⟨_, _, _, _, b5⟩ := backtrack_specA hA.cpre.inv hA.cpre.stale hlt (P := P) hPinv
      (hPle _ (List.getElem_mem _))
    exact ⟨b5.flags, by unfold lvl; rw [b5.aLevel]⟩
  have tF := backtrack_fr s (s.level - 1)
  generalize s.backtrackWithoutUpdatingPhases (s.level - 1) = t at t1 t2 t3 t4 t5 t6 t7 hI hfl' tF
  obtain ⟨hflg, hlvt⟩ := hfl'
  have hxN : t.ValidLit (NOT first) := by unfold ValidLit at hvf ⊢; rw [IDX_NOT, t4]; exact hvf
  have hun : ¬ t.IsTrue (NOT first) ∧ ¬ t.IsFalse (NOT first) := by
    have key : ¬ t.IsTrue first := by
      intro ht; have := t1.inv.levelOK.trueLe _ ht; rw [hlvt, hfl, t3, hlt1] at this; omega
    refine ⟨fun ht => ?_, fun hf => key (by have := (t1.inv.core.valCons first).1.mpr hf; exact this)⟩
    have := t1.inv.levelOK.trueLe _ ht
    rw [t1.inv.core.lvlVar, hlvt, hfl, t3, hlt1] at this; omega
  obtain ⟨u1, u2, _, u4, u5, u6, u7, uE, -, -⟩ := luckyAssume_spec t1 hI hxN hun
    (by unfold nvF; rw [IDX_NOT, hflg, hfa]; rfl)
  have uF := internalAssume_fr t (NOT first)
  generalize t.internalAssume (NOT first) = u at u1 u2 u4 u5 u6 u7 uE uF
  have hu0 : u.level ≠ 0 := by
    have := level_succ_pos t1.inv; rw [← u4] at this; intro e; rw [e] at this; exact absurd this (by decide)
  have mI := probingProp_irrMonoI u1 (Or.inl hu0)
  have vE := probingProp_lvlExact u1 uE
  obtain ⟨m, hn, hc⟩ := probingProp_spec u1
  have hlev := probingPropagate_level u1
  generalize u.probingPropagate none true = R at m hn hc hlev mI vE
  obtain ⟨v, d⟩ := R
  have m0 : IrrMonoI s u := (IrrMonoI.of_eq' t2 t5 t6 t7 tF).trans (IrrMonoI.of_eq' u2 u5 u6 u7 uF)
  cases d with
  | none =>
    obtain ⟨v1, vp⟩ := hn rfl
    exact LStepOut.none v1 (m0.trans mI) ⟨vp, vE⟩
  | some d =>
    obtain ⟨a, ai, aim, amk, all, aac, ax⟩ := hc d rfl
    have hv0 : (0 : UInt32) < v.level := by rw [hlev, u4]; exact level_succ_pos t1.inv
    obtain ⟨w1, w2, w3, _, w5, w6, w7⟩ := backtrackConflict_spec a ai aim amk all aac ax hv0
    exact LStepOut.zeroI w1 ((m0.trans mI).trans (IrrMonoI.of_eq' w2 w5 w6 w7 (backtrack_fr _ _)))
      (backtrackConflict_luckyI a hv0 vE) w3

theorem luckyFailedRoot_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) (h0 : s.level = 0) :
    LStepOut Φ s s.luckyFailedRootP := by
  unfold luckyFailedRootP
  obtain ⟨m, hn, hc⟩ := probingProp_spec h
  have mI : (s.probingPropagate none true).2 = none → IrrMonoI s (s.probingPropagate none true).1 :=
    fun e => probingProp_irrMonoI h (Or.inr e)
  have hlev := probingPropagate_level h
  have hinc : ∀ d, (s.probingPropagate none true).2 = some d → (s.probingPropagate none true).1.inconsistent = true := by
    intro d hd
    obtain ⟨e1, e2, _, _⟩ := probingPropagate_sf s
    have sp := searchPropagate_spec h.inv h.invS
    rw [e1] at hd
    obtain ⟨-, -, -, -, h5, -⟩ := sp.some d hd
    rw [Flg.inconsistent e2.flg]; exact h5 (by rw [sp.level, h0])
  generalize s.probingPropagate none true = R at m hn hc mI hlev hinc
  obtain ⟨v, d⟩ := R
  cases d with
  | none =>
    obtain ⟨v1, vp⟩ := hn rfl
    exact LStepOut.none v1 (mI rfl) ⟨vp, lvlExact_level0 v1.inv.levelOK (by rw [hlev, h0])⟩
  | some d =>
    obtain ⟨-, ai, -⟩ := hc d rfl
    exact LStepOut.twenty (ai (hinc d rfl))

theorem luckyFailed_spec {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (hA : AStepPre Φ s c)
    (hinc : s.inconsistent = true → ¬ ∃ β, Φ β) (himp : ImportOK s)
    (hmk : MarksClean s) (hll : LLOK s) (hact : ActInv s) (hx : XInv s) (hl1 : s.level = 1) :
    LStepOut Φ s (s.luckyFailedP c) := by
  unfold luckyFailedP
  obtain ⟨a1, a2, a3⟩ := searchAnalyze_spec hA hinc himp hmk hll hact hx
  have a0 := analyze_spec hA hinc
  have aL := analyze_level1 hA hl1
  generalize s.analyzeP c = A at a0 a1 a2 a3 aL
  obtain ⟨r, w⟩ := A
  dsimp only at a0 a1 a2 a3 aL ⊢
  by_cases hr : r = 20
  · rw [ite_eq_left (by simp [hr])]; exact LStepOut.twenty (a1 hr)
  rw [ite_eq_right (by simpa using hr)]
  have h0 : r = 0 := by rcases a2 with e | e; exact e; exact absurd e hr
  by_cases hf : (w.overflowed || w.outOfResources || w.notPorted) = true
  · rw [ite_eq_left hf]
    refine LStepOut.zeroF ?_
    simp only [Bool.or_eq_true] at hf
    rcases hf with (e | e) | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  rw [ite_eq_right hf]
  rcases a3 h0 with hfl | ⟨w1, w2, w3⟩
  · exfalso; apply hf; rcases hfl with e | e | e <;> simp [e]
  · have := luckyFailedRoot_spec w1 (aL h0).1
    have wo : w.options = s.options := by
      rcases a0.2.2 h0 with e | e | e
      · exact absurd (by simp [e]) hf
      · exact absurd (by simp [e]) hf
      · exact Flg.options e.incons
    have wst : w.stable = s.stable := by
      rcases a0.2.2 h0 with e | e | e
      · exact absurd (by simp [e]) hf
      · exact absurd (by simp [e]) hf
      · exact e.stable
    have wI : IrrMonoI s w := ⟨w2, fun _ => w3, wo, wst, (aL h0).2⟩
    exact ⟨fun e => by obtain ⟨x, z, y⟩ := this.1 e; exact ⟨x, wI.trans z, y⟩, this.2.1, this.2.2.1,
      fun e => by
        rcases this.2.2.2 e with h' | ⟨x, y, z⟩
        · exact Or.inl h'
        · exact Or.inr ⟨x, wI.trans y, z⟩⟩

theorem luckyConflict_spec {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (hA : AStepPre Φ s c)
    (hinc : s.inconsistent = true → ¬ ∃ β, Φ β) (himp : ImportOK s)
    (hmk : MarksClean s) (hll : LLOK s) (hact : ActInv s) (hx : XInv s) (first : Lit)
    (hfa : actF s.flags (IDX first).toNat = true) (hE : LvlExact s) (hft : s.IsTrue first)
    (hfl : s.lvl first = s.level.toNat) (hpos : 0 < s.level.toNat) :
    LStepOut Φ s (s.luckyConflictP first c) := by
  unfold luckyConflictP
  split
  · exact luckyFlip_spec hA hinc himp hmk hll hact hx ‹_› first hfa hE hft hfl
  · rename_i hn
    have : s.level = 1 := by
      apply UInt32.toNat_inj.mp
      have := (not_congr UInt32.lt_iff_toNat_lt).mp hn; simp at this; simp; omega
    exact luckyFailed_spec hA hinc himp hmk hll hact hx this

theorem LStepOut.trans_left {Φ : (Nat → Bool) → Prop} {s t : Solver} {r : Option UInt32 × Solver}
    (m : IrrMonoI s t) (h : LStepOut Φ t r) : LStepOut Φ s r :=
  ⟨fun e => by obtain ⟨x, z, y⟩ := h.1 e; exact ⟨x, m.trans z, y⟩, h.2.1, h.2.2.1, fun e => by
    rcases h.2.2.2 e with h' | ⟨x, y, z⟩
    · exact Or.inl h'
    · exact Or.inr ⟨x, m.trans y, z⟩⟩

theorem luckyStep_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) (hI : LuckyI s)
    (eidx : Nat) (fp : Bool) : LStepOut Φ s (s.luckyStepP eidx fp) := by
  unfold luckyStepP
  dsimp only
  split
  · exact LStepOut.none h (IrrMonoI.refl _) hI
  split
  · exact LStepOut.none h (IrrMonoI.refl _) hI
  split
  · exact LStepOut.none h (IrrMonoI.refl _) hI
  rename_i hna
  split
  · exact LStepOut.none h (IrrMonoI.refl _) hI
  rename_i hval
  have hval' : s.value (s.importLit.get! eidx) = 0 := by simpa using hval
  have hidx : IDX (if fp then s.importLit.get! eidx else NOT (s.importLit.get! eidx)) = IDX (s.importLit.get! eidx) := by
    split
    · rfl
    · exact IDX_NOT _
  have hia : actF s.flags (IDX (s.importLit.get! eidx)).toNat = true := by simpa [isActive, varFlags, actF] using hna
  have hvx : s.ValidLit (if fp then s.importLit.get! eidx else NOT (s.importLit.get! eidx)) := by
    unfold ValidLit; rw [hidx]; exact h.act.core.bound _ hia
  obtain ⟨u1, u2, _, u4, u5, u6, u7, uE, uT, uL⟩ := luckyAssume_spec h hI hvx
    (unassigned_of_value h.inv.core hval' fp) (by unfold nvF; rw [hidx, hia]; rfl)
  have uF := internalAssume_fr s (if fp then s.importLit.get! eidx else NOT (s.importLit.get! eidx))
  generalize s.internalAssume (if fp then s.importLit.get! eidx else NOT (s.importLit.get! eidx)) = u
    at u1 u2 u4 u5 u6 u7 uE uT uL uF
  have hu0 : u.level ≠ 0 := by
    have := level_succ_pos h.inv; rw [← u4] at this; intro e; rw [e] at this; exact absurd this (by decide)
  have uL' : u.lvl (if fp then s.importLit.get! eidx else NOT (s.importLit.get! eidx)) = u.level.toNat := by
    rw [uL, u4, UInt32.toNat_add]; have := h.inv.level_small; simp; omega
  have mI := probingProp_irrMonoI u1 (Or.inl hu0)
  have vE := probingProp_lvlExact u1 uE
  have hlev := probingPropagate_level u1
  obtain ⟨m, hn, hc⟩ := probingProp_spec u1
  have hpe := probingProp_persist u1 _ uT
  generalize u.probingPropagate none true = R at m hn hc mI hpe vE hlev
  obtain ⟨v, d⟩ := R
  cases d with
  | none =>
    obtain ⟨v1, vp⟩ := hn rfl
    exact LStepOut.none v1 ((IrrMonoI.of_eq' u2 u5 u6 u7 uF).trans mI) ⟨vp, vE⟩
  | some d =>
    obtain ⟨a, ai, aim, amk, all, aac, ax⟩ := hc d rfl
    have hpos : 0 < v.level.toNat := by
      dsimp only at hlev; rw [hlev]; have := UInt32.lt_iff_toNat_lt.mp (level_succ_pos h.inv); rw [← u4] at this
      simpa using this
    have hfa := act_of_true a.cpre.inv aac hpe.1 (by rw [hpe.2, uL']; dsimp only at hlev; rw [← hlev]; exact hpos)
    exact (luckyConflict_spec a ai aim amk all aac ax _ hfa vE hpe.1
      (by rw [hpe.2, uL']; dsimp only at hlev; rw [hlev]) hpos).trans_left ((IrrMonoI.of_eq' u2 u5 u6 u7 uF).trans mI)

/-- The outcome of a lucky phase. -/
def LSatOut (Φ : (Nat → Bool) → Prop) (s : Solver) (r : UInt32 × Solver) : Prop :=
  (r.1 = 10 → SearchInv Φ r.2 ∧ IrrMonoI s r.2 ∧ LuckyI r.2) ∧ (r.1 = 20 → ¬ ∃ β, Φ β) ∧
  (r.1 = 0 → Flagged r.2 ∨ (SearchInv Φ r.2 ∧ IrrMonoI s r.2 ∧ LuckyI r.2 ∧ r.2.level = 0)) ∧
  (r.1 = 0 ∨ r.1 = 10 ∨ r.1 = 20)

theorem LSatOut.trans_left {Φ : (Nat → Bool) → Prop} {s t : Solver} {r : UInt32 × Solver}
    (m : IrrMonoI s t) (h : LSatOut Φ t r) : LSatOut Φ s r :=
  ⟨fun e => by obtain ⟨x, z, y⟩ := h.1 e; exact ⟨x, m.trans z, y⟩, h.2.1, fun e => by
    rcases h.2.2.1 e with h' | ⟨x, y, z⟩
    · exact Or.inl h'
    · exact Or.inr ⟨x, m.trans y, z⟩, h.2.2.2⟩

theorem luckySatLoop_spec {Φ : (Nat → Bool) → Prop} (fw fp : Bool) (n : Nat) :
    ∀ (s : Solver) (k : Nat), (Flagged s ∨ (SearchInv Φ s ∧ LuckyI s)) →
      LSatOut Φ s (luckySatLoopP fw fp n s k) := by
  intro s k
  fun_induction luckySatLoopP fw fp n s k with
  | case1 s k hf =>
    intro _
    refine ⟨fun e => by simp at e, fun e => by simp at e, fun _ => Or.inl ?_, Or.inl rfl⟩
    simp only [Bool.or_eq_true] at hf
    rcases hf with (e | e) | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  | case2 s k hf hk eidx r s' hst =>
    intro h
    have h' : SearchInv Φ s ∧ LuckyI s := by
      rcases h with e | e
      · exfalso; apply hf; rcases e with e | e | e <;> simp [e]
      · exact e
    have := luckyStep_spec h'.1 h'.2 eidx fp
    rw [hst] at this
    obtain ⟨o1, o2, o3, o4⟩ := this
    refine ⟨fun e => ?_, fun e => o2 (by simp at e; simp [e]), fun e => o4 (by simp at e; simp [e]), ?_⟩
    · rcases o3 r rfl with e' | e' <;> rw [e'] at e <;> simp at e
    · rcases o3 r rfl with e' | e'
      · exact Or.inl e'
      · exact Or.inr (Or.inr e')
  | case3 s k hf hk eidx s' hst ih =>
    intro h
    have h' : SearchInv Φ s ∧ LuckyI s := by
      rcases h with e | e
      · exfalso; apply hf; rcases e with e | e | e <;> simp [e]
      · exact e
    have := luckyStep_spec h'.1 h'.2 eidx fp
    rw [hst] at this
    obtain ⟨h1, m, hI⟩ := this.1 rfl
    exact (ih (Or.inr ⟨h1, hI⟩)).trans_left m
  | case4 s k hf hk =>
    intro h
    have h' : SearchInv Φ s ∧ LuckyI s := by
      rcases h with e | e
      · exfalso; apply hf; rcases e with e | e | e <;> simp [e]
      · exact e
    exact ⟨fun _ => ⟨h'.1, IrrMonoI.refl _, h'.2⟩, fun e => by simp at e, fun e => by simp at e,
      Or.inr (Or.inl rfl)⟩

/-! ### The uniform assignment (`no_all_negative_clauses` / `no_all_positive_clauses`) -/

theorem spTail_trailL (saved : Nat) (c : Option CRef) (s : Solver) (h0 : s.level ≠ 0) :
    (spTail saved c s).1.trailL = s.trailL := by
  unfold spTail updateConflictsAndTrail
  cases c <;> dsimp only <;> (repeat' split) <;> simp_all [flushTrail, trailL, updateSearchPropagationStatistics]

/-- Search propagation above the root level extends the trail. -/
theorem searchPropagate_trailExt {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s)
    (hinv : ∀ c, s.InDB c → s.InvS c) (h0 : s.level ≠ 0) :
    ∃ ext, s.searchPropagate.1.trailL = s.trailL ++ ext := by
  rw [searchPropagate_eq]
  have hs1 : SInv Φ { s with ticks := 0 } :=
    Same.sinv (t := { s with ticks := 0 }) (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hs
  have L := searchPropagateLoop_spec (Φ := Φ) s.vars.toNat { s with ticks := 0 } s.propagate hs1 rfl
    (Nat.le_refl _) hs.levelOK.propLe hinv
  generalize searchPropagateLoop s.vars.toNat { s with ticks := 0 } s.propagate = r at L
  obtain ⟨s2, conflict, i⟩ := r
  obtain ⟨-, hfr, -, -, -, ⟨ext, hext⟩, -⟩ := L
  rw [searchPropFinish_eq, spTail_trailL _ _ _ (by show s2.level ≠ 0; rw [hfr.level]; exact h0)]
  exact ⟨ext, hext⟩

/-- Search propagation above the root level keeps the decisions. -/
theorem searchPropagate_decT {Φ : (Nat → Bool) → Prop} {u : Solver} (hs : SInv Φ u)
    (hinv : ∀ c, u.InDB c → u.InvS c) (h0 : u.level ≠ 0) {β : Nat → Bool} (hD : DecT β u) :
    DecT β u.searchPropagate.1 := by
  have sp := searchPropagate_spec hs hinv
  obtain ⟨ext, hext⟩ := searchPropagate_trailExt hs hinv h0
  have hfr : u.searchPropagate.1.framesL = u.framesL := by unfold framesL; rw [sp.frameTrail]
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
    {β : Nat → Bool} (hD : DecT β u) : DecT β (u.probingPropagate none true).1 := by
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
      SearchInv Φ (luckyAssignLoop pos n s i) ∧ IrrMonoI s (luckyAssignLoop pos n s i) ∧
        LuckyI (luckyAssignLoop pos n s i) := by
  intro s i
  fun_induction luckyAssignLoop pos n s i with
  | case1 s i hi idx hact ih => exact ih
  | case2 s i hi idx hact hval ih => exact ih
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
    obtain ⟨u1, u2, _, u4, u5, u6, u7, uE, -, -⟩ := luckyAssume_spec h hI hvx hun hN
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
    have hnone : (u.probingPropagate none true).2 = none := by
      obtain ⟨e1, -, -, -⟩ := probingPropagate_sf u
      have sp := searchPropagate_spec m1'.inv m1'.invS
      cases e : (u.probingPropagate none true).2 with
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
    have M : IrrMonoI s (u.probingPropagate none true).1 := (IrrMonoI.of_eq' u2 u5 u6 u7 uF).trans mI
    obtain ⟨r1, r2, r3⟩ := ih v1 w1 ⟨vp, vE⟩ (probingProp_decT u1' hu0 hD1)
      (fun l hl => M.1.1.roots l (hT l hl))
    exact ⟨r1, M.trans r2, r3⟩
  | case4 s i hi => intro h _ hI _ _; exact ⟨h, IrrMonoI.refl _, hI⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-- The uniform phases. With no live redundant large clause (`first_reducible` invalid), the
  checks guarantee that the uniform assignment satisfies the database (`luckyModel_sat`). -/
theorem luckyAssignPhase_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) (hI : LuckyI s)
    (h0 : s.level = 0) (hi : s.inconsistent = false) (hfr : s.firstReducible = INVALID_REF) :
    (SearchInv Φ s.luckyAssignPhase.2 ∧ IrrMonoI s s.luckyAssignPhase.2 ∧ LuckyI s.luckyAssignPhase.2) ∧
    (s.luckyAssignPhase.1 = 0 ∨ s.luckyAssignPhase.1 = 10) ∧
    (s.luckyAssignPhase.1 = 0 → s.luckyAssignPhase.2 = s) := by
  have hnr : ∀ r, s.LiveRef r → s.arena.redundant r = false := by
    intro r hr; cases e : s.arena.redundant r
    · rfl
    · exact absurd hfr (h.x.fr.le r hr e).1
  have key : ∀ b, s.existsLargeAllPolarity b = false → s.luckyBinAny b s.vars.toNat 0 = false →
      SearchInv Φ (s.luckyAssignAll b) ∧ IrrMonoI s (s.luckyAssignAll b) ∧ LuckyI (s.luckyAssignAll b) := by
    intro b hL hB
    exact luckyAssignLoop_spec b s.vars.toNat (luckyModel_sat h h0 hI.1 hnr hL hB) h.inv.core h0 h.inv.levelOK
      s 0 h (h.lmodels h0 hi) hI (fun L _ _ hL hLe _ _ => by rw [h0] at hLe; simp at hLe; omega) (fun _ hl => hl)
  unfold luckyAssignPhase
  split
  · rename_i hc
    unfold noAllNegativeClauses at hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact ⟨key true hc.1 hc.2, Or.inr rfl, fun e => by simp at e⟩
  split
  · rename_i hc
    unfold noAllPositiveClauses at hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact ⟨key false hc.1 hc.2, Or.inr rfl, fun e => by simp at e⟩
  · exact ⟨⟨h, IrrMonoI.refl _, hI⟩, Or.inl rfl, fun _ => rfl⟩

theorem luckySatisfiable_spec {Φ : (Nat → Bool) → Prop} {s : Solver}
    (h : Flagged s ∨ (SearchInv Φ s ∧ LuckyI s)) (fw fp : Bool) : LSatOut Φ s (s.luckySatisfiableP fw fp) :=
  luckySatLoop_spec fw fp _ s 0 h

theorem LSatOut.chain {Φ : (Nat → Bool) → Prop} {s : Solver} {r1 : UInt32} {t : Solver}
    (h : LSatOut Φ s (r1, t)) (f : Solver → UInt32 × Solver)
    (hf : ∀ t, SearchInv Φ t → LuckyI t → LSatOut Φ t (f t))
    (hff : ∀ t, Flagged t → f t = (0, t)) :
    LSatOut Φ s (match (r1, t) with | (0, t) => f t | r => r) := by
  by_cases e : r1 = 0
  · subst e
    show LSatOut Φ s (f t)
    rcases h.2.2.1 rfl with hfl | ⟨h1, m, hI, -⟩
    · rw [hff t hfl]
      exact ⟨fun e => by simp at e, fun e => by simp at e, fun _ => Or.inl hfl, Or.inl rfl⟩
    · exact (hf t h1 hI).trans_left m
  · have : (match (r1, t) with | (0, t) => f t | r => r) = (r1, t) := by
      split
      · rename_i heq; simp at heq; exact absurd heq.1 e
      · rfl
    rw [this]; exact h

theorem luckySatisfiable_flagged (t : Solver) (h : Flagged t) (fw fp : Bool) : t.luckySatisfiableP fw fp = (0, t) := by
  unfold luckySatisfiableP; rw [luckySatLoopP, ite_eq_left (by rcases h with e | e | e <;> simp [e])]

theorem lsat_step {Φ : (Nat → Bool) → Prop} (fw fp : Bool) (f : Solver → UInt32 × Solver)
    (hf : ∀ t, SearchInv Φ t → LuckyI t → LSatOut Φ t (f t)) (hff : ∀ t, Flagged t → f t = (0, t)) :
    (∀ u, SearchInv Φ u → LuckyI u →
      LSatOut Φ u (match u.luckySatisfiableP fw fp with | (0, s) => f s | r => r)) ∧
    (∀ u, Flagged u → (match u.luckySatisfiableP fw fp with | (0, s) => f s | r => r) = (0, u)) := by
  refine ⟨fun u hu hu' => ?_, fun u hu => ?_⟩
  · have h1 := luckySatisfiable_spec (Φ := Φ) (Or.inr ⟨hu, hu'⟩) fw fp
    generalize u.luckySatisfiableP fw fp = R at h1
    obtain ⟨r1, t⟩ := R
    exact h1.chain f hf hff
  · rw [luckySatisfiable_flagged u hu]; exact hff u hu

theorem luckySatPhases_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) (hI : LuckyI s) :
    LSatOut Φ s s.luckySatPhasesP := by
  have l3 := lsat_step (Φ := Φ) false false (fun y => y.luckySatisfiableP false true)
    (fun y hy hy' => luckySatisfiable_spec (Or.inr ⟨hy, hy'⟩) false true)
    (fun y hy => luckySatisfiable_flagged y hy _ _)
  have l2 := lsat_step (Φ := Φ) true true _ l3.1 l3.2
  have l1 := lsat_step (Φ := Φ) true false _ l2.1 l2.2
  exact l1.1 s h hI

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-- The outcome of `kissat_lucky`. -/
def LuckyOut (Φ : (Nat → Bool) → Prop) (s : Solver) (r : UInt32 × Solver) : Prop :=
  (r.1 = 10 → SATState Φ s r.2) ∧ (r.1 = 20 → ¬ ∃ β, Φ β) ∧
  (r.1 = 0 → Flagged r.2 ∨ (SearchInv Φ r.2 ∧ IMono s r.2 ∧ (s.inconsistent = false → r.2.inconsistent = false) ∧
    r.2.options = s.options ∧ r.2.stable = s.stable ∧ r.2.level = 0 ∧ r.2.propagate = r.2.trailL.length ∧
    r.2.firstReducible = s.firstReducible))

theorem Flagged.setProbing {t : Solver} (h : Flagged t) (b : Bool) : Flagged { t with probing := b } := h

/-- `kissat_lucky` on a propagated root state without live redundant large clauses (`first_reducible`
  invalid: before the search only units are learned). -/
theorem lucky_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) (hp : s.propagate = s.trailL.length)
    (h0 : s.level = 0) (hfr : s.firstReducible = INVALID_REF) : LuckyOut Φ s s.luckyP := by
  unfold luckyP
  by_cases hi : s.inconsistent = true
  · rw [ite_eq_left hi]
    exact ⟨fun e => by simp at e, fun e => by simp at e, fun _ => Or.inr ⟨h, IMono.refl _, id, rfl, rfl, h0, hp, rfl⟩⟩
  rw [ite_eq_right hi]
  by_cases hf : (s.overflowed || s.outOfResources || s.notPorted) = true
  · rw [ite_eq_left hf]
    exact ⟨fun e => by simp at e, fun e => by simp at e, fun _ => Or.inr ⟨h, IMono.refl _, id, rfl, rfl, h0, hp, rfl⟩⟩
  rw [ite_eq_right hf]
  by_cases hl : (s.options.lucky == 0) = true
  · rw [ite_eq_left hl]
    exact ⟨fun e => by simp at e, fun e => by simp at e, fun _ => Or.inr ⟨h, IMono.refl _, id, rfl, rfl, h0, hp, rfl⟩⟩
  rw [ite_eq_right hl]
  have h0' := h.setProbing true
  have m0 : IMono s { s with probing := true } := ⟨IrrMono.of_eq rfl rfl rfl, ⟨rfl, rfl, rfl⟩⟩
  have hI0 : LuckyI ({ s with probing := true } : Solver) := ⟨hp, lvlExact_level0 h0'.inv.levelOK h0⟩
  obtain ⟨a1, a2, _⟩ := luckyAssignPhase_spec h0' hI0 h0 (by simpa using hi) hfr
  dsimp only
  generalize ({ s with probing := true } : Solver).luckyAssignPhase = R at a1 a2
  obtain ⟨res, u⟩ := R
  dsimp only at a1 a2 ⊢
  have hu : SearchInv Φ u ∧ IrrMonoI s u ∧ LuckyI u :=
    ⟨a1.1, (IrrMonoI.of_eq' m0 rfl rfl rfl rfl).trans a1.2.1, a1.2.2⟩
  have hL : LSatOut Φ u (if res == 0 then u.luckySatPhasesP else (res, u)) := by
    split
    · exact luckySatPhases_spec hu.1 hu.2.2
    · rename_i hz
      have : res = 10 := by rcases a2 with e | e; simp [e] at hz; exact e
      subst this
      exact ⟨fun _ => ⟨hu.1, IrrMonoI.refl _, hu.2.2⟩, fun e => by simp at e, fun e => by simp at e,
        Or.inr (Or.inl rfl)⟩
  generalize (if res == 0 then u.luckySatPhasesP else (res, u)) = R at hL
  obtain ⟨r, v⟩ := R
  obtain ⟨l1, l2, l3, l4⟩ := hL
  dsimp only at l1 l2 l3 l4 ⊢
  by_cases hc : (r == 10 && !v.luckyComplete) = true
  · rw [ite_eq_left hc]
    exact ⟨fun e => by simp at e, fun e => by simp at e, fun _ => Or.inl (Or.inr (Or.inr rfl))⟩
  rw [ite_eq_right hc]
  refine ⟨fun e => ?_, fun e => l2 e, fun e => ?_⟩
  · obtain ⟨v1, v2, -⟩ := l1 e
    have hcomp : v.luckyComplete = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      cases hv : v.luckyComplete
      · exact absurd ⟨e, hv⟩ hc
      · rfl
    unfold luckyComplete at hcomp
    simp only [Bool.and_eq_true, beq_iff_eq] at hcomp
    have hv := v1.setProbing false
    exact ⟨hv.inv, hv.invS, by show v.propagate = v.trailL.length; rw [hcomp.2, length_trailL],
      hcomp.1, ((hu.2.1.trans v2).1.trans (⟨IrrMono.of_eq rfl rfl rfl, ⟨rfl, rfl, rfl⟩⟩ :
        IMono v { v with probing := false })).cov hv.inv.core, hv.imp, hv.act⟩
  · rcases l3 e with hf | ⟨v1, v2, v3, v4⟩
    · exact Or.inl hf
    · exact Or.inr ⟨v1.setProbing false, (hu.2.1.trans v2).1.trans ⟨IrrMono.of_eq rfl rfl rfl, ⟨rfl, rfl, rfl⟩⟩,
        fun e => (hu.2.1.trans v2).2.1 e, (hu.2.1.trans v2).2.2.1, (hu.2.1.trans v2).2.2.2.1, v4, v3.1,
        (hu.2.1.trans v2).2.2.2.2⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

/-! ### The preconditions of the lucky analyses (`LuckyPre`)

Every analysis of lucky starts from a conflict found by propagation, so it gets `AStepPre` and the
activity invariant from `probingProp_spec`, hence `AnaPre` (`anaPre_of`). -/

theorem luckyRootPre_of {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) : LuckyRootPre s := by
  intro t d hp
  obtain ⟨-, -, hc⟩ := probingProp_spec h
  obtain ⟨a, -, -, -, -, aac, -⟩ := hc d (by rw [hp])
  rw [hp] at a aac
  exact anaPre_of a aac

theorem luckyFailedPre_of {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (hA : AStepPre Φ s c)
    (hinc : s.inconsistent = true → ¬ ∃ β, Φ β) (himp : ImportOK s)
    (hmk : MarksClean s) (hll : LLOK s) (hact : ActInv s) (hx : XInv s) : LuckyFailedPre s c := by
  refine ⟨anaPre_of hA hact, fun h hr hf => ?_⟩
  rw [analyze_eqP] at hr hf ⊢
  obtain ⟨-, a2, a3⟩ := searchAnalyze_spec hA hinc himp hmk hll hact hx
  generalize s.analyzeP c = A at a2 a3 hr hf ⊢
  obtain ⟨r, w⟩ := A
  dsimp only at a2 a3 hr hf ⊢
  have h0 : r = 0 := by rcases a2 with e | e; exact e; exact absurd e hr
  rcases a3 h0 with hfl | ⟨w1, -, -⟩
  · exfalso; rcases hfl with e | e | e <;> simp [e] at hf
  · exact luckyRootPre_of w1

theorem luckyStepPre_of {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) (hI : LuckyI s)
    (eidx : Nat) (fp : Bool) : LuckyStepPre s eidx fp := by
  intro _ _ hna hval t c hp
  have hval' : s.value (s.importLit.get! eidx) = 0 := by simpa using hval
  have hidx : IDX (if fp then s.importLit.get! eidx else NOT (s.importLit.get! eidx)) = IDX (s.importLit.get! eidx) := by
    split
    · rfl
    · exact IDX_NOT _
  have hia : actF s.flags (IDX (s.importLit.get! eidx)).toNat = true := by simpa [isActive, varFlags, actF] using hna
  have hvx : s.ValidLit (if fp then s.importLit.get! eidx else NOT (s.importLit.get! eidx)) := by
    unfold ValidLit; rw [hidx]; exact h.act.core.bound _ hia
  obtain ⟨u1, -, -, u4, -, -, -, -, -, -⟩ := luckyAssume_spec h hI hvx
    (unassigned_of_value h.inv.core hval' fp) (by unfold nvF; rw [hidx, hia]; rfl)
  generalize s.internalAssume (if fp then s.importLit.get! eidx else NOT (s.importLit.get! eidx)) = u at u1 u4 hp
  have hlev := probingPropagate_level u1
  obtain ⟨-, -, hc⟩ := probingProp_spec u1
  obtain ⟨a, ai, aim, amk, all, aac, ax⟩ := hc c (by rw [hp])
  rw [hp] at a ai aim amk all aac ax hlev
  intro hn
  have hpos : 0 < t.level.toNat := by
    dsimp only at hlev; rw [hlev]; have := UInt32.lt_iff_toNat_lt.mp (level_succ_pos h.inv); rw [← u4] at this
    simpa using this
  have h1 : t.level = 1 := by
    apply UInt32.toNat_inj.mp
    have := (not_congr UInt32.lt_iff_toNat_lt).mp hn; simp at this; simp; omega
  exact luckyFailedPre_of a ai aim amk all aac ax

theorem satPre_of {Φ : (Nat → Bool) → Prop} (fw fp : Bool) (n : Nat) {s : Solver} {k : Nat} {t : Solver} {j : Nat}
    (hr : SatReach fw fp n s k t j) : (Flagged s ∨ (SearchInv Φ s ∧ LuckyI s)) →
    (t.overflowed || t.outOfResources || t.notPorted) = false → j < n →
    LuckyStepPre t (if fw then j else n - 1 - j) fp := by
  induction hr with
  | here s k =>
    intro hs hf _
    rcases hs with hfl | ⟨h1, h2⟩
    · exfalso; rcases hfl with e | e | e <;> simp [e] at hf
    · exact luckyStepPre_of h1 h2 _ _
  | @step s0 k0 _ _ _ hf0 _ h e _ ih =>
    intro hs
    rcases hs with hfl | ⟨h1, h2⟩
    · exfalso; rcases hfl with e' | e' | e' <;> simp [e'] at hf0
    · have := luckyStep_spec h1 h2 (if fw then k0 else n - 1 - k0) fp
      rw [← luckyStep_eqP _ _ _ h, e] at this
      obtain ⟨x, -, y⟩ := this.1 rfl
      exact ih (Or.inr ⟨x, y⟩)

theorem satisfiablePre_of {Φ : (Nat → Bool) → Prop} (fw fp : Bool) {s : Solver}
    (hs : Flagged s ∨ (SearchInv Φ s ∧ LuckyI s)) : SatisfiablePre fw fp s :=
  fun _ _ hr => satPre_of fw fp _ hr hs

theorem thenPre_of {Φ : (Nat → Bool) → Prop} (fw fp : Bool) {Q : Solver → Prop}
    (hQ : ∀ t, (Flagged t ∨ (SearchInv Φ t ∧ LuckyI t)) → Q t) {s : Solver}
    (hs : Flagged s ∨ (SearchInv Φ s ∧ LuckyI s)) : ThenPre fw fp Q s := by
  refine ⟨satisfiablePre_of fw fp hs, fun h e => hQ _ ?_⟩
  rw [luckySatisfiable_eqP] at e ⊢
  rcases hs with hf | hs
  · rw [luckySatisfiable_flagged _ hf]; exact Or.inl hf
  · rcases (luckySatisfiable_spec (Φ := Φ) (Or.inr hs) fw fp).2.2.1 e with f | ⟨x, -, y, -⟩
    · exact Or.inl f
    · exact Or.inr ⟨x, y⟩

theorem phasesPre_of {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : Flagged s ∨ (SearchInv Φ s ∧ LuckyI s)) :
    PhasesPre s :=
  thenPre_of true false (fun _ h1 => thenPre_of true true (fun _ h2 => thenPre_of false false
    (fun _ h3 => satisfiablePre_of false true h3) h2) h1) hs

/-- The precondition of `kissat_lucky` from the search invariants. -/
theorem luckyPre_of {Φ : (Nat → Bool) → Prop} {s : Solver} (h : SearchInv Φ s) (hp : s.propagate = s.trailL.length)
    (h0 : s.level = 0) (hfr : s.firstReducible = INVALID_REF) : LuckyPre s := by
  intro hi _ _ _
  have h0' := h.setProbing true
  have hI0 : LuckyI ({ s with probing := true } : Solver) := ⟨hp, lvlExact_level0 h0'.inv.levelOK h0⟩
  obtain ⟨a1, -, -⟩ := luckyAssignPhase_spec h0' hI0 h0 hi hfr
  exact phasesPre_of (Φ := Φ) (Or.inr ⟨a1.1, a1.2.2⟩)

end Solver
end LeanKissat
