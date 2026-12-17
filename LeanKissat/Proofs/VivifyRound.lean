import LeanKissat.Proofs.VivifySched

/-!
# Vivification rounds (`kissat_vivify`)

A round (`vivify_round`) sets up the candidates (`roundSetup_spec`) and vivifies them one by one
(`vivifyRoundLoop_spec`); the tiers are run in stages (`vivifyRounds_spec`). `vivify_ok'`: the
vivification step keeps the probing invariants.
-/

namespace LeanKissat
namespace Solver
open Arena

theorem VC.setVivify {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : VC Φ s0 t) {r : Ref} (hr : r ∈ t.refsL)
    (b : Bool) : VC Φ s0 { t with arena := t.arena.setVivify r b } ∧
      ({ t with arena := t.arena.setVivify r b } : Solver).refsL = t.refsL := by
  have hA := setVivify_af t r b h.vb.inv.layout hr
  exact ⟨⟨h.vb.of_af hA rfl rfl, h.prop, h.clean, h.clauseEmpty, h.marks, h.anaEmpty⟩, hA.refsL⟩

/-- The state during a vivification round: refuted at the root, or a round state. -/
def RRes (Φ : (Nat → Bool) → Prop) (s0 f : Solver) : Prop :=
  (f.inconsistent = true ∧ (¬ ∃ β, Φ β) ∧ f.level = 0 ∧ f.outOfResources = false) ∨ (VC Φ s0 f ∧ f.outOfResources = false)

theorem mem_of_mem_pop {α : Type} {a : Array α} {x : α} (h : x ∈ a.pop.toList) : x ∈ a.toList := by
  rw [Array.toList_pop] at h; exact List.dropLast_subset _ h

theorem back!_mem {α : Type} [Inhabited α] {a : Array α} (h : a.size ≠ 0) : a.back! ∈ a.toList := by
  have : a.back! = a[a.size - 1] := by
    simp only [Array.back!]; exact getElem!_pos a (a.size - 1) (by omega)
  rw [this]; exact Array.mem_toList_iff.mpr (Array.getElem_mem _)

/-- Popping the last element of a list of distinct elements. -/
theorem pop_nodup_ne {α : Type} [Inhabited α] {a : Array α} (h : a.size ≠ 0) (hnd : a.toList.Nodup) :
    a.pop.toList.Nodup ∧ ∀ x ∈ a.pop.toList, x ≠ a.back! := by
  have hne : a.toList ≠ [] := by intro e; apply h; rw [← Array.length_toList, e]; rfl
  have e1 : a.back! = a.toList.getLast hne := by
    have : a.back! = a[a.size - 1] := by
      simp only [Array.back!]; exact getElem!_pos a (a.size - 1) (by omega)
    rw [this, List.getLast_eq_getElem]; simp
  have e2 : a.toList = a.pop.toList ++ [a.back!] := by
    rw [Array.toList_pop, e1, List.dropLast_concat_getLast]
  rw [e2, List.nodup_append] at hnd
  exact ⟨hnd.1, fun x hx => hnd.2.2 x hx _ (List.mem_singleton_self _)⟩

/-- The candidate loop of a vivification round: the scheduled candidates are distinct live clauses
  with the one-watch property, and vivifying one keeps the other live clauses live with the
  one-watch property. -/
theorem vivifyRoundLoop_spec {Φ : (Nat → Bool) → Prop} {s0 : Solver} (limit : UInt64) (counts : Array UInt32) :
    ∀ (schedule : Array Ref) (tried vivified : Nat) (s : Solver), VC Φ s0 s →
    s.outOfResources = false → schedule.toList.Nodup → (∀ c ∈ schedule.toList, s.LiveRef c) →
    (∀ c ∈ schedule.toList, s.OW c) →
    RRes Φ s0 (vivifyRoundLoopG limit counts schedule tried vivified s).1 := by
  intro schedule tried vivified s
  fun_induction vivifyRoundLoopG limit counts schedule tried vivified s with
  | case1 => intro hC hoor _ _ _; exact Or.inr ⟨hC, hoor⟩
  | case2 => intro hC hoor _ _ _; exact Or.inr ⟨hC, hoor⟩
  | case3 => intro hC hoor _ _ _; exact Or.inr ⟨hC, hoor⟩
  | case4 sch t vv s hsz _ _ cand sch' t' s' res hvc vv' _ =>
    intro hC hoor _ hsch how
    have hres := vivifyClause_spec hC hoor (hsch _ (back!_mem hsz)) (how _ (back!_mem hsz)) counts
    rw [hvc] at hres
    rcases hres with h | ⟨h1, h2, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2⟩
  | case5 sch t vv s hsz _ _ cand sch' t' s' res hvc vv' hni s'' ih =>
    intro hC hoor hnd hsch how
    have hlive : s.LiveRef sch.back! := hsch _ (back!_mem hsz)
    have hres := vivifyClause_spec hC hoor hlive (how _ (back!_mem hsz)) counts
    rw [hvc] at hres
    rcases hres with ⟨h1, _⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact absurd h1 (by simpa using hni)
    · have hm : sch.back! ∈ s'.refsL := by rw [h3]; exact hlive.1
      obtain ⟨k1, _⟩ := h1.setVivify hm false
      have hA := setVivify_af s' sch.back! false h1.vb.inv.layout hm
      obtain ⟨hnd', hne⟩ := pop_nodup_ne hsz hnd
      refine ih k1 h2 hnd' (fun c hc => (hA.liveRef c).mpr (h4 c (hsch c (mem_of_mem_pop hc)) (hne c hc)))
        (fun c hc => ?_)
      have hcs := hsch c (mem_of_mem_pop hc)
      have hw : s'.OW c := h5 c hcs (hne c hc) (how c (mem_of_mem_pop hc) _)
      have hcl := hA.clauseL c (h4 c hcs (hne c hc)).1
      have ea : ({ s' with arena := s'.arena.setVivify sch.back! false } : Solver).asg = s'.asg := rfl
      exact hw.congr ea hcl

/-- The search invariant at the root from the root-level invariants without the analysis. -/
theorem SearchInvX.toSearchInv {Φ : (Nat → Bool) → Prop} {t : Solver} (h : SearchInvX Φ t)
    (hc : ∀ i b, AnaBit b → t.abit i b = false) (he : t.clause.size = 0) (ha : t.analyzed.size = 0) :
    SearchInv Φ t :=
  ⟨h.inv, h.invS, hc, he, h.incons, h.watching, h.imp, h.marks, h.ll, h.act, h.x, h.levelsEmpty, h.shrinkEmpty, ha, h.cap⟩

/-- A round state at the root is a probing state. -/
theorem VC.pgood {Φ : (Nat → Bool) → Prop} {S t : Solver} (h : VC Φ S t) (hl : t.level = 0) : PGood Φ S t := by
  refine ⟨fun e => by rw [h.vb.incons] at e; exact absurd e (by simp), fun _ => ?_⟩
  exact ⟨(h.vb.toX hl h.prop h.marks).toSearchInv h.clean h.clauseEmpty h.anaEmpty, h.vb.cont, hl, h.prop, h.vb.unfl⟩

/-- The end of a round: backtracking to the root. -/
theorem RRes.final {Φ : (Nat → Bool) → Prop} {S s : Solver} (h : RRes Φ S s) :
    PGood Φ S (if s.level != 0 then s.backtrackWithoutUpdatingPhases 0 else s) ∧
      (if s.level != 0 then s.backtrackWithoutUpdatingPhases 0 else s).outOfResources = false := by
  rcases h with ⟨hi, hu, hl, hoor⟩ | ⟨hC, hoor⟩
  · rw [ite_eq_right (by simp [hl])]
    exact ⟨⟨fun _ => ⟨hu, hl⟩, fun e => by rw [hi] at e; exact absurd e (by simp)⟩, hoor⟩
  · by_cases hl : s.level = 0
    · rw [ite_eq_right (by simp [hl])]; exact ⟨hC.pgood hl, hoor⟩
    · rw [ite_eq_left (by simp [hl])]
      have h0 : (0 : UInt32).toNat < s.level.toNat := by
        have : s.level.toNat ≠ 0 := fun e => hl (UInt32.toNat_inj.mp (by simpa using e))
        simp; omega
      obtain ⟨hV, hB⟩ := hC.vb.backtrack_lt h0
      obtain ⟨n1, n2, _⟩ := backtrack_oor_refs s 0
      exact ⟨VC.pgood ⟨hV, hB.prop, fun v b hb => by unfold abit abits; rw [hB.bits]; exact hC.clean v b hb,
        by rw [n2]; exact hC.clauseEmpty, hC.marks.congr hB.marks (backtrack_vars _ _),
        by rw [anaSide_analyzed (backtrack_anaSide _ _)]; exact hC.anaEmpty⟩ hB.level, by rw [n1]; exact hoor⟩


theorem vivifyRound_eq (s : Solver) (v : Vivifier) (limit : UInt64) :
    s.vivifyRoundG v limit =
      if v.tier != 0 && s.stats.clauses_redundant == 0 then (s, v) else
      let r := vivifyRoundLoopG limit (roundSetupG s v).2.counts (roundSetupG s v).2.schedule 0 0 (roundSetupG s v).1
      (if r.1.level != 0 then r.1.backtrackWithoutUpdatingPhases 0 else r.1,
        { (roundSetupG s v).2 with schedule := r.2.1, tried := r.2.2.1, vivified := r.2.2.2 }) := by
  unfold vivifyRoundG roundSetupG
  rfl

/-- A vivification round keeps the probing invariants. -/
theorem vivifyRound_spec {Φ : (Nat → Bool) → Prop} {S t : Solver} (hP : PGood Φ S t) (hc : t.inconsistent = false)
    (hoor : t.outOfResources = false) (v : Vivifier) (limit : UInt64) :
    PGood Φ S (t.vivifyRoundG v limit).1 ∧ (t.vivifyRoundG v limit).1.outOfResources = false := by
  rw [vivifyRound_eq]
  split
  · exact ⟨hP, hoor⟩
  obtain ⟨hC, hn, hnd, hsch, how⟩ := roundSetup_spec hP hc hoor v
  exact RRes.final (vivifyRoundLoop_spec limit _ _ 0 0 _ hC hn hnd hsch how)


theorem PGood.sfr {Φ : (Nat → Bool) → Prop} {S t u : Solver} (h : PGood Φ S t) (hs : SFr u t) : PGood Φ S u := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [Flg.inconsistent hs.flg] at e
    obtain ⟨a, b⟩ := h.1 e
    exact ⟨a, by rw [hs.same.level]; exact b⟩
  rw [Flg.inconsistent hs.flg] at e
  obtain ⟨a, b, c, d, g⟩ := h.2 e
  exact ⟨hs.searchInv a, b.trans (hs.imono.cont (hs.searchInv a).inv.core), by rw [hs.same.level]; exact c,
    by rw [hs.same.propagate, d]; simp [trailL, hs.same.asg], by rw [hs.same.asg]; exact g⟩

theorem PRes.good {Φ : (Nat → Bool) → Prop} {S t : Solver} (h : PRes Φ S t) (hoor : t.outOfResources = false) :
    PGood Φ S t := by
  rcases h with h | h
  · rw [hoor] at h; exact absurd h (by simp)
  · exact h

theorem budgetRound_spec {Φ : (Nat → Bool) → Prop} {S s : Solver} (hP : PGood Φ S s) (hoor : s.outOfResources = false)
    (v : Vivifier) (limit total : UInt64) (sum b : Float) (run : Bool) (hc : run = true → s.inconsistent = false)
    (v' : Vivifier) :
    PGood Φ S (s.vivifyBudgetRoundG v limit total sum b run v').1 ∧
      (s.vivifyBudgetRoundG v limit total sum b run v').1.outOfResources = false := by
  unfold vivifyBudgetRoundG
  split
  · rename_i h; exact vivifyRound_spec hP (hc h) hoor v' _
  · exact ⟨hP, hoor⟩

theorem run_incons {a : Bool} {s : Solver} (h : (a && !s.inconsistent && !s.terminationFlagged) = true) :
    s.inconsistent = false := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1.2

theorem roundsIrr_spec {Φ : (Nat → Bool) → Prop} {S : Solver} {R : Solver × Vivifier × UInt64}
    (h : PGood Φ S R.1 ∧ R.1.outOfResources = false) (total : UInt64) (sum irr : Float) :
    PGood Φ S (vivifyRoundsIrrG R total sum irr) ∧ (vivifyRoundsIrrG R total sum irr).outOfResources = false := by
  unfold vivifyRoundsIrrG
  split
  · rename_i hc
    have hr := budgetRound_spec h.1 h.2 R.2.1 R.2.2 total sum irr true (fun _ => run_incons hc)
      { clearVivifier R.2.1 with tier := 0 }
    exact ⟨hr.1.sfr (by sf_rfl), hr.2⟩
  · exact h

theorem rounds3_spec {Φ : (Nat → Bool) → Prop} {S : Solver} {R : Solver × Vivifier × UInt64}
    (h : PGood Φ S R.1 ∧ R.1.outOfResources = false) (total : UInt64) (sum t3 irr : Float) :
    PGood Φ S (vivifyRounds3G R total sum t3 irr) ∧ (vivifyRounds3G R total sum t3 irr).outOfResources = false := by
  unfold vivifyRounds3G
  exact roundsIrr_spec (budgetRound_spec h.1 h.2 _ _ _ _ _ _ run_incons _) _ _ _

theorem rounds2_spec {Φ : (Nat → Bool) → Prop} {S : Solver} {R : Solver × Vivifier × UInt64}
    (h : PGood Φ S R.1 ∧ R.1.outOfResources = false) (total : UInt64) (sum t2 t3 irr : Float) :
    PGood Φ S (vivifyRounds2G R total sum t2 t3 irr) ∧ (vivifyRounds2G R total sum t2 t3 irr).outOfResources = false := by
  unfold vivifyRounds2G
  exact rounds3_spec (budgetRound_spec h.1 h.2 _ _ _ _ _ _ run_incons _) _ _ _ _

/-- The rounds of `kissat_vivify` keep the probing invariants. -/
theorem vivifyRounds_spec {Φ : (Nat → Bool) → Prop} {S t : Solver} (hP : PGood Φ S t) (hoor : t.outOfResources = false)
    (hc : t.inconsistent = false) (total limit : UInt64) (sum t1 t2 t3 irr : Float) :
    PGood Φ S (t.vivifyRoundsG total limit sum t1 t2 t3 irr) := by
  unfold vivifyRoundsG
  exact (rounds2_spec (budgetRound_spec hP hoor _ _ _ _ _ _ (fun _ => hc) _) _ _ _ _ _).1

theorem vivify_ok' (Φ : (Nat → Bool) → Prop) (s0 : Solver) : PStepOK Φ s0 vivifyG := by
  intro t hoor hP
  unfold vivifyG
  split
  · exact Or.inr hP
  split
  · exact Or.inr hP
  split
  · exact Or.inr hP
  rename_i hinc _ _
  have hc : t.inconsistent = false := by simpa using hinc
  generalize hd : t.delays.vivifyirr = d
  dsimp (config := { proj := false, beta := true, eta := false, zeta := true, iota := false }) only
  repeat' split
  all_goals first
    | exact Or.inr hP
    | exact Or.inr (hP.sfr (by sf_rfl))
    | (refine Or.inr ?_
       apply vivifyRounds_spec
       all_goals (repeat' split)
       all_goals first | exact hP | exact hP.sfr (by sf_rfl) | exact hoor | exact hc)

end Solver
end LeanKissat
