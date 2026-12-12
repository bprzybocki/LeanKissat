import LeanKissat.Proofs.VivifySched

/-!
# Vivification rounds (`kissat_vivify`)

A round (`vivify_round`) sets up the candidates (`roundSetup_spec`) and vivifies them one by one
(`vivifyRoundLoop_spec`); the tiers are run in stages (`vivifyRounds_spec`). `vivify_ok'`: the
vivification step keeps the probing invariants or stops.
-/

namespace LeanKissat
namespace Solver
open Arena

theorem VC.setVivify {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : VC Φ s0 t) {r : Ref} (hr : r ∈ t.refsL)
    (b : Bool) : VC Φ s0 { t with arena := t.arena.setVivify r b } ∧
      ({ t with arena := t.arena.setVivify r b } : Solver).refsL = t.refsL := by
  have hA := setVivify_af t r b h.vb.inv.layout hr
  exact ⟨⟨h.vb.of_af hA rfl rfl, h.prop, h.clean, h.clauseEmpty, h.marks, h.anaEmpty⟩, hA.refsL⟩

/-- The state during a vivification round: stopped, refuted at the root, or a round state. -/
def RRes (Φ : (Nat → Bool) → Prop) (s0 f : Solver) : Prop :=
  f.notPorted = true ∨ (f.inconsistent = true ∧ (¬ ∃ β, Φ β) ∧ f.level = 0) ∨ (VC Φ s0 f ∧ f.notPorted = false)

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

/-- The candidate loop of a vivification round: the scheduled candidates are distinct live clauses,
  and vivifying one keeps the other live clauses live. -/
theorem vivifyRoundLoop_spec {Φ : (Nat → Bool) → Prop} {s0 : Solver} (limit : UInt64) (counts : Array UInt32) :
    ∀ (schedule : Array Ref) (tried vivified : Nat) (s : Solver), VC Φ s0 s →
    s.notPorted = false → schedule.toList.Nodup → (∀ c ∈ schedule.toList, s.LiveRef c) →
    RRes Φ s0 (vivifyRoundLoopG limit counts schedule tried vivified s).1 := by
  intro schedule tried vivified s
  fun_induction vivifyRoundLoopG limit counts schedule tried vivified s with
  | case1 => intro hC hnp _ _; exact Or.inr (Or.inr ⟨hC, hnp⟩)
  | case2 => intro hC hnp _ _; exact Or.inr (Or.inr ⟨hC, hnp⟩)
  | case3 => intro hC hnp _ _; exact Or.inr (Or.inr ⟨hC, hnp⟩)
  | case4 sch t vv s hsz _ _ cand sch' t' s' res hvc vv' _ =>
    intro hC hnp _ hsch
    have hres := vivifyClause_spec hC hnp (hsch _ (back!_mem hsz)) counts
    rw [hvc] at hres
    rcases hres with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
  | case5 sch t vv s hsz _ _ cand sch' t' s' res hvc vv' hni s'' ih =>
    intro hC hnp hnd hsch
    have hlive : s.LiveRef sch.back! := hsch _ (back!_mem hsz)
    have hres := vivifyClause_spec hC hnp hlive counts
    rw [hvc] at hres
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hni
    rcases hres with h | ⟨h1, _, _⟩ | ⟨h1, h2, h3, h4⟩
    · rw [hni.1] at h; exact absurd h (by simp)
    · rw [hni.2] at h1; exact absurd h1 (by simp)
    · have hm : sch.back! ∈ s'.refsL := by rw [h3]; exact hlive.1
      obtain ⟨k1, _⟩ := h1.setVivify hm false
      have hA := setVivify_af s' sch.back! false h1.vb.inv.layout hm
      obtain ⟨hnd', hne⟩ := pop_nodup_ne hsz hnd
      exact ih k1 h2 hnd' (fun c hc => (hA.liveRef c).mpr (h4 c (hsch c (mem_of_mem_pop hc)) (hne c hc)))


/-- The search invariant at the root from the root-level invariants without the analysis. -/
theorem SearchInvX.toSearchInv {Φ : (Nat → Bool) → Prop} {t : Solver} (h : SearchInvX Φ t)
    (hc : ∀ i b, AnaBit b → t.abit i b = false) (he : t.clause.size = 0) (ha : t.analyzed.size = 0) :
    SearchInv Φ t :=
  ⟨h.inv, h.invS, hc, he, h.incons, h.watching, h.imp, h.marks, h.ll, h.act, h.x, h.levelsEmpty, h.shrinkEmpty, ha⟩

/-- A round state at the root is a probing state. -/
theorem VC.pgood {Φ : (Nat → Bool) → Prop} {S t : Solver} (h : VC Φ S t) (hl : t.level = 0) : PGood Φ S t := by
  refine ⟨fun e => by rw [h.vb.incons] at e; exact absurd e (by simp), fun _ => ?_⟩
  exact ⟨(h.vb.toX hl h.prop h.marks).toSearchInv h.clean h.clauseEmpty h.anaEmpty, h.vb.cont, hl, h.prop, h.vb.unfl⟩

/-- The end of a round: backtracking to the root. -/
theorem RRes.final {Φ : (Nat → Bool) → Prop} {S s : Solver} (h : RRes Φ S s) :
    PRes Φ S (if s.level != 0 && !s.notPorted then s.backtrackWithoutUpdatingPhases 0 else s) := by
  rcases h with hnp | ⟨hi, hu, hl⟩ | ⟨hC, hnp⟩
  · rw [ite_eq_right (by simp [hnp])]; exact Or.inl hnp
  · rw [ite_eq_right (by simp [hl])]
    exact Or.inr ⟨fun _ => ⟨hu, hl⟩, fun e => by rw [hi] at e; exact absurd e (by simp)⟩
  · by_cases hl : s.level = 0
    · rw [ite_eq_right (by simp [hl])]; exact Or.inr (hC.pgood hl)
    · rw [ite_eq_left (by simp [hl, hnp])]
      have h0 : (0 : UInt32).toNat < s.level.toNat := by
        have : s.level.toNat ≠ 0 := fun e => hl (UInt32.toNat_inj.mp (by simpa using e))
        simp; omega
      obtain ⟨hV, hB⟩ := hC.vb.backtrack_lt h0
      obtain ⟨n1, n2, _⟩ := backtrack_np_refs s 0
      exact Or.inr (VC.pgood ⟨hV, hB.prop, fun v b hb => by unfold abit abits; rw [hB.bits]; exact hC.clean v b hb,
        by rw [n2]; exact hC.clauseEmpty, hC.marks.congr hB.marks (backtrack_vars _ _),
        by rw [anaSide_analyzed (backtrack_anaSide _ _)]; exact hC.anaEmpty⟩ hB.level)


theorem vivifyRound_eq (s : Solver) (v : Vivifier) (limit : UInt64) :
    s.vivifyRoundG v limit =
      if v.tier != 0 && s.stats.clauses_redundant == 0 then (s, v) else
      let r := vivifyRoundLoopG limit (roundSetup s v).2.counts (roundSetup s v).2.schedule 0 0 (roundSetup s v).1
      (if r.1.level != 0 && !r.1.notPorted then r.1.backtrackWithoutUpdatingPhases 0 else r.1,
        { (roundSetup s v).2 with schedule := r.2.1, tried := r.2.2.1, vivified := r.2.2.2 }) := by
  unfold vivifyRoundG roundSetup
  rfl

/-- A vivification round keeps the probing invariants (or stops). -/
theorem vivifyRound_spec {Φ : (Nat → Bool) → Prop} {S t : Solver} (hP : PGood Φ S t) (hc : t.inconsistent = false)
    (hnp : t.notPorted = false) (v : Vivifier) (limit : UInt64) : PRes Φ S (t.vivifyRoundG v limit).1 := by
  rw [vivifyRound_eq]
  split
  · exact Or.inr hP
  obtain ⟨hC, hn, hnd, hsch⟩ := roundSetup_spec hP hc hnp v
  exact RRes.final (vivifyRoundLoop_spec limit _ _ 0 0 _ hC hn hnd hsch)


theorem PGood.sfr {Φ : (Nat → Bool) → Prop} {S t u : Solver} (h : PGood Φ S t) (hs : SFr u t) : PGood Φ S u := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [Flg.inconsistent hs.flg] at e
    obtain ⟨a, b⟩ := h.1 e
    exact ⟨a, by rw [hs.same.level]; exact b⟩
  rw [Flg.inconsistent hs.flg] at e
  obtain ⟨a, b, c, d, g⟩ := h.2 e
  exact ⟨hs.searchInv a, b.trans (hs.imono.cont (hs.searchInv a).inv.core), by rw [hs.same.level]; exact c,
    by rw [hs.same.propagate, d]; simp [trailL, hs.same.asg], by rw [hs.same.asg]; exact g⟩

/-- One round of `kissat_vivify`, run if `c`. -/
theorem round_block {Φ : (Nat → Bool) → Prop} {S s : Solver} (hP : PGood Φ S s) (hnp : s.notPorted = false)
    (c : Bool) (hc : c = true → s.inconsistent = false) (v v' : Vivifier) (limit limit' : UInt64) :
    PRes Φ S (if c = true then ((s.vivifyRoundG v' limit').1, (s.vivifyRoundG v' limit').2, limit') else (s, v, limit)).1 := by
  split
  · rename_i h; exact vivifyRound_spec hP (hc h) hnp v' limit'
  · exact Or.inr hP

theorem PRes.good {Φ : (Nat → Bool) → Prop} {S t : Solver} (h : PRes Φ S t) (hnp : t.notPorted = false) :
    PGood Φ S t := by
  rcases h with h | h
  · rw [hnp] at h; exact absurd h (by simp)
  · exact h

theorem budgetRound_spec {Φ : (Nat → Bool) → Prop} {S s : Solver} (hP : PGood Φ S s) (hnp : s.notPorted = false)
    (v : Vivifier) (limit total : UInt64) (sum b : Float) (run : Bool) (hc : run = true → s.inconsistent = false)
    (v' : Vivifier) : PRes Φ S (s.vivifyBudgetRoundG v limit total sum b run v').1 := by
  unfold vivifyBudgetRoundG
  split
  · rename_i h; exact vivifyRound_spec hP (hc h) hnp v' _
  · exact Or.inr hP

theorem run_incons {a : Bool} {s : Solver} (h : (a && !s.inconsistent && !s.terminationFlagged) = true) :
    s.inconsistent = false := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1.2

theorem roundsIrr_spec {Φ : (Nat → Bool) → Prop} {S : Solver} {R : Solver × Vivifier × UInt64}
    (h : PRes Φ S R.1) (total : UInt64) (sum irr : Float) : PRes Φ S (vivifyRoundsIrrG R total sum irr) := by
  unfold vivifyRoundsIrrG
  split
  · exact h
  rename_i hn
  have hn' : R.1.notPorted = false := by simpa using hn
  have g := h.good hn'
  split
  · rename_i hc
    have hr := budgetRound_spec g hn' R.2.1 R.2.2 total sum irr true (fun _ => run_incons hc)
      { clearVivifier R.2.1 with tier := 0 }
    dsimp only
    split
    · exact hr
    · rename_i hn2; exact Or.inr ((hr.good (by simpa using hn2)).sfr (by sf_rfl))
  · exact Or.inr g

theorem rounds3_spec {Φ : (Nat → Bool) → Prop} {S : Solver} {R : Solver × Vivifier × UInt64}
    (h : PRes Φ S R.1) (total : UInt64) (sum t3 irr : Float) : PRes Φ S (vivifyRounds3G R total sum t3 irr) := by
  unfold vivifyRounds3G
  split
  · exact h
  rename_i hn
  have hn' : R.1.notPorted = false := by simpa using hn
  exact roundsIrr_spec (budgetRound_spec (h.good hn') hn' _ _ _ _ _ _ run_incons _) _ _ _

theorem rounds2_spec {Φ : (Nat → Bool) → Prop} {S : Solver} {R : Solver × Vivifier × UInt64}
    (h : PRes Φ S R.1) (total : UInt64) (sum t2 t3 irr : Float) : PRes Φ S (vivifyRounds2G R total sum t2 t3 irr) := by
  unfold vivifyRounds2G
  split
  · exact h
  rename_i hn
  have hn' : R.1.notPorted = false := by simpa using hn
  exact rounds3_spec (budgetRound_spec (h.good hn') hn' _ _ _ _ _ _ run_incons _) _ _ _ _

/-- The rounds of `kissat_vivify` keep the probing invariants (or stop). -/
theorem vivifyRounds_spec {Φ : (Nat → Bool) → Prop} {S t : Solver} (hP : PGood Φ S t) (hnp : t.notPorted = false)
    (hc : t.inconsistent = false) (total limit : UInt64) (sum t1 t2 t3 irr : Float) :
    PRes Φ S (t.vivifyRoundsG total limit sum t1 t2 t3 irr) := by
  unfold vivifyRoundsG
  exact rounds2_spec (budgetRound_spec hP hnp _ _ _ _ _ _ (fun _ => hc) _) _ _ _ _ _

theorem vivify_ok' (Φ : (Nat → Bool) → Prop) (s0 : Solver) : PStepOK Φ s0 vivifyG := by
  intro t hnp hP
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
    | (apply vivifyRounds_spec
       all_goals (repeat' split)
       all_goals first | exact hP | exact hP.sfr (by sf_rfl) | exact hnp | exact hc)

end Solver
end LeanKissat
