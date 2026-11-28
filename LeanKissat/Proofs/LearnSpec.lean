import LeanKissat.Proofs.BacktrackConflict
import LeanKissat.Proofs.Allocate

/-!
# Learning the analyzed clause
-/

namespace LeanKissat
namespace Solver

/-- Updates of fields that no invariant mentions (marks, statistics, …). -/
structure Quiet (t s : Solver) : Prop where
  same : Same t s
  ana : anaSide t = anaSide s
  marks : t.marks = s.marks
  ll : t.lastLearned = s.lastLearned
  act : actF t.flags = actF s.flags
  units : t.units = s.units
  hq : t.queue = s.queue ∧ t.scores = s.scores ∧ t.stable = s.stable ∧ fxS t.flags = fxS s.flags

theorem Quiet.refl (s : Solver) : Quiet s s := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Quiet.trans {a b c : Solver} (h1 : Quiet a b) (h2 : Quiet b c) : Quiet a c :=
  ⟨⟨h1.same.asg.trans h2.same.asg, h1.same.arena.trans h2.same.arena, h1.same.watches.trans h2.same.watches,
    h1.same.delayed.trans h2.same.delayed, h1.same.vars.trans h2.same.vars, h1.same.level.trans h2.same.level,
    h1.same.frameTrail.trans h2.same.frameTrail, h1.same.propagate.trans h2.same.propagate,
    h1.same.options.trans h2.same.options, h1.same.frameDecision.trans h2.same.frameDecision⟩, h1.ana.trans h2.ana, h1.marks.trans h2.marks, h1.ll.trans h2.ll,
    h1.act.trans h2.act, h1.units.trans h2.units, h1.hq.1.trans h2.hq.1, h1.hq.2.1.trans h2.hq.2.1,
    h1.hq.2.2.1.trans h2.hq.2.2.1, h1.hq.2.2.2.trans h2.hq.2.2.2⟩

theorem Quiet.actKey {t s : Solver} (h : Quiet t s) : actKey t = actKey s :=
  actKey_eq h.act (by rw [h.same.asg]) (by rw [h.same.asg]) (by rw [h.same.asg]) h.same.vars h.hq.1 h.hq.2.1 h.hq.2.2.1
    h.same.inDB h.hq.2.2.2 (ukey_of_ana h.ana h.units)

theorem Quiet.clause {t s : Solver} (h : Quiet t s) : t.clause = s.clause := by
  have := h.ana; simp only [anaSide, Prod.mk.injEq] at this; exact this.1

/-- `Quiet` up to the marks. -/
structure QuietM (t s : Solver) : Prop where
  same : Same t s
  ana : anaSide t = anaSide s
  ll : t.lastLearned = s.lastLearned
  msize : t.marks.size = s.marks.size
  act : actF t.flags = actF s.flags
  units : t.units = s.units
  hq : t.queue = s.queue ∧ t.scores = s.scores ∧ t.stable = s.stable ∧ fxS t.flags = fxS s.flags

theorem QuietM.refl (s : Solver) : QuietM s s := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem QuietM.trans {a b c : Solver} (h1 : QuietM a b) (h2 : QuietM b c) : QuietM a c :=
  ⟨⟨h1.same.asg.trans h2.same.asg, h1.same.arena.trans h2.same.arena, h1.same.watches.trans h2.same.watches,
    h1.same.delayed.trans h2.same.delayed, h1.same.vars.trans h2.same.vars, h1.same.level.trans h2.same.level,
    h1.same.frameTrail.trans h2.same.frameTrail, h1.same.propagate.trans h2.same.propagate,
    h1.same.options.trans h2.same.options, h1.same.frameDecision.trans h2.same.frameDecision⟩, h1.ana.trans h2.ana, h1.ll.trans h2.ll, h1.msize.trans h2.msize,
    h1.act.trans h2.act, h1.units.trans h2.units, h1.hq.1.trans h2.hq.1, h1.hq.2.1.trans h2.hq.2.1,
    h1.hq.2.2.1.trans h2.hq.2.2.1, h1.hq.2.2.2.trans h2.hq.2.2.2⟩
theorem QuietM.quiet {t s : Solver} (h : QuietM t s) (hm : t.marks = s.marks) : Quiet t s :=
  ⟨h.same, h.ana, hm, h.ll, h.act, h.units, h.hq⟩
theorem quietM_marks (s : Solver) (j : Nat) (v : UInt8) :
    QuietM ({ s with marks := s.marks.set! j v } : Solver) s :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ByteArray.ext_get! (a b : ByteArray) (hs : a.size = b.size) (h : ∀ j, a.get! j = b.get! j) :
    a = b := by
  cases a with
  | mk da =>
  cases b with
  | mk db =>
  congr 1
  apply Array.ext hs
  intro j h1 h2
  have := h j
  have e1 : (ByteArray.mk da).get! j = da[j] := by
    show da[j]! = da[j]; simp [h1]
  have e2 : (ByteArray.mk db).get! j = db[j] := by
    show db[j]! = db[j]; simp [h2]
  rw [← e1, ← e2]; exact this

theorem markClauseLits_spec (n : Nat) :
    ∀ (s : Solver) (i : Nat), (∀ j, j < i → s.marks.get! (s.clause.get! j).toNat ≠ 0) →
    QuietM (s.markClauseLits i n).2 s ∧
    ((s.markClauseLits i n).1 = true → ∀ j2, i ≤ j2 → j2 < n → ∀ j1, j1 < j2 →
      s.clause.get! j1 ≠ s.clause.get! j2) ∧
    (∀ j, (s.markClauseLits i n).2.marks.get! j ≠ s.marks.get! j →
      ∃ k, i ≤ k ∧ k < n ∧ j = (s.clause.get! k).toNat) := by
  intro s i
  fun_induction markClauseLits s i n with
  | case1 s i hi lit hm =>
    intro _
    exact ⟨QuietM.refl _, fun h => absurd h (by simp), fun j hj => absurd rfl hj⟩
  | case2 s i hi lit hm ih =>
    intro hpre
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hm
    obtain ⟨hsz, hm0⟩ := hm
    have hq := quietM_marks s lit.toNat 1
    obtain ⟨a1, a2, a3⟩ := ih (fun j hj => by
      show (s.marks.set! lit.toNat 1).get! (s.clause.get! j).toNat ≠ 0
      rw [ByteArray.get!_set!]
      split
      · simp
      · by_cases e : j = i
        · subst e; rename_i h; exact absurd ⟨rfl, by omega⟩ h
        · exact hpre j (by omega))
    refine ⟨a1.trans hq, fun hok j2 hj2 hj2n j1 hj1 => ?_, fun j hj => ?_⟩
    · by_cases e : j2 = i
      · subst e
        intro heq
        have := hpre j1 hj1
        rw [heq] at this
        exact this hm0
      · exact a2 hok j2 (by omega) hj2n j1 hj1
    · by_cases e : j = lit.toNat
      · exact ⟨i, Nat.le_refl _, hi, e⟩
      · obtain ⟨k, hk1, hk2, hk3⟩ := a3 j (by
          show _ ≠ (s.marks.set! lit.toNat 1).get! j
          rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm e)]; exact hj)
        exact ⟨k, by omega, hk2, hk3⟩
  | case3 s i hi =>
    intro _
    exact ⟨QuietM.refl _, fun _ j2 hj2 hj2n => absurd hj2n (by omega), fun j hj => absurd rfl hj⟩

theorem unmarkClauseLits_spec (n : Nat) : ∀ (s : Solver) (i : Nat), QuietM (s.unmarkClauseLits i n) s ∧
    ∀ j, ((∃ k, i ≤ k ∧ k < n ∧ j = (s.clause.get! k).toNat) → (s.unmarkClauseLits i n).marks.get! j = 0) ∧
      ((¬ ∃ k, i ≤ k ∧ k < n ∧ j = (s.clause.get! k).toNat) →
        (s.unmarkClauseLits i n).marks.get! j = s.marks.get! j) := by
  intro s i
  fun_induction unmarkClauseLits s i n with
  | case1 s i hi ih =>
    obtain ⟨q, hm⟩ := ih
    refine ⟨q.trans (quietM_marks _ _ _), fun j => ?_⟩
    obtain ⟨hm1, hm2⟩ := hm j
    have hiff : ∀ j', j' ≠ (s.clause.get! i).toNat → ((∃ k, i + 1 ≤ k ∧ k < n ∧ j' = (s.clause.get! k).toNat) ↔
        (∃ k, i ≤ k ∧ k < n ∧ j' = (s.clause.get! k).toNat)) := by
      intro j' hj
      constructor
      · rintro ⟨k, h1, h2, h3⟩; exact ⟨k, by omega, h2, h3⟩
      · rintro ⟨k, h1, h2, h3⟩
        refine ⟨k, ?_, h2, h3⟩
        rcases Nat.lt_or_ge i k with h | h
        · omega
        · have : k = i := by omega
          subst this; exact absurd h3 hj
    refine ⟨fun hex => ?_, fun hn => ?_⟩
    · by_cases h2 : ∃ k, i + 1 ≤ k ∧ k < n ∧ j = (s.clause.get! k).toNat
      · exact hm1 h2
      · rw [hm2 h2]
        show (s.marks.set! (s.clause.get! i).toNat 0).get! j = 0
        by_cases hj : j = (s.clause.get! i).toNat
        · subst hj
          by_cases hs : (s.clause.get! i).toNat < s.marks.size
          · rw [ByteArray.get!_set!_self _ _ _ hs]
          · rw [ByteArray.get!_set!, ite_eq_right (by intro hc; exact hs hc.2), ByteArray.get!_oob _ _ hs]
        · exact absurd ((hiff j hj).mpr hex) h2
    · have hj : j ≠ (s.clause.get! i).toNat := fun e => hn ⟨i, Nat.le_refl _, hi, e⟩
      rw [hm2 (fun h => hn ((hiff j hj).mp h))]
      show (s.marks.set! (s.clause.get! i).toNat 0).get! j = _
      rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm hj)]
  | case2 s i hi =>
    refine ⟨QuietM.refl _, fun j => ⟨fun ⟨k, h1, h2, _⟩ => absurd h2 (by omega), fun _ => rfl⟩⟩

theorem clauseFalseFrom_spec (s : Solver) (n : Nat) :
    ∀ i, s.clauseFalseFrom i n = true → ∀ j, i ≤ j → j < n → s.IsFalse (s.clause.get! j) := by
  intro i
  fun_induction clauseFalseFrom s i n with
  | case1 i hi ih =>
    intro h j hj1 hj2
    simp only [Bool.and_eq_true] at h
    by_cases e : j = i
    · subst e
      have := h.1
      unfold vFalse value at this
      exact beq_iff_eq.mp this
    · exact ih h.2 j (by omega) hj2
  | case2 i hi => intro _ j hj1 hj2; omega

/-- The checked assertion on the learned clause. With clean marks the marks are restored. -/
theorem learnedClauseOK_spec (s : Solver) (hmk : MarksClean s) :
    Quiet s.learnedClauseOK.2 s ∧
    (s.learnedClauseOK.1 = true → 0 < s.clause.size ∧ s.asg.values.get! (s.clause.get! 0).toNat = 0 ∧
      (∀ j, 1 ≤ j → j < s.clause.size → s.IsFalse (s.clause.get! j)) ∧ s.clause.view.Nodup) := by
  unfold learnedClauseOK
  simp only
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨h0, h1⟩, h2⟩ := hc
    obtain ⟨m1, m2, m3⟩ := markClauseLits_spec s.clause.size s 0 (fun j hj => absurd hj (by omega))
    generalize s.markClauseLits 0 s.clause.size = R at m1 m2 m3 ⊢
    obtain ⟨ok, t⟩ := R
    simp only at m1 m2 m3 ⊢
    obtain ⟨u, um⟩ := unmarkClauseLits_spec s.clause.size t 0
    have hcl : t.clause = s.clause := by have := m1.ana; simp only [anaSide, Prod.mk.injEq] at this; exact this.1
    have hm : (t.unmarkClauseLits 0 s.clause.size).marks = s.marks := by
      apply ByteArray.ext_get! _ _ (by rw [u.msize, m1.msize])
      intro j
      obtain ⟨um1, um2⟩ := um j
      rw [hcl] at um1 um2
      by_cases hex : ∃ k, 0 ≤ k ∧ k < s.clause.size ∧ j = (s.clause.get! k).toNat
      · rw [um1 hex]; exact (hmk.1 j).symm
      · rw [um2 hex]
        by_cases e : t.marks.get! j = s.marks.get! j
        · exact e
        · obtain ⟨k, hk1, hk2, hk3⟩ := m3 j e
          exact absurd ⟨k, hk1, hk2, hk3⟩ hex
    refine ⟨(u.trans m1).quiet hm, fun hok => ⟨h0, h1, clauseFalseFrom_spec s _ 1 h2, ?_⟩⟩
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij heq
    simp only [U32Vec.length_view] at hi hj
    apply m2 hok j (Nat.zero_le _) hj i hij
    rw [U32Vec.get!_eq_view, U32Vec.get!_eq_view, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa using hi), List.getElem?_eq_getElem (by simpa using hj)]
    simp [heq]
  · exact ⟨Quiet.refl _, fun h => absurd h (by simp)⟩

end Solver
end LeanKissat
