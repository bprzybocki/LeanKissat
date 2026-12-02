import LeanKissat.Proofs.ElimGateEq

/-!
# AND gates (`ands.c`)

`kissat_find_and_gate` finds a base clause `(¬lit ∨ y₁ ∨ … ∨ yₖ)` whose unassigned literals have
their negations in binary clauses `(lit ∨ ¬yᵢ)`. The gate clauses are the base clause and the
binary clauses whose mark is cleared when they are reached; a later copy of a binary clause with
another other literal is also pushed (a duplicate gate clause).
-/

namespace LeanKissat
namespace Solver

section And
variable {Φ : (Nat → Bool) → Prop}

/-- Eliminating a satisfied clause of the arena. -/
theorem DI.elimClauseSat {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (D : DI Φ S P conn t) {r : Ref}
    (hr : r ∈ t.refsL) (hsat : ∃ y ∈ t.clauseL r, t.IsTrue y) (l : Lit) :
    DI Φ S P conn (t.eliminateClause r l) ∧ GFr t (t.eliminateClause r l) := by
  have hS := updateAfterRemovingClause_sched (t.markClauseAsGarbage r) r l
  exact ⟨(D.garbageSat hr hsat).sched hS, (GFr.mcg D.lay hr hsat).trans (GFr.sched hS)⟩

theorem eliminateClause_asg (t : Solver) (r : Ref) (l : Lit) : (t.eliminateClause r l).asg = t.asg := by
  unfold eliminateClause; rw [(updateAfterRemovingClause_sched _ r l).fields.2.2.1, mcg_asg]

theorem andBaseScan_spec {s : Solver} (hc : s.Core) (c : Ref) (notLit : Lit) (n : Nat) :
    ∀ m i, n - i = m →
      (s.andBaseScan c notLit n i = none → ∃ k, i ≤ k ∧ k < n ∧ s.arena.lit c k ≠ notLit ∧ s.IsTrue (s.arena.lit c k)) ∧
      (s.andBaseScan c notLit n i = some true → ∀ k, i ≤ k → k < n → s.arena.lit c k ≠ notLit →
        s.IsFalse (s.arena.lit c k) ∨ (¬ s.IsTrue (s.arena.lit c k) ∧ ¬ s.IsFalse (s.arena.lit c k) ∧
          s.marks.get! (NOT (s.arena.lit c k)).toNat ≠ 0)) := by
  intro m
  induction m with
  | zero =>
    intro i hm
    rw [andBaseScan, ite_eq_right (by omega)]
    exact ⟨fun h => absurd h (by simp), fun _ k hk hk' => absurd hk' (by omega)⟩
  | succ m ih =>
    intro i hm
    have hi : i < n := by omega
    obtain ⟨a1, a2⟩ := ih (i + 1) (by omega)
    rw [andBaseScan, ite_eq_left hi]
    dsimp only
    by_cases e1 : (s.arena.lit c i == notLit) = true
    · rw [ite_eq_left e1]
      have e1' : s.arena.lit c i = notLit := by simpa using e1
      refine ⟨fun h => ?_, fun h k hk hk' hne => ?_⟩
      · obtain ⟨k, hk, hk', hne, ht⟩ := a1 h; exact ⟨k, by omega, hk', hne, ht⟩
      · by_cases e : k = i
        · subst e; exact absurd e1' hne
        · exact a2 h k (by omega) hk' hne
    rw [ite_eq_right e1]
    have e1' : s.arena.lit c i ≠ notLit := by simpa using e1
    by_cases e2 : vPos (s.value (s.arena.lit c i)) = true
    · rw [ite_eq_left e2]
      exact ⟨fun _ => ⟨i, Nat.le_refl _, hi, e1', (vpos_val hc _).mp e2⟩, fun h => absurd h (by simp)⟩
    rw [ite_eq_right e2]
    have hnt : ¬ s.IsTrue (s.arena.lit c i) := fun h => e2 ((vpos_val hc _).mpr h)
    by_cases e3 : vNeg (s.value (s.arena.lit c i)) = true
    · rw [ite_eq_left e3]
      refine ⟨fun h => ?_, fun h k hk hk' hne => ?_⟩
      · obtain ⟨k, hk, hk', hne, ht⟩ := a1 h; exact ⟨k, by omega, hk', hne, ht⟩
      · by_cases e : k = i
        · subst e; exact Or.inl ((vneg_val hc _).mp e3)
        · exact a2 h k (by omega) hk' hne
    rw [ite_eq_right e3]
    have hnf : ¬ s.IsFalse (s.arena.lit c i) := fun h => e3 ((vneg_val hc _).mpr h)
    by_cases e4 : (s.marks.get! (NOT (s.arena.lit c i)).toNat != 0) = true
    · rw [ite_eq_left e4]
      refine ⟨fun h => ?_, fun h k hk hk' hne => ?_⟩
      · obtain ⟨k, hk, hk', hne, ht⟩ := a1 h; exact ⟨k, by omega, hk', hne, ht⟩
      · by_cases e : k = i
        · subst e; exact Or.inr ⟨hnt, hnf, by simpa using e4⟩
        · exact a2 h k (by omega) hk' hne
    · rw [ite_eq_right e4]
      exact ⟨fun h => absurd h (by simp), fun h => absurd h (by simp)⟩

theorem andBaseLoop_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {notLit : Lit} {ws : WVec} {s0 : Solver}
    (hW : ∀ k (hk : k < ws.size), watchIsBinary ws[k] = false → watchRef ws[k] ∈ s0.refsL) :
    ∀ m p s, ws.size - p = m → DI Φ S P conn s → GFr s0 s →
      DI Φ S P conn (andBaseLoop notLit ws p s).2 ∧ GFr s0 (andBaseLoop notLit ws p s).2 ∧
      (andBaseLoop notLit ws p s).2.asg = s.asg ∧
      ∀ c, (andBaseLoop notLit ws p s).1 = some c → ∃ q, ∃ hq : q < ws.size, watchIsBinary ws[q] = false ∧
        watchRef ws[q] = c ∧
        (andBaseLoop notLit ws p s).2.andBaseScan c notLit ((andBaseLoop notLit ws p s).2.arena.size c).toNat 0 = some true := by
  intro m
  induction m with
  | zero =>
    intro p s hm D F
    rw [andBaseLoop, dite_eq_right (by omega)]
    exact ⟨D, F, rfl, fun c h => absurd h (by simp)⟩
  | succ m ih =>
    intro p s hm D F
    have hp : p < ws.size := by omega
    rw [andBaseLoop, dite_eq_left hp]
    dsimp only
    split
    · exact ih (p + 1) s (by omega) D F
    · rename_i hb
      have hb' : watchIsBinary ws[p] = false := by simpa using hb
      have hr : watchRef ws[p] ∈ s.refsL := by rw [F.refs]; exact hW p hp hb'
      have SC := andBaseScan_spec D.core (watchRef ws[p]) notLit (s.arena.size (watchRef ws[p])).toNat _ 0 rfl
      split
      · rename_i heq
        obtain ⟨k, -, hk, hne, ht⟩ := SC.1 heq
        obtain ⟨D1, F1⟩ := D.elimClauseSat hr ⟨_, mem_clauseL_iff.mpr ⟨k, hk, rfl⟩, ht⟩ INVALID_LIT
        obtain ⟨a1, a2, a3, a4⟩ := ih (p + 1) _ (by omega) D1 (F.trans F1)
        exact ⟨a1, a2, a3.trans (eliminateClause_asg _ _ _), a4⟩
      · rename_i heq
        exact ⟨D, F, rfl, fun c hc => by
          cases hc
          exact ⟨p, hp, hb', rfl, heq⟩⟩
      · exact ih (p + 1) s (by omega) D F

/-- Setting the marks of the keys of the literals of `L` satisfying `cond` to `v`. -/
theorem foldl_setIf (cond : Lit → Bool) (key : Lit → Nat) (v : UInt8) : ∀ (L : List Lit) (m : ByteArray),
    (L.foldl (fun m o => if cond o then m.set! (key o) v else m) m).size = m.size ∧
    ∀ j, (L.foldl (fun m o => if cond o then m.set! (key o) v else m) m).get! j =
      if (∃ o ∈ L, cond o = true ∧ key o = j) ∧ j < m.size then v else m.get! j := by
  intro L
  induction L with
  | nil => intro m; simp
  | cons x L ih =>
    intro m
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (if cond x then m.set! (key x) v else m)
    have hs : (if cond x then m.set! (key x) v else m).size = m.size := by split <;> simp
    refine ⟨h1.trans hs, fun j => ?_⟩
    rw [h2 j, hs]
    by_cases hx : cond x = true
    · rw [ite_eq_left hx, ByteArray.get!_set!]
      by_cases hj : (∃ o ∈ L, cond o = true ∧ key o = j) ∧ j < m.size
      · rw [ite_eq_left hj, ite_eq_left ⟨⟨hj.1.choose, List.mem_cons_of_mem _ hj.1.choose_spec.1,
          hj.1.choose_spec.2⟩, hj.2⟩]
      · rw [ite_eq_right hj]
        by_cases hx' : key x = j ∧ key x < m.size
        · rw [ite_eq_left hx', ite_eq_left ⟨⟨x, List.mem_cons_self, hx, hx'.1⟩, by rw [← hx'.1]; exact hx'.2⟩]
        · rw [ite_eq_right hx', ite_eq_right ?_]
          rintro ⟨⟨o, ho, hb, hoj⟩, hl⟩
          rcases List.mem_cons.mp ho with rfl | ho
          · exact hx' ⟨hoj, by rw [hoj]; exact hl⟩
          · exact hj ⟨⟨o, ho, hb, hoj⟩, hl⟩
    · rw [ite_eq_right hx]
      congr 1
      apply propext
      constructor
      · rintro ⟨⟨o, ho, hb, hoj⟩, hl⟩; exact ⟨⟨o, List.mem_cons_of_mem _ ho, hb, hoj⟩, hl⟩
      · rintro ⟨⟨o, ho, hb, hoj⟩, hl⟩
        rcases List.mem_cons.mp ho with rfl | ho
        · exact absurd hb hx
        · exact ⟨⟨o, ho, hb, hoj⟩, hl⟩

/-- The side of the gates `negative` pushes on. -/
def Gates.side (g : Gates) (negative : Bool) : Array UInt32 := if negative then g.g1 else g.g0

/-- The other side. -/
def Gates.oside (g : Gates) (negative : Bool) : Array UInt32 := if negative then g.g0 else g.g1

theorem Gates.push_side (g : Gates) (negative : Bool) (w : UInt32) :
    (g.push negative w).side negative = (g.side negative).push w ∧
    (g.push negative w).oside negative = g.oside negative ∧ (g.push negative w).resolveGate = g.resolveGate := by
  unfold Gates.push Gates.side Gates.oside; cases negative <;> exact ⟨rfl, rfl, rfl⟩

/-- The gate loop of `kissat_find_and_gate`: the pushed binary watches `Q`, a mark cleared for every
  processed binary watch, and every copy pushed but the first one of a marked literal. -/
theorem gateLoop_spec (negative : Bool) : ∀ (L Pr : List UInt32) (m2 marks : ByteArray) (g0 g : Gates) (Q : List UInt32),
    marks.size = m2.size →
    (∀ j, marks.get! j = if (∃ w ∈ Pr, watchIsBinary w = true ∧ (watchLit w).toNat = j) ∧ j < m2.size then 0 else m2.get! j) →
    (g.side negative).toList = (g0.side negative).toList ++ Q → g.oside negative = g0.oside negative →
    g.resolveGate = g0.resolveGate →
    (∀ x ∈ Q, x ∈ Pr ∧ watchIsBinary x = true) →
    (∀ o : Lit, o.toNat < 2 ^ 31 → Q.count (binaryWatch o) + (if m2.get! o.toNat ≠ 0 ∧ binaryWatch o ∈ Pr then 1 else 0) =
      Pr.count (binaryWatch o)) →
    ∃ Q', (L.foldl (andGateStep negative) (marks, g)).1.size = m2.size ∧
      (∀ j, (L.foldl (andGateStep negative) (marks, g)).1.get! j =
        if (∃ w ∈ Pr ++ L, watchIsBinary w = true ∧ (watchLit w).toNat = j) ∧ j < m2.size then 0 else m2.get! j) ∧
      ((L.foldl (andGateStep negative) (marks, g)).2.side negative).toList = (g0.side negative).toList ++ Q' ∧
      (L.foldl (andGateStep negative) (marks, g)).2.oside negative = g0.oside negative ∧
      (L.foldl (andGateStep negative) (marks, g)).2.resolveGate = g0.resolveGate ∧
      (∀ x ∈ Q', x ∈ Pr ++ L ∧ watchIsBinary x = true) ∧
      (∀ o : Lit, o.toNat < 2 ^ 31 → Q'.count (binaryWatch o) +
        (if m2.get! o.toNat ≠ 0 ∧ binaryWatch o ∈ Pr ++ L then 1 else 0) = (Pr ++ L).count (binaryWatch o)) := by
  intro L
  induction L with
  | nil =>
    intro Pr m2 marks g0 g Q h1 h2 h3 h4 h5 h6 h7
    exact ⟨Q, h1, by simpa using h2, h3, h4, h5, by simpa using h6, by simpa using h7⟩
  | cons x L ih =>
    intro Pr m2 marks g0 g Q h1 h2 h3 h4 h5 h6 h7
    simp only [List.foldl_cons]
    have hP : Pr ++ x :: L = (Pr ++ [x]) ++ L := by simp
    rw [hP]
    by_cases hx : watchIsBinary x = true
    · have hx' : (!watchIsBinary x) = false := by simp [hx]
      have hxe : binaryWatch (watchLit x) = x := binaryWatch_watchLit x hx
      by_cases hm : (marks.get! (watchLit x).toNat != 0) = true
      · rw [show andGateStep negative (marks, g) x = (marks.set! (watchLit x).toNat 0, g) by
          unfold andGateStep; dsimp only; rw [hx', ite_eq_right (by simp), ite_eq_left hm]]
        have hm' : marks.get! (watchLit x).toNat ≠ 0 := by simpa using hm
        rw [h2] at hm'
        have hnp : ¬ ∃ w ∈ Pr, watchIsBinary w = true ∧ (watchLit w).toNat = (watchLit x).toNat := by
          intro h; apply hm'
          by_cases hs : (watchLit x).toNat < m2.size
          · rw [ite_eq_left ⟨h, hs⟩]
          · rw [ite_eq_right (fun hh => hs hh.2), ByteArray.get!_oob _ _ hs]
        have hm2 : m2.get! (watchLit x).toNat ≠ 0 := by
          rw [ite_eq_right (fun hh => hnp hh.1)] at hm'; exact hm'
        have hsz : (watchLit x).toNat < m2.size :=
          Classical.byContradiction fun hc => hm2 (ByteArray.get!_oob _ _ hc)
        refine ih (Pr ++ [x]) m2 _ g0 g Q (by simp [h1]) (fun j => ?_) h3 h4 h5
          (fun y hy => ⟨List.mem_append_left _ (h6 y hy).1, (h6 y hy).2⟩) (fun o ho => ?_)
        · rw [ByteArray.get!_set!, h2 j]
          by_cases e : (watchLit x).toNat = j ∧ (watchLit x).toNat < marks.size
          · rw [ite_eq_left e, ite_eq_left ⟨⟨x, by simp, hx, e.1⟩, by rw [← e.1]; exact hsz⟩]
          · rw [ite_eq_right e]
            congr 1
            apply propext
            constructor
            · rintro ⟨⟨w, hw, hb, he⟩, hl⟩; exact ⟨⟨w, List.mem_append_left _ hw, hb, he⟩, hl⟩
            · rintro ⟨⟨w, hw, hb, he⟩, hl⟩
              rcases List.mem_append.mp hw with hw | hw
              · exact ⟨⟨w, hw, hb, he⟩, hl⟩
              · simp at hw; subst hw; exact absurd ⟨he, by rw [h1, he]; exact hl⟩ e
        · have := h7 o ho
          rw [List.count_append]
          by_cases e : binaryWatch o = x
          · -- the first copy of a marked literal
            have hoe : o = watchLit x := by rw [← e, watchLit_binary o ho]
            have hnin : binaryWatch o ∉ Pr := by
              intro hin; apply hnp; refine ⟨binaryWatch o, hin, by rw [e]; exact hx, by rw [e]⟩
            rw [ite_eq_right (fun hh => hnin hh.2)] at this
            rw [ite_eq_left ⟨by rw [hoe]; exact hm2, by simp [e]⟩, e]
            rw [e] at this
            simp; omega
          · rw [show [x].count (binaryWatch o) = 0 by simp [Ne.symm e]]
            have : (binaryWatch o ∈ Pr ++ [x]) ↔ binaryWatch o ∈ Pr := by simp [e]
            simp only [this]; omega
      · rw [show andGateStep negative (marks, g) x = (marks, g.push negative (binaryWatch (watchLit x))) by
          unfold andGateStep; dsimp only; rw [hx', ite_eq_right (by simp), ite_eq_right hm]]
        have hm' : marks.get! (watchLit x).toNat = 0 := by simpa using hm
        obtain ⟨p1, p2, p3⟩ := g.push_side negative (binaryWatch (watchLit x))
        refine ih (Pr ++ [x]) m2 marks g0 _ (Q ++ [x]) h1 (fun j => ?_) ?_ (p2.trans h4) (p3.trans h5)
          (fun y hy => ?_) (fun o ho => ?_)
        · rw [h2 j]
          by_cases hj : j = (watchLit x).toNat
          · subst hj
            rw [h2] at hm'
            by_cases hh : (∃ w ∈ Pr, watchIsBinary w = true ∧ (watchLit w).toNat = (watchLit x).toNat) ∧
                (watchLit x).toNat < m2.size
            · rw [ite_eq_left hh, ite_eq_left ⟨⟨hh.1.choose, List.mem_append_left _ hh.1.choose_spec.1,
                hh.1.choose_spec.2⟩, hh.2⟩]
            · rw [ite_eq_right hh] at hm' ⊢
              rw [hm']; split <;> rfl
          · congr 1
            apply propext
            constructor
            · rintro ⟨⟨w, hw, hb, he⟩, hl⟩; exact ⟨⟨w, List.mem_append_left _ hw, hb, he⟩, hl⟩
            · rintro ⟨⟨w, hw, hb, he⟩, hl⟩
              rcases List.mem_append.mp hw with hw | hw
              · exact ⟨⟨w, hw, hb, he⟩, hl⟩
              · simp at hw; subst hw; exact absurd he.symm hj
        · rw [p1, Array.toList_push, h3, hxe]; simp
        · rcases List.mem_append.mp hy with hy | hy
          · exact ⟨List.mem_append_left _ (h6 y hy).1, (h6 y hy).2⟩
          · simp at hy; subst hy; exact ⟨by simp, hx⟩
        · have := h7 o ho
          rw [List.count_append, List.count_append]
          by_cases e : binaryWatch o = x
          · have hoe : o = watchLit x := by rw [← e, watchLit_binary o ho]
            rw [show [x].count (binaryWatch o) = 1 by simp [e]]
            by_cases hm2 : m2.get! o.toNat ≠ 0
            · -- an earlier copy cleared the mark
              have hin : binaryWatch o ∈ Pr := by
                rw [h2, ← hoe] at hm'
                refine Classical.byContradiction fun hc => ?_
                apply hm2
                by_cases hh : (∃ w ∈ Pr, watchIsBinary w = true ∧ (watchLit w).toNat = o.toNat) ∧ o.toNat < m2.size
                · exfalso; apply hc
                  obtain ⟨⟨w, hw, hb, he⟩, -⟩ := hh
                  have : w = binaryWatch o := by rw [← binaryWatch_watchLit w hb, UInt32.toNat_inj.mp he]
                  rw [← this]; exact hw
                · rw [ite_eq_right hh] at hm'; exact hm'
              rw [ite_eq_left ⟨hm2, hin⟩] at this
              rw [ite_eq_left ⟨hm2, List.mem_append_left _ hin⟩]
              omega
            · rw [ite_eq_right (fun hh => hm2 hh.1)] at this
              rw [ite_eq_right (fun hh => hm2 hh.1)]
              omega
          · rw [show [x].count (binaryWatch o) = 0 by simp [Ne.symm e]]
            have : (binaryWatch o ∈ Pr ++ [x]) ↔ binaryWatch o ∈ Pr := by simp [e]
            simp only [this]; omega
    · have hx' : (!watchIsBinary x) = true := by simpa using hx
      rw [show andGateStep negative (marks, g) x = (marks, g) by
        unfold andGateStep; dsimp only; rw [ite_eq_left hx']]
      refine ih (Pr ++ [x]) m2 marks g0 g Q h1 (fun j => ?_) h3 h4 h5
        (fun y hy => ⟨List.mem_append_left _ (h6 y hy).1, (h6 y hy).2⟩) (fun o ho => ?_)
      · rw [h2 j]
        congr 1
        apply propext
        constructor
        · rintro ⟨⟨w, hw, hb, he⟩, hl⟩; exact ⟨⟨w, List.mem_append_left _ hw, hb, he⟩, hl⟩
        · rintro ⟨⟨w, hw, hb, he⟩, hl⟩
          rcases List.mem_append.mp hw with hw | hw
          · exact ⟨⟨w, hw, hb, he⟩, hl⟩
          · simp at hw; subst hw; exact absurd hb hx
      · have := h7 o ho
        have e : binaryWatch o ≠ x := fun e => hx (by rw [← e]; exact binary_is_binary o ho)
        rw [List.count_append, show [x].count (binaryWatch o) = 0 by simp [Ne.symm e]]
        have : (binaryWatch o ∈ Pr ++ [x]) ↔ binaryWatch o ∈ Pr := by simp [e]
        simp only [this]; omega

theorem Gates.push_oside (g : Gates) (negative : Bool) (w : UInt32) :
    (g.push (!negative) w).side negative = g.side negative ∧
    (g.push (!negative) w).oside negative = (g.oside negative).push w ∧
    (g.push (!negative) w).resolveGate = g.resolveGate := by
  unfold Gates.push Gates.side Gates.oside; cases negative <;> exact ⟨rfl, rfl, rfl⟩

theorem andUnmarkBase_eq (s : Solver) (notLit : Lit) (base : Ref) (marks : ByteArray) :
    s.andUnmarkBase notLit base marks = (s.clauseL base).foldl
      (fun m o => if (o != notLit && s.value o == 0) then m.set! (NOT o).toNat 0 else m) marks := by
  unfold andUnmarkBase
  rw [← Array.foldl_toList, lits_toList, ← clauseL_eq_litsL]
  congr 1
  funext m o
  by_cases e1 : (o == notLit) = true
  · have : (o != notLit) = false := by simpa using e1
    rw [ite_eq_left e1, this]; rfl
  · have e1' : (o != notLit) = true := by simpa using e1
    rw [ite_eq_right e1, e1']
    by_cases e2 : (s.value o != 0) = true
    · have : (s.value o == 0) = false := by simpa using e2
      rw [ite_eq_left e2, this]; rfl
    · have : (s.value o == 0) = true := by simpa using e2
      rw [ite_eq_right e2, this]; rfl

theorem arr_get!_of_toList {A : Array UInt32} {Q : List UInt32} (h : A.toList = Q) {i : Nat} (hi : i < A.size) :
    A[i]! ∈ Q := by
  rw [← h]; exact arr_get!_mem hi

theorem arr_index_of_mem {A : Array UInt32} {x : UInt32} (hx : x ∈ A.toList) : ∃ i, i < A.size ∧ A[i]! = x := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hx
  refine ⟨i, by simpa using hi, ?_⟩
  rw [getElem!_pos A i (by simpa using hi), ← e]; simp

theorem gfr_marks {s s1 s2 : Solver} (h1 : s1 = { s with marks := s1.marks }) (F : GFr s1 s2) (m : ByteArray)
    (hm : m = s.marks) : GFr s { s2 with marks := m } := by
  have e : ∀ x, s1.refsL = s.refsL ∧ s1.clauseL x = s.clauseL x ∧ s1.arena.redundant x = s.arena.redundant x := by
    intro x; rw [h1]; exact ⟨rfl, rfl, rfl⟩
  subst hm
  refine ⟨rfl, ?_, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx hn => ?_, by show s2.outOfResources = s.outOfResources; rw [F.oor, h1],
    by show s2.options = s.options; rw [F.opts, h1]⟩
  · show s2.watches = s.watches; rw [F.watches, h1]
  · show s2.refsL = s.refsL; rw [F.refs, h1]; try rfl
  · show s2.clauseL x = s.clauseL x; rw [F.cls x (by rw [h1]; exact hx), h1]; try rfl
  · show s2.arena.redundant x = s.arena.redundant x; rw [F.red x (by rw [h1]; exact hx), h1]; try rfl
  · have := F.live x hx; rw [h1] at this; exact this
  · show s2.vars = s.vars; rw [F.vars, h1]
  · show s2.propagate = s.propagate; rw [F.prop, h1]
  · have hx' : s1.IsTrue x := by rw [h1]; exact hx
    exact F.tru x hx'
  · have hx' : s1.ValidLit x := by rw [h1]; exact hx
    rw [show nvF ({ s2 with marks := s.marks } : Solver).flags _ _ = nvF s2.flags s2.asg _ from rfl, F.nv x hx', h1]
  · have hx' : s1.LiveRef x := by rw [h1]; exact hx
    obtain ⟨y, hy, ht⟩ := F.gsat x hx' hn
    rw [h1] at hy
    exact ⟨y, hy, ht⟩

/-- `kissat_find_and_gate` from clean marks and no gate. -/
theorem findAndGate_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} (D : DI Φ S P conn s) {lit : Lit}
    (hv : s.ValidLit lit) (h0 : ∀ j, s.marks.get! j = 0) (negative : Bool) :
    DI Φ S P conn (s.findAndGate lit negative {}).2.2 ∧ GFr s (s.findAndGate lit negative {}).2.2 ∧
    (s.findAndGate lit negative {}).2.2.asg = s.asg ∧
    ((s.findAndGate lit negative {}).1 = false → (s.findAndGate lit negative {}).2.1 = {}) ∧
    ((s.findAndGate lit negative {}).1 = true → GateOK (s.findAndGate lit negative {}).2.2 lit
      ⟨(s.findAndGate lit negative {}).2.1.side negative, (s.findAndGate lit negative {}).2.1.oside negative,
        (s.findAndGate lit negative {}).2.1.resolveGate⟩) := by
  unfold findAndGate
  split
  · exact ⟨D, GFr.refl s, rfl, fun _ => rfl, fun h => absurd h (by simp)⟩
  obtain ⟨M1, M2, M3, M4⟩ := markBinaries_spec s lit h0
  generalize hmb : s.markBinaries lit = mb at M1 M2 M3 M4
  obtain ⟨n, s1⟩ := mb
  dsimp only at M1 M2 M3 M4 ⊢
  have hU : s1.unmarkBinaries lit = s := by
    obtain ⟨U1, U2⟩ := unmarkBinaries_clean s lit s1.marks M2 M3
    rw [← M1] at U1 U2
    rw [U1]
    have : (s1.unmarkBinaries lit).marks = s.marks := marks_clean_eq (by
      unfold unmarkBinaries; dsimp only; rw [← Array.foldl_toList]
      rw [(foldl_markBin 0 _ _).1, M2]) h0 U2
    rw [this]
  have D1 : DI Φ S P conn s1 := by rw [M1]; exact D.marks _ M2
  split
  · rename_i hn
    have hno := M4.mp (by simpa using hn)
    have : s1 = s := by
      rw [M1]
      have : s1.marks = s.marks := marks_clean_eq M2 h0 (fun j => by
        rw [M3]; unfold MB
        rw [ite_eq_right (fun hh => hno ⟨hh.1.choose, hh.1.choose_spec.1, hh.1.choose_spec.2.1⟩)])
      rw [this]
    rw [this]
    exact ⟨D, GFr.refl s, rfl, fun _ => rfl, fun h => absurd h (by simp)⟩
  split
  · rw [hU]; exact ⟨D, GFr.refl s, rfl, fun _ => rfl, fun h => absurd h (by simp)⟩
  have hvn : s1.ValidLit (NOT lit) := by unfold ValidLit at hv ⊢; rw [IDX_NOT, M1]; exact hv
  have hW1 : ∀ k (hk : k < (s1.watchesOf (NOT lit)).size), watchIsBinary (s1.watchesOf (NOT lit))[k] = false →
      watchRef (s1.watchesOf (NOT lit))[k] ∈ s1.refsL := fun k hk hb =>
    (D1.occ _ (validLit_lt hvn) _ (wvec_mem hk) hb).1
  have AB := andBaseLoop_spec (Φ := Φ) (S := S) (P := P) (conn := conn) (notLit := NOT lit) (s0 := s1) hW1 _ 0 s1 rfl D1
    (GFr.refl s1)
  generalize andBaseLoop (NOT lit) (s1.watchesOf (NOT lit)) 0 s1 = r at AB ⊢
  obtain ⟨ob, s2⟩ := r
  obtain ⟨D2, F2, hA2, hB⟩ := AB
  dsimp only at D2 F2 hA2 hB
  have hasg2 : s2.asg = s.asg := by rw [hA2, M1]
  have hm2 : s2.marks = s1.marks := F2.marks
  have hMB2 : ∀ j, s2.marks.get! j = MB (s.watchesOf lit).data.toList s.marks.size j := fun j => by rw [hm2, M3]
  have hws2 : s2.watchesOf lit = s.watchesOf lit := by
    unfold watchesOf; rw [F2.watches, M1]
  cases ob with
  | none =>
    dsimp only
    have hun : s2.unmarkBinaries lit = { s2 with marks := s.marks } := by
      unfold unmarkBinaries
      dsimp only
      rw [← Array.foldl_toList]
      congr 1
      apply marks_clean_eq (by rw [(foldl_markBin 0 _ _).1, hm2, M2]) h0
      intro j
      rw [(foldl_markBin 0 _ _).2, hMB2, hws2, hm2, M2]
      unfold MB
      split <;> rfl
    rw [hun]
    exact ⟨D2.marks _ (by rw [hm2, M2]), gfr_marks M1 F2 _ rfl, hasg2, fun _ => rfl, fun h => absurd h (by simp)⟩
  | some base =>
    dsimp only
    obtain ⟨q, hq, hqb, hqr, hscan⟩ := hB base rfl
    have hc2 : s2.Core := D2.core
    have SC := (andBaseScan_spec hc2 base (NOT lit) _ _ 0 rfl).2 hscan
    have hqm : (s1.watchesOf (NOT lit))[q] ∈ (s1.watchesOf (NOT lit)).data.toList := wvec_mem hq
    have hbase : largeWatch base = (s1.watchesOf (NOT lit))[q] := by rw [← hqr]; exact largeWatch_watchRef _ hqb
    -- the marks after unmarking the base clause
    generalize hm2d : ({ s2 with marks := ByteArray.empty } : Solver).andUnmarkBase (NOT lit) base s2.marks = m2
    obtain ⟨U1, U2⟩ := foldl_setIf (fun o => o != NOT lit && ({ s2 with marks := ByteArray.empty } : Solver).value o == 0)
      (fun o => (NOT o).toNat) 0 (s2.clauseL base) s2.marks
    rw [andUnmarkBase_eq] at hm2d
    rw [show ({ s2 with marks := ByteArray.empty } : Solver).clauseL base = s2.clauseL base from rfl] at hm2d
    rw [hm2d] at U1 U2
    -- the gate loop
    rw [← Array.foldl_toList]
    have hws2' : ({ s2 with marks := ByteArray.empty } : Solver).watchesOf lit = s.watchesOf lit := hws2
    rw [hws2']
    obtain ⟨Q, G1, G2, G3, G4, G5, G6, G7⟩ := gateLoop_spec negative (s.watchesOf lit).data.toList [] m2 m2 {} {} []
      rfl (fun j => by simp) (by simp) rfl rfl (fun x hx => by simp at hx) (fun o _ => by simp)
    simp only [List.nil_append] at G2 G6 G7
    generalize List.foldl (andGateStep negative) (m2, {}) (s.watchesOf lit).data.toList = R at G1 G2 G3 G4 G5 G6 G7 ⊢
    obtain ⟨m3, g3⟩ := R
    dsimp only at G1 G2 G3 G4 G5 G6 G7 ⊢
    have hsz2 : s2.marks.size = s.marks.size := by rw [hm2, M2]
    have hm3 : m3 = s.marks := by
      apply marks_clean_eq (by rw [G1, U1, hsz2]) h0
      intro j
      rw [G2 j]
      split
      · rfl
      · rename_i hh
        rw [U2 j]
        split
        · rfl
        · rw [hMB2 j]; unfold MB
          rw [ite_eq_right ?_]
          rintro ⟨h1, h2⟩
          exact hh ⟨h1, by rw [U1, hsz2]; exact h2⟩
    rw [hm3]
    refine ⟨D2.marks _ hsz2.symm, gfr_marks M1 F2 _ rfl, hasg2, fun h => absurd h (by simp), fun _ => ?_⟩
    obtain ⟨P1, P2, P3⟩ := g3.push_oside negative (largeWatch base)
    have hQ : (g3.side negative).toList = Q := by rw [G3]; unfold Gates.side; cases negative <;> rfl
    have hO : (g3.oside negative) = #[] := by rw [G4]; unfold Gates.oside; cases negative <;> rfl
    rw [P1, P2, P3, hO, G5]
    have hwsT : ∀ l, ({ s2 with marks := s.marks } : Solver).watchesOf l = s2.watchesOf l := fun _ => rfl
    have hT : ∀ x, ({ s2 with marks := s.marks } : Solver).IsTrue x ↔ s2.IsTrue x := fun _ => Iff.rfl
    have hvars : s2.vars = s.vars := by rw [F2.vars, M1]
    have hv2 : s2.ValidLit lit := by unfold ValidLit at hv ⊢; rw [hvars]; exact hv
    have hwsN : s2.watchesOf (NOT lit) = s1.watchesOf (NOT lit) := by unfold watchesOf; rw [F2.watches]
    have hlw : #[largeWatch base].push (largeWatch base) = #[largeWatch base, largeWatch base] := rfl
    have hlwm : largeWatch base ∈ (s2.watchesOf (NOT lit)).data.toList := by rw [hwsN, hbase]; exact hqm
    have hlwb : watchIsBinary (largeWatch base) = false := largeWatch_not_binary base
    have hlwr : watchRef (largeWatch base) = base := by rw [hbase, hqr]
    have hvn2 : s2.ValidLit (NOT lit) := by unfold ValidLit at hvn ⊢; rw [F2.vars]; exact hvn
    obtain ⟨o1, o2, o3⟩ := D2.occ (NOT lit) (validLit_lt hvn2) _ hlwm hlwb
    rw [hlwr] at o1 o2 o3
    have hwcl1 : wcl ({ s2 with marks := s.marks } : Solver) (NOT lit) (largeWatch base) = s2.clauseL base := by
      unfold wcl; rw [ite_eq_right (by rw [hlwb]; simp), hlwr]; rfl
    have hclb : ∀ y ∈ s2.clauseL base, y ≠ NOT lit → s2.IsFalse y ∨ (¬ s2.IsTrue y ∧ ¬ s2.IsFalse y ∧
        s2.marks.get! (NOT y).toNat ≠ 0) := by
      intro y hy hne
      obtain ⟨k, hk, rfl⟩ := mem_clauseL_iff.mp hy
      exact SC k (Nat.zero_le _) hk hne
    have hside : ∀ i, i < (g3.side negative).size → (g3.side negative)[i]! ∈ (s.watchesOf lit).data.toList ∧
        watchIsBinary (g3.side negative)[i]! = true := fun i hi => G6 _ (arr_get!_of_toList hQ hi)
    have hmsz : 2 * s.vars.toNat ≤ s.marks.size := by
      have := D.shd.marks.2; rw [show (dsh s).marks = zm s.marks from rfl, zm_size] at this; exact this
    have hv30 : s.vars.toNat < 2 ^ 30 := D.shd.inv.ws.varsBound
    have hbin : ∀ x ∈ (s.watchesOf lit).data.toList, watchIsBinary x = true →
        s.ValidLit (watchLit x) ∧ watchLit x ≠ lit ∧ binaryWatch (watchLit x) = x := by
      intro x hx hb
      obtain ⟨-, -, hvo, hne, -, -, -⟩ := D.dbin ⟨x, hx, hb, rfl⟩
      exact ⟨hvo, Ne.symm hne, binaryWatch_watchLit x hb⟩
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun τ hτ hr => ?_, fun _ i hi k hk => ?_⟩
    · obtain ⟨hxL, hxb⟩ := hside k hk
      refine ⟨⟨fun _ => ⟨_, by rw [hwsT, hws2]; exact hxL, hxb, rfl⟩, fun h => absurd h (by rw [hxb]; simp)⟩,
        by rw [hwsT, hws2]; exact hxL⟩
    · have hk0 : k = 0 := by have : k < 1 := hk; omega
      subst hk0
      rw [show (#[].push (largeWatch base) : Array UInt32)[0]! = largeWatch base from rfl]
      refine ⟨⟨fun h => absurd h (by rw [hlwb]; simp), fun _ => ⟨by rw [hlwr]; exact o1, by rw [hlwr]; exact o2,
        fun hg => by rw [hlwr] at hg ⊢; exact o3 hg⟩⟩, by rw [hwsT]; exact hlwm⟩
    · by_cases hall : ∀ y ∈ s2.clauseL base, y ≠ NOT lit → s2.IsFalse y ∨ τ y = false
      · right
        refine ⟨0, Nat.zero_lt_one, fun x hx hne => ?_⟩
        rw [show (#[].push (largeWatch base) : Array UInt32)[0]! = largeWatch base from rfl, hwcl1] at hx
        rcases hall x hx hne with h | h
        · have h1 : s2.IsTrue (NOT x) := (hc2.valCons (NOT x)).1.mpr (by rw [NOT_NOT]; exact h)
          have h2 := hr _ h1
          rw [hτ] at h2; simpa using h2
        · exact h
      · left
        obtain ⟨y, hy, hne, hnf, hty⟩ : ∃ y ∈ s2.clauseL base, y ≠ NOT lit ∧ ¬ s2.IsFalse y ∧ τ y = true := by
          refine Classical.byContradiction fun hn => hall fun y hy hne => ?_
          by_cases hf : s2.IsFalse y
          · exact Or.inl hf
          · right; cases e : τ y
            · rfl
            · exact absurd ⟨y, hy, hne, hf, e⟩ hn
        rcases hclb y hy hne with hf | ⟨hnt, -, hmk⟩
        · exact absurd hf hnf
        rw [hMB2] at hmk
        unfold MB at hmk
        split at hmk
        · rename_i hh
          obtain ⟨⟨w, hw, hwb, hwe⟩, hwl⟩ := hh
          obtain ⟨hvw, -, hwe'⟩ := hbin w hw hwb
          have hwe2 : watchLit w = NOT y := UInt32.toNat_inj.mp hwe
          have hny31 : (NOT y).toNat < 2 ^ 31 := by rw [← hwe2]; have := validLit_lt hvw; omega
          have hbwL : binaryWatch (NOT y) ∈ (s.watchesOf lit).data.toList := by rw [← hwe2, hwe']; exact hw
          have hm20 : m2.get! (NOT y).toNat = 0 := by
            rw [U2]
            rw [ite_eq_left ⟨⟨y, hy, by
              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
              exact ⟨hne, (values_zero_of_unassigned hc2 ⟨hnt, hnf⟩).1⟩, rfl⟩, by rw [hsz2]; exact hwl⟩]
          have hc7 := G7 (NOT y) hny31
          rw [ite_eq_right (fun hh => hh.1 hm20)] at hc7
          have hpos : 0 < (s.watchesOf lit).data.toList.count (binaryWatch (NOT y)) := List.count_pos_iff.mpr hbwL
          have hinQ : binaryWatch (NOT y) ∈ Q := List.count_pos_iff.mp (by omega)
          rw [← hQ] at hinQ
          obtain ⟨i, hi, hie⟩ := arr_index_of_mem hinQ
          refine ⟨i, hi, fun x hx hne' => ?_⟩
          rw [hie] at hx
          unfold wcl at hx
          rw [ite_eq_left (binary_is_binary _ hny31), watchLit_binary _ hny31] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact absurd rfl hne'
          · rw [hτ, hty]; rfl
        · exact absurd rfl hmk
    · have hk0 : k = 0 := by have : k < 1 := hk; omega
      subst hk0
      obtain ⟨hxL, hxb⟩ := hside i hi
      obtain ⟨hvo, hol, hxe⟩ := hbin _ hxL hxb
      have ho31 : (watchLit (g3.side negative)[i]!).toNat < 2 ^ 31 := by have := validLit_lt hvo; omega
      have hosz : (watchLit (g3.side negative)[i]!).toNat < s.marks.size := by have := validLit_lt hvo; omega
      rw [show (#[].push (largeWatch base) : Array UInt32)[0]! = largeWatch base from rfl, hwcl1]
      by_cases hm2o : m2.get! (watchLit (g3.side negative)[i]!).toNat = 0
      · left
        intro τ hτ
        rw [U2] at hm2o
        split at hm2o
        · rename_i hh
          obtain ⟨⟨y, hy, hcond, hyo⟩, -⟩ := hh
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hcond
          have hyo' : NOT y = watchLit (g3.side negative)[i]! := UInt32.toNat_inj.mp hyo
          have hwcl0 : wcl ({ s2 with marks := s.marks } : Solver) lit (g3.side negative)[i]! =
              [lit, watchLit (g3.side negative)[i]!] := by unfold wcl; rw [ite_eq_left hxb]
          rw [hwcl0]
          cases e : τ (watchLit (g3.side negative)[i]!)
          · right
            refine ⟨y, hy, hcond.1, ?_⟩
            have : τ (NOT y) = false := by rw [hyo']; exact e
            rw [hτ] at this; simpa using this
          · left; exact ⟨_, by simp, hol, e⟩
        · exfalso
          rw [hMB2] at hm2o
          unfold MB at hm2o
          rw [ite_eq_left ⟨⟨_, hxL, hxb, rfl⟩, hosz⟩] at hm2o
          exact absurd hm2o (by decide)
      · right; left
        have hc7 := G7 _ ho31
        rw [hxe, ite_eq_left ⟨hm2o, hxL⟩] at hc7
        show (g3.side negative).toList.count (g3.side negative)[i]! <
          (({ s2 with marks := s.marks } : Solver).watchesOf lit).data.toList.count (g3.side negative)[i]!
        rw [hQ, hwsT, hws2]
        omega

end And

end Solver
end LeanKissat
