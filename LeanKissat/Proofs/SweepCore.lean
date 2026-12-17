import LeanKissat.Proofs.SweepInv

/-!
# `add_core`: the units of the cores

`add_core` simplifies the lemmas of a core stack with the root values: an empty lemma makes the
solver inconsistent, a unit is assigned. The lemmas are implied and their variables are active
or assigned (`CoreOK`), so the units are implied (`DI.unit`) and an empty lemma has no model.
-/

namespace LeanKissat
namespace Solver

variable {Φ : (Nat → Bool) → Prop}

/-! ### The round invariant under units and statistics -/

/-- The statistics are not part of the round invariant. -/
theorem SwRI.stats {S : Solver → Prop} {t0 : Solver} {N : Lit → Prop} {t : Solver} (h : SwRI Φ S t0 N t)
    (st : Counters) : SwRI Φ S t0 N { t with stats := st } :=
  ⟨h.di.stats st, h.env.frame rfl rfl (fun _ _ => rfl) (fun _ _ _ _ => rfl), h.nv, h.marks, h.stale, h.uniq,
    h.prop, h.trail, h.tnew, h.tmono, h.nsame, h.vars⟩

/-- An implied unassigned literal whose variable kitten may see is learned as a unit. -/
theorem SwRI.unit {S : Solver → Prop} {t0 : Solver} {N : Lit → Prop} {t : Solver} (h : SwRI Φ S t0 N t)
    {x : Lit} (hp : PV t0 (x.toNat / 2)) (hz : t.value x = 0) (hi : Implied Φ [x]) :
    SwRI Φ S t0 N (t.learnedUnit x) := by
  have hc := h.di.core
  have hx : t.ValidLit x := by unfold ValidLit; rw [IDX_toNat, h.vars]; exact hp.1
  have hun : ¬ t.IsTrue x ∧ ¬ t.IsFalse x := by
    unfold IsTrue IsFalse; unfold value at hz; rw [hz]; exact ⟨by decide, by decide⟩
  have hnv : nvF t.flags t.asg (IDX x).toNat = false := by
    rw [IDX_toNat, h.nsame _ hp.1]; exact hp.2
  obtain ⟨f1, f2, -, f4⟩ := learnedUnit_fields t x
  obtain ⟨-, g2, -, -⟩ := learnedUnit_frame (s := t) x
  have hN : NSame t.flags t.asg (t.learnedUnit x).flags (t.learnedUnit x).asg t.vars.toNat :=
    (actF_solverAssign (W := t) h.di.shd.act.core hc hx hun hnv t.probing 0 false UNIT_REASON).2
  have hT := learnedUnit_isTrue hc hx
  have hF := learnedUnit_isFalse hc hx
  have hTr := learnedUnit_trailL t x
  have hlive : ∀ r, (t.learnedUnit x).LiveRef r ↔ t.LiveRef r := fun r => by unfold LiveRef refsL; rw [f1]
  have hcl : ∀ r, (t.learnedUnit x).clauseL r = t.clauseL r := fun r => by unfold clauseL; rw [f1]
  have hwo : ∀ l, (t.learnedUnit x).watchesOf l = t.watchesOf l := fun l => by unfold watchesOf; rw [f2]
  have hFF : ∀ l, t.IsFalse l → (t.learnedUnit x).IsFalse l := fun l hl =>
    (hF l).mpr (Or.inr ⟨fun e => hun.2 (e ▸ hl), hl⟩)
  refine ⟨?_, h.env.frame g2 f2 (fun c _ => by rw [f1]) (fun c _ i _ => by rw [f1]), ?_,
    fun j => by rw [learnedUnit_marksEq]; exact h.marks j, ?_, ?_, f4.trans h.prop, ?_, ?_, ?_,
    h.nsame.trans (h.vars ▸ hN), g2.trans h.vars⟩
  · rw [f4]; exact h.di.unit hx hun hnv hi
  · intro r hr y hy
    rw [hlive] at hr; rw [hcl] at hy
    rw [hN _ ((h.di.live r hr).2.2 y hy)]; exact h.nv r hr y hy
  · intro l hl w hw hb hg
    rw [g2] at hl; rw [hwo] at hw; rw [f1] at hg; rw [hcl]
    exact (h.stale l hl w hw hb hg).imp_right (Or.imp_left (hFF l))
  · intro l hl hf hn
    rw [g2] at hl; rw [hwo, f1]
    exact h.uniq l hl (fun e => hf (hFF l e)) hn
  · obtain ⟨L, hL⟩ := h.trail
    exact ⟨L ++ [x], by rw [hTr, hL, List.append_assoc]⟩
  · intro y hy
    rcases (hT y).mp hy with e | ⟨-, hy'⟩
    · exact Or.inr (by rw [hTr, e]; simp)
    · exact (h.tnew y hy').imp_right fun m => by rw [hTr]; exact List.mem_append_left _ m
  · intro y hy
    have hy' := h.tmono y hy
    refine (hT y).mpr (Or.inr ⟨fun e => hun.2 ?_, hy'⟩)
    have := (hc.valCons y).1.mp hy'
    rw [e, NOT_NOT] at this; exact this

/-- A literal that is neither unassigned nor true is false. -/
theorem isFalse_of_value {t : Solver} (hc : t.Core) {y : Lit} (h1 : vPos (t.value y) = false)
    (h2 : t.value y ≠ 0) : t.IsFalse y := by
  unfold IsFalse; unfold value at h1 h2
  rcases hc.domain y.toNat with e | e | e
  · exact absurd e h2
  · rw [e] at h1; exact absurd h1 (by decide)
  · exact e

/-! ### The literal loop -/

/-- The outcome `r` of the literal loop of `add_core` on `[l, p)` from the write position `q`:
  the unassigned literals are written below the final write position, the positions from there
  on are unchanged, and the last written literal is the unit. -/
structure CoreLitsOK (s : Solver) (core : Array Lit) (l p q : Nat) (unit : Lit) (r : Bool × Array Lit × Nat × Lit) :
    Prop where
  size : r.2.1.size = core.size
  ge : q ≤ r.2.2.1
  le : r.2.2.1 ≤ q + (p - l)
  frame : ∀ j, r.2.2.1 ≤ j → r.2.1[j]! = core[j]!
  same : r.2.2.1 = q → r.2.2.2 = unit
  unit : r.2.2.1 ≠ q → s.value r.2.2.2 = 0 ∧ ∃ j, l ≤ j ∧ j < p ∧ core[j]! = r.2.2.2
  lits : r.1 = false → ∀ j, l ≤ j → j < p → vPos (s.value core[j]!) = false ∧
    (s.value core[j]! = 0 → r.2.2.1 ≠ q ∧ (r.2.2.1 = q + 1 → core[j]! = r.2.2.2))

theorem addCoreLits_spec (s : Solver) (p : Nat) : ∀ (core : Array Lit) (l q : Nat) (unit : Lit), q ≤ l →
    CoreLitsOK s core l p q unit (addCoreLits s core l p q unit) := by
  intro core l
  induction h : p - l generalizing core l with
  | zero =>
    intro q unit _
    rw [addCoreLits, ite_eq_right (by omega)]
    exact ⟨rfl, Nat.le_refl _, Nat.le_add_right _ _, fun _ _ => rfl, fun _ => rfl, fun e => absurd rfl e,
      fun _ j h1 h2 => absurd h2 (by omega)⟩
  | succ n ih =>
    intro q unit hq
    rw [addCoreLits, ite_eq_left (by omega)]
    dsimp only
    split
    · rename_i hv
      exact ⟨rfl, Nat.le_refl _, Nat.le_add_right _ _, fun _ _ => rfl, fun _ => rfl, fun e => absurd rfl e,
        fun e => by simp at e⟩
    · rename_i hv
      split
      · rename_i hz
        have hz' : s.value core[l]! = 0 := by simpa using hz
        have R := ih (core.set! q core[l]!) (l + 1) (by omega) (q + 1) core[l]! (by omega)
        have hset : ∀ j, q ≠ j → (core.set! q core[l]!)[j]! = core[j]! := fun j hj =>
          Array.getElem!_set!_ne _ _ _ _ hj
        refine ⟨by rw [R.size]; simp, by have := R.ge; omega, by have := R.le; omega, fun j hj => ?_,
          fun e => absurd e (by have := R.ge; omega), fun _ => ?_, fun hb j h1 h2 => ?_⟩
        · rw [R.frame j hj, hset j (by have := R.ge; omega)]
        · by_cases e : (addCoreLits s (core.set! q core[l]!) (l + 1) p (q + 1) core[l]!).2.2.1 = q + 1
          · rw [R.same e]; exact ⟨hz', l, Nat.le_refl _, by omega, rfl⟩
          · obtain ⟨u1, j, j1, j2, j3⟩ := R.unit e
            rw [hset j (by omega)] at j3
            exact ⟨u1, j, by omega, j2, j3⟩
        · by_cases e : j = l
          · subst e
            refine ⟨by simpa using hv, fun _ => ⟨by have := R.ge; omega, fun e => (R.same e).symm⟩⟩
          · obtain ⟨a1, a2⟩ := R.lits hb j (by omega) h2
            rw [hset j (by omega)] at a1 a2
            refine ⟨a1, fun hj => ?_⟩
            obtain ⟨b1, -⟩ := a2 hj
            exact ⟨by have := R.ge; omega, fun e => absurd e b1⟩
      · rename_i hz
        have R := ih core (l + 1) (by omega) q unit (by omega)
        refine ⟨R.size, R.ge, by have := R.le; omega, R.frame, R.same, fun e => ?_, fun hb j h1 h2 => ?_⟩
        · obtain ⟨u1, j, j1, j2, j3⟩ := R.unit e
          exact ⟨u1, j, by omega, j2, j3⟩
        · by_cases e : j = l
          · subst e
            exact ⟨by simpa using hv, fun e => absurd e (by simpa using hz)⟩
          · exact R.lits hb j (by omega) h2

/-! ### The lemmas of a core -/

theorem coreLemmaEnd_le (c : Array Lit) (p : Nat) (hp : p ≤ c.size) : coreLemmaEnd c p ≤ c.size := by
  induction h : c.size - p generalizing p with
  | zero => rw [coreLemmaEnd, ite_eq_right (by omega)]; exact hp
  | succ n ih =>
    rw [coreLemmaEnd, ite_eq_left (by omega)]
    split
    · exact ih (p + 1) (by omega) (by omega)
    · exact hp

/-- The lemma starting at `p` has no `INVALID_LIT`. -/
theorem coreLemmaEnd_ne (c : Array Lit) (p : Nat) : ∀ j, p ≤ j → j < coreLemmaEnd c p → c[j]! ≠ INVALID_LIT := by
  induction h : c.size - p generalizing p with
  | zero => rw [coreLemmaEnd, ite_eq_right (by omega)]; intro j h1 h2; omega
  | succ n ih =>
    rw [coreLemmaEnd, ite_eq_left (by omega)]
    split
    · rename_i hne
      intro j h1 h2
      by_cases e : j = p
      · subst e; simpa using hne
      · exact ih (p + 1) (by omega) j (by omega) h2
    · intro j h1 h2; omega

/-- A lemma ending before the end of the stack is terminated. -/
theorem coreLemmaEnd_inv (c : Array Lit) (p : Nat) (he : coreLemmaEnd c p < c.size) :
    c[coreLemmaEnd c p]! = INVALID_LIT := by
  induction h : c.size - p generalizing p with
  | zero => rw [coreLemmaEnd, ite_eq_right (by omega)] at he ⊢; omega
  | succ n ih =>
    rw [coreLemmaEnd, ite_eq_left (by omega)] at he ⊢
    by_cases hne : (c[p]! != INVALID_LIT) = true
    · rw [ite_eq_left hne] at he ⊢; exact ih (p + 1) he (by omega)
    · rw [ite_eq_right hne]; simpa using hne

/-- `coreLemmaEnd` reads the positions from `p` on. -/
theorem coreLemmaEnd_congr {a b : Array Lit} (hs : a.size = b.size) (p : Nat) (he : ∀ j, p ≤ j → a[j]! = b[j]!) :
    coreLemmaEnd a p = coreLemmaEnd b p := by
  induction h : a.size - p generalizing p with
  | zero =>
    rw [coreLemmaEnd.eq_1 a p, coreLemmaEnd.eq_1 b p, ite_eq_right (show ¬ p < a.size by omega),
      ite_eq_right (show ¬ p < b.size by omega)]
  | succ n ih =>
    rw [coreLemmaEnd.eq_1 a p, coreLemmaEnd.eq_1 b p, ite_eq_left (show p < a.size by omega),
      ite_eq_left (show p < b.size by omega), he p (Nat.le_refl _)]
    split
    · exact ih (p + 1) (fun j hj => he j (by omega)) (by omega)
    · rfl

theorem drop_eq_range'_map (c : Array Lit) : ∀ (n p : Nat), p + n ≤ c.size →
    c.toList.drop p = (List.range' p n).map (fun j => c[j]!) ++ c.toList.drop (p + n) := by
  intro n
  induction n with
  | zero => intro p _; simp
  | succ n ih =>
    intro p hp
    have hl : p < c.toList.length := by simp; omega
    rw [List.drop_eq_getElem_cons hl, ih (p + 1) (by omega), List.range'_succ]
    simp only [List.map_cons, List.cons_append, Array.getElem_toList, getElem!_pos c p (by omega)]
    rw [show p + 1 + n = p + (n + 1) by omega]

/-- The lemma `[p, coreLemmaEnd c p)` starting at the start of a lemma is a segment of
  `CoreOK`. -/
theorem CoreOK.seg {P : Nat → Prop} {c : Array Lit} (h : CoreOK Φ P c) {p : Nat} (hp : p < c.size)
    (hs : p ≠ 0 → c[p - 1]! = INVALID_LIT) :
    Implied Φ ((List.range' p (coreLemmaEnd c p - p)).map (fun j => c[j]!)) ∧
      ∀ j, p ≤ j → j < coreLemmaEnd c p → P (c[j]!.toNat / 2) := by
  have e1 := coreLemmaEnd_ge c p
  have e2 := coreLemmaEnd_le c p (by omega)
  generalize hL : (List.range' p (coreLemmaEnd c p - p)).map (fun j => c[j]!) = L
  have hmem : ∀ y, y ∈ L ↔ ∃ j, p ≤ j ∧ j < coreLemmaEnd c p ∧ c[j]! = y := by
    intro y; rw [← hL, List.mem_map]
    constructor
    · rintro ⟨j, hj, e⟩; rw [List.mem_range'_1] at hj; exact ⟨j, hj.1, by omega, e⟩
    · rintro ⟨j, j1, j2, e⟩; exact ⟨j, by rw [List.mem_range'_1]; omega, e⟩
  have hd := drop_eq_range'_map c (coreLemmaEnd c p - p) p (by omega)
  rw [hL, show p + (coreLemmaEnd c p - p) = coreLemmaEnd c p by omega] at hd
  have hdec : c.toList = c.toList.take p ++ L ++ c.toList.drop (coreLemmaEnd c p) := by
    rw [List.append_assoc, ← hd, List.take_append_drop]
  have hA : c.toList.take p = [] ∨ (c.toList.take p).getLast? = some INVALID_LIT := by
    by_cases e : p = 0
    · left; rw [e, List.take_zero]
    · right
      rw [List.getLast?_take, ite_eq_right e, List.getElem?_eq_getElem (by simp; omega)]
      show some _ = _
      rw [← hs e, Array.getElem_toList, getElem!_pos c (p - 1) (by omega)]
  have hB : (c.toList.drop (coreLemmaEnd c p)).head? = some INVALID_LIT ∨
      (c.toList.drop (coreLemmaEnd c p) = [] ∧ L ≠ []) := by
    by_cases e : coreLemmaEnd c p < c.size
    · left
      rw [List.head?_drop, List.getElem?_eq_getElem (by simp; omega), Array.getElem_toList,
        ← getElem!_pos c _ e, coreLemmaEnd_inv c p e]
    · right
      refine ⟨List.drop_of_length_le (by simp; omega), fun hn => ?_⟩
      have := (hmem c[p]!).mpr ⟨p, Nat.le_refl _, by omega, rfl⟩
      rw [hn] at this; exact absurd this (by simp)
  have hI : INVALID_LIT ∉ L := fun hm => by
    obtain ⟨j, j1, j2, e⟩ := (hmem _).mp hm
    exact coreLemmaEnd_ne c p j j1 j2 e
  obtain ⟨h1, h2⟩ := h _ _ _ hdec hA hB hI
  exact ⟨h1, fun j j1 j2 => h2 _ ((hmem _).mpr ⟨j, j1, j2, rfl⟩)⟩

/-! ### The lemma loop -/

/-- A consistent solver with the round invariant. -/
theorem SwRI.rs {S : Solver → Prop} {t0 : Solver} {N : Lit → Prop} {t : Solver} (h : SwRI Φ S t0 N t) :
    SwRS Φ S t0 N t :=
  ⟨fun e => absurd (e.symm.trans h.di.incons) (by decide), fun _ => h⟩

/-- The lemma loop of `add_core` from the start `p` of a lemma keeps the round invariant, the
  positions from `p` on being those of the core `c0`. -/
theorem addCoreLoop_rs {S : Solver → Prop} {t0 : Solver} {N : Lit → Prop} {c0 : Array Lit}
    (hc : CoreOK Φ (PV t0) c0) : ∀ (n : Nat) (core : Array Lit) (p q : Nat) (s : Solver), c0.size - p ≤ n →
      core.size = c0.size → q ≤ p → (∀ j, p ≤ j → core[j]! = c0[j]!) →
      (p < c0.size → p ≠ 0 → c0[p - 1]! = INVALID_LIT) → SwRI Φ S t0 N s →
      SwRS Φ S t0 N (addCoreLoop core p q s).2.2 ∧ (addCoreLoop core p q s).2.2.outOfResources = s.outOfResources ∧
        (addCoreLoop core p q s).2.2.watches = s.watches ∧ (addCoreLoop core p q s).2.2.arena = s.arena := by
  intro n
  induction n with
  | zero =>
    intro core p q s hn hsz _ _ _ hs
    rw [addCoreLoop, dite_eq_right_iff.mpr (fun h => absurd h (by omega))]
    exact ⟨hs.rs, rfl, rfl, rfl⟩
  | succ n ih =>
    intro core p q s hn hsz hq hfr hst hs
    rw [addCoreLoop]
    split
    · rename_i hp
      dsimp only
      have hE : coreLemmaEnd core p = coreLemmaEnd c0 p := coreLemmaEnd_congr hsz p hfr
      have hp0 : p < c0.size := by omega
      obtain ⟨hI, hP⟩ := hc.seg hp0 (hst hp0)
      have e1 := coreLemmaEnd_ge c0 p
      have e2 := coreLemmaEnd_le c0 p (by omega)
      have e3 := coreLemmaEnd_ne c0 p
      have e4 := coreLemmaEnd_inv c0 p
      have R := addCoreLits_spec s (coreLemmaEnd c0 p) core p q INVALID_LIT hq
      rw [hE]
      generalize coreLemmaEnd c0 p = e at *
      generalize addCoreLits s core p e q INVALID_LIT = r at R ⊢
      obtain ⟨b, core', q', u⟩ := r
      obtain ⟨rs, rge, rle, rfr, -, runit, rlits⟩ := R
      dsimp only at rs rge rle rfr runit rlits ⊢
      have hqe : q' ≤ e := by omega
      have hmem : ∀ y, y ∈ (List.range' p (e - p)).map (fun j => c0[j]!) → ∃ j, p ≤ j ∧ j < e ∧ c0[j]! = y := by
        intro y hy
        obtain ⟨j, hj, hj'⟩ := List.mem_map.mp hy
        rw [List.mem_range'_1] at hj
        exact ⟨j, hj.1, by omega, hj'⟩
      have hm : c0.size - (e + 1) ≤ n := by omega
      have hst' : e + 1 < c0.size → e + 1 ≠ 0 → c0[e + 1 - 1]! = INVALID_LIT := by
        intro h1 _; rw [show e + 1 - 1 = e by omega]; exact e4 (by omega)
      have hfr' : ∀ j, e + 1 ≤ j → core'[j]! = c0[j]! := fun j hj => by
        rw [rfr j (Nat.le_trans hqe (Nat.le_of_succ_le hj)), hfr j (Nat.le_trans e1 (Nat.le_of_succ_le hj))]
      split
      · exact ih core' (e + 1) q s hm (by rw [rs, hsz]) (by omega) hfr' hst' hs
      · rename_i hb
        have hb' : b = false := by simpa using hb
        split
        · rename_i hz
          have hz' : q' = q := by simp at hz; omega
          refine ⟨⟨fun _ => ⟨hs.di.unsat_of hI fun y hy => ?_, hs.di.level⟩, fun h => by cases h⟩, rfl, rfl, rfl⟩
          obtain ⟨j, j1, j2, rfl⟩ := hmem y hy
          obtain ⟨a1, a2⟩ := rlits hb' j j1 j2
          rw [hfr j j1] at a1 a2
          exact isFalse_of_value hs.di.core a1 fun e0 => (a2 e0).1 hz'
        · split
          · rename_i hz hone
            have hq' : q' = q + 1 := by simp at hz hone; omega
            obtain ⟨u0, j, j1, j2, ju⟩ := runit (by omega)
            rw [hfr j j1] at ju
            have hpv : PV t0 (u.toNat / 2) := by rw [← ju]; exact hP j j1 j2
            have himp : Implied Φ [u] := hs.di.unit_of hI fun y hy hyu => by
              obtain ⟨k, k1, k2, rfl⟩ := hmem y hy
              obtain ⟨a1, a2⟩ := rlits hb' k k1 k2
              rw [hfr k k1] at a1 a2
              exact isFalse_of_value hs.di.core a1 fun e0 => hyu ((a2 e0).2 hq')
            have hs1 : SwRI Φ S t0 N (INC! (s.assignUnit u) sweep_units) := (hs.unit hpv u0 himp).stats _
            obtain ⟨a1, a2, a3, a4⟩ := ih core' (e + 1) q _ hm (by rw [rs, hsz]) (by omega) hfr' hst' hs1
            exact ⟨a1, a2.trans (learnedUnit_frame (s := s) u).2.2.1, a3.trans (learnedUnit_fields s u).2.1,
              a4.trans (learnedUnit_fields s u).1⟩
          · exact ih (core'.set! q' INVALID_LIT) (e + 1) (q' + 1) s hm (by rw [Array.size_set!, rs, hsz])
              (Nat.succ_le_succ hqe) (fun j hj => by
                rw [Array.getElem!_set!_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hqe) hj)),
                  hfr' j hj]) hst' hs
    · exact ⟨hs.rs, rfl, rfl, rfl⟩

/-! ### `add_core` -/

theorem setCore_core_self (sw : Sweeper) (i : Nat) : sw.setCore i (sw.core i) = sw := by
  by_cases h : (i == 0) = true <;> simp [Sweeper.setCore, Sweeper.core, h]

theorem setCore_core_eq (sw : Sweeper) (i : Nat) (c : Array Lit) : (sw.setCore i c).core i = c := by
  by_cases h : (i == 0) = true <;> simp [Sweeper.setCore, Sweeper.core, h]

/-- `setCore i` keeps the other core. -/
theorem setCore_core_other (sw : Sweeper) (i : Nat) (c : Array Lit) (j : Nat) (hj : (j == 0) = !(i == 0)) :
    (sw.setCore i c).core j = sw.core j := by
  by_cases h : (i == 0) = true
  · rw [h] at hj; simp [Sweeper.setCore, Sweeper.core, h, hj]
  · have h' : (i == 0) = false := by simpa using h
    rw [h'] at hj; simp [Sweeper.setCore, Sweeper.core, h', hj]

/-- `add_core` keeps the round invariant. -/
theorem addCore_rs {S : Solver → Prop} {t0 : Solver} {N : Lit → Prop} (s : Solver) (sw : Sweeper) (i : Nat)
    (hs : SwRS Φ S t0 N s) (hc : CoreOK Φ (PV t0) (sw.core i)) :
    SwRS Φ S t0 N (addCore s sw i).1 ∧ (addCore s sw i).1.outOfResources = s.outOfResources ∧
      (∀ j, (j == 0) = !(i == 0) → (addCore s sw i).2.core j = sw.core j) ∧
      (addCore s sw i).2 = (sw.setCore i ((addCore s sw i).2.core i)) ∧
      (addCore s sw i).1.watches = s.watches ∧ (addCore s sw i).1.arena = s.arena ∧
      (s.inconsistent = true → (addCore s sw i).1 = s) := by
  unfold addCore
  by_cases hi : s.inconsistent = true
  · rw [ite_eq_left hi]
    exact ⟨hs, rfl, fun _ _ => rfl, (setCore_core_self sw i).symm, rfl, rfl, fun _ => rfl⟩
  · have hi' : s.inconsistent = false := by simpa using hi
    rw [ite_eq_right hi]
    dsimp only
    have R := addCoreLoop_rs hc (sw.core i).size (sw.core i) 0 0 s (by omega) rfl (Nat.le_refl _)
      (fun _ _ => rfl) (fun _ h => absurd rfl h) (hs.2 hi')
    generalize addCoreLoop (sw.core i) 0 0 s = r at R ⊢
    obtain ⟨R1, R2, R3, R4⟩ := R
    split
    · exact ⟨R1, R2, fun j hj => setCore_core_other sw i _ j hj, by rw [setCore_core_eq], R3, R4,
        fun h => absurd h hi⟩
    · exact ⟨R1, R2, fun j hj => setCore_core_other sw i _ j hj, by rw [setCore_core_eq], R3, R4,
        fun h => absurd h hi⟩

end Solver
end LeanKissat
