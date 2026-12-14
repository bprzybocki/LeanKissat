import LeanKissat.Proofs.KittenKT
import LeanKissat.Proofs.KittenPropagate

/-!
# Kitten proofs: propagation keeps the trail invariant
-/

namespace LeanKissat
namespace Kitten

theorem ValsP.neg_one {V : Array Int8} {lits : Nat} (h : ValsP V lits) {y : Nat} (hy : V[y]! < 0) :
    V[y]! = -1 := by
  rcases h.vals y with e | e | e <;> rw [e] at hy ⊢ <;> first | rfl | exact absurd hy (by decide)

theorem ValsP.ne_one {V : Array Int8} {lits : Nat} (_h : ValsP V lits) {y : Nat} (hy : ¬ V[y]! > 0) :
    V[y]! ≠ 1 := by
  intro e; rw [e] at hy; exact hy (by decide)

/-- `assign` never clears the exhaustion flag. -/
theorem assign_flag {k : Kitten} (hres : k.resolved = #[]) (hkl : k.klause = #[]) (x r : UInt32)
    (hf : (k.assign x r).outOfResources = false) : k.outOfResources = false := by
  by_cases h0 : k.level = 0
  · rw [assign_eq0 k x r h0] at hf
    rcases rootReason_cases (assign0 k x) x r hres hkl with ⟨_, e⟩ | ⟨_, _, R, E, e, _⟩ | ⟨_, _, e⟩
    · rw [e] at hf; exact hf
    · rw [e] at hf; exact hf
    · rw [e] at hf; simp at hf
  · obtain ⟨A, U, L, E, F, rr, e, _, hne⟩ := assign_shape k x r hres hkl
    obtain ⟨_, _, _, _, e5, _⟩ := hne h0
    rw [e] at hf; rw [← e5]; exact hf

/-- The two literals of a binary clause watched by `nl` are `nl` and the blocking literal. -/
theorem WatchOK.bin_lits {k : Kitten} {wl : Nat → List Katch} (hk : KSb k wl) {nl : Nat} {w : Katch}
    (hw : WatchOK k.antecedents k.klauses nl w) (hb : w.binary = true) :
    csize k.klauses w.ref.toNat = 2 ∧ ∀ j, j < 2 →
      clit k.klauses w.ref.toNat j = nl ∨ clit k.klauses w.ref.toNat j = w.blit.toNat := by
  have h2 := hw.binary.mp hb
  refine ⟨h2, fun j hj => ?_⟩
  obtain ⟨i, hi, e⟩ := hw.blit
  have hne := hw.ne01 hk
  have hbn := hw.blit_ne
  rcases hw.pos with e0 | e1
  · by_cases hj0 : j = 0
    · subst hj0; exact Or.inl e0.symm
    · right
      have : j = 1 := by omega
      subst this
      have : i = 1 := by
        rcases Nat.lt_or_ge i 1 with hi1 | hi1
        · have : i = 0 := by omega
          subst this; exact absurd (e.symm.trans e0.symm) hbn
        · omega
      subst this; exact e
  · by_cases hj1 : j = 1
    · subst hj1; exact Or.inl e1.symm
    · right
      have : j = 0 := by omega
      subst this
      have : i = 0 := by
        rcases Nat.lt_or_ge i 1 with hi1 | hi1
        · omega
        · have : i = 1 := by omega
          subst this; exact absurd (e.symm.trans e1.symm) hbn
      subst this; exact e

/-- The conflict clause: all literals false, one of them `nl`. -/
def ConfOK (k : Kitten) (nl : Nat) (c : Nat) : Prop :=
  IsClK k c ∧ (∀ j, j < csize k.klauses c → k.values[clit k.klauses c j]! = -1) ∧
    ∃ j, j < csize k.klauses c ∧ clit k.klauses c j = nl

/-- The invariant of the watch loop at the trail level. -/
def PT (k0 : Kitten) (nl : UInt32) (k : Kitten) (ws : Array Katch) (p q : Nat) : Prop :=
  PS k nl ws p q ∧ PFrame k0 k ∧ (k.outOfResources = false → KT k) ∧ k.values[nl.toNat]! = -1

theorem PT.assignStep {k0 k : Kitten} {nl : UInt32} {ws : Array Katch} {p q : Nat}
    (h : PT k0 nl k ws p q) (hp : p < ws.size) {x : UInt32}
    (hP : PS (k.assign x ws[p].ref) nl (ws.set! q ws[p]) (p + 1) (q + 1) ∧
      PFrame k (k.assign x ws[p].ref))
    (hx : x.toNat < k.lits) (hv : k.values[x.toNat]! = 0) (hg : GoodReason k x ws[p].ref) :
    PT k0 nl (k.assign x ws[p].ref) (ws.set! q ws[p]) (p + 1) (q + 1) := by
  obtain ⟨hps, hf, hkt, hnl⟩ := h
  refine ⟨hP.1, hf.trans hP.2, fun hfl => ?_, ?_⟩
  · have hfl0 := assign_flag hps.res hps.kl x ws[p].ref hfl
    exact (hkt hfl0).assign hps.ks hps.res hps.kl hx hv hg hfl
  · rw [hP.2.mono _ (by rw [hnl]; decide)]; exact hnl

/-- The two watched literals of a non-binary clause are `nl` and `otherLit`. -/
theorem otherLit_pos {k : Kitten} {nl : UInt32} {w : Katch}
    (hw : WatchOK k.antecedents k.klauses nl.toNat w) {j : Nat} (hj : j < 2) :
    clit k.klauses w.ref.toNat j = nl.toNat ∨ clit k.klauses w.ref.toNat j = (otherLit k nl w).toNat := by
  rcases otherLit_spec hw with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · by_cases h0 : j = 0
    · subst h0; exact Or.inl e1.symm
    · have : j = 1 := by omega
      subst this; exact Or.inr e2.symm
  · by_cases h0 : j = 0
    · subst h0; exact Or.inr e2.symm
    · have : j = 1 := by omega
      subst this; exact Or.inl e1.symm

theorem propLoop_kt (k : Kitten) (nl : UInt32) (ws : Array Katch) (p q : Nat) (ticks : UInt64)
    (h : PT k nl k ws p q) :
    PT k nl (k.propLoop nl ws p q ticks).k (k.propLoop nl ws p q ticks).ws
        (k.propLoop nl ws p q ticks).p (k.propLoop nl ws p q ticks).q ∧
      ((k.propLoop nl ws p q ticks).conflict = INVALID ∨
        ConfOK (k.propLoop nl ws p q ticks).k nl.toNat
          (k.propLoop nl ws p q ticks).conflict.toNat) := by
  have := propLoop_induct nl (PT k nl) (fun _ _ _ _ h => h.1.ps)
    (fun _ _ _ _ hp h => ⟨h.1.keep hp, h.2.1, h.2.2.1, h.2.2.2⟩)
    (fun k' ws' p' q' hp h hb hv => by
      have hw := h.1.watch hp
      obtain ⟨hc2, hbl⟩ := hw.bin_lits h.1.ks hb
      obtain ⟨i, hi, ei⟩ := hw.blit
      have hneg : ∀ j, j < csize k'.klauses ws'[p'].ref.toNat →
          clit k'.klauses ws'[p'].ref.toNat j ≠ ws'[p'].blit.toNat →
          k'.values[clit k'.klauses ws'[p'].ref.toNat j]! = -1 := fun j hj hne => by
        rcases hbl j (by omega) with e | e
        · rw [e]; exact h.2.2.2
        · exact absurd e hne
      refine h.assignStep hp (h.1.bin hp hv) (by rw [← ei]; exact hw.lit_lt h.1.ks hi) hv ⟨?_, ?_⟩
      · intro _; right; exact ⟨hw.cl, ⟨i, by omega, hi, ei⟩, hneg⟩
      · intro _; right; exact ⟨hw.cl, hw.two, hneg⟩)
    (fun _ _ _ _ hp h _ _ => ⟨h.1.blitOther hp, h.2.1, h.2.2.1, h.2.2.2⟩)
    (fun k' ws' p' q' hp h hb ho r repl v hf hv => by
      have hw := h.1.watch hp
      obtain ⟨h1, h2⟩ := h.1.move hp hb hf hv
      have hspec := findReplacement_spec k' ws'[p'].ref.toNat 2
        (k'.ksize ws'[p'].ref.toNat).toNat INVALID (-1) (by decide)
      rw [hf] at hspec
      obtain ⟨_, hr2, hrs, _, _⟩ : 0 ≤ v ∧ 2 ≤ r ∧ r < (k'.ksize ws'[p'].ref.toNat).toNat ∧
          repl = k'.klit ws'[p'].ref.toNat r ∧ v = k'.values[repl.toNat]! := by
        rcases hspec with h1 | ⟨h1, _⟩
        · exact h1
        · exact absurd h1 (Int8.not_lt.mpr hv)
      have h3 : 3 ≤ csize k'.klauses ws'[p'].ref.toNat := by
        have := hw.two
        have : csize k'.klauses ws'[p'].ref.toNat ≠ 2 := fun e => by
          have := hw.binary.mpr e; rw [hb] at this; exact absurd this (by decide)
        omega
      refine ⟨h1, h.2.1.trans h2, fun hfl => ?_, ?_⟩
      · have hfl' : k'.outOfResources = false := by
          rw [moveWatch_watchKlause_eq] at hfl; exact hfl
        exact (h.2.2.1 hfl').move h.1.ks ws'[p'].ref hw.cl h3 hr2 hrs (fun j hj => by
          rcases otherLit_pos hw hj with e | e
          · rw [e, h.2.2.2]; decide
          · rw [e]; exact h.1.ks.vals.ne_one ho)
      · rw [moveWatch_watchKlause_eq]; exact h.2.2.2)
    (fun k' ws' p' q' hp h hb hv hall => by
      have hw := h.1.watch hp
      have hl : (otherLit k' nl ws'[p']).toNat < k'.lits := by
        rcases otherLit_spec hw with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;>
          exact hw.lit_lt h.1.ks (by have := hw.two; omega)
      have hneg : ∀ j, j < csize k'.klauses ws'[p'].ref.toNat →
          clit k'.klauses ws'[p'].ref.toNat j ≠ (otherLit k' nl ws'[p']).toNat →
          k'.values[clit k'.klauses ws'[p'].ref.toNat j]! = -1 := fun j hj hne => by
        by_cases hj2 : j < 2
        · rcases otherLit_pos hw hj2 with e | e
          · rw [e]; exact h.2.2.2
          · exact absurd e hne
        · exact h.1.ks.vals.neg_one (hall j (by omega) hj)
      have hpos : ∃ j, j < 2 ∧ j < csize k'.klauses ws'[p'].ref.toNat ∧
          clit k'.klauses ws'[p'].ref.toNat j = (otherLit k' nl ws'[p']).toNat := by
        have := hw.two
        rcases otherLit_spec hw with ⟨_, e⟩ | ⟨_, e⟩
        · exact ⟨1, by omega, by omega, e.symm⟩
        · exact ⟨0, by omega, by omega, e.symm⟩
      refine h.assignStep hp (h.1.unit hp hv) hl hv ⟨?_, ?_⟩
      · intro _; right; exact ⟨hw.cl, hpos, hneg⟩
      · intro _; right; exact ⟨hw.cl, hw.two, hneg⟩)
    k ws p q ticks h
  rcases this with ⟨hc, h1, _⟩ | ⟨ws', p', q', hp, h1, hpc, e1, e2, e3, e4⟩
  · exact ⟨h1, Or.inl hc⟩
  · refine ⟨?_, Or.inr ?_⟩
    · rw [e1, e2, e3]; exact ⟨h1.1.keep hp, h1.2.1, h1.2.2.1, h1.2.2.2⟩
    · rw [e4]
      have hw := h1.1.watch hp
      refine ⟨hw.cl, fun j hj => ?_, ?_⟩
      · obtain ⟨hb0, hcase⟩ := hpc
        rcases hcase with ⟨hb, hbv⟩ | ⟨hb, hov, hall⟩
        · obtain ⟨hc2, hbl⟩ := hw.bin_lits h1.1.ks hb
          rcases hbl j (by omega) with e | e
          · rw [e]; exact h1.2.2.2
          · rw [e]; exact h1.1.ks.vals.neg_one hbv
        · by_cases hj2 : j < 2
          · rcases otherLit_pos hw hj2 with e | e
            · rw [e]; exact h1.2.2.2
            · rw [e]; exact h1.1.ks.vals.neg_one hov
          · exact h1.1.ks.vals.neg_one (hall j (by omega) hj)
      · have := hw.two
        rcases hw.pos with e | e
        · exact ⟨0, by omega, e.symm⟩
        · exact ⟨1, by omega, e.symm⟩

theorem KT.setW {k : Kitten} (h : KT k) (W : Array (Array Katch)) : KT { k with watches := W } :=
  { h with }

theorem KT.setWK {k : Kitten} (h : KT k) (W : Array (Array Katch)) (e : Embedding) :
    KT { k with watches := W, kissat := e } := { h with }

theorem KT.setK {k : Kitten} (h : KT k) (e : Embedding) : KT { k with kissat := e } := { h with }

/-- A conflict clause: all literals false, one of them on the current level. -/
def ConflictOK (k : Kitten) (c : Nat) : Prop :=
  IsClK k c ∧ (∀ j, j < csize k.klauses c → k.values[clit k.klauses c j]! = -1) ∧
    ∃ j, j < csize k.klauses c ∧ k.levels[clit k.klauses c j / 2]! = k.level

/-- `propagate_literal` keeps the trail invariant (while the arena is not full); a conflict is a
  clause with all literals false containing the negation of the propagated literal. -/
theorem KT.propagateLiteral {k : Kitten} (h : KS k) (hs : k.status = 0)
    (hkt : k.outOfResources = false → KT k) {lit : UInt32} (hl : lit.toNat < k.lits)
    (hv : k.outOfResources = false → k.values[lit.toNat]! = 1) :
    (k.propagateLiteral lit).2.outOfResources = false →
      KT (k.propagateLiteral lit).2 ∧
      ((k.propagateLiteral lit).1 = INVALID ∨
        ConfOK (k.propagateLiteral lit).2 (lit ^^^ 1).toNat (k.propagateLiteral lit).1.toNat) := by
  have hpf := (h.propagateLiteral hs hl).2.1
  intro hfl
  have hfl0 : k.outOfResources = false :=
    Classical.byContradiction fun hne => by
      have := hpf.flag (by simpa using hne); rw [hfl] at this; exact absurd this (by decide)
  have hnl : (lit ^^^ 1).toNat < k.size := by
    rw [toNat_xor_one]; have := h.lits_le; exact xor_one_lt h.size_even (by omega)
  have hnw : (lit ^^^ 1).toNat < k.watches.size := by rw [h.watches_size]; exact hnl
  have hnv : k.values[(lit ^^^ 1).toNat]! = -1 := by
    rw [toNat_xor_one, h.vals.neg, hv hfl0]
  revert hfl
  unfold Kitten.propagateLiteral
  dsimp only
  intro hfl
  have hpt : PT { k with watches := k.watches.set! (lit ^^^ 1).toNat #[] } (lit ^^^ 1)
      { k with watches := k.watches.set! (lit ^^^ 1).toNat #[] } k.watches[(lit ^^^ 1).toNat]! 0 0 :=
    ⟨PS.init h hs hnw, PFrame.refl _, fun _ => (hkt hfl0).setW _, hnv⟩
  obtain ⟨⟨_, _, h3, _⟩, h5⟩ := propLoop_kt _ _ _ 0 0 (UInt64.ofNat ((8 * k.watches[(lit ^^^ 1).toNat]!.size) >>> 7) + 1) hpt
  generalize ({ k with watches := k.watches.set! (lit ^^^ 1).toNat #[] } : Kitten).propLoop (lit ^^^ 1)
    k.watches[(lit ^^^ 1).toNat]! 0 0 (UInt64.ofNat ((8 * k.watches[(lit ^^^ 1).toNat]!.size) >>> 7) + 1) = r
    at h3 h5 hfl ⊢
  refine ⟨(h3 hfl).setWK _ _, ?_⟩
  rcases h5 with h5 | ⟨c1, c2, c3⟩
  · exact Or.inl h5
  · exact Or.inr ⟨c1, c2, c3⟩

theorem KT.setP {k : Kitten} (h : KT k) (p : UInt32) (hp : k.propagated.toNat ≤ p.toNat) :
    KT { k with propagated := p } :=
  { h.toKW with
    trail_true := h.trail_true
    level_le := h.level_le
    sorted := h.sorted
    pending := fun i hi hi' => h.pending i (by dsimp only at hi; omega) hi'
    root := h.root
    reason := h.reason
    decision := h.decision
    levels := h.levels }

/-- `propagate` keeps the trail invariant (while the arena is not full); a conflict has all its
  literals false and one on the current level. -/
theorem KT.propagate {k : Kitten} (h : KS k) (hs : k.status = 0)
    (hkt : k.outOfResources = false → KT k) (hp : Acc (WhileR propCont propBody) (k, INVALID, 0)) :
    (k.propagate hp).2.outOfResources = false →
      KT (k.propagate hp).2 ∧
      ((k.propagate hp).1 = INVALID ∨ ConflictOK (k.propagate hp).2 (k.propagate hp).1.toNat) := by
  have := kwhile_inv propCont propBody
    (fun s => KS s.1 ∧ s.1.status = 0 ∧
      (s.1.outOfResources = false → KT s.1 ∧ (s.2.1 = INVALID ∨ ConflictOK s.1 s.2.1.toNat)))
    (fun s hc hi => by
      obtain ⟨h1, h2, _, _, h5⟩ := KS.prop_step hc hi.1 hi.2.1
      refine ⟨h1, h2.status.trans hi.2.1, ?_⟩
      obtain ⟨k0, c0, n0⟩ := s
      simp only [propCont, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      dsimp only at hi h1 h2 h5 ⊢
      obtain ⟨hks, hst, hkt0⟩ := hi
      have hl := hks.trail_lt k0.propagated.toNat hc.2
      have hpt := KT.propagateLiteral hks hst (fun hf => (hkt0 hf).1) hl
        (fun hf => (hkt0 hf).1.trail_true _ hc.2)
      have hpf := (hks.propagateLiteral hst hl).2.1
      revert h1 h2 h5
      unfold Kitten.propBody
      dsimp only
      generalize hr : k0.propagateLiteral k0.trail[k0.propagated.toNat]! = r at hpt hpf
      obtain ⟨c, k'⟩ := r
      dsimp only at hpt hpf ⊢
      intro _ _ h5 hfl
      have hfl' : k'.outOfResources = false := hfl
      obtain ⟨hk1, hk2⟩ := hpt hfl'
      have hfl0 : k0.outOfResources = false :=
        Classical.byContradiction fun hne => by
          have := hpf.flag (by simpa using hne); rw [hfl'] at this; exact absurd this (by decide)
      have hkt := (hkt0 hfl0).1
      refine ⟨hk1.setP _ (by rw [h5, hpf.propagated]; omega), ?_⟩
      rcases hk2 with hk2 | ⟨c1, c2, j, hj, e⟩
      · exact Or.inl hk2
      · refine Or.inr ⟨c1, c2, j, hj, ?_⟩
        show k'.levels[clit k'.klauses c.toNat j / 2]! = k'.level
        have hv0 := hkt.trail_true _ hc.2
        rw [e, toNat_xor_one, xor_one_div, hpf.level]
        have hne : k0.values[2 * (k0.trail[k0.propagated.toNat]!.toNat / 2)]! ≠ 0 := by
          rcases same_var (x := 2 * (k0.trail[k0.propagated.toNat]!.toNat / 2))
            (y := k0.trail[k0.propagated.toNat]!.toNat) (by omega) with e' | e'
          · rw [e', hv0]; decide
          · rw [e', hks.vals.neg, hv0]; decide
        rw [hpf.levels_mono _ hne]
        exact hkt.pending _ (Nat.le_refl _) hc.2)
    (k, INVALID, 0) hp ⟨h, hs, fun hf => ⟨hkt hf, Or.inl rfl⟩⟩
  unfold Kitten.propagate
  generalize kwhile propCont propBody (k, INVALID, 0) hp = s at this
  obtain ⟨k', c, n⟩ := s
  obtain ⟨⟨_, _, h3⟩, _⟩ := this
  dsimp only at h3 ⊢
  intro hf
  obtain ⟨h4, h5⟩ := h3 hf
  exact ⟨h4.setK _, h5⟩

/-- Propagation above the root level does not set the exhaustion flag. -/
theorem KS.propagate_flag {k : Kitten} (h : KS k) (hs : k.status = 0)
    (hp : Acc (WhileR propCont propBody) (k, INVALID, 0)) (h0 : k.level ≠ 0) :
    (k.propagate hp).2.outOfResources = k.outOfResources :=
  (h.propagate hs hp).2.1.flag0 h0

/-- A root-level conflict: a clause with all literals false. -/
def RootConf (k : Kitten) (c : Nat) : Prop :=
  IsClK k c ∧ ∀ j, j < csize k.klauses c → k.values[clit k.klauses c j]! = -1

theorem flag_of_frame {k k' : Kitten} (h : QFrame k k') (hf : k'.outOfResources = false) :
    k.outOfResources = false :=
  Classical.byContradiction fun hne => by
    have := h.flag (by simpa using hne); rw [hf] at this; exact absurd this (by decide)

/-- The unit loop keeps the trail invariant at the root level; a conflict is a falsified unit. -/
theorem KT.unitsLoop (k : Kitten) (next : Nat) (h : KS k) (hs : k.status = 0) (h0 : k.level = 0)
    (hkt : k.outOfResources = false → KT k) :
    (k.unitsLoop next).1.outOfResources = false →
      KT (k.unitsLoop next).1 ∧
      ((k.unitsLoop next).2 = INVALID ∨ RootConf (k.unitsLoop next).1 (k.unitsLoop next).2.toNat) := by
  induction k, next using Kitten.unitsLoop.induct with
  | case1 k next hn _ _ _ hv ih =>
    rw [Kitten.unitsLoop, dite_eq_left hn]
    dsimp only
    rw [ite_eq_left hv]
    exact ih h hs h0 hkt
  | case2 k next hn _ _ _ hv hneg =>
    rw [Kitten.unitsLoop, dite_eq_left hn]
    dsimp only
    rw [ite_eq_right hv, ite_eq_left hneg]
    intro hf
    have hu := h.units.mem k.units[next] (by simp)
    refine ⟨hkt hf, Or.inr ⟨hu.1, fun j hj => ?_⟩⟩
    have : j = 0 := by
      have : csize k.klauses k.units[next].toNat = 1 := hu.2
      dsimp only at hj; omega
    subst this
    exact h.vals.neg_one hneg
  | case3 k next hn _ _ _ hv hneg ih =>
    rw [Kitten.unitsLoop, dite_eq_left hn]
    dsimp only
    rw [ite_eq_right hv, ite_eq_right hneg]
    have hu := h.units.mem k.units[next] (by simp)
    have hl : (k.klit k.units[next].toNat 0).toNat < k.lits :=
      h.arena.lit_lt _ hu.1 0 (by rw [hu.2]; omega)
    obtain ⟨h1, h2⟩ := h.assign hs hl (int8_eq_zero hv hneg)
      (fun _ => Or.inr (Or.inl (by show csize k.klauses k.units[next].toNat ≤ 1; omega)))
    intro hf
    have hf1 := flag_of_frame (KS.unitsLoop _ (next + 1) h1 (h2.status.trans hs)).2.1.toQFrame hf
    have hf0 := flag_of_frame h2.toQFrame hf1
    refine ih h1 (h2.status.trans hs) (h2.level.trans h0) (fun _ => ?_) hf
    exact (hkt hf0).assign h.toKSb h.resolved h.klause hl (int8_eq_zero hv hneg)
      ⟨fun h' => absurd h0 h', fun _ => Or.inl ⟨hu.1, hu.2, Array.getElem_mem _, rfl⟩⟩ hf1
  | case4 k next hn =>
    rw [Kitten.unitsLoop, dite_eq_right hn]
    exact fun hf => ⟨hkt hf, Or.inl rfl⟩

end Kitten
end LeanKissat
