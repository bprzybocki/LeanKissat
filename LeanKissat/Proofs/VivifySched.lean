import LeanKissat.Proofs.VivifyFlush
import LeanKissat.Proofs.RedSweep

/-!
# The setup of a vivification round

Between flushing and watching the large clauses again, a round state has no large watches (`NW`).
`simplify_vivification_candidate` (removing satisfied candidates, replacing a candidate with two
non-false literals by a binary clause, removing root-false literals in place), the scheduling loop,
the prioritization flags and the sorting keep `NW`; `roundSetup_spec` gives the round state.
-/

namespace LeanKissat
namespace Arena

theorem setVivify_same {a : Arena} (h : a.Layout) {r : Ref} (hr : r ∈ a.chain 0 a.sizeWards) (b : Bool) :
    Same a (a.setVivify r b) := by
  apply setWord0_same h hr
  simp only [keyMask, ClauseHeader.vivifyBit, ClauseHeader.garbageBit,
    ClauseHeader.redundantBit, ClauseHeader.shrunkenBit]
  cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> bv_k

end Arena

namespace Solver
open Arena Std.Do

/-- The invariant of a round without large watches carries over to a state with the same
  assignment and analysis side whose watches and clauses keep the structural conditions. -/
theorem NW.of_lf {Φ : (Nat → Bool) → Prop} {S t u : Solver} (h : NW Φ S t) (hx : XInv u) (hlf : lfTuple u = lfTuple t)
    (hz : SzMono u t)
    (hact : actF u.flags = actF t.flags) (hfx : fxS u.flags = fxS t.flags) (hlay : u.arena.Layout)
    (hwords : ∀ l, WordsOK (u.watchesOf l).data.toList)
    (hlarge : ∀ l b r, WEntry.large b r ∈ u.entries l → r ∈ u.refsL ∧ u.arena.garbage r = true)
    (hbin : ∀ a b, u.BinWatched a b → u.BinWatched b a ∧ t.ValidLit a ∧ t.ValidLit b ∧ a ≠ b)
    (hwsz : 2 * t.vars.toNat ≤ u.watches.size)
    (hcnt : ∀ a b, (u.entries a).count (.bin b) = (u.entries b).count (.bin a))
    (hbinRoot : ∀ a b, u.BinWatched a b → t.IsFalse b → t.IsTrue a)
    (hlive : ∀ r, u.LiveRef r → 3 ≤ (u.arena.size r).toNat ∧ (u.clauseL r).Nodup ∧ ∀ x ∈ u.clauseL r, t.ValidLit x)
    (hnf : ∀ r, u.LiveRef r → (∃ x ∈ u.clauseL r, t.IsTrue x) ∨
      ∃ x ∈ u.clauseL r, ∃ y ∈ u.clauseL r, x ≠ y ∧ ¬ t.IsFalse x ∧ ¬ t.IsFalse y)
    (hdb : ∀ c, u.InDB c → Implied Φ c ∧ ∀ x ∈ c, ∃ c', t.InDB c' ∧ x ∈ c')
    (hll : LLOK u)
    (hirr : ∀ d, t.InIrrDB d → (∃ x ∈ d, t.RootTrue x) ∨ ∃ d', u.InIrrDB d' ∧ ∀ x ∈ d', x ∈ d)
    (hhigh : ∀ l : Lit, 2 * t.vars.toNat ≤ l.toNat → u.entries l = []) : NW Φ S u := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, _, f14, f15, _⟩ := lf_fields hlf
  have hF := flg_of_anaSide f2
  have eV : ∀ l, u.ValidLit l ↔ t.ValidLit l := fun l => by unfold ValidLit; rw [f12]
  have eF : ∀ l, u.IsFalse l ↔ t.IsFalse l := fun l => by simp [IsFalse, f1]
  have eT : ∀ l, u.IsTrue l ↔ t.IsTrue l := fun l => by simp [IsTrue, f1]
  have eTr : u.trailL = t.trailL := by unfold trailL; rw [f1]
  have hcore : u.Core := core_congr f1 f12 h.core
  refine ⟨hcore, levelOK_congr f1 f3 f4 f5 h.levelOK (lf_frameDecision hlf) (lf_frameUsed hlf) (lf_levels hlf), hlay,
    rootImplied_transfer f1 h.roots, ?_, fun c hc => (hdb c hc).1, by rw [f3]; exact h.level,
    by rw [eTr]; exact h.trail, by rw [f5]; exact h.prop, by rw [f1]; exact h.unfl, hwords, hlarge,
    fun a b hab => ?_, by rw [f6]; exact h.delayed, by rw [f12]; exact hwsz, by rw [f12]; exact h.varsBound,
    hcnt, fun r hr => ?_, fun r hr => ?_, fun a b hab hfb => (eT a).mpr (hbinRoot a b hab ((eF b).mp hfb)),
    fun i b hb => by unfold abit abits; rw [f1]; exact h.clean i b hb, by rw [f15]; exact h.clauseEmpty, by rw [lf_levels hlf]; exact h.levelsEmpty, by rw [lf_shrinkable hlf]; exact h.shrinkEmpty,
    by rw [Flg.inconsistent hF]; exact h.incons, by rw [f14]; exact h.watching, h.imp.flg hF,
    h.marks.congr f7 f12, hll,
    h.act.of_mem hact f1 f12 f9 f10 f11 hfx (lfTuple_ukey hlf) (fun c hc x hx => Or.inl ((hdb c hc).2 x hx)),
    h.cont.trans (IMono.cont ⟨IrrMono.mk' (fun d hd => ?_) (fun l hl => (rootTrue_congr f1 l).mpr hl),
      IMap.of_flg hF⟩ hcore), fun l hl => hhigh l (by rw [f12] at hl; exact hl), hx,
    by rw [lf_analyzed hlf]; exact h.anaEmpty, h.cap.mono hz f12⟩
  · have := h.rsizes; unfold ReasonSizes at *; rw [f12, f1, eTr]; exact this
  · obtain ⟨k1, k2, k3, k4⟩ := hbin a b hab
    exact ⟨k1, (eV a).mpr k2, (eV b).mpr k3, k4⟩
  · obtain ⟨l1, l2, l3⟩ := hlive r hr
    exact ⟨l1, l2, fun x hx => (eV x).mpr (l3 x hx)⟩
  · rcases hnf r hr with ⟨x, hx, hxt⟩ | ⟨x, hx, y, hy, hxy, hnx, hny⟩
    · exact Or.inl ⟨x, hx, (eT x).mpr hxt⟩
    · exact Or.inr ⟨x, hx, y, hy, hxy, fun hf => hnx ((eF x).mp hf), fun hf => hny ((eF y).mp hf)⟩
  · rcases hirr d hd with ⟨x, hx, hr⟩ | h'
    · exact Or.inl ⟨x, hx, (rootTrue_congr f1 x).mpr hr⟩
    · exact Or.inr h'

theorem entries_of_watches {t u : Solver} (h : u.watches = t.watches) (l : Lit) : u.entries l = t.entries l := by
  unfold entries watchesOf; rw [h]

/-- Marking a live clause as garbage when it is redundant, satisfied at the root or subsumed by a
  binary clause. -/
theorem NW.garbage {Φ : (Nat → Bool) → Prop} {S t : Solver} (h : NW Φ S t) {c : Ref} (hc : t.LiveRef c)
    (hcov : t.arena.redundant c = true ∨ (∃ x ∈ t.clauseL c, t.RootTrue x) ∨
      ∃ a b, t.BinWatched a b ∧ ∀ x ∈ [a, b], x ∈ t.clauseL c) :
    NW Φ S (t.markClauseAsGarbage c) ∧ (t.markClauseAsGarbage c).refsL = t.refsL ∧
    (t.markClauseAsGarbage c).outOfResources = t.outOfResources := by
  have G := garbage_facts h.layout hc.1
  refine ⟨?_, G.refs, markClauseAsGarbage_oor t c⟩
  have hz := markClauseAsGarbage_sz t c
  generalize t.markClauseAsGarbage c = u at G hz ⊢
  have hE := entries_of_watches G.watches
  have hB : ∀ a b, u.BinWatched a b ↔ t.BinWatched a b := fun a b => by unfold BinWatched; rw [hE]
  have hInDB : ∀ d, u.InDB d → t.InDB d := by
    intro d hd
    rcases (inDB_iff _ _).mp hd with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact (inDB_iff _ _).mpr (Or.inl ⟨r, ((G.live r).mp hr).1, (G.arena r ((G.live r).mp hr).1.1).2.1⟩)
    · exact (inDB_iff _ _).mpr (Or.inr ⟨a, b, (hB a b).mp hab, rfl⟩)
  have hgc : u.arena.garbage c = true := by
    cases hg : u.arena.garbage c
    · exact absurd rfl ((G.live c).mp ⟨by rw [G.refs]; exact hc.1, hg⟩).2
    · rfl
  refine h.of_lf (h.x.of_new (lfTuple_li G.lf) (fun r hr => ⟨((G.live r).mp hr).1, G.red r ((G.live r).mp hr).1.1⟩)
      (fun x hx => by rw [G.refs]; exact hx) (fun c hc => Or.inl (hInDB c hc)) G.rsn)
    G.lf hz G.act G.fx G.layout (fun l => ?_) (fun l b r hm => ?_) (fun a b hab => ?_)
    (by rw [G.watches]; exact h.watchesSize) (fun a b => by rw [hE, hE]; exact h.binCnt a b)
    (fun a b hab => h.binRoot a b ((hB a b).mp hab)) (fun r hr => ?_) (fun r hr => ?_)
    (fun d hd => ⟨h.db d (hInDB d hd), fun x hx => ⟨d, hInDB d hd, hx⟩⟩)
    (h.ll.congr (lf_fields G.lf).2.2.2.2.2.2.2.1 G.refs) (fun d hd => ?_) (fun l hl => by rw [hE]; exact h.high l hl)
  · have := h.words l; unfold watchesOf at *; rw [G.watches]; exact this
  · rw [hE] at hm
    obtain ⟨k1, k2⟩ := h.large l b r hm
    refine ⟨by rw [G.refs]; exact k1, ?_⟩
    by_cases e : r = c
    · rw [e]; exact hgc
    · rw [garbage_of_word0 (G.word0 r k1 e)]; exact k2
  · obtain ⟨k1, k2, k3, k4⟩ := h.bin a b ((hB a b).mp hab)
    exact ⟨(hB b a).mpr k1, k2, k3, k4⟩
  · have hr' := ((G.live r).mp hr).1
    obtain ⟨l1, l2, l3⟩ := h.live r hr'
    rw [G.clauseL r hr'.1]
    exact ⟨by rw [(G.arena r hr'.1).1]; exact l1, l2, l3⟩
  · have hr' := ((G.live r).mp hr).1
    rw [G.clauseL r hr'.1]; exact h.nonFalse r hr'
  · rcases hd with ⟨r, hr, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
    · by_cases e : r = c
      · subst e
        rcases hcov with hrd | hsat | ⟨a, b, hab, hsub⟩
        · rw [hrd] at hred; exact absurd hred (by simp)
        · exact Or.inl hsat
        · exact Or.inr ⟨[a, b], Or.inr ⟨a, b, (hB a b).mpr hab, rfl⟩, hsub⟩
      · refine Or.inr ⟨t.clauseL r, Or.inl ⟨r, (G.live r).mpr ⟨hr, e⟩, by rw [G.red r hr.1]; exact hred,
          (G.clauseL r hr.1).symm⟩, fun x hx => hx⟩
    · exact Or.inr ⟨[a, b], Or.inr ⟨a, b, (hB a b).mpr hab, rfl⟩, fun x hx => hx⟩

theorem count_ite_bin (P : Prop) [Decidable P] (y z : Lit) :
    (if P then [WEntry.bin z] else []).count (.bin y) = if P ∧ z = y then 1 else 0 := by
  by_cases hP : P <;> by_cases e : z = y <;> simp [hP, e]

theorem newBinaryClause_oor (s : Solver) (a b : Lit) : (s.newBinaryClause a b).outOfResources = s.outOfResources := by
  unfold newBinaryClause newBinaryClauseAux
  simp only [ite_true]
  show ((s.watchBinary a b).markAddedLiteral a |>.markAddedLiteral b |>.incClause false false true).outOfResources = _
  unfold incClause markAddedLiteral
  dsimp only
  rfl

/-- Adding a binary clause implied by the formula whose literals are not false and occur in the
  database. -/
theorem NW.addBin {Φ : (Nat → Bool) → Prop} {S t : Solver} (h : NW Φ S t) {a b : Lit}
    (ha : t.ValidLit a) (hb : t.ValidLit b) (hab : a ≠ b) (himp : Implied Φ [a, b])
    (hna : ¬ t.IsFalse a) (hnb : ¬ t.IsFalse b)
    (hda : ∃ c, t.InDB c ∧ a ∈ c) (hdb : ∃ c, t.InDB c ∧ b ∈ c) (hnt : b ≠ NOT a) :
    NW Φ S (t.newBinaryClause a b) ∧ (t.newBinaryClause a b).BinWatched a b ∧
    (t.newBinaryClause a b).arena = t.arena ∧ (t.newBinaryClause a b).asg = t.asg ∧
    (t.newBinaryClause a b).outOfResources = t.outOfResources := by
  have hq := newBinary_quiet t false a b
  obtain ⟨F1, F2, F3, F4⟩ := newBinaryClause_frame t a b
  have hlf := newBinaryClause_lf t a b
  have hasg := (lf_fields hlf).1
  have hw31 : ∀ x, t.ValidLit x → x.toNat < t.watches.size ∧ x.toNat < 2 ^ 31 := fun x hx => by
    have := validLit_lt hx; have := h.watchesSize; have := h.varsBound
    constructor <;> omega
  obtain ⟨W1, W2, W3⟩ := watchBinary_entries t a b (hw31 a ha).1 (hw31 b hb).1 (hw31 a ha).2 (hw31 b hb).2 h.words
  have hE : ∀ l, (t.newBinaryClause a b).entries l =
      t.entries l ++ (if l = a then [WEntry.bin b] else []) ++ (if l = b then [WEntry.bin a] else []) := by
    intro l; rw [entries_of_watches F2]; exact W2 l
  refine ⟨?_, ?_, F1, hasg, newBinaryClause_oor t a b⟩
  rotate_left
  · show WEntry.bin b ∈ _; rw [hE]; simp
  have hz : SzMono (t.newBinaryClause a b) t := newBinaryClauseAux_szA t false true a b
  generalize t.newBinaryClause a b = u at hq F1 F2 F3 F4 hlf hasg hE hz ⊢
  have hB : ∀ x y, u.BinWatched x y ↔ t.BinWatched x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    intro x y; unfold BinWatched; rw [hE]
    simp only [List.mem_append]
    constructor
    · rintro ((h1 | h1) | h1)
      · exact Or.inl h1
      · split at h1
        · simp at h1; exact Or.inr (Or.inl ⟨‹_›, h1⟩)
        · simp at h1
      · split at h1
        · simp at h1; exact Or.inr (Or.inr ⟨‹_›, h1⟩)
        · simp at h1
    · rintro (h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr (by simp))
      · exact Or.inr (by simp)
  have hLive : ∀ r, u.LiveRef r ↔ t.LiveRef r := fun r => by unfold LiveRef refsL; rw [F1]
  have hCl : ∀ r, u.clauseL r = t.clauseL r := fun r => by unfold clauseL; rw [F1]
  have hInDB : ∀ c, u.InDB c → t.InDB c ∨ c = [a, b] ∨ c = [b, a] := by
    intro c hc
    rcases (inDB_iff _ _).mp hc with ⟨r, hr, rfl⟩ | ⟨x, y, hxy, rfl⟩
    · exact Or.inl ((inDB_iff _ _).mpr (Or.inl ⟨r, (hLive r).mp hr, hCl r⟩))
    · rcases (hB x y).mp hxy with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ((inDB_iff _ _).mpr (Or.inr ⟨x, y, h1, rfl⟩))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have himp' : Implied Φ [b, a] := himp.perm (fun x hx => by simp at hx ⊢; rcases hx with rfl | rfl <;> simp)
  have hxu : XInv u := h.x.of_new (anaSide_li (lf_fields hlf).2.1) (LiveSub.of_arena F1)
    (fun x hx => by unfold refsL at *; rw [F1]; exact hx) (fun c hc => by
      rcases hInDB c hc with h1 | rfl | rfl
      · exact Or.inl h1
      · exact Or.inr (NoTaut.pair hnt)
      · exact Or.inr (NoTaut.pair (fun e => hnt (by rw [e, NOT_NOT])))) (rsn_of_arena F1)
  refine h.of_lf hxu hlf hz F3 F4 (by rw [F1]; exact h.layout) (fun l => ?_)
    (fun l x r hm => ?_) (fun x y hxy => ?_) (by rw [F2, W3]; exact h.watchesSize) (fun x y => ?_)
    (fun x y hxy hfy => ?_) (fun r hr => ?_) (fun r hr => ?_) (fun c hc => ?_)
    (h.ll.congr (lf_fields hlf).2.2.2.2.2.2.2.1 (by unfold refsL; rw [F1])) (fun d hd => Or.inr ⟨d, ?_, fun x hx => hx⟩)
    (fun l hl => by
      have e1 : l ≠ a := by intro e; subst e; have := validLit_lt ha; omega
      have e2 : l ≠ b := by intro e; subst e; have := validLit_lt hb; omega
      rw [hE, h.high l hl]; simp [e1, e2])
  · have := W1 l; unfold watchesOf at *; rw [F2]; exact this
  · rw [hE] at hm
    simp only [List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · obtain ⟨k1, k2⟩ := h.large l x r hm
      exact ⟨by unfold refsL; rw [F1]; exact k1, by rw [F1]; exact k2⟩
    · split at hm <;> simp at hm
    · split at hm <;> simp at hm
  · rcases (hB x y).mp hxy with h1 | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · obtain ⟨k1, k2, k3, k4⟩ := h.bin x y h1
      exact ⟨(hB y x).mpr (Or.inl k1), k2, k3, k4⟩
    · rw [e1, e2]; exact ⟨(hB b a).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)), ha, hb, hab⟩
    · rw [e1, e2]; exact ⟨(hB a b).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), hb, ha, Ne.symm hab⟩
  · rw [hE, hE]
    simp only [List.count_append, count_ite_bin]
    have := h.binCnt x y
    have k1 : (if x = a ∧ b = y then 1 else 0) = (if y = b ∧ a = x then 1 else 0) := by
      by_cases h1 : x = a ∧ b = y
      · rw [ite_eq_left h1, ite_eq_left ⟨h1.2.symm, h1.1.symm⟩]
      · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 ⟨h2.2.symm, h2.1.symm⟩)]
    have k2 : (if x = b ∧ a = y then 1 else 0) = (if y = a ∧ b = x then 1 else 0) := by
      by_cases h1 : x = b ∧ a = y
      · rw [ite_eq_left h1, ite_eq_left ⟨h1.2.symm, h1.1.symm⟩]
      · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 ⟨h2.2.symm, h2.1.symm⟩)]
    omega
  · rcases (hB x y).mp hxy with h1 | ⟨_, e2⟩ | ⟨_, e2⟩
    · exact h.binRoot x y h1 hfy
    · rw [e2] at hfy; exact absurd hfy hnb
    · rw [e2] at hfy; exact absurd hfy hna
  · rw [hCl]; rw [show u.arena.size r = t.arena.size r by rw [F1]]; exact h.live r ((hLive r).mp hr)
  · rw [hCl]; exact h.nonFalse r ((hLive r).mp hr)
  · rcases hInDB c hc with h1 | rfl | rfl
    · exact ⟨h.db c h1, fun x hx => ⟨c, h1, hx⟩⟩
    · refine ⟨himp, fun x hx => ?_⟩
      simp at hx; rcases hx with rfl | rfl
      · exact hda
      · exact hdb
    · refine ⟨himp', fun x hx => ?_⟩
      simp at hx; rcases hx with rfl | rfl
      · exact hdb
      · exact hda
  · rcases hd with ⟨r, hr, hred, rfl⟩ | ⟨x, y, hxy, rfl⟩
    · exact Or.inl ⟨r, (hLive r).mpr hr, by rw [F1]; exact hred, (hCl r).symm⟩
    · exact Or.inr ⟨x, y, (hB x y).mpr (Or.inl hxy), rfl⟩

/-- A root-false literal of a round state is false in every model of the formula. -/
theorem NW.false_val {Φ : (Nat → Bool) → Prop} {S t : Solver} (h : NW Φ S t) {x : Lit} (hx : t.IsFalse x)
    {β : Nat → Bool} (hβ : Φ β) : litVal β x = false := by
  have hT : t.IsTrue (NOT x) := (h.core.valCons (NOT x)).1.mpr (by rw [NOT_NOT]; exact hx)
  have hl : t.lvl (NOT x) = 0 := by
    have := h.levelOK.trueLe _ hT; rw [h.level] at this; simpa using this
  obtain ⟨y, hy, hv⟩ := h.roots _ hT hl β hβ
  simp at hy; subst hy
  rw [litVal_NOT] at hv; simpa using hv

/-- A clause keeping the literals of a database clause that are not false is implied. -/
theorem NW.implied_nonFalse {Φ : (Nat → Bool) → Prop} {S t : Solver} (h : NW Φ S t) {c : List Lit}
    (hc : t.InDB c) {L : List Lit} (hL : ∀ x ∈ c, ¬ t.IsFalse x → x ∈ L) : Implied Φ L := by
  intro β hβ
  obtain ⟨x, hx, hv⟩ := h.db c hc β hβ
  by_cases hf : t.IsFalse x
  · rw [h.false_val hf hβ] at hv; exact absurd hv (by simp)
  · exact ⟨x, hL x hx hf, hv⟩

theorem simplify_eq (s : Solver) (c : Ref) : s.simplifyVivificationCandidate c =
    if (s.arena.lits c).any (fun l => vPos (s.value l)) then (true, s.markClauseAsGarbage c)
    else if ((s.arena.lits c).filter (fun l => s.value l == 0)).size == (s.arena.lits c).size then (false, s)
    else if ((s.arena.lits c).filter (fun l => s.value l == 0)).size == 2 then
      (true, (s.newBinaryClause ((s.arena.lits c).filter (fun l => s.value l == 0))[0]!
        ((s.arena.lits c).filter (fun l => s.value l == 0))[1]!).markClauseAsGarbage c)
    else (false, scArena s c ((s.arena.lits c).filter (fun l => s.value l == 0)) (s.arena.lits c).size) := by
  unfold simplifyVivificationCandidate scArena scProm lgS6 vlS6 vlS8
  rfl

theorem NW.lit_valid {Φ : (Nat → Bool) → Prop} {S t : Solver} (h : NW Φ S t) {x : Lit} (hx : t.ValidLit x) :
    x ≠ INVALID_LIT := by
  intro e
  have := h.varsBound
  unfold ValidLit at hx; rw [IDX_toNat, e] at hx; unfold INVALID_LIT at hx
  have h2 : (UInt32.ofNat 0xFFFFFFFF).toNat = 4294967295 := rfl
  rw [h2] at hx; omega

/-- Shrinking a live clause in place to its literals that are not false. -/
theorem NW.shrink {Φ : (Nat → Bool) → Prop} {S t : Solver} (h : NW Φ S t) {c : Ref} (hc : t.LiveRef c)
    {kept : Array Lit} (hk : ∀ x, x ∈ kept.toList ↔ x ∈ t.clauseL c ∧ ¬ t.IsFalse x) (hknd : kept.toList.Nodup)
    (h3 : 3 ≤ kept.size) (hlt : kept.size < (t.arena.size c).toNat) :
    NW Φ S (scArena t c kept (t.arena.size c).toNat) ∧ (scArena t c kept (t.arena.size c).toNat).refsL = t.refsL ∧
    (scArena t c kept (t.arena.size c).toNat).outOfResources = t.outOfResources := by
  have hlv := h.live c hc
  have hvalid : ∀ k, k < (t.arena.size c).toNat → t.arena.lit c k ≠ INVALID_LIT := fun k hk' =>
    h.lit_valid (hlv.2.2 _ (by rw [clauseL_eq_litsL]; exact lit_mem_litsL _ _ _ hk'))
  obtain ⟨e, L1, L2, L3, L4, L5, L6, -, -, L9⟩ := scArena_spec h.layout hc.1 hvalid hlt rfl
  generalize scArena t c kept (t.arena.size c).toNat = P at e L1 L2 L3 L4 L5 L6 L9 ⊢
  refine ⟨?_, L2, by rw [e]⟩
  rw [e]
  generalize P.arena = A at L1 L2 L3 L4 L5 L6 L9 ⊢
  have hgar : ∀ r ∈ t.refsL, A.garbage r = t.arena.garbage r := by
    intro r hr
    by_cases e : r = c
    · rw [e]; exact L4
    · exact garbage_of_word0 (L3 r hr e).1
  have hred : ∀ r ∈ t.refsL, A.redundant r = t.arena.redundant r := by
    intro r hr
    by_cases e : r = c
    · rw [e]; exact L5
    · unfold Arena.redundant Arena.flag; rw [(L3 r hr e).1]
  have hLive : ∀ r, ({ t with arena := A } : Solver).LiveRef r ↔ t.LiveRef r := by
    intro r; unfold LiveRef refsL; rw [show A.chain 0 A.sizeWards = _ from L2]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← hgar r h1]; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [hgar r h1]; exact h2⟩
  have hCl : ∀ r ∈ t.refsL, r ≠ c → ({ t with arena := A } : Solver).clauseL r = t.clauseL r :=
    fun r hr e => (L3 r hr e).2.2.1
  have hClc : ({ t with arena := A } : Solver).clauseL c = kept.toList := L6
  have hsz : (A.size c).toNat = kept.size := by
    have := congrArg List.length L6; rw [length_litsL] at this; simpa using this
  have hcDB : t.InDB (t.clauseL c) := (inDB_iff _ _).mpr (Or.inl ⟨c, hc, rfl⟩)
  have hxu : XInv ({ t with arena := A } : Solver) := by
    refine h.x.of_new rfl (fun r hr => ⟨(hLive r).mp hr, hred r ((hLive r).mp hr).1⟩)
      (fun x hx => by show x ∈ A.chain 0 A.sizeWards; rw [L2]; exact hx) (fun d hd => ?_) (fun r hr => ?_)
    rotate_left
    · have hr' := ((hLive r).mp hr).1
      by_cases e : r = c
      · rw [e]; exact L9
      · show A.reason r = t.arena.reason r
        unfold Arena.reason Arena.flag; rw [(L3 r hr' e).1]
    rcases (inDB_iff _ _).mp hd with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · have hr' := (hLive r).mp hr
      by_cases e : r = c
      · subst e
        right
        have hcl : ({ t with arena := A } : Solver).arena.litsL r = kept.toList := by
          rw [← clauseL_eq_litsL]; exact hClc
        rw [hcl]
        exact (h.x.taut r hc).sub (fun x hx => ((hk x).mp hx).1)
      · left
        exact (inDB_iff _ _).mpr (Or.inl ⟨r, hr', by rw [← clauseL_eq_litsL, ← clauseL_eq_litsL]; exact hCl r hr'.1 e⟩)
    · exact Or.inl ((inDB_iff _ _).mpr (Or.inr ⟨a, b, hab, rfl⟩))
  refine h.of_lf (u := { t with arena := A }) hxu rfl (SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl L1 (fun l => h.words l) (fun l b r hm => ?_)
    (fun a b hab => h.bin a b hab) h.watchesSize (fun a b => h.binCnt a b) (fun a b hab => h.binRoot a b hab)
    (fun r hr => ?_) (fun r hr => ?_) (fun d hd => ?_) (LLOK.congr (t := { t with arena := A }) (s := t) rfl L2 h.ll) (fun d hd => ?_)
    (fun l hl => h.high l hl)
  · obtain ⟨k1, k2⟩ := h.large l b r hm
    exact ⟨by show r ∈ A.chain 0 A.sizeWards; rw [L2]; exact k1, by show A.garbage r = true; rw [hgar r k1]; exact k2⟩
  · have hr' := (hLive r).mp hr
    by_cases e : r = c
    · subst e
      rw [hClc]
      exact ⟨by show 3 ≤ (A.size r).toNat; rw [hsz]; exact h3, hknd, fun x hx => hlv.2.2 x ((hk x).mp hx).1⟩
    · rw [hCl r hr'.1 e]
      exact ⟨by show 3 ≤ (A.size r).toNat; rw [(L3 r hr'.1 e).2.1]; exact (h.live r hr').1, (h.live r hr').2⟩
  · have hr' := (hLive r).mp hr
    by_cases e : r = c
    · subst e
      rw [hClc]
      have hl3 : 3 ≤ kept.toList.length := by rw [Array.length_toList]; exact h3
      obtain ⟨x, y, rest, hxy⟩ : ∃ x y rest, kept.toList = x :: y :: rest := by
        rcases hv : kept.toList with _ | ⟨x, _ | ⟨y, rest⟩⟩
        · rw [hv] at hl3; simp at hl3
        · rw [hv] at hl3; simp at hl3
        · exact ⟨x, y, rest, rfl⟩
      have hmx : x ∈ kept.toList := by rw [hxy]; simp
      have hmy : y ∈ kept.toList := by rw [hxy]; simp
      have hne : x ≠ y := by
        intro e; subst e; have := hknd; rw [hxy] at this; simp at this
      exact Or.inr ⟨x, hmx, y, hmy, hne, ((hk x).mp hmx).2, ((hk y).mp hmy).2⟩
    · rw [hCl r hr'.1 e]; exact h.nonFalse r hr'
  · unfold InDB at hd
    rcases hd with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · have hr' := (hLive r).mp hr
      by_cases e : r = c
      · subst e
        rw [hClc]
        exact ⟨h.implied_nonFalse hcDB (fun x hx hnf => (hk x).mpr ⟨hx, hnf⟩),
          fun x hx => ⟨_, hcDB, ((hk x).mp hx).1⟩⟩
      · rw [hCl r hr'.1 e]
        have hd' : t.InDB (t.clauseL r) := (inDB_iff _ _).mpr (Or.inl ⟨r, hr', rfl⟩)
        exact ⟨h.db _ hd', fun x hx => ⟨_, hd', hx⟩⟩
    · have hd' : t.InDB [a, b] := (inDB_iff _ _).mpr (Or.inr ⟨a, b, hab, rfl⟩)
      exact ⟨h.db _ hd', fun x hx => ⟨_, hd', hx⟩⟩
  · rcases hd with ⟨r, hr, hrr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · by_cases e : r = c
      · subst e
        exact Or.inr ⟨kept.toList, Or.inl ⟨r, (hLive r).mpr hr, by rw [hred r hr.1]; exact hrr, hClc.symm⟩,
          fun x hx => ((hk x).mp hx).1⟩
      · exact Or.inr ⟨t.clauseL r, Or.inl ⟨r, (hLive r).mpr hr, by rw [hred r hr.1]; exact hrr,
          (hCl r hr.1 e).symm⟩, fun x hx => hx⟩
    · exact Or.inr ⟨[a, b], Or.inr ⟨a, b, hab, rfl⟩, fun x hx => hx⟩

theorem scProm_oor (s : Solver) (c : Ref) (n : Nat) : (scProm s c n).outOfResources = s.outOfResources := by
  unfold scProm promoteClause
  split
  · split <;> rfl
  · rfl

theorem scArena_oor (s : Solver) (c : Ref) (kept : Array Lit) (n : Nat) :
    (scArena s c kept n).outOfResources = s.outOfResources := by
  unfold scArena
  rw [show ∀ x : Solver, (lgS6 x c n).outOfResources = x.outOfResources from fun x => by unfold lgS6; split <;> rfl,
    scProm_oor]
  simp only [vlS8, vlS6]

theorem simplify_oor (s : Solver) (c : Ref) (h : s.outOfResources = true) :
    (s.simplifyVivificationCandidate c).2.outOfResources = true := by
  rw [simplify_eq]
  split
  · rw [markClauseAsGarbage_oor]; exact h
  split
  · exact h
  split
  · rw [markClauseAsGarbage_oor, newBinaryClause_oor]; exact h
  · rw [scArena_oor]; exact h

/-- The literals of a clause that are unassigned, when none is true. -/
theorem kept_mem {t : Solver} (hcore : t.Core) (c : Ref) (hnt : ∀ x ∈ t.clauseL c, ¬ t.IsTrue x) (x : Lit) :
    x ∈ ((t.arena.lits c).filter (fun l => t.value l == 0)).toList ↔ x ∈ t.clauseL c ∧ ¬ t.IsFalse x := by
  rw [Array.toList_filter, lits_toList, ← clauseL_eq_litsL, List.mem_filter]
  constructor
  · rintro ⟨hx, hv⟩
    refine ⟨hx, fun hf => ?_⟩
    have := (vNeg_value hcore x).mpr hf
    rw [beq_iff_eq.mp hv] at this; exact absurd this (by decide)
  · rintro ⟨hx, hf⟩
    refine ⟨hx, beq_iff_eq.mpr (vZero' _ ?_ ?_)⟩
    · cases e : vPos (t.value x)
      · rfl
      · exact absurd ((vPos_value hcore x).mp e) (hnt x hx)
    · cases e : vNeg (t.value x)
      · rfl
      · exact absurd ((vNeg_value hcore x).mp e) hf

theorem toList_two (K : Array Lit) (h : K.size = 2) : K.toList = [K[0]!, K[1]!] := by
  obtain ⟨L⟩ := K
  simp only [List.size_toArray] at h
  match L, h with
  | [a, b], _ => rfl

/-- `simplify_vivification_candidate` on a live clause of a round without large watches. C asserts
  that a shrunken candidate keeps at least three literals: a clause that is not satisfied has two
  non-false literals (`NW.nonFalse`). -/
theorem simplify_spec {Φ : (Nat → Bool) → Prop} {S t : Solver} (h : NW Φ S t) {c : Ref} (hc : t.LiveRef c)
    (hoor : t.outOfResources = false) :
    NW Φ S (t.simplifyVivificationCandidate c).2 ∧
      (t.simplifyVivificationCandidate c).2.refsL = t.refsL ∧ (t.simplifyVivificationCandidate c).2.outOfResources = false ∧
      (∀ d ∈ t.refsL, d ≠ c → (t.simplifyVivificationCandidate c).2.arena.word0 d = t.arena.word0 d) ∧
      ((t.simplifyVivificationCandidate c).1 = false → (t.simplifyVivificationCandidate c).2.arena.garbage c = false ∧
        (t.simplifyVivificationCandidate c).2.arena.vivify c = t.arena.vivify c) := by
  have hlv := h.live c hc
  have hlits : (t.arena.lits c).toList = t.clauseL c := by rw [lits_toList, ← clauseL_eq_litsL]
  have hsize : (t.arena.lits c).size = (t.arena.size c).toNat := by
    rw [← Array.length_toList, hlits, clauseL_eq_litsL, length_litsL]
  have hcDB : t.InDB (t.clauseL c) := (inDB_iff _ _).mpr (Or.inl ⟨c, hc, rfl⟩)
  rw [simplify_eq]
  generalize hK : (t.arena.lits c).filter (fun l => t.value l == 0) = K
  have hKl : K.toList = (t.clauseL c).filter (fun l => t.value l == 0) := by
    rw [← hK, Array.toList_filter, hlits]
  have hKnd : K.toList.Nodup := by rw [hKl]; exact hlv.2.1.filter _
  have hKle : K.size ≤ (t.arena.lits c).size := by
    rw [← Array.length_toList, ← Array.length_toList, hKl, hlits]; exact List.length_filter_le _ _
  split
  · rename_i h1
    rw [← Array.any_toList, hlits, List.any_eq_true] at h1
    obtain ⟨x, hx, hp⟩ := h1
    have ht := (vPos_value h.core x).mp hp
    have hl0 : t.lvl x = 0 := by have := h.levelOK.trueLe x ht; rw [h.level] at this; simpa using this
    obtain ⟨N, -, P⟩ := h.garbage hc (Or.inr (Or.inl ⟨x, hx, ht, hl0⟩))
    exact ⟨N, (garbage_facts h.layout hc.1).refs, by rw [P]; exact hoor,
      fun d hd hne => (garbage_facts h.layout hc.1).word0 d hd hne, fun e => by simp at e⟩
  rename_i h1
  have hnt : ∀ x ∈ t.clauseL c, ¬ t.IsTrue x := by
    intro x hx ht
    apply h1
    rw [← Array.any_toList, hlits, List.any_eq_true]
    exact ⟨x, hx, (vPos_value h.core x).mpr ht⟩
  have hk : ∀ x, x ∈ K.toList ↔ x ∈ t.clauseL c ∧ ¬ t.IsFalse x := fun x => by
    rw [← hK]; exact kept_mem h.core c hnt x
  have hK2 : 2 ≤ K.size := by
    rcases h.nonFalse c hc with ⟨x, hx, hxt⟩ | ⟨x, hx, y, hy, hxy, hfx, hfy⟩
    · exact absurd hxt (hnt x hx)
    · rw [← Array.length_toList]
      exact two_le_length_of_ne ((hk x).mpr ⟨hx, hfx⟩) ((hk y).mpr ⟨hy, hfy⟩) hxy
  split
  · exact ⟨h, rfl, hoor, fun _ _ _ => rfl, fun _ => ⟨hc.2, rfl⟩⟩
  rename_i h2
  split
  · rename_i h3
    have h2' := toList_two K (beq_iff_eq.mp h3)
    generalize K[0]! = a at h2'
    generalize K[1]! = b at h2'
    have ha := (hk a).mp (by rw [h2']; simp)
    have hb := (hk b).mp (by rw [h2']; simp)
    have hab : a ≠ b := by
      have := hKnd; rw [h2'] at this; simp at this; exact this
    have himp : Implied Φ [a, b] := h.implied_nonFalse hcDB (fun x hx hnf => by rw [← h2']; exact (hk x).mpr ⟨hx, hnf⟩)
    obtain ⟨N1, BW, Ar, _, Np⟩ := h.addBin (hlv.2.2 a ha.1) (hlv.2.2 b hb.1) hab himp ha.2 hb.2
      ⟨_, hcDB, ha.1⟩ ⟨_, hcDB, hb.1⟩ (fun e => h.x.taut c hc a ha.1 (by rw [← e]; exact hb.1))
    generalize t.newBinaryClause a b = t1 at N1 BW Ar Np
    have hc1 : t1.LiveRef c := by unfold LiveRef refsL; rw [Ar]; exact hc
    have hcl1 : t1.clauseL c = t.clauseL c := by unfold clauseL; rw [Ar]
    obtain ⟨N2, R2, P2⟩ := N1.garbage hc1 (Or.inr (Or.inr ⟨a, b, BW, fun x hx => by
      rw [hcl1]; simp at hx; rcases hx with rfl | rfl
      · exact ha.1
      · exact hb.1⟩))
    have G2 := garbage_facts N1.layout hc1.1
    exact ⟨N2, by rw [R2]; unfold refsL; rw [Ar], by rw [P2, Np]; exact hoor,
      fun d hd hne => by rw [G2.word0 d (by unfold refsL; rw [Ar]; exact hd) hne, Ar], fun e => by simp at e⟩
  rename_i h3
  have hne : K.size ≠ (t.arena.lits c).size := fun e => h2 (beq_iff_eq.mpr e)
  have hne2 : K.size ≠ 2 := fun e => h3 (beq_iff_eq.mpr e)
  rw [hsize] at hKle hne ⊢
  obtain ⟨N, R, P⟩ := h.shrink hc hk hKnd (by omega) (by omega)
  have hvalid : ∀ k, k < (t.arena.size c).toNat → t.arena.lit c k ≠ INVALID_LIT := fun k hk' =>
    h.lit_valid (hlv.2.2 _ (by rw [clauseL_eq_litsL]; exact lit_mem_litsL _ _ _ hk'))
  obtain ⟨_, _, _, L3, L4, _, _, _, L8, _⟩ := scArena_spec h.layout hc.1 hvalid (kept := K) (by omega) rfl
  exact ⟨N, R, by rw [P]; exact hoor, fun d hd hne => (L3 d hd hne).1, fun _ => ⟨by rw [L4]; exact hc.2, L8⟩⟩

theorem NW.setVivify {Φ : (Nat → Bool) → Prop} {S t : Solver} (h : NW Φ S t) {r : Ref} (hr : r ∈ t.refsL) (b : Bool) :
    NW Φ S { t with arena := t.arena.setVivify r b } ∧
    ({ t with arena := t.arena.setVivify r b } : Solver).refsL = t.refsL := by
  have hA := APerm.of_same (Arena.setVivify_same h.layout hr b) h.layout
    (fun x _ => Arena.setFlag_reason _ _ (by simp only [ClauseHeader.vivifyBit, ClauseHeader.reasonBit]; decide) _ x)
  exact ⟨h.arenaPerm hA, hA.chain⟩

theorem setVivify_af (t : Solver) (r : Ref) (b : Bool) (hl : t.arena.Layout) (hr : r ∈ t.arena.chain 0 t.arena.sizeWards) :
    AF { t with arena := t.arena.setVivify r b } t :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, setVivify_same hl hr b, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => h, rfl, rfl⟩,
    fun x _ => Arena.setFlag_reason _ _ (by simp only [ClauseHeader.vivifyBit, ClauseHeader.reasonBit]; decide) _ x⟩

theorem schedLayoutFrom_sorted {a : Arena} : ∀ (L : List Ref) (r : Ref), LayoutFrom a r L →
    (∀ x ∈ L, r.toNat ≤ x.toNat) ∧ L.Pairwise (fun x y => x.toNat < y.toNat) := by
  intro L
  induction L with
  | nil => intro r _; exact ⟨by simp, List.Pairwise.nil⟩
  | cons r' rs ih =>
    intro r h
    obtain ⟨e, -, -, hn, h'⟩ := h
    obtain ⟨i1, i2⟩ := ih _ h'
    have hw := wardsOfClause_pos (a.ext r)
    refine ⟨fun x hx => ?_, List.Pairwise.cons (fun y hy => ?_) i2⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · rw [e]; exact Nat.le_refl _
      · have := i1 x hx; omega
    · have := i1 y hy; rw [e]; omega

/-- The clauses of a laid out arena are distinct. -/
theorem schedLayout_nodup {a : Arena} (h : a.Layout) : (a.chain 0 a.sizeWards).Nodup :=
  (schedLayoutFrom_sorted _ _ h.chain).2.imp (fun h e => by rw [e] at h; omega)

/-- The passes of the scheduling loop: the first one prioritizes nothing, the second one the
  candidates with the vivification flag. -/
theorem range2_cases {pref suff : List Nat} {cur : Nat} (h : [:2].toList = pref ++ cur :: suff) :
    (pref = [] ∧ cur = 0) ∨ (pref = [0] ∧ cur = 1) := by
  have e : [:2].toList = [0, 1] := by decide
  rw [e] at h
  rcases pref with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at h; exact Or.inl ⟨rfl, h.1.symm⟩
  · simp at h; exact Or.inr ⟨by rw [h.1], h.2.1.symm⟩
  · simp at h

/-- The scheduled candidates are distinct live clauses. -/
def SchedN (s : Solver) (L : List Ref) : Prop := L.Nodup ∧ ∀ c ∈ L, s.LiveRef c

/-- The scheduling invariant: a round state without large watches on the same clauses whose
  scheduled candidates are distinct live clauses. -/
def SchedI (Φ : (Nat → Bool) → Prop) (S : Solver) (R0 : List Ref) (s : Solver) (sched : Array Ref) : Prop :=
  NW Φ S s ∧ s.refsL = R0 ∧ s.outOfResources = false ∧ (∀ c ∈ sched.toList, c ∈ R0) ∧ SchedN s sched.toList

/-- The invariant of the passes `P` done: nothing is scheduled before the first pass, and after the
  first pass the scheduled candidates do not have the vivification flag. -/
def SchedO (Φ : (Nat → Bool) → Prop) (S : Solver) (R0 : List Ref) (s : Solver) (sched : Array Ref)
    (P : List Nat) : Prop :=
  SchedI Φ S R0 s sched ∧ (P = [] → sched.toList = []) ∧
  (P = [0] → ∀ c ∈ sched.toList, s.arena.vivify c = false)

/-- The invariant of pass `p` of the scheduling loop over the distinct clauses `pre ++ suf`, with
  `pre` done: a scheduled candidate still to be visited is from the first pass, without the flag,
  and in the first pass the scheduled candidates do not have the flag. -/
def SchedJ (Φ : (Nat → Bool) → Prop) (S : Solver) (R0 : List Ref) (p : Nat) (s : Solver) (sched : Array Ref)
    (pre suf : List Ref) : Prop :=
  SchedI Φ S R0 s sched ∧ (∀ c ∈ pre ++ suf, c ∈ R0) ∧ (pre ++ suf).Nodup ∧
  (∀ c ∈ sched.toList, c ∈ suf → p = 1 ∧ s.arena.vivify c = false) ∧
  (p = 0 → ∀ c ∈ sched.toList, s.arena.vivify c = false)

theorem SchedO.init {Φ : (Nat → Bool) → Prop} {S u : Solver} (h : NW Φ S u) (hoor : u.outOfResources = false) :
    SchedO Φ S u.refsL u #[] [] :=
  ⟨⟨h, rfl, hoor, by simp, by simp [SchedN]⟩, fun _ => rfl, fun _ => by simp⟩

theorem SchedO.toJ {Φ : (Nat → Bool) → Prop} {S : Solver} {R0 : List Ref} {s : Solver} {sched : Array Ref}
    {pref suff : List Nat} {cur : Nat} (h : SchedO Φ S R0 s sched pref) (hr : [:2].toList = pref ++ cur :: suff) :
    SchedJ Φ S R0 cur s sched [] (s.arena.clauseRefsFrom 0).toList := by
  obtain ⟨⟨N, R, P, hs, hN⟩, h0, h1⟩ := h
  refine ⟨⟨N, R, P, hs, hN⟩, fun c hc => ?_, ?_, fun c hc _ => ?_, fun e c hc => ?_⟩
  · rw [List.nil_append] at hc; rw [← R]; exact mem_clauseRefsFrom hc
  · rw [List.nil_append, clauseRefsFrom_eq0 N.layout, List.toList_toArray]; exact schedLayout_nodup N.layout
  · rcases range2_cases hr with ⟨e1, _⟩ | ⟨e1, e2⟩
    · rw [h0 e1] at hc; simp at hc
    · exact ⟨e2, h1 e1 c hc⟩
  · rcases range2_cases hr with ⟨e1, _⟩ | ⟨_, e2⟩
    · rw [h0 e1] at hc; simp at hc
    · omega

theorem SchedJ.toO {Φ : (Nat → Bool) → Prop} {S : Solver} {R0 : List Ref} {p : Nat} {s : Solver} {sched : Array Ref}
    {pre suf : List Ref} (h : SchedJ Φ S R0 p s sched pre suf) (pref : List Nat) :
    SchedO Φ S R0 s sched (pref ++ [p]) := by
  refine ⟨h.1, fun e => by simp at e, fun e => h.2.2.2.2 ?_⟩
  have hl : (pref ++ [p]).getLast? = some p := by simp
  rw [e] at hl; simp at hl; omega

theorem SchedJ.same {Φ : (Nat → Bool) → Prop} {S : Solver} {R0 : List Ref} {p : Nat} {s : Solver} {sched : Array Ref}
    {pre suf : List Ref} {cur : Ref} (h : SchedJ Φ S R0 p s sched pre (cur :: suf)) :
    SchedJ Φ S R0 p s sched (pre ++ [cur]) suf := by
  obtain ⟨I, hL, hnd, hsuf, h0⟩ := h
  exact ⟨I, by simpa using hL, by simpa using hnd, fun c hc hs => hsuf c hc (List.mem_cons_of_mem _ hs), h0⟩

theorem SchedJ.simp {Φ : (Nat → Bool) → Prop} {S : Solver} {R0 : List Ref} {p : Nat} {s : Solver} {sched : Array Ref}
    {pre suf : List Ref} {cur : Ref} (h : SchedJ Φ S R0 p s sched pre (cur :: suf))
    (hg : ¬ s.arena.garbage cur = true) (hv : ¬ (s.arena.vivify cur != (p == 1)) = true) (push : Bool)
    (hgone : push = true → ¬ (s.simplifyVivificationCandidate cur).1 = true) :
    SchedJ Φ S R0 p (s.simplifyVivificationCandidate cur).2 (if push then sched.push cur else sched)
      (pre ++ [cur]) suf := by
  obtain ⟨⟨N, R, P, hs, hnd, hlv⟩, hL, hLnd, hsuf, h0⟩ := h
  have hcur : cur ∈ R0 := hL cur (by simp)
  have hc : s.LiveRef cur := ⟨by rw [R]; exact hcur, by simpa using hg⟩
  have hvc : s.arena.vivify cur = (p == 1) := by simpa using hv
  obtain ⟨N', R', P', W, G⟩ := simplify_spec N hc P
  generalize s.simplifyVivificationCandidate cur = X at N' R' P' W G hgone ⊢
  obtain ⟨gone, s'⟩ := X
  dsimp only at N' R' P' W G hgone ⊢
  -- the candidate is not scheduled yet: a scheduled candidate still to be visited is from the
  -- first pass and does not have the flag
  have hns : cur ∉ sched.toList := fun hm => by
    obtain ⟨hp1, hv0⟩ := hsuf cur hm (List.mem_cons_self ..)
    rw [hvc, hp1] at hv0; simp at hv0
  have hnsuf : cur ∉ suf := (List.nodup_cons.mp (hLnd.sublist (List.sublist_append_right pre _))).1
  have hold : ∀ d ∈ sched.toList, s'.LiveRef d ∧ s'.arena.vivify d = s.arena.vivify d := fun d hd => by
    have hne : d ≠ cur := fun e => hns (e ▸ hd)
    have hdl := hlv d hd
    have hw := W d hdl.1 hne
    exact ⟨⟨by rw [R']; exact hdl.1, by unfold Arena.garbage Arena.flag; rw [hw]; exact hdl.2⟩,
      by unfold Arena.vivify Arena.flag; rw [hw]⟩
  cases push
  · show SchedJ Φ S R0 p s' sched (pre ++ [cur]) suf
    refine ⟨⟨N', R'.trans R, P', hs, hnd, fun d hd => (hold d hd).1⟩, by simpa using hL, by simpa using hLnd,
      fun d hd hsf => ?_, fun e d hd => by rw [(hold d hd).2]; exact h0 e d hd⟩
    rw [(hold d hd).2]; exact hsuf d hd (List.mem_cons_of_mem _ hsf)
  · have hng : gone = false := by simpa using hgone rfl
    obtain ⟨G1, G2⟩ := G hng
    show SchedJ Φ S R0 p s' (sched.push cur) (pre ++ [cur]) suf
    have hmem : ∀ d, d ∈ (sched.push cur).toList ↔ d ∈ sched.toList ∨ d = cur := fun d => by simp
    refine ⟨⟨N', R'.trans R, P', fun d hd => ?_, ?_, fun d hd => ?_⟩, by simpa using hL, by simpa using hLnd,
      fun d hd hsf => ?_, fun e d hd => ?_⟩
    · rcases (hmem d).mp hd with hd | rfl
      · exact hs d hd
      · exact hcur
    · rw [Array.toList_push, List.nodup_append]
      refine ⟨hnd, by simp, fun x hx y hy => ?_⟩
      simp at hy; subst hy; exact fun e => hns (e ▸ hx)
    · rcases (hmem d).mp hd with hd | rfl
      · exact (hold d hd).1
      · exact ⟨by rw [R']; exact hc.1, G1⟩
    · rcases (hmem d).mp hd with hd | rfl
      · rw [(hold d hd).2]; exact hsuf d hd (List.mem_cons_of_mem _ hsf)
      · exact absurd hsf hnsuf
    · rcases (hmem d).mp hd with hd | rfl
      · rw [(hold d hd).2]; exact h0 e d hd
      · simp [G2, hvc, e]

/-- The invariant of the loop marking the candidates. -/
def SchedK (Φ : (Nat → Bool) → Prop) (S : Solver) (R0 : List Ref) (s : Solver) (L : List Ref) : Prop :=
  NW Φ S s ∧ s.refsL = R0 ∧ s.outOfResources = false ∧ (∀ c ∈ L, c ∈ R0) ∧ SchedN s L

theorem SchedO.toI {Φ : (Nat → Bool) → Prop} {S : Solver} {R0 : List Ref} {s : Solver} {sched : Array Ref}
    {P : List Nat} (h : SchedO Φ S R0 s sched P) : SchedI Φ S R0 s sched := h.1

theorem SchedO.toK {Φ : (Nat → Bool) → Prop} {S : Solver} {R0 : List Ref} {s : Solver} {sched : Array Ref}
    {P : List Nat} (h : SchedO Φ S R0 s sched P) : SchedK Φ S R0 s ([] ++ sched.toList) := by
  obtain ⟨⟨N, R, P, hs, hN⟩, -, -⟩ := h
  exact ⟨N, R, P, by simpa using hs, by rw [List.nil_append]; exact hN⟩

theorem SchedK.step {Φ : (Nat → Bool) → Prop} {S : Solver} {R0 : List Ref} {s : Solver}
    {pref suff : List Ref} {cur : Ref} (h : SchedK Φ S R0 s (pref ++ cur :: suff)) :
    SchedK Φ S R0 { s with arena := s.arena.setVivify cur true } (pref ++ [cur] ++ suff) := by
  obtain ⟨N, R, P, hL, hnd, hlv⟩ := h
  have hcur : cur ∈ s.refsL := by rw [R]; exact hL cur (by simp)
  obtain ⟨N', R'⟩ := N.setVivify hcur true
  have hA := setVivify_af s cur true N.layout hcur
  exact ⟨N', R'.trans R, P, fun c hc => hL c (by simpa using hc), ⟨by simpa using hnd,
    fun c hc => (hA.liveRef c).mpr (hlv c (by simpa using hc))⟩⟩

theorem SchedK.toI {Φ : (Nat → Bool) → Prop} {S : Solver} {R0 : List Ref} {s : Solver} {sched : Array Ref}
    (h : SchedK Φ S R0 s (sched.toList ++ [])) : SchedI Φ S R0 s sched := by
  obtain ⟨N, R, P, hL, hN⟩ := h
  exact ⟨N, R, P, fun c hc => hL c (by simpa using hc), by rw [List.append_nil] at hN; exact hN⟩

set_option linter.deprecated.syntax false in
theorem schedule_spec {Φ : (Nat → Bool) → Prop} {S u : Solver} (h : NW Φ S u) (hoor : u.outOfResources = false)
    (v : Vivifier) :
    SchedI Φ S u.refsL (u.scheduleVivificationCandidates v).1 (u.scheduleVivificationCandidates v).2.schedule := by
  generalize hr : u.scheduleVivificationCandidates v = r
  apply Id.of_wp_run_eq hr
  mvcgen invariants
  · ⇓⟨xs, st⟩ => ⌜SchedO Φ S u.refsL st.1 st.2.2.1 xs.prefix⌝
  · by rename_i cur _ _ _ _ _ _ _ _ _ _
       exact ⇓⟨xs, st⟩ => ⌜SchedJ Φ S u.refsL cur st.1 st.2.2.1 xs.prefix xs.suffix⌝
  · ⇓⟨xs, st⟩ => ⌜SchedK Φ S u.refsL st (xs.prefix ++ xs.suffix)⌝
  all_goals first
    | exact SchedJ.same ‹_›
    | exact SchedJ.simp ‹_› ‹_› ‹_› false (fun e => absurd e (by simp))
    | exact SchedJ.simp ‹_› ‹_› ‹_› true (fun _ => ‹_›)
    | exact SchedO.toJ ‹_› ‹_›
    | exact SchedJ.toO ‹_› _
    | exact SchedK.step ‹_›
    | exact SchedK.toI ‹_›
    | exact SchedO.toK ‹_›
    | exact SchedO.toI ‹_›
    | exact SchedO.init h hoor

theorem CountsLt.countLiteral {counts : Array UInt32} (h : CountsLt counts) (lit : Lit) :
    CountsLt (countLiteral counts lit) := by
  unfold Solver.countLiteral
  intro i hi
  have hi' : i < counts.size := by simpa using hi
  have hc := h i hi'
  rw [Array.getElem_modify]
  split
  · split
    · rename_i hlt
      simp only [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, UInt32.toNat_one, UInt32.reduceToNat] at hlt ⊢
      omega
    · simpa using hc
  · exact hc

theorem CountsLt.countClause {counts : Array UInt32} (h : CountsLt counts) (a : Arena) (c : Ref) :
    CountsLt (countClause counts a c) := by
  unfold Solver.countClause
  generalize List.range (a.size c).toNat = L
  induction L generalizing counts with
  | nil => exact h
  | cons i L ih => exact ih (h.countLiteral _)

set_option linter.deprecated.syntax false in
/-- Scheduling keeps the counts below `2^31` (`count_literal` saturates). -/
theorem schedule_counts (u : Solver) (v : Vivifier) (hv : CountsLt v.counts) :
    CountsLt (u.scheduleVivificationCandidates v).2.counts := by
  generalize hr : u.scheduleVivificationCandidates v = r
  apply Id.of_wp_run_eq hr
  mvcgen invariants
  · ⇓⟨_, st⟩ => ⌜CountsLt st.2.1⌝
  · ⇓⟨_, st⟩ => ⌜CountsLt st.2.1⌝
  · ⇓⟨_, _⟩ => ⌜True⌝
  all_goals first
    | trivial
    | assumption
    | exact CountsLt.countClause ‹_› _ _

theorem NW.rewatch_refs {Φ : (Nat → Bool) → Prop} {S t : Solver} (h : NW Φ S t) :
    t.watchLargeClauses.refsL = t.refsL := by
  have hlay := h.layout
  have hval : ∀ n ∈ t.arena.chain 0 t.arena.sizeWards, t.arena.garbage n = false → ∀ x ∈ t.arena.litsL n,
      x.toNat < t.watches.size ∧ x.toNat < 2 ^ 31 := by
    intro n hn hg x hx
    have := validLit_lt ((h.live n ⟨hn, hg⟩).2.2 x hx)
    have := h.watchesSize; have := h.varsBound
    constructor <;> omega
  have h2 : ∀ n ∈ t.arena.chain 0 t.arena.sizeWards, t.arena.garbage n = false → 2 ≤ (t.arena.size n).toNat :=
    fun n hn hg => by have := (h.live n ⟨hn, hg⟩).1; omega
  have hI := watchLargeClauses_spec hlay hval h2 h.words
  obtain ⟨_, A2, _⟩ := hI.arena hlay
  have hfr := eq_of_stripRW hI.frame
  generalize t.watchLargeClauses = u at hI A2 hfr
  rw [← hfr]; exact A2

theorem NW.rewatch_live {Φ : (Nat → Bool) → Prop} {S t : Solver} (h : NW Φ S t) (r : Ref) :
    t.watchLargeClauses.LiveRef r ↔ t.LiveRef r := by
  have hR := h.rewatch_refs
  have hlay := h.layout
  have hval : ∀ n ∈ t.arena.chain 0 t.arena.sizeWards, t.arena.garbage n = false → ∀ x ∈ t.arena.litsL n,
      x.toNat < t.watches.size ∧ x.toNat < 2 ^ 31 := by
    intro n hn hg x hx
    have := validLit_lt ((h.live n ⟨hn, hg⟩).2.2 x hx)
    have := h.watchesSize; have := h.varsBound
    constructor <;> omega
  have h2 : ∀ n ∈ t.arena.chain 0 t.arena.sizeWards, t.arena.garbage n = false → 2 ≤ (t.arena.size n).toNat :=
    fun n hn hg => by have := (h.live n ⟨hn, hg⟩).1; omega
  have hI := watchLargeClauses_spec hlay hval h2 h.words
  obtain ⟨_, _, A3⟩ := hI.arena hlay
  unfold LiveRef; rw [hR]
  constructor
  · rintro ⟨h1, h2'⟩; exact ⟨h1, by rw [← (A3 r h1).1]; exact h2'⟩
  · rintro ⟨h1, h2'⟩; exact ⟨h1, by rw [(A3 r h1).1]; exact h2'⟩

theorem APerm.liveRef {t : Solver} {A : Arena} (hA : APerm t.arena A) (r : Ref) :
    ({ t with arena := A } : Solver).LiveRef r ↔ t.LiveRef r := by
  have hrefs : ({ t with arena := A } : Solver).refsL = t.refsL := hA.chain
  have hgar : ∀ r ∈ t.refsL, A.garbage r = t.arena.garbage r := fun r hr =>
    flag_of_key (hA.word0 r hr) (Or.inl rfl)
  unfold LiveRef; rw [hrefs]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← hgar r h1]; exact h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [hgar r h1]; exact h2⟩

/-- Sorting keeps the candidates distinct live clauses. -/
theorem sort_sched {Φ : (Nat → Bool) → Prop} {S s : Solver} (h : NW Φ S s) (v : Vivifier)
    (hN : SchedN s v.schedule.toList) :
    SchedN (s.sortVivificationCandidatesG v).1 (s.sortVivificationCandidatesG v).2.schedule.toList := by
  obtain ⟨hnd, hlv⟩ := hN
  unfold sortVivificationCandidatesG
  split
  · have hA := sortFold_aperm v.counts v.schedule.toList s.arena h.layout (fun c hc => (hlv c hc).1)
    rw [Array.foldl_toList] at hA
    have hp := Sorting.sortArray_perm (worseCandidate (v.schedule.foldl (fun a c => sortClauseByCountsG a v.counts c) s.arena) v.counts) (worseCandidate_asymm _ _) v.schedule
    exact ⟨hp.nodup_iff.mpr hnd, fun c hc => (APerm.liveRef hA c).mpr (hlv c (hp.subset hc))⟩
  · dsimp only
    generalize hc0 : v.schedule.map (initCountref s.arena v.counts) = c0
    have p1 := Radix.radixSortArray32_perm (fun cr : Countref => ~~~cr.size) c0
    generalize Radix.radixSortArray32 (fun cr : Countref => ~~~cr.size) c0 = c1 at p1 ⊢
    have p2 := Radix.radixSortArray32_perm (fun cr : Countref => cr.count) c1
    generalize Radix.radixSortArray32 (fun cr : Countref => cr.count) c1 = c2 at p2 ⊢
    have p3 := Radix.radixSortArray32_perm (fun cr : Countref => if cr.vivify then 1 else 0) c2
    generalize Radix.radixSortArray32 (fun cr : Countref => if cr.vivify then 1 else 0) c2 = c3 at p3 ⊢
    have hp := (p3.trans (p2.trans p1)).map Countref.ref
    have hid : (Countref.ref ∘ initCountref s.arena v.counts) = id := funext fun _ => rfl
    have e : c0.toList.map Countref.ref = v.schedule.toList := by
      rw [← hc0, Array.toList_map, List.map_map, hid, List.map_id]
    rw [e] at hp
    rw [Array.toList_map]
    exact ⟨hp.nodup_iff.mpr hnd, fun c hc => hlv c (hp.subset hc)⟩

/-- The literals of live candidates can be sorted by counts one after the other (on an arena with
  their literals permuted). -/
theorem sortFoldPre_of {Φ : (Nat → Bool) → Prop} {S s : Solver} (h : NW Φ S s) {counts : Array UInt32}
    (hc : CountsLt counts) : ∀ (L : List Ref) (a : Arena), APerm s.arena a → (∀ c ∈ L, s.LiveRef c) →
      SortFoldPre counts a L := by
  intro L
  induction L with
  | nil => intro _ _ _; trivial
  | cons c L ih =>
    intro a hA hL
    have hcl := hL c (List.mem_cons_self ..)
    have hca : c ∈ a.chain 0 a.sizeWards := by rw [hA.chain]; exact hcl.1
    have hl := hA.layout
    have hbnd := hl.mem_bounds hca
    have hfit := fits_ext' a c
    have hsle := size_le_ext a c
    have hws := hl.mult4
    have hhi : litPos c 0 + (a.size c).toNat ≤ a.words.size := by unfold litPos base at *; omega
    have hpre : SortClausePre a counts c := by
      refine ⟨hc, hhi, fun k hk1 hk2 => ?_⟩
      show (a.words.get! k).toNat < 2 ^ 31
      have hm : a.words.get! k ∈ a.litsL c := by
        rw [litsL_eq_range']
        exact List.mem_map.mpr ⟨k, List.mem_range'_1.mpr ⟨hk1, by omega⟩, rfl⟩
      have := validLit_lt ((h.live c hcl).2.2 _ ((hA.perm c hcl.1).subset hm))
      have := h.varsBound
      omega
    show SortClausePre a counts c ∧ ∀ h : SortClausePre a counts c, SortFoldPre counts (sortClauseByCounts a counts c h) L
    refine ⟨hpre, fun hp => ?_⟩
    rw [sortClauseByCounts_eqG]
    exact ih _ (hA.trans (sortClause_aperm hl counts hca)) (fun x hx => hL x (List.mem_cons_of_mem _ hx))

theorem sort_oor (s : Solver) (v : Vivifier) : (s.sortVivificationCandidatesG v).1.outOfResources = s.outOfResources := by
  unfold sortVivificationCandidatesG
  split <;> rfl

theorem SchedI.sort {Φ : (Nat → Bool) → Prop} {S : Solver} {R0 : List Ref} {s : Solver} {v : Vivifier}
    (h : SchedI Φ S R0 s v.schedule) :
    SchedI Φ S R0 (s.sortVivificationCandidatesG v).1 (s.sortVivificationCandidatesG v).2.schedule := by
  obtain ⟨N, R, P, hs, hN⟩ := h
  obtain ⟨N', R', P', hs'⟩ := sort_spec N v (fun c hc => by rw [R]; exact hs c hc)
  exact ⟨N', R'.trans R, by rw [P']; exact P, fun c hc => by rw [← R]; exact hs' c hc, sort_sched N v hN⟩

theorem watchLargeClauses_level (s : Solver) : s.watchLargeClauses.level = s.level := by
  unfold watchLargeClauses
  dsimp only [Id.run]
  exact id_bind_inv (Q := fun _ => True) (P := fun r : Solver => r.level = s.level) trivial
    (fun _ _ => rfl)

/-- The certificate of the setup of a round from a probing state (`roundSetup`): the scheduled
  candidates are live, and the counts below `2^31`. -/
theorem setupPre_of {Φ : (Nat → Bool) → Prop} {S t : Solver} (hP : PGood Φ S t) (hc : t.inconsistent = false)
    (hoor : t.outOfResources = false) (v : Vivifier) (hv : CountsLt v.counts) : SetupPre t v := by
  obtain ⟨N0, _, P0⟩ := flush_nw hP hc
  obtain ⟨N, -, -, -, -, hlv⟩ := schedule_spec N0 (by rw [P0]; exact hoor) v
  exact sortFoldPre_of N (schedule_counts _ v hv) _ _ (APerm.refl N.layout) hlv

/-- The setup of a round keeps the counts below `2^31`. -/
theorem roundSetupG_counts (t : Solver) (v : Vivifier) (hv : CountsLt v.counts) :
    CountsLt (roundSetupG t v).2.counts := by
  have hS := schedule_counts t.flushLargeWatches v hv
  unfold roundSetupG
  generalize t.flushLargeWatches = u at hS ⊢
  dsimp only
  generalize u.scheduleVivificationCandidates v = r at hS ⊢
  obtain ⟨s1, v1⟩ := r
  have hS2 : CountsLt (if s1.options.vivifysort != 0 then
        if v1.tier != 0 || s1.stats.clauses_irredundant / 10 ≤ s1.stats.clauses_redundant then
          s1.sortVivificationCandidatesG v1 else (s1, v1) else (s1, v1)).2.counts := by
    split
    · split
      · unfold sortVivificationCandidatesG; split <;> exact hS
      · exact hS
    · exact hS
  generalize (if s1.options.vivifysort != 0 then
        if v1.tier != 0 || s1.stats.clauses_irredundant / 10 ≤ s1.stats.clauses_redundant then
          s1.sortVivificationCandidatesG v1 else (s1, v1) else (s1, v1)) = r2 at hS2 ⊢
  obtain ⟨s2, v2⟩ := r2
  exact hS2

/-- The setup of a round from a probing state: the scheduled candidates are distinct live clauses
  with the one-watch property (at the root). -/
theorem roundSetup_spec {Φ : (Nat → Bool) → Prop} {S t : Solver} (hP : PGood Φ S t) (hc : t.inconsistent = false)
    (hoor : t.outOfResources = false) (v : Vivifier) :
    VC Φ S (roundSetupG t v).1 ∧ (roundSetupG t v).1.outOfResources = false ∧
      (roundSetupG t v).2.schedule.toList.Nodup ∧ (∀ c ∈ (roundSetupG t v).2.schedule.toList, (roundSetupG t v).1.LiveRef c) ∧
      ∀ c ∈ (roundSetupG t v).2.schedule.toList, (roundSetupG t v).1.OW c := by
  obtain ⟨N0, _, P0⟩ := flush_nw hP hc
  have hS := schedule_spec N0 (by rw [P0]; exact hoor) v
  unfold roundSetupG
  generalize t.flushLargeWatches = u at N0 P0 hS ⊢
  dsimp only
  generalize u.scheduleVivificationCandidates v = r at hS ⊢
  obtain ⟨s1, v1⟩ := r
  have hS2 : SchedI Φ S u.refsL
      (if s1.options.vivifysort != 0 then
        if v1.tier != 0 || s1.stats.clauses_irredundant / 10 ≤ s1.stats.clauses_redundant then
          s1.sortVivificationCandidatesG v1 else (s1, v1) else (s1, v1)).1
      (if s1.options.vivifysort != 0 then
        if v1.tier != 0 || s1.stats.clauses_irredundant / 10 ≤ s1.stats.clauses_redundant then
          s1.sortVivificationCandidatesG v1 else (s1, v1) else (s1, v1)).2.schedule := by
    split
    · split
      · exact SchedI.sort hS
      · exact hS
    · exact hS
  generalize (if s1.options.vivifysort != 0 then
        if v1.tier != 0 || s1.stats.clauses_irredundant / 10 ≤ s1.stats.clauses_redundant then
          s1.sortVivificationCandidatesG v1 else (s1, v1) else (s1, v1)) = r2 at hS2 ⊢
  obtain ⟨s2, v2⟩ := r2
  obtain ⟨N, R, P, hs, hnd, hlv⟩ := hS2
  exact ⟨N.rewatch, by show s2.watchLargeClauses.outOfResources = false; rw [watchLargeClauses_oor]; exact P,
    hnd, fun c hc => (N.rewatch_live c).mpr (hlv c hc),
    fun c hc => VB.ow0 N.rewatch.vb (by show s2.watchLargeClauses.level = 0; rw [watchLargeClauses_level]; exact N.level)
      ((N.rewatch_live c).mpr (hlv c hc))⟩

end Solver
end LeanKissat
