import LeanKissat.Proofs.VivifyClause
import LeanKissat.Proofs.Walk
import LeanKissat.Proofs.SortFrame
import LeanKissat.Proofs.RadixSpec

/-!
# The root-level state of a vivification round without large watches

A round flushes the large watches, schedules and simplifies the candidates at the root level,
sorts them and watches the large clauses again. `NW` is the invariant in between: the search
invariant with only binary (and garbage) watches. `NW.rewatch`: watching the large clauses again
gives a round state `VC`.
-/

namespace LeanKissat
namespace Solver
open Arena

/-- The root-level state of a vivification round between flushing and watching the large clauses:
  the search invariant with only binary (and garbage) watches, every live large clause with a
  literal that is not false and every binary clause satisfied when one of its literals is false. -/
structure NW (Φ : (Nat → Bool) → Prop) (S t : Solver) : Prop where
  core : t.Core
  levelOK : t.LevelOK
  layout : t.arena.Layout
  roots : RootImplied Φ t
  rsizes : t.ReasonSizes
  db : DBImplied Φ t
  level : t.level = 0
  trail : t.trailL = []
  prop : t.propagate = 0
  unfl : t.asg.unflushed = 0
  words : ∀ l, WordsOK (t.watchesOf l).data.toList
  large : ∀ l b r, WEntry.large b r ∈ t.entries l → r ∈ t.refsL ∧ t.arena.garbage r = true
  bin : ∀ a b, t.BinWatched a b → t.BinWatched b a ∧ t.ValidLit a ∧ t.ValidLit b ∧ a ≠ b
  delayed : t.delayed.size = 0
  watchesSize : 2 * t.vars.toNat ≤ t.watches.size
  varsBound : t.vars.toNat < 2 ^ 30
  binCnt : ∀ a b, (t.entries a).count (.bin b) = (t.entries b).count (.bin a)
  live : ∀ r, t.LiveRef r → 3 ≤ (t.arena.size r).toNat ∧ (t.clauseL r).Nodup ∧ ∀ x ∈ t.clauseL r, t.ValidLit x
  /-- a live clause is satisfied or has two distinct non-false literals (from the root part of
  the watch invariant: no root-false watch without a true literal) -/
  nonFalse : ∀ r, t.LiveRef r → (∃ x ∈ t.clauseL r, t.IsTrue x) ∨
    ∃ x ∈ t.clauseL r, ∃ y ∈ t.clauseL r, x ≠ y ∧ ¬ t.IsFalse x ∧ ¬ t.IsFalse y
  binRoot : ∀ a b, t.BinWatched a b → t.IsFalse b → t.IsTrue a
  clean : ∀ i b, AnaBit b → t.abit i b = false
  clauseEmpty : t.clause.size = 0
  levelsEmpty : t.levels.size = 0
  shrinkEmpty : t.shrinkable.size = 0
  incons : t.inconsistent = false
  watching : t.watching = true
  imp : ImportOK t
  marks : MarksClean t
  ll : LLOK t
  act : ActInv t
  cont : Cont Φ S Φ t
  high : ∀ l : Lit, 2 * t.vars.toNat ≤ l.toNat → t.entries l = []
  x : XInv t
  anaEmpty : t.analyzed.size = 0
  cap : CapS t

theorem NW.nonFalse1 {Φ : (Nat → Bool) → Prop} {S t : Solver} (h : NW Φ S t) (r : Ref) (hr : t.LiveRef r) :
    ∃ x ∈ t.clauseL r, ¬ t.IsFalse x := by
  rcases h.nonFalse r hr with ⟨x, hx, hxt⟩ | ⟨x, hx, _, _, _, hnx, _⟩
  · exact ⟨x, hx, fun hf => (h.core.valCons x).2 ⟨hxt, hf⟩⟩
  · exact ⟨x, hx, hnx⟩

theorem NW.cref0 {Φ : (Nat → Bool) → Prop} {S t : Solver} (h : NW Φ S t) {r : Ref} (hr : t.LiveRef r) (l : Lit) :
    countRef r (t.entries l) = 0 :=
  Solver.countRef_zero r _ (fun b hb => by have := (h.large l b r hb).2; rw [hr.2] at this; exact absurd this (by simp))

/-- Watching the large clauses again gives a round state. -/
theorem NW.rewatch {Φ : (Nat → Bool) → Prop} {S t : Solver} (h : NW Φ S t) : VC Φ S t.watchLargeClauses := by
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
  obtain ⟨A1, A2, A3⟩ := hI.arena hlay
  have A4 := hI.reason
  have hfr := eq_of_stripRW hI.frame
  generalize t.watchLargeClauses = u at hI A1 A2 A3 A4 hfr
  rw [← hfr] at hI A1 A2 A3 A4 ⊢
  generalize hA : u.arena = A at hI A1 A2 A3 A4
  generalize hW : u.watches = W at hI
  have hc := h.core
  -- the arena
  have hrefs : ({ t with watches := W, arena := A } : Solver).refsL = t.refsL := A2
  have hgar : ∀ r ∈ t.refsL, A.garbage r = t.arena.garbage r := fun r hr => (A3 r hr).1
  have hlive : ∀ r, ({ t with watches := W, arena := A } : Solver).LiveRef r ↔ t.LiveRef r := by
    intro r; unfold LiveRef; rw [hrefs]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← hgar r h1]; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [hgar r h1]; exact h2⟩
  have hdone : ∀ r, t.LiveRef r → A.searched r = 2 ∧ (A.litsL r).Perm (t.arena.litsL r) ∧
      ¬ t.IsFalse (A.lit r 0) ∧ ((∃ x ∈ t.clauseL r, t.IsTrue x) ∨ ¬ t.IsFalse (A.lit r 1)) := by
    intro r hr
    obtain ⟨d1, d2, d3, d4, -⟩ := hI.done r hr.1 hr.2
    obtain ⟨x, hx, hnf⟩ := h.nonFalse1 r hr
    refine ⟨d1, d2, not_false_of_vNeg (d3 ⟨x, hx, vNeg_false_of_not_false hc hnf⟩), ?_⟩
    rcases h.nonFalse r hr with ht | ⟨x, hx, y, hy, hxy, hnx, hny⟩
    · exact Or.inl ht
    · exact Or.inr (not_false_of_vNeg (d4 (h.live r hr).1
        ⟨x, hx, y, hy, hxy, vNeg_false_of_not_false hc hnx, vNeg_false_of_not_false hc hny⟩))
  have hsz : ∀ r, t.LiveRef r → A.size r = t.arena.size r := fun r hr => (A3 r hr.1).2.2
  -- the watches
  have hent : ∀ l, ∃ E, ({ t with watches := W, arena := A } : Solver).entries l = t.entries l ++ E ∧
      (∀ e ∈ E, ∃ n ∈ t.refsL, t.arena.garbage n = false ∧ ((e = .large (A.lit n 1) n ∧ l = A.lit n 0) ∨
        (e = .large (A.lit n 0) n ∧ l = A.lit n 1))) ∧
      (∀ r, countRef r E = if r ∈ t.refsL ∧ t.arena.garbage r = false then
        (if l = A.lit r 0 then 1 else 0) + (if l = A.lit r 1 then 1 else 0) else 0) := hI.ent
  have hbinE : ∀ l y, WEntry.bin y ∈ ({ t with watches := W, arena := A } : Solver).entries l ↔
      WEntry.bin y ∈ t.entries l := by
    intro l y
    obtain ⟨E, hE, hEm, _⟩ := hent l
    rw [hE, List.mem_append]
    constructor
    · rintro (h1 | h1)
      · exact h1
      · obtain ⟨n, _, _, e⟩ := hEm _ h1; rcases e with ⟨e, _⟩ | ⟨e, _⟩ <;> cases e
    · exact Or.inl
  have hbin : ∀ a b, ({ t with watches := W, arena := A } : Solver).BinWatched a b ↔ t.BinWatched a b :=
    fun a b => hbinE a b
  have hcntB : ∀ l y, (({ t with watches := W, arena := A } : Solver).entries l).count (.bin y) =
      (t.entries l).count (.bin y) := by
    intro l y
    obtain ⟨E, hE, hEm, _⟩ := hent l
    rw [hE, List.count_append]
    have : E.count (.bin y) = 0 := List.count_eq_zero.mpr (fun hm => by
      obtain ⟨n, _, _, e⟩ := hEm _ hm; rcases e with ⟨e, _⟩ | ⟨e, _⟩ <;> cases e)
    omega
  have hcl : ∀ r, ({ t with watches := W, arena := A } : Solver).clauseL r = A.litsL r := fun r => rfl
  have hWS : ({ t with watches := W, arena := A } : Solver).WatchStruct := by
    refine ⟨fun l => hI.words l, fun l b r hm => ?_, fun r hr => ?_, fun a b hab => ?_, h.delayed,
      by show 2 * t.vars.toNat ≤ ({ t with watches := W, arena := A } : Solver).watches.size
         rw [hI.wsz]; exact h.watchesSize, h.varsBound,
      fun a b => by rw [hcntB, hcntB]; exact h.binCnt a b, fun l hl => ?_⟩
    rotate_left 3
    · obtain ⟨E, hE, hEm, _⟩ := hent l
      rw [hE, h.high l hl, List.nil_append]
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e he
      obtain ⟨n, hn, hg, e1⟩ := hEm _ he
      have hlv := (h.live n ⟨hn, hg⟩)
      have hmem : l ∈ t.clauseL n := by
        have hs3 : 3 ≤ (A.size n).toNat := by rw [hsz n ⟨hn, hg⟩]; exact hlv.1
        rcases e1 with ⟨_, e2⟩ | ⟨_, e2⟩ <;> rw [e2]
        · exact (hdone n ⟨hn, hg⟩).2.1.subset (lit_mem_litsL' A n 0 (by omega))
        · exact (hdone n ⟨hn, hg⟩).2.1.subset (lit_mem_litsL' A n 1 (by omega))
      have := validLit_lt (hlv.2.2 l hmem); simp only at hl; omega
    · obtain ⟨E, hE, hEm, _⟩ := hent l
      rw [hE] at hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨hr, hg⟩ := h.large l b r hm
        refine ⟨by rw [hrefs]; exact hr, fun hg' => ?_⟩
        have : A.garbage r = false := hg'
        rw [hgar r hr, hg] at this; exact absurd this (by simp)
      · obtain ⟨n, hn, hg, e⟩ := hEm _ hm
        have h3 := (h.live n ⟨hn, hg⟩).1
        have hs3 : 3 ≤ (A.size n).toNat := by rw [hsz n ⟨hn, hg⟩]; exact h3
        rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · obtain ⟨eb, er⟩ := WEntry.large.inj e1
          subst er; subst eb
          exact ⟨by rw [hrefs]; exact hn, fun _ => ⟨Or.inl e2, lit_mem_litsL' A r 1 (by omega)⟩⟩
        · obtain ⟨eb, er⟩ := WEntry.large.inj e1
          subst er; subst eb
          exact ⟨by rw [hrefs]; exact hn, fun _ => ⟨Or.inr e2, lit_mem_litsL' A r 0 (by omega)⟩⟩
    · have hr' := (hlive r).mp hr
      obtain ⟨l3, lnd, lval⟩ := h.live r hr'
      obtain ⟨d1, d2, _⟩ := hdone r hr'
      have hs3 : 3 ≤ (A.size r).toNat := by rw [hsz r hr']; exact l3
      have hnd : (A.litsL r).Nodup := d2.nodup_iff.mpr lnd
      have hne : A.lit r 0 ≠ A.lit r 1 := nodup_lit01 hnd (by omega)
      have hcnt : ∀ l, countRef r (({ t with watches := W, arena := A } : Solver).entries l) =
          (if l = A.lit r 0 then 1 else 0) + (if l = A.lit r 1 then 1 else 0) := by
        intro l
        obtain ⟨E, hE, _, hc'⟩ := hent l
        rw [hE, countRef_append, h.cref0 hr' l, hc' r, ite_eq_left ⟨hr'.1, hr'.2⟩, Nat.zero_add]
      refine ⟨hs3, hnd, by show 2 ≤ (A.searched r).toNat; rw [d1]; decide,
        by show (A.searched r).toNat < (A.size r).toNat; rw [d1]; simp; omega, ?_, ?_, fun x hx => ?_⟩
      · show countRef r (({ t with watches := W, arena := A } : Solver).entries (A.lit r 0)) = 1
        rw [hcnt, ite_eq_left rfl, ite_eq_right hne]
      · show countRef r (({ t with watches := W, arena := A } : Solver).entries (A.lit r 1)) = 1
        rw [hcnt, ite_eq_left rfl, ite_eq_right (Ne.symm hne)]
      · exact lval x (d2.subset hx)
    · obtain ⟨k1, k2, k3, k4⟩ := h.bin a b ((hbin a b).mp hab)
      exact ⟨(hbin b a).mpr k1, k2, k3, k4⟩
  have hInDB : ∀ c, ({ t with watches := W, arena := A } : Solver).InDB c →
      (∃ r, t.LiveRef r ∧ c = A.litsL r) ∨ (∃ a b, t.BinWatched a b ∧ c = [a, b]) := by
    intro c hc'
    rcases (inDB_iff _ _).mp hc' with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact Or.inl ⟨r, (hlive r).mp hr, rfl⟩
    · exact Or.inr ⟨a, b, (hbin a b).mp hab, rfl⟩
  have hlv0 : ∀ l, t.IsTrue l → t.lvl l = 0 := fun l hl => by
    have := h.levelOK.trueLe l hl; rw [h.level] at this; simpa using this
  have hlv0' : ∀ l, ({ t with watches := W, arena := A } : Solver).IsTrue l →
      ({ t with watches := W, arena := A } : Solver).lvl l = 0 := hlv0
  have hsu : SInv Φ ({ t with watches := W, arena := A } : Solver) := by
    refine ⟨core_congr (t := ({ t with watches := W, arena := A } : Solver)) (v := t) rfl rfl hc,
      levelOK_congr (t := ({ t with watches := W, arena := A } : Solver)) (s := t) rfl rfl rfl rfl h.levelOK, hWS, A1,
      fun l hl hl0 => absurd (hlv0' l hl) (by omega), rootImplied_transfer rfl h.roots, h.rsizes, fun c hc' => ?_,
      fun l hl hl0 => absurd (hlv0' l hl) (by omega)⟩
    rcases hInDB c hc' with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact (h.db _ (Or.inl ⟨r, hr, rfl⟩)).perm (fun x hx => (hdone r hr).2.1.symm.subset hx)
    · exact h.db _ (Or.inr ⟨a, b, hab, rfl⟩)
  have hTF : ∀ x, t.IsTrue x → ¬ t.IsFalse x := fun x ht hf => (hc.valCons x).2 ⟨ht, hf⟩
  have hxu : XInv ({ t with watches := W, arena := A } : Solver) := by
    have hLS : LiveSub t ({ t with watches := W, arena := A } : Solver) :=
      fun r hr => ⟨(hlive r).mp hr, (A3 r ((hlive r).mp hr).1).2.1⟩
    refine ⟨h.x.li.mono (s := t) rfl hLS, h.x.fr.mono (s := t) rfl hLS (fun x hx => by rw [hrefs]; exact hx),
      fun r hr => ?_, fun a b hab => h.x.btaut a b ((hbin a b).mp hab),
      h.x.rclr.mono (fun r hr => ⟨(hlive r).mp hr, A4 r ((hlive r).mp hr).1⟩)⟩
    have hr' := (hlive r).mp hr
    rw [clauseL_eq_litsL]
    have := h.x.taut r hr'; rw [clauseL_eq_litsL] at this
    exact this.perm (hdone r hr').2.1
  refine ⟨⟨hsu, fun c hc' => ?_, h.unfl, fun q l hq => ?_, fun j hj1 hj2 => ?_, fun l hl hl0 _ _ => ?_,
    fun l hl hl0 _ => ?_, h.watching, h.incons, h.imp.flg rfl, LLOK.congr (t := ({ t with watches := W, arena := A } : Solver)) (s := t) rfl hrefs h.ll, ?_, h.cont.trans ?_, hxu, h.levelsEmpty, h.shrinkEmpty,
    h.cap.mono (SzMono.of_eq rfl rfl rfl rfl rfl hI.wsz rfl rfl rfl rfl rfl) rfl⟩,
    by show t.propagate = t.trailL.length; rw [h.prop, h.trail]; rfl, h.clean, h.clauseEmpty, h.marks, h.anaEmpty⟩
  · rw [invSAt_congr (t := ({ t with watches := W, arena := A } : Solver)) (s := t) rfl rfl]
    rcases hInDB c hc' with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · obtain ⟨_, hpm, d3, d4⟩ := hdone r hr
      refine ⟨fun w0 w1 rest he k0 k1 f0 _ => ?_, fun w0 w1 rest he k f1 _ => ?_,
        fun w0 w1 x rest he k f0 _ => ?_⟩
      · have := (litsL_cons2 he).1; rw [this] at d3; exact absurd f0.1 d3
      · rcases d4 with ⟨x, hx, hxt⟩ | d4
        · exact ⟨x, hpm.mem_iff.mpr hx, hxt, by rw [hlv0 x hxt]; exact Nat.zero_le _⟩
        · have := (litsL_cons2 he).2; rw [this] at d4; exact absurd f1.1 d4
      · have := (litsL_cons2 he).1; rw [this] at d3; exact absurd f0.1 d3
    · refine ⟨fun w0 w1 rest he k0 k1 f0 f1 => ?_, fun a' b' rest he k f _ => ?_,
        fun _ _ _ _ he => by simp at he⟩
      · simp at he; obtain ⟨rfl, rfl, -⟩ := he
        exact absurd f0.1 (hTF _ (h.binRoot _ _ hab f1.1))
      · simp at he; obtain ⟨e1, e2, -⟩ := he
        subst e1; subst e2
        have ha := h.binRoot _ _ hab f.1
        exact ⟨a, by simp, ha, by rw [hlv0 a ha]; exact Nat.zero_le _⟩
  · have : ({ t with watches := W, arena := A } : Solver).trailL = [] := h.trail
    rw [this] at hq; simp at hq
  · have : ({ t with watches := W, arena := A } : Solver).level = 0 := h.level
    rw [this] at hj2; simp at hj2; omega
  · exact absurd (hlv0' l hl) (by omega)
  · exact absurd (hlv0' l hl) (by omega)
  · refine h.act.of_mem rfl rfl rfl rfl rfl rfl rfl rfl (fun c hc' x hx => Or.inl ?_)
    rcases hInDB c hc' with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact ⟨t.clauseL r, Or.inl ⟨r, hr, rfl⟩, (hdone r hr).2.1.subset hx⟩
    · exact ⟨[a, b], Or.inr ⟨a, b, hab, rfl⟩, hx⟩
  · refine IMono.cont ⟨IrrMono.mk' (fun d hd => Or.inr ?_) (fun l hl => hl), IMap.of_flg rfl⟩ hsu.core
    rcases hd with ⟨r, hr, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact ⟨A.litsL r, Or.inl ⟨r, (hlive r).mpr hr, by rw [show ({ t with watches := W, arena := A } : Solver).arena = A from rfl, (A3 r hr.1).2.1]; exact hred, rfl⟩,
        fun x hx => (hdone r hr).2.1.subset hx⟩
    · exact ⟨[a, b], Or.inr ⟨a, b, (hbin a b).mpr hab, rfl⟩, fun _ h => h⟩


/-! ### Shrinking a clause in place at the root -/

/-- The promotion of a redundant clause whose glue is at least `n`. -/
def scProm (s : Solver) (c : Ref) (n : Nat) : Solver :=
  if s.arena.redundant c && s.arena.glue c ≥ UInt32.ofNat n then s.promoteClause c (UInt32.ofNat n - 1) else s

/-- The arena writes of `simplify_vivification_candidate` removing the root-level false literals:
  the kept literals, the size, the searched position, the promotion and the terminator. -/
def scArena (s : Solver) (c : Ref) (kept : Array Lit) (oldSize : Nat) : Solver :=
  lgS6 (scProm (vlS8 (vlS6 { s with arena := (List.range kept.size).foldl (fun a i => a.setLit c i kept[i]!) s.arena }
    c kept.size) c) c kept.size) c oldSize

theorem scProm_spec (t : Solver) (R : Ref) (m N : Nat) (hb0 : base R < t.arena.words.size) :
    Diff t.arena (scProm t R m).arena R N ∧ (scProm t R m).arena.size R = t.arena.size R ∧
    (scProm t R m).arena.searched R = t.arena.searched R ∧
    ((scProm t R m).arena.word0 R &&& grMask) = (t.arena.word0 R &&& grMask) ∧
    (scProm t R m).arena.shrunken R = t.arena.shrunken R ∧
    (∀ k, (scProm t R m).arena.lit R k = t.arena.lit R k) ∧ (scProm t R m) = { t with arena := (scProm t R m).arena } := by
  unfold scProm promoteClause
  split
  · split
    · exact ⟨Diff.refl _ _ _, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
    · refine ⟨Diff.setWord0 _ _ _ _, size_setWord0 _ _ _, searched_setWord0 _ _ _, ?_, ?_,
        fun k => lit_setWord0 _ _ _ _, rfl⟩
      · show (t.arena.setGlue R _).word0 R &&& grMask = _
        unfold Arena.setGlue; rw [word0_setWord0 _ _ _ hb0, gr_setGlue]
      · show (t.arena.setGlue R _).shrunken R = _
        unfold Arena.shrunken Arena.flag Arena.setGlue; rw [word0_setWord0 _ _ _ hb0, shrunken_setGlue]
  · exact ⟨Diff.refl _ _ _, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩

theorem lgS6_eq (t : Solver) (R : Ref) (n : Nat) : lgS6 t R n = { t with arena := (lgS6 t R n).arena } := by
  unfold lgS6; split
  · rfl
  · rfl

theorem viv_setGlue (w g : UInt32) :
    ((w &&& ~~~MAX_GLUE) ||| (g &&& MAX_GLUE)) &&& ClauseHeader.vivifyBit = w &&& ClauseHeader.vivifyBit := by
  simp only [MAX_GLUE, ClauseHeader.vivifyBit]; bv_k

theorem viv_setShrunken (w : UInt32) :
    (w ||| ClauseHeader.shrunkenBit) &&& ClauseHeader.vivifyBit = w &&& ClauseHeader.vivifyBit := by
  simp only [ClauseHeader.shrunkenBit, ClauseHeader.vivifyBit]; bv_k

/-- The promotion keeps the vivification flag. -/
theorem scProm_viv (t : Solver) (R : Ref) (m : Nat) (hb0 : base R < t.arena.words.size) :
    ((scProm t R m).arena.word0 R &&& ClauseHeader.vivifyBit) = (t.arena.word0 R &&& ClauseHeader.vivifyBit) := by
  unfold scProm promoteClause
  split
  · split
    · rfl
    · show (t.arena.setGlue R _).word0 R &&& _ = _
      unfold Arena.setGlue; rw [word0_setWord0 _ _ _ hb0, viv_setGlue]
  · rfl

/-- Marking a clause as shrunken keeps its vivification flag. -/
theorem lgS6_viv (t : Solver) (R : Ref) (n : Nat) (hb0 : base R < t.arena.words.size) :
    ((t.lgS6 R n).arena.word0 R &&& ClauseHeader.vivifyBit) = (t.arena.word0 R &&& ClauseHeader.vivifyBit) := by
  unfold lgS6
  split
  · show ((t.arena.setShrunken R true).setLit R (n - 1) INVALID_LIT).word0 R &&& _ = _
    rw [word0_setLit]
    show (t.arena.setWord0 R (t.arena.word0 R ||| ClauseHeader.shrunkenBit)).word0 R &&& _ = _
    rw [word0_setWord0 _ _ _ hb0]; exact viv_setShrunken _
  · rfl

/-- The arena after shrinking a clause in place to the literals `kept`. -/
theorem scArena_spec {u : Solver} (hlay : u.arena.Layout) {c : Ref}
    (hR : c ∈ u.arena.chain 0 u.arena.sizeWards)
    (hvalid : ∀ k, k < (u.arena.size c).toNat → u.arena.lit c k ≠ INVALID_LIT)
    {kept : Array Lit} (hlt : kept.size < (u.arena.size c).toNat) {P : Solver}
    (hP : scArena u c kept (u.arena.size c).toNat = P) :
    P = { u with arena := P.arena } ∧
    P.arena.Layout ∧ P.arena.chain 0 P.arena.sizeWards = u.arena.chain 0 u.arena.sizeWards ∧
    (∀ x ∈ u.arena.chain 0 u.arena.sizeWards, x ≠ c → P.arena.word0 x = u.arena.word0 x ∧
      P.arena.size x = u.arena.size x ∧ P.arena.litsL x = u.arena.litsL x ∧ P.arena.searched x = u.arena.searched x) ∧
    P.arena.garbage c = u.arena.garbage c ∧ P.arena.redundant c = u.arena.redundant c ∧
    P.arena.litsL c = kept.toList ∧ P.arena.searched c = 2 ∧ P.arena.vivify c = u.arena.vivify c ∧
    P.arena.reason c = u.arena.reason c := by
  have hl := hlay
  have hbnd := hl.mem_bounds hR
  have hfit := fits_ext' u.arena c
  have hsle := size_le_ext u.arena c
  have hws := hl.mult4
  have hpos : litPos c (u.arena.ext c) ≤ u.arena.words.size := by unfold litPos base; omega
  have hb2 : base c + 2 < u.arena.words.size := by unfold litPos base at *; omega
  have hN : litPos c (u.arena.size c).toNat ≤ u.arena.words.size := by unfold litPos at *; omega
  unfold scArena at hP
  -- the literals
  obtain ⟨d1, w1, sz1, se1, l1⟩ := setLitFold_spec u.arena c (fun i => kept[i]!) (u.arena.size c).toNat hN
    kept.size (by omega)
  generalize hs1 : ({ u with arena := (List.range kept.size).foldl (fun a i => a.setLit c i kept[i]!) u.arena } : Solver) = s1 at hP
  have e1a : s1.arena = (List.range kept.size).foldl (fun a i => a.setLit c i kept[i]!) u.arena := by rw [← hs1]
  rw [← e1a] at d1 w1 sz1 se1 l1
  have e1 : s1 = { u with arena := s1.arena } := by rw [← hs1]
  have hsz1 : s1.arena.words.size = u.arena.words.size := d1.size
  -- the size
  have e2a : (vlS6 s1 c kept.size).arena = s1.arena.setSize c (UInt32.ofNat kept.size) := rfl
  have e2 : vlS6 s1 c kept.size = { s1 with arena := (vlS6 s1 c kept.size).arena } := rfl
  generalize vlS6 s1 c kept.size = s2 at hP e2a e2
  have d2 : Diff s1.arena s2.arena c (u.arena.size c).toNat := by rw [e2a]; exact Diff.setSize _ _ _ _
  have sz2 : (s2.arena.size c).toNat = kept.size := by
    rw [e2a, size_setSize _ _ _ (by rw [hsz1]; exact hb2)]
    have := UInt32.toNat_lt (u.arena.size c)
    exact UInt32.toNat_ofNat_of_lt (show kept.size < 2 ^ 32 by omega)
  have w2 : s2.arena.word0 c = s1.arena.word0 c := by rw [e2a, word0_setSize]
  have l2 : ∀ k, s2.arena.lit c k = s1.arena.lit c k := fun k => by rw [e2a, lit_setSize]
  have hsz2 : s2.arena.words.size = u.arena.words.size := by rw [d2.size, hsz1]
  -- the searched position
  have e3a : (vlS8 s2 c).arena = s2.arena.setSearched c 2 := rfl
  have e3 : vlS8 s2 c = { s2 with arena := (vlS8 s2 c).arena } := rfl
  generalize vlS8 s2 c = s3 at hP e3a e3
  have d3 : Diff s2.arena s3.arena c (u.arena.size c).toNat := by rw [e3a]; exact Diff.setSearched _ _ _ _
  have sz3 : s3.arena.size c = s2.arena.size c := by rw [e3a, size_setSearched]
  have se3 : s3.arena.searched c = 2 := by
    rw [e3a, searched_setSearched _ _ _ (by rw [hsz2]; unfold base at *; omega)]
  have w3 : s3.arena.word0 c = s2.arena.word0 c := by rw [e3a, word0_setSearched]
  have l3 : ∀ k, s3.arena.lit c k = s2.arena.lit c k := fun k => by rw [e3a, lit_setSearched]
  have hsz3 : s3.arena.words.size = u.arena.words.size := by rw [d3.size, hsz2]
  -- the promotion
  obtain ⟨d4, sz4, se4, gr4, sh4, l4, e4⟩ := scProm_spec s3 c kept.size (u.arena.size c).toNat
    (by rw [hsz3]; unfold litPos base at *; omega)
  have v4 := scProm_viv s3 c kept.size (by rw [hsz3]; unfold litPos base at *; omega)
  generalize scProm s3 c kept.size = s4 at hP d4 sz4 se4 gr4 sh4 l4 e4 v4
  have hsz4 : s4.arena.words.size = u.arena.words.size := by rw [d4.size, hsz3]
  have hsh4 : s4.arena.shrunken c = u.arena.shrunken c := by
    rw [sh4]; unfold Arena.shrunken Arena.flag; rw [w3, w2, w1]
  -- the terminator
  obtain ⟨d5, sz5, se5, sh5, gr5, l5, i5, k5, -⟩ := lgS6_spec s4 c (u.arena.size c).toNat (by omega)
    (by rw [hsz4]; unfold litPos base at *; omega) (by rw [hsz4]; unfold litPos at *; omega)
  rw [hsh4] at i5 k5
  have e5 := lgS6_eq s4 c (u.arena.size c).toNat
  have v5 := lgS6_viv s4 c (u.arena.size c).toNat (by rw [hsz4]; unfold litPos base at *; omega)
  subst hP
  generalize lgS6 s4 c (u.arena.size c).toNat = P at d5 sz5 se5 sh5 gr5 l5 i5 k5 e5 v5 ⊢
  -- the final arena
  have dtot : Diff u.arena P.arena c (u.arena.size c).toNat := d1.trans (d2.trans (d3.trans (d4.trans d5)))
  have hszP : P.arena.words.size = u.arena.words.size := dtot.size
  have szP : (P.arena.size c).toNat = kept.size := by rw [sz5, sz4, sz3]; exact sz2
  have seP : P.arena.searched c = 2 := by rw [se5, se4, se3]
  have shP : P.arena.shrunken c = true := sh5
  have grP : (P.arena.word0 c &&& grMask) = (u.arena.word0 c &&& grMask) := by
    rw [gr5, gr4, w3, w2, w1]
  have lP1 : ∀ k, k < (u.arena.size c).toNat - 1 →
      P.arena.lit c k = if k < kept.size then kept[k]! else u.arena.lit c k :=
    fun k hk => by rw [l5 k hk, l4, l3, l2, l1]
  have htail : ∀ k, (u.arena.size c).toNat ≤ k → k + 1 < u.arena.ext c → u.arena.shrunken c = true →
      u.arena.lit c k ≠ INVALID_LIT := by
    intro k hk1 hk2 hsh
    have he : u.arena.ext c = actualWards.go u.arena (litPos c 0 + (u.arena.size c).toNat)
        (u.arena.words.size - (litPos c 0 + (u.arena.size c).toNat)) - litPos c 0 := by
      unfold ext; rw [ite_eq_left hsh]
    have hge := go_ge u.arena (u.arena.words.size - (litPos c 0 + (u.arena.size c).toNat))
      (litPos c 0 + (u.arena.size c).toNat)
    exact (go_spec u.arena (u.arena.words.size - (litPos c 0 + (u.arena.size c).toNat))
      (litPos c 0 + (u.arena.size c).toNat)).1 (litPos c k) (by unfold litPos; omega)
      (by unfold litPos at *; omega)
  have hTs := hl.termOK hR
  have hshs : ∀ k, (u.arena.size c).toNat ≤ k + 1 → k + 1 < u.arena.ext c → u.arena.shrunken c = true := by
    intro k h1 h2
    cases e : u.arena.shrunken c
    · rw [ext_of_not_shrunken _ _ e] at h2; omega
    · rfl
  have hE : P.arena.ext c = u.arena.ext c ∧ P.arena.TermOK c := by
    apply ext_shrunk shP
    · rw [szP]; omega
    · rw [hszP]; unfold litPos at *; omega
    · intro k hk1 hk2
      rw [szP] at hk1
      by_cases hkn : k < (u.arena.size c).toNat
      · by_cases hk1' : k < (u.arena.size c).toNat - 1
        · rw [lP1 k hk1', ite_eq_right (by omega)]; exact hvalid k hkn
        · have hkn1 : k = (u.arena.size c).toNat - 1 := by omega
          rw [hkn1, k5 (hshs k (by omega) (by omega)), l4, l3, l2, l1, ite_eq_right (by omega)]
          exact hvalid _ (by omega)
      · unfold Arena.lit; rw [dtot.out _ (Or.inr (by unfold litPos; omega))]
        exact htail k (by omega) (by omega) (hshs k (by omega) (by omega))
    · cases e : u.arena.shrunken c
      · rw [ext_of_not_shrunken _ _ e, i5 e]
      · obtain ⟨t1, _, t3⟩ := hTs e
        unfold Arena.lit; rw [dtot.out _ (Or.inr (by unfold litPos; omega))]; exact t3
  obtain ⟨b1, _, b3, b4⟩ := shrink_layout hl hR hszP (dtot.outEq hsle) hE.1 hE.2
  obtain ⟨gg, gr⟩ := gr_flags grP
  have hlits : P.arena.litsL c = kept.toList := by
    apply List.ext_getElem
    · rw [length_litsL, szP]; simp
    · intro k h1 h2
      rw [getElem_litsL]
      have hk : k < kept.size := by rw [length_litsL, szP] at h1; exact h1
      rw [lP1 k (by omega), ite_eq_left hk, getElem!_pos kept k hk]; simp
  refine ⟨?_, b1, b3, fun x hx hne => ?_, gg, gr, hlits, seP, ?_, gr_reason grP⟩
  · rw [e5, e4, e3, e2, e1]
  · obtain ⟨a1, a2, a3, a4, _, _⟩ := b4 x hx hne
    exact ⟨a1, a2, a3, a4⟩
  · unfold Arena.vivify Arena.flag; rw [v5, v4, w3, w2, w1]


/-! ### Permuting the literals of clauses -/

/-- `b` has the clauses of `a` with their literals permuted (and the same key flags). -/
structure APerm (a b : Arena) : Prop where
  layout : b.Layout
  chain : b.chain 0 b.sizeWards = a.chain 0 a.sizeWards
  word0 : ∀ x ∈ a.chain 0 a.sizeWards, (b.word0 x &&& keyMask) = (a.word0 x &&& keyMask)
  size : ∀ x ∈ a.chain 0 a.sizeWards, b.size x = a.size x
  searched : ∀ x ∈ a.chain 0 a.sizeWards, b.searched x = a.searched x
  perm : ∀ x ∈ a.chain 0 a.sizeWards, (b.litsL x).Perm (a.litsL x)
  reason : ∀ x ∈ a.chain 0 a.sizeWards, b.reason x = a.reason x

theorem APerm.refl {a : Arena} (hl : a.Layout) : APerm a a :=
  ⟨hl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => List.Perm.refl _, fun _ _ => rfl⟩

theorem APerm.trans {a b c : Arena} (h1 : APerm a b) (h2 : APerm b c) : APerm a c := by
  have hm : ∀ x ∈ a.chain 0 a.sizeWards, x ∈ b.chain 0 b.sizeWards := fun x hx => by rw [h1.chain]; exact hx
  exact ⟨h2.layout, h2.chain.trans h1.chain, fun x hx => (h2.word0 x (hm x hx)).trans (h1.word0 x hx),
    fun x hx => (h2.size x (hm x hx)).trans (h1.size x hx), fun x hx => (h2.searched x (hm x hx)).trans (h1.searched x hx),
    fun x hx => (h2.perm x (hm x hx)).trans (h1.perm x hx),
    fun x hx => (h2.reason x (hm x hx)).trans (h1.reason x hx)⟩

theorem litsL_eq_range' (a : Arena) (c : Ref) :
    a.litsL c = (List.range' (litPos c 0) (a.size c).toNat).map a.words.get! := by
  unfold litsL
  rw [List.range'_eq_map_range, List.map_map]
  apply List.map_congr_left; intro k _
  show a.words.get! (litPos c k) = a.words.get! (litPos c 0 + k)
  unfold litPos; simp only [Nat.add_zero]

/-- Sorting the literals of a clause in the arena permutes them. -/
theorem sortClause_aperm {a : Arena} (hl : a.Layout) (counts : Array UInt32) {c : Ref}
    (hc : c ∈ a.chain 0 a.sizeWards) : APerm a (sortClauseByCounts a counts c) := by
  have hbnd := hl.mem_bounds hc
  have hfit := fits_ext' a c
  have hsle := size_le_ext a c
  have hws := hl.mult4
  have hhi : litPos c 0 + (a.size c).toNat ≤ a.words.size := by unfold litPos base at *; omega
  obtain ⟨hf, hp⟩ := Sorting.sortU32Range_seg (moreOccurrences counts) a.words (litPos c 0) (litPos c 0 + (a.size c).toNat)
    hhi (by omega)
  generalize hb : sortClauseByCounts a counts c = b
  have hbw : b.words = Sorting.sortU32Range (moreOccurrences counts) a.words (litPos c 0)
      (litPos c 0 + (a.size c).toNat) := by rw [← hb]; rfl
  rw [← hbw] at hf hp
  have hsz : b.words.size = a.words.size := hf.1
  have hout : ∀ j, (j < litPos c 0 ∨ litPos c 0 + (a.size c).toNat ≤ j) → b.words.get! j = a.words.get! j :=
    fun j hj => hf.2 j hj
  have h0 : b.word0 c = a.word0 c := hout _ (Or.inl (by unfold litPos base; omega))
  have h1 : b.searched c = a.searched c := hout _ (Or.inl (by unfold litPos base; omega))
  have h2 : b.size c = a.size c := hout _ (Or.inl (by unfold litPos base; omega))
  obtain ⟨he, hT⟩ := ext_congr (a := a) (b := b) (x := c) (by unfold Arena.shrunken Arena.flag; rw [h0]) h2
    (hl.termOK hc) (fun j hj _ => hout _ (Or.inr (by unfold litPos at *; omega)))
  have hout' : OutEq a b c := by
    intro j hj
    apply hout j
    rcases hj with hj | hj
    · exact Or.inl (by unfold litPos base at *; omega)
    · exact Or.inr (by unfold litPos at *; omega)
  obtain ⟨b1, _, b3, b4⟩ := shrink_layout hl hc hsz hout' he hT
  refine ⟨b1, b3, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases e : x = c
    · rw [e, h0]
    · rw [(b4 x hx e).1]
  · by_cases e : x = c
    · rw [e]; exact h2
    · exact (b4 x hx e).2.1
  · by_cases e : x = c
    · rw [e]; exact h1
    · exact (b4 x hx e).2.2.2.1
  · by_cases e : x = c
    · rw [e, litsL_eq_range', litsL_eq_range', h2]
      have := hp; rw [show litPos c 0 + (a.size c).toNat - litPos c 0 = (a.size c).toNat by omega] at this
      exact this
    · rw [(b4 x hx e).2.2.1]
  · by_cases e : x = c
    · rw [e]; exact flag_eq_of_word0 h0 _
    · exact flag_eq_of_word0 (b4 x hx e).1 _

/-- Permuting the literals of clauses keeps the invariant of a round without large watches. -/
theorem NW.arenaPerm {Φ : (Nat → Bool) → Prop} {S t : Solver} (h : NW Φ S t) {A : Arena} (hA : APerm t.arena A) :
    NW Φ S { t with arena := A } := by
  have hrefs : ({ t with arena := A } : Solver).refsL = t.refsL := hA.chain
  have hgar : ∀ r ∈ t.refsL, A.garbage r = t.arena.garbage r := fun r hr =>
    flag_of_key (hA.word0 r hr) (Or.inl rfl)
  have hred : ∀ r ∈ t.refsL, A.redundant r = t.arena.redundant r := fun r hr =>
    flag_of_key (hA.word0 r hr) (Or.inr (Or.inl rfl))
  have hlive : ∀ r, ({ t with arena := A } : Solver).LiveRef r ↔ t.LiveRef r := by
    intro r; unfold LiveRef; rw [hrefs]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← hgar r h1]; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [hgar r h1]; exact h2⟩
  have hperm : ∀ r, t.LiveRef r → (({ t with arena := A } : Solver).clauseL r).Perm (t.clauseL r) :=
    fun r hr => hA.perm r hr.1
  have hbin : ∀ a b, ({ t with arena := A } : Solver).BinWatched a b ↔ t.BinWatched a b := fun _ _ => Iff.rfl
  have hInDB : ∀ c, ({ t with arena := A } : Solver).InDB c →
      (∃ r, t.LiveRef r ∧ c = A.litsL r) ∨ (∃ a b, t.BinWatched a b ∧ c = [a, b]) := by
    intro c hc'
    rcases (inDB_iff _ _).mp hc' with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact Or.inl ⟨r, (hlive r).mp hr, rfl⟩
    · exact Or.inr ⟨a, b, hab, rfl⟩
  refine ⟨core_congr (t := ({ t with arena := A } : Solver)) (v := t) rfl rfl h.core,
    levelOK_congr (t := ({ t with arena := A } : Solver)) (s := t) rfl rfl rfl rfl h.levelOK, hA.layout, h.roots,
    h.rsizes, fun c hc' => ?_, h.level, h.trail, h.prop, h.unfl,
    h.words, fun l b r hm => ?_, h.bin, h.delayed, h.watchesSize, h.varsBound, h.binCnt, fun r hr => ?_,
    fun r hr => ?_, h.binRoot, h.clean, h.clauseEmpty, h.levelsEmpty, h.shrinkEmpty, h.incons, h.watching, h.imp, h.marks,
    LLOK.congr (t := ({ t with arena := A } : Solver)) (s := t) rfl hrefs h.ll, ?_, h.cont.trans ?_, h.high, ?_, h.anaEmpty,
    h.cap.mono (SzMono.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl⟩
  rotate_right
  · have hLS : LiveSub t ({ t with arena := A } : Solver) :=
      fun r hr => ⟨(hlive r).mp hr, hred r ((hlive r).mp hr).1⟩
    exact ⟨h.x.li.mono (s := t) rfl hLS, h.x.fr.mono (s := t) rfl hLS (fun x hx => by rw [hrefs]; exact hx),
      fun r hr => (h.x.taut r ((hlive r).mp hr)).perm (hperm r ((hlive r).mp hr)), fun a b hab => h.x.btaut a b hab,
      h.x.rclr.mono (fun r hr => ⟨(hlive r).mp hr, hA.reason r ((hlive r).mp hr).1⟩)⟩
  · rcases hInDB c hc' with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact (h.db _ (Or.inl ⟨r, hr, rfl⟩)).perm (fun x hx => (hperm r hr).symm.subset hx)
    · exact h.db _ (Or.inr ⟨a, b, hab, rfl⟩)
  · obtain ⟨k1, k2⟩ := h.large l b r hm
    exact ⟨by rw [hrefs]; exact k1, by show A.garbage r = true; rw [hgar r k1]; exact k2⟩
  · have hr' := (hlive r).mp hr
    obtain ⟨l1, l2, l3⟩ := h.live r hr'
    refine ⟨by show 3 ≤ (A.size r).toNat; rw [hA.size r hr'.1]; exact l1, (hperm r hr').nodup_iff.mpr l2,
      fun x hx => l3 x ((hperm r hr').subset hx)⟩
  · have hr' := (hlive r).mp hr
    rcases h.nonFalse r hr' with ⟨x, hx, hxt⟩ | ⟨x, hx, y, hy, hxy, hnx, hny⟩
    · exact Or.inl ⟨x, (hperm r hr').symm.subset hx, hxt⟩
    · exact Or.inr ⟨x, (hperm r hr').symm.subset hx, y, (hperm r hr').symm.subset hy, hxy, hnx, hny⟩
  · refine h.act.of_mem rfl rfl rfl rfl rfl rfl rfl rfl (fun c hc' x hx => Or.inl ?_)
    rcases hInDB c hc' with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact ⟨t.clauseL r, Or.inl ⟨r, hr, rfl⟩, (hperm r hr).subset hx⟩
    · exact ⟨[a, b], Or.inr ⟨a, b, hab, rfl⟩, hx⟩
  · refine IMono.cont ⟨IrrMono.mk' (fun d hd => Or.inr ?_) (fun l hl => hl), IMap.of_flg rfl⟩
      (core_congr (t := ({ t with arena := A } : Solver)) (v := t) rfl rfl h.core)
    rcases hd with ⟨r, hr, hrr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact ⟨A.litsL r, Or.inl ⟨r, (hlive r).mpr hr, by show A.redundant r = false; rw [hred r hr.1]; exact hrr, rfl⟩,
        fun x hx => (hperm r hr).subset hx⟩
    · exact ⟨[a, b], Or.inr ⟨a, b, hab, rfl⟩, fun _ h => h⟩


theorem APerm.of_same {a b : Arena} (h : Arena.Same a b) (hl : a.Layout)
    (hr : ∀ x ∈ a.chain 0 a.sizeWards, b.reason x = a.reason x) : APerm a b :=
  ⟨h.layout hl, h.chain, h.key, h.size, h.searched, fun x hx => by rw [h.lits x hx], hr⟩

theorem sortFold_aperm (counts : Array UInt32) : ∀ (L : List Ref) (a : Arena), a.Layout →
    (∀ c ∈ L, c ∈ a.chain 0 a.sizeWards) → APerm a (L.foldl (fun a c => sortClauseByCounts a counts c) a) := by
  intro L
  induction L with
  | nil => intro a hl _; exact APerm.refl hl
  | cons c L ih =>
    intro a hl hL
    have h1 := sortClause_aperm hl counts (hL c (List.mem_cons_self ..))
    exact h1.trans (ih _ h1.layout (fun x hx => by rw [h1.chain]; exact hL x (List.mem_cons_of_mem _ hx)))

/-- Sorting the candidates and their literals. -/
theorem sort_spec {Φ : (Nat → Bool) → Prop} {S s : Solver} (h : NW Φ S s) (v : Vivifier)
    (hsch : ∀ c ∈ v.schedule.toList, c ∈ s.refsL) :
    NW Φ S (s.sortVivificationCandidates v).1 ∧ (s.sortVivificationCandidates v).1.refsL = s.refsL ∧
    (s.sortVivificationCandidates v).1.notPorted = s.notPorted ∧
    ∀ c ∈ (s.sortVivificationCandidates v).2.schedule.toList, c ∈ s.refsL := by
  unfold sortVivificationCandidates
  split
  · have hA := sortFold_aperm v.counts v.schedule.toList s.arena h.layout hsch
    rw [Array.foldl_toList] at hA
    exact ⟨h.arenaPerm hA, hA.chain, rfl, fun c hc => hsch c ((Sorting.sortArray_perm _ _).subset hc)⟩
  · refine ⟨h, rfl, rfl, fun c hc => ?_⟩
    simp only [Array.toList_map, List.mem_map] at hc
    obtain ⟨cr, hcr, rfl⟩ := hc
    have h0 : ∀ x ∈ (v.schedule.map (initCountref s.arena v.counts)).toList, x.ref ∈ s.refsL := by
      intro x hx
      simp only [Array.toList_map, List.mem_map] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      exact hsch c hc
    exact Radix.radixSortArray32_forall _ _ (Radix.radixSortArray32_forall _ _
      (Radix.radixSortArray32_forall _ _ h0)) cr hcr

end Solver
end LeanKissat
