import LeanKissat.Proofs.CompactP
import LeanKissat.Proofs.RedRewatch
import LeanKissat.Proofs.RedMove
import LeanKissat.Proofs.BpftNoConf

/-!
# `reduce`: the non-compacting garbage collection (`kissat_sparse_collect`)
-/

namespace LeanKissat
namespace Solver
open Arena

/-! ### Flushing -/

theorem flush_entries (u : Solver) (start : Ref) (hv : u.vars.toNat < 2 ^ 30)
    (hw : ∀ l, WordsOK (u.watchesOf l).data.toList) :
    let w := u.flushAllWatchedClauses start
    stripW w = stripW u ∧ w.watches.size = u.watches.size ∧ (∀ l, WordsOK (w.watchesOf l).data.toList) ∧
    ∀ l, w.entries l = if (IDX l).toNat < u.vars.toNat then
      (u.entries l).filter (flushKeep u (u.fixedValue l) start) else u.entries l := by
  intro w
  obtain ⟨h1, h2, h3⟩ := flushAll_spec u start hv hw
  have hwf : ∀ l, ∀ e ∈ (u.entries l).filter (flushKeep u (u.fixedValue l) start), e.WF :=
    fun l e he => parse_wf _ e (List.mem_filter.mp he).1
  refine ⟨h1, h2, fun l => ?_, fun l => ?_⟩
  · rw [h3 l]; split
    · exact (parse_encode _ (hwf l)).2
    · exact hw l
  · unfold entries; rw [h3 l]; split
    · exact (parse_encode _ (hwf l)).1
    · rfl

theorem count_bin_flush (u : Solver) (fa : Value) (start : Ref) (b : Lit) : ∀ L : List WEntry,
    (L.filter (flushKeep u fa start)).count (.bin b) =
      if (!(vTrue fa || vTrue (u.fixedValue b))) = true then L.count (.bin b) else 0
  | [] => by simp
  | e :: L => by
    have ih := count_bin_flush u fa start b L
    cases e with
    | bin o =>
      by_cases ho : o = b
      · subst ho
        by_cases hk : (!(vTrue fa || vTrue (u.fixedValue o))) = true
        · rw [List.filter_cons_of_pos (by simpa [flushKeep] using hk), List.count_cons_self, ih, ite_eq_left hk,
            ite_eq_left hk, List.count_cons_self]
        · rw [List.filter_cons_of_neg (by simpa [flushKeep] using hk), ih, ite_eq_right hk, ite_eq_right hk]
      · have hne : WEntry.bin o ≠ WEntry.bin b := fun e => ho (by cases e; rfl)
        rw [List.count_cons_of_ne hne]
        by_cases hk : flushKeep u fa start (.bin o) = true
        · rw [List.filter_cons_of_pos hk, List.count_cons_of_ne hne, ih]
        · rw [List.filter_cons_of_neg hk, ih]
    | large x r =>
      have hne : WEntry.large x r ≠ WEntry.bin b := fun e => by cases e
      rw [List.count_cons_of_ne hne]
      by_cases hk : flushKeep u fa start (.large x r) = true
      · rw [List.filter_cons_of_pos hk, List.count_cons_of_ne hne, ih]
      · rw [List.filter_cons_of_neg hk, ih]

theorem count_bin_invalid {u : Solver} (hW : u.WatchStruct) {l : Lit} (hl : ¬ u.ValidLit l) (y : Lit) :
    (u.entries l).count (.bin y) = 0 :=
  List.count_eq_zero.mpr (fun hm => hl (hW.bin l y hm).2.1)

theorem flush_bsym {u w : Solver} {start : Ref} (hW : u.WatchStruct)
    (h4 : ∀ l, w.entries l = if (IDX l).toNat < u.vars.toNat then
      (u.entries l).filter (flushKeep u (u.fixedValue l) start) else u.entries l) :
    ∀ a b, (w.entries a).count (.bin b) = (w.entries b).count (.bin a) := by
  intro a b
  rw [h4 a, h4 b]
  by_cases ha : u.ValidLit a <;> by_cases hb : u.ValidLit b
  · have ha' : (IDX a).toNat < u.vars.toNat := ha
    have hb' : (IDX b).toNat < u.vars.toNat := hb
    rw [ite_eq_left ha', ite_eq_left hb', count_bin_flush, count_bin_flush, hW.binCnt a b, Bool.or_comm]
  · have ha' : (IDX a).toNat < u.vars.toNat := ha
    have hb' : ¬ (IDX b).toNat < u.vars.toNat := hb
    rw [ite_eq_left ha', ite_eq_right hb', count_bin_flush, count_bin_invalid hW hb, hW.binCnt a b,
      count_bin_invalid hW hb]
    split <;> rfl
  · have hb' : (IDX b).toNat < u.vars.toNat := hb
    have ha' : ¬ (IDX a).toNat < u.vars.toNat := ha
    rw [ite_eq_right ha', ite_eq_left hb', count_bin_flush, count_bin_invalid hW ha, ← hW.binCnt a b,
      count_bin_invalid hW ha]
    split <;> rfl
  · have ha' : ¬ (IDX a).toNat < u.vars.toNat := ha
    have hb' : ¬ (IDX b).toNat < u.vars.toNat := hb
    rw [ite_eq_right ha', ite_eq_right hb']; exact hW.binCnt a b

/-- The reduce precondition of the garbage collection. -/
structure ColPre (Φ : (Nat → Bool) → Prop) (u : Solver) (start : Ref) (P Q : List Ref) : Prop where
  sinv : SInv Φ u
  invS : ∀ c, u.InDB c → u.InvS c
  prop : u.propagate = u.trailL.length
  lp : LayoutTo u.arena 0 start.toNat P
  refs : u.refsL = P ++ Q
  lq : LayoutTo u.arena start u.arena.sizeWards Q
  rb : ∀ l, u.IsTrue l → 0 < u.lvl l → u.binOf l = false → u.reasonOf l ≠ DECISION_REASON →
    start ≤ u.reasonOf l → u.arena.reason (u.reasonOf l) = true
  empty : ∀ l, ¬ (IDX l).toNat < u.vars.toNat → u.entries l = []
  /-- the trail is flushed (`kissat_mark_reason_clauses` asserts `!solver->unflushed`) -/
  uf : u.asg.unflushed = 0
  /-- a marked clause is the reason of a true literal: `kissat_mark_reason_clauses` marks the reasons
    from `start` on, and no other clause is marked (`RClr`) -/
  rbr : ∀ r ∈ Q, u.arena.garbage r = false → u.arena.reason r = true →
    ∃ l, u.IsTrue l ∧ 0 < u.lvl l ∧ u.binOf l = false ∧ u.reasonOf l = r
  /-- the clauses before `start` are not marked -/
  rbP : ∀ r ∈ P, u.arena.garbage r = false → u.arena.reason r = false

theorem fixedValue_not_true {s : Solver} {l : Lit} (h : s.IsTrue l ∧ 0 < s.lvl l ∨ s.IsFalse l) :
    vTrue (s.fixedValue l) = false := by
  unfold fixedValue
  rcases h with ⟨_, hl⟩ | hf
  · have : s.level' l ≠ 0 := by intro e; unfold lvl at hl; unfold level' at e; rw [e] at hl; simp at hl
    dsimp only; split
    · rfl
    · rw [ite_eq_left (by simpa using this)]; rfl
  · unfold IsFalse at hf
    dsimp only; simp only [value, hf]
    split
    · rfl
    · split <;> rfl

/-- The fields of the flushed state. -/
theorem stripW_fields {s t : Solver} (h : stripW t = stripW s) : t.arena = s.arena ∧ t.asg = s.asg ∧
    t.vars = s.vars ∧ t.delayed = s.delayed ∧ t.options = s.options := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg Solver.arena h; exact this
  · have := congrArg Solver.asg h; exact this
  · have := congrArg Solver.vars h; exact this
  · have := congrArg Solver.delayed h; exact this
  · have := congrArg Solver.options h; exact this

theorem rootT_iff {u : Solver} (x : Lit) : u.rootT x = true ↔ u.IsTrue x ∧ u.lvl x = 0 := by
  unfold rootT lvl level'
  rw [isTrue_iff_vTrue]
  simp only [Bool.and_eq_true, beq_iff_eq, value]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; rfl⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, UInt32.toNat_inj.mp (by simpa using h2)⟩

theorem exists_three {α : Type} : ∀ (L : List α), 3 ≤ L.length → ∃ a b c R, L = a :: b :: c :: R
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | a :: b :: c :: R, _ => ⟨a, b, c, R, rfl⟩

/-- A large clause satisfying the watch invariant on a flushed trail is satisfied at the root level
  or keeps both watches: a watch false at the root is propagated, so the root closure (`rootWatch`)
  gives a literal true at the root. -/
theorem two_of_watch {u : Solver} (hc : u.Core) (hupos : ∀ l ∈ u.trailL, 0 < u.lvl l) {r : Ref}
    (h3 : 3 ≤ (u.arena.size r).toNat) (hI : u.InvS (u.clauseL r)) :
    SatW u r ∨ 2 ≤ (filt u r).length := by
  have hlen : (u.clauseL r).length = (u.arena.size r).toNat := by unfold clauseL; simp
  obtain ⟨w0, w1, x, rest, hcl⟩ := exists_three (u.clauseL r) (by rw [hlen]; exact h3)
  have hroot : ∀ w, (w = w0 ∨ w = w1) → u.rootF w = true → SatW u r := by
    intro w hw hrf
    obtain ⟨hwf, hwl⟩ := (rootF_iff w).mp hrf
    have hnt : NOT w ∉ u.trailL := by
      intro hm; have := hupos _ hm; rw [hc.lvlVar] at this; omega
    have hPF : u.PropFalseAt u.propagate w 0 := ⟨hwf, Or.inr ⟨hnt, hwl, rfl⟩⟩
    obtain ⟨t, ht, htt, htl⟩ := InvSAt.rootWatch hI hcl hw hPF hwl
    exact ⟨t, ht, (rootT_iff t).mpr ⟨htt, by omega⟩⟩
  by_cases h0 : u.rootF w0 = true
  · exact Or.inl (hroot w0 (Or.inl rfl) h0)
  by_cases h1 : u.rootF w1 = true
  · exact Or.inl (hroot w1 (Or.inr rfl) h1)
  right
  have h0' : u.rootF w0 = false := by simpa using h0
  have h1' : u.rootF w1 = false := by simpa using h1
  have hf : (w0 :: w1 :: x :: rest).filter (fun x => !u.rootF x) =
      w0 :: w1 :: (x :: rest).filter (fun x => !u.rootF x) := by
    simp [List.filter_cons, h0', h1']
  unfold filt; rw [hcl, hf]; simp only [List.length_cons]; omega

theorem swPre_of {Φ : (Nat → Bool) → Prop} {u : Solver} {start : Ref} {P Q : List Ref} (h : ColPre Φ u start P Q) :
    SwPre (u.flushAllWatchedClauses start) start Q := by
  have hW := h.sinv.ws
  obtain ⟨f1, f2, f3, f4⟩ := flush_entries u start hW.varsBound hW.words
  generalize u.flushAllWatchedClauses start = w at f1 f2 f3 f4 ⊢
  obtain ⟨e1, e2, e3, _, _⟩ := stripW_fields f1
  have hlive : ∀ r, w.LiveRef r ↔ u.LiveRef r := by intro r; simp [LiveRef, refsL, e1]
  have hcl : ∀ r, w.clauseL r = u.clauseL r := by intro r; simp [clauseL, e1]
  have hT : ∀ l, w.IsTrue l ↔ u.IsTrue l := by intro l; simp [IsTrue, e2]
  have hL : ∀ l, w.lvl l = u.lvl l := by intro l; simp [lvl, e2]
  have hRo : ∀ l, w.reasonOf l = u.reasonOf l := by intro l; simp [reasonOf, reasonIdx, e2]
  have hBo : ∀ l, w.binOf l = u.binOf l := by intro l; simp [binOf, isBinaryReason, abit, abits, e2]
  have hRS := h.sinv.rsizes
  refine ⟨by rw [e1]; exact h.sinv.layout, by rw [e1]; exact h.lq, fun r hr hg => ?_, fun l ht hl => ?_,
    fun l ht hl hb hd hs => ?_, core_congr e2 e3 h.sinv.core, f3, by rw [f2, e3]; exact hW.watchesSize,
    by rw [e3]; exact hW.varsBound, by rw [e3, e2]; exact ⟨hRS.1, hRS.2.1⟩,
    ⟨P, by rw [e1]; exact h.lp, by unfold refsL; rw [e1]; exact h.refs⟩,
    fun l hl => by rw [hL]; exact flushed_lvl_pos hRS h.uf l (by simpa [trailL, e2] using hl),
    fun r hr hg => ?_, fun r hr hg => ?_⟩
  · rw [e1] at hg
    have hl : u.LiveRef r := ⟨by rw [h.refs]; simp [hr], hg⟩
    obtain ⟨_, hnd, _, _, _, _, hv⟩ := hW.live r hl
    rw [hcl]
    exact ⟨fun x hx => by unfold ValidLit; rw [e3]; exact hv x hx, hnd⟩
  · rw [hT] at ht; rw [hL] at hl
    have hR := h.sinv.reasons l ht hl
    unfold ReasonAt at hR ⊢
    rw [hRo, hBo]
    rcases hR with h1 | ⟨h1, h3⟩ | ⟨h1, h2, h3, h4, h6⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h1, binAnte_congr e2 h3⟩)
    · exact Or.inr (Or.inr ⟨h1, (hlive _).mpr h2, by rw [hcl]; exact h3,
        fun x hx hne => (ante_congr e2).mpr (h4 x (by rw [← hcl]; exact hx) hne),
        tight_congr e2 (fun x hx => by rw [hcl]; exact hx) h6⟩)
  · rw [hT] at ht; rw [hL] at hl; rw [hBo] at hb; rw [hRo] at hd hs ⊢; rw [e1]
    exact h.rb l ht hl hb hd hs
  · rw [e1] at hg
    have hl : u.LiveRef r := ⟨by rw [h.refs]; simp [hr], hg⟩
    obtain ⟨h3, _⟩ := hW.live r hl
    have hrF : ∀ x, w.rootF x = u.rootF x := by intro x; simp only [rootF, value, level', e2]
    have hrT : ∀ x, w.rootT x = u.rootT x := by intro x; simp only [rootT, value, level', e2]
    rcases two_of_watch h.sinv.core (flushed_lvl_pos hRS h.uf) h3 (h.invS _ (Or.inl ⟨r, hl, rfl⟩)) with hs | hs
    · obtain ⟨x, hx, hxt⟩ := hs
      exact Or.inl ⟨x, by rw [hcl]; exact hx, by rw [hrT]; exact hxt⟩
    · right; unfold filt; rw [hcl]; simp only [hrF]; exact hs
  · rw [e1] at hg ⊢
    intro hrb
    obtain ⟨l, h1, h2, h3, h4⟩ := h.rbr r hr hg hrb
    exact ⟨l, (hT l).mpr h1, by rw [hL]; exact h2, by rw [hBo]; exact h3, by rw [hRo]; exact h4⟩

/-! ### The state after the collection -/

/-- The garbage collected state `f` described in terms of the state `u` before it. -/
structure CollOut (u : Solver) (start : Ref) (P Q N : List Ref) (f : Solver) : Prop where
  lay : f.arena.Layout
  refs : f.refsL = P ++ N
  lnew : LayoutTo f.arena start f.arena.sizeWards N
  pv : ∀ x ∈ P, f.arena.word0 x = u.arena.word0 x ∧ f.arena.size x = u.arena.size x ∧
    f.arena.searched x = u.arena.searched x ∧ f.arena.litsL x = u.arena.litsL x
  nv : ∀ n ∈ N, ∃ o ∈ Q, u.arena.garbage o = false ∧ (f.arena.litsL n).Perm (filt u o) ∧
    f.arena.redundant n = u.arena.redundant o ∧ f.arena.garbage n = false ∧ f.arena.searched n = 2 ∧
    3 ≤ (f.arena.size n).toNat ∧
    ((∃ x ∈ filt u o, vNeg (u.asg.values.get! x.toNat) = false) →
      vNeg (u.asg.values.get! (f.arena.lit n 0).toNat) = false) ∧
    SortL u.asg (f.arena.litsL n)
  old : ∀ o ∈ Q, u.arena.garbage o = false → SatW u o ∨
    (∃ a b, filt u o = [a, b] ∧ f.BinWatched a b ∧ f.BinWatched b a) ∨
    (∃ n ∈ N, (f.arena.litsL n).Perm (filt u o) ∧ f.arena.redundant n = u.arena.redundant o)
  ent : ∀ l, ∃ (B : List Lit) (E : List WEntry), f.entries l = (if (IDX l).toNat < u.vars.toNat then
      (u.entries l).filter (flushKeep u (u.fixedValue l) start) else u.entries l) ++ B.map WEntry.bin ++ E ∧
    (∀ e ∈ E, ∃ n ∈ N, (e = .large (f.arena.lit n 1) n ∧ l = f.arena.lit n 0) ∨
      (e = .large (f.arena.lit n 0) n ∧ l = f.arena.lit n 1)) ∧
    (∀ r, countRef r E = if r ∈ N then (if l = f.arena.lit r 0 then 1 else 0) + (if l = f.arena.lit r 1 then 1 else 0)
      else 0)
  binNew : ∀ a b, f.BinWatched a b →
    (WEntry.bin b ∈ u.entries a ∧ (IDX a).toNat < u.vars.toNat ∧ flushKeep u (u.fixedValue a) start (.bin b) = true) ∨
    (f.BinWatched b a ∧ ∃ o ∈ Q, u.arena.garbage o = false ∧ (filt u o = [a, b] ∨ filt u o = [b, a]))
  words : ∀ l, WordsOK (f.watchesOf l).data.toList
  wsz : f.watches.size = u.watches.size
  asg : f.asg = { u.asg with aReason := f.asg.aReason, aBits := f.asg.aBits }
  rsz : f.asg.aReason.size = u.asg.aReason.size ∧ f.asg.aBits.size = u.asg.aBits.size
  bits : ∀ i b, AnaBit b → f.abit i b = u.abit i b
  reasons : ∀ l, u.IsTrue l → 0 < u.lvl l → f.ReasonAt l
  binR : ∀ l, u.IsTrue l → 0 < u.lvl l → f.binOf l = true →
    (u.binOf l = true ∧ f.reasonOf l = u.reasonOf l) ∨ f.BinWatched l (f.reasonOf l)
  vars : f.vars = u.vars
  delayed : f.delayed = u.delayed
  level : f.level = u.level
  frameTrail : f.frameTrail = u.frameTrail
  frameDecision : f.frameDecision = u.frameDecision
  propagate : f.propagate = u.propagate
  clause : f.clause = u.clause
  flg : Flg f = Flg u
  marks : f.marks = u.marks
  llReset : f.lastLearned = #[INVALID_REF, INVALID_REF, INVALID_REF, INVALID_REF]
  act : actF f.flags = actF u.flags
  fx : fxS f.flags = fxS u.flags
  fq : f.queue = u.queue ∧ f.scores = u.scores ∧ f.stable = u.stable
  units : f.units = u.units
  shr : ∀ n ∈ N, f.arena.shrunken n = false
  bcnt : ∀ a b, (f.entries a).count (.bin b) = (f.entries b).count (.bin a)
  liv : ∀ n ∈ N, f.arena.redundant n = false → f.lastIrredundant ≠ INVALID_REF ∧ n ≤ f.lastIrredundant
  lip : f.lastIrredundant ≠ INVALID_REF →
    ∀ x, u.LiveRef x → u.arena.redundant x = false → x < start → x ≤ f.lastIrredundant
  frv : ∀ n ∈ N, f.arena.redundant n = true → f.firstReducible ≠ INVALID_REF ∧ f.firstReducible ≤ n
  frb : f.firstReducible = INVALID_REF ∨ f.firstReducible ∈ N
  /-- the decision reasons after the collection were decision reasons before -/
  dec : ∀ l, u.IsTrue l → 0 < u.lvl l → f.binOf l = false → f.reasonOf l = DECISION_REASON →
    u.binOf l = false ∧ u.reasonOf l = DECISION_REASON
  frameUsed : f.frameUsed = u.frameUsed
  levels : f.levels = u.levels
  shrinkable : f.shrinkable = u.shrinkable
  analyzed : f.analyzed = u.analyzed
  /-- the moved clauses are not marked (`update_large_reason`) -/
  rbN : ∀ n ∈ N, f.arena.reason n = false
  size : f.size = u.size

theorem _root_.LeanKissat.Arena.LayoutTo.congr_hdr {a b : Arena} : ∀ {r : Ref} {e : Nat} {refs : List Ref}, LayoutTo a r e refs →
    (∀ x ∈ refs, a.word0 x = b.word0 x ∧ a.size x = b.size x ∧ a.shrunken x = false) → LayoutTo b r e refs := by
  intro r e refs
  induction refs generalizing r with
  | nil => intro h _; exact h
  | cons r' rs ih =>
    intro h hq
    obtain ⟨rfl, hlt, _, hnext, hrest⟩ := h
    obtain ⟨e0, e2, hsh⟩ := hq r' (List.mem_cons_self ..)
    have hn := nextClause_eq e0 e2 hsh
    have hshb : b.shrunken r' = false := by unfold shrunken; rw [← flag_eq_of_word0 e0]; exact hsh
    refine ⟨rfl, hlt, termOK_of_not_shrunken _ _ hshb, by rw [← hn, hnext, ext_of_not_shrunken _ _ hsh,
      ext_of_not_shrunken _ _ hshb, e2], ?_⟩
    rw [← hn]
    exact ih hrest (fun x hx => hq x (List.mem_cons_of_mem _ hx))

theorem flg_stripRW (t : Solver) : Flg (stripRW t) = Flg t := rfl
theorem flg_stripT (t : Solver) : Flg (stripT t) = Flg t := rfl
theorem flg_stripW (t : Solver) : Flg (stripW t) = Flg t := rfl

/-- Frame fields along a strip equality. -/
structure SFields (f u : Solver) : Prop where
  vars : f.vars = u.vars
  delayed : f.delayed = u.delayed
  level : f.level = u.level
  frameTrail : f.frameTrail = u.frameTrail
  propagate : f.propagate = u.propagate
  clause : f.clause = u.clause
  flg : Flg f = Flg u
  marks : f.marks = u.marks
  queue : f.queue = u.queue
  scores : f.scores = u.scores
  stable : f.stable = u.stable
  units : f.units = u.units
  frameDecision : f.frameDecision = u.frameDecision
  frameUsed : f.frameUsed = u.frameUsed
  levels : f.levels = u.levels
  shrinkable : f.shrinkable = u.shrinkable
  analyzed : f.analyzed = u.analyzed

theorem SFields.trans {a b c : Solver} (h1 : SFields a b) (h2 : SFields b c) : SFields a c :=
  ⟨h1.vars.trans h2.vars, h1.delayed.trans h2.delayed, h1.level.trans h2.level, h1.frameTrail.trans h2.frameTrail,
    h1.propagate.trans h2.propagate, h1.clause.trans h2.clause, h1.flg.trans h2.flg, h1.marks.trans h2.marks,
    h1.queue.trans h2.queue, h1.scores.trans h2.scores, h1.stable.trans h2.stable, h1.units.trans h2.units,
    h1.frameDecision.trans h2.frameDecision, h1.frameUsed.trans h2.frameUsed, h1.levels.trans h2.levels, h1.shrinkable.trans h2.shrinkable, h1.analyzed.trans h2.analyzed⟩

theorem sfields_RW {f t : Solver} (h : stripRW f = stripRW t) : SFields f t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg Solver.vars h; exact this
  · have := congrArg Solver.delayed h; exact this
  · have := congrArg Solver.level h; exact this
  · have := congrArg Solver.frameTrail h; exact this
  · have := congrArg Solver.propagate h; exact this
  · have := congrArg Solver.clause h; exact this
  · rw [← flg_stripRW f, ← flg_stripRW t, h]
  · have := congrArg Solver.marks h; exact this
  · have := congrArg Solver.queue h; exact this
  · have := congrArg Solver.scores h; exact this
  · have := congrArg Solver.stable h; exact this
  · have := congrArg Solver.units h; exact this
  · have := congrArg Solver.frameDecision h; exact this
  · have := congrArg Solver.frameUsed h; exact this
  · have := congrArg Solver.levels h; exact this
  · have := congrArg Solver.shrinkable h; exact this
  · have := congrArg Solver.analyzed h; exact this

theorem sfields_T {f t : Solver} (h : stripT f = stripT t) : SFields f t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg Solver.vars h; exact this
  · have := congrArg Solver.delayed h; exact this
  · have := congrArg Solver.level h; exact this
  · have := congrArg Solver.frameTrail h; exact this
  · have := congrArg Solver.propagate h; exact this
  · have := congrArg Solver.clause h; exact this
  · rw [← flg_stripT f, ← flg_stripT t, h]
  · have := congrArg Solver.marks h; exact this
  · have := congrArg Solver.queue h; exact this
  · have := congrArg Solver.scores h; exact this
  · have := congrArg Solver.stable h; exact this
  · have := congrArg Solver.units h; exact this
  · have := congrArg Solver.frameDecision h; exact this
  · have := congrArg Solver.frameUsed h; exact this
  · have := congrArg Solver.levels h; exact this
  · have := congrArg Solver.shrinkable h; exact this
  · have := congrArg Solver.analyzed h; exact this

theorem sfields_W {f t : Solver} (h : stripW f = stripW t) : SFields f t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg Solver.vars h; exact this
  · have := congrArg Solver.delayed h; exact this
  · have := congrArg Solver.level h; exact this
  · have := congrArg Solver.frameTrail h; exact this
  · have := congrArg Solver.propagate h; exact this
  · have := congrArg Solver.clause h; exact this
  · rw [← flg_stripW f, ← flg_stripW t, h]
  · have := congrArg Solver.marks h; exact this
  · have := congrArg Solver.queue h; exact this
  · have := congrArg Solver.scores h; exact this
  · have := congrArg Solver.stable h; exact this
  · have := congrArg Solver.units h; exact this
  · have := congrArg Solver.frameDecision h; exact this
  · have := congrArg Solver.frameUsed h; exact this
  · have := congrArg Solver.levels h; exact this
  · have := congrArg Solver.shrinkable h; exact this
  · have := congrArg Solver.analyzed h; exact this

theorem filt_congr {w u : Solver} (ha : w.arena = u.arena) (hs : w.asg = u.asg) (o : Ref) : filt w o = filt u o := by
  unfold filt clauseL rootF value level'; rw [ha, hs]

theorem satW_congr {w u : Solver} (ha : w.arena = u.arena) (hs : w.asg = u.asg) (o : Ref) : SatW w o ↔ SatW u o := by
  unfold SatW rootT clauseL value level'; rw [ha, hs]

theorem countRef_filter_keep (u : Solver) (fv : Value) (start r : Ref) : ∀ (L : List WEntry),
    countRef r (L.filter (flushKeep u fv start)) = if r < start then countRef r L else 0 := by
  intro L
  induction L with
  | nil => simp [countRef]
  | cons e L ih =>
    cases e with
    | bin o =>
      by_cases hk : flushKeep u fv start (.bin o) = true
      · rw [List.filter_cons_of_pos hk]; simp only [countRef]; exact ih
      · rw [List.filter_cons_of_neg hk]; simp only [countRef]; exact ih
    | large b r' =>
      by_cases hk : flushKeep u fv start (.large b r') = true
      · rw [List.filter_cons_of_pos hk]; simp only [countRef]; rw [ih]
        simp only [flushKeep, decide_eq_true_eq] at hk
        by_cases e : r' = r
        · subst e; simp [hk]
        · simp [e]
      · rw [List.filter_cons_of_neg hk]; simp only [countRef]; rw [ih]
        simp only [flushKeep, decide_eq_true_eq] at hk
        by_cases e : r' = r
        · subst e; simp [hk]
        · simp [e]

theorem countRef_map_bin (r : Ref) : ∀ (B : List Lit), countRef r (B.map WEntry.bin) = 0 := by
  intro B; induction B with
  | nil => rfl
  | cons x B ih => simp only [List.map_cons, countRef]; exact ih

theorem lit_eq_of_litsL {a b : Arena} {r : Ref} (hs : a.size r = b.size r) (hl : a.litsL r = b.litsL r) {k : Nat}
    (hk : k < (a.size r).toNat) : a.lit r k = b.lit r k := by
  have h1 : k < (a.litsL r).length := by rw [length_litsL]; exact hk
  have h2 : k < (b.litsL r).length := by rw [length_litsL, ← hs]; exact hk
  have := getElem_litsL a r k h1
  have := getElem_litsL b r k h2
  rw [← getElem_litsL a r k h1, ← getElem_litsL b r k h2]
  simp [hl]

theorem asg_view {t u : Solver} (h : t.asg = { u.asg with aReason := t.asg.aReason, aBits := t.asg.aBits }) :
    t.asg.values = u.asg.values ∧ t.asg.aLevel = u.asg.aLevel ∧ t.asg.trail = u.asg.trail ∧
    t.asg.unassigned = u.asg.unassigned := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [h]

theorem ante_view {t u : Solver} (h : t.asg = { u.asg with aReason := t.asg.aReason, aBits := t.asg.aBits })
    {l x : Lit} : t.Ante l x ↔ u.Ante l x := by
  obtain ⟨h1, h2, h3, _⟩ := asg_view h
  simp [Ante, Before, IsFalse, lvl, trailL, h1, h2, h3]

theorem collOut_of {Φ : (Nat → Bool) → Prop} {u : Solver} {start : Ref} {P Q N : List Ref} {t f : Solver}
    (h : ColPre Φ u start P Q) (hO : SwOut (u.flushAllWatchedClauses start) start Q t N)
    (hK : SwOK (u.flushAllWatchedClauses start) start t N)
    (hR : RWI t start f N []) (hll : t.lastLearned = #[INVALID_REF, INVALID_REF, INVALID_REF, INVALID_REF]) :
    CollOut u start P Q N f := by
  have hW := h.sinv.ws
  obtain ⟨f1, f2, f3, f4⟩ := flush_entries u start hW.varsBound hW.words
  have hp := swPre_of h
  have hfA : actF (u.flushAllWatchedClauses start).flags = actF u.flags := actF_flushAllLoop _ _ _ _
  have hfX : fxS (u.flushAllWatchedClauses start).flags = fxS u.flags := fxS_flushAllLoop _ _ _ _
  generalize u.flushAllWatchedClauses start = w at f1 f2 f3 f4 hO hp hfA hfX hK
  obtain ⟨e1, e2, e3, _, _⟩ := stripW_fields f1
  have hFt : f.asg = t.asg := by have := congrArg Solver.asg hR.frame; exact this
  have hSF : SFields f u := (sfields_RW hR.frame).trans ((sfields_T hO.frame).trans (sfields_W f1))
  obtain ⟨P', hP'w, hRw, hRt, hPt⟩ := hO.chain
  have hPP : P' = P := by
    have h1 : w.refsL = P ++ Q := by unfold refsL; rw [e1]; exact h.refs
    rw [h1] at hRw; exact (List.append_cancel_right hRw).symm
  subst hPP
  -- the arena
  have hfli : f.lastIrredundant = t.lastIrredundant := by have := congrArg Solver.lastIrredundant hR.frame; exact this
  have hffr : f.firstReducible = t.firstReducible := by have := congrArg Solver.firstReducible hR.frame; exact this
  have hfred : ∀ n ∈ N, f.arena.redundant n = t.arena.redundant n := fun n hn => by
    unfold Arena.redundant; exact flag_eq_of_word0 (hR.done n (by simp [hn])).1 _
  have hfsz : f.arena.words.size = t.arena.words.size := hR.wsize
  have hfsw : f.arena.sizeWards = t.arena.sizeWards := by unfold sizeWards; rw [hfsz]
  have hPf : LayoutTo f.arena 0 start.toNat P' := hPt.congr (hR.pre.symm.mono (Nat.le_refl _) (Nat.le_refl _))
  have hNf : LayoutTo f.arena start f.arena.sizeWards N := by
    rw [hfsw]
    exact hO.lnew.congr_hdr (fun x hx => ⟨(hR.done x (by simp [hx])).1.symm, (hR.done x (by simp [hx])).2.1.symm, hO.shr x hx⟩)
  have hall : LayoutTo f.arena 0 f.arena.sizeWards (P' ++ N) := hPf.append hNf
  have hch : f.arena.chain 0 f.arena.sizeWards = P' ++ N := hall.chain_eq _ (by
    have := hall.length_le; simp at this ⊢; omega)
  have hlay : f.arena.Layout := ⟨by rw [hch]; exact layoutFrom_iff.mpr hall,
    by rw [hfsz, hfsw]; exact hO.lay.mult4, by rw [hfsw]; exact hO.lay.bound⟩
  -- views of the old prefix
  have hpv : ∀ x ∈ P', f.arena.word0 x = u.arena.word0 x ∧ f.arena.size x = u.arena.size x ∧
      f.arena.searched x = u.arena.searched x ∧ f.arena.litsL x = u.arena.litsL x := by
    intro x hx
    obtain ⟨_, bt, _⟩ := hPt.mem_bounds x hx
    obtain ⟨_, bw, _⟩ := hP'w.mem_bounds x hx
    have := wardsOfClause_mono (size_le_ext t.arena x)
    have := wardsOfClause_mono (size_le_ext w.arena x)
    obtain ⟨a0, a1, a2, a3⟩ := clause_eq_of_eqOn (a := t.arena) (b := f.arena) (x := x)
      (hR.pre.symm.mono (Nat.zero_le _) (by omega))
    obtain ⟨b0, b1, b2, b3⟩ := clause_eq_of_eqOn (a := w.arena) (b := t.arena) (x := x)
      (hO.pre.symm.mono (Nat.zero_le _) (by omega))
    rw [e1] at b0 b1 b2 b3
    exact ⟨(b0.trans a0).symm, (b2.trans a2).symm, (b1.trans a1).symm, (b3.trans a3).symm⟩
  have hTf : ∀ l, ∃ E, f.entries l = t.entries l ++ E ∧ ∀ e ∈ E, ∃ b r, e = .large b r := by
    intro l
    obtain ⟨E, hE, hmem, _⟩ := hR.ent l
    exact ⟨E, hE, fun e he => by obtain ⟨n, _, h1 | h1⟩ := hmem e he <;> exact ⟨_, _, h1.1⟩⟩
  have hBf : ∀ a b, t.BinWatched a b → f.BinWatched a b := by
    intro a b hab; obtain ⟨E, hE, _⟩ := hTf a; unfold BinWatched; rw [hE]; exact List.mem_append_left _ hab
  have hBt : ∀ a b, w.BinWatched a b → t.BinWatched a b := by
    intro a b hab; obtain ⟨B, hB⟩ := hO.ent a; unfold BinWatched; rw [hB]
    exact List.mem_append_left _ hab
  have hfilt := filt_congr e1 e2
  have htv : t.asg.values = u.asg.values := by rw [(asg_view hO.asg).1, e2]
  have hfasg : f.asg = { u.asg with aReason := f.asg.aReason, aBits := f.asg.aBits } := by
    rw [hFt]; have := hO.asg; rw [e2] at this; exact this
  have hfu : f.asg.values = u.asg.values := (asg_view hfasg).1
  have hactF : actF f.flags = actF u.flags := by
    have e1 : f.flags = t.flags := by have := congrArg Solver.flags hR.frame; exact this
    have e2 : t.flags = w.flags := by have := congrArg Solver.flags hO.frame; exact this
    rw [e1, e2, hfA]
  have hfxF : fxS f.flags = fxS u.flags := by
    have e1 : f.flags = t.flags := by have := congrArg Solver.flags hR.frame; exact this
    have e2 : t.flags = w.flags := by have := congrArg Solver.flags hO.frame; exact this
    rw [e1, e2, hfX]
  have hbcnt : ∀ a b, (f.entries a).count (.bin b) = (f.entries b).count (.bin a) := by
    have hfT : ∀ l y, (f.entries l).count (.bin y) = (t.entries l).count (.bin y) := by
      intro l y
      obtain ⟨E, hE, hEl⟩ := hTf l
      rw [hE, List.count_append]
      have : E.count (.bin y) = 0 :=
        List.count_eq_zero.mpr (fun hm => by obtain ⟨b, r, e⟩ := hEl _ hm; cases e)
      omega
    have hw := flush_bsym hW f4
    intro a b
    rw [hfT, hfT]
    have h1 := hO.bsym a b
    have h2 := hw a b
    omega
  have hdecF : ∀ l, u.IsTrue l → 0 < u.lvl l → f.binOf l = false → f.reasonOf l = DECISION_REASON →
      u.binOf l = false ∧ u.reasonOf l = DECISION_REASON := by
    intro l ht hl hb hr
    have hTw : w.IsTrue l := by unfold IsTrue; rw [e2]; exact ht
    have hLw : 0 < w.lvl l := by unfold lvl; rw [e2]; exact hl
    have hRS := hO.reasons l hTw hLw
    have eR : f.reasonOf l = t.reasonOf l := by unfold reasonOf reasonIdx; rw [hFt]
    have eB : f.binOf l = t.binOf l := by unfold binOf isBinaryReason abit abits; rw [hFt]
    have eRw : w.reasonOf l = u.reasonOf l := by unfold reasonOf reasonIdx; rw [e2]
    have eBw : w.binOf l = u.binOf l := by unfold binOf isBinaryReason abit abits; rw [e2]
    rw [eR] at hr; rw [eB] at hb
    unfold RS at hRS
    split at hRS
    · exfalso
      rcases hRS with ⟨h1, _⟩ | ⟨_, n, hn, h2, _⟩ | ⟨h1, _⟩
      · simp at h1
      · rw [h2] at hr
        have hLN : f.LiveRef n := by
          obtain ⟨_, _, _, _, _, hgar, _, _⟩ := hO.newCl n hn
          obtain ⟨d0, _⟩ := hR.done n (by simp [hn])
          exact ⟨by unfold refsL; rw [hch]; simp [hn], by unfold garbage; rw [flag_eq_of_word0 d0]; exact hgar⟩
        exact liveRef_ne_decision hlay hLN hr
      · rw [h1] at hb; simp at hb
    · obtain ⟨h1, h2⟩ := hRS
      exact ⟨by rw [← eBw, ← h2]; exact hb, by rw [← eRw, ← h1]; exact hr⟩
  refine ⟨hlay, hch, hNf, hpv, ?_, ?_, ?_, ?_, hR.words, by rw [hR.wsz, hO.wsz, f2], hfasg,
    by rw [hFt, hO.rsz.1, hO.rsz.2, e2]; exact ⟨rfl, rfl⟩, fun i b hb => ?_, ?_, ?_, hSF.vars, hSF.delayed,
    hSF.level, hSF.frameTrail, hSF.frameDecision, hSF.propagate, hSF.clause, hSF.flg, hSF.marks,
    by rw [← hll]; have := congrArg Solver.lastLearned hR.frame; exact this, hactF, hfxF,
    ⟨hSF.queue, hSF.scores, hSF.stable⟩, hSF.units,
    fun n hn => by unfold Arena.shrunken; rw [flag_eq_of_word0 (hR.done n hn).1]; exact hO.shr n hn, hbcnt,
    fun n hn hnr => ?_, fun hv x hx hxr hxs => ?_, fun n hn hnr => ?_, ?_, hdecF, hSF.frameUsed, hSF.levels, hSF.shrinkable, hSF.analyzed,
    fun n hn => by unfold Arena.reason; rw [flag_eq_of_word0 (hR.done n (by simp [hn])).1]; exact hO.rb n hn,
    (show f.size = t.size by have := congrArg Solver.size hR.frame; exact this).trans
      ((show t.size = w.size by have := congrArg Solver.size hO.frame; exact this).trans
        (show w.size = u.size by have := congrArg Solver.size f1; exact this))⟩
  rotate_right 4
  · rw [hfli]; rw [hfred n hn] at hnr; exact hK.liv n hn hnr
  · rw [hfli] at hv ⊢
    exact hK.lip hv x (by unfold LiveRef refsL at hx ⊢; rw [e1]; exact hx) (by rw [e1]; exact hxr) hxs
  · rw [hffr]; rw [hfred n hn] at hnr; exact hK.frv n hn hnr
  · rw [hffr]; exact hK.frb
  · -- new clauses
    intro n hn
    obtain ⟨o, ho, g, hlit, hred, hgar, hsea, hsz⟩ := hO.newCl n hn
    obtain ⟨d0, d1, d2, d3, d4, d5⟩ := hR.done n (by simp [hn])
    refine ⟨o, ho, by rw [← e1]; exact g, by rw [← hfilt, ← hlit]; exact d3, ?_, ?_, d2, by rw [d1]; exact hsz, ?_,
      d5.congr htv.symm (by rw [(asg_view hO.asg).2.1, e2]) (by rw [hO.asg, e2])⟩
    · unfold redundant; rw [flag_eq_of_word0 d0]; rw [← e1]; exact hred
    · unfold garbage; rw [flag_eq_of_word0 d0]; exact hgar
    · intro hx
      rw [← htv]; apply d4
      rw [hlit, hfilt, htv]; exact hx
  · -- old clauses
    intro o ho g
    rcases hO.oldCl o ho (by rw [e1]; exact g) with h1 | ⟨a, b, h1, h2, h3⟩ | ⟨n, hn, h1, h2⟩
    · exact Or.inl ((satW_congr e1 e2 o).mp h1)
    · exact Or.inr (Or.inl ⟨a, b, by rw [← hfilt]; exact h1, hBf _ _ h2, hBf _ _ h3⟩)
    · obtain ⟨d0, _, _, d3, _⟩ := hR.done n (by simp [hn])
      refine Or.inr (Or.inr ⟨n, hn, by rw [← hfilt, ← h1]; exact d3, ?_⟩)
      unfold redundant; rw [flag_eq_of_word0 d0, ← e1]; exact h2
  · -- watch lists
    intro l
    obtain ⟨E, hE, hmem, hcnt⟩ := hR.ent l
    obtain ⟨B, hB⟩ := hO.ent l
    refine ⟨B, E, ?_, fun e he => ?_, fun r => ?_⟩
    · rw [hE, hB, f4 l]
    · obtain ⟨n, hn, h1⟩ := hmem e he; exact ⟨n, by simpa using hn, h1⟩
    · exact hcnt r
  · -- binary watches
    intro a b hab
    obtain ⟨E, hE, hlarge⟩ := hTf a
    have hab' : t.BinWatched a b := by
      unfold BinWatched at hab; rw [hE] at hab
      rcases List.mem_append.mp hab with h1 | h1
      · exact h1
      · obtain ⟨_, _, e⟩ := hlarge _ h1; cases e
    rcases hO.binNew a b hab' with h1 | ⟨h2, o, ho, g, h3⟩
    · left
      unfold BinWatched at h1; rw [f4 a] at h1
      split at h1
      · rename_i hv; exact ⟨(List.mem_filter.mp h1).1, hv, (List.mem_filter.mp h1).2⟩
      · rename_i hv; rw [h.empty a hv] at h1; simp at h1
    · exact Or.inr ⟨hBf _ _ h2, o, ho, by rw [← e1]; exact g, by rw [← hfilt]; exact h3⟩
  · -- analysis bits
    have : f.abit i b = t.abit i b := by unfold abit abits; rw [hFt]
    rw [this, hO.bits i b hb]; unfold abit abits; rw [e2]
  · -- reasons
    intro l ht hl
    have hTw : w.IsTrue l := by unfold IsTrue; rw [e2]; exact ht
    have hLw : 0 < w.lvl l := by unfold lvl; rw [e2]; exact hl
    have hRw := hp.reasons l hTw hLw
    have hRS := hO.reasons l hTw hLw
    have eR : f.reasonOf l = t.reasonOf l := by unfold reasonOf reasonIdx; rw [hFt]
    have eB : f.binOf l = t.binOf l := by unfold binOf isBinaryReason abit abits; rw [hFt]
    have hAft : ∀ x, f.Ante l x ↔ w.Ante l x := by
      intro x
      have h1 : f.asg = { w.asg with aReason := f.asg.aReason, aBits := f.asg.aBits } := by
        rw [hFt]; exact hO.asg
      exact ante_view h1
    have hLiveN : ∀ n ∈ N, f.LiveRef n := by
      intro n hn
      obtain ⟨o, ho, g, hlit, hred, hgar, hsea, hsz⟩ := hO.newCl n hn
      obtain ⟨d0, _⟩ := hR.done n (by simp [hn])
      refine ⟨by unfold refsL; rw [hch]; simp [hn], ?_⟩
      unfold garbage; rw [flag_eq_of_word0 d0]; exact hgar
    unfold RS at hRS
    split at hRS
    · rename_i hc
      rcases hRw with ⟨_, hd⟩ | ⟨hb1, _⟩ | ⟨_, hlive, hlin, hante, htw⟩
      · exact absurd hd hc.2.1
      · rw [hc.1] at hb1; simp at hb1
      have hfl : f.lvl = w.lvl := by
        funext x; unfold lvl
        have h1' : f.asg = { w.asg with aReason := f.asg.aReason, aBits := f.asg.aBits } := by
          rw [hFt]; exact hO.asg
        rw [h1']
      rcases hRS with ⟨h1, _⟩ | ⟨h1, n, hn, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩
      · simp at h1
      · -- moved large reason
        obtain ⟨_, _, _, d3, _⟩ := hR.done n (by simp [hn])
        have hperm : (f.arena.litsL n).Perm (filt w (w.reasonOf l)) := by rw [← h3]; exact d3
        unfold ReasonAt
        rw [eR, eB, h2]
        refine Or.inr (Or.inr ⟨h1, hLiveN n hn, ?_, fun x hx hne => ?_, ?_⟩)
        · -- rewatching sorted the only non-false literal `l` to the front
          have hlf : l ∈ filt w (w.reasonOf l) := by
            unfold filt
            apply List.mem_filter.mpr ⟨List.mem_of_mem_take hlin, ?_⟩
            have : w.rootF l = false := by
              unfold rootF; have := (hp.core.valCons l).2
              have hf : ¬ w.IsFalse l := fun hf => this ⟨hTw, hf⟩
              rw [isFalse_iff_vFalse] at hf
              simp only [value]; simp [hf]
            simp [this]
          obtain ⟨_, d1', _, _, d5, -⟩ := hR.done n (by simp [hn])
          obtain ⟨_, _, _, h3', _, _, _, hsz3⟩ := hO.newCl n hn
          have hwv : w.asg.values = u.asg.values := by rw [e2]
          have hTv : w.asg.values.get! l.toNat = VAL_TRUE := hTw
          have h0 := d5 ⟨l, by rw [h3]; exact hlf, by rw [htv, ← hwv, hTv]; decide⟩
          have hsz2 : 2 ≤ (f.arena.size n).toNat := by rw [d1']; omega
          have hm0 : f.arena.lit n 0 ∈ w.clauseL (w.reasonOf l) :=
            filt_sub (hperm.subset (lit_mem_litsL _ _ _ (by omega)))
          have e0 : f.arena.lit n 0 = l := by
            apply Classical.byContradiction; intro hne
            have hF : w.asg.values.get! (f.arena.lit n 0).toNat = VAL_FALSE := (hante _ hm0 hne).1
            rw [htv, ← hwv, hF] at h0; exact absurd h0 (by decide)
          exact (mem_take2 hsz2).mpr (Or.inl e0.symm)
        · have hx' : x ∈ filt w (w.reasonOf l) := hperm.subset hx
          exact (hAft x).mpr (hante x (filt_sub hx') hne)
        · -- the literal of `l`'s level is above the root, so it is kept
          obtain ⟨z, hz, hzne, hzl⟩ := htw
          refine ⟨z, hperm.symm.subset (mem_filt_of_lvl hz (by rw [hzl]; exact hLw)), hzne, ?_⟩
          rw [hfl]; exact hzl
      · -- binary reason
        unfold ReasonAt
        rw [eR, eB]
        have hA := hante _ (filt_sub h3) h4
        exact Or.inr (Or.inl ⟨h1, (hAft _).mpr hA, by rw [hfl]; exact lvl_pos_of_filt h3 hA.1, by rw [hfl]; exact h5⟩)
    · rename_i hc
      obtain ⟨h1, h2⟩ := hRS
      unfold ReasonAt
      rw [eR, eB, h1, h2]
      have hfl : f.lvl = w.lvl := by
        funext x; unfold lvl
        have h1' : f.asg = { w.asg with aReason := f.asg.aReason, aBits := f.asg.aBits } := by
          rw [hFt]; exact hO.asg
        rw [h1']
      rcases hRw with hd | ⟨hb1, hb3⟩ | ⟨hb1, hlive, hlin, hante, htw⟩
      · exact Or.inl hd
      · exact Or.inr (Or.inl ⟨hb1, (hAft _).mpr hb3.1, by rw [hfl]; exact hb3.2.1, by rw [hfl]; exact hb3.2.2⟩)
      · -- an old large reason before `start`
        have hwr : w.refsL = P' ++ Q := by unfold refsL; rw [e1]; exact h.refs
        have hmem := hlive.1; rw [hwr] at hmem
        have hbd : (w.reasonOf l).toNat < 2 ^ 31 := by
          have := (hp.lay.mem_bounds (show w.reasonOf l ∈ w.arena.chain 0 w.arena.sizeWards from hlive.1))
          have := hp.lay.bound; have := wardsOfClause_pos (w.arena.ext (w.reasonOf l)); omega
        have hdec : w.reasonOf l ≠ DECISION_REASON := by
          intro e; rw [e] at hbd; simp [DECISION_REASON] at hbd
        have hlt : ¬ start ≤ w.reasonOf l := fun hs => hc ⟨hb1, hdec, hs⟩
        have hP : w.reasonOf l ∈ P' := by
          rcases List.mem_append.mp hmem with h1 | h1
          · exact h1
          · exfalso; apply hlt
            have := (h.lq.mem_bounds _ h1).1
            rw [UInt32.le_iff_toNat_le]; exact this
        obtain ⟨v0, _, _, v3⟩ := hpv _ hP
        have hcl : f.clauseL (w.reasonOf l) = w.clauseL (w.reasonOf l) := by
          show f.arena.litsL _ = w.arena.litsL _; rw [v3, e1]
        refine Or.inr (Or.inr ⟨hb1, ⟨by unfold refsL; rw [hch]; simp [hP], ?_⟩, by rw [hcl]; exact hlin,
          fun x hx hne => (hAft x).mpr (hante x (by rw [← hcl]; exact hx) hne),
          tight_of_lvl (fun x => by rw [hfl]) (fun x hx => by rw [hcl]; exact hx) htw⟩)
        have := hlive.2
        unfold garbage at this ⊢; rw [flag_eq_of_word0 v0, ← e1]; exact this

  · -- binary reasons
    intro l ht hl hb
    have hTw : w.IsTrue l := by unfold IsTrue; rw [e2]; exact ht
    have hLw : 0 < w.lvl l := by unfold lvl; rw [e2]; exact hl
    have hRS := hO.reasons l hTw hLw
    have eR : f.reasonOf l = t.reasonOf l := by unfold reasonOf reasonIdx; rw [hFt]
    have eB : f.binOf l = t.binOf l := by unfold binOf isBinaryReason abit abits; rw [hFt]
    have eRw : w.reasonOf l = u.reasonOf l := by unfold reasonOf reasonIdx; rw [e2]
    have eBw : w.binOf l = u.binOf l := by unfold binOf isBinaryReason abit abits; rw [e2]
    rw [eB] at hb
    unfold RS at hRS
    split at hRS
    · rcases hRS with ⟨_, _, h1⟩ | ⟨h1, _⟩ | ⟨_, h2, _, _⟩
      · rw [h1] at hb; simp at hb
      · rw [h1] at hb; simp at hb
      · right; rw [eR]; exact hBf _ _ h2
    · obtain ⟨h1, h2⟩ := hRS
      left
      exact ⟨by rw [← eBw, ← h2]; exact hb, by rw [eR, h1, eRw]⟩

/-! ### The invariants after the collection -/

section Final
variable {Φ : (Nat → Bool) → Prop} {u : Solver} {start : Ref} {P Q N : List Ref} {f : Solver}

theorem CollOut.P_lt (h : ColPre Φ u start P Q) {x : Ref} (hx : x ∈ P) : x.toNat < start.toNat := by
  have := (h.lp.mem_bounds x hx).2.1
  have := wardsOfClause_pos (u.arena.ext x)
  omega

theorem CollOut.N_ge (hC : CollOut u start P Q N f) {x : Ref} (hx : x ∈ N) : start.toNat ≤ x.toNat :=
  (hC.lnew.mem_bounds x hx).1

theorem CollOut.liveP (hC : CollOut u start P Q N f) (h : ColPre Φ u start P Q) {r : Ref} (hr : r ∈ P) :
    (f.LiveRef r ↔ u.LiveRef r) ∧ f.clauseL r = u.clauseL r ∧
    (2 ≤ (u.arena.size r).toNat → f.lit0 r = u.lit0 r ∧ f.lit1 r = u.lit1 r) ∧
    f.arena.size r = u.arena.size r ∧ f.arena.searched r = u.arena.searched r ∧
    f.arena.redundant r = u.arena.redundant r := by
  obtain ⟨v0, v1, v2, v3⟩ := hC.pv r hr
  have hg : f.arena.garbage r = u.arena.garbage r := by unfold garbage; rw [flag_eq_of_word0 v0]
  have hmf : r ∈ f.refsL := by rw [hC.refs]; simp [hr]
  have hmu : r ∈ u.refsL := by rw [h.refs]; simp [hr]
  refine ⟨⟨fun hl => ⟨hmu, by rw [← hg]; exact hl.2⟩, fun hl => ⟨hmf, by rw [hg]; exact hl.2⟩⟩, v3,
    fun h2 => ⟨lit_eq_of_litsL v1 v3 (by rw [v1]; omega), lit_eq_of_litsL v1 v3 (by rw [v1]; omega)⟩, v1, v2,
    by unfold redundant; rw [flag_eq_of_word0 v0]⟩

theorem filt_nodup {u : Solver} {o : Ref} (h : (u.clauseL o).Nodup) : (filt u o).Nodup := h.filter _

theorem CollOut.liveN (hC : CollOut u start P Q N f) (h : ColPre Φ u start P Q) {n : Ref} (hn : n ∈ N) :
    ∃ o ∈ Q, u.LiveRef o ∧ f.LiveRef n ∧ (f.clauseL n).Perm (filt u o) ∧ (f.clauseL n).Nodup ∧
      (∀ x ∈ f.clauseL n, f.ValidLit x) ∧ 3 ≤ (f.arena.size n).toNat ∧ f.arena.searched n = 2 ∧
      f.arena.redundant n = u.arena.redundant o ∧
      ((∃ x ∈ filt u o, vNeg (u.asg.values.get! x.toNat) = false) →
        vNeg (u.asg.values.get! (f.lit0 n).toNat) = false) ∧ SortL u.asg (f.clauseL n) := by
  obtain ⟨o, ho, g, hp, hred, hgar, hsea, hsz, hfront, hsort⟩ := hC.nv n hn
  have hlo : u.LiveRef o := ⟨by rw [h.refs]; simp [ho], g⟩
  obtain ⟨_, hnd, _, _, _, _, hv⟩ := h.sinv.ws.live o hlo
  have hnd' : (f.clauseL n).Nodup := (hp.nodup_iff).mpr (filt_nodup hnd)
  refine ⟨o, ho, hlo, ⟨by rw [hC.refs]; simp [hn], hgar⟩, hp, hnd', fun x hx => ?_, hsz, hsea, hred, hfront,
    hsort⟩
  have := hv x (filt_sub (hp.subset hx))
  unfold ValidLit at *; rw [hC.vars]; exact this

theorem lit01_ne {s : Solver} {r : Ref} (hnd : (s.clauseL r).Nodup) (h2 : 2 ≤ (s.arena.size r).toNat) :
    s.lit0 r ≠ s.lit1 r := by
  intro e
  have hnd' : (s.arena.litsL r).Nodup := hnd
  have h0 : 0 < (s.arena.litsL r).length := by rw [length_litsL]; omega
  have h1 : 1 < (s.arena.litsL r).length := by rw [length_litsL]; omega
  have := hnd'.eq_of_getElem_eq h0 h1 (by rw [getElem_litsL, getElem_litsL]; exact e)
  simp at this

theorem lit_mem_clauseL {s : Solver} {r : Ref} {k : Nat} (hk : k < (s.arena.size r).toNat) :
    s.arena.lit r k ∈ s.clauseL r := lit_mem_litsL s.arena r k hk

theorem CollOut.watchStruct (hC : CollOut u start P Q N f) (h : ColPre Φ u start P Q) : f.WatchStruct := by
  have hW := h.sinv.ws
  have hvl : ∀ x, f.ValidLit x ↔ u.ValidLit x := by intro x; unfold ValidLit; rw [hC.vars]
  -- the large entries of the final watch lists
  have hlarge : ∀ l b r, WEntry.large b r ∈ f.entries l →
      (r ∈ P ∧ WEntry.large b r ∈ u.entries l) ∨
      (r ∈ N ∧ ((b = f.lit1 r ∧ l = f.lit0 r) ∨ (b = f.lit0 r ∧ l = f.lit1 r))) := by
    intro l b r hm
    obtain ⟨B, E, hE, hmem, _⟩ := hC.ent l
    rw [hE] at hm
    simp only [List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · split at hm
      · obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hm
        simp only [flushKeep, decide_eq_true_eq] at hm2
        left
        have hr := (hW.refOK l b r hm1).1
        rw [h.refs] at hr
        rcases List.mem_append.mp hr with hr | hr
        · exact ⟨hr, hm1⟩
        · exfalso; have := (h.lq.mem_bounds r hr).1; rw [UInt32.lt_iff_toNat_lt] at hm2; omega
      · rename_i hv; rw [h.empty l hv] at hm; simp at hm
    · simp at hm
    · obtain ⟨n, hn, h1 | h1⟩ := hmem _ hm
      · right; cases h1.1; exact ⟨hn, Or.inl ⟨rfl, h1.2⟩⟩
      · right; cases h1.1; exact ⟨hn, Or.inr ⟨rfl, h1.2⟩⟩
  -- counts
  have hcount : ∀ l r, f.ValidLit l → countRef r (f.entries l) =
      (if r ∈ P then countRef r (u.entries l) else 0) +
      (if r ∈ N then (if l = f.lit0 r then 1 else 0) + (if l = f.lit1 r then 1 else 0) else 0) := by
    intro l r hl
    obtain ⟨B, E, hE, _, hcnt⟩ := hC.ent l
    rw [hE, countRef_append, countRef_append, countRef_map_bin, hcnt r]
    rw [ite_eq_left (show (IDX l).toNat < u.vars.toNat from (hvl l).mp hl), countRef_filter_keep]
    congr 1
    · by_cases hP : r ∈ P
      · rw [ite_eq_left hP, ite_eq_left (by rw [UInt32.lt_iff_toNat_lt]; exact CollOut.P_lt h hP), Nat.add_zero]
      · rw [ite_eq_right hP, Nat.add_zero]
        split
        · rename_i hlt
          -- `r < start` entries of `u` point into the prefix
          apply countRef_zero
          intro b hb
          have hr := (hW.refOK l b r hb).1
          rw [h.refs] at hr
          rcases List.mem_append.mp hr with hr | hr
          · exact hP hr
          · have := (h.lq.mem_bounds r hr).1; rw [UInt32.lt_iff_toNat_lt] at hlt; omega
        · rfl
  have hhigh : ∀ l : Lit, 2 * f.vars.toNat ≤ l.toNat → f.entries l = [] := by
    intro l hl
    have hlv : ¬ (IDX l).toNat < u.vars.toNat := by rw [IDX_toNat, ← hC.vars]; omega
    have hnv : ¬ u.ValidLit l := fun h' => hlv h'
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    cases e with
    | bin b =>
      rcases hC.binNew l b he with ⟨_, h2, _⟩ | ⟨_, o, ho, hg, hf⟩
      · exact hlv h2
      · have hlo : u.LiveRef o := ⟨by rw [h.refs]; simp [ho], hg⟩
        have hmem : l ∈ filt u o := by rcases hf with e | e <;> rw [e] <;> simp
        exact hnv ((h.sinv.ws.live o hlo).2.2.2.2.2.2 l (filt_sub hmem))
    | large b r =>
      rcases hlarge l b r he with ⟨_, hm'⟩ | ⟨hN, hb⟩
      · rw [h.empty l hlv] at hm'; simp at hm'
      · obtain ⟨_, _, _, _, _, _, hvN, h3, _⟩ := hC.liveN h hN
        have hm : l ∈ f.clauseL r := by
          rcases hb with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
          · exact lit_mem_clauseL (by omega)
          · exact lit_mem_clauseL (by omega)
        exact hnv ((hvl l).mp (hvN l hm))
  refine ⟨hC.words, fun l b r hm => ?_, fun r hr => ?_, fun a b hab => ?_, by rw [hC.delayed]; exact hW.delayed,
    by rw [hC.wsz, hC.vars]; exact hW.watchesSize, by rw [hC.vars]; exact hW.varsBound, hC.bcnt, hhigh⟩
  · -- refOK
    rcases hlarge l b r hm with ⟨hP, hm'⟩ | ⟨hN, hb⟩
    · obtain ⟨hlv, hcl, h01, _, _, _⟩ := hC.liveP h hP
      obtain ⟨_, hng⟩ := hW.refOK l b r hm'
      refine ⟨by rw [hC.refs]; simp [hP], fun hg => ?_⟩
      have hlu : u.LiveRef r := hlv.mp ⟨by rw [hC.refs]; simp [hP], hg⟩
      obtain ⟨h3, _⟩ := hW.live r hlu
      obtain ⟨e0, e1⟩ := h01 (by omega)
      obtain ⟨k1, k2⟩ := hng hlu.2
      exact ⟨by rw [e0, e1]; exact k1, by rw [hcl]; exact k2⟩
    · obtain ⟨o, _, _, hlf, _, _, _, h3, _⟩ := hC.liveN h hN
      refine ⟨hlf.1, fun _ => ?_⟩
      rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl rfl, lit_mem_clauseL (by omega)⟩
      · exact ⟨Or.inr rfl, lit_mem_clauseL (by omega)⟩
  · -- live clauses
    have hmem := hr.1
    rw [hC.refs] at hmem
    rcases List.mem_append.mp hmem with hP | hN
    · obtain ⟨hlv, hcl, h01, hsz, hse, _⟩ := hC.liveP h hP
      have hlu := hlv.mp hr
      obtain ⟨h3, hnd, hs1, hs2, c0, c1, hv⟩ := hW.live r hlu
      obtain ⟨e0, e1⟩ := h01 (by omega)
      have hnN : r ∉ N := fun hn => by have := CollOut.P_lt h hP; have := hC.N_ge hn; omega
      have hv0 : f.ValidLit (f.lit0 r) := by rw [e0, hvl]; exact hv _ (lit_mem_clauseL (by omega))
      have hv1 : f.ValidLit (f.lit1 r) := by rw [e1, hvl]; exact hv _ (lit_mem_clauseL (by omega))
      refine ⟨by rw [hsz]; exact h3, by rw [hcl]; exact hnd, by rw [hse]; exact hs1, by rw [hse, hsz]; exact hs2,
        ?_, ?_, fun x hx => by rw [hvl]; rw [hcl] at hx; exact hv x hx⟩
      · rw [hcount _ _ hv0, ite_eq_left hP, ite_eq_right hnN, e0]; exact c0
      · rw [hcount _ _ hv1, ite_eq_left hP, ite_eq_right hnN, e1]; exact c1
    · obtain ⟨o, _, _, _, _, hnd, hv, h3, hse, _, _⟩ := hC.liveN h hN
      have hnP : r ∉ P := fun hp => by have := CollOut.P_lt h hp; have := hC.N_ge hN; omega
      have hne := lit01_ne hnd (by omega)
      have hv0 : f.ValidLit (f.lit0 r) := hv _ (lit_mem_clauseL (by omega))
      have hv1 : f.ValidLit (f.lit1 r) := hv _ (lit_mem_clauseL (by omega))
      refine ⟨h3, hnd, by rw [hse]; decide, by rw [hse]; simp; omega, ?_, ?_, hv⟩
      · rw [hcount _ _ hv0, ite_eq_right hnP, ite_eq_left hN, ite_eq_left rfl, ite_eq_right hne]
      · rw [hcount _ _ hv1, ite_eq_right hnP, ite_eq_left hN, ite_eq_left rfl, ite_eq_right (Ne.symm hne)]
  · -- binary clauses
    rcases hC.binNew a b hab with ⟨h1, h2, h3⟩ | ⟨h1, o, ho, g, h2⟩
    · obtain ⟨k1, k2, k3, k4⟩ := hW.bin a b h1
      refine ⟨?_, (hvl a).mpr k2, (hvl b).mpr k3, k4⟩
      obtain ⟨B, E, hE, _, _⟩ := hC.ent b
      unfold BinWatched; rw [hE, ite_eq_left (show (IDX b).toNat < u.vars.toNat from k3)]
      apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_filter.mpr ⟨k1, ?_⟩
      simp only [flushKeep, Bool.not_eq_true', Bool.or_eq_false_iff] at h3 ⊢
      exact ⟨h3.2, h3.1⟩
    · have hlo : u.LiveRef o := ⟨by rw [h.refs]; simp [ho], g⟩
      obtain ⟨_, hnd, _, _, _, _, hv⟩ := h.sinv.ws.live o hlo
      have hfn := filt_nodup hnd
      have hva : ∀ x ∈ filt u o, f.ValidLit x := fun x hx => (hvl x).mpr (hv x (filt_sub hx))
      rcases h2 with e | e <;> rw [e] at hfn hva
      · exact ⟨h1, hva a (by simp), hva b (by simp), by simpa using hfn⟩
      · exact ⟨h1, hva a (by simp), hva b (by simp), by simpa [eq_comm] using hfn⟩

/-- With full propagation, every database clause has a literal that is not false. -/
theorem nonFalse_of_invS {u : Solver} {Φ : (Nat → Bool) → Prop} (hs : SInv Φ u) (hprop : u.propagate = u.trailL.length)
    {c : List Lit} (hinv : u.InvS c) (hlen : 2 ≤ c.length) : ∃ x ∈ c, ¬ u.IsFalse x := by
  match c, hlen, hinv with
  | w0 :: w1 :: rest, _, hinv =>
    apply Classical.byContradiction; intro hno
    have hf : ∀ l ∈ w0 :: w1 :: rest, u.IsFalse l := fun l hl =>
      Classical.byContradiction fun h => hno ⟨l, hl, h⟩
    have hc := hs.core
    obtain ⟨k0, h0⟩ := propFalse_of_complete hc.valCons hc.trueOnTrail hc.lvlVar hprop (hf w0 (by simp))
    obtain ⟨k1, h1⟩ := propFalse_of_complete hc.valCons hc.trueOnTrail hc.lvlVar hprop (hf w1 (by simp))
    obtain ⟨t, ht, htt, _⟩ := hinv.pair w0 w1 rest rfl k0 k1 h0 h1
    exact (hc.valCons t).2 ⟨htt, hf t ht⟩

/-- Dropping root-level false literals keeps implied clauses implied. -/
theorem implied_filt {u : Solver} {Φ : (Nat → Bool) → Prop} (hs : SInv Φ u) {o : Ref}
    (h : Implied Φ (u.clauseL o)) : Implied Φ (filt u o) := by
  intro β hβ
  obtain ⟨x, hx, hv⟩ := h β hβ
  by_cases hr : u.rootF x = true
  · exfalso
    obtain ⟨hf, hl⟩ := (rootF_iff x).mp hr
    have hnt : u.IsTrue (NOT x) := by
      have := (hs.core.valCons (NOT x)).1; rw [NOT_NOT] at this; exact this.mpr hf
    have := hs.roots (NOT x) hnt (by rw [hs.core.lvlVar]; exact hl) β hβ
    obtain ⟨y, hy, hyv⟩ := this
    simp at hy; subst hy
    rw [litVal_NOT, hv] at hyv; simp at hyv
  · exact ⟨x, List.mem_filter.mpr ⟨hx, by simpa using hr⟩, hv⟩

theorem vNeg_false_of_not_false {u : Solver} (hs : u.Core) {x : Lit} (h : ¬ u.IsFalse x) :
    vNeg (u.asg.values.get! x.toNat) = false := by
  unfold IsFalse at h
  rcases hs.domain x.toNat with e | e | e
  · rw [e]; decide
  · rw [e]; decide
  · exact absurd e h

theorem not_false_of_vNeg {u : Solver} {x : Lit} (h : vNeg (u.asg.values.get! x.toNat) = false) :
    ¬ u.IsFalse x := by
  unfold IsFalse; intro e; rw [e] at h; exact absurd h (by decide)

theorem CollOut.views (hC : CollOut u start P Q N f) :
    f.IsTrue = u.IsTrue ∧ f.IsFalse = u.IsFalse ∧ f.lvl = u.lvl ∧ f.trailL = u.trailL ∧ f.framesL = u.framesL ∧
    f.pushLevel = u.pushLevel := by
  obtain ⟨h1, h2, h3, _⟩ := asg_view hC.asg
  have eFr : f.framesL = u.framesL := by simp [framesL, hC.frameTrail]
  refine ⟨by funext l; simp [IsTrue, h1], by funext l; simp [IsFalse, h1], by funext l; simp [lvl, h2],
    by simp [trailL, h3], eFr, by funext p; simp [pushLevel, eFr]⟩

theorem CollOut.invSAt (hC : CollOut u start P Q N f) (Pp : Nat) (c : List Lit) : f.InvSAt Pp c ↔ u.InvSAt Pp c := by
  obtain ⟨eT, eF, eL, eTr, _, eP⟩ := hC.views
  have : f.PropFalseAt = u.PropFalseAt := by
    funext Pp w k; simp only [PropFalseAt, eF, eTr, eP, eL]
  simp only [InvSAt, this, eT, eL]

theorem CollOut.inDB (hC : CollOut u start P Q N f) (h : ColPre Φ u start P Q) {c : List Lit} (hc : f.InDB c) :
    (∃ r ∈ P, u.LiveRef r ∧ c = u.clauseL r) ∨
    (∃ n ∈ N, ∃ o ∈ Q, u.LiveRef o ∧ c.Perm (filt u o) ∧ c = f.clauseL n ∧ 3 ≤ (f.arena.size n).toNat ∧
      f.arena.redundant n = u.arena.redundant o ∧ f.LiveRef n ∧
      ((∃ x ∈ filt u o, vNeg (u.asg.values.get! x.toNat) = false) →
        vNeg (u.asg.values.get! (f.lit0 n).toNat) = false) ∧ SortL u.asg c) ∨
    (∃ a b, c = [a, b] ∧ u.BinWatched a b) ∨
    (∃ a b, ∃ o ∈ Q, c = [a, b] ∧ u.LiveRef o ∧ (filt u o = [a, b] ∨ filt u o = [b, a])) := by
  rcases hc with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
  · have hmem := hr.1; rw [hC.refs] at hmem
    rcases List.mem_append.mp hmem with hP | hN
    · obtain ⟨hlv, hcl, _⟩ := hC.liveP h hP
      exact Or.inl ⟨r, hP, hlv.mp hr, hcl⟩
    · obtain ⟨o, ho, hlo, hlf, hp, _, _, h3, _, hred, hfr, hso⟩ := hC.liveN h hN
      exact Or.inr (Or.inl ⟨r, hN, o, ho, hlo, hp, rfl, h3, hred, hlf, hfr, hso⟩)
  · rcases hC.binNew a b hab with ⟨h1, _, _⟩ | ⟨_, o, ho, g, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨a, b, rfl, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, b, o, ho, rfl, ⟨by rw [h.refs]; simp [ho], g⟩, h2⟩))

/-- Every literal of a collected clause occurs in a clause before the collection. -/
theorem CollOut.dbMem (hC : CollOut u start P Q N f) (h : ColPre Φ u start P Q) {c : List Lit} (hc : f.InDB c)
    {x : Lit} (hx : x ∈ c) : ∃ c', u.InDB c' ∧ x ∈ c' := by
  have hsub : ∀ {o : Ref} {y : Lit}, y ∈ filt u o → y ∈ u.clauseL o := fun hy => by
    unfold filt at hy; exact (List.mem_filter.mp hy).1
  rcases hC.inDB h hc with ⟨r, _, hl, rfl⟩ | ⟨n, _, o, _, hlo, hp, _⟩ | ⟨a, b, rfl, hab⟩ | ⟨a, b, o, _, rfl, hlo, hf⟩
  · exact ⟨_, (inDB_iff _ _).mpr (Or.inl ⟨r, hl, rfl⟩), hx⟩
  · exact ⟨_, (inDB_iff _ _).mpr (Or.inl ⟨o, hlo, rfl⟩), hsub (hp.subset hx)⟩
  · exact ⟨_, (inDB_iff _ _).mpr (Or.inr ⟨a, b, hab, rfl⟩), hx⟩
  · refine ⟨_, (inDB_iff _ _).mpr (Or.inl ⟨o, hlo, rfl⟩), hsub ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hf with e | e <;> rw [e] <;> rcases hx with rfl | rfl <;> simp

theorem rootTrue_of_fixed {u : Solver} {x : Lit} (h : vTrue (u.fixedValue x) = true) : u.RootTrue x := by
  unfold fixedValue at h
  dsimp only at h
  split at h
  · simp [vTrue] at h
  · split at h
    · simp [vTrue] at h
    · rename_i h1 h2
      refine ⟨(isTrue_iff_vTrue u x).mpr h, ?_⟩
      unfold lvl; unfold level' at h2; simp at h2; rw [h2]; rfl

theorem clauseL_head {s : Solver} {r : Ref} (h : 1 ≤ (s.arena.size r).toNat) :
    ∃ rest, s.clauseL r = s.lit0 r :: rest := by
  unfold clauseL lit0
  obtain ⟨k, hk⟩ : ∃ k, (s.arena.size r).toNat = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
  rw [hk, List.range_succ_eq_map]
  exact ⟨_, List.map_cons⟩

theorem vNeg_true_of_false {u : Solver} {x : Lit} (h : u.IsFalse x) :
    vNeg (u.asg.values.get! x.toNat) = true := by
  unfold IsFalse at h; rw [h]; decide

theorem isFalse_of_vNeg {u : Solver} (hs : u.Core) {x : Lit} (h : vNeg (u.asg.values.get! x.toNat) = true) :
    u.IsFalse x := by
  unfold IsFalse
  rcases hs.domain x.toNat with e | e | e
  · rw [e] at h; exact absurd h (by decide)
  · rw [e] at h; exact absurd h (by decide)
  · exact e

theorem vPos_of_true {u : Solver} {x : Lit} (h : u.IsTrue x) : vPos (u.asg.values.get! x.toNat) = true := by
  unfold IsTrue at h; rw [h]; decide

/-- Push levels are monotone in the trail position. -/
theorem pushLevel_le (s : Solver) {p q : Nat} (h : p ≤ q) : s.pushLevel p ≤ s.pushLevel q := by
  unfold pushLevel
  exact List.countP_mono_left fun x _ hx => by simp at hx ⊢; omega

/-- With no unflushed root literals, a propagated false literal of level `0` has push level `0`. -/
theorem propFalseAt_root {s : Solver} (hr : s.ReasonSizes) (hu : s.asg.unflushed = 0) (hlv : LvlVar s)
    {P : Nat} {a : Lit} {k : Nat} (h : s.PropFalseAt P a k) (h0 : s.lvl a = 0) : k = 0 := by
  obtain ⟨_, ⟨p, hp, _, _⟩ | ⟨_, _, hk⟩⟩ := h
  · have := flushed_lvl_pos hr hu _ (List.mem_of_getElem? hp)
    rw [hlv, h0] at this; exact absurd this (Nat.lt_irrefl 0)
  · exact hk

/-- Propagated false literals of positive level: an earlier trail position gives a push level at most
  the other one. -/
theorem propFalseAt_le {s : Solver} (hT : s.TPos) (hlv : LvlVar s) {P : Nat} {a b : Lit} {ka kb : Nat}
    (ha : s.PropFalseAt P a ka) (hb : s.PropFalseAt P b kb) (ha0 : 0 < s.lvl a) (hb0 : 0 < s.lvl b)
    (hle : s.asg.aTrail.get! (IDX a).toNat ≤ s.asg.aTrail.get! (IDX b).toNat) : ka ≤ kb := by
  obtain ⟨_, ⟨pa, hpa, _, rfl⟩ | ⟨_, h0, _⟩⟩ := ha
  · obtain ⟨_, ⟨pb, hpb, _, rfl⟩ | ⟨_, h0, _⟩⟩ := hb
    · have ea := hT.pos pa _ hpa (by rw [hlv]; exact ha0)
      have eb := hT.pos pb _ hpb (by rw [hlv]; exact hb0)
      unfold trailIdx at ea eb
      rw [IDX_NOT] at ea eb
      apply pushLevel_le
      rw [← ea, ← eb]; exact UInt32.le_iff_toNat_le.mp hle
    · omega
  · omega

/-- A literal of a collected clause that is not root-false is collected. -/
theorem mem_filt_of {u : Solver} {o : Ref} {y : Lit} (hy : y ∈ u.clauseL o) (hr : ¬ u.rootF y = true) :
    y ∈ filt u o :=
  List.mem_filter.mpr ⟨hy, by simpa using hr⟩

/-- The watch invariant at the second watch of a collected clause of at least three literals, from
  the order of `kissat_sort_literals` and the invariant of the clause it was collected from. -/
theorem collect_second {Φ : (Nat → Bool) → Prop} {u : Solver} (hs : SInv Φ u)
    (hprop : u.propagate = u.trailL.length) (huf : u.asg.unflushed = 0) {o : Ref} (hlo : u.LiveRef o)
    (hinv : u.InvS (u.clauseL o)) {c : List Lit} (hp : c.Perm (filt u o)) (hsort : SortL u.asg c)
    {w0 w1 : Lit} {rest : List Lit} (e : c = w0 :: w1 :: rest) (hr : rest ≠ []) (h0 : ¬ u.IsFalse w0)
    {k : Nat} (hw1 : u.PropFalse w1 k) : ∃ t ∈ c, u.IsTrue t ∧ u.lvl t ≤ k := by
  have hc := hs.core
  obtain ⟨h3o, hnd, _⟩ := hs.ws.live o hlo
  obtain ⟨hrF, hlev⟩ := hsort w0 w1 rest e hr (vNeg_false_of_not_false hc h0) (vNeg_true_of_false hw1.1)
  have hcF : ∀ y ∈ c, y ≠ w0 → u.IsFalse y := by
    intro y hyc hne
    rw [e] at hyc
    rcases List.mem_cons.mp hyc with rfl | hyc
    · exact absurd rfl hne
    rcases List.mem_cons.mp hyc with rfl | hyc
    · exact hw1.1
    · exact isFalse_of_vNeg hc (hrF y hyc)
  -- all literals of the old clause but `w0` are false
  have hF : ∀ y ∈ u.clauseL o, y ≠ w0 → u.IsFalse y := by
    intro y hy hne
    by_cases hry : u.rootF y = true
    · exact ((rootF_iff y).mp hry).1
    · exact hcF y (hp.symm.subset (mem_filt_of hy hry)) hne
  have hlen : 3 ≤ (u.clauseL o).length := by unfold clauseL; simp; omega
  obtain ⟨hT, ow, how, hne, ko, hko, hlo'⟩ := true_of_others hc hprop hinv hnd hlen hF
  refine ⟨w0, by rw [e]; simp, hT, ?_⟩
  have hw1c : w1 ∈ filt u o := hp.subset (by rw [e]; simp)
  rcases hlev (vPos_of_true hT) with hl | hl
  · -- the level of the first literal is at most the level of the second one
    have : u.lvl w0 ≤ u.lvl w1 := by unfold lvl; exact UInt32.le_iff_toNat_le.mp hl
    exact Nat.le_trans this (hw1.lvl_le hs.levelOK hc)
  · -- the second literal is latest on the trail
    by_cases hro : u.rootF ow = true
    · have := propFalseAt_root hs.rsizes huf hc.lvlVar hko ((rootF_iff ow).mp hro).2
      omega
    · have hof : ow ∈ filt u o := mem_filt_of how hro
      have hoc : ow ∈ c := hp.symm.subset hof
      have htr : u.asg.aTrail.get! (IDX ow).toNat ≤ u.asg.aTrail.get! (IDX w1).toNat := by
        rw [e] at hoc
        rcases List.mem_cons.mp hoc with rfl | hoc
        · exact absurd rfl hne
        rcases List.mem_cons.mp hoc with rfl | hoc
        · exact UInt32.le_refl _
        · exact hl ow hoc
      have := propFalseAt_le hs.levelOK.tpos hc.lvlVar hko hw1 (lvl_pos_of_filt hof hko.1)
        (lvl_pos_of_filt hw1c hw1.1) htr
      omega

/-- The watch invariant at the second watch of a binary clause collected from a large clause. -/
theorem collect_bin {Φ : (Nat → Bool) → Prop} {u : Solver} (hs : SInv Φ u)
    (hprop : u.propagate = u.trailL.length) (huf : u.asg.unflushed = 0) {o : Ref} (hlo : u.LiveRef o)
    (hinv : u.InvS (u.clauseL o)) {a b : Lit} (hf : filt u o = [a, b] ∨ filt u o = [b, a]) {k : Nat}
    (hb : u.PropFalse b k) : ∃ t ∈ [a, b], u.IsTrue t ∧ u.lvl t ≤ k := by
  have hc := hs.core
  obtain ⟨h3o, hnd, _⟩ := hs.ws.live o hlo
  have hbf : b ∈ filt u o := by rcases hf with hf | hf <;> rw [hf] <;> simp
  have hab : a ≠ b := by
    intro e; subst e
    have := filt_nodup hnd
    rcases hf with hf | hf <;> rw [hf] at this <;> simp at this
  have hF : ∀ y ∈ u.clauseL o, y ≠ a → u.IsFalse y := by
    intro y hy hne
    by_cases hry : u.rootF y = true
    · exact ((rootF_iff y).mp hry).1
    · have hyf := mem_filt_of hy hry
      have : y = b := by
        rcases hf with hf | hf <;> rw [hf] at hyf <;> simp at hyf <;> rcases hyf with rfl | rfl <;>
          first | rfl | exact absurd rfl hne
      rw [this]; exact hb.1
  have hlen : 3 ≤ (u.clauseL o).length := by unfold clauseL; simp; omega
  obtain ⟨hT, ow, how, hne, ko, hko, hlo'⟩ := true_of_others hc hprop hinv hnd hlen hF
  refine ⟨a, by simp, hT, ?_⟩
  by_cases hro : u.rootF ow = true
  · have := propFalseAt_root hs.rsizes huf hc.lvlVar hko ((rootF_iff ow).mp hro).2
    omega
  · have hof : ow ∈ filt u o := mem_filt_of how hro
    have hob : ow = b := by
      rcases hf with hf | hf <;> rw [hf] at hof <;> simp at hof <;> rcases hof with rfl | rfl <;>
        first | rfl | exact absurd rfl hne
    subst hob
    have := propFalseAt_le hs.levelOK.tpos hc.lvlVar hko hb (lvl_pos_of_filt hof hko.1)
      (lvl_pos_of_filt hof hb.1) (UInt32.le_refl _)
    omega

theorem CollOut.final (hC : CollOut u start P Q N f) (h : ColPre Φ u start P Q) :
    SInv Φ f ∧ (∀ c, f.InDB c → f.InvS c) ∧ IrrMono u f := by
  have hs := h.sinv
  obtain ⟨eT, eF, eL, eTr, eFr, eP⟩ := hC.views
  obtain ⟨v1, v2, v3, v4⟩ := asg_view hC.asg
  have hprop : f.propagate = u.propagate := hC.propagate
  have hRT : ∀ l, f.RootTrue l ↔ u.RootTrue l := by intro l; simp [RootTrue, eT, eL]
  -- the database is implied
  have hdb : DBImplied Φ f := by
    intro c hc
    rcases hC.inDB h hc with ⟨r, _, hl, rfl⟩ | ⟨n, _, o, _, hlo, hp, _, _⟩ | ⟨a, b, rfl, hab⟩ |
        ⟨a, b, o, _, rfl, hlo, hf⟩
    · exact hs.db _ (Or.inl ⟨r, hl, rfl⟩)
    · exact (implied_filt hs (hs.db _ (Or.inl ⟨o, hlo, rfl⟩))).perm (fun x hx => hp.symm.subset hx)
    · exact hs.db _ (Or.inr ⟨a, b, hab, rfl⟩)
    · have := implied_filt hs (hs.db _ (Or.inl ⟨o, hlo, rfl⟩))
      rcases hf with e | e <;> rw [e] at this
      · exact this
      · exact this.perm (fun x hx => by simp at hx ⊢; rcases hx with rfl | rfl <;> simp)
  -- the watch invariant
  have hinv : ∀ c, f.InDB c → f.InvS c := by
    intro c hc
    unfold InvS; rw [hC.invSAt, hprop]
    rcases hC.inDB h hc with ⟨r, _, hl, rfl⟩ | ⟨n, _, o, _, hlo, hp, rfl, h3, _, _, hfront, hsort⟩ |
        ⟨a, b, rfl, hab⟩ | ⟨a, b, o, _, rfl, hlo, hf⟩
    · exact h.invS _ (Or.inl ⟨r, hl, rfl⟩)
    · -- the first literal is not false
      have hlen : 2 ≤ (u.clauseL o).length := by
        have := (h.sinv.ws.live o hlo).1; unfold clauseL; simp; omega
      obtain ⟨x, hx, hxf⟩ := nonFalse_of_invS hs h.prop (h.invS _ (Or.inl ⟨o, hlo, rfl⟩)) hlen
      have hxF : x ∈ filt u o := List.mem_filter.mpr ⟨hx, by
        have : ¬ (u.IsFalse x ∧ u.lvl x = 0) := fun e => hxf e.1
        rw [← rootF_iff] at this; simpa using this⟩
      have h0 := not_false_of_vNeg (hfront ⟨x, hxF, vNeg_false_of_not_false hs.core hxf⟩)
      obtain ⟨rest', hr'⟩ := clauseL_head (s := f) (r := n) (by omega)
      refine ⟨fun w0 w1 rest e k hw1 => ?_, fun w0 w1 z rest e k hw0 => ?_⟩
      · -- the second watch: the order of `kissat_sort_literals`
        rw [hr'] at e
        have e0 : w0 = f.lit0 n := (List.cons.inj e).1.symm
        rw [← hr', e0] at e
        have hrest : rest ≠ [] := by
          intro hn; rw [hn] at e
          have := congrArg List.length e
          unfold clauseL at this; simp at this; omega
        exact collect_second hs h.prop h.uf hlo (h.invS _ (Or.inl ⟨o, hlo, rfl⟩)) hp hsort e hrest h0 hw1
      · rw [hr'] at e
        have : w0 = f.lit0 n := (List.cons.inj e).1.symm
        rw [this] at hw0
        exact absurd hw0.1 h0
    · exact h.invS _ (Or.inr ⟨a, b, hab, rfl⟩)
    · -- a new binary clause
      refine ⟨fun a' b' rest' e k hb => ?_, fun w0 w1 z rest e => by simp at e⟩
      have ea : a = a' := (List.cons.inj e).1
      have eb : b = b' := (List.cons.inj (List.cons.inj e).2).1
      subst ea eb
      exact collect_bin hs h.prop h.uf hlo (h.invS _ (Or.inl ⟨o, hlo, rfl⟩)) hf hb
  -- the irredundant clauses
  have hmono : IrrMono u f := by
    refine IrrMono.mk' (fun d hd => ?_) (fun l hl => (hRT l).mpr hl)
    rcases hd with ⟨r, hl, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
    · have hmem := hl.1; rw [h.refs] at hmem
      rcases List.mem_append.mp hmem with hP | hQ
      · obtain ⟨hlv, hcl, _, _, _, hr⟩ := hC.liveP h hP
        exact Or.inr ⟨u.clauseL r, Or.inl ⟨r, hlv.mpr hl, by rw [hr]; exact hred, hcl.symm⟩, fun _ h => h⟩
      · rcases hC.old r hQ hl.2 with ⟨x, hx, hxt⟩ | ⟨a, b, hf, hab, _⟩ | ⟨n, hn, hp, hrn⟩
        · exact Or.inl ⟨x, hx, (hRT x).mpr ((rootT_iff x).mp hxt)⟩
        · exact Or.inr ⟨[a, b], Or.inr ⟨a, b, hab, rfl⟩, fun x hx => filt_sub (by rw [hf]; exact hx)⟩
        · obtain ⟨_, _, _, hlf, _⟩ := hC.liveN h hn
          exact Or.inr ⟨f.clauseL n, Or.inl ⟨n, hlf, by rw [hrn]; exact hred, rfl⟩,
            fun x hx => filt_sub (hp.subset hx)⟩
    · by_cases hk : flushKeep u (u.fixedValue a) start (.bin b) = true
      · refine Or.inr ⟨[a, b], Or.inr ⟨a, b, ?_, rfl⟩, fun _ h => h⟩
        obtain ⟨_, ha, _, _⟩ := hs.ws.bin a b hab
        obtain ⟨B, E, hE, _, _⟩ := hC.ent a
        unfold BinWatched; rw [hE, ite_eq_left (show (IDX a).toNat < u.vars.toNat from ha)]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hab, hk⟩))
      · left
        have hk2 : (vTrue (u.fixedValue a) || vTrue (u.fixedValue b)) = true := by
          unfold flushKeep at hk; cases e : (vTrue (u.fixedValue a) || vTrue (u.fixedValue b)) <;> simp_all
        simp only [Bool.or_eq_true] at hk2
        rcases hk2 with hk | hk
        · exact ⟨a, by simp, (hRT a).mpr (rootTrue_of_fixed hk)⟩
        · exact ⟨b, by simp, (hRT b).mpr (rootTrue_of_fixed hk)⟩
  -- the base invariant
  have hcore : f.Core := by
    have hc := hs.core
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l; rw [eT, eF]; exact hc.valCons l
    · intro l hl; rw [eT] at hl; rw [eTr, eL]; exact hc.trueOnTrail l hl
    · intro l hl; rw [eTr] at hl; rw [eT]; exact hc.trailTrue l hl
    · intro l; rw [eL]; exact hc.lvlVar l
    · unfold Sizes; rw [v1, v2, hC.vars]; exact hc.sizes
    · intro j; rw [v1]; exact hc.domain j
  have hlev : f.LevelOK := by
    have hl := hs.levelOK
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hC.frameUsed, hC.frameTrail]; exact hl.usz,
      UsedIn.congr hC.frameUsed hC.levels hl.uin,
      TPos.of_eq (by rw [hC.asg]; exact hl.tpos.size) eTr (fun l _ => by rw [eL])
        (fun l _ => by unfold trailIdx; rw [hC.asg]) hl.tpos⟩
    · rw [eT, eL, hC.level]; exact hl.trueLe
    · rw [eTr, eL, eP]; exact hl.pushLe
    · rw [eFr]; exact hl.sorted
    · rw [eFr, hC.level]; exact hl.len
    · rw [eFr, hprop]; exact hl.framesLe
    · rw [eTr, hprop]; exact hl.propLe
    · rw [eFr]; exact hl.strict
    · rw [eFr, eTr]; exact hl.framesLt
    · rw [hC.frameTrail]; exact hl.frames0
    · rw [hC.frameDecision, hC.frameTrail]; exact hl.fsz
    · obtain ⟨D1, D2⟩ := hl.dec
      refine ⟨fun l ht hp hb hr => ?_, fun L h0 hL => ?_⟩
      · rw [eT] at ht; rw [eL] at hp ⊢
        obtain ⟨b1, b2⟩ := hC.dec l ht hp hb hr
        rw [eFr, eTr]; exact D1 l ht hp b1 b2
      · rw [hC.level] at hL
        rw [eFr, eTr, hC.frameDecision, eL]; exact D2 L h0 hL
  have hrs : f.ReasonSizes := by
    obtain ⟨r1, r2, r3, r5, r6⟩ := hs.rsizes
    refine ⟨by rw [hC.rsz.1, hC.vars]; exact r1, by rw [hC.rsz.2, hC.vars]; exact r2, fun j hj => ?_, ?_, ?_⟩
    · rw [v1]; exact r3 j (by rw [← hC.vars]; exact hj)
    · rw [eTr]; exact r5
    · rw [Asg.UFCount_eq (b := u.asg) (by rw [hC.asg]) (by rw [hC.asg]) (by rw [hC.asg])]; exact r6
  refine ⟨⟨hcore, hlev, hC.watchStruct h, hC.lay, fun l ht hl => ?_, fun l ht hl => ?_, hrs, hdb, ?_⟩,
    hinv, hmono⟩
  · rw [eT] at ht; rw [eL] at hl; exact hC.reasons l ht hl
  · rw [eT] at ht; rw [eL] at hl; exact hs.roots l ht hl
  · intro l ht hl hb
    rw [eT] at ht; rw [eL] at hl
    rcases hC.binR l ht hl hb with ⟨h1, h2⟩ | h1
    · rw [h2]; exact hs.binImp l ht hl h1
    · exact hdb _ ((inDB_iff _ _).mpr (Or.inr ⟨_, _, h1, rfl⟩))

/-- The database facts after the collection, if no live redundant clause precedes `start`. -/
theorem CollOut.xinv (hC : CollOut u start P Q N f) (h : ColPre Φ u start P Q) (hx : XInv0 u)
    (hst : ∀ c, u.LiveRef c → u.arena.redundant c = true → start ≤ c) : XInv f := by
  have hPN : ∀ r, f.LiveRef r → r ∈ P ∨ r ∈ N := fun r hr => by
    have := hr.1; rw [hC.refs] at this; exact List.mem_append.mp this
  have hPred : ∀ c ∈ P, f.LiveRef c → f.arena.redundant c = false := fun c hc hl => by
    obtain ⟨l1, -, -, -, -, l6⟩ := hC.liveP h hc
    cases e : f.arena.redundant c
    · rfl
    · have h1 := UInt32.le_iff_toNat_le.mp (hst c (l1.mp hl) (by rw [← l6]; exact e))
      have := CollOut.P_lt h hc; omega
  refine ⟨fun r hr hrr => ?_, ⟨fun c hc hcr => ?_, ?_⟩, fun r hr => ?_, fun a b hab => ?_, fun r hr => ?_⟩
  · rcases hPN r hr with hrP | hrN
    · obtain ⟨l1, -, -, -, -, l6⟩ := hC.liveP h hrP
      by_cases hv : f.lastIrredundant = INVALID_REF
      · refine Or.inr ⟨hv, fun c hc hcr => ?_⟩
        rcases hPN c hc with hcP | hcN
        · rw [hPred c hcP hc] at hcr; simp at hcr
        · have := CollOut.P_lt h hrP; have := hC.N_ge hcN; exact UInt32.lt_iff_toNat_lt.mpr (by omega)
      · exact Or.inl ⟨hv, hC.lip hv r (l1.mp hr) (by rw [← l6]; exact hrr)
          (UInt32.lt_iff_toNat_lt.mpr (CollOut.P_lt h hrP))⟩
    · exact Or.inl (hC.liv r hrN hrr)
  · rcases hPN c hc with hcP | hcN
    · rw [hPred c hcP hc] at hcr; simp at hcr
    · exact hC.frv c hcN hcr
  · rcases hC.frb with g | g
    · exact Or.inl g
    · right; rw [hC.refs]; exact List.mem_append_right _ g
  · rcases hPN r hr with hrP | hrN
    · obtain ⟨l1, l2, -⟩ := hC.liveP h hrP
      rw [l2]; exact hx.taut r (l1.mp hr)
    · obtain ⟨o, -, hlo, -, hp, -⟩ := hC.liveN h hrN
      exact ((hx.taut o hlo).sub (fun y hy => filt_sub hy)).perm hp
  · rcases hC.binNew a b hab with ⟨h1, -, -⟩ | ⟨-, o, ho, g, h2⟩
    · exact hx.btaut a b h1
    · have hlo : u.LiveRef o := ⟨by rw [h.refs]; simp [ho], g⟩
      have hnt := (hx.taut o hlo).sub (fun y hy => filt_sub hy)
      intro e2
      rcases h2 with e | e <;> (rw [e] at hnt; exact hnt a (by simp) (by rw [← e2]; simp))
  · rcases hPN r hr with hrP | hrN
    · obtain ⟨v0, -⟩ := hC.pv r hrP
      have hlu := ((hC.liveP h hrP).1.mp hr)
      unfold Arena.reason; rw [flag_eq_of_word0 v0]; exact h.rbP r hrP hlu.2
    · exact hC.rbN r hrN

end Final

theorem watchBlocking_oor (t : Solver) (a b : Lit) (r : Ref) : (t.watchBlocking a b r).outOfResources = t.outOfResources := rfl

theorem rewatchClause_oor (s : Solver) (ref : Ref) : (s.rewatchClause ref).outOfResources = s.outOfResources := by
  rw [rewatchClause_eq, watchBlocking_oor, watchBlocking_oor]
  dsimp only [rwS]

theorem rewatchClauses_oor (t : Solver) (start : Ref) : (t.rewatchClauses start).outOfResources = t.outOfResources := by
  rw [rewatchClauses_list]
  generalize (t.arena.clauseRefsFrom start).toList = L
  induction L generalizing t with
  | nil => rfl
  | cons x L ih => simp only [List.foldl_cons]; rw [ih, rewatchClause_oor]

theorem sparseSweep_lastLearned (s : Solver) (start : Ref) (m : Lit → Lit) :
    (s.sparseSweepGarbageClauses start m).2.lastLearned = #[INVALID_REF, INVALID_REF, INVALID_REF, INVALID_REF] := by
  unfold sparseSweepGarbageClauses; rfl

theorem move_lastLearned (s : Solver) (ref : Ref) :
    (s.moveRedundantClausesToTheEnd ref).lastLearned = #[INVALID_REF, INVALID_REF, INVALID_REF, INVALID_REF] := by
  unfold moveRedundantClausesToTheEnd; rfl

theorem move_oor (s : Solver) (ref : Ref) (h : s.outOfResources = true) :
    (s.moveRedundantClausesToTheEnd ref).outOfResources = true := by
  unfold moveRedundantClausesToTheEnd
  dsimp only
  generalize hm : s.markReasonClauses ref true = m
  have hmn : m.outOfResources = true := by
    rw [← hm]; unfold markReasonClauses
    have : ∀ n (t : Solver) i, t.outOfResources = true → (markReasonLoop ref true n t i).outOfResources = true := by
      intro n t i
      induction t, i using markReasonLoop.induct ref true n with
      | case1 t i hi idx r t' ih =>
        intro ht; rw [markReasonLoop, ite_eq_left hi]; dsimp only; apply ih
        simp only [t']; split
        · exact ht
        · exact ht
      | case2 t i hi => intro ht; rw [markReasonLoop, ite_eq_right hi]; exact ht
    exact this _ _ _ h
  rw [moveIrrLoop_eq m.arena.words m.arena.sizeWards m
    (if m.lastIrredundant == INVALID_REF then none else some m.lastIrredundant) #[] ref.toNat ref.toNat
    m.arena.sizeWards (by omega)]
  obtain ⟨_, _, _, f4, _⟩ := sweepFinal_fields
    (moveRedLoop m.arena.words (moveIrrLoopF m.arena.words m.arena.sizeWards m
      (if m.lastIrredundant == INVALID_REF then none else some m.lastIrredundant) #[] ref.toNat ref.toNat
      m.arena.sizeWards).1 none _ _).1 (UInt32.ofNat _) _ _
  rw [f4]
  exact moveRedLoop_oor _ _ _ _ _ (moveIrrLoop_oor _ _ _ _ _ _ _ _ hmn)

theorem sweepFinal_incons (r1 : Solver) (dst : Ref) (fr li : Option Ref) :
    (((r1.updateFirstReducibleEnd dst fr).updateLastIrredundantEnd dst li).resetLastLearned).inconsistent =
      r1.inconsistent := by
  have := congrArg Solver.inconsistent (sweepFinal_fields r1 dst fr li).2.2.2.2; exact this

theorem moveClause_incons (old : U32Vec) (s : Solver) (p q w : Nat) :
    (moveClause old s p q w).inconsistent = s.inconsistent := by
  unfold moveClause updateLargeReason
  dsimp only
  repeat' split
  all_goals rfl

theorem move_incons (s : Solver) (ref : Ref) :
    (s.moveRedundantClausesToTheEnd ref).inconsistent = s.inconsistent := by
  have hR : ∀ (old : U32Vec) (L : List Nat) (t : Solver) (first : Option Ref) (q : Nat),
      (moveRedLoop old t first q L).1.inconsistent = t.inconsistent := by
    intro old L
    induction L with
    | nil => intro _ _ _; rfl
    | cons x L ih => intro t first q; rw [moveRedLoop, ih, moveClause_incons]
  have hI : ∀ (old : U32Vec) (e fuel : Nat) (t : Solver) (li : Option Ref) (reds : Array Nat) (p q : Nat),
      (moveIrrLoopF old e t li reds p q fuel).1.inconsistent = t.inconsistent := by
    intro old e fuel
    induction fuel with
    | zero => intro _ _ _ _ _; rfl
    | succ n ih =>
      intro t li reds p q
      rw [moveIrrLoopF]
      split
      · rfl
      · dsimp only; split
        · exact ih _ _ _ _ _
        · rw [ih, moveClause_incons]
  have hM : ∀ n (t : Solver) i, (markReasonLoop ref true n t i).inconsistent = t.inconsistent := by
    intro n t i
    induction t, i using markReasonLoop.induct ref true n with
    | case1 t i hi idx r t' ih =>
      rw [markReasonLoop, ite_eq_left hi]; dsimp only
      refine Eq.trans ih ?_
      simp only [t']; split <;> rfl
    | case2 t i hi => rw [markReasonLoop, ite_eq_right hi]
  unfold moveRedundantClausesToTheEnd
  dsimp only
  generalize hm : s.markReasonClauses ref true = m
  have hmi : m.inconsistent = s.inconsistent := by rw [← hm]; exact hM _ _ _
  rw [moveIrrLoop_eq m.arena.words m.arena.sizeWards m
    (if m.lastIrredundant == INVALID_REF then none else some m.lastIrredundant) #[] ref.toNat ref.toNat
    m.arena.sizeWards (by omega)]
  rw [sweepFinal_incons, hR, hI, hmi]

/-- The non-compacting garbage collection. -/
theorem sparseCollect_spec {Φ : (Nat → Bool) → Prop} {u : Solver} {start : Ref} {P Q : List Ref}
    (h : ColPre Φ u start P Q) (hli : LIOK u) :
    (u.sparseCollectP false start).outOfResources = true ∨ ∃ N, CollOut u start P Q N (u.sparseCollectP false start) := by
  have hp := swPre_of h
  have hW := h.sinv.ws
  obtain ⟨f1, f2, f3, f4⟩ := flush_entries u start hW.varsBound hW.words
  have hsw := sweep_spec hp (Or.inr (by
    obtain ⟨e1, -, -, -, -⟩ := stripW_fields f1
    exact hli.congr e1 (by have := congrArg Solver.lastIrredundant f1; exact this)))
  unfold sparseCollectP
  simp only [Bool.false_eq_true, ite_false]
  have hll := sparseSweep_lastLearned (u.flushAllWatchedClauses start) start mapLiteralNoCompact
  generalize (u.flushAllWatchedClauses start).sparseSweepGarbageClauses start mapLiteralNoCompact = R at hsw hll ⊢
  obtain ⟨res, t0⟩ := R
  dsimp only at hsw hll ⊢
  -- the move (if any)
  have hmv : (if (res != INVALID_REF) = true then t0.moveRedundantClausesToTheEnd res else t0).outOfResources = true ∨
      ∃ N, (SwOut (u.flushAllWatchedClauses start) start Q
        (if (res != INVALID_REF) = true then t0.moveRedundantClausesToTheEnd res else t0) N ∧
        SwOK (u.flushAllWatchedClauses start) start
          (if (res != INVALID_REF) = true then t0.moveRedundantClausesToTheEnd res else t0) N) ∧
        (if (res != INVALID_REF) = true then t0.moveRedundantClausesToTheEnd res else t0).lastLearned =
          #[INVALID_REF, INVALID_REF, INVALID_REF, INVALID_REF] := by
    by_cases hres : (res != INVALID_REF) = true
    · rw [ite_eq_left hres]
      rcases hsw with hf | ⟨N, ⟨hO, hK⟩, hr⟩
      · exact Or.inl (move_oor _ _ hf)
      · obtain ⟨hrN, hrf⟩ : res ∈ N ∧ res = t0.firstReducible := by
          rcases hr with e | e
          · rw [e] at hres; simp at hres
          · exact e
        rcases move_spec hp hO hrN hK hrf with h' | ⟨N', h', hK'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨N', ⟨h', hK'⟩, move_lastLearned _ _⟩
    · rw [ite_eq_right hres]
      rcases hsw with hf | ⟨N, hO, _⟩
      · exact Or.inl hf
      · exact Or.inr ⟨N, hO, hll⟩
  generalize (if (res != INVALID_REF) = true then t0.moveRedundantClausesToTheEnd res else t0) = t at hmv ⊢
  rcases hmv with hf | ⟨N, ⟨hO, hK⟩, hll'⟩
  · left; rw [rewatchClauses_oor]; exact hf
  right
  refine ⟨N, collOut_of h hO hK (rewatch_spec hO.lnew ?_ ?_ hO.lay hO.words) hll'⟩
  · intro n hn x hx
    obtain ⟨o, ho, g, hlit, _⟩ := hO.newCl n hn
    rw [hlit] at hx
    have hv := (hp.live o ho g).1 x (filt_sub hx)
    obtain ⟨b1, b2⟩ := validLit_bounds hp.watchesSize hp.varsBound hv
    exact ⟨by rw [hO.wsz]; exact b1, b2⟩
  · intro n hn
    obtain ⟨_, _, _, _, _, _, _, h3⟩ := hO.newCl n hn
    omega

end Solver
end LeanKissat
