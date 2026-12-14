import LeanKissat.Proofs.VivifyRoot

/-!
# Shrinking the candidate in place

`vivify_learn_large` and `large_strengthen_after_instantiation` replace the literals of the
candidate by a subset in place, possibly backtrack, and watch the candidate again. Backtracking
commutes with the changes of the arena, the watches and the flags (`backtrack_comm`), so the
shrinking is a change of these fields of a vivification state (`VB.rewatch`).
-/

namespace LeanKissat
namespace Solver
open Arena Std.Do

theorem backtrackLoop_comm (A : Arena) (W : Array WVec) (F : U32Vec) (S : Counters) (newLevel : UInt32) :
    ∀ (a : Asg) (s : Solver) (p q stop : Nat),
    backtrackLoop a { s with arena := A, watches := W, flags := F, stats := S } newLevel p q stop =
      ((backtrackLoop a s newLevel p q stop).1,
       { (backtrackLoop a s newLevel p q stop).2.1 with arena := A, watches := W, flags := F, stats := S },
       (backtrackLoop a s newLevel p q stop).2.2) := by
  intro a s p q stop
  fun_induction backtrackLoop a s newLevel p q stop with
  | case1 a s p q hp lit idx level hkeep a' ih =>
    rw [backtrackLoop, dite_eq_left hp]; dsimp only; rw [ite_eq_left hkeep]; exact ih
  | case2 a s p q hp lit idx level hkeep notLit a' s' ih =>
    rw [backtrackLoop, dite_eq_left hp]; dsimp only; rw [ite_eq_right hkeep]
    have : (if s.stable = true then
          if (!s.scores.contains idx) = true then { s with arena := A, watches := W, flags := F, stats := S, scores := s.scores.push idx }
          else { s with arena := A, watches := W, flags := F, stats := S }
        else { s with arena := A, watches := W, flags := F, stats := S, queue := s.queue.addUnassignedBack idx }) =
        { s' with arena := A, watches := W, flags := F, stats := S } := by
      simp only [s']; split
      · split <;> rfl
      · rfl
    rw [this]; exact ih
  | case3 a s p q hp => rw [backtrackLoop, dite_eq_right hp]
theorem backtrack_comm (t : Solver) (A : Arena) (W : Array WVec) (F : U32Vec) (S : Counters) (L : UInt32) :
    ({ t with arena := A, watches := W, flags := F, stats := S } : Solver).backtrackWithoutUpdatingPhases L =
    { t.backtrackWithoutUpdatingPhases L with arena := A, watches := W, flags := F, stats := S } := by
  unfold backtrackWithoutUpdatingPhases
  by_cases h : t.level = L
  · rw [ite_eq_left (by simpa using h), ite_eq_left (by simpa using h)]
  · rw [ite_eq_right (by simpa using h), ite_eq_right (by simpa using h)]
    dsimp only
    generalize hN : (t.frameTrailAt (UInt32.ofNat (L.toNat + 1))).toNat = N
    generalize hs1 : ({ t.shrinkFrames (L.toNat + 1) with asg := {} } : Solver) = s1
    have e1 : ({ ({ t with arena := A, watches := W, flags := F, stats := S } : Solver).shrinkFrames (L.toNat + 1) with
        asg := {} } : Solver) = { s1 with arena := A, watches := W, flags := F, stats := S } := by rw [← hs1]; rfl
    have e2 : (({ t with arena := A, watches := W, flags := F, stats := S } : Solver).frameTrailAt
        (UInt32.ofNat (L.toNat + 1))).toNat = N := by rw [← hN]; rfl
    show (match backtrackLoop (t.shrinkFrames (L.toNat + 1)).asg
        ({ ({ t with arena := A, watches := W, flags := F, stats := S } : Solver).shrinkFrames (L.toNat + 1) with
          asg := {} } : Solver) L
        (({ t with arena := A, watches := W, flags := F, stats := S } : Solver).frameTrailAt (UInt32.ofNat (L.toNat + 1))).toNat
        (({ t with arena := A, watches := W, flags := F, stats := S } : Solver).frameTrailAt (UInt32.ofNat (L.toNat + 1))).toNat
        (t.shrinkFrames (L.toNat + 1)).asg.trail.size with
      | (a, s, q) => ({ s with asg := { a with trail := a.trail.shrink q }, level := L, propagate := (({ t with arena := A, watches := W, flags := F, stats := S } : Solver).frameTrailAt (UInt32.ofNat (L.toNat + 1))).toNat } : Solver)) = _
    rw [e1, e2, backtrackLoop_comm]

/-- The solver without arena, watches, flags and statistics. -/
def stripAWFS (s : Solver) : Solver := { s with arena := default, watches := #[], flags := default, stats := default }

theorem eq_of_stripAWFS {x y : Solver} (h : stripAWFS y = stripAWFS x) :
    y = { x with arena := y.arena, watches := y.watches, flags := y.flags, stats := y.stats } := by
  have := congrArg (fun z : Solver => ({ z with arena := y.arena, watches := y.watches, flags := y.flags, stats := y.stats } : Solver)) h
  exact this

/-! ### Watching the candidate again -/

set_option linter.deprecated.syntax false in
theorem swapFirst_spec (s : Solver) (c : Ref) (off size : Nat) :
    s.swapFirstWithBestWatch c off size = s ∨
    ∃ p, off < p ∧ p < off + size ∧
      s.swapFirstWithBestWatch c off size =
        { s with arena := (s.arena.setLit c p (s.arena.lit c off)).setLit c off (s.arena.lit c p) } := by
  generalize h : s.swapFirstWithBestWatch c off size = r
  apply Id.of_wp_run_eq h
  mvcgen invariants
  · ⇓⟨xs, st⟩ => ⌜(st.1 = off ∧ st.2.1 = s.arena.lit c off) ∨
      (off < st.1 ∧ st.1 < off + size ∧ st.2.1 = s.arena.lit c st.1)⌝
  case vc2 | vc3 =>
    right
    have hr := mem_range_toList (by assumption)
    exact ⟨by omega, by omega, rfl⟩
  case vc4 => exact Or.inl ⟨trivial, rfl⟩
  case vc5 => exact Or.inl trivial
  case vc6 =>
    rename_i hne ih
    rcases ih with ⟨e, _⟩ | ⟨h1, h2, h3⟩
    · simp [e] at hne
    · refine Or.inr ⟨_, h1, h2, ?_⟩
      rw [← h3]
  case vc7 => exact Or.inl trivial
  case vc8 => rename_i h'; simp at h'

/-- A best-watch swap is a swap of two literal positions of the candidate. -/
theorem swapFirst_rel {s : Solver} (hl : s.arena.Layout) {c : Ref} (hc : c ∈ s.arena.chain 0 s.arena.sizeWards)
    {off size : Nat} (hs : off + size ≤ (s.arena.size c).toNat) :
    ∃ A, s.swapFirstWithBestWatch c off size = { s with arena := A } ∧ WriteOK s.arena A c ∧
      (A.litsL c).Perm (s.arena.litsL c) ∧ A.searched c = s.arena.searched c := by
  rcases swapFirst_spec s c off size with e | ⟨p, h1, h2, e⟩
  · exact ⟨s.arena, by rw [e], WriteOK.refl _ _ hl, List.Perm.refl _, rfl⟩
  · obtain ⟨w, _, hperm, hse, _⟩ := swap_writeOK hl hc (i := off) (j := p) (by omega) (by omega) (by omega)
    exact ⟨_, e, w, hperm, hse⟩

theorem nodup_lit01 {a : Arena} {c : Ref} (hnd : (a.litsL c).Nodup) (h2 : 2 ≤ (a.size c).toNat) :
    a.lit c 0 ≠ a.lit c 1 := by
  intro e
  have hl : (a.litsL c).length = (a.size c).toNat := length_litsL _ _
  have g0 : (a.litsL c)[0]'(by omega) = a.lit c 0 := getElem_litsL _ _ _ _
  have g1 : (a.litsL c)[1]'(by omega) = a.lit c 1 := getElem_litsL _ _ _ _
  rw [List.Nodup, List.pairwise_iff_getElem] at hnd
  exact hnd 0 1 (by omega) (by omega) (by omega) (by rw [g0, g1]; exact e)

/-! ### Watching the shrunken candidate -/

theorem garbage_of_word0 {a b : Arena} {r : Ref} (h : a.word0 r = b.word0 r) : a.garbage r = b.garbage r := by
  unfold Arena.garbage flag; rw [h]

/-- The candidate replaced in place by a subset of its literals and watched again. -/
theorem VB.rewatch {Φ : (Nat → Bool) → Prop} {s0 b : Solver} (h : VB Φ s0 b) {cand : Ref} (hc : b.LiveRef cand)
    (hnr : NRc cand b) {A : Arena} {W : Array WVec} {F : U32Vec} {S : Counters} {N : List Lit}
    (hlay : A.Layout) (hch : A.chain 0 A.sizeWards = b.arena.chain 0 b.arena.sizeWards)
    (hoth : ∀ x ∈ b.refsL, x ≠ cand → A.word0 x = b.arena.word0 x ∧ A.size x = b.arena.size x ∧
      A.litsL x = b.arena.litsL x ∧ A.searched x = b.arena.searched x)
    (hgar : A.garbage cand = b.arena.garbage cand) (hred : A.redundant cand = b.arena.redundant cand)
    (hrsn : A.reason cand = b.arena.reason cand) (hlits : A.litsL cand = N) (hsz3 : 3 ≤ N.length) (hsrch : A.searched cand = 2)
    (hNd : N.Nodup) (hNsub : ∀ y ∈ N, y ∈ b.clauseL cand) (hNroot : ∀ y ∈ N, ¬ (b.IsFalse y ∧ b.lvl y = 0))
    (hNimp : Implied Φ N)
    (hW : ∀ l, ({ b with watches := W } : Solver).entries l = (b.entries l).filter (keepRef cand))
    (hWw : ∀ l, WordsOK (({ b with watches := W } : Solver).watchesOf l).data.toList)
    (hWs : W.size = b.watches.size)
    (hF : actF F = actF b.flags) (hFx : fxS F = fxS b.flags) :
    VB Φ s0 (({ b with arena := A, watches := W, flags := F, stats := S } : Solver).vivifyWatchClause cand) ∧
    KeepA b (({ b with arena := A, watches := W, flags := F, stats := S } : Solver).vivifyWatchClause cand) ∧
    ((({ b with arena := A, watches := W, flags := F, stats := S } : Solver).vivifyWatchClause cand).clauseL cand).Perm N ∧
    (∀ x, (({ b with arena := A, watches := W, flags := F, stats := S } : Solver).vivifyWatchClause cand).LiveRef x ↔
      b.LiveRef x) ∧
    (∀ x ∈ b.refsL, x ≠ cand →
      (({ b with arena := A, watches := W, flags := F, stats := S } : Solver).vivifyWatchClause cand).clauseL x =
        b.clauseL x) := by
  have hs := h.inv
  have hW0 := hs.ws
  have hcA : cand ∈ A.chain 0 A.sizeWards := by rw [hch]; exact hc.1
  have hsizeN : (A.size cand).toNat = N.length := by rw [← hlits, length_litsL]
  -- the two swaps
  unfold vivifyWatchClause
  dsimp only
  generalize hv : ({ b with arena := A, watches := W, flags := F, stats := S } : Solver) = v
  have ev : v.arena = A := by rw [← hv]
  obtain ⟨A1, e1, w1, p1, s1⟩ := swapFirst_rel (s := v) (by rw [ev]; exact hlay) (by rw [ev]; exact hcA)
    (off := 0) (size := (A.size cand).toNat) (by rw [ev]; omega)
  rw [e1]
  have hsz1 : (A1.size cand).toNat = N.length := by rw [w1.size cand (by rw [ev]; exact hcA), ev, hsizeN]
  have hcA1 : cand ∈ A1.chain 0 A1.sizeWards := by rw [w1.chain, ev]; exact hcA
  obtain ⟨A2, e2, w2, p2, s2⟩ := swapFirst_rel (s := ({ v with arena := A1 } : Solver)) w1.layout hcA1
    (off := 1) (size := (A.size cand).toNat - 1)
    (by show 1 + ((A.size cand).toNat - 1) ≤ (A1.size cand).toNat; omega)
  rw [e2]
  have w12 : WriteOK A A2 cand := by have := w1.trans w2; rw [ev] at this; exact this
  generalize hv2 : ({ ({ v with arena := A1 } : Solver) with arena := A2 } : Solver) = v2
  have ev2 : v2.arena = A2 ∧ v2.asg = b.asg ∧ v2.watches = W ∧ v2.flags = F ∧ anaSide v2 = anaSide b ∧
      v2.marks = b.marks ∧ v2.level = b.level ∧ v2.propagate = b.propagate ∧ v2.frameTrail = b.frameTrail ∧
      v2.frameDecision = b.frameDecision ∧ v2.delayed = b.delayed ∧ v2.vars = b.vars ∧ v2.lastLearned = b.lastLearned ∧
      v2.queue = b.queue ∧ v2.scores = b.scores ∧ v2.stable = b.stable ∧ v2.units = b.units := by
    rw [← hv2, ← hv]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17⟩ := ev2
  have hcA2 : cand ∈ A2.chain 0 A2.sizeWards := by rw [w12.chain]; exact hcA
  have hsz2 : (A2.size cand).toNat = N.length := by rw [w12.size cand hcA, hsizeN]
  have hperm2 : (A2.litsL cand).Perm N := by
    have := p2.trans p1; rw [ev, hlits] at this; exact this
  have hnd2 : (A2.litsL cand).Nodup := hperm2.nodup_iff.mpr hNd
  have hne01 : A2.lit cand 0 ≠ A2.lit cand 1 := nodup_lit01 hnd2 (by omega)
  have hmem2 : ∀ k, k < N.length → A2.lit cand k ∈ N := fun k hk =>
    hperm2.mem_iff.mp (lit_mem_litsL' A2 cand k (by omega))
  have hval : ∀ y ∈ N, b.ValidLit y := fun y hy => (hW0.live cand hc).2.2.2.2.2.2 y (hNsub y hy)
  rw [f1]
  have hm0 := hmem2 0 (by omega)
  have hm1 := hmem2 1 (by omega)
  generalize hl0 : A2.lit cand 0 = l0 at hm0 hne01
  generalize hl1 : A2.lit cand 1 = l1 at hm1 hne01
  obtain ⟨_, h031, h0w⟩ := validLit_toNat hW0 (hval l0 hm0)
  obtain ⟨_, h131, h1w⟩ := validLit_toNat hW0 (hval l1 hm1)
  have hc31 : cand.toNat < 2 ^ 31 := ref_lt_of_mem hs.layout hc.1
  -- the entries of the state before watching
  have hv2e : ∀ l, v2.entries l = (b.entries l).filter (keepRef cand) := by
    intro l; rw [← hW l]; unfold Solver.entries watchesOf; rw [f3]
  have hv2w : ∀ l, WordsOK (v2.watchesOf l).data.toList := by
    intro l; have := hWw l; unfold watchesOf at *; rw [f3]; exact this
  have hv2s : v2.watches.size = b.watches.size := by rw [f3, hWs]
  have E1 := (watchBlocking_adds v2 l0 l1 cand (by rw [hv2s]; exact h0w)).entries hv2w
    (show WEntry.WF (.large l1 cand) from ⟨h131, hc31⟩)
  generalize hu1 : v2.watchBlocking l0 l1 cand = u1 at E1
  have hu1s : u1.watches.size = b.watches.size := by rw [← hu1, watchBlocking, modifyWatches_size', hv2s]
  have E2 := (watchBlocking_adds u1 l1 l0 cand (by rw [hu1s]; exact h1w)).entries (fun l => (E1 l).2)
    (show WEntry.WF (.large l0 cand) from ⟨h031, hc31⟩)
  generalize hu2 : u1.watchBlocking l1 l0 cand = u2 at E2
  have hu2s : u2.watches.size = b.watches.size := by rw [← hu2, watchBlocking, modifyWatches_size', hu1s]
  have hzb : SzMono u2 b := by
    rw [← hu2, ← hu1, ← hv2, ← hv]
    refine (watchBlocking_sz _ _ _ _).trans ((watchBlocking_sz _ _ _ _).trans ?_)
    exact SzMono.of_eq rfl rfl rfl rfl rfl hWs rfl (congrArg Prod.snd hFx) rfl rfl rfl
  have eu1 : u1.arena = A2 ∧ u1.asg = b.asg ∧ anaSide u1 = anaSide b ∧ u1.marks = b.marks ∧ u1.level = b.level ∧
      u1.propagate = b.propagate ∧ u1.frameTrail = b.frameTrail ∧ u1.frameDecision = b.frameDecision ∧
      u1.delayed = b.delayed ∧ u1.vars = b.vars ∧ u1.lastLearned = b.lastLearned ∧ u1.flags = F ∧
      u1.queue = b.queue ∧ u1.scores = b.scores ∧ u1.stable = b.stable ∧ u1.units = b.units := by
    rw [← hu1]; exact ⟨f1, f2, f5, f6, f7, f8, f9, f10, f11, f12, f13, f4, f14, f15, f16, f17⟩
  have eu2 : u2.arena = A2 ∧ u2.asg = b.asg ∧ anaSide u2 = anaSide b ∧ u2.marks = b.marks ∧ u2.level = b.level ∧
      u2.propagate = b.propagate ∧ u2.frameTrail = b.frameTrail ∧ u2.frameDecision = b.frameDecision ∧
      u2.delayed = b.delayed ∧ u2.vars = b.vars ∧ u2.lastLearned = b.lastLearned ∧ u2.flags = F ∧
      u2.queue = b.queue ∧ u2.scores = b.scores ∧ u2.stable = b.stable ∧ u2.units = b.units := by
    rw [← hu2]; exact eu1
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16⟩ := eu2
  have hent : ∀ l, u2.entries l = (if l = l1 then
      (if l = l0 then (b.entries l).filter (keepRef cand) ++ [WEntry.large l1 cand] else (b.entries l).filter (keepRef cand))
        ++ [WEntry.large l0 cand]
      else (if l = l0 then (b.entries l).filter (keepRef cand) ++ [WEntry.large l1 cand]
        else (b.entries l).filter (keepRef cand))) := by
    intro l; rw [(E2 l).1, (E1 l).1, hv2e]
  -- the arena of the watched state
  have hrefs : u2.refsL = b.refsL := by unfold refsL; rw [g1, w12.chain, hch]
  have hcA' : ∀ x ∈ b.refsL, x ∈ A.chain 0 A.sizeWards := fun x hx => by rw [hch]; exact hx
  have hw0 : ∀ x ∈ b.refsL, A2.word0 x = A.word0 x := fun x hx => w12.word0 x (hcA' x hx)
  have hoth2 : ∀ x ∈ b.refsL, x ≠ cand → A2.word0 x = b.arena.word0 x ∧ A2.size x = b.arena.size x ∧
      A2.litsL x = b.arena.litsL x ∧ A2.searched x = b.arena.searched x := by
    intro x hx hne
    obtain ⟨o1, o2, o3, o4⟩ := hoth x hx hne
    obtain ⟨o5, o6⟩ := w12.others x (hcA' x hx) hne
    exact ⟨(hw0 x hx).trans o1, (w12.size x (hcA' x hx)).trans o2, o5.trans o3, o6.trans o4⟩
  have hgarx : ∀ x ∈ b.refsL, A2.garbage x = b.arena.garbage x := by
    intro x hx
    by_cases e : x = cand
    · subst e; rw [garbage_of_word0 (hw0 x hx), hgar]
    · exact garbage_of_word0 (hoth2 x hx e).1
  have hredx : ∀ x ∈ b.refsL, A2.redundant x = b.arena.redundant x := by
    intro x hx
    by_cases e : x = cand
    · subst e; rw [redundant_of_word0 (hw0 x hx), hred]
    · exact redundant_of_word0 (hoth2 x hx e).1
  have hrsx : ∀ x ∈ b.refsL, A2.reason x = b.arena.reason x := by
    intro x hx
    by_cases e : x = cand
    · subst e; exact (flag_eq_of_word0 (hw0 x hx) _).trans hrsn
    · exact flag_eq_of_word0 (hoth2 x hx e).1 _
  have hlive : ∀ x, u2.LiveRef x ↔ b.LiveRef x := by
    intro x; unfold LiveRef; rw [hrefs, g1]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← hgarx x h1]; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [hgarx x h1]; exact h2⟩
  have hclx : ∀ x ∈ b.refsL, x ≠ cand → u2.clauseL x = b.clauseL x := by
    intro x hx hne; rw [clauseL_eq_litsL, clauseL_eq_litsL, g1]; exact (hoth2 x hx hne).2.2.1
  have hclc : u2.clauseL cand = A2.litsL cand := by rw [clauseL_eq_litsL, g1]
  -- the watch lists
  have hcF : ∀ x l, countRef x ((b.entries l).filter (keepRef cand)) = if x = cand then 0 else countRef x (b.entries l) := by
    intro x l; split
    · rename_i e; subst e; exact countRef_filter_self _ _
    · rename_i e; exact countRef_filter_ne cand x e _
  have hc1 : ∀ x b', countRef x [WEntry.large b' cand] = if cand = x then 1 else 0 := by
    intro x b'; simp [countRef]
  have M3 : ∀ x l, x ≠ cand → countRef x (u2.entries l) = countRef x (b.entries l) := by
    intro x l hx
    have hx' : cand ≠ x := Ne.symm hx
    rw [hent l]
    split <;> (try split) <;> simp only [countRef_append, hcF, hc1, hx, hx', ite_false, Nat.add_zero]
  have M4 : countRef cand (u2.entries l0) = 1 ∧ countRef cand (u2.entries l1) = 1 := by
    refine ⟨?_, ?_⟩
    · rw [hent l0, ite_eq_right hne01, ite_eq_left rfl]
      simp only [countRef_append, hcF, hc1, ite_true]
    · rw [hent l1, ite_eq_left rfl, ite_eq_right (Ne.symm hne01)]
      simp only [countRef_append, hcF, hc1, ite_true]
  have M1 : ∀ l b' r, WEntry.large b' r ∈ u2.entries l → (WEntry.large b' r ∈ b.entries l ∧ r ≠ cand) ∨
      (r = cand ∧ ((l = l0 ∧ b' = l1) ∨ (l = l1 ∧ b' = l0))) := by
    intro l b' r hm
    rw [hent l] at hm
    have hF' : WEntry.large b' r ∈ (b.entries l).filter (keepRef cand) → WEntry.large b' r ∈ b.entries l ∧ r ≠ cand := by
      intro h'; obtain ⟨h1, h2⟩ := mem_filter_keepRef.mp h'
      exact ⟨h1, fun e => h2 b' (by rw [e])⟩
    split at hm <;> (try split at hm) <;> rename_i e1 <;> (try rename_i e0)
    all_goals try simp only [List.mem_append, List.mem_singleton, WEntry.large.injEq] at hm
    all_goals first
      | (rcases hm with (hm | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ <;> first | exact Or.inl (hF' hm) | (right; simp_all))
      | (rcases hm with hm | ⟨rfl, rfl⟩ <;> first | exact Or.inl (hF' hm) | (right; simp_all))
      | exact Or.inl (hF' hm)
  have M5 : ∀ l y, (u2.entries l).count (.bin y) = (b.entries l).count (.bin y) := by
    intro l y
    rw [hent l]
    split <;> (try split) <;> simp [List.count_append, count_bin_filter_keepRef]
  have M2 : ∀ l y, WEntry.bin y ∈ u2.entries l ↔ WEntry.bin y ∈ b.entries l := by
    intro l y
    rw [← List.count_pos_iff, ← List.count_pos_iff, M5]
  have hbin : ∀ x y, u2.BinWatched x y ↔ b.BinWatched x y := fun x y => M2 x y
  -- the watch structure
  have hWS : u2.WatchStruct := by
    refine ⟨fun l => (E2 l).2, fun l b' r he => ?_, fun r hr => ?_, fun x y hxy => ?_, by rw [g9]; exact hW0.delayed,
      by rw [hu2s, g10]; exact hW0.watchesSize, by rw [g10]; exact hW0.varsBound,
      fun x y => by rw [M5, M5]; exact hW0.binCnt x y, fun l hl => by
        rw [g10] at hl
        have e0 : l ≠ l0 := by intro e; subst e; have := validLit_lt (hval _ hm0); omega
        have e1 : l ≠ l1 := by intro e; subst e; have := validLit_lt (hval _ hm1); omega
        rw [hent l, ite_eq_right e1, ite_eq_right e0, hW0.high l hl]; rfl⟩
    · rcases M1 l b' r he with ⟨hb, hne⟩ | ⟨hrc, hc'⟩
      · obtain ⟨k1, k2⟩ := hW0.refOK l b' r hb
        refine ⟨by rw [hrefs]; exact k1, fun hg => ?_⟩
        have hg' : b.arena.garbage r = false := by rw [← hgarx r k1, ← g1]; exact hg
        obtain ⟨k3, k4⟩ := k2 hg'
        have hcl := hclx r k1 hne
        have h3 := (hW0.live r ⟨k1, hg'⟩).1
        have e0 : u2.lit0 r = b.lit0 r := lit_eq_of_clauseL hcl (by omega)
        have e1 : u2.lit1 r = b.lit1 r := lit_eq_of_clauseL hcl (by omega)
        exact ⟨by rw [e0, e1]; exact k3, by rw [hcl]; exact k4⟩
      · rw [hrc]
        refine ⟨by rw [hrefs]; exact hc.1, fun _ => ⟨?_, ?_⟩⟩
        · show l = u2.arena.lit cand 0 ∨ l = u2.arena.lit cand 1
          rw [g1, hl0, hl1]
          rcases hc' with ⟨e, _⟩ | ⟨e, _⟩
          · exact Or.inl e
          · exact Or.inr e
        · rw [hclc]
          rcases hc' with ⟨_, e⟩ | ⟨_, e⟩
          · rw [e, ← hl1]; exact lit_mem_litsL' A2 cand 1 (by omega)
          · rw [e, ← hl0]; exact lit_mem_litsL' A2 cand 0 (by omega)
    · have hrb := (hlive r).mp hr
      by_cases e : r = cand
      · rw [e]
        have hs2 : A2.searched cand = 2 := by rw [s2]; show A1.searched cand = 2; rw [s1, ev, hsrch]
        refine ⟨by rw [g1]; omega, by rw [hclc]; exact hnd2, by rw [g1, hs2]; decide, by rw [g1, hs2]; show 2 < _; omega,
          ?_, ?_, fun x hx => ?_⟩
        · show countRef cand (u2.entries (u2.arena.lit cand 0)) = 1
          rw [g1, hl0]; exact M4.1
        · show countRef cand (u2.entries (u2.arena.lit cand 1)) = 1
          rw [g1, hl1]; exact M4.2
        · rw [hclc] at hx
          have := hval x (hperm2.mem_iff.mp hx); unfold ValidLit at *; rw [g10]; exact this
      · obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hW0.live r hrb
        obtain ⟨o1, o2, o3, o4⟩ := hoth2 r hrb.1 e
        have hcl := hclx r hrb.1 e
        have e0 : u2.lit0 r = b.lit0 r := lit_eq_of_clauseL hcl (by omega)
        have e1 : u2.lit1 r = b.lit1 r := lit_eq_of_clauseL hcl (by omega)
        refine ⟨by rw [g1, o2]; exact k1, by rw [hcl]; exact k2, by rw [g1, o4]; exact k3, by rw [g1, o4, o2]; exact k4,
          by rw [e0, M3 r _ e]; exact k5, by rw [e1, M3 r _ e]; exact k6, fun x hx => ?_⟩
        rw [hcl] at hx
        have := k7 x hx; unfold ValidLit at *; rw [g10]; exact this
    · obtain ⟨k1, k2, k3, k4⟩ := hW0.bin x y ((hbin x y).mp hxy)
      exact ⟨(hbin y x).mpr k1, by unfold ValidLit at *; rw [g10]; exact k2, by unfold ValidLit at *; rw [g10]; exact k3, k4⟩
  -- the invariant
  have eT : u2.IsTrue = b.IsTrue := by funext l; simp [IsTrue, g2]
  have eF : u2.IsFalse = b.IsFalse := by funext l; simp [IsFalse, g2]
  have eL : u2.lvl = b.lvl := by funext l; simp [lvl, g2]
  have eTr : u2.trailL = b.trailL := by simp [trailL, g2]
  have eP : u2.pushLevel = b.pushLevel := by funext p; simp [pushLevel, framesL, g7]
  have eB : u2.binOf = b.binOf := by funext l; simp [binOf, isBinaryReason, abit, abits, g2]
  have eR : u2.reasonOf = b.reasonOf := by funext l; simp [reasonOf, reasonIdx, g2]
  have eBW : u2.BinWatched = b.BinWatched := by funext x y; exact propext (hbin x y)
  have hfl : Flg u2 = Flg b := flg_of_anaSide g3
  have hNc : ∀ y ∈ u2.clauseL cand, y ∈ N := fun y hy => hperm2.mem_iff.mp (by rw [← hclc]; exact hy)
  have hcN : ∀ y ∈ N, y ∈ u2.clauseL cand := fun y hy => by rw [hclc]; exact hperm2.mem_iff.mpr hy
  have hInDB : ∀ c, u2.InDB c → b.InDB c ∨ c = u2.clauseL cand := by
    intro c hc'
    rcases (inDB_iff _ _).mp hc' with ⟨r, hr, rfl⟩ | ⟨x, y, hxy, rfl⟩
    · by_cases e : r = cand
      · rw [e]; exact Or.inr rfl
      · have hrb := (hlive r).mp hr
        have := hclx r hrb.1 e
        rw [clauseL_eq_litsL, clauseL_eq_litsL] at this
        exact Or.inl ((inDB_iff _ _).mpr (Or.inl ⟨r, hrb, this⟩))
    · exact Or.inl ((inDB_iff _ _).mpr (Or.inr ⟨x, y, (hbin x y).mp hxy, rfl⟩))
  have hRu : u2.ReasonOK := by
    intro l hl hl0
    rw [eT] at hl; rw [eL] at hl0
    unfold ReasonAt; rw [eR, eB]
    rcases hs.reasons l hl hl0 with e1 | ⟨b1, b3, b5⟩ | ⟨b1, b2, b3, b4, b6⟩
    · exact Or.inl e1
    · exact Or.inr (Or.inl ⟨b1, (ante_congr g2).mpr b3, by rw [eL]; exact b5.1, by rw [eL]; exact b5.2⟩)
    · have hcl := hclx _ b2.1 (hnr l hl hl0 b1)
      refine Or.inr (Or.inr ⟨b1, (hlive _).mpr b2, by rw [hcl]; exact b3, fun x hx hxl => ?_,
        tight_of_lvl (fun x => by rw [eL]) (fun x hx => by rw [hcl]; exact hx) b6⟩)
      rw [hcl] at hx
      exact (ante_congr g2).mpr (b4 x hx hxl)
  have hsu : SInv Φ u2 := by
    refine ⟨core_congr g2 g10 hs.core, levelOK_congr g2 g5 g7 g6 hs.levelOK g8 (by rw [← hu2, ← hu1, ← hv2, ← hv]; rfl) (anaSide_levels g3), hWS, by rw [g1]; exact w12.layout,
      hRu, rootImplied_transfer g2 hs.roots, ?_, fun c hc' => ?_, hs.binImp.congr g2⟩
    · have := hs.rsizes; unfold ReasonSizes at *; rw [g10, g2, eTr]; exact this
    · rcases hInDB c hc' with h1 | rfl
      · exact hs.db c h1
      · exact hNimp.perm hcN
  have hxu : XInv u2 := h.x.of_new (anaSide_li g3)
    (fun x hx => ⟨(hlive x).mp hx, by rw [g1]; exact hredx x ((hlive x).mp hx).1⟩) (fun x hx => by rw [hrefs]; exact hx)
    (fun c hc' => by
      rcases hInDB c hc' with h1 | rfl
      · exact Or.inl h1
      · exact Or.inr ((h.x.taut cand hc).sub (fun y hy => hNsub y (hNc y hy))))
    (fun x hx => by rw [g1]; exact hrsx x ((hlive x).mp hx).1)
  refine ⟨⟨hsu, fun c hc' => ?_, by rw [g2]; exact h.unfl, fun q l hq => ?_, fun j hj1 hj2 => ?_,
    fun l hl hl0 hb' hr => ?_, fun l hl hl0 hb' => ?_, by rw [Flg.watching hfl]; exact h.watching,
    by rw [Flg.inconsistent hfl]; exact h.incons, h.imp.flg hfl, h.ll.congr g11 hrefs, ?_, h.cont.trans ?_, hxu,
    by rw [anaSide_levels g3]; exact h.levelsEmpty, by rw [anaSide_shrinkable g3]; exact h.shrinkEmpty,
    h.cap.mono hzb g10⟩,
    ⟨g2, anaSide_keepLi g3, g4, g5, g6, g7, hrefs⟩, by rw [hclc]; exact hperm2, hlive, hclx⟩
  · rcases hInDB c hc' with h1 | rfl
    · rw [invSAt_congr g2 g7]; exact h.r0 c h1
    · have hnf : ∀ y ∈ u2.clauseL cand, ∀ k, ¬ u2.PropFalseAt 0 y k := by
        intro y hy k hpf
        rcases hpf.2 with ⟨p, _, hp, _⟩ | ⟨_, hl, _⟩
        · omega
        · exact hNroot y (hNc y hy) ⟨by rw [← eF]; exact hpf.1, by rw [← eL]; exact hl⟩
      refine ⟨fun w0 w1 rest he k0 k1 h0 _ => absurd h0 (hnf w0 (by rw [he]; simp) k0),
        fun x y rest he k hy _ => absurd hy (hnf y (by rw [he]; simp) k),
        fun x y z rest he k hy _ => absurd hy (hnf x (by rw [he]; simp) k)⟩
  · rw [eTr] at hq; rw [eL, eP]; exact h.ord q l hq
  · rw [g5] at hj2; rw [g8, eT, eL]; exact h.fd j hj1 hj2
  · rw [eT] at hl; rw [eL] at hl0 ⊢; rw [eB] at hb'; rw [eR] at hr; rw [g8]; exact h.dr l hl hl0 hb' hr
  · rw [eT] at hl; rw [eL] at hl0; rw [eB] at hb'; rw [eBW, eR]; exact h.bok l hl hl0 hb'
  · refine h.act.of_mem (by rw [g12]; exact hF) g2 g10 g13 g14 g15 (by rw [g12]; exact hFx)
      (unitsKey_eq g16 (Flg.importLit hfl) (Flg.importBits hfl) (Flg.exportMap hfl) (Flg.extend hfl)) (fun c hc' x hx => ?_)
    rcases hInDB c hc' with h1 | rfl
    · exact Or.inl ⟨c, h1, hx⟩
    · exact Or.inl ⟨b.clauseL cand, (inDB_iff _ _).mpr (Or.inl ⟨cand, hc, rfl⟩), hNsub x (hNc x hx)⟩
  · refine IMono.cont ⟨IrrMono.mk' (fun d hd => Or.inr ?_) (fun l hl => ?_), IMap.of_flg hfl⟩ hsu.core
    · rcases hd with ⟨r, hr, hrr, rfl⟩ | ⟨x, y, hxy, rfl⟩
      · by_cases e : r = cand
        · rw [e] at hr hrr ⊢
          exact ⟨u2.clauseL cand, Or.inl ⟨cand, (hlive cand).mpr hr, by rw [g1, hredx cand hr.1]; exact hrr, rfl⟩,
            fun x hx => hNsub x (hNc x hx)⟩
        · exact ⟨u2.clauseL r, Or.inl ⟨r, (hlive r).mpr hr, by rw [g1, hredx r hr.1]; exact hrr, rfl⟩,
            fun x hx => by rw [hclx r hr.1 e] at hx; exact hx⟩
      · exact ⟨[x, y], Or.inr ⟨x, y, (hbin x y).mpr hxy, rfl⟩, fun _ h => h⟩
    · unfold RootTrue IsTrue lvl at *; rw [g2]; exact hl

end Solver
end LeanKissat
