import LeanKissat.Proofs.Assign

/-!
# Structural invariants: levels/frames and watch lists
-/

namespace LeanKissat
namespace Solver

/-! ### Levels and frames -/

/-- The decisions: a true literal of a positive level with the decision reason is the literal at
  the start of its level on the trail, and the frame of every level records the literal at its
  start, which is on that level (C's `FRAME (level).decision`). -/
def DecOK (s : Solver) : Prop :=
  (∀ l, s.IsTrue l → 0 < s.lvl l → s.isBinaryReason (IDX l) = false → s.reasonIdx (IDX l) = DECISION_REASON →
    ∃ f, s.framesL[s.lvl l - 1]? = some f ∧ s.trailL[f]? = some l) ∧
  (∀ L, 0 < L → L ≤ s.level.toNat → ∃ f, s.framesL[L - 1]? = some f ∧
    s.trailL[f]? = some (s.frameDecision.get! L) ∧ s.lvl (s.frameDecision.get! L) = L)

theorem DecOK.congr {s t : Solver} (ha : t.asg = s.asg) (hf : t.frameTrail = s.frameTrail)
    (hd : t.frameDecision = s.frameDecision) (hl : t.level = s.level) (h : s.DecOK) : t.DecOK := by
  simp only [DecOK, IsTrue, lvl, trailL, framesL, isBinaryReason, abit, abits, reasonIdx, ha, hf, hd, hl] at h ⊢
  exact h

theorem DecOK.of_eq {s t : Solver} (hT : t.IsTrue = s.IsTrue)
    (hB : ∀ l, t.isBinaryReason (IDX l) = s.isBinaryReason (IDX l))
    (hR : ∀ l, t.reasonIdx (IDX l) = s.reasonIdx (IDX l)) (hL : t.lvl = s.lvl) (hTr : t.trailL = s.trailL)
    (hF : t.framesL = s.framesL) (hD : t.frameDecision = s.frameDecision) (hlev : t.level = s.level)
    (h : s.DecOK) : t.DecOK := by
  obtain ⟨D1, D2⟩ := h
  refine ⟨fun l ht hp hb hr => ?_, fun L h0 hL' => ?_⟩
  · rw [hT] at ht; rw [hB] at hb; rw [hR] at hr; rw [hL] at hp
    rw [hL, hF, hTr]; exact D1 l ht hp hb hr
  · rw [hlev] at hL'
    rw [hF, hTr, hD, hL]; exact D2 L h0 hL'

/-- Trail positions (C's `assigned[idx].trail`): the position array covers the level array (and
  so the variables, `Sizes`), and every trail literal above the root level records its position
  on the trail (`shrink_block` reads them; root-level literals are never shrunk). -/
structure TPos (s : Solver) : Prop where
  size : s.asg.aLevel.size ≤ s.asg.aTrail.size
  pos : ∀ p l, s.trailL[p]? = some l → 0 < s.lvl l → (s.trailIdx (IDX l)).toNat = p

theorem TPos.of_eq {s t : Solver} (hsz : t.asg.aLevel.size ≤ t.asg.aTrail.size)
    (hT : t.trailL = s.trailL) (hL : ∀ l ∈ s.trailL, t.lvl l = s.lvl l)
    (hI : ∀ l ∈ s.trailL, t.trailIdx (IDX l) = s.trailIdx (IDX l)) (h : s.TPos) : t.TPos := by
  refine ⟨hsz, fun p l hp hl => ?_⟩
  rw [hT] at hp
  have hm := List.mem_of_getElem? hp
  rw [hL l hm] at hl
  rw [hI l hm]; exact h.pos p l hp hl

theorem TPos.congr {s t : Solver} (ha : t.asg = s.asg) (h : s.TPos) : t.TPos :=
  TPos.of_eq (by rw [ha]; exact h.size) (by unfold trailL; rw [ha]) (fun l _ => by unfold lvl; rw [ha])
    (fun l _ => by unfold trailIdx; rw [ha]) h

/-- The `used` counters of the frames are nonzero only on levels listed in `levels`: conflict
  analysis increments `FRAME (level).used` and records the level when it was zero, and
  `reset_levels` clears the listed counters (analyze.c). -/
def UsedIn (s : Solver) : Prop := ∀ v, s.frameUsed.get! v ≠ 0 → v ∈ s.levels.view.map UInt32.toNat

theorem UsedIn.congr {s t : Solver} (hu : t.frameUsed = s.frameUsed) (hl : t.levels = s.levels)
    (h : s.UsedIn) : t.UsedIn := by
  unfold UsedIn; rw [hu, hl]; exact h

/-- Level bookkeeping (trail positions, frames, propagation pointer). -/
structure LevelOK (s : Solver) : Prop where
  /-- true literals have level at most the current level -/
  trueLe : ∀ l, s.IsTrue l → s.lvl l ≤ s.level.toNat
  /-- a trail literal's level is at most the level current when it was pushed -/
  pushLe : ∀ p l, s.trailL[p]? = some l → s.lvl l ≤ s.pushLevel p
  /-- frames are sorted -/
  sorted : s.framesL.Pairwise (· ≤ ·)
  /-- one frame per decision level -/
  len : s.framesL.length = s.level.toNat
  /-- every decision level started at or before the propagation pointer -/
  framesLe : ∀ f ∈ s.framesL, f ≤ s.propagate
  /-- the propagation pointer is inside the trail -/
  propLe : s.propagate ≤ s.trailL.length
  /-- frames are strictly increasing (every decision level starts with its decision) -/
  strict : s.framesL.Pairwise (· < ·)
  /-- every frame start holds a trail literal (the decision) -/
  framesLt : ∀ f ∈ s.framesL, f < s.trailL.length
  /-- the root frame exists -/
  frames0 : 1 ≤ s.frameTrail.size
  /-- the decisions and trail positions of the frames are parallel (one stack of `frame`
    structs in C) -/
  fsz : s.frameDecision.size = s.frameTrail.size
  /-- the decisions are the literals at the frame starts -/
  dec : s.DecOK
  /-- the `used` counters are parallel to the frames -/
  usz : s.frameUsed.size = s.frameTrail.size
  /-- the `used` counters are nonzero only on listed levels -/
  uin : s.UsedIn
  /-- the trail positions are recorded -/
  tpos : s.TPos

/-- Positions at or after the propagation pointer were pushed at the current level. -/
theorem LevelOK.pushLevel_cur {s : Solver} (h : s.LevelOK) {p : Nat} (hp : s.propagate ≤ p) :
    s.pushLevel p = s.level.toNat := by
  unfold pushLevel
  rw [← h.len, List.countP_eq_length]
  intro f hf
  have := h.framesLe f hf
  simp only [decide_eq_true_eq]; omega

/-! ### Watch lists -/

/-- First / second watch of a large clause. -/
def lit0 (s : Solver) (r : Ref) : Lit := s.arena.lit r 0
def lit1 (s : Solver) (r : Ref) : Lit := s.arena.lit r 1

/-- Number of large entries for reference `r`. -/
def countRef (r : Ref) : List WEntry → Nat
  | [] => 0
  | .large _ r' :: es => (if r' = r then 1 else 0) + countRef r es
  | .bin _ :: es => countRef r es

/-- The raw words of a watch list parse completely (no dangling large head). -/
def WordsOK : List UInt32 → Prop
  | [] => True
  | w :: rest =>
    if watchIsBinary w then WordsOK rest
    else match rest with
      | t :: rest' => watchIsBinary t = false ∧ WordsOK rest'
      | [] => False

/-- Watch-list structure. -/
structure WatchStruct (s : Solver) : Prop where
  /-- all watch lists parse completely -/
  words : ∀ l, WordsOK (s.watchesOf l).data.toList
  /-- large entries point to arena clauses; for live clauses they are on a watch and
    the blocking literal belongs to the clause -/
  refOK : ∀ l b r, WEntry.large b r ∈ s.entries l → r ∈ s.refsL ∧
    (s.arena.garbage r = false → (l = s.lit0 r ∨ l = s.lit1 r) ∧ b ∈ s.clauseL r)
  /-- live clauses: shape and exactly one entry on each watch -/
  live : ∀ r, s.LiveRef r →
    3 ≤ (s.arena.size r).toNat ∧ (s.clauseL r).Nodup ∧
    2 ≤ (s.arena.searched r).toNat ∧ (s.arena.searched r).toNat < (s.arena.size r).toNat ∧
    countRef r (s.entries (s.lit0 r)) = 1 ∧ countRef r (s.entries (s.lit1 r)) = 1 ∧
    (∀ x ∈ s.clauseL r, s.ValidLit x)
  /-- binary watches are symmetric and use valid, distinct literals -/
  bin : ∀ a b, s.BinWatched a b → s.BinWatched b a ∧ s.ValidLit a ∧ s.ValidLit b ∧ a ≠ b
  /-- no pending delayed watches -/
  delayed : s.delayed.size = 0
  /-- one watch list per literal -/
  watchesSize : 2 * s.vars.toNat ≤ s.watches.size
  /-- `INTERNAL_MAX_VAR`: literals fit in 31 bits -/
  varsBound : s.vars.toNat < 2 ^ 30
  /-- every binary clause is watched equally often in the watch lists of both its literals -/
  binCnt : ∀ a b, (s.entries a).count (.bin b) = (s.entries b).count (.bin a)
  /-- the watch lists beyond the literals are empty -/
  high : ∀ l : Lit, 2 * s.vars.toNat ≤ l.toNat → s.entries l = []

/-- A list of entries without binary and large entries is empty. -/
theorem entries_nil_of {L : List WEntry} (hb : ∀ b, WEntry.bin b ∉ L) (hl : ∀ b r, WEntry.large b r ∉ L) :
    L = [] := by
  cases L with
  | nil => rfl
  | cons e L =>
    cases e with
    | bin b => exact absurd (List.mem_cons_self) (hb b)
    | large b r => exact absurd (List.mem_cons_self) (hl b r)

theorem count_bin_ite (c : Prop) [Decidable c] (y z : Lit) :
    (if c then [WEntry.bin z] else []).count (.bin y) = if c ∧ y = z then 1 else 0 := by
  by_cases h : c
  · by_cases h' : y = z
    · subst h'; simp [h]
    · simp [h, h', Ne.symm h']
  · simp [h]

/-- Watching a binary clause on both sides adds the same count both ways. -/
theorem bin_inc_sym (a b x y : Lit) :
    (if a = x ∧ b = y then 1 else 0) + (if a = y ∧ b = x then 1 else 0) =
      (if b = x ∧ a = y then 1 else 0) + (if b = y ∧ a = x then (1 : Nat) else 0) := by
  have e1 : (a = x ∧ b = y) ↔ (b = y ∧ a = x) := and_comm
  have e2 : (a = y ∧ b = x) ↔ (b = x ∧ a = y) := and_comm
  simp only [e1, e2]; exact Nat.add_comm _ _

/-- Equal binary watch counts carry over when every watch list keeps its binary watch counts. -/
theorem binCnt_of_count {s t : Solver} (h : ∀ l y, (t.entries l).count (.bin y) = (s.entries l).count (.bin y))
    (hs : ∀ a b, (s.entries a).count (.bin b) = (s.entries b).count (.bin a)) :
    ∀ a b, (t.entries a).count (.bin b) = (t.entries b).count (.bin a) :=
  fun a b => by rw [h, h]; exact hs a b

end Solver
end LeanKissat
