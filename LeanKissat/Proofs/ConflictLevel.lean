import LeanKissat.Proofs.Unwatch
import LeanKissat.Proofs.Deduce

/-!
# `oneLiteralOnConflictLevel`
-/

namespace LeanKissat
namespace Solver
open Arena

theorem invSAt_mono {s : Solver} {P P' : Nat} {c : List Lit} (h : s.InvSAt P c) (hle : P' ≤ P) : s.InvSAt P' c := by
  have up : ∀ w k, s.PropFalseAt P' w k → s.PropFalseAt P w k := by
    rintro w k ⟨hf, ⟨p, hp, hpP, hk⟩ | h2⟩
    · exact ⟨hf, Or.inl ⟨p, hp, by omega, hk⟩⟩
    · exact ⟨hf, Or.inr h2⟩
  exact InvSAt.transport (fun _ => True) (fun _ _ _ _ => trivial) (fun w k hf => ⟨up w k hf, trivial, rfl⟩)
    (fun x _ _ hx _ => ⟨hx, rfl⟩) h

/-- A literal of level at least `L > 0` is not propagated false before the start of level `L`. -/
theorem not_propFalse_of_lvl {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInvA Φ s) {w : Lit} {L : Nat}
    (hL : 0 < L) (hw : L ≤ s.lvl w) (hLe : L ≤ s.level.toNat) {P : Nat}
    (hP : P ≤ s.framesL[L - 1]'(by rw [hs.levelOK.len]; omega)) (k : Nat) : ¬ s.PropFalseAt P w k := by
  rintro ⟨hf, ⟨p, hp, hpP, _⟩ | ⟨_, h0, _⟩⟩
  · have hpl := hs.levelOK.pushLe p _ hp
    rw [hs.core.lvlVar] at hpl
    -- the push level of a position before the start of level `L` is below `L`
    have hsorted := hs.levelOK.sorted
    have hlen := hs.levelOK.len
    have : s.pushLevel p ≤ L - 1 := by
      unfold pushLevel
      have key := countP_le_of_sorted s.framesL (L - 1) p hsorted (by rw [hlen]; omega) (by omega)
      rw [key]
      have := List.countP_le_length (p := fun f : Nat => Decidable.decide (f ≤ p)) (l := s.framesL.take (L - 1))
      simp at this; omega
    omega
  · omega

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- An implied clause all of whose literals are false at the root makes `Φ` unsatisfiable. -/
theorem unsat_of_root_false {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInvA Φ s) {c : List Lit}
    (hc : Implied Φ c) (hf : ∀ x ∈ c, s.IsFalse x ∧ s.lvl x = 0) : ¬ ∃ β, Φ β := by
  rintro ⟨β, hβ⟩
  obtain ⟨x, hx, hv⟩ := hc β hβ
  obtain ⟨h1, h2⟩ := hf x hx
  have ht : s.IsTrue (NOT x) := by
    have := (hs.core.valCons (NOT x)).1; rw [NOT_NOT] at this; exact this.mpr h1
  obtain ⟨z, hz, hzv⟩ := hs.roots _ ht (by rw [hs.core.lvlVar]; exact h2) β hβ
  simp at hz; subst hz
  rw [litVal_NOT, hv] at hzv; simp at hzv

/-- The literals of a conflict form an implied clause. -/
theorem ConflictOK.implied {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : DBImplied Φ s) {c : CRef}
    (h : ConflictOK s s c) : Implied Φ ((List.range (s.crefSize c)).map (s.crefLit c)) := by
  cases c with
  | binConflict =>
    obtain ⟨hb, _, _⟩ := h
    have := hs _ ((inDB_iff _ _).mpr (Or.inr ⟨_, _, hb, rfl⟩))
    have e : (List.range (s.crefSize .binConflict)).map (s.crefLit .binConflict) = [s.conflictLit0, s.conflictLit1] := by
      simp [crefSize, crefLit, List.range_succ]
    rw [e]; exact this
  | large r =>
    obtain ⟨hl, _⟩ := h
    have := hs _ ((inDB_iff _ _).mpr (Or.inl ⟨r, hl, rfl⟩))
    exact this

/-- Preconditions at a conflict. -/
theorem assignBinary_stable (s : Solver) (lit other : Lit) : (s.assignBinary lit other).stable = s.stable := by
  unfold assignBinary; dsimp only; split <;> exact assign_stable _ _ _ _ _ _

theorem moveHighest_stable (s : Solver) (c : CRef) (n : Nat) (cl : UInt32) (i : Nat) :
    (s.moveHighest c n cl i).stable = s.stable := by
  unfold moveHighest setCrefLit unwatchBlocking watchBlocking modifyWatches
  dsimp only
  repeat' split
  all_goals rfl

/-- A clause of the database other than the conflict `c`: a live large clause other than `c`, or a
  binary clause other than the two orders of a binary conflict. Conflict analysis exempts the
  conflict from the watch invariant: the clause that on-the-fly strengthening (`strengthen.c`)
  turns into the next conflict may have a second watch below the conflict level, false without a
  true literal, until `one_literal_on_conflict_level` moves its watches. -/
def InDBx (s : Solver) (c : CRef) (d : List Lit) : Prop :=
  (∃ r, s.LiveRef r ∧ c ≠ .large r ∧ d = s.clauseL r) ∨
  (∃ a b, s.BinWatched a b ∧ ¬ (c = .binConflict ∧ ((a = s.conflictLit0 ∧ b = s.conflictLit1) ∨
    (a = s.conflictLit1 ∧ b = s.conflictLit0))) ∧ d = [a, b])

theorem InDBx.inDB {s : Solver} {c : CRef} {d : List Lit} (h : s.InDBx c d) : s.InDB d := by
  rcases h with ⟨r, hr, _, rfl⟩ | ⟨a, b, hab, _, rfl⟩
  · exact Or.inl ⟨r, hr, rfl⟩
  · exact Or.inr ⟨a, b, hab, rfl⟩

theorem inDBx_congr {s t : Solver} (hw : t.watches = s.watches) (ha : t.arena = s.arena)
    (h0 : t.conflictLit0 = s.conflictLit0) (h1 : t.conflictLit1 = s.conflictLit1) (c : CRef) (d : List Lit) :
    t.InDBx c d ↔ s.InDBx c d := by
  unfold InDBx LiveRef refsL clauseL BinWatched entries watchesOf
  rw [ha, hw, h0, h1]

theorem inDBx_congr' {s t : Solver} (hl : ∀ r, t.LiveRef r ↔ s.LiveRef r)
    (hcl : ∀ r, s.LiveRef r → t.clauseL r = s.clauseL r) (hb : ∀ a b, t.BinWatched a b ↔ s.BinWatched a b)
    (h0 : t.conflictLit0 = s.conflictLit0) (h1 : t.conflictLit1 = s.conflictLit1) (c : CRef) (d : List Lit) :
    t.InDBx c d ↔ s.InDBx c d := by
  unfold InDBx; rw [h0, h1]
  constructor
  · rintro (⟨r, hr, hne, rfl⟩ | ⟨a, b, hab, hne, rfl⟩)
    · have hr' := (hl r).mp hr
      exact Or.inl ⟨r, hr', hne, hcl r hr'⟩
    · exact Or.inr ⟨a, b, (hb a b).mp hab, hne, rfl⟩
  · rintro (⟨r, hr, hne, rfl⟩ | ⟨a, b, hab, hne, rfl⟩)
    · exact Or.inl ⟨r, (hl r).mpr hr, hne, (hcl r hr).symm⟩
    · exact Or.inr ⟨a, b, (hb a b).mpr hab, hne, rfl⟩

/-- A database clause is the conflict or another clause. -/
theorem inDBx_or {s : Solver} {c : CRef} {d : List Lit} (h : s.InDB d) :
    s.InDBx c d ∨ (∃ r, c = .large r ∧ d = s.clauseL r) ∨
      (c = .binConflict ∧ (d = [s.conflictLit0, s.conflictLit1] ∨ d = [s.conflictLit1, s.conflictLit0])) := by
  rcases h with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
  · by_cases e : c = .large r
    · exact Or.inr (Or.inl ⟨r, e, rfl⟩)
    · exact Or.inl (Or.inl ⟨r, hr, e, rfl⟩)
  · by_cases e : c = .binConflict ∧ ((a = s.conflictLit0 ∧ b = s.conflictLit1) ∨
        (a = s.conflictLit1 ∧ b = s.conflictLit0))
    · obtain ⟨e1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := e
      · exact Or.inr (Or.inr ⟨e1, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨e1, Or.inr rfl⟩)
    · exact Or.inl (Or.inr ⟨a, b, hab, e, rfl⟩)

/-- The watch invariant of all database clauses below `P`, which is at least the start of every
  decision level. -/
def WiAll (s : Solver) : Prop := ∃ P, (∀ f ∈ s.framesL, f ≤ P) ∧ ∀ d, s.InDB d → s.InvSAt P d

theorem WiAll.of_same {s t : Solver} (h : WiAll s) (hS : Same t s) : WiAll t := by
  obtain ⟨P, hPle, hP⟩ := h
  refine ⟨P, ?_, fun d hd => ?_⟩
  · rw [show t.framesL = s.framesL by unfold framesL; rw [hS.frameTrail]]; exact hPle
  · rw [invSAt_congr hS.asg hS.frameTrail]; exact hP d ((hS.inDB d).mp hd)

structure CPre (Φ : (Nat → Bool) → Prop) (s : Solver) (c : CRef) : Prop where
  inv : SInvA Φ s
  stale : StaleOK s
  stp : StaleC s c
  conflict : ConflictOK s s c
  /-- the watch invariant of the clauses other than the conflict -/
  wi : ∃ P, (∀ f ∈ s.framesL, f ≤ P) ∧ ∀ d, s.InDBx c d → s.InvSAt P d
  levelLt : s.level < INVALID_LEVEL
  watching : s.watching = true

/-- The state handed to conflict analysis. -/
structure APost (Φ : (Nat → Bool) → Prop) (s : Solver) (c : CRef) (t : Solver) (L : UInt32) : Prop where
  inv : SInvA Φ t
  stale : StaleOK t
  stp : StaleC t c
  level : t.level = L
  conflict : ConflictOK t t c
  invP : ∀ d, t.InDB d → t.InvSAt (t.framesL[L.toNat - 1]!) d
  hasL : ∃ k, k < t.crefSize c ∧ t.lvl (t.crefLit c k) = L.toNat
  bits : ∀ i b, t.abit i b = s.abit i b
  ana : anaSide t = anaSide s
  mono : IrrMono s t
  marks : t.marks = s.marks
  ll : t.lastLearned = s.lastLearned
  refs : t.refsL = s.refsL
  act : ActInv s → ActInv t
  x : XInv s → XInv t
  stable : t.stable = s.stable

/-- Result of `oneLiteralOnConflictLevel`. -/
def COut (Φ : (Nat → Bool) → Prop) (s : Solver) (c : CRef) (r : Bool × UInt32 × Solver) : Prop :=
  (r.1 = false ∧ r.2.1 = 0 ∧ r.2.2.inconsistent = true ∧ ¬ ∃ β, Φ β) ∨
  (r.1 = true ∧ LOut Φ s r.2.2 ∧ r.2.2.clause = s.clause ∧ r.2.2.level < s.level ∧ LKey r.2.2 = LKey s) ∨
  (r.1 = false ∧ 0 < r.2.1.toNat ∧ APost Φ s c r.2.2 r.2.1 ∧ r.2.1 ≤ s.level)

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem crefSize_pos {s : Solver} {c : CRef} (hW : s.WatchStruct) (h : ConflictOK s s c) : 2 ≤ s.crefSize c := by
  cases c with
  | binConflict => simp [crefSize]
  | large r => have := (hW.live r h.1).1; simp only [crefSize]; omega

theorem crefLit_mem_large {s : Solver} {r : Ref} {k : Nat} (hk : k < s.crefSize (.large r)) :
    s.crefLit (.large r) k ∈ s.clauseL r := lit_mem_litsL _ _ _ hk

theorem ConflictOK.lit_false' {s : Solver} {c : CRef} (h : ConflictOK s s c) {k : Nat} (hk : k < s.crefSize c) :
    s.IsFalse (s.crefLit c k) := ConflictOK.lit_false h hk

theorem setCrefLit_marks (t : Solver) (c : CRef) (k : Nat) (l : Lit) : (t.setCrefLit c k l).marks = t.marks := by
  cases c with
  | binConflict => unfold setCrefLit; dsimp only; split <;> rfl
  | large r => rfl
theorem setCrefLit_lastLearned (t : Solver) (c : CRef) (k : Nat) (l : Lit) :
    (t.setCrefLit c k l).lastLearned = t.lastLearned := by
  cases c with
  | binConflict => unfold setCrefLit; dsimp only; split <;> rfl
  | large r => rfl
theorem unwatchBlocking_marks (t : Solver) (l : Lit) (r : Ref) : (t.unwatchBlocking l r).marks = t.marks := rfl
theorem unwatchBlocking_lastLearned (t : Solver) (l : Lit) (r : Ref) :
    (t.unwatchBlocking l r).lastLearned = t.lastLearned := rfl
theorem watchBlocking_marks (t : Solver) (a b : Lit) (r : Ref) : (t.watchBlocking a b r).marks = t.marks := rfl
theorem watchBlocking_lastLearned (t : Solver) (a b : Lit) (r : Ref) :
    (t.watchBlocking a b r).lastLearned = t.lastLearned := rfl
theorem setCrefLit_fq (t : Solver) (c : CRef) (k : Nat) (l : Lit) : FQ (t.setCrefLit c k l) t := by
  cases c with
  | binConflict => unfold setCrefLit; dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl, unitsKey_eq rfl rfl rfl rfl⟩
  | large r => exact ⟨rfl, rfl, rfl, rfl, unitsKey_eq rfl rfl rfl rfl⟩
theorem setCrefLit_ukey (t : Solver) (c : CRef) (k : Nat) (l : Lit) :
    unitsKey (t.setCrefLit c k l) = unitsKey t := (setCrefLit_fq t c k l).ukey
theorem watchBlocking_ukey (t : Solver) (a b : Lit) (r : Ref) : unitsKey (t.watchBlocking a b r) = unitsKey t :=
  unitsKey_eq rfl rfl rfl rfl
theorem setCrefLit_flags (t : Solver) (c : CRef) (k : Nat) (l : Lit) :
    (t.setCrefLit c k l).flags = t.flags := (setCrefLit_fq t c k l).flags
theorem setCrefLit_queue (t : Solver) (c : CRef) (k : Nat) (l : Lit) :
    (t.setCrefLit c k l).queue = t.queue := (setCrefLit_fq t c k l).queue
theorem setCrefLit_scores (t : Solver) (c : CRef) (k : Nat) (l : Lit) :
    (t.setCrefLit c k l).scores = t.scores := (setCrefLit_fq t c k l).scores
theorem setCrefLit_stable (t : Solver) (c : CRef) (k : Nat) (l : Lit) :
    (t.setCrefLit c k l).stable = t.stable := (setCrefLit_fq t c k l).stable
theorem watchBlocking_flags (t : Solver) (a b : Lit) (r : Ref) : (t.watchBlocking a b r).flags = t.flags := rfl
theorem watchBlocking_queue (t : Solver) (a b : Lit) (r : Ref) : (t.watchBlocking a b r).queue = t.queue := rfl
theorem watchBlocking_scores (t : Solver) (a b : Lit) (r : Ref) : (t.watchBlocking a b r).scores = t.scores := rfl
theorem watchBlocking_stable (t : Solver) (a b : Lit) (r : Ref) : (t.watchBlocking a b r).stable = t.stable := rfl

theorem moveHighest_ml (t : Solver) (c : CRef) (n : Nat) (cl : UInt32) (i : Nat) :
    (t.moveHighest c n cl i).marks = t.marks ∧ (t.moveHighest c n cl i).lastLearned = t.lastLearned ∧
    FQ (t.moveHighest c n cl i) t := by
  unfold moveHighest
  dsimp only
  split
  · exact ⟨rfl, rfl, FQ.refl _⟩
  · refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · split
      all_goals simp only [watchBlocking_marks, setCrefLit_marks]
      all_goals split <;> rfl
    · split
      all_goals simp only [watchBlocking_lastLearned, setCrefLit_lastLearned]
      all_goals split <;> rfl
    · split
      all_goals simp only [watchBlocking_flags, setCrefLit_flags]
      all_goals split <;> rfl
    · split
      all_goals simp only [watchBlocking_queue, setCrefLit_queue]
      all_goals split <;> rfl
    · split
      all_goals simp only [watchBlocking_scores, setCrefLit_scores]
      all_goals split <;> rfl
    · split
      all_goals simp only [watchBlocking_stable, setCrefLit_stable]
      all_goals split <;> rfl
    · split
      all_goals simp only [watchBlocking_ukey, setCrefLit_ukey]
      all_goals split
      all_goals exact unitsKey_eq rfl rfl rfl rfl
theorem assignBinary_aux (s : Solver) (a b : Lit) :
    (s.assignBinary a b).marks = s.marks ∧ (s.assignBinary a b).lastLearned = s.lastLearned ∧
    (s.assignBinary a b).arena = s.arena := by
  unfold assignBinary; dsimp only
  split <;> exact ⟨assign_marks _ _ _ _ _ _, assign_lastLearned _ _ _ _ _ _, assign_arena _ _ _ _ _ _⟩

theorem ActInv.assignBinary {s : Solver} (h : ActInv s) (hc : s.Core) {a : Lit} (hx : s.ValidLit a)
    (hun : ¬ s.IsTrue a ∧ ¬ s.IsFalse a) (hN : nvF s.flags s.asg (IDX a).toNat = false) (b : Lit) :
    ActInv (s.assignBinary a b) := by
  unfold Solver.assignBinary; dsimp only
  split <;> exact h.assign hc hx hun hN _ _ _ _

/-- The state after the optional backtracking to the conflict level. -/
structure CMid (Φ : (Nat → Bool) → Prop) (s : Solver) (c : CRef) (cl : UInt32) (t : Solver) : Prop where
  inv : SInvA Φ t
  stale : StaleOK t
  stp : StaleC t c
  level : t.level = cl
  conflict : ConflictOK t t c
  invP : ∀ d, t.InDBx c d → t.InvSAt (t.framesL[cl.toNat - 1]!) d
  size : t.crefSize c = s.crefSize c
  lits : ∀ k, t.crefLit c k = s.crefLit c k
  bits : ∀ i b, t.abit i b = s.abit i b
  ana : anaSide t = anaSide s
  lvl : ∀ l, t.lvl l = s.lvl l
  mono : IrrMono s t
  marks : t.marks = s.marks
  ll : t.lastLearned = s.lastLearned
  refs : t.refsL = s.refsL
  act : ActInv s → ActInv t
  x : XInv s → XInv t

theorem framesL_last {Φ : (Nat → Bool) → Prop} {t : Solver} (ht : SInvA Φ t) {L : Nat} (hL : t.level.toNat = L)
    (hpos : 0 < L) : (t.framesL[L - 1]! = t.framesL[L - 1]'(by rw [ht.levelOK.len, hL]; omega)) ∧
      ∀ f ∈ t.framesL, f ≤ t.framesL[L - 1]'(by rw [ht.levelOK.len, hL]; omega) := by
  have hlen : t.framesL.length = L := by rw [ht.levelOK.len, hL]
  refine ⟨getElem!_pos t.framesL (L - 1) (by omega), fun f hf => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
  have hs := ht.levelOK.sorted
  rw [List.pairwise_iff_getElem] at hs
  by_cases e : j = L - 1
  · subst e; exact Nat.le_refl _
  · exact hs j (L - 1) hj (by omega) (by omega)

theorem conflict_mid {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (h : CPre Φ s c) {cl : UInt32}
    (hcl0 : cl ≠ 0) (hle : cl ≤ s.level)
    (hmaxN : ∀ k, k < s.crefSize c → s.lvl (s.crefLit c k) ≤ cl.toNat) :
    CMid Φ s c cl (if cl < s.level then s.backtrackAfterConflict cl else s) := by
  have hs := h.inv
  have hclpos : 0 < cl.toNat := by
    have : cl.toNat ≠ 0 := fun e => hcl0 (UInt32.toNat_inj.mp (by simpa using e)); omega
  split
  · rename_i hlt
    have hl0 : s.level ≠ 0 := by intro e; rw [e] at hlt; exact absurd hlt (by simp)
    obtain ⟨P, hPle, hPinv⟩ := h.wi
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ :=
      backtrackAfterConflict_specQ (Q := s.InDBx c) hs h.stale hl0 hlt (fun d _ hd => hPinv d hd) hPle
    have ax := backtrackAfterConflict_auxSide s cl
    generalize s.backtrackAfterConflict cl = t at b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 ax ⊢
    have eA := b6; have eW := b7
    have hsize : t.crefSize c = s.crefSize c := by cases c <;> simp [crefSize, eA]
    have hc01 : t.conflictLit0 = s.conflictLit0 ∧ t.conflictLit1 = s.conflictLit1 := by
      have := b4; simp only [anaSide, Prod.mk.injEq] at this
      exact ⟨this.2.2.2.2.2.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    have hlits : ∀ k, t.crefLit c k = s.crefLit c k := by
      intro k; cases c <;> simp [crefLit, eA, hc01.1, hc01.2]
    have hlvl : ∀ l, t.lvl l = s.lvl l := by intro l; unfold lvl; rw [b10]
    have hfalse : ∀ k, k < s.crefSize c → t.IsFalse (s.crefLit c k) := by
      intro k hk
      have hf := ConflictOK.lit_false h.conflict hk
      have ht : s.IsTrue (NOT (s.crefLit c k)) := by
        have := (hs.core.valCons (NOT (s.crefLit c k))).1; rw [NOT_NOT] at this; exact this.mpr hf
      have := b11 _ ht (by rw [hs.core.lvlVar]; exact hmaxN k hk)
      have := (b1.core.valCons (NOT (s.crefLit c k))).1.mp this
      rwa [NOT_NOT] at this
    have hP := framesL_last b1.toA (by rw [b2]) hclpos
    refine ⟨b1.toA, StaleOK.of_sinv b1, StaleC.of_strict b1.core b1.reasons c (fun k hk => by
        rw [hlits]; rw [hsize] at hk; exact hfalse k hk), b2, ?_, fun d hd => ?_, hsize, hlits, fun i b => by unfold Solver.abit Solver.abits; rw [b9], b4, hlvl,
      IrrMono.of_keep b6 b7 b10 (fun l h1 h2 => b11 l h1 (by rw [h2]; exact Nat.zero_le _)),
      auxSide_marks ax, auxSide_ll ax, by unfold refsL; rw [auxSide_arena ax], b13.1,
      fun hx => hx.congr b6 b7 (anaSide_li b4)⟩
    · cases c with
      | binConflict =>
        obtain ⟨hb, _, _⟩ := h.conflict
        refine ⟨?_, by rw [hc01.1]; exact hfalse 0 (by simp [crefSize]), by rw [hc01.2]; exact hfalse 1 (by simp [crefSize])⟩
        rw [hc01.1, hc01.2]
        have := (b5 [s.conflictLit0, s.conflictLit1]).mpr ((inDB_iff _ _).mpr (Or.inr ⟨_, _, hb, rfl⟩))
        rcases (inDB_iff _ _).mp this with ⟨r, _, hr⟩ | ⟨x, y, hxy, hxy'⟩
        · -- a large clause can't have two literals
          exfalso
          have hlr := (b1.ws.live r ‹_›).1
          have : (t.arena.litsL r).length = 2 := by rw [← hr]; rfl
          rw [length_litsL] at this; omega
        · simp at hxy'; obtain ⟨rfl, rfl⟩ := hxy'; exact hxy
      | large r =>
        obtain ⟨hl, _⟩ := h.conflict
        have hl' : t.LiveRef r := by
          unfold LiveRef refsL at *; rw [eA]; exact hl
        refine ⟨hl', fun x hx => ?_⟩
        rw [clauseL_eq_litsL, eA] at hx
        obtain ⟨k, hk, rfl⟩ := mem_litsL_iff.mp hx
        exact hfalse k hk
    · rw [hP.1]
      exact invSAt_mono (b3 d hd.inDB ((inDBx_congr b7 b6 hc01.1 hc01.2 c d).mp hd))
        (b1.levelOK.framesLe _ (List.getElem_mem _))
  · rename_i hnlt
    have heq : cl = s.level := by
      rw [UInt32.le_iff_toNat_le] at hle; rw [UInt32.lt_iff_toNat_lt] at hnlt
      exact UInt32.toNat_inj.mp (by omega)
    have hP := framesL_last hs (by rw [heq]) hclpos
    refine ⟨hs, h.stale, h.stp, heq.symm, h.conflict, fun d hd => ?_, rfl, fun _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl,
      IrrMono.refl _, rfl, rfl, rfl, id, id⟩
    rw [hP.1]
    obtain ⟨P, hPle, hPinv⟩ := h.wi
    exact invSAt_mono (hPinv d hd) (hPle _ (List.getElem_mem _))

/-- The conflict has a single literal on the conflict level `cl`. -/
def Single (s : Solver) (c : CRef) (cl : UInt32) : Prop :=
  ∀ k1 k2, k1 < s.crefSize c → k2 < s.crefSize c → s.level' (s.crefLit c k1) = cl →
    s.level' (s.crefLit c k2) = cl → k1 = k2

/-- The clause `d` may break the watch invariant after `moveHighest01`: it is the conflict with a
  single literal on the conflict level, whose second watch is false below the conflict level until
  that literal is assigned. -/
def ExcC (s t : Solver) (c : CRef) (cl : UInt32) (d : List Lit) : Prop :=
  Single s c cl ∧ ((∃ r, c = .large r ∧ d = t.arena.litsL r) ∨
    (c = .binConflict ∧ (d = [t.conflictLit0, t.conflictLit1] ∨ d = [t.conflictLit1, t.conflictLit0])))

/-- Two positions on a level `cl` of a large clause, after a permutation whose second literal
  has the highest level of the positions `≥ 1` and is below `cl`, are equal. -/
theorem eq_of_second_low {t t2 : Solver} {r : Ref} {cl : Nat}
    (hperm : (t2.arena.litsL r).Perm (t.arena.litsL r)) (hnd : (t.arena.litsL r).Nodup)
    (hsec : ∀ k, 1 ≤ k → k < (t2.arena.size r).toNat → t2.lvl (t2.arena.lit r k) ≤ t2.lvl (t2.arena.lit r 1))
    (h0 : t2.lvl (t2.arena.lit r 1) < cl)
    {k1 k2 : Nat} (h1 : k1 < (t.arena.size r).toNat) (h2 : k2 < (t.arena.size r).toNat)
    (e1 : t2.lvl (t.arena.lit r k1) = cl) (e2 : t2.lvl (t.arena.lit r k2) = cl) : k1 = k2 := by
  have pos0 : ∀ k, k < (t.arena.size r).toNat → t2.lvl (t.arena.lit r k) = cl →
      t.arena.lit r k = t2.arena.lit r 0 := by
    intro k hk ek
    have hm : t.arena.lit r k ∈ t2.arena.litsL r := hperm.mem_iff.mpr (lit_mem_litsL _ _ _ hk)
    obtain ⟨p, hp, hpe⟩ := mem_litsL_iff.mp hm
    rcases Nat.eq_zero_or_pos p with rfl | hp1
    · exact hpe.symm
    · have := hsec p hp1 hp; rw [hpe, ek] at this; omega
  have e := (pos0 k1 h1 e1).trans (pos0 k2 h2 e2).symm
  have g1 : (t.arena.litsL r)[k1]'(by rw [length_litsL]; exact h1) = t.arena.lit r k1 := getElem_litsL _ _ _ _
  have g2 : (t.arena.litsL r)[k2]'(by rw [length_litsL]; exact h2) = t.arena.lit r k2 := getElem_litsL _ _ _ _
  exact (List.Nodup.getElem_inj hnd).mp (g1.trans (e.trans g2.symm))

/-- The state after re-ordering the watches of the conflict. -/
structure CMid2 (Φ : (Nat → Bool) → Prop) (s : Solver) (c : CRef) (cl : UInt32) (fl : Lit) (t : Solver) : Prop where
  inv : SInvA Φ t
  stale : StaleOK t
  stp : StaleC t c
  level : t.level = cl
  conflict : ConflictOK t t c
  invP : ∀ d, t.InDB d → ¬ ExcC s t c cl d → t.InvSAt (t.framesL[cl.toNat - 1]!) d
  size : t.crefSize c = s.crefSize c
  forced : ∃ k, k < s.crefSize c ∧ t.crefLit c k = fl
  flLvl : t.lvl fl = cl.toNat
  /-- the first watch is on the conflict level (for large conflicts) -/
  first : 2 < s.crefSize c → t.level' (t.crefLit c 0) = cl
  /-- the second watch has the highest level of the positions `≥ 1` (for large conflicts) -/
  second : ∀ r, c = .large r → ∀ k, 1 ≤ k → k < s.crefSize c → t.lvl (t.arena.lit r k) ≤ t.lvl (t.arena.lit r 1)
  /-- the literals are those of the conflict -/
  mem : ∀ k, k < s.crefSize c → ∃ k', k' < s.crefSize c ∧ t.crefLit c k = s.crefLit c k'
  bits : ∀ i b, t.abit i b = s.abit i b
  ana : anaSide t = anaSide s
  lvl : ∀ l, t.lvl l = s.lvl l
  mono : IrrMono s t
  marks : t.marks = s.marks
  ll : t.lastLearned = s.lastLearned
  refs : t.refsL = s.refsL
  act : ActInv s → ActInv t
  x : XInv s → XInv t

theorem MoveRel.conflictOK {s t : Solver} {r : Ref} (h : MoveRel s t r) (hc : ConflictOK s s (.large r)) :
    ConflictOK t t (.large r) := by
  obtain ⟨hl, hf⟩ := hc
  refine ⟨(h.live r).mpr hl, fun x hx => ?_⟩
  have := hf x (h.perm.mem_iff.mp hx)
  unfold IsFalse at *; rw [h.asg]; exact this

theorem conflict_move {Φ : (Nat → Bool) → Prop} {s t : Solver} {c : CRef} {cl : UInt32} (M : CMid Φ s c cl t)
    (hcl0 : cl ≠ 0) {fl : Lit} {k0 : Nat} (hk0 : k0 < s.crefSize c) (hfl : fl = s.crefLit c k0)
    (hflL : s.lvl fl = cl.toNat) (hmax : ∀ k, k < s.crefSize c → s.lvl (s.crefLit c k) ≤ cl.toNat) :
    CMid2 Φ s c cl fl (if s.crefSize c > 2 then (t.moveHighest c (s.crefSize c) cl 0).moveHighest c (s.crefSize c) cl 1
      else t) := by
  have hclpos : 0 < cl.toNat := by
    have : cl.toNat ≠ 0 := fun e => hcl0 (UInt32.toNat_inj.mp (by simpa using e)); omega
  cases c with
  | binConflict =>
    have hn : ¬ s.crefSize .binConflict > 2 := by simp [crefSize]
    simp only [hn, ite_false]
    refine ⟨M.inv, M.stale, M.stp, M.level, M.conflict, fun d hd hQ => ?_, M.size, ⟨k0, hk0, by rw [M.lits, hfl]⟩,
      by rw [M.lvl]; exact hflL, fun h => absurd h hn, fun r hr => (nomatch hr), fun k hk => ⟨k, hk, M.lits k⟩, M.bits, M.ana, M.lvl, M.mono, M.marks, M.ll, M.refs,
      M.act, M.x⟩
    rcases inDBx_or (c := .binConflict) hd with hx | ⟨_, e, _⟩ | ⟨_, hd2⟩
    · exact M.invP d hx
    · exact nomatch e
    · -- the conflict has two literals on the conflict level: both of them
      have h2 : ∀ k, s.level' (s.crefLit .binConflict k) = cl → t.lvl (t.crefLit .binConflict k) = cl.toNat := by
        intro k ek; rw [M.lits, M.lvl]; show (s.level' _).toNat = _; rw [ek]
      have hlv : ∀ j, j < 2 → t.lvl (t.crefLit .binConflict j) = cl.toNat := by
        intro j hj
        refine Classical.byContradiction fun hno => hQ ⟨fun k1 k2 h1 h2' e1 e2 => ?_, Or.inr ⟨rfl, hd2⟩⟩
        simp only [crefSize] at h1 h2'
        have a1 := h2 k1 e1; have a2 := h2 k2 e2
        rcases (by omega : k1 = 0 ∨ k1 = 1) with rfl | rfl <;>
        rcases (by omega : k2 = 0 ∨ k2 = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
        first | rfl | exact absurd a1 hno | exact absurd a2 hno
      have hfr := framesL_last M.inv (by rw [M.level]) (L := cl.toNat) hclpos
      have l0 : t.lvl t.conflictLit0 = cl.toNat := hlv 0 (by decide)
      have l1 : t.lvl t.conflictLit1 = cl.toNat := hlv 1 (by decide)
      have key : ∀ x y, t.lvl y = cl.toNat → t.InvSAt (t.framesL[cl.toNat - 1]!) [x, y] := by
        intro x y hy
        refine ⟨fun w0 w1 rest he k h1 => ?_, fun _ _ _ _ he => by simp at he⟩
        simp only [List.cons.injEq] at he; obtain ⟨-, rfl, -⟩ := he
        rw [hfr.1] at h1
        exact absurd h1 (not_propFalse_of_lvl M.inv hclpos (Nat.le_of_eq hy.symm)
          (by rw [M.level]; exact Nat.le_refl _) (Nat.le_refl _) k)
      rcases hd2 with rfl | rfl
      · exact key _ _ l1
      · exact key _ _ l0
  | large r =>
    have hlive : t.LiveRef r := M.conflict.1
    have hsz3 : 3 ≤ (t.arena.size r).toNat := (M.inv.ws.live r hlive).1
    have hsize : s.crefSize (.large r) = (t.arena.size r).toNat := by rw [← M.size]; rfl
    have hgt : s.crefSize (.large r) > 2 := by omega
    simp only [hgt, ite_true]
    rw [hsize]
    have m1 := moveHighest_rel M.inv.ws M.inv.layout hlive cl (i := 0) (by omega)
    have hlive1 : (t.moveHighest (.large r) (t.arena.size r).toNat cl 0).LiveRef r := (m1.live r).mpr hlive
    have hsz1 : ((t.moveHighest (.large r) (t.arena.size r).toNat cl 0).arena.size r).toNat = (t.arena.size r).toNat := by
      rw [m1.write.size r hlive.1]
    have m2 := moveHighest_rel m1.ws m1.layout hlive1 cl (i := 1) (by omega)
    rw [hsz1] at m2
    have mr := m1.trans m2
    have ml1 := moveHighest_ml t (.large r) (t.arena.size r).toNat cl 0
    have ml2 := moveHighest_ml (t.moveHighest (.large r) (t.arena.size r).toNat cl 0) (.large r)
      (t.arena.size r).toNat cl 1
    have hchk0 : ((t.moveHighest (.large r) (t.arena.size r).toNat cl 0).moveHighest (.large r)
        (t.arena.size r).toNat cl 1).level' (((t.moveHighest (.large r) (t.arena.size r).toNat cl 0).moveHighest
        (.large r) (t.arena.size r).toNat cl 1).arena.lit r 0) = cl := by
      refine moveHighest01_level M.inv.layout hlive.1 cl hsz3 (fun k hk => ?_) ⟨k0, ?_, ?_⟩ mr.asg
      · have := hmax k (by rw [hsize]; exact hk)
        rw [← M.lits, ← M.lvl] at this; exact this
      · rw [← hsize]; exact hk0
      · apply UInt32.toNat_inj.mp
        have := hflL; rw [hfl, ← M.lits, ← M.lvl] at this; exact this
    have hsec0 := moveHighest01_second M.inv.layout hlive.1 cl hsz3 (fun k hk => by
      have := hmax k (by rw [hsize]; exact hk)
      rw [← M.lits, ← M.lvl] at this; exact this) m1.asg
    generalize ((t.moveHighest (.large r) (t.arena.size r).toNat cl 0).moveHighest (.large r)
      (t.arena.size r).toNat cl 1) = t2 at mr ml2 hchk0 hsec0 ⊢
    have hchk : t2.level' (t2.crefLit (.large r) 0) = cl := hchk0
    have eT : ∀ l, t2.IsTrue l ↔ t.IsTrue l := by intro l; unfold IsTrue; rw [mr.asg]
    have eL : ∀ l, t2.lvl l = t.lvl l := by intro l; unfold lvl; rw [mr.asg]
    have eFr : t2.framesL = t.framesL := by unfold framesL; rw [mr.frameTrail]
    have hinv2 : SInvA Φ t2 := by
      have _hfd := mr.frameDecision
      have _hfu := mr.frameUsed
      have _hlv := anaSide_levels mr.ana
      apply sinv_extendA (s := t) M.inv mr.asg mr.vars mr.level mr.frameTrail mr.propagate mr.ws mr.layout
        (by unfold refsL; exact mr.write.chain) ?_ ?_ ?_
      · intro x hx y
        by_cases hxr : x = r
        · subst hxr; exact mr.perm.mem_iff
        · rw [mr.clauseL x hx hxr]
      · intro d hd
        rcases (inDB_iff _ _).mp hd with ⟨x, hx, rfl⟩ | ⟨a, b, hab, rfl⟩
        · refine ⟨t2.arena.litsL x, (inDB_iff _ _).mpr (Or.inl ⟨x, (mr.live x).mpr hx, rfl⟩), fun y hy => ?_⟩
          by_cases hxr : x = r
          · subst hxr; rw [← clauseL_eq_litsL] at hy ⊢; exact mr.perm.mem_iff.mp hy
          · rw [← clauseL_eq_litsL] at hy ⊢; rw [mr.clauseL x hx.1 hxr] at hy; exact hy
        · exact ⟨[a, b], (inDB_iff _ _).mpr (Or.inr ⟨a, b, (mr.bin a b).mpr hab, rfl⟩), fun _ h => h⟩
      · intro d hd
        rcases (inDB_iff _ _).mp hd with ⟨x, hx, rfl⟩ | ⟨a, b, hab, rfl⟩
        · have hx' := (mr.live x).mp hx
          by_cases hxr : x = r
          · subst hxr
            right
            exact (M.inv.db _ ((inDB_iff _ _).mpr (Or.inl ⟨x, hx', rfl⟩))).perm (fun y hy => mr.perm.mem_iff.mpr hy)
          · left
            exact (inDB_iff _ _).mpr (Or.inl ⟨x, hx', by rw [← clauseL_eq_litsL, ← clauseL_eq_litsL, mr.clauseL x hx'.1 hxr]⟩)
        · exact Or.inl ((inDB_iff _ _).mpr (Or.inr ⟨a, b, (mr.bin a b).mp hab, rfl⟩))
    have hlevel2 : t2.level = cl := by rw [mr.level, M.level]
    have hmemDB : ∀ d, t2.InDB d → ∀ y ∈ d, ∃ c', t.InDB c' ∧ y ∈ c' := by
      intro d hd y hy
      rcases (inDB_iff _ _).mp hd with ⟨x, hx, rfl⟩ | ⟨a, b, hab, rfl⟩
      · have hx' := (mr.live x).mp hx
        by_cases hxr : x = r
        · subst hxr
          refine ⟨t.arena.litsL x, (inDB_iff _ _).mpr (Or.inl ⟨x, hx', rfl⟩), ?_⟩
          rw [← clauseL_eq_litsL] at hy ⊢; exact mr.perm.mem_iff.mp hy
        · refine ⟨t.arena.litsL x, (inDB_iff _ _).mpr (Or.inl ⟨x, hx', rfl⟩), ?_⟩
          rw [← clauseL_eq_litsL, ← mr.clauseL x hx'.1 hxr]; exact hy
      · exact ⟨[a, b], (inDB_iff _ _).mpr (Or.inr ⟨a, b, (mr.bin a b).mp hab, rfl⟩), hy⟩
    have hflt : t.crefLit (.large r) k0 = fl := by rw [M.lits, hfl]
    have hflmem : fl ∈ t2.clauseL r := by
      have : fl ∈ t.clauseL r := by rw [← hflt]; exact crefLit_mem_large (by rw [M.size]; exact hk0)
      exact mr.perm.mem_iff.mpr this
    have hrr : ∀ l, t.IsTrue l → 0 < t.lvl l → t.ReasonAt l → t2.ReasonAt l := fun l hlt _ hr =>
      reasonAt_congr mr.asg (fun x hx => (mr.live x).mpr hx) (fun x hx y => by
        by_cases hxr : x = r
        · subst hxr; exact mr.perm.mem_iff
        · rw [mr.clauseL x hx.1 hxr]) (fun a b h' => (mr.bin a b).mpr h') hr (fun x hx hm => by
        by_cases hxr : x = r
        · subst hxr
          exact absurd (M.conflict.2 l (List.mem_of_mem_take hm)) (fun hf => (M.inv.core.valCons l).2 ⟨hlt, hf⟩)
        · rw [mr.clauseL x hx.1 hxr]; exact hm)
    have hstale2 : StaleOK t2 := M.stale.of_reasons (by funext l; exact propext (eT l)) (by funext l; exact eL l)
      mr.level hrr
    have hstp2 : StaleC t2 (.large r) := by
      obtain ⟨P, hP, hcP⟩ := M.stp
      have eTr : t2.trailL = t.trailL := by unfold trailL; rw [mr.asg]
      refine ⟨P, hP.of_reasons (by funext l; exact propext (eT l)) (by funext l; exact eL l) eTr hrr,
        fun k hk hl0 hlL => ?_⟩
      have hm : t2.crefLit (.large r) k ∈ t.clauseL r :=
        mr.perm.mem_iff.mp (crefLit_mem_large hk)
      obtain ⟨k', hk', hk'e⟩ := mem_litsL_iff.mp hm
      have e' : t.crefLit (.large r) k' = t2.crefLit (.large r) k := hk'e
      rw [eL, ← e'] at hl0 hlL; rw [mr.level] at hlL
      obtain ⟨q, hq, hqe⟩ := hcP k' hk' hl0 hlL
      exact ⟨q, hq, by rw [eTr, ← e']; exact hqe⟩
    have hsec : ∀ k, 1 ≤ k → k < (t.arena.size r).toNat → t2.lvl (t2.arena.lit r k) ≤ t2.lvl (t2.arena.lit r 1) := by
      intro k h1 h2; rw [eL, eL]; exact hsec0 k h1 h2
    refine ⟨hinv2, hstale2, hstp2, hlevel2, mr.conflictOK M.conflict, fun d hd hQ => ?_, ?_, ?_, by rw [eL, M.lvl]; exact hflL,
      fun _ => hchk, fun r' hr' k h1 h2 => by cases hr'; exact hsec k h1 (by rw [← hsize]; exact h2), ?_,
      fun i b => by unfold Solver.abit Solver.abits; rw [mr.asg]; exact M.bits i b, by rw [mr.ana, M.ana],
      fun l => by rw [eL, M.lvl], M.mono.trans mr.irrMono, ml2.1.trans (ml1.1.trans M.marks),
      ml2.2.1.trans (ml1.2.1.trans M.ll), by unfold refsL at *; rw [mr.write.chain]; exact M.refs,
      fun ha => (M.act ha).of_mem (by rw [(ml2.2.2.trans ml1.2.2).flags]) mr.asg mr.vars
        (ml2.2.2.trans ml1.2.2).queue (ml2.2.2.trans ml1.2.2).scores (ml2.2.2.trans ml1.2.2).stable
        (by rw [(ml2.2.2.trans ml1.2.2).flags]) (ml2.2.2.trans ml1.2.2).ukey
        (fun d hd y hy => Or.inl (hmemDB d hd y hy)), fun hx => XInv.of_moveRel mr (M.x hx)⟩
    · rw [eFr]
      rcases (inDB_iff _ _).mp hd with ⟨x, hx, hdx⟩ | ⟨a, b, hab, hdab⟩
      · have hx' := (mr.live x).mp hx
        by_cases hxr : x = r
        · subst hxr
          -- the new first watch is on the conflict level
          have hw0 : t2.lvl (t2.arena.lit x 0) = cl.toNat := by
            have := congrArg UInt32.toNat hchk; unfold level' at this; unfold lvl; exact this
          have hsz2 : 3 ≤ (t2.arena.size x).toNat := (hinv2.ws.live x hx).1
          have hcl2 : t2.arena.litsL x = t2.arena.lit x 0 :: t2.arena.lit x 1 :: (t2.arena.litsL x).drop 2 := by
            apply List.ext_getElem (by simp [length_litsL]; omega)
            intro j h1 h2
            rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | hj
            · simp [getElem_litsL]
            · simp [getElem_litsL]
            · simp only [List.getElem_cons, List.getElem_drop]
              rw [dite_eq_right (by omega), dite_eq_right (by omega)]
              congr 1; omega
          -- the conflict has two literals on the conflict level, so the second watch is on it too
          have hge1 : cl.toNat ≤ t2.lvl (t2.arena.lit x 1) := by
            refine Nat.le_of_not_lt fun h0 => hQ ⟨fun k1 k2 h1 h2 e1 e2 => ?_, Or.inl ⟨x, rfl, hdx⟩⟩
            have hlk : ∀ k, s.level' (s.crefLit (.large x) k) = cl → t2.lvl (t.arena.lit x k) = cl.toNat := by
              intro k ek
              rw [eL]; show t.lvl (t.crefLit (.large x) k) = _
              rw [M.lits, M.lvl]; show (s.level' _).toNat = _; rw [ek]
            exact eq_of_second_low mr.perm (M.inv.ws.live x hlive).2.1
              (fun k h1 h2 => hsec k h1 (by rw [← mr.write.size x hlive.1]; exact h2)) h0
              (by rw [← hsize]; exact h1) (by rw [← hsize]; exact h2) (hlk k1 e1) (hlk k2 e2)
          have hfr := framesL_last hinv2 (by rw [hlevel2]) (L := cl.toNat) (by omega)
          refine ⟨fun w0 w1 rest he k h1 => ?_, fun w0 w1 z rest he k h0 => ?_⟩
          · rw [hdx, hcl2] at he
            simp at he; obtain ⟨_, rfl, _⟩ := he
            rw [← eFr, hfr.1] at h1
            exact absurd h1 (not_propFalse_of_lvl hinv2 (by omega) hge1 (by rw [hlevel2]; exact Nat.le_refl _) (Nat.le_refl _) k)
          · rw [hdx, hcl2] at he
            simp at he; obtain ⟨rfl, _, _⟩ := he
            rw [← eFr, hfr.1] at h0
            exact absurd h0 (not_propFalse_of_lvl hinv2 (by omega) (Nat.le_of_eq hw0.symm) (by rw [hlevel2]; exact Nat.le_refl _) (Nat.le_refl _) k)
        · have e : d = t.arena.litsL x := by
            rw [hdx, ← clauseL_eq_litsL, ← clauseL_eq_litsL, mr.clauseL x hx'.1 hxr]
          have hd' : t.InDBx (.large r) d := Or.inl ⟨x, hx', fun h => hxr (by cases h; rfl), e⟩
          exact (invSAt_congr mr.asg mr.frameTrail _ d).mpr (M.invP d hd')
      · have hd' : t.InDBx (.large r) d := Or.inr ⟨a, b, (mr.bin a b).mp hab, (fun h => by cases h.1), hdab⟩
        exact (invSAt_congr mr.asg mr.frameTrail _ d).mpr (M.invP d hd')
    · show t2.crefSize (.large r) = s.crefSize (.large r)
      rw [← M.size]; show (t2.arena.size r).toNat = (t.arena.size r).toNat; rw [mr.write.size r hlive.1]
    · obtain ⟨k, hk, hkx⟩ := mem_litsL_iff.mp hflmem
      refine ⟨k, ?_, hkx⟩
      rw [hsize, ← mr.write.size r hlive.1]; exact hk
    · intro k hk
      have hm : t2.crefLit (.large r) k ∈ t.clauseL r :=
        mr.perm.mem_iff.mp (crefLit_mem_large (by
          show k < (t2.arena.size r).toNat
          rw [mr.write.size r hlive.1, ← hsize]; exact hk))
      obtain ⟨k', hk', hk'e⟩ := mem_litsL_iff.mp hm
      refine ⟨k', by rw [hsize]; exact hk', ?_⟩
      rw [← M.lits]; exact hk'e.symm

/-- Assigning `lit` with the binary reason `lit ∨ other`. -/
theorem assignBinary_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) {lit other : Lit}
    (hb : s.BinWatched lit other) (hof : s.IsFalse other) (hx : s.ValidLit lit)
    (hun : ¬ s.IsTrue lit ∧ ¬ s.IsFalse lit) :
    SInv Φ (s.assignBinary lit other) ∧
    (∀ P d, P ≤ s.trailL.length → s.InvSAt P d → (s.assignBinary lit other).InvSAt P d) ∧
    (s.assignBinary lit other).propagate = s.propagate ∧
    (∀ d, (s.assignBinary lit other).InDB d ↔ s.InDB d) ∧
    (∀ i b, AnaBit b → (s.assignBinary lit other).abit i b = true → s.abit i b = true) ∧
    anaSide (s.assignBinary lit other) = anaSide s ∧
    (s.assignBinary lit other).IsTrue lit ∧ (s.assignBinary lit other).lvl lit = s.lvl other ∧
    (∀ y, s.IsFalse y → (s.assignBinary lit other).lvl y = s.lvl y) := by
  have hbI : Implied Φ [lit, other] := hs.db _ ((inDB_iff _ _).mpr (Or.inr ⟨_, _, hb, rfl⟩))
  obtain ⟨rr, hab', hrr, hnewR⟩ := assignBinary_reason hs hof hbI
  rw [hab']
  have hlvb : (s.levelIdx (IDX other)).toNat = s.lvl other := by unfold levelIdx lvl; rfl
  have hk : (s.levelIdx (IDX other)).toNat ≤ s.level.toNat := by rw [hlvb]; exact isFalse_lvl_le hs.toA hof
  obtain ⟨a1, a2, a3, a4⟩ := assign_sinv hs (probing := s.probing) (bb := true) (rr := rr)
    (hnd := fun _ hb => absurd hb (by simp)) hx hun hk hnewR
    (fun h0 => by
      rcases hrr with rfl | hne
      · apply Implied.unit hbI
        intro y hy hne
        simp at hy
        rcases hy with rfl | rfl
        · exact absurd rfl hne
        · have h0' : s.lvl y = 0 := by rw [← hlvb, h0]; rfl
          have ht : s.IsTrue (NOT y) := by
            have := (hs.core.valCons (NOT y)).1; rw [NOT_NOT] at this; exact this.mpr hof
          exact hs.roots _ ht (by rw [hs.core.lvlVar]; exact h0')
      · exact absurd h0 hne)
  have e : (s.assign s.probing (s.levelIdx (IDX other)) true lit rr).asg =
      (s.withAssign s.probing (s.levelIdx (IDX other)) true lit rr).asg := a3.asg
  refine ⟨a1, a2, a4, fun d => inDB_congr (by rw [a3.watches]; rfl) (by rw [a3.arena]; rfl) d,
    fun i b hc hbit => assign_abit_le _ _ _ _ _ _ i b hc hbit, assign_anaSide _ _ _ _ _ _, ?_, ?_, fun y hy => ?_⟩
  · have ht := (assign_core (probing := s.probing) (level := s.levelIdx (IDX other)) (binary := true)
      (reason := rr) hs.core hx hun).2.1
    unfold IsTrue at *; rw [e]; exact ht
  · have := assign_lvl (s := s) (probing := s.probing) (level := s.levelIdx (IDX other)) (binary := true)
      (reason := rr) hs.core.sizes hx lit
    rw [ite_eq_left rfl] at this
    rw [← hlvb, ← this]; unfold lvl; rw [e]
  · have := assign_lvl (s := s) (probing := s.probing) (level := s.levelIdx (IDX other)) (binary := true)
      (reason := rr) hs.core.sizes hx y
    rw [ite_eq_right] at this
    · rw [← this]; unfold lvl; rw [e]
    · intro hi
      rcases (IDX_eq_iff y lit).mp hi with rfl | rfl
      · exact hun.2 hy
      · exact hun.1 ((hs.core.valCons lit).1.mpr hy)

theorem assignBinary_irrMono {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) {lit other : Lit}
    (hun : ¬ s.IsTrue lit ∧ ¬ s.IsFalse lit) (hx : s.ValidLit lit) : IrrMono s (s.assignBinary lit other) := by
  unfold assignBinary; dsimp only
  split <;> exact assign_irrMono hs.core hx hun

theorem assignBinary_level (s : Solver) (lit other : Lit) : (s.assignBinary lit other).level = s.level := by
  unfold assignBinary; dsimp only; split <;> exact assign_level _ _ _ _ _ _

theorem assignReference_level (s : Solver) (lit : Lit) (ref : Ref) :
    (s.assignReference lit ref).level = s.level := assign_level _ _ _ _ _ _

theorem oneLiteralOnConflictLevel_spec {Φ : (Nat → Bool) → Prop} {s : Solver} {c : CRef} (h : CPre Φ s c) :
    COut Φ s c (s.oneLiteralOnConflictLevel c) := by
  have hs := h.inv
  have hsz := crefSize_pos hs.ws h.conflict
  have hall : ∀ k, k < s.crefSize c → s.level' (s.crefLit c k) ≤ s.level := by
    intro k hk
    have := isFalse_lvl_le hs (ConflictOK.lit_false h.conflict hk)
    rw [UInt32.le_iff_toNat_le]; unfold level'; unfold lvl at this; exact this
  obtain ⟨⟨k0, hk0, hfl, hcl⟩, hmax⟩ := conflictLevelLoop_spec s c (s.crefSize c) h.levelLt hall 0 INVALID_LEVEL
    INVALID_LEVEL 0 INVALID_LIT (Nat.zero_le _) (Or.inl ⟨rfl, rfl⟩) (by omega)
  have hjump := conflictLevelLoop_jump s c (s.crefSize c) h.levelLt hall 0 INVALID_LEVEL INVALID_LEVEL 0 INVALID_LIT
    (Nat.zero_le _) (Or.inl ⟨rfl, rfl⟩) hsz
  unfold oneLiteralOnConflictLevel
  dsimp only
  generalize s.conflictLevelLoop c (s.crefSize c) 0 INVALID_LEVEL INVALID_LEVEL 0 INVALID_LIT = R at hfl hcl hmax hjump ⊢
  obtain ⟨jl, cl, on, fl⟩ := R
  dsimp only at hfl hcl hmax hjump ⊢
  -- `cl` as a natural number
  have hclN : cl.toNat = s.lvl fl := by rw [← hcl]; rfl
  have hmaxN : ∀ k, k < s.crefSize c → s.lvl (s.crefLit c k) ≤ cl.toNat := by
    intro k hk; have := UInt32.le_iff_toNat_le.mp (hmax k hk); unfold level' at this; exact this
  split
  · -- root-level conflict
    rename_i h0
    have h0' : cl = 0 := by simpa using h0
    refine Or.inl ⟨rfl, h0', rfl, ?_⟩
    apply unsat_of_root_false hs (h.conflict.implied hs.db)
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    refine ⟨ConflictOK.lit_false h.conflict hk, ?_⟩
    have := hmaxN k hk; rw [h0'] at this; simp at this; omega
  rename_i h0
  have hcl0 : cl ≠ 0 := by simpa using h0
  have hclpos : 0 < cl.toNat := by
    have : cl.toNat ≠ 0 := fun e => hcl0 (UInt32.toNat_inj.mp (by simpa using e)); omega
  have hle : cl ≤ s.level := by rw [← hcl, hfl]; exact hall k0 hk0
  have M := conflict_mid h hcl0 hle hmaxN
  have hstT : (if cl < s.level then s.backtrackAfterConflict cl else s).stable = s.stable := by
    split
    · exact backtrackAfterConflict_stable _ _
    · rfl
  generalize (if cl < s.level then s.backtrackAfterConflict cl else s) = t at M hstT ⊢
  have M2 := conflict_move M hcl0 hk0 hfl (by rw [← hclN]) hmaxN
  have hstT2 : (if s.crefSize c > 2 then (t.moveHighest c (s.crefSize c) cl 0).moveHighest c (s.crefSize c) cl 1
      else t).stable = t.stable := by
    split
    · rw [moveHighest_stable, moveHighest_stable]
    · rfl
  generalize (if s.crefSize c > 2 then (t.moveHighest c (s.crefSize c) cl 0).moveHighest c (s.crefSize c) cl 1
      else t) = t2 at M2 hstT2 ⊢
  split
  · -- analysis continues on the conflict level
    rename_i hon2
    have hnS : ¬ Single s c cl := by
      intro hS
      obtain ⟨k1, k2, a1, a2, a3, a4, a5⟩ := hjump.2.2 (by simp at hon2; omega)
      exact a3 (hS k1 k2 a1 a2 a4 a5)
    refine Or.inr (Or.inr ⟨rfl, hclpos, ⟨M2.inv, M2.stale, M2.stp, M2.level, M2.conflict,
      fun d hd => M2.invP d hd (fun hE => hnS hE.1), ?_, M2.bits, M2.ana,
      M2.mono, M2.marks, M2.ll, M2.refs, M2.act, M2.x, hstT2.trans hstT⟩, hle⟩)
    obtain ⟨k, hk, hkx⟩ := M2.forced
    exact ⟨k, by rw [M2.size]; exact hk, by rw [hkx]; exact M2.flLvl⟩
  -- the forced literal
  rename_i hon
  have hon1 : on = 1 := by have := hjump.1; simp at hon; omega
  have hjl : jl.toNat < cl.toNat := (hjump.2.1 hon1).1
  have hoth := (hjump.2.1 hon1).2
  obtain ⟨d1, d2⟩ := determineNewLevel_spec t2 jl
  generalize t2.determineNewLevel jl = D at d1 d2 ⊢
  obtain ⟨nl, s3⟩ := D
  dsimp only at d2 ⊢
  have hS3 := d1.same
  have hs3 : SInvA Φ s3 := hS3.sinvA M2.inv
  have hst3 : StaleOK s3 := hS3.staleOK M2.stale
  have hlev3 : s3.level = cl := by rw [hS3.level, M2.level]
  have hlt : nl < s3.level := by
    rw [hlev3, UInt32.lt_iff_toNat_lt]
    rcases d2 with e | e
    · rw [e]; exact hjl
    · rw [e, M2.level, UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]; simp; omega
  have hl03 : s3.level ≠ 0 := by rw [hlev3]; exact hcl0
  have eFr3 : s3.framesL = t2.framesL := by unfold framesL; rw [hS3.frameTrail]
  have hfr := framesL_last hs3 (by rw [hlev3]) hclpos
  have hP3 : ∀ d, s3.InDB d → ¬ ExcC s t2 c cl d →
      s3.InvSAt (s3.framesL[cl.toNat - 1]'(by rw [hs3.levelOK.len, hlev3]; omega)) d := by
    intro d hd hq
    rw [← hfr.1, eFr3, invSAt_congr hS3.asg hS3.frameTrail]
    exact M2.invP d ((hS3.inDB d).mp hd) hq
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, _, b13⟩ := backtrackAfterConflict_specQ hs3 hst3 hl03 hlt hP3 hfr.2
  have hm4 : IrrMono s (s3.backtrackAfterConflict nl) :=
    (M2.mono.trans (IrrMono.of_eq hS3.asg hS3.arena hS3.watches)).trans
      (IrrMono.of_keep b6 b7 b10 (fun l h1 h2 => b11 l h1 (by rw [h2]; exact Nat.zero_le _)))
  have ax4 := backtrackAfterConflict_auxSide s3 nl
  have hact4 : ActInv s → ActInv (s3.backtrackAfterConflict nl) := fun ha =>
    b13.1 (ActInv.of_key d1.actKey (M2.act ha))
  have hst4 := backtrackAfterConflict_stable s3 nl
  generalize s3.backtrackAfterConflict nl = s4 at b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 hm4 ax4 hact4 hst4 ⊢
  have hmk4 : s4.marks = s.marks := (auxSide_marks ax4).trans (d1.marks.trans M2.marks)
  have hll4 : s4.lastLearned = s.lastLearned := (auxSide_ll ax4).trans (d1.ll.trans M2.ll)
  have hrf4 : s4.refsL = s.refsL := by
    unfold refsL at *; rw [auxSide_arena ax4, hS3.arena]; exact M2.refs
  have hana4 : anaSide s4 = anaSide s := by rw [b4, d1.ana, M2.ana]
  have hc01 : s4.conflictLit0 = s.conflictLit0 ∧ s4.conflictLit1 = s.conflictLit1 := by
    have := hana4; simp only [anaSide, Prod.mk.injEq] at this
    exact ⟨this.2.2.2.2.2.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hc01' : t2.conflictLit0 = s.conflictLit0 ∧ t2.conflictLit1 = s.conflictLit1 := by
    have := M2.ana; simp only [anaSide, Prod.mk.injEq] at this
    exact ⟨this.2.2.2.2.2.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hlits4 : ∀ k, s4.crefLit c k = t2.crefLit c k := by
    intro k; cases c with
    | binConflict => simp [crefLit, hc01.1, hc01.2, hc01'.1, hc01'.2]
    | large r => show s4.arena.lit r k = t2.arena.lit r k; rw [b6, hS3.arena]
  -- the forced literal is above the new level, so unassigned; the others are at most at the jump
  -- level, so they stay false
  have hlvl4 : ∀ x, s4.lvl x = t2.lvl x := by intro x; unfold lvl; rw [b10, hS3.asg]
  have hnl : nl.toNat < cl.toNat := by have := UInt32.lt_iff_toNat_lt.mp hlt; rw [hlev3] at this; exact this
  have hjnl : jl.toNat ≤ nl.toNat := by
    rcases d2 with e | e
    · rw [e]; exact Nat.le_refl _
    · rw [e, M2.level, UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]; simp; omega
  have f1 : s4.asg.values.get! fl.toNat = 0 := by
    rcases b1.core.domain fl.toNat with h0 | hT | hF
    · exact h0
    · exfalso
      have hle := b1.levelOK.trueLe fl hT
      rw [b2, hlvl4, M2.flLvl] at hle
      omega
    · exfalso
      have hT' : s4.IsTrue (NOT fl) := by
        have := (b1.core.valCons (NOT fl)).1; rw [NOT_NOT] at this; exact this.mpr hF
      have hle := b1.levelOK.trueLe _ hT'
      rw [b1.core.lvlVar, b2, hlvl4, M2.flLvl] at hle
      omega
  have f2 : ∀ k, k < s.crefSize c → s4.crefLit c k = fl ∨ s4.IsFalse (s4.crefLit c k) := by
    intro k hk
    rw [hlits4]
    by_cases he : t2.crefLit c k = fl
    · exact Or.inl he
    · right
      obtain ⟨k', hk', hk'e⟩ := M2.mem k hk
      have hF2 : t2.IsFalse (t2.crefLit c k) := ConflictOK.lit_false M2.conflict (by rw [M2.size]; exact hk)
      have hlv : s3.lvl (NOT (t2.crefLit c k)) ≤ nl.toNat := by
        have e3 : s3.lvl (NOT (t2.crefLit c k)) = t2.lvl (t2.crefLit c k) := by
          rw [hs3.core.lvlVar]; unfold lvl; rw [hS3.asg]
        rw [e3, M2.lvl, hk'e]
        have := hoth k' hk' (by rw [← hk'e]; exact he)
        exact Nat.le_trans this hjnl
      have hT3 : s3.IsTrue (NOT (t2.crefLit c k)) := by
        have := (hs3.core.valCons (NOT (t2.crefLit c k))).1; rw [NOT_NOT] at this
        apply this.mpr; unfold IsFalse at hF2 ⊢; rw [hS3.asg]; exact hF2
      have hT4 := b11 _ hT3 hlv
      have := (b1.core.valCons (NOT (t2.crefLit c k))).1; rw [NOT_NOT] at this
      exact this.mp hT4
  have hun : ¬ s4.IsTrue fl ∧ ¬ s4.IsFalse fl := by unfold IsTrue IsFalse; rw [f1]; simp [VAL_TRUE, VAL_FALSE]
  have hsize4 : s4.crefSize c = s.crefSize c := by
    rw [← M2.size]; cases c with
    | binConflict => rfl
    | large r => show (s4.arena.size r).toNat = (t2.arena.size r).toNat; rw [b6, hS3.arena]
  have hdb4 : ∀ d, s4.InDB d ↔ t2.InDB d := fun d => (b5 d).trans (hS3.inDB d)
  have hx4 : XInv s → XInv s4 := fun hx => ((d1.xinv (M2.x hx))).congr b6 b7 (anaSide_li b4)
  have hbits4 : ∀ i b, s4.abit i b = s.abit i b := by
    intro i b; unfold Solver.abit Solver.abits; rw [b9, hS3.asg]; exact M2.bits i b
  -- the result relation for the final assignment
  have fin : ∀ (u : Solver), SInv Φ u → (∀ P d, P ≤ s4.trailL.length → s4.InvSAt P d → u.InvSAt P d) →
      u.propagate = s4.propagate → (∀ d, u.InDB d ↔ s4.InDB d) →
      (∀ i b, AnaBit b → u.abit i b = true → s4.abit i b = true) → anaSide u = anaSide s4 →
      IrrMono s4 u → u.marks = s4.marks → u.lastLearned = s4.lastLearned → u.arena = s4.arena →
      (ActInv s4 → ActInv u) → u.stable = s4.stable → u.level = s4.level →
      (∀ d, u.InDB d → ExcC s t2 c cl d → u.InvS d) →
      LOut Φ s u ∧ u.clause = s.clause ∧ u.level < s.level ∧ LKey u = LKey s := by
    intro u hu hinvP hprop hdb hbit hana hmu hum hul hua hau hus hlu hexc
    have hlr : ∀ r, u.LiveRef r → u.arena.redundant r = false → s4.LiveRef r ∧ s4.arena.redundant r = false := by
      intro r hr hred
      refine ⟨?_, ?_⟩
      · unfold LiveRef refsL at hr ⊢; rw [hua] at hr; exact hr
      · rw [hua] at hred; exact hred
    refine ⟨⟨hu, fun d hd => ?_, fun i b hb hub => by rw [← hbits4]; exact hbit i b hb hub, ?_, hm4.trans hmu,
      hum.trans hmk4, fun hl => hl.congr (hul.trans hll4) (by unfold refsL at *; rw [hua]; exact hrf4),
      fun r hr => by unfold refsL at *; rw [hua]; rw [hrf4]; exact hr, fun _ ha => hau (hact4 ha),
      fun hx => (hx4 hx).of_new (anaSide_li hana) (LiveSub.of_arena hua) (fun x hx => by unfold refsL at *; rw [hua]; exact hx)
        (fun d hd => Or.inl ((hdb d).mp hd)) (rsn_of_arena hua),
      hus.trans (hst4.trans (d1.hq.2.2.1.trans (hstT2.trans hstT)))⟩,
      ?_, ?_, ?_⟩
    · by_cases hE : ExcC s t2 c cl d
      · exact hexc d hd hE
      · unfold InvS; rw [hprop]; exact hinvP _ d b1.levelOK.propLe (b3 d ((hdb d).mp hd) hE)
    · rw [anaRest_of_ana hana, anaRest_of_ana hana4]
    · have := hana.trans hana4; simp only [anaSide, Prod.mk.injEq] at this; exact this.1
    · rw [hlu, b2, UInt32.lt_iff_toNat_lt]
      have := UInt32.le_iff_toNat_le.mp hle
      omega
    · exact anaSide_li (hana.trans hana4)
  cases c with
  | binConflict =>
    obtain ⟨hb, _, _⟩ := M2.conflict
    obtain ⟨k, hk, hkx⟩ := M2.forced
    have hk2 : k < 2 := by simpa [crefSize] using hk
    have hbin4 : s4.BinWatched t2.conflictLit0 t2.conflictLit1 := by
      have := (hdb4 [t2.conflictLit0, t2.conflictLit1]).mpr ((inDB_iff _ _).mpr (Or.inr ⟨_, _, hb, rfl⟩))
      rcases (inDB_iff _ _).mp this with ⟨r, hr, hr'⟩ | ⟨x, y, hxy, hxy'⟩
      · exfalso
        have := (b1.ws.live r hr).1
        have : (s4.arena.litsL r).length = 2 := by rw [← hr']; rfl
        rw [length_litsL] at this; omega
      · simp at hxy'; obtain ⟨rfl, rfl⟩ := hxy'; exact hxy
    obtain ⟨_, hv0, hv1, hne⟩ := b1.ws.bin _ _ hbin4
    have hsym := (b1.ws.bin _ _ hbin4).1
    have e0 : s4.conflictLit0 = t2.conflictLit0 := by rw [hc01.1, hc01'.1]
    have e1 : s4.conflictLit1 = t2.conflictLit1 := by rw [hc01.2, hc01'.2]
    -- the forced literal is one of the two, `other` is the other one
    have hcases : (fl = t2.conflictLit0 ∧ s4.conflictLit0 ^^^ s4.conflictLit1 ^^^ fl = t2.conflictLit1) ∨
        (fl = t2.conflictLit1 ∧ s4.conflictLit0 ^^^ s4.conflictLit1 ^^^ fl = t2.conflictLit0) := by
      rw [e0, e1]
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · left; simp [crefLit] at hkx; subst hkx
        refine ⟨rfl, ?_⟩
        rw [UInt32.xor_comm (t2.conflictLit0) (t2.conflictLit1), UInt32.xor_assoc, UInt32.xor_self, UInt32.xor_zero]
      · right; simp [crefLit] at hkx; subst hkx
        refine ⟨rfl, ?_⟩
        rw [UInt32.xor_assoc, UInt32.xor_self, UInt32.xor_zero]
    have hfalse_other : ∀ y, (y = t2.conflictLit0 ∨ y = t2.conflictLit1) → y ≠ fl → s4.IsFalse y := by
      intro y hy hne
      rcases hy with rfl | rfl
      · rcases f2 0 (by simp [crefSize]) with h' | h'
        · simp [crefLit, e0] at h'; exact absurd h' hne
        · simpa [crefLit, e0] using h'
      · rcases f2 1 (by simp [crefSize]) with h' | h'
        · simp [crefLit, e1] at h'; exact absurd h' hne
        · simpa [crefLit, e1] using h'
    -- the conflict after assigning the forced literal: it is true at the level of the other one
    have excBin : ∀ d, ExcC s t2 .binConflict cl d → ∀ (u : Solver) (o : Lit), SInv Φ u → u.IsTrue fl →
        u.lvl fl = u.lvl o → ((fl = t2.conflictLit0 ∧ o = t2.conflictLit1) ∨
          (fl = t2.conflictLit1 ∧ o = t2.conflictLit0)) → u.InvS d := by
      intro d hE u o hu hT hlv ho
      obtain ⟨_, ⟨_, e, _⟩ | ⟨_, hd⟩⟩ := hE
      · exact nomatch e
      have hfo : fl ≠ o := by
        rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne
        · exact Ne.symm hne
      have hnF : ¬ u.IsFalse fl := fun hf => (hu.core.valCons fl).2 ⟨hT, hf⟩
      unfold InvS
      have k1 : u.InvSAt u.propagate [fl, o] := invSAt_true_first hu.levelOK hu.core rfl hT (Nat.le_of_eq hlv)
      have k2 : u.InvSAt u.propagate [o, fl] :=
        ⟨fun w0 w1 rest he k h1 => by
          simp only [List.cons.injEq] at he; obtain ⟨-, rfl, -⟩ := he; exact absurd h1.1 hnF,
         fun _ _ _ _ he => by simp at he⟩
      rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hd with rfl | rfl
      · exact k1
      · exact k2
      · exact k2
      · exact k1
    right; left
    refine ⟨rfl, ?_⟩
    rcases hcases with ⟨hf0, ho⟩ | ⟨hf1, ho⟩
    · dsimp only; rw [ho]
      have hof := hfalse_other _ (Or.inr rfl) (by rw [hf0]; exact Ne.symm hne)
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := assignBinary_spec b1 (by rw [hf0]; exact hbin4)
        hof (by rw [hf0]; exact hv0) hun
      exact fin _ a1 a2 a3 a4 a5 a6 (assignBinary_irrMono b1 hun (by rw [hf0]; exact hv0))
        (assignBinary_aux _ _ _).1 (assignBinary_aux _ _ _).2.1 (assignBinary_aux _ _ _).2.2
        (fun ha => ha.assignBinary b1.core (by rw [hf0]; exact hv0) hun
          (ha.nv ((inDB_iff _ _).mpr (Or.inr ⟨_, _, hbin4, rfl⟩)) (by rw [hf0]; simp) (by rw [hf0]; exact hv0)) _)
        (assignBinary_stable _ _ _) (assignBinary_level _ _ _)
        (fun d _ hE => excBin d hE _ _ a1 a7 (by rw [a8, a9 _ hof]) (Or.inl ⟨hf0, rfl⟩))
    · dsimp only; rw [ho]
      have hof := hfalse_other _ (Or.inl rfl) (by rw [hf1]; exact hne)
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := assignBinary_spec b1 (by rw [hf1]; exact hsym)
        hof (by rw [hf1]; exact hv1) hun
      exact fin _ a1 a2 a3 a4 a5 a6 (assignBinary_irrMono b1 hun (by rw [hf1]; exact hv1))
        (assignBinary_aux _ _ _).1 (assignBinary_aux _ _ _).2.1 (assignBinary_aux _ _ _).2.2
        (fun ha => ha.assignBinary b1.core (by rw [hf1]; exact hv1) hun
          (ha.nv ((inDB_iff _ _).mpr (Or.inr ⟨_, _, hsym, rfl⟩)) (by rw [hf1]; simp) (by rw [hf1]; exact hv1)) _)
        (assignBinary_stable _ _ _) (assignBinary_level _ _ _)
        (fun d _ hE => excBin d hE _ _ a1 a7 (by rw [a8, a9 _ hof]) (Or.inr ⟨hf1, rfl⟩))
  | large r =>
    right; left
    refine ⟨rfl, ?_⟩
    dsimp only
    obtain ⟨hl2, _⟩ := M2.conflict
    have hl4 : s4.LiveRef r := by unfold LiveRef refsL at *; rw [b6, hS3.arena]; exact hl2
    obtain ⟨k, hk, hkx⟩ := M2.forced
    have hmem : fl ∈ s4.clauseL r := by
      rw [← hkx, ← hlits4]; exact crefLit_mem_large (by rw [hsize4]; exact hk)
    have hvfl : s4.ValidLit fl := (b1.ws.live r hl4).2.2.2.2.2.2 fl hmem
    -- the first watch is on the conflict level, so it is the forced literal
    have hsz3 : 3 ≤ (s4.arena.size r).toNat := (b1.ws.live r hl4).1
    have h0fl : s4.crefLit (.large r) 0 = fl := by
      have hgt : s.crefSize (.large r) > 2 := by rw [← hsize4]; exact hsz3
      have hl0 : t2.level' (t2.crefLit (.large r) 0) = cl := M2.first hgt
      rcases f2 0 (by omega) with h' | h'
      · exact h'
      · exfalso
        have hT : s4.IsTrue (NOT (s4.crefLit (.large r) 0)) := by
          have := (b1.core.valCons (NOT (s4.crefLit (.large r) 0))).1; rw [NOT_NOT] at this; exact this.mpr h'
        have hle := b1.levelOK.trueLe _ hT
        rw [b1.core.lvlVar, b2, hlits4] at hle
        have e : s4.lvl (t2.crefLit (.large r) 0) = cl.toNat := by
          unfold lvl; rw [b10, hS3.asg]; unfold level' at hl0; rw [hl0]
        rw [e] at hle
        have := UInt32.lt_iff_toNat_lt.mp hlt; rw [hlev3] at this; omega
    have hmem2 : fl ∈ (s4.clauseL r).take 2 := by
      rw [mem_take2 (by omega)]; exact Or.inl h0fl.symm
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := assignReference_spec b1 hl4 hmem2 hvfl hun (fun y hy hne => by
      obtain ⟨j, hj, rfl⟩ := mem_litsL_iff.mp hy
      rcases f2 j (by rw [← hsize4]; exact hj) with h' | h'
      · exact absurd h' hne
      · exact h')
    refine fin _ a1 a2 a4 (fun d => inDB_congr (by rw [a3.watches]; rfl) (by rw [a3.arena]; rfl) d)
      (fun i b hc hbit => assign_abit_le _ _ _ _ _ _ i b hc hbit) (assign_anaSide _ _ _ _ _ _)
      (assign_irrMono b1.core hvfl hun) (assign_marks _ _ _ _ _ _) (assign_lastLearned _ _ _ _ _ _)
      (assign_arena _ _ _ _ _ _)
      (fun ha => ha.assign b1.core hvfl hun (ha.nv ((inDB_iff _ _).mpr (Or.inl ⟨r, hl4, rfl⟩)) hmem hvfl) _ _ _ _)
      (assignReference_stable _ _ _) (assignReference_level _ _ _) (fun d _ hE => ?_)
    -- the conflict: its forced literal is now true at the level of the second watch
    obtain ⟨_, ⟨r', hr', hdr⟩ | ⟨hb, _⟩⟩ := hE
    rotate_left
    · cases hb
    cases hr'
    obtain ⟨w0, w1, rest, hd⟩ : ∃ w0 w1 rest, s4.arena.litsL r = w0 :: w1 :: rest := by
      have hlen : 3 ≤ (s4.arena.litsL r).length := by rw [length_litsL]; exact hsz3
      rcases hv : s4.arena.litsL r with _ | ⟨w0, _ | ⟨w1, rest⟩⟩
      · rw [hv] at hlen; simp at hlen
      · rw [hv] at hlen; simp at hlen
      · exact ⟨w0, w1, rest, rfl⟩
    obtain ⟨e0, e1⟩ := litsL_cons2 hd
    have hw0 : w0 = fl := e0.symm.trans h0fl
    have hne01 : w0 ≠ w1 := by
      have hnd := (b1.ws.live r hl4).2.1
      rw [clauseL_eq_litsL, hd] at hnd
      exact fun e => (List.nodup_cons.mp hnd).1 (by rw [e]; simp)
    have hw1F : s4.IsFalse w1 := by
      rcases f2 1 (by rw [← hsize4]; show 1 < (s4.arena.size r).toNat; omega) with h' | h'
      · exact absurd (hw0.trans (e1.symm.trans h').symm) hne01
      · rw [← e1]; exact h'
    have ha4 : s4.arena = t2.arena := by rw [b6, hS3.arena]
    unfold InvS
    rw [hdr, ← ha4, hd]
    refine invSAt_true_first a1.levelOK a1.core rfl (by rw [hw0]; exact a5) ?_
    rw [hw0, a7 _ hw1F]
    rcases a6 with e | ⟨z, hz, hne, e⟩
    · rw [e]; exact Nat.zero_le _
    · rw [e]
      obtain ⟨k, hk, rfl⟩ := mem_litsL_iff.mp hz
      have hk0 : k ≠ 0 := by intro e'; subst e'; exact hne h0fl
      have := M2.second r rfl k (by omega) (by rw [← hsize4]; exact hk)
      have ek : s4.arena.lit r k = t2.arena.lit r k := hlits4 k
      have e1' : s4.arena.lit r 1 = t2.arena.lit r 1 := hlits4 1
      rw [hlvl4, hlvl4, ← e1, ek, e1']; exact this

end Solver
end LeanKissat
