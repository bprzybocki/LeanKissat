import LeanKissat.Proofs.SearchProp

/-!
# Backtracking
-/

namespace LeanKissat
namespace Solver
open Arena

/-- Literals kept by backtracking. -/
def keepB (a0 : Asg) (newLevel : UInt32) (l : Lit) : Bool :=
  Decidable.decide (a0.aLevel.get! (IDX l).toNat ≤ newLevel)

/-- The processed segment of the trail. -/
def segB (a0 : Asg) (newEnd p : Nat) : List Lit := (a0.trail.view.drop newEnd).take (p - newEnd)

def removedB (a0 : Asg) (newLevel : UInt32) (newEnd p : Nat) : List Lit :=
  (segB a0 newEnd p).filter (fun l => !keepB a0 newLevel l)
def keptB (a0 : Asg) (newLevel : UInt32) (newEnd p : Nat) : List Lit :=
  (segB a0 newEnd p).filter (keepB a0 newLevel)

structure BLInv (a0 : Asg) (newLevel : UInt32) (newEnd : Nat) (a : Asg) (p q : Nat) : Prop where
  size : a.trail.size = a0.trail.size
  le : newEnd ≤ p
  pl : p ≤ a0.trail.size
  hq : q = newEnd + (keptB a0 newLevel newEnd p).length
  take : a.trail.view.take q = a0.trail.view.take newEnd ++ keptB a0 newLevel newEnd p
  drop : a.trail.view.drop p = a0.trail.view.drop p
  aLevel : a.aLevel = a0.aLevel
  aReason : a.aReason = a0.aReason
  aBits : a.aBits = a0.aBits
  vsize : a.values.size = a0.values.size
  values : ∀ j, a.values.get! j =
    if ∃ l ∈ removedB a0 newLevel newEnd p, j = l.toNat ∨ j = (NOT l).toNat then 0 else a0.values.get! j
  unassigned : a.unassigned = a0.unassigned + UInt32.ofNat (removedB a0 newLevel newEnd p).length
  unflushed : a.unflushed = a0.unflushed
  /-- kept literals record their new trail position (`a->trail = j - begin`) -/
  atrSz : a.aTrail.size = a0.aTrail.size
  atrK : ∀ j l, (keptB a0 newLevel newEnd p)[j]? = some l → (IDX l).toNat < a0.aTrail.size →
    a.aTrail.get! (IDX l).toNat = UInt32.ofNat (newEnd + j)
  atrO : ∀ i, (∀ l ∈ keptB a0 newLevel newEnd p, (IDX l).toNat ≠ i) → a.aTrail.get! i = a0.aTrail.get! i

theorem segB_succ (a0 : Asg) (newEnd p : Nat) (h1 : newEnd ≤ p) (h2 : p < a0.trail.view.length) :
    segB a0 newEnd (p + 1) = segB a0 newEnd p ++ [a0.trail.view[p]] := by
  unfold segB
  rw [show p + 1 - newEnd = (p - newEnd) + 1 by omega, List.take_add_one]
  congr
  rw [List.getElem?_drop]
  rw [show newEnd + (p - newEnd) = p by omega, List.getElem?_eq_getElem h2]
  rfl

theorem take_set_succ (L : List Lit) (q : Nat) (x : Lit) (hq : q < L.length) :
    (L.set q x).take (q + 1) = L.take q ++ [x] := by
  apply List.ext_getElem (by simp; omega)
  intro j h1 h2
  simp only [List.getElem_take, List.getElem_set, List.getElem_append]
  by_cases e : j < q
  · simp [show q ≠ j by omega]; intro h; omega
  · have : j = q := by simp at h1; omega
    subst this; simp; intro h; omega

theorem backtrackLoop_spec (a0 : Asg) (newLevel : UInt32) (newEnd : Nat)
    (hvalid : ∀ l ∈ a0.trail.view, l.toNat < a0.values.size ∧ (NOT l).toNat < a0.values.size)
    (hnd : (a0.trail.view.map IDX).Nodup)
    (f : U32Vec) (n : Nat) (hn : n < 2 ^ 30)
    (a : Asg) (s : Solver) (p q : Nat) :
    BLInv a0 newLevel newEnd a p q → s.flags = f →
    let r := backtrackLoop a s newLevel p q a0.trail.size
    BLInv a0 newLevel newEnd r.1 a0.trail.size r.2.2 ∧ r.2.1.flags = f ∧ r.2.1.stable = s.stable ∧
      ((∀ l ∈ a0.trail.view, keepB a0 newLevel l = false → actF f (IDX l).toNat = true ∧ (IDX l).toNat < n) →
        DecF f a n s.queue s.scores s.stable → DecF f r.1 n r.2.1.queue r.2.1.scores r.2.1.stable) := by
  fun_induction backtrackLoop a s newLevel p q a0.trail.size with
  | case1 a s p q hp lit idx level hkeep a' ih =>
    intro h hf
    suffices hB : BLInv a0 newLevel newEnd a' (p + 1) (q + 1) by
      obtain ⟨i1, i2, i3, i4⟩ := ih hB hf
      exact ⟨i1, i2, i3, fun hact hd => i4 hact (hd.mono (fun _ _ => rfl) (fun _ _ h1 h2 => ⟨h1, h2⟩) (fun _ _ => rfl))⟩
    have hlen : p < a0.trail.view.length := by simpa using hp
    have hsz : p < a.trail.view.length := by simp [h.size]; exact hp
    have hdp : a.trail.view[p] = a0.trail.view[p] := by
      have := congrArg (fun L => L[0]?) h.drop
      simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hsz,
        List.getElem?_eq_getElem hlen, Option.some.injEq] at this
      exact this
    have hlit : lit = a0.trail.view[p] := by
      simp only [lit, U32Vec.get!_eq_view, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hsz, Option.getD_some]; exact hdp
    have hk : keepB a0 newLevel a0.trail.view[p] = true := by
      unfold keepB; rw [← hlit, ← h.aLevel]; simpa using hkeep
    have hseg := segB_succ a0 newEnd p h.le hlen
    have hkept : keptB a0 newLevel newEnd (p + 1) = keptB a0 newLevel newEnd p ++ [a0.trail.view[p]] := by
      unfold keptB; rw [hseg, List.filter_append]; simp [hk]
    have hrem : removedB a0 newLevel newEnd (p + 1) = removedB a0 newLevel newEnd p := by
      unfold removedB; rw [hseg, List.filter_append]; simp [hk]
    have hqp : q ≤ p := by
      have := h.hq
      have : (keptB a0 newLevel newEnd p).length ≤ (segB a0 newEnd p).length := List.length_filter_le _ _
      have : (segB a0 newEnd p).length ≤ p - newEnd := by unfold segB; simp; omega
      have := h.le
      omega
    have hqv : q < a.trail.view.length := by omega
    -- the kept literals so far are other variables than `lit`
    have hdistK : ∀ l ∈ keptB a0 newLevel newEnd p, IDX l ≠ IDX lit := by
      have hnd' : ((segB a0 newEnd (p + 1)).map IDX).Nodup := by
        refine List.Nodup.sublist (List.Sublist.map _ ?_) hnd
        unfold segB; exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
      rw [hseg, List.map_append, List.nodup_append] at hnd'
      intro l hl e
      have hl' : l ∈ segB a0 newEnd p := (List.mem_filter.mp hl).1
      exact hnd'.2.2 _ (List.mem_map_of_mem hl') (IDX a0.trail.view[p]) (by simp) (by rw [e, hlit])
    refine ⟨?_, by have := h.le; omega, by omega, ?_, ?_, ?_, h.aLevel, h.aReason, h.aBits, h.vsize,
      by rw [hrem]; exact h.values, by rw [hrem]; exact h.unassigned, h.unflushed,
      by simp [a', h.atrSz], ?_, ?_⟩
    · simp [a', h.size]
    · rw [hkept, h.hq]; simp; omega
    · show (a.trail.set! q lit).view.take (q + 1) = _
      rw [U32Vec.view_set!, take_set_succ _ _ _ hqv, h.take, hkept, hlit]; simp
    · show (a.trail.set! q lit).view.drop (p + 1) = _
      rw [U32Vec.view_set!, List.drop_set_of_lt (by omega)]
      have := congrArg (List.drop 1) h.drop
      simpa [List.drop_drop, Nat.add_comm] using this
    · intro j l hj hsz
      show (a.aTrail.set! (IDX lit).toNat (UInt32.ofNat q)).get! (IDX l).toNat = _
      rw [hkept] at hj
      by_cases hjl : j < (keptB a0 newLevel newEnd p).length
      · rw [List.getElem?_append_left hjl] at hj
        have hne : IDX l ≠ IDX lit := hdistK l (List.mem_of_getElem? hj)
        rw [U32Vec.get!_set!_ne _ _ _ _ (fun e => hne (UInt32.toNat_inj.mp e).symm)]
        exact h.atrK j l hj hsz
      · rw [List.getElem?_append_right (by omega)] at hj
        have hj0 : j - (keptB a0 newLevel newEnd p).length = 0 := by
          cases e : j - (keptB a0 newLevel newEnd p).length with
          | zero => rfl
          | succ k => rw [e] at hj; simp at hj
        rw [hj0] at hj
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        rw [← hj, ← hlit]
        rw [U32Vec.get!_set!_self _ _ _ (by rw [h.atrSz]; rw [← hj, ← hlit] at hsz; exact hsz), h.hq]
        congr 1; omega
    · intro i hi
      show (a.aTrail.set! (IDX lit).toNat (UInt32.ofNat q)).get! i = _
      have hi' : (IDX lit).toNat ≠ i := hi lit (by rw [hkept, hlit]; simp)
      rw [U32Vec.get!_set!_ne _ _ _ _ hi']
      exact h.atrO i (fun l hl => hi l (by rw [hkept]; exact List.mem_append_left _ hl))
  | case2 a s p q hp lit idx level hkeep notLit a' s' ih =>
    intro h hf
    have hlen0 : p < a0.trail.view.length := by simpa using hp
    have hsz0 : p < a.trail.view.length := by simp [h.size]; exact hp
    have hlit0 : lit = a0.trail.view[p] := by
      have hdp : a.trail.view[p] = a0.trail.view[p] := by
        have := congrArg (fun L => L[0]?) h.drop
        simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hsz0,
          List.getElem?_eq_getElem hlen0, Option.some.injEq] at this
        exact this
      simp only [lit, U32Vec.get!_eq_view, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hsz0, Option.getD_some]; exact hdp
    have hk0 : keepB a0 newLevel a0.trail.view[p] = false := by
      unfold keepB; rw [← hlit0, ← h.aLevel]; simpa using hkeep
    have hv0 := hvalid _ (List.getElem_mem hlen0)
    rw [← hlit0] at hv0
    have hA : ∀ v, v ≠ idx.toNat → asgF a' v = asgF a v := by
      intro v hv
      unfold asgF
      show (((a.values.set! lit.toNat 0).set! notLit.toNat 0).get! (2 * v) != 0) = _
      have e1 : 2 * v ≠ lit.toNat := by intro e; apply hv; have := IDX_toNat lit; simp only [idx]; omega
      have e2 : 2 * v ≠ notLit.toNat := by
        intro e; apply hv; have := IDX_toNat (NOT lit); rw [IDX_NOT] at this; simp only [idx, notLit] at *; omega
      rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm e2), ByteArray.get!_set!_ne _ _ _ _ (Ne.symm e1)]
    have hs' : s'.flags = f ∧ s'.stable = s.stable ∧ s'.queue = (if s.stable then s.queue else s.queue.addUnassignedBack idx) ∧
        s'.scores = (if s.stable then (if !s.scores.contains idx then s.scores.push idx else s.scores) else s.scores) := by
      cases hst : s.stable
      · simp [s', hst, hf]
      · by_cases hc : (!s.scores.contains idx) = true
        · simp [s', hst, hc, hf]
        · simp [s', hst, hc, hf]
    obtain ⟨s1, s2, s3, s4⟩ := hs'
    suffices hB : BLInv a0 newLevel newEnd a' (p + 1) q by
      obtain ⟨i1, i2, i3, i4⟩ := ih hB s1
      refine ⟨i1, i2, i3.trans s2, fun hact hd => i4 hact ?_⟩
      obtain ⟨ha1, ha2⟩ := hact _ (List.getElem_mem hlen0) hk0
      rw [← hlit0] at ha1 ha2
      rw [s2, s3, s4]; exact DecF.unassign hd idx ha2 ha1 a' hA hn
    have hlen : p < a0.trail.view.length := by simpa using hp
    have hsz : p < a.trail.view.length := by simp [h.size]; exact hp
    have hdp : a.trail.view[p] = a0.trail.view[p] := by
      have := congrArg (fun L => L[0]?) h.drop
      simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hsz,
        List.getElem?_eq_getElem hlen, Option.some.injEq] at this
      exact this
    have hlit : lit = a0.trail.view[p] := by
      simp only [lit, U32Vec.get!_eq_view, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hsz, Option.getD_some]; exact hdp
    have hk : keepB a0 newLevel a0.trail.view[p] = false := by
      unfold keepB; rw [← hlit, ← h.aLevel]; simpa using hkeep
    have hseg := segB_succ a0 newEnd p h.le hlen
    have hkept : keptB a0 newLevel newEnd (p + 1) = keptB a0 newLevel newEnd p := by
      unfold keptB; rw [hseg, List.filter_append]; simp [hk]
    have hrem : removedB a0 newLevel newEnd (p + 1) = removedB a0 newLevel newEnd p ++ [a0.trail.view[p]] := by
      unfold removedB; rw [hseg, List.filter_append]; simp [hk]
    have hv := hvalid _ (List.getElem_mem hlen)
    have hremlen : (removedB a0 newLevel newEnd p).length ≤ p - newEnd := by
      have : (removedB a0 newLevel newEnd p).length ≤ (segB a0 newEnd p).length := List.length_filter_le _ _
      have : (segB a0 newEnd p).length ≤ p - newEnd := by unfold segB; simp; omega
      omega
    refine ⟨h.size, by have := h.le; omega, by omega, by rw [hkept]; exact h.hq,
      by rw [hkept]; exact h.take, ?_, h.aLevel, h.aReason, h.aBits, ?_, ?_, ?_, h.unflushed,
      h.atrSz, by rw [hkept]; exact h.atrK, by rw [hkept]; exact h.atrO⟩
    · have := congrArg (List.drop 1) h.drop
      simpa [List.drop_drop, Nat.add_comm, a'] using this
    · simp [a', h.vsize]
    · intro j
      show ((a.values.set! lit.toNat 0).set! notLit.toNat 0).get! j = _
      rw [ByteArray.get!_set!, ByteArray.get!_set!, h.values j, hrem]
      simp only [ByteArray.size_set!', h.vsize]
      rw [← hlit] at hv ⊢
      by_cases e1 : notLit.toNat = j
      · rw [ite_eq_left ⟨e1, hv.2⟩, ite_eq_left ⟨lit, by simp, Or.inr e1.symm⟩]
      · rw [ite_eq_right (fun h => e1 h.1)]
        by_cases e2 : lit.toNat = j
        · rw [ite_eq_left ⟨e2, hv.1⟩, ite_eq_left ⟨lit, by simp, Or.inl e2.symm⟩]
        · rw [ite_eq_right (fun h => e2 h.1)]
          have : (∃ l ∈ removedB a0 newLevel newEnd p ++ [lit], j = l.toNat ∨ j = (NOT l).toNat) ↔
              (∃ l ∈ removedB a0 newLevel newEnd p, j = l.toNat ∨ j = (NOT l).toNat) := by
            constructor
            · rintro ⟨l, hl, hj⟩
              rcases List.mem_append.mp hl with hl | hl
              · exact ⟨l, hl, hj⟩
              · simp at hl; subst hl
                rcases hj with hj | hj
                · exact absurd hj.symm e2
                · exact absurd hj.symm e1
            · rintro ⟨l, hl, hj⟩; exact ⟨l, List.mem_append_left _ hl, hj⟩
          simp only [this]
    · show a.unassigned + 1 = _
      rw [hrem, List.length_append, List.length_singleton, h.unassigned, UInt32.ofNat_add, UInt32.add_assoc]
      rfl
  | case3 a s p q hp =>
    intro h hf
    have : p = a0.trail.size := by have := h.pl; omega
    subst this
    exact ⟨h, hf, rfl, fun _ hd => hd⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- The tail of `backtrackWithoutUpdatingPhases`. -/
def btFinish (newLevel : UInt32) (newEnd : Nat) (r : Asg × Solver × Nat) : Solver :=
  match r with
  | (a, s, q) => { s with asg := { a with trail := a.trail.shrink q }, level := newLevel, propagate := newEnd }

theorem backtrack_eq (s : Solver) (newLevel : UInt32) (h : s.level ≠ newLevel) :
    s.backtrackWithoutUpdatingPhases newLevel =
      btFinish newLevel (s.frameTrailAt (UInt32.ofNat (newLevel.toNat + 1))).toNat
        (backtrackLoop s.asg ({ s.shrinkFrames (newLevel.toNat + 1) with asg := {} }) newLevel
          (s.frameTrailAt (UInt32.ofNat (newLevel.toNat + 1))).toNat
          (s.frameTrailAt (UInt32.ofNat (newLevel.toNat + 1))).toNat s.asg.trail.size) := by
  unfold backtrackWithoutUpdatingPhases
  have : (s.level == newLevel) = false := by simpa using h
  rw [ite_eq_right (by simp [this])]
  rfl

/-- Fields not touched by the backtracking loop. -/
structure BTS (r s : Solver) : Prop where
  arena : r.arena = s.arena
  watches : r.watches = s.watches
  delayed : r.delayed = s.delayed
  vars : r.vars = s.vars
  frameTrail : r.frameTrail = s.frameTrail
  options : r.options = s.options
  importLit : r.importLit = s.importLit
  inconsistent : r.inconsistent = s.inconsistent
  c0 : r.conflictLit0 = s.conflictLit0
  c1 : r.conflictLit1 = s.conflictLit1
  flags : r.flags = s.flags
  frameDecision : r.frameDecision = s.frameDecision
  frameUsed : r.frameUsed = s.frameUsed
  levels : r.levels = s.levels
  shrinkable : r.shrinkable = s.shrinkable
  analyzed : r.analyzed = s.analyzed

theorem BTS.refl (s : Solver) : BTS s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem BTS.trans {a b c : Solver} (h1 : BTS a b) (h2 : BTS b c) : BTS a c :=
  ⟨h1.arena.trans h2.arena, h1.watches.trans h2.watches, h1.delayed.trans h2.delayed,
   h1.vars.trans h2.vars, h1.frameTrail.trans h2.frameTrail, h1.options.trans h2.options,
   h1.importLit.trans h2.importLit, h1.inconsistent.trans h2.inconsistent, h1.c0.trans h2.c0,
   h1.c1.trans h2.c1, h1.flags.trans h2.flags, h1.frameDecision.trans h2.frameDecision,
   h1.frameUsed.trans h2.frameUsed, h1.levels.trans h2.levels, h1.shrinkable.trans h2.shrinkable, h1.analyzed.trans h2.analyzed⟩

theorem backtrackLoop_s (a : Asg) (s : Solver) (newLevel : UInt32) (p q stop : Nat) :
    BTS (backtrackLoop a s newLevel p q stop).2.1 s := by
  fun_induction backtrackLoop a s newLevel p q stop with
  | case1 => assumption
  | case2 a s p q hp lit idx level hkeep notLit a' s' ih =>
    refine ih.trans ?_
    simp only [s']
    split
    · split
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact BTS.refl _
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | case3 => exact BTS.refl _

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem frameTrailAt_eq (s : Solver) (hL : s.LevelOK) (j : Nat) (hj : j < s.level.toNat) :
    (s.frameTrailAt (UInt32.ofNat (j + 1))).toNat = s.framesL[j]'(by rw [hL.len]; exact hj) := by
  have hlen := hL.len
  unfold framesL at hlen ⊢
  simp only [List.getElem_map, List.getElem_drop]
  unfold frameTrailAt
  have hv : j + 1 < s.frameTrail.view.length := by simp at hlen; simp; omega
  rw [U32Vec.get!_eq_view, List.getD_eq_getElem?_getD]
  have : (UInt32.ofNat (j + 1)).toNat = j + 1 := by
    simp; have := s.level.toNat_lt; omega
  rw [this, List.getElem?_eq_getElem hv, Option.getD_some]
  congr 1; simp [Nat.add_comm]

/-- Relation between a state and the state after backtracking. -/
structure BTRel (s t : Solver) (newLevel : UInt32) : Prop where
  arena : t.arena = s.arena
  watches : t.watches = s.watches
  delayed : t.delayed = s.delayed
  vars : t.vars = s.vars
  options : t.options = s.options
  importLit : t.importLit = s.importLit
  inconsistent : t.inconsistent = s.inconsistent
  aLevel : t.asg.aLevel = s.asg.aLevel
  aReason : t.asg.aReason = s.asg.aReason
  aBits : t.asg.aBits = s.asg.aBits
  trueTo : ∀ l, t.IsTrue l → s.IsTrue l
  falseTo : ∀ l, t.IsFalse l → s.IsFalse l
  keep : ∀ l, s.IsTrue l → s.lvl l ≤ newLevel.toNat → t.IsTrue l
  unflushed : t.asg.unflushed = s.asg.unflushed
  flags : t.flags = s.flags
  dec : ActF s.flags s.asg s.vars.toNat → DecF s.flags s.asg s.vars.toNat s.queue s.scores s.stable →
    DecF t.flags t.asg t.vars.toNat t.queue t.scores t.stable
  act : ∀ f, ActF f s.asg s.vars.toNat → ActF f t.asg s.vars.toNat ∧ NSame f s.asg f t.asg s.vars.toNat
  trailK : ∃ K, t.trailL = s.trailL.take t.propagate ++ K ∧
    ∀ x ∈ K, x ∈ s.trailL.drop t.propagate ∧ s.lvl x ≤ newLevel.toNat
  frameT : t.frameTrail = s.frameTrail.shrink (newLevel.toNat + 1)
  frameD : t.frameDecision = s.frameDecision.shrink (newLevel.toNat + 1)

theorem countP_le_of_sorted : ∀ (L : List Nat) (k p : Nat), L.Pairwise (· ≤ ·) → (hk : k < L.length) →
    p < L[k] → L.countP (· ≤ p) = (L.take k).countP (· ≤ p)
  | [], _, _, _, hk, _ => by simp at hk
  | x :: xs, 0, p, hs, _, hp => by
    simp only [List.getElem_cons_zero] at hp
    simp only [List.take_zero, List.countP_nil]
    rw [List.countP_eq_zero]
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · simp; omega
    · have := (List.pairwise_cons.mp hs).1 y hy; simp; omega
  | x :: xs, k + 1, p, hs, hk, hp => by
    simp only [List.getElem_cons_succ] at hp
    rw [List.take_succ_cons, List.countP_cons, List.countP_cons,
      countP_le_of_sorted xs k p (List.pairwise_cons.mp hs).2 (by simpa using hk) hp]

theorem countP_take_sorted : ∀ (L : List Nat) (k p : Nat), L.Pairwise (· ≤ ·) → (hk : k < L.length) →
    L[k] ≤ p → (L.take k).countP (· ≤ p) = k
  | [], _, _, _, hk, _ => by simp at hk
  | x :: xs, 0, p, _, _, _ => by simp
  | x :: xs, k + 1, p, hs, hk, hp => by
    simp only [List.getElem_cons_succ] at hp
    have hx : x ≤ xs[k]'(by simpa using hk) :=
      (List.pairwise_cons.mp hs).1 _ (List.getElem_mem _)
    rw [List.take_succ_cons, List.countP_cons,
      countP_take_sorted xs k p (List.pairwise_cons.mp hs).2 (by simpa using hk) hp]
    simp; omega

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem mem_take_pos {L : List Lit} {N : Nat} {l : Lit} (h : l ∈ L.take N) :
    ∃ p, p < N ∧ L[p]? = some l := by
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp h
  rw [List.getElem?_take] at hp
  split at hp
  · exact ⟨p, by assumption, hp⟩
  · simp at hp

theorem le_of_mem_take_sorted {L : List Nat} (hs : L.Pairwise (· ≤ ·)) {k : Nat} (hk : k < L.length)
    {f : Nat} (hf : f ∈ L.take k) : f ≤ L[k] := by
  have e := List.take_append_drop k L
  rw [← e] at hs
  have hmem : L[k] ∈ L.drop k := by
    rw [List.mem_iff_getElem]; exact ⟨0, by simp; omega, by simp⟩
  exact (List.pairwise_append.mp hs).2.2 f hf _ hmem

theorem lt_of_mem_take_strict {L : List Nat} (hs : L.Pairwise (· < ·)) {k : Nat} (hk : k < L.length)
    {f : Nat} (hf : f ∈ L.take k) : f < L[k] := by
  have e := List.take_append_drop k L
  rw [← e] at hs
  have hmem : L[k] ∈ L.drop k := by
    rw [List.mem_iff_getElem]; exact ⟨0, by simp; omega, by simp⟩
  exact (List.pairwise_append.mp hs).2.2 f hf _ hmem

/-- A literal before position `N` and a literal from position `N` on have different variables. -/
theorem idx_ne_of_take_drop {L : List Lit} (hnd : (L.map IDX).Nodup) {N p : Nat} {l k : Lit}
    (hp : p < N) (hl : L[p]? = some l) (hk : k ∈ L.drop N) : IDX k ≠ IDX l := by
  intro e
  have h2 : ((L.take N ++ L.drop N).map IDX).Nodup := by rw [List.take_append_drop]; exact hnd
  rw [List.map_append, List.nodup_append] at h2
  have hlm : l ∈ L.take N := by
    rw [List.mem_iff_getElem?]; exact ⟨p, by rw [List.getElem?_take, ite_eq_left hp]; exact hl⟩
  exact h2.2.2 _ (List.mem_map_of_mem hlm) _ (List.mem_map_of_mem hk) e.symm

/-- Backtracking, with the watch invariant for the clauses satisfying `Q`. -/
theorem backtrack_specQ {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInvA Φ s) (hst : StaleOK s) {newLevel : UInt32}
    (hlt : newLevel < s.level) {P : Nat} {Q : List Lit → Prop} (hP : ∀ c, s.InDB c → Q c → s.InvSAt P c)
    (hPle : s.framesL[newLevel.toNat]'(by rw [hs.levelOK.len]; exact UInt32.lt_iff_toNat_lt.mp hlt) ≤ P) :
    let t := s.backtrackWithoutUpdatingPhases newLevel
    SInv Φ t ∧ t.level = newLevel ∧
    t.propagate = s.framesL[newLevel.toNat]'(by rw [hs.levelOK.len]; exact UInt32.lt_iff_toNat_lt.mp hlt) ∧
    (∀ c, t.InDB c → Q c → t.InvS c) ∧ BTRel s t newLevel := by
  intro t
  have hL := hs.levelOK
  have hlt' : newLevel.toNat < s.level.toNat := UInt32.lt_iff_toNat_lt.mp hlt
  have hfl : newLevel.toNat < s.framesL.length := by rw [hL.len]; exact hlt'
  generalize hN : s.framesL[newLevel.toNat] = N at hPle ⊢
  have hNeq : (s.frameTrailAt (UInt32.ofNat (newLevel.toNat + 1))).toNat = N := by
    rw [frameTrailAt_eq s hL _ hlt', hN]
  have hNp : N ≤ s.propagate := by rw [← hN]; exact hL.framesLe _ (List.getElem_mem _)
  have hNt : N ≤ s.asg.trail.size := by have := hL.propLe; rw [length_trailL] at this; omega
  have ht : t = btFinish newLevel N (backtrackLoop s.asg ({ s.shrinkFrames (newLevel.toNat + 1) with asg := {} })
      newLevel N N s.asg.trail.size) := by
    simp only [t]; rw [backtrack_eq s newLevel (by intro e; rw [e] at hlt; exact UInt32.lt_irrefl _ hlt), hNeq]
  have hvalid : ∀ l ∈ s.asg.trail.view, l.toNat < s.asg.values.size ∧ (NOT l).toNat < s.asg.values.size := by
    intro l hl
    have hv := hs.rsizes.valid (hs.core.trailTrue l hl)
    have := hs.core.sizes.1
    exact ⟨by have := validLit_lt hv; omega, by have := validLit_lt (validLit_not hv); omega⟩
  have hinit : BLInv s.asg newLevel N s.asg N N := by
    refine ⟨rfl, Nat.le_refl _, hNt, by simp [keptB, segB], by simp [keptB, segB], rfl, rfl, rfl, rfl,
      rfl, fun j => by simp [removedB, segB], by simp [removedB, segB], rfl, rfl,
      fun j l hj => by simp [keptB, segB] at hj, fun i _ => rfl⟩
  obtain ⟨bl, blf, bls, bld⟩ := backtrackLoop_spec s.asg newLevel N hvalid hs.rsizes.nodup s.flags s.vars.toNat hs.ws.varsBound s.asg
    ({ s.shrinkFrames (newLevel.toNat + 1) with asg := {} }) N N hinit rfl
  have bs := backtrackLoop_s s.asg ({ s.shrinkFrames (newLevel.toNat + 1) with asg := {} }) newLevel N N
    s.asg.trail.size
  generalize backtrackLoop s.asg ({ s.shrinkFrames (newLevel.toNat + 1) with asg := {} })
    newLevel N N s.asg.trail.size = r at bl blf bls bld bs ht
  obtain ⟨af, s2, q⟩ := r
  simp only at bl blf bls bld bs
  have tA : t.asg = { af with trail := af.trail.shrink q } := by rw [ht]; rfl
  have tL : t.level = newLevel := by rw [ht]; rfl
  have tP : t.propagate = N := by rw [ht]; rfl
  have tS : BTS t s2 := by rw [ht]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have tFr : t.frameTrail = s.frameTrail.shrink (newLevel.toNat + 1) := by
    rw [(tS.trans bs).frameTrail]; rfl
  have tFd : t.frameDecision = s.frameDecision.shrink (newLevel.toNat + 1) := by
    rw [(tS.trans bs).frameDecision]; rfl
  have tFu : t.frameUsed = s.frameUsed.shrink (newLevel.toNat + 1) := by
    rw [(tS.trans bs).frameUsed]; rfl
  have tLv : t.levels = s.levels := by
    rw [(tS.trans bs).levels]; rfl
  -- the removed literals
  have btake := bl.take
  have bval := bl.values
  have bun := bl.unassigned
  have bq := bl.hq
  have bLev := bl.aLevel
  have bRea := bl.aReason
  have bBit := bl.aBits
  have bvs := bl.vsize
  generalize hR : removedB s.asg newLevel N s.asg.trail.size = R at bval bun
  generalize hK : keptB s.asg newLevel N s.asg.trail.size = K at btake bq
  have tVal : t.asg.values = af.values := by rw [tA]
  have eTr : t.trailL = s.trailL.take N ++ K := by
    unfold trailL; rw [tA]; simp only [U32Vec.view_shrink]; exact btake
  have eVal : ∀ j, t.asg.values.get! j =
      if ∃ l ∈ R, j = l.toNat ∨ j = (NOT l).toNat then 0 else s.asg.values.get! j := by
    intro j; rw [tVal]; exact bval j
  have eLev : t.asg.aLevel = s.asg.aLevel := by rw [tA]; exact bLev
  have elvl : ∀ l, t.lvl l = s.lvl l := by intro l; simp [lvl, eLev]
  have hseg : segB s.asg N s.asg.trail.size = s.trailL.drop N := by
    unfold segB trailL; apply List.take_of_length_le; simp
  have hRmem : ∀ x ∈ R, x ∈ s.trailL.drop N ∧ newLevel.toNat < s.lvl x := by
    intro x hx
    rw [← hR] at hx; unfold removedB at hx; rw [hseg] at hx
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    refine ⟨h1, ?_⟩
    simp [keepB] at h2; unfold lvl; exact UInt32.lt_iff_toNat_lt.mp h2
  have hKmem : ∀ x ∈ K, x ∈ s.trailL.drop N ∧ s.lvl x ≤ newLevel.toNat := by
    intro x hx
    rw [← hK] at hx; unfold keptB at hx; rw [hseg] at hx
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    refine ⟨h1, ?_⟩
    simp [keepB] at h2; unfold lvl; exact UInt32.le_iff_toNat_le.mp h2
  have hsplit : ∀ x ∈ s.trailL.drop N, x ∈ R ∨ x ∈ K := by
    intro x hx
    by_cases hk : keepB s.asg newLevel x = true
    · right; rw [← hK]; unfold keptB; rw [hseg]; exact List.mem_filter.mpr ⟨hx, hk⟩
    · left; rw [← hR]; unfold removedB; rw [hseg]; exact List.mem_filter.mpr ⟨hx, by simpa using hk⟩
  -- zeroed literals
  have hZ : ∀ l, (∃ x ∈ R, l.toNat = x.toNat ∨ l.toNat = (NOT x).toNat) → newLevel.toNat < s.lvl l := by
    rintro l ⟨x, hx, hl⟩
    have := (hRmem x hx).2
    have e : IDX l = IDX x := by
      rcases hl with hl | hl
      · rw [UInt32.toNat_inj.mp hl]
      · rw [UInt32.toNat_inj.mp hl, IDX_NOT]
    unfold lvl at *; rw [e]; exact this
  have eT : ∀ l, t.IsTrue l ↔ ¬ (∃ x ∈ R, l.toNat = x.toNat ∨ l.toNat = (NOT x).toNat) ∧ s.IsTrue l := by
    intro l; unfold IsTrue; rw [eVal]
    split
    · rename_i h; simp [h, VAL_TRUE]
    · rename_i h; simp [h]
  have eF : ∀ l, t.IsFalse l ↔ ¬ (∃ x ∈ R, l.toNat = x.toNat ∨ l.toNat = (NOT x).toNat) ∧ s.IsFalse l := by
    intro l; unfold IsFalse; rw [eVal]
    split
    · rename_i h; simp [h, VAL_FALSE]
    · rename_i h; simp [h]
  have hlow : ∀ l, s.lvl l ≤ newLevel.toNat → (t.IsTrue l ↔ s.IsTrue l) := by
    intro l hl; rw [eT]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨fun hz => by have := hZ l hz; omega, h⟩
  have hlowF : ∀ l, s.lvl l ≤ newLevel.toNat → (t.IsFalse l ↔ s.IsFalse l) := by
    intro l hl; rw [eF]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨fun hz => by have := hZ l hz; omega, h⟩
  -- frames
  have hsorted := hL.sorted
  have eFr : t.framesL = s.framesL.take newLevel.toNat := by
    unfold framesL; rw [tFr, U32Vec.view_shrink, List.drop_take, List.map_take]; simp
  have hpushLow : ∀ p, p < N → t.pushLevel p = s.pushLevel p := by
    intro p hp
    unfold pushLevel; rw [eFr]
    exact (countP_le_of_sorted s.framesL newLevel.toNat p hsorted hfl (by rw [hN]; exact hp)).symm
  have hpushHigh : ∀ p, N ≤ p → t.pushLevel p = newLevel.toNat := by
    intro p hp
    unfold pushLevel; rw [eFr]
    exact countP_take_sorted s.framesL newLevel.toNat p hsorted hfl (by rw [hN]; exact hp)
  have hpushS : ∀ p, p < N → s.pushLevel p ≤ newLevel.toNat := by
    intro p hp; rw [← hpushLow p hp]
    unfold pushLevel; rw [eFr]
    exact Nat.le_trans List.countP_le_length (by simp; omega)
  have hsplitT : s.trailL = s.trailL.take N ++ s.trailL.drop N := (List.take_append_drop _ _).symm
  have hprefix : ∀ p l, p < N → s.trailL[p]? = some l → s.lvl l ≤ newLevel.toNat := by
    intro p l hp hl
    exact Nat.le_trans (hL.pushLe p l hl) (hpushS p hp)
  have hZn : ∀ l, (∃ x ∈ R, (NOT l).toNat = x.toNat ∨ (NOT l).toNat = (NOT x).toNat) ↔
      (∃ x ∈ R, l.toNat = x.toNat ∨ l.toNat = (NOT x).toNat) := by
    intro l
    simp only [toNat_eq_iff]
    constructor
    · rintro ⟨x, hx, h | h⟩
      · exact ⟨x, hx, Or.inr (by rw [← h, NOT_NOT])⟩
      · exact ⟨x, hx, Or.inl (NOT_inj h)⟩
    · rintro ⟨x, hx, h | h⟩
      · exact ⟨x, hx, Or.inr (by rw [h])⟩
      · exact ⟨x, hx, Or.inl (by rw [h, NOT_NOT])⟩
  -- every true literal of `t` has level at most `newLevel` and is on `t`'s trail or root
  have hTlvl : ∀ l, t.IsTrue l → s.lvl l ≤ newLevel.toNat ∧ (l ∈ t.trailL ∨ s.lvl l = 0) := by
    intro l hl
    obtain ⟨hz, hs'⟩ := (eT l).mp hl
    rcases hs.core.trueOnTrail l hs' with hm | h0
    · rw [hsplitT] at hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨p, hp, hpl⟩ := mem_take_pos hm
        exact ⟨hprefix p l hp hpl, Or.inl (by rw [eTr]; exact List.mem_append_left _ hm)⟩
      · rcases hsplit l hm with hr | hk
        · exact absurd ⟨l, hr, Or.inl rfl⟩ hz
        · exact ⟨(hKmem l hk).2, Or.inl (by rw [eTr]; exact List.mem_append_right _ hk)⟩
    · exact ⟨by omega, Or.inr h0⟩
  have hvars : t.vars = s.vars := (tS.trans bs).vars
  have hcore : t.Core := by
    have hc := hs.core
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l
      rw [eT, eF, eF, hZn]
      have := hc.valCons l
      constructor
      · constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, this.1.mp h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, this.1.mpr h2⟩
      · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact this.2 ⟨h1, h2⟩
    · intro l hl
      rcases (hTlvl l hl).2 with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [elvl]; exact h)
    · intro l hl
      rw [eTr] at hl
      rcases List.mem_append.mp hl with hm | hm
      · obtain ⟨p, hp, hpl⟩ := mem_take_pos hm
        exact (hlow l (hprefix p l hp hpl)).mpr (hc.trailTrue l (List.mem_of_getElem? hpl))
      · have hk := hKmem l hm
        exact (hlow l hk.2).mpr (hc.trailTrue l (List.mem_of_mem_drop hk.1))
    · intro l; rw [elvl, elvl]; exact hc.lvlVar l
    · have := hc.sizes; unfold Sizes at *; rw [hvars, tVal, bvs, eLev]; exact this
    · intro j; rw [eVal]; split
      · exact Or.inl rfl
      · exact hc.domain j
  have hTN : (s.trailL.take N).length = N := by
    rw [List.length_take]; have := length_trailL s; omega
  have hlevel : t.LevelOK := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [tFu, tFr, U32Vec.size_shrink, U32Vec.size_shrink, hL.usz],
      fun v hv => by
        -- shrinking keeps the listed nonzero counters
        rw [tFu, U32Vec.get!_shrink] at hv
        rw [tLv]
        split at hv
        · exact hL.uin v hv
        · exact absurd rfl hv, ?_⟩
    · intro l hl; rw [tL, elvl]; exact (hTlvl l hl).1
    · intro p l hp
      rw [eTr] at hp
      by_cases hpN : p < N
      · rw [List.getElem?_append_left (by omega)] at hp
        rw [List.getElem?_take] at hp
        simp only [hpN, ite_true] at hp
        rw [elvl, hpushLow p hpN]; exact hL.pushLe p l hp
      · rw [List.getElem?_append_right (by omega)] at hp
        have hk := hKmem l (List.mem_of_getElem? hp)
        rw [elvl, hpushHigh p (by omega)]; exact hk.2
    · rw [eFr]; exact hsorted.sublist (List.take_sublist _ _)
    · rw [eFr, tL, List.length_take]; omega
    · intro f hf; rw [eFr] at hf; rw [tP, ← hN]; exact le_of_mem_take_sorted hsorted hfl hf
    · rw [tP, eTr, List.length_append, hTN]; omega
    · rw [eFr]; exact hL.strict.sublist (List.take_sublist _ _)
    · intro f hf; rw [eFr] at hf; rw [eTr, List.length_append, hTN]
      have := lt_of_mem_take_strict hL.strict hfl hf; rw [hN] at this; omega
    · rw [tFr, U32Vec.size_shrink]; have := hL.frames0; omega
    · rw [tFd, tFr, U32Vec.size_shrink, U32Vec.size_shrink, hL.fsz]
    · -- the decisions of the kept levels are kept, at their frame starts
      have eRea : t.asg.aReason = s.asg.aReason := by rw [tA]; exact bRea
      have eBit : t.asg.aBits = s.asg.aBits := by rw [tA]; exact bBit
      have hfN : ∀ L, 0 < L → L ≤ newLevel.toNat → ∀ f, s.framesL[L - 1]? = some f →
          t.framesL[L - 1]? = some f ∧ f < N := by
        intro L hL0 hLn f hf
        have hlt : L - 1 < newLevel.toNat := by omega
        refine ⟨by rw [eFr, List.getElem?_take, ite_eq_left hlt]; exact hf, ?_⟩
        have hmem : f ∈ s.framesL.take newLevel.toNat := by
          rw [List.mem_iff_getElem?]; exact ⟨L - 1, by rw [List.getElem?_take, ite_eq_left hlt]; exact hf⟩
        have := lt_of_mem_take_strict hL.strict hfl hmem; rw [hN] at this; exact this
      have htN : ∀ f, f < N → t.trailL[f]? = s.trailL[f]? := by
        intro f hf
        rw [eTr, List.getElem?_append_left (by rw [hTN]; exact hf), List.getElem?_take, ite_eq_left hf]
      obtain ⟨D1, D2⟩ := hL.dec
      refine ⟨fun l ht hp hb hr => ?_, fun L hL0 hLn => ?_⟩
      · have hs' : s.IsTrue l := ((eT l).mp ht).2
        rw [elvl] at hp
        have hb' : s.isBinaryReason (IDX l) = false := by
          have : t.isBinaryReason (IDX l) = s.isBinaryReason (IDX l) := by
            simp only [isBinaryReason, abit, abits, eBit]
          rw [← this]; exact hb
        have hr' : s.reasonIdx (IDX l) = DECISION_REASON := by
          have : t.reasonIdx (IDX l) = s.reasonIdx (IDX l) := by simp only [reasonIdx, eRea]
          rw [← this]; exact hr
        obtain ⟨f, hf1, hf2⟩ := D1 l hs' hp hb' hr'
        have hle := (hTlvl l ht).1
        obtain ⟨g1, g2⟩ := hfN (s.lvl l) hp hle f hf1
        rw [elvl]
        exact ⟨f, g1, by rw [htN f g2]; exact hf2⟩
      · rw [tL] at hLn
        obtain ⟨f, hf1, hf2, hf3⟩ := D2 L hL0 (by omega)
        obtain ⟨g1, g2⟩ := hfN L hL0 hLn f hf1
        have hd : t.frameDecision.get! L = s.frameDecision.get! L := by
          rw [tFd, U32Vec.get!_shrink, ite_eq_left (by omega)]
        refine ⟨f, g1, by rw [hd, htN f g2]; exact hf2, by rw [hd, elvl]; exact hf3⟩
    · -- trail positions: the prefix keeps its positions, the kept literals get their new ones
      have eAT : t.asg.aTrail = af.aTrail := by rw [tA]
      refine ⟨by rw [eLev, eAT, bl.atrSz]; exact hL.tpos.size, fun p l hp hl => ?_⟩
      have hlt : t.IsTrue l := hcore.trailTrue l (List.mem_of_getElem? hp)
      have hsT := ((eT l).mp hlt).2
      have hIdx : (IDX l).toNat < s.asg.aTrail.size := by
        have hv := hs.rsizes.valid hsT
        have := hs.core.sizes.2; have := hL.tpos.size; unfold ValidLit at hv; omega
      rw [elvl] at hl
      unfold trailIdx; rw [eAT]
      rw [eTr] at hp
      by_cases hpN : p < N
      · rw [List.getElem?_append_left (by omega), List.getElem?_take, ite_eq_left hpN] at hp
        have hnotK : ∀ k ∈ keptB s.asg newLevel N s.asg.trail.size, (IDX k).toNat ≠ (IDX l).toNat := by
          intro k hk e
          rw [hK] at hk
          exact idx_ne_of_take_drop hs.rsizes.nodup hpN hp (hKmem k hk).1 (UInt32.toNat_inj.mp e)
        rw [bl.atrO _ hnotK]
        exact hL.tpos.pos p l hp hl
      · rw [List.getElem?_append_right (by omega), hTN] at hp
        have hKlen : K.length ≤ (s.trailL.drop N).length := by
          rw [← hK]; unfold keptB; rw [hseg]; exact List.length_filter_le _ _
        have hpK := (List.getElem?_eq_some_iff.mp hp).1
        have hT32 := trail_size_lt hs.core hs.rsizes
        have hlen := length_trailL s
        rw [bl.atrK (p - N) l (by rw [hK]; exact hp) hIdx,
          UInt32.toNat_ofNat_of_lt' (by
            have : UInt32.size = 2 ^ 32 := rfl
            simp only [List.length_drop] at hKlen; rw [hlen] at hKlen; omega)]
        omega
  have hbts := tS.trans bs
  have tWa : t.watches = s.watches := hbts.watches
  have tAr : t.arena = s.arena := hbts.arena
  have tDe : t.delayed = s.delayed := hbts.delayed
  have tOp : t.options = s.options := hbts.options
  have tIm : t.importLit = s.importLit := hbts.importLit
  have tIn : t.inconsistent = s.inconsistent := hbts.inconsistent
  have hW : t.WatchStruct := WatchStruct.congr tWa tAr tDe hvars hs.ws
  have eE : t.entries = s.entries := by funext l; simp [entries, watchesOf, tWa]
  have eLive : ∀ r, t.LiveRef r ↔ s.LiveRef r := by intro r; simp [LiveRef, refsL, tAr]
  have eCl : ∀ r, t.clauseL r = s.clauseL r := by intro r; simp [clauseL, tAr]
  have eB : ∀ a b, t.BinWatched a b ↔ s.BinWatched a b := by intro a b; simp [BinWatched, eE]
  have hdb : ∀ c, t.InDB c ↔ s.InDB c := inDB_congr tWa tAr
  have eRO : ∀ l, t.reasonOf l = s.reasonOf l := by
    intro l; simp [reasonOf, reasonIdx, tA, bRea]
  have eBO : ∀ l, t.binOf l = s.binOf l := by
    intro l; simp [binOf, isBinaryReason, abit, abits, tA, bBit]
  have hkeepIff : ∀ l, keepB s.asg newLevel l = true ↔ s.lvl l ≤ newLevel.toNat := by
    intro l; simp [keepB, lvl, UInt32.le_iff_toNat_le]
  have hfilt : t.trailL = s.trailL.filter (keepB s.asg newLevel) := by
    rw [eTr]
    conv => rhs; rw [hsplitT]
    rw [List.filter_append, ← hK]
    unfold keptB; rw [hseg]
    congr 1
    symm; rw [List.filter_eq_self]
    intro l hl
    obtain ⟨p, hp, hpl⟩ := mem_take_pos hl
    exact (hkeepIff l).mpr (hprefix p l hp hpl)
  have hante : ∀ l x, s.lvl l ≤ newLevel.toNat → s.Ante l x → t.Ante l x := by
    intro l x hl ⟨a1, a2, a3⟩
    refine ⟨(hlowF _ (by omega)).mpr a1, by rw [elvl, elvl]; exact a2, fun hp => ?_⟩
    rw [elvl] at hp
    have hb := a3 hp
    unfold Before at *; rw [hfilt]
    have := hb.filter (keepB s.asg newLevel)
    have hk1 : keepB s.asg newLevel (NOT x) = true := by
      rw [hkeepIff, hs.core.lvlVar]; omega
    have hk2 : keepB s.asg newLevel l = true := (hkeepIff l).mpr hl
    simpa [List.filter, hk1, hk2] using this
  have hreasons : t.ReasonOK := by
    intro l hl hlv
    obtain ⟨hz, hs'⟩ := (eT l).mp hl
    have hll := (hTlvl l hl).1
    rw [elvl] at hlv
    unfold ReasonAt
    rw [eRO, eBO]
    have hstr : s.ReasonAt l := hst.strict hs' hlv (by have := UInt32.lt_iff_toNat_lt.mp hlt; omega)
    rcases hstr with e | ⟨b1, b3⟩ | ⟨b1, b2, b3, b4, b6⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl ⟨b1, hante _ _ hll b3.1, by rw [elvl]; exact b3.2.1, by rw [elvl, elvl]; exact b3.2.2⟩)
    · refine Or.inr (Or.inr ⟨b1, (eLive _).mpr b2, by rw [eCl]; exact b3, fun x hx hne => ?_, ?_⟩)
      · rw [eCl] at hx
        exact hante _ _ hll (b4 x hx hne)
      · obtain ⟨y, hy, hne, he⟩ := b6
        exact ⟨y, by rw [eCl]; exact hy, hne, by rw [elvl, elvl]; exact he⟩
  have hbinImp : BinImplied Φ t := by
    intro l hl hlv hb
    obtain ⟨_, hs'⟩ := (eT l).mp hl
    rw [elvl] at hlv; rw [eBO] at hb; rw [eRO]
    exact hs.binImp l hs' hlv hb
  have hroots : RootImplied Φ t := by
    intro l hl hlv
    rw [elvl] at hlv
    exact hs.roots l ((eT l).mp hl).2 hlv
  have hKsub : K.Sublist (s.trailL.drop N) := by
    rw [← hK]; unfold keptB; rw [hseg]; exact List.filter_sublist
  have hRsub : R.Sublist (s.trailL.drop N) := by
    rw [← hR]; unfold removedB; rw [hseg]; exact List.filter_sublist
  have htsub : t.trailL.Sublist s.trailL := by
    rw [eTr]; conv => rhs; rw [hsplitT]
    exact List.Sublist.append_left hKsub _
  have hrs := hs.rsizes
  have hactT : ∀ f, ActF f s.asg s.vars.toNat → ActF f t.asg s.vars.toNat ∧ NSame f s.asg f t.asg s.vars.toNat := by
    have hS : (R.map (fun x => (IDX x).toNat)).Nodup := by
      have h1 : (R.map IDX).Nodup :=
        (hrs.nodup.sublist (List.Sublist.map _ (hRsub.trans (List.drop_sublist _ _))))
      have := List.Pairwise.map (R := fun a b : UInt32 => a ≠ b) (S := fun a b : Nat => a ≠ b)
        UInt32.toNat (fun a b hab e => hab (UInt32.toNat_inj.mp e)) h1
      rw [List.map_map] at this
      exact this
    have hSv : ∀ v ∈ R.map (fun x => (IDX x).toNat), v < s.vars.toNat ∧ asgF s.asg v = true ∧
        s.asg.aLevel.get! v ≠ 0 := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      have hxt : s.IsTrue x := hs.core.trailTrue x (List.mem_of_mem_drop (hRsub.subset hx))
      refine ⟨hs.rsizes.valid hxt, ?_, ?_⟩
      · unfold asgF
        rcases two_mul_idx x with e | e <;> rw [e]
        · unfold IsTrue at hxt; rw [hxt]; decide
        · have hf := (hs.core.valCons x).1.mp hxt
          unfold IsFalse at hf; rw [hf]; decide
      · have := (hRmem x hx).2
        unfold lvl at this
        intro e; rw [e] at this; simp at this
    have hpt : ∀ v, asgF t.asg v =
        (asgF s.asg v && !((R.map (fun x => (IDX x).toNat)).contains v)) := by
      intro v
      unfold asgF
      rw [eVal]
      have hiff : (∃ l ∈ R, 2 * v = l.toNat ∨ 2 * v = (NOT l).toNat) ↔
          (R.map (fun x => (IDX x).toNat)).contains v = true := by
        simp only [List.contains_iff_mem, List.mem_map]
        constructor
        · rintro ⟨x, hx, h⟩
          refine ⟨x, hx, ?_⟩
          have h1 := IDX_toNat x
          have h2 := IDX_toNat (NOT x); rw [IDX_NOT] at h2
          rcases h with h | h <;> omega
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, hx, two_mul_idx x⟩
      by_cases hz : ∃ l ∈ R, 2 * v = l.toNat ∨ 2 * v = (NOT l).toNat
      · rw [ite_eq_left hz, hiff.mp hz]; simp
      · rw [ite_eq_right hz]
        have : (R.map (fun x => (IDX x).toNat)).contains v = false := by
          cases h : (R.map (fun x => (IDX x).toNat)).contains v
          · rfl
          · exact absurd (hiff.mpr h) hz
        rw [this]; simp
    intro f h
    exact actF_unassign h _ hS hSv hpt (by rw [tA, List.length_map]; exact bun)
      (by have := hs.ws.varsBound; omega) (by rw [tA]; exact bLev)
  have hrsizes : t.ReasonSizes := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hvars, tA]; simp only; rw [bRea]; exact hrs.1
    · rw [hvars, tA]; simp only; rw [bBit]; exact hrs.2.1
    · intro j hj; rw [hvars] at hj; rw [eVal]; split
      · rfl
      · exact hrs.2.2.1 j hj
    · exact hrs.nodup.sublist (List.Sublist.map _ htsub)
    · -- the unflushed counter: root-level literals are kept
      have hu : t.asg.unflushed = s.asg.unflushed := by rw [tA]; exact bl.unflushed
      rw [ufCount_iff, hfilt, List.countP_filter, hu, ← (ufCount_iff s).mp hrs.ufc]
      apply List.countP_congr
      intro l _
      rw [elvl]
      cases e : s.lvl l == 0
      · simp
      · have : s.lvl l = 0 := by simpa using e
        have hk : keepB s.asg newLevel l = true := (hkeepIff l).mpr (by omega)
        simp [hk]
  have hsinv : SInv Φ t := ⟨hcore, hlevel, hW, by rw [tAr]; exact hs.layout, hreasons, hroots,
    hrsizes, fun c hc => hs.db c ((hdb c).mp hc), hbinImp⟩
  have hPF : ∀ w k, t.PropFalseAt N w k → s.PropFalseAt P w k ∧ k ≤ newLevel.toNat := by
    intro w k hf
    obtain ⟨hfw, ⟨p, hp, hpN, hk⟩ | ⟨hn, hl0, hk⟩⟩ := hf
    · rw [eTr, List.getElem?_append_left (by omega), List.getElem?_take] at hp
      simp only [hpN, ite_true] at hp
      refine ⟨⟨(eF w).mp hfw |>.2, Or.inl ⟨p, hp, by omega, by rw [hk, hpushLow p hpN]⟩⟩, ?_⟩
      rw [hk, hpushLow p hpN]; exact hpushS p hpN
    · have hsf := ((eF w).mp hfw).2
      have hnt : s.IsTrue (NOT w) := by
        have := (hs.core.valCons (NOT w)).1; rw [NOT_NOT] at this; exact this.mpr hsf
      have hl0' : s.lvl (NOT w) = 0 := by rw [hs.core.lvlVar, ← elvl]; exact hl0
      refine ⟨⟨hsf, Or.inr ⟨?_, by rw [← elvl]; exact hl0, hk⟩⟩, by omega⟩
      intro hm
      apply hn
      rw [hsplitT] at hm
      rcases List.mem_append.mp hm with hm | hm
      · rw [eTr]; exact List.mem_append_left _ hm
      · rcases hsplit _ hm with hr | hk'
        · have := hZ (NOT w) ⟨_, hr, Or.inl rfl⟩; omega
        · rw [eTr]; exact List.mem_append_right _ hk'
  refine ⟨hsinv, tL, tP, ?_, ?_⟩
  · intro c hc hq
    unfold InvS; rw [tP]
    apply InvSAt.transport (fun k => k ≤ newLevel.toNat) (fun a b ha hb => by omega) ?_ ?_ (hP c ((hdb c).mp hc) hq)
    · intro w k hf; obtain ⟨g, e⟩ := hPF w k hf; exact ⟨g, e, by rw [elvl]⟩
    · intro x k hk hx hxl; exact ⟨(hlow x (by omega)).mpr hx, by rw [elvl]⟩
  · refine ⟨tAr, tWa, tDe, hvars, tOp, tIm, tIn, eLev, by rw [tA]; exact bRea, by rw [tA]; exact bBit,
      fun l hl => ((eT l).mp hl).2, fun l hl => ((eF l).mp hl).2, fun l hl hlv => (hlow l hlv).mpr hl,
      by rw [tA]; exact bl.unflushed, (tS.trans bs).flags, ?_, hactT, ⟨K, by rw [tP]; exact eTr,
        fun x hx => by rw [tP]; exact hKmem x hx⟩, tFr, tFd⟩
    intro hA hD
    have hact : ∀ l ∈ s.asg.trail.view, keepB s.asg newLevel l = false →
        actF s.flags (IDX l).toNat = true ∧ (IDX l).toNat < s.vars.toNat := by
      intro l hl hk
      have hlt := hs.core.trailTrue l hl
      have hv := hs.rsizes.valid hlt
      refine ⟨hA.shape _ hv ?_ ?_, hv⟩
      · unfold asgF
        rcases two_mul_idx l with e | e <;> rw [e]
        · unfold IsTrue at hlt; rw [hlt]; decide
        · have hf := (hs.core.valCons l).1.mp hlt
          unfold IsFalse at hf; rw [hf]; decide
      · unfold keepB at hk; simp only [decide_eq_false_iff_not, UInt32.not_le] at hk
        intro e; rw [e] at hk; exact absurd hk (by simp)
    have d1 := bld hact hD
    have e1 : t.flags = s2.flags := tS.flags
    have e2 : t.queue = s2.queue := by rw [ht]; rfl
    have e3 : t.scores = s2.scores := by rw [ht]; rfl
    have e4 : t.stable = s2.stable := by rw [ht]; rfl
    have e5 : s2.stable = s.stable := bls
    rw [e1, e2, e3, e4, hvars, blf]
    rw [e5] at d1 ⊢
    exact d1.mono (fun v _ => by rw [tA]; rfl) (fun v _ g1 g2 => ⟨g1, by rw [tA] at g2; exact g2⟩)
      (fun v _ => rfl)


theorem backtrack_specA {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInvA Φ s) (hst : StaleOK s) {newLevel : UInt32}
    (hlt : newLevel < s.level) {P : Nat} (hP : ∀ c, s.InDB c → s.InvSAt P c)
    (hPle : s.framesL[newLevel.toNat]'(by rw [hs.levelOK.len]; exact UInt32.lt_iff_toNat_lt.mp hlt) ≤ P) :
    let t := s.backtrackWithoutUpdatingPhases newLevel
    SInv Φ t ∧ t.level = newLevel ∧
    t.propagate = s.framesL[newLevel.toNat]'(by rw [hs.levelOK.len]; exact UInt32.lt_iff_toNat_lt.mp hlt) ∧
    (∀ c, t.InDB c → t.InvS c) ∧ BTRel s t newLevel := by
  obtain ⟨a, b, c, d, e⟩ := backtrack_specQ (Q := fun _ => True) hs hst hlt (fun c hc _ => hP c hc) hPle
  exact ⟨a, b, c, fun x hx => d x hx trivial, e⟩

theorem backtrack_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) {newLevel : UInt32}
    (hlt : newLevel < s.level) {P : Nat} (hP : ∀ c, s.InDB c → s.InvSAt P c)
    (hPle : s.framesL[newLevel.toNat]'(by rw [hs.levelOK.len]; exact UInt32.lt_iff_toNat_lt.mp hlt) ≤ P) :
    let t := s.backtrackWithoutUpdatingPhases newLevel
    SInv Φ t ∧ t.level = newLevel ∧
    t.propagate = s.framesL[newLevel.toNat]'(by rw [hs.levelOK.len]; exact UInt32.lt_iff_toNat_lt.mp hlt) ∧
    (∀ c, t.InDB c → t.InvS c) ∧ BTRel s t newLevel :=
  backtrack_specA hs.toA (StaleOK.of_sinv hs) hlt hP hPle

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

theorem BTRel.roots {s t : Solver} {n : UInt32} (h : BTRel s t n) : ∀ l, s.RootTrue l → t.RootTrue l :=
  fun l ⟨h1, h2⟩ => ⟨h.keep l h1 (by omega), by simpa [lvl, h.aLevel] using h2⟩

theorem BTRel.actInv {s t : Solver} {n : UInt32} (h : BTRel s t n) (hk : unitsKey t = unitsKey s) (ha : ActInv s) :
    ActInv t := by
  obtain ⟨c1, c2⟩ := h.act s.flags ha.core
  have c2' : NSame s.flags s.asg t.flags t.asg s.vars.toNat := by rw [h.flags]; exact c2
  rw [← h.flags] at c1
  have hdb : ∀ c, t.InDB c ↔ s.InDB c := inDB_congr h.watches h.arena
  refine ⟨by rw [h.vars]; exact c1, ?_, h.dec ha.core ha.dec,
    ha.units.of_ukey hk h.vars (by rw [h.flags]) h.roots, ha.ext.of_nv hk h.vars (fun v hv => c2' v hv)⟩
  intro c hc x hx hxv
  rw [h.vars] at hxv
  rw [c2' _ hxv]; exact ha.db c ((hdb c).mp hc) x hx hxv

theorem BTRel.irrMono {s t : Solver} {n : UInt32} (h : BTRel s t n) : IrrMono s t := by
  apply IrrMono.of_large
  · intro r h1 h2
    refine ⟨by simpa [LiveRef, refsL, h.arena] using h1, by rw [h.arena]; exact h2,
      fun x hx => by simpa [clauseL, h.arena] using hx⟩
  · intro a b hab; simpa [BinWatched, entries, watchesOf, h.watches] using hab
  · exact h.roots

end Solver
end LeanKissat
