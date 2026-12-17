import LeanKissat.Proofs.SubstSB
import LeanKissat.Proofs.VivifyNW

/-!
# `substitute_clauses`

The scan of a large clause (`scScan_spec`): satisfied, tautological, or the representatives of its
literals that are not false (without duplicates, all unassigned representatives), the clause
being unchanged if nothing was substituted or dropped. The marks set by the scan are exactly the
literals of the result.
-/

namespace LeanKissat
namespace Solver
open Arena

/-! ### The marks taken out of the solver in `scLoop`

The clause updates of the loop neither read nor write the marks, and the scan reads only the
arena and the values, so `scLoop` equals the loop that keeps the marks in the solver
(`scLoop_cons`). -/

section WithMarks

theorem markRemovedLiteral_wm (s : Solver) (x : Lit) (E : ByteArray) :
    ({ s with marks := E } : Solver).markRemovedLiteral x = { s.markRemovedLiteral x with marks := E } := by
  unfold markRemovedLiteral varFlags
  dsimp only
  by_cases h1 : (s.flags.get! (IDX x).toNat &&& VarFlags.fixed != 0) = true
  · simp only [h1, ↓reduceIte]
  · by_cases h2 : (s.flags.get! (IDX x).toNat &&& VarFlags.eliminate == 0) = true
    · simp only [h1, h2, ↓reduceIte]
      rfl
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]

theorem markRemovedLiterals_wm (s : Solver) (lits : Array Lit) (E : ByteArray) :
    ({ s with marks := E } : Solver).markRemovedLiterals lits = { s.markRemovedLiterals lits with marks := E } := by
  unfold markRemovedLiterals
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  generalize lits.toList = L
  induction L generalizing s with
  | nil => rfl
  | cons y L ih => rw [List.foldl_cons, List.foldl_cons, markRemovedLiteral_wm, ih]

theorem decClause_wm (s : Solver) (r b : Bool) (E : ByteArray) :
    ({ s with marks := E } : Solver).decClause r b = { s.decClause r b with marks := E } := by
  unfold decClause
  cases b <;> cases r <;> rfl

theorem markClauseAsGarbage_wm (s : Solver) (c : Ref) (E : ByteArray) :
    ({ s with marks := E } : Solver).markClauseAsGarbage c = { s.markClauseAsGarbage c with marks := E } := by
  unfold markClauseAsGarbage
  dsimp only
  cases h : s.arena.redundant c
  · simp only [Bool.not_false, ↓reduceIte]
    rw [markRemovedLiterals_wm s _ E, decClause_wm _ _ _ E]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [decClause_wm s _ _ E]

theorem markAddedLiteral_wm (s : Solver) (x : Lit) (E : ByteArray) :
    ({ s with marks := E } : Solver).markAddedLiteral x = { s.markAddedLiteral x with marks := E } := by
  unfold markAddedLiteral
  dsimp only

theorem newBinaryClause_wm (s : Solver) (a b : Lit) (E : ByteArray) :
    ({ s with marks := E } : Solver).newBinaryClause a b = { s.newBinaryClause a b with marks := E } := by
  unfold newBinaryClause newBinaryClauseAux
  simp only [↓reduceIte]
  rw [show (({ s with marks := E } : Solver).watchBinary a b) = { s.watchBinary a b with marks := E } from rfl,
    markAddedLiteral_wm _ a E, markAddedLiteral_wm _ b E]
  rfl

theorem scRewrite_wm (s : Solver) (c : Ref) (lits : Array Lit) (E : ByteArray) :
    ({ s with marks := E } : Solver).scRewrite c lits = { s.scRewrite c lits with marks := E } := by
  unfold scRewrite
  dsimp only
  split <;> rfl

/-- The scan reads only the arena and the values. -/
theorem scScan_congr {s t : Solver} (repr : Array UInt32) (c : Ref) (ha : t.arena = s.arena)
    (hv : t.asg.values = s.asg.values) :
    ∀ n i r, (s.arena.size c).toNat - i = n → scScan t repr c i r = scScan s repr c i r := by
  have hval : ∀ l, t.value l = s.value l := fun l => by unfold value; rw [hv]
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i r hn
    conv => lhs; rw [scScan]
    conv => rhs; rw [scScan]
    simp only [ha, hval]
    by_cases hi : i < (s.arena.size c).toNat
    · have IH : ∀ r, scScan t repr c (i + 1) r = scScan s repr c (i + 1) r :=
        fun r => ih _ (by omega) _ r rfl
      simp only [hi, ↓reduceIte, IH]
    · simp only [hi, ↓reduceIte]

theorem scScan_wm (s : Solver) (E : ByteArray) (repr : Array UInt32) (c : Ref) (i : Nat) (r : SCScan) :
    scScan { s with marks := E } repr c i r = scScan s repr c i r :=
  scScan_congr (s := s) (t := { s with marks := E }) repr c rfl rfl _ i r rfl

/-- `scLoop` on a clause: the loop that keeps the marks in the solver. -/
theorem scLoop_cons (repr : Array UInt32) (c : Ref) (cs : List Ref) (s : Solver) (units : Array Lit)
    (garbage : Array Ref) :
    scLoop repr (c :: cs) s units garbage =
      if s.arena.garbage c then scLoop repr cs s units garbage else
      let r := scScan s repr c 0 { marks := s.marks }
      let clear (s : Solver) : Solver :=
        { s with marks := r.clause.foldl (fun m l => m.set! l.toNat 0) r.marks }
      if r.satisfied || r.tautological then
        scLoop repr cs (clear (s.markClauseAsGarbage c)) units garbage
      else if r.substitute || r.shrink then
        let size := r.clause.size
        if size == 0 then ({ s with inconsistent := true, marks := r.marks }, units, garbage)
        else if size == 1 then scLoop repr cs (clear s) (units.push r.clause[0]!) (garbage.push c)
        else if size == 2 then
          scLoop repr cs (clear ((s.newBinaryClause r.clause[0]! r.clause[1]!).markClauseAsGarbage c)) units garbage
        else scLoop repr cs (clear (s.scRewrite c r.clause)) units garbage
      else scLoop repr cs (clear s) units garbage := by
  rw [scLoop]
  split
  · rfl
  · simp only [scScan_wm, markClauseAsGarbage_wm, newBinaryClause_wm, scRewrite_wm]

end WithMarks

section Scan
variable {repr : Array UInt32}

/-- The literals of `c` before position `i`. -/
def preL (s : Solver) (c : Ref) (i : Nat) : List Lit := (List.range i).map (s.arena.lit c)

theorem preL_succ (s : Solver) (c : Ref) (i : Nat) : preL s c (i + 1) = preL s c i ++ [s.arena.lit c i] := by
  unfold preL; rw [List.range_succ, List.map_append]; rfl

theorem preL_size (s : Solver) (c : Ref) : preL s c (s.arena.size c).toNat = s.clauseL c := rfl

/-- The marks of the literals `L` (on zero marks of size `M`). -/
def MarksOf (L : List Lit) (m : ByteArray) (M : Nat) : Prop :=
  m.size = M ∧ ∀ j, m.get! j = if ∃ y ∈ L, y.toNat = j then 1 else 0

/-- The invariant of the scan before position `i`. -/
structure ScanInv (s : Solver) (repr : Array UInt32) (c : Ref) (n M : Nat) (i : Nat) (r : SCScan) : Prop where
  sat : r.satisfied = false
  taut : r.tautological = false
  cl : ∀ y ∈ r.clause.toList, (∃ x ∈ preL s c i, rpA repr x = y) ∧ ¬ s.IsTrue y ∧ ¬ s.IsFalse y ∧
    rpA repr y = y ∧ y.toNat < n
  cover : ∀ x ∈ preL s c i, s.IsFalse x ∨ s.IsFalse (rpA repr x) ∨ rpA repr x ∈ r.clause.toList
  nodup : r.clause.toList.Nodup
  marks : MarksOf r.clause.toList r.marks M
  same : r.substitute = false → r.shrink = false → r.clause.toList = preL s c i
  len : r.clause.size ≤ i
  nt : NoTaut r.clause.toList

/-- The result of the scan. -/
structure ScanOut (s : Solver) (repr : Array UInt32) (c : Ref) (n M : Nat) (r : SCScan) : Prop where
  cl : ∀ y ∈ r.clause.toList, (∃ x ∈ s.clauseL c, rpA repr x = y) ∧ ¬ s.IsTrue y ∧ ¬ s.IsFalse y ∧
    rpA repr y = y ∧ y.toNat < n
  nodup : r.clause.toList.Nodup
  marks : MarksOf r.clause.toList r.marks M
  sat : r.satisfied = true → ∃ x ∈ s.clauseL c, s.IsTrue x ∨ s.IsTrue (rpA repr x)
  taut : r.satisfied = false → r.tautological = true → ∃ x ∈ s.clauseL c, ∃ y ∈ s.clauseL c, rpA repr y = NOT (rpA repr x)
  cover : r.satisfied = false → r.tautological = false →
    ∀ x ∈ s.clauseL c, s.IsFalse x ∨ s.IsFalse (rpA repr x) ∨ rpA repr x ∈ r.clause.toList
  same : r.satisfied = false → r.tautological = false → r.substitute = false → r.shrink = false →
    r.clause.toList = s.clauseL c
  len : r.clause.size ≤ (s.arena.size c).toNat
  nt : r.satisfied = false → r.tautological = false → NoTaut r.clause.toList

theorem preL_mono {s : Solver} {c : Ref} {i j : Nat} (h : i ≤ j) {x : Lit} (hx : x ∈ preL s c i) : x ∈ preL s c j := by
  unfold preL at *
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by have := List.mem_range.mp hk; omega), rfl⟩

theorem preL_lit_mem {s : Solver} {c : Ref} {i : Nat} : s.arena.lit c i ∈ preL s c (i + 1) := by
  rw [preL_succ]; simp

theorem scScan_spec (s : Solver) (repr : Array UInt32) (c : Ref) (n M : Nat) (hc : s.Core)
    (hR : ∀ k, k < (s.arena.size c).toNat → (rpA repr (s.arena.lit c k)).toNat < n ∧
      rpA repr (rpA repr (s.arena.lit c k)) = rpA repr (s.arena.lit c k))
    (hnM : n ≤ M) :
    ∀ i r, i ≤ (s.arena.size c).toNat → ScanInv s repr c n M i r → ScanOut s repr c n M (scScan s repr c i r) := by
  intro i r
  induction i, r using scScan.induct s repr c with
  | case1 i r hi lit v hneg ih =>
    intro _ hI
    rw [scScan, ite_eq_left hi]; dsimp only; rw [ite_eq_left hneg]
    apply ih (by omega)
    have hf : s.IsFalse lit := (vneg_val hc _).mp hneg
    refine ⟨hI.sat, hI.taut, fun y hy => ?_, fun x hx => ?_, hI.nodup, hI.marks, fun _ h => by simp at h,
      by show r.clause.size ≤ _; have := hI.len; omega, hI.nt⟩
    · obtain ⟨⟨x, hx, e⟩, h2⟩ := hI.cl y hy
      exact ⟨⟨x, preL_mono (by omega) hx, e⟩, h2⟩
    · rw [preL_succ] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hI.cover x hx
      · simp at hx; subst hx; exact Or.inl hf
  | case2 i r hi lit v hneg hpos =>
    intro _ hI
    rw [scScan, ite_eq_left hi]; dsimp only; rw [ite_eq_right hneg, ite_eq_left hpos]
    have ht : s.IsTrue lit := (vpos_val hc _).mp hpos
    refine ⟨fun y hy => ?_, hI.nodup, hI.marks, fun _ => ⟨lit, ?_, Or.inl ht⟩, fun h => by simp at h,
      fun h => by simp at h, fun h => by simp at h, by show r.clause.size ≤ _; have := hI.len; omega,
      fun h => by simp at h⟩
    · obtain ⟨⟨x, hx, e⟩, h2⟩ := hI.cl y hy
      exact ⟨⟨x, by rw [← preL_size]; exact preL_mono (by omega) hx, e⟩, h2⟩
    · rw [← preL_size]; exact preL_mono (by omega) preL_lit_mem
  | case3 i r hi lit v hneg hpos reprLit rv hrneg ih =>
    intro _ hI
    rw [scScan, ite_eq_left hi]; dsimp only; rw [ite_eq_right hneg, ite_eq_right hpos, ite_eq_left hrneg]
    apply ih (by omega)
    have hf : s.IsFalse reprLit := (vneg_val hc _).mp hrneg
    refine ⟨hI.sat, hI.taut, fun y hy => ?_, fun x hx => ?_, hI.nodup, hI.marks, fun _ h => by simp at h,
      by show r.clause.size ≤ _; have := hI.len; omega, hI.nt⟩
    · obtain ⟨⟨x, hx, e⟩, h2⟩ := hI.cl y hy
      exact ⟨⟨x, preL_mono (by omega) hx, e⟩, h2⟩
    · rw [preL_succ] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hI.cover x hx
      · simp at hx; subst hx; exact Or.inr (Or.inl hf)
  | case4 i r hi lit v hneg hpos reprLit rv hrneg hrpos =>
    intro _ hI
    rw [scScan, ite_eq_left hi]; dsimp only; rw [ite_eq_right hneg, ite_eq_right hpos, ite_eq_right hrneg, ite_eq_left hrpos]
    have ht : s.IsTrue reprLit := (vpos_val hc _).mp hrpos
    refine ⟨fun y hy => ?_, hI.nodup, hI.marks, fun _ => ⟨lit, ?_, Or.inr ht⟩, fun h => by simp at h,
      fun h => by simp at h, fun h => by simp at h, by show r.clause.size ≤ _; have := hI.len; omega,
      fun h => by simp at h⟩
    · obtain ⟨⟨x, hx, e⟩, h2⟩ := hI.cl y hy
      exact ⟨⟨x, by rw [← preL_size]; exact preL_mono (by omega) hx, e⟩, h2⟩
    · rw [← preL_size]; exact preL_mono (by omega) preL_lit_mem
  | case5 i r hi lit v hneg hpos reprLit rv hrneg hrpos r' hm ih =>
    intro _ hI
    rw [scScan, ite_eq_left hi]; dsimp only; rw [ite_eq_right hneg, ite_eq_right hpos, ite_eq_right hrneg, ite_eq_right hrpos]
    change ScanOut s repr c n M (if (r'.marks.get! reprLit.toNat != 0) = true then
      scScan s repr c (i + 1) { r' with shrink := true } else
      if (r'.marks.get! (NOT reprLit).toNat != 0) = true then { r' with tautological := true } else
      scScan s repr c (i + 1) { r' with marks := r'.marks.set! reprLit.toNat 1, clause := r'.clause.push reprLit })
    rw [ite_eq_left hm]
    apply ih (by omega)
    have hr'c : r'.clause = r.clause := by simp only [r']; split <;> rfl
    have hr'm : r'.marks = r.marks := by simp only [r']; split <;> rfl
    have hin : reprLit ∈ r.clause.toList := by
      have := (hI.marks.2 reprLit.toNat); rw [← hr'm] at this
      apply Classical.byContradiction; intro hn
      rw [ite_eq_right (fun ⟨y, hy, e⟩ => hn (by rw [UInt32.toNat_inj.mp e] at hy; exact hy))] at this
      simp [this] at hm
    refine ⟨by simp only [r']; split <;> exact hI.sat, by simp only [r']; split <;> exact hI.taut,
      fun y hy => ?_, fun x hx => ?_, by rw [hr'c]; exact hI.nodup, by rw [hr'c, hr'm]; exact hI.marks,
      fun _ h => by simp at h, by rw [hr'c]; have := hI.len; omega, by rw [hr'c]; exact hI.nt⟩
    · rw [hr'c] at hy
      obtain ⟨⟨x, hx, e⟩, h2⟩ := hI.cl y hy
      exact ⟨⟨x, preL_mono (by omega) hx, e⟩, h2⟩
    · rw [hr'c]
      rw [preL_succ] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hI.cover x hx
      · simp at hx; subst hx; exact Or.inr (Or.inr hin)
  | case6 i r hi lit v hneg hpos reprLit rv hrneg hrpos r' hm hnm =>
    intro _ hI
    rw [scScan, ite_eq_left hi]; dsimp only; rw [ite_eq_right hneg, ite_eq_right hpos, ite_eq_right hrneg, ite_eq_right hrpos]
    change ScanOut s repr c n M (if (r'.marks.get! reprLit.toNat != 0) = true then
      scScan s repr c (i + 1) { r' with shrink := true } else
      if (r'.marks.get! (NOT reprLit).toNat != 0) = true then { r' with tautological := true } else
      scScan s repr c (i + 1) { r' with marks := r'.marks.set! reprLit.toNat 1, clause := r'.clause.push reprLit })
    rw [ite_eq_right hm, ite_eq_left hnm]
    have hr'c : r'.clause = r.clause := by simp only [r']; split <;> rfl
    have hr'm : r'.marks = r.marks := by simp only [r']; split <;> rfl
    have hr's : r'.satisfied = r.satisfied := by simp only [r']; split <;> rfl
    have hin : NOT reprLit ∈ r.clause.toList := by
      have := (hI.marks.2 (NOT reprLit).toNat); rw [← hr'm] at this
      apply Classical.byContradiction; intro hn
      rw [ite_eq_right (fun ⟨y, hy, e⟩ => hn (by rw [UInt32.toNat_inj.mp e] at hy; exact hy))] at this
      simp [this] at hnm
    refine ⟨fun y hy => ?_, by rw [hr'c]; exact hI.nodup, by rw [hr'c, hr'm]; exact hI.marks,
      fun h => by rw [hr's, hI.sat] at h; simp at h, fun _ _ => ?_, fun _ h => by simp at h,
      fun _ h => by simp at h, by rw [hr'c]; have := hI.len; omega, fun _ h => by simp at h⟩
    · rw [hr'c] at hy
      obtain ⟨⟨x, hx, e⟩, h2⟩ := hI.cl y hy
      exact ⟨⟨x, by rw [← preL_size]; exact preL_mono (by omega) hx, e⟩, h2⟩
    · obtain ⟨⟨y, hy, e⟩, -⟩ := hI.cl _ hin
      exact ⟨lit, by rw [← preL_size]; exact preL_mono (by omega) preL_lit_mem, y,
        by rw [← preL_size]; exact preL_mono (by omega) hy, e⟩
  | case7 i r hi lit v hneg hpos reprLit rv hrneg hrpos r' hm hnm ih =>
    intro _ hI
    rw [scScan, ite_eq_left hi]; dsimp only; rw [ite_eq_right hneg, ite_eq_right hpos, ite_eq_right hrneg, ite_eq_right hrpos]
    change ScanOut s repr c n M (if (r'.marks.get! reprLit.toNat != 0) = true then
      scScan s repr c (i + 1) { r' with shrink := true } else
      if (r'.marks.get! (NOT reprLit).toNat != 0) = true then { r' with tautological := true } else
      scScan s repr c (i + 1) { r' with marks := r'.marks.set! reprLit.toNat 1, clause := r'.clause.push reprLit })
    rw [ite_eq_right hm, ite_eq_right hnm]
    apply ih (by omega)
    have hr'c : r'.clause = r.clause := by simp only [r']; split <;> rfl
    have hr'm : r'.marks = r.marks := by simp only [r']; split <;> rfl
    have hun : ¬ s.IsTrue reprLit ∧ ¬ s.IsFalse reprLit :=
      ⟨fun h => hrpos ((vpos_val hc _).mpr h), fun h => hrneg ((vneg_val hc _).mpr h)⟩
    obtain ⟨hlt, hidem⟩ := hR i hi
    have hnin : reprLit ∉ r.clause.toList := by
      intro hn
      have := (hI.marks.2 reprLit.toNat); rw [← hr'm, ite_eq_left ⟨_, hn, rfl⟩] at this
      simp [this] at hm
    have hM : reprLit.toNat < r.marks.size := by
      rw [hI.marks.1]; have : reprLit.toNat < n := hlt; omega
    have hnotin : NOT reprLit ∉ r.clause.toList := by
      intro hn
      have := (hI.marks.2 (NOT reprLit).toNat); rw [← hr'm, ite_eq_left ⟨_, hn, rfl⟩] at this
      simp [this] at hnm
    refine ⟨by simp only [r']; split <;> exact hI.sat, by simp only [r']; split <;> exact hI.taut,
      fun y hy => ?_, fun x hx => ?_, ?_, ⟨by rw [ByteArray.size_set!', hr'm]; exact hI.marks.1, fun j => ?_⟩, ?_,
      by simp only [Array.size_push, hr'c]; have := hI.len; omega, ?_⟩
    rotate_right
    · simp only [Array.toList_push, hr'c]
      intro x hx hn
      simp only [List.mem_append, List.mem_singleton] at hx hn
      rcases hx with hx | rfl
      · rcases hn with hn | hn
        · exact hI.nt x hx hn
        · apply hnotin; rw [← hn, NOT_NOT]; exact hx
      · rcases hn with hn | hn
        · exact hnotin hn
        · exact NOT_ne' _ hn
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
      rw [hr'c] at hy
      rcases hy with hy | rfl
      · obtain ⟨⟨x, hx, e⟩, h2⟩ := hI.cl y hy
        exact ⟨⟨x, preL_mono (by omega) hx, e⟩, h2⟩
      · exact ⟨⟨lit, preL_lit_mem, rfl⟩, hun.1, hun.2, hidem, hlt⟩
    · simp only [Array.toList_push, hr'c]
      rw [preL_succ] at hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases hI.cover x hx with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (List.mem_append_left _ h))
      · simp at hx; subst hx; exact Or.inr (Or.inr (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
    · simp only [Array.toList_push, hr'c]
      exact List.nodup_append.mpr ⟨hI.nodup, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun a ha b hb e => by
        simp at hb; subst hb; subst e; exact hnin ha⟩
    · rw [hr'm]
      simp only [Array.toList_push, hr'c, List.mem_append, List.mem_singleton]
      by_cases hj : j = reprLit.toNat
      · subst hj; rw [ByteArray.get!_set!_self _ _ _ hM, ite_eq_left ⟨reprLit, Or.inr rfl, rfl⟩]
      · rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm hj), hI.marks.2 j]
        by_cases hx : ∃ y ∈ r.clause.toList, y.toNat = j
        · rw [ite_eq_left hx, ite_eq_left (by obtain ⟨y, hy, e⟩ := hx; exact ⟨y, Or.inl hy, e⟩)]
        · rw [ite_eq_right hx, ite_eq_right (by
            rintro ⟨y, hy | rfl, e⟩
            · exact hx ⟨y, hy, e⟩
            · exact hj e.symm)]
    · intro hsub hsh
      simp only [Array.toList_push, hr'c]
      have hsub' : r.substitute = false ∧ lit = reprLit := by
        simp only [r'] at hsub; split at hsub
        · simp at hsub
        · rename_i h; simp at h; exact ⟨hsub, h⟩
      have hsh' : r.shrink = false := by simp only [r'] at hsh; split at hsh <;> exact hsh
      rw [hI.same hsub'.1 hsh', preL_succ, ← hsub'.2]
  | case8 i r hi =>
    intro hle hI
    have hi' : i = (s.arena.size c).toNat := by omega
    subst hi'
    rw [scScan, ite_eq_right hi]
    refine ⟨fun y hy => ?_, hI.nodup, hI.marks, fun h => by rw [hI.sat] at h; simp at h,
      fun _ h => by rw [hI.taut] at h; simp at h, fun _ _ => ?_, fun _ _ => ?_, hI.len, fun _ _ => hI.nt⟩
    · rw [← preL_size]; exact hI.cl y hy
    · rw [← preL_size]; exact hI.cover
    · intro hs hk; rw [← preL_size]; exact hI.same hs hk

/-! ### Rewriting a clause in place -/

/-- `scRewrite` when the clause shrinks: the literals, the size, the searched position and the
  terminator. -/
def scRw (s : Solver) (c : Ref) (kept : Array Lit) (oldSize : Nat) : Solver :=
  lgS6 (vlS8 (vlS6 { s with arena := (List.range kept.size).foldl (fun a i => a.setLit c i kept[i]!) s.arena }
    c kept.size) c) c oldSize

/-- The arena after shrinking a clause in place to the literals `kept` (without promotion). -/
theorem scRw_spec {u : Solver} (hlay : u.arena.Layout) {c : Ref}
    (hR : c ∈ u.arena.chain 0 u.arena.sizeWards)
    (hvalid : ∀ k, k < (u.arena.size c).toNat → u.arena.lit c k ≠ INVALID_LIT)
    {kept : Array Lit} (hlt : kept.size < (u.arena.size c).toNat) {P : Solver}
    (hP : scRw u c kept (u.arena.size c).toNat = P) :
    P = { u with arena := P.arena } ∧
    P.arena.Layout ∧ P.arena.chain 0 P.arena.sizeWards = u.arena.chain 0 u.arena.sizeWards ∧
    (∀ x ∈ u.arena.chain 0 u.arena.sizeWards, x ≠ c → P.arena.word0 x = u.arena.word0 x ∧
      P.arena.size x = u.arena.size x ∧ P.arena.litsL x = u.arena.litsL x ∧ P.arena.searched x = u.arena.searched x) ∧
    P.arena.garbage c = u.arena.garbage c ∧ P.arena.redundant c = u.arena.redundant c ∧
    P.arena.litsL c = kept.toList ∧ P.arena.searched c = 2 ∧ P.arena.reason c = u.arena.reason c := by
  have hl := hlay
  have hbnd := hl.mem_bounds hR
  have hfit := fits_ext' u.arena c
  have hsle := size_le_ext u.arena c
  have hws := hl.mult4
  have hpos : litPos c (u.arena.ext c) ≤ u.arena.words.size := by unfold litPos base; omega
  have hb2 : base c + 2 < u.arena.words.size := by unfold litPos base at *; omega
  have hN : litPos c (u.arena.size c).toNat ≤ u.arena.words.size := by unfold litPos at *; omega
  unfold scRw at hP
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
  have hsz4 : s3.arena.words.size = u.arena.words.size := hsz3
  have hsh4 : s3.arena.shrunken c = u.arena.shrunken c := by
    unfold Arena.shrunken Arena.flag; rw [w3, w2, w1]
  -- the terminator
  obtain ⟨d5, sz5, se5, sh5, gr5, l5, i5, k5, -⟩ := lgS6_spec s3 c (u.arena.size c).toNat (by omega)
    (by rw [hsz4]; unfold litPos base at *; omega) (by rw [hsz4]; unfold litPos at *; omega)
  rw [hsh4] at i5 k5
  have e5 := lgS6_eq s3 c (u.arena.size c).toNat
  subst hP
  generalize lgS6 s3 c (u.arena.size c).toNat = P at d5 sz5 se5 sh5 gr5 l5 i5 k5 e5 ⊢
  -- the final arena
  have dtot : Diff u.arena P.arena c (u.arena.size c).toNat := d1.trans (d2.trans (d3.trans d5))
  have hszP : P.arena.words.size = u.arena.words.size := dtot.size
  have szP : (P.arena.size c).toNat = kept.size := by rw [sz5, sz3]; exact sz2
  have seP : P.arena.searched c = 2 := by rw [se5, se3]
  have shP : P.arena.shrunken c = true := sh5
  have grP : (P.arena.word0 c &&& grMask) = (u.arena.word0 c &&& grMask) := by
    rw [gr5, w3, w2, w1]
  have lP1 : ∀ k, k < (u.arena.size c).toNat - 1 →
      P.arena.lit c k = if k < kept.size then kept[k]! else u.arena.lit c k :=
    fun k hk => by rw [l5 k hk, l3, l2, l1]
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
          rw [hkn1, k5 (hshs k (by omega) (by omega)), l3, l2, l1, ite_eq_right (by omega)]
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
  refine ⟨?_, b1, b3, fun x hx hne => ?_, gg, gr, hlits, seP, gr_reason grP⟩
  · rw [e5, e3, e2, e1]
  · obtain ⟨a1, a2, a3, a4, _, _⟩ := b4 x hx hne
    exact ⟨a1, a2, a3, a4⟩

theorem scRewrite_eq_lt (u : Solver) (c : Ref) (lits : Array Lit) (h : lits.size < (u.arena.size c).toNat) :
    u.scRewrite c lits = scRw u c lits (u.arena.size c).toNat := by
  unfold scRewrite scRw lgS6 vlS8 vlS6
  dsimp only
  rw [ite_eq_left h]
  split <;> rfl

theorem scRewrite_eq_ge (u : Solver) (c : Ref) (lits : Array Lit) (h : ¬ lits.size < (u.arena.size c).toNat) :
    u.scRewrite c lits = { u with arena := (List.range lits.size).foldl (fun a i => a.setLit c i lits[i]!) u.arena } := by
  unfold scRewrite
  dsimp only
  rw [ite_eq_right h]

/-- Rewriting a clause in place to the literals `lits` (at most as many as before). -/
theorem scRewrite_spec {u : Solver} (hlay : u.arena.Layout) {c : Ref}
    (hR : c ∈ u.arena.chain 0 u.arena.sizeWards)
    (hvalid : ∀ k, k < (u.arena.size c).toNat → u.arena.lit c k ≠ INVALID_LIT)
    {lits : Array Lit} (hle : lits.size ≤ (u.arena.size c).toNat) :
    u.scRewrite c lits = { u with arena := (u.scRewrite c lits).arena } ∧
    (u.scRewrite c lits).arena.Layout ∧
    (u.scRewrite c lits).arena.chain 0 (u.scRewrite c lits).arena.sizeWards = u.arena.chain 0 u.arena.sizeWards ∧
    (∀ x ∈ u.arena.chain 0 u.arena.sizeWards, x ≠ c → (u.scRewrite c lits).arena.word0 x = u.arena.word0 x ∧
      (u.scRewrite c lits).arena.size x = u.arena.size x ∧ (u.scRewrite c lits).arena.litsL x = u.arena.litsL x ∧
      (u.scRewrite c lits).arena.searched x = u.arena.searched x) ∧
    (u.scRewrite c lits).arena.garbage c = u.arena.garbage c ∧
    (u.scRewrite c lits).arena.redundant c = u.arena.redundant c ∧
    (u.scRewrite c lits).arena.litsL c = lits.toList ∧
    (u.scRewrite c lits).arena.reason c = u.arena.reason c := by
  by_cases hlt : lits.size < (u.arena.size c).toNat
  · rw [scRewrite_eq_lt u c lits hlt]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, -, a9⟩ := scRw_spec hlay hR hvalid hlt rfl
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a9⟩
  · rw [scRewrite_eq_ge u c lits hlt]
    have hl := hlay
    have hbnd := hl.mem_bounds hR
    have hfit := fits_ext' u.arena c
    have hsle := size_le_ext u.arena c
    have hws := hl.mult4
    have hN : litPos c (u.arena.size c).toNat ≤ u.arena.words.size := by unfold litPos base at *; omega
    obtain ⟨d1, w1, sz1, se1, l1⟩ := setLitFold_spec u.arena c (fun i => lits[i]!) (u.arena.size c).toNat hN
      lits.size hle
    generalize (List.range lits.size).foldl (fun a i => a.setLit c i lits[i]!) u.arena = B at d1 w1 sz1 se1 l1
    obtain ⟨he, hT⟩ := ext_congr (a := u.arena) (b := B) (x := c)
      (by unfold Arena.shrunken Arena.flag; rw [w1]) sz1 (hl.termOK hR)
      (fun j hj _ => d1.out _ (Or.inr (by unfold litPos at *; omega)))
    obtain ⟨b1, _, b3, b4⟩ := shrink_layout hl hR d1.size (d1.outEq hsle) he hT
    refine ⟨rfl, b1, b3, fun x hx hne => ?_, garbage_of_word0 w1, redundant_of_word0 w1, ?_, flag_eq_of_word0 w1 _⟩
    · obtain ⟨a1, a2, a3, a4, _, _⟩ := b4 x hx hne
      exact ⟨a1, a2, a3, a4⟩
    · have hsz : (B.size c).toNat = lits.size := by rw [sz1]; omega
      apply List.ext_getElem
      · rw [length_litsL, hsz]; simp
      · intro k h1 h2
        rw [getElem_litsL]
        have hk : k < lits.size := by rw [length_litsL, hsz] at h1; exact h1
        rw [l1 k, ite_eq_left hk, getElem!_pos lits k hk]; simp

end Scan

/-! ### The frame of the loop -/

/-- The solver without the fields that `substitute_clauses` writes. -/
def stF (s : Solver) : Solver :=
  { s with arena := default, watches := #[], flags := default, stats := default, marks := default }

theorem frame_of_stF {t u : Solver} (h : stF t = stF u) :
    t = { u with arena := t.arena, watches := t.watches, flags := t.flags, stats := t.stats, marks := t.marks } := by
  have := congrArg (fun x : Solver =>
    { x with
      arena := t.arena, watches := t.watches, flags := t.flags, stats := t.stats, marks := t.marks }) h
  exact this

theorem stF_markRemovedLiteral (s : Solver) (x : Lit) : stF (s.markRemovedLiteral x) = stF s := by
  have := congrArg (fun y : Solver => { y with arena := default, watches := #[], marks := default })
    (strip_markRemovedLiteral s x)
  exact this

theorem stF_markRemovedLiterals : ∀ (L : List Lit) (s : Solver), stF (L.foldl markRemovedLiteral s) = stF s := by
  intro L
  induction L with
  | nil => intro s; rfl
  | cons x L ih => intro s; simp only [List.foldl_cons]; rw [ih, stF_markRemovedLiteral]

theorem stF_markClauseAsGarbage (s : Solver) (c : Ref) : stF (s.markClauseAsGarbage c) = stF s := by
  unfold markClauseAsGarbage
  dsimp only
  have hd : ∀ (u : Solver) (red : Bool), stF (u.decClause red false) = stF u := by
    intro u red; unfold decClause; split
    · rfl
    · split <;> rfl
  have e : ∀ (u : Solver) (A : Arena), stF { u with arena := A } = stF u := fun _ _ => rfl
  rw [e, hd]
  split
  · unfold markRemovedLiterals; rw [← Array.foldl_toList, stF_markRemovedLiterals]
  · rfl

theorem stF_newBinaryClause (s : Solver) (a b : Lit) : stF (s.newBinaryClause a b) = stF s := by
  unfold newBinaryClause newBinaryClauseAux incClause markAddedLiteral watchBinary watchOther modifyWatches
  rfl

theorem stF_scRewrite (s : Solver) (c : Ref) (lits : Array Lit) : stF (s.scRewrite c lits) = stF s := by
  unfold scRewrite; dsimp only; split <;> rfl

theorem stF_marks (s : Solver) (m : ByteArray) : stF { s with marks := m } = stF s := rfl

/-- Clearing the marks of the literals of the scan. -/
theorem clear_marks {L : List Lit} {m : ByteArray} {M : Nat} (h : MarksOf L m M) (hL : ∀ y ∈ L, y.toNat < M) :
    (L.foldl (fun m l => m.set! l.toNat 0) m).size = M ∧ ∀ j, (L.foldl (fun m l => m.set! l.toNat 0) m).get! j = 0 := by
  have key : ∀ (K : List Lit) (m' : ByteArray), m'.size = M → (∀ y ∈ K, y.toNat < M) →
      (K.foldl (fun m l => m.set! l.toNat 0) m').size = M ∧
      ∀ j, (K.foldl (fun m l => m.set! l.toNat 0) m').get! j = if ∃ y ∈ K, y.toNat = j then 0 else m'.get! j := by
    intro K
    induction K with
    | nil => intro m' hs _; exact ⟨hs, fun j => by simp⟩
    | cons x K ih =>
      intro m' hs hK
      simp only [List.foldl_cons]
      obtain ⟨i1, i2⟩ := ih (m'.set! x.toNat 0) (by rw [ByteArray.size_set!']; exact hs)
        (fun y hy => hK y (List.mem_cons_of_mem _ hy))
      refine ⟨i1, fun j => ?_⟩
      rw [i2 j]
      by_cases hK' : ∃ y ∈ K, y.toNat = j
      · rw [ite_eq_left hK', ite_eq_left (by obtain ⟨y, hy, e⟩ := hK'; exact ⟨y, List.mem_cons_of_mem _ hy, e⟩)]
      · rw [ite_eq_right hK']
        by_cases hj : j = x.toNat
        · subst hj
          rw [ByteArray.get!_set!_self _ _ _ (by rw [hs]; exact hK x (by simp)), ite_eq_left ⟨x, by simp, rfl⟩]
        · rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm hj), ite_eq_right (by
            rintro ⟨y, hy, e⟩
            rcases List.mem_cons.mp hy with rfl | hy
            · exact hj e.symm
            · exact hK' ⟨y, hy, e⟩)]
  obtain ⟨k1, k2⟩ := key L m h.1 hL
  refine ⟨k1, fun j => ?_⟩
  rw [k2 j]
  split
  · rfl
  · rename_i hn; rw [h.2 j, ite_eq_right hn]

end Solver
end LeanKissat
