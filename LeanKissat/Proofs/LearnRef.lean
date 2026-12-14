import LeanKissat.Proofs.LearnAdd
import LeanKissat.Proofs.AnaBits
import LeanKissat.Proofs.ImportPKey

/-!
# `learnReference`, `learnBinary`, `learnUnit`
-/

namespace LeanKissat
namespace Solver
open Arena

theorem selectJump_spec (s : Solver) (bl : UInt32) (n : Nat) :
    ∀ (i : Nat) (jl : Lit) (lv : UInt32) (q : Nat), 1 ≤ i → jl = s.clause.get! q → 1 ≤ q → q < n →
      (s.selectJump bl i n jl lv q).1 = s.clause.get! (s.selectJump bl i n jl lv q).2.2 ∧
      1 ≤ (s.selectJump bl i n jl lv q).2.2 ∧ (s.selectJump bl i n jl lv q).2.2 < n := by
  intro i jl lv q
  fun_induction selectJump s bl i n jl lv q with
  | case1 i jl lv q hi lit level hge ih => intro _; exact ih (by omega)
  | case2 i jl lv q hi lit level hge heq =>
    intro hi1 _ hq _; exact ⟨rfl, hi1, hi⟩
  | case3 i jl lv q hi lit level hge heq ih =>
    intro hi1 _ hq _; exact ih (by omega) rfl hi1 hi
  | case4 i jl lv q hi => intro _ h1 h2 h3; exact ⟨h1, h2, h3⟩

/-- The jump level of `selectJump` is the level of its literal and at least the level of every
  literal of `clause[1..n)` (the loop stops early only at `bl`, the maximal possible level). -/
theorem selectJump_level (s : Solver) (bl : UInt32) (n : Nat)
    (hbl : ∀ k, 1 ≤ k → k < n → s.lvl (s.clause.get! k) ≤ bl.toNat) :
    ∀ (i : Nat) (jl : Lit) (lv : UInt32) (q : Nat), lv = s.level' jl →
      (∀ k, 1 ≤ k → k < i → s.lvl (s.clause.get! k) ≤ lv.toNat) →
      (s.selectJump bl i n jl lv q).2.1 = s.level' (s.selectJump bl i n jl lv q).1 ∧
      ∀ k, 1 ≤ k → k < n → s.lvl (s.clause.get! k) ≤ (s.selectJump bl i n jl lv q).2.1.toNat := by
  intro i jl lv q
  fun_induction selectJump s bl i n jl lv q with
  | case1 i jl lv q hi lit level hge ih =>
    intro h1 h2
    apply ih h1
    intro k hk1 hk2
    by_cases e : k = i
    · subst e; exact UInt32.le_iff_toNat_le.mp hge
    · exact h2 k hk1 (by omega)
  | case2 i jl lv q hi lit level hge heq =>
    intro _ _
    refine ⟨rfl, fun k hk1 hk2 => ?_⟩
    have : level = bl := beq_iff_eq.mp heq
    show _ ≤ level.toNat; rw [this]; exact hbl k hk1 hk2
  | case3 i jl lv q hi lit level hge heq ih =>
    intro _ h2
    apply ih rfl
    intro k hk1 hk2
    have hlt : lv.toNat < level.toNat := by
      have : ¬ level ≤ lv := hge
      rw [UInt32.le_iff_toNat_le] at this; omega
    by_cases e : k = i
    · subst e; exact Nat.le_refl _
    · have := h2 k hk1 (by omega); omega
  | case4 i jl lv q hi =>
    intro h1 h2
    exact ⟨h1, fun k hk1 hk2 => h2 k hk1 (by omega)⟩

theorem swap_get!_cases (c : U32Vec) (q : Nat) (hq1 : 1 ≤ q) (hq : q < c.size) (k : Nat) (hk1 : 1 ≤ k)
    (hk : k < c.size) :
    ∃ k', 1 ≤ k' ∧ k' < c.size ∧ ((c.set! q (c.get! 1)).set! 1 (c.get! q)).get! k = c.get! k' := by
  rw [U32Vec.get!_set!, U32Vec.get!_set!]
  by_cases e1 : 1 = k
  · rw [ite_eq_left ⟨e1, by simpa using hk⟩]; exact ⟨q, hq1, hq, rfl⟩
  · rw [ite_eq_right (fun h => e1 h.1)]
    by_cases e2 : q = k
    · rw [ite_eq_left ⟨e2, hk⟩]; exact ⟨1, Nat.le_refl _, by omega, rfl⟩
    · rw [ite_eq_right (fun h => e2 h.1)]; exact ⟨k, hk1, hk, rfl⟩

theorem determineNewLevel_spec (s : Solver) (j : UInt32) :
    Quiet (s.determineNewLevel j).2 s ∧
    ((s.determineNewLevel j).1 = j ∨ (s.determineNewLevel j).1 = s.level - 1) := by
  unfold determineNewLevel
  simp only
  split
  · exact ⟨Quiet.refl _, Or.inl rfl⟩
  · split
    · exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩, Or.inr rfl⟩
    · exact ⟨Quiet.refl _, Or.inl rfl⟩

theorem swap_perm (c : U32Vec) (q : Nat) (hq1 : 1 ≤ q) (hq : q < c.size) :
    ((c.set! q (c.get! 1)).set! 1 (c.get! q)).view.Perm c.view := by
  rw [U32Vec.view_set!, U32Vec.view_set!]
  have h1 : c.get! 1 = c.view[1]'(by simp; omega) := by
    rw [U32Vec.get!_eq_view, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]; rfl
  have h2 : c.get! q = c.view[q]'(by simp; omega) := by
    rw [U32Vec.get!_eq_view, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]; rfl
  rw [h1, h2]
  exact List.set_set_perm (by simp; omega) (by simp; omega)

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- Analysis bits are only cleared by an assignment. -/
theorem assign_abit_le (s : Solver) (probing : Bool) (k : UInt32) (bb : Bool) (x : Lit) (rr : UInt32)
    (i : UInt32) (c : UInt8) (hc : AnaBit c) :
    (s.assign probing k bb x rr).abit i c = true → s.abit i c = true := by
  rw [assign_eq]
  have hS : (if k == 0 then s.markFixedLiteral x else s).asg = s.asg := by
    split
    · exact (markFixedLiteral_same s x).asg
    · rfl
  intro h
  have : ((if k == 0 then s.markFixedLiteral x else s).withAssign probing k bb x rr).abit i c = true := h
  unfold withAssign abit abits at this
  unfold abit abits
  rw [← hS]
  generalize (if k == 0 then s.markFixedLiteral x else s) = W at this ⊢
  simp only [Asg.assign] at this
  rw [ByteArray.get!_set!] at this
  split at this
  · exfalso
    have hc' : ∀ v : UInt8, (v = 0 ∨ v = 2) → (v &&& c) = 0 := by
      intro v hv; rcases hv with rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl <;> decide
    have hv : ((bb.toUInt32 &&& (((k == 0).toUInt32 &&& ((rr == UNIT_REASON).toUInt32 ^^^ 1)) ^^^ 1)).toUInt8 <<< 1) = 0 ∨
        ((bb.toUInt32 &&& (((k == 0).toUInt32 &&& ((rr == UNIT_REASON).toUInt32 ^^^ 1)) ^^^ 1)).toUInt8 <<< 1) = 2 := by
      cases bb <;> cases (k == 0) <;> cases (rr == UNIT_REASON) <;> decide
    rw [hc' _ hv] at this; simp at this
  · exact this

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem isFalse_lvl_le {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInvA Φ s) {y : Lit} (hy : s.IsFalse y) :
    s.lvl y ≤ s.level.toNat := by
  have ht : s.IsTrue (NOT y) := by
    have := (hs.core.valCons (NOT y)).1; rw [NOT_NOT] at this; exact this.mpr hy
  have := hs.levelOK.trueLe _ ht
  rwa [hs.core.lvlVar] at this

/-- Assigning the first literal of a live clause whose other literals are false. -/
theorem assignReference_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) {lit : Lit} {ref : Ref}
    (hlive : s.LiveRef ref) (hmem : lit ∈ (s.clauseL ref).take 2) (hx : s.ValidLit lit)
    (hun : ¬ s.IsTrue lit ∧ ¬ s.IsFalse lit) (hoth : ∀ y ∈ s.clauseL ref, y ≠ lit → s.IsFalse y) :
    SInv Φ (s.assignReference lit ref) ∧
    (∀ P c, P ≤ s.trailL.length → s.InvSAt P c → (s.assignReference lit ref).InvSAt P c) ∧
    Same' (s.assignReference lit ref) (s.withAssign s.probing (s.assignmentLevel lit ref) false lit ref) ∧
    (s.assignReference lit ref).propagate = s.propagate ∧
    (s.assignReference lit ref).IsTrue lit ∧
    ((s.assignReference lit ref).lvl lit = 0 ∨
      ∃ y ∈ s.clauseL ref, y ≠ lit ∧ (s.assignReference lit ref).lvl lit = s.lvl y) ∧
    (∀ y, s.IsFalse y → (s.assignReference lit ref).lvl y = s.lvl y) := by
  have hcl : ∀ j, j < (s.arena.size ref).toNat → s.arena.lit ref j ∈ s.clauseL ref :=
    fun j hj => lit_mem_litsL _ _ _ hj
  have hlvEq : ∀ y, s.asg.aLevel.get! (IDX y).toNat = UInt32.ofNat (s.lvl y) := by
    intro y; unfold lvl; simp
  have hk : (s.assignmentLevel lit ref).toNat ≤ s.level.toNat := by
    have : s.assignmentLevel lit ref ≤ s.level := by
      apply asgAssignmentLevel_le _ _ _ _ _ _ _ _ UInt32.zero_le
      intro j _ hj hne
      have hf := hoth _ (hcl j hj) hne
      have := isFalse_lvl_le hs.toA hf
      rw [UInt32.le_iff_toNat_le]; unfold lvl at this; exact this
    exact UInt32.le_iff_toNat_le.mp this
  have hge : ∀ y ∈ s.clauseL ref, y ≠ lit → s.lvl y ≤ (s.assignmentLevel lit ref).toNat := by
    intro y hy hne
    obtain ⟨j, hj, rfl⟩ := mem_litsL_iff.mp hy
    have := (le_asgAssignmentLevel s.arena s.asg.aLevel lit ref 0 (s.arena.size ref).toNat 0).2 j (Nat.zero_le _) hj hne
    unfold lvl; exact UInt32.le_iff_toNat_le.mp this
  have hnew : s.assignmentLevel lit ref ≠ 0 → NewReason Φ s (s.assignmentLevel lit ref) false lit ref := by
    intro hk0
    refine Or.inr (Or.inr ⟨rfl, hlive, hmem, fun y hy hne => ⟨hoth y hy hne, hge y hy hne⟩, ?_⟩)
    rcases asgAssignmentLevel_attained s.arena s.asg.aLevel lit ref 0 (s.arena.size ref).toNat 0 with
      e | ⟨j, _, hj, hne, he⟩
    · exact absurd e hk0
    · exact ⟨_, hcl j hj, hne, by unfold lvl; rw [he]; rfl⟩
  have hroot : s.assignmentLevel lit ref = 0 → Implied Φ [lit] := by
    intro h0
    apply Implied.unit (hs.db _ ((inDB_iff _ _).mpr (Or.inl ⟨ref, hlive, rfl⟩)))
    intro y hy hne
    have hf := hoth y hy hne
    have h0' : s.lvl y = 0 := by have := hge y hy hne; rw [h0] at this; simp at this; omega
    have ht : s.IsTrue (NOT y) := by
      have := (hs.core.valCons (NOT y)).1; rw [NOT_NOT] at this; exact this.mpr hf
    exact hs.roots _ ht (by rw [hs.core.lvlVar]; exact h0')
  obtain ⟨a1, a2, a3, a4⟩ := assign_sinv hs (probing := s.probing) hx hun hk hnew hroot
    (fun _ _ => liveRef_ne_decision hs.layout hlive)
  have e : (s.assignReference lit ref).asg = (s.withAssign s.probing (s.assignmentLevel lit ref) false lit ref).asg :=
    a3.asg
  have hlv : (s.assignReference lit ref).lvl lit = (s.assignmentLevel lit ref).toNat := by
    have := assign_lvl (s := s) (probing := s.probing) (level := s.assignmentLevel lit ref) (binary := false)
      (reason := ref) hs.core.sizes hx lit
    rw [ite_eq_left rfl] at this
    rw [← this]; unfold lvl; rw [e]
  refine ⟨a1, a2, a3, a4, ?_, ?_, fun y hy => ?_⟩
  rotate_left 2
  · have := assign_lvl (s := s) (probing := s.probing) (level := s.assignmentLevel lit ref) (binary := false)
      (reason := ref) hs.core.sizes hx y
    rw [ite_eq_right] at this
    · rw [← this]; unfold lvl; rw [e]
    · intro hi
      rcases (IDX_eq_iff y lit).mp hi with rfl | rfl
      · exact hun.2 hy
      · exact hun.1 ((hs.core.valCons lit).1.mpr hy)
  · have ht := (assign_core (probing := s.probing) (level := s.assignmentLevel lit ref) (binary := false)
      (reason := ref) hs.core hx hun).2.1
    unfold IsTrue at *; rw [e]; exact ht
  · rw [hlv]
    rcases asgAssignmentLevel_attained s.arena s.asg.aLevel lit ref 0 (s.arena.size ref).toNat 0 with
      e0 | ⟨j, _, hj, hne, he⟩
    · left; show (asgAssignmentLevel _ _ _ _ _ _ _).toNat = 0; rw [e0]; rfl
    · right; exact ⟨_, hcl j hj, hne, by unfold lvl; show (asgAssignmentLevel _ _ _ _ _ _ _).toNat = _; rw [← he]⟩

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem SInv.valid_false {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) {y : Lit} (hf : s.IsFalse y) :
    s.ValidLit y := by
  have ht : s.IsTrue (NOT y) := by
    have := (hs.core.valCons (NOT y)).1; rw [NOT_NOT] at this; exact this.mpr hf
  have := hs.rsizes.valid ht
  unfold ValidLit at *; rwa [IDX_NOT] at this

/-- The inputs of the queue invariant `QueueOK`: the active variables, the number of variables
  and the queue. -/
def QKey (s : Solver) := (actF s.flags, s.vars, s.queue)

theorem QueueOK.of_key {s t : Solver} (hk : QKey t = QKey s) (h : QueueOK s) : QueueOK t := by
  simp only [QKey, Prod.mk.injEq] at hk
  obtain ⟨hA, hv, hq⟩ := hk
  have hA' : (fun v => (t.flags.get! v &&& VarFlags.active) != 0) =
      (fun v => (s.flags.get! v &&& VarFlags.active) != 0) := hA
  refine ⟨?_, fun v hv' => ?_⟩
  · rw [hA', hv, hq]; exact h.1
  · have e : ((t.flags.get! v &&& VarFlags.active) != 0) = ((s.flags.get! v &&& VarFlags.active) != 0) :=
      congrFun hA v
    rw [hv]; exact h.2 v (by rw [← e]; exact hv')

theorem ActInv.queueOK {s : Solver} (h : ActInv s) : QueueOK s := ⟨h.dec.ql, h.core.bound⟩

/-- A flagged learning result keeps the queue invariant when the start had the activity
  invariant: the bump at the end of the analysis round still runs on it. -/
def QPres (s t : Solver) : Prop :=
  (∀ y ∈ s.clause.view, actF s.flags (IDX y).toNat = true) → ActInv s → QueueOK t

/-- A failed allocation changes neither the flags nor the queue. -/
theorem newLargeClause_invalid_qkey {s : Solver} (_hl : s.arena.Layout) (glue : UInt32) (lits : U32Vec)
    (h : (s.newLargeClause false true glue lits).1 = INVALID_REF) :
    QKey (s.newLargeClause false true glue lits).2 = QKey s := by
  generalize hal : s.arena.allocate true glue lits = R at h
  obtain ⟨o, b⟩ := R
  cases o with
  | none => unfold newLargeClause; simp only [hal]; rfl
  | some res =>
    exfalso
    unfold newLargeClause at h; simp only [hal] at h
    obtain ⟨_, hr, hle⟩ := Arena.allocate_some hal
    have hN : s.arena.sizeWards < 2 ^ 31 := by
      have := wardsOfClause_pos lits.size
      have hm : MAX_ARENA = 2 ^ 31 := by decide
      rw [hm] at hle; unfold Arena.sizeWards; omega
    have : res.toNat < 2 ^ 31 := by
      rw [hr, UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 4294967296 := rfl; omega)]; exact hN
    rw [h] at this; simp [INVALID_REF] at this

theorem newLargeClause_invalid {s : Solver} (_hl : s.arena.Layout) (glue : UInt32) (lits : U32Vec)
    (h : (s.newLargeClause false true glue lits).1 = INVALID_REF) :
    (s.newLargeClause false true glue lits).2.outOfResources = true := by
  generalize hal : s.arena.allocate true glue lits = R at h
  obtain ⟨o, b⟩ := R
  cases o with
  | none => unfold newLargeClause; simp only [hal]
  | some res =>
    exfalso
    unfold newLargeClause at h; simp only [hal] at h
    obtain ⟨_, hr, hle⟩ := Arena.allocate_some hal
    have hN : s.arena.sizeWards < 2 ^ 31 := by
      have := wardsOfClause_pos lits.size
      have hm : MAX_ARENA = 2 ^ 31 := by decide
      rw [hm] at hle; unfold Arena.sizeWards; omega
    have : res.toNat < 2 ^ 31 := by
      rw [hr, UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 4294967296 := rfl; omega)]; exact hN
    rw [h] at this; simp [INVALID_REF] at this

/-- The analysis-side fields without the clause buffer and `first_reducible` (learning a redundant
  clause may set it). -/
def anaRest (s : Solver) := (s.analyzed, s.removable, s.poisoned, s.shrinkable, s.minimize,
  s.levels, s.options, s.inconsistent, s.overflowed, s.watching, s.probing, s.outOfResources,
  s.conflictLit0, s.conflictLit1, s.importLit, s.importBits, s.vars, s.notPorted, s.exportMap, s.extend, s.extended,
  s.eliminated, s.etrail, s.lastIrredundant)

theorem anaRest_levels {s t : Solver} (h : anaRest t = anaRest s) : t.levels = s.levels :=
  congrArg (fun x => x.2.2.2.2.2.1) h
theorem anaRest_shrinkable {s t : Solver} (h : anaRest t = anaRest s) : t.shrinkable = s.shrinkable :=
  congrArg (fun x => x.2.2.2.1) h

theorem anaRest_of_ana {s t : Solver} (h : anaSide t = anaSide s) : anaRest t = anaRest s := by
  simp only [anaSide, Prod.mk.injEq] at h
  simp only [anaRest, h]

/-- Flags that analysis preserves. -/
def Flg (s : Solver) := (s.options, s.inconsistent, s.watching, s.probing, s.importLit, s.importBits, s.vars,
  s.exportMap, s.extend, s.extended, s.eliminated, s.etrail)

theorem flg_of_anaSide {s t : Solver} (h : anaSide t = anaSide s) : Flg t = Flg s := by
  simp only [anaSide, Prod.mk.injEq] at h
  simp only [Flg, h]

theorem flg_of_anaRest {s t : Solver} (h : anaRest t = anaRest s) : Flg t = Flg s := by
  simp only [anaRest, Prod.mk.injEq] at h
  simp only [Flg, h]

theorem AF0.flg {s t : Solver} (h : AF0 t s) : Flg t = Flg s := by
  simp only [Flg, h.options, h.inconsistent, h.watching, h.probing, h.importLit, h.importBits, h.vars, h.exportMap,
    h.extend, h.extended, h.eliminated, h.etrail]

theorem Flg.inconsistent {s t : Solver} (h : Flg t = Flg s) : t.inconsistent = s.inconsistent := by
  simp only [Flg, Prod.mk.injEq] at h; exact h.2.1
theorem Flg.options {s t : Solver} (h : Flg t = Flg s) : t.options = s.options := by
  simp only [Flg, Prod.mk.injEq] at h; exact h.1
theorem Flg.watching {s t : Solver} (h : Flg t = Flg s) : t.watching = s.watching := by
  simp only [Flg, Prod.mk.injEq] at h; exact h.2.2.1
theorem Flg.probing {s t : Solver} (h : Flg t = Flg s) : t.probing = s.probing := by
  simp only [Flg, Prod.mk.injEq] at h; exact h.2.2.2.1
theorem Flg.importLit {s t : Solver} (h : Flg t = Flg s) : t.importLit = s.importLit := by
  simp only [Flg, Prod.mk.injEq] at h; exact h.2.2.2.2.1
theorem Flg.importBits {s t : Solver} (h : Flg t = Flg s) : t.importBits = s.importBits := by
  simp only [Flg, Prod.mk.injEq] at h; exact h.2.2.2.2.2.1
theorem Flg.vars {s t : Solver} (h : Flg t = Flg s) : t.vars = s.vars := by
  simp only [Flg, Prod.mk.injEq] at h; exact h.2.2.2.2.2.2.1
theorem Flg.exportMap {s t : Solver} (h : Flg t = Flg s) : t.exportMap = s.exportMap := by
  simp only [Flg, Prod.mk.injEq] at h; exact h.2.2.2.2.2.2.2.1
theorem Flg.extend {s t : Solver} (h : Flg t = Flg s) : t.extend = s.extend := by
  simp only [Flg, Prod.mk.injEq] at h; exact h.2.2.2.2.2.2.2.2.1
theorem Flg.extended {s t : Solver} (h : Flg t = Flg s) : t.extended = s.extended := by
  simp only [Flg, Prod.mk.injEq] at h; exact h.2.2.2.2.2.2.2.2.2.1
theorem Flg.eliminated {s t : Solver} (h : Flg t = Flg s) : t.eliminated = s.eliminated := by
  simp only [Flg, Prod.mk.injEq] at h; exact h.2.2.2.2.2.2.2.2.2.2.1
theorem Flg.etrail {s t : Solver} (h : Flg t = Flg s) : t.etrail = s.etrail := by
  simp only [Flg, Prod.mk.injEq] at h; exact h.2.2.2.2.2.2.2.2.2.2.2

theorem markFixedLiteral_anaSide (s : Solver) (lit : Lit) : anaSide (s.markFixedLiteral lit) = anaSide s := by
  have h : ∀ (t : Solver) (idx : UInt32), anaSide (t.deactivateVariable idx) = anaSide t := by
    intro t idx; unfold deactivateVariable; dsimp only; split <;> rfl
  have := h (s.setVarFlag (IDX lit) VarFlags.fixed true) (IDX lit)
  exact this

theorem assign_anaSide (s : Solver) (probing : Bool) (k : UInt32) (bb : Bool) (x : Lit) (rr : UInt32) :
    anaSide (s.assign probing k bb x rr) = anaSide s := by
  rw [assign_eq]
  split
  · exact markFixedLiteral_anaSide s x
  · rfl

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- The facts established by learning. -/
theorem stable_of_pk {s t : Solver} (h : PKey t = PKey s) : t.stable = s.stable := by
  simp only [PKey, Prod.mk.injEq] at h; exact h.2.1

theorem assign_stable (s : Solver) (p : Bool) (k : UInt32) (b : Bool) (x : Lit) (r : UInt32) :
    (s.assign p k b x r).stable = s.stable := stable_of_pk (assign_pk s p k b x r)

theorem assignReference_stable (s : Solver) (x : Lit) (ref : Ref) : (s.assignReference x ref).stable = s.stable := by
  unfold assignReference; exact assign_stable _ _ _ _ _ _

theorem updateTargetAndBestPhases_stable (t : Solver) : t.updateTargetAndBestPhases.stable = t.stable := by
  unfold updateTargetAndBestPhases
  split
  · rfl
  · dsimp only
    repeat' split
    all_goals rfl

theorem backtrackAfterConflict_stable (s : Solver) (nl : UInt32) :
    (s.backtrackAfterConflict nl).stable = s.stable := by
  unfold backtrackAfterConflict
  rw [stable_of_pk (backtrackWithoutUpdatingPhases_pk _ _), updateTargetAndBestPhases_stable]
  split
  · exact stable_of_pk (backtrackWithoutUpdatingPhases_pk _ _)
  · rfl

structure LOut (Φ : (Nat → Bool) → Prop) (s t : Solver) : Prop where
  inv : SInv Φ t
  invS : ∀ c, t.InDB c → t.InvS c
  bits : ∀ i c, AnaBit c → t.abit i c = true → s.abit i c = true
  rest : anaRest t = anaRest s
  mono : IrrMono s t
  marks : t.marks = s.marks
  ll : LLOK s → LLOK t
  refs : ∀ r ∈ s.refsL, r ∈ t.refsL
  act : (∀ y ∈ s.clause.view, actF s.flags (IDX y).toNat = true) → ActInv s → ActInv t
  x : XInv s → XInv t
  stable : t.stable = s.stable

/-- Preconditions of learning the clause in `s.clause`. -/
structure LPre (Φ : (Nat → Bool) → Prop) (s : Solver) (P : Nat) : Prop where
  inv : SInvA Φ s
  stale : StaleOK s
  watching : s.watching = true
  level : s.level ≠ 0
  invP : ∀ c, s.InDB c → s.InvSAt P c
  framesLe : ∀ f ∈ s.framesL, f ≤ P
  implied : Implied Φ s.clause.view
  valid : ∀ y ∈ s.clause.view, s.ValidLit y
  marks : MarksClean s
  ll : LLOK s

theorem LPre.of_same {Φ : (Nat → Bool) → Prop} {s t : Solver} {P : Nat} (h : LPre Φ s P) (hS : Same t s)
    (hw : t.watching = s.watching) (hc : t.clause.view.Perm s.clause.view) (hm : t.marks = s.marks)
    (hl : t.lastLearned = s.lastLearned) :
    LPre Φ t P := by
  refine ⟨hS.sinvA h.inv, hS.staleOK h.stale, by rw [hw]; exact h.watching, by rw [hS.level]; exact h.level, fun c hc' => ?_,
    by rw [show t.framesL = s.framesL by simp [framesL, hS.frameTrail]]; exact h.framesLe,
    h.implied.perm (fun x hx => hc.mem_iff.mpr hx), fun y hy => ?_, h.marks.congr hm hS.vars,
    h.ll.congr hl (by unfold refsL; rw [hS.arena])⟩
  · rw [invSAt_congr hS.asg hS.frameTrail]; exact h.invP c ((hS.inDB c).mp hc')
  · unfold ValidLit; rw [hS.vars]; exact h.valid y (hc.mem_iff.mp hy)

/-- The learned clause before backtracking (C: the assertions of `kissat_learn_clause`): the first
  literal is false on the current level, the others are false below it, no literal twice. -/
structure LShape (s : Solver) : Prop where
  pos : 0 < s.clause.size
  first : s.IsFalse (s.clause.get! 0) ∧ s.lvl (s.clause.get! 0) = s.level.toNat
  rest : ∀ j, 1 ≤ j → j < s.clause.size → s.IsFalse (s.clause.get! j) ∧ s.lvl (s.clause.get! j) < s.level.toNat
  nodup : s.clause.view.Nodup

theorem LShape.congr {s t : Solver} (h : LShape s) (hc : t.clause = s.clause) (ha : t.asg = s.asg)
    (hl : t.level = s.level) : LShape t := by
  have eF : ∀ l, t.IsFalse l ↔ s.IsFalse l := by intro l; unfold IsFalse; rw [ha]
  have eL : t.lvl = s.lvl := by funext l; unfold lvl; rw [ha]
  refine ⟨by rw [hc]; exact h.pos, ?_, fun j h1 h2 => ?_, by rw [hc]; exact h.nodup⟩
  · rw [hc, eF, eL, hl]; exact h.first
  · rw [hc] at h2 ⊢; rw [eF, eL, hl]; exact h.rest j h1 h2

/-- The new level of `determineNewLevel` is below the current level and at least the levels of
  all literals but the first (C: `assert (new_level < solver->level)` in `kissat_backtrack_*`). -/
theorem newLevel_facts {s : Solver} (hsh : LShape s) (hl0 : s.level ≠ 0) {j nl : UInt32}
    (hj : j.toNat < s.level.toNat ∧ ∀ k, 1 ≤ k → k < s.clause.size → s.lvl (s.clause.get! k) ≤ j.toNat)
    (hnl : nl = j ∨ nl = s.level - 1) :
    nl < s.level ∧ ∀ k, 1 ≤ k → k < s.clause.size → s.lvl (s.clause.get! k) ≤ nl.toNat := by
  have hpos : 0 < s.level.toNat := by
    have : s.level.toNat ≠ 0 := fun e => hl0 (UInt32.toNat_inj.mp (by simpa using e))
    omega
  have e1 : (s.level - 1).toNat = s.level.toNat - 1 := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]; simp
  rcases hnl with rfl | rfl
  · exact ⟨UInt32.lt_iff_toNat_lt.mpr hj.1, hj.2⟩
  · refine ⟨UInt32.lt_iff_toNat_lt.mpr (by omega), fun k h1 h2 => ?_⟩
    have := (hsh.rest k h1 h2).2; omega

/-- After backtracking to `nl`, below the level of the first literal and at or above the levels of
  the others, the first literal is unassigned and the others stay false. -/
theorem shape_after_backtrack {Φ : (Nat → Bool) → Prop} {s s3 : Solver} {nl : UInt32} (hs : LShape s)
    (hc2 : s.Core) (hs3 : SInv Φ s3) (hlev3 : s3.level = nl) (haL : s3.asg.aLevel = s.asg.aLevel)
    (hkeep : ∀ l, s.IsTrue l → s.lvl l ≤ nl.toNat → s3.IsTrue l) (hcl : s3.clause = s.clause)
    (hlt : nl < s.level)
    (htl : ∀ k, 1 ≤ k → k < s.clause.size → s.lvl (s.clause.get! k) ≤ nl.toNat) :
    0 < s3.clause.size ∧ s3.asg.values.get! (s3.clause.get! 0).toNat = 0 ∧
    (∀ j, 1 ≤ j → j < s3.clause.size → s3.IsFalse (s3.clause.get! j)) ∧ s3.clause.view.Nodup := by
  have hl3 : s3.lvl = s.lvl := by funext l; unfold lvl; rw [haL]
  have hlt' := UInt32.lt_iff_toNat_lt.mp hlt
  rw [hcl]
  refine ⟨hs.pos, ?_, fun j h1 h2 => ?_, hs.nodup⟩
  · have hx := hs.first
    generalize s.clause.get! 0 = x at hx ⊢
    have hgt : nl.toNat < s3.lvl x := by rw [hl3, hx.2]; exact hlt'
    have hnt : ¬ s3.IsTrue x := fun ht => by
      have := hs3.levelOK.trueLe x ht; rw [hlev3] at this; omega
    have hnf : ¬ s3.IsFalse x := fun hf => by
      have ht := (hs3.core.valCons (NOT x)).1.mpr (by rw [NOT_NOT]; exact hf)
      have := hs3.levelOK.trueLe _ ht; rw [hlev3, hs3.core.lvlVar] at this; omega
    rcases hs3.core.domain x.toNat with h' | h' | h'
    · exact h'
    · exact absurd h' hnt
    · exact absurd h' hnf
  · have hf := (hs.rest j h1 h2).1
    have ht : s.IsTrue (NOT (s.clause.get! j)) := (hc2.valCons _).1.mpr (by rw [NOT_NOT]; exact hf)
    have ht3 := hkeep _ ht (by rw [hc2.lvlVar]; exact htl j h1 h2)
    have := (hs3.core.valCons _).1.mp ht3; rwa [NOT_NOT] at this

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- The facts on a learned clause after the checked assertion. -/
structure ClauseOK (Φ : (Nat → Bool) → Prop) (s : Solver) : Prop where
  inv : SInv Φ s
  invS : ∀ c, s.InDB c → s.InvS c
  watching : s.watching = true
  implied : Implied Φ s.clause.view
  valid : ∀ y ∈ s.clause.view, s.ValidLit y
  pos : 0 < s.clause.size
  first : s.asg.values.get! (s.clause.get! 0).toNat = 0
  others : ∀ j, 1 ≤ j → j < s.clause.size → s.IsFalse (s.clause.get! j)
  nodup : s.clause.view.Nodup

theorem ClauseOK.firstUn {Φ : (Nat → Bool) → Prop} {s : Solver} (h : ClauseOK Φ s) :
    ¬ s.IsTrue (s.clause.get! 0) ∧ ¬ s.IsFalse (s.clause.get! 0) := by
  unfold IsTrue IsFalse; rw [h.first]; simp [VAL_TRUE, VAL_FALSE]

theorem ClauseOK.noTaut {Φ : (Nat → Bool) → Prop} {s : Solver} (h : ClauseOK Φ s) : NoTaut s.clause.view := by
  have hc := h.inv.core
  have hTF : ∀ y, s.IsFalse y → s.IsTrue (NOT y) := fun y hy =>
    (hc.valCons (NOT y)).1.mpr (by rw [NOT_NOT]; exact hy)
  have hOF : ∀ y ∈ s.clause.view, y ≠ s.clause.get! 0 → s.IsFalse y := by
    intro y hy hne
    obtain ⟨j, hj, rfl⟩ := U32Vec.mem_view_pos _ _ hy
    have : j ≠ 0 := by intro e; subst e; exact hne rfl
    exact h.others j (by omega) hj
  intro x hx hn
  by_cases e0 : x = s.clause.get! 0
  · have hf := hOF (NOT x) hn (by rw [← e0]; exact NOT_ne x)
    have ht : s.IsTrue x := by have := hTF _ hf; rwa [NOT_NOT] at this
    exact h.firstUn.1 (by rw [← e0]; exact ht)
  · have hf := hOF x hx e0
    by_cases e1 : NOT x = s.clause.get! 0
    · exact h.firstUn.1 (by rw [← e1]; exact hTF _ hf)
    · exact (hc.valCons (NOT x)).2 ⟨hTF _ hf, hOF (NOT x) hn e1⟩

theorem ClauseOK.otherFalse {Φ : (Nat → Bool) → Prop} {s : Solver} (h : ClauseOK Φ s) :
    ∀ y ∈ s.clause.view, y ≠ s.clause.get! 0 → s.IsFalse y := by
  intro y hy hne
  obtain ⟨j, hj, rfl⟩ := U32Vec.mem_view_pos _ _ hy
  have : j ≠ 0 := by intro e; subst e; exact hne rfl
  exact h.others j (by omega) hj

/-- A propagated false literal has a level at most its push level. -/
theorem PropFalseAt.lvl_le {s : Solver} (hL : s.LevelOK) (hc : s.Core) {P : Nat} {w : Lit} {k : Nat}
    (h : s.PropFalseAt P w k) : s.lvl w ≤ k := by
  obtain ⟨_, ⟨p, hp, _, hk⟩ | ⟨_, h0, _⟩⟩ := h
  · have := hL.pushLe p _ hp
    rw [hc.lvlVar] at this; rw [hk]; exact this
  · omega

/-- The watch invariant holds for a clause `x :: y :: rest` with `x` true at a level at most that
  of `y`. -/
theorem invSAt_true_first {s : Solver} (hL : s.LevelOK) (hc : s.Core) {P : Nat} {c : List Lit} {x y : Lit}
    {rest : List Lit} (hcx : c = x :: y :: rest) (hx : s.IsTrue x) (hle : s.lvl x ≤ s.lvl y) :
    s.InvSAt P c := by
  have hnx : ¬ s.IsFalse x := fun hf => (hc.valCons x).2 ⟨hx, hf⟩
  subst hcx
  refine ⟨fun w0 w1 rs he k0 k1 h0 _ => ?_, fun w0 w1 rs he k h1 _ => ?_, fun w0 w1 z rs he k h0 _ => ?_⟩
  · simp at he; obtain ⟨rfl, _, _⟩ := he
    exact absurd h0.1 hnx
  · simp at he; obtain ⟨_, h1', _⟩ := he
    rw [← h1'] at h1
    exact ⟨x, by simp, hx, Nat.le_trans hle (h1.lvl_le hL hc)⟩
  · simp at he; obtain ⟨rfl, _, _⟩ := he
    exact absurd h0.1 hnx

def withUsed (t : Solver) (ref : Ref) : Solver := { t with arena := t.arena.setUsed ref MAX_USED }

theorem withUsed_units (t : Solver) (ref : Ref) : (withUsed t ref).units = t.units := by
  unfold withUsed; dsimp only

/-- The tail of `learnReference` after the checked assertion. -/
def largeTail (s : Solver) (notUip : Lit) (glue : UInt32) : Ref × Solver :=
  let (ref, t) := s.newRedundantClause glue
  if ref == INVALID_REF then (ref, t) else (ref, (withUsed t ref).assignReference notUip ref)

theorem largeTail_anaRest (s t : Solver) (ref : Ref) (n6 : anaSide t = anaSide { s with firstReducible := nlcFr s ref }) :
    anaRest ((withUsed t ref).assignReference (s.clause.get! 0) ref) = anaRest s := by
  have := assign_anaSide (withUsed t ref) (withUsed t ref).probing ((withUsed t ref).assignmentLevel (s.clause.get! 0) ref)
    false (s.clause.get! 0) ref
  rw [show (withUsed t ref).assignReference (s.clause.get! 0) ref = (withUsed t ref).assign (withUsed t ref).probing
    ((withUsed t ref).assignmentLevel (s.clause.get! 0) ref) false (s.clause.get! 0) ref from rfl, anaRest_of_ana this]
  have := anaRest_of_ana n6; exact this

theorem largeTail_act {s t : Solver} (ref : Ref) {x : Lit} (nF : actF t.flags = actF s.flags)
    (nX : fxS t.flags = fxS s.flags) (nK : unitsKey t = unitsKey s) (n5 : t.asg = s.asg)
    (n10 : t.vars = s.vars) (nq : t.queue = s.queue ∧ t.scores = s.scores ∧ t.stable = s.stable)
    (n4 : ∀ c, t.InDB c ↔ s.InDB c ∨ c = s.clause.view) (hu : AF (withUsed t ref) t)
    (hc : (withUsed t ref).Core) (hv : (withUsed t ref).ValidLit x)
    (hun : ¬ (withUsed t ref).IsTrue x ∧ ¬ (withUsed t ref).IsFalse x) (hx : x ∈ s.clause.view) :
    (∀ y ∈ s.clause.view, actF s.flags (IDX y).toNat = true) → ActInv s →
      ActInv ((withUsed t ref).assignReference x ref) := by
  intro hcl ha
  have h0 : ActInv t := ha.of_db nF n5 n10 nq.1 nq.2.1 nq.2.2 nX nK (fun c hc =>
    ((n4 c).mp hc).imp id (fun e => by subst e; exact hcl))
  have h1 : ActInv (withUsed t ref) := ActInv.of_key hu.actKey h0
  have hN : nvF (withUsed t ref).flags (withUsed t ref).asg (IDX x).toNat = false := by
    unfold nvF; rw [hu.act, nF, hcl x hx]; rfl
  exact h1.assign hc hv hun hN _ _ _ _

theorem AF.of_arena (t : Solver) (a : Arena) (h : Arena.Same t.arena a)
    (hr : ∀ x ∈ t.arena.chain 0 t.arena.sizeWards, a.reason x = t.arena.reason x) : AF ({ t with arena := a } : Solver) t :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => h, rfl, rfl⟩, hr⟩

theorem withUsed_af {Φ : (Nat → Bool) → Prop} {t : Solver} {ref : Ref} (n1 : SInv Φ t) (n2 : t.LiveRef ref) :
    AF (withUsed t ref) t :=
  AF.of_arena t _ (setUsed_same n1.layout n2.1 MAX_USED) (fun x _ => Arena.setUsed_reason _ _ _ x)

theorem withUsed_asg (t : Solver) (ref : Ref) : (withUsed t ref).asg = t.asg := rfl

theorem assignReference_eq (s : Solver) (lit : Lit) (ref : Ref) :
    s.assignReference lit ref = s.assign s.probing (s.assignmentLevel lit ref) false lit ref := rfl

section
attribute [local irreducible] withUsed

theorem largeTail_out {Φ : (Nat → Bool) → Prop} {s : Solver} (h : ClauseOK Φ s) (hn : 3 ≤ s.clause.size)
    {ref : Ref} {t : Solver} (n1 : SInv Φ t) (n2 : t.LiveRef ref) (n3 : t.clauseL ref = s.clause.view)
    (n4 : ∀ c, t.InDB c ↔ s.InDB c ∨ c = s.clause.view) (n5 : t.asg = s.asg)
    (n6 : anaSide t = anaSide { s with firstReducible := nlcFr s ref }) (_n7 : t.level = s.level) (n8 : t.propagate = s.propagate) (n9 : t.frameTrail = s.frameTrail)
    (n10 : t.vars = s.vars) (_n11 : t.options = s.options) (n12 : IrrMono s t)
    (nA : t.marks = s.marks ∧ t.lastLearned = s.lastLearned ∧ t.refsL = s.refsL ++ [ref])
    (nF : actF t.flags = actF s.flags) (nX : fxS t.flags = fxS s.flags) (nK : unitsKey t = unitsKey s)
    (nQ : t.queue = s.queue ∧ t.scores = s.scores ∧ t.stable = s.stable)
    (nXI : XInv s → XInv t)
    (hmax : ∀ j, 1 ≤ j → j < s.clause.size → s.lvl (s.clause.get! j) ≤ s.lvl (s.clause.get! 1)) :
    LOut Φ s ((withUsed t ref).assignReference (s.clause.get! 0) ref) := by
  -- the clause buffer is unchanged
  have hcl : t.clause = s.clause := by have := n6; simp only [anaSide, Prod.mk.injEq] at this; exact this.1
  -- `withUsed`
  have hu : AF (withUsed t ref) t := withUsed_af n1 n2
  have hu1 : SInv Φ (withUsed t ref) := hu.sinv n1
  have huL : (withUsed t ref).LiveRef ref := (hu.liveRef ref).mpr n2
  have huC : (withUsed t ref).clauseL ref = s.clause.view := by rw [hu.clauseL ref n2.1, n3]
  have hfirst := h.firstUn
  have eT : ∀ l, (withUsed t ref).IsTrue l ↔ s.IsTrue l := by
    intro l; unfold IsTrue; rw [show (withUsed t ref).asg = s.asg by rw [withUsed_asg, n5]]
  have eF : ∀ l, (withUsed t ref).IsFalse l ↔ s.IsFalse l := by
    intro l; unfold IsFalse; rw [show (withUsed t ref).asg = s.asg by rw [withUsed_asg, n5]]
  have hmem0 : s.clause.get! 0 ∈ s.clause.view := U32Vec.get!_mem_view _ _ h.pos
  have hval0 : (withUsed t ref).ValidLit (s.clause.get! 0) := by
    unfold ValidLit; rw [show (withUsed t ref).vars = s.vars by rw [hu.vars, n10]]; exact h.valid _ hmem0
  have hun0 : ¬ (withUsed t ref).IsTrue (s.clause.get! 0) ∧ ¬ (withUsed t ref).IsFalse (s.clause.get! 0) :=
    ⟨fun h' => hfirst.1 ((eT _).mp h'), fun h' => hfirst.2 ((eF _).mp h')⟩
  have hmem02 : s.clause.get! 0 ∈ s.clause.view.take 2 := by
    obtain ⟨a, rest, he⟩ : ∃ a rest, s.clause.view = a :: rest := by
      cases hv : s.clause.view with
      | nil => have := h.pos; rw [← U32Vec.length_view, hv] at this; simp at this
      | cons a rest => exact ⟨a, rest, rfl⟩
    rw [U32Vec.get!_eq_view, he]; simp
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := assignReference_spec hu1 huL (by rw [huC]; exact hmem02) hval0 hun0
    (fun y hy hne => (eF y).mpr (h.otherFalse y (by rw [huC] at hy; exact hy) hne))
  refine ⟨a1, ?_, ?_, ?_, (n12.trans hu.irrMono).trans (assign_irrMono hu1.core hval0 hun0), ?mk, ?ll, ?refs, ?act,
    ?xx, ?st⟩
  case st => exact (assign_stable _ _ _ _ _ _).trans (by unfold withUsed; exact nQ.2.2)
  case act => exact largeTail_act ref nF nX nK n5 n10 nQ n4 hu hu1.core hval0 hun0 hmem0
  case xx =>
    intro hx
    have xt : XInv t := nXI hx
    show XInv ((withUsed t ref).assign _ _ _ _ _)
    exact (XInv.of_af hu xt).congr (s := withUsed t ref) (by rw [assign_arena]) (by rw [assign_watches])
      (assign_lkey _ _ _ _ _ _)
  case mk =>
    show ((withUsed t ref).assign _ _ _ _ _).marks = _; rw [assign_marks, hu.marks]; exact nA.1
  case ll =>
    refine fun hl => hl.mono ?_ (fun r hr => ?_)
    · show ((withUsed t ref).assign _ _ _ _ _).lastLearned = _; rw [assign_lastLearned, hu.ll]; exact nA.2.1
    · show r ∈ ((withUsed t ref).assign _ _ _ _ _).refsL
      unfold refsL; rw [assign_arena]
      show r ∈ (withUsed t ref).refsL
      rw [hu.refsL, nA.2.2]; exact List.mem_append_left _ hr
  case refs =>
    intro r hr
    show r ∈ ((withUsed t ref).assign _ _ _ _ _).refsL
    unfold refsL; rw [assign_arena]
    show r ∈ (withUsed t ref).refsL
    rw [hu.refsL, nA.2.2]; exact List.mem_append_left _ hr
  · intro c hc
    have hc' : (withUsed t ref).InDB c := by
      have := a3.watches; have := a3.arena
      exact (inDB_congr (by rw [a3.watches]; rfl) (by rw [a3.arena]; rfl) c).mp hc
    unfold InvS; rw [a4]
    have hc2 : t.InDB c := (hu.inDB c).mp hc'
    rcases (n4 c).mp hc2 with hold | rfl
    · -- old clauses: the watch invariant at `s.propagate`
      apply a2 _ c hu1.levelOK.propLe
      rw [hu.invSAt]
      have := h.invS c hold
      unfold InvS at this
      have e := invSAt_congr (t := t) (s := s) n5 n9 s.propagate c
      rw [hu.propagate, n8]
      exact e.mpr this
    · -- the new clause: its first literal is true at the level of the second one
      obtain ⟨x0, x1, rest, hv⟩ : ∃ x0 x1 rest, s.clause.view = x0 :: x1 :: rest := by
        have hlen : 3 ≤ s.clause.view.length := by simpa using hn
        rcases hv : s.clause.view with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
        · rw [hv] at hlen; simp at hlen
        · rw [hv] at hlen; simp at hlen
        · exact ⟨x0, x1, rest, rfl⟩
      have e0 : s.clause.get! 0 = x0 := by rw [U32Vec.get!_eq_view, hv]; rfl
      have e1 : s.clause.get! 1 = x1 := by rw [U32Vec.get!_eq_view, hv]; rfl
      rw [hv]
      refine invSAt_true_first a1.levelOK a1.core rfl (by rw [← e0]; exact a5) ?_
      rw [← e0, ← e1]
      have eW : (withUsed t ref).lvl = s.lvl := by funext l; unfold lvl; rw [withUsed_asg, n5]
      have hyF : (withUsed t ref).IsFalse (s.clause.get! 1) := (eF _).mpr (h.others 1 (by omega) (by omega))
      rw [a7 _ hyF, eW]
      rcases a6 with e | ⟨z, hz, hne, e⟩
      · rw [e]; exact Nat.zero_le _
      · rw [e, eW]
        rw [huC] at hz
        obtain ⟨j, hj, rfl⟩ := U32Vec.mem_view_pos _ _ hz
        have : j ≠ 0 := by intro e'; subst e'; exact hne rfl
        exact hmax j (by omega) hj
  · intro i c hc hb
    have := assign_abit_le _ _ _ _ _ _ i c hc hb
    have e : (withUsed t ref).abit i c = s.abit i c := by unfold abit abits; rw [show (withUsed t ref).asg = s.asg by rw [withUsed_asg, n5]]
    rw [e] at this; exact this
  · exact largeTail_anaRest s t ref n6


end
end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem learnLargeTail_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (h : ClauseOK Φ s) (hn : 3 ≤ s.clause.size)
    (hmax : ∀ j, 1 ≤ j → j < s.clause.size → s.lvl (s.clause.get! j) ≤ s.lvl (s.clause.get! 1))
    (glue : UInt32) :
    ((s.largeTail (s.clause.get! 0) glue).2.outOfResources = true ∧
      QKey (s.largeTail (s.clause.get! 0) glue).2 = QKey s) ∨ LOut Φ s (s.largeTail (s.clause.get! 0) glue).2 := by
  have hnr : s.newRedundantClause glue = s.newLargeClause false true glue s.clause := by
    unfold newRedundantClause newClause
    rw [ite_eq_right (by simp; omega)]
  unfold largeTail
  rw [hnr]
  by_cases hinv : (s.newLargeClause false true glue s.clause).1 = INVALID_REF
  · left
    have := newLargeClause_invalid h.inv.layout glue s.clause hinv
    have hk := newLargeClause_invalid_qkey h.inv.layout glue s.clause hinv
    generalize s.newLargeClause false true glue s.clause = R at hinv this hk ⊢
    obtain ⟨ref, t⟩ := R
    simp only at hinv this hk ⊢
    rw [ite_eq_left (by simp [hinv])]; exact ⟨this, hk⟩
  right
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := newLargeClause_spec h.inv h.watching glue s.clause hn
    h.nodup h.valid h.implied hinv
  have hn32 : s.clause.size < 2 ^ 32 := by
    have := nodup_valid_length h.inv.ws _ h.nodup h.valid; simpa using this
  have nA := newLargeClause_aux h.inv h.watching glue s.clause hn32 hinv
  have nF := actF_newLargeClause s false true glue s.clause h.watching
  have nX := fxS_newLargeClause s false true glue s.clause h.watching
  have nQ := hq_newLargeClause s false true glue s.clause h.watching
  have nK := ukey_newLargeClause s false true glue s.clause h.watching
  have nR : XInv s → XInv (s.newLargeClause false true glue s.clause).2 := fun hx =>
    newLargeClause_red_xinv h.inv h.watching glue s.clause hn h.nodup h.valid hinv hx h.noTaut
  generalize s.newLargeClause false true glue s.clause = R at hinv n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 nA nF nX nQ nK nR ⊢
  obtain ⟨ref, t⟩ := R
  simp only at hinv n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 nR ⊢
  rw [ite_eq_right (by simpa using hinv)]
  exact largeTail_out h hn n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 nA nF nX nK nQ nR hmax

theorem Quiet.lpre {Φ : (Nat → Bool) → Prop} {s t : Solver} {P : Nat} (h : LPre Φ s P) (hq : Quiet t s) :
    LPre Φ t P := by
  have hw : t.watching = s.watching := by
    have := hq.ana; simp only [anaSide, Prod.mk.injEq] at this; exact this.2.2.2.2.2.2.2.2.2.2.1
  exact h.of_same hq.same hw (by rw [hq.clause]) hq.marks hq.ll

theorem Quiet.abit {s t : Solver} (hq : Quiet t s) (i : UInt32) (c : UInt8) : t.abit i c = s.abit i c := by
  unfold Solver.abit Solver.abits; rw [hq.same.asg]

theorem anaRest_clause (s : Solver) (c : U32Vec) : anaRest ({ s with clause := c } : Solver) = anaRest s := rfl
theorem abit_clause (s : Solver) (c : U32Vec) (i : UInt32) (b : UInt8) :
    ({ s with clause := c } : Solver).abit i b = s.abit i b := rfl

theorem LOut.trans_quiet {Φ : (Nat → Bool) → Prop} {s t u : Solver} (h : LOut Φ t u) (hq : Quiet t s) :
    LOut Φ s u :=
  ⟨h.inv, h.invS, fun i c hc hb => by rw [← hq.abit]; exact h.bits i c hc hb,
   by rw [h.rest, anaRest_of_ana hq.ana], (IrrMono.of_eq hq.same.asg hq.same.arena
     hq.same.watches).trans h.mono, h.marks.trans hq.marks,
   fun hl => h.ll (hl.congr hq.ll (by unfold refsL; rw [hq.same.arena])),
   fun r hr => h.refs r (by unfold refsL at *; rw [hq.same.arena]; exact hr),
   fun hcl ha => h.act (fun y hy => by rw [hq.act]; rw [hq.clause] at hy; exact hcl y hy) (ActInv.of_key hq.actKey ha),
   fun hx => h.x (hq.xinv hx), h.stable.trans hq.hq.2.2.1⟩

/-- After learning: the first literal of the learned clause is true, assigned at the root, by a
  binary reason, or by the new large clause `ref` (whose size is the clause size); the clause has no
  duplicates. -/
def UF (t : Solver) (ref : Ref) : Prop :=
  t.IsTrue (t.clause.get! 0) ∧ (t.lvl (t.clause.get! 0) = 0 ∨ t.binOf (t.clause.get! 0) = true ∨
    (t.binOf (t.clause.get! 0) = false ∧ t.reasonOf (t.clause.get! 0) = ref ∧ ref ∈ t.refsL ∧
      (t.arena.size ref).toNat = t.clause.size)) ∧ t.clause.view.Nodup ∧ 0 < t.clause.size ∧
  (ref ≠ INVALID_REF → ref ∈ t.refsL)

theorem assign_first {s : Solver} (hc : s.Core) (hrs : s.ReasonSizes) {x : Lit} (hx : s.ValidLit x)
    (p : Bool) (k : UInt32) (bb : Bool) (rr : UInt32) :
    (s.assign p k bb x rr).IsTrue x ∧ (s.assign p k bb x rr).lvl x = k.toNat ∧
    (k ≠ 0 → (s.assign p k bb x rr).binOf x = bb ∧ (s.assign p k bb x rr).reasonOf x = rr) := by
  have e : (s.assign p k bb x rr).asg = (s.withAssign p k bb x rr).asg := by
    rw [assign_eq]; split
    · show (s.markFixedLiteral x).asg.assign p k bb x rr = s.asg.assign p k bb x rr
      rw [markFixedLiteral_asg]
    · rfl
  have eT : (s.assign p k bb x rr).IsTrue x ↔ (s.withAssign p k bb x rr).IsTrue x := by unfold IsTrue; rw [e]
  have eL : (s.assign p k bb x rr).lvl x = (s.withAssign p k bb x rr).lvl x := by unfold lvl; rw [e]
  have eB : (s.assign p k bb x rr).binOf x = (s.withAssign p k bb x rr).binOf x := by
    unfold binOf isBinaryReason abit abits; rw [e]
  have eR : (s.assign p k bb x rr).reasonOf x = (s.withAssign p k bb x rr).reasonOf x := by
    unfold reasonOf reasonIdx; rw [e]
  refine ⟨eT.mpr ((assign_isTrue hc.sizes hx x).mpr (Or.inl rfl)), ?_, fun hk => ?_⟩
  · rw [eL, assign_lvl hc.sizes hx]; simp
  · rw [eB, eR]; exact ⟨assign_binOf_self hrs hx hk, assign_reasonOf_self hrs hx hk⟩


theorem anaSide_clause {s t : Solver} (h : anaSide t = anaSide s) : t.clause = s.clause := by
  simp only [anaSide, Prod.mk.injEq] at h; exact h.1

theorem assign_clause' (W : Solver) (p : Bool) (k : UInt32) (bb : Bool) (x : Lit) (rr : UInt32) :
    (W.assign p k bb x rr).clause = W.clause := anaSide_clause (assign_anaSide W p k bb x rr)

theorem withUsed_clause (t : Solver) (ref : Ref) : (withUsed t ref).clause = t.clause := rfl

theorem learnLargeTail_uf {Φ : (Nat → Bool) → Prop} {s : Solver} (h : ClauseOK Φ s) (hn : 3 ≤ s.clause.size)
    (glue : UInt32) :
    (s.largeTail (s.clause.get! 0) glue).2.outOfResources = true ∨
      UF (s.largeTail (s.clause.get! 0) glue).2 (s.largeTail (s.clause.get! 0) glue).1 := by
  have hnr : s.newRedundantClause glue = s.newLargeClause false true glue s.clause := by
    unfold newRedundantClause newClause
    rw [ite_eq_right (by simp; omega)]
  unfold largeTail
  rw [hnr]
  by_cases hinv : (s.newLargeClause false true glue s.clause).1 = INVALID_REF
  · left
    have := newLargeClause_invalid h.inv.layout glue s.clause hinv
    generalize s.newLargeClause false true glue s.clause = R at hinv this ⊢
    obtain ⟨ref, t⟩ := R
    simp only at hinv this ⊢
    rw [ite_eq_left (by simp [hinv])]; exact this
  right
  obtain ⟨n1, n2, n3, -, n5, n6, -, -, -, n10, -, -⟩ := newLargeClause_spec h.inv h.watching glue s.clause hn
    h.nodup h.valid h.implied hinv
  generalize s.newLargeClause false true glue s.clause = R at hinv n1 n2 n3 n5 n6 n10 ⊢
  obtain ⟨ref, t⟩ := R
  simp only at hinv n1 n2 n3 n5 n6 n10 ⊢
  rw [ite_eq_right (by simpa using hinv)]
  simp only
  have hu : AF (withUsed t ref) t := withUsed_af n1 n2
  have hu1 : SInv Φ (withUsed t ref) := hu.sinv n1
  have hmem0 : s.clause.get! 0 ∈ s.clause.view := U32Vec.get!_mem_view _ _ h.pos
  have hval0 : (withUsed t ref).ValidLit (s.clause.get! 0) := by
    unfold ValidLit; rw [show (withUsed t ref).vars = s.vars by rw [← n10]; rfl]; exact h.valid _ hmem0
  obtain ⟨u1, u2, u3⟩ := assign_first hu1.core hu1.rsizes hval0 (withUsed t ref).probing
    ((withUsed t ref).assignmentLevel (s.clause.get! 0) ref) false ref
  have hcl : ((withUsed t ref).assign (withUsed t ref).probing ((withUsed t ref).assignmentLevel (s.clause.get! 0) ref)
      false (s.clause.get! 0) ref).clause = s.clause := by
    rw [assign_clause', withUsed_clause]; have := anaSide_clause n6; exact this
  show UF ((withUsed t ref).assign (withUsed t ref).probing ((withUsed t ref).assignmentLevel (s.clause.get! 0) ref)
      false (s.clause.get! 0) ref) ref
  unfold UF; rw [hcl]
  have hrefT : ref ∈ ((withUsed t ref).assign (withUsed t ref).probing
      ((withUsed t ref).assignmentLevel (s.clause.get! 0) ref) false (s.clause.get! 0) ref).refsL := by
    unfold refsL; rw [assign_arena]; show ref ∈ (withUsed t ref).refsL; rw [hu.refsL]; exact n2.1
  refine ⟨u1, ?_, h.nodup, h.pos, fun _ => hrefT⟩
  by_cases hk : (withUsed t ref).assignmentLevel (s.clause.get! 0) ref = 0
  · left; rw [u2, hk]; rfl
  · right; right
    obtain ⟨b1, b2⟩ := u3 hk
    refine ⟨b1, b2, hrefT, ?_⟩
    · rw [assign_arena]
      show ((withUsed t ref).arena.size ref).toNat = _
      rw [hu.arena.size ref n2.1, ← length_litsL]
      show (t.clauseL ref).length = _
      rw [n3]; simp


theorem actChain4 {s s1 s2 s3 s4 : Solver} (q1 : Quiet s4 s3) (bact : ActInv s2 → ActInv s3) (d1 : Quiet s2 s1)
    (hk1 : actKey s1 = actKey s) (ha : ActInv s) : ActInv s4 :=
  ActInv.of_key q1.actKey (bact (ActInv.of_key d1.actKey (ActInv.of_key hk1 ha)))

/-- The learned clause literals stay active through the learning prefix. -/
theorem actChain4_cl {s s1 s2 s3 s4 : Solver} (q1 : Quiet s4 s3) (bfl : s3.flags = s2.flags) (d1 : Quiet s2 s1)
    (hf1 : s1.flags = s.flags) (hcl : s4.clause.view.Perm s.clause.view)
    (h : ∀ y ∈ s.clause.view, actF s.flags (IDX y).toNat = true) :
    ∀ y ∈ s4.clause.view, actF s4.flags (IDX y).toNat = true := by
  intro y hy
  rw [q1.act, bfl, d1.act, hf1]; exact h y (hcl.mem_iff.mp hy)

theorem learnRef_act {s s1 s2 s3 s4 t : Solver} (q1 : Quiet s4 s3) (bact : ActInv s2 → ActInv s3) (bfl : s3.flags = s2.flags)
    (d1 : Quiet s2 s1) (hk1 : actKey s1 = actKey s) (hf1 : s1.flags = s.flags) (hcl : s4.clause.view.Perm s.clause.view)
    (tail : (∀ y ∈ s4.clause.view, actF s4.flags (IDX y).toNat = true) → ActInv s4 → ActInv t) :
    (∀ y ∈ s.clause.view, actF s.flags (IDX y).toNat = true) → ActInv s → ActInv t :=
  fun h ha => tail (actChain4_cl q1 bfl d1 hf1 hcl h) (actChain4 q1 bact d1 hk1 ha)

theorem learnReference_spec {Φ : (Nat → Bool) → Prop} {s : Solver} {P : Nat} (h : LPre Φ s P) (hsh : LShape s)
    (hn : 3 ≤ s.clause.size) (glue : UInt32) :
    ((s.learnReference (s.clause.get! 0) glue).2.overflowed = true ∧ QPres s (s.learnReference (s.clause.get! 0) glue).2) ∨
    ((s.learnReference (s.clause.get! 0) glue).2.outOfResources = true ∧
      QPres s (s.learnReference (s.clause.get! 0) glue).2) ∨
    (LOut Φ s (s.learnReference (s.clause.get! 0) glue).2 ∧
      UF (s.learnReference (s.clause.get! 0) glue).2 (s.learnReference (s.clause.get! 0) glue).1) := by
  unfold learnReference
  dsimp only
  have hbl : ∀ k, 1 ≤ k → k < s.clause.size → s.lvl (s.clause.get! k) ≤ (s.level - 1).toNat := by
    intro k h1 h2
    have := (hsh.rest k h1 h2).2
    have hpos : 0 < s.level.toNat := by
      have : s.level.toNat ≠ 0 := fun e => h.level (UInt32.toNat_inj.mp (by simpa using e))
      omega
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]; simp; omega
  obtain ⟨j1, j2, j3⟩ := selectJump_spec s (s.level - 1) s.clause.size 2 (s.clause.get! 1)
    (s.level' (s.clause.get! 1)) 1 (by omega) rfl (Nat.le_refl _) (by omega)
  obtain ⟨jl1, jl2⟩ := selectJump_level s (s.level - 1) s.clause.size hbl 2 (s.clause.get! 1)
    (s.level' (s.clause.get! 1)) 1 rfl (fun k h1 h2 => by rw [show k = 1 by omega]; exact Nat.le_refl _)
  generalize s.selectJump (s.level - 1) 2 s.clause.size (s.clause.get! 1) (s.level' (s.clause.get! 1)) 1 = J
    at j1 j2 j3 jl1 jl2 ⊢
  obtain ⟨jl, jlev, q⟩ := J
  simp only at j1 j2 j3 jl1 jl2 ⊢
  -- the swapped clause
  have hperm := swap_perm s.clause q j2 j3
  rw [← j1] at hperm
  have hget0 : ((s.clause.set! q (s.clause.get! 1)).set! 1 jl).get! 0 = s.clause.get! 0 := by
    rw [U32Vec.get!_set!_ne _ _ _ _ (by omega), U32Vec.get!_set!_ne _ _ _ _ (by omega)]
  have hjlev : jlev.toNat < s.level.toNat := by
    rw [jl1, j1]; exact (hsh.rest q j2 j3).2
  generalize hs1 : ({ s with clause := (s.clause.set! q (s.clause.get! 1)).set! 1 jl } : Solver) = s1 at ⊢
  have hS1 : Same s1 s := by rw [← hs1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hf1 : s1.flags = s.flags := by rw [← hs1]
  have hk1 : actKey s1 = actKey s := actKey_of_asg (by rw [hf1]) hS1.asg hS1.vars (by rw [← hs1]) (by rw [← hs1])
    (by rw [← hs1]) hS1.inDB (by rw [hf1]) (by rw [← hs1]; exact unitsKey_eq rfl rfl rfl rfl)
  have hcl1 : s1.clause = (s.clause.set! q (s.clause.get! 1)).set! 1 jl := by rw [← hs1]
  have hp1 : LPre Φ s1 P := h.of_same hS1 (by rw [← hs1]) (by rw [hcl1]; exact hperm) (by rw [← hs1])
    (by rw [← hs1])
  have hmk1 : s1.marks = s.marks := by rw [← hs1]
  have hll1 : s1.lastLearned = s.lastLearned := by rw [← hs1]
  have hsz1 : 3 ≤ s1.clause.size := by rw [hcl1]; simpa using hn
  have hrest1 : anaRest s1 = anaRest s := by rw [← hs1]; exact anaRest_clause _ _
  have hbits1 : ∀ i c, s1.abit i c = s.abit i c := by intro i c; rw [← hs1]; exact abit_clause _ _ _ _
  have hnot : s.clause.get! 0 = s1.clause.get! 0 := by rw [hcl1, hget0]
  have eF1 : ∀ l, s1.IsFalse l ↔ s.IsFalse l := by intro l; unfold IsFalse; rw [hS1.asg]
  have eL1 : s1.lvl = s.lvl := by funext l; unfold lvl; rw [hS1.asg]
  have hswap : ∀ k, 1 ≤ k → k < s1.clause.size → ∃ k', 1 ≤ k' ∧ k' < s.clause.size ∧
      s1.clause.get! k = s.clause.get! k' := by
    intro k h1 h2
    rw [hcl1, j1]; rw [hcl1, j1] at h2
    exact swap_get!_cases s.clause q j2 j3 k h1 (by simpa using h2)
  have hsh1 : LShape s1 := by
    refine ⟨by omega, by rw [← hnot, eF1, eL1, hS1.level]; exact hsh.first, fun j h1 h2 => ?_,
      by rw [hcl1]; exact hperm.nodup_iff.mpr hsh.nodup⟩
    obtain ⟨k', k1, k2, e⟩ := hswap j h1 h2
    rw [e, eF1, eL1, hS1.level]; exact hsh.rest k' k1 k2
  have hj1 : jlev.toNat < s1.level.toNat ∧
      ∀ k, 1 ≤ k → k < s1.clause.size → s1.lvl (s1.clause.get! k) ≤ jlev.toNat := by
    refine ⟨by rw [hS1.level]; exact hjlev, fun k h1 h2 => ?_⟩
    obtain ⟨k', k1, k2, e⟩ := hswap k h1 h2
    rw [e, eL1]; exact jl2 k' k1 k2
  rw [hnot]
  obtain ⟨d1, d2⟩ := determineNewLevel_spec s1 jlev
  generalize s1.determineNewLevel jlev = D at d1 d2
  obtain ⟨nl, s2⟩ := D
  simp only at d1 d2 ⊢
  have hp2 : LPre Φ s2 P := d1.lpre hp1
  have hcl2 : s2.clause = s1.clause := d1.clause
  have hsh2 : LShape s2 := hsh1.congr hcl2 d1.same.asg d1.same.level
  obtain ⟨hlt1, htl1⟩ := newLevel_facts hsh1 hp1.level hj1 d2
  have hlt : nl < s2.level := by rw [d1.same.level]; exact hlt1
  have htl : ∀ k, 1 ≤ k → k < s2.clause.size → s2.lvl (s2.clause.get! k) ≤ nl.toNat := by
    have eL2 : s2.lvl = s1.lvl := by funext l; unfold lvl; rw [d1.same.asg]
    rw [hcl2, eL2]; exact htl1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, -, bact, bfl⟩ := backtrackAfterConflict_specA hp2.inv hp2.stale hp2.level hlt hp2.invP hp2.framesLe
  have ax3 := backtrackAfterConflict_auxSide s2 nl
  have hm3 : IrrMono s (s2.backtrackAfterConflict nl) :=
    ((IrrMono.of_eq hS1.asg hS1.arena hS1.watches).trans
      (IrrMono.of_eq d1.same.asg d1.same.arena d1.same.watches)).trans
      (IrrMono.of_keep b6 b7 b10 (fun l h1 h2 => b11 l h1 (by rw [h2]; exact Nat.zero_le _)))
  have hst3 := backtrackAfterConflict_stable s2 nl
  have hcl3' : (s2.backtrackAfterConflict nl).clause = s2.clause := by
    have := b4; simp only [anaSide, Prod.mk.injEq] at this; exact this.1
  have hcf := shape_after_backtrack hsh2 hp2.inv.core b1 b2 b10 b11 hcl3' hlt htl
  generalize s2.backtrackAfterConflict nl = s3 at b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 hm3 ax3 bact bfl hst3 hcl3' hcf ⊢
  obtain ⟨c1, c2, c3, c4⟩ := hcf
  have hcl3 : s3.clause = s2.clause := hcl3'
  have hw3 : s3.watching = s2.watching := by
    have := b4; simp only [anaSide, Prod.mk.injEq] at this; exact this.2.2.2.2.2.2.2.2.2.2.1
  have hperm3 : s3.clause.view.Perm s.clause.view := by rw [hcl3, hcl2, hcl1]; exact hperm
  have hCOK : ClauseOK Φ s3 := by
    refine ⟨b1, b3, ?_, ?_, ?_, c1, c2, c3, c4⟩
    · rw [hw3]
      have := d1.ana; simp only [anaSide, Prod.mk.injEq] at this; rw [this.2.2.2.2.2.2.2.2.2.2.1]
      exact hp1.watching
    · rw [hcl3, hcl2]; exact hp1.implied
    · intro y hy; rw [hcl3, hcl2] at hy; unfold ValidLit; rw [b8, d1.same.vars]; exact hp1.valid y hy
  have hn3 : 3 ≤ s3.clause.size := by rw [hcl3, hcl2]; exact hsz1
  have hnot3 : s1.clause.get! 0 = s3.clause.get! 0 := by rw [hcl3, hcl2]
  rw [hnot3]
  have hmax3 : ∀ j, 1 ≤ j → j < s3.clause.size → s3.lvl (s3.clause.get! j) ≤ s3.lvl (s3.clause.get! 1) := by
    have eL3 : s3.lvl = s1.lvl := by funext l; unfold lvl; rw [b10, d1.same.asg]
    have e1 : s1.clause.get! 1 = jl := by rw [hcl1]; exact U32Vec.get!_set!_self _ _ _ (by simp; omega)
    have hjl : s1.lvl jl = jlev.toNat := by rw [eL1]; exact congrArg UInt32.toNat jl1.symm
    rw [hcl3, hcl2, eL3, e1, hjl]
    exact hj1.2
  have tail := learnLargeTail_spec hCOK hn3 hmax3 glue
  have tailU := learnLargeTail_uf hCOK hn3 glue
  have heq : ∀ (x : Ref × Solver), x = s3.largeTail (s3.clause.get! 0) glue →
      ((x.2.overflowed = true ∧ QPres s x.2) ∨ (x.2.outOfResources = true ∧ QPres s x.2) ∨
        (LOut Φ s x.2 ∧ UF x.2 x.1)) := by
    intro x hx
    subst hx
    rcases tail with h' | h'
    · exact Or.inr (Or.inl ⟨h'.1, fun _ ha => QueueOK.of_key h'.2 (actChain4 (Quiet.refl s3) bact d1 hk1 ha).queueOK⟩)
    rcases tailU with hU | hU
    · exact Or.inr (Or.inl ⟨hU, fun hcl ha =>
        (learnRef_act (Quiet.refl s3) bact bfl d1 hk1 hf1 hperm3 h'.act hcl ha).queueOK⟩)
    · refine Or.inr (Or.inr ⟨⟨h'.inv, h'.invS, fun i c hc hb => ?_, ?_,
        hm3.trans h'.mono,
        h'.marks.trans ((auxSide_marks ax3).trans (d1.marks.trans hmk1)),
        fun hl => h'.ll (hl.congr ((auxSide_ll ax3).trans (d1.ll.trans hll1))
          (by unfold refsL; rw [auxSide_arena ax3, d1.same.arena, hS1.arena])),
        fun r hr => h'.refs r ?_, learnRef_act (Quiet.refl s3) bact bfl d1 hk1 hf1 hperm3 h'.act,
        fun hx => h'.x (((hx.congr hS1.arena hS1.watches (by rw [← hs1])).congr d1.same.arena
          d1.same.watches (anaSide_li d1.ana)).congr b6 b7 (anaSide_li b4)),
        h'.stable.trans (hst3.trans (d1.hq.2.2.1.trans (by rw [← hs1])))⟩, hU⟩)
      · have := h'.bits i c hc hb
        have e3 : s3.abit i c = s2.abit i c := by unfold Solver.abit Solver.abits; rw [b9]
        rw [e3, d1.abit, hbits1] at this; exact this
      · rw [h'.rest, anaRest_of_ana b4, anaRest_of_ana d1.ana]; exact hrest1
      · unfold refsL at hr ⊢; rw [auxSide_arena ax3, d1.same.arena, hS1.arena]; exact hr
  exact heq _ rfl

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

/-- The result of a learning step. -/
def LRes (Φ : (Nat → Bool) → Prop) (s t : Solver) : Prop :=
  (t.overflowed = true ∧ QPres s t) ∨ (t.outOfResources = true ∧ QPres s t) ∨ LOut Φ s t

/-- The result of a learning step with the facts on the first literal (`UF`). -/
def LResU (Φ : (Nat → Bool) → Prop) (s t : Solver) (ref : Ref) : Prop :=
  (t.overflowed = true ∧ QPres s t) ∨ (t.outOfResources = true ∧ QPres s t) ∨ (LOut Φ s t ∧ UF t ref)

theorem learnPrefix_spec {Φ : (Nat → Bool) → Prop} {s : Solver} {P : Nat} (h : LPre Φ s P) (hsh : LShape s)
    (j : UInt32) (hj : j.toNat < s.level.toNat ∧ ∀ k, 1 ≤ k → k < s.clause.size → s.lvl (s.clause.get! k) ≤ j.toNat)
    (T : Solver → Solver)
    (hT : ∀ s4, ClauseOK Φ s4 → s4.clause = s.clause → anaSide s4 = anaSide s →
      (∀ i c, s4.abit i c = s.abit i c) → LRes Φ s4 (T s4) ∧ UF (T s4) INVALID_REF) :
    LResU Φ s (s.learnPrefix j T) INVALID_REF := by
  unfold learnPrefix
  obtain ⟨d1, d2⟩ := determineNewLevel_spec s j
  generalize s.determineNewLevel j = D at d1 d2
  obtain ⟨nl, s2⟩ := D
  dsimp only at d1 d2 ⊢
  have hp2 : LPre Φ s2 P := d1.lpre h
  have hsh2 : LShape s2 := hsh.congr d1.clause d1.same.asg d1.same.level
  obtain ⟨hlt1, htl1⟩ := newLevel_facts hsh h.level hj d2
  have hlt : nl < s2.level := by rw [d1.same.level]; exact hlt1
  have htl : ∀ k, 1 ≤ k → k < s2.clause.size → s2.lvl (s2.clause.get! k) ≤ nl.toNat := by
    have eL2 : s2.lvl = s.lvl := by funext l; unfold lvl; rw [d1.same.asg]
    rw [d1.clause, eL2]; exact htl1
  obtain ⟨b1, b2, b3, b4, _, b6, b7, b8, b9, b10, b11, -, bact, bfl⟩ := backtrackAfterConflict_specA hp2.inv hp2.stale hp2.level hlt hp2.invP hp2.framesLe
  have ax3 := backtrackAfterConflict_auxSide s2 nl
  have hm3 : IrrMono s (s2.backtrackAfterConflict nl) :=
    (IrrMono.of_eq d1.same.asg d1.same.arena d1.same.watches).trans
      (IrrMono.of_keep b6 b7 b10 (fun l h1 h2 => b11 l h1 (by rw [h2]; exact Nat.zero_le _)))
  have hst3 := backtrackAfterConflict_stable s2 nl
  have hcl3' : (s2.backtrackAfterConflict nl).clause = s2.clause := by
    have := b4; simp only [anaSide, Prod.mk.injEq] at this; exact this.1
  have hcf := shape_after_backtrack hsh2 hp2.inv.core b1 b2 b10 b11 hcl3' hlt htl
  generalize s2.backtrackAfterConflict nl = s3 at b1 b2 b3 b4 b6 b7 b8 b9 b10 b11 hm3 ax3 bact bfl hst3 hcl3' hcf ⊢
  obtain ⟨c1, c2, c3, c4⟩ := hcf
  have hana3 : anaSide s3 = anaSide s := by rw [b4, d1.ana]
  have hcl3 : s3.clause = s.clause := by have := hana3; simp only [anaSide, Prod.mk.injEq] at this; exact this.1
  have hbits : ∀ i c, s3.abit i c = s.abit i c := by
    intro i c
    have e3 : s3.abit i c = s2.abit i c := by unfold Solver.abit Solver.abits; rw [b9]
    rw [e3, d1.abit]
  have hCOK : ClauseOK Φ s3 := by
    have hw : s3.watching = s.watching := by
      have := hana3; simp only [anaSide, Prod.mk.injEq] at this; exact this.2.2.2.2.2.2.2.2.2.2.1
    refine ⟨b1, b3, by rw [hw]; exact h.watching, by rw [hcl3]; exact h.implied, ?_, c1, c2, c3, c4⟩
    intro y hy; rw [hcl3] at hy; unfold ValidLit; rw [b8, d1.same.vars]; exact h.valid y hy
  obtain ⟨hT1, hT2⟩ := hT s3 hCOK hcl3 hana3 hbits
  have hQ : ∀ t, QPres s3 t → QPres s t := fun t hq hcl ha => hq (fun y hy => by
    rw [bfl, d1.act]; rw [hcl3] at hy; exact hcl y hy) (bact (ActInv.of_key d1.actKey ha))
  rcases hT1 with h' | h' | h'
  · exact Or.inl ⟨h'.1, hQ _ h'.2⟩
  · exact Or.inr (Or.inl ⟨h'.1, hQ _ h'.2⟩)
  · refine Or.inr (Or.inr ⟨⟨h'.inv, h'.invS, fun i c hc hb => by rw [← hbits]; exact h'.bits i c hc hb, ?_,
      hm3.trans h'.mono,
      h'.marks.trans ((auxSide_marks ax3).trans d1.marks),
      fun hl => h'.ll (hl.congr ((auxSide_ll ax3).trans d1.ll)
        (by unfold refsL; rw [auxSide_arena ax3, d1.same.arena])),
      fun r hr => h'.refs r ?_, fun hcl ha => h'.act (fun y hy => by
        rw [bfl, d1.act]; rw [hcl3] at hy; exact hcl y hy)
        (bact (ActInv.of_key d1.actKey ha)),
      fun hx => h'.x ((d1.xinv hx).congr b6 b7 (anaSide_li b4)),
      h'.stable.trans (hst3.trans d1.hq.2.2.1)⟩, hT2⟩)
    · rw [h'.rest, anaRest_of_ana hana3]
    · unfold refsL at hr ⊢; rw [auxSide_arena ax3, d1.same.arena]; exact hr

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem invSAt_unassigned_second {s : Solver} {P : Nat} {a b : Lit} (hb : ¬ s.IsFalse b) :
    s.InvSAt P [a, b] := by
  refine ⟨fun w0 w1 rest he k0 k1 _ h1 => ?_, fun w0 w1 rest he k h1 _ => ?_, fun w0 w1 z rest he => ?_⟩
  · simp at he; obtain ⟨_, rfl, _⟩ := he
    exact absurd h1.1 hb
  · simp at he; obtain ⟨_, rfl, _⟩ := he
    exact absurd h1.1 hb
  · simp at he

/-- A binary clause `[a, b]` with `a` true at a level at most that of `b`. -/
theorem invSAt_bin_true {s : Solver} (hL : s.LevelOK) (hc : s.Core) {P : Nat} {a b : Lit}
    (ha : s.IsTrue a) (hle : s.lvl a ≤ s.lvl b) : s.InvSAt P [a, b] :=
  invSAt_true_first hL hc rfl ha hle

theorem view_one (c : U32Vec) (h : c.size = 1) : c.view = [c.get! 0] := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp at h1 h2
  subst h2
  rw [U32Vec.get!_eq_view, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [h])]; simp

theorem view_two (c : U32Vec) (h : c.size = 2) : c.view = [c.get! 0, c.get! 1] := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp at h1 h2
  rw [U32Vec.get!_eq_view, U32Vec.get!_eq_view, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [h]), List.getElem?_eq_getElem (by simp [h])]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

theorem learnUnitTail_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (h : ClauseOK Φ s) (hn : s.clause.size = 1) :
    LRes Φ s (learnUnitTail (s.clause.get! 0) s) := by
  right; right
  have hv := view_one _ hn
  have hmem0 : s.clause.get! 0 ∈ s.clause.view := by rw [hv]; simp
  have hfirst := h.firstUn
  obtain ⟨a1, a2, a3, a4⟩ := assign_sinv h.inv (probing := s.probing) (k := 0) (bb := false) (rr := UNIT_REASON)
    (hnd := fun h0 => absurd rfl h0)
    (h.valid _ hmem0) hfirst (by simp) (fun h0 => absurd rfl h0) (fun _ => by rw [← hv]; exact h.implied)
  have hq : Quiet (learnUnitTail (s.clause.get! 0) s) (s.assign s.probing 0 false (s.clause.get! 0) UNIT_REASON) := by
    unfold learnUnitTail learnedUnit assignUnit
    dsimp only
    split
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact Quiet.refl _
  generalize learnUnitTail (s.clause.get! 0) s = t at hq ⊢
  have hS := hq.same
  refine ⟨hS.sinv a1, fun c hc => ?_, fun i c hc hb => ?_, ?_,
    (assign_irrMono h.inv.core (h.valid _ hmem0) hfirst).trans (IrrMono.of_eq hS.asg hS.arena hS.watches),
    by rw [hq.marks, assign_marks], fun hl => hl.mono (by rw [hq.ll, assign_lastLearned])
      (fun r hr => by unfold refsL at hr ⊢; rw [hS.arena, assign_arena]; exact hr),
    fun r hr => by unfold refsL at hr ⊢; rw [hS.arena, assign_arena]; exact hr,
    fun hcl ha => ActInv.of_key hq.actKey (ha.assign h.inv.core (h.valid _ hmem0) hfirst
      (by unfold nvF; rw [hcl _ hmem0]; rfl) _ _ _ _),
    fun hx => hq.xinv (hx.congr (s := s) (assign_arena _ _ _ _ _ _) (assign_watches _ _ _ _ _ _)
      (assign_lkey _ _ _ _ _ _)), hq.hq.2.2.1.trans (assign_stable _ _ _ _ _ _)⟩
  · have hc' := (hS.inDB c).mp hc
    have hc'' : s.InDB c := by
      have e := inDB_congr (t := s.assign s.probing 0 false (s.clause.get! 0) UNIT_REASON) (s := s)
        (by rw [a3.watches]; rfl) (by rw [a3.arena]; rfl) c
      exact e.mp hc'
    unfold InvS; rw [invSAt_congr hS.asg hS.frameTrail, hS.propagate, a4]
    exact a2 _ c h.inv.levelOK.propLe (h.invS c hc'')
  · rw [hq.abit] at hb; exact assign_abit_le _ _ _ _ _ _ i c hc hb
  · rw [anaRest_of_ana hq.ana, anaRest_of_ana (assign_anaSide _ _ _ _ _ _)]

theorem learnBinaryTail_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (h : ClauseOK Φ s) (hn : s.clause.size = 2) :
    LRes Φ s (learnBinaryTail (s.clause.get! 0) (s.clause.get! 1) s) := by
  right; right
  have hv := view_two _ hn
  generalize ha : s.clause.get! 0 = a at hv
  generalize hb : s.clause.get! 1 = b at hv
  have hfirst := h.firstUn; rw [ha] at hfirst
  have hbF : s.IsFalse b := by rw [← hb]; exact h.others 1 (Nat.le_refl _) (by omega)
  have hab : a ≠ b := by
    have := h.nodup; rw [hv] at this; simpa using this
  have hva : s.ValidLit a := h.valid a (by rw [hv]; simp)
  have hvb : s.ValidLit b := h.valid b (by rw [hv]; simp)
  have himp : Implied Φ [a, b] := by rw [← hv]; exact h.implied
  have hnr : s.newRedundantClause 1 = (INVALID_REF, s.newBinaryClauseAux false true a b) := by
    unfold newRedundantClause newClause; rw [ite_eq_left (by simp [hn])]; rw [ha, hb]
  unfold learnBinaryTail
  rw [hnr]
  dsimp only
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := newBinaryClause_spec h.inv hva hvb hab himp
  have nB := newBinaryClauseAux_aux s false true a b
  have nF := actF_newBinaryClauseAux s false true a b
  have nX := fxS_newBinaryClauseAux s false true a b
  have nQ := hq_newBinaryClauseAux s false true a b
  have nK := ukey_newBinaryClauseAux s false true a b
  generalize s.newBinaryClauseAux false true a b = t at n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 nB nF nX nQ nK ⊢
  have eF : ∀ l, t.IsFalse l ↔ s.IsFalse l := by intro l; unfold IsFalse; rw [n4]
  have eT : ∀ l, t.IsTrue l ↔ s.IsTrue l := by intro l; unfold IsTrue; rw [n4]
  have eL : ∀ l, t.lvl l = s.lvl l := by intro l; unfold lvl; rw [n4]
  obtain ⟨rr, hab', hrr, hnewR⟩ := assignBinary_reason n1 ((eF b).mpr hbF) himp
  rw [hab']
  have hlvb : (t.levelIdx (IDX b)).toNat = t.lvl b := by unfold levelIdx lvl; rfl
  have hk : (t.levelIdx (IDX b)).toNat ≤ t.level.toNat := by rw [hlvb]; exact isFalse_lvl_le n1.toA ((eF b).mpr hbF)
  have hvaT : t.ValidLit a := by unfold ValidLit; rw [n9]; exact hva
  have hunT : ¬ t.IsTrue a ∧ ¬ t.IsFalse a := ⟨fun h' => hfirst.1 ((eT a).mp h'), fun h' => hfirst.2 ((eF a).mp h')⟩
  obtain ⟨a1, a2, a3, a4⟩ := assign_sinv n1 (probing := t.probing) (bb := true) (rr := rr)
    (hnd := fun _ hb => absurd hb (by simp))
    hvaT hunT hk hnewR
    (fun h0 => by
      apply Implied.unit himp
      intro y hy hne
      simp at hy
      rcases hy with rfl | rfl
      · exact absurd rfl hne
      · have h0' : s.lvl y = 0 := by
          rw [← eL, ← hlvb, h0]; rfl
        have ht : s.IsTrue (NOT y) := by
          have := (h.inv.core.valCons (NOT y)).1; rw [NOT_NOT] at this; exact this.mpr hbF
        exact h.inv.roots _ ht (by rw [h.inv.core.lvlVar]; exact h0'))
  refine ⟨a1, fun c hc => ?_, fun i c hc hbit => ?_, ?_, n11.trans (assign_irrMono n1.core hvaT hunT),
    by rw [assign_marks]; exact nB.1, fun hl => hl.mono (by rw [assign_lastLearned]; exact nB.2.1)
      (fun r hr => by unfold refsL at hr ⊢; rw [assign_arena, nB.2.2]; exact hr),
    fun r hr => by unfold refsL at hr ⊢; rw [assign_arena, nB.2.2]; exact hr,
    fun hcl ha => (ha.of_db nF n4 n9 nQ.1 nQ.2.1 nQ.2.2 nX nK (fun c hc => by
      rcases (n2 c).mp hc with h' | h' | h'
      · exact Or.inl h'
      · right; subst h'; intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact hcl _ (by rw [hv]; simp)
        · exact hcl _ (by rw [hv]; simp)
      · right; subst h'; intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact hcl _ (by rw [hv]; simp)
        · exact hcl _ (by rw [hv]; simp))).assign n1.core hvaT hunT
      (by unfold nvF; rw [nF, hcl a (by rw [hv]; simp)]; rfl) _ _ _ _,
    fun hx => by
      have hnt : NoTaut [a, b] := by rw [← hv]; exact h.noTaut
      have xt : XInv t := hx.of_new (anaSide_li n5) (LiveSub.of_arena nB.2.2)
        (fun x hx => by unfold refsL at *; rw [nB.2.2]; exact hx)
        (fun c hc => by
          rcases (n2 c).mp hc with h' | rfl | rfl
          · exact Or.inl h'
          · exact Or.inr hnt
          · exact Or.inr (hnt.perm (List.Perm.swap a b []))) (rsn_of_arena nB.2.2)
      exact xt.congr (s := t) (assign_arena _ _ _ _ _ _) (assign_watches _ _ _ _ _ _)
        (assign_lkey _ _ _ _ _ _), (assign_stable _ _ _ _ _ _).trans nQ.2.2⟩
  · have hc' : t.InDB c := (inDB_congr (by rw [a3.watches]; rfl) (by rw [a3.arena]; rfl) c).mp hc
    unfold InvS; rw [a4]
    rcases (n2 c).mp hc' with hold | rfl | rfl
    · apply a2 _ c n1.levelOK.propLe
      have := h.invS c hold; unfold InvS at this
      rw [n7]; exact (invSAt_congr n4 n8 _ c).mpr this
    · -- `a` is assigned at the level of `b`
      obtain ⟨ut, ul, -⟩ := assign_first n1.core n1.rsizes hvaT t.probing (t.levelIdx (IDX b)) true rr
      have hne : IDX b ≠ IDX a := by
        intro e
        rcases (IDX_eq_iff _ _).mp e with e | e
        · exact hab e.symm
        · have hf := hbF; rw [e] at hf
          exact hfirst.1 ((h.inv.core.valCons _).1.mpr hf)
      have hlb : (t.assign t.probing (t.levelIdx (IDX b)) true a rr).lvl b = t.lvl b := by
        unfold lvl; rw [assign_asg]
        show ((t.asg.assign t.probing (t.levelIdx (IDX b)) true a rr).aLevel.get! _).toNat = _
        rw [Asg.assign_aLevel_get!, ite_eq_right (fun h => hne (UInt32.toNat_inj.mp h.1).symm)]
      exact invSAt_bin_true a1.levelOK a1.core ut (by rw [ul, hlb, hlvb]; exact Nat.le_refl _)
    · apply a2 _ _ n1.levelOK.propLe
      exact invSAt_unassigned_second (fun h' => hfirst.2 ((eF a).mp h'))
  · have := assign_abit_le _ _ _ _ _ _ i c hc hbit
    have e : t.abit i c = s.abit i c := by unfold Solver.abit Solver.abits; rw [n4]
    rw [e] at this; exact this
  · rw [anaRest_of_ana (assign_anaSide _ _ _ _ _ _), anaRest_of_ana n5]

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver
open Arena

theorem updateLearned_quiet (s : Solver) (g n : UInt32) : Quiet (s.updateLearned g n) s := by
  unfold updateLearned modifyAverages
  dsimp only
  split <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Learning the analyzed clause. -/
theorem learnUnitTail_uf {Φ : (Nat → Bool) → Prop} {s : Solver} (h : ClauseOK Φ s) (hn : s.clause.size = 1) :
    UF (learnUnitTail (s.clause.get! 0) s) INVALID_REF := by
  have hv := view_one _ hn
  have hmem0 : s.clause.get! 0 ∈ s.clause.view := by rw [hv]; simp
  obtain ⟨u1, u2, _⟩ := assign_first h.inv.core h.inv.rsizes (h.valid _ hmem0) s.probing 0 false UNIT_REASON
  have hq : Quiet (learnUnitTail (s.clause.get! 0) s) (s.assign s.probing 0 false (s.clause.get! 0) UNIT_REASON) := by
    unfold learnUnitTail learnedUnit assignUnit
    dsimp only
    split
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact Quiet.refl _
  have hcl : (learnUnitTail (s.clause.get! 0) s).clause = s.clause := by
    rw [hq.clause]; exact anaSide_clause (assign_anaSide _ _ _ _ _ _)
  generalize learnUnitTail (s.clause.get! 0) s = t at hq hcl ⊢
  unfold UF; rw [hcl]
  refine ⟨by unfold IsTrue at *; rw [hq.same.asg]; exact u1, Or.inl ?_, h.nodup, h.pos, fun h => absurd rfl h⟩
  unfold lvl at *; rw [hq.same.asg]; exact u2

theorem learnBinaryTail_uf {Φ : (Nat → Bool) → Prop} {s : Solver} (h : ClauseOK Φ s) (hn : s.clause.size = 2) :
    UF (learnBinaryTail (s.clause.get! 0) (s.clause.get! 1) s) INVALID_REF := by
  have hv := view_two _ hn
  have hmem0 : s.clause.get! 0 ∈ s.clause.view := by rw [hv]; simp
  have hva := h.valid _ hmem0
  have hnr : s.newRedundantClause 1 = (INVALID_REF, s.newBinaryClauseAux false true (s.clause.get! 0)
      (s.clause.get! 1)) := by
    unfold newRedundantClause newClause; rw [ite_eq_left (by simp [hn])]
  unfold learnBinaryTail
  rw [hnr]
  dsimp only
  have hb1 : s.clause.get! 0 ≠ s.clause.get! 1 := by have := h.nodup; rw [hv] at this; simpa using this
  have hvb : s.ValidLit (s.clause.get! 1) := h.valid _ (by rw [hv]; simp)
  obtain ⟨n1, -, -, n4, n5, -, -, -, n9, -, -⟩ := newBinaryClause_spec h.inv hva hvb hb1
    (by rw [← hv]; exact h.implied)
  generalize s.newBinaryClauseAux false true (s.clause.get! 0) (s.clause.get! 1) = t at n1 n4 n5 n9 ⊢
  have hvaT : t.ValidLit (s.clause.get! 0) := by unfold ValidLit; rw [n9]; exact hva
  unfold assignBinary
  dsimp only
  have key : ∀ rr, UF (t.assign t.probing (t.levelIdx (IDX (s.clause.get! 1))) true (s.clause.get! 0) rr)
      INVALID_REF := by
    intro rr
    obtain ⟨u1, u2, u3⟩ := assign_first n1.core n1.rsizes hvaT t.probing (t.levelIdx (IDX (s.clause.get! 1))) true rr
    have hcl : (t.assign t.probing (t.levelIdx (IDX (s.clause.get! 1))) true (s.clause.get! 0) rr).clause =
        s.clause := by rw [anaSide_clause (assign_anaSide _ _ _ _ _ _)]; exact anaSide_clause n5
    unfold UF; rw [hcl]
    refine ⟨u1, ?_, h.nodup, h.pos, fun h => absurd rfl h⟩
    by_cases hk : t.levelIdx (IDX (s.clause.get! 1)) = 0
    · left; rw [u2, hk]; rfl
    · right; left; exact (u3 hk).1
  split <;> exact key _

end Solver
end LeanKissat
