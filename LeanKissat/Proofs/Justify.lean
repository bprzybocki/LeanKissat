import LeanKissat.Proofs.Struct

/-!
# Semantic implication, root units and reasons

`Φ` is a set of assignments of the internal variables (later: the assignments that
satisfy the input formula). `Implied Φ c`: every assignment in `Φ` satisfies `c`.
-/

namespace LeanKissat
namespace Solver

/-- Truth of an internal literal under an assignment of the internal variables. -/
def litVal (β : Nat → Bool) (l : Lit) : Bool := β (IDX l).toNat ^^ (l &&& 1 != 0)

theorem sign_NOT (l : Lit) : ((NOT l) &&& 1 != 0) = !(l &&& 1 != 0) := by
  simp only [NOT]
  by_cases h : l &&& 1 = 0
  · have : (l ^^^ 1) &&& 1 = 1 := by bv_k
    simp [h, this]
  · have : (l ^^^ 1) &&& 1 = 0 := by bv_k
    simp [h, this]

theorem litVal_NOT (β : Nat → Bool) (l : Lit) : litVal β (NOT l) = !litVal β l := by
  unfold litVal; rw [IDX_NOT, sign_NOT]; cases β (IDX l).toNat <;> cases (l &&& 1 != 0) <;> rfl

def Implied (Φ : (Nat → Bool) → Prop) (c : List Lit) : Prop :=
  ∀ β, Φ β → ∃ x ∈ c, litVal β x = true

/-- Binary resolution on `o`. -/
theorem Implied.resolve2 {Φ : (Nat → Bool) → Prop} {x o r : Lit} (h1 : Implied Φ [x, o])
    (h2 : Implied Φ [NOT o, r]) : Implied Φ [x, r] := by
  intro β hβ
  obtain ⟨y, hy, hv⟩ := h1 β hβ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact ⟨y, by simp, hv⟩
  · obtain ⟨z, hz, hv'⟩ := h2 β hβ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · rw [litVal_NOT, hv] at hv'; simp at hv'
    · exact ⟨z, by simp, hv'⟩

/-- Every database clause is implied. -/
def DBImplied (Φ : (Nat → Bool) → Prop) (s : Solver) : Prop := ∀ c, s.InDB c → Implied Φ c

/-- Every root-level true literal is implied. -/
def RootImplied (Φ : (Nat → Bool) → Prop) (s : Solver) : Prop :=
  ∀ l, s.IsTrue l → s.lvl l = 0 → Implied Φ [l]

theorem Implied.perm {Φ : (Nat → Bool) → Prop} {c d : List Lit} (h : Implied Φ c)
    (hp : ∀ x, x ∈ c → x ∈ d) : Implied Φ d := by
  intro β hβ
  obtain ⟨x, hx, hv⟩ := h β hβ
  exact ⟨x, hp x hx, hv⟩

/-- Unit resolution: if all literals of an implied clause other than `x` are implied
  false, `x` is implied. -/
theorem Implied.unit {Φ : (Nat → Bool) → Prop} {c : List Lit} (h : Implied Φ c) {x : Lit}
    (hother : ∀ y ∈ c, y ≠ x → Implied Φ [NOT y]) : Implied Φ [x] := by
  intro β hβ
  obtain ⟨z, hz, hv⟩ := h β hβ
  by_cases e : z = x
  · subst e; exact ⟨z, by simp, hv⟩
  · obtain ⟨w, hw, hwv⟩ := hother z hz e β hβ
    simp at hw; subst hw
    rw [litVal_NOT, hv] at hwv
    simp at hwv

/-- Reason of an assigned literal (`assigned[idx].reason`, `.binary`). -/
def reasonOf (s : Solver) (l : Lit) : UInt32 := s.reasonIdx (IDX l)
def binOf (s : Solver) (l : Lit) : Bool := s.isBinaryReason (IDX l)

theorem reasonOf_NOT (s : Solver) (l : Lit) : s.reasonOf (NOT l) = s.reasonOf l := by
  simp [reasonOf, IDX_NOT]
theorem binOf_NOT (s : Solver) (l : Lit) : s.binOf (NOT l) = s.binOf l := by
  simp [binOf, IDX_NOT]

/-- `a` is on the trail before `b`. -/
def Before (s : Solver) (a b : Lit) : Prop := [a, b].Sublist s.trailL

/-- `x` is a valid antecedent literal for the true literal `l`: false, assigned at a
  level at most `l`'s and (above the root) before `l` on the trail. -/
def Ante (s : Solver) (l x : Lit) : Prop :=
  s.IsFalse x ∧ s.lvl x ≤ s.lvl l ∧ (0 < s.lvl x → s.Before (NOT x) l)

/-- Another literal of the clause `C` has the level of `l`: C's `kissat_assignment_level`
  assigns the maximum level of the other literals of the reason (the reasons are tight). -/
def Tight (s : Solver) (l : Lit) (C : List Lit) : Prop := ∃ x ∈ C, x ≠ l ∧ s.lvl x = s.lvl l

/-- The reason of the true literal `l` justifies it. A binary reason is the other literal
  of an implied binary clause (`BinImplied`): a watched binary clause, or with
  `jumpreasons` a resolvent of watched binary clauses. A large reason clause watches the
  literal (it is one of the first two literals; `large_on_the_fly_strengthen` relies on this). -/
def ReasonAt (s : Solver) (l : Lit) : Prop :=
  (s.binOf l = false ∧ s.reasonOf l = DECISION_REASON) ∨
  (s.binOf l = true ∧ s.Ante l (s.reasonOf l) ∧ 0 < s.lvl (s.reasonOf l) ∧ s.lvl (s.reasonOf l) = s.lvl l) ∨
  (s.binOf l = false ∧ s.LiveRef (s.reasonOf l) ∧ l ∈ (s.clauseL (s.reasonOf l)).take 2 ∧
    (∀ x ∈ s.clauseL (s.reasonOf l), x ≠ l → s.Ante l x) ∧ Tight s l (s.clauseL (s.reasonOf l)))

theorem ante_congr {s t : Solver} (ha : t.asg = s.asg) {l x : Lit} : t.Ante l x ↔ s.Ante l x := by
  simp [Ante, Before, IsFalse, lvl, trailL, ha]

/-- The binary case of `ReasonAt` along equal assignments. -/
theorem binAnte_congr {s t : Solver} (ha : t.asg = s.asg) {l x : Lit}
    (h : s.Ante l x ∧ 0 < s.lvl x ∧ s.lvl x = s.lvl l) :
    t.Ante l x ∧ 0 < t.lvl x ∧ t.lvl x = t.lvl l :=
  ⟨(ante_congr ha).mpr h.1, by simpa [lvl, ha] using h.2.1, by simpa [lvl, ha] using h.2.2⟩

theorem tight_of_lvl {s t : Solver} (hlv : ∀ x, t.lvl x = s.lvl x) {l : Lit} {C D : List Lit}
    (hC : ∀ x ∈ C, x ∈ D) (h : Tight s l C) : Tight t l D := by
  obtain ⟨x, hx, hne, he⟩ := h
  exact ⟨x, hC x hx, hne, by rw [hlv, hlv]; exact he⟩

theorem tight_congr {s t : Solver} (ha : t.asg = s.asg) {l : Lit} {C D : List Lit} (hC : ∀ x ∈ C, x ∈ D)
    (h : Tight s l C) : Tight t l D :=
  tight_of_lvl (fun x => by simp [lvl, ha]) hC h

/-- Transfer of `ReasonAt` along equal assignments and equivalent databases. -/
theorem reasonAt_congr {s t : Solver} (ha : t.asg = s.asg)
    (hl : ∀ r, s.LiveRef r → t.LiveRef r)
    (hc : ∀ r, s.LiveRef r → ∀ x, x ∈ t.clauseL r ↔ x ∈ s.clauseL r)
    (_hb : ∀ a b, s.BinWatched a b → t.BinWatched a b) {l : Lit} (h : s.ReasonAt l)
    (hw : ∀ r, s.LiveRef r → l ∈ (s.clauseL r).take 2 → l ∈ (t.clauseL r).take 2) :
    t.ReasonAt l := by
  have eR : t.reasonOf = s.reasonOf := by funext l; simp [reasonOf, reasonIdx, ha]
  have eB : t.binOf = s.binOf := by funext l; simp [binOf, isBinaryReason, abit, abits, ha]
  unfold ReasonAt
  rw [eR, eB]
  have eL : t.lvl = s.lvl := by funext l; simp [lvl, ha]
  rcases h with e | ⟨b1, b3, b5, b6⟩ | ⟨b1, b2, b3, b4, b6⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl ⟨b1, (ante_congr ha).mpr b3, by rw [eL]; exact b5, by rw [eL]; exact b6⟩)
  · exact Or.inr (Or.inr ⟨b1, hl _ b2, hw _ b2 b3,
      fun x hx hne => (ante_congr ha).mpr (b4 x ((hc _ b2 x).mp hx) hne),
      tight_congr ha (fun x hx => (hc _ b2 x).mpr hx) b6⟩)

/-- `ReasonAt` where a large reason clause need not contain the literal: after on-the-fly
  strengthening removed it, the literal stays assigned until the analysis backtracks. Every
  literal of such a clause is false before the literal, so resolving on it is still sound. -/
def ReasonAtA (s : Solver) (l : Lit) : Prop :=
  (s.binOf l = false ∧ s.reasonOf l = DECISION_REASON) ∨
  (s.binOf l = true ∧ s.Ante l (s.reasonOf l) ∧ 0 < s.lvl (s.reasonOf l) ∧ s.lvl (s.reasonOf l) = s.lvl l) ∨
  (s.binOf l = false ∧ s.reasonOf l ∈ s.refsL ∧
    (∃ d, s.InDB d ∧ ∀ x ∈ d, x = l ∨ x ∈ s.clauseL (s.reasonOf l) ∨ (s.IsFalse x ∧ s.lvl x = 0)) ∧
    (∀ x ∈ s.clauseL (s.reasonOf l), x ≠ l → s.Ante l x) ∧ Tight s l (s.clauseL (s.reasonOf l)))

theorem ReasonAt.toA {s : Solver} {l : Lit} (h : s.ReasonAt l) : s.ReasonAtA l := by
  rcases h with e | e | ⟨b1, b2, _, b4, b6⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr ⟨b1, b2.1, ⟨_, Or.inl ⟨_, b2, rfl⟩, fun x hx => Or.inr (Or.inl hx)⟩, b4, b6⟩)

theorem clauseL_take2 (s : Solver) (r : Ref) (h : 2 ≤ (s.arena.size r).toNat) :
    (s.clauseL r).take 2 = [s.arena.lit r 0, s.arena.lit r 1] := by
  unfold clauseL
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]; rfl

theorem mem_take2 {s : Solver} {r : Ref} (h : 2 ≤ (s.arena.size r).toNat) {l : Lit} :
    l ∈ (s.clauseL r).take 2 ↔ l = s.arena.lit r 0 ∨ l = s.arena.lit r 1 := by
  rw [clauseL_take2 s r h]; simp

/-- Every true literal above the root level is justified by its reason. -/
def ReasonOK (s : Solver) : Prop := ∀ l, s.IsTrue l → 0 < s.lvl l → s.ReasonAt l

/-- The binary reason clauses of the true literals above the root level are implied. -/
def BinImplied (Φ : (Nat → Bool) → Prop) (s : Solver) : Prop :=
  ∀ l, s.IsTrue l → 0 < s.lvl l → s.binOf l = true → Implied Φ [l, s.reasonOf l]

theorem BinImplied.of_eq {Φ : (Nat → Bool) → Prop} {s t : Solver} (eT : t.IsTrue = s.IsTrue)
    (eL : t.lvl = s.lvl) (eB : t.binOf = s.binOf) (eR : t.reasonOf = s.reasonOf)
    (h : BinImplied Φ s) : BinImplied Φ t := by
  unfold BinImplied; rw [eR, eB, eT, eL]; exact h

theorem BinImplied.congr {Φ : (Nat → Bool) → Prop} {s t : Solver} (ha : t.asg = s.asg)
    (h : BinImplied Φ s) : BinImplied Φ t := by
  have eR : t.reasonOf = s.reasonOf := by funext l; simp [reasonOf, reasonIdx, ha]
  have eB : t.binOf = s.binOf := by funext l; simp [binOf, isBinaryReason, abit, abits, ha]
  have eT : t.IsTrue = s.IsTrue := by funext l; simp [IsTrue, ha]
  have eL : t.lvl = s.lvl := by funext l; simp [lvl, ha]
  unfold BinImplied; rw [eR, eB, eT, eL]; exact h

/-- `unflushed` counts the root-level literals on the trail (C asserts
  `SIZE_ARRAY (solver->trail) == solver->unflushed` in `kissat_flush_trail`, and
  `kissat_trail_flushed` after `kissat_resume_sparse_mode`). -/
def _root_.LeanKissat.Asg.UFCount (a : Asg) : Prop :=
  a.trail.view.countP (fun l => a.aLevel.get! (IDX l).toNat == 0) = a.unflushed.toNat

/-- The per-variable reason arrays cover all variables, and literals of variables
  beyond `vars` are unassigned. -/
def ReasonSizes (s : Solver) : Prop :=
  s.vars.toNat ≤ s.asg.aReason.size ∧ s.vars.toNat ≤ s.asg.aBits.size ∧
  (∀ j, 2 * s.vars.toNat ≤ j → s.asg.values.get! j = 0) ∧
  -- the trail assigns each variable at most once
  (s.trailL.map IDX).Nodup ∧
  s.asg.UFCount

theorem _root_.LeanKissat.Asg.UFCount_eq {a b : Asg} (ht : a.trail = b.trail) (hl : a.aLevel = b.aLevel)
    (hu : a.unflushed = b.unflushed) : a.UFCount = b.UFCount := by
  unfold Asg.UFCount; rw [ht, hl, hu]

theorem ufCount_iff (s : Solver) :
    s.asg.UFCount ↔ s.trailL.countP (fun l => s.lvl l == 0) = s.asg.unflushed.toNat := by
  unfold Asg.UFCount trailL
  have : (fun l => s.asg.aLevel.get! (IDX l).toNat == 0) = (fun l => s.lvl l == 0) := by
    funext l; unfold lvl
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt32.toNat_inj]; rfl
  rw [this]

theorem ReasonSizes.nodup {s : Solver} (h : s.ReasonSizes) : (s.trailL.map IDX).Nodup := h.2.2.2.1
theorem ReasonSizes.ufc {s : Solver} (h : s.ReasonSizes) : s.asg.UFCount := h.2.2.2.2

/-- Without unflushed units every trail literal is above the root level (C asserts
  `a->level > 0` in `kissat_mark_reason_clauses`). -/
theorem flushed_lvl_pos {s : Solver} (h : s.ReasonSizes) (hu : s.asg.unflushed = 0) :
    ∀ l ∈ s.trailL, 0 < s.lvl l := by
  intro l hl
  have hc := (ufCount_iff s).mp h.ufc
  rw [hu] at hc
  have := List.countP_eq_zero.mp hc l hl
  simp only [beq_iff_eq] at this
  omega

/-- True literals are valid. -/
theorem ReasonSizes.valid {s : Solver} (h : s.ReasonSizes) {l : Lit} (hl : s.IsTrue l) :
    s.ValidLit l := by
  unfold ValidLit; rw [IDX_toNat]
  apply Classical.byContradiction; intro hc
  have := h.2.2.1 l.toNat (by omega)
  unfold IsTrue at hl; rw [this] at hl; simp [VAL_TRUE] at hl

end Solver
end LeanKissat

namespace LeanKissat
namespace Solver

section
variable {s : Solver} {probing : Bool} {level : UInt32} {binary : Bool} {lit : Lit}
  {reason : UInt32}

theorem countP_eq_le_one (n : Nat) : ∀ (L : List Nat), L.Nodup → L.countP (fun x => x == n) ≤ 1 := by
  intro L
  induction L with
  | nil => simp
  | cons x xs ih =>
    intro h
    rw [List.nodup_cons] at h
    by_cases e : x = n
    · subst e
      have : xs.countP (fun y => y == x) = 0 := by
        rw [List.countP_eq_zero]; intro y hy; simp; intro e; subst e; exact h.1 hy
      simp [this]
    · have := ih h.2; simp [e]; omega

theorem nodup_length_le : ∀ (n : Nat) (L : List Nat), L.Nodup → (∀ x ∈ L, x < n) → L.length ≤ n := by
  intro n
  induction n with
  | zero => intro L _ hl; cases L with
    | nil => simp
    | cons x _ => have := hl x (by simp); omega
  | succ n ih =>
    intro L hnd hl
    have h1 := ih (L.filter (fun x => x != n)) (hnd.filter _) (by
      intro x hx
      simp at hx
      have := hl x hx.1; omega)
    have h2 := List.length_eq_countP_add_countP (fun x => x != n) (l := L)
    have h3 := countP_eq_le_one n L hnd
    have h4 : L.countP (fun x => ¬ (x != n)) = L.countP (fun x => x == n) := by
      apply List.countP_congr; intro x _; simp
    rw [List.countP_eq_length_filter] at h2
    omega

theorem countP_range_update (p q : Nat → Bool) (v : Nat) (hq : q v = true) (hp : p v = false)
    (he : ∀ w, w ≠ v → q w = p w) :
    ∀ n, v < n → (List.range n).countP q = (List.range n).countP p + 1 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    rw [List.range_succ, List.countP_append, List.countP_append]
    by_cases e : v = n
    · subst e
      have h0 : (List.range v).countP q = (List.range v).countP p := by
        apply List.countP_congr
        intro w hw; rw [he w (by simp at hw; omega)]
      simp [h0, hq, hp]
    · have := ih (by omega)
      rw [this]; simp [List.countP_cons, he n (Ne.symm e)]; omega

theorem two_mul_idx (x : Lit) : 2 * (IDX x).toNat = x.toNat ∨ 2 * (IDX x).toNat = (NOT x).toNat := by
  have h1 : (IDX x).toNat = x.toNat / 2 := IDX_toNat x
  have h2 : (IDX (NOT x)).toNat = (NOT x).toNat / 2 := IDX_toNat (NOT x)
  rw [IDX_NOT] at h2
  have hne : (NOT x).toNat ≠ x.toNat := fun e => NOT_ne x (UInt32.toNat_inj.mp e)
  omega

theorem assign_reasonSizes (h : s.ReasonSizes) (hc : s.Core) (hl : s.ValidLit lit)
    (hun : ¬ s.IsTrue lit ∧ ¬ s.IsFalse lit) :
    (s.withAssign probing level binary lit reason).ReasonSizes := by
  have hs := hc.sizes
  have hv : (s.withAssign probing level binary lit reason).vars = s.vars := rfl
  have h1 := validLit_lt hl
  have h2 := validLit_lt (validLit_not hl)
  have hval : ∀ j, (s.withAssign probing level binary lit reason).asg.values.get! j =
      if j = (NOT lit).toNat then VAL_FALSE else if j = lit.toNat then VAL_TRUE
      else s.asg.values.get! j := assign_value hs hl
  have hx0 : s.asg.values.get! lit.toNat = 0 := by
    rcases hc.domain lit.toNat with e | e | e
    · exact e
    · exact absurd e hun.1
    · exact absurd e hun.2
  have hnx0 : s.asg.values.get! (NOT lit).toNat = 0 := by
    have hnt : ¬ s.IsTrue (NOT lit) := by
      intro h; have := (hc.valCons (NOT lit)).1.mp h; rw [NOT_NOT] at this; exact hun.2 this
    have hnf : ¬ s.IsFalse (NOT lit) := by
      intro h; have := (hc.valCons lit).1.mpr h; exact hun.1 this
    rcases hc.domain (NOT lit).toNat with e | e | e
    · exact e
    · exact absurd e hnt
    · exact absurd e hnf
  have hvalT : ∀ l ∈ s.trailL, s.ValidLit l := fun l hl' => h.valid (hc.trailTrue l hl')
  have hneT : ∀ l ∈ s.trailL, IDX l ≠ IDX lit := by
    intro l hl' e
    rcases (IDX_eq_iff l lit).mp e with rfl | rfl
    · exact hun.1 (hc.trailTrue _ hl')
    · have := hc.trailTrue _ hl'
      exact hun.2 (by have := (hc.valCons (NOT lit)).1.mp this; rwa [NOT_NOT] at this)
  obtain ⟨r1, r2, r3, r5, r6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [withAssign, Asg.assign, U32Vec.size_set!]; exact r1
  · simp only [withAssign, Asg.assign, ByteArray.size_set!']; exact r2
  · intro j hj
    rw [hv] at hj
    rw [hval, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact r3 j hj
  · rw [assign_trailL, List.map_append, List.nodup_append]
    refine ⟨r5, by simp, ?_⟩
    intro a ha b hb
    simp at hb; subst hb
    obtain ⟨l, hl', rfl⟩ := List.mem_map.mp ha
    intro e
    rcases (IDX_eq_iff l lit).mp e with rfl | rfl
    · exact hun.1 (hc.trailTrue _ hl')
    · have := hc.trailTrue _ hl'
      exact hun.2 (by have := (hc.valCons (NOT lit)).1.mp this; rwa [NOT_NOT] at this)
  · -- the unflushed counter
    have hvar : (IDX lit).toNat < s.vars.toNat := hl
    have hlen : s.trailL.length + 1 ≤ s.vars.toNat := by
      have hnd : ((lit :: s.trailL).map IDX).Nodup := by
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, r5⟩
        obtain ⟨l, hl', e⟩ := List.mem_map.mp hm
        exact hneT l hl' e
      have := nodup_length_le s.vars.toNat (((lit :: s.trailL).map IDX).map UInt32.toNat)
        (List.Pairwise.map (R := fun a b : UInt32 => a ≠ b) (S := fun a b : Nat => a ≠ b) UInt32.toNat
          (fun a b hab e => hab (UInt32.toNat_inj.mp e)) hnd)
        (by
          intro x hx
          simp only [List.map_map, List.mem_map, Function.comp, List.mem_cons] at hx
          obtain ⟨l, hl', rfl⟩ := hx
          rcases hl' with rfl | hl'
          · exact hvar
          · exact hvalT l hl')
      simpa using this
    have hcnt : s.trailL.countP (fun l => s.lvl l == 0) ≤ s.trailL.length := List.countP_le_length
    have hu := (ufCount_iff s).mp r6
    have hvb : s.vars.toNat < 2 ^ 32 := s.vars.toNat_lt
    rw [ufCount_iff, assign_trailL, List.countP_append]
    have e1 : s.trailL.countP (fun l => (s.withAssign probing level binary lit reason).lvl l == 0) =
        s.trailL.countP (fun l => s.lvl l == 0) := by
      apply List.countP_congr; intro l hl'
      rw [assign_lvl hs hl, ite_eq_right (hneT l hl')]
    rw [e1, hu]
    show _ = (s.asg.unflushed + (level == 0).toUInt32).toNat
    rw [List.countP_singleton, assign_lvl hs hl, ite_eq_left rfl, UInt32.toNat_add]
    by_cases hz : level = 0
    · subst hz
      have : ((0 : UInt32) == 0).toUInt32 = 1 := rfl
      rw [this]
      have : (1 : UInt32).toNat = 1 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]; simp
    · have h0 : (level == 0) = false := by simpa using hz
      have h1 : (level.toNat == 0) = false := by
        simp only [beq_eq_false_iff_ne]; intro e; exact hz (UInt32.toNat_inj.mp e)
      rw [h0, h1]
      have : (false.toUInt32).toNat = 0 := rfl
      rw [this, Nat.add_zero, Nat.mod_eq_of_lt (UInt32.toNat_lt _)]; simp

theorem assign_reasonOf_ne (l : Lit) (hne : IDX l ≠ IDX lit) :
    (s.withAssign probing level binary lit reason).reasonOf l = s.reasonOf l := by
  simp only [reasonOf, reasonIdx, withAssign, Asg.assign, U32Vec.get!_set!]
  rw [ite_eq_right]; intro ⟨e, _⟩; exact hne (UInt32.toNat_inj.mp e).symm

theorem assign_binOf_ne (l : Lit) (hne : IDX l ≠ IDX lit) :
    (s.withAssign probing level binary lit reason).binOf l = s.binOf l := by
  simp only [binOf, isBinaryReason, abit, abits, withAssign, Asg.assign]
  rw [ByteArray.get!_set!_ne]; intro e; exact hne (UInt32.toNat_inj.mp e).symm

theorem assign_reasonOf_self (h : s.ReasonSizes) (hl : s.ValidLit lit) (hk : level ≠ 0) :
    (s.withAssign probing level binary lit reason).reasonOf lit = reason := by
  simp only [reasonOf, reasonIdx, withAssign, Asg.assign]
  have : (IDX lit).toNat < s.asg.aReason.size := by unfold ValidLit at hl; have := h.1; omega
  rw [U32Vec.get!_set!_self _ _ _ this]
  have : (level == 0) = false := by simpa using hk
  simp only [this]
  bv_k

theorem assign_binOf_self (h : s.ReasonSizes) (hl : s.ValidLit lit) (hk : level ≠ 0) :
    (s.withAssign probing level binary lit reason).binOf lit = binary := by
  simp only [binOf, isBinaryReason, abit, abits, withAssign, Asg.assign]
  have : (IDX lit).toNat < s.asg.aBits.size := by unfold ValidLit at hl; have := h.2.1; omega
  rw [ByteArray.get!_set!_self _ _ _ this]
  have : (level == 0) = false := by simpa using hk
  simp only [this, ABits.binary]
  generalize (reason == UNIT_REASON) = c
  cases binary <;> cases c <;> decide

/-- A root-level assignment records the unit reason. -/
theorem assign_reasonOf_root (h : s.ReasonSizes) (hl : s.ValidLit lit) :
    (s.withAssign probing 0 binary lit reason).reasonOf lit = UNIT_REASON := by
  simp only [reasonOf, reasonIdx, withAssign, Asg.assign]
  have : (IDX lit).toNat < s.asg.aReason.size := by unfold ValidLit at hl; have := h.1; omega
  rw [U32Vec.get!_set!_self _ _ _ this]
  by_cases e : reason = UNIT_REASON
  · subst e; bv_k
  · have : (reason == UNIT_REASON) = false := by simpa using e
    simp only [this]
    bv_k

/-- An assignment that is not a decision keeps `DecOK`. -/
theorem decOK_withAssign (hc : s.Core) (hdo : s.DecOK) (hrs : s.ReasonSizes) (hl : s.ValidLit lit)
    (hun : ¬ s.IsTrue lit ∧ ¬ s.IsFalse lit) (hnd : level ≠ 0 → binary = false → reason ≠ DECISION_REASON) :
    (s.withAssign probing level binary lit reason).DecOK := by
  have hs := hc.sizes
  have htr := assign_trailL (s := s) (probing := probing) (level := level) (binary := binary) (lit := lit)
    (reason := reason)
  have eFr : (s.withAssign probing level binary lit reason).framesL = s.framesL := rfl
  have hne_var : ∀ l, s.IsTrue l → IDX l ≠ IDX lit := by
    intro l ht e
    rcases (IDX_eq_iff l lit).mp e with e' | e'
    · subst e'; exact hun.1 ht
    · subst e'
      exact hun.2 ((hc.valCons (NOT lit)).1.mp ht |> fun h => by rw [NOT_NOT] at h; exact h)
  obtain ⟨D1, D2⟩ := hdo
  refine ⟨fun l ht hp hb hr => ?_, fun L h0 hL => ?_⟩
  · by_cases hidx : IDX l = IDX lit
    · exfalso
      have hll : l = lit := by
        rcases (assign_isTrue hs hl l).mp ht with e | ⟨hne, ht'⟩
        · exact e
        · exact absurd hidx (hne_var l ht')
      subst hll
      have hk : level ≠ 0 := by
        intro e; subst e; rw [assign_lvl hs hl, ite_eq_left rfl] at hp; simp at hp
      have hr' : (s.withAssign probing level binary l reason).reasonOf l = DECISION_REASON := hr
      have hb' : (s.withAssign probing level binary l reason).binOf l = false := hb
      rw [assign_binOf_self hrs hl hk] at hb'
      rw [assign_reasonOf_self hrs hl hk] at hr'
      exact hnd hk hb' hr'
    · have ht' : s.IsTrue l := by
        rcases (assign_isTrue hs hl l).mp ht with e | ⟨_, ht'⟩
        · subst e; exact absurd rfl hidx
        · exact ht'
      have hb' : s.binOf l = false := by rw [← assign_binOf_ne l hidx]; exact hb
      have hr' : s.reasonOf l = DECISION_REASON := by rw [← assign_reasonOf_ne l hidx]; exact hr
      have eL : (s.withAssign probing level binary lit reason).lvl l = s.lvl l := by
        rw [assign_lvl hs hl, ite_eq_right hidx]
      rw [eL] at hp ⊢
      obtain ⟨f, hf1, hf2⟩ := D1 l ht' hp hb' hr'
      refine ⟨f, by rw [eFr]; exact hf1, ?_⟩
      rw [htr, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf2).1]; exact hf2
  · obtain ⟨f, hf1, hf2, hf3⟩ := D2 L h0 hL
    have hd : s.IsTrue (s.frameDecision.get! L) := hc.trailTrue _ (List.mem_of_getElem? hf2)
    refine ⟨f, by rw [eFr]; exact hf1, ?_, ?_⟩
    · rw [htr, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf2).1]; exact hf2
    · show (s.withAssign probing level binary lit reason).lvl (s.frameDecision.get! L) = L
      rw [assign_lvl hs hl, ite_eq_right (hne_var _ hd)]; exact hf3


theorem assign_trailIdx (i : UInt32) :
    (s.withAssign probing level binary lit reason).trailIdx i =
      if IDX lit = i ∧ i.toNat < s.asg.aTrail.size then UInt32.ofNat s.asg.trail.size else s.trailIdx i := by
  unfold trailIdx withAssign
  simp only [Asg.assign]
  rw [U32Vec.get!_set!]
  by_cases e : IDX lit = i
  · subst e; simp
  · have : (IDX lit).toNat ≠ i.toNat := fun h => e (UInt32.toNat_inj.mp h)
    simp [e, this]

/-- An assignment of an unassigned literal records its trail position (`a->trail`). -/
theorem tpos_withAssign (hc : s.Core) (ht : s.TPos) (hl : s.ValidLit lit)
    (hun : ¬ s.IsTrue lit ∧ ¬ s.IsFalse lit) (hn : s.asg.trail.size < 2 ^ 32) :
    (s.withAssign probing level binary lit reason).TPos := by
  have hs := hc.sizes
  have htr := assign_trailL (s := s) (probing := probing) (level := level) (binary := binary) (lit := lit)
    (reason := reason)
  have hne_var : ∀ l, s.IsTrue l → IDX l ≠ IDX lit := by
    intro l ht e
    rcases (IDX_eq_iff l lit).mp e with e' | e'
    · subst e'; exact hun.1 ht
    · subst e'
      exact hun.2 ((hc.valCons (NOT lit)).1.mp ht |> fun h => by rw [NOT_NOT] at h; exact h)
  have hsz : (IDX lit).toNat < s.asg.aTrail.size := by
    have := ht.size; have := hs.2; unfold ValidLit at hl; omega
  refine ⟨by
      show (s.asg.aLevel.set! _ _).size ≤ (s.asg.aTrail.set! _ _).size
      rw [U32Vec.size_set!, U32Vec.size_set!]; exact ht.size,
    fun p l hp hlv => ?_⟩
  rw [htr] at hp
  by_cases hpl : p < s.trailL.length
  · rw [List.getElem?_append_left hpl] at hp
    have hT : s.IsTrue l := hc.trailTrue l (List.mem_of_getElem? hp)
    have hne := hne_var l hT
    rw [assign_lvl hs hl, ite_eq_right hne] at hlv
    rw [assign_trailIdx, ite_eq_right (fun h => hne h.1.symm)]
    exact ht.pos p l hp hlv
  · rw [List.getElem?_append_right (by omega)] at hp
    have hp0 : p - s.trailL.length = 0 := by
      cases e : p - s.trailL.length with
      | zero => rfl
      | succ k => rw [e] at hp; simp at hp
    rw [hp0] at hp
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
    subst hp
    rw [assign_trailIdx, ite_eq_left ⟨rfl, hsz⟩, UInt32.toNat_ofNat_of_lt' hn]
    have : s.trailL.length = s.asg.trail.size := by unfold trailL; simp
    omega

end

/-- The trail has fewer than `2^32` literals (one per variable). -/
theorem trail_size_lt {s : Solver} (hc : s.Core) (hrs : s.ReasonSizes) : s.asg.trail.size < 2 ^ 32 := by
  have hnd := hrs.nodup
  have := nodup_length_le s.vars.toNat ((s.trailL.map IDX).map UInt32.toNat)
    (List.Pairwise.map UInt32.toNat (fun a b hab e => hab (UInt32.toNat_inj.mp e)) hnd)
    (by
      intro x hx
      simp only [List.map_map, List.mem_map, Function.comp] at hx
      obtain ⟨l, hl, rfl⟩ := hx
      exact hrs.valid (hc.trailTrue l hl))
  have h2 := s.vars.toNat_lt
  have : s.trailL.length = s.asg.trail.size := by unfold trailL; simp
  simp at *; omega

end Solver
end LeanKissat
