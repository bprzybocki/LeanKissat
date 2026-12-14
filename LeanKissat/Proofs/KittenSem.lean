import LeanKissat.Proofs.KittenDecide

/-!
# Kitten proofs: the semantics of the clauses

An assignment `M : Nat → Bool` of the internal variables satisfies a literal, a clause of the
arena, the original (not learned) clauses or all clauses. The arena of a later state keeps the
clauses of an earlier one (`Keeps`): the same references, sizes, learned bits and antecedents,
and the same literals up to their order (propagation moves watched literals). Every clause of
the arena follows from the original clauses (`SoundA`), and with antecedent tracking every
learned clause follows from its antecedents (`AntSoundA`).

`KSem` is the semantic invariant of the kitten state between API calls (`KSemU` while
`outOfResources` is not set). The search invariants (`WIx`, `DecAssm`, `AssumeOK`,
`UnitsTrue`) hold while solving.
-/

namespace LeanKissat
namespace Kitten

/-! ### Literals and clauses -/

/-- The internal literal `x` (of variable `x / 2`, negative if `x` is odd) is true under the
  assignment `M` of the variables. -/
def LitT (M : Nat → Bool) (x : Nat) : Prop := M (x / 2) = (x % 2 == 0)

instance (M : Nat → Bool) (x : Nat) : Decidable (LitT M x) := inferInstanceAs (Decidable (_ = _))

theorem litT_xor (M : Nat → Bool) (x : Nat) : LitT M (x ^^^ 1) ↔ ¬ LitT M x := by
  unfold LitT
  rw [xor_one_div, xor_one_mod]
  rcases Nat.mod_two_eq_zero_or_one x with e | e <;> rw [e] <;> cases M (x / 2) <;> decide

theorem litT_congr {M M' : Nat → Bool} {x : Nat} (h : M' (x / 2) = M (x / 2)) :
    LitT M' x ↔ LitT M x := by
  unfold LitT; rw [h]

/-- `M` satisfies clause `c` of the arena `A`. -/
def SatC (M : Nat → Bool) (A : Array UInt32) (c : Nat) : Prop :=
  ∃ i, i < csize A c ∧ LitT M (clit A c i)

theorem satC_iff (M : Nat → Bool) (A : Array UInt32) (c : Nat) :
    SatC M A c ↔ ∃ x, InCl A c x ∧ LitT M x :=
  ⟨fun ⟨i, hi, h⟩ => ⟨_, ⟨i, hi, rfl⟩, h⟩, fun ⟨_, ⟨i, hi, e⟩, h⟩ => ⟨i, hi, e ▸ h⟩⟩

/-- An empty clause is not satisfied. -/
theorem not_satC_empty {M : Nat → Bool} {A : Array UInt32} {c : Nat} (h : csize A c = 0) :
    ¬ SatC M A c := fun ⟨i, hi, _⟩ => by omega

/-- The learned bit of clause `c` (`is_learned_klause`). -/
def LBit (A : Array UInt32) (c : Nat) : Bool := A[c + 2]! &&& LEARNED_FLAG != 0

theorem isLearned_eq (k : Kitten) (c : Nat) : k.isLearned c = LBit k.klauses c := rfl

/-- `M` satisfies the original (not learned) clauses of the arena. -/
def SatOrig (M : Nat → Bool) (ant : Bool) (A : Array UInt32) : Prop :=
  ∀ c, IsCl ant A c → LBit A c = false → SatC M A c

/-- `M` satisfies all clauses of the arena. -/
def SatAll (M : Nat → Bool) (ant : Bool) (A : Array UInt32) : Prop :=
  ∀ c, IsCl ant A c → SatC M A c

/-- The reference of antecedent `j` of the learned clause `c` (with antecedent tracking). -/
def antRef (A : Array UInt32) (c j : Nat) : Nat := A[c + 3 + csize A c + j]!.toNat

/-- `M` satisfies the antecedents of the learned clause `c`. -/
def SatAnts (M : Nat → Bool) (A : Array UInt32) (c : Nat) : Prop :=
  ∀ j, j < A[c]!.toNat → SatC M A (antRef A c j)

/-! ### Sound arenas -/

/-- Every clause of the arena follows from the original clauses. -/
def SoundA (ant : Bool) (A : Array UInt32) : Prop :=
  ∀ M, SatOrig M ant A → SatAll M ant A

/-- With antecedent tracking, every learned clause follows from its antecedents. -/
def AntSoundA (ant : Bool) (A : Array UInt32) : Prop :=
  ant = true → ∀ c, IsCl ant A c → LBit A c = true → ∀ M, SatAnts M A c → SatC M A c

/-- With antecedent tracking, the antecedents of learned clauses are not empty. -/
def AntNEA (ant : Bool) (A : Array UInt32) : Prop :=
  ant = true → ∀ c, IsCl ant A c → LBit A c = true → ∀ j, j < A[c]!.toNat →
    csize A (antRef A c j) ≠ 0

/-! ### Arenas that keep the clauses of an earlier arena -/

/-- The arena `A'` keeps the clauses of `A`: the same references, antecedent counts, sizes,
  learned bits and (for learned clauses with antecedent tracking) antecedents, and the same
  literals up to their order. -/
structure Keeps (ant : Bool) (A A' : Array UInt32) : Prop where
  cl : ∀ c, IsCl ant A c → IsCl ant A' c
  aux : ∀ c, IsCl ant A c → A'[c]! = A[c]!
  size : ∀ c, IsCl ant A c → csize A' c = csize A c
  lbit : ∀ c, IsCl ant A c → LBit A' c = LBit A c
  lits : ∀ c, IsCl ant A c → ∀ x, InCl A' c x ↔ InCl A c x
  ants : ∀ c, IsCl ant A c → ant = true → LBit A c = true → ∀ j, j < A[c]!.toNat →
    antRef A' c j = antRef A c j

/-- The clauses of `A'` that are not clauses of `A` are learned. -/
def NewL (ant : Bool) (A A' : Array UInt32) : Prop :=
  ∀ c, IsCl ant A' c → ¬ IsCl ant A c → LBit A' c = true

section Keeps
variable {ant : Bool} {A B C : Array UInt32}

theorem Keeps.refl (ant : Bool) (A : Array UInt32) : Keeps ant A A :=
  ⟨fun _ h => h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => Iff.rfl,
    fun _ _ _ _ _ _ => rfl⟩

theorem Keeps.trans (h1 : Keeps ant A B) (h2 : Keeps ant B C) : Keeps ant A C := by
  refine ⟨fun c hc => h2.cl c (h1.cl c hc), fun c hc => (h2.aux c (h1.cl c hc)).trans (h1.aux c hc),
    fun c hc => (h2.size c (h1.cl c hc)).trans (h1.size c hc),
    fun c hc => (h2.lbit c (h1.cl c hc)).trans (h1.lbit c hc),
    fun c hc x => (h2.lits c (h1.cl c hc) x).trans (h1.lits c hc x),
    fun c hc ha hl j hj => ?_⟩
  have hl' : LBit B c = true := by rw [h1.lbit c hc]; exact hl
  have hj' : j < B[c]!.toNat := by rw [h1.aux c hc]; exact hj
  rw [h2.ants c (h1.cl c hc) ha hl' j hj', h1.ants c hc ha hl j hj]

theorem NewL.refl (ant : Bool) (A : Array UInt32) : NewL ant A A := fun _ h h' => absurd h h'

theorem NewL.trans (_k1 : Keeps ant A B) (k2 : Keeps ant B C) (h1 : NewL ant A B)
    (h2 : NewL ant B C) : NewL ant A C := by
  intro c hc hn
  by_cases hb : IsCl ant B c
  · rw [k2.lbit c hb]; exact h1 c hb hn
  · exact h2 c hc hb

theorem Keeps.satC (h : Keeps ant A B) {c : Nat} (hc : IsCl ant A c) (M : Nat → Bool) :
    SatC M B c ↔ SatC M A c := by
  rw [satC_iff, satC_iff]
  exact ⟨fun ⟨x, hx, hm⟩ => ⟨x, (h.lits c hc x).mp hx, hm⟩,
    fun ⟨x, hx, hm⟩ => ⟨x, (h.lits c hc x).mpr hx, hm⟩⟩

theorem Keeps.satAll (h : Keeps ant A B) {M : Nat → Bool} (hm : SatAll M ant B) :
    SatAll M ant A := fun c hc => (h.satC hc M).mp (hm c (h.cl c hc))

theorem Keeps.satOrig (h : Keeps ant A B) (hn : NewL ant A B) (M : Nat → Bool) :
    SatOrig M ant B ↔ SatOrig M ant A := by
  constructor
  · intro hm c hc hl
    exact (h.satC hc M).mp (hm c (h.cl c hc) (by rw [h.lbit c hc]; exact hl))
  · intro hm c hc hl
    by_cases ha : IsCl ant A c
    · exact (h.satC ha M).mpr (hm c ha (by rw [← h.lbit c ha]; exact hl))
    · rw [hn c hc ha] at hl; exact absurd hl (by decide)

theorem Keeps.satAnts (h : Keeps ant A B) (hok : AntOK ant A) {c : Nat} (hc : IsCl ant A c)
    (ha : ant = true) (hl : LBit A c = true) (M : Nat → Bool) :
    SatAnts M B c ↔ SatAnts M A c := by
  unfold SatAnts
  rw [h.aux c hc]
  constructor
  · intro hm j hj
    have hr := (hok ha c hc hl j hj).1
    have := hm j hj
    rw [h.ants c hc ha hl j hj] at this
    exact (h.satC hr M).mp this
  · intro hm j hj
    have hr := (hok ha c hc hl j hj).1
    rw [h.ants c hc ha hl j hj]
    exact (h.satC hr M).mpr (hm j hj)

/-- Soundness carries over to an arena that keeps the clauses, if its new clauses (which are
  learned) follow from the clauses of the old arena. -/
theorem SoundA.step (hs : SoundA ant A) (h : Keeps ant A B) (hn : NewL ant A B)
    (hj : ∀ c, IsCl ant B c → ¬ IsCl ant A c → ∀ M, SatAll M ant A → SatC M B c) :
    SoundA ant B := by
  intro M hm c hc
  have hA := hs M ((h.satOrig hn M).mp hm)
  by_cases ha : IsCl ant A c
  · exact (h.satC ha M).mpr (hA c ha)
  · exact hj c hc ha M hA

/-- Antecedent soundness carries over to an arena that keeps the clauses, if its new learned
  clauses follow from their antecedents. -/
theorem AntSoundA.step (hs : AntSoundA ant A) (hok : AntOK ant A) (h : Keeps ant A B)
    (hj : ∀ c, IsCl ant B c → ¬ IsCl ant A c → ant = true → LBit B c = true →
      ∀ M, SatAnts M B c → SatC M B c) :
    AntSoundA ant B := by
  intro ha c hc hl M hm
  by_cases hA : IsCl ant A c
  · have hl' : LBit A c = true := by rw [← h.lbit c hA]; exact hl
    exact (h.satC hA M).mpr (hs ha c hA hl' M ((h.satAnts hok hA ha hl' M).mp hm))
  · exact hj c hc hA ha hl M hm

/-- Non-empty antecedents carry over to an arena that keeps the clauses, if its new learned
  clauses have non-empty antecedents. -/
theorem AntNEA.step (hs : AntNEA ant A) (hok : AntOK ant A) (h : Keeps ant A B)
    (hnew : ∀ c, IsCl ant B c → ¬ IsCl ant A c → ant = true → LBit B c = true →
      ∀ j, j < B[c]!.toNat → csize B (antRef B c j) ≠ 0) :
    AntNEA ant B := by
  intro ha c hc hl j hj
  by_cases hA : IsCl ant A c
  · have hl' : LBit A c = true := by rw [← h.lbit c hA]; exact hl
    have hj' : j < A[c]!.toNat := by rw [← h.aux c hA]; exact hj
    rw [h.ants c hA ha hl' j hj']
    have e := h.size (antRef A c j) (hok ha c hA hl' j hj').1
    rw [e]
    exact hs ha c hA hl' j hj'
  · exact hnew c hc hA ha hl j hj

end Keeps

/-! ### Appending a learned clause -/

section LArena
variable {ant : Bool} {A : Array UInt32} (K R : Array UInt32)

theorem lbit_lArena_new : LBit (lArena ant A K R) A.size = true := by
  unfold LBit; rw [lArena_flags]; decide

theorem Keeps.lArena (hp : Parse ant A 0 (starts ant A 0)) (hK : K.size < 2 ^ 32)
    (hR : lAux ant R < 2 ^ 32) : Keeps ant A (lArena ant A K R) := by
  have hcl := isCl_lArena ant A K R hp hK hR
  refine ⟨fun c hc => (hcl c).mpr (Or.inl hc), fun c hc => ?_, fun c hc => csize_lArena_old ant A K R hp hc,
    fun c hc => ?_, fun c hc x => ?_, fun c hc ha hl j hj => ?_⟩
  · have := header_lArena_old ant A K R hp hc (j := 0) (by decide); simpa using this
  · unfold LBit; rw [header_lArena_old ant A K R hp hc (j := 2) (by decide)]
  · unfold InCl
    rw [csize_lArena_old ant A K R hp hc]
    exact ⟨fun ⟨i, hi, e⟩ => ⟨i, hi, by rw [← clit_lArena_old ant A K R hp hc hi]; exact e⟩,
      fun ⟨i, hi, e⟩ => ⟨i, hi, by rw [clit_lArena_old ant A K R hp hc hi]; exact e⟩⟩
  · have hb := IsCl.bounds hp hc
    have hn : nextK ant A c = c + 3 + csize A c + A[c]!.toNat := by
      unfold nextK csize LBit at *; rw [ha] at *; simp only [Bool.true_and] at *; rw [hl]; simp
    unfold antRef
    rw [csize_lArena_old ant A K R hp hc, lArena_lt ant A K R (by omega)]

theorem NewL.lArena (hp : Parse ant A 0 (starts ant A 0)) (hK : K.size < 2 ^ 32)
    (hR : lAux ant R < 2 ^ 32) : NewL ant A (lArena ant A K R) := by
  intro c hc hn
  rcases (isCl_lArena ant A K R hp hK hR c).mp hc with h | h
  · exact absurd h hn
  · subst h; exact lbit_lArena_new K R

end LArena

/-! ### Moving a watch permutes the literals of a clause -/

section Move
variable {ant : Bool} {A : Array UInt32} {c : Nat} {other replacement notLit : UInt32} {r : Nat}

theorem Keeps.mvA (hp : Parse ant A 0 (starts ant A 0)) (hc : IsCl ant A c) (hr : 2 ≤ r)
    (hrs : r < csize A c) (hrep : replacement.toNat = clit A c r)
    (hw : (notLit.toNat = clit A c 0 ∧ other.toNat = clit A c 1) ∨
      (notLit.toNat = clit A c 1 ∧ other.toNat = clit A c 0)) :
    Keeps ant A (mvA A c other replacement notLit r) := by
  obtain ⟨hst, hcs⟩ := mvA_starts (other := other) (replacement := replacement) (notLit := notLit)
    hp hc hr hrs
  obtain ⟨σ, τ, hστ, hσ⟩ := mvA_perm (ant := ant) hp hc hr hrs hrep hw
  have bc := IsCl.bounds hp hc
  -- the positions written by the move are literal positions of `c`
  have hne : ∀ d x, IsCl ant A d → x < 3 → d + x ≠ c + 3 ∧ d + x ≠ c + 4 ∧ d + x ≠ c + 3 + r := by
    intro d x hd hx
    have h0 := lit_ne_header hp hc hd (j := 0) (by omega)
    have h1 := lit_ne_header hp hc hd (j := 1) (by omega)
    have h2 := lit_ne_header hp hc hd (j := r) hrs
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have hhd : ∀ d x, IsCl ant A d → x < 3 → (Kitten.mvA A c other replacement notLit r)[d + x]! = A[d + x]! :=
    fun d x hd hx => mvA_get_ne hp hc hr hrs (hne d x hd hx).1 (hne d x hd hx).2.1 (hne d x hd hx).2.2
  refine ⟨fun d hd => by unfold IsCl; rw [hst]; exact hd, fun d hd => by simpa using hhd d 0 hd (by decide),
    hcs, fun d hd => by unfold LBit; rw [hhd d 2 hd (by decide)], fun d hd x => ?_,
    fun d hd ha hl j hj => ?_⟩
  · unfold InCl
    rw [hcs d hd]
    by_cases hdc : d = c
    · subst hdc
      constructor
      · rintro ⟨i, hi, e⟩
        exact ⟨σ i, (hστ i hi).1, by rw [← hσ i hi]; exact e⟩
      · rintro ⟨i, hi, e⟩
        refine ⟨τ i, (hστ i hi).2.1, ?_⟩
        rw [hσ (τ i) (hστ i hi).2.1, (hστ i hi).2.2.2]; exact e
    · have : ∀ i, i < csize A d → clit (Kitten.mvA A c other replacement notLit r) d i = clit A d i := by
        intro i hi
        rw [mvA_clit hp hc hr hrs hd hi]
        simp [hdc]
      exact ⟨fun ⟨i, hi, e⟩ => ⟨i, hi, by rw [← this i hi]; exact e⟩,
        fun ⟨i, hi, e⟩ => ⟨i, hi, by rw [this i hi]; exact e⟩⟩
  · -- the antecedents of a learned clause lie in its extent, apart from the literals of `c`
    have bd := IsCl.bounds hp hd
    have hn : nextK ant A d = d + 3 + csize A d + A[d]!.toNat := by
      unfold nextK csize LBit at *; rw [ha] at *; simp only [Bool.true_and] at *; rw [hl]; simp
    have hpos : ∀ i, i < csize A c → d + 3 + csize A d + j ≠ c + 3 + i := by
      intro i hi e
      rcases Nat.lt_trichotomy d c with h | h | h
      · have := IsCl.sep hp hd hc h; omega
      · subst h; omega
      · have := IsCl.sep hp hc hd h; omega
    unfold antRef
    rw [hcs d hd, mvA_get_ne hp hc hr hrs (by have := hpos 0 (by omega); omega)
      (by have := hpos 1 (by omega); omega) (hpos r hrs)]

theorem NewL.mvA (hp : Parse ant A 0 (starts ant A 0)) (hc : IsCl ant A c) (hr : 2 ≤ r)
    (hrs : r < csize A c) : NewL ant A (mvA A c other replacement notLit r) := by
  intro d hd hn
  obtain ⟨hst, _⟩ := mvA_starts (other := other) (replacement := replacement) (notLit := notLit)
    hp hc hr hrs
  unfold IsCl at hd hn; rw [hst] at hd; exact absurd hd hn

end Move

/-! ### The root-level literals -/

/-- A literal true at the root level (with a valid root reason) is true in every assignment
  that satisfies all clauses. -/
theorem RootOK.litT {k : Kitten} {v : Nat} (h : RootOK k v) {M : Nat → Bool}
    (hm : SatAll M k.antecedents k.klauses) :
    LitT M (clit k.klauses k.reasons[v]!.toNat 0) := by
  obtain ⟨_, hcl, hs, _, _⟩ := h
  obtain ⟨i, hi, hx⟩ := hm _ hcl
  rw [hs] at hi
  rw [show i = 0 by omega] at hx
  exact hx

/-! ### The core -/

/-- The core after `kitten_compute_clausal_core`: computed from `coreStart` with antecedent
  tracking, it contains the start clause and the antecedents of its learned clauses, and its
  clauses other than the start clause are not empty. -/
structure CoreP (k : Kitten) : Prop where
  ant : k.antecedents = true
  start : k.coreStart ≠ INVALID → k.isCore k.coreStart.toNat = true
  closed : ∀ c, IsClK k c → k.isCore c = true → LBit k.klauses c = true →
    ∀ j, j < k.klauses[c]!.toNat → k.isCore (antRef k.klauses c j) = true
  ne : ∀ c, IsClK k c → k.isCore c = true → c ≠ k.coreStart.toNat → csize k.klauses c ≠ 0

/-! ### The semantic invariant -/

/-- The semantic invariant of a kitten state whose `outOfResources` flag is not set:

* the clauses of the arena follow from the original clauses, the learned clauses from their
  antecedents (with antecedent tracking), and these antecedents are not empty;
* the root-level variables have unit reasons;
* the inconsistent clause has no model together with the arena, and with antecedent tracking it
  is empty; an empty clause makes the kitten inconsistent;
* the original clauses are before `endOriginalRef`;
* outside status 21 no clause is in the core;
* in status 20 and 21 without an inconsistent clause, every model of the failing clause (if
  any) falsifies a failed assumption;
* in status 21 the core flags are a core (`CoreP`). -/
structure KSemU (k : Kitten) : Prop where
  sound : SoundA k.antecedents k.klauses
  antSound : AntSoundA k.antecedents k.klauses
  antNE : AntNEA k.antecedents k.klauses
  root : ∀ v, v < k.lits / 2 → k.values[2 * v]! ≠ 0 → k.levels[v]! = 0 → RootOK k v
  inc : k.inconsistent ≠ INVALID → ∀ M, ¬ SatAll M k.antecedents k.klauses
  incAnt : k.antecedents = true → k.inconsistent ≠ INVALID →
    csize k.klauses k.inconsistent.toNat = 0
  empty : ∀ c, IsClK k c → csize k.klauses c = 0 → k.inconsistent ≠ INVALID
  origLt : ∀ c, IsClK k c → LBit k.klauses c = false → c < k.endOriginalRef
  noCore : k.status ≠ 21 → ∀ c, IsClK k c → k.isCore c = false
  fail : (k.status = 20 ∨ k.status = 21) → k.inconsistent = INVALID →
    ∀ M, (k.failing ≠ INVALID → SatC M k.klauses k.failing.toNat) →
      ∃ a ∈ k.assumptions, k.failed[a.toNat]! = true ∧ ¬ LitT M a.toNat
  core : k.status = 21 → CoreP k

/-- The semantic invariant of the kitten state between API calls. It is only claimed while
  `outOfResources` is not set: once the flag is set (sticky until `kitten_clear`), every result
  of `kitten_solve` is 0 and the clauses may be incomplete. -/
def KSem (k : Kitten) : Prop := k.outOfResources = false → KSemU k

/-! ### Steps that keep the clauses -/

theorem RootOK.keeps {k k' : Kitten} {v : Nat} (h : RootOK k v)
    (hk : Keeps k.antecedents k.klauses k'.klauses) (ha : k'.antecedents = k.antecedents)
    (hv : k'.values = k.values) (hr : k'.reasons = k.reasons) (hu : ∀ u, u ∈ k'.units ↔ u ∈ k.units) :
    RootOK k' v := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hin : InCl k'.klauses k.reasons[v]!.toNat (clit k.klauses k.reasons[v]!.toNat 0) :=
    (hk.lits _ h2 _).mpr ⟨0, by omega, rfl⟩
  obtain ⟨i, hi, e⟩ := hin
  rw [hk.size _ h2, h3] at hi
  rw [show i = 0 by omega] at e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hr]
  · exact (hu _).mpr h1
  · show IsCl k'.antecedents k'.klauses _; rw [ha]; exact hk.cl _ h2
  · rw [hk.size _ h2]; exact h3
  · rw [e]; exact h4
  · rw [e, hv]; exact h5

/-- The semantic invariant carries over to a state with the same fields that it reads, except
  an arena that keeps the clauses (without new clauses and with the same core bits) and units
  with the same members. -/
theorem KSemU.transfer {k k' : Kitten} (h : KSemU k) (hA : AntOK k.antecedents k.klauses)
    (hinc : k.inconsistent = INVALID ∨ IsClK k k.inconsistent.toNat)
    (hfc : (k.status = 20 ∨ k.status = 21) → k.failing ≠ INVALID → IsClK k k.failing.toNat)
    (hk : Keeps k.antecedents k.klauses k'.klauses)
    (hnew : ∀ c, IsClK k' c → IsClK k c)
    (hcore : ∀ c, IsClK k c → k'.isCore c = k.isCore c)
    (ha : k'.antecedents = k.antecedents) (hv : k'.values = k.values) (hl : k'.levels = k.levels)
    (hr : k'.reasons = k.reasons) (hu : ∀ u, u ∈ k'.units ↔ u ∈ k.units)
    (hi : k'.inconsistent = k.inconsistent) (hfa : k'.failing = k.failing)
    (hfd : k'.failed = k.failed) (has : k'.assumptions = k.assumptions)
    (hst : k'.status = k.status) (he : k'.endOriginalRef = k.endOriginalRef)
    (hlits : k'.lits = k.lits) : KSemU k' := by
  have hnew' : ∀ c, IsCl k.antecedents k'.klauses c → IsCl k.antecedents k.klauses c := by
    intro c hc; exact hnew c (by show IsCl k'.antecedents k'.klauses c; rw [ha]; exact hc)
  have hnl : NewL k.antecedents k.klauses k'.klauses := fun c hc hn => absurd (hnew' c hc) hn
  have hcs : coreStart k' = coreStart k := by unfold coreStart; rw [hi, hfa]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha]; exact h.sound.step hk hnl (fun c hc hn => absurd (hnew' c hc) hn)
  · rw [ha]; exact h.antSound.step hA hk (fun c hc hn => absurd (hnew' c hc) hn)
  · rw [ha]; exact h.antNE.step hA hk (fun c hc hn => absurd (hnew' c hc) hn)
  · intro v hv1 hv2 hv3
    rw [hlits] at hv1; rw [hv] at hv2; rw [hl] at hv3
    exact (h.root v hv1 hv2 hv3).keeps hk ha hv hr hu
  · intro hne M hm
    rw [hi] at hne; rw [ha] at hm
    exact h.inc hne M (hk.satAll hm)
  · intro ha' hne
    rw [ha] at ha'; rw [hi] at hne ⊢
    rcases hinc with e | hc
    · exact absurd e hne
    · rw [hk.size _ hc]; exact h.incAnt ha' hne
  · intro c hc hs
    have hc' := hnew c hc
    rw [hi]; exact h.empty c hc' (by rw [← hk.size c hc']; exact hs)
  · intro c hc hlb
    have hc' := hnew c hc
    rw [he]; exact h.origLt c hc' (by rw [← hk.lbit c hc']; exact hlb)
  · intro hs c hc
    have hc' := hnew c hc
    rw [hcore c hc']; exact h.noCore (by rw [← hst]; exact hs) c hc'
  · intro hs hin M hm
    rw [hst] at hs; rw [hi] at hin; rw [has, hfd]
    refine h.fail hs hin M fun hne => ?_
    rw [hfa] at hm
    exact (hk.satC (hfc hs hne) M).mp (hm hne)
  · intro hs
    rw [hst] at hs
    have hc := h.core hs
    have hcl : k.coreStart ≠ INVALID → IsClK k k.coreStart.toNat := by
      intro hne
      unfold coreStart at hne ⊢
      split
      · rename_i e
        have e' : k.inconsistent = INVALID := by simpa using e
        rw [ite_eq_left e] at hne
        exact hfc (Or.inr hs) hne
      · rename_i e
        rcases hinc with e2 | hc2
        · exact absurd (by simp [e2]) e
        · exact hc2
    refine ⟨by rw [ha]; exact hc.ant, fun hne => ?_, fun c hc1 hc2 hc3 j hj => ?_,
      fun c hc1 hc2 hc3 => ?_⟩
    · rw [hcs] at hne ⊢
      rw [hcore _ (hcl hne)]; exact hc.start hne
    · have hc1' := hnew c hc1
      rw [hcore c hc1'] at hc2
      rw [hk.lbit c hc1'] at hc3
      rw [hk.aux c hc1'] at hj
      rw [hk.ants c hc1' hc.ant hc3 j hj]
      have e := hcore (antRef k.klauses c j) (hA hc.ant c hc1' hc3 j hj).1
      rw [e]
      exact hc.closed c hc1' hc2 hc3 j hj
    · have hc1' := hnew c hc1
      rw [hcore c hc1'] at hc2
      rw [hcs] at hc3
      rw [hk.size c hc1']
      exact hc.ne c hc1' hc2 hc3

/-! ### The search -/

/-- The false literal `x` is processed: its negation is not on the trail from the propagated
  position on. -/
def Processed (k : Kitten) (x : Nat) : Prop :=
  ∀ i, k.propagated.toNat ≤ i → i < k.trail.size → k.trail[i]!.toNat ≠ x ^^^ 1

/-- The watch invariant for the clauses with property `P`, except for the literals with
  property `E`: a false and processed watched literal of a clause with at least two literals has
  a true literal in its clause, assigned at a level not above its own. -/
def WIcx (k : Kitten) (P : Nat → Prop) (E : Nat → Prop) : Prop :=
  ∀ c, IsClK k c → P c → 2 ≤ csize k.klauses c → ∀ j, j < 2 →
    k.values[clit k.klauses c j]! = -1 → Processed k (clit k.klauses c j) →
    ¬ E (clit k.klauses c j) →
    ∃ i, i < csize k.klauses c ∧ k.values[clit k.klauses c i]! = 1 ∧
      k.levels[clit k.klauses c i / 2]! ≤ k.levels[clit k.klauses c j / 2]!

/-- The watch invariant for all clauses, except for the literals with property `E`. -/
abbrev WIx (k : Kitten) (E : Nat → Prop) : Prop := WIcx k (fun _ => True) E

/-- The watch invariant. -/
abbrev WI (k : Kitten) : Prop := WIx k (fun _ => False)

/-- The decisions up to the number of assumptions are the assumptions: the decision of level
  `ℓ ≤ |assumptions|` is assumption `ℓ - 1`. -/
def DecAssm (k : Kitten) : Prop :=
  ∀ i, i < k.trail.size → k.levels[k.trail[i]!.toNat / 2]! ≠ 0 →
    k.reasons[k.trail[i]!.toNat / 2]! = INVALID →
    (k.levels[k.trail[i]!.toNat / 2]!).toNat ≤ k.assumptions.size →
    k.trail[i]! = k.assumptions[(k.levels[k.trail[i]!.toNat / 2]!).toNat - 1]!

/-- The assumptions below the current level are true, assumption `i` at level at most `i + 1`. -/
def AssumeOK (k : Kitten) : Prop :=
  ∀ i, i < k.assumptions.size → i < k.level.toNat →
    k.values[k.assumptions[i]!.toNat]! = 1 ∧ (k.levels[k.assumptions[i]!.toNat / 2]!).toNat ≤ i + 1

/-- The unit clause `u` is true at the root level. -/
def UnitTrue (k : Kitten) (u : UInt32) : Prop :=
  k.values[clit k.klauses u.toNat 0]! = 1 ∧ k.levels[clit k.klauses u.toNat 0 / 2]! = 0

/-- The unit clauses are true at the root level. -/
def UnitsTrue (k : Kitten) : Prop := ∀ u ∈ k.units, UnitTrue k u

/-- The invariant of the search state while `outOfResources` is not set. -/
structure SearchSem (k : Kitten) : Prop where
  wi : WI k
  dec : DecAssm k
  assume : AssumeOK k
  units : UnitsTrue k

/-! ### The original clauses of two states -/

/-- The original clauses of `k'` have the same models as those of `k`. -/
def OrigEq (k k' : Kitten) : Prop :=
  ∀ M, SatOrig M k'.antecedents k'.klauses ↔ SatOrig M k.antecedents k.klauses

theorem OrigEq.refl (k : Kitten) : OrigEq k k := fun _ => Iff.rfl

theorem OrigEq.trans {a b c : Kitten} (h1 : OrigEq a b) (h2 : OrigEq b c) : OrigEq a c :=
  fun M => (h2 M).trans (h1 M)

/-- States with the same antecedent mode whose arenas keep the clauses, with only learned new
  clauses, have the same original clauses. -/
theorem OrigEq.of_keeps {k k' : Kitten} (ha : k'.antecedents = k.antecedents)
    (h : Keeps k.antecedents k.klauses k'.klauses) (hn : NewL k.antecedents k.klauses k'.klauses) :
    OrigEq k k' := by
  intro M; rw [ha]; exact h.satOrig hn M

/-! ### The results of the search -/

/-- `KSemU.fail` without its status condition: without an inconsistent clause, every model of the
  failing clause (if any) falsifies a failed assumption. -/
def FailP (k : Kitten) : Prop :=
  k.inconsistent = INVALID → ∀ M, (k.failing ≠ INVALID → SatC M k.klauses k.failing.toNat) →
    ∃ a ∈ k.assumptions, k.failed[a.toNat]! = true ∧ ¬ LitT M a.toNat

/-- The values satisfy all clauses of the arena and the assumptions. -/
def ModelP (k : Kitten) : Prop :=
  (∀ c, IsClK k c → ∃ i, i < csize k.klauses c ∧ k.values[clit k.klauses c i]! = 1) ∧
    ∀ a ∈ k.assumptions, k.values[a.toNat]! = 1

end Kitten
end LeanKissat
