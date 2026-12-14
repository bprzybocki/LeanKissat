import LeanKissat.Proofs.KittenDecide

/-!
# Kitten proofs: the clausal core

The loop of `kitten_compute_clausal_core` ends, and computing the core keeps the invariant
`KInv`. From a state without core clauses it computes the core (`KInv.computeClausalCore_spec`):
the clauses it pushes to the core are distinct, contain the start clause, are closed under the
antecedents of learned clauses, and are counted by the two counters.

The loop keeps a stack of clauses: a clause still to expand, or a clause with an `INVALID`
marker above it whose antecedents are done. Expanding a clause that is not in the core replaces
it by the clause with a marker and its antecedents that are not in the core, which are earlier
clauses (`AntOK`). The measure gives a clause to expand the weight `pw`, two more than the sum of
the weights of its antecedents, and a clause below a marker the weight one.
-/

namespace LeanKissat
namespace Kitten

/-! ### Flag words -/

private theorem or_core_learned (x : UInt32) :
    (x ||| CORE_FLAG) &&& LEARNED_FLAG = x &&& LEARNED_FLAG := by
  unfold CORE_FLAG LEARNED_FLAG
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, UInt32.toNat_and, UInt32.toNat_or]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  rcases i with _ | _ | i <;> simp [Nat.testBit_succ]

private theorem or_core_core (x : UInt32) : (x ||| CORE_FLAG) &&& CORE_FLAG = CORE_FLAG := by
  unfold CORE_FLAG
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, UInt32.toNat_or]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  rcases i with _ | i <;> simp [Nat.testBit_succ]

/-! ### Arenas that differ in flag words only -/

/-- The arena `A` agrees with `A0` except in the flag words of clauses, where the learned bit
  agrees. -/
private def FlagEq (ant : Bool) (A0 A : Array UInt32) : Prop :=
  A.size = A0.size ∧ ∀ i, A[i]! = A0[i]! ∨
    ((∃ c, IsCl ant A0 c ∧ i = c + 2) ∧ A[i]! &&& LEARNED_FLAG = A0[i]! &&& LEARNED_FLAG)

section FlagEq
variable {ant : Bool} {A0 A : Array UInt32}

private theorem FlagEq.refl (ant : Bool) (A0 : Array UInt32) : FlagEq ant A0 A0 :=
  ⟨rfl, fun _ => Or.inl rfl⟩

private theorem FlagEq.get_eq (hp : Parse ant A0 0 (starts ant A0 0)) (h : FlagEq ant A0 A) {c i : Nat}
    (hc : IsCl ant A0 c) (h1 : c ≤ i) (h2 : i < nextK ant A0 c) (h3 : i ≠ c + 2) : A[i]! = A0[i]! := by
  rcases h.2 i with e | ⟨⟨c', hc', e⟩, _⟩
  · exact e
  · exfalso
    subst e
    rcases Nat.lt_trichotomy c c' with hlt | heq | hgt
    · have := IsCl.sep hp hc hc' hlt; omega
    · subst heq; exact h3 rfl
    · have := IsCl.sep hp hc' hc hgt; have := nextK_ge ant A0 c'; omega

private theorem FlagEq.learned_eq (h : FlagEq ant A0 A) (c : Nat) :
    A[c + 2]! &&& LEARNED_FLAG = A0[c + 2]! &&& LEARNED_FLAG := by
  rcases h.2 (c + 2) with e | ⟨_, e⟩
  · rw [e]
  · exact e

private theorem FlagEq.aux_eq (hp : Parse ant A0 0 (starts ant A0 0)) (h : FlagEq ant A0 A) {c : Nat}
    (hc : IsCl ant A0 c) : A[c]! = A0[c]! := by
  have := IsCl.bounds hp hc
  exact h.get_eq hp hc (Nat.le_refl _) (by omega) (by omega)

private theorem FlagEq.csize_eq (hp : Parse ant A0 0 (starts ant A0 0)) (h : FlagEq ant A0 A) {c : Nat}
    (hc : IsCl ant A0 c) : csize A c = csize A0 c := by
  have := IsCl.bounds hp hc
  unfold Kitten.csize
  rw [h.get_eq hp hc (by omega) (by omega) (by omega)]

private theorem FlagEq.clit_eq (hp : Parse ant A0 0 (starts ant A0 0)) (h : FlagEq ant A0 A) {c : Nat}
    (hc : IsCl ant A0 c) {i : Nat} (hi : i < csize A0 c) : clit A c i = clit A0 c i := by
  have := IsCl.bounds hp hc
  unfold Kitten.clit
  rw [h.get_eq hp hc (by omega) (by omega) (by omega)]

private theorem FlagEq.nextK_eq (hp : Parse ant A0 0 (starts ant A0 0)) (h : FlagEq ant A0 A) {c : Nat}
    (hc : IsCl ant A0 c) : nextK ant A c = nextK ant A0 c := by
  have e1 := h.aux_eq hp hc
  have e2 := h.csize_eq hp hc
  unfold Kitten.csize at e2
  unfold Kitten.nextK
  rw [e1, e2, h.learned_eq c]

private theorem FlagEq.starts_eq (hp : Parse ant A0 0 (starts ant A0 0)) (h : FlagEq ant A0 A) :
    starts ant A 0 = starts ant A0 0 :=
  starts_frame hp h.1 fun _ hd => h.nextK_eq hp hd

private theorem FlagEq.isCl_iff (hp : Parse ant A0 0 (starts ant A0 0)) (h : FlagEq ant A0 A) (c : Nat) :
    IsCl ant A c ↔ IsCl ant A0 c := by
  unfold IsCl; rw [h.starts_eq hp]

private theorem FlagEq.parse_ok (hp : Parse ant A0 0 (starts ant A0 0)) (h : FlagEq ant A0 A) :
    Parse ant A 0 (starts ant A 0) := by
  rw [h.starts_eq hp]
  exact hp.frame h.1 fun d hd => h.nextK_eq hp hd

private theorem FlagEq.ant_eq (hp : Parse ant A0 0 (starts ant A0 0)) (h : FlagEq ant A0 A) {c : Nat}
    (hc : IsCl ant A0 c) (ha : ant = true) (hl : (A0[c + 2]! &&& LEARNED_FLAG != 0) = true) {j : Nat}
    (hj : j < A0[c]!.toNat) : A[c + 3 + csize A0 c + j]! = A0[c + 3 + csize A0 c + j]! := by
  have hb := IsCl.bounds hp hc
  have hn : nextK ant A0 c = c + 3 + csize A0 c + A0[c]!.toNat := by
    unfold Kitten.nextK Kitten.csize; rw [ha, hl]; rfl
  exact h.get_eq hp hc (by omega) (by omega) (by omega)

private theorem FlagEq.set_core (h : FlagEq ant A0 A) {d : Nat}
    (hd : IsCl ant A0 d) : FlagEq ant A0 (A.set! (d + 2) (A[d + 2]! ||| CORE_FLAG)) := by
  refine ⟨by rw [Array.size_set!]; exact h.1, fun i => ?_⟩
  rw [gs]
  split
  · rename_i hi
    obtain ⟨rfl, _⟩ := hi
    right
    exact ⟨⟨d, hd, rfl⟩, by rw [or_core_learned]; exact h.learned_eq d⟩
  · exact h.2 i

private theorem FlagEq.inCl_iff (hp : Parse ant A0 0 (starts ant A0 0)) (h : FlagEq ant A0 A)
    {c : Nat} (hc : IsCl ant A0 c) (x : Nat) : InCl A c x ↔ InCl A0 c x := by
  unfold InCl
  rw [h.csize_eq hp hc]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨i, hi, by rw [← h.clit_eq hp hc hi]; exact e⟩
  · rintro ⟨i, hi, e⟩; exact ⟨i, hi, by rw [h.clit_eq hp hc hi]; exact e⟩

private theorem FlagEq.arena {lits : Nat} (h : FlagEq ant A0 A) (ha : ArenaP ant A0 lits) :
    ArenaP ant A lits where
  parse := h.parse_ok ha.parse
  ref_lt c hc := ha.ref_lt c ((h.isCl_iff ha.parse c).mp hc)
  lit_lt c hc i hi := by
    have hc' := (h.isCl_iff ha.parse c).mp hc
    rw [h.csize_eq ha.parse hc'] at hi
    rw [h.clit_eq ha.parse hc' hi]
    exact ha.lit_lt c hc' i hi
  distinct c hc i j hi hj hij := by
    have hc' := (h.isCl_iff ha.parse c).mp hc
    rw [h.csize_eq ha.parse hc'] at hi hj
    rw [h.clit_eq ha.parse hc' hi, h.clit_eq ha.parse hc' hj]
    exact ha.distinct c hc' i j hi hj hij

private theorem FlagEq.watch {wl : Nat → List Katch} (hp : Parse ant A0 0 (starts ant A0 0))
    (h : FlagEq ant A0 A) (hw : WatchP ant A0 wl) : WatchP ant A wl where
  ok l w hw' := by
    have o := hw.ok l w hw'
    have hc := o.cl
    have e := h.csize_eq hp hc
    have h2 := o.two
    exact ⟨(h.isCl_iff hp _).mpr hc, by rw [e]; exact h2,
      by rw [h.clit_eq hp hc (by omega), h.clit_eq hp hc (by omega)]; exact o.pos,
      (h.inCl_iff hp hc _).mpr o.blit, o.blit_ne, by rw [e]; exact o.binary⟩
  nodup := hw.nodup
  complete c hc h2 := by
    have hc' := (h.isCl_iff hp c).mp hc
    rw [h.csize_eq hp hc'] at h2
    rw [h.clit_eq hp hc' (by omega), h.clit_eq hp hc' (by omega)]
    exact hw.complete c hc' h2

private theorem FlagEq.units {U : List UInt32} (hp : Parse ant A0 0 (starts ant A0 0))
    (h : FlagEq ant A0 A) (hu : UnitsP ant A0 U) : UnitsP ant A U where
  mem u hu' := by
    obtain ⟨hc, e⟩ := hu.mem u hu'
    exact ⟨(h.isCl_iff hp _).mpr hc, by rw [h.csize_eq hp hc]; exact e⟩
  complete c hc e := by
    have hc' := (h.isCl_iff hp c).mp hc
    rw [h.csize_eq hp hc'] at e
    exact hu.complete c hc' e

private theorem FlagEq.antOK {A0 A : Array UInt32} (hp : Parse true A0 0 (starts true A0 0))
    (h : FlagEq true A0 A) (hA : AntOK true A0) : AntOK true A := by
  intro _ c hc hl j hj
  have hc' := (h.isCl_iff hp c).mp hc
  rw [h.learned_eq c] at hl
  rw [h.aux_eq hp hc'] at hj
  rw [h.csize_eq hp hc', h.ant_eq hp hc' rfl hl hj, h.isCl_iff hp]
  exact hA rfl c hc' hl j hj

end FlagEq

/-! ### The measure of the core loop -/

/-- The antecedents of the learned clause `c`. -/
private def antL (A : Array UInt32) (c : Nat) : List UInt32 :=
  (List.range A[c]!.toNat).map fun j => A[c + 3 + csize A c + j]!

/-- The weight of a clause to expand: two more than the weights of its (earlier) antecedents. -/
private def pw (A : Array UInt32) (c : Nat) : Nat :=
  if (A[c + 2]! &&& LEARNED_FLAG != 0) = true then
    2 + ((antL A c).map fun d => if d.toNat < c then pw A d.toNat else 0).sum
  else 2
termination_by c

private theorem pw_ge (A : Array UInt32) (c : Nat) : 2 ≤ pw A c := by
  rw [pw]; split <;> omega

/-- The weight of a stack, top first; `b` says that the entry above is a marker. -/
private def wt (A : Array UInt32) : Bool → List UInt32 → Nat
  | _, [] => 0
  | b, x :: L => (if x = INVALID then 0 else if b then 1 else pw A x.toNat) + wt A (x == INVALID) L

/-- The stack, top first: clauses and markers, with a clause below every marker. -/
private def SOK (ant : Bool) (A : Array UInt32) : List UInt32 → Prop
  | [] => True
  | x :: L => (x = INVALID → ∃ d L', L = d :: L' ∧ d ≠ INVALID) ∧
      (x ≠ INVALID → IsCl ant A x.toNat) ∧ SOK ant A L

private theorem wt_append (A : Array UInt32) (E T : List UInt32) (hE : ∀ d ∈ E, d ≠ INVALID) :
    wt A false (E ++ T) = (E.map fun d => pw A d.toNat).sum + wt A false T := by
  induction E with
  | nil => simp
  | cons x E ih =>
    have hx := hE x (List.mem_cons_self ..)
    have hx' : (x == INVALID) = false := by simpa using hx
    simp only [List.cons_append, wt, hx, ↓reduceIte, Bool.false_eq_true, hx', List.map_cons,
      List.sum_cons]
    rw [ih fun d hd => hE d (List.mem_cons_of_mem _ hd)]
    omega

private theorem SOK_append {ant : Bool} {A : Array UInt32} (E T : List UInt32)
    (hE : ∀ d ∈ E, d ≠ INVALID ∧ IsCl ant A d.toNat) (hT : SOK ant A T) : SOK ant A (E ++ T) := by
  induction E with
  | nil => simpa using hT
  | cons x E ih =>
    have hx := hE x (List.mem_cons_self ..)
    exact ⟨fun e => absurd e hx.1, fun _ => hx.2, ih fun d hd => hE d (List.mem_cons_of_mem _ hd)⟩

private theorem sublist_sum_le {l₁ l₂ : List Nat} (h : l₁.Sublist l₂) : l₁.sum ≤ l₂.sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp only [List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.sum_cons]; omega

/-! ### Stacks as arrays -/

private theorem top_push (R : Array UInt32) (x : UInt32) :
    (R.push x).toList.reverse = x :: R.toList.reverse := by simp

private theorem top_pop {R : Array UInt32} {x : UInt32} {L : List UInt32}
    (h : R.toList.reverse = x :: L) : R.back! = x ∧ R.pop.toList.reverse = L := by
  have e : R = (List.toArray L.reverse).push x := by
    apply Array.toList_inj.mp
    rw [← List.reverse_reverse R.toList, h]
    simp
  subst e
  simp

/-! ### The antecedent loop -/

/-- The antecedent words `i` to `n - 1` of clause `c`. -/
private def antR (A : Array UInt32) (c i n : Nat) : List UInt32 :=
  (List.range' i (n - i)).map fun j => A[c + 3 + csize A c + j]!

private theorem pushAntecedents_eq (c : Nat) : ∀ (k : Kitten) (i n : Nat), k.pushAntecedents c i n =
    { k with resolved := k.resolved ++
        ((antR k.klauses c i n).filter fun d => !k.isCore d.toNat).toArray } := by
  intro k i n
  induction hm : n - i generalizing i k with
  | zero =>
    rw [pushAntecedents, ite_eq_right (by omega)]
    simp [antR, hm]
  | succ m ih =>
    rw [pushAntecedents, ite_eq_left (by omega)]
    dsimp only
    have e : antR k.klauses c i n =
        k.klauses[c + 3 + (k.ksize c).toNat + i]! :: antR k.klauses c (i + 1) n := by
      unfold antR; rw [show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ]; rfl
    rw [e]
    by_cases hcore : k.isCore (k.klauses[c + 3 + (k.ksize c).toNat + i]!).toNat = true
    · rw [ite_eq_right (by simp [hcore]), ih k (i + 1) (by omega)]
      simp [hcore]
    · have hc0 : k.klauses[(k.klauses[c + 3 + (k.ksize c).toNat + i]!).toNat + 2]! &&& CORE_FLAG = 0 := by
        simpa [isCore, kflags] using hcore
      rw [ite_eq_left (by simpa using hcore), ih _ (i + 1) (by omega)]
      simp [hc0, isCore, kflags]

/-! ### A step of the core loop -/

/-- The invariant of the core loop from the kitten `k0` with arena `A0`. -/
private structure CI (A0 : Array UInt32) (k0 : Kitten) (k : Kitten) : Prop where
  shape : ∃ A R C, k = { k0 with klauses := A, resolved := R, core := C }
  flags : FlagEq true A0 k.klauses
  stack : SOK true A0 k.resolved.toList.reverse

private theorem fst_ite {α β : Type} (c : Prop) [Decidable c] (a : α) (b b' : β) :
    (if c then (a, b) else (a, b')).1 = a := by
  split <;> rfl

private theorem core_step {k0 : Kitten}
    (har : ArenaP true k0.klauses k0.lits) (hA : AntOK true k0.klauses)
    (s : Kitten × UInt32 × UInt64) (hc : coreCont s = true) (hI : CI k0.klauses k0 s.1) :
    CI k0.klauses k0 (coreBody s hc).1 ∧
      wt k0.klauses false (coreBody s hc).1.resolved.toList.reverse <
        wt k0.klauses false s.1.resolved.toList.reverse := by
  have hp := har.parse
  obtain ⟨k, o, l⟩ := s
  dsimp only at hI ⊢
  obtain ⟨⟨A, R, C, ek⟩, hF, hS⟩ := hI
  have hR : k.resolved.size ≠ 0 := by simpa [coreCont] using hc
  obtain ⟨x, L, hxL⟩ : ∃ x L, k.resolved.toList.reverse = x :: L := by
    cases e : k.resolved.toList.reverse with
    | nil =>
      exfalso; apply hR
      have := congrArg List.length e
      simpa using this
    | cons x L => exact ⟨x, L, rfl⟩
  obtain ⟨hb, hpop⟩ := top_pop hxL
  rw [hxL] at hS ⊢
  obtain ⟨hS1, hS2, hS3⟩ := hS
  unfold coreBody
  dsimp only
  rw [hb]
  by_cases hxI : x = INVALID
  · -- a marker: the clause below goes to the core
    rw [ite_eq_left (by simp [hxI])]
    obtain ⟨d, L', rfl, hd⟩ := hS1 hxI
    obtain ⟨hb2, hpop2⟩ := top_pop hpop
    rw [fst_ite]
    rw [hb2]
    obtain ⟨_, hdc, hS4⟩ := hS3
    have hdcl := hdc hd
    have hdI : (d == INVALID) = false := by simpa using hd
    refine ⟨⟨⟨k.klauses.set! (d.toNat + 2) (k.kflags d.toNat ||| CORE_FLAG), k.resolved.pop.pop,
      k.core.push d, by subst ek; rfl⟩, hF.set_core hdcl, ?_⟩, ?_⟩
    · show SOK true k0.klauses k.resolved.pop.pop.toList.reverse
      rw [hpop2]; exact hS4
    · show wt k0.klauses false k.resolved.pop.pop.toList.reverse < _
      rw [hpop2]
      simp only [wt, hxI, ↓reduceIte, hd, beq_self_eq_true, hdI]
      omega
  · rw [ite_eq_right (by simpa using hxI)]
    have hxc := hS2 hxI
    have hxI' : (x == INVALID) = false := by simpa using hxI
    have hpwx := pw_ge k0.klauses x.toNat
    by_cases hcore : ({ k with resolved := k.resolved.pop } : Kitten).isCore x.toNat = true
    · rw [ite_eq_left hcore]
      refine ⟨⟨⟨A, k.resolved.pop, C, by subst ek; rfl⟩, hF, ?_⟩, ?_⟩
      · show SOK true k0.klauses k.resolved.pop.toList.reverse
        rw [hpop]; exact hS3
      · show wt k0.klauses false k.resolved.pop.toList.reverse < _
        rw [hpop]
        simp only [wt, hxI, ↓reduceIte, Bool.false_eq_true, hxI']
        omega
    · rw [ite_eq_right hcore]
      have hS' : SOK true k0.klauses (INVALID :: x :: L) :=
        ⟨fun _ => ⟨x, L, rfl, hxI⟩, fun h => absurd rfl h, fun h => absurd h hxI, fun _ => hxc, hS3⟩
      have hwt : wt k0.klauses false (INVALID :: x :: L) = 1 + wt k0.klauses false L := by
        simp only [wt, ↓reduceIte, beq_self_eq_true, hxI, hxI']
        omega
      have htop : ((k.resolved.pop.push x).push INVALID).toList.reverse = INVALID :: x :: L := by
        rw [top_push, top_push, hpop]
      by_cases hlearn : ({ k with resolved := (k.resolved.pop.push x).push INVALID } : Kitten).isLearned
          x.toNat = true
      · rw [ite_eq_right (by simpa using hlearn)]
        rw [pushAntecedents_eq]
        dsimp only [kaux]
        -- the antecedents of the learned clause
        have hkA : k.klauses = A := by rw [ek]
        have hl0 : (k0.klauses[x.toNat + 2]! &&& LEARNED_FLAG != 0) = true := by
          have := hF.learned_eq x.toNat
          unfold isLearned kflags at hlearn
          dsimp only at hlearn
          rw [this] at hlearn
          exact hlearn
        have hants : antR k.klauses x.toNat 0 k.klauses[x.toNat]!.toNat = antL k0.klauses x.toNat := by
          unfold antR antL
          rw [hF.aux_eq hp hxc, hF.csize_eq hp hxc, Nat.sub_zero, ← List.range_eq_range']
          apply List.map_congr_left
          intro j hj
          exact hF.ant_eq hp hxc rfl hl0 (List.mem_range.mp hj)
        generalize hD : (antR k.klauses x.toNat 0 k.klauses[x.toNat]!.toNat).filter
          (fun d => !({ k with resolved := (k.resolved.pop.push x).push INVALID } : Kitten).isCore
            d.toNat) = D
        have hDsub : D.Sublist (antL k0.klauses x.toNat) := by
          rw [← hD, ← hants]; exact List.filter_sublist
        have hDm : ∀ d ∈ D, IsCl true k0.klauses d.toNat ∧ d.toNat < x.toNat := fun d hd => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (hDsub.subset hd)
          exact hA rfl _ hxc hl0 j (List.mem_range.mp hj)
        have hxlt := har.ref_lt _ hxc
        have hDI : ∀ d ∈ D, d ≠ INVALID := fun d hd e => by
          have := (hDm d hd).2
          rw [e, toNat_INVALID] at this
          unfold MAX_REF at hxlt; omega
        have htop' : (((k.resolved.pop.push x).push INVALID) ++ D.toArray).toList.reverse =
            D.reverse ++ INVALID :: x :: L := by
          rw [Array.toList_append, List.reverse_append, ← htop]
        refine ⟨⟨⟨A, ((k.resolved.pop.push x).push INVALID) ++ D.toArray, C, by subst ek; rfl⟩, hF, ?_⟩, ?_⟩
        · show SOK true k0.klauses (((k.resolved.pop.push x).push INVALID) ++ D.toArray).toList.reverse
          rw [htop']
          exact SOK_append _ _ (fun d hd => ⟨hDI d (List.mem_reverse.mp hd),
            (hDm d (List.mem_reverse.mp hd)).1⟩) hS'
        · show wt k0.klauses false
            (((k.resolved.pop.push x).push INVALID) ++ D.toArray).toList.reverse < _
          rw [htop', wt_append _ _ _ (fun d hd => hDI d (List.mem_reverse.mp hd)), hwt,
            List.map_reverse, List.sum_reverse]
          have hsum : (D.map fun d => pw k0.klauses d.toNat).sum ≤
              ((antL k0.klauses x.toNat).map fun d =>
                if d.toNat < x.toNat then pw k0.klauses d.toNat else 0).sum := by
            have e : (D.map fun d => pw k0.klauses d.toNat) =
                D.map fun d => if d.toNat < x.toNat then pw k0.klauses d.toNat else 0 :=
              List.map_congr_left fun d hd => by rw [ite_eq_left (hDm d hd).2]
            rw [e]
            exact sublist_sum_le (hDsub.map _)
          have hpw : pw k0.klauses x.toNat = 2 + ((antL k0.klauses x.toNat).map fun d =>
              if d.toNat < x.toNat then pw k0.klauses d.toNat else 0).sum := by
            rw [pw, ite_eq_left hl0]
          simp only [wt, hxI, ↓reduceIte, Bool.false_eq_true, hxI']
          omega
      · rw [ite_eq_left (by simpa using hlearn)]
        refine ⟨⟨⟨A, (k.resolved.pop.push x).push INVALID, C, by subst ek; rfl⟩, hF, ?_⟩, ?_⟩
        · show SOK true k0.klauses ((k.resolved.pop.push x).push INVALID).toList.reverse
          rw [htop]; exact hS'
        · show wt k0.klauses false ((k.resolved.pop.push x).push INVALID).toList.reverse < _
          rw [htop, hwt]
          simp only [wt, hxI, ↓reduceIte, Bool.false_eq_true, hxI']
          omega

/-- A step of the core loop keeps the clause `x0` on the stack or in the core. -/
private theorem core_mem_step {k0 : Kitten} (har : ArenaP true k0.klauses k0.lits) {x0 : UInt32}
    (hx0 : x0 ≠ INVALID) (s : Kitten × UInt32 × UInt64) (hc : coreCont s = true)
    (hI : CI k0.klauses k0 s.1)
    (hm : x0 ∈ s.1.resolved.toList.reverse ∨ (s.1.klauses[x0.toNat + 2]! &&& CORE_FLAG != 0) = true) :
    x0 ∈ (coreBody s hc).1.resolved.toList.reverse ∨
      ((coreBody s hc).1.klauses[x0.toNat + 2]! &&& CORE_FLAG != 0) = true := by
  have hp := har.parse
  obtain ⟨k, o, l⟩ := s
  dsimp only at hI hm ⊢
  obtain ⟨⟨A, R, C, ek⟩, hF, hS⟩ := hI
  have hR : k.resolved.size ≠ 0 := by simpa [coreCont] using hc
  obtain ⟨x, L, hxL⟩ : ∃ x L, k.resolved.toList.reverse = x :: L := by
    cases e : k.resolved.toList.reverse with
    | nil =>
      exfalso; apply hR
      have := congrArg List.length e
      simpa using this
    | cons x L => exact ⟨x, L, rfl⟩
  obtain ⟨hb, hpop⟩ := top_pop hxL
  rw [hxL] at hS hm
  obtain ⟨hS1, _, hS3⟩ := hS
  unfold coreBody
  dsimp only
  rw [hb]
  by_cases hxI : x = INVALID
  · rw [ite_eq_left (by simp [hxI])]
    obtain ⟨d, L', rfl, hd⟩ := hS1 hxI
    obtain ⟨hb2, hpop2⟩ := top_pop hpop
    rw [fst_ite, hb2]
    obtain ⟨_, hdc, _⟩ := hS3
    have hdb := IsCl.bounds hp (hdc hd)
    have hsz := hF.1
    show x0 ∈ k.resolved.pop.pop.toList.reverse ∨
      ((k.klauses.set! (d.toNat + 2) (k.kflags d.toNat ||| CORE_FLAG))[x0.toNat + 2]! &&&
        CORE_FLAG != 0) = true
    rw [hpop2]
    rcases hm with hm | hm
    · rcases List.mem_cons.mp hm with e | hm
      · exact absurd (e.trans hxI) hx0
      · rcases List.mem_cons.mp hm with e | hm
        · right
          subst e
          rw [gs_self _ _ _ (by omega), or_core_core]
          decide
        · exact Or.inl hm
    · right
      rw [gs]
      split
      · rw [or_core_core]; decide
      · exact hm
  · rw [ite_eq_right (by simpa using hxI)]
    by_cases hcore : ({ k with resolved := k.resolved.pop } : Kitten).isCore x.toNat = true
    · rw [ite_eq_left hcore]
      show x0 ∈ k.resolved.pop.toList.reverse ∨ (k.klauses[x0.toNat + 2]! &&& CORE_FLAG != 0) = true
      rw [hpop]
      rcases hm with hm | hm
      · rcases List.mem_cons.mp hm with e | hm
        · right; subst e; exact hcore
        · exact Or.inl hm
      · exact Or.inr hm
    · rw [ite_eq_right hcore]
      by_cases hlearn : ({ k with resolved := (k.resolved.pop.push x).push INVALID } : Kitten).isLearned
          x.toNat = true
      · rw [ite_eq_right (by simpa using hlearn), pushAntecedents_eq]
        show x0 ∈ (((k.resolved.pop.push x).push INVALID) ++ _).toList.reverse ∨
          (k.klauses[x0.toNat + 2]! &&& CORE_FLAG != 0) = true
        rcases hm with hm | hm
        · left
          rw [Array.toList_append, List.reverse_append, top_push, top_push, hpop]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)
        · exact Or.inr hm
      · rw [ite_eq_left (by simpa using hlearn)]
        show x0 ∈ ((k.resolved.pop.push x).push INVALID).toList.reverse ∨
          (k.klauses[x0.toNat + 2]! &&& CORE_FLAG != 0) = true
        rcases hm with hm | hm
        · left
          rw [top_push, top_push, hpop]
          exact List.mem_cons_of_mem _ hm
        · exact Or.inr hm

/-! ### The invariant after the core computation -/

/-- Changing flag words (keeping the learned bit) and the core, and setting status 21, keeps the
  invariant. -/
private theorem kinv_flags {k : Kitten} (hks : KS k) (hw : KW k) (hant : k.antecedents = true)
    (hf : k.outOfResources = false) {A : Array UInt32} (C : Array UInt32)
    (hF : FlagEq true k.klauses A) : KInv { k with klauses := A, core := C, status := 21 } := by
  have hp : Parse true k.klauses 0 (starts true k.klauses 0) := by
    have := hks.arena.parse; rw [hant] at this; exact this
  have hcl : ∀ c, IsClK k c → IsClK { k with klauses := A, core := C, status := 21 } c :=
    fun c hc => by
      have hc' : IsCl true k.klauses c := by rw [← hant]; exact hc
      show IsCl k.antecedents A c
      rw [hant]
      exact (hF.isCl_iff hp c).mpr hc'
  have har : ArenaP k.antecedents A k.lits := by
    have := hks.arena; rw [hant] at this ⊢; exact hF.arena this
  have hwa : WatchP k.antecedents A (wlOf k) := by
    have := hks.watch; rw [hant] at this ⊢; exact hF.watch hp this
  have hun : UnitsP k.antecedents A k.units.toList := by
    have := hks.units; rw [hant] at this ⊢; exact hF.units hp this
  refine ⟨{ hks with
    arena := har, watch := hwa, units := hun
    learned := fun hl c hc => by
      show (A[c + 2]! &&& LEARNED_FLAG != 0) = false
      have hc' : IsClK k c := by
        have : IsCl k.antecedents A c := hc
        show IsCl k.antecedents k.klauses c
        rw [hant] at this ⊢; exact (hF.isCl_iff hp c).mp this
      rw [hF.learned_eq c]
      exact hks.learned hl c hc'
    endOrig := by
      rcases hks.endOrig with e | e
      · exact Or.inl (hcl _ e)
      · exact Or.inr (by rw [e]; exact hF.1.symm)
    inc := by
      rcases hks.inc with e | e
      · exact Or.inl e
      · exact Or.inr (hcl _ e)
    failing := failing_congr hks.failing rfl rfl rfl (fun h => h) (hcl _)
    status := Or.inr (Or.inr (Or.inr rfl))
    status_flag := fun _ => hf }, fun h0 => by simp at h0, fun _ => { hw with
    assigned := fun v hv hv0 => by
      rcases hw.assigned v hv hv0 with e | ⟨e1, r1, r2, r3, r4, r5⟩
      · exact Or.inl e
      · have hr : IsCl true k.klauses k.reasons[v]!.toNat := by rw [← hant]; exact r2
        have e2 := hF.csize_eq hp hr
        have e3 := hF.clit_eq hp hr (i := 0) (by omega)
        refine Or.inr ⟨e1, r1, hcl _ r2, ?_, ?_, ?_⟩
        · show csize A _ = 1; rw [e2]; exact r3
        · show clit A _ 0 / 2 = v; rw [e3]; exact r4
        · show k.values[clit A _ 0]! = 1; rw [e3]; exact r5
    ant := by
      show AntOK k.antecedents A
      have := hw.ant; rw [hant] at this ⊢; exact hF.antOK hp this }⟩

/-! ### The core loop ends -/

private theorem coreBody_empty (k : Kitten) (hc : coreCont ({ k with resolved := #[INVALID] }, 0, 0) = true) :
    coreCont (coreBody ({ k with resolved := #[INVALID] }, 0, 0) hc) = false := by
  unfold coreBody
  simp [coreCont, setCore, INVALID]
  split <;> rfl

private theorem coreStart_cl {k : Kitten} (hks : KS k) (hant : k.antecedents = true)
    (hf : k.outOfResources = false) (hI : k.coreStart ≠ INVALID) :
    IsCl true k.klauses k.coreStart.toNat := by
  rw [← hant]
  unfold coreStart at hI ⊢
  by_cases hi : k.inconsistent = INVALID
  · rw [ite_eq_left (by simp [hi])] at hI ⊢
    rcases hks.failing with e | ⟨_, _, e⟩
    · exact absurd e hI
    · exact e hf
  · rw [ite_eq_right (by simpa using hi)] at hI ⊢
    rcases hks.inc with e | e
    · exact absurd e hi
    · exact e

private theorem core_init {k : Kitten} (hks : KS k) (hant : k.antecedents = true)
    (hf : k.outOfResources = false) (hI : k.coreStart ≠ INVALID) :
    CI k.klauses k ({ k with resolved := k.resolved.push k.coreStart } : Kitten) := by
  refine ⟨⟨k.klauses, k.resolved.push k.coreStart, k.core, rfl⟩, FlagEq.refl _ _, ?_⟩
  show SOK true k.klauses (k.resolved.push k.coreStart).toList.reverse
  rw [top_push, hks.resolved]
  exact ⟨fun e => absurd e hI, fun _ => coreStart_cl hks hant hf hI, trivial⟩

/-- The core loop ends: every step either lowers the weight of the stack or empties it. -/
theorem KInv.accCore {k : Kitten} (h : KInv k) (hs : k.status = 20 ∧ k.antecedents = true) :
    Acc (WhileR coreCont coreBody) ({ k with resolved := k.resolved.push k.coreStart }, 0, 0) := by
  have hks := h.1
  have hf : k.outOfResources = false := hks.status_flag (by rw [hs.1]; decide)
  have hw := h.2.2 hf
  have har : ArenaP true k.klauses k.lits := by have := hks.arena; rw [hs.2] at this; exact this
  have hA : AntOK true k.klauses := by have := hw.ant; rw [hs.2] at this; exact this
  by_cases hI : k.coreStart = INVALID
  · have e : ({ k with resolved := k.resolved.push k.coreStart } : Kitten) =
        { k with resolved := #[INVALID] } := by rw [hI, hks.resolved]; rfl
    rw [e]
    refine ⟨_, fun t ⟨hc, ht⟩ => ?_⟩
    subst ht
    exact ⟨_, fun u ⟨hc', _⟩ => absurd hc' (by rw [coreBody_empty]; decide)⟩
  · exact acc_of_measure _ (fun s => CI k.klauses k s.1)
      (fun s => wt k.klauses false s.1.resolved.toList.reverse)
      (fun s t hI' ⟨hc, ht⟩ => by subst ht; exact core_step har hA s hc hI') _
      (core_init hks hs.2 hf hI)

/-- Computing the clausal core keeps the invariant and sets status 21. -/
theorem KInv.computeClausalCore {k : Kitten} (h : KInv k) (hs : k.status = 20 ∧ k.antecedents = true) :
    KInv (k.computeClausalCore (KInv.accCore h hs)).2.2 ∧
      (k.computeClausalCore (KInv.accCore h hs)).2.2.status = 21 := by
  have hks := h.1
  have hf : k.outOfResources = false := hks.status_flag (by rw [hs.1]; decide)
  have hw := h.2.2 hf
  have har : ArenaP true k.klauses k.lits := by have := hks.arena; rw [hs.2] at this; exact this
  have hA : AntOK true k.klauses := by have := hw.ant; rw [hs.2] at this; exact this
  unfold Kitten.computeClausalCore
  by_cases hI : k.coreStart = INVALID
  · rw [ite_eq_left (by simp [hI])]
    exact ⟨kinv_flags hks hw hs.2 hf k.core (FlagEq.refl _ _), rfl⟩
  · rw [ite_eq_right (by simpa using hI)]
    obtain ⟨hI', hc⟩ := kwhile_inv coreCont coreBody (fun s => CI k.klauses k s.1)
      (fun s hc hI'' => (core_step har hA s hc hI'').1) _ (KInv.accCore h hs) (core_init hks hs.2 hf hI)
    generalize kwhile coreCont coreBody _ (KInv.accCore h hs) = r at hI' hc ⊢
    obtain ⟨k', o, l⟩ := r
    obtain ⟨⟨A, R, C, rfl⟩, hF, _⟩ := hI'
    have hR : R = #[] := by simpa [coreCont] using hc
    subst hR
    have e : ({ { k with klauses := A, resolved := #[], core := C } with status := 21 } : Kitten) =
        { k with klauses := A, core := C, status := 21 } := by rw [← hks.resolved]
    refine ⟨?_, rfl⟩
    show KInv { { k with klauses := A, resolved := #[], core := C } with status := 21 }
    rw [e]
    exact kinv_flags hks hw hs.2 hf C hF

/-- After computing the core, the clause it is computed from (the inconsistent clause or the
  failing clause) is in the core. -/
private theorem KInv.computeClausalCore_core {k : Kitten} (h : KInv k)
    (hs : k.status = 20 ∧ k.antecedents = true) (hI : k.coreStart ≠ INVALID) :
    (k.computeClausalCore (KInv.accCore h hs)).2.2.isCore k.coreStart.toNat = true := by
  have hks := h.1
  have hf : k.outOfResources = false := hks.status_flag (by rw [hs.1]; decide)
  have hw := h.2.2 hf
  have har : ArenaP true k.klauses k.lits := by have := hks.arena; rw [hs.2] at this; exact this
  have hA : AntOK true k.klauses := by have := hw.ant; rw [hs.2] at this; exact this
  unfold Kitten.computeClausalCore
  rw [ite_eq_right (by simpa using hI)]
  obtain ⟨⟨hI', hm⟩, hc⟩ := kwhile_inv coreCont coreBody
    (fun s => CI k.klauses k s.1 ∧ (k.coreStart ∈ s.1.resolved.toList.reverse ∨
      (s.1.klauses[k.coreStart.toNat + 2]! &&& CORE_FLAG != 0) = true))
    (fun s hc hJ => ⟨(core_step har hA s hc hJ.1).1, core_mem_step har hI s hc hJ.1 hJ.2⟩) _
    (KInv.accCore h hs)
    ⟨core_init hks hs.2 hf hI, Or.inl (by rw [top_push]; exact List.mem_cons_self ..)⟩
  generalize kwhile coreCont coreBody _ (KInv.accCore h hs) = r at hI' hm hc ⊢
  obtain ⟨k', o, l⟩ := r
  obtain ⟨⟨A, R, C, rfl⟩, _, _⟩ := hI'
  have hR : R = #[] := by simpa [coreCont] using hc
  subst hR
  rcases hm with hm | hm
  · exact absurd hm (by simp)
  · exact hm

/-! ### The core computed by the loop -/

/-- The three cases of a step of the core loop: a marker (the clause below it goes to the core),
  a clause in the core (dropped) and a clause not in the core (marked, with its antecedents not
  in the core above it if it is learned). -/
private theorem coreBody_cases {k0 : Kitten} (har : ArenaP true k0.klauses k0.lits)
    (s : Kitten × UInt32 × UInt64) (hc : coreCont s = true) (hI : CI k0.klauses k0 s.1) :
    ∃ x L, s.1.resolved.toList.reverse = x :: L ∧
      ((x = INVALID ∧ ∃ d L', L = d :: L' ∧ d ≠ INVALID ∧
          (coreBody s hc).1.resolved.toList.reverse = L' ∧
          (coreBody s hc).1.klauses =
            s.1.klauses.set! (d.toNat + 2) (s.1.klauses[d.toNat + 2]! ||| CORE_FLAG) ∧
          (coreBody s hc).1.core = s.1.core.push d ∧
          (coreBody s hc).2 = if (k0.klauses[d.toNat + 2]! &&& LEARNED_FLAG != 0) = true then
            (s.2.1, s.2.2 + 1) else (s.2.1 + 1, s.2.2)) ∨
       (x ≠ INVALID ∧ (s.1.klauses[x.toNat + 2]! &&& CORE_FLAG != 0) = true ∧
          (coreBody s hc).1.resolved.toList.reverse = L ∧ (coreBody s hc).1.klauses = s.1.klauses ∧
          (coreBody s hc).1.core = s.1.core ∧ (coreBody s hc).2 = s.2) ∨
       (x ≠ INVALID ∧ (s.1.klauses[x.toNat + 2]! &&& CORE_FLAG != 0) = false ∧
          (coreBody s hc).1.resolved.toList.reverse =
            (if (k0.klauses[x.toNat + 2]! &&& LEARNED_FLAG != 0) = true then
              ((antL k0.klauses x.toNat).filter
                fun y => !(s.1.klauses[y.toNat + 2]! &&& CORE_FLAG != 0)).reverse
              else []) ++ INVALID :: x :: L ∧
          (coreBody s hc).1.klauses = s.1.klauses ∧ (coreBody s hc).1.core = s.1.core ∧
          (coreBody s hc).2 = s.2)) := by
  have hp := har.parse
  obtain ⟨k, o, l⟩ := s
  dsimp only at hI ⊢
  obtain ⟨⟨A, R, C, ek⟩, hF, hS⟩ := hI
  have hR : k.resolved.size ≠ 0 := by simpa [coreCont] using hc
  obtain ⟨x, L, hxL⟩ : ∃ x L, k.resolved.toList.reverse = x :: L := by
    cases e : k.resolved.toList.reverse with
    | nil =>
      exfalso; apply hR
      have := congrArg List.length e
      simpa using this
    | cons x L => exact ⟨x, L, rfl⟩
  obtain ⟨hb, hpop⟩ := top_pop hxL
  rw [hxL] at hS
  obtain ⟨hS1, hS2, hS3⟩ := hS
  refine ⟨x, L, hxL, ?_⟩
  unfold coreBody
  dsimp only
  rw [hb]
  by_cases hxI : x = INVALID
  · left
    rw [ite_eq_left (by simp [hxI])]
    obtain ⟨d, L', rfl, hd⟩ := hS1 hxI
    obtain ⟨hb2, hpop2⟩ := top_pop hpop
    rw [hb2]
    obtain ⟨_, hdc, _⟩ := hS3
    have hdb := IsCl.bounds hp (hdc hd)
    have hsz := hF.1
    have hl : ((k.klauses.set! (d.toNat + 2) (k.klauses[d.toNat + 2]! ||| CORE_FLAG))[d.toNat + 2]! &&&
        LEARNED_FLAG != 0) = (k0.klauses[d.toNat + 2]! &&& LEARNED_FLAG != 0) := by
      rw [gs_self _ _ _ (by omega), or_core_learned, hF.learned_eq]
    refine ⟨hxI, d, L', rfl, hd, ?_⟩
    by_cases hL : (k0.klauses[d.toNat + 2]! &&& LEARNED_FLAG != 0) = true
    · rw [ite_eq_left hL, ite_eq_left (by rw [← hL, ← hl]; rfl)]
      exact ⟨hpop2, rfl, rfl, rfl⟩
    · rw [ite_eq_right hL, ite_eq_right (by rw [← hl] at hL; exact hL)]
      exact ⟨hpop2, rfl, rfl, rfl⟩
  · right
    rw [ite_eq_right (by simpa using hxI)]
    have hxc := hS2 hxI
    by_cases hcore : ({ k with resolved := k.resolved.pop } : Kitten).isCore x.toNat = true
    · left
      rw [ite_eq_left hcore]
      exact ⟨hxI, hcore, hpop, rfl, rfl, rfl⟩
    · right
      rw [ite_eq_right hcore]
      have hcore' : (k.klauses[x.toNat + 2]! &&& CORE_FLAG != 0) = false :=
        Bool.eq_false_iff.mpr hcore
      have htop : ((k.resolved.pop.push x).push INVALID).toList.reverse = INVALID :: x :: L := by
        rw [top_push, top_push, hpop]
      have hl0 : ({ k with resolved := (k.resolved.pop.push x).push INVALID } : Kitten).isLearned
          x.toNat = (k0.klauses[x.toNat + 2]! &&& LEARNED_FLAG != 0) := by
        unfold isLearned kflags
        dsimp only
        rw [hF.learned_eq]
      refine ⟨hxI, hcore', ?_⟩
      by_cases hlearn : (k0.klauses[x.toNat + 2]! &&& LEARNED_FLAG != 0) = true
      · rw [ite_eq_right (by rw [hl0, hlearn]; decide), pushAntecedents_eq, ite_eq_left hlearn]
        dsimp only [kaux]
        have hants : antR k.klauses x.toNat 0 k.klauses[x.toNat]!.toNat = antL k0.klauses x.toNat := by
          unfold antR antL
          rw [hF.aux_eq hp hxc, hF.csize_eq hp hxc, Nat.sub_zero, ← List.range_eq_range']
          apply List.map_congr_left
          intro j hj
          exact hF.ant_eq hp hxc rfl hlearn (List.mem_range.mp hj)
        refine ⟨?_, rfl, rfl, rfl⟩
        rw [Array.toList_append, List.reverse_append, htop, hants]
        rfl
      · rw [ite_eq_left (by rw [hl0]; simpa using hlearn), ite_eq_right hlearn, htop]
        exact ⟨rfl, rfl, rfl, rfl⟩

private theorem SOK_mem {ant : Bool} {A : Array UInt32} : ∀ {S : List UInt32}, SOK ant A S →
    ∀ y ∈ S, y ≠ INVALID → IsCl ant A y.toNat
  | [], _, _, hy, _ => absurd hy List.not_mem_nil
  | _ :: _, ⟨_, h2, h3⟩, y, hy, hyI => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h2 hyI
    · exact SOK_mem h3 y hy hyI

private theorem SOK_marker {ant : Bool} {A : Array UInt32} : ∀ {pre post : List UInt32} {d : UInt32},
    SOK ant A (pre ++ INVALID :: d :: post) → d ≠ INVALID ∧ IsCl ant A d.toNat
  | [], _, _, ⟨h1, _, h3⟩ => by
    obtain ⟨d', L', e, hd⟩ := h1 rfl
    simp only [List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hd, h3.2.1 hd⟩
  | _ :: _, _, _, ⟨_, _, h3⟩ => SOK_marker h3

private theorem mem_map_toNat {C : List UInt32} {y : UInt32} :
    y.toNat ∈ C.map (·.toNat) ↔ y ∈ C := by
  constructor
  · intro h
    obtain ⟨z, hz, e⟩ := List.mem_map.mp h
    rw [UInt32.toNat_inj.mp e] at hz
    exact hz
  · intro h
    exact List.mem_map_of_mem h

/-- A marker on the stack `E ++ INVALID :: x :: L` (no marker in `E`) is the one above `x` or a
  marker in `L`. -/
private theorem split_marker {E L pre post : List UInt32} {x d : UInt32}
    (hE : ∀ y ∈ E, y ≠ INVALID) (hx : x ≠ INVALID)
    (h : E ++ INVALID :: x :: L = pre ++ INVALID :: d :: post) :
    (pre = E ∧ d = x) ∨ ∃ pre', pre = E ++ INVALID :: x :: pre' ∧ L = pre' ++ INVALID :: d :: post := by
  induction E generalizing pre with
  | nil =>
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact Or.inl ⟨rfl, h.2.1.symm⟩
    | cons p pre =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨hp, h⟩ := h
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        exact absurd h.1 hx
      | cons q pre =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨hq, h⟩ := h
        subst hp; subst hq
        exact Or.inr ⟨pre, rfl, h⟩
  | cons e E ih =>
    cases pre with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd h.1 (hE e (List.mem_cons_self ..))
    | cons p pre =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨hp, h⟩ := h
      subst hp
      rcases ih (fun y hy => hE y (List.mem_cons_of_mem _ hy)) h with ⟨h1, h2⟩ | ⟨pre', h1, h2⟩
      · exact Or.inl ⟨by rw [h1], h2⟩
      · exact Or.inr ⟨pre', by rw [h1]; rfl, h2⟩

/-- The clause `c` is the start clause or an antecedent of a learned clause. -/
private def SrcP (k0 : Kitten) (c : Nat) : Prop :=
  c = k0.coreStart.toNat ∨ ∃ d, IsCl true k0.klauses d ∧
    (k0.klauses[d + 2]! &&& LEARNED_FLAG != 0) = true ∧ ∃ j, j < k0.klauses[d]!.toNat ∧
      k0.klauses[d + 3 + csize k0.klauses d + j]!.toNat = c

/-- The invariant of the core loop on the core from the kitten `k0` without core clauses: the
  entries `C` pushed to the core are distinct clauses, exactly the clauses with the core bit, the
  start clause or antecedents of learned clauses, and closed under the antecedents of learned
  clauses; the clause below a marker is not in the core, the clauses above it are earlier, and
  its antecedents are in the core or above it; the start clause is on the stack or in the core;
  the counters count the original and learned clauses of `C`. -/
private structure DI (k0 : Kitten) (C : List UInt32) (s : Kitten × UInt32 × UInt64) : Prop where
  ci : CI k0.klauses k0 s.1
  core : s.1.core = k0.core ++ C.toArray
  flag : ∀ c, IsCl true k0.klauses c →
    ((s.1.klauses[c + 2]! &&& CORE_FLAG != 0) = true ↔ c ∈ C.map (·.toNat))
  nodup : (C.map (·.toNat)).Nodup
  cl : ∀ c ∈ C.map (·.toNat), IsCl true k0.klauses c
  src : ∀ y, (y ∈ C ∨ (y ∈ s.1.resolved.toList.reverse ∧ y ≠ INVALID)) → SrcP k0 y.toNat
  closed : ∀ c ∈ C.map (·.toNat), (k0.klauses[c + 2]! &&& LEARNED_FLAG != 0) = true →
    ∀ j, j < k0.klauses[c]!.toNat →
      k0.klauses[c + 3 + csize k0.klauses c + j]!.toNat ∈ C.map (·.toNat)
  marks : ∀ pre d post, s.1.resolved.toList.reverse = pre ++ INVALID :: d :: post →
    d.toNat ∉ C.map (·.toNat) ∧ (∀ y ∈ pre, y ≠ INVALID → y.toNat < d.toNat) ∧
    ((k0.klauses[d.toNat + 2]! &&& LEARNED_FLAG != 0) = true →
      ∀ j, j < k0.klauses[d.toNat]!.toNat →
        k0.klauses[d.toNat + 3 + csize k0.klauses d.toNat + j]!.toNat ∈ C.map (·.toNat) ∨
        k0.klauses[d.toNat + 3 + csize k0.klauses d.toNat + j]!.toNat ∈ pre.map (·.toNat))
  start : k0.coreStart ∈ s.1.resolved.toList.reverse ∨ k0.coreStart ∈ C
  orig : s.2.1.toNat = ((C.map (·.toNat)).filter
    fun c => !(k0.klauses[c + 2]! &&& LEARNED_FLAG != 0)).length % 2 ^ 32
  lrn : s.2.2.toNat = ((C.map (·.toNat)).filter
    fun c => (k0.klauses[c + 2]! &&& LEARNED_FLAG != 0)).length % 2 ^ 64

/-- A marker: the clause below it goes to the core. -/
private theorem di_marker {k0 : Kitten} (har : ArenaP true k0.klauses k0.lits)
    (hA : AntOK true k0.klauses) (hcs : k0.coreStart ≠ INVALID) (s : Kitten × UInt32 × UInt64)
    (hc : coreCont s = true) {C : List UInt32} (hD : DI k0 C s) {d : UInt32} {L' : List UInt32}
    (hxL : s.1.resolved.toList.reverse = INVALID :: d :: L') (hd : d ≠ INVALID)
    (eS : (coreBody s hc).1.resolved.toList.reverse = L')
    (eA : (coreBody s hc).1.klauses =
      s.1.klauses.set! (d.toNat + 2) (s.1.klauses[d.toNat + 2]! ||| CORE_FLAG))
    (eC : (coreBody s hc).1.core = s.1.core.push d)
    (e2 : (coreBody s hc).2 = if (k0.klauses[d.toNat + 2]! &&& LEARNED_FLAG != 0) = true then
      (s.2.1, s.2.2 + 1) else (s.2.1 + 1, s.2.2)) :
    DI k0 (C ++ [d]) (coreBody s hc) := by
  have hp := har.parse
  have hci' := (core_step har hA s hc hD.ci).1
  have hS := hD.ci.stack
  rw [hxL] at hS
  have hdc : IsCl true k0.klauses d.toNat := SOK_mem hS d (by simp) hd
  have hdb := IsCl.bounds hp hdc
  have hsz := hD.ci.flags.1
  obtain ⟨hdn, -, hdants⟩ := hD.marks [] d L' (by rw [hxL]; rfl)
  have hlt : ∀ a, IsCl true k0.klauses a → a ≠ INVALID.toNat := fun a ha => by
    have := har.ref_lt a ha; rw [toNat_INVALID]; unfold MAX_REF at this; omega
  have hmap : (C ++ [d]).map (·.toNat) = C.map (·.toNat) ++ [d.toNat] := by simp
  refine ⟨hci', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eC, hD.core]; simp
  · intro c hc'
    rw [eA, gs, hmap]
    split
    · rename_i h
      have e : c = d.toNat := by omega
      subst e
      rw [or_core_core]
      exact ⟨fun _ => List.mem_append_right _ (List.mem_singleton_self _), fun _ => by decide⟩
    · rename_i h
      have hne : c ≠ d.toNat := fun e => h ⟨by rw [e], by omega⟩
      rw [hD.flag c hc', List.mem_append, List.mem_singleton]
      exact ⟨fun h' => Or.inl h', fun h' => h'.elim id fun e => absurd e hne⟩
  · rw [hmap, List.nodup_append]
    exact ⟨hD.nodup, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun a ha b hb e => by
      simp at hb; subst hb; subst e; exact hdn ha⟩
  · intro c hc'
    rw [hmap, List.mem_append, List.mem_singleton] at hc'
    rcases hc' with hc' | rfl
    · exact hD.cl c hc'
    · exact hdc
  · intro y hy
    rcases hy with hy | ⟨hy, hyI⟩
    · rcases List.mem_append.mp hy with hy | hy
      · exact hD.src y (Or.inl hy)
      · rw [List.mem_singleton] at hy
        subst hy
        exact hD.src _ (Or.inr ⟨by rw [hxL]; simp, hd⟩)
    · rw [eS] at hy
      exact hD.src y (Or.inr ⟨by rw [hxL]; simp [hy], hyI⟩)
  · intro c hc' hl j hj
    rw [hmap, List.mem_append, List.mem_singleton] at hc' ⊢
    rcases hc' with hc' | rfl
    · exact Or.inl (hD.closed c hc' hl j hj)
    · rcases hdants hl j hj with h | h
      · exact Or.inl h
      · exact absurd h List.not_mem_nil
  · intro pre d' post e
    rw [eS] at e
    obtain ⟨h1, h2, h3⟩ := hD.marks (INVALID :: d :: pre) d' post (by rw [hxL, e]; rfl)
    have hdd : d.toNat < d'.toNat := h2 d (by simp) hd
    have hS' := hD.ci.stack
    rw [hxL, e] at hS'
    have hd'c : IsCl true k0.klauses d'.toNat := (SOK_marker (pre := INVALID :: d :: pre) hS').2
    rw [hmap]
    refine ⟨fun h => ?_, fun y hy hyI => h2 y (by simp [hy]) hyI, fun hl j hj => ?_⟩
    · rcases List.mem_append.mp h with h | h
      · exact h1 h
      · rw [List.mem_singleton] at h; omega
    · rcases h3 hl j hj with h | h
      · exact Or.inl (List.mem_append_left _ h)
      · simp only [List.map_cons, List.mem_cons] at h
        rcases h with h | h | h
        · exact absurd h (hlt _ (hA rfl _ hd'c hl j hj).1)
        · exact Or.inl (List.mem_append_right _ (by rw [h]; exact List.mem_singleton_self _))
        · exact Or.inr h
  · rcases hD.start with h | h
    · rw [hxL] at h
      rcases List.mem_cons.mp h with h | h
      · exact absurd h hcs
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr (by rw [h]; simp)
        · exact Or.inl (by rw [eS]; exact h)
    · exact Or.inr (List.mem_append_left _ h)
  · have h1 := hD.orig
    rw [e2, hmap, List.filter_append, List.length_append]
    by_cases hL : (k0.klauses[d.toNat + 2]! &&& LEARNED_FLAG != 0) = true
    · rw [ite_eq_left hL]
      simp [hL]
      exact h1
    · rw [ite_eq_right hL]
      simp [hL, UInt32.toNat_add]
      omega
  · have h1 := hD.lrn
    rw [e2, hmap, List.filter_append, List.length_append]
    by_cases hL : (k0.klauses[d.toNat + 2]! &&& LEARNED_FLAG != 0) = true
    · rw [ite_eq_left hL]
      simp [hL, UInt64.toNat_add]
      omega
    · rw [ite_eq_right hL]
      simp [hL]
      exact h1

/-- A clause in the core: it is dropped from the stack. -/
private theorem di_drop {k0 : Kitten} (har : ArenaP true k0.klauses k0.lits)
    (hA : AntOK true k0.klauses) (s : Kitten × UInt32 × UInt64)
    (hc : coreCont s = true) {C : List UInt32} (hD : DI k0 C s) {x : UInt32} {L : List UInt32}
    (hxL : s.1.resolved.toList.reverse = x :: L) (hxI : x ≠ INVALID)
    (hcore : (s.1.klauses[x.toNat + 2]! &&& CORE_FLAG != 0) = true)
    (eS : (coreBody s hc).1.resolved.toList.reverse = L) (eA : (coreBody s hc).1.klauses = s.1.klauses)
    (eC : (coreBody s hc).1.core = s.1.core) (e2 : (coreBody s hc).2 = s.2) :
    DI k0 C (coreBody s hc) := by
  have hS := hD.ci.stack
  rw [hxL] at hS
  have hxc : IsCl true k0.klauses x.toNat := SOK_mem hS x (List.mem_cons_self ..) hxI
  have hxC : x.toNat ∈ C.map (·.toNat) := (hD.flag _ hxc).mp hcore
  refine ⟨(core_step har hA s hc hD.ci).1, by rw [eC]; exact hD.core, by rw [eA]; exact hD.flag,
    hD.nodup, hD.cl, fun y hy => ?_, hD.closed, fun pre d post e => ?_, ?_, by rw [e2]; exact hD.orig,
    by rw [e2]; exact hD.lrn⟩
  · rcases hy with hy | ⟨hy, hyI⟩
    · exact hD.src y (Or.inl hy)
    · rw [eS] at hy
      exact hD.src y (Or.inr ⟨by rw [hxL]; exact List.mem_cons_of_mem _ hy, hyI⟩)
  · rw [eS] at e
    obtain ⟨h1, h2, h3⟩ := hD.marks (x :: pre) d post (by rw [hxL, e]; rfl)
    refine ⟨h1, fun y hy hyI => h2 y (List.mem_cons_of_mem _ hy) hyI, fun hl j hj => ?_⟩
    rcases h3 hl j hj with h | h
    · exact Or.inl h
    · simp only [List.map_cons, List.mem_cons] at h
      rcases h with h | h
      · exact Or.inl (by rw [h]; exact hxC)
      · exact Or.inr h
  · rcases hD.start with h | h
    · rw [hxL] at h
      rcases List.mem_cons.mp h with h | h
      · exact Or.inr (by rw [h]; exact mem_map_toNat.mp hxC)
      · exact Or.inl (by rw [eS]; exact h)
    · exact Or.inr h

/-- A clause not in the core: it is marked, with its antecedents not in the core above it. -/
private theorem di_expand {k0 : Kitten} (har : ArenaP true k0.klauses k0.lits)
    (hA : AntOK true k0.klauses) (s : Kitten × UInt32 × UInt64)
    (hc : coreCont s = true) {C : List UInt32} (hD : DI k0 C s) {x : UInt32} {L E : List UInt32}
    (hxL : s.1.resolved.toList.reverse = x :: L) (hxI : x ≠ INVALID)
    (hcore : (s.1.klauses[x.toNat + 2]! &&& CORE_FLAG != 0) = false)
    (hE : (if (k0.klauses[x.toNat + 2]! &&& LEARNED_FLAG != 0) = true then
        ((antL k0.klauses x.toNat).filter
          fun y => !(s.1.klauses[y.toNat + 2]! &&& CORE_FLAG != 0)).reverse else []) = E)
    (eS : (coreBody s hc).1.resolved.toList.reverse = E ++ INVALID :: x :: L)
    (eA : (coreBody s hc).1.klauses = s.1.klauses)
    (eC : (coreBody s hc).1.core = s.1.core) (e2 : (coreBody s hc).2 = s.2) :
    DI k0 C (coreBody s hc) := by
  have hS := hD.ci.stack
  rw [hxL] at hS
  have hxc : IsCl true k0.klauses x.toNat := SOK_mem hS x (List.mem_cons_self ..) hxI
  have hxC : x.toNat ∉ C.map (·.toNat) := fun h => by
    rw [(hD.flag _ hxc).mpr h] at hcore; exact absurd hcore (by decide)
  have hEm : ∀ y ∈ E, (k0.klauses[x.toNat + 2]! &&& LEARNED_FLAG != 0) = true ∧
      ∃ j, j < k0.klauses[x.toNat]!.toNat ∧ k0.klauses[x.toNat + 3 + csize k0.klauses x.toNat + j]! = y := by
    intro y hy
    rw [← hE] at hy
    by_cases hl : (k0.klauses[x.toNat + 2]! &&& LEARNED_FLAG != 0) = true
    · rw [ite_eq_left hl] at hy
      obtain ⟨j, hj, e⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_reverse.mp hy)).1
      exact ⟨hl, j, List.mem_range.mp hj, e⟩
    · rw [ite_eq_right hl] at hy
      exact absurd hy List.not_mem_nil
  have hEa : ∀ y ∈ E, IsCl true k0.klauses y.toNat ∧ y.toNat < x.toNat := fun y hy => by
    obtain ⟨hl, j, hj, rfl⟩ := hEm y hy
    exact hA rfl _ hxc hl j hj
  have hEI : ∀ y ∈ E, y ≠ INVALID := fun y hy e => by
    have := (hEa y hy).2
    have := har.ref_lt _ hxc
    rw [e, toNat_INVALID] at *
    unfold MAX_REF at *; omega
  refine ⟨(core_step har hA s hc hD.ci).1, by rw [eC]; exact hD.core, by rw [eA]; exact hD.flag,
    hD.nodup, hD.cl, fun y hy => ?_, hD.closed, fun pre d post e => ?_, ?_, by rw [e2]; exact hD.orig,
    by rw [e2]; exact hD.lrn⟩
  · rcases hy with hy | ⟨hy, hyI⟩
    · exact hD.src y (Or.inl hy)
    · rw [eS] at hy
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨hl, j, hj, rfl⟩ := hEm y hy
        exact Or.inr ⟨x.toNat, hxc, hl, j, hj, rfl⟩
      · rcases List.mem_cons.mp hy with h | hy
        · exact absurd h hyI
        · exact hD.src y (Or.inr ⟨by rw [hxL]; exact hy, hyI⟩)
  · rw [eS] at e
    rcases split_marker hEI hxI e with ⟨rfl, rfl⟩ | ⟨pre', rfl, eL⟩
    · refine ⟨hxC, fun y hy _ => (hEa y hy).2, fun hl j hj => ?_⟩
      by_cases ha : k0.klauses[d.toNat + 3 + csize k0.klauses d.toNat + j]!.toNat ∈ C.map (·.toNat)
      · exact Or.inl ha
      · right
        have hac := (hA rfl _ hxc hl j hj).1
        have hb : (s.1.klauses[(k0.klauses[d.toNat + 3 + csize k0.klauses d.toNat + j]!).toNat + 2]! &&&
            CORE_FLAG != 0) = false := by
          cases e' : (s.1.klauses[(k0.klauses[d.toNat + 3 + csize k0.klauses d.toNat + j]!).toNat + 2]! &&&
            CORE_FLAG != 0)
          · rfl
          · exact absurd ((hD.flag _ hac).mp e') ha
        refine List.mem_map_of_mem ?_
        rw [← hE, ite_eq_left hl]
        refine List.mem_reverse.mpr (List.mem_filter.mpr ⟨?_, by rw [hb]; rfl⟩)
        exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := hD.marks (x :: pre') d post (by rw [hxL, eL]; rfl)
      have hxd : x.toNat < d.toNat := h2 x (List.mem_cons_self ..) hxI
      refine ⟨h1, fun y hy hyI => ?_, fun hl j hj => ?_⟩
      · rcases List.mem_append.mp hy with hy | hy
        · have := (hEa y hy).2; omega
        · rcases List.mem_cons.mp hy with h | hy
          · exact absurd h hyI
          · exact h2 y hy hyI
      · rcases h3 hl j hj with h | h
        · exact Or.inl h
        · right
          rw [List.map_append]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  · rcases hD.start with h | h
    · rw [hxL] at h
      exact Or.inl (by rw [eS]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
    · exact Or.inr h

private theorem di_step {k0 : Kitten} (har : ArenaP true k0.klauses k0.lits)
    (hA : AntOK true k0.klauses) (hcs : k0.coreStart ≠ INVALID) (s : Kitten × UInt32 × UInt64)
    (hc : coreCont s = true) {C : List UInt32} (hD : DI k0 C s) : ∃ C', DI k0 C' (coreBody s hc) := by
  obtain ⟨x, L, hxL, hcase⟩ := coreBody_cases har s hc hD.ci
  rcases hcase with ⟨hxI, d, L', rfl, hd, eS, eA, eC, e2⟩ | ⟨hxI, hcore, eS, eA, eC, e2⟩ |
      ⟨hxI, hcore, eS, eA, eC, e2⟩
  · subst hxI
    exact ⟨_, di_marker har hA hcs s hc hD hxL hd eS eA eC e2⟩
  · exact ⟨C, di_drop har hA s hc hD hxL hxI hcore eS eA eC e2⟩
  · exact ⟨C, di_expand har hA s hc hD hxL hxI hcore rfl eS eA eC e2⟩

private theorem di_init {k : Kitten} (hks : KS k) (hant : k.antecedents = true)
    (hf : k.outOfResources = false) (hI : k.coreStart ≠ INVALID)
    (hnc : ∀ c, IsCl true k.klauses c → (k.klauses[c + 2]! &&& CORE_FLAG != 0) = false) :
    DI k [] (({ k with resolved := k.resolved.push k.coreStart } : Kitten), 0, 0) where
  ci := core_init hks hant hf hI
  core := by simp
  flag c hc := by
    show (k.klauses[c + 2]! &&& CORE_FLAG != 0) = true ↔ _
    rw [hnc c hc]; simp
  nodup := List.nodup_nil
  cl _ hc := absurd hc List.not_mem_nil
  src y hy := by
    rcases hy with hy | ⟨hy, _⟩
    · exact absurd hy List.not_mem_nil
    · have e : (k.resolved.push k.coreStart).toList.reverse = [k.coreStart] := by
        rw [top_push, hks.resolved]; rfl
      have hy' : y ∈ (k.resolved.push k.coreStart).toList.reverse := hy
      rw [e, List.mem_singleton] at hy'
      rw [hy']; exact Or.inl rfl
  closed _ hc := absurd hc List.not_mem_nil
  marks pre d post e := by
    exfalso
    have e' : (k.resolved.push k.coreStart).toList.reverse = [k.coreStart] := by
      rw [top_push, hks.resolved]; rfl
    have e'' : [k.coreStart] = pre ++ INVALID :: d :: post := e'.symm.trans e
    have := congrArg List.length e''
    simp at this
    omega
  start := Or.inl (by
    show k.coreStart ∈ (k.resolved.push k.coreStart).toList.reverse
    rw [top_push]; exact List.mem_cons_self ..)
  orig := rfl
  lrn := rfl

/-- The core loop from a state without core clauses (with antecedents tracked): the arena changes
  in the core bits of flag words only, and the entries `C` pushed to the core are distinct
  clauses, exactly the clauses with the core bit, include the start clause, are closed under the
  antecedents of learned clauses and are the start clause or antecedents of learned clauses; the
  counters are the numbers of original and learned clauses in `C` (modulo the word size). -/
theorem KInv.computeClausalCore_spec {k : Kitten} (h : KInv k)
    (hs : k.status = 20 ∧ k.antecedents = true)
    (hnc : ∀ c, IsCl true k.klauses c → (k.klauses[c + 2]! &&& CORE_FLAG != 0) = false)
    (hacc : Acc (WhileR coreCont coreBody) ({ k with resolved := k.resolved.push k.coreStart }, 0, 0)) :
    ∃ (A : Array UInt32) (C : List UInt32),
      (k.computeClausalCore hacc).2.2 = { k with klauses := A, core := k.core ++ C.toArray, status := 21 } ∧
      A.size = k.klauses.size ∧
      (∀ i, (∀ c, IsCl true k.klauses c → i ≠ c + 2) → A[i]! = k.klauses[i]!) ∧
      (∀ c, IsCl true k.klauses c → ∀ i, c ≤ i → i < nextK true k.klauses c → i ≠ c + 2 →
        A[i]! = k.klauses[i]!) ∧
      (∀ c, A[c + 2]! &&& LEARNED_FLAG = k.klauses[c + 2]! &&& LEARNED_FLAG) ∧
      starts true A 0 = starts true k.klauses 0 ∧
      (C.map (·.toNat)).Nodup ∧
      (∀ c ∈ C.map (·.toNat), IsCl true k.klauses c) ∧
      (∀ c, IsCl true k.klauses c → ((A[c + 2]! &&& CORE_FLAG != 0) = true ↔ c ∈ C.map (·.toNat))) ∧
      (k.coreStart ≠ INVALID → k.coreStart ∈ C) ∧
      (∀ c ∈ C.map (·.toNat), c = k.coreStart.toNat ∨ ∃ d, IsCl true k.klauses d ∧
        (k.klauses[d + 2]! &&& LEARNED_FLAG != 0) = true ∧ ∃ j, j < k.klauses[d]!.toNat ∧
          k.klauses[d + 3 + csize k.klauses d + j]!.toNat = c) ∧
      (∀ c ∈ C.map (·.toNat), (k.klauses[c + 2]! &&& LEARNED_FLAG != 0) = true →
        ∀ j, j < k.klauses[c]!.toNat →
          k.klauses[c + 3 + csize k.klauses c + j]!.toNat ∈ C.map (·.toNat)) ∧
      (k.computeClausalCore hacc).1.toNat = ((C.map (·.toNat)).filter
        fun c => !(k.klauses[c + 2]! &&& LEARNED_FLAG != 0)).length % 2 ^ 32 ∧
      (k.computeClausalCore hacc).2.1.toNat = ((C.map (·.toNat)).filter
        fun c => (k.klauses[c + 2]! &&& LEARNED_FLAG != 0)).length % 2 ^ 64 := by
  have hks := h.1
  have hf : k.outOfResources = false := hks.status_flag (by rw [hs.1]; decide)
  have hw := h.2.2 hf
  have har : ArenaP true k.klauses k.lits := by have := hks.arena; rw [hs.2] at this; exact this
  have hA : AntOK true k.klauses := by have := hw.ant; rw [hs.2] at this; exact this
  have hp := har.parse
  have arena : ∀ A, FlagEq true k.klauses A →
      A.size = k.klauses.size ∧
      (∀ i, (∀ c, IsCl true k.klauses c → i ≠ c + 2) → A[i]! = k.klauses[i]!) ∧
      (∀ c, IsCl true k.klauses c → ∀ i, c ≤ i → i < nextK true k.klauses c → i ≠ c + 2 →
        A[i]! = k.klauses[i]!) ∧
      (∀ c, A[c + 2]! &&& LEARNED_FLAG = k.klauses[c + 2]! &&& LEARNED_FLAG) ∧
      starts true A 0 = starts true k.klauses 0 := fun A hF =>
    ⟨hF.1, fun i hi => by
      rcases hF.2 i with e | ⟨⟨c, hc, e⟩, _⟩
      · exact e
      · exact absurd e (hi c hc),
     fun _ hc _ h1 h2 h3 => hF.get_eq hp hc h1 h2 h3, hF.learned_eq, hF.starts_eq hp⟩
  unfold Kitten.computeClausalCore
  by_cases hI : k.coreStart = INVALID
  · rw [ite_eq_left (by simp [hI])]
    obtain ⟨a1, a2, a3, a4, a5⟩ := arena k.klauses (FlagEq.refl _ _)
    refine ⟨k.klauses, [], by simp, a1, a2, a3, a4, a5, List.nodup_nil,
      fun _ hc => absurd hc List.not_mem_nil, fun c hc => by rw [hnc c hc]; simp,
      fun hne => absurd hI hne, fun _ hc => absurd hc List.not_mem_nil,
      fun _ hc => absurd hc List.not_mem_nil, rfl, rfl⟩
  · rw [ite_eq_right (by simpa using hI)]
    obtain ⟨⟨C, hD⟩, hc⟩ := kwhile_inv coreCont coreBody (fun s => ∃ C, DI k C s)
      (fun s hc ⟨_, hD⟩ => di_step har hA hI s hc hD) _ hacc ⟨[], di_init hks hs.2 hf hI hnc⟩
    generalize kwhile coreCont coreBody _ hacc = r at hD hc ⊢
    obtain ⟨k', o, l⟩ := r
    have hR : k'.resolved = #[] := by simpa [coreCont] using hc
    have hcore := hD.core
    have hflag := hD.flag
    have hstart := hD.start
    have hsrc := hD.src
    have horig := hD.orig
    have hlrn := hD.lrn
    obtain ⟨⟨A, R, Cr, rfl⟩, hF, _⟩ := hD.ci
    have hR' : R = #[] := hR
    subst hR'
    have hCr : Cr = k.core ++ C.toArray := hcore
    subst hCr
    obtain ⟨a1, a2, a3, a4, a5⟩ := arena A hF
    refine ⟨A, C, ?_, a1, a2, a3, a4, a5, hD.nodup, hD.cl, hflag, fun hne => ?_,
      fun c hc => ?_, hD.closed, horig, hlrn⟩
    · show ({ { k with klauses := A, resolved := #[], core := k.core ++ C.toArray } with
        status := 21 } : Kitten) = _
      rw [← hks.resolved]
    · rcases hstart with h' | h'
      · exact absurd h' (by simp)
      · exact h'
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
      exact hsrc y (Or.inl hy)

end Kitten
end LeanKissat
