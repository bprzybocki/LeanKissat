import LeanKissat.Proofs.KittenDecide

/-!
# Kitten proofs: the clausal core

The loop of `kitten_compute_clausal_core` ends, and computing the core keeps the invariant
`KInv`.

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

end Kitten
end LeanKissat
