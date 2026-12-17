import LeanKissat.Proofs.CongSem

/-!
# Congruence closure: the semantics of simplifying and rewriting gates

Under an assignment `β` that agrees with the assigned values of the solver (`Agree`), and for a
rewrite of `src` into `dst` with `litVal β src = litVal β dst`, the literal loops of
`simplify_and_gate`, `rewrite_and_gate`, `simplify_xor_gate`, `rewrite_xor_gate`,
`simplify_ite_gate` and `rewrite_ite_gate` (congruence.c) produce gates with the same output, and
sorting and normalizing the right-hand side of a gate keeps its output.
-/

namespace LeanKissat
namespace Closure
open Solver

/-- `β` agrees with the assigned values of `s`. -/
def Agree (s : Solver) (β : Nat → Bool) : Prop :=
  ∀ l : Lit, (vTrue (s.value l) = true → litVal β l = true) ∧ (vFalse (s.value l) = true → litVal β l = false)

/-- A literal fits in 31 bits (every literal of the solver does). -/
def Small (l : Lit) : Prop := l.toNat < 2 ^ 31

namespace GateSemProof

theorem small_ne {x : Lit} (h : Small x) : x ≠ INVALID_LIT := by
  rintro rfl; revert h; unfold Small INVALID_LIT; decide

theorem small_NOT {x : Lit} (h : Small x) : Small (NOT x) := by
  unfold Small at *; have := lit_not_toNat x; split at this <;> omega

theorem gateOut_and (β : Nat → Bool) (r : Array Lit) : gateOut β AND_GATE r = r.toList.all (litVal β) := rfl

theorem gateOut_xor (β : Nat → Bool) (r : Array Lit) :
    gateOut β XOR_GATE r = parity (r.toList.map (litVal β)) := by
  simp [gateOut, AND_GATE, XOR_GATE]

theorem gateOut_ite (β : Nat → Bool) (r : Array Lit) :
    gateOut β ITE_GATE r = if litVal β r[0]! then litVal β r[1]! else litVal β r[2]! := by
  simp [gateOut, AND_GATE, XOR_GATE, ITE_GATE]

theorem parity_perm {a b : List Bool} (h : a.Perm b) : parity a = parity b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [parity, ih]
  | swap x y l => cases x <;> cases y <;> simp [parity]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem drop_cons {α} [Inhabited α] (a : Array α) (i : Nat) (h : i < a.size) :
    a.toList.drop i = a[i]! :: a.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h), getElem!_pos a i h, Array.getElem_toList]

theorem mem_of_drop {α} {a : Array α} {i : Nat} {x : α} (h : x ∈ a.toList.drop i) : x ∈ a.toList :=
  List.mem_of_mem_drop h

theorem drop_size {α} (a : Array α) (i : Nat) (h : ¬ i < a.size) : a.toList.drop i = [] := by
  simp; omega

end GateSemProof
open GateSemProof

/-! ### Sorting and normalizing -/

theorem sortLits_perm (lits : Array Lit) : (sortLits lits).toList.Perm lits.toList :=
  Sorting.sortArray_perm _ _ _

theorem gateOut_and_perm (β : Nat → Bool) {a b : Array Lit} (h : a.toList.Perm b.toList) :
    gateOut β AND_GATE a = gateOut β AND_GATE b := by
  rw [gateOut_and, gateOut_and]; exact h.all_eq

theorem gateOut_xor_perm (β : Nat → Bool) {a b : Array Lit} (h : a.toList.Perm b.toList) :
    gateOut β XOR_GATE a = gateOut β XOR_GATE b := by
  rw [gateOut_xor, gateOut_xor]; exact parity_perm (h.map _)

/-- `normalize_ite_lits` keeps the ITE output up to the negation of the left-hand side. -/
theorem normalizeIteLits_sem (β : Nat → Bool) (lits : Array Lit) (h : lits.size = 3) :
    (normalizeIteLits lits).1.size = 3 ∧
    gateOut β ITE_GATE lits = (gateOut β ITE_GATE (normalizeIteLits lits).1 ^^ (normalizeIteLits lits).2) ∧
    ∀ x ∈ (normalizeIteLits lits).1.toList, x ∈ lits.toList ∨ NOT x ∈ lits.toList := by
  obtain ⟨l⟩ := lits
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at h
  have e0 : (Array.mk [a, b, c])[0]! = a := rfl
  have e1 : (Array.mk [a, b, c])[1]! = b := rfl
  have e2 : (Array.mk [a, b, c])[2]! = c := rfl
  unfold normalizeIteLits
  simp only [e0, e1, e2]
  cases h0 : NEGATED a
  · cases h1 : NEGATED b
    · simp [h1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, e1, Bool.not_true]
      refine ⟨rfl, ?_, ?_⟩
      · simp only [gateOut_ite, e0, e1, e2]
        simp [litVal_NOT]
        cases litVal β a <;> cases litVal β b <;> cases litVal β c <;> simp
      · simp [NOT_NOT]
  · have f : (Array.mk [NOT a, c, b])[1]! = c := rfl
    cases h1 : NEGATED c
    · simp only [h1, ↓reduceIte, f, Bool.not_false]
      refine ⟨rfl, ?_, ?_⟩
      · simp only [gateOut_ite, e0, e1, e2]
        simp [litVal_NOT]
        cases litVal β a <;> cases litVal β b <;> cases litVal β c <;> simp
      · simp [NOT_NOT]
    · simp only [h1, ↓reduceIte, f, Bool.not_true, Bool.false_eq_true]
      refine ⟨rfl, ?_, ?_⟩
      · simp only [gateOut_ite, e0, e1, e2]
        simp [litVal_NOT]
        cases litVal β a <;> cases litVal β b <;> cases litVal β c <;> simp
      · simp [NOT_NOT]

/-! ### AND gates -/

namespace GateSemProof

theorem vTrue_vFalse {v : Value} (h : vTrue v = true) : vFalse v = false := by
  simp only [vTrue, vFalse, beq_iff_eq] at h ⊢; subst h; decide

theorem all_false_of_mem {β : Nat → Bool} {L : List Lit} {x : Lit} (hx : x ∈ L) (h : litVal β x = false) :
    L.all (litVal β) = false := by
  cases e : L.all (litVal β)
  · rfl
  · rw [List.all_eq_true] at e; have := e x hx; rw [h] at this; exact absurd this (by decide)

theorem filter_all_eq {β : Nat → Bool} {L : List Lit} {p : Lit → Bool}
    (h : ∀ x ∈ L, p x = false → litVal β x = true) : (L.filter p).all (litVal β) = L.all (litVal β) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ih := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases hp : p a = true
    · simp [hp, ih]
    · have := h a (by simp) (by simpa using hp); simp [hp, this, ih]

theorem sAnd_spec (s : Solver) (rhs : Array Lit) (i : Nat) (kept : Array Lit) (f : Lit) :
    (simplifyAndLoop s rhs i kept f).1.toList =
      kept.toList ++ (rhs.toList.drop i).filter (fun x => !vTrue (s.value x) && !vFalse (s.value x)) ∧
    (((simplifyAndLoop s rhs i kept f).2 = f ∧ ∀ x ∈ rhs.toList.drop i, vFalse (s.value x) = false) ∨
      ((simplifyAndLoop s rhs i kept f).2 ∈ rhs.toList.drop i ∧
        vFalse (s.value (simplifyAndLoop s rhs i kept f).2) = true)) := by
  fun_induction simplifyAndLoop s rhs i kept f with
  | case1 i kept f hi lit v hv ih =>
    change vTrue (s.value rhs[i]!) = true at hv
    have hf := vTrue_vFalse hv
    rw [drop_cons rhs i hi]
    refine ⟨by rw [ih.1]; simp [hv], ?_⟩
    rcases ih.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨hf, h2⟩⟩
    · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩
  | case2 i kept f hi lit v hv hv2 ih =>
    change vFalse (s.value rhs[i]!) = true at hv2
    rw [drop_cons rhs i hi]
    refine ⟨by rw [ih.1]; simp [hv2], ?_⟩
    right
    rcases ih.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]; exact ⟨List.Mem.head _, hv2⟩
    · exact ⟨List.mem_cons_of_mem _ h1, h2⟩
  | case3 i kept f hi lit v hv hv2 ih =>
    change ¬ vTrue (s.value rhs[i]!) = true at hv
    change ¬ vFalse (s.value rhs[i]!) = true at hv2
    rw [drop_cons rhs i hi]
    refine ⟨by rw [ih.1]; simp [hv, hv2, lit], ?_⟩
    rcases ih.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨by simpa using hv2, h2⟩⟩
    · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩
  | case4 i kept f hi =>
    rw [drop_size rhs i hi]; simp

end GateSemProof

theorem simplifyAndLoop_sem (s : Solver) (β : Nat → Bool) (hA : Agree s β) (rhs : Array Lit)
    (hI : ∀ x ∈ rhs.toList, Small x) :
    gateOut β AND_GATE (shrinkAndRhs (simplifyAndLoop s rhs 0 #[] INVALID_LIT).1
        (simplifyAndLoop s rhs 0 #[] INVALID_LIT).2 INVALID_LIT) = gateOut β AND_GATE rhs := by
  have hsp := sAnd_spec s rhs 0 #[] INVALID_LIT
  generalize simplifyAndLoop s rhs 0 #[] INVALID_LIT = r at hsp ⊢
  obtain ⟨K, F⟩ := r
  simp only [List.drop_zero, List.nil_append] at hsp
  rw [gateOut_and, gateOut_and]
  rcases hsp with ⟨hK, ⟨hF, hnf⟩ | ⟨hF, hfv⟩⟩
  · subst hF
    simp only [shrinkAndRhs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hK]
    apply filter_all_eq
    intro x hx hp
    have := hnf x hx
    simp [this] at hp
    exact (hA x).1 hp
  · have hne : F ≠ INVALID_LIT := small_ne (hI _ hF)
    have h1 := (hA F).2 hfv
    simp [shrinkAndRhs, hne, h1, all_false_of_mem hF h1]

namespace GateSemProof

/-- The values of the solver are in `{0, 1, -1}` (`Solver.Core.domain`). -/
def ValDom (s : Solver) : Prop :=
  ∀ j, s.asg.values.get! j = 0 ∨ s.asg.values.get! j = VAL_TRUE ∨ s.asg.values.get! j = VAL_FALSE

theorem valDom_lit {s : Solver} (hD : ValDom s) (l : Lit) :
    s.value l = 0 ∨ vTrue (s.value l) = true ∨ vFalse (s.value l) = true := by
  rcases hD l.toNat with h | h | h <;> simp [Solver.value, h, VAL_TRUE, VAL_FALSE, vTrue, vFalse]

theorem getElem!_mem {α} [Inhabited α] (a : Array α) (i : Nat) (h : i < a.size) : a[i]! ∈ a.toList :=
  mem_of_drop (i := i) (by rw [drop_cons a i h]; exact List.Mem.head _)

/-- The literals of `simplify_and_gate` with the value domain of the solver. -/
theorem simplifyAndLoop_lits_dom (s : Solver) (hD : ValDom s) (rhs : Array Lit) (hI : ∀ x ∈ rhs.toList, Small x) :
    (∀ x ∈ (shrinkAndRhs (simplifyAndLoop s rhs 0 #[] INVALID_LIT).1
        (simplifyAndLoop s rhs 0 #[] INVALID_LIT).2 INVALID_LIT).toList, x ∈ rhs.toList) ∧
    ((simplifyAndLoop s rhs 0 #[] INVALID_LIT).2 ≠ INVALID_LIT →
      vFalse (s.value (simplifyAndLoop s rhs 0 #[] INVALID_LIT).2) = true ∧
      (simplifyAndLoop s rhs 0 #[] INVALID_LIT).2 ∈ rhs.toList) ∧
    (∀ x ∈ (simplifyAndLoop s rhs 0 #[] INVALID_LIT).1.toList, x ∈ rhs.toList ∧ s.value x = 0) := by
  have hsp := sAnd_spec s rhs 0 #[] INVALID_LIT
  generalize simplifyAndLoop s rhs 0 #[] INVALID_LIT = r at hsp ⊢
  obtain ⟨K, F⟩ := r
  simp only [List.drop_zero, List.nil_append] at hsp
  have hK : ∀ x ∈ K.toList, x ∈ rhs.toList ∧ s.value x = 0 := by
    intro x hx
    rw [hsp.1, List.mem_filter] at hx
    refine ⟨hx.1, ?_⟩
    have h2 := hx.2
    rcases valDom_lit hD x with h | h | h
    · exact h
    · simp [h] at h2
    · simp [h] at h2
  rcases hsp with ⟨-, ⟨hF, hnf⟩ | ⟨hF, hfv⟩⟩
  · subst hF
    simp only [shrinkAndRhs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false,
      false_imp_iff, true_and]
    exact ⟨fun x hx => (hK x hx).1, hK⟩
  · have hne : F ≠ INVALID_LIT := small_ne (hI _ hF)
    simp only [shrinkAndRhs, hne, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
    refine ⟨?_, fun _ => ⟨hfv, hF⟩, hK⟩
    simpa using hF

end GateSemProof

theorem simplifyAndLoop_lits (s : Solver) (hD : GateSemProof.ValDom s) (rhs : Array Lit)
    (hI : ∀ x ∈ rhs.toList, Small x) :
    (∀ x ∈ (shrinkAndRhs (simplifyAndLoop s rhs 0 #[] INVALID_LIT).1
        (simplifyAndLoop s rhs 0 #[] INVALID_LIT).2 INVALID_LIT).toList, x ∈ rhs.toList) ∧
    ((simplifyAndLoop s rhs 0 #[] INVALID_LIT).2 ≠ INVALID_LIT →
      vFalse (s.value (simplifyAndLoop s rhs 0 #[] INVALID_LIT).2) = true ∧
      (simplifyAndLoop s rhs 0 #[] INVALID_LIT).2 ∈ rhs.toList) ∧
    (∀ x ∈ (simplifyAndLoop s rhs 0 #[] INVALID_LIT).1.toList, x ∈ rhs.toList ∧ s.value x = 0) :=
  GateSemProof.simplifyAndLoop_lits_dom s hD rhs hI

namespace GateSemProof

theorem rl_val {β : Nat → Bool} {src dst : Lit} (hs : litVal β src = litVal β dst) (x : Lit) :
    litVal β (if _h : (x == src) = true then dst else x) = litVal β x := by
  split
  · next h => rw [beq_iff_eq.mp h, hs]
  · rfl

theorem rl_mem (src dst x : Lit) :
    (if _h : (x == src) = true then dst else x) = dst ∨ (if _h : (x == src) = true then dst else x) = x := by
  split <;> simp

theorem rl_prop {P : Lit → Prop} {src dst x : Lit} (hd : P dst) (hx : P x) :
    P (if _h : (x == src) = true then dst else x) := by
  split <;> assumption

theorem shrink_fals (β : Nat → Bool) (kept : Array Lit) {f : Lit} (c : Lit) (hf : f ≠ INVALID_LIT) :
    (shrinkAndRhs kept f c).toList.all (litVal β) = litVal β f := by
  simp [shrinkAndRhs, hf]

theorem shrink_clash (β : Nat → Bool) (kept : Array Lit) {c : Lit} (hc : c ≠ INVALID_LIT) :
    (shrinkAndRhs kept INVALID_LIT c).toList.all (litVal β) = false := by
  simp [shrinkAndRhs, hc, litVal_NOT]

theorem and_false_of_neg {β : Nat → Bool} {K R : List Lit} {y z : Lit} (hy : y ∈ K)
    (hz : litVal β z = !litVal β y) : (K.all (litVal β) && (litVal β z && R.all (litVal β))) = false := by
  cases h : K.all (litVal β)
  · rfl
  · have := List.all_eq_true.mp h y hy; simp [hz, this]

theorem and_absorb {β : Nat → Bool} {K R : List Lit} {y z : Lit} (hy : y ∈ K) (hz : litVal β z = litVal β y) :
    (K.all (litVal β) && (litVal β z && R.all (litVal β))) = (K.all (litVal β) && R.all (litVal β)) := by
  cases h : K.all (litVal β)
  · rfl
  · have := List.all_eq_true.mp h y hy; simp [hz, this]

/-- The outcome of the literal loop of `rewrite_and_gate`. -/
def RAndOK (β : Nat → Bool) (rhs : Array Lit) (r : Array Lit × Lit × Lit) : Prop :=
  (r.2.1 = INVALID_LIT ∧ r.2.2 = INVALID_LIT ∧ r.1.toList.all (litVal β) = rhs.toList.all (litVal β)) ∨
  ((r.2.1 ≠ INVALID_LIT ∨ r.2.2 ≠ INVALID_LIT) ∧ rhs.toList.all (litVal β) = false ∧
    (shrinkAndRhs r.1 r.2.1 r.2.2).toList.all (litVal β) = false)

theorem rAnd_sem (s : Solver) (β : Nat → Bool) (hA : Agree s β) (rhs : Array Lit) (dst src notLhs : Lit)
    (hI : ∀ x ∈ rhs.toList, Small x) (hd : Small dst) (hnl : notLhs ≠ INVALID_LIT)
    (hs : litVal β src = litVal β dst) (hN : litVal β notLhs = !rhs.toList.all (litVal β))
    (i : Nat) (kept : Array Lit) (dc ndc : Nat) :
    (kept.toList.all (litVal β) && (rhs.toList.drop i).all (litVal β)) = rhs.toList.all (litVal β) →
    (dc ≠ 0 → dst ∈ kept.toList) → (ndc ≠ 0 → NOT dst ∈ kept.toList) →
    RAndOK β rhs (rewriteAndLoop s rhs dst src notLhs i kept dc ndc) := by
  fun_induction rewriteAndLoop s rhs dst src notLhs i kept dc ndc with
  | case1 i kept dc ndc hi lit0 lit hn =>
    intro h1 _ _
    have hlv : litVal β lit = litVal β rhs[i]! := rl_val hs _
    have hm := getElem!_mem rhs i hi
    have hl : lit = notLhs := beq_iff_eq.mp hn
    right
    refine ⟨Or.inr (by simpa [hl] using hnl), ?_, shrink_clash β kept (by simpa [hl] using hnl)⟩
    cases e : rhs.toList.all (litVal β)
    · rfl
    · have := List.all_eq_true.mp e _ hm
      rw [← hlv, hl, hN, e] at this; exact absurd this (by decide)
  | case2 i kept dc ndc hi lit0 lit hn v hv ih =>
    intro h1 h2 h3
    have hlv : litVal β lit = litVal β rhs[i]! := rl_val hs _
    have ht : litVal β lit = true := (hA lit).1 hv
    apply ih _ h2 h3
    rw [← h1, drop_cons rhs i hi, List.all_cons, ← hlv, ht, Bool.true_and]
  | case3 i kept dc ndc hi lit0 lit hn v hv hf =>
    intro h1 _ _
    have hlv : litVal β lit = litVal β rhs[i]! := rl_val hs _
    have hm := getElem!_mem rhs i hi
    have hfl : litVal β lit = false := (hA lit).2 hf
    have hsl : Small lit := rl_prop hd (hI _ hm)
    have hne : lit ≠ INVALID_LIT := small_ne hsl
    right
    refine ⟨Or.inl hne, all_false_of_mem hm (by rw [← hlv, hfl]), ?_⟩
    simp only; rw [shrink_fals β kept _ hne, hfl]
  | case4 i kept dc ndc hi lit0 lit notDst hn v hv hf hdl hndc =>
    intro h1 _ h3
    have hlv : litVal β lit = litVal β rhs[i]! := rl_val hs _
    have hl : lit = dst := beq_iff_eq.mp hdl
    have hne : NOT dst ≠ INVALID_LIT := small_ne (small_NOT hd)
    right
    refine ⟨Or.inr hne, ?_, shrink_clash β kept hne⟩
    rw [← h1, drop_cons rhs i hi, List.all_cons]
    refine and_false_of_neg (h3 (by simpa using hndc)) ?_
    rw [← hlv, hl, litVal_NOT, Bool.not_not]
  | case5 i kept dc ndc hi lit0 lit hn v hv hf hdl hndc hdc ih =>
    intro h1 h2 h3
    have hlv : litVal β lit = litVal β rhs[i]! := rl_val hs _
    have hl : lit = dst := beq_iff_eq.mp hdl
    have hdk := h2 (by simpa using hdc)
    refine ih ?_ (fun _ => hdk) h3
    rw [← h1, drop_cons rhs i hi, List.all_cons, and_absorb hdk (by rw [← hlv, hl])]
  | case6 i kept dc ndc hi lit0 lit hn v hv hf hdl hndc hdc ih =>
    intro h1 _ h3
    have hlv : litVal β lit = litVal β rhs[i]! := rl_val hs _
    have hl : lit = dst := beq_iff_eq.mp hdl
    refine ih ?_ (fun _ => by simp [hl]) (fun h => by simp [h3 h])
    rw [← h1, drop_cons rhs i hi, List.all_cons, Array.toList_push, List.all_append, ← hlv]
    simp [Bool.and_assoc]
  | case7 i kept dc ndc hi lit0 lit notDst hn v hv hf hdl hnd hdc =>
    intro h1 h2 _
    have hlv : litVal β lit = litVal β rhs[i]! := rl_val hs _
    have hl : lit = NOT dst := beq_iff_eq.mp hnd
    have hne : dst ≠ INVALID_LIT := small_ne hd
    right
    refine ⟨Or.inr hne, ?_, shrink_clash β kept hne⟩
    rw [← h1, drop_cons rhs i hi, List.all_cons]
    refine and_false_of_neg (h2 (by simpa using hdc)) ?_
    rw [← hlv, hl, litVal_NOT]
  | case8 i kept dc ndc hi lit0 lit notDst hn v hv hf hdl hnd hdc ih =>
    intro h1 h2 _
    have hlv : litVal β lit = litVal β rhs[i]! := rl_val hs _
    have hl : lit = NOT dst := beq_iff_eq.mp hnd
    refine ih ?_ (fun h => by simp [h2 h]) (fun _ => by simp [hl])
    rw [← h1, drop_cons rhs i hi, List.all_cons, Array.toList_push, List.all_append, ← hlv]
    simp [Bool.and_assoc]
  | case9 i kept dc ndc hi lit0 lit notDst hn v hv hf hdl hnd ih =>
    intro h1 h2 h3
    have hlv : litVal β lit = litVal β rhs[i]! := rl_val hs _
    refine ih ?_ (fun h => by simp [h2 h]) (fun h => by simp [h3 h])
    rw [← h1, drop_cons rhs i hi, List.all_cons, Array.toList_push, List.all_append, ← hlv]
    simp [Bool.and_assoc]
  | case10 i kept dc ndc hi =>
    intro h1 _ _
    left
    refine ⟨rfl, rfl, ?_⟩
    rw [← h1, drop_size rhs i hi]; simp

end GateSemProof

/-- The rewritten AND gate has the output of the gate (`lhs` is the output of `rhs`). -/
theorem rewriteAndLoop_sem (s : Solver) (β : Nat → Bool) (hA : Agree s β) (rhs : Array Lit)
    (lhs dst src : Lit) (hI : ∀ x ∈ rhs.toList, Small x) (hd : Small dst) (hl : Small lhs)
    (hs : litVal β src = litVal β dst) (hg : litVal β lhs = gateOut β AND_GATE rhs) :
    litVal β lhs = gateOut β AND_GATE (shrinkAndRhs (rewriteAndLoop s rhs dst src (NOT lhs) 0 #[] 0 0).1
      (rewriteAndLoop s rhs dst src (NOT lhs) 0 #[] 0 0).2.1 (rewriteAndLoop s rhs dst src (NOT lhs) 0 #[] 0 0).2.2) ∧
    ((rewriteAndLoop s rhs dst src (NOT lhs) 0 #[] 0 0).2.1 ≠ INVALID_LIT ∨
        (rewriteAndLoop s rhs dst src (NOT lhs) 0 #[] 0 0).2.2 ≠ INVALID_LIT →
      litVal β lhs = false) := by
  rw [gateOut_and] at hg
  have h := rAnd_sem s β hA rhs dst src (NOT lhs) hI hd (small_ne (small_NOT hl)) hs
    (by rw [litVal_NOT, hg]) 0 #[] 0 0 (by simp) (by simp) (by simp)
  generalize rewriteAndLoop s rhs dst src (NOT lhs) 0 #[] 0 0 = r at h ⊢
  rw [gateOut_and]
  rcases h with ⟨h1, h2, h3⟩ | ⟨_, h2, h3⟩
  · refine ⟨?_, fun h => by rcases h with h | h <;> contradiction⟩
    simp [shrinkAndRhs, h1, h2, h3, hg]
  · exact ⟨by rw [h3, hg, h2], fun _ => by rw [hg, h2]⟩

namespace GateSemProof

theorem push_mem {P : Lit → Prop} {kept : Array Lit} {y : Lit} (hk : ∀ x ∈ kept.toList, P x) (hy : P y) :
    ∀ x ∈ (kept.push y).toList, P x := by
  intro x hx
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact hk x hx
  · exact hy

/-- The literals produced by the literal loop of `rewrite_and_gate`. -/
def RAndLits (rhs : Array Lit) (dst notLhs : Lit) (r : Array Lit × Lit × Lit) : Prop :=
  (∀ x ∈ r.1.toList, x ∈ rhs.toList ∨ x = dst) ∧ (r.2.1 = INVALID_LIT ∨ r.2.1 ∈ rhs.toList ∨ r.2.1 = dst) ∧
  (r.2.2 = INVALID_LIT ∨ r.2.2 = notLhs ∨ r.2.2 = dst ∨ r.2.2 = NOT dst)

theorem rAnd_lits (s : Solver) (rhs : Array Lit) (dst src notLhs : Lit) (i : Nat) (kept : Array Lit) (dc ndc : Nat) :
    (∀ x ∈ kept.toList, x ∈ rhs.toList ∨ x = dst) →
    RAndLits rhs dst notLhs (rewriteAndLoop s rhs dst src notLhs i kept dc ndc) := by
  fun_induction rewriteAndLoop s rhs dst src notLhs i kept dc ndc with
  | case1 i kept dc ndc hi lit0 lit hn =>
    intro hk; exact ⟨hk, Or.inl rfl, Or.inr (Or.inl (beq_iff_eq.mp hn))⟩
  | case2 i kept dc ndc hi lit0 lit hn v hv ih => exact ih
  | case3 i kept dc ndc hi lit0 lit hn v hv hf =>
    intro hk
    exact ⟨hk, Or.inr (rl_prop (P := fun y => y ∈ rhs.toList ∨ y = dst) (Or.inr rfl)
      (Or.inl (getElem!_mem rhs i hi))), Or.inl rfl⟩
  | case4 i kept dc ndc hi lit0 lit notDst hn v hv hf hdl hndc =>
    intro hk; exact ⟨hk, Or.inl rfl, Or.inr (Or.inr (Or.inr rfl))⟩
  | case5 i kept dc ndc hi lit0 lit hn v hv hf hdl hndc hdc ih => exact ih
  | case6 i kept dc ndc hi lit0 lit hn v hv hf hdl hndc hdc ih =>
    intro hk; exact ih (push_mem hk (Or.inr (beq_iff_eq.mp hdl)))
  | case7 i kept dc ndc hi lit0 lit notDst hn v hv hf hdl hnd hdc =>
    intro hk; exact ⟨hk, Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  | case8 i kept dc ndc hi lit0 lit notDst hn v hv hf hdl hnd hdc ih =>
    intro hk
    exact ih (push_mem hk (rl_prop (P := fun y => y ∈ rhs.toList ∨ y = dst) (Or.inr rfl)
      (Or.inl (getElem!_mem rhs i hi))))
  | case9 i kept dc ndc hi lit0 lit notDst hn v hv hf hdl hnd ih =>
    intro hk
    exact ih (push_mem hk (rl_prop (P := fun y => y ∈ rhs.toList ∨ y = dst) (Or.inr rfl)
      (Or.inl (getElem!_mem rhs i hi))))
  | case10 i kept dc ndc hi => intro hk; exact ⟨hk, Or.inl rfl, Or.inl rfl⟩

end GateSemProof

theorem rewriteAndLoop_lits (s : Solver) (rhs : Array Lit) (lhs dst src : Lit) (hd : Small dst) :
    ∀ x ∈ (shrinkAndRhs (rewriteAndLoop s rhs dst src (NOT lhs) 0 #[] 0 0).1
      (rewriteAndLoop s rhs dst src (NOT lhs) 0 #[] 0 0).2.1 (rewriteAndLoop s rhs dst src (NOT lhs) 0 #[] 0 0).2.2).toList,
      x ∈ rhs.toList ∨ x = dst ∨ x = NOT dst ∨ x = lhs ∨ x = NOT lhs := by
  have h := rAnd_lits s rhs dst src (NOT lhs) 0 #[] 0 0 (by simp)
  generalize rewriteAndLoop s rhs dst src (NOT lhs) 0 #[] 0 0 = r at h ⊢
  obtain ⟨K, F, C⟩ := r
  obtain ⟨hK, hF, hC⟩ := h
  intro x hx
  simp only [shrinkAndRhs, bne_iff_ne, ne_eq] at hx
  by_cases hf : F = INVALID_LIT
  · subst hf
    simp only [not_true_eq_false, ↓reduceIte] at hx
    by_cases hc : C = INVALID_LIT
    · subst hc
      simp only [not_true_eq_false, ↓reduceIte] at hx
      rcases hK x hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · simp only [hc, not_false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only at hC
      rcases hC with h | h | h | h
      · exact absurd h hc
      all_goals (subst h; rcases hx with rfl | rfl <;> simp [NOT_NOT])
  · simp only [hf, not_false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    rcases hF with h | h | h
    · exact absurd h hf
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-! ### XOR gates -/

namespace GateSemProof

theorem vTrue_ne0 {v : Value} (h : vTrue v = true) : v ≠ 0 := by
  simp only [vTrue, beq_iff_eq] at h; subst h; decide

theorem vFalse_ne0 {v : Value} (h : vFalse v = true) : v ≠ 0 := by
  simp only [vFalse, beq_iff_eq] at h; subst h; decide

theorem vFalse_vTrue {v : Value} (h : vFalse v = true) : vTrue v = false := by
  simp only [vTrue, vFalse, beq_iff_eq] at h ⊢; subst h; decide

theorem sXor_lits (s : Solver) (rhs : Array Lit) (i : Nat) (kept : Array Lit) (neg : Bool) :
    (∀ x ∈ kept.toList, x ∈ rhs.toList ∧ s.value x = 0) →
    ∀ x ∈ (simplifyXorLoop s rhs i kept neg).1.toList, x ∈ rhs.toList ∧ s.value x = 0 := by
  fun_induction simplifyXorLoop s rhs i kept neg with
  | case1 i kept neg hi lit v neg' ih =>
    intro hk
    apply ih
    split
    · next h => exact push_mem hk ⟨getElem!_mem rhs i hi, beq_iff_eq.mp h⟩
    · exact hk
  | case2 i kept neg hi => intro hk; exact hk

theorem sXor_sem (s : Solver) (β : Nat → Bool) (hA : Agree s β) (hD : ValDom s) (rhs : Array Lit) (T : Bool)
    (i : Nat) (kept : Array Lit) (neg : Bool) :
    (parity (kept.toList.map (litVal β)) ^^ neg ^^ parity ((rhs.toList.drop i).map (litVal β))) = T →
    (parity ((simplifyXorLoop s rhs i kept neg).1.toList.map (litVal β)) ^^
      (simplifyXorLoop s rhs i kept neg).2) = T := by
  fun_induction simplifyXorLoop s rhs i kept neg with
  | case1 i kept neg hi lit v neg' ih =>
    intro h
    apply ih
    rw [← h, drop_cons rhs i hi]
    simp only [neg', v, lit]
    rcases valDom_lit hD rhs[i]! with h0 | ht | hf
    · simp only [h0, show vTrue 0 = false from rfl]
      simp [parity_append, parity]
      cases litVal β rhs[i]! <;> cases neg <;> simp
    · have hl := (hA _).1 ht
      simp [ht, vTrue_ne0 ht, hl, parity]
    · have hl := (hA _).2 hf
      simp [vFalse_ne0 hf, vFalse_vTrue hf, hl, parity]
  | case2 i kept neg hi =>
    intro h; rw [← h, drop_size rhs i hi]; simp [parity]

/-- The semantics of the literal loop of `simplify_xor_gate` with the value domain of the solver. -/
theorem simplifyXorLoop_sem_dom (s : Solver) (β : Nat → Bool) (hA : Agree s β) (hD : ValDom s) (rhs : Array Lit) :
    gateOut β XOR_GATE rhs =
      (gateOut β XOR_GATE (simplifyXorLoop s rhs 0 #[] false).1 ^^ (simplifyXorLoop s rhs 0 #[] false).2) := by
  rw [gateOut_xor, gateOut_xor]
  exact (sXor_sem s β hA hD rhs _ 0 #[] false (by simp [parity])).symm

end GateSemProof

theorem simplifyXorLoop_sem (s : Solver) (β : Nat → Bool) (hA : Agree s β) (hD : GateSemProof.ValDom s)
    (rhs : Array Lit) :
    gateOut β XOR_GATE rhs =
      (gateOut β XOR_GATE (simplifyXorLoop s rhs 0 #[] false).1 ^^ (simplifyXorLoop s rhs 0 #[] false).2) := by
  exact simplifyXorLoop_sem_dom s β hA hD rhs

theorem simplifyXorLoop_lits (s : Solver) (rhs : Array Lit) :
    ∀ x ∈ (simplifyXorLoop s rhs 0 #[] false).1.toList, x ∈ rhs.toList ∧ s.value x = 0 :=
  sXor_lits s rhs 0 #[] false (by simp)

namespace GateSemProof

/-- The rewriting of `src` into `dst` in the literal loop of `rewrite_xor_gate`. -/
def rwl (src dst x : Lit) : Lit := if x == src then dst else x

theorem rXor_spec (s : Solver) (rhs : Array Lit) (dst src : Lit) (i : Nat) (kept : Array Lit) (neg : Bool)
    (dc : Nat) :
    (rewriteXorLoop s rhs dst src i kept neg dc).1.toList =
      kept.toList ++ ((rhs.toList.drop i).map (rwl src dst)).filter (fun x => s.value x == 0) ∧
    (rewriteXorLoop s rhs dst src i kept neg dc).2.2 =
      dc + (((rhs.toList.drop i).map (rwl src dst)).filter (fun x => s.value x == 0)).count dst := by
  fun_induction rewriteXorLoop s rhs dst src i kept neg dc with
  | case1 i kept neg dc hi lit0 lit v neg' hv ih =>
    have hlit : rwl src dst rhs[i]! = lit := rfl
    have hv0 : ¬ s.value lit = 0 := by simpa using hv
    rw [drop_cons rhs i hi, List.map_cons, hlit, ih.1, ih.2]
    simp [hv0]
  | case2 i kept neg dc hi lit0 lit v neg' hv dc' ih =>
    have hlit : rwl src dst rhs[i]! = lit := rfl
    have hv0 : s.value lit = 0 := by simpa using hv
    have hdc : dc' = dc + (if lit == dst then 1 else 0) := by
      by_cases h : lit = dst <;> simp [dc', h]
    rw [drop_cons rhs i hi, List.map_cons, hlit, ih.1, ih.2, hdc]
    simp [hv0, List.count_cons]
    omega
  | case3 i kept neg dc hi => simp [drop_size rhs i hi]

theorem rXor_sem (s : Solver) (β : Nat → Bool) (hA : Agree s β) (hD : ValDom s) (rhs : Array Lit) (dst src : Lit)
    (T : Bool) (i : Nat) (kept : Array Lit) (neg : Bool) (dc : Nat) :
    (parity (kept.toList.map (litVal β)) ^^ neg ^^
      parity ((rhs.toList.drop i).map (fun x => litVal β (rwl src dst x)))) = T →
    (parity ((rewriteXorLoop s rhs dst src i kept neg dc).1.toList.map (litVal β)) ^^
      (rewriteXorLoop s rhs dst src i kept neg dc).2.1) = T := by
  fun_induction rewriteXorLoop s rhs dst src i kept neg dc with
  | case1 i kept neg dc hi lit0 lit v neg' hv ih =>
    have hlit : rwl src dst rhs[i]! = lit := rfl
    have hv0 : ¬ s.value lit = 0 := by simpa using hv
    have hn : neg' = if vTrue (s.value lit) then !neg else neg := by simp [neg', v]
    intro h; apply ih; rw [← h, drop_cons rhs i hi, List.map_cons, hlit, hn]
    rcases valDom_lit hD lit with h0 | ht | hf
    · exact absurd h0 hv0
    · have hl := (hA _).1 ht
      simp [ht, hl, parity]
    · have hl := (hA _).2 hf
      simp [vFalse_vTrue hf, hl, parity]
  | case2 i kept neg dc hi lit0 lit v neg' hv dc' ih =>
    have hlit : rwl src dst rhs[i]! = lit := rfl
    have hv0 : s.value lit = 0 := by simpa using hv
    have hn : neg' = neg := by simp [neg', v, hv0, show vTrue 0 = false from rfl]
    intro h; apply ih; rw [← h, drop_cons rhs i hi, List.map_cons, hlit, hn]
    simp [parity_append, parity]
    cases litVal β lit <;> cases neg <;> simp
  | case3 i kept neg dc hi =>
    intro h; rw [← h, drop_size rhs i hi]; simp [parity]

theorem parity_map_rw (β : Nat → Bool) {src d : Lit} : ∀ {L : List Lit}, L.Nodup → src ∈ L →
    parity (L.map (fun x => litVal β (rwl src d x))) = (parity (L.map (litVal β)) ^^ litVal β d ^^ litVal β src)
  | [], _, h => absurd h (by simp)
  | a :: L, hn, hc => by
    rw [List.nodup_cons] at hn
    by_cases ha : a = src
    · subst ha
      have : L.map (fun x => litVal β (rwl a d x)) = L.map (litVal β) := by
        apply List.map_congr_left; intro x hx
        have : x ≠ a := fun e => hn.1 (e ▸ hx)
        simp [rwl, this]
      rw [List.map_cons, List.map_cons, parity, parity, this]
      simp only [rwl, beq_self_eq_true, ↓reduceIte]
      cases litVal β a <;> cases litVal β d <;> simp
    · have hc' : src ∈ L := by
        rcases List.mem_cons.mp hc with h | h
        · exact absurd h.symm ha
        · exact h
      have hne : (a == src) = false := by simpa using ha
      simp only [List.map_cons, parity, rwl, hne, Bool.false_eq_true, ↓reduceIte]
      have ih := parity_map_rw β (d := d) hn.2 hc'
      simp only [rwl] at ih
      rw [ih]
      cases litVal β a <;> cases litVal β d <;> cases litVal β src <;> simp

theorem parity_filter_ne (f : Lit → Bool) (d : Lit) : ∀ L : List Lit,
    parity (L.map f) = (parity ((L.filter (· != d)).map f) ^^ (decide (L.count d % 2 = 1) && f d))
  | [] => by simp [parity]
  | a :: L => by
    have ih := parity_filter_ne f d L
    by_cases ha : a = d
    · subst ha
      simp only [List.map_cons, parity, ih, List.filter_cons, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, List.count_cons, beq_self_eq_true]
      by_cases hc : L.count a % 2 = 1
      · have : ¬ (L.count a + 1) % 2 = 1 := by omega
        simp only [hc, this, decide_true, decide_false]
        cases f a <;> cases parity ((L.filter (· != a)).map f) <;> rfl
      · have : (L.count a + 1) % 2 = 1 := by omega
        simp only [hc, this, decide_true, decide_false]
        cases f a <;> cases parity ((L.filter (· != a)).map f) <;> rfl
    · have hne : (a != d) = true := by simpa using ha
      have hne' : (a == d) = false := by simpa using ha
      simp only [List.map_cons, parity, ih, List.filter_cons, hne, ↓reduceIte, List.count_cons, hne',
        Bool.false_eq_true, Nat.add_zero]
      cases f a <;> cases f d <;> cases parity ((L.filter (· != d)).map f) <;> simp

theorem litVal_STRIP (β : Nat → Bool) (l : Lit) : (litVal β (STRIP l) ^^ NEGATED l) = litVal β l := by
  have h1 : IDX (STRIP l) = IDX l := by simp only [IDX, STRIP]; bv_k
  have h2 : STRIP l &&& 1 = 0 := by simp only [STRIP]; bv_k
  unfold litVal NEGATED; rw [h1, h2]; simp

/-- The literal loop of `rewrite_xor_gate` with the value domain of the solver. -/
theorem rewriteXorLoop_sem_dom (s : Solver) (β : Nat → Bool) (hA : Agree s β) (hD : ValDom s) (rhs : Array Lit)
    (dst src : Lit) (hn : rhs.toList.Nodup) (hc : src ∈ rhs.toList) (hs : litVal β src = litVal β dst) :
    gateOut β XOR_GATE rhs =
      (gateOut β XOR_GATE (if (rewriteXorLoop s rhs (STRIP dst) src 0 #[] (NEGATED dst) 0).2.2 == 2 then
          (rewriteXorLoop s rhs (STRIP dst) src 0 #[] (NEGATED dst) 0).1.filter (· != STRIP dst)
        else (rewriteXorLoop s rhs (STRIP dst) src 0 #[] (NEGATED dst) 0).1) ^^
        (rewriteXorLoop s rhs (STRIP dst) src 0 #[] (NEGATED dst) 0).2.1) := by
  have hspec := rXor_spec s rhs (STRIP dst) src 0 #[] (NEGATED dst) 0
  have hsem := rXor_sem s β hA hD rhs (STRIP dst) src _ 0 #[] (NEGATED dst) 0 rfl
  generalize rewriteXorLoop s rhs (STRIP dst) src 0 #[] (NEGATED dst) 0 = r at hspec hsem ⊢
  obtain ⟨K, N, C⟩ := r
  obtain ⟨hK, hC⟩ := hspec
  simp only [List.drop_zero, List.nil_append, List.map_nil, Nat.zero_add] at hK hC hsem
  rw [parity_map_rw β hn hc, hs, ← litVal_STRIP β dst] at hsem
  have hk : gateOut β XOR_GATE (if C == 2 then K.filter (· != STRIP dst) else K) =
      parity (K.toList.map (litVal β)) := by
    split
    · next h =>
      have hc2 : K.toList.count (STRIP dst) = 2 := by rw [hK, ← hC]; simpa using h
      rw [gateOut_xor, Array.toList_filter, parity_filter_ne (litVal β) (STRIP dst) K.toList, hc2]
      simp
    · exact gateOut_xor _ _
  rw [hk, gateOut_xor, hsem]
  simp only [parity]
  cases parity (rhs.toList.map (litVal β)) <;> cases litVal β (STRIP dst) <;> cases NEGATED dst <;> rfl

end GateSemProof

/-- The literal loop of `rewrite_xor_gate` with the removal of a doubled `STRIP dst`, for a
  duplicate-free right-hand side containing `src`. -/
theorem rewriteXorLoop_sem (s : Solver) (β : Nat → Bool) (hA : Agree s β) (hD : GateSemProof.ValDom s)
    (rhs : Array Lit)
    (dst src : Lit) (hn : rhs.toList.Nodup) (hc : src ∈ rhs.toList) (hs : litVal β src = litVal β dst) :
    gateOut β XOR_GATE rhs =
      (gateOut β XOR_GATE (if (rewriteXorLoop s rhs (STRIP dst) src 0 #[] (NEGATED dst) 0).2.2 == 2 then
          (rewriteXorLoop s rhs (STRIP dst) src 0 #[] (NEGATED dst) 0).1.filter (· != STRIP dst)
        else (rewriteXorLoop s rhs (STRIP dst) src 0 #[] (NEGATED dst) 0).1) ^^
        (rewriteXorLoop s rhs (STRIP dst) src 0 #[] (NEGATED dst) 0).2.1) := by
  exact rewriteXorLoop_sem_dom s β hA hD rhs dst src hn hc hs

namespace GateSemProof

theorem count_rwl_ne {src d a : Lit} (ha : a ≠ d) : ∀ L : List Lit, (L.map (rwl src d)).count a ≤ L.count a
  | [] => by simp
  | y :: L => by
    have ih := count_rwl_ne (src := src) ha L
    simp only [List.map_cons, List.count_cons]
    by_cases hy : y = src
    · have : (rwl src d y == a) = false := by simp [rwl, hy, Ne.symm ha]
      rw [this]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have : rwl src d y = y := by simp [rwl, hy]
      rw [this]; omega

theorem count_rwl_d {src d : Lit} : ∀ L : List Lit, (L.map (rwl src d)).count d ≤ L.count d + L.count src
  | [] => by simp
  | y :: L => by
    have ih := count_rwl_d (src := src) (d := d) L
    simp only [List.map_cons, List.count_cons]
    by_cases hy : y = src
    · subst hy; simp only [rwl, beq_self_eq_true, ↓reduceIte]; split <;> omega
    · have : rwl src d y = y := by simp [rwl, hy]
      rw [this]; split <;> omega

end GateSemProof

theorem rewriteXorLoop_lits (s : Solver) (rhs : Array Lit) (dst src : Lit) (hn : rhs.toList.Nodup) :
    let r := rewriteXorLoop s rhs (STRIP dst) src 0 #[] (NEGATED dst) 0
    let kept := if r.2.2 == 2 then r.1.filter (· != STRIP dst) else r.1
    kept.toList.Nodup ∧ ∀ x ∈ kept.toList, ((x ∈ rhs.toList ∧ x ≠ src) ∨ x = STRIP dst) ∧ s.value x = 0 := by
  have hspec := rXor_spec s rhs (STRIP dst) src 0 #[] (NEGATED dst) 0
  dsimp only
  generalize rewriteXorLoop s rhs (STRIP dst) src 0 #[] (NEGATED dst) 0 = r at hspec ⊢
  obtain ⟨K, N, C⟩ := r
  obtain ⟨hK, hC⟩ := hspec
  dsimp only at hK hC ⊢
  simp only [List.drop_zero, List.nil_append, Nat.zero_add] at hK hC
  rw [← hK] at hC
  have hcnt : ∀ a, a ≠ STRIP dst → K.toList.count a ≤ 1 := by
    intro a ha
    rw [hK]
    exact Nat.le_trans (List.filter_sublist.count_le a)
      (Nat.le_trans (count_rwl_ne ha _) (List.nodup_iff_count.mp hn a))
  have hcd : K.toList.count (STRIP dst) ≤ 2 := by
    rw [hK]
    have : ((rhs.toList.map (rwl src (STRIP dst))).filter (fun x => s.value x == 0)).count (STRIP dst) ≤
        rhs.toList.count (STRIP dst) + rhs.toList.count src :=
      Nat.le_trans (List.filter_sublist.count_le (STRIP dst)) (count_rwl_d rhs.toList)
    have h1 := List.nodup_iff_count.mp hn (STRIP dst)
    have h2 := List.nodup_iff_count.mp hn src
    omega
  have hmem : ∀ x ∈ K.toList, ((x ∈ rhs.toList ∧ x ≠ src) ∨ x = STRIP dst) ∧ s.value x = 0 := by
    intro x hx
    rw [hK, List.mem_filter, List.mem_map] at hx
    obtain ⟨⟨y, hy, hyx⟩, hv⟩ := hx
    refine ⟨?_, by simpa using hv⟩
    by_cases h : y = src
    · right; rw [← hyx]; simp [rwl, h]
    · left; have : rwl src (STRIP dst) y = y := by simp [rwl, h]
      rw [this] at hyx; subst hyx; exact ⟨hy, h⟩
  split
  · next h =>
    rw [Array.toList_filter]
    refine ⟨List.nodup_iff_count.mpr fun a => ?_, fun x hx => hmem x (List.mem_filter.mp hx).1⟩
    by_cases ha : a = STRIP dst
    · subst ha
      have : (K.toList.filter (· != STRIP dst)).count (STRIP dst) = 0 :=
        List.count_eq_zero.mpr (by simp)
      omega
    · exact Nat.le_trans (List.filter_sublist.count_le a) (hcnt a ha)
  · next h =>
    refine ⟨List.nodup_iff_count.mpr fun a => ?_, hmem⟩
    by_cases ha : a = STRIP dst
    · subst ha
      have : C ≠ 2 := by simpa using h
      omega
    · exact hcnt a ha

/-! ### ITE gates -/

namespace GateSemProof

/-- `iteToAnd` with the value domain of the solver. -/
theorem iteToAnd_sem_dom (s : Solver) (β : Nat → Bool) (hA : Agree s β) (hD : ValDom s) (g : Gate)
    (hg : GateSem β g) (hit : g.tag = ITE_GATE)
    (hone : (s.value g.rhs[1]! != 0) != (s.value g.rhs[2]! != 0)) :
    litVal β (iteToAnd g (s.value g.rhs[1]!) (s.value g.rhs[2]!)).1 =
      (litVal β (iteToAnd g (s.value g.rhs[1]!) (s.value g.rhs[2]!)).2.1 &&
        litVal β (iteToAnd g (s.value g.rhs[1]!) (s.value g.rhs[2]!)).2.2) := by
  unfold GateSem at hg; rw [hit, gateOut_ite] at hg
  unfold iteToAnd
  dsimp only
  revert hg
  by_cases ht : vTrue (s.value g.rhs[1]!) = true
  · rw [ite_eq_left ht]
    have hv := (hA _).1 ht
    simp only [litVal_NOT, hv]
    cases litVal β g.lhs <;> cases litVal β g.rhs[0]! <;> cases litVal β g.rhs[2]! <;> simp
  rw [ite_eq_right ht]
  by_cases hf : vFalse (s.value g.rhs[1]!) = true
  · rw [ite_eq_left hf]
    have hv := (hA _).2 hf
    simp only [litVal_NOT, hv]
    cases litVal β g.lhs <;> cases litVal β g.rhs[0]! <;> cases litVal β g.rhs[2]! <;> simp
  rw [ite_eq_right hf]
  have h0 : s.value g.rhs[1]! = 0 := by
    rcases valDom_lit hD g.rhs[1]! with h | h | h
    · exact h
    · exact absurd h ht
    · exact absurd h hf
  have he : s.value g.rhs[2]! ≠ 0 := by simpa [h0] using hone
  by_cases het : vTrue (s.value g.rhs[2]!) = true
  · rw [ite_eq_left het]
    have hv := (hA _).1 het
    simp only [litVal_NOT, hv]
    cases litVal β g.lhs <;> cases litVal β g.rhs[0]! <;> cases litVal β g.rhs[1]! <;> simp
  rw [ite_eq_right het]
  have hef : vFalse (s.value g.rhs[2]!) = true := by
    rcases valDom_lit hD g.rhs[2]! with h | h | h
    · exact absurd h he
    · exact absurd h het
    · exact h
  have hv := (hA _).2 hef
  simp only [hv]
  cases litVal β g.lhs <;> cases litVal β g.rhs[0]! <;> cases litVal β g.rhs[1]! <;> simp

end GateSemProof

/-- The AND gate of `simplify_ite_gate` when exactly one of the branches is assigned. -/
theorem iteToAnd_sem (s : Solver) (β : Nat → Bool) (hA : Agree s β) (hD : GateSemProof.ValDom s) (g : Gate)
    (hg : GateSem β g) (hit : g.tag = ITE_GATE)
    (hone : (s.value g.rhs[1]! != 0) != (s.value g.rhs[2]! != 0)) :
    litVal β (iteToAnd g (s.value g.rhs[1]!) (s.value g.rhs[2]!)).1 =
      (litVal β (iteToAnd g (s.value g.rhs[1]!) (s.value g.rhs[2]!)).2.1 &&
        litVal β (iteToAnd g (s.value g.rhs[1]!) (s.value g.rhs[2]!)).2.2) := by
  exact iteToAnd_sem_dom s β hA hD g hg hit hone

/-- The cases of `rewrite_ite_gate` (`iteRewriteCases`): a merge (`some other`) makes `lhs` and
  `other` equal; a shrunken gate is the AND or XOR gate of the first two literals; otherwise the
  gate stays the ITE gate of the rewritten literals. -/
theorem iteRewriteCases_sem (β : Nat → Bool) (g : Gate) (dst src : Lit) (h3 : g.rhs.size = 3)
    (hg : GateSem β g) (hit : g.tag = ITE_GATE) (hcont : src ∈ g.rhs.toList)
    (hs : litVal β src = litVal β dst) :
    let k := iteRewriteCases g dst src
    (∀ other, k.2.2.2.2.2 = some other → litVal β g.lhs = litVal β other) ∧
    (k.2.2.2.2.2 = none → k.2.2.2.2.1 = true →
      (k.2.2.1 = AND_GATE ∨ k.2.2.1 = XOR_GATE) ∧ 2 ≤ k.2.1.size ∧
      litVal β k.1 = gateOut β k.2.2.1 #[k.2.1[0]!, k.2.1[1]!]) ∧
    (k.2.2.2.2.2 = none → k.2.2.2.2.1 = false →
      k.2.1.size = 3 ∧ k.1 = g.lhs ∧ litVal β g.lhs = gateOut β ITE_GATE k.2.1) := by
  obtain ⟨lhs, hash, tag, garbage, indexed, ⟨l⟩⟩ := g
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at h3
  simp only at hit; subst hit
  have hg' : litVal β lhs = if litVal β a then litVal β b else litVal β c := by
    have := hg; unfold GateSem at this; rw [gateOut_ite] at this; exact this
  have hc' : src = a ∨ src = b ∨ src = c := by simpa using hcont
  clear hg hcont
  dsimp only [iteRewriteCases]
  have e0 : (Array.mk [a, b, c])[0]! = a := rfl
  have e1 : (Array.mk [a, b, c])[1]! = b := rfl
  have e2 : (Array.mk [a, b, c])[2]! = c := rfl
  simp only [e0, e1, e2]
  by_cases hsa : src = a
  · rw [ite_eq_left (beq_iff_eq.mpr hsa)]
    rw [hsa] at hs
    by_cases hbp : dst = b
    · rw [ite_eq_left (beq_iff_eq.mpr hbp)]
      have f : litVal β b = litVal β dst := by rw [← hbp]
      revert f hs hg'
      simp [gateOut_and, gateOut_ite, litVal_NOT]
      cases litVal β a <;> cases litVal β b <;> cases litVal β c <;> cases litVal β dst <;> cases litVal β lhs <;>
        simp
    rw [ite_eq_right (mt beq_iff_eq.mp hbp)]
    by_cases hbn : NOT dst = b
    · rw [ite_eq_left (beq_iff_eq.mpr hbn)]
      have f : litVal β b = !litVal β dst := by rw [← hbn, litVal_NOT]
      revert f hs hg'
      simp [gateOut_and, gateOut_ite]
      cases litVal β a <;> cases litVal β b <;> cases litVal β c <;> cases litVal β dst <;> cases litVal β lhs <;>
        simp
    rw [ite_eq_right (mt beq_iff_eq.mp hbn)]
    by_cases hcp : dst = c
    · rw [ite_eq_left (beq_iff_eq.mpr hcp)]
      have f : litVal β c = litVal β dst := by rw [← hcp]
      revert f hs hg'
      simp [gateOut_and, gateOut_ite]
      cases litVal β a <;> cases litVal β b <;> cases litVal β c <;> cases litVal β dst <;> cases litVal β lhs <;>
        simp
    rw [ite_eq_right (mt beq_iff_eq.mp hcp)]
    by_cases hcn : NOT dst = c
    · rw [ite_eq_left (beq_iff_eq.mpr hcn)]
      have f : litVal β c = !litVal β dst := by rw [← hcn, litVal_NOT]
      revert f hs hg'
      simp [gateOut_and, gateOut_ite, litVal_NOT]
      cases litVal β a <;> cases litVal β b <;> cases litVal β c <;> cases litVal β dst <;> cases litVal β lhs <;>
        simp
    rw [ite_eq_right (mt beq_iff_eq.mp hcn)]
    have f : True := trivial
    revert f hs hg'
    simp [gateOut_and, gateOut_ite]
    cases litVal β a <;> cases litVal β b <;> cases litVal β c <;> cases litVal β dst <;> cases litVal β lhs <;>
      simp
  rw [ite_eq_right (mt beq_iff_eq.mp hsa)]
  by_cases hsb : src = b
  · rw [ite_eq_left (beq_iff_eq.mpr hsb)]
    rw [hsb] at hs
    by_cases hap : dst = a
    · rw [ite_eq_left (beq_iff_eq.mpr hap)]
      have f : litVal β a = litVal β dst := by rw [← hap]
      revert f hs hg'
      simp [gateOut_and, gateOut_ite, litVal_NOT]
      cases litVal β a <;> cases litVal β b <;> cases litVal β c <;> cases litVal β dst <;> cases litVal β lhs <;>
        simp
    rw [ite_eq_right (mt beq_iff_eq.mp hap)]
    by_cases han : NOT dst = a
    · rw [ite_eq_left (beq_iff_eq.mpr han)]
      have f : litVal β a = !litVal β dst := by rw [← han, litVal_NOT]
      revert f hs hg'
      simp [gateOut_and, gateOut_ite, litVal_NOT]
      cases litVal β a <;> cases litVal β b <;> cases litVal β c <;> cases litVal β dst <;> cases litVal β lhs <;>
        simp
    rw [ite_eq_right (mt beq_iff_eq.mp han)]
    by_cases hcp : dst = c
    · rw [ite_eq_left (beq_iff_eq.mpr hcp)]
      have f : litVal β c = litVal β dst := by rw [← hcp]
      revert f hs hg'
      simp [gateOut_and, gateOut_ite]
      cases litVal β a <;> cases litVal β b <;> cases litVal β c <;> cases litVal β dst <;> cases litVal β lhs <;>
        simp
    rw [ite_eq_right (mt beq_iff_eq.mp hcp)]
    by_cases hcn : NOT dst = c
    · rw [ite_eq_left (beq_iff_eq.mpr hcn)]
      have f : litVal β c = !litVal β dst := by rw [← hcn, litVal_NOT]
      revert f hs hg'
      simp [gateOut_xor, gateOut_ite, parity]
      cases litVal β a <;> cases litVal β b <;> cases litVal β c <;> cases litVal β dst <;> cases litVal β lhs <;>
        simp
    rw [ite_eq_right (mt beq_iff_eq.mp hcn)]
    have f : True := trivial
    revert f hs hg'
    simp [gateOut_and, gateOut_ite]
    cases litVal β a <;> cases litVal β b <;> cases litVal β c <;> cases litVal β dst <;> cases litVal β lhs <;>
      simp
  rw [ite_eq_right (mt beq_iff_eq.mp hsb)]
  have hsc : src = c := by
    rcases hc' with h | h | h
    · exact absurd h hsa
    · exact absurd h hsb
    · exact h
  rw [hsc] at hs
  by_cases hap : dst = a
  · rw [ite_eq_left (beq_iff_eq.mpr hap)]
    have f : litVal β a = litVal β dst := by rw [← hap]
    revert f hs hg'
    simp [gateOut_and, gateOut_ite]
    cases litVal β a <;> cases litVal β b <;> cases litVal β c <;> cases litVal β dst <;> cases litVal β lhs <;>
      simp
  rw [ite_eq_right (mt beq_iff_eq.mp hap)]
  by_cases han : NOT dst = a
  · rw [ite_eq_left (beq_iff_eq.mpr han)]
    have f : litVal β a = !litVal β dst := by rw [← han, litVal_NOT]
    revert f hs hg'
    simp [gateOut_and, gateOut_ite, litVal_NOT]
    cases litVal β a <;> cases litVal β b <;> cases litVal β c <;> cases litVal β dst <;> cases litVal β lhs <;>
      simp
  rw [ite_eq_right (mt beq_iff_eq.mp han)]
  by_cases hbp : dst = b
  · rw [ite_eq_left (beq_iff_eq.mpr hbp)]
    have f : litVal β b = litVal β dst := by rw [← hbp]
    revert f hs hg'
    simp [gateOut_and, gateOut_ite]
    cases litVal β a <;> cases litVal β b <;> cases litVal β c <;> cases litVal β dst <;> cases litVal β lhs <;>
      simp
  rw [ite_eq_right (mt beq_iff_eq.mp hbp)]
  by_cases hbn : NOT dst = b
  · rw [ite_eq_left (beq_iff_eq.mpr hbn)]
    have f : litVal β b = !litVal β dst := by rw [← hbn, litVal_NOT]
    revert f hs hg'
    simp [gateOut_xor, gateOut_ite, parity, litVal_NOT]
    cases litVal β a <;> cases litVal β b <;> cases litVal β c <;> cases litVal β dst <;> cases litVal β lhs <;>
      simp
  rw [ite_eq_right (mt beq_iff_eq.mp hbn)]
  have f : True := trivial
  revert f hs hg'
  simp [gateOut_and, gateOut_ite]
  cases litVal β a <;> cases litVal β b <;> cases litVal β c <;> cases litVal β dst <;> cases litVal β lhs <;>
    simp

/-- The two literals of the shrunken gate of `rewrite_ite_gate` (`iteShrinkSet`): sorted, and for
  an XOR gate positive with the left-hand side negated accordingly. -/
theorem iteShrink_sem (β : Nat → Bool) (newLhs r0 r1 : Lit) (newTag : Nat)
    (ht : newTag = AND_GATE ∨ newTag = XOR_GATE) (hg : litVal β newLhs = gateOut β newTag #[r0, r1]) :
    let a := if r0 > r1 then r1 else r0
    let b := if r0 > r1 then r0 else r1
    let x : Lit × Lit × Lit :=
      if newTag == XOR_GATE then
        ((if NEGATED a != NEGATED b then NOT newLhs else newLhs), (if NEGATED a then NOT a else a),
          (if NEGATED b then NOT b else b))
      else (newLhs, a, b)
    litVal β x.1 = gateOut β newTag #[x.2.1, x.2.2] := by
  dsimp only
  rcases ht with rfl | rfl
  · simp only [show (AND_GATE == XOR_GATE) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [hg, gateOut_and, gateOut_and]
    split <;> simp [Bool.and_comm]
  · simp only [beq_self_eq_true, ↓reduceIte]
    rw [gateOut_xor] at hg ⊢
    have hl : ∀ x : Lit, litVal β (if NEGATED x then NOT x else x) = (litVal β x ^^ NEGATED x) := by
      intro x; cases NEGATED x <;> simp [litVal_NOT]
    have hn : ∀ x : Lit, ∀ c : Bool, litVal β (if c then NOT x else x) = (litVal β x ^^ c) := by
      intro x c; cases c <;> simp [litVal_NOT]
    split <;>
    · rw [hn]
      simp [hl, hg, parity]
      cases litVal β r0 <;> cases litVal β r1 <;> cases NEGATED r0 <;> cases NEGATED r1 <;> simp

end Closure
end LeanKissat
