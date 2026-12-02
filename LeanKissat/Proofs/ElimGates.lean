import LeanKissat.Proofs.ElimGateIte

/-!
# `kissat_find_gates` (gates.c)
-/

namespace LeanKissat
namespace Solver

section Gates
variable {Φ : (Nat → Bool) → Prop}

theorem gates_eta (g : Gates) : (⟨g.g0, g.g1, g.resolveGate⟩ : Gates) = g := rfl

theorem gates_swap_swap (g : Gates) : (⟨g.g1, g.g0, g.resolveGate⟩ : Gates).swap = g := rfl

/-- The outcome of `kissat_find_gates`. -/
structure FGOut (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat) (conn : Bool) (s : Solver) (lit : Lit)
    (r : Bool × Gates × Solver) : Prop where
  di : DI Φ S P conn r.2.2
  fr : GFr s r.2.2
  asg : r.2.2.asg = s.asg
  gate : r.1 = true → GateOK r.2.2 lit r.2.1
  empty : r.1 = false → r.2.1.g0 = #[] ∧ r.2.1.g1 = #[]

theorem findGates_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} (D : DI Φ S P conn s) {lit : Lit}
    (hv : s.ValidLit lit) (hun : ¬ s.IsTrue lit ∧ ¬ s.IsFalse lit) (h0 : ∀ j, s.marks.get! j = 0) :
    FGOut Φ S P conn s lit (s.findGates lit) := by
  have hvn : s.ValidLit (NOT lit) := by unfold ValidLit at hv ⊢; rw [IDX_NOT]; exact hv
  have hunn : ¬ s.IsTrue (NOT lit) ∧ ¬ s.IsFalse (NOT lit) := by
    have hc := D.core
    refine ⟨fun h => hun.2 ?_, fun h => hun.1 ?_⟩
    · have := (hc.valCons (NOT lit)).1.mp h; rwa [NOT_NOT] at this
    · exact (hc.valCons lit).1.mpr h
  unfold findGates
  dsimp only
  split
  · exact ⟨D, GFr.refl s, rfl, fun h => absurd h (by simp), fun _ => ⟨rfl, rfl⟩⟩
  split
  · exact ⟨D, GFr.refl s, rfl, fun h => absurd h (by simp), fun _ => ⟨rfl, rfl⟩⟩
  -- equivalence gates
  obtain ⟨E1, E2, E3⟩ := findEquivalenceGate_spec D hv h0
  generalize s.findEquivalenceGate lit {} = r at E1 E2 E3 ⊢
  obtain ⟨re, ge, se⟩ := r
  dsimp only at E1 E2 E3 ⊢
  subst E1
  cases re
  · simp only [Bool.false_eq_true, ite_false]
    rw [E2 rfl]
    -- and gates
    obtain ⟨A1, A2, Aa, A3, A4⟩ := findAndGate_spec D hv h0 false
    generalize se.findAndGate lit false {} = r at A1 A2 Aa A3 A4 ⊢
    obtain ⟨ra, ga, sa⟩ := r
    dsimp only at A1 A2 Aa A3 A4 ⊢
    cases ra
    · simp only [Bool.false_eq_true, ite_false]
      rw [A3 rfl]
      have hva : sa.ValidLit (NOT lit) := by unfold ValidLit at hvn ⊢; rw [A2.vars]; exact hvn
      have h0a : ∀ j, sa.marks.get! j = 0 := fun j => by rw [A2.marks]; exact h0 j
      have hTa : ∀ v, sa.IsTrue v ↔ se.IsTrue v := fun v => by unfold IsTrue; rw [Aa]
      have hFa : ∀ v, sa.IsFalse v ↔ se.IsFalse v := fun v => by unfold IsFalse; rw [Aa]
      obtain ⟨B1, B2, Ba, B3, B4⟩ := findAndGate_spec A1 hva h0a true
      generalize sa.findAndGate (NOT lit) true {} = r at B1 B2 Ba B3 B4 ⊢
      obtain ⟨rb, gb, sb⟩ := r
      dsimp only at B1 B2 Ba B3 B4 ⊢
      have Fb : GFr se sb := A2.trans B2
      have hab : sb.asg = se.asg := Ba.trans Aa
      cases rb
      · simp only [Bool.false_eq_true, ite_false]
        rw [B3 rfl]
        -- if-then-else gates
        have hvb : sb.ValidLit lit := by unfold ValidLit at hv ⊢; rw [Fb.vars]; exact hv
        have hunb : ¬ sb.IsTrue lit ∧ ¬ sb.IsFalse lit := by
          refine ⟨fun h => hun.1 ?_, fun h => hun.2 ?_⟩
          · unfold IsTrue at h ⊢; rw [hab] at h; exact h
          · unfold IsFalse at h ⊢; rw [hab] at h; exact h
        obtain ⟨I1, I2, Ia, I3, I4⟩ := findIfThenElseGate_spec B1 hvb hunb false {} rfl rfl
        generalize sb.findIfThenElseGate lit false {} = r at I1 I2 Ia I3 I4 ⊢
        obtain ⟨ri, gi, si⟩ := r
        dsimp only at I1 I2 Ia I3 I4 ⊢
        have Fi : GFr se si := Fb.trans I2
        have hai : si.asg = se.asg := Ia.trans hab
        cases ri
        · simp only [Bool.false_eq_true, ite_false]
          obtain ⟨e0, e1⟩ := I3 rfl
          have hvi : si.ValidLit (NOT lit) := by unfold ValidLit at hvn ⊢; rw [Fi.vars]; exact hvn
          have huni : ¬ si.IsTrue (NOT lit) ∧ ¬ si.IsFalse (NOT lit) := by
            refine ⟨fun h => hunn.1 ?_, fun h => hunn.2 ?_⟩
            · unfold IsTrue at h ⊢; rw [hai] at h; exact h
            · unfold IsFalse at h ⊢; rw [hai] at h; exact h
          obtain ⟨J1, J2, Ja, J3, J4⟩ := findIfThenElseGate_spec I1 hvi huni true gi e0 e1
          generalize si.findIfThenElseGate (NOT lit) true gi = r at J1 J2 Ja J3 J4 ⊢
          obtain ⟨rj, gj, sj⟩ := r
          dsimp only at J1 J2 Ja J3 J4 ⊢
          exact ⟨J1, Fi.trans J2, Ja.trans hai, fun h => (J4 h).swap, J3⟩
        · simp only [ite_true]
          exact ⟨I1, Fi, hai, fun _ => I4 rfl, fun h => absurd h (by simp)⟩
      · simp only [ite_true]
        exact ⟨B1, Fb, hab, fun _ => (B4 rfl).swap, fun h => absurd h (by simp)⟩
    · simp only [ite_true]
      exact ⟨A1, A2, Aa, fun _ => A4 rfl, fun h => absurd h (by simp)⟩
  · simp only [ite_true]
    exact ⟨D, GFr.refl se, rfl, fun _ => E3 rfl, fun h => absurd h (by simp)⟩

/-! ### Antecedents -/

/-- Every watch is an antecedent or a gate, as many times as it occurs. -/
theorem antecedentsLoop_count (ws : WVec) (gs : Array UInt32) :
    ∀ m w j (out : Array UInt32), ws.size - w = m → ∀ x : UInt32,
      out.toList.count x + (ws.data.toList.drop w).count x ≤
        (antecedentsLoop ws gs w j out).toList.count x + (gs.toList.drop j).count x := by
  intro m
  induction m with
  | zero =>
    intro w j out hm x
    rw [antecedentsLoop, dite_eq_right (by omega)]
    have hsz : ws.size = ws.data.size := rfl
    have : ws.data.toList.drop w = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [this]; simp
  | succ m ih =>
    intro w j out hm x
    have hw : w < ws.size := by omega
    rw [antecedentsLoop, dite_eq_left hw]
    dsimp only
    have hd : ws.data.toList.drop w = ws[w] :: ws.data.toList.drop (w + 1) := wvec_drop_cons ws hw
    split
    · rename_i hm'
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm'
      obtain ⟨hj, he⟩ := hm'
      have hg : gs.toList.drop j = gs[j]! :: gs.toList.drop (j + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hj), getElem!_pos gs j hj]; simp
      have := ih (w + 1) (j + 1) out (by omega) x
      rw [hd, hg, List.count_cons, List.count_cons, he]
      omega
    · have := ih (w + 1) j (out.push ws[w]) (by omega) x
      rw [Array.toList_push, List.count_append] at this
      rw [hd, List.count_cons]
      simp only [List.count_singleton] at this
      split <;> split at this <;> omega

theorem getAntecedents_count (s : Solver) (lit : Lit) (g : Gates) (x : UInt32) :
    (s.watchesOf lit).data.toList.count x ≤ (s.getAntecedents lit g).1.toList.count x + g.g0.toList.count x ∧
    (s.watchesOf (NOT lit)).data.toList.count x ≤ (s.getAntecedents lit g).2.toList.count x + g.g1.toList.count x := by
  have h1 := antecedentsLoop_count (s.watchesOf lit) g.g0 _ 0 0 #[] rfl x
  have h2 := antecedentsLoop_count (s.watchesOf (NOT lit)) g.g1 _ 0 0 #[] rfl x
  simp only [List.count_nil, List.drop_zero, Nat.zero_add] at h1 h2
  exact ⟨h1, h2⟩

theorem antecedentsLoop_mem (ws : WVec) (gs : Array UInt32) :
    ∀ m w j (out : Array UInt32), ws.size - w = m → ∀ x ∈ (antecedentsLoop ws gs w j out).toList,
      x ∈ out.toList ∨ x ∈ ws.data.toList := by
  intro m
  induction m with
  | zero =>
    intro w j out hm x hx
    rw [antecedentsLoop, dite_eq_right (by omega)] at hx
    exact Or.inl hx
  | succ m ih =>
    intro w j out hm x hx
    have hw : w < ws.size := by omega
    rw [antecedentsLoop, dite_eq_left hw] at hx
    dsimp only at hx
    split at hx
    · exact ih (w + 1) (j + 1) out (by omega) x hx
    · rcases ih (w + 1) j (out.push ws[w]) (by omega) x hx with h | h
      · rw [Array.toList_push] at h
        rcases List.mem_append.mp h with h | h
        · exact Or.inl h
        · simp at h; subst h; exact Or.inr (wvec_mem hw)
      · exact Or.inr h

theorem getAntecedents_mem (s : Solver) (lit : Lit) (g : Gates) :
    (∀ x ∈ (s.getAntecedents lit g).1.toList, x ∈ (s.watchesOf lit).data.toList) ∧
    (∀ x ∈ (s.getAntecedents lit g).2.toList, x ∈ (s.watchesOf (NOT lit)).data.toList) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases antecedentsLoop_mem (s.watchesOf lit) g.g0 _ 0 0 #[] rfl x hx with h | h
    · simp at h
    · exact h
  · rcases antecedentsLoop_mem (s.watchesOf (NOT lit)) g.g1 _ 0 0 #[] rfl x hx with h | h
    · simp at h
    · exact h

theorem Cov2.symm {t : Solver} {Rs : List (List Lit)} {lit : Lit} {C D : List Lit} (h : Cov2 t Rs (NOT lit) D C) :
    Cov2 t Rs lit C D := by
  intro τ hn ht hr
  rcases h τ hn ht hr with ⟨x, hx, hne, hv⟩ | ⟨y, hy, hne, hv⟩
  · exact Or.inr ⟨x, hx, hne, hv⟩
  · rw [NOT_NOT] at hne; exact Or.inl ⟨y, hy, hne, hv⟩

theorem ResV.not {t : Solver} {lit : Lit} {R : List Lit} (h : ResV Φ t (NOT lit) R) : ResV Φ t lit R :=
  ⟨h.imp, h.nodup, h.taut, h.valid, h.act, fun x hx => by rw [← IDX_NOT lit]; exact h.var x hx⟩

theorem ResV.toNot {t : Solver} {lit : Lit} {R : List Lit} (h : ResV Φ t lit R) : ResV Φ t (NOT lit) R :=
  ⟨h.imp, h.nodup, h.taut, h.valid, h.act, fun x hx => by rw [IDX_NOT lit]; exact h.var x hx⟩

end Gates

end Solver
end LeanKissat
