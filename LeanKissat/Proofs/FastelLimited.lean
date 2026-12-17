import LeanKissat.Proofs.FastelCountLL

/-!
# Counting the resolvents of a pivot (`resolvents_limited`)

The counting steps (`can_fast_resolve`) keep the invariant `FA` and the frame `CRF` (the watches of
the literals of the pivot are unchanged), so the loops of `resolvents_limited` over the watches taken
at the start are the loops of C.
-/

namespace LeanKissat
namespace Solver
section FastelLimited
variable {Φ : (Nat → Bool) → Prop}

theorem cfr_bb {t : Solver} {x w0 w1 : UInt32} (h0 : watchIsBinary w0 = true) (h1 : watchIsBinary w1 = true) :
    t.canFastResolve x w0 w1 = t.canFastResolveBinaryBinary (watchLit w0) (watchLit w1) := by
  unfold canFastResolve; simp [h0, h1]

theorem cfr_bl {t : Solver} {x w0 w1 : UInt32} (h0 : watchIsBinary w0 = true) (h1 : watchIsBinary w1 = false) :
    t.canFastResolve x w0 w1 = t.canFastResolveBinaryLarge x (watchLit w0) (watchRef w1) := by
  unfold canFastResolve; simp [h0, h1]

theorem cfr_lb {t : Solver} {x w0 w1 : UInt32} (h0 : watchIsBinary w0 = false) (h1 : watchIsBinary w1 = true) :
    t.canFastResolve x w0 w1 = t.canFastResolveBinaryLarge x (watchLit w1) (watchRef w0) := by
  unfold canFastResolve; simp [h0, h1]

theorem cfr_ll {t : Solver} {x w0 w1 : UInt32} (h0 : watchIsBinary w0 = false) (h1 : watchIsBinary w1 = false) :
    t.canFastResolve x w0 w1 = t.canFastResolveLargeLarge x (watchRef w0) (watchRef w1) := by
  unfold canFastResolve; simp [h0, h1]

/-- `can_fast_resolve` on the watch `w0` of `LIT x` and the watch `w1` of `NOT (LIT x)`. -/
theorem cfr_step {E t : Solver} {T0 : List Lit} (h : FA Φ E T0 t) {x : UInt32} (hx : x.toNat < t.vars.toNat)
    {w0 w1 : UInt32} (hw0 : w0 ∈ ((fv t).watchesOf (LIT x)).data.toList)
    (hw1 : w1 ∈ ((fv t).watchesOf (NOT (LIT x))).data.toList) :
    CntOut Φ E T0 x t (t.canFastResolve x w0 w1).2 := by
  have hv30 : t.vars.toNat < 2 ^ 30 := h.di.shd.inv.ws.varsBound
  have hL : IDX (LIT x) = x := IDX_LIT' x (by omega)
  have hvL : (fv t).ValidLit (LIT x) := by unfold ValidLit; rw [hL]; exact hx
  have hvN : (fv t).ValidLit (NOT (LIT x)) := by unfold ValidLit; rw [IDX_NOT, hL]; exact hx
  have W0 := h.di.wof hvL hw0
  have W1 := h.di.wof hvN hw1
  cases hb0 : watchIsBinary w0 <;> cases hb1 : watchIsBinary w1
  · obtain ⟨r0, rd0, g0⟩ := W0.2 hb0
    obtain ⟨r1, rd1, g1⟩ := W1.2 hb1
    rw [cfr_ll hb0 hb1]
    exact cfrLL_spec h hL r0 r1 rd0 rd1 g0 g1
  · obtain ⟨r0, rd0, g0⟩ := W0.2 hb0
    rw [cfr_lb hb0 hb1]
    exact cfrBL_spec h (P := NOT (LIT x)) (by rw [IDX_NOT, hL]) (W1.1 hb1) r0 rd0
      (fun e => by rw [NOT_NOT]; exact g0 e)
  · obtain ⟨r1, rd1, g1⟩ := W1.2 hb1
    rw [cfr_bl hb0 hb1]
    exact cfrBL_spec h hL (W0.1 hb0) r1 rd1 g1
  · rw [cfr_bb hb0 hb1]
    exact cfrBB_spec h hL (W0.1 hb0) (W1.1 hb1)

theorem fv_mem_of' {s3 t : Solver} {x : UInt32} (X : CRF x s3 t) {l : Lit} (hl : IDX l = x)
    (hlt : l.toNat < 2 * s3.vars.toNat) (hk : ∀ w ∈ (s3.watchesOf l).data.toList, keepW s3.flags w = true)
    {w : UInt32} (hw : w ∈ (s3.watchesOf l).data.toList) : w ∈ ((fv t).watchesOf l).data.toList := by
  rw [fv_watchesOf_lo t (by rw [X.vars]; exact hlt), X.wx l hl, fvL_data, List.mem_filter, keepW_congr X.elim]
  exact ⟨hw, hk w hw⟩

theorem CntOut.pre' {E t t1 t' : Solver} {T0 : List Lit} {x : UInt32} (X : CRF x t t1) (h : CntOut Φ E T0 x t1 t') :
    CntOut Φ E T0 x t t' :=
  ⟨h.1, fun e => let ⟨F, Y⟩ := h.2 e; ⟨F, X.trans Y⟩⟩

/-- The inner loop of `resolvents_limited` over the watches of `NOT (LIT x)` in `s3`. -/
theorem rlInner_spec {E s3 : Solver} {T0 : List Lit} {x : UInt32} (W : XW s3 x) (hv : s3.vars.toNat < 2 ^ 30)
    {cw : UInt32} (hcw : cw ∈ (s3.watchesOf (LIT x)).data.toList) (limit : Nat) (j resolved : Nat) (t : Solver)
    (hF : FA Φ E T0 t) (hX : CRF x s3 t) :
    CntOut Φ E T0 x s3 (resolventsLimitedInner x limit cw (s3.watchesOf (NOT (LIT x))) j resolved t).2 ∧
    ((resolventsLimitedInner x limit cw (s3.watchesOf (NOT (LIT x))) j resolved t).1 ≠ none →
      (resolventsLimitedInner x limit cw (s3.watchesOf (NOT (LIT x))) j resolved t).2.inconsistent = false) := by
  have hL : IDX (LIT x) = x := IDX_LIT' x (by have := W.lt; omega)
  rw [resolventsLimitedInner]
  split
  · rename_i hj
    have hw1 : (s3.watchesOf (NOT (LIT x)))[j] ∈ ((fv t).watchesOf (NOT (LIT x))).data.toList :=
      fv_mem_of' hX (by rw [IDX_NOT, hL]) (W.lit hv (by rw [IDX_NOT, hL]))
        (W.keep _ (by rw [IDX_NOT, hL])) (wv_mem _ j hj)
    have hw0 : cw ∈ ((fv t).watchesOf (LIT x)).data.toList :=
      fv_mem_of' hX hL (W.lit hv hL) (W.keep _ hL) hcw
    have S := (cfr_step hF (by rw [hX.vars]; exact W.lt) hw0 hw1).pre' hX
    generalize t.canFastResolve x cw (s3.watchesOf (NOT (LIT x)))[j] = p at S ⊢
    obtain ⟨b, s⟩ := p
    dsimp only at S ⊢
    have key : ∀ (c : Bool) (r' : Nat), CntOut Φ E T0 x s3
        (if c = true then ((none : Option Nat), s) else if s.inconsistent = true then (none, s)
          else resolventsLimitedInner x limit cw (s3.watchesOf (NOT (LIT x))) (j + 1) r' s).2 ∧
        ((if c = true then ((none : Option Nat), s) else if s.inconsistent = true then (none, s)
          else resolventsLimitedInner x limit cw (s3.watchesOf (NOT (LIT x))) (j + 1) r' s).1 ≠ none →
        (if c = true then ((none : Option Nat), s) else if s.inconsistent = true then (none, s)
          else resolventsLimitedInner x limit cw (s3.watchesOf (NOT (LIT x))) (j + 1) r' s).2.inconsistent = false) := by
      intro c r'
      cases c
      · rw [ite_eq_right (by simp)]
        by_cases hi : s.inconsistent = true
        · rw [ite_eq_left hi]; exact ⟨S, fun e => absurd rfl e⟩
        · rw [ite_eq_right hi]
          obtain ⟨F, X⟩ := S.2 (by simpa using hi)
          exact rlInner_spec W hv hcw limit (j + 1) r' s F X
      · rw [ite_eq_left rfl]; exact ⟨S, fun e => absurd rfl e⟩
    exact key _ _
  · exact ⟨CntOut.of hF hX, fun _ => hF.incons⟩
termination_by (s3.watchesOf (NOT (LIT x))).size - j

/-- The outer loop of `resolvents_limited` over the watches of `LIT x` in `s3`. -/
theorem rlOuter_spec {E s3 : Solver} {T0 : List Lit} {x : UInt32} (W : XW s3 x) (hv : s3.vars.toNat < 2 ^ 30)
    (limit : Nat) (i resolved : Nat) (t : Solver) (hF : FA Φ E T0 t) (hX : CRF x s3 t) :
    CntOut Φ E T0 x s3
      (resolventsLimitedOuter x limit (s3.watchesOf (LIT x)) (s3.watchesOf (NOT (LIT x))) i resolved t).2 ∧
    ((resolventsLimitedOuter x limit (s3.watchesOf (LIT x)) (s3.watchesOf (NOT (LIT x))) i resolved t).1 = true →
      (resolventsLimitedOuter x limit (s3.watchesOf (LIT x)) (s3.watchesOf (NOT (LIT x))) i resolved t).2.inconsistent =
        false) := by
  rw [resolventsLimitedOuter]
  split
  · rename_i hi
    have I := rlInner_spec W hv (wv_mem _ i hi) limit 0 resolved t hF hX
    generalize resolventsLimitedInner x limit (s3.watchesOf (LIT x))[i] (s3.watchesOf (NOT (LIT x))) 0 resolved t = p at I ⊢
    obtain ⟨o, s⟩ := p
    dsimp only at I ⊢
    cases o with
    | none => exact ⟨I.1, fun e => absurd e (by simp)⟩
    | some r =>
      dsimp only
      have hi' := I.2 (by simp)
      obtain ⟨F, X⟩ := I.1.2 hi'
      exact rlOuter_spec W hv limit (i + 1) r s F X
  · exact ⟨CntOut.of hF hX, fun _ => hF.incons⟩
termination_by (s3.watchesOf (LIT x)).size - i

/-- `resolvents_limited`: the counting keeps `FA` and the frame, unless it finds the formula
  unsatisfiable; when the resolvents are limited, the state is consistent. -/
theorem resolventsLimited_spec {E s : Solver} {T0 : List Lit} (h : FA Φ E T0 s) {x : UInt32} (W : XW s x)
    (limit : Nat) :
    CntOut Φ E T0 x s (s.resolventsLimited x limit).2 ∧
    ((s.resolventsLimited x limit).1 = true → (s.resolventsLimited x limit).2.inconsistent = false) := by
  unfold resolventsLimited
  exact rlOuter_spec W h.di.shd.inv.ws.varsBound limit 0 0 s h (CRF.refl x s)

theorem XW.crf {s t : Solver} {x : UInt32} (W : XW s x) (X : CRF x s t) : XW t x :=
  ⟨by rw [X.vars]; exact W.lt, fun l hl w hw => by
      rw [X.wx l hl] at hw; rw [keepW_congr X.elim]; exact W.keep l hl w hw,
    fun l hl w hw hb => by rw [X.wx l hl] at hw; exact X.refs _ (W.refs l hl w hw hb)⟩

end FastelLimited
end Solver
end LeanKissat
