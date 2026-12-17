import LeanKissat.Proofs.FastelLL

/-!
# The loops of `do_fast_eliminate`

All pairs of a clause of `LIT x` and a clause of `NOT (LIT x)` are resolved (`do_fast_resolve`);
the loops end on an inconsistency or with all pairs covered by the resolvents, and then the clauses
of `x` are deleted (`fdwTail_FA`).
-/

namespace LeanKissat
namespace Solver
section FastelElim
variable {Φ : (Nat → Bool) → Prop}

theorem SOut.mono {E t t' : Solver} {T0 : List Lit} {x : UInt32} {K K' : Solver → List (List Lit) → Prop}
    (h : SOut Φ E T0 x t t' K) (hK : ∀ Rn, K t' Rn → K' t' Rn) : SOut Φ E T0 x t t' K' := by
  refine ⟨h.1, fun e => ?_⟩
  obtain ⟨F, X, Rn, hv, hs, hk⟩ := h.2 e
  exact ⟨F, X, Rn, hv, hs, fun o => hK Rn (hk o)⟩

/-- The pair of the watch `w0` of `L` and the watch `w1` of `NOT L` is covered by the resolvents
  `Rs`. -/
def PC (t : Solver) (Rs : List (List Lit)) (L : Lit) (w0 w1 : UInt32) : Prop :=
  wlive (fv t) w0 → wlive (fv t) w1 → Cov2 (fv t) Rs L (wcl (fv t) L w0) (wcl (fv t) (NOT L) w1)

theorem PC.rs {t : Solver} {Rs Rs' : List (List Lit)} {L : Lit} {w0 w1 : UInt32} (h : PC t Rs L w0 w1)
    (hR : ∀ R ∈ Rs, R ∈ Rs') : PC t Rs' L w0 w1 :=
  fun l0 l1 => (h l0 l1).mono (fun _ hy => hy) hR

theorem pc_mono {x : UInt32} {t t' : Solver} (X : XRF x t t') {L : Lit} {w0 w1 : UInt32}
    (h0 : watchIsBinary w0 = false → watchRef w0 ∈ t.refsL) (h1 : watchIsBinary w1 = false → watchRef w1 ∈ t.refsL)
    {Rs Rs' : List (List Lit)} (hR : ∀ R ∈ Rs, R ∈ Rs') (h : PC t Rs L w0 w1) : PC t' Rs' L w0 w1 := by
  have key : ∀ (w : UInt32) (l : Lit), (watchIsBinary w = false → watchRef w ∈ t.refsL) → wlive (fv t') w →
      wlive (fv t) w ∧ wcl (fv t') l w = wcl (fv t) l w := by
    intro w l hr hl
    cases hb : watchIsBinary w
    · have hl' : t'.LiveRef (watchRef w) := hl.resolve_left (by simp [hb])
      obtain ⟨a, b⟩ := X.liveb _ (hr hb) hl'
      refine ⟨Or.inr a, ?_⟩
      unfold wcl; simp only [hb, Bool.false_eq_true, ite_false]; exact b
    · exact ⟨Or.inl hb, by unfold wcl; simp only [hb, ite_true]⟩
  intro l0 l1
  obtain ⟨a0, e0⟩ := key w0 L h0 l0
  obtain ⟨a1, e1⟩ := key w1 (NOT L) h1 l1
  rw [e0, e1]
  exact (h a0 a1).mono (fun y hy => X.tru y hy) hR

theorem dfr_bb {t : Solver} {x w0 w1 : UInt32} (h0 : watchIsBinary w0 = true) (h1 : watchIsBinary w1 = true) :
    t.doFastResolve x w0 w1 = t.doFastResolveBinaryBinary (watchLit w0) (watchLit w1) := by
  unfold doFastResolve; simp [h0, h1]

theorem dfr_bl {t : Solver} {x w0 w1 : UInt32} (h0 : watchIsBinary w0 = true) (h1 : watchIsBinary w1 = false) :
    t.doFastResolve x w0 w1 = t.doFastResolveBinaryLarge x (watchLit w0) (watchRef w1) := by
  unfold doFastResolve; simp [h0, h1]

theorem dfr_lb {t : Solver} {x w0 w1 : UInt32} (h0 : watchIsBinary w0 = false) (h1 : watchIsBinary w1 = true) :
    t.doFastResolve x w0 w1 = t.doFastResolveBinaryLarge x (watchLit w1) (watchRef w0) := by
  unfold doFastResolve; simp [h0, h1]

theorem dfr_ll {t : Solver} {x w0 w1 : UInt32} (h0 : watchIsBinary w0 = false) (h1 : watchIsBinary w1 = false) :
    t.doFastResolve x w0 w1 = t.doFastResolveLargeLarge x (watchRef w0) (watchRef w1) := by
  unfold doFastResolve; simp [h0, h1]

/-- `do_fast_resolve` on the watch `w0` of `LIT x` and the watch `w1` of `NOT (LIT x)`. -/
theorem dfr_step {E t : Solver} {T0 : List Lit} (h : FA Φ E T0 t) {x : UInt32} (hx : x.toNat < t.vars.toNat)
    {w0 w1 : UInt32} (hw0 : w0 ∈ ((fv t).watchesOf (LIT x)).data.toList)
    (hw1 : w1 ∈ ((fv t).watchesOf (NOT (LIT x))).data.toList) :
    SOut Φ E T0 x t (t.doFastResolve x w0 w1) (fun t' Rn => PC t' Rn (LIT x) w0 w1) := by
  have hv30 : t.vars.toNat < 2 ^ 30 := h.di.shd.inv.ws.varsBound
  have hL : IDX (LIT x) = x := IDX_LIT' x (by omega)
  have hvL : (fv t).ValidLit (LIT x) := by unfold ValidLit; rw [hL]; exact hx
  have hvN : (fv t).ValidLit (NOT (LIT x)) := by unfold ValidLit; rw [IDX_NOT, hL]; exact hx
  have W0 := h.di.wof hvL hw0
  have W1 := h.di.wof hvN hw1
  cases hb0 : watchIsBinary w0 <;> cases hb1 : watchIsBinary w1
  · obtain ⟨r0, rd0, g0⟩ := W0.2 hb0
    obtain ⟨r1, rd1, g1⟩ := W1.2 hb1
    rw [dfr_ll hb0 hb1]
    refine (dfrLL_spec h hL r0 r1 rd0 rd1 g0 g1).mono (fun Rn hK l0 l1 => ?_)
    unfold wcl; simp only [hb0, hb1, Bool.false_eq_true, ite_false]
    exact hK (l0.resolve_left (by simp [hb0])) (l1.resolve_left (by simp [hb1]))
  · obtain ⟨r0, rd0, g0⟩ := W0.2 hb0
    rw [dfr_lb hb0 hb1]
    refine (dfrBL_spec h (P := NOT (LIT x)) (by rw [IDX_NOT, hL]) (W1.1 hb1) r0 rd0
      (fun e => by rw [NOT_NOT]; exact g0 e)).mono (fun Rn hK l0 _ => ?_)
    unfold wcl; simp only [hb0, hb1, Bool.false_eq_true, ite_false, ite_true]
    exact cov2_symm (hK (l0.resolve_left (by simp [hb0])))
  · obtain ⟨r1, rd1, g1⟩ := W1.2 hb1
    rw [dfr_bl hb0 hb1]
    refine (dfrBL_spec h hL (W0.1 hb0) r1 rd1 g1).mono (fun Rn hK _ l1 => ?_)
    unfold wcl; simp only [hb0, hb1, Bool.false_eq_true, ite_false, ite_true]
    exact hK (l1.resolve_left (by simp [hb1]))
  · rw [dfr_bb hb0 hb1]
    refine (dfrBB_spec h hL (W0.1 hb0) (W1.1 hb1)).mono (fun Rn hK _ _ => ?_)
    unfold wcl; simp only [hb0, hb1, ite_true]
    exact hK

theorem wv_mem (ws : WVec) (j : Nat) (h : j < ws.size) : ws[j] ∈ ws.data.toList := by
  show ws.data[j] ∈ ws.data.toList
  exact Array.getElem_mem_toList h

theorem mem_take_succ_wv (ws : WVec) (j : Nat) (h : j < ws.size) (b : UInt32) :
    b ∈ ws.data.toList.take (j + 1) ↔ b ∈ ws.data.toList.take j ∨ b = ws[j] := by
  have e : ws.data.toList[j]? = some ws[j] := by
    show ws.data.toList[j]? = some ws.data[j]
    rw [List.getElem?_eq_getElem (by rw [Array.length_toList]; exact h)]; simp; rfl
  rw [List.take_add_one, List.mem_append, e]; simp

theorem mem_take_all_wv (ws : WVec) (j : Nat) (h : ws.size ≤ j) (b : UInt32) :
    b ∈ ws.data.toList.take j ↔ b ∈ ws.data.toList := by
  rw [List.take_of_length_le (by rw [Array.length_toList]; exact h)]

theorem fv_mem_of {s3 t : Solver} {x : UInt32} (X : XRF x s3 t) {l : Lit} (hl : IDX l = x)
    (hlt : l.toNat < 2 * s3.vars.toNat) (hk : ∀ w ∈ (s3.watchesOf l).data.toList, keepW s3.flags w = true)
    {w : UInt32} (hw : w ∈ (s3.watchesOf l).data.toList) : w ∈ ((fv t).watchesOf l).data.toList := by
  rw [fv_watchesOf_lo t (by rw [X.vars]; exact hlt), X.wx l hl, fvL_data, List.mem_filter, keepW_congr X.elim]
  exact ⟨hw, hk w hw⟩

/-- The invariant of the loops of `do_fast_eliminate` from `s3` on: the pairs `D` are covered. -/
structure DFI (Φ : (Nat → Bool) → Prop) (E : Solver) (T0 : List Lit) (x : UInt32) (s3 : Solver)
    (D : UInt32 → UInt32 → Prop) (t : Solver) : Prop where
  fa : FA Φ E T0 t
  xr : XRF x s3 t
  rs : ∃ Rs : List (List Lit), (∀ R ∈ Rs, ∀ y ∈ R, IDX y ≠ x) ∧
    (t.outOfResources = false → ∀ R ∈ Rs, Sub (fv t) R) ∧
    (t.outOfResources = false → ∀ w0 w1, D w0 w1 → PC t Rs (LIT x) w0 w1)

theorem DFI.weaken {E s3 t : Solver} {T0 : List Lit} {x : UInt32} {D D' : UInt32 → UInt32 → Prop}
    (h : DFI Φ E T0 x s3 D t) (hD : ∀ a b, D' a b → D a b) : DFI Φ E T0 x s3 D' t := by
  obtain ⟨Rs, a, b, c⟩ := h.rs
  exact ⟨h.fa, h.xr, Rs, a, b, fun e w0 w1 hd => c e w0 w1 (hD _ _ hd)⟩

/-- The outcome of a loop of `do_fast_eliminate`: `false` after an inconsistency. -/
def DOut (Φ : (Nat → Bool) → Prop) (E : Solver) (T0 : List Lit) (x : UInt32) (s3 : Solver)
    (D : UInt32 → UInt32 → Prop) (r : Bool × Solver) : Prop :=
  (r.1 = false → (¬ ∃ β, Φ β) ∧ r.2.level = 0 ∧ r.2.inconsistent = true) ∧ (r.1 = true → DFI Φ E T0 x s3 D r.2)

/-- The watches of the literals of `x` in `s3`. -/
structure XW (s3 : Solver) (x : UInt32) : Prop where
  lt : x.toNat < s3.vars.toNat
  keep : ∀ l, IDX l = x → ∀ w ∈ (s3.watchesOf l).data.toList, keepW s3.flags w = true
  refs : ∀ l, IDX l = x → ∀ w ∈ (s3.watchesOf l).data.toList, watchIsBinary w = false → watchRef w ∈ s3.refsL

theorem XW.lit {s3 : Solver} {x : UInt32} (W : XW s3 x) (_hv : s3.vars.toNat < 2 ^ 30) {l : Lit} (hl : IDX l = x) :
    l.toNat < 2 * s3.vars.toNat :=
  validLit_lt (s := s3) (by unfold ValidLit; rw [hl]; exact W.lt)

theorem dfeInner_spec {E s3 : Solver} {T0 : List Lit} {x : UInt32} (W : XW s3 x) (hv : s3.vars.toNat < 2 ^ 30)
    {w0 : UInt32} (hw0 : w0 ∈ (s3.watchesOf (LIT x)).data.toList) (D : UInt32 → UInt32 → Prop)
    (hD : ∀ a b, D a b → a ∈ (s3.watchesOf (LIT x)).data.toList ∧ b ∈ (s3.watchesOf (NOT (LIT x))).data.toList) :
    ∀ k j t, (s3.watchesOf (NOT (LIT x))).size - j = k →
      DFI Φ E T0 x s3 (fun a b => D a b ∨ (a = w0 ∧ b ∈ (s3.watchesOf (NOT (LIT x))).data.toList.take j)) t →
      DOut Φ E T0 x s3 (fun a b => D a b ∨ (a = w0 ∧ b ∈ (s3.watchesOf (NOT (LIT x))).data.toList))
        (doFastEliminateInner x w0 (s3.watchesOf (NOT (LIT x))) j t) := by
  have hL : IDX (LIT x) = x := IDX_LIT' x (by have := W.lt; omega)
  have hN : IDX (NOT (LIT x)) = x := by rw [IDX_NOT, hL]
  generalize hq : s3.watchesOf (NOT (LIT x)) = qs at hD ⊢
  have hrefs : ∀ (t : Solver), XRF x s3 t → ∀ a b, (a ∈ (s3.watchesOf (LIT x)).data.toList ∧ b ∈ qs.data.toList) →
      (watchIsBinary a = false → watchRef a ∈ t.refsL) ∧ (watchIsBinary b = false → watchRef b ∈ t.refsL) :=
    fun t X a b hab => ⟨fun hb => X.refs _ (W.refs _ hL a hab.1 hb),
      fun hb => X.refs _ (W.refs _ hN b (by rw [hq]; exact hab.2) hb)⟩
  intro k
  induction k with
  | zero =>
    intro j t hk I
    rw [doFastEliminateInner, dite_eq_right (by omega)]
    refine ⟨fun e => absurd e (by simp), fun _ => I.weaken (fun a b hab => ?_)⟩
    rcases hab with h | ⟨e, hb⟩
    · exact Or.inl h
    · exact Or.inr ⟨e, (mem_take_all_wv qs j (by omega) b).mpr hb⟩
  | succ k ih =>
    intro j t hk I
    have hj : j < qs.size := by omega
    rw [doFastEliminateInner, dite_eq_left hj]
    dsimp only
    have hw1 : qs[j] ∈ qs.data.toList := wv_mem qs j hj
    have S := dfr_step I.fa (by rw [I.xr.vars]; exact W.lt) (fv_mem_of I.xr hL (W.lit hv hL) (W.keep _ hL) hw0)
      (fv_mem_of I.xr hN (W.lit hv hN) (W.keep _ hN) (by rw [hq]; exact hw1))
    split
    · rename_i hi
      obtain ⟨a, b⟩ := S.1 hi
      exact ⟨fun _ => ⟨a, b, hi⟩, fun e => absurd e (by simp)⟩
    · rename_i hi
      have hi' : (t.doFastResolve x w0 qs[j]).inconsistent = false := by simpa using hi
      obtain ⟨F, X, Rn, hvn, hs, hK⟩ := S.2 hi'
      apply ih (j + 1) _ (by omega)
      obtain ⟨Rs, a, b, c⟩ := I.rs
      refine ⟨F, I.xr.trans X, Rn ++ Rs, fun R hR => ?_, fun e R hR => ?_, fun e a0 b0 hd => ?_⟩
      · rcases List.mem_append.mp hR with h' | h'
        · exact hvn R h'
        · exact a R h'
      · rcases List.mem_append.mp hR with h' | h'
        · exact hs e R h'
        · exact X.sub R (b (X.oor e) R h')
      · have hsub : ∀ R ∈ Rs, R ∈ Rn ++ Rs := fun R hR => List.mem_append_right _ hR
        rcases hd with hd | ⟨e0, hb0⟩
        · obtain ⟨r0, r1⟩ := hrefs t I.xr a0 b0 (hD a0 b0 hd)
          exact pc_mono X r0 r1 hsub (c (X.oor e) a0 b0 (Or.inl hd))
        · rcases (mem_take_succ_wv qs j hj b0).mp hb0 with hb | hb
          · obtain ⟨r0, r1⟩ := hrefs t I.xr a0 b0 ⟨by rw [e0]; exact hw0, List.mem_of_mem_take hb⟩
            exact pc_mono X r0 r1 hsub (c (X.oor e) a0 b0 (Or.inr ⟨e0, hb⟩))
          · subst e0 hb
            exact (hK e).rs (fun R hR => List.mem_append_left _ hR)

theorem dfeOuter_spec {E s3 : Solver} {T0 : List Lit} {x : UInt32} (W : XW s3 x) (hv : s3.vars.toNat < 2 ^ 30) :
    ∀ k i t, (s3.watchesOf (LIT x)).size - i = k →
      DFI Φ E T0 x s3 (fun a b => a ∈ (s3.watchesOf (LIT x)).data.toList.take i ∧
        b ∈ (s3.watchesOf (NOT (LIT x))).data.toList) t →
      DOut Φ E T0 x s3 (fun a b => a ∈ (s3.watchesOf (LIT x)).data.toList ∧ b ∈ (s3.watchesOf (NOT (LIT x))).data.toList)
        (doFastEliminateOuter x (s3.watchesOf (LIT x)) (s3.watchesOf (NOT (LIT x))) i t) := by
  intro k
  induction k with
  | zero =>
    intro i t hk I
    rw [doFastEliminateOuter, dite_eq_right (by omega)]
    refine ⟨fun e => absurd e (by simp), fun _ => I.weaken (fun a b hab => ?_)⟩
    exact ⟨(mem_take_all_wv _ i (by omega) a).mpr hab.1, hab.2⟩
  | succ k ih =>
    intro i t hk I
    have hi : i < (s3.watchesOf (LIT x)).size := by omega
    rw [doFastEliminateOuter, dite_eq_left hi]
    have hw0 := wv_mem _ i hi
    have O := dfeInner_spec (Φ := Φ) (E := E) (T0 := T0) W hv hw0
      (fun a b => a ∈ (s3.watchesOf (LIT x)).data.toList.take i ∧ b ∈ (s3.watchesOf (NOT (LIT x))).data.toList)
      (fun a b hab => ⟨List.mem_of_mem_take hab.1, hab.2⟩) _ 0 t rfl
      (I.weaken (fun a b hab => by
        rcases hab with h | ⟨-, hb⟩
        · exact h
        · simp at hb))
    generalize doFastEliminateInner x (s3.watchesOf (LIT x))[i] (s3.watchesOf (NOT (LIT x))) 0 t = r at O
    obtain ⟨ok, u⟩ := r
    cases ok
    · exact ⟨fun _ => O.1 rfl, fun e => absurd e (by simp)⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      apply ih (i + 1) u (by omega)
      refine (O.2 rfl).weaken (fun a b hab => ?_)
      rcases (mem_take_succ_wv _ i hi a).mp hab.1 with h | h
      · exact Or.inl ⟨h, hab.2⟩
      · exact Or.inr ⟨h, hab.2⟩

/-- `do_fast_eliminate`: either an inconsistency at level zero (the formula is unsatisfiable), or
  the invariant `FA` after the resolvents are added and the clauses of `x` deleted. -/
theorem doFastEliminate_spec {E s3 : Solver} {T0 : List Lit} (h : FA Φ E T0 s3) {x : UInt32} (W : XW s3 x)
    (hact : actF s3.flags x.toNat = true) :
    ((s3.doFastEliminate x).inconsistent = true → (¬ ∃ β, Φ β) ∧ (s3.doFastEliminate x).level = 0) ∧
    ((s3.doFastEliminate x).inconsistent = false → FA Φ E T0 (s3.doFastEliminate x)) := by
  have hv : s3.vars.toNat < 2 ^ 30 := h.di.shd.inv.ws.varsBound
  have hL : IDX (LIT x) = x := IDX_LIT' x (by have := W.lt; omega)
  have hN : IDX (NOT (LIT x)) = x := by rw [IDX_NOT, hL]
  have O := dfeOuter_spec (Φ := Φ) (E := E) (T0 := T0) W hv _ 0 s3 rfl
    ⟨h, XRF.refl x s3, [], by simp, by simp, fun _ _ _ hab => by simp at hab⟩
  rw [doFastEliminate_eq]
  generalize doFastEliminateOuter x (s3.watchesOf (LIT x)) (s3.watchesOf (NOT (LIT x))) 0 s3 = r at O
  obtain ⟨ok, t⟩ := r
  cases ok
  · obtain ⟨a, b, c⟩ := O.1 rfl
    simp only [Bool.false_eq_true, ite_false]
    exact ⟨fun _ => ⟨a, b⟩, fun e => absurd (c.symm.trans e) (by simp)⟩
  · simp only [ite_true]
    have I := O.2 rfl
    obtain ⟨Rs, a, b, c⟩ := I.rs
    have hmem : ∀ l, IDX l = x → ∀ w ∈ ((fv t).watchesOf l).data.toList, w ∈ (s3.watchesOf l).data.toList :=
      fun l hl w hw => by
        rw [fv_watchesOf_lo t (by rw [I.xr.vars]; exact W.lit hv hl), I.xr.wx l hl, fvL_data, List.mem_filter] at hw
        exact hw.1
    have F := fdwTail_FA I.fa (by rw [I.xr.vars]; exact W.lt) (by rw [I.xr.act]; exact hact)
      (fun l hl w hw => by rw [keepW_congr I.xr.elim]; rw [I.xr.wx l hl] at hw; exact W.keep l hl w hw)
      (fun e w0 hw0 w1 hw1 l0 l1 => c e w0 w1 ⟨hmem _ hL w0 hw0, hmem _ hN w1 hw1⟩ l0 l1) a b
    exact ⟨fun e => absurd (F.incons.symm.trans e) (by simp), fun _ => F⟩

end FastelElim
end Solver
end LeanKissat
