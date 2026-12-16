import LeanKissat.Proofs.FastelView

/-!
# Dense propagation and flushing the units commute with the view

The dangling binary watches (of eliminated variables) are skipped by dense propagation
(`non_watching_propagate_literal` checks the `eliminated` flag): their other literal stays
unassigned, since dense propagation on the view never assigns an eliminated variable
(`dwl_noX`). So dense propagation on a state gives the state of dense propagation on its view with
the watch lists of the state (`densePropagateLiteral_fv`), and the certificate `KV` of dense
propagation on the view (`KD` of the view) is kept (`denseHooks_KV`). Flushing the units keeps the
dangling watches; the views agree up to the schedule (`flush_fv`).
-/

namespace LeanKissat
namespace Solver

section DenseView
variable {Φ : (Nat → Bool) → Prop}

/-- `denseWatchLoop` on the list of the remaining watches. -/
def dwlL (n : Lit) : List UInt32 → Solver → Bool × Solver
  | [], s => (true, s)
  | w :: L, s =>
    if watchIsBinary w then
      let other := watchLit w
      let v := s.value other
      if vPos v then dwlL n L s
      else if vNeg v then (false, s)
      else if s.varFlags (IDX other) &&& VarFlags.eliminated != 0 then dwlL n L s
      else dwlL n L (s.fastBinaryAssign s.probing 0 other n)
    else
      let ref := watchRef w
      if s.arena.garbage ref then dwlL n L s else
      match s.denseScan ref n 0 0 INVALID_LIT with
      | .sat => dwlL n L (s.markClauseAsGarbage ref)
      | .cnt 0 _ => (false, s)
      | .cnt 1 unit => dwlL n L (s.assignReference unit ref)
      | .cnt _ _ => dwlL n L s

theorem dwl_eq (n : Lit) (ws : WVec) (i : Nat) (s : Solver) :
    denseWatchLoop n ws i s = dwlL n (ws.data.toList.drop i) s := by
  rw [denseWatchLoop]
  by_cases hi : i < ws.size
  · rw [dite_eq_left hi, wvec_drop_cons ws hi, dwlL]
    simp only [dwl_eq n ws (i + 1)]
    by_cases hb : watchIsBinary ws[i] = true
    · simp only [hb, ite_true]
    · simp only [hb, Bool.false_eq_true, ite_false]
      by_cases hg : s.arena.garbage (watchRef ws[i]) = true
      · simp only [hg, ite_true]
      · simp only [hg, Bool.false_eq_true, ite_false]
        generalize s.denseScan (watchRef ws[i]) n 0 0 INVALID_LIT = d
        cases d with
        | sat => rfl
        | cnt k u => rcases k with _ | _ | k <;> rfl
  · rw [dite_eq_right hi, List.drop_eq_nil_of_le (by simp only [Array.length_toList]; show ws.size ≤ i; omega), dwlL]
termination_by ws.size - i

theorem DI.noElimClause {S : Solver → Prop} {P : Nat} {conn : Bool} {B : Solver} (D : DI Φ S P conn B) {x : UInt32}
    (hx : elimF B.flags x.toNat = true) :
    ∀ r, B.LiveRef r → B.arena.redundant r = false → ∀ y ∈ B.clauseL r, IDX y ≠ x := by
  intro r hr hred y hy e
  have hA : ActF B.flags B.asg B.vars.toNat := D.shd.act.core
  have hnv := D.act r hr hred y hy
  rw [e] at hnv
  have hxv : x.toNat < B.vars.toNat := by
    apply Classical.byContradiction; intro h
    have := (hA.hi x.toNat (by omega)).2; rw [hx] at this; exact absurd this (by simp)
  obtain ⟨a1, -, a3⟩ := hA.elim x.toNat hxv hx
  unfold nvF at hnv; rw [a1, a3] at hnv; simp at hnv

theorem DI.noElimBin {S : Solver → Prop} {P : Nat} {conn : Bool} {B : Solver} (D : DI Φ S P conn B) {x : UInt32}
    (hx : elimF B.flags x.toNat = true) : ∀ a b, DBin B a b → IDX b ≠ x := by
  intro a b hab e
  have hA : ActF B.flags B.asg B.vars.toNat := D.shd.act.core
  have hnv := (D.dbin hab).2.2.2.2.2.2
  rw [e] at hnv
  have hxv : x.toNat < B.vars.toNat := by
    apply Classical.byContradiction; intro h
    have := (hA.hi x.toNat (by omega)).2; rw [hx] at this; exact absurd this (by simp)
  obtain ⟨a1, -, a3⟩ := hA.elim x.toNat hxv hx
  unfold nvF at hnv; rw [a1, a3] at hnv; simp at hnv

/-- The literals of an eliminated variable of a dense state are unassigned. -/
theorem DI.elimVal {S : Solver → Prop} {P : Nat} {conn : Bool} {B : Solver} (D : DI Φ S P conn B) {o : Lit}
    (hx : elimF B.flags (IDX o).toNat = true) : B.value o = 0 := by
  have hA : ActF B.flags B.asg B.vars.toNat := D.shd.act.core
  have hc := D.core
  have hxv : (IDX o).toNat < B.vars.toNat := by
    apply Classical.byContradiction; intro h
    have := (hA.hi (IDX o).toNat (by omega)).2; rw [hx] at this; exact absurd this (by simp)
  obtain ⟨-, -, a3⟩ := hA.elim _ hxv hx
  have h1 : ¬ B.IsTrue o := fun ht => by
    have := asgF_of_trueL hc ht; rw [a3] at this; exact absurd this (by simp)
  have h2 : ¬ B.IsFalse o := fun hf => by
    have := asgF_of_false hc hf; rw [a3] at this; exact absurd this (by simp)
  exact (value_zero hc o).mpr ⟨h1, h2⟩


/-- The facts kept by dense propagation from the dense state `B`: the watch lists, the arena up to
  garbage, the never-activated variables, the `eliminated` flags and the (zero) values of the
  eliminated variables. -/
def NXA (B t : Solver) : Prop :=
  t.watches = B.watches ∧ GSet B.arena t.arena ∧ t.asg.values.size = B.asg.values.size ∧
  (∀ v, nvF B.flags B.asg v = false → nvF t.flags t.asg v = false) ∧
  (∀ v, elimF t.flags v = elimF B.flags v) ∧
  ∀ l : Lit, elimF B.flags (IDX l).toNat = true → t.asg.values.get! l.toNat = B.asg.values.get! l.toNat

theorem NXA.refl (B : Solver) : NXA B B :=
  ⟨rfl, GSet.refl' _, rfl, fun _ h => h, fun _ => rfl, fun _ _ => rfl⟩

theorem nxa_fba {S : Solver → Prop} {P : Nat} {conn : Bool} {B : Solver} (D : DI Φ S P conn B) {n o : Lit}
    (hD : DBin B n o) {t : Solver} (hF : NXA B t) : NXA B (t.fastBinaryAssign t.probing 0 o n) := by
  obtain ⟨h1, h2, h4, h5, h6, h3⟩ := hF
  obtain ⟨e1, e2⟩ := fastBinaryAssign_wa t t.probing 0 o n
  have hvo : B.ValidLit o := (D.dbin hD).2.2.1
  have hsz := D.core.sizes
  have ho1 : o.toNat < t.asg.values.size := by rw [h4]; have := validLit_lt hvo; unfold Sizes at hsz; omega
  have ho2 : (NOT o).toNat < t.asg.values.size := by
    rw [h4]; have := validLit_lt (validLit_not hvo); unfold Sizes at hsz; omega
  have hfa : t.fastBinaryAssign t.probing 0 o n = t.assign t.probing 0 true o
      (if (t.options.jumpreasons != 0 && (0 : UInt32) != 0 && t.classification.bigbig && t.isBinaryReason (IDX n)) = true
        then t.reasonIdx (IDX n) else n) := by
    unfold fastBinaryAssign; split <;> simp_all
  refine ⟨e1.trans h1, by rw [e2]; exact h2, ?_, fun v hv => ?_, fun v => (elimF_fastBinaryAssign _ _ _ _ _ v).trans (h6 v),
    fun l hl => ?_⟩
  · rw [hfa, assign_vsize]; exact h4
  · rw [hfa]; exact assign_nv _ _ _ _ _ _ ho1 ho2 v (h5 v hv)
  · have hox : IDX o ≠ IDX l := D.noElimBin hl n o hD
    rw [fastBinaryAssign_off _ _ _ _ _ (fun e => hox e.symm), h3 l hl]

theorem nxa_mcg {S : Solver → Prop} {P : Nat} {conn : Bool} {B : Solver} (D : DI Φ S P conn B) {r : Ref}
    (hr : r ∈ B.refsL) {t : Solver} (hF : NXA B t) : NXA B (t.markClauseAsGarbage r) := by
  obtain ⟨h1, h2, h4, h5, h6, h3⟩ := hF
  have hlay := D.lay
  obtain ⟨-, m2, m3, m4⟩ := markClauseAsGarbage_lf t r
  have hrt : r ∈ t.arena.chain 0 t.arena.sizeWards := by rw [h2.chain hlay]; exact hr
  obtain ⟨G, -, -⟩ := setGarbage_gset (h2.layout hlay) hrt
  refine ⟨m3.trans h1, by rw [m2]; exact h2.trans' G hlay, by rw [mcg_asg]; exact h4,
    fun v hv => ?_, fun v => (elimF_mcg _ _ v).trans (h6 v), fun l hl => by rw [mcg_asg, h3 l hl]⟩
  unfold nvF; rw [mcg_asg, m4]; exact h5 v hv

theorem nxa_ar {S : Solver → Prop} {P : Nat} {conn : Bool} {B : Solver} (D : DI Φ S P conn B) {r : Ref}
    (ho : r ∈ B.refsL ∧ B.arena.redundant r = false) {t : Solver} (hF : NXA B t) (hg : t.arena.garbage r = false)
    {n u : Lit} (hsc : t.denseScan r n 0 0 INVALID_LIT = .cnt 1 u) : NXA B (t.assignReference u r) := by
  obtain ⟨h1, h2, h4, h5, h6, h3⟩ := hF
  have hlay := D.lay
  obtain ⟨e1, e2⟩ := assignReference_wa t u r
  have hu : u ∈ t.clauseL r := denseScan_mem t r n 0 0 INVALID_LIT (Or.inl rfl) u hsc
  have hcl : t.clauseL r = B.clauseL r := by
    rw [clauseL_eq_litsL, clauseL_eq_litsL]; exact (h2.size hlay ho.1).2.2
  have hgB : B.arena.garbage r = false := garbage_back h2 ho.1 hg
  have hvu : B.ValidLit u := (D.live r ⟨ho.1, hgB⟩).2.2 u (by rw [← hcl]; exact hu)
  have hsz := D.core.sizes
  have hu1 : u.toNat < t.asg.values.size := by rw [h4]; have := validLit_lt hvu; unfold Sizes at hsz; omega
  have hu2 : (NOT u).toNat < t.asg.values.size := by
    rw [h4]; have := validLit_lt (validLit_not hvu); unfold Sizes at hsz; omega
  refine ⟨e1.trans h1, by rw [e2]; exact h2, ?_, fun v hv => ?_, fun v => (elimF_assignReference _ _ _ v).trans (h6 v),
    fun l hl => ?_⟩
  · show (t.assign _ _ _ _ _).asg.values.size = _; rw [assign_vsize]; exact h4
  · exact assign_nv _ _ _ _ _ _ hu1 hu2 v (h5 v hv)
  · have hux := D.noElimClause hl r ⟨ho.1, hgB⟩ ho.2 u (by rw [← hcl]; exact hu)
    rw [assignReference_off _ _ _ (fun e => hux e.symm), h3 l hl]

/-- Dense propagation over a list of watches with dangling binary watches gives the propagation over
  the list without them. -/
theorem dwlL_sim {S : Solver → Prop} {P : Nat} {conn : Bool} {B : Solver} (D : DI Φ S P conn B) (n : Lit) :
    ∀ (L : List UInt32) (t : Solver) (Wr : Array WVec),
      (∀ w ∈ L.filter (keepW B.flags), w ∈ (B.watchesOf n).data.toList) → NXA B t →
      dwlL n L (setW t Wr) =
        ((dwlL n (L.filter (keepW B.flags)) t).1, setW (dwlL n (L.filter (keepW B.flags)) t).2 Wr) := by
  intro L
  induction L with
  | nil => intro t Wr _ _; rfl
  | cons w L ih =>
    intro t Wr hL hN
    have hv : ∀ o, (setW t Wr).value o = t.value o := fun _ => rfl
    have hf : ∀ o, (setW t Wr).varFlags o = t.varFlags o := fun _ => rfl
    have ha : (setW t Wr).arena = t.arena := rfl
    have hp : (setW t Wr).probing = t.probing := rfl
    by_cases hk : keepW B.flags w = true
    · rw [List.filter_cons_of_pos hk] at hL ⊢
      have hw : w ∈ (B.watchesOf n).data.toList := hL w (by simp)
      have hL' : ∀ w ∈ L.filter (keepW B.flags), w ∈ (B.watchesOf n).data.toList :=
        fun w' h' => hL w' (List.mem_cons_of_mem _ h')
      unfold dwlL
      simp only [hv, hf, ha, hp, denseScan_w, fastBinaryAssign_w, markClauseAsGarbage_w, assignReference_w]
      by_cases hb : watchIsBinary w = true
      · simp only [hb, ite_true]
        have hD : DBin B n (watchLit w) := ⟨w, hw, hb, rfl⟩
        by_cases c1 : vPos (t.value (watchLit w)) = true
        · simp only [c1, ite_true]; exact ih t Wr hL' hN
        simp only [c1, Bool.false_eq_true, ite_false]
        by_cases c2 : vNeg (t.value (watchLit w)) = true
        · simp only [c2, ite_true]
        simp only [c2, Bool.false_eq_true, ite_false]
        by_cases c3 : (t.varFlags (IDX (watchLit w)) &&& VarFlags.eliminated != 0) = true
        · simp only [c3, ite_true]; exact ih t Wr hL' hN
        simp only [c3, Bool.false_eq_true, ite_false]
        exact ih _ Wr hL' (nxa_fba D hD hN)
      · simp only [hb, Bool.false_eq_true, ite_false]
        have hb' : watchIsBinary w = false := by simpa using hb
        have hn : n.toNat < 2 * B.vars.toNat := by
          apply Classical.byContradiction; intro h
          have := D.hiw n (by omega); rw [this] at hw; simp at hw
        have ho := D.occ n hn w hw hb'
        by_cases hg : t.arena.garbage (watchRef w) = true
        · simp only [hg, ite_true]; exact ih t Wr hL' hN
        simp only [hg, Bool.false_eq_true, ite_false]
        have hg' : t.arena.garbage (watchRef w) = false := by simpa using hg
        cases hsc : t.denseScan (watchRef w) n 0 0 INVALID_LIT with
        | sat => exact ih _ Wr hL' (nxa_mcg D ho.1 hN)
        | cnt k u =>
          rcases k with _ | _ | k
          · rfl
          · exact ih _ Wr hL' (nxa_ar D ⟨ho.1, ho.2.1⟩ hN hg' hsc)
          · exact ih t Wr hL' hN
    · rw [List.filter_cons_of_neg hk] at hL ⊢
      have hk' : watchIsBinary w = true ∧ elimF B.flags (IDX (watchLit w)).toNat = true := by
        unfold keepW at hk; simpa using hk
      obtain ⟨h1, h2, h4, h5, h6, h3⟩ := hN
      have h0 : t.value (watchLit w) = 0 := by
        show t.asg.values.get! (watchLit w).toNat = 0
        rw [h3 _ hk'.2]; exact D.elimVal hk'.2
      rw [dwlL.eq_2]
      simp only [hv, hf, hk'.1, ite_true, h0]
      have he : (t.varFlags (IDX (watchLit w)) &&& VarFlags.eliminated != 0) = true := by
        have := h6 (IDX (watchLit w)).toNat; rw [hk'.2] at this; exact this
      simp only [show vPos 0 = false from rfl, show vNeg 0 = false from rfl, Bool.false_eq_true, ite_false, he, ite_true]
      exact ih t Wr hL ⟨h1, h2, h4, h5, h6, h3⟩

theorem fastBinaryAssign_vars (s : Solver) (p : Bool) (k : UInt32) (u o : Lit) :
    (s.fastBinaryAssign p k u o).vars = s.vars := by
  unfold Solver.fastBinaryAssign; split <;> exact assign_vars _ _ _ _ _ _

theorem assignReference_vars (s : Solver) (u : Lit) (r : Ref) : (s.assignReference u r).vars = s.vars := by
  unfold Solver.assignReference; exact assign_vars _ _ _ _ _ _

theorem dwlL_frame (n : Lit) : ∀ (L : List UInt32) (s : Solver),
    (dwlL n L s).2.watches = s.watches ∧ (∀ v, elimF (dwlL n L s).2.flags v = elimF s.flags v) ∧
      (dwlL n L s).2.vars = s.vars := by
  intro L
  induction L with
  | nil => intro s; exact ⟨rfl, fun _ => rfl, rfl⟩
  | cons w L ih =>
    intro s
    have k : ∀ t : Solver, t.watches = s.watches → (∀ v, elimF t.flags v = elimF s.flags v) → t.vars = s.vars →
        (dwlL n L t).2.watches = s.watches ∧ (∀ v, elimF (dwlL n L t).2.flags v = elimF s.flags v) ∧
          (dwlL n L t).2.vars = s.vars :=
      fun t h1 h2 h3 => ⟨(ih t).1.trans h1, fun v => ((ih t).2.1 v).trans (h2 v), (ih t).2.2.trans h3⟩
    unfold dwlL
    split
    · dsimp only
      split
      · exact ih s
      split
      · exact ⟨rfl, fun _ => rfl, rfl⟩
      split
      · exact ih s
      · exact k _ (fastBinaryAssign_wa _ _ _ _ _).1 (elimF_fastBinaryAssign _ _ _ _ _) (fastBinaryAssign_vars _ _ _ _ _)
    · dsimp only
      split
      · exact ih s
      split
      · exact k _ (markClauseAsGarbage_lf s _).2.2.1 (elimF_mcg _ _) (mcg_vars _ _)
      · exact ⟨rfl, fun _ => rfl, rfl⟩
      · exact k _ (assignReference_wa _ _ _).1 (elimF_assignReference _ _ _) (assignReference_vars _ _ _)
      · exact ih s

theorem densePropagateLiteral_frame (s : Solver) (lit : Lit) :
    (s.densePropagateLiteral lit).2.watches = s.watches ∧
      (∀ v, elimF (s.densePropagateLiteral lit).2.flags v = elimF s.flags v) ∧
      (s.densePropagateLiteral lit).2.vars = s.vars := by
  unfold densePropagateLiteral; rw [dwl_eq]; exact dwlL_frame _ _ _

/-- The view of a state with the watch lists of `s` and the variables and `eliminated` flags of
  `s`, and the watch lists of the view of `s`. -/
theorem fv_setW {s X : Solver} (hw : X.watches = (fv s).watches) (he : ∀ v, elimF X.flags v = elimF s.flags v)
    (hv : X.vars = s.vars) : fv (setW X s.watches) = X := by
  unfold fv setW
  dsimp only
  have : fvW { X with watches := s.watches } = fvW s := by
    unfold fvW; dsimp only; rw [hv, fvL_congr he]
  rw [this]
  show { X with watches := (fv s).watches } = X
  rw [← hw]

theorem dwlL_setW (n : Lit) : ∀ (L : List UInt32) (t : Solver) (W : Array WVec),
    dwlL n L (setW t W) = ((dwlL n L t).1, setW (dwlL n L t).2 W) := by
  intro L
  induction L with
  | nil => intro t W; rfl
  | cons w L ih =>
    intro t W
    have hv : ∀ o, (setW t W).value o = t.value o := fun _ => rfl
    have hf : ∀ o, (setW t W).varFlags o = t.varFlags o := fun _ => rfl
    have ha : (setW t W).arena = t.arena := rfl
    have hp : (setW t W).probing = t.probing := rfl
    unfold dwlL
    simp only [hv, hf, ha, hp, denseScan_w, fastBinaryAssign_w, markClauseAsGarbage_w, assignReference_w]
    split
    · split
      · exact ih t W
      split
      · rfl
      split
      · exact ih t W
      · exact ih _ W
    · split
      · exact ih t W
      split
      · exact ih _ W
      · rfl
      · exact ih _ W
      · exact ih t W

/-- Dense propagation of a literal on a state whose view has the dense invariant (at some position,
  up to the extension stack). -/
theorem densePropagateLiteral_fv (s : Solver) {i : Nat} (hK : KD (fv s) i) (lit : Lit) :
    s.densePropagateLiteral lit =
      (((fv s).densePropagateLiteral lit).1, setW ((fv s).densePropagateLiteral lit).2 s.watches) := by
  obtain ⟨Φ', S', P', conn', E, D⟩ := hK
  unfold densePropagateLiteral
  rw [dwl_eq, dwl_eq]
  by_cases hl : (NOT lit).toNat < 2 * s.vars.toNat
  · have hN : NXA (setE { fv s with propagate := i } E) (fv s) :=
      ⟨rfl, GSet.refl' _, rfl, fun _ h => h, fun _ => rfl, fun _ _ => rfl⟩
    have hBf : (setE { fv s with propagate := i } E).flags = s.flags := rfl
    have hBw : (setE { fv s with propagate := i } E).watchesOf (NOT lit) = fvL s.flags (s.watchesOf (NOT lit)) := by
      rw [← fv_watchesOf_lo s hl]; rfl
    generalize setE { fv s with propagate := i } E = B at D hN hBf hBw
    have hL : ((fv s).watchesOf (NOT lit)).data.toList.drop 0 =
        ((s.watchesOf (NOT lit)).data.toList.drop 0).filter (keepW B.flags) := by
      rw [fv_watchesOf_lo s hl, fvL_data, hBf]; rfl
    rw [hL]
    show dwlL (NOT lit) ((s.watchesOf (NOT lit)).data.toList.drop 0) (setW (fv s) s.watches) = _
    refine dwlL_sim D (NOT lit) _ (fv s) s.watches (fun w hw => ?_) hN
    rw [hBw, fvL_data]; rw [hBf] at hw
    simpa using hw
  · rw [fv_watchesOf_hi s (by omega)]
    exact dwlL_setW _ _ (fv s) s.watches

theorem densePropagateLiteral_fv' (s : Solver) {i : Nat} (hK : KD (fv s) i) (lit : Lit) :
    (s.densePropagateLiteral lit).1 = ((fv s).densePropagateLiteral lit).1 ∧
      fv (s.densePropagateLiteral lit).2 = ((fv s).densePropagateLiteral lit).2 := by
  rw [densePropagateLiteral_fv s hK lit]
  obtain ⟨f1, f2, f3⟩ := densePropagateLiteral_frame (fv s) lit
  exact ⟨rfl, fv_setW f1 (fun v => f2 v) f3⟩

/-- The certificate of dense propagation in fast elimination: `KD` of the view. -/
def KV (s : Solver) (i : Nat) : Prop := KD (fv s) i

theorem denseHooks_KV : DenseHooks KV where
  cap s i h := denseHooks.cap (fv s) i h
  step s i h hi hr := by
    obtain ⟨e1, e2⟩ := densePropagateLiteral_fv' s h (s.asg.trail.get! i)
    show KD (fv (s.densePropagateLiteral (s.asg.trail.get! i)).2) (i + 1)
    rw [e2]
    exact denseHooks.step (fv s) i h hi
      (show ((fv s).densePropagateLiteral (s.asg.trail.get! i)).1 = true by rw [← e1]; exact hr)
  vars s lit := denseHooks.vars s lit

theorem dplG_fv (bound : Nat) (s : Solver) (i : Nat) (hK : KD (fv s) i) :
    densePropagateLoopG bound s i =
      ((densePropagateLoopG bound (fv s) i).1, setW (densePropagateLoopG bound (fv s) i).2.1 s.watches,
        (densePropagateLoopG bound (fv s) i).2.2) := by
  rw [densePropagateLoopG, densePropagateLoopG]
  have ht : (fv s).asg = s.asg := rfl
  by_cases hc : i < s.asg.trail.size ∧ i < bound
  · rw [dite_eq_left hc, dite_eq_left (by rw [ht]; exact hc)]
    dsimp only
    rw [ht, densePropagateLiteral_fv s hK]
    obtain ⟨f1, f2, f3⟩ := densePropagateLiteral_frame (fv s) (s.asg.trail.get! i)
    generalize hr : (fv s).densePropagateLiteral (s.asg.trail.get! i) = r at f1 f2 f3
    obtain ⟨res, X⟩ := r
    cases res
    · rfl
    · dsimp only
      have hX : fv (setW X s.watches) = X := fv_setW f1 f2 f3
      have hK' : KD (fv (setW X s.watches)) (i + 1) := by
        rw [hX]
        have hst := denseHooks.step (fv s) i hK hc.1
        rw [show (fv s).asg.trail.get! i = s.asg.trail.get! i from rfl, hr] at hst
        exact hst rfl
      rw [dplG_fv bound (setW X s.watches) (i + 1) hK', hX]
      rfl
  · rw [dite_eq_right hc, dite_eq_right (by rw [ht]; exact hc)]
    rfl
termination_by bound - i
decreasing_by omega

theorem densePropagateG_fv (s : Solver) (hK : KAt KD (fv s)) :
    s.densePropagateG = ((fv s).densePropagateG.1, setW (fv s).densePropagateG.2 s.watches) := by
  unfold densePropagateG
  dsimp only
  rw [dplG_fv _ s s.propagate hK, show (fv s).propagate = s.propagate from rfl,
    show (fv s).vars = s.vars from rfl]
  generalize densePropagateLoopG s.vars.toNat (fv s) s.propagate = r
  obtain ⟨res, X, i⟩ := r
  cases res <;> rfl

end DenseView

end Solver
end LeanKissat
