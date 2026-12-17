import LeanKissat.Proofs.FastelDfr

/-!
# The resolvent of two large clauses (`do_fast_resolve_large_large`)

The literals of the first clause are pushed and marked, the literals of the second clause not marked
are pushed; the step either finds the pair satisfied or tautological, or adds the resolvent (or the
unit, or the empty clause).
-/

namespace LeanKissat
namespace Solver
section FastelLL
variable {Φ : (Nat → Bool) → Prop}

theorem newClause_cl (t : Solver) (lits : U32Vec) (hw : t.watching = false) (C : U32Vec) :
    ({ t with clause := C } : Solver).newClause false false 0 lits =
      ((t.newClause false false 0 lits).1, { (t.newClause false false 0 lits).2 with clause := C }) := by
  by_cases e : lits.size = 2
  · rw [newClause_bin_eq e, newClause_bin_eq e, newBinaryClauseAux_cl]
  · rw [newClause_large_eq e, newClause_large_eq e]
    rcases ha : t.arena.allocate false 0 lits with ⟨_ | r, b⟩
    · have ha' : ({ t with clause := C } : Solver).arena.allocate false 0 lits = (none, b) := ha
      rw [newLargeClause_none_dense t lits ha, newLargeClause_none_dense _ lits ha']
    · have ha' : ({ t with clause := C } : Solver).arena.allocate false 0 lits = (some r, b) := ha
      rw [newLargeClause_dense t lits ha hw, newLargeClause_dense _ lits ha' hw]
      dsimp only
      have e1 : ({ ({ t with clause := C } : Solver) with arena := b } : Solver).connectClause r =
          { ({ t with arena := b } : Solver).connectClause r with clause := C } := by
        rw [connectClause_eq, connectClause_eq]
      rw [e1]
      generalize ({ t with arena := b } : Solver).connectClause r = U
      have e2 : ({ U with clause := C } : Solver).markAddedLiterals lits.toArray =
          { U.markAddedLiterals lits.toArray with clause := C } := by
        unfold markAddedLiterals; rw [← Array.foldl_toList, ← Array.foldl_toList]; exact markAddedLiterals_cl C _ U
      rw [e2]
      rfl

theorem newClause_cm (t : Solver) (lits : U32Vec) (hw : t.watching = false) :
    (t.newClause false false 0 lits).2.clause = t.clause ∧ (t.newClause false false 0 lits).2.marks = t.marks :=
  ⟨congrArg (fun p => p.2.clause) (newClause_cl t lits hw t.clause),
    congrArg (fun p => p.2.marks) (newClause_mk t lits hw t.marks)⟩

theorem um_zero {C : U32Vec} {n : Nat} {P : List Lit} (hget : ∀ y ∈ P, ∃ k, k < n ∧ C.get! k = y) (m0 : ByteArray)
    (hm0 : ∀ j, m0.get! j = 0) : ∀ j, (unmarkStack C n 0 (P.foldl set1 m0)).get! j = 0 := by
  apply unmarkStack_zero
  intro j hj
  rcases ((foldl_set1 P m0).2 j).mp hj with h | ⟨y, hy, e, -⟩
  · exact absurd (hm0 j) h
  · obtain ⟨k, hk, hk'⟩ := hget y hy
    exact ⟨k, Nat.zero_le _, hk, by rw [hk', e]⟩

theorem um_size (C : U32Vec) (n : Nat) (P : List Lit) (m0 : ByteArray) :
    (unmarkStack C n 0 (P.foldl set1 m0)).size = m0.size := by
  rw [unmarkStack_size, (foldl_set1 P m0).1]

theorem dlfP_iff (s0 : Solver) (hc : s0.Core) (pivot : UInt32) (o : Lit) :
    dlfP s0 pivot o = true ↔ IDX o ≠ pivot ∧ ¬ s0.IsFalse o := by
  unfold dlfP
  by_cases hx : IDX o = pivot
  · simp [hx]
  · by_cases hf : s0.IsFalse o
    · simp [hx, hf, (vNeg_value hc o).mpr hf]
    · have : vNeg (s0.value o) = false := by
        cases e : vNeg (s0.value o)
        · rfl
        · exact absurd ((vNeg_value hc o).mp e) hf
      simp [hx, hf, this]

theorem sub_setMarks {t : Solver} (m : ByteArray) {R : List Lit} (h : Sub (fv t) R) :
    Sub (fv { t with marks := m }) R :=
  ((XRF.refl 0 t).setMarks m).sub R h

theorem covLL {x : UInt32} {t t' : Solver} (X : XRF x t t') {c d : Ref} (hcr : c ∈ t.refsL) (hdr : d ∈ t.refsL)
    {L : Lit} {Rn : List (List Lit)} (hK : Cov2 (fv t') Rn L (t.clauseL c) (t.clauseL d)) :
    (fv t').LiveRef c → (fv t').LiveRef d → Cov2 (fv t') Rn L ((fv t').clauseL c) ((fv t').clauseL d) :=
  fun hlc hld => by
    have e1 : (fv t').clauseL c = t.clauseL c := (X.liveb c hcr hlc).2
    have e2 : (fv t').clauseL d = t.clauseL d := (X.liveb d hdr hld).2
    rw [e1, e2]; exact hK

/-- `do_fast_resolve_large_large` on the large clause `c` of `L` and the large clause `d` of `NOT L`. -/
theorem dfrLL_spec {E t : Solver} {T0 : List Lit} (h : FA Φ E T0 t) {x : UInt32} {L : Lit} (hL : IDX L = x)
    {c d : Ref} (hcr : c ∈ t.refsL) (hdr : d ∈ t.refsL) (hredc : t.arena.redundant c = false)
    (hredd : t.arena.redundant d = false) (hcL : t.arena.garbage c = false → L ∈ t.clauseL c)
    (hdL : t.arena.garbage d = false → NOT L ∈ t.clauseL d) :
    SOut Φ E T0 x t (t.doFastResolveLargeLarge x c d)
      (fun t' Rn => (fv t').LiveRef c → (fv t').LiveRef d →
        Cov2 (fv t') Rn L ((fv t').clauseL c) ((fv t').clauseL d)) := by
  have hc := h.core
  generalize ht' : t.doFastResolveLargeLarge x c d = t'
  unfold doFastResolveLargeLarge at ht'
  split at ht'
  · rename_i hg
    subst ht'
    exact SOut.keep h (fun _ hl _ => by have := hl.2; exact absurd (this.symm.trans hg) (by simp))
  rename_i hg
  split at ht'
  · rename_i hg2
    subst ht'
    exact SOut.keep h (fun _ _ hl => by have := hl.2; exact absurd (this.symm.trans hg2) (by simp))
  rename_i hg2
  have hgc : t.arena.garbage c = false := by simpa using hg
  have hgd : t.arena.garbage d = false := by simpa using hg2
  have hlc : t.LiveRef c := ⟨hcr, hgc⟩
  have hld : t.LiveRef d := ⟨hdr, hgd⟩
  have hLc := hcL hgc
  have hNd := hdL hgd
  obtain ⟨-, hcnd, hcv⟩ := h.di.live c hlc
  obtain ⟨-, hdnd, hdv⟩ := h.di.live d hld
  have hcI : Implied Φ (t.clauseL c) := h.di.db c hlc
  have hdI : Implied Φ (t.clauseL d) := h.di.db d hld
  have hcA := h.di.act c hlc hredc
  have hdA := h.di.act d hld hredd
  have hcT : NoTaut (t.clauseL c) := h.di.taut c hlc
  have hdT : NoTaut (t.clauseL d) := h.di.taut d hld
  have hNc : NOT L ∉ t.clauseL c := hcT L hLc
  have hLd : L ∉ t.clauseL d := fun e => hdT L e hNd
  have hpiv : ∀ o, IDX o = x → o = L ∨ o = NOT L := fun o e => (IDX_eq_iff o L).mp (by rw [e, hL])
  have hneL : ∀ o, IDX o ≠ x → o ≠ L := fun o hx e => hx (by rw [e, hL])
  have hneN : ∀ o, IDX o ≠ x → o ≠ NOT L := fun o hx e => hx (by rw [e, IDX_NOT, hL])
  have hms : 2 * t.vars.toNat ≤ t.marks.size := by
    have := h.di.shd.marks.2; rw [show (dsh (fv t)).marks = zm (fv t).marks from rfl, zm_size] at this; exact this
  have hm0 : ∀ j, t.marks.get! j = 0 := h.marks
  have hv0 := view_nil h.clause0
  have hc0 : ({ t with clause := U32Vec.empty, marks := ByteArray.empty } : Solver).Core :=
    core_congr (t := { t with clause := U32Vec.empty, marks := ByteArray.empty }) (v := t) rfl rfl hc
  dsimp only at ht'
  generalize hr1 : Solver.dfrLargeFirstLoop _ x c _ 0 t.clause t.marks = r1 at ht'
  have hLF : DLFO ({ t with clause := U32Vec.empty, marks := ByteArray.empty } : Solver) x (t.clauseL c)
      t.clause t.marks r1 := by
    rw [← hr1]; exact dfrLF_loop _ hc0 x c _ 0 t.clause t.marks rfl
  obtain ⟨ok1, C1, m1⟩ := r1
  dsimp only at ht'
  rcases hLF with ⟨e1, hall1, hv1, hm1⟩ | ⟨e1, ⟨o, ho, hox, hot⟩, Pu, hv1, hm1⟩
  rotate_left
  · -- a true literal in `c`
    dsimp only at e1 hv1 hm1
    subst e1 hm1
    simp only [Bool.not_false, ite_true] at ht'
    subst ht'
    rw [hv0, List.nil_append] at hv1
    have F1 := (FA.setClause h C1.clear (clear_size' _)).setMarks (unmarkStack C1 C1.size 0 (Pu.foldl set1 t.marks))
      (um_size _ _ _ _) (um_zero (fun y hy => by
        obtain ⟨k, hk, e⟩ := prefix_get (Q := []) (by rw [hv1, List.append_nil]) hy
        exact ⟨k, by rw [← U32Vec.length_view, hv1]; exact hk, e⟩) _ hm0)
    have X1 := ((XRF.refl x t).setClause C1.clear).setMarks (unmarkStack C1 C1.size 0 (Pu.foldl set1 t.marks))
    exact SOut.of F1 X1 [] (by simp) (by simp)
      (fun _ => covLL X1 hcr hdr (cov2_left ho (hneL o hox) (X1.tru o hot)))
  dsimp only at e1 hv1 hm1
  subst e1
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at ht'
  rw [hv0, List.nil_append] at hv1
  -- the literals of `c` in the clause and marked
  generalize hP1 : (t.clauseL c).filter (dlfP ({ t with clause := U32Vec.empty, marks := ByteArray.empty } : Solver) x) = P1 at hv1 hm1
  have hP1m : ∀ y, y ∈ P1 ↔ y ∈ t.clauseL c ∧ IDX y ≠ x ∧ ¬ t.IsFalse y := fun y => by
    rw [← hP1, List.mem_filter, dlfP_iff _ hc0]; rfl
  have hmk1 : ∀ y, m1.get! y.toNat ≠ 0 → y ∈ P1 := fun y hy => by
    rw [hm1] at hy
    rcases ((foldl_set1 P1 t.marks).2 _).mp hy with h' | ⟨z, hz, e, -⟩
    · exact absurd (hm0 _) h'
    · rwa [UInt32.toNat_inj.mp e] at hz
  have hmk2 : ∀ y, t.ValidLit y → y ∈ P1 → m1.get! y.toNat ≠ 0 := fun y hv hy => by
    rw [hm1]
    exact ((foldl_set1 P1 t.marks).2 _).mpr (Or.inr ⟨y, hy, rfl, by have := validLit_lt hv; omega⟩)
  have hm1s : m1.size = t.marks.size := by rw [hm1]; exact (foldl_set1 P1 t.marks).1
  generalize hr2 : Solver.dfrLargeSecondLoop _ x d _ 0 C1 m1 = r2 at ht'
  have hLS : DLSO ({ t with clause := U32Vec.empty, marks := ByteArray.empty } : Solver) x m1 (t.clauseL d) C1 r2 := by
    rw [← hr2]; exact dfrLS_loop _ hc0 x d m1 _ 0 C1 rfl
  obtain ⟨ok2, C⟩ := r2
  dsimp only at ht'
  have hgetP : ∀ {Q : List Lit}, C.view = P1 ++ Q → ∀ n, P1.length ≤ n → ∀ y ∈ P1, ∃ k, k < n ∧ C.get! k = y :=
    fun hv n hn y hy => by
      obtain ⟨k, hk, e⟩ := prefix_get hv hy
      exact ⟨k, by omega, e⟩
  rcases hLS with ⟨e2, hall2, hv2⟩ | ⟨e2, ⟨o, ho, hox, ho'⟩, Pu, hv2⟩
  rotate_left
  · -- a true literal in `d`, or a literal of `d` whose negation is in `c`
    dsimp only at e2 hv2
    subst e2
    simp only [Bool.not_false, ite_true] at ht'
    subst ht'
    rw [hv1] at hv2
    have hz : ∀ j, (unmarkStack C C.size 0 m1).get! j = 0 := by
      rw [hm1]
      exact um_zero (hgetP hv2 C.size (by rw [← U32Vec.length_view, hv2, List.length_append]; omega)) _ hm0
    have F1 := (FA.setClause h C.clear (clear_size' _)).setMarks (unmarkStack C C.size 0 m1)
      (by rw [unmarkStack_size, hm1s]) hz
    have X1 := ((XRF.refl x t).setClause C.clear).setMarks (unmarkStack C C.size 0 m1)
    refine SOut.of F1 X1 [] (by simp) (by simp) (fun _ => covLL X1 hcr hdr ?_)
    rcases ho' with hot | ⟨-, hm⟩
    · exact cov2_right ho (hneN o hox) (X1.tru o hot)
    · have hN := (hP1m _).mp (hmk1 _ hm)
      exact cov2_taut (z := NOT o) hN.1 (hneL _ hN.2.1) (by rw [NOT_NOT]; exact ho)
        (by rw [NOT_NOT]; exact hneN o hox)
  dsimp only at e2 hv2
  subst e2
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at ht'
  rw [hv1] at hv2
  -- the resolvent
  obtain ⟨R, hRdef⟩ : ∃ R, R = (t.clauseL c).filter (fun o => !(IDX o == x)) ++
      (t.clauseL d).filter (fun o => !(IDX o == x) && !Decidable.decide (o ∈ t.clauseL c)) := ⟨_, rfl⟩
  have hmemR : ∀ y, y ∈ R ↔ (y ∈ t.clauseL c ∧ IDX y ≠ x) ∨ (y ∈ t.clauseL d ∧ IDX y ≠ x ∧ y ∉ t.clauseL c) := by
    intro y; rw [hRdef]; simp [List.mem_filter]
  have hRx : ∀ y ∈ R, IDX y ≠ x := fun y hy => by
    rcases (hmemR y).mp hy with ⟨-, a⟩ | ⟨-, a, -⟩ <;> exact a
  have hnt : ∀ y ∈ R, ¬ t.IsTrue y := fun y hy => by
    rcases (hmemR y).mp hy with ⟨a, b⟩ | ⟨a, b, -⟩
    · exact hall1 y a b
    · exact (hall2 y a b).1
  have hx12 : ∀ y, y ∈ t.clauseL c → IDX y ≠ x → NOT y ∈ t.clauseL d → NOT y ∉ t.clauseL c → False := by
    intro y hyc hyx hNyd hNyc
    have hNyx : IDX (NOT y) ≠ x := by rw [IDX_NOT]; exact hyx
    obtain ⟨hnt2, hm2⟩ := hall2 (NOT y) hNyd hNyx
    have hnty : ¬ t.IsTrue y := hall1 y hyc hyx
    have hnfN : ¬ t.IsFalse (NOT y) := fun e => hnty ((hc.valCons y).1.mpr e)
    rcases hm2 hnfN with e | e
    · exact hNyc ((hP1m _).mp (hmk1 _ e)).1
    · rw [NOT_NOT] at e
      have hyP : y ∉ P1 := fun hy => hmk2 y (hcv y hyc) hy e
      have hfy : t.IsFalse y := Classical.byContradiction fun hf => hyP ((hP1m y).mpr ⟨hyc, hyx, hf⟩)
      exact hnt2 ((hc.valCons (NOT y)).1.mpr (by rw [NOT_NOT]; exact hfy))
  have hRV : ResV Φ (fv t) L R := by
    refine ⟨Implied.perm (implied_resolve (lit := L) hcI hdI) (fun y hy => ?_), ?_, fun y hy hn => ?_,
      fun y hy => ?_, fun y hy => ?_, fun y hy => by rw [hL]; exact hRx y hy⟩
    · rw [hmemR]
      rcases List.mem_append.mp hy with hy | hy
      · rw [List.mem_filter] at hy
        have hne : y ≠ L := by simpa using hy.2
        refine Or.inl ⟨hy.1, fun e => ?_⟩
        rcases hpiv y e with e' | e'
        · exact hne e'
        · exact hNc (e' ▸ hy.1)
      · rw [List.mem_filter] at hy
        have hne : y ≠ NOT L := by simpa using hy.2
        have hyx : IDX y ≠ x := fun e => by
          rcases hpiv y e with e' | e'
          · exact hLd (e' ▸ hy.1)
          · exact hne e'
        by_cases hyc : y ∈ t.clauseL c
        · exact Or.inl ⟨hyc, hyx⟩
        · exact Or.inr ⟨hy.1, hyx, hyc⟩
    · rw [hRdef, List.nodup_append]
      refine ⟨hcnd.filter _, hdnd.filter _, fun a ha b hb e => ?_⟩
      rw [List.mem_filter] at ha hb
      subst e
      have : ¬ IDX a = x ∧ a ∉ t.clauseL c := by simpa using hb.2
      exact this.2 ha.1
    · rcases (hmemR y).mp hy with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;>
        rcases (hmemR _).mp hn with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩
      · exact hcT y a1 b1
      · exact hx12 y a1 a2 b1 b3
      · exact hx12 (NOT y) b1 b2 (by rw [NOT_NOT]; exact a1) (by rw [NOT_NOT]; exact a3)
      · exact hdT y a1 b1
    · rcases (hmemR y).mp hy with ⟨a, -⟩ | ⟨a, -, -⟩
      · exact hcv y a
      · exact hdv y a
    · rcases (hmemR y).mp hy with ⟨a, -⟩ | ⟨a, -, -⟩
      · exact hcA y a
      · exact hdA y a
  have hCR : C.view = rfilt (fv t) R := by
    rw [hv2, hRdef, ← hP1]
    unfold rfilt
    rw [List.filter_append, List.filter_filter, List.filter_filter]
    congr 1
    · exact List.filter_congr (fun a _ => by
        unfold dlfP
        show (!(IDX a == x) && !vNeg (t.value a)) = (!vNeg (t.value a) && !(IDX a == x))
        cases (IDX a == x) <;> cases vNeg (t.value a) <;> rfl)
    · refine List.filter_congr (fun a ha => ?_)
      unfold dlsP
      show (!(IDX a == x) && !vNeg (t.value a) && (m1.get! a.toNat == 0)) =
        (!vNeg (t.value a) && (!(IDX a == x) && !Decidable.decide (a ∈ t.clauseL c)))
      by_cases hx : IDX a = x
      · have : (IDX a == x) = true := by simp [hx]
        rw [this]; cases vNeg (t.value a) <;> rfl
      by_cases hf : t.IsFalse a
      · rw [(vNeg_value hc a).mpr hf]; cases (IDX a == x) <;> rfl
      have e1 : (IDX a == x) = false := by simp [hx]
      have e2 : vNeg (t.value a) = false := by
        cases e : vNeg (t.value a)
        · rfl
        · exact absurd ((vNeg_value hc a).mp e) hf
      have hP1a : a ∈ P1 ↔ a ∈ t.clauseL c := ⟨fun h' => ((hP1m a).mp h').1, fun h' => (hP1m a).mpr ⟨h', hx, hf⟩⟩
      have key : (m1.get! a.toNat == 0) = !Decidable.decide (a ∈ t.clauseL c) := by
        by_cases hm : a ∈ t.clauseL c
        · have : m1.get! a.toNat ≠ 0 := hmk2 a (hdv a ha) (hP1a.mpr hm)
          simp [this, hm]
        · have : m1.get! a.toNat = 0 := Classical.byContradiction fun h' => hm (hP1a.mp (hmk1 a h'))
          simp [this, hm]
      rw [e1, e2, key]
      cases Decidable.decide (a ∈ t.clauseL c) <;> rfl
  have hfR : ∀ y ∈ R, y ∉ C.view → (fv t).IsFalse y := fun y hy hn => by
    rcases rfilt_or h.di.core R y hy with a | a
    · rw [← hCR] at a; exact absurd a hn
    · exact a
  have hcovR : ∀ t' : Solver, (fv t').Core → Cov2 (fv t') [R] L (t.clauseL c) (t.clauseL d) :=
    fun t' hc' => cov2_res hc' (List.mem_singleton_self _) (fun z hz => by
      rcases (hmemR z).mp hz with ⟨a, b⟩ | ⟨a, b, -⟩
      · exact Or.inl ⟨a, hneL z b⟩
      · exact Or.inr (Or.inl ⟨a, hneN z b⟩))
  split at ht'
  · rename_i e3
    subst ht'
    have e3' : C.size = 0 := by simpa using e3
    exact ⟨fun _ => ⟨h.di.unsat_of hRV.imp (fun y hy => hfR y hy (by rw [view_nil e3']; simp)), h.di.level⟩,
      fun e => by simp at e⟩
  rename_i e3
  split at ht'
  · rename_i e4
    subst ht'
    have e4' : C.size = 1 := by simpa using e4
    have hv1' := view_one C e4'
    have hu : C.get! 0 ∈ C.view := by rw [hv1']; simp
    have huR : C.get! 0 ∈ R ∧ ¬ (fv t).IsFalse (C.get! 0) := by
      rw [hCR] at hu; exact (mem_rfilt h.di.core).mp hu
    have hi : Implied Φ [C.get! 0] :=
      h.di.unit_of hRV.imp (fun y hy hne => hfR y hy (by rw [hv1']; simpa using hne))
    have hsz : (m1.set! (C.get! 0).toNat 0).size = t.marks.size := by rw [ByteArray.size_set!', hm1s]
    have hz : ∀ j, (m1.set! (C.get! 0).toNat 0).get! j = 0 := by
      intro j
      rw [ByteArray.get!_set!]
      split
      · rfl
      · rename_i hne
        apply Classical.byContradiction; intro hj
        obtain ⟨y, hy, e⟩ : ∃ y ∈ P1, y.toNat = j ∧ j < t.marks.size := by
          rw [hm1] at hj
          rcases ((foldl_set1 P1 t.marks).2 j).mp hj with h' | h'
          · exact absurd (hm0 j) h'
          · exact h'
        have hyC : y ∈ C.view := by rw [hv2]; exact List.mem_append_left _ hy
        rw [hv1', List.mem_singleton] at hyC
        subst hyC
        exact hne ⟨e.1, by rw [hm1s, e.1]; exact e.2⟩
    have F1 := (FA.setClause h C.clear (clear_size' _)).setMarks _ hsz hz
    have X0 := ((XRF.refl x t).setClause C.clear).setMarks (m1.set! (C.get! 0).toNat 0)
    exact SOut.pre X0 (SOut.unit F1 (hRx _ huR.1) (hRV.valid _ huR.1) ⟨hnt _ huR.1, huR.2⟩ (hRV.act _ huR.1) hi
      huR.1 hRx (fun X1 hc' => covLL (X0.trans X1) hcr hdr (hcovR _ hc')))
  rename_i e4
  have h2 : 2 ≤ C.size := by
    have a : C.size ≠ 0 := by simpa using e3
    have b : C.size ≠ 1 := by simpa using e4
    omega
  have hw : ({ t with clause := C } : Solver).watching = false := h.di.dense
  generalize hp : Solver.newIrredundantClause _ = p at ht'
  have hp' : p = ((({ t with clause := C } : Solver).newIrredundantClause).1,
      { (({ t with clause := C } : Solver).newIrredundantClause).2 with marks := m1 }) := by
    rw [← hp]; exact newClause_mk _ C hw m1
  subst hp'
  dsimp only at ht'
  subst ht'
  have hcm := newClause_cm ({ t with clause := C } : Solver) C hw
  have hXc : (({ t with clause := C } : Solver).newIrredundantClause).2.clause = C := hcm.1
  have hXm : (({ t with clause := C } : Solver).newIrredundantClause).2.marks = t.marks := hcm.2
  obtain ⟨F, XR, S, -⟩ := FA.newClause h hL hRV hnt hCR h2
    (((({ t with clause := C } : Solver).newIrredundantClause).2.clause.shrink C1.size).clear) (clear_size' _)
  have hC1 : C1.size = P1.length := by rw [← U32Vec.length_view, hv1]
  have hCs : P1.length ≤ C.size := by rw [← U32Vec.length_view, hv2, List.length_append]; omega
  have hget : ∀ y ∈ P1, ∃ k, k < ((({ t with clause := C } : Solver).newIrredundantClause).2.clause.shrink C1.size).size ∧
      ((({ t with clause := C } : Solver).newIrredundantClause).2.clause.shrink C1.size).get! k = y := by
    rw [hXc]
    intro y hy
    obtain ⟨k, hk, e⟩ := prefix_get hv2 hy
    refine ⟨k, ?_, ?_⟩
    · rw [U32Vec.size_shrink]; omega
    · rw [U32Vec.get!_shrink, ite_eq_left (by omega), e]
  have F' := F.setMarks (unmarkStack ((({ t with clause := C } : Solver).newIrredundantClause).2.clause.shrink C1.size)
      ((({ t with clause := C } : Solver).newIrredundantClause).2.clause.shrink C1.size).size 0 m1)
    (by rw [unmarkStack_size, hm1s]; exact congrArg ByteArray.size hXm.symm) (by rw [hm1]; exact um_zero hget _ hm0)
  have XR' := XR.setMarks (unmarkStack ((({ t with clause := C } : Solver).newIrredundantClause).2.clause.shrink C1.size)
      ((({ t with clause := C } : Solver).newIrredundantClause).2.clause.shrink C1.size).size 0 m1)
  refine SOut.of F' XR' [R] (by simpa using hRx) (fun e R' hR' => ?_) (fun _ => covLL XR' hcr hdr (hcovR _ F'.di.core))
  rw [List.mem_singleton] at hR'; subst hR'
  exact sub_setMarks (unmarkStack ((({ t with clause := C } : Solver).newIrredundantClause).2.clause.shrink C1.size)
      ((({ t with clause := C } : Solver).newIrredundantClause).2.clause.shrink C1.size).size 0 m1) (S e)

end FastelLL
end Solver
end LeanKissat
