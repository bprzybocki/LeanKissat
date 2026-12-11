import LeanKissat.Proofs.ElimFwdShrink
import LeanKissat.Proofs.ElimG

/-!
# Forward subsumption: the frame of a candidate

`CFr c s s'`: processing the candidate `c` keeps the unconnected live clauses other than `c`, adds no
occurrences, keeps the clause references, the redundancy of `c` and the frame key.
-/

namespace LeanKissat
namespace Solver

section CFrame
variable {Φ : (Nat → Bool) → Prop}

structure CFr (c : Ref) (s s' : Solver) : Prop where
  key : FKey s' = FKey s
  keep : ∀ r, r ≠ c → s.LiveRef r → ¬ Watched s r →
    s'.LiveRef r ∧ s'.clauseL r = s.clauseL r ∧ s'.arena.redundant r = s.arena.redundant r
  watched : ∀ r, Watched s' r → Watched s r
  refs : s'.refsL = s.refsL
  credu : s'.arena.redundant c = s.arena.redundant c

theorem CFr.refl (c : Ref) (s : Solver) : CFr c s s :=
  ⟨rfl, fun _ _ h _ => ⟨h, rfl, rfl⟩, fun _ h => h, rfl, rfl⟩

theorem CFr.trans {c : Ref} {a b d : Solver} (h1 : CFr c a b) (h2 : CFr c b d) : CFr c a d := by
  refine ⟨h2.key.trans h1.key, fun r hne hr hw => ?_, fun r hr => h1.watched r (h2.watched r hr),
    h2.refs.trans h1.refs, h2.credu.trans h1.credu⟩
  obtain ⟨k1, k2, k3⟩ := h1.keep r hne hr hw
  obtain ⟨k4, k5, k6⟩ := h2.keep r hne k1 (fun hw' => hw (h1.watched r hw'))
  exact ⟨k4, k5.trans k2, k6.trans k3⟩

/-- An arena with more garbage only on `c` or connected clauses. -/
theorem CFr.of_gonly {c : Ref} {s s' : Solver} (hl : s.arena.Layout) (hc : c ∈ s.refsL) {R : Ref → Prop}
    (hR : ∀ r, R r → r = c ∨ Watched s r) (hG : GOnly R s.arena s'.arena) (hk : FKey s' = FKey s)
    (hw : SubW s s') : CFr c s s' := by
  have hch := hG.1.chain hl
  refine ⟨hk, fun r hne hr hwr => ?_, fun r hr => hr.of_sub hw, hch, (hG.1.flags hc).1⟩
  · obtain ⟨k1, k2, k3⟩ := hG.keep hl hr.1 (fun h => (hR r h).elim hne hwr)
    refine ⟨⟨by unfold refsL; rw [hch]; exact hr.1, by rw [garbage_of_word0 k1]; exact hr.2⟩,
      by rw [clauseL_eq_litsL, clauseL_eq_litsL, k3], by unfold Arena.redundant; exact Arena.flag_eq_of_word0 k1 _⟩

theorem flush_subw {S : Solver → Prop} {P : Nat} {conn : Bool} {W : Solver} (D : DI Φ S P conn W) :
    SubW W W.flushUnitsWhileConnectedG := by
  obtain ⟨hw, hG⟩ := densePropagate_go D
  unfold flushUnitsWhileConnectedG
  dsimp only
  split
  · exact fun _ _ h => h
  · generalize W.densePropagateG = r at hw hG ⊢
    obtain ⟨res, t⟩ := r
    have hS : SubW W t := fun l w hw' => by unfold watchesOf at hw' ⊢; rw [← hw]; exact hw'
    cases res
    · exact hS
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      exact (ful_go D t.asg.trail.size W.propagate t hS hG).1

theorem cfr_mcg {c : Ref} {s : Solver} (hl : s.arena.Layout) (hc : c ∈ s.refsL) {d : Ref} (hd : d ∈ s.refsL)
    (hdR : d = c ∨ Watched s d) : CFr c s (s.markClauseAsGarbage d) := by
  obtain ⟨-, m2, m3, -⟩ := markClauseAsGarbage_lf s d
  obtain ⟨G, -, hoth⟩ := setGarbage_gset hl hd
  refine CFr.of_gonly hl hc (R := fun r => r = d) (fun r e => by rw [e]; exact hdR)
    ⟨by rw [m2]; exact G, fun x hx hne => Classical.byContradiction fun e => hne (by rw [m2]; exact hoth x hx e)⟩
    (mcg_fkey s d) (fun l w hw => by unfold watchesOf at hw ⊢; rw [m3] at hw; exact hw)

theorem cfr_unit {c : Ref} {s : Solver} (hl : s.arena.Layout) (hc : c ∈ s.refsL) (x : Lit) :
    CFr c s (s.learnedUnit x) := by
  obtain ⟨f1, f2, -, -⟩ := learnedUnit_fields s x
  refine CFr.of_gonly hl hc (R := fun _ => False) (fun _ h => h.elim) (by rw [f1]; exact GOnly.refl _ _)
    (assign_fkey _ _ _ _ _ _) (fun l w hw => by unfold watchesOf at hw ⊢; rw [f2] at hw; exact hw)

theorem cfr_flush {S : Solver → Prop} {P : Nat} {conn : Bool} {c : Ref} {s : Solver} (D : DI Φ S P conn s)
    (hc : c ∈ s.refsL) : CFr c s s.flushUnitsWhileConnectedG :=
  CFr.of_gonly D.lay hc (fun _ h => Or.inr h) (flush_gonly D) (flush_fkey s) (flush_subw D)

theorem cfr_fwd {c : Ref} {s s' : Solver} (hl : s.arena.Layout) (hc : c ∈ s.refsL) (h : FwdFr s s') : CFr c s s' := by
  obtain ⟨A, W, F, st, e, -⟩ := h.shape
  exact CFr.of_gonly hl hc (fun r hr => Or.inr hr.1) h.go (by rw [e]; rfl) h.subw

theorem cfr_fs {c : Ref} {s : Solver} (hl : s.arena.Layout) (hc : c ∈ s.refsL) (F : U32Vec) (st : Counters) :
    CFr c s { s with flags := F, stats := st } :=
  CFr.of_gonly hl hc (R := fun _ => False) (fun _ h => h.elim) (GOnly.refl _ _) rfl (fun _ _ h => h)

theorem cfr_setGarbage {c : Ref} {s : Solver} (hl : s.arena.Layout) (hc : c ∈ s.refsL) :
    CFr c s { s with arena := s.arena.setGarbage c true } := by
  obtain ⟨G, -, hoth⟩ := setGarbage_gset hl hc
  exact CFr.of_gonly hl hc (R := fun r => r = c) (fun r e => Or.inl e)
    ⟨G, fun x hx hne => Classical.byContradiction fun e => hne (hoth x hx e)⟩ rfl (fun _ _ h => h)

theorem cfr_replace {c : Ref} {s : Solver} {A : Arena}
    (hch : A.chain 0 A.sizeWards = s.arena.chain 0 s.arena.sizeWards)
    (hoth : ∀ x ∈ s.arena.chain 0 s.arena.sizeWards, x ≠ c →
      A.word0 x = s.arena.word0 x ∧ A.size x = s.arena.size x ∧ A.litsL x = s.arena.litsL x)
    (hrc : A.redundant c = s.arena.redundant c) : CFr c s { s with arena := A } := by
  refine ⟨rfl, fun r hne hr _ => ?_, fun _ h => h, by unfold refsL; exact hch, hrc⟩
  obtain ⟨e0, -, e2⟩ := hoth r hr.1 hne
  refine ⟨⟨by show r ∈ A.chain 0 A.sizeWards; rw [hch]; exact hr.1, by
    show A.garbage r = false; rw [garbage_of_word0 e0]; exact hr.2⟩,
    by rw [clauseL_eq_litsL, clauseL_eq_litsL]; exact e2, by
    show A.redundant r = _; unfold Arena.redundant; exact Arena.flag_eq_of_word0 e0 _⟩

theorem cfr_watchBin {c : Ref} {s : Solver} {a b : Lit} (ha : a.toNat < s.watches.size) (hb : b.toNat < s.watches.size)
    (hab : a ≠ b) (ha31 : a.toNat < 2 ^ 31) (hb31 : b.toNat < 2 ^ 31) : CFr c s (s.watchBinary a b) := by
  have hsh : s.watchBinary a b = { s with watches := (s.watchBinary a b).watches } := rfl
  refine ⟨by rw [hsh]; rfl, fun r _ hr _ => ⟨by rw [hsh]; exact hr, by rw [hsh]; rfl, by rw [hsh]⟩,
    fun r ⟨l, w, hw, hbw, e⟩ => ⟨l, w, ?_, hbw, e⟩, by rw [hsh]; rfl, by rw [hsh]⟩
  rw [watchBinary_lists ha hb hab l] at hw
  simp only [List.mem_append] at hw
  rcases hw with (hw | hw) | hw
  · exact hw
  · split at hw
    · simp at hw; rw [hw, binary_is_binary _ hb31] at hbw; simp at hbw
    · simp at hw
  · split at hw
    · simp at hw; rw [hw, binary_is_binary _ ha31] at hbw; simp at hbw
    · simp at hw

/-! ### Marks -/

theorem byteArray_ext {a b : ByteArray} (h : a.size = b.size) (h2 : ∀ j, a.get! j = b.get! j) : a = b := by
  cases a with
  | mk da =>
    cases b with
    | mk db =>
      congr 1
      apply Array.ext h
      intro j h1 h2'
      have := h2 j
      show da[j] = db[j]
      have e1 : (ByteArray.mk da).get! j = da[j] := by
        show da[j]! = da[j]; rw [getElem!_pos da j h1]
      have e2 : (ByteArray.mk db).get! j = db[j] := by
        show db[j]! = db[j]; rw [getElem!_pos db j h2']
      rw [← e1, ← e2]; exact this

theorem foldl_unmark (L : List Lit) : ∀ (m : ByteArray),
    (L.foldl (fun m l => m.set! l.toNat 0) m).size = m.size ∧
    ∀ j, (L.foldl (fun m l => m.set! l.toNat 0) m).get! j = if j ∈ L.map UInt32.toNat then 0 else m.get! j := by
  induction L with
  | nil => intro m; exact ⟨rfl, fun j => by simp⟩
  | cons x L ih =>
    intro m
    obtain ⟨h1, h2⟩ := ih (m.set! x.toNat 0)
    refine ⟨by simp only [List.foldl_cons]; rw [h1, ByteArray.size_set!], fun j => ?_⟩
    simp only [List.foldl_cons]
    rw [h2 j, ByteArray.get!_set!]
    by_cases hj : j ∈ L.map UInt32.toNat
    · rw [ite_eq_left hj, ite_eq_left (by simp only [List.map_cons, List.mem_cons]; exact Or.inr hj)]
    · rw [ite_eq_right hj]
      have hmem : j ∈ (x :: L).map UInt32.toNat ↔ x.toNat = j ∨ j ∈ L.map UInt32.toNat := by
        simp [eq_comm]
      by_cases e : x.toNat = j
      · rw [ite_eq_left (hmem.mpr (Or.inl e))]
        by_cases hs : x.toNat < m.size
        · rw [ite_eq_left ⟨e, hs⟩]
        · rw [ite_eq_right (fun h => hs h.2), ← e]; exact ByteArray.get!_oob m _ hs
      · rw [ite_eq_right (fun h => e h.1), ite_eq_right (fun h => (hmem.mp h).elim e hj)]

/-- Unmarking the literals of `c` restores clean marks. -/
theorem unmark_eq {t : Solver} {c : Ref} {m0 : ByteArray} (hz : ∀ j, m0.get! j = 0) (hsz : t.marks.size = m0.size)
    (hdiff : ∀ j, t.marks.get! j ≠ m0.get! j → j ∈ (t.clauseL c).map UInt32.toNat) :
    t.unmarkClause c = { t with marks := m0 } := by
  unfold unmarkClause
  dsimp only
  congr 1
  rw [← Array.foldl_toList, lits_toList, ← clauseL_eq_litsL]
  obtain ⟨h1, h2⟩ := foldl_unmark (t.clauseL c) t.marks
  apply byteArray_ext (by rw [h1, hsz])
  intro j
  rw [h2 j, hz j]
  split
  · rfl
  · rename_i hj
    exact Classical.byContradiction fun e => hj (hdiff j (by rw [hz j]; exact e))

theorem cfr_remark {c : Ref} {s X : Solver} {M : ByteArray} (h : CFr c { s with marks := M } X) :
    CFr c s { X with marks := s.marks } := by
  have hk := h.key
  simp only [FKey, Prod.mk.injEq] at hk
  obtain ⟨k1, k2, k3, k4, -, k6, k7, k8, k9⟩ := hk
  refine ⟨?_, fun r hne hr hw => h.keep r hne hr hw, fun r hr => h.watched r hr, h.refs, h.credu⟩
  simp only [FKey, Prod.mk.injEq]
  exact ⟨k1, k2, k3, k4, trivial, k6, k7, k8, k9⟩

theorem FInW.noTaut {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) {c : Ref}
    {D : List Lit} (hD : FInW t c D) : NoTaut D := by
  rcases hD with ⟨a, b, hab, rfl⟩ | ⟨d, -, hd, -, rfl⟩
  · have hnt := h.btaut a b hab
    intro x hx hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hn
    rcases hx with rfl | rfl <;> rcases hn with hn | hn
    · exact NOT_ne' x hn
    · exact hnt hn.symm
    · exact hnt (by rw [← hn, NOT_NOT])
    · exact NOT_ne' x hn
  · exact h.taut d hd

/-! ### The kept literals -/

theorem KFw_eq (s : Solver) (c : Ref) (remove : Lit) (i : Nat) :
    s.KFw c remove i = (s.NFt c i).filter (fun y => y != remove) := by
  unfold KFw NFt
  simp only [List.filter_filter]

/-- The invariant of `fwdPairLoop`. -/
structure PLI (s0 : Solver) (c : Ref) (remove : Lit) (i : Nat) (first second : Lit) (s : Solver) : Prop where
  shape : ∃ F st, s = { s0 with flags := F, stats := st } ∧ actF F = actF s0.flags ∧ fxS F = fxS s0.flags
  p0 : s0.KFw c remove i = [] → first = INVALID_LIT ∧ second = INVALID_LIT
  p1 : ∀ a, s0.KFw c remove i = [a] → first = a ∧ second = INVALID_LIT
  p2 : ∀ a b, s0.KFw c remove i = [a, b] → first = a ∧ second = b

theorem fwdPairLoop_spec (s0 : Solver) (c : Ref) (remove : Lit) (n : Nat) (hn : n = (s0.arena.size c).toNat)
    (hvalid : ∀ k, k < n → s0.arena.lit c k ≠ INVALID_LIT) :
    ∀ (i : Nat) (first second : Lit) (s : Solver), i ≤ n → PLI s0 c remove i first second s →
      PLI s0 c remove n (fwdPairLoop c remove n i first second s).1 (fwdPairLoop c remove n i first second s).2.1
        (fwdPairLoop c remove n i first second s).2.2 := by
  intro i first second s
  fun_induction fwdPairLoop c remove n i first second s with
  | case1 i first second s hi lit he ih =>
    intro hle hI
    have hl : lit = s0.arena.lit c i := by
      have hp : ∀ t : Solver, PLI s0 c remove i first second t → t.arena = s0.arena := by
        intro t h; obtain ⟨F, st, rfl, -⟩ := h.shape; rfl
      show s.arena.lit c i = _; rw [hp s hI]
    have hK : s0.KFw c remove (i + 1) = s0.KFw c remove i := by
      rw [KFw_succ s0 c remove (by omega)]
      have : (s0.arena.lit c i != remove) = false := by rw [← hl]; simpa using he
      simp [this]
    exact ih (by omega) ⟨hI.shape, by rw [hK]; exact hI.p0, by rw [hK]; exact hI.p1, by rw [hK]; exact hI.p2⟩
  | case2 i first second s hi lit he hv ih =>
    intro hle hI
    obtain ⟨F, st, hs, -⟩ := hI.shape
    have hl : lit = s0.arena.lit c i := by show s.arena.lit c i = _; rw [hs]
    have hK : s0.KFw c remove (i + 1) = s0.KFw c remove i := by
      rw [KFw_succ s0 c remove (by omega)]
      have : vNeg (s0.value (s0.arena.lit c i)) = true := by
        rw [← hl]; unfold value at hv ⊢; rw [hs] at hv; exact hv
      simp [this]
    exact ih (by omega) ⟨hI.shape, by rw [hK]; exact hI.p0, by rw [hK]; exact hI.p1, by rw [hK]; exact hI.p2⟩
  | case3 i first second s hi lit he hv first' second' heq ih =>
    intro hle hI
    obtain ⟨F, st, hs, hf1, hf2⟩ := hI.shape
    have hl : lit = s0.arena.lit c i := by show s.arena.lit c i = _; rw [hs]
    have hK : s0.KFw c remove (i + 1) = s0.KFw c remove i ++ [lit] := by
      rw [KFw_succ s0 c remove (by omega)]
      have h1 : (s0.arena.lit c i != remove) = true := by rw [← hl]; simpa using he
      have h2 : vNeg (s0.value (s0.arena.lit c i)) = false := by
        rw [← hl]; unfold value at hv ⊢; rw [hs] at hv; simpa using hv
      simp [h1, h2, hl]
    have hlv : lit ≠ INVALID_LIT := by rw [hl]; exact hvalid i hi
    apply ih (by omega)
    have hfa := actF_markAddedLiterals [lit] s
    have hfx := fxS_markAddedLiterals [lit] s
    simp only [List.foldl_cons, List.foldl_nil] at hfa hfx
    refine ⟨⟨(s.markAddedLiteral lit).flags, (s.markAddedLiteral lit).stats, ?_, by rw [hfa, hs, hf1],
      by rw [hfx, hs, hf2]⟩, fun e => ?_, fun a e => ?_, fun a b e => ?_⟩
    · rw [markAddedLiteral_shape', hs]
    · rw [hK] at e; simp at e
    · rw [hK] at e
      have h0 : s0.KFw c remove i = [] := by
        cases h' : s0.KFw c remove i with
        | nil => rfl
        | cons x r => rw [h'] at e; simp at e
      have := hI.p0 h0
      rw [h0] at e; simp at e
      rw [dite_eq_left_iff.mpr (fun h => absurd (by simp [this.1]) h)] at heq
      simp only [Prod.mk.injEq] at heq
      exact ⟨heq.1.symm.trans e, heq.2.symm.trans this.2⟩
    · rw [hK] at e
      cases h' : s0.KFw c remove i with
      | nil => rw [h'] at e; simp at e
      | cons x r =>
        cases r with
        | nil =>
          rw [h'] at e
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
          obtain ⟨rfl, rfl, -⟩ := e
          have := hI.p1 x h'
          have hx : x ≠ INVALID_LIT := by
            have hm : x ∈ s0.KFw c remove i := by rw [h']; simp
            unfold KFw at hm
            obtain ⟨k, hk, hks, e'⟩ := mem_take_clauseL (List.mem_filter.mp hm).1
            rw [← e']; exact hvalid k (by omega)
          rw [dite_eq_right_iff.mpr (fun h => absurd h (by rw [this.1]; simpa using hx))] at heq
          simp only [Prod.mk.injEq] at heq
          exact ⟨heq.1.symm.trans this.1, heq.2.symm⟩
        | cons y r' => rw [h'] at e; simp at e
  | case4 i first second s hi =>
    intro hle hI
    have : i = n := by omega
    subst this; exact hI

end CFrame

end Solver
end LeanKissat
