import LeanKissat.Proofs.ElimSpec
import LeanKissat.Proofs.ElimGEq
import LeanKissat.Proofs.BpftCert
import LeanKissat.Proofs.ElimMeasure

/-!
# The hooks of elimination

The certificates of the elimination code (`DenseHooks`, `DupHooks`, `FscHooks`, `CandHooks`,
`FsdeHooks`, `VarHooks`, `LoopHooks`, `RoundHooks`, `ElimHooks`), instantiated with the invariants
of the proofs on the models (`Proofs/ElimG.lean`). The dense propagation loop runs on states with
the dense invariant `DI` at the propagation position (`KD`).
-/

namespace LeanKissat
namespace Solver

/-- The certificate of dense propagation at trail position `i`: the dense invariant, up to the
  extension stack (`weaken_clauses` flushes with the entries of the pivot pushed before the pivot
  is marked eliminated). -/
def KD (s : Solver) (i : Nat) : Prop :=
  ∃ (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat) (conn : Bool) (E : Array Extension),
    DI Φ S P conn (setE { s with propagate := i } E)

theorem kd_of {Φ : (Nat → Bool) → Prop} {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver}
    (D : DI Φ S P conn s) : KAt KD s := ⟨Φ, S, P, conn, s.extend, D⟩

theorem kd_step {Φ : (Nat → Bool) → Prop} {S : Solver → Prop} {P : Nat} {conn : Bool} (s : Solver) (i : Nat)
    (D : DI Φ S P conn { s with propagate := i }) (hc : i < s.asg.trail.size)
    (hr : (s.densePropagateLiteral (s.asg.trail.get! i)).1 = true) :
    ∃ P', DI Φ S P' conn { (s.densePropagateLiteral (s.asg.trail.get! i)).2 with propagate := i + 1 } := by
  have hn := trail_get!_some s hc
  have hi' : i < s.trailL.length := by rw [trailL_length]; exact hc
  have W : WOut Φ S P conn i (s.watchesOf (NOT (s.asg.trail.get! i))) s
      (s.densePropagateLiteral (s.asg.trail.get! i)) :=
    denseWatchLoop_spec _ 0 s rfl D rfl hi' (by rw [NOT_NOT]; exact hn) (fun k _ hk => absurd hk (by omega))
  generalize s.densePropagateLiteral (s.asg.trail.get! i) = r at W hr ⊢
  obtain ⟨res, s1⟩ := r
  simp only at hr
  subst hr
  obtain ⟨D1, hW1⟩ := W.ok rfl
  obtain ⟨L, hL⟩ := W.trail
  have hws1 : s1.watchesOf (NOT (s.asg.trail.get! i)) = s.watchesOf (NOT (s.asg.trail.get! i)) := by
    unfold watchesOf; rw [W.watches]
  have hi1 : i < s1.trailL.length := by
    show i < (s1 : Solver).trailL.length
    rw [hL, List.length_append]; omega
  have hn1 : s1.trailL[i]? = some (NOT (NOT (s.asg.trail.get! i))) := by
    show (s1 : Solver).trailL[i]? = _
    rw [hL, List.getElem?_append_left hi', NOT_NOT]; exact hn
  exact ⟨_, D1.advance hws1 hi1 hn1 hW1⟩

theorem denseHooks : DenseHooks KD where
  cap s i := by
    rintro ⟨Φ, S, P, conn, E, D⟩
    have := D.shd.inv.trail_le
    rw [trailL_length] at this
    exact this
  step s i := by
    rintro ⟨Φ, S, P, conn, E, D⟩ hc hr
    have hr' : ((setE s E).densePropagateLiteral ((setE s E).asg.trail.get! i)).1 = true := by
      rw [densePropagateLiteral_setE]; exact hr
    obtain ⟨P', D'⟩ := kd_step (setE s E) i D hc hr'
    rw [show (setE s E).asg.trail.get! i = s.asg.trail.get! i from rfl, densePropagateLiteral_setE] at D'
    exact ⟨Φ, S, P', conn, E, D'⟩
  vars s lit := by
    have := dwl_fkey (NOT lit) (s.watchesOf (NOT lit)) 0 s
    unfold densePropagateLiteral
    simp only [FKey, Prod.mk.injEq] at this
    exact this.2.2.2.2.2.2.2.1

/-! ### Frames of the `inconsistent` flag -/

theorem mcg_inc (s : Solver) (r : Ref) : (s.markClauseAsGarbage r).inconsistent = s.inconsistent := by
  rw [markClauseAsGarbage_shape]

theorem learnedUnit_inc (s : Solver) (x : Lit) : (s.learnedUnit x).inconsistent = s.inconsistent := by
  have := assign_anaSide s s.probing 0 false x UNIT_REASON
  simp only [anaSide, Prod.mk.injEq] at this
  exact this.2.2.2.2.2.2.2.2.1

theorem fwdLoop_inc (b : Bool) (ws : WVec) : ∀ (p : Nat) (out : Array UInt32) (r : Lit) (st ch : UInt64) (s : Solver),
    (fwdLoop b ws p out r st ch s).2.2.2.2.2.2.inconsistent = s.inconsistent := by
  intro p out r st ch s
  fun_induction fwdLoop b ws p out r st ch s
  all_goals first
    | rfl
    | (rename_i ih; exact ih)
    | exact mcg_inc _ _

theorem forwardLiteral_inc (s : Solver) (lit : Lit) (b : Bool) (r : Lit) (limit : Nat) :
    (s.forwardLiteral lit b r limit).2.2.inconsistent = s.inconsistent := by
  unfold forwardLiteral
  dsimp only
  split
  · rfl
  split
  · rfl
  have h := fwdLoop_inc b (s.watchesOf lit) 0 #[] r (1 + cacheLines (UInt64.ofNat (s.watchesOf lit).size)) 0 s
  generalize fwdLoop _ _ _ _ _ _ _ _ = R at h ⊢
  obtain ⟨sub, rem, p, out, steps, checks, t⟩ := R
  dsimp only at h ⊢
  split
  · exact h
  · exact h

theorem inc_of_eq3 {α β : Type} {R : α × β × Solver} {a : α} {b : β} {t s : Solver} (hR : R = (a, b, t))
    (h : R.2.2.inconsistent = s.inconsistent) : t.inconsistent = s.inconsistent := by subst hR; exact h

theorem fwdMarkedLoop_inc (c : Ref) (limit n : Nat) : ∀ (i : Nat) (r : Lit) (s : Solver),
    (fwdMarkedLoop c limit n i r s).2.2.inconsistent = s.inconsistent := by
  intro i r s
  fun_induction fwdMarkedLoop c limit n i r s
  · rename_i ih; exact ih
  · rename_i x; exact inc_of_eq3 x (forwardLiteral_inc _ _ _ _ _)
  · rename_i x1 _ _ _ x2
    exact (inc_of_eq3 x2 (forwardLiteral_inc _ _ _ _ _)).trans (inc_of_eq3 x1 (forwardLiteral_inc _ _ _ _ _))
  · rename_i x1 _ _ _ _ x2 _ ih
    exact ih.trans ((inc_of_eq3 x2 (forwardLiteral_inc _ _ _ _ _)).trans (inc_of_eq3 x1 (forwardLiteral_inc _ _ _ _ _)))
  · rfl

theorem forwardMarkedClause_inc (s : Solver) (c : Ref) : (s.forwardMarkedClause c).2.2.inconsistent = s.inconsistent := by
  unfold forwardMarkedClause; exact fwdMarkedLoop_inc _ _ _ _ _ _

/-! ### Forward subsumption of a candidate -/

/-- The candidates of `forward_subsumed_clause`: live, irredundant, unconnected, with the marks cleared. -/
def CF (s : Solver) (c : Ref) : Prop :=
  ∃ (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat), DI Φ S P false s ∧ s.LiveRef c ∧
    s.arena.redundant c = false ∧ ¬ Watched s c ∧ ∀ j, s.marks.get! j = 0

/-- The states flushed by `forward_subsumed_clause` (the model with the identity as flush) have the
  invariant. -/
theorem fsc_pre {s : Solver} {c : Ref} (hc : CF s c) :
    ∃ (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat),
      (fscK id s c #[] (s.fwdMarkScan c 0 s.marks 0 INVALID_LIT)).2.2.2.inconsistent = false →
        DI Φ S P false (fscK id s c #[] (s.fwdMarkScan c 0 s.marks 0 INVALID_LIT)).2.2.2 := by
  obtain ⟨Φ, S, P, D, hc, hcr, hcw, hm0⟩ := hc
  exact ⟨Φ, S, P, fsc_gen (fl := id) (nb := #[])
    (Out := fun R => R.2.2.2.inconsistent = false → DI Φ S P false R.2.2.2)
    (fun _ h => h.di) (fun _ _ _ D _ _ _ => D) D hc hcr hcw hm0⟩

theorem fsc_unit_hook (s : Solver) (c : Ref) (m : ByteArray) (nf : Nat) (u : Lit) (hc : CF s c)
    (hp : ({ s with marks := .empty } : Solver).fwdMarkScan c 0 s.marks 0 INVALID_LIT = (m, some (nf, u)))
    (h0 : ¬ (nf == 0) = true) (h1 : (nf == 1) = true) :
    KAt KD (((({ ({ s with marks := .empty } : Solver) with marks := m } : Solver).unmarkClause c).learnedUnit u).markClauseAsGarbage c) := by
  have hcons : s.inconsistent = false := by obtain ⟨_, _, _, D, -⟩ := hc; exact D.incons
  obtain ⟨Φ, S, P, G⟩ := fsc_pre hc
  rw [fwdMarkScan_marks] at hp
  rw [hp] at G
  have e : (fscK id s c #[] (m, some (nf, u))).2.2.2 =
      ((({ s with marks := m } : Solver).unmarkClause c).learnedUnit u).markClauseAsGarbage c := by
    show (fscS id { s with marks := m } c #[] nf u).2.2.2 = _
    unfold fscS; rw [ite_eq_right h0, ite_eq_left h1]; rfl
  rw [e] at G
  refine kd_of (G ?_)
  rw [mcg_inc, learnedUnit_inc]; exact hcons

theorem fscM_str (fl : Solver → Solver) (c : Ref) (nb : Array Lit) (nf : Nat) (u : Lit) (q : Bool × Lit × Solver)
    (hsub : ¬ q.1 = true) (hrm : (q.2.1 != INVALID_LIT) = true) (h2 : (nf == 2) = true) :
    (fscM fl c nb nf u q).2.2.2 =
      fl (((INC! (q.2.2.unmarkClause c) strengthened).learnedUnit (u ^^^ q.2.1)).markClauseAsGarbage c) := by
  obtain ⟨sub, rem, t⟩ := q
  simp only at hsub hrm
  unfold fscM fscR
  simp only [hsub, hrm, h2, ite_true, ite_false, Bool.false_eq_true]

theorem fsc_str_hook (s : Solver) (c : Ref) (m : ByteArray) (nf : Nat) (u : Lit) (hc : CF s c)
    (hp : ({ s with marks := .empty } : Solver).fwdMarkScan c 0 s.marks 0 INVALID_LIT = (m, some (nf, u)))
    (h0 : ¬ (nf == 0) = true) (h1 : ¬ (nf == 1) = true) (q : Bool × Lit × Solver)
    (hq : q = ({ ({ s with marks := .empty } : Solver) with marks := m } : Solver).forwardMarkedClause c)
    (hsub : ¬ q.1 = true) (hrm : (q.2.1 != INVALID_LIT) = true) (h2 : (nf == 2) = true) :
    KAt KD (((INC! (q.2.2.unmarkClause c) strengthened).learnedUnit (u ^^^ q.2.1)).markClauseAsGarbage c) := by
  have hcons : s.inconsistent = false := by obtain ⟨_, _, _, D, -⟩ := hc; exact D.incons
  obtain ⟨Φ, S, P, G⟩ := fsc_pre hc
  rw [fwdMarkScan_marks] at hp
  rw [hp] at G
  have hq' : q = ({ s with marks := m } : Solver).forwardMarkedClause c := hq
  have e : (fscK id s c #[] (m, some (nf, u))).2.2.2 =
      ((INC! (q.2.2.unmarkClause c) strengthened).learnedUnit (u ^^^ q.2.1)).markClauseAsGarbage c := by
    show (fscS id { s with marks := m } c #[] nf u).2.2.2 = _
    unfold fscS; rw [ite_eq_right h0, ite_eq_right h1, ← hq']
    exact fscM_str id c #[] nf u q hsub hrm h2
  rw [e] at G
  refine kd_of (G ?_)
  rw [mcg_inc, learnedUnit_inc]
  show (q.2.2.unmarkClause c).inconsistent = false
  show q.2.2.inconsistent = false
  rw [hq', forwardMarkedClause_inc]; exact hcons

theorem fscHooks : FscHooks KD CF where
  dense := denseHooks
  unit := fsc_unit_hook
  str s c m nf u hc hp h0 h1 := fsc_str_hook s c m nf u hc hp h0 h1 _ rfl


/-! ### The candidate loop -/

/-- The invariant of the candidate loop of `forward_subsume_all_clauses` at position `p`. -/
def LC (cands : Array Ref) (occlim p : Nat) (s : Solver) : Prop :=
  ∃ (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat) (s0 : Solver), cands.toList.Nodup ∧
    (∀ j, s0.marks.get! j = 0) ∧ occlim < MAX_SIZE_T ∧ s.inconsistent = false ∧ FCI Φ S P s0 cands p s

theorem candHooks : CandHooks KD CF LC where
  fsc := fscHooks
  cand cands occlim p s h hp := by
    obtain ⟨Φ, S, P, s0, hnd, hm0, -, hcons, hI⟩ := h
    obtain ⟨D, hc, hcr, hcw, hm, -⟩ := fcl_step hnd hm0 #[] hcons hI hp
    rw [getElem!_pos cands p hp]
    exact ⟨Φ, S, P, D, hc, hcr, hcw, hm⟩
  next cands occlim p nb s h hp := by
    intro t hinc
    have et : t = (s.forwardSubsumedClauseG cands[p]! nb).2.2.2 := by
      show (s.forwardSubsumedClause fscHooks cands[p]! _ nb).2.2.2 = _
      rw [forwardSubsumedClause_eqG]
    rw [et] at hinc ⊢
    obtain ⟨Φ, S, P, s0, hnd, hm0, hocc, hcons, hI⟩ := h
    obtain ⟨h1, h2⟩ := fcl_next hnd hm0 hocc hcons hI hp (getElem!_pos cands p hp) (nb := nb)
      (b1 := (s.forwardSubsumedClauseG cands[p]! nb).1) (b2 := (s.forwardSubsumedClauseG cands[p]! nb).2.1)
      (nb' := (s.forwardSubsumedClauseG cands[p]! nb).2.2.1) rfl hinc
    exact ⟨Φ, S, P, s0, hnd, hm0, hocc, h1, h2⟩

/-! ### Forward subsumption -/

/-- The states of forward subsumption during elimination: dense, with only binary watches and the
  marks cleared. -/
def AFw (s : Solver) : Prop :=
  ∃ (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat), DI Φ S P false s ∧ AllBinW s ∧
    (∀ j, s.marks.get! j = 0) ∧ s.options.subsumeocclim < MAX_SIZE_T

/-- The states of `remove_all_duplicated_binary_clauses`. -/
def DF (s : Solver) : Prop :=
  ∃ (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat), DI Φ S P false s ∧ AllBinW s ∧
    ∀ j, s.marks.get! j = 0

theorem dupHooks : DupHooks KD DF where
  dense := denseHooks
  flush s units t := by
    rintro ⟨Φ, S, P, D0, hB, hm0⟩ hp _ hc
    obtain ⟨D1, K1, B1, hU⟩ := dupFold_out D0 hB hm0 hp
    have DU := dupUnitsLoop_spec (s0 := s) units 0 t D1 K1 B1 hU
    exact kd_of (DU.di (by simpa using hc))

theorem fsa_start {Φ : (Nat → Bool) → Prop} {S : Solver → Prop} {P : Nat} {s0 : Solver} (D0 : DI Φ S P false s0)
    (hB : AllBinW s0) (hm0 : ∀ j, s0.marks.get! j = 0) (hocc : s0.options.subsumeocclim < MAX_SIZE_T)
    {s1 : Solver} {cands : Array Ref} (hf : s0.findForwardCandidates = (s1, cands)) :
    LC (Radix.radixSortArray32 (fun c => s1.arena.size c) cands) s1.options.subsumeocclim 0 s1 := by
  have hnw0 : ∀ r, ¬ Watched s0 r := fun r ⟨l, w, hw, hb, _⟩ => by rw [hB l w hw] at hb; simp at hb
  have CL := candLoop_spec (S := S) (P := P) s0.lastIrredundant s0.options.subsumeclslim
    (s0.arena.clauseRefsFrom 0).toList s0 #[] [] (by rw [Arena.clauseRefsFrom_eq0 D0.lay]; simp; rfl) D0 hnw0 (by simp)
    (fun r hr => by simp at hr)
  have hfc : s0.findForwardCandidates = candLoop s0.lastIrredundant s0.options.subsumeclslim
    (s0.arena.clauseRefsFrom 0).toList s0 #[] := rfl
  rw [hfc] at hf
  rw [hf] at CL
  obtain ⟨D1, nw1, k1, nd1, lv1⟩ := CL
  dsimp only at D1 nw1 k1 nd1 lv1
  have hopt : s1.options = s0.options := by
    have := k1; simp only [FKey, Prod.mk.injEq] at this; exact this.2.2.2.1
  have hm1 : ∀ j, s1.marks.get! j = 0 := by
    have := k1; simp only [FKey, Prod.mk.injEq] at this; rw [this.2.2.2.2.1]; exact hm0
  generalize hcs : Radix.radixSortArray32 (fun c => s1.arena.size c) cands = cs
  have hndc : cs.toList.Nodup := by rw [← hcs]; exact Radix.radixSortArray32_nodup _ _ nd1
  have hmemc : ∀ r ∈ cs.toList, r ∈ cands.toList := fun r hr => by
    rw [← hcs] at hr; exact (Radix.radixSortArray32_perm _ cands).subset hr
  refine ⟨Φ, S, P, s1, hndc, hm1, by rw [hopt]; exact hocc, D1.incons, ?_⟩
  exact ⟨fun e => by rw [D1.incons] at e; simp at e, fun _ => D1, fun _ => rfl, fun _ r hr => absurd hr (nw1 r),
    fun _ k hk _ => lv1 _ (hmemc cs[k] (by simp))⟩

theorem fsdeHooks : FsdeHooks KD CF LC AFw DF AFw where
  dup := dupHooks
  cand := candHooks
  start s s1 cands h hf := by
    obtain ⟨Φ, S, P, D0, hB, hm0, hocc⟩ := h
    exact fsa_start D0 hB hm0 hocc hf
  d s h := by
    obtain ⟨Φ, S, P, D0, hB, hm0, -⟩ := h
    exact ⟨Φ, S, P, D0, hB, hm0⟩
  a s h hc := by
    rw [removeAllDup_eqG] at hc ⊢
    obtain ⟨Φ, S, P, D0, hB, hm0, hocc⟩ := h
    have DO := removeAllDup_spec D0 hB hm0
    have hc' : s.removeAllDuplicatedBinaryClausesG.inconsistent = false := by simpa using hc
    have hk := DO.key hc'; simp only [FKey, Prod.mk.injEq] at hk
    exact ⟨Φ, S, P, DO.di hc', DO.bin hc', by rw [hk.2.2.2.2.1]; exact hm0, by rw [hk.2.2.2.1]; exact hocc⟩


/-! ### `weaken_clauses` and `eliminate_variable` -/

/-- The state flushed by `weaken_clauses`. -/
def weakenPreG (s : Solver) (lit : Lit) : Solver :=
  let s1 := weakenLoop lit true (s.watchesOf lit) 0 s
  let s2 := s1.modifyWatches lit (fun _ => WVec.empty)
  let optimize := s2.options.incremental == 0
  let negWatches := s2.watchesOf (NOT lit)
  let s3 := weakenLoop (NOT lit) (!optimize) negWatches 0 s2
  let s4 := if optimize && negWatches.size != 0 then s3.weakenUnit (NOT lit) else s3
  s4.modifyWatches (NOT lit) (fun _ => WVec.empty)

/-- The state flushed by `weaken_clauses` is the push-free part with the pushes. -/
theorem weakenPre_eq (s : Solver) (L : Lit) :
    weakenPreG s L = setE (s.weakenPF L) ⟨s.extend.toList ++ s.weakenPushes L⟩ := by
  conv => lhs; rw [← setE_self s]
  unfold weakenPreG weakenPF weakenPushes
  dsimp only
  have hw : ∀ l, (setE s s.extend).watchesOf l = s.watchesOf l := fun _ => rfl
  rw [hw, weakenLoop_push L _ _ 0 s rfl, modifyWatches_setE]
  generalize hs2 : (weakenLoop L false (s.watchesOf L) 0 s).modifyWatches L (fun _ => WVec.empty) = s2
  have hk : EBKey s2 = EBKey s := by
    rw [← hs2]; show EBKey (weakenLoop L false (s.watchesOf L) 0 s) = _; exact weakLoop_key _ _ _ 0 s rfl
  have ho : s2.options = s.options := congrArg (·.1) hk
  have hw2 : ∀ (E : Array Extension) l, (setE s2 E).watchesOf l = s2.watchesOf l := fun _ _ => rfl
  have ho2 : ∀ (E : Array Extension), (setE s2 E).options = s2.options := fun _ => rfl
  rw [hw2, ho2, ho]
  cases hopt : (s.options.incremental == 0)
  · simp only [Bool.not_false, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]
    rw [weakenLoop_push (NOT L) _ _ 0 s2 rfl, modifyWatches_setE]
    congr 1; apply Array.ext'; simp
  · simp only [Bool.not_true, Bool.true_and, Bool.false_eq_true, ite_false]
    rw [weakenLoop_false_setE (NOT L) _ _ 0 s2 rfl]
    split
    · rw [show (setE (weakenLoop (NOT L) false (s2.watchesOf (NOT L)) 0 s2) _).weakenUnit (NOT L) =
          setE (weakenLoop (NOT L) false (s2.watchesOf (NOT L)) 0 s2) _ from pushW_setE _ _ _,
        modifyWatches_setE]
      have hx : (weakenLoop (NOT L) false (s2.watchesOf (NOT L)) 0 s2).exportLiteral (NOT L) = s2.exportLiteral (NOT L) := by
        have := weakLoop_key (NOT L) (s2.watchesOf (NOT L)) _ 0 s2 rfl
        unfold exportLiteral; rw [show (weakenLoop (NOT L) false (s2.watchesOf (NOT L)) 0 s2).exportMap = s2.exportMap from
          congrArg (·.2.1) this]
      rw [hx]
      congr 1; apply Array.ext'; simp
    · rw [modifyWatches_setE]
      congr 1; apply Array.ext'; simp

/-- The states of `weaken_clauses`: dense and connected, with a valid pivot. -/
def WW (s : Solver) (lit : Lit) : Prop :=
  ∃ (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat), DI Φ S P true s ∧ s.ValidLit lit

/-- The states of `eliminate_variable`. -/
def VE (s : Solver) (idx : UInt32) : Prop :=
  ∃ (Φ : (Nat → Bool) → Prop), DI Φ (fun _ => True) s.propagate true s ∧ (∀ j, s.marks.get! j = 0) ∧
    s.options.eliminateocclim < 2 ^ 31 ∧ idx.toNat < s.vars.toNat ∧ actF s.flags idx.toNat = true

/-- After connecting the resolvents of the pivot. -/
theorem ev_mid {Φ : (Nat → Bool) → Prop} {s : Solver} (D : DI Φ (fun _ => True) s.propagate true s)
    (h0 : ∀ j, s.marks.get! j = 0) (hocc : s.options.eliminateocclim < 2 ^ 31)
    {idx : UInt32} (hidx : idx.toNat < s.vars.toNat) (hact : actF s.flags idx.toNat = true)
    {L : Lit} {res : Array Lit} {t : Solver}
    (hg : (s.setVarFlag idx VarFlags.eliminate false).generateResolventsG idx = (some (L, res), t))
    (hc : (t.connectResolvents res).inconsistent = false) :
    DI Φ (fun _ => True) (t.connectResolvents res).propagate true (t.connectResolvents res) ∧
      (t.connectResolvents res).ValidLit L := by
  have hv30 : s.vars.toNat < 2 ^ 30 := D.shd.inv.ws.varsBound
  have hx31 : idx.toNat < 2 ^ 31 := by omega
  have hun := D.unassigned_of_active hidx hact
  generalize hs1 : s.setVarFlag idx VarFlags.eliminate false = s1 at hg
  have e1 : s1 = { s with flags := s.flags.set! idx.toNat (s.flags.get! idx.toNat &&& ~~~VarFlags.eliminate) } := by
    rw [← hs1]; rfl
  have D1 : DI Φ (fun _ => True) s1.propagate true s1 := by rw [← hs1]; exact D.clearEliminate idx
  have hact1 : actF s1.flags idx.toNat = true := by
    rw [e1]
    show actF (s.flags.set! idx.toNat (s.flags.get! idx.toNat &&& ~~~VarFlags.eliminate)) idx.toNat = true
    rw [actF_set_and _ _ _ (by decide)]; exact hact
  have GR := generateResolvents_spec D1 (by rw [e1]; exact hidx) (by rw [e1]; exact hun) (by rw [e1]; exact h0)
    (by rw [e1]; exact hocc) hact1
  rw [hg] at GR
  have hv1 : s1.vars = s.vars := by rw [e1]
  obtain ⟨hc2, hL, -, -, Rs, hRL, hRV, -⟩ := GR.ok L res rfl
  have D2 : DI Φ (fun _ => True) t.propagate true t := by
    have h := GR.di hc2; rw [← h.pconn rfl]; exact h
  have hIL : IDX L = idx := by
    rcases hL with rfl | rfl
    · exact IDX_LIT' idx hx31
    · rw [IDX_NOT]; exact IDX_LIT' idx hx31
  obtain ⟨-, CR2⟩ := connectResolvents_spec (S := fun _ => True) hRL hRV D2
  obtain ⟨D3, hX, -⟩ := CR2 hc
  refine ⟨by rw [← D3.pconn rfl]; exact D3, ?_⟩
  unfold ValidLit; rw [hX.vars]; show (IDX L).toNat < (some (L, res), t).2.vars.toNat
  rw [GR.vars, hv1, hIL]; exact hidx

theorem varHooks : VarHooks KD WW VE where
  dense := denseHooks
  flush s lit h := by
    show KAt KD (weakenPreG s lit)
    obtain ⟨Φ, S, P, D, hv⟩ := h
    rw [weakenPre_eq]
    obtain ⟨DW, -⟩ := weakenPF_spec D hv
    exact ⟨Φ, _, P, true, (s.weakenPF lit).extend, DW⟩
  gen s idx h := by
    obtain ⟨Φ, D, h0, hocc, hidx, hact⟩ := h
    have hun := D.unassigned_of_active hidx hact
    exact grCert_of (D.clearEliminate idx) hidx hun h0 hocc
  weak s idx lit res t h hgc hg hc := by
    obtain ⟨Φ, D, h0, hocc, hidx, hact⟩ := h
    have hc' : (t.connectResolvents res).inconsistent = false := by simpa using hc
    rw [generateResolvents_eqG] at hg
    obtain ⟨D3, hv⟩ := ev_mid D h0 hocc hidx hact hg hc'
    exact ⟨Φ, _, _, D3, hv⟩

/-! ### The elimination loop -/

/-- The states of the elimination loop. -/
def LE (t : Solver) : Prop :=
  ∃ (Φ : (Nat → Bool) → Prop) (S0 s0 : Solver), s0.options.eliminateocclim < 2 ^ 31 ∧
    s0.options.subsumeocclim < MAX_SIZE_T ∧ ELInv Φ S0 s0 t ∧ (t.inconsistent = false → t.propagate = t.trailL.length)

theorem le_v {s : Solver} {idx : UInt32} (h : LE s) (hi : ¬ s.inconsistent = true)
    (hce : s.canEliminateVariable idx = true) : VE s idx := by
  obtain ⟨Φ, S0, s0, hocc, -, EL, -⟩ := h
  have hc : s.inconsistent = false := by simpa using hi
  have D2 := EL.di hc
  have hact := canEliminate_act hce
  exact ⟨Φ, D2, EL.clean hc, by rw [EL.opts hc]; exact hocc, D2.shd.act.core.bound _ hact, hact⟩

/-- The invariant after a consistent `eliminate_variable` of the loop. -/
theorem le_elim {s : Solver} {idx : UInt32} (h : LE s) (hi : ¬ s.inconsistent = true)
    (hce : s.canEliminateVariable idx = true) (hi2 : ¬ (s.eliminateVariableG idx).2.inconsistent = true) :
    ∃ (Φ : (Nat → Bool) → Prop) (S0 s0 : Solver), s0.options.eliminateocclim < 2 ^ 31 ∧
      s0.options.subsumeocclim < MAX_SIZE_T ∧ ELInv Φ S0 s0 (s.eliminateVariableG idx).2 ∧
      DI Φ (fun _ => True) (s.eliminateVariableG idx).2.propagate true (s.eliminateVariableG idx).2 := by
  obtain ⟨Φ, S0, s0, hocc, hsub, h2, -⟩ := h
  have hc : s.inconsistent = false := by simpa using hi
  have D2 := h2.di hc
  have hact := canEliminate_act hce
  have hidx : idx.toNat < s.vars.toNat := D2.shd.act.core.bound _ hact
  have E := eliminateVariable_spec (S0 := S0) D2 (h2.cov hc) (h2.clean hc)
    (by rw [h2.opts hc]; exact hocc) hidx hact
  have hc2 : (s.eliminateVariableG idx).2.inconsistent = false := by simpa using hi2
  refine ⟨Φ, S0, s0, hocc, hsub, ⟨E.unsat, E.di, E.cov, E.clean, fun e => (E.vars e).trans (h2.vars hc),
    fun e => (E.opts e).trans (h2.opts hc), fun e o => E.oor e (h2.oor hc o)⟩, E.di hc2⟩

theorem loopHooks : LoopHooks KD WW VE LE where
  var := varHooks
  sched s hp h := by
    obtain ⟨Φ, S0, s0, hocc, hsub, EL, hpr⟩ := h
    exact ⟨Φ, S0, s0, hocc, hsub, EL.schedule hp, hpr⟩
  v s idx h hi hce := le_v h hi hce
  flush s idx h hi hce hi2 := by
    rw [eliminateVariable_eqG] at hi2 ⊢
    obtain ⟨Φ, S0, s0, -, -, -, D⟩ := le_elim h hi hce hi2
    exact kd_of D
  next s idx h hi hce hi2 := by
    rw [flush_eqG]
    rw [eliminateVariable_eqG] at hi2 ⊢
    obtain ⟨Φ, S0, s0, hocc, hsub, I2, D⟩ := le_elim h hi hce hi2
    have hc2 : (s.eliminateVariableG idx).2.inconsistent = false := by simpa using hi2
    refine ⟨Φ, S0, s0, hocc, hsub, I2.flush hc2, fun e => ?_⟩
    obtain ⟨FL, -⟩ := flushUnits_spec D
    exact (FL e).2.1
  dec s idx h hi hce hi2 := by
    rw [flush_eqG]
    rw [eliminateVariable_eqG] at hi2 ⊢
    obtain ⟨Φ2, S2, s2, -, -, -, D2⟩ := le_elim h hi hce hi2
    obtain ⟨Φ, S0, s0, hocc, -, EL, hpr⟩ := h
    have hc : s.inconsistent = false := Bool.eq_false_iff.mpr hi
    have D := EL.di hc
    have hact := canEliminate_act hce
    exact elim_dec D (hpr hc) (EL.clean hc) (by rw [EL.opts hc]; exact hocc) (D.shd.act.core.bound _ hact) hact D2


/-! ### The rounds -/

/-- The states between the rounds of `eliminate_variables`. -/
def RE (t : Solver) : Prop :=
  ∃ (Φ : (Nat → Bool) → Prop) (S0 s0 : Solver), s0.options.eliminateocclim < 2 ^ 31 ∧
    s0.options.subsumeocclim < MAX_SIZE_T ∧ t.inconsistent = false ∧ RInv Φ S0 s0 t

/-- The start of the elimination loop of a round. -/
theorem el_start {s : Solver} (h : RE s) (forward : Bool) {c : Bool} {s1 : Solver}
    (hpre : rndPre forward s = .inr (c, s1)) : LE s1.scheduleVariables := by
  obtain ⟨Φ, S0, s0, hocc, hsub, hc, hI⟩ := h
  have DS := (hI.di hc).recov (S' := OCov S0 s) ⟨bv s, hI.cov hc, TRel.refl _⟩
  have RP := rndPre_spec DS (hI.bin hc) (hI.clean hc) (by rw [hI.opts hc]; exact hsub) (hI.prop hc) forward
  rw [hpre] at RP
  obtain ⟨D1, k1, hp1⟩ := RP
  obtain ⟨ko1, km1, kr1, kv1⟩ := fkey_parts k1
  obtain ⟨hp, hS⟩ := scheduleVariables_sched s1
  have D2 := D1.schedule hp
  rw [← hS] at D2
  generalize hs2 : s1.scheduleVariables = s2 at D2 hS ⊢
  have e2 : s2.options = s1.options ∧ s2.marks = s1.marks ∧ s2.outOfResources = s1.outOfResources ∧
      s2.vars = s1.vars ∧ s2.propagate = s1.propagate := by rw [hS]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨o2, m2, r2, v2, p2⟩ := e2
  rw [← p2] at D2
  have EL : ELInv Φ S0 s2 s2 := ⟨fun e => by rw [D2.incons] at e; simp at e,
    fun _ => D2.recov (S' := fun _ => True) (CovP.of trivial),
    fun _ => ocov_out D2.cov (fun e => by rw [r2, kr1] at e; exact e),
    fun _ => by rw [m2, km1]; exact hI.clean hc, fun _ => rfl, fun _ => rfl, fun _ h => h⟩
  have hps2 : s2.propagate = s2.trailL.length := by rw [p2, hp1, hS]; rfl
  exact ⟨Φ, S0, s2, by rw [o2, ko1, hI.opts hc]; exact hocc, by rw [o2, ko1, hI.opts hc]; exact hsub, EL,
    fun _ => hps2⟩

theorem re_afw {s : Solver} (h : RE s) : AFw s := by
  obtain ⟨Φ, S0, s0, -, hsub, hc, hI⟩ := h
  exact ⟨Φ, _, _, hI.di hc, hI.bin hc, hI.clean hc, by rw [hI.opts hc]; exact hsub⟩

theorem rnd_fwd {s : Solver} (h : RE s) (hi : ¬ s.forwardSubsumeDuringEliminationG.2.inconsistent = true) :
    KAt KD { s.forwardSubsumeDuringEliminationG.2.flushLargeConnected.connectIrredundantLargeClauses with
      propagate := s.propagate } := by
  obtain ⟨Φ, S0, s0, -, hsub, hc, hI⟩ := h
  have FW := forwardSubsume_spec (hI.di hc) (hI.bin hc) (hI.clean hc) (by rw [hI.opts hc]; exact hsub)
  have hc' : s.forwardSubsumeDuringEliminationG.2.inconsistent = false := by simpa using hi
  generalize s.forwardSubsumeDuringEliminationG.2 = s1 at FW hc' ⊢
  have D1 := FW.di hc'
  obtain ⟨D2, -, -⟩ := D1.flushLarge
  have he : [] ++ (s1.flushLargeConnected.arena.clauseRefsFrom 0).toList = s1.flushLargeConnected.refsL := by
    rw [Arena.clauseRefsFrom_eq0 D2.lay]; simp; rfl
  obtain ⟨D3, hC3, -, -, -⟩ := connectIrrLoop_spec s1.flushLargeConnected.lastIrredundant _ [] _ he D2 rfl
    (fun r hr => by simp at hr)
  exact kd_of (D3.rewind hC3)

theorem roundHooks : RoundHooks KD CF LC AFw DF AFw WW VE LE RE where
  fsde := fsdeHooks
  loop := loopHooks
  f s h := re_afw h
  fflush s h := by
    intro t hi
    have et : t = s.forwardSubsumeDuringEliminationG.2 := by
      show (s.forwardSubsumeDuringElimination fsdeHooks _).2 = _; rw [fsde_eqG]
    rw [et] at hi ⊢
    exact rnd_fwd h hi
  fstart s h hi := by
    intro t u hu
    have et : t = s.forwardSubsumeDuringEliminationG.2 := by
      show (s.forwardSubsumeDuringElimination fsdeHooks _).2 = _; rw [fsde_eqG]
    have eu : u = ({ s.forwardSubsumeDuringEliminationG.2.flushLargeConnected.connectIrredundantLargeClauses with
        propagate := s.propagate } : Solver).flushUnitsWhileConnectedG := by
      show Solver.flushUnitsWhileConnected _ _ _ = _
      rw [flush_eqG]; rw [et]
    rw [eu] at hu ⊢
    rw [fsde_eqG] at hi
    apply el_start h true (c := s.forwardSubsumeDuringEliminationG.1)
    unfold rndPre
    generalize s.forwardSubsumeDuringEliminationG = q at hi hu ⊢
    obtain ⟨c, t'⟩ := q
    simp only [ite_true] at hi hu ⊢
    rw [ite_eq_right hi, ite_eq_right hu]
  nstart s h := el_start h false rfl
  next limit c0 t h := by
    intro u hu
    have eu : u = (elimLoopG limit c0 0 t).2.2 := by
      show (elimLoop loopHooks limit c0 0 t h).2.2 = _; rw [elimLoop_eqG]
    rw [eu] at hu ⊢
    obtain ⟨Φ, S0, s0, hocc, hsub, EL, hpr⟩ := h
    have EL2 := elimLoop_spec hocc limit c0 0 t EL
    have EP := elimLoop_prop hocc limit c0 0 t EL hpr
    generalize (elimLoopG limit c0 0 t).2.2 = w at EL2 EP hu ⊢
    cases hcw : w.inconsistent
    · obtain ⟨RI, hd⟩ := rnd_after EL2 hcw rfl rfl id (EP hcw)
      simp only [hcw, Bool.not_false, ite_true] at hu ⊢
      exact ⟨Φ, S0, s0, hocc, hsub, hd, RI⟩
    · simp only [hcw, Bool.not_true, Bool.false_eq_true, ite_false] at hu
      exact absurd trivial hu

/-! ### `kissat_eliminate` -/

/-- The states of `kissat_eliminate`: the search invariant, consistent and propagated at the root. -/
def PE (s : Solver) : Prop :=
  ∃ (Φ : (Nat → Bool) → Prop), SearchInv Φ s ∧ s.inconsistent = false ∧ s.propagate = s.trailL.length ∧
    (s.level = 0 → s.asg.unflushed = 0)

/-- The start of the dense part of `eliminate`. -/
theorem elimDense_start {Φ : (Nat → Bool) → Prop} {E : Solver} (hS : SearchInv Φ E) (hl : E.level = 0)
    (hp : E.propagate = E.trailL.length) (hu : E.asg.unflushed = 0) (hc : E.inconsistent = false) :
    RE { E.flushLargeWatches with watching := false } := by
  obtain ⟨D0, -, -⟩ := di_entry hS hl hp hu hc hS.x
  obtain ⟨F0, -⟩ := flushLargeWatches_spec hS.inv hS.marks
  have hB := flushLargeWatches_allBin hS
  have ht := trail_empty_root hS.inv hu hl
  have hO : OptsOK E := hS.imp.2.2.2.2
  generalize hd : ({ E.flushLargeWatches with watching := false } : Solver) = d at D0
  have hdE : d = { E with
      watches := E.flushLargeWatches.watches, flags := E.flushLargeWatches.flags,
      stats := E.flushLargeWatches.stats, watching := false } := by
    rw [← hd]; conv => lhs; rw [F0]
  have hdc : d.inconsistent = false := by rw [hdE]; exact hc
  have hdp : d.propagate = 0 := by
    rw [hdE]; show E.propagate = 0; rw [hp, ht]; rfl
  have hdtr : d.trailL = E.trailL := by rw [hdE]; rfl
  have hdB : AllBinW d := by
    rw [← hd]; intro l w hw; exact hB l w hw
  have hRI : RInv Φ E d d := by
    refine ⟨fun e => by rw [hdc] at e; simp at e, fun _ => ?_, fun _ => hdB, fun _ _ => D0.cov.covRel,
      fun _ j => ?_, fun _ => rfl, fun _ => rfl, fun _ e => e, fun _ => by rw [hdp, hdtr, ht]; rfl⟩
    · rw [hdp]; exact D0.recov (CovP.of trivial)
    · rw [hdE]; exact hS.marks.1 j
  have hocc : d.options.eliminateocclim < 2 ^ 31 := by rw [hdE]; exact hO.eliminateocclim
  have hsub : d.options.subsumeocclim < MAX_SIZE_T := by rw [hdE]; exact hO.subsumeocclim
  exact ⟨Φ, E, d, hocc, hsub, hdc, hRI⟩

theorem elimBpre (s : Solver) (h : PE s) : BpftPre s := by
  obtain ⟨Φ, hS, -⟩ := h
  exact bpftPre_of hS

theorem elimCore_preG (s : Solver) (h : PE s) (hn : ¬ s.backtrackPropagateAndFlushTrailG.notPorted = true) :
    RE { s.backtrackPropagateAndFlushTrailG.initMapAndKitten.flushLargeWatches with watching := false } := by
  obtain ⟨Φ, hT1, hc1, hp1, hu1⟩ := h
  obtain ⟨-, b2⟩ := bpft_spec hT1 hp1
  have bu := bpft_unflushed s hu1
  have bc := bpft_consistent hT1 hc1
  generalize s.backtrackPropagateAndFlushTrailG = b at b2 bu bc hn ⊢
  rcases b2 with h | ⟨bS, -, bp, bl⟩
  · exact absurd h hn
  rcases bu with h | bu
  · exact absurd h hn
  have hbc : b.inconsistent = false := by
    rcases bc with h | h
    · exact absurd h hn
    · exact h
  have hk : ∀ x : Solver, (x = b ∨ ∃ k, x = { b with kitten := k }) → x.level = b.level ∧ x.propagate = b.propagate ∧
      x.trailL = b.trailL ∧ x.asg = b.asg ∧ x.inconsistent = b.inconsistent := by
    rintro x (rfl | ⟨k, rfl⟩) <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := hk b.initMapAndKitten (by
    unfold initMapAndKitten; split
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩)
  exact elimDense_start (searchInv_initMapAndKitten bS) (k1.trans bl) (by rw [k2, k3]; exact bp)
    (by rw [k4]; exact bu bl) (k5.trans hbc)

/-- The certificate of resuming sparse mode after the elimination rounds. -/
theorem resumeElimPre_of_RE {t : Solver} (hd : RE t) : ResumeElimPre t.eliminateVariablesG := by
  obtain ⟨Φ, S0, s0, hocc, hsub, hdc, hRI⟩ := hd
  have R := eliminateVariables_spec hocc hsub t hdc hRI
  generalize t.eliminateVariablesG = u at R
  intro htc
  have D := R.di htc
  have hB := R.bin htc
  have hv : u.vars.toNat < 2 ^ 30 := D.shd.inv.ws.varsBound
  unfold resumeElimState
  rw [flushLargeConnected_allBin u hB hv]
  obtain ⟨hS, -⟩ := resume_inv D (R.prop htc) hB (R.clean htc) (resume_rk D hB)
  exact propPre_of_sinv hS.inv hS.invS

theorem elimHooks : ElimHooks KD CF LC AFw DF AFw WW VE LE RE PE PE where
  round := roundHooks
  bpre := elimBpre
  core s h hn := by
    rw [backtrackPropagateAndFlushTrail_eqG] at hn ⊢
    exact elimCore_preG s h hn
  resume s h hn := by
    rw [eliminateVariables_eqG]
    simp only [backtrackPropagateAndFlushTrail_eqG]
    exact resumeElimPre_of_RE (elimCore_preG s h (by rwa [backtrackPropagateAndFlushTrail_eqG] at hn))
  elim s h := by
    obtain ⟨Φ, hS, hc, hp, hu0⟩ := h
    have hS1 : SFr (INC! s eliminations) s := by sf_rfl
    refine ⟨Φ, hS1.searchInv hS, by rw [Flg.inconsistent hS1.flg]; exact hc, ?_, ?_⟩
    · rw [hS1.same.propagate, hp]; simp [trailL]
    · rw [hS1.same.level, hS1.same.asg]; exact hu0

/-- `kissat_eliminate` meets its specification for every certificate. -/
theorem eliminate_okH (Φ : (Nat → Bool) → Prop) (s : Solver) (h : PE s) :
    ProbeAt Φ s (s.eliminate elimHooks h) := by
  rw [eliminate_eqG]; exact eliminate_ok Φ s

end Solver
end LeanKissat
