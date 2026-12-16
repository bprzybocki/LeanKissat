import LeanKissat.Proofs.FastelAttempt

/-!
# The loops of fast elimination

The invariant `FH` at the heads of the rounds and of the candidate loop is kept by the gathering of
the candidates (`gatherCandidates_spec`) and by an attempt to eliminate a variable followed by the
flush of the units (`tryToFastEliminate_spec`, `flush_FA`), unless the state is refuted. It gives
the erased certificates of the loops (`fastelHooks`) and, at the end, a refuted state or a search
state with fewer models (`fastelIf_res`).
-/

namespace LeanKissat
namespace Solver

section Loop
variable {Φ : (Nat → Bool) → Prop}

theorem FA.clearEliminate {E t : Solver} {T0 : List Lit} (h : FA Φ E T0 t) (p : UInt32) :
    FA Φ E T0 (t.setVarFlag p VarFlags.eliminate false) := by
  have e : fv (t.setVarFlag p VarFlags.eliminate false) = (fv t).setVarFlag p VarFlags.eliminate false :=
    fv_setVarFlag t p _ false (by decide)
  let S' : Solver → Prop := fun v => t.outOfResources = false → CovRel E v
  have D1 : DI Φ S' t.propagate true (fv t) := h.di.recov (CovP.of h.cov)
  have D2 := D1.clearEliminate p
  rw [← e] at D2
  refine ⟨D2.recov (CovP.of trivial), fun ho => ?_, h.marks, h.prop, h.trail, h.ns⟩
  obtain ⟨w, hw, h1⟩ := D2.cov
  exact (hw ho).trans h1.covRel

theorem FA.kat {E t : Solver} {T0 : List Lit} (h : FA Φ E T0 t) : KAt FKD t := ⟨KV, denseHooks_KV, kd_of h.di⟩

theorem FH.out {E s : Solver} (h : FH Φ E s) : FeOut Φ E s :=
  ⟨h.di.level, fun hi => by rw [h.incons] at hi; exact absurd hi (by simp), fun _ => h⟩

/-! ### The candidate loop and the rounds -/

theorem fastelCandLoop_sem {E : Solver} (cands : Array FastelCandidate) (i eliminated : Nat) (s : Solver)
    (h : FLoopOK s) (hs : FH Φ E s) :
    FeOut Φ E (fastelCandLoop cands i eliminated s h).2.2 ∧
    ((fastelCandLoop cands i eliminated s h).1 = false → FH Φ E (fastelCandLoop cands i eliminated s h).2.2) := by
  rw [fastelCandLoop]
  by_cases hi : i < cands.size
  · rw [dite_eq_left hi]
    dsimp only
    by_cases c1 : (!s.isActive cands[i].pivot) = true
    · rw [ite_eq_left c1]; exact fastelCandLoop_sem cands (i + 1) eliminated s h hs
    rw [ite_eq_right c1]
    by_cases c2 : (s.varFlags cands[i].pivot &&& VarFlags.eliminate == 0) = true
    · rw [ite_eq_left c2]; exact fastelCandLoop_sem cands (i + 1) eliminated s h hs
    rw [ite_eq_right c2]
    by_cases c3 : s.terminationFlagged = true
    · rw [ite_eq_left c3]; exact ⟨hs.out, fun e => by cases e⟩
    rw [ite_eq_right c3]
    have T := tryToFastEliminate_spec hs cands[i].pivot
    by_cases c4 : (s.tryToFastEliminate cands[i].pivot).2.inconsistent = true
    · rw [dite_eq_left c4]
      obtain ⟨u1, u2⟩ := T.1 c4
      exact ⟨⟨u2, fun _ => u1, fun e => by rw [c4] at e; exact absurd e (by simp)⟩, fun e => by cases e⟩
    rw [dite_eq_right c4]
    have c4' : (s.tryToFastEliminate cands[i].pivot).2.inconsistent = false := by simpa using c4
    have hA := (T.2 c4').clearEliminate cands[i].pivot
    have hF : ∀ (hd : DenseHooks FKD) (hk : KAt FKD (s.fastelTried cands[i].pivot)),
        FeOut Φ E ((s.fastelTried cands[i].pivot).flushUnitsWhileConnected hd hk) := fun hd hk => by
      rw [flush_eqG]; exact flush_FA hA
    split
    · exact ⟨hF _ _, fun e => by cases e⟩
    · rename_i ht
      exact fastelCandLoop_sem cands (i + 1) _ _ _ ((hF _ _).inv (by simpa using ht))
  · rw [dite_eq_right hi]; exact ⟨hs.out, fun _ => hs⟩
termination_by cands.size - i

theorem fastelRounds_sem {E : Solver} (rounds round : Nat) (s : Solver) (h : FLoopOK s) (hs : FH Φ E s) :
    FeOut Φ E (fastelRounds rounds round s h) := by
  rw [fastelRounds]
  by_cases hr : round ≥ rounds
  · rw [ite_eq_left hr]; exact hs.out
  rw [ite_eq_right hr]
  dsimp only
  have hg := gatherCandidates_spec hs
  have C := fastelCandLoop_sem s.gatherCandidates.1 0 0 s.gatherCandidates.2 h.gather hg
  split
  · exact C.1
  · rename_i hd
    exact fastelRounds_sem rounds (round + 1) _ _
      (C.2 (by simp only [Bool.or_eq_true, not_or] at hd; exact bool_false_of_not hd.1))
termination_by rounds - round

/-! ### The end of fast elimination -/

/-- `a` is `b` with other flags and watch lists. -/
def FWOnly (a b : Solver) : Prop := ∃ (F : U32Vec) (W : Array WVec), a = { b with flags := F, watches := W }

theorem FWOnly.refl (s : Solver) : FWOnly s s := ⟨s.flags, s.watches, rfl⟩

theorem FWOnly.trans {a b c : Solver} (h1 : FWOnly a b) (h2 : FWOnly b c) : FWOnly a c := by
  obtain ⟨F, W, rfl⟩ := h1; obtain ⟨F', W', rfl⟩ := h2; exact ⟨F, W, rfl⟩

theorem foldl_fw {α : Type} (f : Solver → α → Solver) (hf : ∀ s x, FWOnly (f s x) s) :
    ∀ (L : List α) (s : Solver), FWOnly (L.foldl f s) s
  | [], s => FWOnly.refl s
  | x :: L, s => (foldl_fw f hf L (f s x)).trans (hf s x)

theorem fastelEnd_fw (t : Solver) : FWOnly t.fastelEnd t := by
  unfold fastelEnd flushEliminatedBinaryClauses
  dsimp only
  refine (foldl_fw _ (fun s i => ?_) _ _).trans (foldl_fw _ (fun s i => ⟨_, s.watches, rfl⟩) _ _)
  exact FWOnly.trans (⟨_, _, rfl⟩ : FWOnly ((s.flushEliminatedBinaryClausesOfLiteral (LIT (UInt32.ofNat i))).flushEliminatedBinaryClausesOfLiteral
    (NOT (LIT (UInt32.ofNat i)))) _) ⟨s.flags, _, rfl⟩

theorem fastelEnd_frame (t : Solver) : t.fastelEnd.inconsistent = t.inconsistent ∧ t.fastelEnd.level = t.level ∧
    t.fastelEnd.outOfResources = t.outOfResources ∧ t.fastelEnd.notPorted = t.notPorted := by
  obtain ⟨F, W, e⟩ := fastelEnd_fw t; rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- The invariant of the hooks of fast elimination. -/
def FL (s : Solver) : Prop := ∃ (Φ : (Nat → Bool) → Prop) (E : Solver), FH Φ E s

theorem fastelHooks : FastelHooks FL where
  dense := ⟨KV, denseHooks_KV⟩
  flush s p := by
    rintro ⟨Φ, E, hs⟩ hi
    exact (((tryToFastEliminate_spec hs p).2 hi).clearEliminate p).kat
  next s p hd hk := by
    rintro ⟨Φ, E, hs⟩ hi hi2
    refine ⟨Φ, E, ?_⟩
    rw [flush_eqG] at hi2 ⊢
    exact (flush_FA (((tryToFastEliminate_spec hs p).2 hi).clearEliminate p)).inv hi2
  gather s := by rintro ⟨Φ, E, hs⟩; exact ⟨Φ, E, gatherCandidates_spec hs⟩
  resume s := by
    rintro (⟨Φ, E, hs⟩ | hi)
    · exact (fastelEnd_spec hs).1
    · intro hc; rw [(fastelEnd_frame s).1, hi] at hc; exact absurd hc (by simp)

theorem fastelPre_of {t : Solver} (h : ∃ Φ s0, PRes Φ s0 t) (hn : t.notPorted = false) : FastelPre t := by
  intro hc _
  obtain ⟨Φ, s0, q⟩ := h
  rcases q with q | q
  · rw [hn] at q; exact absurd q (by decide)
  obtain ⟨hS, -, hl, hp, hu⟩ := q.2 hc
  exact ⟨FL, fastelHooks, Φ, t, fastelStart_spec hS hl hp hu hc⟩

theorem fastelIf_res {s0 t : Solver} (h : PRes Φ s0 t) (hc : t.notPorted = false → FastelPre t) :
    PRes Φ s0 (fastelIf t hc) := by
  unfold fastelIf
  split
  · split
    · exact h
    · rename_i hn
      have hn' : t.notPorted = false := by simpa using hn
      rcases h with q | q
      · rw [hn'] at q; exact absurd q (by decide)
      unfold fastVariableElimination
      split
      · exact Or.inr q
      split
      · exact Or.inr q
      rename_i hi hf
      have hc' : t.inconsistent = false := by simpa using hi
      obtain ⟨hS, hC, hl, hp, hu⟩ := q.2 hc'
      dsimp only
      rw [resumeSparseModeElim_eqG]
      have h0 : FLoopOK t.fastelStart := hc hn' hc' (by simpa using hf)
      have FO := fastelRounds_sem t.options.fastelrounds 0 t.fastelStart h0 (fastelStart_spec hS hl hp hu hc')
      generalize fastelRounds t.options.fastelrounds 0 t.fastelStart h0 = R at FO ⊢
      split
      · exact Or.inl rfl
      · rename_i ho
        have ho' : R.fastelEnd.resumeSparseModeElimG.outOfResources = false := by simpa using ho
        right
        obtain ⟨f1, f2, -, -⟩ := fastelEnd_frame R
        by_cases hRi : R.inconsistent = true
        · have e1 : R.fastelEnd.inconsistent = true := by rw [f1]; exact hRi
          have e2 : R.fastelEnd.resumeSparseModeElimG = R.fastelEnd := by
            unfold resumeSparseModeElimG; rw [ite_eq_left e1]
          rw [e2]
          exact ⟨fun _ => ⟨FO.unsat hRi, by rw [f2]; exact FO.level⟩,
            fun e => by rw [e1] at e; exact absurd e (by simp)⟩
        · have hRc : R.inconsistent = false := by simpa using hRi
          obtain ⟨-, r1, r2, r3, r4, -⟩ := fastelEnd_spec (FO.inv hRc)
          refine ⟨fun e => ⟨r1 e, r3⟩, fun e => ?_⟩
          obtain ⟨g1, g2, g3, g4⟩ := r2 e
          exact ⟨g1, hC.trans ⟨fun x => x, g4 (by rw [← r4]; exact ho')⟩, r3, g2, g3⟩
  · exact h

end Loop

end Solver
end LeanKissat
