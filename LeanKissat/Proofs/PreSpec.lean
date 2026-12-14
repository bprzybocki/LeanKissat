import LeanKissat.Proofs.ProbeHooksC
import LeanKissat.Proofs.SubstHooksC
import LeanKissat.Proofs.CompactReduce

/-!
# Initial preprocessing (`kissat_preprocess`)

The rounds of preprocessing run initial probing (`kissat_probe_initially`) on the invariant of the
search-time probing (`PRes`, `JI`), with binaries-first watch lists whenever the flag
`large_clauses_watched_after_binary_clauses` is set (`LcwOK`): the backbone computation reads the
flag, and initial probing runs it before substitution. The flag is unset when preprocessing
starts (`PreState`: only substitution sets it), substitution establishes it (`substituteG_lcw`),
and every other step keeps it (`PQ`).

`preHooksOf`: the erased hooks of preprocessing (`PreHooks`) for the state handed to
`kissat_preprocess` after `luckyearly` (`PreState`).
-/

namespace LeanKissat
namespace Solver

variable {Φ : (Nat → Bool) → Prop}

/-! ### The invariants -/

/-- The state handed to `kissat_preprocess` (after `luckyearly`): unless flagged, a consistent,
  propagated root state with the search invariant, no live redundant large clause, the flag
  `large_clauses_watched_after_binary_clauses` unset (no substitution ran yet) and options in their
  ranges. -/
def PreState (s : Solver) : Prop :=
  ¬ Flagged s → ∃ Φ, SearchInv Φ s ∧ s.inconsistent = false ∧ s.level = 0 ∧ s.propagate = s.trailL.length ∧
    s.firstReducible = INVALID_REF ∧ s.largeClausesWatchedAfterBinaryClauses = false ∧
    ∃ o : Options, s.options = o.clamp

/-- The invariant of the preprocessing rounds for the formula `Φ` from `s0`. -/
def PQ (Φ : (Nat → Bool) → Prop) (s0 t : Solver) : Prop :=
  PRes Φ s0 t ∧ (t.notPorted = false → t.inconsistent = false → LcwOK t)

/-- The erased invariant of the preprocessing rounds. -/
def PJC (t : Solver) : Prop := ∃ Φ s0, PQ Φ s0 t

/-- `PQ` with a formula that continues `Φ0` (factorization adds extension variables). -/
def PQX (Φ0 : (Nat → Bool) → Prop) (s0 t : Solver) : Prop :=
  PResX Φ0 s0 t ∧ (t.notPorted = false → t.inconsistent = false → LcwOK t)

theorem PQ.x {s0 t : Solver} (h : PQ Φ s0 t) : PQX Φ s0 t := ⟨h.1.x, h.2⟩

theorem PQX.bind {s0 t u : Solver} (h : PQX Φ s0 t) (hf : ∀ Φ' s, PQ Φ' s t → PQX Φ' s u) : PQX Φ s0 u := by
  rcases h.1 with hn | hg
  · exact hf Φ s0 ⟨Or.inl hn, h.2⟩
  · obtain ⟨Φ', s, hP, hc⟩ := hg.split
    have q := hf Φ' s ⟨Or.inr hP, h.2⟩
    exact ⟨q.1.trans hc, q.2⟩

theorem PQX.lift {s0 t u : Solver} (h : PQX Φ s0 t) (hf : ∀ Φ' s, PQ Φ' s t → PQ Φ' s u) : PQX Φ s0 u :=
  h.bind fun Φ' s q => (hf Φ' s q).x

theorem PQX.ex {s0 t : Solver} (h : PQX Φ s0 t) : ∃ Φ' s, PQ Φ' s t := by
  rcases h.1 with hn | hg
  · exact ⟨Φ, s0, Or.inl hn, h.2⟩
  · obtain ⟨Φ', s, hP, -⟩ := hg.split
    exact ⟨Φ', s, Or.inr hP, h.2⟩

theorem PJC.ji {t : Solver} (h : PJC t) : JI t := by
  obtain ⟨Φ, s0, h⟩ := h; exact ⟨Φ, s0, h.1⟩

theorem PJC.lcw {t : Solver} (h : PJC t) : t.notPorted = false → t.inconsistent = false → LcwOK t := by
  obtain ⟨_, _, h⟩ := h; exact h.2

theorem PJC.of {t u : Solver} (h : PJC t) (hf : ∀ Φ s0, PQ Φ s0 t → PQ Φ s0 u) : PJC u := by
  obtain ⟨Φ, s0, h⟩ := h; exact ⟨Φ, s0, hf Φ s0 h⟩

theorem LcwOK.congr {t u : Solver} (h : LcwOK t)
    (e1 : u.largeClausesWatchedAfterBinaryClauses = t.largeClausesWatchedAfterBinaryClauses)
    (e2 : u.watches = t.watches) (e3 : u.vars = t.vars) : LcwOK u := by
  intro e; rw [e2, e3]; exact h (e1 ▸ e)

theorem LcwOK.of_false {t : Solver} (h : t.largeClausesWatchedAfterBinaryClauses = false) : LcwOK t := by
  intro e; rw [h] at e; exact absurd e (by simp)

/-! ### The steps of initial probing -/

theorem PGood.withProbing {s0 t : Solver} (h : PGood Φ s0 t) (b : Bool) : PGood Φ s0 { t with probing := b } := by
  refine ⟨fun e => h.1 e, fun e => ?_⟩
  obtain ⟨a, c, l, p, u⟩ := h.2 e
  exact ⟨a.withProbing b, c.trans ((IMono.withProbing t b).cont (a.withProbing b).inv.core), l, p, u⟩

theorem PQ.withProbing {s0 t : Solver} (h : PQ Φ s0 t) (b : Bool) : PQ Φ s0 { t with probing := b } := by
  refine ⟨?_, fun hn hi => h.2 hn hi⟩
  rcases h.1 with hn | hg
  · exact Or.inl hn
  · exact Or.inr (hg.withProbing b)

theorem PQ.of_sfr {s0 t u : Solver} (h : PQ Φ s0 t) (hs : SFr u t) (hn : u.notPorted = t.notPorted)
    (hl : u.largeClausesWatchedAfterBinaryClauses = t.largeClausesWatchedAfterBinaryClauses) : PQ Φ s0 u := by
  refine ⟨?_, fun hn' hi' => ?_⟩
  · rcases h.1 with h1 | hg
    · exact Or.inl (by rw [hn]; exact h1)
    · exact Or.inr (hg.of_sfr hs)
  · exact (h.2 (by rw [← hn]; exact hn') (by rw [← Flg.inconsistent hs.flg]; exact hi')).congr hl
      hs.same.watches hs.same.vars

theorem PQ.probeStart {s0 t : Solver} (h : PQ Φ s0 t) : PQ Φ s0 t.probeStart :=
  (h.of_sfr (u := INC! t probings) (by sf_rfl) rfl rfl).withProbing true

theorem PQ.finish {s0 t : Solver} (h : PQ Φ s0 t) : PQ Φ s0 t.probeInitiallyFinish := h.withProbing false

/-- A step that keeps the state up to `SFr` or stops, and keeps binaries-first watch lists. -/
theorem PQ.unlessNP {f : Solver → Solver} (hc : ∀ t, SFr (f t) t ∨ (f t).notPorted = true)
    (hk : ∀ t, LcwOK t → LcwOK (f t)) {s0 t : Solver} (h : PQ Φ s0 t) : PQ Φ s0 (unlessNP f t) := by
  refine ⟨unlessNP_res (PStepOK.of_sfr hc) h.1, fun hn hi => ?_⟩
  cases hnt : t.notPorted
  · have e : Solver.unlessNP f t = f t := by simp [Solver.unlessNP, hnt]
    rw [e] at hn hi ⊢
    rcases hc t with hs | hn'
    · exact hk t (h.2 hnt (by rw [← Flg.inconsistent hs.flg]; exact hi))
    · rw [hn'] at hn; exact absurd hn (by simp)
  · have e : Solver.unlessNP f t = t := by simp [Solver.unlessNP, hnt]
    rw [e, hnt] at hn; exact absurd hn (by simp)

theorem unlessNPB_snd (f : Solver → Bool × Solver) (t : Solver) :
    (unlessNPB f t).2 = unlessNP (fun t => (f t).2) t := by
  unfold unlessNPB Solver.unlessNP; split <;> rfl

theorem congruenceEntry_lcwOK (t : Solver) (h : LcwOK t) : LcwOK t.congruenceEntry.2 := by
  unfold congruenceEntry
  dsimp only
  repeat' split
  all_goals exact h

theorem sweepEntry_lcwOK (t : Solver) (h : LcwOK t) : LcwOK t.sweepEntry.2 := by
  unfold sweepEntry
  dsimp only
  repeat' split
  all_goals exact h

theorem fastVariableElimination_cases (t : Solver) :
    SFr t.fastVariableElimination t ∨ t.fastVariableElimination.notPorted = true := by
  unfold fastVariableElimination
  repeat' split
  all_goals first | exact Or.inl (SFr.refl _) | exact Or.inr rfl

theorem fastVariableElimination_lcwOK (t : Solver) (h : LcwOK t) : LcwOK t.fastVariableElimination := by
  unfold fastVariableElimination
  repeat' split
  all_goals exact h

theorem PQ.congIf {s0 t : Solver} (h : PQ Φ s0 t) : PQ Φ s0 (congIf t).2 := by
  unfold Solver.congIf
  split
  · rw [unlessNPB_snd]; exact h.unlessNP congruenceEntry_cases congruenceEntry_lcwOK
  · exact h

theorem PQ.sweepIf {s0 t : Solver} (h : PQ Φ s0 t) : PQ Φ s0 (sweepIf t).2 := by
  unfold Solver.sweepIf
  split
  · rw [unlessNPB_snd]; exact h.unlessNP sweepEntry_cases sweepEntry_lcwOK
  · exact h

theorem PQ.facStep {s0 t : Solver} (h : PQ Φ s0 t) (hc : t.notPorted = false → FactorPre t) :
    PQX Φ s0 (facStep t hc) := by
  unfold Solver.facStep
  split
  · exact h.x
  · rename_i hn
    have hn' : t.notPorted = false := by simpa using hn
    rcases h.1 with q | q
    · rw [hn'] at q; exact absurd q (by decide)
    · exact ⟨factor_res q hn' _, fun _ hi => factor_lcw q hn' _ (h.2 hn') hi⟩

theorem PQ.factorIf {s0 t : Solver} (h : PQ Φ s0 t) (hc : t.notPorted = false → FactorPre t) :
    PQX Φ s0 (factorIf t hc) := by
  unfold Solver.factorIf
  split
  · exact h.facStep hc
  · exact h.x

theorem PQ.fastelIf {s0 t : Solver} (h : PQ Φ s0 t) : PQ Φ s0 (fastelIf t) := by
  unfold Solver.fastelIf
  split
  · exact h.unlessNP fastVariableElimination_cases fastVariableElimination_lcwOK
  · exact h

/-- Substitution (`complete` or not). -/
theorem PQ.substitute {s0 t : Solver} (complete : Bool) (h : PQ Φ s0 t) :
    PQ Φ s0 (Solver.unlessNP (substituteG complete) t) :=
  ⟨unlessNP_res (substitute_ok' Φ s0 complete) h.1, subst_lcw' complete t ⟨Φ, s0, h.1⟩⟩

/-! ### The backbone computation keeps binaries-first watch lists -/

theorem keep_lcw (s : Solver) (cands : Array Lit) :
    (s.keepBackboneCandidates cands).largeClausesWatchedAfterBinaryClauses =
      s.largeClausesWatchedAfterBinaryClauses := by
  unfold keepBackboneCandidates
  simp only [Id.run]
  refine id_bind_inv (Q := fun _ : Nat × Nat => True) (P := fun t : Solver =>
    t.largeClausesWatchedAfterBinaryClauses = s.largeClausesWatchedAfterBinaryClauses) trivial ?_
  intro a _
  split
  · rfl
  split
  · rfl
  refine id_bind_inv (Q := fun t : Solver =>
    t.largeClausesWatchedAfterBinaryClauses = s.largeClausesWatchedAfterBinaryClauses)
    (P := fun t : Solver => t.largeClausesWatchedAfterBinaryClauses = s.largeClausesWatchedAfterBinaryClauses)
    ?_ (fun a ha => ha)
  rw [← Array.forIn_toList]
  refine forIn_list_inv (fun t : Solver =>
    t.largeClausesWatchedAfterBinaryClauses = s.largeClausesWatchedAfterBinaryClauses) _ (fun a b hb => ?_) _ s rfl
  split
  · exact hb
  · exact hb

/-- The end of a backbone round keeps binaries-first watch lists. -/
theorem kbI_roundEnd_lcw {s : Solver} {c : Array Lit} {f : Nat} {u : Array Lit} (tl : UInt64)
    (hk : KbI s c f u) (hb : BinOK s) (ha : BBCandPre c s) :
    LcwOK (backboneRoundEndG f (backboneCandLoop c tl 0 #[] f u s hb ha)).1 := by
  obtain ⟨Φ, s0, hR, hC, hu, hf, hl⟩ := id hk
  have hS := hR.inv
  have hST := trail_nil_of_unflushed hS.inv hR.level hR.unfl
  have hSp : s.propagate = 0 := by rw [hR.prop, hST]; rfl
  have hL := bbCandLoop_spec ⟨hS, hR.level, hST, hSp, hl⟩ c hC tl f (c.size + 1) 0 #[] f u s hb ha
    (by omega) (BBH.init hST hSp hS.clean hS.anaEmpty) (fun _ h => by simp at h)
    ⟨hu, hf, by omega, fun k hk hk0 => by omega, fun j k hj hk hj0 _ _ => by omega⟩ (fun _ => hR.level)
  exact roundEndG_lcw f _ (hL.1.lcwOK hl)

theorem backboneRounds_lcw (tl : UInt64) (rl : Nat) (round : Nat) (cands : Array Lit) (failed : Nat)
    (units : Array Lit) (s : Solver) (h : KbI s cands failed units) :
    LcwOK (backboneRoundsG bbHooks tl rl round cands failed units s h).1 := by
  rw [backboneRoundsG]
  by_cases c1 : round ≥ rl
  · rw [ite_eq_left c1]; exact kbI_lcw h
  rw [ite_eq_right c1]
  by_cases c2 : s.stats.backbone_ticks > tl
  · rw [ite_eq_left c2]; exact kbI_lcw h
  rw [ite_eq_right c2]
  by_cases c3 : s.terminationFlagged = true
  · rw [ite_eq_left c3]; exact kbI_lcw h
  rw [ite_eq_right c3]
  dsimp only
  have hE := kbI_roundEnd_lcw tl h (bbHooks.bin h) (bbHooks.ana h)
  by_cases hs : (backboneRoundEndG failed (backboneCandLoop cands tl 0 #[] failed units s (bbHooks.bin h)
      (bbHooks.ana h))).2.2 = true
  · rw [dite_eq_left hs]; exact hE
  rw [dite_eq_right hs]
  by_cases hi : ((backboneCandLoop cands tl 0 #[] failed units s (bbHooks.bin h) (bbHooks.ana h)).inconsistent
      != INVALID_LIT) = true
  · rw [dite_eq_left hi]; exact hE
  rw [dite_eq_right hi]
  by_cases he : (backboneRoundEndG failed (backboneCandLoop cands tl 0 #[] failed units s (bbHooks.bin h)
      (bbHooks.ana h))).2.1.isEmpty = true
  · rw [ite_eq_left he]; exact hE
  rw [ite_eq_right he]
  exact backboneRounds_lcw tl rl _ _ _ _ _ _
termination_by rl - round

theorem computeBackbone_lcw (s : Solver) (h : BBStart KbI s) : LcwOK (computeBackboneG bbHooks s h) := by
  unfold computeBackboneG
  dsimp only
  have h1 := backboneRounds_lcw (s.effortLimit s.stats.backbone_ticks s.options.backboneeffort)
    (min (UInt64.ofNat s.options.backbonerounds * s.stats.backbone_computations).toNat s.options.backbonemaxrounds) 0
    s.scheduleBackboneCandidates 0 #[] s h
  generalize backboneRoundsG _ _ _ _ _ _ _ _ _ = R at h1 ⊢
  obtain ⟨u, cs, inc⟩ := R
  dsimp only at h1 ⊢
  have h2 : LcwOK (if inc != INVALID_LIT && !u.inconsistent then
      ((u.learnedUnit inc).probingPropagateG none true).1 else u) := by
    split
    · apply probingPropagateG_lcwOK
      obtain ⟨w, f⟩ := learnedUnit_lcw u inc
      obtain ⟨-, v, -, -⟩ := learnedUnit_frame (s := u) inc
      exact h1.congr f w v
    · exact h1
  generalize (if inc != INVALID_LIT && !u.inconsistent then
      ((u.learnedUnit inc).probingPropagateG none true).1 else u) = v at h2 ⊢
  split
  · exact h2
  · exact h2.congr (keep_lcw v cs) (keep_sfr v cs).same.watches (keep_sfr v cs).same.vars

theorem bbStepG_lcwOK (t : Solver) (hb : BBPre KbI t)
    (h : t.notPorted = false → t.inconsistent = false → LcwOK t) :
    (bbStepG bbHooks t hb).notPorted = false → (bbStepG bbHooks t hb).inconsistent = false →
      LcwOK (bbStepG bbHooks t hb) := by
  unfold bbStepG
  by_cases hn : t.notPorted = true
  · rw [dite_eq_left hn]; exact h
  rw [dite_eq_right hn]
  have hn' : t.notPorted = false := by simpa using hn
  unfold binaryClausesBackboneG
  by_cases hi : t.inconsistent = true
  · rw [dite_eq_left hi]; exact h
  rw [dite_eq_right hi]
  have hi' : t.inconsistent = false := by simpa using hi
  intro _ _
  split
  · exact h hn' hi'
  split
  · exact h hn' hi'
  · exact computeBackbone_lcw _ _

theorem PQ.backbone {s0 t : Solver} (hb : BBPre KbI t) (h : PQ Φ s0 t) : PQ Φ s0 (bbStepG bbHooks t hb) :=
  ⟨bbStep_res bbHooks kbI_lcw hb h.1, bbStepG_lcwOK t hb h.2⟩

/-! ### The rounds -/

variable {J0 J : Solver → Prop} {Kb : Solver → Array Lit → Nat → Array Lit → Prop} {Ks Kr Ke : Solver → Prop}

/-- A property kept by every step of initial probing. -/
theorem probeInitially_inv (H : PreHooks J0 J Kb Ks Kr Ke) (P : Solver → Prop)
    (h1 : ∀ t, P t → P t.probeStart) (h2 : ∀ t, P t → P (congIf t).2)
    (h3 : ∀ b c t ht, P t → P (substIf H b c t ht)) (h4 : ∀ t ht, P t → P (bbIf H t ht))
    (h5 : ∀ t, P t → P (sweepIf t).2) (h6 : ∀ t hc, P t → P (factorIf t hc))
    (h7 : ∀ t, P t → P t.probeInitiallyFinish) (t : Solver) (ht : J t) (h : P t) :
    P (probeInitially H t ht) := by
  unfold probeInitially
  dsimp only
  exact h7 _ (h6 _ _ (h3 _ _ _ _ (h3 _ _ _ _ (h5 _ (h4 _ _ (h3 _ _ _ _ (h2 _ (h1 _ h))))))))

/-- A property kept by every step of a preprocessing round. -/
theorem preprocessRound_inv (H : PreHooks J0 J Kb Ks Kr Ke) (P : Solver → Prop)
    (hp : ∀ t ht, P t → P (probeInitially H t ht)) (hf : ∀ t, P t → P (fastelIf t)) (t : Solver) (ht : J t)
    (h : P t) : P (preprocessRound H t ht) := by
  unfold preprocessRound probeInitiallyIf
  split
  · exact hf _ (hp t ht h)
  · exact hf _ h

/-- A property kept by every preprocessing round. -/
theorem preprocessRounds_inv (H : PreHooks J0 J Kb Ks Kr Ke) (P : Solver → Prop)
    (hr : ∀ t ht, P t → P (preprocessRound H t ht)) (t : Solver) (ht : J t) (r m : Nat) (hrm : r ≤ m)
    (h : P t) : P (preprocessRounds H t ht r m hrm) := by
  rw [preprocessRounds]
  by_cases c1 : t.inconsistent = true
  · rw [ite_eq_left c1]; exact h
  rw [ite_eq_right c1]
  by_cases c2 : t.terminationFlagged = true
  · rw [ite_eq_left c2]; exact h
  rw [ite_eq_right c2]
  dsimp only
  by_cases c3 : r = m
  · rw [dite_eq_left c3]; exact hr t ht h
  rw [dite_eq_right c3]
  split
  · exact hr t ht h
  · exact preprocessRounds_inv H P hr _ _ (r + 1) m _ (hr t ht h)
termination_by m - r

theorem PQ.substIf (H : PreHooks J0 J Kb Ks Kr Ke) (b complete : Bool) {s0 t : Solver} (ht : J t)
    (h : PQ Φ s0 t) : PQ Φ s0 (substIf H b complete t ht) := by
  unfold Solver.substIf
  split
  · rw [substStep_eqG]; exact h.substitute complete
  · exact h

theorem PQ.bbIf (H : PreHooks J0 J KbI Ks Kr Ke) {s0 t : Solver} (ht : J t) (h : PQ Φ s0 t) :
    PQ Φ s0 (bbIf H t ht) := by
  unfold Solver.bbIf
  split
  · rw [bbStep_eqG H.hbb bbHooks]; exact h.backbone _
  · exact h

theorem PQX.preprocessRounds (H : PreHooks J0 J KbI Ks Kr Ke) {s0 : Solver} (t : Solver) (ht : J t)
    (r m : Nat) (hrm : r ≤ m) (h : PQX Φ s0 t) : PQX Φ s0 (preprocessRounds H t ht r m hrm) :=
  preprocessRounds_inv H (PQX Φ s0)
    (preprocessRound_inv H (PQX Φ s0)
      (probeInitially_inv H (PQX Φ s0) (fun _ q => q.lift fun _ _ q => q.probeStart)
        (fun _ q => q.lift fun _ _ q => q.congIf)
        (fun b c _ ht q => q.lift fun _ _ q => q.substIf H b c ht) (fun _ ht q => q.lift fun _ _ q => q.bbIf H ht)
        (fun _ q => q.lift fun _ _ q => q.sweepIf)
        (fun _ hc q => q.bind fun _ _ q => q.factorIf hc) (fun _ q => q.lift fun _ _ q => q.finish))
      (fun _ q => q.lift fun _ _ q => q.fastelIf)) t ht r m hrm h

/-- A stopped state stays stopped. -/
theorem preprocessRounds_np (H : PreHooks J0 J Kb Ks Kr Ke) (t : Solver) (ht : J t) (r m : Nat) (hrm : r ≤ m)
    (h : t.notPorted = true) : (preprocessRounds H t ht r m hrm).notPorted = true := by
  have hu : ∀ (f : Solver → Solver) (u : Solver), u.notPorted = true → (unlessNP f u).notPorted = true := by
    intro f u hu; simp [Solver.unlessNP, hu]
  refine preprocessRounds_inv H (fun u => u.notPorted = true)
    (preprocessRound_inv H _ (probeInitially_inv H _ (fun _ q => q) ?_ ?_ ?_ ?_ ?_ (fun _ q => q)) ?_) t ht r m hrm h
  · intro u q; unfold congIf; split
    · rw [unlessNPB_snd]; exact hu _ _ q
    · exact q
  · intro b c u hu' q; unfold substIf; split
    · unfold substStep; rw [dite_eq_left q]; exact q
    · exact q
  · intro u hu' q; unfold bbIf; split
    · unfold bbStep; rw [dite_eq_left q]; exact q
    · exact q
  · intro u q; unfold sweepIf; split
    · rw [unlessNPB_snd]; exact hu _ _ q
    · exact q
  · intro u hc q; unfold factorIf; split
    · unfold facStep; rw [dite_eq_left q]; exact q
    · exact q
  · intro u q; unfold fastelIf; split
    · exact hu _ _ q
    · exact q

/-! ### The initial propagation -/

theorem searchPropagateLoopG_done (bound : Nat) (s : Solver) (i : Nat) (h : ¬ i < s.asg.trail.size) :
    searchPropagateLoopG bound s i = (s, none, i) := by
  rw [searchPropagateLoopG, dite_eq_right (fun hh => h hh.1)]

/-- With nothing to propagate, the initial propagation only updates the statistics and flushes the
  trail. -/
theorem initialPropagation_eq (s : Solver) (h : PropPre none s) (hp : s.propagate = s.asg.trail.size) :
    s.initialPropagation h =
      ((({ s with ticks := 0 } : Solver).updateInitialPropagationStatistics s.propagate).updateConflictsAndTrail
        none true true, none) := by
  unfold initialPropagation
  dsimp only
  rw [searchPropagateLoop_eqG s.vars.toNat { s with ticks := 0 } s.propagate h rfl,
    searchPropagateLoopG_done s.vars.toNat { s with ticks := 0 } s.propagate
      (by show ¬ (s.propagate < s.asg.trail.size); omega)]

theorem searchPropagateG_eq_done (s : Solver) (hp : s.propagate = s.asg.trail.size) :
    s.searchPropagateG =
      ((({ s with ticks := 0 } : Solver).updateSearchPropagationStatistics s.propagate).updateConflictsAndTrail
        none true true, none) := by
  unfold searchPropagateG
  dsimp only
  rw [searchPropagateLoopG_done s.vars.toNat { s with ticks := 0 } s.propagate
    (by show ¬ (s.propagate < s.asg.trail.size); omega)]
  rfl

theorem uct_none_flags (x : Solver) :
    (x.updateConflictsAndTrail none true true).notPorted = x.notPorted ∧
    (x.updateConflictsAndTrail none true true).overflowed = x.overflowed ∧
    (x.updateConflictsAndTrail none true true).outOfResources = x.outOfResources ∧
    (x.updateConflictsAndTrail none true true).inconsistent = x.inconsistent := by
  unfold updateConflictsAndTrail
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem PKey.options {s t : Solver} (h : PKey t = PKey s) : t.options = s.options := by
  simp only [PKey, Prod.mk.injEq] at h; exact h.1

theorem PKey.stable {s t : Solver} (h : PKey t = PKey s) : t.stable = s.stable := by
  simp only [PKey, Prod.mk.injEq] at h; exact h.2.1

/-- The initial propagation on the state handed to preprocessing. -/
theorem initialPropagation_spec {s : Solver} (hS : SearchInv Φ s) (h0 : s.level = 0)
    (hp : s.propagate = s.trailL.length) (h : PropPre none s) :
    (s.initialPropagation h).2 = none ∧ SearchInv Φ (s.initialPropagation h).1 ∧
    IMono s (s.initialPropagation h).1 ∧
    (s.initialPropagation h).1.inconsistent = s.inconsistent ∧ (s.initialPropagation h).1.level = 0 ∧
    (s.initialPropagation h).1.propagate = (s.initialPropagation h).1.trailL.length ∧
    (s.initialPropagation h).1.asg.unflushed = 0 ∧
    LKey (s.initialPropagation h).1 = LKey s ∧ PKey (s.initialPropagation h).1 = PKey s ∧
    (s.initialPropagation h).1.notPorted = s.notPorted ∧ (s.initialPropagation h).1.overflowed = s.overflowed ∧
    (s.initialPropagation h).1.outOfResources = s.outOfResources := by
  have hp' : s.propagate = s.asg.trail.size := by rw [hp, length_trailL]
  rw [initialPropagation_eq s h hp']
  have e2 := searchPropagateG_eq_done s hp'
  obtain ⟨m, hn, -⟩ := searchProp_spec hS
  rw [e2] at m hn
  obtain ⟨a, b⟩ := hn rfl
  have hsf : SFr ((({ s with ticks := 0 } : Solver).updateInitialPropagationStatistics s.propagate).updateConflictsAndTrail
        none true true)
      ((({ s with ticks := 0 } : Solver).updateSearchPropagationStatistics s.propagate).updateConflictsAndTrail
        none true true) := uct_sfr (by sf_rfl) none true true true
  have hl : ((({ s with ticks := 0 } : Solver).updateInitialPropagationStatistics s.propagate).updateConflictsAndTrail
      none true true).level = 0 := by rw [updateConflictsAndTrail_level]; exact h0
  obtain ⟨f1, f2, f3, f4⟩ :=
    uct_none_flags (({ s with ticks := 0 } : Solver).updateInitialPropagationStatistics s.propagate)
  refine ⟨rfl, hsf.searchInv a, m.trans hsf.imono, f4, hl, ?_, ?_, ?_, ?_, f1, f2, f3⟩
  · rw [hsf.same.propagate, b]; simp [trailL, hsf.same.asg]
  · exact updateConflictsAndTrail_unflushed _ true true rfl h0
  · rw [updateConflictsAndTrail_li]; rfl
  · rw [updateConflictsAndTrail_pk]; rfl

theorem initiallyPropagate_true (s : Solver) (h : PropPre none s)
    (ha : ∀ c, (s.initialPropagation h).2 = some c → AnaPre (s.initialPropagation h).1 c)
    (hn : (s.initialPropagation h).2 = none) : s.initiallyPropagate h ha = (true, (s.initialPropagation h).1) := by
  unfold initiallyPropagate
  split
  · rfl
  · rename_i c hc; rw [hn] at hc; cases hc

/-! ### The initial sparse collection -/

theorem initialSparseCollect_eqP (t : Solver) (hk : CollectHooks)
    (h : (t.options.compact != 0) = true → Queue.ChainPre t.queue.next t.queue.first) :
    t.initialSparseCollect hk h =
      if t.stats.units != 0 then t.sparseCollectP (t.options.compact != 0) 0 else t := by
  unfold initialSparseCollect
  rw [sparseCollect_eqP]

/-- The fields kept by `rewatch_clauses`. -/
def CKey (s : Solver) :=
  (s.firstReducible, s.overflowed, s.outOfResources, s.largeClausesWatchedAfterBinaryClauses)

theorem rewatchClause_ck (s : Solver) (r : Ref) : CKey (s.rewatchClause r) = CKey s := by
  simp only [CKey, rewatchClause_eq, rwS, watchBlocking, modifyWatches]

theorem rewatchClauses_ck (s : Solver) (st : Ref) : CKey (s.rewatchClauses st) = CKey s := by
  rw [rewatchClauses_list]
  generalize (s.arena.clauseRefsFrom st).toList = L
  induction L generalizing s with
  | nil => rfl
  | cons r L ih => rw [List.foldl_cons, ih]; exact rewatchClause_ck s r

/-- The non-compacting collection from the start of the arena without live redundant large clauses:
  unless it stops, no clause is reducible afterwards, and the flags and the watch order are kept. -/
theorem collect0_frame {u : Solver} {Q : List Ref} (h : ColPre Φ u 0 [] Q)
    (hnr : ∀ r, u.LiveRef r → u.arena.redundant r = false) :
    (u.sparseCollectP false 0).notPorted = true ∨
    ((u.sparseCollectP false 0).firstReducible = INVALID_REF ∧
      (u.sparseCollectP false 0).overflowed = u.overflowed ∧
      (u.sparseCollectP false 0).outOfResources = u.outOfResources ∧
      (u.sparseCollectP false 0).largeClausesWatchedAfterBinaryClauses =
        u.largeClausesWatchedAfterBinaryClauses) := by
  have hp := swPre_of h
  have hW := h.sinv.ws
  obtain ⟨f1, -, -, -⟩ := flush_entries u 0 hW.varsBound hW.words
  obtain ⟨ea, -, -, -, -⟩ := stripW_fields f1
  have eo : (u.flushAllWatchedClauses 0).overflowed = u.overflowed := by
    have := congrArg Solver.overflowed f1; exact this
  have er : (u.flushAllWatchedClauses 0).outOfResources = u.outOfResources := by
    have := congrArg Solver.outOfResources f1; exact this
  have el : (u.flushAllWatchedClauses 0).largeClausesWatchedAfterBinaryClauses =
      u.largeClausesWatchedAfterBinaryClauses := by
    have := congrArg Solver.largeClausesWatchedAfterBinaryClauses f1; exact this
  have hsw := sweep_spec hp (Or.inl rfl)
  have hfr := sweep_frr hp (mapOK_noCompact hp) (Or.inl rfl)
  unfold sparseCollectP
  simp only [Bool.false_eq_true, ite_false]
  generalize (u.flushAllWatchedClauses 0).sparseSweepGarbageClauses 0 mapLiteralNoCompact = R at hsw hfr ⊢
  obtain ⟨res, t0⟩ := R
  dsimp only at hsw hfr ⊢
  rcases hsw with hn | ⟨N, ⟨hO, hK⟩, hr⟩
  · left; rw [rewatchClauses_np]; split
    · exact move_np _ _ hn
    · exact hn
  have key : t0.notPorted = true ∨ t0.firstReducible = INVALID_REF := by
    rcases hfr with hf | hf | hf
    · exact Or.inl hf
    · exact Or.inr hf
    · right
      rcases hK.frb with e | hm
      · exact e
      · exfalso
        obtain ⟨o, ho, hg, -, hred, -⟩ := hO.newCl _ hm
        rw [hf, ea] at hred
        have := hnr o ⟨by rw [h.refs]; exact List.mem_append_right [] ho, by rw [← ea]; exact hg⟩
        rw [this] at hred; exact absurd hred (by simp)
  rcases key with hn | hf
  · left; rw [rewatchClauses_np]; split
    · exact move_np _ _ hn
    · exact hn
  have hres : res = INVALID_REF := by
    rcases hr with e | ⟨-, e⟩
    · exact e
    · rw [e, hf]
  subst hres
  rw [ite_eq_right (by simp)]
  right
  have ck := rewatchClauses_ck t0 0
  simp only [CKey, Prod.mk.injEq] at ck
  obtain ⟨c1, c2, c3, c4⟩ := ck
  have g2 : t0.overflowed = (u.flushAllWatchedClauses 0).overflowed := by
    have := congrArg Solver.overflowed hO.frame; exact this
  have g3 : t0.outOfResources = (u.flushAllWatchedClauses 0).outOfResources := by
    have := congrArg Solver.outOfResources hO.frame; exact this
  have g4 : t0.largeClausesWatchedAfterBinaryClauses =
      (u.flushAllWatchedClauses 0).largeClausesWatchedAfterBinaryClauses := by
    have := congrArg Solver.largeClausesWatchedAfterBinaryClauses hO.frame; exact this
  exact ⟨c1.trans hf, c2.trans (g2.trans eo), c3.trans (g3.trans er), c4.trans (g4.trans el)⟩

/-- The initial collection (compacting or not) on a consistent, propagated root state with the
  search invariant, a flushed trail and no reducible clause: unless it stops, the state is
  consistent, with no reducible clause, the flags, the watch order, the options and the mode kept,
  propagated and flushed, and has the search invariant for a formula that continues `Φ` unless
  flagged. -/
theorem initialCollect_spec {u : Solver} (hS : SearchInv Φ u) (hi : u.inconsistent = false)
    (h0 : u.level = 0) (hp : u.propagate = u.trailL.length) (huf : u.asg.unflushed = 0)
    (hfr : u.firstReducible = INVALID_REF) (b : Bool) :
    (u.sparseCollectP b 0).notPorted = true ∨
    ((u.sparseCollectP b 0).inconsistent = false ∧ (u.sparseCollectP b 0).overflowed = u.overflowed ∧
      (u.sparseCollectP b 0).outOfResources = u.outOfResources ∧
      (u.sparseCollectP b 0).firstReducible = INVALID_REF ∧
      (u.sparseCollectP b 0).largeClausesWatchedAfterBinaryClauses = u.largeClausesWatchedAfterBinaryClauses ∧
      (u.sparseCollectP b 0).options = u.options ∧ (u.sparseCollectP b 0).stable = u.stable ∧
      (u.sparseCollectP b 0).level = 0 ∧
      (u.sparseCollectP b 0).propagate = (u.sparseCollectP b 0).trailL.length ∧
      (u.sparseCollectP b 0).asg.unflushed = 0 ∧
      (¬ Flagged (u.sparseCollectP b 0) →
        ∃ Φ', SearchInv Φ' (u.sparseCollectP b 0) ∧ Cont Φ u Φ' (u.sparseCollectP b 0))) := by
  have hlx := hS.inv.layout
  obtain ⟨Q, hQ, hPQ⟩ : ∃ Q, Arena.LayoutTo u.arena 0 u.arena.sizeWards Q ∧
      u.arena.chain 0 u.arena.sizeWards = [] ++ Q := ⟨_, Arena.layoutFrom_iff.mp hlx.chain, rfl⟩
  have hP : Arena.LayoutTo u.arena 0 (0 : Ref).toNat [] := rfl
  have hT : u.trailL = [] := trail_nil_of_unflushed hS.inv h0 huf
  have hC : ColPre Φ u 0 [] Q :=
    ⟨hS.inv, hS.invS, hp, hP, hPQ, hQ,
      fun l ht hl _ _ _ => by
        have := hS.inv.levelOK.trueLe l ht
        rw [h0] at this
        exact absurd hl (by simp at this; omega),
      high_entries hS.inv, huf,
      fun r hr hg hre => by
        rw [hS.x.rclr r ⟨by show r ∈ u.arena.chain 0 u.arena.sizeWards; rw [hPQ]; simp [hr], hg⟩] at hre
        exact absurd hre (by simp),
      fun r hr => by simp at hr⟩
  have hnr : ∀ r, u.LiveRef r → u.arena.redundant r = false := by
    intro r hr; cases e : u.arena.redundant r
    · rfl
    · exact absurd hfr (hS.x.fr.le r hr e).1
  have hSW := hS.w
  have hCP : CmpPre Φ u :=
    ⟨hSW.inv, hSW.invS, hSW.act.core, fun v _ h => hSW.act.core.fna v h, hSW.act.db, hSW.imp, huf, hC.empty,
      hSW.act.units.2.2.2.2.2, hSW.act.ext⟩
  -- the compacting collection renames the non-compacting one
  have hren : (u.sparseCollectP true 0).notPorted = true ∨
      ∃ R, Ren R (u.sparseCollectP false 0) (u.sparseCollectP true 0) := by
    rcases collect_ren hCP hC (units_ne_export hCP hSW.act.units) with hnc | ⟨M, -, hR⟩
    · exact Or.inl hnc
    · exact Or.inr ⟨_, hR⟩
  have stop : (u.sparseCollectP false 0).notPorted = true → (u.sparseCollectP b 0).notPorted = true := by
    intro hn0
    cases b
    · exact hn0
    · rcases hren with hnc | ⟨R, hR⟩
      · exact hnc
      · have := congrArg Solver.notPorted hR.strip; exact this.trans hn0
  rcases sparseCollect_spec hC hS.x.li with hn0 | ⟨N, hO⟩
  · exact Or.inl (stop hn0)
  rcases collect0_frame hC hnr with hn0 | ⟨k1, k2, k3, k4⟩
  · exact Or.inl (stop hn0)
  obtain ⟨-, hF⟩ := collect_false_out hSW hC (fun c _ _ => UInt32.le_iff_toNat_le.mpr (Nat.zero_le _))
  have nT : (u.sparseCollectP false 0).trailL = [] := by
    have : (u.sparseCollectP false 0).trailL = u.trailL := by
      show (u.sparseCollectP false 0).asg.trail.view = u.asg.trail.view
      rw [hO.asg]
    rw [this, hT]
  have nuf : (u.sparseCollectP false 0).asg.unflushed = 0 := by rw [hO.asg]; exact huf
  have nprop : (u.sparseCollectP false 0).propagate = (u.sparseCollectP false 0).trailL.length := by
    rw [hO.propagate, hp, hT, nT]
  have ninc : (u.sparseCollectP false 0).inconsistent = false := by rw [Flg.inconsistent hO.flg]; exact hi
  cases b
  · right
    refine ⟨ninc, k2, k3, k1, k4, Flg.options hO.flg, hO.fq.2.2, by rw [hO.level, h0], nprop, nuf, fun hnf => ?_⟩
    rcases hF with hfl | ⟨hS', hm, -⟩
    · exact absurd hfl hnf
    · exact ⟨Φ, hS', hm.cont hS'.inv.core⟩
  · rcases hren with hnc | ⟨R, hR⟩
    · exact Or.inl hnc
    right
    have st := hR.strip
    have e1 : (u.sparseCollectP true 0).inconsistent = (u.sparseCollectP false 0).inconsistent := by
      have := congrArg Solver.inconsistent st; exact this
    have e2 : (u.sparseCollectP true 0).overflowed = (u.sparseCollectP false 0).overflowed := by
      have := congrArg Solver.overflowed st; exact this
    have e3 : (u.sparseCollectP true 0).outOfResources = (u.sparseCollectP false 0).outOfResources := by
      have := congrArg Solver.outOfResources st; exact this
    have e4 : (u.sparseCollectP true 0).firstReducible = (u.sparseCollectP false 0).firstReducible := by
      have := congrArg Solver.firstReducible st; exact this
    have e5 : (u.sparseCollectP true 0).largeClausesWatchedAfterBinaryClauses =
        (u.sparseCollectP false 0).largeClausesWatchedAfterBinaryClauses := by
      have := congrArg Solver.largeClausesWatchedAfterBinaryClauses st; exact this
    have e6 : (u.sparseCollectP true 0).options = (u.sparseCollectP false 0).options := by
      have := congrArg Solver.options st; exact this
    have e7 : (u.sparseCollectP true 0).stable = (u.sparseCollectP false 0).stable := by
      have := congrArg Solver.stable st; exact this
    have e8 : (u.sparseCollectP true 0).level = (u.sparseCollectP false 0).level := by
      have := congrArg Solver.level st; exact this
    have e9 : (u.sparseCollectP true 0).propagate = (u.sparseCollectP false 0).propagate := by
      have := congrArg Solver.propagate st; exact this
    have cT : (u.sparseCollectP true 0).trailL = [] := by rw [hR.trail, nT, List.map_nil]
    refine ⟨e1.trans ninc, e2.trans k2, e3.trans k3, e4.trans k1, e5.trans k4, e6.trans (Flg.options hO.flg),
      e7.trans hO.fq.2.2, by rw [e8, hO.level, h0], by rw [e9, nprop, nT, cT],
      by rw [hR.unflushed]; exact nuf, fun hnf => ?_⟩
    rcases (compact_out hSW hC huf).2 with hfl | hg
    · exact absurd hfl hnf
    · exact hg

/-- The state of preprocessing after the initial sparse collection, from the state `u` before it:
  unless it stops, it has the invariant of the rounds for a formula that continues `Φ`, no reducible
  clause, and the options and the mode of `u`. -/
theorem initialSparseCollect_spec {u : Solver} (hk : CollectHooks)
    (hc : (u.options.compact != 0) = true → Queue.ChainPre u.queue.next u.queue.first)
    (hS : SearchInv Φ u) (hi : u.inconsistent = false) (h0 : u.level = 0) (hp : u.propagate = u.trailL.length)
    (huf : u.asg.unflushed = 0) (hfr : u.firstReducible = INVALID_REF)
    (hl : u.largeClausesWatchedAfterBinaryClauses = false) (hn : ¬ Flagged u) :
    (u.initialSparseCollect hk hc).notPorted = true ∨
    ∃ Φ', ((¬ ∃ β, Φ' β) → ¬ ∃ β, Φ β) ∧ PQ Φ' u (u.initialSparseCollect hk hc) ∧
      (u.initialSparseCollect hk hc).firstReducible = INVALID_REF ∧
      (u.initialSparseCollect hk hc).options = u.options ∧ (u.initialSparseCollect hk hc).stable = u.stable := by
  rw [initialSparseCollect_eqP]
  have hnf : u.overflowed = false ∧ u.outOfResources = false := by
    unfold Flagged at hn
    exact ⟨(by simpa using fun e => hn (Or.inl e)), (by simpa using fun e => hn (Or.inr (Or.inl e)))⟩
  split
  · rcases initialCollect_spec hS hi h0 hp huf hfr (u.options.compact != 0) with hs | ⟨a1, a2, a3, a4, a5, a6,
      a7, a8, a9, a10, a11⟩
    · exact Or.inl hs
    cases hs : (u.sparseCollectP (u.options.compact != 0) 0).notPorted
    · obtain ⟨Φ', b1, b2⟩ := a11 (by unfold Flagged; rw [a2, a3, hnf.1, hnf.2, hs]; simp)
      refine Or.inr ⟨Φ', b2.unsat, ⟨Or.inr ⟨fun e => (by rw [a1] at e; cases e),
        fun _ => ⟨b1, ⟨id, b2.cov⟩, a8, a9, a10⟩⟩, fun _ _ => LcwOK.of_false (by rw [a5, hl])⟩, a4, a6, a7⟩
    · exact Or.inl rfl
  · exact Or.inr ⟨Φ, id, ⟨Or.inr ⟨fun e => (by rw [hi] at e; cases e),
      fun _ => ⟨hS, Cont.refl Φ u, h0, hp, huf⟩⟩, fun _ _ => LcwOK.of_false hl⟩, hfr, rfl, rfl⟩

/-! ### The entry -/

theorem not_flagged_of_bool {s : Solver} (hf : (s.overflowed || s.outOfResources || s.notPorted) = false) :
    ¬ Flagged s := by
  intro h; rcases h with e | e | e <;> simp [e] at hf

/-- The entry of preprocessing on `s` with the search invariant for `Φ`: the initial propagation finds
  no conflict, and unless the initial collection stops, it gives the invariant of the rounds for a
  formula that continues `Φ` from the state after the initial propagation, and keeps the options and
  the mode. -/
theorem preEntry_spec {s : Solver} (hS : SearchInv Φ s) (hi : s.inconsistent = false) (h0 : s.level = 0)
    (hp : s.propagate = s.trailL.length) (hfr : s.firstReducible = INVALID_REF)
    (hl : s.largeClausesWatchedAfterBinaryClauses = false) (hn : ¬ Flagged s) (hpp : PropPre none s) :
    (s.initialPropagation hpp).2 = none ∧ IMono s (s.initialPropagation hpp).1 ∧
    SearchInv Φ (s.initialPropagation hpp).1 ∧
    PKey (s.initialPropagation hpp).1 = PKey s ∧
    ∀ (hk : CollectHooks) hc,
      (({ (s.initialPropagation hpp).1 with preprocessing := true } : Solver).initialSparseCollect hk hc).notPorted
        = true ∨
      ∃ Φ', ((¬ ∃ β, Φ' β) → ¬ ∃ β, Φ β) ∧
        PQ Φ' { (s.initialPropagation hpp).1 with preprocessing := true }
          (({ (s.initialPropagation hpp).1 with preprocessing := true } : Solver).initialSparseCollect hk hc) ∧
        (({ (s.initialPropagation hpp).1 with preprocessing := true } : Solver).initialSparseCollect hk hc).firstReducible
          = INVALID_REF ∧
        (({ (s.initialPropagation hpp).1 with preprocessing := true } : Solver).initialSparseCollect hk hc).options
          = s.options ∧
        (({ (s.initialPropagation hpp).1 with preprocessing := true } : Solver).initialSparseCollect hk hc).stable
          = s.stable := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := initialPropagation_spec hS h0 hp hpp
  refine ⟨g1, g3, g2, g9, fun hk hc => ?_⟩
  have hsf : SFr ({ (s.initialPropagation hpp).1 with preprocessing := true } : Solver)
      (s.initialPropagation hpp).1 := by sf_rfl
  have hfl : ¬ Flagged ({ (s.initialPropagation hpp).1 with preprocessing := true } : Solver) := by
    unfold Flagged at hn ⊢
    show ¬ ((s.initialPropagation hpp).1.overflowed = true ∨ (s.initialPropagation hpp).1.outOfResources = true ∨
      (s.initialPropagation hpp).1.notPorted = true)
    rw [g10, g11, g12]; exact hn
  rcases initialSparseCollect_spec hk hc (hsf.searchInv g2) (by rw [Flg.inconsistent hsf.flg, g4]; exact hi)
      g5 g6 g7 (by show (s.initialPropagation hpp).1.firstReducible = _; rw [LKey.fr g8]; exact hfr)
      (by show (s.initialPropagation hpp).1.largeClausesWatchedAfterBinaryClauses = _; rw [PKey.lcw g9]; exact hl)
      hfl with hs | ⟨Φ', q1, q2, q3, q4, q5⟩
  · exact Or.inl hs
  · exact Or.inr ⟨Φ', q1, q2, q3, by rw [q4]; exact PKey.options g9, by rw [q5]; exact PKey.stable g9⟩

/-- The entry of preprocessing: initial propagation and the initial sparse collection. -/
theorem preEntry (s : Solver) (h : PreState s)
    (hf : (s.overflowed || s.outOfResources || s.notPorted) = false) : PreEntry PJC s := by
  have hn := not_flagged_of_bool hf
  obtain ⟨Φ, hS, hi, h0, hp, hfr, hl, o, ho⟩ := h hn
  have hpp : PropPre none s := propPre_of_sinv hS.inv hS.invS
  obtain ⟨g1, -, g3, g4, g5⟩ := preEntry_spec hS hi h0 hp hfr hl hn hpp
  have ha : ∀ c, (s.initialPropagation hpp).2 = some c → AnaPre (s.initialPropagation hpp).1 c := by
    intro c hc; rw [g1] at hc; cases hc
  have hq := initiallyPropagate_true s hpp ha g1
  have ht : ∀ t, s.initiallyPropagate hpp ha = (true, t) → t = (s.initialPropagation hpp).1 := by
    intro t e; rw [hq] at e; cases e; rfl
  refine ⟨hpp, ha, fun t e _ => ?_, fun t e => ?_, fun t e hk hc => ?_⟩
  · rw [ht t e]
    obtain ⟨L, hL, -⟩ := g3.act.dec.ql
    exact hL.fwd.chain
  · rw [ht t e, PKey.options g4, ho]
    show 1 ≤ clampOpt _ 1 2147483647
    unfold clampOpt; split
    · omega
    · split <;> omega
  · have e' := ht t e
    subst e'
    rcases g5 hk hc with hs | ⟨Φ', -, hQ, -⟩
    · exact ⟨Φ, s, Or.inl hs, fun e => (by rw [hs] at e; cases e)⟩
    · exact ⟨Φ', _, hQ⟩

/-! ### The hooks -/

theorem preHooksOf (hk : CollectHooks) : PreHooks PreState PJC KbI KsC KrC KeC where
  hk := hk
  entry := preEntry
  start t h := h.of fun _ _ q => q.probeStart
  cong t h := h.of fun _ _ q => q.congIf
  hsub := substHooksC
  subPre t ht hn := subPreC t ht.ji hn
  subst c t ht := ht.of fun _ _ q => by rw [substStep_eqG]; exact q.substitute c
  hbb := bbHooksC
  bbPre t ht := bbPre_of t ht.ji ht.lcw
  bbKeep t hb ht := ht.of fun _ _ q => by rw [bbStep_eqG bbHooksC bbHooks]; exact q.backbone hb
  sweep t h := h.of fun _ _ q => q.sweepIf
  facPre t ht hn := ht.ji.facPre hn
  factor t ht := by obtain ⟨Φ, s0, q⟩ := ht; exact (q.factorIf _).ex
  finish t h := h.of fun _ _ q => q.finish
  fastel t h := h.of fun _ _ q => q.fastelIf

end Solver
end LeanKissat
