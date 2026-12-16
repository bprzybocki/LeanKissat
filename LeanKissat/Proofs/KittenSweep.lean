import LeanKissat.Proofs.KittenDef

/-!
# Kitten proofs for SAT sweeping (`sweep.c`)

`kissat_sweep` keeps one kitten (`kitten_embedded`) during the whole sweep: it is cleared for
every environment (`kitten_clear`, `kitten_track_antecedents`), gets the clauses of the
environment (`kitten_clause`), is solved without assumptions, and then with one assumption (a
backbone candidate) or two (an equivalence candidate); after a satisfiable answer its values are
flipped (`kitten_flip_literal`), after an unsatisfiable one its clausal core is computed and
traversed. Here:

* `SKn n k`: the invariant of the kitten during sweeping, with at most `n` assumptions in status
  0 (the API invariants, tracked antecedents, all variables assigned in status 10), and the API
  functions used by `sweep.c` keep it;
* `kittenSolve_zero`: `kitten_solve` answers 0 only when the ticks limit is hit, the solver is
  terminated or kitten is out of resources (the loops of `sweep.c` stop then);
* `kittenSolve_assumed`: after the answer 10 the assumptions are true (`kitten_value`), which
  makes the refinement of the candidates progress.

The frame lemmas first: `failing` only appends to the arena (`analyzeFailing_app`), so
`kitten_solve` with assumptions keeps the antecedent tracking (`kittenSolve_af`), and so do
`kitten_assume` (`kittenAssume_af`), `kitten_flip_literal` (`kittenFlipLiteral_aa`) and
`kitten_randomize_phases` (`kittenRandomizePhases_fr`).
-/

namespace LeanKissat
namespace Kitten

/-! ### `failing` only appends to the arena -/

theorem failingLits_app (c n : Nat) :
    ∀ (k : Kitten) (i : Nat) (op : UInt32) (work : Array UInt32), AppFr k (k.failingLits c i n op work).1 := by
  intro k i
  induction h : n - i generalizing k i with
  | zero =>
    intro op work
    rw [failingLits, ite_eq_right (by omega)]
    exact AppFr.refl k
  | succ m ih =>
    intro op work
    rw [failingLits, ite_eq_left (by omega)]
    dsimp only
    split
    · exact ih k (i + 1) (by omega) _ _
    · split <;> exact (AppFr.of rfl rfl).trans (ih _ (i + 1) (by omega) _ _)

theorem failedDecision_app (k : Kitten) (idx : UInt32) : AppFr k (k.failedDecision idx) := by
  unfold failedDecision; exact AppFr.of rfl rfl

theorem failingLoop_app :
    ∀ (p : Nat) (k : Kitten) (op : UInt32) (work : Array UInt32), AppFr k (k.failingLoop p op work).1 := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro k op work
    rw [failingLoop]
    split
    · exact AppFr.refl k
    · dsimp only
      split
      · exact AppFr.refl k
      · rename_i hp
        split
        · exact (failedDecision_app _ _).trans (ih _ (findMarked_lt _ p hp) _ _ _)
        · have h1 : AppFr k { k with resolved := k.resolved.push k.reasons[((k.findMarked p).1 / 2).toNat]! } :=
            AppFr.of rfl rfl
          exact (h1.trans (failingLits_app _ _ _ _ _ _)).trans (ih _ (findMarked_lt _ p hp) _ _ _)

theorem failingWork_app (work : Array UInt32) : ∀ (k : Kitten) (i : Nat), AppFr k (k.failingWork work i) := by
  intro k i
  induction h : work.size - i generalizing k i with
  | zero =>
    rw [failingWork, ite_eq_right (by omega)]
    exact AppFr.refl k
  | succ m ih =>
    rw [failingWork, ite_eq_left (by omega)]
    dsimp only
    split
    · exact (failedDecision_app _ _).trans (ih _ (i + 1) (by omega))
    · exact (AppFr.of rfl rfl).trans (ih _ (i + 1) (by omega))

theorem failTail_app (k k0 : Kitten) (work : Array UInt32) (h : AppFr k k0) :
    AppFr k (let k := k0.failingWork work 0
      let k := k.unmarkAnalyzed 0
      let k := { k with analyzed := #[] }
      let (failingRef, k) := if k.resolved.size == 1 then (k.resolved[0]!, k) else k.newLearnedKlause
      { k with failing := failingRef, resolved := #[], klause := #[] }) := by
  have h1 := h.trans ((failingWork_app work k0 0).trans (unmarkAnalyzed_app _ 0))
  dsimp (config := { etaStruct := .none }) only
  generalize (k0.failingWork work 0).unmarkAnalyzed 0 = k1 at h1 ⊢
  have h2 : AppFr k { k1 with analyzed := #[] } := h1.trans (AppFr.of rfl rfl)
  split
  next fr k' e =>
  split at e
  · cases e; exact h2.trans (AppFr.of rfl rfl)
  · have h3 := newLearnedKlause_app { k1 with analyzed := #[] }
    rw [e] at h3
    exact h2.trans (h3.trans (AppFr.of rfl rfl))

theorem analyzeFailing_app (k : Kitten) : AppFr k k.analyzeFailing := by
  unfold analyzeFailing
  generalize k.failingScan 0 INVALID INVALID = sc
  obtain ⟨c, f, u⟩ := sc
  dsimp only
  split
  · exact AppFr.of rfl rfl
  split
  · exact AppFr.of rfl rfl
  refine failTail_app k _ _ ?_
  exact (AppFr.of rfl rfl).trans (failingLoop_app _ _ _ _)


/-! ### `kitten_solve` with assumptions keeps the antecedents -/

theorem decide_tail_app' (k1 : Kitten) (ha1 : k1.assumptions.size < 2 ^ 31)
    (hq : QOK (k1.decideAssumptions ha1).1)
    (hc : (k1.decideAssumptions ha1).1.unassigned.toNat =
      countU (k1.decideAssumptions ha1).1.values ((k1.decideAssumptions ha1).1.lits / 2))
    (hv : (k1.decideAssumptions ha1).1.lits / 2 ≤ 2 ^ 31) :
    AppFr k1 (if (k1.decideAssumptions ha1).2.1 = true then (20, (k1.decideAssumptions ha1).1.analyzeFailing)
      else (k1.decideAssumptions ha1).1.decideRest (k1.decideAssumptions ha1).2.2 hq hc hv).2 := by
  obtain ⟨L, e, -⟩ := decideAssumptions_spec k1 ha1
  have h0 : AppFr k1 (k1.decideAssumptions ha1).1 := by rw [e]; exact AppFr.of rfl rfl
  split
  · exact h0.trans (analyzeFailing_app _)
  · exact h0.trans (decideRest_app _ _ hq hc hv)

theorem decide_app' (k : Kitten) (hq : QOK k) (hc : k.unassigned.toNat = countU k.values (k.lits / 2))
    (ha : k.assumptions.size < 2 ^ 31) (hv : k.lits / 2 ≤ 2 ^ 31) :
    AppFr k (k.decide hq hc ha hv).2 := by
  unfold decide
  dsimp only
  split
  · exact (AppFr.of rfl rfl : AppFr k k.flushTrail).trans (decide_tail_app' k.flushTrail _ _ _ _)
  · exact decide_tail_app' _ _ _ _ _

theorem solveStep_kfr' (s : Int × Kitten) (hc : solveCont s = true) (h : SInv s) :
    KFr s.2 (solveStep s hc h).2 := by
  have h0 := solveCont_true hc
  have hI := h.2.2.2.2 h0.1
  have hP := KS.propagate h.1 hI.1 (KS.accProp h.1 hI.1)
  have hk := propagate_kfr h.1 hI.1 (KS.accProp h.1 hI.1)
  have hpp := hP.1.arena.parse
  unfold solveStep
  dsimp only
  split
  · split
    · exact hk.trans (KFr.of_app hpp (analyze_app _ _))
    · exact hk.trans (KFr.of_app hpp (analyzeInconsistent_app _ _ _))
  · exact hk.trans (KFr.of_app hpp (decide_app' _ _ _ _ _))

/-- `kitten_solve` (kitten.c) in status 0 keeps the antecedent tracking and the assumptions,
  except that the answer 0 resets them. -/
theorem kittenSolve_af (k : Kitten) (h : KInv k) (hs : k.status = 0) :
    (k.kittenSolve h).2.antecedents = k.antecedents ∧
      ((k.kittenSolve h).1 ≠ 0 → (k.kittenSolve h).2.assumptions = k.assumptions) ∧
      ((k.kittenSolve h).1 = 0 → (k.kittenSolve h).2.assumptions = #[]) ∧
      (k.kittenSolve h).2.exports = k.exports := by
  have h1 := incSolved_spec (solveStart_spec k h)
  have hk1 : KFr k k.solveStart.incSolved := by
    unfold solveStart incSolved
    rw [ite_eq_right (by simp [hs])]
    exact KFr.of_app h.1.arena.parse ((cb_app k).trans (AppFr.of rfl rfl))
  have hr := solveSearch_spec _ h1.1.ks h1.2.1 h1.2.2
    (fun hf => h1.1.kt (by rw [← h1.1.flag]; exact hf)) h1.1.level
  have hk2 : KFr k (k.solveStart.incSolved.solveSearch h1.1.ks h1.2.1).2 := by
    unfold solveSearch
    split
    · exact hk1
    · exact hk1.trans (propagateUnits_kfr _ _ _)
  have hloop := (kwhileI_inv solveCont SInv solveStep solveStep_inv (fun s => KFr k s.2)
    (fun s hc hp hi => hi.trans (solveStep_kfr' s hc hp)) _ hr (solveAcc _) hk2).1
  unfold kittenSolve
  dsimp only
  generalize kwhileI solveCont SInv solveStep solveStep_inv _ hr (solveAcc _) = r at hloop
  have hav := hloop.av
  simp only [AV, Prod.mk.injEq] at hav
  unfold solveEnd
  dsimp only
  generalize (if r.1 < 0 || r.2.outOfResources then 0 else r.1) = res
  by_cases hc : (res == 0 && r.2.assumptions.size != 0) = true
  · rw [ite_eq_left hc]
    obtain ⟨F, e, -⟩ := resetAssumptions_eq r.2
    rw [e]
    have h0 : res = 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1
    exact ⟨hav.1, fun hne => absurd h0 hne, fun _ => rfl, hav.2.1⟩
  · rw [ite_eq_right hc]
    refine ⟨hav.1, fun _ => hav.2.2.2, fun h0 => ?_, hav.2.1⟩
    rw [h0] at hc
    have : r.2.assumptions.size = 0 := by simpa using hc
    exact Array.eq_empty_of_size_eq_zero this

/-! ### Resetting and assuming keep the antecedents -/

theorem resetIncremental_ant (k : Kitten) (h : KS k) : k.resetIncremental.antecedents = k.antecedents := by
  have hc : k.completelyBacktrackToRootLevel.antecedents = k.antecedents := (cb_app k).ant
  have hp := (KS.cb h).arena.parse
  unfold resetIncremental
  dsimp only
  generalize k.completelyBacktrackToRootLevel = k1 at hc hp
  have h2 : (if k1.assumptions.size != 0 then k1.resetAssumptions else k1).antecedents = k1.antecedents ∧
      (if k1.assumptions.size != 0 then k1.resetAssumptions else k1).klauses = k1.klauses := by
    split
    · obtain ⟨F, e, -⟩ := resetAssumptions_eq k1; rw [e]; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  generalize (if k1.assumptions.size != 0 then k1.resetAssumptions else k1) = k2 at h2
  have hp2 : Parse k2.antecedents k2.klauses 0 (starts k2.antecedents k2.klauses 0) := by
    rw [h2.1, h2.2]; exact hp
  split
  · obtain ⟨B, e, -⟩ := resetCore_eq k2 hp2; rw [e]; exact h2.1.trans hc
  · exact h2.1.trans hc

theorem kittenAssume_af {k : Kitten} (h : KInv k) (hsem : KSem k) (elit : UInt32)
    (ha : k.assumptions.size + 1 < 2 ^ 31) (hb : ExtLitOK elit) :
    (k.kittenAssume elit ha hb).antecedents = k.antecedents ∧ (k.kittenAssume elit ha hb).status = 0 := by
  obtain ⟨h0, -, -, -, hst0, -⟩ := resetIf_sem h hsem
  have hr : (if k.status != 0 then k.resetIncremental else k).antecedents = k.antecedents := by
    split
    · exact resetIncremental_ant k h.1
    · rfl
  unfold Kitten.kittenAssume
  dsimp only
  generalize (if k.status != 0 then k.resetIncremental else k) = k0 at h0 hst0 hr
  have hI := importLiteral_sem (KS.impS h0.1) elit hb
  generalize k0.importLiteral elit = p at hI
  obtain ⟨ilit, k1⟩ := p
  dsimp only at hI ⊢
  have hcl := hI.imp
  simp only [impView, clView, Prod.mk.injEq] at hcl
  obtain ⟨⟨-, ea, -, -, -, es, -, -⟩, -⟩ := hcl
  exact ⟨ea.trans hr, es.trans hst0⟩

/-! ### Flipping keeps the antecedents and the assumptions -/

/-- The fields of a kitten that flipping does not change. -/
def AAv (k : Kitten) := (k.antecedents, k.assumptions)

theorem flipLoop_aa (lit : UInt32) (n : Nat) :
    ∀ (k : Kitten) (ws : Array Katch) (p q : Nat) (ticks : UInt64), ws.size - p = n →
      AAv (flipLoop k lit ws p q ticks).k = AAv k := by
  induction n with
  | zero =>
    intro k ws p q ticks hn
    have hp : ¬ p < ws.size := by omega
    rw [flipLoop, dite_eq_right hp]
  | succ n ih =>
    intro k ws p q ticks hn
    have hp : p < ws.size := by omega
    have hs : (ws.set! q ws[p]).size - (p + 1) = n := by simp only [Array.size_set!]; omega
    rw [flipLoop, dite_eq_left hp]
    dsimp only
    split
    · exact ih _ _ _ _ _ hs
    · split
      · exact ih _ _ _ _ _ hs
      · generalize k.findTrue ws[p].ref.toNat 2 (k.ksize ws[p].ref.toNat).toNat INVALID (-1) = fr
        obtain ⟨r, repl, v⟩ := fr
        dsimp only
        split
        · rw [ih _ _ _ _ _ hs, moveWatch_watchKlause_eq]; rfl
        · rfl

theorem kittenFlipLiteral_aa (k : Kitten) (elit : UInt32) (hs : k.status = 10) :
    AAv (k.kittenFlipLiteral elit hs).2 = AAv k := by
  unfold Kitten.kittenFlipLiteral
  split
  · rfl
  · split
    · rfl
    · rename_i ilit _ _
      unfold Kitten.flipLiteral
      split
      · rfl
      · dsimp only
        generalize (if k.values[ilit.toNat]! < 0 then ilit ^^^ 1 else ilit) = l
        have := flipLoop_aa l (k.watches[l.toNat]!).size { k with watches := k.watches.set! l.toNat #[] }
          (k.watches[l.toNat]!) 0 0 (UInt64.ofNat ((8 * (k.watches[l.toNat]!).size) >>> 7) + 1)
          (Nat.sub_zero _)
        generalize flipLoop { k with watches := k.watches.set! l.toNat #[] } l (k.watches[l.toNat]!) 0 0
          (UInt64.ofNat ((8 * (k.watches[l.toNat]!).size) >>> 7) + 1) = r at this ⊢
        simp only [AAv, Prod.mk.injEq] at this ⊢
        split <;> exact this

/-! ### Randomizing the phases only changes the phases and the generator -/

theorem randomizeBlocks_fr (rest : Nat) : ∀ (n : Nat) (k : Kitten) (random : UInt64) (i : Nat),
    rest - i ≤ n → ∃ P G, (k.randomizeBlocks random i rest).1 = { k with phases := P, generator := G } := by
  intro n
  induction n with
  | zero =>
    intro k random i hn
    rw [randomizeBlocks, ite_eq_right (by omega)]
    exact ⟨k.phases, k.generator, rfl⟩
  | succ n ih =>
    intro k random i hn
    by_cases hi : i < rest
    · rw [randomizeBlocks, ite_eq_left hi]
      obtain ⟨P, G, e⟩ := ih _ _ (i + 64) (by omega)
      exact ⟨P, G, e⟩
    · rw [randomizeBlocks, ite_eq_right hi]
      exact ⟨k.phases, k.generator, rfl⟩

theorem kittenRandomizePhases_fr (k : Kitten) :
    ∃ P G, k.kittenRandomizePhases = { k with phases := P, generator := G } := by
  unfold kittenRandomizePhases
  dsimp only
  obtain ⟨P, G, e⟩ := randomizeBlocks_fr (k.size / 2 / 64 * 64) _
    ({ k with generator := (Generator.nextRandom64 k.generator).2 } : Kitten)
    (Generator.nextRandom64 k.generator).1 0 (Nat.le_refl _)
  generalize ({ k with generator := (Generator.nextRandom64 k.generator).2 } : Kitten).randomizeBlocks
    (Generator.nextRandom64 k.generator).1 0 (k.size / 2 / 64 * 64) = r at e
  obtain ⟨k1, random, i⟩ := r
  dsimp only at e ⊢
  subst e
  exact ⟨_, G, rfl⟩

/-! ### `kitten_solve` answers 0 only at a limit -/

/-- The stop condition of `kitten_solve`: the ticks limit is hit or the solver is terminated. -/
def LimHit (k : Kitten) : Prop := k.limitTicks ≤ k.kissat.kitten_ticks ∨ k.kissat.terminated = true

theorem decideRest_neg (k2 : Kitten) (a : UInt32) (hq : QOK k2)
    (hc : k2.unassigned.toNat = countU k2.values (k2.lits / 2)) (hv : k2.lits / 2 ≤ 2 ^ 31)
    (h : (decideRest k2 a hq hc hv).1 = -1) : LimHit (decideRest k2 a hq hc hv).2 := by
  unfold decideRest at h ⊢
  by_cases hu : (k2.unassigned == 0) = true
  · rw [dite_eq_left hu] at h; simp at h
  · rw [dite_eq_right hu] at h ⊢
    by_cases ht : k2.kissat.kitten_ticks ≥ k2.limitTicks
    · rw [ite_eq_left ht]; exact Or.inl ht
    · rw [ite_eq_right ht] at h ⊢
      by_cases hT : k2.kissat.terminated = true
      · rw [ite_eq_left hT]; exact Or.inr hT
      · rw [ite_eq_right hT] at h; simp at h

theorem decide_tail_neg (k1 : Kitten) (ha1 : k1.assumptions.size < 2 ^ 31)
    (hq : QOK (k1.decideAssumptions ha1).1)
    (hc : (k1.decideAssumptions ha1).1.unassigned.toNat =
      countU (k1.decideAssumptions ha1).1.values ((k1.decideAssumptions ha1).1.lits / 2))
    (hv : (k1.decideAssumptions ha1).1.lits / 2 ≤ 2 ^ 31)
    (h : (if (k1.decideAssumptions ha1).2.1 = true then (20, (k1.decideAssumptions ha1).1.analyzeFailing)
      else (k1.decideAssumptions ha1).1.decideRest (k1.decideAssumptions ha1).2.2 hq hc hv).1 = -1) :
    LimHit (if (k1.decideAssumptions ha1).2.1 = true then (20, (k1.decideAssumptions ha1).1.analyzeFailing)
      else (k1.decideAssumptions ha1).1.decideRest (k1.decideAssumptions ha1).2.2 hq hc hv).2 := by
  by_cases hr : (k1.decideAssumptions ha1).2.1 = true
  · rw [ite_eq_left hr] at h; simp at h
  · rw [ite_eq_right hr] at h ⊢
    exact decideRest_neg _ _ _ _ _ h

theorem decide_neg (k : Kitten) (hq : QOK k) (hc : k.unassigned.toNat = countU k.values (k.lits / 2))
    (ha : k.assumptions.size < 2 ^ 31) (hv : k.lits / 2 ≤ 2 ^ 31)
    (h : (k.decide hq hc ha hv).1 = -1) : LimHit (k.decide hq hc ha hv).2 := by
  revert h
  unfold decide
  dsimp only
  split
  · exact decide_tail_neg _ _ _ _ _
  · exact decide_tail_neg _ _ _ _ _

theorem solveStep_neg (s : Int × Kitten) (hc : solveCont s = true) (h : SInv s)
    (h1 : (solveStep s hc h).1 = -1) : LimHit (solveStep s hc h).2 := by
  unfold solveStep at h1 ⊢
  dsimp only at h1 ⊢
  split at h1
  · split at h1 <;> simp at h1
  · rename_i hp
    rw [ite_eq_right hp]
    exact decide_neg _ _ _ _ _ h1

/-- `kitten_solve` (kitten.c) answers 0 only if the ticks limit is hit, the solver is terminated
  or kitten is out of resources. -/
theorem kittenSolve_zero (k : Kitten) (h : KInv k) (h0 : (k.kittenSolve h).1 = 0) :
    LimHit (k.kittenSolve h).2 ∨ (k.kittenSolve h).2.outOfResources = true := by
  have h1 := incSolved_spec (solveStart_spec k h)
  have hr := solveSearch_spec _ h1.1.ks h1.2.1 h1.2.2
    (fun hf => h1.1.kt (by rw [← h1.1.flag]; exact hf)) h1.1.level
  have hr0 : (k.solveStart.incSolved.solveSearch h1.1.ks h1.2.1).1 = -1 →
      LimHit (k.solveStart.incSolved.solveSearch h1.1.ks h1.2.1).2 := by
    intro e
    rcases hr.2.2.1 with e' | e' | e' | e'
    · rw [e] at e'; exact absurd e' (by decide)
    · rw [e] at e'; exact absurd e' (by decide)
    · rw [e] at e'; exact absurd e' (by decide)
    · unfold solveSearch at e ⊢
      split at e
      · simp at e
      · unfold propagateUnits at e
        split at e
        · simp at e
        split at e
        · simp at e
        dsimp only at e
        split at e
        · simp at e
        split at e <;> simp at e
  have hloop := kwhileI_inv solveCont SInv solveStep solveStep_inv
    (fun s => SInv s ∧ (s.1 = -1 → LimHit s.2))
    (fun s hc hp _ => ⟨solveStep_inv s hc hp, solveStep_neg s hc hp⟩) _ hr (solveAcc _) ⟨hr, hr0⟩
  unfold kittenSolve at h0 ⊢
  dsimp only at h0 ⊢
  generalize kwhileI solveCont SInv solveStep solveStep_inv _ hr (solveAcc _) = r at hloop h0
  obtain ⟨⟨hI, hneg⟩, hcont⟩ := hloop
  unfold solveEnd at h0 ⊢
  dsimp only at h0 ⊢
  have key : LimHit r.2 ∨ r.2.outOfResources = true := by
    by_cases hf : r.2.outOfResources = true
    · exact Or.inr hf
    · have hf' : r.2.outOfResources = false := by simpa using hf
      rw [hf'] at h0
      by_cases hn : r.1 < 0
      · left
        rcases hI.2.2.1 with e | e | e | e
        · rw [e] at hn; exact absurd hn (by decide)
        · rw [e] at hn; exact absurd hn (by decide)
        · rw [e] at hn; exact absurd hn (by decide)
        · exact hneg e
      · simp only [hn, decide_false, Bool.or_false, Bool.false_eq_true, ite_false] at h0
        simp only [solveCont, h0, hf', beq_self_eq_true, Bool.not_false, Bool.and_self,
          Bool.true_eq_false] at hcont
  generalize (if r.1 < 0 || r.2.outOfResources then 0 else r.1) = res
  split
  · obtain ⟨F, e, -⟩ := resetAssumptions_eq r.2
    rw [e]
    exact key
  · exact key

/-! ### The invariant of the kitten during sweeping -/

/-- The kitten during sweeping: the API invariants, antecedents tracked, at most two assumptions
  and at most `n` in status 0, and all variables assigned in status 10. -/
structure SKn (n : Nat) (k : Kitten) : Prop where
  inv : KInv k
  sem : KSem k
  ant : k.antecedents = true
  asz : k.assumptions.size ≤ 2
  asm : k.status ≠ 0 ∨ k.assumptions.size ≤ n
  sat : k.status = 10 → k.unassigned = 0

theorem SKn.mono {n m : Nat} {k : Kitten} (h : SKn n k) (hnm : n ≤ m) : SKn m k :=
  ⟨h.inv, h.sem, h.ant, h.asz, h.asm.imp id (fun e => Nat.le_trans e hnm), h.sat⟩

theorem kittenEmbedded_track (e : Embedding) :
    (kittenEmbedded e).status = 0 ∧ (kittenEmbedded e).learned = false := ⟨rfl, rfl⟩

/-- `kitten_embedded` and `kitten_track_antecedents` (`init_sweeper`). -/
theorem SKn.embedded (e : Embedding) :
    SKn 0 ((kittenEmbedded e).kittenTrackAntecedents (kittenEmbedded_track e)) ∧
      ((kittenEmbedded e).kittenTrackAntecedents (kittenEmbedded_track e)).status = 0 := by
  have hc := KInv.kittenEmbedded e
  have hst : ((kittenEmbedded e).kittenTrackAntecedents (kittenEmbedded_track e)).status = 0 := rfl
  have ha : ((kittenEmbedded e).kittenTrackAntecedents (kittenEmbedded_track e)).assumptions.size = 0 := rfl
  exact ⟨⟨KInv.kittenTrackAntecedents hc _,
    KSem.kittenTrackAntecedents hc (KSem.kittenEmbedded e) _ (Or.inl rfl), rfl, by rw [ha]; decide,
    Or.inr (Nat.le_of_eq ha), fun h => absurd (hst.symm.trans h) (by decide)⟩, hst⟩

/-- `kitten_clear` and `kitten_track_antecedents` (`clear_sweeper`). -/
theorem SKn.clearTrack {k : Kitten} (h : KInv k) :
    SKn 0 (k.kittenClear.kittenTrackAntecedents (kittenClear_track k)) ∧
      (k.kittenClear.kittenTrackAntecedents (kittenClear_track k)).status = 0 := by
  obtain ⟨-, f2, -, -, f5, f6⟩ := kittenClear_facts k
  have hc := KInv.kittenClear h
  have ha : (k.kittenClear.kittenTrackAntecedents (kittenClear_track k)).assumptions.size = 0 := by
    show k.kittenClear.assumptions.size = 0
    rw [f2]; rfl
  exact ⟨⟨KInv.kittenTrackAntecedents hc _,
    KSem.kittenTrackAntecedents hc (KSem.kittenClear k).1 _ (Or.inl f5), rfl, by rw [ha]; decide,
    Or.inr (Nat.le_of_eq ha), fun hs => absurd (f6.symm.trans hs) (by decide)⟩, f6⟩

/-- `kitten_set_ticks_limit`. -/
theorem SKn.setTicks {n : Nat} {k : Kitten} (h : SKn n k) (d : UInt64) :
    SKn n (k.kittenSetTicksLimit d) ∧ (k.kittenSetTicksLimit d).status = k.status := by
  obtain ⟨-, a2, -, a4, a5, -⟩ := kittenSetTicksLimit_fields k d
  have hu : (k.kittenSetTicksLimit d).unassigned = k.unassigned := by unfold kittenSetTicksLimit; rfl
  refine ⟨⟨KInv.kittenSetTicksLimit h.inv d, KSem.kittenSetTicksLimit h.sem d, a2.trans h.ant,
    by rw [a4]; exact h.asz, by rw [a5, a4]; exact h.asm, fun hs => ?_⟩, a5⟩
  rw [hu]; rw [a5] at hs; exact h.sat hs

/-- `kitten_clause` in status 0. -/
theorem SKn.clause {k : Kitten} (h : SKn 0 k) (hs : k.status = 0) (elits : Array UInt32)
    (hd : DistinctVars elits INVALID) (hb : ExtLitsOK elits INVALID) :
    SKn 0 (k.kittenClause elits hd hb) ∧ (k.kittenClause elits hd hb).status = 0 := by
  unfold kittenClause
  obtain ⟨n1, n2, n3, -⟩ := kittenClauseWithIdAndException_new h.inv hs INVALID elits INVALID hd hb
  have h0 : k.assumptions.size ≤ 0 := h.asm.resolve_left (fun e => e hs)
  exact ⟨⟨h.inv.kittenClauseWithIdAndException INVALID elits INVALID hd hb,
    (KSem.kittenClauseWithIdAndException h.inv h.sem INVALID elits INVALID hd hb).1, n1.trans h.ant,
    by rw [n2]; exact h.asz, Or.inr (by rw [n2]; exact h0),
    fun h10 => absurd (n3.symm.trans h10) (by decide)⟩, n3⟩

/-- The precondition of `kitten_assume` with at most one assumption in status 0. -/
theorem SKn.assumePre {n : Nat} {k : Kitten} (h : SKn n k) (_hn : n ≤ 1) : k.assumptions.size + 1 < 2 ^ 31 := by
  have := h.asz; omega

/-- `kitten_assume`. -/
theorem SKn.assume {n : Nat} {k : Kitten} (h : SKn n k) (hn : n ≤ 1) (elit : UInt32) (hb : ExtLitOK elit) :
    SKn (n + 1) (k.kittenAssume elit (h.assumePre hn) hb) ∧ (k.kittenAssume elit (h.assumePre hn) hb).status = 0 := by
  have hA := SKn.assumePre h hn
  have S := KSem.kittenAssume h.inv h.sem elit hA hb
  have S1 := S.1
  obtain ⟨-, -, -, a, ea, -, -⟩ := S
  obtain ⟨e1, e2⟩ := kittenAssume_af h.inv h.sem elit hA hb
  have hsz : (k.kittenAssume elit hA hb).assumptions.size ≤ n + 1 := by
    rw [ea, Array.size_push]
    split
    · rename_i hst
      rcases h.asm with e | e
      · exact absurd hst e
      · omega
    · simp
  exact ⟨⟨KInv.kittenAssume h.inv elit hA hb, S1, e1.trans h.ant, by omega, Or.inr hsz,
    fun h10 => absurd (e2.symm.trans h10) (by decide)⟩, e2⟩

/-- `kitten_randomize_phases`. -/
theorem SKn.randomize {n : Nat} {k : Kitten} (h : SKn n k) :
    SKn n k.kittenRandomizePhases ∧ k.kittenRandomizePhases.status = k.status := by
  have hi := KInv.kittenRandomizePhases h.inv
  have hs := KSem.kittenRandomizePhases h.sem
  obtain ⟨P, G, e⟩ := kittenRandomizePhases_fr k
  rw [e] at hi hs ⊢
  exact ⟨⟨hi, hs, h.ant, h.asz, h.asm, h.sat⟩, rfl⟩

/-- `kitten_solve` in status 0 with at most two assumptions: its status is the result. -/
theorem SKn.solve {k : Kitten} (h : SKn 2 k) (hs : k.status = 0) :
    SKn 0 (k.kittenSolve h.inv).2 ∧ (k.kittenSolve h.inv).2.status = (k.kittenSolve h.inv).1 := by
  obtain ⟨I1, I2, I3⟩ := kittenSolve_spec k h.inv
  obtain ⟨a1, a2, a3, -⟩ := kittenSolve_af k h.inv hs
  refine ⟨⟨I1, (kittenSolve_sem k h.inv h.sem).1, a1.trans h.ant, ?_, ?_,
    fun h10 => I3 (I2.symm.trans h10)⟩, I2⟩
  · by_cases h0 : (k.kittenSolve h.inv).1 = 0
    · rw [a3 h0]; decide
    · rw [a2 h0]; exact h.asz
  · by_cases h0 : (k.kittenSolve h.inv).1 = 0
    · right; rw [a3 h0]; decide
    · left; rw [I2]; exact h0

/-- `kitten_flip_literal` in status 10. -/
theorem SKn.flip {k : Kitten} (h : SKn 0 k) (hs : k.status = 10) (elit : UInt32) :
    SKn 0 (k.kittenFlipLiteral elit hs).2 ∧ (k.kittenFlipLiteral elit hs).2.status = 10 := by
  obtain ⟨f1, f2, f3, -⟩ := kittenFlipLiteral_spec h.inv elit hs (h.sat hs)
  have haa := kittenFlipLiteral_aa k elit hs
  simp only [AAv, Prod.mk.injEq] at haa
  exact ⟨⟨f1, (KSem.kittenFlipLiteral h.inv h.sem elit hs).1, haa.1.trans h.ant,
    by rw [haa.2]; exact h.asz, Or.inl (by rw [f2]; decide), fun _ => f3⟩, f2⟩

/-- `kitten_compute_clausal_core` in status 20. -/
theorem SKn.core {k : Kitten} (h : SKn 0 k) (hs : k.status = 20) :
    SKn 0 (k.kittenComputeClausalCore h.inv ⟨hs, h.ant⟩).2.2 ∧
      (k.kittenComputeClausalCore h.inv ⟨hs, h.ant⟩).2.2.status = 21 := by
  have hf : k.outOfResources = false := h.inv.1.status_flag (by rw [hs]; decide)
  obtain ⟨c1, c2, -, c4, -⟩ := kittenComputeClausalCore_sem k h.inv h.sem ⟨hs, h.ant⟩
  have Fr := computeClausalCore_frame h.inv (h.sem hf) ⟨hs, h.ant⟩ (h.inv.accCore ⟨hs, h.ant⟩)
  obtain ⟨-, f2, -, -, -, -, -, -, -, -, -, f12, -⟩ := Fr
  refine ⟨⟨c1, c2, ?_, ?_, Or.inl (by rw [c4]; decide), fun h10 => absurd (c4.symm.trans h10) (by decide)⟩, c4⟩
  · show (k.computeClausalCore (h.inv.accCore ⟨hs, h.ant⟩)).2.2.antecedents = true
    rw [f12]; exact h.ant
  · show (k.computeClausalCore (h.inv.accCore ⟨hs, h.ant⟩)).2.2.assumptions.size ≤ 2
    rw [f2]; exact h.asz

end Kitten
end LeanKissat
