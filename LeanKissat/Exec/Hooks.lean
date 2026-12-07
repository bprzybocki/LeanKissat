import LeanKissat.Exec.Progress
import LeanKissat.Proofs.Main
import LeanKissat.Util.RandomPeriod

/-!
# The erased hypotheses of the search procedures

The decision heuristics, the warm-up and rephasing take erased hypotheses (`DecPre`,
`WarmKeep`, `RephaseHooks`) instead of runtime checks or fuel. They are proved here for the
states of the search loop (`LoopInv`), which gives the procedures of `kissat_search`
(`procedures`).
* `RandomPre`: an active unassigned variable exists (`ActF`, C's `solver->unassigned`), and
  the generator has full period (`nextRandom32_hits_every_draw`), so a future draw hits it.
* `WalkPre`: the queue links the active variables back to `DISCONNECT` (`QL`), whose literal
  has value 0 (out of range).
-/

namespace LeanKissat
namespace Solver

/-! ### `WarmKeep`: warm-up decisions and propagations keep `warming` and `stable` -/

/-- The fields read by the warm-up loop. -/
def WKey (s : Solver) := (s.warming, s.stable)

theorem markFixedLiteral_wk (s : Solver) (lit : Lit) : WKey (s.markFixedLiteral lit) = WKey s := by
  have h : ∀ (t : Solver) (idx : UInt32), WKey (t.deactivateVariable idx) = WKey t := by
    intro t idx; unfold deactivateVariable; dsimp only; split <;> rfl
  exact h (s.setVarFlag (IDX lit) VarFlags.fixed true) (IDX lit)

theorem propLoop_wk (ignore : Option Ref) (beyond probing jump : Bool) (level : UInt32) (notLit : Lit) :
    ∀ (ws : WVec) (p q : Nat) (a : Asg) (arena : Arena) (delayed : U32Vec) (s : Solver) (ticks : UInt64)
      (res : Option CRef),
    WKey (propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res).s = WKey s := by
  intro ws p q a arena delayed s ticks res
  fun_induction propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res
  all_goals first
    | rfl
    | (rename_i ih; rw [ih]; done)
    | (rename_i ih; rw [ih]; rfl)
    | (rename_i ih; rw [ih]; dsimp (config := {zetaDelta := true}) only; split <;> simp only [markFixedLiteral_wk])

theorem propagateLiteral_wk (s : Solver) (ig : Option Ref) (b : Bool) (lit : Lit) :
    WKey (s.propagateLiteral ig b lit).1 = WKey s := by
  unfold propagateLiteral
  dsimp only
  exact propLoop_wk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem propagateBeyondLoop_wk (bound : Nat) : ∀ (s : Solver) (i : Nat),
    WKey (propagateBeyondLoop bound s i).1 = WKey s := by
  intro s i
  fun_induction propagateBeyondLoop bound s i with
  | case1 s i h lit s' res hp ih => rw [ih, ← propagateLiteral_wk s none true lit, hp]
  | case2 s i h => rfl

theorem propagateBeyondConflicts_wk (s : Solver) : WKey s.propagateBeyondConflicts = WKey s := by
  unfold propagateBeyondConflicts
  dsimp only
  exact propagateBeyondLoop_wk _ _ _

theorem conflictsPlus_wk (s : Solver) (d : UInt64) : WKey (s.conflictsPlus d).2 = WKey s := by
  unfold conflictsPlus; dsimp only; split <;> rfl

theorem startRandomSequence_wk (s : Solver) : WKey s.startRandomSequence = WKey s := by
  unfold startRandomSequence
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  dsimp only
  split
  · rfl
  · exact conflictsPlus_wk _ _

theorem largestScoreLoop_wk (s : Solver) : WKey s.largestScoreLoop.2 = WKey s := by
  rw [largestScoreLoop_eq]; rfl

theorem nextDecisionVariable_wk (s : Solver) (h : DecPre s) : WKey (s.nextDecisionVariable h).2 = WKey s :=
  nextDecisionVariable_key WKey (fun _ _ => rfl) startRandomSequence_wk largestScoreLoop_wk (fun _ _ => rfl) s h

theorem assign_wk (s : Solver) (probing : Bool) (k : UInt32) (b : Bool) (lit : Lit) (r : UInt32) :
    WKey (s.assign probing k b lit r) = WKey s := by
  unfold assign; dsimp only
  split
  · exact markFixedLiteral_wk s lit
  · rfl

theorem decide_wk (s : Solver) (h : DecPre s) : WKey (s.decide h) = WKey s := by
  rw [decide_eq]
  have h1 : WKey (s.decideStart.nextDecisionVariable (decPre_decideStart h)).2 = WKey s := by
    rw [nextDecisionVariable_wk]; unfold decideStart; split <;> rfl
  generalize s.decideStart.nextDecisionVariable (decPre_decideStart h) = R at h1
  obtain ⟨idx, u⟩ := R
  dsimp only at h1 ⊢
  unfold decideOn
  split
  · exact h1
  · dsimp only; unfold assignDecision; rw [assign_wk]; exact h1

theorem warmKeep : WarmKeep := fun s h => by
  have e := (propagateBeyondConflicts_wk (s.decide h)).trans (decide_wk s h)
  simp only [WKey, Prod.mk.injEq] at e
  exact e

/-- The hooks of `kissat_rephase`. -/
theorem rephaseHooks : RephaseHooks := ⟨warmKeep, fun s => (TKey.fields (bpft_tk s)).2.1⟩

/-! ### `DecPre` on the states of the search loop -/

/-- A list linked through `link` ends in `DISCONNECT`. -/
theorem Linked.reach {link : U32Vec} : ∀ {x : UInt32} {L : List UInt32}, Queue.Linked link x L →
    ∃ n, Queue.prevIter link n x = DISCONNECT
  | _, [], h => ⟨0, h⟩
  | _, _ :: _, ⟨h1, _, h3⟩ => by
    obtain ⟨n, hn⟩ := Linked.reach h3
    subst h1
    exact ⟨n + 1, (repeat_succ_start (fun y : UInt32 => link.get! y.toNat) n _).trans hn⟩

/-- The walk of `last_enqueued_unassigned_variable` reaches `DISCONNECT` at the latest. -/
theorem walkPre_of_ql {A : Nat → Bool} {n : Nat} {q : Queue} (h : Queue.QL A n q) (values : ByteArray)
    (hv : values.get! (LIT DISCONNECT).toNat = 0) (hs : values.get! (LIT q.searchIdx).toNat != 0) :
    Queue.WalkPre q.prev values (q.prev.get! q.searchIdx.toNat) := by
  obtain ⟨L, hL, hsr⟩ := h
  rcases hsr with e | hm
  · rw [e, hv] at hs; exact absurd hs (by decide)
  · obtain ⟨P, Q, hPQ⟩ := List.append_of_mem (List.mem_reverse.mpr hm)
    have hb := hL.bwd
    rw [hPQ] at hb
    obtain ⟨k, hk⟩ := Linked.reach (Queue.Linked.after P hb)
    exact ⟨k, by rw [hk]; exact hv⟩

/-- With an active unassigned variable, a future draw of the generator hits one. -/
theorem randomPre_of_exists {s : Solver} (hsm : s.vars.toNat < 2 ^ 31)
    (he : ∃ v, v < s.vars.toNat ∧ actF s.flags v = true ∧ asgF s.asg v = false) : s.RandomPre := by
  obtain ⟨v, hv, h1, h2⟩ := he
  have hvn : (UInt32.ofNat v).toNat = v := by simp; omega
  obtain ⟨k, -, hk⟩ := nextRandom32_hits_every_draw s.vars (UInt32.ofNat v)
    (by rw [UInt32.lt_iff_toNat_lt, hvn]; exact hv) s.random
  have hrep : Nat.repeat rngStep k s.random = Nat.repeat lcgStep k s.random := rfl
  have hd : drawIdx s.vars (Nat.repeat rngStep k s.random) = UInt32.ofNat v := by
    unfold drawIdx; rw [hrep]; exact hk
  refine ⟨k, ?_⟩
  unfold GoodDraw
  rw [hd]
  refine ⟨by rw [hvn]; exact h1, ?_⟩
  rw [LIT_toNat' _ (by omega), hvn]
  simpa [asgF] using h2

theorem randomPre_of {s : Solver} (hA : ActF s.flags s.asg s.vars.toNat) (hu : s.asg.unassigned ≠ 0)
    (hsm : s.vars.toNat < 2 ^ 31) : s.RandomPre :=
  randomPre_of_exists hsm (hA.exists_active hu)

/-- The decision heuristics' hypotheses hold in the search loop with unassigned variables. -/
theorem decPreLoop (s : Solver) (h : LoopInv s) (hu : s.asg.unassigned ≠ 0) : DecPre s := by
  obtain ⟨⟨Φ, hS⟩, _, _⟩ := h
  exact ⟨fun _ => randomPre_of hS.act.core hu (by have := hS.inv.ws.varsBound; omega),
    fun _ hs => walkPre_of_ql hS.act.dec.ql s.asg.values (values_disconnect hS.inv) hs⟩

/-- The procedures scheduled by `kissat_search`. -/
def procedures : Procedures LoopInv := mkProcedures rephaseHooks decPreLoop

end Solver
end LeanKissat
