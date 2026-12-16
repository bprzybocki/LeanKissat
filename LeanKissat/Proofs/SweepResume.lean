import LeanKissat.Proofs.FactorSpec
import LeanKissat.Proofs.SortElev
import LeanKissat.Proofs.ElimResumeInv
import LeanKissat.Search.Sweep

/-!
# The end of sweeping: `release_sweeper` and the final propagation

At the end of `kissat_sweep` the solver is in dense mode at the root, with the units found by
sweeping on the trail and propagated over the connected clauses. `release_sweeper` gives the
counters of the kitten back to the solver and resumes sparse mode
(`kissat_resume_sparse_mode (solver, false, 0)`): the large watches are flushed, the large clauses
are watched again (`kissat_watch_large_clauses`, which sorts their literals) and the whole trail is
propagated. Then `kissat_sweep` propagates the trail once more (`kissat_probing_propagate`).

Every live irredundant clause has a true literal or two non-false literals (the units are
propagated), and the first two literals of a redundant clause are not false at the start of
sweeping unless the clause is satisfied (`RGood`); sorting the literals at the root keeps a false
first or second literal only if it was one of the first two literals before (`sort.c` never
prefers a false literal to another one at the same level). So the rewatched state is a search state
with the propagation position reset.

`watchLargeClauses_root0` adds the first literal to the tie property of `sort.c` at the root
(`WLI` has the one of the second literal), `resumeS_inv` is the search invariant of the rewatched
state and `sweepResume_core` follows the two propagations.
-/

namespace LeanKissat

/-- `kissat_sort_literals` when every false literal has level `0`: the first literal is the one
  before sorting or not false. -/
theorem sortLiterals_root0 (values : ByteArray) (level trail : UInt32 → UInt32) (lits : U32Vec) (off size : Nat)
    (h2 : 2 ≤ size) (hsz : off + size ≤ lits.size)
    (hlev : ∀ b ∈ seg lits off size, vNeg (values.get! b.toNat) = true → level (IDX b) = 0) :
    (sortLiterals values level trail lits off size).get! off = lits.get! off ∨
    vNeg (values.get! ((sortLiterals values level trail lits off size).get! off).toNat) = false := by
  have hpos : ∀ j, j < size → vNeg (values.get! (lits.get! (off + j)).toNat) = true →
      level (IDX (lits.get! (off + j))) = 0 := by
    intro j hj hn
    apply hlev _ _ hn
    have : j < (seg lits off size).length := by rw [seg_length]; exact hj
    rw [← seg_getElem lits off size j this]; exact List.getElem_mem this
  have a1s := (sortTwo_spec values level lits off size h2 hsz).1
  rw [sortLiterals_eq values level trail lits off size h2 hsz,
    (elevate_spec values level trail _ off size (by rw [a1s]; exact hsz)).2.1 off (by omega)]
  unfold sortTwo
  have a1 := (moveSmallest_spec values level false lits off 0 size (by omega) hsz).1
  obtain ⟨m1, _⟩ := moveSmallest_root values level false lits off 0 size (by omega) hsz hpos
  generalize moveSmallestLiteralToFront values level false lits off 0 size = R at a1 m1 ⊢
  obtain ⟨u, l1⟩ := R
  dsimp only at a1 m1 ⊢
  rw [Nat.add_zero] at m1
  split
  · obtain ⟨-, b2, -⟩ := moveSmallest_spec values level (!vNeg u) l1 off 1 size (by omega) (by omega)
    rw [b2 off (by omega)]; exact m1
  · exact m1

namespace Solver
open _root_.LeanKissat.Arena

/-- Rewatching a clause whose false literals all have level `0`: the first literal is the one
  before or not false. -/
theorem rwArena_root0 (s : Solver) (ref : Ref) (h2 : 2 ≤ (s.arena.size ref).toNat)
    (hin : litPos ref 0 + (s.arena.size ref).toNat ≤ s.arena.words.size)
    (hlev : ∀ x ∈ s.arena.litsL ref, vNeg (s.asg.values.get! x.toNat) = true → s.asg.aLevel.get! (IDX x).toNat = 0) :
    (s.rwArena ref).lit ref 0 = s.arena.lit ref 0 ∨
    vNeg (s.asg.values.get! ((s.rwArena ref).lit ref 0).toNat) = false := by
  have hl0 : (s.rwArena ref).lit ref 0 = (s.rwWords ref).get! (litPos ref 0) := by
    unfold Arena.lit
    show ((s.rwWords ref).set! (4 * ref.toNat + 1) 2).get! _ = _
    rw [U32Vec.get!_set!, ite_eq_right (fun h => by unfold litPos base at h; omega)]
  have e0 : s.arena.lit ref 0 = s.arena.words.get! (litPos ref 0) := rfl
  rw [hl0, e0]
  have hseg0 : s.arena.litsL ref = seg s.arena.words (litPos ref 0) (s.arena.size ref).toNat := by
    unfold litsL seg; rfl
  exact sortLiterals_root0 _ _ _ _ _ _ h2 hin (fun b hb hn => hlev b (by rw [hseg0]; exact hb) hn)

/-- The first literal of every processed live clause of `watchLargeClauses` is the one before
  sorting or not false. -/
def WL0 (t s : Solver) (Dn : List Ref) : Prop :=
  ∀ n ∈ Dn, t.arena.garbage n = false →
    s.arena.lit n 0 = t.arena.lit n 0 ∨ vNeg (t.asg.values.get! (s.arena.lit n 0).toNat) = false

/-- One rewatched clause: the first literals of the clauses done before are kept. -/
theorem wl0_step {t : Solver} {s : Solver} {Dn M : List Ref} {ref : Ref}
    (hN : LayoutTo t.arena 0 t.arena.sizeWards (Dn ++ ref :: M))
    (h2 : ∀ n ∈ Dn ++ ref :: M, t.arena.garbage n = false → 2 ≤ (t.arena.size n).toNat) (hlay : t.arena.Layout)
    (hlev : ∀ x ∈ t.arena.litsL ref, vNeg (t.asg.values.get! x.toNat) = true →
      t.asg.aLevel.get! (IDX x).toNat = 0)
    (hg : t.arena.garbage ref = false) (hI : WLI t s Dn (ref :: M)) (h0 : WL0 t s Dn) :
    WL0 t (s.rewatchClause ref) (Dn ++ [ref]) := by
  have hasg : s.asg = t.asg := by have := congrArg Solver.asg hI.frame; exact this
  have href : ref ∈ Dn ++ ref :: M := by simp
  obtain ⟨b1, b2, b3⟩ := hN.mem_bounds ref href
  have hm4 := hlay.mult4
  have hbd := hlay.bound
  have hwf := wardsOfClause_fits (t.arena.size ref).toNat
  have hwm := wardsOfClause_mono (size_le_ext t.arena ref)
  have hreg := hI.todo ref (by simp)
  obtain ⟨-, -, e2, e3⟩ := clause_eq_of_eqOn (hreg.mono (Nat.le_refl _) (by omega)).symm
  replace e2 := e2.symm; replace e3 := e3.symm
  have h2r : 2 ≤ (s.arena.size ref).toNat := by rw [e2]; exact h2 ref href hg
  have hin : litPos ref 0 + (s.arena.size ref).toNat ≤ s.arena.words.size := by
    rw [e2, hI.wsize]; unfold litPos base; omega
  obtain ⟨-, r2, -⟩ := rwArena_spec s ref h2r hin
  have sA : (s.rewatchClause ref).arena = s.rwArena ref := by
    rw [rewatchClause_eq, (watchBlocking_fields _ _ _ _).1, (watchBlocking_fields _ _ _ _).1, (rwS_fields s ref).1]
  have hnd := hN.nodup
  have hrefD : ref ∉ Dn := by
    intro h; rw [List.nodup_append] at hnd; exact hnd.2.2 ref h ref (by simp) rfl
  intro n hn hgn
  rw [sA]
  rcases List.mem_append.mp hn with hn | hn
  · have hne : n ≠ ref := fun e => hrefD (e ▸ hn)
    have hw1 := wardsOfClause_pos (t.arena.ext n)
    have e : (s.rwArena ref).lit n 0 = s.arena.lit n 0 := by
      unfold Arena.lit
      apply r2 _ (by unfold litPos base; omega)
      rw [e2]
      rcases hN.disjoint n (by simp [hn]) ref href hne with h | h <;> unfold litPos base <;> omega
    rw [e]; exact h0 n hn hgn
  · simp at hn; subst hn
    have hl0 : s.arena.lit n 0 = t.arena.lit n 0 := lit_eq_of_litsL_eq e3 (by omega)
    rw [← hl0, ← hasg]
    exact rwArena_root0 s n h2r hin (fun x hx hn' => by
      rw [hasg] at hn' ⊢; exact hlev x (by rw [← e3]; exact hx) hn')

/-- The loop of `watchLargeClauses` keeps `WL0`. -/
theorem wl0_fold {t : Solver} {N : List Ref} (hN : LayoutTo t.arena 0 t.arena.sizeWards N)
    (hval : ∀ n ∈ N, t.arena.garbage n = false → ∀ x ∈ t.arena.litsL n,
      x.toNat < t.watches.size ∧ x.toNat < 2 ^ 31)
    (h2 : ∀ n ∈ N, t.arena.garbage n = false → 2 ≤ (t.arena.size n).toNat) (hlay : t.arena.Layout)
    (hlev : ∀ n ∈ N, t.arena.garbage n = false → ∀ x ∈ t.arena.litsL n,
      vNeg (t.asg.values.get! x.toNat) = true → t.asg.aLevel.get! (IDX x).toNat = 0) :
    ∀ (M Dn : List Ref) (s : Solver), Dn ++ M = N → WLI t s Dn M → WL0 t s Dn → WL0 t (M.foldl wlStep s) N := by
  intro M
  induction M with
  | nil => intro Dn s e _ h; simp at e; subst e; exact h
  | cons ref M ih =>
    intro Dn s e hI h
    subst e
    simp only [List.foldl_cons]
    have hgeq : s.arena.garbage ref = t.arena.garbage ref := by
      have := wardsOfClause_mono (size_le_ext t.arena ref)
      obtain ⟨e0, _, _, _⟩ := clause_eq_of_eqOn ((hI.todo ref (by simp)).mono (Nat.le_refl _) (by omega)).symm
      unfold garbage flag; rw [e0]
    unfold wlStep
    split
    · rename_i hg
      refine ih (Dn ++ [ref]) s (by simp) (wl_skip hN (by rw [← hgeq]; exact hg) hI) (fun n hn hgn => ?_)
      rcases List.mem_append.mp hn with hn | hn
      · exact h n hn hgn
      · simp at hn; subst hn; rw [← hgeq, hg] at hgn; exact absurd hgn (by simp)
    · rename_i hg
      have hg' : t.arena.garbage ref = false := by rw [← hgeq]; simpa using hg
      exact ih (Dn ++ [ref]) _ (by simp) (wl_step hN hval h2 hlay hg' hI)
        (wl0_step hN h2 hlay (hlev ref (by simp) hg') hg' hI h)

/-- `kissat_watch_large_clauses` when every false literal has level `0`: the first literal of every
  live clause is the one before sorting or not false. -/
theorem watchLargeClauses_root0 {t : Solver} (hlay : t.arena.Layout)
    (hval : ∀ n ∈ t.arena.chain 0 t.arena.sizeWards, t.arena.garbage n = false → ∀ x ∈ t.arena.litsL n,
      x.toNat < t.watches.size ∧ x.toNat < 2 ^ 31)
    (h2 : ∀ n ∈ t.arena.chain 0 t.arena.sizeWards, t.arena.garbage n = false → 2 ≤ (t.arena.size n).toNat)
    (hW : ∀ l, WordsOK (t.watchesOf l).data.toList)
    (hlev : ∀ n ∈ t.arena.chain 0 t.arena.sizeWards, t.arena.garbage n = false → ∀ x ∈ t.arena.litsL n,
      vNeg (t.asg.values.get! x.toNat) = true → t.asg.aLevel.get! (IDX x).toNat = 0) :
    WL0 t t.watchLargeClauses (t.arena.chain 0 t.arena.sizeWards) := by
  rw [watchLargeClauses_eq t hlay]
  have hN : LayoutTo t.arena 0 t.arena.sizeWards (t.arena.chain 0 t.arena.sizeWards) :=
    layoutFrom_iff.mp hlay.chain
  exact wl0_fold hN hval h2 hlay hlev _ [] t rfl ⟨rfl, fun _ _ _ _ _ => rfl, fun n hn => by simp at hn,
    fun n hn => by simp at hn, fun n hn => by simp at hn,
    fun l => ⟨[], by simp, fun e he => by simp at he, fun r => by simp [countRef]⟩, hW, rfl, rfl⟩
    (fun n hn => by simp at hn)

end Solver

namespace Solver

variable {Φ : (Nat → Bool) → Prop}

section Rewatch
open _root_.LeanKissat.Arena

/-- The first two literals after `kissat_watch_large_clauses` on a dense state at the root: each
  is not false or was one of the first two literals before (the first one only the first one). -/
theorem resumeW_root {S : Solver → Prop} {P : Nat} {t : Solver} (D : DI Φ S P false t) (hB : AllBinW t)
    (r : Ref) (hr : ({ ({ t with watching := true } : Solver).watchLargeClauses with propagate := 0 } : Solver).LiveRef r) :
    (¬ t.IsFalse (({ t with watching := true } : Solver).watchLargeClauses.arena.lit r 0) ∨
      ({ t with watching := true } : Solver).watchLargeClauses.arena.lit r 0 = t.arena.lit r 0) ∧
    (¬ t.IsFalse (({ t with watching := true } : Solver).watchLargeClauses.arena.lit r 1) ∨
      ({ t with watching := true } : Solver).watchLargeClauses.arena.lit r 1 = t.arena.lit r 0 ∨
      ({ t with watching := true } : Solver).watchLargeClauses.arena.lit r 1 = t.arena.lit r 1) := by
  have hWS0 := D.shd.inv.ws
  have hc : t.Core := core_congr (v := dsh t) rfl rfl D.shd.inv.core
  have hLv : (dsh t).LevelOK := D.shd.inv.levelOK
  have hWeq : ∀ l, (dsh t).watchesOf l = t.watchesOf l := fun l => by rw [dsh_watchesOf, binOnly_of_all _ (hB l)]
  have hlay := D.lay
  have hwsz : 2 * t.vars.toNat ≤ t.watches.size := by
    have := hWS0.watchesSize; simpa [dsh] using this
  have hvb : t.vars.toNat < 2 ^ 30 := hWS0.varsBound
  have hval : ∀ n ∈ t.arena.chain 0 t.arena.sizeWards, t.arena.garbage n = false → ∀ x ∈ t.arena.litsL n,
      x.toNat < t.watches.size ∧ x.toNat < 2 ^ 31 := by
    intro n hn hg x hx
    have := validLit_lt ((D.live n ⟨hn, hg⟩).2.2 x hx)
    constructor <;> omega
  have h2 : ∀ n ∈ t.arena.chain 0 t.arena.sizeWards, t.arena.garbage n = false → 2 ≤ (t.arena.size n).toNat :=
    fun n hn hg => by have := (D.live n ⟨hn, hg⟩).1; omega
  have hW : ∀ l, WordsOK (t.watchesOf l).data.toList := fun l => by rw [← hWeq]; exact hWS0.words l
  have hlv0 : ∀ x, t.IsFalse x → t.asg.aLevel.get! (IDX x).toNat = 0 := by
    intro x hx
    have hT : t.IsTrue (NOT x) := (hc.valCons (NOT x)).1.mpr (by rw [NOT_NOT]; exact hx)
    have h1 := hLv.trueLe _ hT
    have h0 : (dsh t).level = 0 := D.level
    rw [h0] at h1
    have h3 : t.lvl x = 0 := by rw [← hc.lvlVar x]; have : t.lvl (NOT x) ≤ 0 := h1; omega
    unfold lvl at h3
    exact UInt32.toNat_inj.mp (by rw [h3]; rfl)
  have hlev : ∀ n ∈ t.arena.chain 0 t.arena.sizeWards, t.arena.garbage n = false → ∀ x ∈ t.arena.litsL n,
      vNeg (t.asg.values.get! x.toNat) = true → t.asg.aLevel.get! (IDX x).toNat = 0 :=
    fun _ _ _ x _ hn => hlv0 x ((vNeg_value hc x).mp hn)
  have hlvT : ∀ x, t.IsTrue x → t.asg.aLevel.get! (IDX x).toNat = 0 := by
    intro x hT
    have h1 := hLv.trueLe _ hT
    have h0 : (dsh t).level = 0 := D.level
    rw [h0] at h1
    have h3 : t.lvl x = 0 := by have : t.lvl x ≤ 0 := h1; omega
    unfold lvl at h3
    exact UInt32.toNat_inj.mp (by rw [h3]; rfl)
  have hI : WLI ({ t with watching := true } : Solver) ({ t with watching := true } : Solver).watchLargeClauses
      (t.arena.chain 0 t.arena.sizeWards) [] :=
    watchLargeClauses_spec (t := ({ t with watching := true } : Solver)) hlay hval h2 hW
  have hL0 : WL0 ({ t with watching := true } : Solver) ({ t with watching := true } : Solver).watchLargeClauses
      (t.arena.chain 0 t.arena.sizeWards) :=
    watchLargeClauses_root0 (t := ({ t with watching := true } : Solver)) hlay hval h2 hW hlev
  generalize ({ t with watching := true } : Solver).watchLargeClauses = R at hI hL0 hr ⊢
  obtain ⟨-, A2, A3⟩ := WLI.arena (t := ({ t with watching := true } : Solver)) hI hlay
  have hrN : r ∈ t.arena.chain 0 t.arena.sizeWards := by
    have : r ∈ R.arena.chain 0 R.arena.sizeWards := hr.1
    rw [A2] at this; exact this
  have hgr : t.arena.garbage r = false := by rw [← (A3 r hrN).1]; exact hr.2
  obtain ⟨-, -, -, -, d5⟩ := hI.done r hrN hgr
  have h3r : 3 ≤ (t.arena.size r).toNat := (D.live r ⟨hrN, hgr⟩).1
  refine ⟨?_, ?_⟩
  · rcases hL0 r hrN hgr with e | e
    · exact Or.inr e
    · exact Or.inl (not_false_of_vNeg (u := t) e)
  · rcases d5 (by show 2 < (t.arena.size r).toNat; omega) (hlev r hrN hgr)
        (fun x _ hp => hlvT x ((vPos_value hc x).mp hp)) with e | e | e
    · exact Or.inl (not_false_of_vNeg (u := t) e)
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)

/-- The rewatched state of sweeping (propagation position reset) is a search state with fewer
  models than the binary view of the dense state: a satisfied clause has a true root-level literal,
  the watches of the other clauses are not false at the root without their negation on the trail. -/
theorem resumeS_inv {S : Solver → Prop} {P : Nat} {t T : Solver} (D : DI Φ S P false t)
    (hP : P = t.trailL.length) (hB : AllBinW t) (hmk : ∀ j, t.marks.get! j = 0) (hnv : NV t) (K : RKW t T)
    (hR : ∀ r, T.LiveRef r → (¬ t.IsFalse (T.arena.lit r 0) ∨ T.arena.lit r 0 = t.arena.lit r 0) ∧
      (¬ t.IsFalse (T.arena.lit r 1) ∨ T.arena.lit r 1 = t.arena.lit r 0 ∨ T.arena.lit r 1 = t.arena.lit r 1)) :
    SearchInv Φ T ∧ TRel (bv t) T := by
  have hY : SearchInv Φ { dsh t with propagate := 0 } := SearchInv.lowerProp D.shd D.level (Nat.zero_le _)
  have hc : t.Core := core_congr (v := dsh t) rfl rfl D.shd.inv.core
  have hWS0 := D.shd.inv.ws
  have hLv : (dsh t).LevelOK := D.shd.inv.levelOK
  have hWeq : ∀ l, (dsh t).watchesOf l = t.watchesOf l := fun l => by rw [dsh_watchesOf, binOnly_of_all _ (hB l)]
  have hEeq : ∀ l, (dsh t).entries l = t.entries l := fun l => by unfold entries; rw [hWeq]
  have hwsz : 2 * t.vars.toNat ≤ t.watches.size := by
    have := hWS0.watchesSize; simpa [dsh] using this
  have hm : T.marks = t.marks := by rw [K.shape]
  have hTa : T.asg = t.asg := by rw [K.shape]
  have hTv : T.vars = t.vars := by rw [K.shape]
  have hTp : T.propagate = 0 := by rw [K.shape]
  have hTf : T.frameTrail = t.frameTrail := by rw [K.shape]
  have hTfl : T.flags = t.flags := by rw [K.shape]
  have hTst : T.stats = t.stats := by rw [K.shape]
  have hIF : ∀ x, T.IsFalse x ↔ t.IsFalse x := fun x => by unfold IsFalse; rw [hTa]
  have hIT : ∀ x, T.IsTrue x ↔ t.IsTrue x := fun x => by unfold IsTrue; rw [hTa]
  have hTr : T.trailL = t.trailL := by unfold trailL; rw [hTa]
  have hS : T = { ({ dsh t with propagate := 0 } : Solver) with
      watches := T.watches, arena := T.arena, flags := T.flags, stats := T.stats, marks := T.marks } := by
    conv => lhs; rw [K.shape]
    rw [hm, hTfl, hTst]; rfl
  have hdl : ∀ l b r, WEntry.large b r ∉ t.entries l := fun l b r => by rw [← hEeq]; exact dsh_noLarge t l b r
  have hlv0 : ∀ x, t.IsTrue x → t.lvl x = 0 := fun x hx => by
    have := hLv.trueLe x hx
    have h0 : (dsh t).level = 0 := D.level
    rw [h0] at this
    exact Nat.le_zero.mp this
  -- the binary watches
  have hbinE : ∀ l y, WEntry.bin y ∈ T.entries l ↔ WEntry.bin y ∈ t.entries l := by
    intro l y
    obtain ⟨E, hE, hEm, _⟩ := K.ent l
    rw [hE, List.mem_append]
    constructor
    · rintro (h1 | h1)
      · exact h1
      · obtain ⟨n, _, e⟩ := hEm _ h1; rcases e with ⟨e, _⟩ | ⟨e, _⟩ <;> cases e
    · exact Or.inl
  have hbin : ∀ a b, T.BinWatched a b ↔ (dsh t).BinWatched a b := fun a b => by
    unfold BinWatched; rw [hEeq]; exact hbinE a b
  have hcntB : ∀ l y, (T.entries l).count (.bin y) = ((dsh t).entries l).count (.bin y) := by
    intro l y
    obtain ⟨E, hE, hEm, _⟩ := K.ent l
    rw [hE, List.count_append, hEeq]
    have : E.count (.bin y) = 0 := List.count_eq_zero.mpr (fun hm' => by
      obtain ⟨n, _, e⟩ := hEm _ hm'; rcases e with ⟨e, _⟩ | ⟨e, _⟩ <;> cases e)
    omega
  -- the live clauses
  have h3 : ∀ r, T.LiveRef r → 3 ≤ (T.arena.size r).toNat := fun r hr => by
    obtain ⟨hsz, -⟩ := K.kept r hr
    rw [hsz]; exact (D.live r ((K.live r).mp hr)).1
  have hlitmem : ∀ r, T.LiveRef r → ∀ k, k < (T.arena.size r).toNat → T.arena.lit r k ∈ t.clauseL r := by
    intro r hr k hk
    obtain ⟨-, -, -, hperm, -⟩ := K.kept r hr
    exact hperm.subset (lit_mem_clauseL' hk)
  have hWS : T.WatchStruct := by
    refine ⟨K.words, fun l b r hm' => ?_, fun r hr => ?_, fun a b hab => ?_, ?_, by rw [K.wsz, hTv]; exact hwsz,
      by rw [hTv]; exact hWS0.varsBound, fun a b => by rw [hcntB, hcntB]; exact hWS0.binCnt a b, fun l hl => ?_⟩
    · obtain ⟨E, hE, hEm, _⟩ := K.ent l
      rw [hE] at hm'
      rcases List.mem_append.mp hm' with hm' | hm'
      · exact absurd hm' (hdl l b r)
      · obtain ⟨n, hn, e⟩ := hEm _ hm'
        have hs3 := h3 n hn
        rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · obtain ⟨eb, er⟩ := WEntry.large.inj e1
          subst er; subst eb
          exact ⟨hn.1, fun _ => ⟨Or.inl e2, lit_mem_clauseL' (by omega)⟩⟩
        · obtain ⟨eb, er⟩ := WEntry.large.inj e1
          subst er; subst eb
          exact ⟨hn.1, fun _ => ⟨Or.inr e2, lit_mem_clauseL' (by omega)⟩⟩
    · have hl := (K.live r).mp hr
      obtain ⟨hsz, -, hse, hperm, -⟩ := K.kept r hr
      obtain ⟨l3, lnd, lval⟩ := D.live r hl
      have hs3 := h3 r hr
      have hnd : (T.clauseL r).Nodup := hperm.nodup_iff.mpr lnd
      have hne : T.arena.lit r 0 ≠ T.arena.lit r 1 := nodup_lit01 hnd (by omega)
      have hcnt : ∀ l, countRef r (T.entries l) =
          (if l = T.arena.lit r 0 then 1 else 0) + (if l = T.arena.lit r 1 then 1 else 0) := by
        intro l
        obtain ⟨E, hE, _, hc'⟩ := K.ent l
        rw [hE, countRef_append, countRef_zero r _ (fun b => hdl l b r), hc' r,
          ite_eq_left (show r ∈ T.refsL ∧ T.arena.garbage r = false from hr), Nat.zero_add]
      refine ⟨hs3, hnd, by rw [hse]; decide, by rw [hse]; simp; omega, ?_, ?_, fun x hx => ?_⟩
      · show countRef r (T.entries (T.arena.lit r 0)) = 1
        rw [hcnt, ite_eq_left rfl, ite_eq_right hne]
      · show countRef r (T.entries (T.arena.lit r 1)) = 1
        rw [hcnt, ite_eq_left rfl, ite_eq_right (Ne.symm hne)]
      · unfold ValidLit; rw [hTv]; exact lval x (hperm.subset hx)
    · obtain ⟨k1, k2, k3, k4⟩ := hWS0.bin a b ((hbin a b).mp hab)
      exact ⟨(hbin b a).mpr k1, by unfold ValidLit; rw [hTv]; exact k2, by unfold ValidLit; rw [hTv]; exact k3, k4⟩
    · rw [show T.delayed = t.delayed by rw [K.shape]]; exact hWS0.delayed
    · obtain ⟨E, hE, hEm, _⟩ := K.ent l
      rw [hTv] at hl
      have h0 : t.entries l = [] := by rw [← hEeq]; exact hWS0.high l hl
      rw [hE, h0, List.nil_append]
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e he
      obtain ⟨n, hn, e1⟩ := hEm _ he
      have hln := (K.live n).mp hn
      have hs3 := h3 n hn
      have hmem : l ∈ t.clauseL n := by
        rcases e1 with ⟨_, e2⟩ | ⟨_, e2⟩ <;> rw [e2]
        · exact hlitmem n hn 0 (by omega)
        · exact hlitmem n hn 1 (by omega)
      have := validLit_lt ((D.live n hln).2.2 l hmem); omega
  have hInDB : ∀ c, T.InDB c → (∃ r, T.LiveRef r ∧ c = T.clauseL r) ∨ (∃ a b, (dsh t).BinWatched a b ∧ c = [a, b]) := by
    intro c hc'
    rcases hc' with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact Or.inl ⟨r, hr, rfl⟩
    · exact Or.inr ⟨a, b, (hbin a b).mp hab, rfl⟩
  have hYdb : ∀ a b, (dsh t).BinWatched a b → ({ dsh t with propagate := 0 } : Solver).InDB [a, b] :=
    fun a b hab => Or.inr ⟨a, b, hab, rfl⟩
  -- the database facts: the live clauses of `t` up to the order of their literals
  have hX : XInv T := by
    have hk1 : T.lastIrredundant = t.lastIrredundant := by rw [K.shape]
    have hk2 : T.firstReducible = t.firstReducible := by rw [K.shape]
    have hLS : LiveSub t T := fun r hr => ⟨(K.live r).mp hr, (K.kept r hr).2.1⟩
    refine ⟨D.li.mono hk1 hLS, ⟨D.fr.mono hk2 hLS, ?_⟩, fun r hr => ?_,
      fun a b hab => D.shd.x.btaut a b ((hbin a b).mp hab),
      D.rclr.mono (fun r hr => ⟨(K.live r).mp hr, K.rsn r hr⟩)⟩
    · rw [hk2, K.refs]
      rcases D.shd.x.fr.bnd with g | g
      · exact Or.inl g
      · refine Or.inr ?_
        have e : (dsh t).refsL = t.refsL := (gAll_spec _ D.lay).2.2.1
        rw [e] at g; exact g
    · obtain ⟨-, -, -, hperm, -⟩ := K.kept r hr
      exact fun x hx hn => D.taut r ((K.live r).mp hr) x (hperm.subset hx) (hperm.subset hn)
  have hsz : SzMono T { dsh t with propagate := 0 } := by
    rw [K.shape]
    exact SzMono.of_eq rfl rfl rfl rfl rfl (by simp only [dsh, Array.size_map]; exact K.wsz)
      (zm_size _).symm rfl rfl rfl rfl
  refine ⟨searchInv_live hY D.level hS (by rw [hTfl]; rfl) (by rw [hTfl]; rfl) (by rw [hm]; exact hmk)
    hsz K.lay ?_ hWS ?_ ?_ ?_ hX, ?_⟩
  · refine LLOK.congr (s := ({ dsh t with propagate := 0 } : Solver)) (by rw [K.shape]; rfl) ?_ hY.ll
    rw [K.refs]
    show t.arena.chain 0 t.arena.sizeWards = (gAll t.arena).chain 0 (gAll t.arena).sizeWards
    rw [(gAll_spec _ D.lay).2.2.1]
  · intro c hc'
    rcases hInDB c hc' with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · obtain ⟨-, -, -, hperm, -⟩ := K.kept r hr
      exact (D.db r ((K.live r).mp hr)).perm (fun x hx => hperm.symm.subset hx)
    · exact hY.inv.db _ (hYdb a b hab)
  · intro c hc' x hx hxv
    rcases hInDB c hc' with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · obtain ⟨-, -, -, hperm, -⟩ := K.kept r hr
      exact hnv r ((K.live r).mp hr) x (hperm.subset hx)
    · exact hY.act.db _ (hYdb a b hab) x hx (by rw [hTv] at hxv; exact hxv)
  · intro c hc'
    show T.InvSAt T.propagate c
    rw [hTp]
    rcases hInDB c hc' with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · have hl := (K.live r).mp hr
      obtain ⟨hsz', hred, -, hperm, hnf0, hsec⟩ := K.kept r hr
      have hs3 := h3 r hr
      by_cases hsat : ∃ x ∈ t.clauseL r, t.IsTrue x
      · -- a satisfied clause: its true literal is on the root level
        obtain ⟨x, hx, hxt⟩ := hsat
        have hx' : x ∈ T.clauseL r := hperm.symm.subset hx
        have hxt' : T.IsTrue x := (hIT x).mpr hxt
        have hxl : T.lvl x = 0 := by unfold lvl; rw [hTa]; exact hlv0 x hxt
        exact ⟨fun _ _ _ _ _ _ => ⟨x, hx', hxt', by rw [hxl]; exact Nat.zero_le _⟩,
          fun _ _ _ _ _ _ _ => ⟨x, hx', hxt', by rw [hxl]; exact Nat.zero_le _⟩⟩
      have hFF : ∀ w k, T.PropFalseAt 0 w k → FF t w := by
        rintro w k ⟨hf, ⟨p, -, hp, -⟩ | ⟨hn, -, -⟩⟩
        · omega
        · exact ⟨(hIF w).mp hf, by rw [← hTr]; exact hn⟩
      -- an unsatisfied clause: two non-false literals, or (redundant) watches that are not `FF`
      obtain ⟨hr0, hr1⟩ := hR r hr
      have hno : ¬ FF t (T.arena.lit r 0) ∧ ¬ FF t (T.arena.lit r 1) := by
        cases hrd : t.arena.redundant r
        · rcases D.good r hl hrd with ⟨x, hx, hxt⟩ | h2 | ⟨x, hx, p, hp, hpt⟩
          · exact absurd ⟨x, hx, hxt⟩ hsat
          · refine ⟨fun hf => ?_, fun hf => hsec h2 hf.1⟩
            obtain ⟨x, hx, -, -, -, hnx, -⟩ := h2
            exact hnf0 ⟨x, hx, hnx⟩ hf.1
          · have : t.trailL[p]? = none := List.getElem?_eq_none (by omega)
            rw [this] at hpt; cases hpt
        · rcases D.red r hl hrd with ⟨x, hx, hxt⟩ | ⟨n0, n1⟩
          · exact absurd ⟨x, hx, hxt⟩ hsat
          · refine ⟨fun hf => ?_, fun hf => ?_⟩
            · rcases hr0 with h | h
              · exact h hf.1
              · exact n0 (by rw [← h]; exact hf)
            · rcases hr1 with h | h | h
              · exact h hf.1
              · exact n0 (by rw [← h]; exact hf)
              · exact n1 (by rw [← h]; exact hf)
      refine ⟨fun w0 w1 rest he k f1 => ?_, fun w0 w1 x rest he k f0 => ?_⟩
      · obtain ⟨-, e1⟩ := litsL_cons2 he
        exact absurd (by rw [e1]; exact hFF _ _ f1) hno.2
      · obtain ⟨e0, -⟩ := litsL_cons2 he
        exact absurd (by rw [e0]; exact hFF _ _ f0) hno.1
    · rw [invSAt_congr (t := T) (s := ({ dsh t with propagate := 0 } : Solver)) (by rw [hTa]; rfl) (by rw [hTf]; rfl)]
      exact hY.invS _ (hYdb a b hab)
  · -- coverage
    refine TRel.of_tau (fun τ hτ => ⟨hτ.neg, fun d hd => ?_, fun y hy => hτ.roots y ?_⟩)
      (by rw [K.shape]; rfl) (by rw [K.shape]; rfl) (by rw [K.shape]; rfl)
    · rcases hd with ⟨x, hx, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
      · have hT : T.LiveRef x := (K.live x).mpr hx
        obtain ⟨-, hred', -, hperm, -⟩ := K.kept x hT
        obtain ⟨y, hy, hyt⟩ := hτ.irr (T.clauseL x) (Or.inl ⟨x, hT, by rw [hred']; exact hred, rfl⟩)
        exact ⟨y, hperm.subset hy, hyt⟩
      · exact hτ.irr [a, b] (Or.inr ⟨a, b, (hbin a b).mpr ((dsh_bin t a b).mpr ((bv_bin t a b).mp hab)), rfl⟩)
    · exact (rootTrue_congr hTa y).mpr hy

end Rewatch

/-- The rewatched state of `kissat_resume_sparse_mode (solver, false, 0)` at the end of sweeping,
  before the propagation: a search state at the root covered by the binary view of the dense state,
  with the binary watches before the large ones. -/
theorem sweep_rewatch {S : Solver → Prop} {sb : Bool} {t : Solver} (D : DI Φ S t.trailL.length false t sb)
    (hm : ∀ j, t.marks.get! j = 0) (hnv : NV t) :
    SearchInv Φ (t.resumeState .empty) ∧ TRel (bv t) (t.resumeState .empty) ∧
    (t.resumeState .empty).level = 0 ∧ (t.resumeState .empty).outOfResources = t.outOfResources ∧
    (t.resumeState .empty).notPorted = t.notPorted ∧
    AllBF (2 * (t.resumeState .empty).vars.toNat) (t.resumeState .empty).watches := by
  obtain ⟨D0, e0, hB0⟩ := D.flushLarge
  have hbv := flushLargeConnected_bv t
  have hrwb : ∀ u : Solver, u.resumeWatchingIrredundantBinaries .empty = u := fun u => by
    rw [resumeWatchingIrredundantBinaries_eq]; rfl
  have hvb : t.vars.toNat < 2 ^ 30 := D.shd.inv.ws.varsBound
  unfold resumeState
  rw [hrwb]
  generalize t.flushLargeConnected = t0 at D0 e0 hB0 hbv
  have K := resumeW_rk D0 hB0
  have hR := resumeW_root D0 hB0
  have hP0 : t.trailL.length = t0.trailL.length := by
    have : t0.trailL = t.trailL := by unfold trailL; rw [e0]
    rw [this]
  have hm0 : ∀ j, t0.marks.get! j = 0 := fun j => by
    have : t0.marks = t.marks := by rw [e0]
    rw [this]; exact hm j
  have hnv0 : NV t0 := by
    rw [e0]; exact hnv
  obtain ⟨hS, hTR⟩ := resumeS_inv D0 hP0 hB0 hm0 hnv0 K hR
  have hbf : AllBF (2 * t0.vars.toNat) ({ t0 with watching := true } : Solver).watches := by
    intro j hj
    apply bfl_bin
    have hv0 : t0.vars = t.vars := by rw [e0]
    have := hB0 (UInt32.ofNat j)
    unfold watchesOf at this
    rwa [UInt32.toNat_ofNat_of_lt' (by rw [hv0] at hj; show j < 4294967296; omega)] at this
  obtain ⟨wb, wv⟩ := watchLargeClauses_bf ({ t0 with watching := true } : Solver) D0.lay hbf
  generalize hT : ({ ({ t0 with watching := true } : Solver).watchLargeClauses with propagate := 0 } : Solver) = T
    at K hS hTR
  have eT : ∀ {α : Type} (g : Solver → α), g T = g ({ t0 with
      watching := true, propagate := 0, arena := T.arena, watches := T.watches } : Solver) := fun g => by
    rw [← K.shape]
  have et : ∀ {α : Type} (g : Solver → α), g t0 = g ({ t with watches := t0.watches } : Solver) :=
    fun g => by rw [← e0]
  refine ⟨hS, hbv ▸ hTR, ?_, ?_, ?_, ?_⟩
  · rw [eT Solver.level]; exact D0.level
  · rw [eT Solver.outOfResources]; exact et Solver.outOfResources
  · rw [eT Solver.notPorted]; exact et Solver.notPorted
  · rw [← hT]
    show AllBF (2 * ({ t0 with watching := true } : Solver).watchLargeClauses.vars.toNat)
      ({ t0 with watching := true } : Solver).watchLargeClauses.watches
    rw [wv]; exact wb

/-- The search propagation keeps binaries first in every watch list. -/
theorem searchPropagateG_bfs {n : Nat} (s : Solver) (h : AllBF n s.watches) :
    AllBF n s.searchPropagateG.1.watches ∧ s.searchPropagateG.1.vars = s.vars := by
  unfold searchPropagateG
  dsimp only
  have hL := propagateTrailLoopG_bfv (n := n) s.vars.toNat none { s with ticks := 0 } s.propagate h
  rw [propagateTrailLoopG_none] at hL
  generalize searchPropagateLoopG s.vars.toNat { s with ticks := 0 } s.propagate = R at hL ⊢
  obtain ⟨t, c, i⟩ := R
  dsimp only at hL ⊢
  obtain ⟨u1, -, u3⟩ := uct_lcw (({ t with propagate := i } : Solver).updateSearchPropagationStatistics s.propagate)
    c true true
  generalize (({ t with propagate := i } : Solver).updateSearchPropagationStatistics s.propagate).updateConflictsAndTrail
    c true true = Y at u1 u3 ⊢
  have hY : AllBF n Y.watches ∧ Y.vars = s.vars := ⟨by rw [u1]; exact hL.1, by rw [u3]; exact hL.2.1⟩
  split
  · exact hY
  · exact hY

/-- `kissat_probing_propagate (solver, 0, true)` on a search state at the root. -/
theorem probRoot_spec {T : Solver} (hS : SearchInv Φ T) (hl : T.level = 0) :
    ((T.probingPropagateG none true).1.inconsistent = true → ¬ ∃ β, Φ β) ∧
    ((T.probingPropagateG none true).1.inconsistent = false → SearchInv Φ (T.probingPropagateG none true).1 ∧
      (T.probingPropagateG none true).1.propagate = (T.probingPropagateG none true).1.trailL.length ∧
      (T.probingPropagateG none true).1.asg.unflushed = 0 ∧ IMono T (T.probingPropagateG none true).1) ∧
    (T.probingPropagateG none true).1.level = 0 ∧
    (T.probingPropagateG none true).1.outOfResources = T.outOfResources ∧
    (T.probingPropagateG none true).1.notPorted = T.notPorted := by
  have hsp := searchPropagate_spec hS.inv hS.invS
  obtain ⟨m, hn, hc⟩ := probingProp_spec hS
  obtain ⟨e1, e2, -⟩ := probingPropagate_sf T
  obtain ⟨-, p2⟩ := probingPropagate_nf hS.inv hS.invS
  have hlev : (T.probingPropagateG none true).1.level = 0 := by rw [e2.same.level, hsp.level, hl]
  refine ⟨?_, fun hi => ?_, hlev, p2, probingPropagate_np T⟩
  · intro hi
    cases hr : (T.probingPropagateG none true).2 with
    | none => exact (hn hr).1.incons hi
    | some c => exact (hc c hr).2.1 hi
  · cases hr : (T.probingPropagateG none true).2 with
    | none => exact ⟨(hn hr).1, (hn hr).2, probingPropagate_unflushed T none hr hlev, m⟩
    | some c =>
      exfalso
      have hs2 : T.searchPropagateG.2 = some c := by rw [← e1]; exact hr
      have := (hsp.some c hs2).2.2.2.2.1 (by rw [hsp.level, hl])
      rw [← Flg.inconsistent e2.flg] at this
      rw [hi] at this; exact absurd this (by simp)

/-- Resetting the propagation position keeps the coverage. -/
theorem covRel_prop (R : Solver) (q : Nat) : CovRel R { R with propagate := q } :=
  CovRel.of_tau (fun _ hτ => ⟨hτ.neg, fun d hd => hτ.irr d hd, fun y hy => hτ.roots y hy⟩) rfl rfl rfl

/-- `kissat_resume_sparse_mode (solver, false, 0)` and the final propagation of `kissat_sweep` on a
  dense state at the root whose units are propagated. -/
theorem sweepResume_core {S : Solver → Prop} {sb : Bool} {u : Solver} (D : DI Φ S u.trailL.length false u sb)
    (hm : ∀ j, u.marks.get! j = 0) (hnv : NV u) :
    ResumePre u .empty ∧
    ((u.resumeSparseModeG .empty).inconsistent = false →
      PropPre none { u.resumeSparseModeG .empty with propagate := 0 }) ∧
    ∀ F, F = (if (u.resumeSparseModeG .empty).inconsistent then u.resumeSparseModeG .empty else
        ({ u.resumeSparseModeG .empty with propagate := 0 } : Solver).probingPropagateG none true |>.1) →
      (F.inconsistent = true → ¬ ∃ β, Φ β) ∧
      (F.inconsistent = false → SearchInv Φ F ∧ F.propagate = F.trailL.length ∧ F.asg.unflushed = 0 ∧
        CovRel (bv u) F ∧ AllBF (2 * F.vars.toNat) F.watches) ∧
      F.level = 0 ∧ F.outOfResources = u.outOfResources ∧ F.notPorted = u.notPorted := by
  obtain ⟨hS, hTR, hl, ho, hn, hbf⟩ := sweep_rewatch D hm hnv
  have hpre : ResumePre u .empty := fun _ => propPre_of_sinv hS.inv hS.invS
  rw [resumeSparseModeG_eq_propRoot u .empty D.incons]
  generalize u.resumeState .empty = T at hS hTR hl ho hn hbf
  obtain ⟨r1, r2, r3, -, r5, r6⟩ := propRoot_spec hS hl
  have hbf1 : AllBF (2 * (propRoot T).vars.toNat) (propRoot T).watches := by
    unfold propRoot
    split
    · obtain ⟨c1, c2, -⟩ := probingPropagateG_bfv T none true hbf
      rw [c2]; exact c1
    · obtain ⟨c1, c2⟩ := searchPropagateG_bfs T hbf
      rw [c2]; exact c1
  generalize propRoot T = R at r1 r2 r3 r5 r6 hbf1
  refine ⟨hpre, fun hi => ?_, fun F hF => ?_⟩
  · have hS1 := SearchInv.lowerProp (r2 hi).1 r3 (Nat.zero_le _)
    exact propPre_of_sinv hS1.inv hS1.invS
  subst hF
  cases hi : R.inconsistent
  · rw [ite_eq_right (by simp)]
    obtain ⟨g1, g2, g3⟩ := r2 hi
    have hS1 : SearchInv Φ { R with propagate := 0 } := SearchInv.lowerProp g1 r3 (Nat.zero_le _)
    obtain ⟨q1, q2, q3, q4, q5⟩ := probRoot_spec hS1 r3
    obtain ⟨b1, b2, -⟩ := probingPropagateG_bfv ({ R with propagate := 0 } : Solver) none true hbf1
    refine ⟨q1, fun hi' => ?_, q3, q4.trans (r5.trans ho), q5.trans (r6.trans hn)⟩
    obtain ⟨k1, k2, k3, k4⟩ := q2 hi'
    refine ⟨k1, k2, k3, ((hTR.covRel.trans (g3.cov g1.inv.core)).trans (covRel_prop R 0)).trans (k4.cov k1.inv.core),
      ?_⟩
    rw [b2]; exact b1
  · rw [ite_eq_left rfl]
    exact ⟨fun _ => r1 hi, fun h => absurd (hi.symm.trans h) (by simp), r3, r5.trans ho, r6.trans hn⟩

/-- `release_sweeper` (writing the kitten statistics back, `out_of_resources`, dropping the kitten)
  keeps the dense invariant, the assignment, the clauses and the binary view. -/
theorem releaseKitten_spec {S : Solver → Prop} {P : Nat} {conn sb : Bool} {t : Solver}
    (D : DI Φ S P conn t sb) (k : SKit) (hnv : NV t) :
    DI Φ S P conn (t.releaseKitten k) sb ∧ (t.releaseKitten k).asg = t.asg ∧
    (t.releaseKitten k).marks = t.marks ∧ NV (t.releaseKitten k) ∧
    (t.releaseKitten k).outOfResources = (t.outOfResources || k.1.outOfResources) ∧
    (t.releaseKitten k).notPorted = t.notPorted ∧ TRel (bv t) (bv (t.releaseKitten k)) := by
  unfold releaseKitten
  dsimp only
  split
  · rename_i hk
    exact ⟨D.setOOR.statsKitten _ default, rfl, rfl, hnv, by rw [hk, Bool.or_true], rfl,
      TRel.of_tau (fun _ hτ => ⟨hτ.neg, fun d hd => hτ.irr d hd, fun y hy => hτ.roots y hy⟩) rfl rfl rfl⟩
  · rename_i hk
    exact ⟨D.statsKitten _ default, rfl, rfl, hnv, by rw [Bool.eq_false_iff.mpr hk, Bool.or_false], rfl,
      TRel.of_tau (fun _ hτ => ⟨hτ.neg, fun d hd => hτ.irr d hd, fun y hy => hτ.roots y hy⟩) rfl rfl rfl⟩

/-- `sweepFinish` with the erased certificates. -/
theorem sweepFinish_eqG (s : Solver) (k : SKit) (h : SweepFinPre s k) :
    sweepFinish s k h = if ((s.releaseKitten k).resumeSparseModeG .empty).inconsistent then
      (s.releaseKitten k).resumeSparseModeG .empty else
      (({ (s.releaseKitten k).resumeSparseModeG .empty with propagate := 0 } : Solver).probingPropagateG none true).1 := by
  unfold sweepFinish
  simp only [resumeSparseMode_eqG, probingPropagate_eqG, dite_eq_ite]

/-- `release_sweeper` and the final propagation of `kissat_sweep` on a dense state whose units are
  propagated. -/
theorem sweepFinish_spec {S : Solver → Prop} {sb : Bool} {t : Solver} (k : SKit)
    (D : DI Φ S t.trailL.length false t sb) (hP : t.propagate = t.trailL.length)
    (hm : ∀ j, t.marks.get! j = 0) (hnv : NV t) :
    SweepFinPre t k ∧ ∀ h : SweepFinPre t k,
      ((sweepFinish t k h).inconsistent = true → ¬ ∃ β, Φ β) ∧
      ((sweepFinish t k h).inconsistent = false → SearchInv Φ (sweepFinish t k h) ∧
        (sweepFinish t k h).propagate = (sweepFinish t k h).trailL.length ∧
        (sweepFinish t k h).asg.unflushed = 0 ∧ CovRel (bv t) (sweepFinish t k h) ∧
        LcwOK (sweepFinish t k h)) ∧
      (sweepFinish t k h).level = 0 ∧
      (sweepFinish t k h).outOfResources = (t.outOfResources || k.1.outOfResources) ∧
      (sweepFinish t k h).notPorted = t.notPorted := by
  obtain ⟨Du, hua, hum, hunv, huo, hun, hcv⟩ := releaseKitten_spec D k hnv
  have htr : (t.releaseKitten k).trailL = t.trailL := by unfold trailL; rw [hua]
  rw [← htr] at Du
  obtain ⟨c1, c2, c3⟩ := sweepResume_core Du (by rw [hum]; exact hm) hunv
  have hF : SweepFinPre t k := ⟨c1, by rw [resumeSparseMode_eqG]; exact c2⟩
  refine ⟨hF, fun h => ?_⟩
  rw [sweepFinish_eqG]
  obtain ⟨f1, f2, f3, f4, f5⟩ := c3 _ rfl
  refine ⟨f1, fun hi => ?_, f3, f4.trans huo, f5.trans hun⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := f2 hi
  exact ⟨g1, g2, g3, hcv.covRel.trans g4, fun _ => g5⟩

end Solver
end LeanKissat
