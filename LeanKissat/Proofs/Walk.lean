import LeanKissat.Proofs.Rephase
import LeanKissat.Proofs.RedRewatch

/-!
# The walking phase (`walk.c`, `dense.c`)

`walkingPhase` switches to dense mode (dropping all watches, deleting satisfied and duplicated
binary clauses), runs the local search on its own data, and resumes sparse mode (rewatching every
clause and propagating from the start of the trail).
-/

namespace LeanKissat
namespace Solver
open Arena

/-! ### `watchLargeClauses` -/

/-- One iteration of `kissat_watch_large_clauses`: garbage clauses are skipped. -/
def wlStep (s : Solver) (ref : Ref) : Solver := if s.arena.garbage ref then s else s.rewatchClause ref

/-- Invariant of `watchLargeClauses` (`Dn` processed, `M` to do). -/
structure WLI (t : Solver) (s : Solver) (Dn M : List Ref) : Prop where
  wsize : s.arena.words.size = t.arena.words.size
  todo : ∀ n ∈ M, EqOn s.arena t.arena (4 * n.toNat) (4 * n.toNat + 4 * wardsOfClause (t.arena.ext n))
  sizeD : ∀ n ∈ Dn, s.arena.word0 n = t.arena.word0 n ∧ s.arena.size n = t.arena.size n ∧
    s.arena.ext n = t.arena.ext n ∧ s.arena.TermOK n
  done : ∀ n ∈ Dn, t.arena.garbage n = false →
    s.arena.searched n = 2 ∧ (s.arena.litsL n).Perm (t.arena.litsL n) ∧
    ((∃ x ∈ t.arena.litsL n, vNeg (t.asg.values.get! x.toNat) = false) →
      vNeg (t.asg.values.get! (s.arena.lit n 0).toNat) = false)
  skip : ∀ n ∈ Dn, t.arena.garbage n = true →
    EqOn s.arena t.arena (4 * n.toNat) (4 * n.toNat + 4 * wardsOfClause (t.arena.ext n))
  ent : ∀ l, ∃ E, s.entries l = t.entries l ++ E ∧
    (∀ e ∈ E, ∃ n ∈ Dn, t.arena.garbage n = false ∧ ((e = .large (s.arena.lit n 1) n ∧ l = s.arena.lit n 0) ∨
      (e = .large (s.arena.lit n 0) n ∧ l = s.arena.lit n 1))) ∧
    (∀ r, countRef r E = if r ∈ Dn ∧ t.arena.garbage r = false then
      (if l = s.arena.lit r 0 then 1 else 0) + (if l = s.arena.lit r 1 then 1 else 0) else 0)
  words : ∀ l, WordsOK (s.watchesOf l).data.toList
  wsz : s.watches.size = t.watches.size
  frame : stripRW s = stripRW t

theorem wl_step {t : Solver} {s : Solver} {Dn M : List Ref} {ref : Ref}
    (hN : LayoutTo t.arena 0 t.arena.sizeWards (Dn ++ ref :: M))
    (hval : ∀ n ∈ Dn ++ ref :: M, t.arena.garbage n = false → ∀ x ∈ t.arena.litsL n,
      x.toNat < t.watches.size ∧ x.toNat < 2 ^ 31)
    (h2 : ∀ n ∈ Dn ++ ref :: M, t.arena.garbage n = false → 2 ≤ (t.arena.size n).toNat) (hlay : t.arena.Layout)
    (hg : t.arena.garbage ref = false)
    (hI : WLI t s Dn (ref :: M)) : WLI t (s.rewatchClause ref) (Dn ++ [ref]) M := by
  have hasg : s.asg = t.asg := by have := congrArg Solver.asg hI.frame; exact this
  have href : ref ∈ Dn ++ ref :: M := by simp
  obtain ⟨b1, b2, b3⟩ := hN.mem_bounds ref href
  have hm4 := hlay.mult4
  have hbd := hlay.bound
  have hwf := wardsOfClause_fits (t.arena.size ref).toNat
  have hwm := wardsOfClause_mono (size_le_ext t.arena ref)
  have hreg := hI.todo ref (by simp)
  obtain ⟨e0, e1, e2, e3⟩ := clause_eq_of_eqOn (hreg.mono (Nat.le_refl _) (by omega)).symm
  replace e0 := e0.symm; replace e1 := e1.symm; replace e2 := e2.symm; replace e3 := e3.symm
  have h2r : 2 ≤ (s.arena.size ref).toNat := by rw [e2]; exact h2 ref href hg
  have hin : litPos ref 0 + (s.arena.size ref).toNat ≤ s.arena.words.size := by
    rw [e2, hI.wsize]; unfold litPos base; omega
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := rwArena_spec s ref h2r hin
  -- positions outside the clause at `ref` are unchanged
  have hout : ∀ j, (j < 4 * ref.toNat ∨ 4 * ref.toNat + 4 * wardsOfClause (t.arena.size ref).toNat ≤ j) →
      (s.rwArena ref).words.get! j = s.arena.words.get! j := by
    intro j hj
    apply r2 j (by omega)
    rw [e2]; unfold litPos base; omega
  have hnd := hN.nodup
  have hrefD : ref ∉ Dn := by
    intro h; rw [List.nodup_append] at hnd; exact hnd.2.2 ref h ref (by simp) rfl
  have hdisj : ∀ n ∈ Dn ++ ref :: M, n ≠ ref →
      EqOn (s.rwArena ref) s.arena (4 * n.toNat) (4 * n.toNat + 4 * wardsOfClause (t.arena.ext n)) := by
    intro n hn hne j h1 h3
    apply hout j
    rcases hN.disjoint n hn ref href hne with h | h <;> omega
  -- the extent of the rewatched clause
  have hextR : (s.rwArena ref).ext ref = t.arena.ext ref ∧ (s.rwArena ref).TermOK ref := by
    refine ext_congr (by unfold shrunken; rw [flag_eq_of_word0 (r3.trans e0)]) (r4.trans e2) b3 (fun i h1 h2' => ?_)
    rw [r2 _ (by unfold litPos base; omega) (Or.inr (by rw [e2]; unfold litPos at *; omega))]
    exact hreg _ (by unfold litPos base; omega) (by have := fits_ext' t.arena ref; unfold litPos base; omega)
  -- the literals of the rewatched clause are valid
  have hl0 : (s.rwArena ref).lit ref 0 ∈ t.arena.litsL ref := by
    have := lit_mem_litsL' (s.rwArena ref) ref 0 (by rw [r4]; omega)
    rw [← e3]; exact r6.subset this
  have hl1 : (s.rwArena ref).lit ref 1 ∈ t.arena.litsL ref := by
    have := lit_mem_litsL' (s.rwArena ref) ref 1 (by rw [r4]; omega)
    rw [← e3]; exact r6.subset this
  obtain ⟨v0, v0'⟩ := hval ref href hg _ hl0
  obtain ⟨v1, v1'⟩ := hval ref href hg _ hl1
  have hr31 : ref.toNat < 2 ^ 31 := by omega
  have hrwW : (s.rwS ref).watches = s.watches := by dsimp only [rwS]
  have hW0 : ∀ l, WordsOK ((s.rwS ref).watchesOf l).data.toList := by
    intro l; unfold watchesOf; rw [hrwW]; exact hI.words l
  have hx0 : ((s.rwArena ref).lit ref 0).toNat < (s.rwS ref).watches.size := by rw [hrwW, hI.wsz]; exact v0
  obtain ⟨w1, w2, w3⟩ := watchBlocking_entries (s.rwS ref) ((s.rwArena ref).lit ref 0) ((s.rwArena ref).lit ref 1) ref
    hx0 v1' hr31 hW0
  generalize hS1 : (s.rwS ref).watchBlocking ((s.rwArena ref).lit ref 0) ((s.rwArena ref).lit ref 1) ref = s1
    at w1 w2 w3
  have hx1 : ((s.rwArena ref).lit ref 1).toNat < s1.watches.size := by rw [w3, hrwW, hI.wsz]; exact v1
  obtain ⟨w4, w5, w6⟩ := watchBlocking_entries s1 ((s.rwArena ref).lit ref 1) ((s.rwArena ref).lit ref 0) ref
    hx1 v0' hr31 w1
  obtain ⟨g1, g2, g3⟩ := rwS_fields s ref
  obtain ⟨k1, k2, k3⟩ := watchBlocking_fields (s.rwS ref) ((s.rwArena ref).lit ref 0) ((s.rwArena ref).lit ref 1) ref
  rw [hS1] at k1 k2 k3
  rw [rewatchClause_eq, hS1]
  obtain ⟨j1, j2, j3⟩ := watchBlocking_fields s1 ((s.rwArena ref).lit ref 1) ((s.rwArena ref).lit ref 0) ref
  generalize s1.watchBlocking ((s.rwArena ref).lit ref 1) ((s.rwArena ref).lit ref 0) ref = s' at w4 w5 w6 j1 j2 j3 ⊢
  have sA : s'.arena = s.rwArena ref := by rw [j1, k1, g1]
  have sW : ∀ l, s'.entries l = s.entries l ++
      (if l = (s.rwArena ref).lit ref 0 then [WEntry.large ((s.rwArena ref).lit ref 1) ref] else []) ++
      (if l = (s.rwArena ref).lit ref 1 then [WEntry.large ((s.rwArena ref).lit ref 0) ref] else []) := by
    intro l; rw [w5, w2]
    have : (s.rwS ref).entries l = s.entries l := by unfold entries watchesOf; rw [hrwW]
    rw [this]
  -- the other clauses keep their literals
  have hlitD : ∀ n ∈ Dn, (s.rwArena ref).litsL n = s.arena.litsL n ∧ (s.rwArena ref).word0 n = s.arena.word0 n ∧
      (s.rwArena ref).size n = s.arena.size n ∧ (s.rwArena ref).searched n = s.arena.searched n ∧
      (t.arena.garbage n = false → (s.rwArena ref).lit n 0 = s.arena.lit n 0) ∧
      (t.arena.garbage n = false → (s.rwArena ref).lit n 1 = s.arena.lit n 1) := by
    intro n hn
    have hne : n ≠ ref := fun e => hrefD (e ▸ hn)
    have hD := hdisj n (by simp [hn]) hne
    obtain ⟨_, hs, _, _⟩ := hI.sizeD n hn
    have hsN := congrArg UInt32.toNat hs
    have hwmn := wardsOfClause_mono (size_le_ext t.arena n)
    replace hD : EqOn (s.rwArena ref) s.arena (4 * n.toNat) (4 * n.toNat + 4 * wardsOfClause (s.arena.size n).toNat) :=
      hD.mono (Nat.le_refl _) (by rw [hsN]; omega)
    obtain ⟨a0, a1, a2, a3⟩ := clause_eq_of_eqOn hD.symm
    refine ⟨a3.symm, a0.symm, a2.symm, a1.symm, ?_, ?_⟩
    · intro hgn
      unfold Arena.lit Arena.litPos Arena.base
      exact hD _ (by omega) (by have := h2 n (by simp [hn]) hgn; have := wardsOfClause_fits (s.arena.size n).toNat; omega)
    · intro hgn
      unfold Arena.lit Arena.litPos Arena.base
      exact hD _ (by omega) (by have := h2 n (by simp [hn]) hgn; have := wardsOfClause_fits (s.arena.size n).toNat; omega)
  have hsasg : s.asg.values = t.asg.values := by rw [hasg]
  refine ⟨by rw [sA, r1, hI.wsize], ?_, ?_, ?_, ?_, ?_, w4, by rw [w6, w3, hrwW, hI.wsz], by rw [j3, k3, g3, hI.frame]⟩
  · intro n hn j h1 h3
    have hne : n ≠ ref := by
      intro e; subst e; rw [List.nodup_append] at hnd
      have := hnd.2.1; simp at this; exact this.1 hn
    rw [sA, hdisj n (by simp [hn]) hne j h1 h3]
    exact hI.todo n (by simp [hn]) j h1 h3
  · intro n hn
    rw [sA]
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨_, d2, d3, _, _, _⟩ := hlitD n hn
      obtain ⟨o1, o2, o3, o4⟩ := hI.sizeD n hn
      have hne : n ≠ ref := fun e => hrefD (e ▸ hn)
      have hDn := hdisj n (by simp [hn]) hne
      rw [← o3] at hDn
      obtain ⟨x1, x2⟩ := ext_of_eqOn hDn.symm o4
      exact ⟨d2.trans o1, d3.trans o2, x1.trans o3, x2⟩
    · simp at hn; subst hn
      exact ⟨r3.trans e0, r4.trans e2, hextR.1, hextR.2⟩
  · intro n hn hgn
    rw [sA]
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨d1, _, _, d4, d5, _⟩ := hlitD n hn
      obtain ⟨o3, o4, o5⟩ := hI.done n hn hgn
      exact ⟨d4.trans o3, by rw [d1]; exact o4, fun h => by rw [d5 hgn]; exact o5 h⟩
    · simp at hn; subst hn
      refine ⟨r5, by rw [← e3]; exact r6, fun h => ?_⟩
      have := r7 (by rw [e3]; obtain ⟨x, hx, hxv⟩ := h; exact ⟨x, hx, by rw [hsasg]; exact hxv⟩)
      rw [hsasg] at this; exact this
  · intro n hn hgn
    rcases List.mem_append.mp hn with hn | hn
    · have hne : n ≠ ref := fun e => hrefD (e ▸ hn)
      intro j h1 h3
      rw [sA, hdisj n (by simp [hn]) hne j h1 h3]
      exact hI.skip n hn hgn j h1 h3
    · simp at hn; subst hn; rw [hg] at hgn; exact absurd hgn (by simp)
  · intro l
    obtain ⟨E, hE, hmem, hcnt⟩ := hI.ent l
    refine ⟨E ++ (if l = (s.rwArena ref).lit ref 0 then [WEntry.large ((s.rwArena ref).lit ref 1) ref] else []) ++
      (if l = (s.rwArena ref).lit ref 1 then [WEntry.large ((s.rwArena ref).lit ref 0) ref] else []), ?_, ?_, ?_⟩
    · rw [sW, hE]; simp
    · intro e he
      simp only [List.mem_append] at he
      rcases he with (he | he) | he
      · obtain ⟨n, hn, hgn, hc⟩ := hmem e he
        obtain ⟨_, _, _, _, d5, d6⟩ := hlitD n hn
        refine ⟨n, by simp [hn], hgn, ?_⟩
        rw [sA, d5 hgn, d6 hgn]; exact hc
      · split at he
        · rename_i hl; simp at he; subst he
          exact ⟨ref, by simp, hg, Or.inl ⟨by rw [sA], by rw [sA]; exact hl⟩⟩
        · simp at he
      · split at he
        · rename_i hl; simp at he; subst he
          exact ⟨ref, by simp, hg, Or.inr ⟨by rw [sA], by rw [sA]; exact hl⟩⟩
        · simp at he
    · intro r
      rw [countRef_append, countRef_append, hcnt r]
      have c0 : countRef r (if l = (s.rwArena ref).lit ref 0 then [WEntry.large ((s.rwArena ref).lit ref 1) ref] else [])
          = if r = ref ∧ l = (s.rwArena ref).lit ref 0 then 1 else 0 := by
        by_cases hl : l = (s.rwArena ref).lit ref 0
        · rw [ite_eq_left hl, countRef_single]
          by_cases hr : r = ref
          · rw [ite_eq_left hr.symm, ite_eq_left ⟨hr, hl⟩]
          · rw [ite_eq_right (Ne.symm hr), ite_eq_right (fun h => hr h.1)]
        · rw [ite_eq_right hl, ite_eq_right (fun h => hl h.2)]; rfl
      have c1 : countRef r (if l = (s.rwArena ref).lit ref 1 then [WEntry.large ((s.rwArena ref).lit ref 0) ref] else [])
          = if r = ref ∧ l = (s.rwArena ref).lit ref 1 then 1 else 0 := by
        by_cases hl : l = (s.rwArena ref).lit ref 1
        · rw [ite_eq_left hl, countRef_single]
          by_cases hr : r = ref
          · rw [ite_eq_left hr.symm, ite_eq_left ⟨hr, hl⟩]
          · rw [ite_eq_right (Ne.symm hr), ite_eq_right (fun h => hr h.1)]
        · rw [ite_eq_right hl, ite_eq_right (fun h => hl h.2)]; rfl
      rw [c0, c1, sA]
      by_cases hrD : r ∈ Dn
      · have hne : r ≠ ref := fun e => hrefD (e ▸ hrD)
        obtain ⟨_, _, _, _, d5, d6⟩ := hlitD r hrD
        have hm : r ∈ Dn ++ [ref] := by simp [hrD]
        cases hgr : t.arena.garbage r
        · simp only [hrD, hm, true_and, hne, false_and, ite_false, Nat.add_zero, d5 hgr, d6 hgr]
        · simp only [hrD, hm, true_and, hne, false_and, ite_false, Nat.add_zero, Bool.true_eq_false]
      · by_cases hr : r = ref
        · subst hr
          have hm : r ∈ Dn ++ [r] := by simp
          simp only [hrD, hm, hg, false_and, ite_false, ite_true, true_and, and_self, Nat.zero_add]
        · have hm : r ∉ Dn ++ [ref] := by simp [hrD, hr]
          simp only [hrD, hm, hr, false_and, ite_false, Nat.add_zero]

/-- The loop body of `watchLargeClauses` on the detached watches and arena. -/
def wlBody (s : Solver) (ref : Ref) (st : Array WVec × Arena) : Id (ForInStep (Array WVec × Arena)) :=
  let (wss, arena) := st
  if arena.garbage ref then pure (ForInStep.yield (wss, arena)) else
  let size := (arena.size ref).toNat
  let words := sortLiterals s.asg.values (fun idx => s.asg.aLevel.get! idx.toNat) arena.words
    (Arena.litPos ref 0) size
  let arena : Arena := ({ words := words } : Arena).setSearched ref 2
  let l0 := arena.lit ref 0
  let l1 := arena.lit ref 1
  let wss := wss.modify l0.toNat (fun w => (w.push (blockingWatch l1)).push (largeWatch ref))
  let wss := wss.modify l1.toNat (fun w => (w.push (blockingWatch l0)).push (largeWatch ref))
  pure (ForInStep.yield (wss, arena))

theorem wlBody_eq (s : Solver) (ref : Ref) (w : Array WVec) (a : Arena) :
    wlBody s ref (w, a) = pure (ForInStep.yield ((wlStep { s with watches := w, arena := a } ref).watches,
      (wlStep { s with watches := w, arena := a } ref).arena)) := by
  unfold wlBody wlStep
  dsimp only
  split
  · rfl
  · rfl

theorem eq_of_stripRW {u X : Solver} (h : stripRW X = stripRW u) :
    ({ u with watches := X.watches, arena := X.arena } : Solver) = X := by
  have e1 : X = { stripRW X with arena := X.arena, watches := X.watches } := rfl
  have e2 : ({ u with watches := X.watches, arena := X.arena } : Solver) =
      { stripRW u with arena := X.arena, watches := X.watches } := rfl
  rw [e2, ← h, ← e1]

theorem wlStep_strip (u : Solver) (r : Ref) : stripRW (wlStep u r) = stripRW u := by
  unfold wlStep
  split
  · rfl
  · rw [rewatchClause_eq]
    rw [(watchBlocking_fields _ _ _ _).2.2, (watchBlocking_fields _ _ _ _).2.2, (rwS_fields u r).2.2]

theorem wl_fold_strip : ∀ (L : List Ref) (u : Solver), stripRW (L.foldl wlStep u) = stripRW u := by
  intro L
  induction L with
  | nil => intro u; rfl
  | cons r L ih => intro u; simp only [List.foldl_cons]; rw [ih, wlStep_strip]

theorem wl_forIn (s : Solver) : ∀ (L : List Ref) (w : Array WVec) (a : Arena),
    (forIn (m := Id) L (w, a) (wlBody s)) =
      ((L.foldl wlStep { s with watches := w, arena := a }).watches,
       (L.foldl wlStep { s with watches := w, arena := a }).arena) := by
  intro L
  induction L with
  | nil => intro w a; rfl
  | cons r L ih =>
    intro w a
    rw [List.forIn_cons, wlBody_eq]
    show forIn (m := Id) L ((wlStep { s with watches := w, arena := a } r).watches,
      (wlStep { s with watches := w, arena := a } r).arena) (wlBody s) = _
    rw [ih]
    simp only [List.foldl_cons]
    have := eq_of_stripRW (wlStep_strip { s with watches := w, arena := a } r)
    rw [← this]

theorem watchLargeClauses_eq (s : Solver) :
    s.watchLargeClauses = (s.arena.chain 0 s.arena.sizeWards).foldl wlStep s := by
  unfold watchLargeClauses
  dsimp only [Id.run]
  show ({ { s with watches := #[], arena := {} } with
      watches := (forIn (m := Id) (s.arena.clauseRefsFrom 0) (s.watches, s.arena) (wlBody s)).1,
      arena := (forIn (m := Id) (s.arena.clauseRefsFrom 0) (s.watches, s.arena) (wlBody s)).2 } : Solver) = _
  rw [clauseRefsFrom_eq, Array.forIn_toList.symm, List.toList_toArray, wl_forIn]
  exact eq_of_stripRW (wl_fold_strip (s.arena.chain 0 s.arena.sizeWards) s)


theorem wl_skip {t : Solver} {s : Solver} {Dn M : List Ref} {ref : Ref}
    (hN : LayoutTo t.arena 0 t.arena.sizeWards (Dn ++ ref :: M)) (hg : t.arena.garbage ref = true)
    (hI : WLI t s Dn (ref :: M)) : WLI t s (Dn ++ [ref]) M := by
  have hnd := hN.nodup
  have hrefD : ref ∉ Dn := by
    intro h; rw [List.nodup_append] at hnd; exact hnd.2.2 ref h ref (by simp) rfl
  have hreg := hI.todo ref (by simp)
  have hwm := wardsOfClause_mono (size_le_ext t.arena ref)
  have href : ref ∈ Dn ++ ref :: M := by simp
  obtain ⟨_, _, b3⟩ := hN.mem_bounds ref href
  obtain ⟨e0, _, e2, _⟩ := clause_eq_of_eqOn (hreg.mono (Nat.le_refl _) (by omega)).symm
  obtain ⟨x1, x2⟩ := ext_of_eqOn hreg.symm b3
  refine ⟨hI.wsize, fun n hn => hI.todo n (by simp [hn]), fun n hn => ?_, fun n hn hgn => ?_, fun n hn hgn => ?_,
    fun l => ?_, hI.words, hI.wsz, hI.frame⟩
  · rcases List.mem_append.mp hn with hn | hn
    · exact hI.sizeD n hn
    · simp at hn; subst hn; exact ⟨e0.symm, e2.symm, x1, x2⟩
  · rcases List.mem_append.mp hn with hn | hn
    · exact hI.done n hn hgn
    · simp at hn; subst hn; rw [hg] at hgn; exact absurd hgn (by simp)
  · rcases List.mem_append.mp hn with hn | hn
    · exact hI.skip n hn hgn
    · simp at hn; subst hn; exact hreg
  · obtain ⟨E, hE, hmem, hcnt⟩ := hI.ent l
    refine ⟨E, hE, fun e he => ?_, fun r => ?_⟩
    · obtain ⟨n, hn, h⟩ := hmem e he; exact ⟨n, by simp [hn], h⟩
    · rw [hcnt r]
      by_cases hr : r = ref
      · subst hr; simp [hrefD, hg]
      · have : (r ∈ Dn ++ [ref]) ↔ r ∈ Dn := by simp [hr]
        simp only [this]

theorem wl_fold {t : Solver} {N : List Ref} (hN : LayoutTo t.arena 0 t.arena.sizeWards N)
    (hval : ∀ n ∈ N, t.arena.garbage n = false → ∀ x ∈ t.arena.litsL n,
      x.toNat < t.watches.size ∧ x.toNat < 2 ^ 31)
    (h2 : ∀ n ∈ N, t.arena.garbage n = false → 2 ≤ (t.arena.size n).toNat) (hlay : t.arena.Layout) :
    ∀ (M Dn : List Ref) (s : Solver), Dn ++ M = N → WLI t s Dn M → WLI t (M.foldl wlStep s) N [] := by
  intro M
  induction M with
  | nil => intro Dn s e h; simp at e; subst e; exact h
  | cons ref M ih =>
    intro Dn s e h
    subst e
    simp only [List.foldl_cons]
    have hgeq : s.arena.garbage ref = t.arena.garbage ref := by
      have := wardsOfClause_mono (size_le_ext t.arena ref)
      obtain ⟨e0, _, _, _⟩ := clause_eq_of_eqOn ((h.todo ref (by simp)).mono (Nat.le_refl _) (by omega)).symm
      unfold garbage flag; rw [e0]
    unfold wlStep
    split
    · rename_i hg
      exact ih (Dn ++ [ref]) s (by simp) (wl_skip hN (by rw [← hgeq]; exact hg) h)
    · rename_i hg
      exact ih (Dn ++ [ref]) _ (by simp) (wl_step hN hval h2 hlay (by rw [← hgeq]; simpa using hg) h)

/-- `kissat_watch_large_clauses`: every non-garbage clause is sorted and watched by its first two
  literals. -/
theorem watchLargeClauses_spec {t : Solver} (hlay : t.arena.Layout)
    (hval : ∀ n ∈ t.arena.chain 0 t.arena.sizeWards, t.arena.garbage n = false → ∀ x ∈ t.arena.litsL n,
      x.toNat < t.watches.size ∧ x.toNat < 2 ^ 31)
    (h2 : ∀ n ∈ t.arena.chain 0 t.arena.sizeWards, t.arena.garbage n = false → 2 ≤ (t.arena.size n).toNat)
    (hW : ∀ l, WordsOK (t.watchesOf l).data.toList) :
    WLI t t.watchLargeClauses (t.arena.chain 0 t.arena.sizeWards) [] := by
  rw [watchLargeClauses_eq]
  have hN : LayoutTo t.arena 0 t.arena.sizeWards (t.arena.chain 0 t.arena.sizeWards) :=
    layoutFrom_iff.mp hlay.chain
  exact wl_fold hN hval h2 hlay _ [] t rfl ⟨rfl, fun _ _ _ _ _ => rfl, fun n hn => by simp at hn,
    fun n hn => by simp at hn, fun n hn => by simp at hn,
    fun l => ⟨[], by simp, fun e he => by simp at he, fun r => by simp [countRef]⟩, hW, rfl, rfl⟩

/-! ### `flushLargeConnected` -/

theorem wvec_get_mem (ws : WVec) (p : Nat) (hp : p < ws.size) : ws.get! p ∈ ws.data.toList := by
  unfold WVec.get!
  rw [getElem!_pos ws.data p hp]
  exact Array.getElem_mem_toList hp

theorem flc_inner (ws : WVec) (hnb : ∀ w ∈ ws.data.toList, watchIsBinary w = false) :
    (forIn (m := Id) [:ws.size] ((0 : Nat), ws) fun p (st : Nat × WVec) =>
      if watchIsBinary (st.snd.get! p) = true then
        pure (ForInStep.yield (st.fst + 1, st.snd.set! st.fst (st.snd.get! p)))
      else pure (ForInStep.yield (st.fst, st.snd))) = (0, ws) := by
  apply forIn_range_all (fun _ st => st = ((0 : Nat), ws)) ws.size _ ?_ _ rfl
  intro j st hj hst
  subst hst
  have hw := hnb _ (wvec_get_mem ws j hj)
  exact ⟨_, by simp only [hw]; rfl, rfl⟩

theorem flushLargeConnected_spec (s : Solver)
    (hnb : ∀ l, l < 2 * s.vars.toNat → ∀ w ∈ (s.watches[l]!).data.toList, watchIsBinary w = false) :
    ∃ W : Array WVec, s.flushLargeConnected = { s with watches := W } ∧ W.size = s.watches.size ∧
      (∀ l, l < 2 * s.vars.toNat → (W[l]!).data.size = 0) ∧ (∀ l, 2 * s.vars.toNat ≤ l → W[l]! = s.watches[l]!) := by
  unfold flushLargeConnected
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun W : Array WVec => W.size = s.watches.size ∧
      (∀ l, l < 2 * s.vars.toNat → (W[l]!).data.size = 0) ∧ (∀ l, 2 * s.vars.toNat ≤ l → W[l]! = s.watches[l]!))
    (P := fun r => ∃ W : Array WVec, r = { s with watches := W } ∧ W.size = s.watches.size ∧
      (∀ l, l < 2 * s.vars.toNat → (W[l]!).data.size = 0) ∧ (∀ l, 2 * s.vars.toNat ≤ l → W[l]! = s.watches[l]!))
    ?_ (fun W hW => ⟨W, rfl, hW⟩)
  apply forIn_range_all (fun k (W : Array WVec) => W.size = s.watches.size ∧ (∀ l, l < k → (W[l]!).data.size = 0) ∧
    (∀ l, k ≤ l → W[l]! = s.watches[l]!)) _ _ ?_ _ ⟨rfl, fun l h => absurd h (by omega), fun _ _ => rfl⟩
  intro j W hj ⟨h1, h2, h3⟩
  have hws : W[j]! = s.watches[j]! := h3 j (Nat.le_refl _)
  have hin := flc_inner (W[j]!) (by rw [hws]; exact hnb j hj)
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · show ((W.set! j WVec.empty).set! j _).size = _
    simp [h1]
  · intro l hl
    show (((W.set! j WVec.empty).set! j _)[l]!).data.size = 0
    by_cases e : l = j
    · subst e
      by_cases hlt : l < W.size
      · rw [Array.getElem!_set!_self _ _ _ (by simp [hlt]), hin]; simp [WVec.shrink]
      · rw [getElem!_neg _ _ (by simp; omega)]; rfl
    · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm e), Array.getElem!_set!_ne _ _ _ _ (Ne.symm e)]
      exact h2 l (by omega)
  · intro l hl
    show ((W.set! j WVec.empty).set! j _)[l]! = _
    rw [Array.getElem!_set!_ne _ _ _ _ (by omega), Array.getElem!_set!_ne _ _ _ _ (by omega)]
    exact h3 l (by omega)

/-! ### `resumeWatchingIrredundantBinaries` -/

/-- One saved binary clause rewatched (`resume_watching_irredundant_binaries`). -/
def rwbStep (u : Solver) (pr : Lit × Lit) : Solver := (u.watchOther pr.1 pr.2).watchOther pr.2 pr.1

/-- The literal pairs of a flat pair stack. -/
def pairsOf (irr : U32Vec) : List (Lit × Lit) :=
  (List.range' 0 (irr.size / 2)).map (fun i => (irr.get! (2 * i), irr.get! (2 * i + 1)))

theorem rwb_forIn (s : Solver) (irr : U32Vec) : ∀ (L : List Nat) (W : Array WVec),
    (forIn (m := Id) L W fun i (wss : Array WVec) =>
      pure (ForInStep.yield ((wss.modify (irr.get! (2 * i)).toNat (·.push (binaryWatch (irr.get! (2 * i + 1))))).modify
        (irr.get! (2 * i + 1)).toNat (·.push (binaryWatch (irr.get! (2 * i))))))) =
      ((L.map (fun i => (irr.get! (2 * i), irr.get! (2 * i + 1)))).foldl rwbStep { s with watches := W }).watches := by
  intro L
  induction L with
  | nil => intro W; rfl
  | cons i L ih =>
    intro W
    rw [List.forIn_cons]
    show forIn (m := Id) L _ _ = _
    rw [ih]
    rfl

theorem rwb_fold_frame : ∀ (L : List (Lit × Lit)) (u : Solver),
    ({ u with watches := (L.foldl rwbStep u).watches } : Solver) = L.foldl rwbStep u := by
  intro L
  induction L with
  | nil => intro u; rfl
  | cons pr L ih =>
    intro u
    simp only [List.foldl_cons]
    rw [← ih (rwbStep u pr)]
    rfl

theorem resumeWatchingIrredundantBinaries_eq (s : Solver) (irr : U32Vec) :
    s.resumeWatchingIrredundantBinaries irr = (pairsOf irr).foldl rwbStep s := by
  unfold resumeWatchingIrredundantBinaries pairsOf
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [rwb_forIn s irr]
  exact rwb_fold_frame _ s


theorem watchOther_size (u : Solver) (a b : Lit) : (u.watchOther a b).watches.size = u.watches.size := by
  unfold watchOther; exact modifyWatches_size _ _ _

/-- Rewatching saved binary clauses adds their binary watches (in both directions) only. -/
theorem rwb_spec (P : List (Lit × Lit)) : ∀ (u : Solver), (∀ l, WordsOK (u.watchesOf l).data.toList) →
    (∀ pr ∈ P, pr.1.toNat < u.watches.size ∧ pr.2.toNat < u.watches.size ∧ pr.1.toNat < 2 ^ 31 ∧
      pr.2.toNat < 2 ^ 31) →
    (∀ l, WordsOK ((P.foldl rwbStep u).watchesOf l).data.toList) ∧
    (P.foldl rwbStep u).watches.size = u.watches.size ∧
    (P.foldl rwbStep u) = { u with watches := (P.foldl rwbStep u).watches } ∧
    (∀ l, ∃ E, (P.foldl rwbStep u).entries l = u.entries l ++ E ∧
      (∀ e ∈ E, ∃ b, e = .bin b ∧ ((l, b) ∈ P ∨ (b, l) ∈ P)) ∧
      (∀ b, ((l, b) ∈ P ∨ (b, l) ∈ P) → WEntry.bin b ∈ E) ∧
      (∀ b, E.count (.bin b) = P.count (l, b) + P.count (b, l))) := by
  induction P with
  | nil =>
    intro u hW _
    exact ⟨hW, rfl, rfl, fun l => ⟨[], by simp, fun e he => by simp at he, fun b hb => by simp at hb,
      fun b => by simp⟩⟩
  | cons pr P ih =>
    intro u hW hv
    obtain ⟨v1, v2, v3, v4⟩ := hv pr (List.mem_cons_self ..)
    simp only [List.foldl_cons]
    have a1 := (watchOther_adds u pr.1 pr.2 v1).entries hW v4
    have hW1 : ∀ l, WordsOK ((u.watchOther pr.1 pr.2).watchesOf l).data.toList := fun l => (a1 l).2
    have a2 := (watchOther_adds (u.watchOther pr.1 pr.2) pr.2 pr.1 (by rw [watchOther_size]; exact v2)).entries
      hW1 v3
    have hW2 : ∀ l, WordsOK ((rwbStep u pr).watchesOf l).data.toList := fun l => (a2 l).2
    have hsz2 : (rwbStep u pr).watches.size = u.watches.size := by
      unfold rwbStep; rw [watchOther_size, watchOther_size]
    obtain ⟨i1, i2, i3, i4⟩ := ih (rwbStep u pr) hW2 (fun q hq => by
      rw [hsz2]; exact hv q (List.mem_cons_of_mem _ hq))
    refine ⟨i1, by rw [i2, hsz2], by rw [i3]; rfl, fun l => ?_⟩
    obtain ⟨E, hE, hE1, hE2, hE3⟩ := i4 l
    refine ⟨(if l = pr.1 then [WEntry.bin pr.2] else []) ++ (if l = pr.2 then [WEntry.bin pr.1] else []) ++ E,
      ?_, ?_, ?_, fun b => ?_⟩
    rotate_right
    · rw [List.count_append, List.count_append, count_bin_ite, count_bin_ite, hE3 b, List.count_cons, List.count_cons]
      obtain ⟨p1, p2⟩ := pr
      simp only [beq_iff_eq, Prod.mk.injEq]
      have e1 : (l = p1 ∧ b = p2) ↔ (p1 = l ∧ p2 = b) := ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
      have e2 : (l = p2 ∧ b = p1) ↔ (p1 = b ∧ p2 = l) := ⟨fun h => ⟨h.2.symm, h.1.symm⟩, fun h => ⟨h.2.symm, h.1.symm⟩⟩
      simp only [e1, e2]
      omega
    · rw [hE]
      have e2 : (rwbStep u pr).entries l = (u.watchOther pr.1 pr.2).entries l ++
          (if l = pr.2 then [WEntry.bin pr.1] else []) := by
        show ((u.watchOther pr.1 pr.2).watchOther pr.2 pr.1).entries l = _
        rw [(a2 l).1]; split <;> simp
      have e1 : (u.watchOther pr.1 pr.2).entries l = u.entries l ++ (if l = pr.1 then [WEntry.bin pr.2] else []) := by
        rw [(a1 l).1]; split <;> simp
      rw [e2, e1]; simp
    · intro e he
      simp only [List.mem_append] at he
      rcases he with (he | he) | he
      · split at he
        · rename_i h; simp at he; subst he; subst h; exact ⟨pr.2, rfl, Or.inl (by simp)⟩
        · simp at he
      · split at he
        · rename_i h; simp at he; subst he; subst h; exact ⟨pr.1, rfl, Or.inr (by simp)⟩
        · simp at he
      · obtain ⟨b, hb, hm⟩ := hE1 e he
        exact ⟨b, hb, by rcases hm with hm | hm <;> simp [hm]⟩
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with (hb | hb) | (hb | hb)
      · subst hb; simp
      · simp [hE2 b (Or.inl hb)]
      · subst hb; simp
      · simp [hE2 b (Or.inr hb)]

/-! ### `flushLargeWatchesIrredundant` -/

/-- State of the inner loop of `flush_large_watches`: pairs, marks, solver, marked literals. -/
abbrev FLS := U32Vec × ByteArray × Solver × Array Lit

/-- The inner loop of `flush_large_watches` on parsed entries. -/
def flwRun (lit : Lit) (litValue : Value) : FLS → List WEntry → FLS
  | st, [] => st
  | st, .large _ _ :: es => flwRun lit litValue st es
  | (irr, marks, s, marked), .bin other :: es =>
    if litValue == 0 && s.value other == 0 then
      if marks.get! other.toNat != 0 then
        flwRun lit litValue (irr, marks, if lit < other then s.deleteBinary lit other else s, marked) es
      else
        flwRun lit litValue (if lit < other then (irr.push lit).push other else irr, marks.set! other.toNat 1, s,
          marked.push other) es
    else flwRun lit litValue (irr, marks, if lit < other then s.deleteBinary lit other else s, marked) es

/-- The loop body of the inner loop of `flush_large_watches`. -/
def flwBody (lit : Lit) (litValue : Value) (ws : WVec) (_ : Nat) (st : U32Vec × ByteArray × Solver × Array Lit × Nat) :
    Id (ForInStep (U32Vec × ByteArray × Solver × Array Lit × Nat)) :=
  if st.2.2.2.2 ≥ ws.size then pure (ForInStep.done (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2)) else
  if watchIsBinary (ws.get! st.2.2.2.2) then
    if (litValue == 0 && st.2.2.1.value (watchLit (ws.get! st.2.2.2.2)) == 0) = true then
      if (st.2.1.get! (watchLit (ws.get! st.2.2.2.2)).toNat != 0) = true then
        if lit < watchLit (ws.get! st.2.2.2.2) then
          pure (ForInStep.yield (st.1, st.2.1, st.2.2.1.deleteBinary lit (watchLit (ws.get! st.2.2.2.2)), st.2.2.2.1,
            st.2.2.2.2 + 1))
        else pure (ForInStep.yield (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2 + 1))
      else
        if lit < watchLit (ws.get! st.2.2.2.2) then
          pure (ForInStep.yield ((st.1.push lit).push (watchLit (ws.get! st.2.2.2.2)),
            st.2.1.set! (watchLit (ws.get! st.2.2.2.2)).toNat 1, st.2.2.1,
            st.2.2.2.1.push (watchLit (ws.get! st.2.2.2.2)), st.2.2.2.2 + 1))
        else
          pure (ForInStep.yield (st.1, st.2.1.set! (watchLit (ws.get! st.2.2.2.2)).toNat 1, st.2.2.1,
            st.2.2.2.1.push (watchLit (ws.get! st.2.2.2.2)), st.2.2.2.2 + 1))
    else
      if lit < watchLit (ws.get! st.2.2.2.2) then
        pure (ForInStep.yield (st.1, st.2.1, st.2.2.1.deleteBinary lit (watchLit (ws.get! st.2.2.2.2)), st.2.2.2.1,
          st.2.2.2.2 + 1))
      else pure (ForInStep.yield (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2 + 1))
  else pure (ForInStep.yield (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2 + 1 + 1))

theorem encodeWatches_nil {R : List WEntry} (h : encodeWatches R = []) : R = [] := by
  cases R with
  | nil => rfl
  | cons e R => cases e <;> simp [encodeWatches, WEntry.words] at h

/-- One binary entry of the inner loop of `flush_large_watches`. -/
def flwBin (lit : Lit) (litValue : Value) (st : FLS) (other : Lit) : FLS :=
  if litValue == 0 && st.2.2.1.value other == 0 then
    if st.2.1.get! other.toNat != 0 then
      (st.1, st.2.1, if lit < other then st.2.2.1.deleteBinary lit other else st.2.2.1, st.2.2.2)
    else
      (if lit < other then (st.1.push lit).push other else st.1, st.2.1.set! other.toNat 1, st.2.2.1,
        st.2.2.2.push other)
  else (st.1, st.2.1, if lit < other then st.2.2.1.deleteBinary lit other else st.2.2.1, st.2.2.2)

theorem flwRun_bin (lit : Lit) (lv : Value) (st : FLS) (o : Lit) (es : List WEntry) :
    flwRun lit lv st (.bin o :: es) = flwRun lit lv (flwBin lit lv st o) es := by
  obtain ⟨irr, marks, s, marked⟩ := st
  conv => lhs; unfold flwRun
  unfold flwBin
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem flwBody_done (lit : Lit) (lv : Value) (ws : WVec) (a : Nat) (st : FLS) (p : Nat) (hp : p ≥ ws.size) :
    flwBody lit lv ws a (st.1, st.2.1, st.2.2.1, st.2.2.2, p) =
      pure (ForInStep.done (st.1, st.2.1, st.2.2.1, st.2.2.2, p)) := by
  unfold flwBody; simp [hp]

theorem flwBody_bin (lit : Lit) (lv : Value) (ws : WVec) (a : Nat) (st : FLS) (p : Nat) (hp : ¬ p ≥ ws.size)
    {o : Lit} (hw : ws.get! p = binaryWatch o) (ho : o.toNat < 2 ^ 31) :
    flwBody lit lv ws a (st.1, st.2.1, st.2.2.1, st.2.2.2, p) =
      pure (ForInStep.yield ((flwBin lit lv st o).1, (flwBin lit lv st o).2.1, (flwBin lit lv st o).2.2.1,
        (flwBin lit lv st o).2.2.2, p + 1)) := by
  have hb := binary_is_binary o ho
  have hl := watchLit_binary o ho
  unfold flwBody flwBin
  simp only [hp, ↓reduceIte, hw, hb, hl]
  by_cases h1 : (lv == 0 && st.2.2.1.value o == 0) = true
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (st.2.1.get! o.toNat != 0) = true
    · simp only [h2, ↓reduceIte]; split <;> rfl
    · simp only [h2, ↓reduceIte, Bool.false_eq_true]; split <;> rfl
  · simp only [h1, ↓reduceIte, Bool.false_eq_true]; split <;> rfl

theorem flwBody_large (lit : Lit) (lv : Value) (ws : WVec) (a : Nat) (st : FLS) (p : Nat) (hp : ¬ p ≥ ws.size)
    {b : Lit} (hw : ws.get! p = blockingWatch b) (hbw : b.toNat < 2 ^ 31) :
    flwBody lit lv ws a (st.1, st.2.1, st.2.2.1, st.2.2.2, p) =
      pure (ForInStep.yield (st.1, st.2.1, st.2.2.1, st.2.2.2, p + 1 + 1)) := by
  have hb := blocking_not_binary b hbw
  unfold flwBody
  simp only [hp, ↓reduceIte, hw, hb, Bool.false_eq_true]

theorem flw_loop (lit : Lit) (lv : Value) (ws : WVec) :
    ∀ (m a : Nat) (R : List WEntry) (st : FLS) (p : Nat),
      ws.data.toList.drop p = encodeWatches R → (∀ e ∈ R, e.WF) → ws.size ≤ p + m →
      ((forIn (m := Id) (List.range' a m) (st.1, st.2.1, st.2.2.1, st.2.2.2, p) (flwBody lit lv ws)).1,
        (forIn (m := Id) (List.range' a m) (st.1, st.2.1, st.2.2.1, st.2.2.2, p) (flwBody lit lv ws)).2.1,
        (forIn (m := Id) (List.range' a m) (st.1, st.2.1, st.2.2.1, st.2.2.2, p) (flwBody lit lv ws)).2.2.1,
        (forIn (m := Id) (List.range' a m) (st.1, st.2.1, st.2.2.1, st.2.2.2, p) (flwBody lit lv ws)).2.2.2.1) =
        flwRun lit lv st R := by
  intro m
  induction m with
  | zero =>
    intro a R st p hd _ hle
    have : R = [] := by
      apply encodeWatches_nil; rw [← hd]; apply List.drop_eq_nil_of_le; simpa [WVec.size] using hle
    subst this; rfl
  | succ m ih =>
    intro a R st p hd hwf hle
    rw [List.range'_succ, List.forIn_cons]
    by_cases hp : p ≥ ws.size
    · have hR : R = [] := by
        apply encodeWatches_nil; rw [← hd]; apply List.drop_eq_nil_of_le; simpa [WVec.size] using hp
      subst hR
      rw [flwBody_done lit lv ws a st p hp]
      rfl
    · have hpl : p < ws.data.toList.length := by simp [WVec.size] at hp; simpa using hp
      cases R with
      | nil =>
        exfalso; have : ws.data.toList.drop p = [] := by simpa [encodeWatches] using hd
        rw [List.drop_eq_nil_iff] at this; omega
      | cons e R =>
        cases e with
        | bin o =>
          have hd' : ws.data.toList.drop p = binaryWatch o :: encodeWatches R := by
            rw [hd]; simp [encodeWatches, WEntry.words]
          obtain ⟨_, h1, h2⟩ := drop_cons_getElem _ _ _ _ hd'
          have ho : o.toNat < 2 ^ 31 := hwf _ (List.mem_cons_self ..)
          have hw : ws.get! p = binaryWatch o := by rw [wvec_get!_eq ws p (by simpa using hpl)]; exact h1
          rw [flwBody_bin lit lv ws a st p hp hw ho, flwRun_bin]
          exact ih (a + 1) R (flwBin lit lv st o) (p + 1) h2 (fun e he => hwf e (List.mem_cons_of_mem _ he))
            (by omega)
        | large b r =>
          have hd' : ws.data.toList.drop p = blockingWatch b :: (largeWatch r :: encodeWatches R) := by
            rw [hd]; simp [encodeWatches, WEntry.words]
          obtain ⟨_, h1, h2⟩ := drop_cons_getElem _ _ _ _ hd'
          obtain ⟨_, _, h3⟩ := drop_cons_getElem _ _ _ _ h2
          have hbw : b.toNat < 2 ^ 31 := (hwf _ (List.mem_cons_self ..)).1
          have hw : ws.get! p = blockingWatch b := by rw [wvec_get!_eq ws p (by simpa using hpl)]; exact h1
          rw [flwBody_large lit lv ws a st p hp hw hbw]
          show _ = flwRun lit lv st R
          exact ih (a + 1) R st (p + 1 + 1) h3 (fun e he => hwf e (List.mem_cons_of_mem _ he)) (by omega)



theorem pairsOf_push2 (irr : U32Vec) (x y : Lit) (he : irr.size % 2 = 0) :
    pairsOf ((irr.push x).push y) = pairsOf irr ++ [(x, y)] := by
  unfold pairsOf
  have hs : ((irr.push x).push y).size / 2 = irr.size / 2 + 1 := by simp; omega
  rw [hs, List.range'_concat, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro i hi
    simp only [List.mem_range'] at hi
    have h1 : 2 * i < irr.size := by omega
    have h2 : 2 * i + 1 < irr.size := by omega
    simp [U32Vec.get!_push, h1, h2, show 2 * i < irr.size + 1 by omega, show 2 * i + 1 < irr.size + 1 by omega]
  · have h3 : 2 * (irr.size / 2) = irr.size := by omega
    simp [h3, U32Vec.get!_push]

/-- Invariant of one round of `flush_large_watches` after processing the entries `D`. -/
structure FLRI (lit : Lit) (lv : Value) (s : Solver) (irr0 : U32Vec) (marks0 : ByteArray) (D : List WEntry)
    (st : FLS) : Prop where
  strip : strip st.2.2.1 = strip s
  even : st.1.size % 2 = 0
  pairs : ∃ Q, pairsOf st.1 = pairsOf irr0 ++ Q ∧
    (∀ pr ∈ Q, pr.1 = lit ∧ WEntry.bin pr.2 ∈ D ∧ lv = 0 ∧ s.value pr.2 = 0 ∧ lit < pr.2) ∧
    (∀ b, WEntry.bin b ∈ D → lv = 0 → s.value b = 0 → lit < b → (lit, b) ∈ Q)
  msize : st.2.1.size = marks0.size
  marks : ∀ j, st.2.1.get! j ≠ 0 → ∃ o ∈ st.2.2.2.toList, o.toNat = j
  markedD : ∀ o ∈ st.2.2.2.toList, WEntry.bin o ∈ D ∧ lv = 0 ∧ s.value o = 0

theorem strip_value {s t : Solver} (h : strip t = strip s) (l : Lit) : t.value l = s.value l := by
  have hasg : t.asg = s.asg := by have h' := congrArg Solver.asg h; exact h'
  unfold value; rw [hasg]

theorem flwRun_inv (lit : Lit) (lv : Value) (s : Solver) (irr0 : U32Vec) (marks0 : ByteArray) :
    ∀ (R D : List WEntry) (st : FLS), FLRI lit lv s irr0 marks0 D st → FLRI lit lv s irr0 marks0 (D ++ R)
      (flwRun lit lv st R) := by
  intro R
  induction R with
  | nil => intro D st h; simpa [flwRun] using h
  | cons e R ih =>
    intro D st h
    cases e with
    | large b r =>
      have h' : FLRI lit lv s irr0 marks0 (D ++ [.large b r]) st := by
        obtain ⟨Q, hQ, hQ1, hQ2⟩ := h.pairs
        refine ⟨h.strip, h.even, ⟨Q, hQ, fun pr hpr => ?_, fun b' hb' => ?_⟩, h.msize, h.marks, fun o ho => ?_⟩
        · obtain ⟨a1, a2, a3⟩ := hQ1 pr hpr; exact ⟨a1, by simp [a2], a3⟩
        · have : WEntry.bin b' ∈ D := by simpa using hb'
          exact hQ2 b' this
        · obtain ⟨a1, a2⟩ := h.markedD o ho; exact ⟨by simp [a1], a2⟩
      have := ih (D ++ [.large b r]) st h'
      simpa [flwRun] using this
    | bin o =>
      rw [flwRun_bin]
      have hv : st.2.2.1.value o = s.value o := strip_value h.strip o
      have h' : FLRI lit lv s irr0 marks0 (D ++ [.bin o]) (flwBin lit lv st o) := by
        obtain ⟨Q, hQ, hQ1, hQ2⟩ := h.pairs
        have hDel : strip (if lit < o then st.2.2.1.deleteBinary lit o else st.2.2.1) = strip s := by
          split
          · rw [strip_deleteBinary]; exact h.strip
          · exact h.strip
        have keepQ : ∀ (Q' : List (Lit × Lit)), Q' = Q →
            (∀ pr ∈ Q', pr.1 = lit ∧ WEntry.bin pr.2 ∈ D ++ [.bin o] ∧ lv = 0 ∧ s.value pr.2 = 0 ∧ lit < pr.2) := by
          intro Q' e pr hpr; subst e
          obtain ⟨a1, a2, a3⟩ := hQ1 pr hpr; exact ⟨a1, by simp [a2], a3⟩
        unfold flwBin
        by_cases h1 : (lv == 0 && st.2.2.1.value o == 0) = true
        · rw [ite_eq_left h1]
          have hlv : lv = 0 := by simp at h1; exact h1.1
          have hov : s.value o = 0 := by rw [← hv]; simp at h1; exact h1.2
          by_cases h2 : (st.2.1.get! o.toNat != 0) = true
          · rw [ite_eq_left h2]
            obtain ⟨o', ho', ho'e⟩ := h.marks o.toNat (by simpa using h2)
            have hoo : o' = o := UInt32.toNat_inj.mp ho'e
            subst hoo
            obtain ⟨hoD, _, _⟩ := h.markedD o' ho'
            refine ⟨hDel, h.even, ⟨Q, hQ, keepQ Q rfl, fun b hb hl hbv hlt => ?_⟩, h.msize, h.marks,
              fun x hx => ?_⟩
            · simp only [List.mem_append, List.mem_singleton] at hb
              rcases hb with hb | hb
              · exact hQ2 b hb hl hbv hlt
              · cases hb; exact hQ2 _ hoD hl hbv hlt
            · obtain ⟨a1, a2⟩ := h.markedD x hx; exact ⟨by simp [a1], a2⟩
          · rw [ite_eq_right h2]
            refine ⟨h.strip, ?_, ?_, by rw [ByteArray.size_set!']; exact h.msize, fun j hj => ?_, fun x hx => ?_⟩
            · have he := h.even
              split <;> simp only [U32Vec.size_push] <;> omega
            · by_cases hlt : lit < o
              · refine ⟨Q ++ [(lit, o)], ?_, fun pr hpr => ?_, fun b hb hl hbv hlt' => ?_⟩
                · rw [ite_eq_left hlt, pairsOf_push2 _ _ _ h.even, hQ]; simp
                · simp only [List.mem_append, List.mem_singleton] at hpr
                  rcases hpr with hpr | hpr
                  · exact keepQ Q rfl pr hpr
                  · subst hpr; exact ⟨rfl, by simp, hlv, hov, hlt⟩
                · simp only [List.mem_append, List.mem_singleton] at hb
                  rcases hb with hb | hb
                  · exact List.mem_append_left _ (hQ2 b hb hl hbv hlt')
                  · cases hb; simp
              · refine ⟨Q, by rw [ite_eq_right hlt]; exact hQ, keepQ Q rfl, fun b hb hl hbv hlt' => ?_⟩
                simp only [List.mem_append, List.mem_singleton] at hb
                rcases hb with hb | hb
                · exact hQ2 b hb hl hbv hlt'
                · cases hb; exact absurd hlt' hlt
            · rw [ByteArray.get!_set!] at hj
              split at hj
              · rename_i hjo; exact ⟨o, by simp, hjo.1⟩
              · obtain ⟨x, hx, hxe⟩ := h.marks j hj; exact ⟨x, by simp [hx], hxe⟩
            · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | hx
              · obtain ⟨a1, a2⟩ := h.markedD x hx; exact ⟨by simp [a1], a2⟩
              · subst hx; exact ⟨by simp, hlv, hov⟩
        · rw [ite_eq_right h1]
          refine ⟨hDel, h.even, ⟨Q, hQ, keepQ Q rfl, fun b hb hl hbv hlt => ?_⟩, h.msize, h.marks, fun x hx => ?_⟩
          · simp only [List.mem_append, List.mem_singleton] at hb
            rcases hb with hb | hb
            · exact hQ2 b hb hl hbv hlt
            · cases hb; exfalso; apply h1; simp [hl, hv, hbv]
          · obtain ⟨a1, a2⟩ := h.markedD x hx; exact ⟨by simp [a1], a2⟩
      have := ih (D ++ [.bin o]) _ h'
      simpa using this

theorem reset_marks : ∀ (L : List Lit) (M : ByteArray), (∀ j, M.get! j ≠ 0 → ∃ o ∈ L, o.toNat = j) →
    (forIn (m := Id) L M fun o (m : ByteArray) => pure (ForInStep.yield (m.set! o.toNat 0))).size = M.size ∧
    ∀ j, (forIn (m := Id) L M fun o (m : ByteArray) => pure (ForInStep.yield (m.set! o.toNat 0))).get! j = 0 := by
  intro L
  induction L with
  | nil =>
    intro M h
    refine ⟨rfl, fun j => ?_⟩
    show M.get! j = 0
    exact Classical.byContradiction fun hj => by obtain ⟨o, ho, _⟩ := h j hj; simp at ho
  | cons x L ih =>
    intro M h
    rw [List.forIn_cons]
    show (forIn (m := Id) L (M.set! x.toNat 0) _).size = M.size ∧
      ∀ j, (forIn (m := Id) L (M.set! x.toNat 0) _).get! j = 0
    have := ih (M.set! x.toNat 0) (fun j hj => by
      rw [ByteArray.get!_set!] at hj
      split at hj
      · exact absurd rfl hj
      · rename_i hne
        obtain ⟨o, ho, hoe⟩ := h j hj
        simp only [List.mem_cons] at ho
        rcases ho with rfl | ho
        · exfalso; apply hne; refine ⟨hoe, ?_⟩
          exact Classical.byContradiction fun hb => hj (ByteArray.get!_oob _ _ (by rw [← hoe]; exact hb))
        · exact ⟨o, ho, hoe⟩)
    rw [ByteArray.size_set!'] at this
    exact this

/-- Invariant of the outer loop of `flush_large_watches` before literal `L`. -/
def FLO (s : Solver) (L : Nat) (st : U32Vec × ByteArray × Array WVec × Solver) : Prop :=
  strip st.2.2.2 = strip { s with marks := .empty, watches := #[] } ∧
  st.2.1.size = s.marks.size ∧ (∀ j, st.2.1.get! j = 0) ∧
  st.2.2.1.size = s.watches.size ∧ (∀ j, j < L → (st.2.2.1[j]!).data.size = 0) ∧
  (∀ j, L ≤ j → st.2.2.1[j]! = s.watches[j]!) ∧ st.1.size % 2 = 0 ∧
  (∀ pr ∈ pairsOf st.1, s.BinWatched pr.1 pr.2 ∧ s.value pr.1 = 0 ∧ s.value pr.2 = 0 ∧ pr.1 < pr.2) ∧
  (∀ a b, a.toNat < L → s.BinWatched a b → s.value a = 0 → s.value b = 0 → a < b → (a, b) ∈ pairsOf st.1)

theorem flo_step {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) (l : Nat) (hl : l < 2 * s.vars.toNat)
    (st : U32Vec × ByteArray × Array WVec × Solver) (h : FLO s l st) :
    FLO s (l + 1)
      ((forIn (m := Id) [:st.2.2.1[l]!.size] (st.1, st.2.1, st.2.2.2, (#[] : Array Lit), 0)
          (flwBody (UInt32.ofNat l) (st.2.2.2.value (UInt32.ofNat l)) st.2.2.1[l]!)).1,
        forIn (m := Id) (forIn (m := Id) [:st.2.2.1[l]!.size] (st.1, st.2.1, st.2.2.2, (#[] : Array Lit), 0)
          (flwBody (UInt32.ofNat l) (st.2.2.2.value (UInt32.ofNat l)) st.2.2.1[l]!)).2.2.2.1
          (forIn (m := Id) [:st.2.2.1[l]!.size] (st.1, st.2.1, st.2.2.2, (#[] : Array Lit), 0)
            (flwBody (UInt32.ofNat l) (st.2.2.2.value (UInt32.ofNat l)) st.2.2.1[l]!)).2.1
          (fun o (m : ByteArray) => pure (ForInStep.yield (m.set! o.toNat 0))),
        st.2.2.1.set! l WVec.empty,
        (forIn (m := Id) [:st.2.2.1[l]!.size] (st.1, st.2.1, st.2.2.2, (#[] : Array Lit), 0)
          (flwBody (UInt32.ofNat l) (st.2.2.2.value (UInt32.ofNat l)) st.2.2.1[l]!)).2.2.1) := by
  obtain ⟨irr, marks, wss, s'⟩ := st
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := h
  dsimp only at f1 f2 f3 f4 f5 f6 f7 f8 f9 ⊢
  have hvb := hs.ws.varsBound
  have hlit : (UInt32.ofNat l).toNat = l := by simp; omega
  generalize hlitd : UInt32.ofNat l = lit at hlit ⊢
  have hws : wss[l]! = s.watches[l]! := f6 l (Nat.le_refl _)
  have hR : parseWatches (wss[l]!).data.toList = s.entries lit := by
    rw [hws]; unfold entries watchesOf; rw [hlit]
  have hv : ∀ x, s'.value x = s.value x := fun x => strip_value f1 x
  have hWok : WordsOK (wss[l]!).data.toList := by
    rw [hws]; have := hs.ws.words lit; unfold watchesOf at this; rw [hlit] at this; exact this
  have hloop := flw_loop lit (s'.value lit) (wss[l]!) (wss[l]!).size 0 (parseWatches (wss[l]!).data.toList)
    (irr, marks, s', #[]) 0 (by simp; exact (encode_parse _ hWok).symm) (parse_wf _) (by omega)
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  generalize forIn (m := Id) (List.range' 0 (wss[l]!).size) (irr, marks, s', (#[] : Array Lit), 0)
    (flwBody lit (s'.value lit) wss[l]!) = r at hloop ⊢
  obtain ⟨irr', marks', s'', marked, p⟩ := r
  simp only at hloop
  have hinv := flwRun_inv lit (s'.value lit) s' irr marks (parseWatches (wss[l]!).data.toList) []
    (irr, marks, s', #[]) ⟨rfl, f7, ⟨[], by simp, fun pr hpr => by simp at hpr, fun b hb => by simp at hb⟩,
      rfl, fun j hj => absurd (f3 j) hj, fun o ho => by simp at ho⟩
  rw [← hloop] at hinv
  simp only [List.nil_append] at hinv
  obtain ⟨i1, i2, ⟨Q, hQ, hQ1, hQ2⟩, i4, i5, i6⟩ := hinv
  dsimp only at i1 i2 hQ hQ1 hQ2 i4 i5 i6 ⊢
  obtain ⟨m1, m2⟩ := reset_marks marked.toList marks' i5
  refine ⟨by rw [i1, f1], by rw [← Array.forIn_toList, m1, i4, f2], fun j => by rw [← Array.forIn_toList]; exact m2 j,
    by simp [f4], fun j hj => ?_, fun j hj => ?_, i2, fun pr hpr => ?_, fun a b ha hab hav hbv hlt => ?_⟩
  · by_cases e : j = l
    · subst e
      by_cases hlt : j < wss.size
      · rw [Array.getElem!_set!_self _ _ _ hlt]; rfl
      · rw [getElem!_neg _ _ (by simp; omega)]; rfl
    · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm e)]; exact f5 j (by omega)
  · rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]; exact f6 j (by omega)
  · rw [hQ] at hpr
    rcases List.mem_append.mp hpr with hpr | hpr
    · exact f8 pr hpr
    · obtain ⟨a1, a2, a3, a4, a5⟩ := hQ1 pr hpr
      rw [hR] at a2
      refine ⟨by rw [a1]; exact a2, by rw [a1, ← hv]; exact a3, by rw [← hv]; exact a4, by rw [a1]; exact a5⟩
  · rw [hQ]
    by_cases hal : a.toNat < l
    · exact List.mem_append_left _ (f9 a b hal hab hav hbv hlt)
    · have hae : a = lit := UInt32.toNat_inj.mp (by omega)
      subst hae
      apply List.mem_append_right
      exact hQ2 b (by rw [hR]; exact hab) (by rw [hv]; exact hav) (by rw [hv]; exact hbv) hlt

/-- The outcome of `flush_large_watches` with saved irredundant binary clauses. -/
def FLSpec (s : Solver) (r : U32Vec × Solver) : Prop :=
  strip r.2 = strip { s with watches := r.2.watches } ∧ r.2.watches.size = s.watches.size ∧
  (∀ l, l < 2 * s.vars.toNat → (r.2.watches[l]!).data.size = 0) ∧
  (∀ l, 2 * s.vars.toNat ≤ l → r.2.watches[l]! = s.watches[l]!) ∧ r.1.size % 2 = 0 ∧
  (∀ pr ∈ pairsOf r.1, s.BinWatched pr.1 pr.2 ∧ s.value pr.1 = 0 ∧ s.value pr.2 = 0 ∧ pr.1 < pr.2) ∧
  (∀ a b, a.toNat < 2 * s.vars.toNat → s.BinWatched a b → s.value a = 0 → s.value b = 0 → a < b →
    (a, b) ∈ pairsOf r.1)

theorem flw_main {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) (hmk : MarksClean s) :
    FLSpec s ((do
    let __s ← forIn [:2 * s.vars.toNat] (U32Vec.empty, s.marks, s.watches, { s with marks := .empty, watches := #[] })
      fun l (__s : U32Vec × ByteArray × Array WVec × Solver) => do
        let __s_1 ← forIn [:__s.2.2.1[l]!.size] (__s.1, __s.2.1, __s.2.2.2, (#[] : Array Lit), 0)
          (flwBody (UInt32.ofNat l) (__s.2.2.2.value (UInt32.ofNat l)) __s.2.2.1[l]!)
        let __s_2 ← forIn __s_1.2.2.2.1 __s_1.2.1 fun o (m : ByteArray) => pure (ForInStep.yield (m.set! o.toNat 0))
        pure (ForInStep.yield (__s_1.1, __s_2, __s.2.2.1.set! l WVec.empty, __s_1.2.2.1))
    pure (__s.1, { __s.2.2.2 with marks := __s.2.1, watches := __s.2.2.1 })) : Id (U32Vec × Solver)) := by
  refine id_bind_inv (Q := FLO s (2 * s.vars.toNat)) ?_ ?_
  · apply forIn_range_all (FLO s) _ _ ?_ _ ?_
    · intro j st hj hst
      exact ⟨_, rfl, flo_step hs j hj st hst⟩
    · refine ⟨rfl, rfl, hmk.1, rfl, fun j hj => absurd hj (by omega), fun _ _ => rfl, rfl, fun pr hpr => ?_,
        fun a b ha => absurd ha (by omega)⟩
      simp [pairsOf] at hpr
      obtain ⟨a, ha, _⟩ := hpr
      have h0 : U32Vec.empty.size = 0 := rfl
      omega
  · intro st hst
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := hst
    have hm : st.2.1 = s.marks := ByteArray.ext_get! _ _ f2 (fun j => by rw [f3, hmk.1])
    refine ⟨?_, f4, f5, f6, f7, f8, f9⟩
    show strip { st.2.2.2 with marks := st.2.1, watches := st.2.2.1 } = _
    have := congrArg (fun x : Solver => ({ x with marks := st.2.1, watches := st.2.2.1 } : Solver)) f1
    rw [hm] at this ⊢
    exact this

/-- `flush_large_watches` with saved irredundant binary clauses (`dense.c`). -/
theorem flushLargeWatchesIrredundant_spec {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s)
    (hmk : MarksClean s) : FLSpec s s.flushLargeWatchesIrredundant := by
  unfold flushLargeWatchesIrredundant
  exact flw_main hs hmk

/-! ### The walker's counters -/

theorem arr_modify_get! (a : Array WVec) (i j : Nat) (f : WVec → WVec) :
    (a.modify i f)[j]! = if i = j ∧ j < a.size then f a[j]! else a[j]! := by
  by_cases hj : j < a.size
  · rw [getElem!_pos (a.modify i f) j (by simp [hj]), Array.getElem_modify, getElem!_pos a j hj]
    by_cases hij : i = j <;> simp [hij, hj]
  · rw [getElem!_neg (a.modify i f) j (by simp [hj]), getElem!_neg a j hj]; simp [hj]

theorem largeWatch_not_binary (r : Ref) : watchIsBinary (largeWatch r) = false := by
  simp only [watchIsBinary, largeWatch, WATCH_BINARY_BIT, bne_eq_false_iff_eq]; bv_k

/-- The walker's watch lists: only non-binary words are added to the lists of the first `n`
  literals, the other lists are unchanged. -/
def WssFr (n : Nat) (W0 W : Array WVec) : Prop :=
  W.size = W0.size ∧
  (∀ l, l < n → ∀ w ∈ (W[l]!).data.toList, w ∈ (W0[l]!).data.toList ∨ watchIsBinary w = false) ∧
  (∀ l, n ≤ l → W[l]! = W0[l]!)

theorem WssFr.refl (n : Nat) (W : Array WVec) : WssFr n W W :=
  ⟨rfl, fun _ _ _ h => Or.inl h, fun _ _ => rfl⟩

theorem WssFr.trans {n : Nat} {W0 W1 W2 : Array WVec} (h1 : WssFr n W0 W1) (h2 : WssFr n W1 W2) : WssFr n W0 W2 := by
  refine ⟨h2.1.trans h1.1, fun l hl w hw => ?_, fun l hl => (h2.2.2 l hl).trans (h1.2.2 l hl)⟩
  rcases h2.2.1 l hl w hw with h | h
  · exact h1.2.1 l hl w h
  · exact Or.inr h

theorem WssFr.push {n : Nat} {W0 W : Array WVec} (h : WssFr n W0 W) {i : Nat} (hi : i < n) (r : Ref) :
    WssFr n W0 (W.modify i (·.push (largeWatch r))) := by
  refine ⟨by simp [h.1], fun l hl w hw => ?_, fun l hl => ?_⟩
  · rw [arr_modify_get!] at hw
    split at hw
    · simp only [WVec.push, Array.toList_push, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | hw
      · exact h.2.1 l hl w hw
      · subst hw; exact Or.inr (largeWatch_not_binary r)
    · exact h.2.1 l hl w hw
  · rw [arr_modify_get!, ite_eq_right (by omega)]; exact h.2.2 l hl

theorem connectBinaryCounters_wss (irr : U32Vec) (values : ByteArray) (refs : U32Vec) (wss : Array WVec)
    (counts poss unsat : Array UInt32) (n : Nat)
    (hirr : ∀ b, b < irr.size / 2 → (irr.get! (2 * b)).toNat < n ∧ (irr.get! (2 * b + 1)).toNat < n) :
    WssFr n wss (connectBinaryCounters irr values refs wss counts poss unsat).wss := by
  unfold connectBinaryCounters
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun st : U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 × Nat =>
    WssFr n wss st.2.1) ?_ (fun st h => h)
  apply forIn_range_inv' (fun st : U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 × Nat =>
    WssFr n wss st.2.1) _ _ ?_ _ (WssFr.refl n wss)
  intro b st hb h
  obtain ⟨h1, h2⟩ := hirr b hb
  split
  · exact h
  · split
    · exact (h.push h1 _).push h2 _
    · exact (h.push h1 _).push h2 _


theorem GSet.refl (a : Arena) : GSet a a := ⟨rfl, fun _ _ => rfl, fun _ _ => Or.inl rfl⟩

theorem GSet.trans {a b c : Arena} (hl : a.Layout) (h1 : GSet a b) (h2 : GSet b c) : GSet a c := by
  have hch := h1.chain hl
  refine ⟨h2.wsize.trans h1.wsize, fun j hj => ?_, fun x hx => ?_⟩
  · rw [h2.other j (by rw [hch]; exact hj), h1.other j hj]
  · have hx' : x ∈ b.chain 0 b.sizeWards := by rw [hch]; exact hx
    rcases h1.hdr x hx with e1 | e1 <;> rcases h2.hdr x hx' with e2 | e2
    · exact Or.inl (e2.trans e1)
    · exact Or.inr (by rw [e2, e1])
    · exact Or.inr (by rw [e2, e1])
    · exact Or.inr (by rw [e2, e1, UInt32.or_assoc, UInt32.or_self])

theorem strip_markRemovedLiterals (s : Solver) (lits : Array Lit) :
    strip (s.markRemovedLiterals lits) = strip s := by
  unfold markRemovedLiterals
  rw [← Array.foldl_toList]
  suffices h : ∀ (L : List Lit) (u : Solver), strip (L.foldl markRemovedLiteral u) = strip u from h _ _
  intro L
  induction L with
  | nil => intro u; rfl
  | cons x L ih => intro u; simp only [List.foldl_cons]; rw [ih, strip_markRemovedLiteral]

theorem markClauseAsGarbage_irr_strip (s : Solver) (c : Ref) (hred : s.arena.redundant c = false) :
    strip (s.markClauseAsGarbage c) = strip { s with arena := s.arena.setGarbage c true } := by
  unfold markClauseAsGarbage decClause
  simp only [hred, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
  have h1 := strip_markRemovedLiterals s (s.arena.lits c)
  generalize s.markRemovedLiterals (s.arena.lits c) = u at h1 ⊢
  have ha : u.arena = s.arena := by have h' := congrArg Solver.arena h1; exact h'
  show strip { u with stats := _, arena := _ } = _
  have e1 : strip { u with stats := (u.decClause false false).stats, arena := u.arena.setGarbage c true } =
      { strip u with arena := u.arena.setGarbage c true } := rfl
  have e2 : strip { s with arena := s.arena.setGarbage c true } =
      { strip s with arena := s.arena.setGarbage c true } := rfl
  rw [e2, ← h1, ← ha]
  exact e1

/-- The solver after `connect_large_counters` marked satisfied irredundant clauses as garbage. -/
structure CLFr (s u : Solver) : Prop where
  strip : strip u = strip { s with arena := u.arena }
  gset : GSet s.arena u.arena
  gsat : ∀ x ∈ s.arena.chain 0 s.arena.sizeWards, u.arena.garbage x = true → s.arena.garbage x = false →
    s.arena.redundant x = false ∧ ∃ l ∈ s.arena.litsL x, s.IsTrue l

theorem CLFr.refl (s : Solver) : CLFr s s :=
  ⟨rfl, GSet.refl _, fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by simp)⟩

theorem CLFr.step {s u : Solver} (hl : s.arena.Layout) (h : CLFr s u) {c : Ref}
    (hc : c ∈ s.arena.chain 0 s.arena.sizeWards) (hg : u.arena.garbage c = false)
    (hr : u.arena.redundant c = false) {i : Nat} (hi : i < (u.arena.size c).toNat)
    (ht : vTrue (u.value (u.arena.lit c i)) = true) : CLFr s (u.markClauseAsGarbage c) := by
  have hlu : u.arena.Layout := h.gset.layout hl
  have hch : u.arena.chain 0 u.arena.sizeWards = s.arena.chain 0 s.arena.sizeWards := h.gset.chain hl
  have hcu : c ∈ u.arena.chain 0 u.arena.sizeWards := by rw [hch]; exact hc
  obtain ⟨g1, g2, g3⟩ := setGarbage_gset hlu hcu
  have hst := markClauseAsGarbage_irr_strip u c hr
  have harena : (u.markClauseAsGarbage c).arena = u.arena.setGarbage c true := congrArg Solver.arena hst
  have hv : ∀ l, u.value l = s.value l := fun l => strip_value h.strip l
  refine ⟨?_, ?_, fun x hx hgx hgs => ?_⟩
  · rw [hst]
    have := congrArg (fun y : Solver => ({ y with arena := u.arena.setGarbage c true } : Solver)) h.strip
    rw [harena]; exact this
  · rw [harena]; exact h.gset.trans hl g1
  · rw [harena] at hgx
    by_cases e : x = c
    · subst e
      obtain ⟨f1, _, _⟩ := h.gset.flags hx
      obtain ⟨_, _, f3⟩ := h.gset.size hl hx
      refine ⟨by rw [← f1]; exact hr, ⟨u.arena.lit x i, ?_, ?_⟩⟩
      · rw [← f3]; exact lit_mem_litsL _ _ _ hi
      · have : s.value (u.arena.lit x i) = VAL_TRUE := by
          rw [← hv]; simpa [vTrue, VAL_TRUE] using ht
        exact this
    · have hw := g3 x (by rw [hch]; exact hx) e
      have : u.arena.garbage x = true := by unfold garbage flag at *; rw [← hw]; exact hgx
      exact h.gsat x hx this hgs

theorem sat_loop (u : Solver) (c : Ref) (n : Nat) :
    (forIn (m := Id) [:n] false fun i (sat : Bool) =>
      if vTrue (u.value (u.arena.lit c i)) = true then pure (ForInStep.done true)
      else pure (ForInStep.yield sat)) = true →
    ∃ i, i < n ∧ vTrue (u.value (u.arena.lit c i)) = true := by
  apply forIn_range_inv' (fun b : Bool => b = true → ∃ i, i < n ∧ vTrue (u.value (u.arena.lit c i)) = true) _ _ ?_ _
    (fun h => absurd h (by simp))
  intro i b hi hb
  split
  · rename_i h; exact fun _ => ⟨i, hi, h⟩
  · exact hb

theorem lit_loop (u : Solver) (c : Ref) (values : ByteArray) (cr : Nat) (n : Nat) (W0 : Array WVec)
    (hlit : ∀ i, i < (u.arena.size c).toNat → (u.arena.lit c i).toNat < n) :
    ∀ (W : Array WVec), WssFr n W0 W →
    WssFr n W0 (forIn (m := Id) [:(u.arena.size c).toNat] (W, (0 : UInt32), (0 : UInt32)) fun i
        (st : Array WVec × UInt32 × UInt32) =>
      if (values.get! (UInt32.toNat (u.arena.lit c i)) == 0) = true then pure (ForInStep.yield (st.1, st.2.1, st.2.2))
      else if vTrue (values.get! (UInt32.toNat (u.arena.lit c i))) = true then
        pure (ForInStep.yield (st.1.modify (UInt32.toNat (u.arena.lit c i)) fun x =>
          x.push (largeWatch (UInt32.ofNat cr)), st.2.1 + 1, st.2.2 + 1))
      else pure (ForInStep.yield (st.1.modify (UInt32.toNat (u.arena.lit c i)) fun x =>
          x.push (largeWatch (UInt32.ofNat cr)), st.2.1, st.2.2 + 1))).1 := by
  intro W hW
  apply forIn_range_inv' (fun st : Array WVec × UInt32 × UInt32 => WssFr n W0 st.1) _ _ ?_ _ hW
  intro i st hi h
  split
  · exact h
  · split
    · exact h.push (hlit i hi) _
    · exact h.push (hlit i hi) _


theorem connectLargeCounters_spec (values : ByteArray) (s : Solver) (refs : U32Vec) (wss : Array WVec)
    (counts poss unsat : Array UInt32) (cref : Nat) (wsize : Float) (n : Nat) (W0 : Array WVec) (hl : s.arena.Layout)
    (hlitS : ∀ c ∈ s.arena.chain 0 s.arena.sizeWards, s.arena.garbage c = false → ∀ x ∈ s.arena.litsL c, x.toNat < n)
    (hW : WssFr n W0 wss) :
    CLFr s (connectLargeCounters values s refs wss counts poss unsat cref wsize).1 ∧
    WssFr n W0 (connectLargeCounters values s refs wss counts poss unsat cref wsize).2.wss := by
  unfold connectLargeCounters
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun st : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 ×
    Nat × Float => CLFr s st.1 ∧ WssFr n W0 st.2.2.1)
    (P := fun r : Solver × WConn => CLFr s r.1 ∧ WssFr n W0 r.2.wss) ?_ (fun st h => h)
  rw [← Array.forIn_toList]
  apply forIn_list_inv_mem (fun st : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 ×
    Nat × Float => CLFr s st.1 ∧ WssFr n W0 st.2.2.1) _ _ ?_ _ ⟨CLFr.refl s, hW⟩
  intro c hc st hst
  have hc' : c ∈ s.arena.chain 0 s.arena.sizeWards := by simpa [clauseRefsFrom_eq] using hc
  split
  · exact hst
  split
  · exact hst
  split
  · exact hst
  rename_i hlast hgar hred
  have hgar' : st.1.arena.garbage c = false := by simpa using hgar
  have hred' : st.1.arena.redundant c = false := by simpa using hred
  show (fun st' : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 × Nat × Float =>
    CLFr s st'.1 ∧ WssFr n W0 st'.2.2.1) (ForInStep.value (if _ = true then _ else _))
  split
  · rename_i hsat
    obtain ⟨i, hi, hti⟩ := sat_loop st.1 c _ hsat
    exact ⟨hst.1.step hl hc' hgar' hred' hi hti, hst.2⟩
  · have hgs : s.arena.garbage c = false := by
      cases e : s.arena.garbage c
      · rfl
      · have := (hst.1.gset.flags hc').2.2 e; rw [hgar'] at this; exact absurd this (by simp)
    have hlit' : ∀ i, i < (st.1.arena.size c).toNat → (st.1.arena.lit c i).toNat < n := by
      intro i hi
      obtain ⟨_, _, f3⟩ := hst.1.gset.size hl hc'
      apply hlitS c hc' hgs
      rw [← f3]; exact lit_mem_litsL _ _ _ hi
    have hloop := lit_loop st.1 c values st.2.2.2.2.2.2.1 n W0 hlit' st.2.2.1 hst.2
    show (fun st' : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 × Nat × Float =>
      CLFr s st'.1 ∧ WssFr n W0 st'.2.2.1) (ForInStep.value (if _ = true then _ else _))
    split
    · exact ⟨hst.1, hloop⟩
    · exact ⟨hst.1, hloop⟩

/-! ### The dense mode part of the walker -/

theorem exportBestValues_eq (s : Solver) (vars : Nat) (bv : ByteArray) :
    s.exportBestValues vars bv = { s with asg := { s.asg with phaseSaved := (s.exportBestValues vars bv).asg.phaseSaved } } :=
  rfl

theorem saveFinalMinimum_eq (s : Solver) (vars : Nat) (i : UInt32) (w : Walker) :
    s.saveFinalMinimum vars i w =
      { s with asg := { s.asg with phaseSaved := (s.saveFinalMinimum vars i w).asg.phaseSaved } } := by
  unfold saveFinalMinimum
  split
  · exact exportBestValues_eq _ _ _
  · rfl

theorem walkSearch_spec (u : Solver) (irr : U32Vec) (clauses random : UInt64) (vars : Nat)
    (values bestValues : ByteArray) (lc : WConn) :
    ∃ (p : ByteArray) (ov : Bool) (st : Counters), (u.overflowed = true → ov = true) ∧
      walkSearch u irr clauses random vars values bestValues lc =
        { u with overflowed := ov, stats := st, asg := { u.asg with phaseSaved := p }, watches := lc.wss } := by
  unfold walkSearch
  dsimp only
  rw [saveFinalMinimum_eq]
  split
  · exact ⟨_, true, _, fun _ => rfl, rfl⟩
  · exact ⟨_, u.overflowed, _, id, rfl⟩

theorem walkSearch_ex {s1 : Solver} {n : Nat} {W0 : Array WVec} (u : Solver) (irr : U32Vec) (clauses random : UInt64)
    (vars : Nat) (values bestValues : ByteArray) (lc : WConn) (hC : CLFr s1 u) (hW : WssFr n W0 lc.wss) :
    ∃ (u' : Solver) (W : Array WVec) (p : ByteArray) (ov : Bool) (st : Counters),
      CLFr s1 u' ∧ WssFr n W0 W ∧ (s1.overflowed = true → ov = true) ∧
      walkSearch u irr clauses random vars values bestValues lc =
        { u' with overflowed := ov, stats := st, asg := { u'.asg with phaseSaved := p }, watches := W } := by
  obtain ⟨p, ov, st, h1, h2⟩ := walkSearch_spec u irr clauses random vars values bestValues lc
  have hov : u.overflowed = s1.overflowed := by have h' := congrArg Solver.overflowed hC.strip; exact h'
  exact ⟨u, lc.wss, p, ov, st, hC, hW, fun e => h1 (hov ▸ e), h2⟩

theorem walkMid_spec (irr : U32Vec) (s : Solver) (n : Nat)
    (hirr : ∀ b, b < irr.size / 2 → (irr.get! (2 * b)).toNat < n ∧ (irr.get! (2 * b + 1)).toNat < n)
    (hl : s.arena.Layout)
    (hlitS : ∀ c ∈ s.arena.chain 0 s.arena.sizeWards, s.arena.garbage c = false → ∀ x ∈ s.arena.litsL c, x.toNat < n) :
    ∃ (u : Solver) (W : Array WVec) (p : ByteArray) (ov : Bool) (st : Counters),
      CLFr { s with watching := false, watches := #[] } u ∧ WssFr n s.watches W ∧ (s.overflowed = true → ov = true) ∧
      walkMid irr s = { u with overflowed := ov, stats := st, asg := { u.asg with phaseSaved := p }, watches := W } := by
  unfold walkMid
  dsimp only
  exact walkSearch_ex _ _ _ _ _ _ _ _
    (connectLargeCounters_spec _ { s with watching := false, watches := #[] } _ _ _ _ _ _ _ n s.watches hl hlitS (connectBinaryCounters_wss _ _ _ _ _ _ _ n hirr)).1
    (connectLargeCounters_spec _ { s with watching := false, watches := #[] } _ _ _ _ _ _ _ n s.watches hl hlitS (connectBinaryCounters_wss _ _ _ _ _ _ _ n hirr)).2

/-! ### The walk never clears `notPorted` (no invariants needed) -/

theorem markFixedLiteral_np (s : Solver) (lit : Lit) : (s.markFixedLiteral lit).notPorted = s.notPorted := by
  have := markFixedLiteral_anaSide s lit
  simp only [anaSide, Prod.mk.injEq] at this
  exact this.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem propLoop_np (ignore : Option Ref) (beyond probing jump : Bool) (level : UInt32) (notLit : Lit) :
    ∀ (ws : WVec) (p q : Nat) (a : Asg) (arena : Arena) (delayed : U32Vec) (s : Solver) (ticks : UInt64)
      (res : Option CRef),
    (propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res).s.notPorted = s.notPorted := by
  intro ws p q a arena delayed s ticks res
  fun_induction propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res
  all_goals first
    | rfl
    | (rename_i ih; rw [ih]; done)
    | (rename_i ih; rw [ih]; dsimp (config := {zetaDelta := true}) only; split <;> simp only [markFixedLiteral_np])

theorem propLoop_np' (ignore : Option Ref) (beyond probing jump : Bool) (level : UInt32) (notLit : Lit)
    (ws : WVec) (p q : Nat) (a : Asg) (arena : Arena) (delayed : U32Vec) (s : Solver) (ticks : UInt64)
    (res : Option CRef) (r : PropResult)
    (h : propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res = r) :
    r.s.notPorted = s.notPorted := h ▸ propLoop_np ignore beyond probing jump level notLit ws p q a arena delayed s ticks res

theorem propagateLiteral_np (s : Solver) (ig : Option Ref) (b : Bool) (lit : Lit) :
    (s.propagateLiteral ig b lit).1.notPorted = s.notPorted := by
  unfold propagateLiteral
  dsimp only
  exact propLoop_np _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem searchPropagateLoop_np (bound : Nat) : ∀ (s : Solver) (i : Nat),
    (searchPropagateLoop bound s i).1.notPorted = s.notPorted := by
  intro s i
  fun_induction searchPropagateLoop bound s i with
  | case1 s i h lit s' res hp hr => rw [← propagateLiteral_np s none false lit, hp]
  | case2 s i h lit s' res hp hr ih => rw [ih, ← propagateLiteral_np s none false lit, hp]
  | case3 s i h => rfl

theorem updateConflictsAndTrail_np (s : Solver) (c : Option CRef) (f cc : Bool) :
    (s.updateConflictsAndTrail c f cc).notPorted = s.notPorted := by
  unfold updateConflictsAndTrail
  split
  · dsimp only; split <;> (try split) <;> (try split) <;> rfl
  · split <;> rfl

theorem searchPropagate_np (s : Solver) : s.searchPropagate.1.notPorted = s.notPorted := by
  rw [searchPropagate_eq]
  have h := searchPropagateLoop_np s.vars.toNat { s with ticks := 0 } s.propagate
  generalize searchPropagateLoop s.vars.toNat { s with ticks := 0 } s.propagate = R at h
  obtain ⟨u, c, i⟩ := R
  rw [searchPropFinish_eq]
  unfold spTail
  dsimp only
  have e := updateConflictsAndTrail_np ({ u with propagate := i }.updateSearchPropagationStatistics s.propagate) c
    true true
  split
  · exact e.trans h
  · exact e.trans h

theorem probingPropagate_np (s : Solver) : (s.probingPropagate none true).1.notPorted = s.notPorted := by
  unfold probingPropagate
  dsimp only
  rw [propagateTrailLoop_none]
  have h := searchPropagateLoop_np s.vars.toNat { s with ticks := 0 } s.propagate
  generalize searchPropagateLoop s.vars.toNat { s with ticks := 0 } s.propagate = R at h ⊢
  obtain ⟨u, c, i⟩ := R
  dsimp only
  rw [updateConflictsAndTrail_np]; exact h

theorem propagateBeyondLoop_np (bound : Nat) : ∀ (s : Solver) (i : Nat),
    (propagateBeyondLoop bound s i).1.notPorted = s.notPorted := by
  intro s i
  fun_induction propagateBeyondLoop bound s i with
  | case1 s i h lit s' res hp ih => rw [ih, ← propagateLiteral_np s none true lit, hp]
  | case2 s i h => rfl

theorem propagateBeyondConflicts_np (s : Solver) : s.propagateBeyondConflicts.notPorted = s.notPorted := by
  unfold propagateBeyondConflicts
  dsimp only
  exact propagateBeyondLoop_np _ _ _

theorem backtrack_np (s : Solver) (L : UInt32) : (s.backtrackWithoutUpdatingPhases L).notPorted = s.notPorted := by
  have := backtrack_anaSide s L
  simp only [anaSide, Prod.mk.injEq] at this
  exact this.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem randomPickLoop_np : ∀ (fuel : Nat) (s : Solver), (s.randomPickLoop fuel).2.notPorted = s.notPorted := by
  intro fuel
  induction fuel with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    unfold randomPickLoop
    have hd : s.randomDraw.2.notPorted = s.notPorted := by unfold randomDraw; split; rfl
    generalize s.randomDraw = D at hd ⊢
    obtain ⟨r, u⟩ := D
    dsimp only at hd ⊢
    split
    · exact (ih _).trans hd
    · split
      · exact (ih _).trans hd
      · exact hd

theorem largestScoreLoop_np : ∀ (fuel : Nat) (s : Solver), (s.largestScoreLoop fuel).2.notPorted = s.notPorted := by
  intro fuel
  induction fuel with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    unfold largestScoreLoop
    dsimp only
    split
    · rw [ih]
    · rfl

theorem startRandomSequence_np (s : Solver) : s.startRandomSequence.notPorted = s.notPorted := by
  unfold startRandomSequence
  repeat' split
  all_goals first
    | rfl
    | skip
  dsimp only
  split
  · rfl
  · exact (conflictsPlus_fm _ _).2.2

theorem nextDecisionVariable_np (s : Solver) : s.nextDecisionVariable.2.notPorted = s.notPorted := by
  unfold nextDecisionVariable
  have hr : s.nextRandomDecision.2.notPorted = s.notPorted := by
    unfold nextRandomDecision
    repeat' split
    all_goals first
      | rfl
      | skip
    rename_i heq
    unfold randomStart at heq
    rw [randomPickLoop_np]
    split at heq
    · split at heq
      · cases heq
      · split at heq
        · cases heq
        · cases heq; exact startRandomSequence_np _
    · cases heq; rfl
  generalize s.nextRandomDecision = R at hr
  obtain ⟨res, u⟩ := R
  dsimp only at hr ⊢
  split
  · split
    · unfold largestScoreUnassignedVariable; rw [largestScoreLoop_np]; exact hr
    · exact hr
  · exact hr

theorem decide_np (s : Solver) (h : s.notPorted = true) : s.decide.notPorted = true := by
  rw [decide_eq]
  have h1 : s.decideStart.nextDecisionVariable.2.notPorted = true := by
    rw [nextDecisionVariable_np]
    unfold decideStart; split <;> exact h
  generalize s.decideStart.nextDecisionVariable = R at h1
  obtain ⟨idx, u⟩ := R
  dsimp only at h1 ⊢
  unfold decideOn
  split
  · rfl
  · dsimp only
    unfold assignDecision
    rw [(assign_nf _ _ _ _ _ _).2.2]
    exact h1

theorem warmupLoop_np : ∀ (fuel : Nat) (s : Solver), s.notPorted = true → (s.warmupLoop fuel).notPorted = true := by
  intro fuel
  induction fuel with
  | zero => intro s h; exact h
  | succ n ih =>
    intro s h
    unfold warmupLoop
    split
    · exact h
    · exact ih _ (by rw [propagateBeyondConflicts_np]; exact decide_np s h)

theorem warmup_np (s : Solver) (h : s.notPorted = true) : s.warmup.notPorted = true := by
  unfold warmup
  dsimp only
  rw [backtrack_np]
  exact warmupLoop_np _ _ h

theorem deleteBinary_np (s : Solver) (a b : Lit) : (s.deleteBinary a b).notPorted = s.notPorted := by
  have := congrArg Solver.notPorted (strip_deleteBinary s a b); exact this

theorem flwBody_np (lit : Lit) (lv : Value) (ws : WVec) (a : Nat) (st : U32Vec × ByteArray × Solver × Array Lit × Nat) :
    (flwBody lit lv ws a st).value.2.2.1.notPorted = st.2.2.1.notPorted := by
  unfold flwBody
  repeat' split
  all_goals first | rfl | exact deleteBinary_np _ _ _

theorem flushLargeWatchesIrredundant_np (s : Solver) : s.flushLargeWatchesIrredundant.2.notPorted = s.notPorted := by
  unfold flushLargeWatchesIrredundant
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun st : U32Vec × ByteArray × Array WVec × Solver => st.2.2.2.notPorted = s.notPorted)
    (P := fun r : U32Vec × Solver => r.2.notPorted = s.notPorted) ?_ (fun st h => h)
  apply forIn_range_inv (fun st : U32Vec × ByteArray × Array WVec × Solver => st.2.2.2.notPorted = s.notPorted) _ _ ?_ _ rfl
  intro l st hst
  refine id_bind_inv (Q := fun st1 : U32Vec × ByteArray × Solver × Array Lit × Nat => st1.2.2.1.notPorted = s.notPorted)
    (P := fun r : ForInStep (U32Vec × ByteArray × Array WVec × Solver) => r.value.2.2.2.notPorted = s.notPorted) ?_ ?_
  · apply forIn_range_inv (fun st1 : U32Vec × ByteArray × Solver × Array Lit × Nat => st1.2.2.1.notPorted = s.notPorted)
      _ _ ?_ _ hst
    intro j st1 h1
    have := flwBody_np (UInt32.ofNat l) (st.2.2.2.value (UInt32.ofNat l)) (st.2.2.1[l]!) j st1
    exact this.trans h1
  · intro st1 h1
    refine id_bind_inv (Q := fun _ => True)
      (P := fun r : ForInStep (U32Vec × ByteArray × Array WVec × Solver) => r.value.2.2.2.notPorted = s.notPorted)
      trivial ?_
    intro m _
    exact h1

theorem decClause_np (s : Solver) (r b : Bool) : (s.decClause r b).notPorted = s.notPorted := by
  unfold decClause; split
  · rfl
  · split <;> rfl

theorem markClauseAsGarbage_np (s : Solver) (c : Ref) : (s.markClauseAsGarbage c).notPorted = s.notPorted := by
  unfold markClauseAsGarbage
  dsimp only
  show (decClause _ _ _).notPorted = _
  rw [decClause_np]
  split
  · have := congrArg Solver.notPorted (strip_markRemovedLiterals s (s.arena.lits c)); exact this
  · rfl

theorem connectLargeCounters_np (values : ByteArray) (s : Solver) (refs : U32Vec) (wss : Array WVec)
    (counts poss unsat : Array UInt32) (cref : Nat) (wsize : Float) :
    (connectLargeCounters values s refs wss counts poss unsat cref wsize).1.notPorted = s.notPorted := by
  unfold connectLargeCounters
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun st : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 ×
    Nat × Float => st.1.notPorted = s.notPorted)
    (P := fun r : Solver × WConn => r.1.notPorted = s.notPorted) ?_ (fun st h => h)
  rw [← Array.forIn_toList]
  apply forIn_list_inv (fun st : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 ×
    Nat × Float => st.1.notPorted = s.notPorted) _ ?_ _ _ rfl
  intro c st hst
  split
  · exact hst
  split
  · exact hst
  split
  · exact hst
  show (fun st' : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 × Nat × Float =>
    st'.1.notPorted = s.notPorted) (ForInStep.value (if _ = true then _ else _))
  split
  · show (st.1.markClauseAsGarbage c).notPorted = _
    rw [markClauseAsGarbage_np]; exact hst
  · show (fun st' : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 × Nat × Float =>
      st'.1.notPorted = s.notPorted) (ForInStep.value (if _ = true then _ else _))
    split <;> exact hst

theorem walkSearch_np (u : Solver) (irr : U32Vec) (clauses random : UInt64) (vars : Nat)
    (values bestValues : ByteArray) (lc : WConn) :
    (walkSearch u irr clauses random vars values bestValues lc).notPorted = u.notPorted := by
  obtain ⟨p, ov, st, _, h2⟩ := walkSearch_spec u irr clauses random vars values bestValues lc
  rw [h2]

theorem walkMid_np (irr : U32Vec) (s : Solver) : (walkMid irr s).notPorted = s.notPorted := by
  unfold walkMid
  dsimp only
  rw [walkSearch_np, connectLargeCounters_np]

theorem flushLargeConnected_np (s : Solver) : s.flushLargeConnected.notPorted = s.notPorted := by
  unfold flushLargeConnected
  dsimp only [Id.run]
  exact id_bind_inv (Q := fun _ => True) (P := fun r : Solver => r.notPorted = s.notPorted) trivial
    (fun _ _ => rfl)

theorem rwb_np (s : Solver) (irr : U32Vec) : (s.resumeWatchingIrredundantBinaries irr).notPorted = s.notPorted := by
  unfold resumeWatchingIrredundantBinaries
  dsimp only [Id.run]
  exact id_bind_inv (Q := fun _ => True) (P := fun r : Solver => r.notPorted = s.notPorted) trivial
    (fun _ _ => rfl)

theorem watchLargeClauses_np (s : Solver) : s.watchLargeClauses.notPorted = s.notPorted := by
  unfold watchLargeClauses
  dsimp only [Id.run]
  exact id_bind_inv (Q := fun _ => True) (P := fun r : Solver => r.notPorted = s.notPorted) trivial
    (fun _ _ => rfl)

theorem resumeSparseMode_np (s : Solver) (irr : U32Vec) : (s.resumeSparseMode irr).notPorted = s.notPorted := by
  unfold resumeSparseMode
  split
  · rfl
  · dsimp only
    split
    · rw [probingPropagate_np]
      show ({ (({ s.flushLargeConnected with watching := true } : Solver).resumeWatchingIrredundantBinaries irr).watchLargeClauses with propagate := 0 } : Solver).notPorted = _
      rw [show ∀ u : Solver, ({ u with propagate := 0 } : Solver).notPorted = u.notPorted from fun _ => rfl,
        watchLargeClauses_np, rwb_np]
      exact flushLargeConnected_np s
    · rw [searchPropagate_np]
      show ({ (({ s.flushLargeConnected with watching := true } : Solver).resumeWatchingIrredundantBinaries irr).watchLargeClauses with propagate := 0 } : Solver).notPorted = _
      rw [show ∀ u : Solver, ({ u with propagate := 0 } : Solver).notPorted = u.notPorted from fun _ => rfl,
        watchLargeClauses_np, rwb_np]
      exact flushLargeConnected_np s

theorem walkingPhase_np (s : Solver) : s.walkingPhase.notPorted = s.notPorted := by
  unfold walkingPhase
  dsimp only
  rw [resumeSparseMode_np, walkMid_np, flushLargeWatchesIrredundant_np]

/-! ### The walking phase keeps the active bits -/

section ActWalk
attribute [local irreducible] actF

theorem flwBody_act (lit : Lit) (lv : Value) (ws : WVec) (a : Nat) (st : U32Vec × ByteArray × Solver × Array Lit × Nat) :
    actF (flwBody lit lv ws a st).value.2.2.1.flags = actF st.2.2.1.flags := by
  unfold flwBody
  repeat' split
  all_goals first | rfl | exact actF_deleteBinary _ _ _

theorem flushLargeWatchesIrredundant_act (s : Solver) :
    actF s.flushLargeWatchesIrredundant.2.flags = actF s.flags := by
  unfold flushLargeWatchesIrredundant
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun st : U32Vec × ByteArray × Array WVec × Solver => actF st.2.2.2.flags = actF s.flags)
    (P := fun r : U32Vec × Solver => actF r.2.flags = actF s.flags) ?_ (fun st h => h)
  apply forIn_range_inv (fun st : U32Vec × ByteArray × Array WVec × Solver => actF st.2.2.2.flags = actF s.flags) _ _ ?_ _ rfl
  intro l st hst
  refine id_bind_inv (Q := fun st1 : U32Vec × ByteArray × Solver × Array Lit × Nat => actF st1.2.2.1.flags = actF s.flags)
    (P := fun r : ForInStep (U32Vec × ByteArray × Array WVec × Solver) => actF r.value.2.2.2.flags = actF s.flags) ?_ ?_
  · apply forIn_range_inv (fun st1 : U32Vec × ByteArray × Solver × Array Lit × Nat => actF st1.2.2.1.flags = actF s.flags)
      _ _ ?_ _ hst
    intro j st1 h1
    have := flwBody_act (UInt32.ofNat l) (st.2.2.2.value (UInt32.ofNat l)) (st.2.2.1[l]!) j st1
    exact this.trans h1
  · intro st1 h1
    refine id_bind_inv (Q := fun _ => True)
      (P := fun r : ForInStep (U32Vec × ByteArray × Array WVec × Solver) => actF r.value.2.2.2.flags = actF s.flags)
      trivial ?_
    intro m _
    exact h1

theorem actF_markClauseAsGarbage (s : Solver) (c : Ref) : actF (s.markClauseAsGarbage c).flags = actF s.flags := by
  unfold markClauseAsGarbage
  dsimp only
  have hd : ∀ u : Solver, actF (u.decClause (s.arena.redundant c) false).flags = actF u.flags := by
    intro u; unfold decClause; split
    · rfl
    · split <;> rfl
  show actF (decClause _ _ _).flags = _
  rw [hd]
  split
  · unfold markRemovedLiterals; rw [← Array.foldl_toList, actF_markRemovedLiterals]
  · rfl

theorem connectLargeCounters_act (values : ByteArray) (s : Solver) (refs : U32Vec) (wss : Array WVec)
    (counts poss unsat : Array UInt32) (cref : Nat) (wsize : Float) :
    actF (connectLargeCounters values s refs wss counts poss unsat cref wsize).1.flags = actF s.flags := by
  unfold connectLargeCounters
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun st : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 ×
    Nat × Float => actF st.1.flags = actF s.flags)
    (P := fun r : Solver × WConn => actF r.1.flags = actF s.flags) ?_ (fun st h => h)
  rw [← Array.forIn_toList]
  apply forIn_list_inv (fun st : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 ×
    Nat × Float => actF st.1.flags = actF s.flags) _ ?_ _ _ rfl
  intro c st hst
  split
  · exact hst
  split
  · exact hst
  split
  · exact hst
  show (fun st' : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 × Nat × Float =>
    actF st'.1.flags = actF s.flags) (ForInStep.value (if _ = true then _ else _))
  split
  · show actF (st.1.markClauseAsGarbage c).flags = _
    rw [actF_markClauseAsGarbage]; exact hst
  · show (fun st' : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 × Nat × Float =>
      actF st'.1.flags = actF s.flags) (ForInStep.value (if _ = true then _ else _))
    split <;> exact hst

theorem walkMid_act (irr : U32Vec) (s : Solver) : actF (walkMid irr s).flags = actF s.flags := by
  unfold walkMid
  dsimp only
  obtain ⟨p, ov, st, _, h2⟩ := walkSearch_spec _ irr _ _ _ _ _ _
  rw [h2]
  show actF (connectLargeCounters _ _ _ _ _ _ _ _ _).1.flags = _
  rw [connectLargeCounters_act]

theorem flushLargeConnected_act (s : Solver) : actF s.flushLargeConnected.flags = actF s.flags := by
  unfold flushLargeConnected
  dsimp only [Id.run]
  exact id_bind_inv (Q := fun _ => True) (P := fun r : Solver => actF r.flags = actF s.flags) trivial
    (fun _ _ => rfl)

theorem rwb_act (s : Solver) (irr : U32Vec) :
    actF (s.resumeWatchingIrredundantBinaries irr).flags = actF s.flags := by
  unfold resumeWatchingIrredundantBinaries
  dsimp only [Id.run]
  exact id_bind_inv (Q := fun _ => True) (P := fun r : Solver => actF r.flags = actF s.flags) trivial
    (fun _ _ => rfl)

theorem watchLargeClauses_act (s : Solver) : actF s.watchLargeClauses.flags = actF s.flags := by
  unfold watchLargeClauses
  dsimp only [Id.run]
  exact id_bind_inv (Q := fun _ => True) (P := fun r : Solver => actF r.flags = actF s.flags) trivial
    (fun _ _ => rfl)

end ActWalk

section FxWalk
attribute [local irreducible] fxS

theorem flwBody_fx (lit : Lit) (lv : Value) (ws : WVec) (a : Nat) (st : U32Vec × ByteArray × Solver × Array Lit × Nat) :
    fxS (flwBody lit lv ws a st).value.2.2.1.flags = fxS st.2.2.1.flags := by
  unfold flwBody
  repeat' split
  all_goals first | rfl | exact fxS_deleteBinary _ _ _

theorem flushLargeWatchesIrredundant_fx (s : Solver) :
    fxS s.flushLargeWatchesIrredundant.2.flags = fxS s.flags := by
  unfold flushLargeWatchesIrredundant
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun st : U32Vec × ByteArray × Array WVec × Solver => fxS st.2.2.2.flags = fxS s.flags)
    (P := fun r : U32Vec × Solver => fxS r.2.flags = fxS s.flags) ?_ (fun st h => h)
  apply forIn_range_inv (fun st : U32Vec × ByteArray × Array WVec × Solver => fxS st.2.2.2.flags = fxS s.flags) _ _ ?_ _ rfl
  intro l st hst
  refine id_bind_inv (Q := fun st1 : U32Vec × ByteArray × Solver × Array Lit × Nat => fxS st1.2.2.1.flags = fxS s.flags)
    (P := fun r : ForInStep (U32Vec × ByteArray × Array WVec × Solver) => fxS r.value.2.2.2.flags = fxS s.flags) ?_ ?_
  · apply forIn_range_inv (fun st1 : U32Vec × ByteArray × Solver × Array Lit × Nat => fxS st1.2.2.1.flags = fxS s.flags)
      _ _ ?_ _ hst
    intro j st1 h1
    have := flwBody_fx (UInt32.ofNat l) (st.2.2.2.value (UInt32.ofNat l)) (st.2.2.1[l]!) j st1
    exact this.trans h1
  · intro st1 h1
    refine id_bind_inv (Q := fun _ => True)
      (P := fun r : ForInStep (U32Vec × ByteArray × Array WVec × Solver) => fxS r.value.2.2.2.flags = fxS s.flags)
      trivial ?_
    intro m _
    exact h1

theorem connectLargeCounters_fx (values : ByteArray) (s : Solver) (refs : U32Vec) (wss : Array WVec)
    (counts poss unsat : Array UInt32) (cref : Nat) (wsize : Float) :
    fxS (connectLargeCounters values s refs wss counts poss unsat cref wsize).1.flags = fxS s.flags := by
  unfold connectLargeCounters
  dsimp only [Id.run]
  refine id_bind_inv (Q := fun st : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 ×
    Nat × Float => fxS st.1.flags = fxS s.flags)
    (P := fun r : Solver × WConn => fxS r.1.flags = fxS s.flags) ?_ (fun st h => h)
  rw [← Array.forIn_toList]
  apply forIn_list_inv (fun st : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 ×
    Nat × Float => fxS st.1.flags = fxS s.flags) _ ?_ _ _ rfl
  intro c st hst
  split
  · exact hst
  split
  · exact hst
  split
  · exact hst
  show (fun st' : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 × Nat × Float =>
    fxS st'.1.flags = fxS s.flags) (ForInStep.value (if _ = true then _ else _))
  split
  · show fxS (st.1.markClauseAsGarbage c).flags = _
    rw [markClauseAsGarbage_fxS]; exact hst
  · show (fun st' : Solver × U32Vec × Array WVec × Array UInt32 × Array UInt32 × Array UInt32 × Nat × Float =>
      fxS st'.1.flags = fxS s.flags) (ForInStep.value (if _ = true then _ else _))
    split <;> exact hst

theorem walkMid_fx (irr : U32Vec) (s : Solver) : fxS (walkMid irr s).flags = fxS s.flags := by
  unfold walkMid
  dsimp only
  obtain ⟨p, ov, st, _, h2⟩ := walkSearch_spec _ irr _ _ _ _ _ _
  rw [h2]
  show fxS (connectLargeCounters _ _ _ _ _ _ _ _ _).1.flags = _
  rw [connectLargeCounters_fx]

theorem flushLargeConnected_fx (s : Solver) : fxS s.flushLargeConnected.flags = fxS s.flags := by
  unfold flushLargeConnected
  dsimp only [Id.run]
  exact id_bind_inv (Q := fun _ => True) (P := fun r : Solver => fxS r.flags = fxS s.flags) trivial
    (fun _ _ => rfl)

theorem rwb_fx (s : Solver) (irr : U32Vec) :
    fxS (s.resumeWatchingIrredundantBinaries irr).flags = fxS s.flags := by
  unfold resumeWatchingIrredundantBinaries
  dsimp only [Id.run]
  exact id_bind_inv (Q := fun _ => True) (P := fun r : Solver => fxS r.flags = fxS s.flags) trivial
    (fun _ _ => rfl)

theorem watchLargeClauses_fx (s : Solver) : fxS s.watchLargeClauses.flags = fxS s.flags := by
  unfold watchLargeClauses
  dsimp only [Id.run]
  exact id_bind_inv (Q := fun _ => True) (P := fun r : Solver => fxS r.flags = fxS s.flags) trivial
    (fun _ _ => rfl)

end FxWalk

theorem walk_np (s : Solver) (h : s.notPorted = true) : s.walk.notPorted = true := by
  unfold walk
  split
  · exact h
  · rw [walkingPhase_np]
    split
    · exact warmup_np s h
    · exact h

/-! ### Rebuilding the search invariant after the dense mode -/

/-- The state after the dense mode: the root-level state `u` with new saved phases, arena and
  watches. -/
def rebuilt (u : Solver) (q : ByteArray) (A : Arena) (W : Array WVec) : Solver :=
  { u with asg := { u.asg with phaseSaved := q }, arena := A, watches := W }

/-- What the dense mode guarantees about the new arena `A` and watches `W` (`P` are the saved
  binary clauses). -/
structure RebuildPre (u : Solver) (A : Arena) (W : Array WVec) (P : List (Lit × Lit)) : Prop where
  lay : A.Layout
  chain : A.chain 0 A.sizeWards = u.arena.chain 0 u.arena.sizeWards
  gmono : ∀ x ∈ u.refsL, u.arena.garbage x = true → A.garbage x = true
  live : ∀ x ∈ u.refsL, A.garbage x = false → A.redundant x = u.arena.redundant x ∧ A.size x = u.arena.size x ∧
    A.searched x = 2 ∧ (A.litsL x).Perm (u.arena.litsL x) ∧
    ((∃ y ∈ u.arena.litsL x, ¬ u.IsFalse y) → ¬ u.IsFalse (A.lit x 0))
  gsat : ∀ x ∈ u.refsL, A.garbage x = true → u.arena.garbage x = false →
    u.arena.redundant x = false ∧ ∃ l ∈ u.arena.litsL x, u.IsTrue l
  wsize : W.size = u.watches.size
  words : ∀ l : Lit, WordsOK (W[l.toNat]!).data.toList
  high : ∀ l : Lit, 2 * u.vars.toNat ≤ l.toNat → parseWatches (W[l.toNat]!).data.toList = u.entries l
  low : ∀ l : Lit, l.toNat < 2 * u.vars.toNat → ∃ (B : List WEntry) (E : List WEntry),
    parseWatches (W[l.toNat]!).data.toList = B ++ E ∧
    (∀ e ∈ B, ∃ b, e = .bin b ∧ ((l, b) ∈ P ∨ (b, l) ∈ P)) ∧
    (∀ b, ((l, b) ∈ P ∨ (b, l) ∈ P) → WEntry.bin b ∈ B) ∧
    (∀ e ∈ E, ∃ x ∈ u.refsL, A.garbage x = false ∧
      ((e = .large (A.lit x 1) x ∧ l = A.lit x 0) ∨ (e = .large (A.lit x 0) x ∧ l = A.lit x 1))) ∧
    (∀ r, countRef r E = if r ∈ u.refsL ∧ A.garbage r = false then
      (if l = A.lit r 0 then 1 else 0) + (if l = A.lit r 1 then 1 else 0) else 0)
  psound : ∀ pr ∈ P, u.BinWatched pr.1 pr.2 ∧ u.value pr.1 = 0 ∧ u.value pr.2 = 0
  pcomp : ∀ a b, u.BinWatched a b → u.value a = 0 → u.value b = 0 → a < b → (a, b) ∈ P
  lowCnt : ∀ l : Lit, l.toNat < 2 * u.vars.toNat → ∀ b,
    (parseWatches (W[l.toNat]!).data.toList).count (.bin b) = P.count (l, b) + P.count (b, l)

section
variable {Φ : (Nat → Bool) → Prop} {u : Solver} {q : ByteArray} {A : Arena} {W : Array WVec}
  {P : List (Lit × Lit)}

theorem rebuilt_refsL : (rebuilt u q A W).refsL = A.chain 0 A.sizeWards := rfl

theorem RebuildPre.entries_high (h : RebuildPre u A W P) (l : Lit) (hl : 2 * u.vars.toNat ≤ l.toNat) :
    (rebuilt u q A W).entries l = u.entries l := by
  unfold entries watchesOf; rw [show (rebuilt u q A W).watches = W from rfl]; exact h.high l hl

theorem RebuildPre.large_mem (h : RebuildPre u A W P) (hs : SInv Φ u) {l b : Lit} {r : Ref}
    (hm : WEntry.large b r ∈ (rebuilt u q A W).entries l) :
    r ∈ u.refsL ∧ ((u.arena.garbage r = true) ∨ (A.garbage r = false ∧
      ((b = A.lit r 1 ∧ l = A.lit r 0) ∨ (b = A.lit r 0 ∧ l = A.lit r 1)))) := by
  by_cases hl : l.toNat < 2 * u.vars.toNat
  · obtain ⟨B, E, hE, hB, _, hEm, _⟩ := h.low l hl
    have hm' : WEntry.large b r ∈ B ++ E := by rw [← hE]; exact hm
    rcases List.mem_append.mp hm' with hb | he
    · obtain ⟨x, hx, _⟩ := hB _ hb; cases hx
    · obtain ⟨x, hx, hg, e⟩ := hEm _ he
      rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> cases e1
      · exact ⟨hx, Or.inr ⟨hg, Or.inl ⟨rfl, e2⟩⟩⟩
      · exact ⟨hx, Or.inr ⟨hg, Or.inr ⟨rfl, e2⟩⟩⟩
  · rw [h.entries_high l (by omega)] at hm
    obtain ⟨hr, hng⟩ := hs.ws.refOK l b r hm
    refine ⟨hr, ?_⟩
    cases hg : u.arena.garbage r
    · exfalso
      obtain ⟨hl01, _⟩ := hng hg
      have hlv : u.LiveRef r := ⟨hr, hg⟩
      obtain ⟨h3, _, _, _, _, _, hv⟩ := hs.ws.live r hlv
      have : l ∈ u.clauseL r := by
        rcases hl01 with e | e <;> rw [e]
        · exact lit_mem_litsL _ _ _ (by omega)
        · exact lit_mem_litsL _ _ _ (by omega)
      exact hl (validLit_lt (hv l this))
    · exact Or.inl rfl

theorem RebuildPre.bin_mem (h : RebuildPre u A W P) (hs : SInv Φ u) {a b : Lit}
    (hm : (rebuilt u q A W).BinWatched a b) : ((a, b) ∈ P ∨ (b, a) ∈ P) := by
  by_cases hl : a.toNat < 2 * u.vars.toNat
  · obtain ⟨B, E, hE, hB, _, hEm, _⟩ := h.low a hl
    have hm' : WEntry.bin b ∈ B ++ E := by rw [← hE]; exact hm
    rcases List.mem_append.mp hm' with hb | he
    · obtain ⟨x, hx, e⟩ := hB _ hb; cases hx; exact e
    · obtain ⟨x, _, _, e⟩ := hEm _ he
      rcases e with ⟨e1, _⟩ | ⟨e1, _⟩ <;> cases e1
  · exfalso
    have hm' : u.BinWatched a b := by
      unfold BinWatched; rw [← h.entries_high (q := q) a (by omega)]; exact hm
    exact hl (validLit_lt (hs.ws.bin a b hm').2.1)

theorem RebuildPre.bin_of (h : RebuildPre u A W P) (hs : SInv Φ u) {a b : Lit} (hab : (a, b) ∈ P ∨ (b, a) ∈ P) :
    (rebuilt u q A W).BinWatched a b := by
  have hva : u.ValidLit a := by
    rcases hab with e | e
    · exact (hs.ws.bin _ _ (h.psound _ e).1).2.1
    · exact (hs.ws.bin _ _ (h.psound _ e).1).2.2.1
  obtain ⟨B, E, hE, _, hB, _, _⟩ := h.low a (validLit_lt hva)
  unfold BinWatched entries watchesOf
  show WEntry.bin b ∈ parseWatches (W[a.toNat]!).data.toList
  rw [hE]
  exact List.mem_append_left _ (hB b hab)

theorem RebuildPre.watchStruct (h : RebuildPre u A W P) (hs : SInv Φ u) : (rebuilt u q A W).WatchStruct := by
  have hW := hs.ws
  have hrefs : (rebuilt u q A W).refsL = u.refsL := h.chain
  have hcnt : ∀ l y, ((rebuilt u q A W).entries l).count (.bin y) = P.count (l, y) + P.count (y, l) := by
    intro l y
    by_cases hl : l.toNat < 2 * u.vars.toNat
    · exact h.lowCnt l hl y
    · rw [h.entries_high l (by omega)]
      have hP : ∀ pr ∈ P, pr.1 ≠ l ∧ pr.2 ≠ l := fun pr hpr => by
        obtain ⟨b1, b2, b3, _⟩ := hW.bin _ _ (h.psound pr hpr).1
        have := validLit_lt b2; have := validLit_lt b3
        exact ⟨fun e => hl (by rw [← e]; omega), fun e => hl (by rw [← e]; omega)⟩
      have h1 : (u.entries l).count (.bin y) = 0 := List.count_eq_zero.mpr (fun hm => by
        have := validLit_lt (hW.bin l y hm).2.1; omega)
      have h2 : P.count (l, y) = 0 := List.count_eq_zero.mpr (fun hm => (hP _ hm).1 rfl)
      have h3 : P.count (y, l) = 0 := List.count_eq_zero.mpr (fun hm => (hP _ hm).2 rfl)
      rw [h1, h2, h3]
  refine ⟨fun l => h.words l, fun l b r hm => ?_, fun r hr => ?_, fun a b hab => ?_, hW.delayed,
    by show 2 * u.vars.toNat ≤ W.size; rw [h.wsize]; exact hW.watchesSize, hW.varsBound,
    fun a b => by rw [hcnt, hcnt]; omega, fun l hl => by rw [h.entries_high l hl]; exact hW.high l hl⟩
  · obtain ⟨hr, hc⟩ := h.large_mem hs hm
    refine ⟨by rw [hrefs]; exact hr, fun hg => ?_⟩
    have hg : A.garbage r = false := hg
    rcases hc with hg' | ⟨_, e⟩
    · have := h.gmono r hr hg'; rw [hg] at this; exact absurd this (by simp)
    · have hgu : u.arena.garbage r = false := by
        cases e' : u.arena.garbage r
        · rfl
        · have := h.gmono r hr e'; rw [hg] at this; exact absurd this (by simp)
      obtain ⟨h3, _, _, _, _, _, _⟩ := hW.live r ⟨hr, hgu⟩
      obtain ⟨_, hsz, _, _, _⟩ := h.live r hr hg
      have hsz' : 3 ≤ (A.size r).toNat := by rw [hsz]; exact h3
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl rfl, lit_mem_litsL A r 1 (by omega)⟩
      · exact ⟨Or.inr rfl, lit_mem_litsL A r 0 (by omega)⟩
  · obtain ⟨hr1, hg⟩ := hr
    have hg : A.garbage r = false := hg
    rw [hrefs] at hr1
    have hgu : u.arena.garbage r = false := by
      cases e' : u.arena.garbage r
      · rfl
      · have := h.gmono r hr1 e'; rw [hg] at this; exact absurd this (by simp)
    obtain ⟨h3, hnd, _, _, _, _, hv⟩ := hW.live r ⟨hr1, hgu⟩
    obtain ⟨_, hsz, hse, hperm, _⟩ := h.live r hr1 hg
    have hcl : (rebuilt u q A W).clauseL r = A.litsL r := rfl
    have hnd' : ((rebuilt u q A W).clauseL r).Nodup := by rw [hcl]; exact hperm.nodup_iff.mpr hnd
    have hv' : ∀ x ∈ (rebuilt u q A W).clauseL r, (rebuilt u q A W).ValidLit x := by
      intro x hx; rw [hcl] at hx; exact hv x (hperm.subset hx)
    have h3' : 3 ≤ ((rebuilt u q A W).arena.size r).toNat := by show 3 ≤ (A.size r).toNat; rw [hsz]; exact h3
    have hne : A.lit r 0 ≠ A.lit r 1 := lit01_ne hnd' (by show 2 ≤ (A.size r).toNat; rw [hsz]; omega)
    have hcnt : ∀ l, (rebuilt u q A W).ValidLit l → countRef r ((rebuilt u q A W).entries l) =
        (if l = A.lit r 0 then 1 else 0) + (if l = A.lit r 1 then 1 else 0) := by
      intro l hl
      obtain ⟨B, E, hE, hB, _, _, hc⟩ := h.low l (validLit_lt hl)
      unfold entries watchesOf
      show countRef r (parseWatches (W[l.toNat]!).data.toList) = _
      have hB0 : countRef r B = 0 := countRef_zero r B (fun b hb => by obtain ⟨x, hx, _⟩ := hB _ hb; cases hx)
      rw [hE, countRef_append, hB0, hc r, ite_eq_left ⟨hr1, hg⟩, Nat.zero_add]
    have hsz3 : 3 ≤ (A.size r).toNat := by rw [hsz]; exact h3
    have hv0 : (rebuilt u q A W).ValidLit (A.lit r 0) := hv' _ (lit_mem_litsL A r 0 (by omega))
    have hv1 : (rebuilt u q A W).ValidLit (A.lit r 1) := hv' _ (lit_mem_litsL A r 1 (by omega))
    refine ⟨h3', hnd', by show 2 ≤ (A.searched r).toNat; rw [hse]; decide,
      by show (A.searched r).toNat < (A.size r).toNat; rw [hse]; simp; omega, ?_, ?_, hv'⟩
    · show countRef r ((rebuilt u q A W).entries (A.lit r 0)) = 1
      rw [hcnt _ hv0, ite_eq_left rfl, ite_eq_right hne]
    · show countRef r ((rebuilt u q A W).entries (A.lit r 1)) = 1
      rw [hcnt _ hv1, ite_eq_left rfl, ite_eq_right (Ne.symm hne)]
  · have hp := h.bin_mem hs hab
    have hp' : (b, a) ∈ P ∨ (a, b) ∈ P := hp.symm
    rcases hp with e | e
    · obtain ⟨k1, k2, k3, k4⟩ := hW.bin _ _ (h.psound _ e).1
      exact ⟨h.bin_of hs hp', k2, k3, k4⟩
    · obtain ⟨k1, k2, k3, k4⟩ := hW.bin _ _ (h.psound _ e).1
      exact ⟨h.bin_of hs hp', k3, k2, Ne.symm k4⟩

theorem RebuildPre.inDB (h : RebuildPre u A W P) (hs : SInv Φ u) {c : List Lit} (hc : (rebuilt u q A W).InDB c) :
    (∃ r, u.LiveRef r ∧ A.garbage r = false ∧ c = A.litsL r ∧ c.Perm (u.clauseL r)) ∨
    (∃ a b, c = [a, b] ∧ u.BinWatched a b ∧ u.value a = 0 ∧ u.value b = 0) := by
  rcases hc with ⟨r, ⟨hr, hg⟩, rfl⟩ | ⟨a, b, hab, rfl⟩
  · have hg : A.garbage r = false := hg
    have hr' : r ∈ u.refsL := by have : r ∈ A.chain 0 A.sizeWards := hr; rw [h.chain] at this; exact this
    have hgu : u.arena.garbage r = false := by
      cases e' : u.arena.garbage r
      · rfl
      · have := h.gmono r hr' e'; rw [hg] at this; exact absurd this (by simp)
    obtain ⟨_, _, _, hperm, _⟩ := h.live r hr' hg
    exact Or.inl ⟨r, ⟨hr', hgu⟩, hg, rfl, hperm⟩
  · rcases h.bin_mem hs hab with e | e
    · obtain ⟨g1, g2, g3⟩ := h.psound _ e
      exact Or.inr ⟨a, b, rfl, g1, g2, g3⟩
    · obtain ⟨g1, g2, g3⟩ := h.psound _ e
      exact Or.inr ⟨a, b, rfl, (hs.ws.bin _ _ g1).1, g3, g2⟩

theorem value_ne_of_isFalse {s : Solver} {x : Lit} (hf : s.IsFalse x) : s.value x ≠ 0 := by
  unfold IsFalse at hf; unfold value; rw [hf]; decide

theorem RebuildPre.invS (h : RebuildPre u A W P) (hS : SearchInv Φ u) (ht : u.trailL = []) (hp : u.propagate = 0)
    {c : List Lit} (hc : (rebuilt u q A W).InDB c) : (rebuilt u q A W).InvS c := by
  have hpF : ∀ w k, (rebuilt u q A W).PropFalseAt (rebuilt u q A W).propagate w k → u.IsFalse w :=
    fun w k hf => hf.1
  rcases h.inDB hS.inv hc with ⟨r, hlu, hg, rfl, hperm⟩ | ⟨a, b, rfl, _, ha, hb⟩
  · obtain ⟨h3, _, _, _, _, _, _⟩ := hS.inv.ws.live r hlu
    obtain ⟨_, hsz, _, _, h0⟩ := h.live r hlu.1 hg
    refine ⟨fun w0 w1 rest hc k0 k1 f0 _ => ?_, fun a b hc => ?_⟩
    · exfalso
      have hw0 : w0 = A.lit r 0 := by
        obtain ⟨rest', e⟩ := clauseL_head (s := rebuilt u q A W) (r := r)
          (by show 1 ≤ (A.size r).toNat; rw [hsz]; omega)
        have e' : A.litsL r = A.lit r 0 :: rest' := e
        rw [e'] at hc; simp at hc; exact hc.1.symm
      obtain ⟨x, hx, hnf⟩ := nonFalse_of_invS hS.inv (by rw [hp, ht]; rfl)
        (hS.invS _ (Or.inl ⟨r, hlu, rfl⟩)) (by unfold clauseL; simp; omega)
      exact h0 ⟨x, hx, hnf⟩ (by rw [← hw0]; exact hpF _ _ f0)
    · exfalso
      have := congrArg List.length hc
      have hl : (A.litsL r).length = (A.size r).toNat := by unfold litsL; simp
      rw [hl, hsz] at this; simp at this; omega
  · refine ⟨fun w0 w1 rest hc k0 k1 f0 _ => ?_, fun a' b' hc k f _ => ?_⟩
    · simp at hc; obtain ⟨rfl, _⟩ := hc
      exact absurd ha (value_ne_of_isFalse (hpF _ _ f0))
    · simp at hc; obtain ⟨_, rfl⟩ := hc
      exact absurd hb (value_ne_of_isFalse (hpF _ _ f))

theorem root_of_binary {s : Solver} (hS : SearchInv Φ s) (h0 : s.level = 0) (ht : s.trailL = []) {a b : Lit} (hab : s.BinWatched a b) (hfb : s.IsFalse b) :
    ∃ x ∈ [a, b], s.IsTrue x ∧ s.lvl x = 0 := by
  have hc := hS.inv.core
  have hnb : s.IsTrue (NOT b) := by
    have := (hc.valCons (NOT b)).1.mpr; rw [NOT_NOT] at this; exact this hfb
  have hlv : s.lvl b = 0 := by
    have := hS.inv.levelOK.trueLe _ hnb; rw [h0] at this; rw [← hc.lvlVar]; simpa using this
  have hpf : s.PropFalseAt s.propagate b 0 := ⟨hfb, Or.inr ⟨by rw [ht]; simp, hlv, rfl⟩⟩
  obtain ⟨x, hx, hxt, hxl⟩ := (hS.invS [a, b] (Or.inr ⟨a, b, hab, rfl⟩)).2 a b rfl 0 hpf hlv
  exact ⟨x, hx, hxt, by omega⟩

theorem RebuildPre.irrMono (h : RebuildPre u A W P) (hS : SearchInv Φ u) (h0 : u.level = 0) (ht : u.trailL = []) :
    IrrMono u (rebuilt u q A W) := by
  have hlv0 : ∀ l, u.IsTrue l → u.lvl l = 0 := fun l hl => by
    have := hS.inv.levelOK.trueLe l hl; rw [h0] at this; simpa using this
  have hrt : ∀ l, u.IsTrue l → (rebuilt u q A W).RootTrue l := fun l hl => ⟨hl, hlv0 l hl⟩
  refine IrrMono.mk' (fun d hd => ?_) (fun l hl => hl)
  rcases hd with ⟨r, hlu, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
  · cases hg : A.garbage r
    · obtain ⟨hred', _, _, hperm, _⟩ := h.live r hlu.1 hg
      refine Or.inr ⟨A.litsL r, Or.inl ⟨r, ⟨by rw [rebuilt_refsL, h.chain]; exact hlu.1, hg⟩, ?_, rfl⟩,
        fun x hx => hperm.subset hx⟩
      show A.redundant r = false; rw [hred', hred]
    · obtain ⟨_, l, hl, hlt⟩ := h.gsat r hlu.1 hg hlu.2
      exact Or.inl ⟨l, hl, hrt l hlt⟩
  · have hbw := hS.inv.ws.bin a b hab
    have hdom : ∀ x, u.value x = 0 ∨ u.IsTrue x ∨ u.IsFalse x := fun x => hS.inv.core.domain x.toNat
    rcases hdom a with hva | hta | hfa
    · rcases hdom b with hvb | htb | hfb
      · right
        refine ⟨[a, b], Or.inr ⟨a, b, h.bin_of hS.inv ?_, rfl⟩, fun x hx => hx⟩
        have hne : a ≠ b := hbw.2.2.2
        rcases Nat.lt_or_gt_of_ne (fun e => hne (UInt32.toNat_inj.mp e)) with hlt | hlt
        · exact Or.inl (h.pcomp a b hab hva hvb (UInt32.lt_iff_toNat_lt.mpr hlt))
        · exact Or.inr (h.pcomp b a hbw.1 hvb hva (UInt32.lt_iff_toNat_lt.mpr hlt))
      · exact Or.inl ⟨b, by simp, hrt b htb⟩
      · obtain ⟨x, hx, hxt, _⟩ := root_of_binary hS h0 ht hab hfb
        exact Or.inl ⟨x, hx, hrt x hxt⟩
    · exact Or.inl ⟨a, by simp, hrt a hta⟩
    · obtain ⟨x, hx, hxt, _⟩ := root_of_binary hS h0 ht hbw.1 hfa
      have hx' : x ∈ [a, b] := by
        rcases (by simpa using hx : x = b ∨ x = a) with e | e <;> simp [e]
      exact Or.inl ⟨x, hx', hrt x hxt⟩

theorem RebuildPre.searchInv (h : RebuildPre u A W P) (hS : SearchInv Φ u) (h0 : u.level = 0) (ht : u.trailL = [])
    (hp : u.propagate = 0) : SearchInv Φ (rebuilt u q A W) := by
  have hup := sinv_phase u q hS.inv
  have hlv0 : ∀ l, u.IsTrue l → ¬ 0 < u.lvl l := fun l hl => by
    have := hS.inv.levelOK.trueLe l hl; rw [h0] at this; simp at this; omega
  have hL := hS.inv.levelOK
  have hxr : XInv (rebuilt u q A W) := by
    have hm : ∀ x, x ∈ (rebuilt u q A W).refsL ↔ x ∈ u.refsL := fun x => by
      show x ∈ A.chain 0 A.sizeWards ↔ x ∈ u.arena.chain 0 u.arena.sizeWards; rw [h.chain]
    have hLS : LiveSub u (rebuilt u q A W) := fun x hx => by
      have hx1 : x ∈ u.refsL := (hm x).mp hx.1
      have hg : u.arena.garbage x = false := by
        cases e : u.arena.garbage x
        · rfl
        · have h1 := h.gmono x hx1 e
          have h2 : A.garbage x = false := hx.2
          rw [h2] at h1; exact absurd h1 (by simp)
      exact ⟨⟨hx1, hg⟩, (h.live x hx1 hx.2).1⟩
    refine ⟨hS.x.li.mono (s := u) rfl hLS, hS.x.fr.mono (s := u) rfl hLS (fun x hx => (hm x).mpr hx), fun x hx => ?_,
      fun a b hab => ?_⟩
    · have hx1 : x ∈ u.refsL := (hm x).mp hx.1
      rw [clauseL_eq_litsL]
      have hp := (h.live x hx1 hx.2).2.2.2.1
      have := hS.x.taut x (hLS x hx).1
      rw [clauseL_eq_litsL] at this
      exact this.perm hp
    · unfold BinWatched entries watchesOf at hab
      change WEntry.bin b ∈ parseWatches (W[a.toNat]!).data.toList at hab
      by_cases ha : a.toNat < 2 * u.vars.toNat
      · obtain ⟨B, E, hBE, hB, -, hE, -⟩ := h.low a ha
        rw [hBE] at hab
        rcases List.mem_append.mp hab with h1 | h1
        · obtain ⟨b', e, hp⟩ := hB _ h1
          cases e
          rcases hp with hp | hp
          · exact hS.x.btaut a b (h.psound _ hp).1
          · intro e; apply hS.x.btaut b a (h.psound _ hp).1; rw [e, NOT_NOT]
        · obtain ⟨x, -, -, h2 | h2⟩ := hE _ h1 <;> exact absurd h2.1 (by simp)
      · rw [h.high a (by omega)] at hab; exact hS.x.btaut a b hab
  refine ⟨⟨core_congr (v := { u with asg := { u.asg with phaseSaved := q } }) rfl rfl hup.core,
    ⟨hL.1, hL.2, hL.3, hL.4, hL.5, hL.6, hL.7, hL.8, hL.9, hL.10⟩,
    h.watchStruct hS.inv, h.lay, fun l hl hlv => absurd hlv (hlv0 l hl), hS.inv.roots, hS.inv.rsizes,
    fun c hc => ?_, fun l hl hlv => absurd hlv (hlv0 l hl)⟩,
    fun c hc => h.invS hS ht hp hc, hS.clean, hS.clauseEmpty, hS.incons, hS.watching, hS.imp, hS.marks,
    LLOK.congr (s := u) rfl h.chain hS.ll, ActInv.of_memA (s := u) hS.act rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun d hd x hx => ?_), hxr⟩
  · rcases h.inDB hS.inv hc with ⟨r, hlu, _, rfl, hperm⟩ | ⟨a, b, rfl, hab, _, _⟩
    · exact (hS.inv.db _ (Or.inl ⟨r, hlu, rfl⟩)).perm (fun x hx => hperm.symm.subset hx)
    · exact hS.inv.db _ (Or.inr ⟨a, b, hab, rfl⟩)
  · rcases h.inDB hS.inv hd with ⟨r, hlu, _, rfl, hperm⟩ | ⟨a, b, rfl, hab, _, _⟩
    · exact ⟨_, (inDB_iff _ _).mpr (Or.inl ⟨r, hlu, rfl⟩), hperm.subset hx⟩
    · exact ⟨_, (inDB_iff _ _).mpr (Or.inr ⟨a, b, hab, rfl⟩), hx⟩

end


/-! ### The walking phase keeps the search invariants -/


theorem searchPropagate_empty (s : Solver) (ht : s.asg.trail.size = 0) (hu : s.asg.unflushed = 0) :
    SFr s.searchPropagate.1 s := by
  rw [searchPropagate_eq]
  have e : searchPropagateLoop s.vars.toNat { s with ticks := 0 } s.propagate = ({ s with ticks := 0 }, none, s.propagate) := by
    rw [searchPropagateLoop, dite_eq_right_iff.mpr (fun h => absurd h.1 (by simp [ht]))]
  rw [e, searchPropFinish_eq]
  unfold spTail updateConflictsAndTrail
  dsimp only
  rw [ite_eq_right (by simp [updateSearchPropagationStatistics, hu])]
  split
  · rename_i hh; simp [updateSearchPropagationStatistics, hu] at hh
  · sf_rfl

theorem probingPropagate_empty (s : Solver) (ht : s.asg.trail.size = 0) (hu : s.asg.unflushed = 0) :
    SFr (s.probingPropagate none true).1 s := by
  obtain ⟨_, e2, _, _⟩ := probingPropagate_sf s
  exact e2.trans (searchPropagate_empty s ht hu)


/-- `strip` that also forgets the arena, the watches and the overflow flag. -/
def stripX (s : Solver) : Solver :=
  { s with flags := default, stats := default, overflowed := false, arena := default, watches := #[] }

theorem stripX_of_strip {s t : Solver} (h : strip t = strip s) : stripX t = stripX s := by
  have := congrArg (fun x : Solver => { x with overflowed := false, arena := default, watches := #[] }) h
  exact this

theorem sfr_of_stripX {t s : Solver} (h : stripX t = stripX s) (ha : t.arena = s.arena) (hw : t.watches = s.watches)
    (hf : actF t.flags = actF s.flags) (hx : fxS t.flags = fxS s.flags) : SFr t s := by
  have e : ∀ {α : Type} (g : Solver → α), (∀ x, g (stripX x) = g x) → g t = g s := by
    intro α g hg; rw [← hg t, ← hg s, h]
  refine ⟨⟨e (·.asg) (fun _ => rfl), ha, hw, e (·.delayed) (fun _ => rfl), e (·.vars) (fun _ => rfl),
    e (·.level) (fun _ => rfl), e (·.frameTrail) (fun _ => rfl), e (·.propagate) (fun _ => rfl),
    e (·.options) (fun _ => rfl), e (·.frameDecision) (fun _ => rfl)⟩, e (·.clause) (fun _ => rfl), e Flg (fun _ => rfl), e (·.asg.aBits) (fun _ => rfl),
    e (·.marks) (fun _ => rfl), e (·.lastLearned) (fun _ => rfl), hf, hx,
    DecStep.of_eq (e (·.queue) (fun _ => rfl)) (e (·.scores) (fun _ => rfl)) (e (·.stable) (fun _ => rfl)),
    e (·.units) (fun _ => rfl), e LKey (fun _ => rfl)⟩

/-- The dense mode state after the walker, relative to the root-level state `u`. -/
structure DenseOut (u v : Solver) (irr : U32Vec) : Prop where
  sx : stripX v = { stripX u with watching := false, asg := { u.asg with phaseSaved := v.asg.phaseSaved } }
  gset : GSet u.arena v.arena
  gsat : ∀ x ∈ u.arena.chain 0 u.arena.sizeWards, v.arena.garbage x = true → u.arena.garbage x = false →
    u.arena.redundant x = false ∧ ∃ l ∈ u.arena.litsL x, u.IsTrue l
  wsize : v.watches.size = u.watches.size
  wlow : ∀ l, l < 2 * u.vars.toNat → ∀ w ∈ (v.watches[l]!).data.toList, watchIsBinary w = false
  whigh : ∀ l, 2 * u.vars.toNat ≤ l → v.watches[l]! = u.watches[l]!
  psound : ∀ pr ∈ pairsOf irr, u.BinWatched pr.1 pr.2 ∧ u.value pr.1 = 0 ∧ u.value pr.2 = 0
  pcomp : ∀ a b, u.BinWatched a b → u.value a = 0 → u.value b = 0 → a < b → (a, b) ∈ pairsOf irr
  act : actF v.flags = actF u.flags
  fx : fxS v.flags = fxS u.flags

theorem dense_spec {Φ : (Nat → Bool) → Prop} {u : Solver} (hS : SearchInv Φ u) :
    DenseOut u (walkMid (INC! u walks).flushLargeWatchesIrredundant.1 (INC! u walks).flushLargeWatchesIrredundant.2)
      (INC! u walks).flushLargeWatchesIrredundant.1 := by
  have e1 : SFr (INC! u walks) u := by sf_rfl
  have hS1 := e1.searchInv hS
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := flushLargeWatchesIrredundant_spec hS1.inv hS1.marks
  have f8 := flushLargeWatchesIrredundant_act (INC! u walks)
  have hW8 := walkMid_act (INC! u walks).flushLargeWatchesIrredundant.1 (INC! u walks).flushLargeWatchesIrredundant.2
  have f9 := flushLargeWatchesIrredundant_fx (INC! u walks)
  have hW9 := walkMid_fx (INC! u walks).flushLargeWatchesIrredundant.1 (INC! u walks).flushLargeWatchesIrredundant.2
  generalize (INC! u walks).flushLargeWatchesIrredundant = R at f1 f2 f3 f4 f5 f6 f7 f8 hW8 f9 hW9 ⊢
  obtain ⟨irr, s2⟩ := R
  dsimp only at f1 f2 f3 f4 f5 f6 f7 f8 hW8 f9 hW9 ⊢
  have x2 : stripX s2 = stripX u := (stripX_of_strip f1).trans rfl
  have ex : ∀ {α : Type} (g : Solver → α), (∀ x, g (stripX x) = g x) → g s2 = g u := by
    intro α g hg; rw [← hg s2, ← hg u, x2]
  have s2ar : s2.arena = u.arena := by have := congrArg Solver.arena f1; exact this
  have s2v : s2.vars = u.vars := ex (·.vars) (fun _ => rfl)
  have s2a : s2.asg = u.asg := ex (·.asg) (fun _ => rfl)
  have hl : s2.arena.Layout := by rw [s2ar]; exact hS.inv.layout
  have hvalid : ∀ pr ∈ pairsOf irr, pr.1.toNat < 2 * s2.vars.toNat ∧ pr.2.toNat < 2 * s2.vars.toNat := by
    intro pr hpr
    obtain ⟨_, k2, k3, _⟩ := hS.inv.ws.bin _ _ (f6 pr hpr).1
    rw [s2v]; exact ⟨validLit_lt k2, validLit_lt k3⟩
  have hirr : ∀ b, b < irr.size / 2 → (irr.get! (2 * b)).toNat < 2 * s2.vars.toNat ∧
      (irr.get! (2 * b + 1)).toNat < 2 * s2.vars.toNat := by
    intro b hb
    exact hvalid _ (List.mem_map.mpr ⟨b, List.mem_range'.mpr ⟨b, by omega, by simp⟩, rfl⟩)
  have hlitS : ∀ c ∈ s2.arena.chain 0 s2.arena.sizeWards, s2.arena.garbage c = false →
      ∀ x ∈ s2.arena.litsL c, x.toNat < 2 * s2.vars.toNat := by
    intro c hc hg x hx
    rw [s2ar] at hc hg hx
    obtain ⟨_, _, _, _, _, _, hv⟩ := hS.inv.ws.live c ⟨hc, hg⟩
    rw [s2v]; exact validLit_lt (hv x hx)
  obtain ⟨lc, W, p, ov, st, hCL, hWss, hov, hv⟩ := walkMid_spec irr s2 (2 * s2.vars.toNat) hirr hl hlitS
  rw [hv]
  have xl : stripX lc = stripX { s2 with watching := false, watches := #[], arena := lc.arena } :=
    stripX_of_strip hCL.strip
  have la : lc.asg = u.asg := by have := congrArg Solver.asg hCL.strip; exact this.trans s2a
  have s2'ar : ({ s2 with watching := false, watches := #[] } : Solver).arena = u.arena := s2ar
  have s2'a : ({ s2 with watching := false, watches := #[] } : Solver).asg = u.asg := s2a
  have hga : GSet u.arena lc.arena := by have := hCL.gset; rw [s2'ar] at this; exact this
  have hW1 := hWss.1
  have hAct : actF (walkMid irr s2).flags = actF u.flags := hW8.trans f8
  rw [hv] at hAct
  have hFx : fxS (walkMid irr s2).flags = fxS u.flags := hW9.trans f9
  rw [hv] at hFx
  refine ⟨?_, hga, fun x hx hg1 hg0 => ?_, ?_, fun l hl w hw => ?_, fun l hl => ?_, fun pr hpr => ?_,
    fun a b hab ha hb hlt => ?_, hAct, hFx⟩
  · show stripX { lc with overflowed := ov, stats := st, asg := { lc.asg with phaseSaved := p }, watches := W } = _
    have e3 : stripX { lc with overflowed := ov, stats := st, asg := { lc.asg with phaseSaved := p }, watches := W } =
        { stripX lc with asg := { lc.asg with phaseSaved := p } } := rfl
    have e4 : stripX { s2 with watching := false, watches := #[], arena := lc.arena } =
        { stripX s2 with watching := false } := rfl
    rw [e3, xl, la, e4, x2]
  · have := hCL.gsat x (by rw [s2'ar]; exact hx) hg1 (by rw [s2'ar]; exact hg0)
    rw [s2'ar] at this
    obtain ⟨g1, l, hl, hlt⟩ := this
    refine ⟨g1, l, hl, ?_⟩
    unfold IsTrue at hlt ⊢; rw [s2'a] at hlt
    exact hlt
  · show W.size = u.watches.size; rw [hW1, f2]
  · have hl' : l < 2 * s2.vars.toNat := by rw [s2v]; exact hl
    rcases hWss.2.1 l hl' w hw with h1 | h1
    · have h0 := f3 l hl
      have hnil : (s2.watches[l]!).data.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
      rw [hnil] at h1; simp at h1
    · exact h1
  · show W[l]! = u.watches[l]!
    rw [hWss.2.2 l (by rw [s2v]; exact hl), f4 l hl]
  · obtain ⟨g1, g2, g3, _⟩ := f6 pr hpr
    exact ⟨g1, g2, g3⟩
  · have hv := (hS.inv.ws.bin a b hab).2.1
    exact f7 a b (validLit_lt hv) hab ha hb hlt

theorem WLI.arena {t s : Solver} (hI : WLI t s (t.arena.chain 0 t.arena.sizeWards) []) (hl : t.arena.Layout) :
    s.arena.Layout ∧ s.arena.chain 0 s.arena.sizeWards = t.arena.chain 0 t.arena.sizeWards ∧
    (∀ x ∈ t.arena.chain 0 t.arena.sizeWards, s.arena.garbage x = t.arena.garbage x ∧
      s.arena.redundant x = t.arena.redundant x ∧ s.arena.size x = t.arena.size x) := by
  have hsw : s.arena.sizeWards = t.arena.sizeWards := by simp [Arena.sizeWards, hI.wsize]
  have hch : t.arena.chain 0 t.arena.sizeWards = s.arena.chain 0 s.arena.sizeWards := by
    rw [hsw]
    exact chain_congr hsw.symm _ 0 (fun x hx => (hI.sizeD x hx).2.2.1.symm)
  refine ⟨⟨?_, by rw [hI.wsize, hsw]; exact hl.mult4, by rw [hsw]; exact hl.bound⟩, hch.symm, fun x hx =>
    ⟨flag_eq_of_word0 (hI.sizeD x hx).1 _, flag_eq_of_word0 (hI.sizeD x hx).1 _, (hI.sizeD x hx).2.1⟩⟩
  rw [← hch]
  exact layoutFrom_congr hsw.symm _ 0 (fun x hx => ⟨(hI.sizeD x hx).2.2.1.symm, fun _ => (hI.sizeD x hx).2.2.2⟩) hl.chain

theorem resume_spec {Φ : (Nat → Bool) → Prop} {u v : Solver} {irr : U32Vec} (hS : SearchInv Φ u)
    (hc : u.inconsistent = false) (h0 : u.level = 0) (ht : u.trailL = []) (hp : u.propagate = 0)
    (hD : DenseOut u v irr) :
    SearchInv Φ (v.resumeSparseMode irr) ∧ IMono u (v.resumeSparseMode irr) ∧
      (v.resumeSparseMode irr).inconsistent = false := by
  have ev : ∀ {α : Type} (g : Solver → α), (∀ x, g (stripX x) = g x) →
      g v = g ({ stripX u with watching := false, asg := { u.asg with phaseSaved := v.asg.phaseSaved } } : Solver) := by
    intro α g hg; rw [← hg v, hD.sx]
  have vinc : v.inconsistent = false := by rw [ev (·.inconsistent) (fun _ => rfl)]; exact hc
  have vvars : v.vars = u.vars := ev (·.vars) (fun _ => rfl)
  have vasg : v.asg = { u.asg with phaseSaved := v.asg.phaseSaved } := ev (·.asg) (fun _ => rfl)
  have hlu := hS.inv.layout
  have hlv : v.arena.Layout := hD.gset.layout hlu
  have hchv : v.arena.chain 0 v.arena.sizeWards = u.arena.chain 0 u.arena.sizeWards := hD.gset.chain hlu
  unfold resumeSparseMode
  rw [ite_eq_right (by rw [vinc]; simp)]
  dsimp only
  obtain ⟨W1, e1, w1s, w1l, w1h⟩ := flushLargeConnected_spec v (by rw [vvars]; exact hD.wlow)
  rw [e1, resumeWatchingIrredundantBinaries_eq]
  have hvb := hS.inv.ws.varsBound
  have hwsz := hS.inv.ws.watchesSize
  have hpv : ∀ pr ∈ pairsOf irr, u.ValidLit pr.1 ∧ u.ValidLit pr.2 := fun pr hpr =>
    ⟨(hS.inv.ws.bin _ _ (hD.psound pr hpr).1).2.1, (hS.inv.ws.bin _ _ (hD.psound pr hpr).1).2.2.1⟩
  generalize hf2 : ({ ({ v with watches := W1 } : Solver) with watching := true } : Solver) = f2
  have f2w : f2.watches = W1 := by rw [← hf2]
  have f2ar : f2.arena = v.arena := by rw [← hf2]
  have f2a : f2.asg = v.asg := by rw [← hf2]
  have f2v : f2.vars = u.vars := by rw [← hf2]; exact vvars
  have x2 : stripX f2 = { stripX v with watching := true } := by rw [← hf2]; rfl
  have hW2 : ∀ l : Lit, WordsOK (f2.watchesOf l).data.toList := by
    intro l
    show WordsOK (f2.watches[l.toNat]!).data.toList
    rw [f2w]
    by_cases hl : l.toNat < 2 * v.vars.toNat
    · have h0' := w1l _ hl
      have hnil : (W1[l.toNat]!).data.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0')
      rw [hnil]; trivial
    · rw [w1h _ (by omega), hD.whigh _ (by rw [← vvars]; omega)]; exact hS.inv.ws.words l
  obtain ⟨r1, r2, r3, r4⟩ := rwb_spec (pairsOf irr) f2 hW2 (fun pr hpr => by
    obtain ⟨k1, k2⟩ := hpv pr hpr
    have := validLit_lt k1; have := validLit_lt k2
    rw [f2w, w1s, hD.wsize]; omega)
  generalize hf3 : (pairsOf irr).foldl rwbStep f2 = f3 at r1 r2 r3 r4
  have f3ar : f3.arena = v.arena := by rw [r3]; exact f2ar
  have f3a : f3.asg = v.asg := by rw [r3]; exact f2a
  have f3v : f3.vars = u.vars := by rw [r3]; exact f2v
  have f3s : f3.watches.size = u.watches.size := by rw [r2, f2w, w1s, hD.wsize]
  have x3 : stripX f3 = { stripX v with watching := true } := by rw [r3]; exact x2
  have hlay3 : f3.arena.Layout := by rw [f3ar]; exact hlv
  have hlive3 : ∀ n ∈ f3.arena.chain 0 f3.arena.sizeWards, f3.arena.garbage n = false →
      u.LiveRef n ∧ f3.arena.litsL n = u.arena.litsL n ∧ f3.arena.size n = u.arena.size n := by
    intro n hn hg
    rw [f3ar] at hn hg ⊢
    have hn' : n ∈ u.arena.chain 0 u.arena.sizeWards := by rw [← hchv]; exact hn
    have hgu : u.arena.garbage n = false := by
      cases e : u.arena.garbage n
      · rfl
      · have := (hD.gset.flags hn').2.2 e; rw [hg] at this; exact absurd this (by simp)
    obtain ⟨g1, _, g3⟩ := hD.gset.size hlu hn'
    exact ⟨⟨hn', hgu⟩, g3, g1⟩
  have hI := watchLargeClauses_spec (t := f3) hlay3
    (fun n hn hg x hx => by
      obtain ⟨hlu', e3, _⟩ := hlive3 n hn hg
      rw [e3] at hx
      have := validLit_lt ((hS.inv.ws.live n hlu').2.2.2.2.2.2 x hx)
      rw [f3s]; omega)
    (fun n hn hg => by
      obtain ⟨hlu', _, e2⟩ := hlive3 n hn hg
      rw [e2]; have := (hS.inv.ws.live n hlu').1; omega) r1
  generalize hf4 : f3.watchLargeClauses = f4 at hI
  obtain ⟨A1, A2, A3⟩ := WLI.arena hI hlay3
  have hch3 : f3.arena.chain 0 f3.arena.sizeWards = u.arena.chain 0 u.arena.sizeWards := by rw [f3ar]; exact hchv
  have hval3 : f3.asg.values = u.asg.values := by rw [f3a, vasg]
  have hmem3 : ∀ x, x ∈ u.refsL → x ∈ f3.arena.chain 0 f3.arena.sizeWards := fun x hx => by rw [hch3]; exact hx
  have f2e : ∀ l : Lit, f2.entries l = parseWatches (W1[l.toNat]!).data.toList := by
    intro l; unfold entries watchesOf; rw [f2w]
  have hgv : ∀ x ∈ u.refsL, f4.arena.garbage x = v.arena.garbage x := fun x hx => by
    rw [(A3 x (hmem3 x hx)).1, f3ar]
  have hRB : RebuildPre u f4.arena f4.watches (pairsOf irr) := by
    refine ⟨A1, A2.trans hch3, fun x hx hg => ?_, fun x hx hg => ?_, fun x hx hg hg0 => ?_,
      by rw [hI.wsz, f3s], fun l => hI.words l, fun l hl => ?_, fun l hl => ?_, hD.psound, hD.pcomp,
      fun l hl b => ?_⟩
    · rw [hgv x hx]; exact (hD.gset.flags hx).2.2 hg
    · have hx3 := hmem3 x hx
      obtain ⟨g1, g2, g3⟩ := A3 x hx3
      have hg3 : f3.arena.garbage x = false := by rw [← g1]; exact hg
      obtain ⟨hlu', e3, e2⟩ := hlive3 x hx3 hg3
      obtain ⟨d1, d2, d3⟩ := hI.done x hx3 hg3
      refine ⟨by rw [g2, f3ar]; exact (hD.gset.flags hx).1, by rw [g3, e2], d1, by rw [← e3]; exact d2, ?_⟩
      intro ⟨y, hy, hny⟩
      apply not_false_of_vNeg (u := u)
      rw [← hval3]
      apply d3
      refine ⟨y, by rw [e3]; exact hy, ?_⟩
      rw [hval3]; exact vNeg_false_of_not_false hS.inv.core hny
    · have : v.arena.garbage x = true := by rw [← hgv x hx]; exact hg
      exact hD.gsat x hx this hg0
    · obtain ⟨E, hE, hEm, _⟩ := hI.ent l
      have hE0 : E = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro e he
        obtain ⟨n, hn, hgn, hc⟩ := hEm e he
        obtain ⟨hlu', e3, e2⟩ := hlive3 n hn hgn
        have hsz := (hS.inv.ws.live n hlu').1
        have hperm := (hI.done n hn hgn).2.1
        have hl' : l ∈ f3.arena.litsL n := by
          rcases hc with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> apply hperm.subset <;> apply lit_mem_litsL
          · rw [(hI.sizeD n hn).2.1, e2]; omega
          · rw [(hI.sizeD n hn).2.1, e2]; omega
        rw [e3] at hl'
        have := validLit_lt ((hS.inv.ws.live n hlu').2.2.2.2.2.2 l hl')
        omega
      obtain ⟨E', hE', hE'm, _⟩ := r4 l
      have hE'0 : E' = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro e he
        obtain ⟨b, _, hb⟩ := hE'm e he
        rcases hb with hb | hb
        · have := validLit_lt (hpv _ hb).1; simp at this; omega
        · have := validLit_lt (hpv _ hb).2; simp at this; omega
      have : f4.entries l = u.entries l := by
        rw [hE, hE0, List.append_nil, hE', hE'0, List.append_nil, f2e]
        unfold entries watchesOf
        rw [w1h _ (by rw [vvars]; exact hl), hD.whigh _ hl]
      exact this
    · obtain ⟨E, hE, hEm, hcnt⟩ := hI.ent l
      obtain ⟨E', hE', hE'm, hE'c, _⟩ := r4 l
      have h2nil : f2.entries l = [] := by
        rw [f2e]
        have h0' := w1l _ (by rw [vvars]; exact hl)
        have hnil : (W1[l.toNat]!).data.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0')
        rw [hnil]; rfl
      refine ⟨E', E, ?_, hE'm, hE'c, fun e he => ?_, fun r => ?_⟩
      · show f4.entries l = E' ++ E
        rw [hE, hE', h2nil, List.nil_append]
      · obtain ⟨n, hn, hgn, hc⟩ := hEm e he
        exact ⟨n, by have := hn; rw [hch3] at this; exact this, by rw [(A3 n hn).1]; exact hgn, hc⟩
      · rw [hcnt r]
        by_cases hr : r ∈ u.refsL
        · have hr3 := hmem3 r hr
          have hg' := (A3 r hr3).1
          by_cases hg4 : f4.arena.garbage r = false
          · rw [ite_eq_left (And.intro hr3 (by rw [← hg']; exact hg4)), ite_eq_left (And.intro hr hg4)]
          · rw [ite_eq_right (fun h => hg4 (by rw [hg']; exact h.2)), ite_eq_right (fun h => hg4 h.2)]
        · have hr3 : r ∉ f3.arena.chain 0 f3.arena.sizeWards := by rw [hch3]; exact hr
          rw [ite_eq_right (fun h => hr3 h.1), ite_eq_right (fun h => hr h.1)]
    · obtain ⟨E, hE, hEm, _⟩ := hI.ent l
      obtain ⟨E', hE', _, _, hE'n⟩ := r4 l
      have h2nil : f2.entries l = [] := by
        rw [f2e]
        have h0' := w1l _ (by rw [vvars]; exact hl)
        have hnil : (W1[l.toNat]!).data.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0')
        rw [hnil]; rfl
      show (f4.entries l).count _ = _
      have hE0 : E.count (.bin b) = 0 := List.count_eq_zero.mpr (fun he => by
        obtain ⟨n, _, _, hc⟩ := hEm _ he
        rcases hc with ⟨e, _⟩ | ⟨e, _⟩ <;> cases e)
      rw [hE, hE', h2nil, List.nil_append, List.count_append, hE0, Nat.add_zero, hE'n b]
  -- the final propagation on an empty trail
  have hT : SFr ({ f4 with propagate := 0 } : Solver) (rebuilt u v.asg.phaseSaved f4.arena f4.watches) := by
    have e4 : f4.flags = f3.flags := by have := congrArg Solver.flags hI.frame; exact this
    have e3 : f3.flags = v.flags := by rw [r3, ← hf2]
    refine sfr_of_stripX ?_ rfl rfl ?_ ?_
    rotate_left
    · show actF f4.flags = actF u.flags
      rw [e4, e3]; exact hD.act
    · show fxS f4.flags = fxS u.flags
      rw [e4, e3]; exact hD.fx
    have x4 : stripX f4 = stripX f3 := by
      have := congrArg (fun x : Solver => ({ x with flags := default, stats := default, overflowed := false } : Solver))
        hI.frame
      exact this
    show { stripX f4 with propagate := 0 } = stripX (rebuilt u v.asg.phaseSaved f4.arena f4.watches)
    rw [x4, x3, hD.sx]
    have eT : stripX (rebuilt u v.asg.phaseSaved f4.arena f4.watches) = { stripX u with watching := u.watching, propagate := u.propagate, asg := { u.asg with phaseSaved := v.asg.phaseSaved } } := rfl
    rw [eT, hS.watching, hp]
  have hf5a : ({ f4 with propagate := 0 } : Solver).asg = { u.asg with phaseSaved := v.asg.phaseSaved } :=
    hT.same.asg
  have htr : ({ f4 with propagate := 0 } : Solver).asg.trail.size = 0 := by
    rw [hf5a]; show u.asg.trail.size = 0; rw [← length_trailL, ht]; rfl
  have huf : ({ f4 with propagate := 0 } : Solver).asg.unflushed = 0 := by
    rw [hf5a]
    have hcnt := (ufCount_iff u).mp hS.inv.rsizes.ufc
    rw [ht] at hcnt
    show u.asg.unflushed = 0
    exact UInt32.toNat_inj.mp (by rw [← hcnt]; rfl)
  have hsf : SFr (if ({ f4 with propagate := 0 } : Solver).probing then
      (({ f4 with propagate := 0 } : Solver).probingPropagate none true).1
      else ({ f4 with propagate := 0 } : Solver).searchPropagate.1) ({ f4 with propagate := 0 } : Solver) := by
    split
    · exact probingPropagate_empty _ htr huf
    · exact searchPropagate_empty _ htr huf
  have hall := hsf.trans hT
  exact ⟨hall.searchInv (hRB.searchInv (q := v.asg.phaseSaved) hS h0 ht hp),
    IMono.of ((hRB.irrMono (q := v.asg.phaseSaved) hS h0 ht).trans hall.irrMono) (hall.flg.trans rfl),
    by rw [Flg.inconsistent hall.flg]; exact hc⟩

/-- `walking_phase` (walk.c) at the root level with an empty trail keeps the search invariants. -/
theorem walkingPhase_spec {Φ : (Nat → Bool) → Prop} {u : Solver} (hS : SearchInv Φ u) (hc : u.inconsistent = false)
    (h0 : u.level = 0) (ht : u.trailL = []) (hp : u.propagate = 0) :
    SearchInv Φ u.walkingPhase ∧ IMono u u.walkingPhase ∧ u.walkingPhase.inconsistent = false := by
  unfold walkingPhase
  dsimp only
  exact resume_spec hS hc h0 ht hp (dense_spec hS)

end Solver
end LeanKissat
