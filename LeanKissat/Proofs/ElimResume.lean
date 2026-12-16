import LeanKissat.Proofs.ElimRound
import LeanKissat.Proofs.SortAllFalse
import LeanKissat.Proofs.SortElev

/-!
# Resuming sparse mode after elimination (`kissat_resume_sparse_mode`)

The clauses with a true literal or an eliminated variable are removed, the others are sorted and
watched again; with the propagation position reset, the result is a search state.
-/

namespace LeanKissat
namespace Solver

section Resume
variable {Φ : (Nat → Bool) → Prop}
open _root_.LeanKissat.Arena

/-- The body of the loop of `resume_watching_large_clauses_after_elimination`. -/
def resStep (s : Solver) (ref : Ref) : Solver :=
  if s.arena.garbage ref then s
  else if s.collectAfterElim ref 0 then s.markClauseAsGarbage ref
  else s.rewatchClause ref

theorem resumeWatchStep_eq (s : Solver) (ref : Ref) : s.resumeWatchStep ref = resStep s ref := by
  unfold resumeWatchStep resStep
  split
  · rfl
  split
  · rfl
  · rfl

theorem resumeWatching_eq (s : Solver) (hl : s.arena.Layout) :
    s.resumeWatchingAfterElim = (s.arena.chain 0 s.arena.sizeWards).foldl resStep s := by
  unfold resumeWatchingAfterElim
  rw [Arena.clauseRefsFrom_eq0 hl, List.foldl_toArray]
  congr 1

/-! ### Arena facts -/

theorem rwArena_allFalse (s : Solver) (ref : Ref) (h2 : 2 ≤ (s.arena.size ref).toNat) (k : UInt32)
    (hf : ∀ x ∈ s.arena.litsL ref, vNeg (s.asg.values.get! x.toNat) = true ∧ s.asg.aLevel.get! (IDX x).toNat = k)
    (hin : litPos ref 0 + (s.arena.size ref).toNat ≤ s.arena.words.size) :
    (s.rwArena ref).litsL ref = s.arena.litsL ref := by
  have hw : s.rwWords ref = s.arena.words := by
    unfold rwWords
    exact sortLiterals_allFalse _ _ _ _ _ _ k h2 (fun j hj => (hf _ (lit_mem_litsL' s.arena ref j hj)).1)
      (fun j hj => (hf _ (lit_mem_litsL' s.arena ref j hj)).2) hin
  unfold rwArena
  rw [hw]
  unfold Arena.litsL
  rw [Arena.size_setSearched]
  apply List.map_congr_left
  intro j _
  rw [Arena.lit_setSearched]

theorem setGarbage_wsize (a : Arena) (r : Ref) (b : Bool) : (a.setGarbage r b).words.size = a.words.size := by
  unfold Arena.setGarbage Arena.setFlag Arena.setWord0; simp only [U32Vec.size_set!]

theorem setGarbage_get (a : Arena) (r : Ref) (b : Bool) (j : Nat) (hj : j ≠ Arena.base r) :
    (a.setGarbage r b).words.get! j = a.words.get! j := by
  unfold Arena.setGarbage Arena.setFlag Arena.setWord0
  exact U32Vec.get!_set!_ne _ _ _ _ (Ne.symm hj)

theorem eqOn_setGarbage {a b : Arena} {lo hi : Nat} (h : EqOn a b lo hi) (hs : a.words.size = b.words.size) (r : Ref) :
    EqOn (a.setGarbage r true) (b.setGarbage r true) lo hi := by
  intro j h1 h2
  by_cases e : j = Arena.base r
  · subst e
    unfold Arena.setGarbage Arena.setFlag Arena.setWord0
    simp only [ite_true]
    rw [U32Vec.get!_set!, U32Vec.get!_set!]
    have hw : a.word0 r = b.word0 r := h _ h1 h2
    rw [hw, hs]
    split
    · rfl
    · exact hw
  · rw [setGarbage_get _ _ _ _ e, setGarbage_get _ _ _ _ e]; exact h j h1 h2

theorem collect_congr {s t : Solver} {c : Ref} (hsz : s.arena.size c = t.arena.size c)
    (hl : ∀ k, k < (t.arena.size c).toNat → s.arena.lit c k = t.arena.lit c k) (hv : s.asg.values = t.asg.values)
    (he : ∀ v, elimF s.flags v = elimF t.flags v) :
    ∀ n i, (t.arena.size c).toNat - i = n → s.collectAfterElim c i = t.collectAfterElim c i := by
  intro n
  induction n with
  | zero =>
    intro i hi
    conv => lhs; rw [collectAfterElim]
    conv => rhs; rw [collectAfterElim]
    rw [hsz, ite_eq_right (by omega), ite_eq_right (by omega)]
  | succ n ih =>
    intro i hi
    have hlt : i < (t.arena.size c).toNat := by omega
    conv => lhs; rw [collectAfterElim]
    conv => rhs; rw [collectAfterElim]
    rw [hsz, ite_eq_left hlt, ite_eq_left hlt]
    dsimp only
    rw [hl i hlt, ih (i + 1) (by omega)]
    have h1 : s.value (t.arena.lit c i) = t.value (t.arena.lit c i) := by unfold value; rw [hv]
    have h2 : (s.varFlags (IDX (t.arena.lit c i)) &&& VarFlags.eliminated != 0) =
        (t.varFlags (IDX (t.arena.lit c i)) &&& VarFlags.eliminated != 0) := he _
    rw [h1, h2]

/-! ### Marking a clause garbage during the loop -/

theorem base_notin {B : Arena} {N : List Ref} (hN : LayoutTo B 0 B.sizeWards N) {n ref : Ref} (hn : n ∈ N)
    (hr : ref ∈ N) (hne : n ≠ ref) :
    ∀ (x : Arena), EqOn x (x.setGarbage ref true) (4 * n.toNat) (4 * n.toNat + 4 * wardsOfClause (B.ext n)) := by
  intro x j h1 h2
  have hw := wardsOfClause_pos (B.ext ref)
  have := hN.disjoint n hn ref hr hne
  rw [setGarbage_get _ _ _ _ (by unfold base; omega)]

/-- Marking the clause `ref` (still to do) garbage in both the state and the base of the loop. -/
theorem wli_setGarbage {tb s : Solver} {Dn M : List Ref} {ref : Ref}
    (hN : LayoutTo tb.arena 0 tb.arena.sizeWards (Dn ++ ref :: M)) (hlay : tb.arena.Layout)
    (h2 : ∀ n ∈ Dn ++ ref :: M, tb.arena.garbage n = false → 2 ≤ (tb.arena.size n).toNat)
    (hI : WLI tb s Dn (ref :: M)) (F : U32Vec) (st : Counters) :
    WLI { tb with arena := tb.arena.setGarbage ref true, flags := F, stats := st }
      { s with arena := s.arena.setGarbage ref true, flags := F, stats := st } Dn (ref :: M) := by
  have hnd := hN.nodup
  have hrefD : ref ∉ Dn := by
    intro h; rw [List.nodup_append] at hnd; exact hnd.2.2 ref h ref (by simp) rfl
  have href : ref ∈ Dn ++ ref :: M := by simp
  have hchain : tb.arena.chain 0 tb.arena.sizeWards = Dn ++ ref :: M :=
    hN.chain_eq _ (by have := hN.length_le; omega)
  obtain ⟨G, -, -⟩ := setGarbage_gset hlay (r := ref) (by rw [hchain]; exact href)
  have hext : ∀ n ∈ Dn ++ ref :: M, (tb.arena.setGarbage ref true).ext n = tb.arena.ext n := fun n hn =>
    (G.ext hlay n (by rw [hchain]; exact hn)).1
  have hfix : ∀ n ∈ Dn ++ ref :: M, n ≠ ref → ∀ x : Arena,
      EqOn x (x.setGarbage ref true) (4 * n.toNat) (4 * n.toNat + 4 * wardsOfClause (tb.arena.ext n)) :=
    fun n hn hne => base_notin hN hn href hne
  have hD : ∀ n ∈ Dn, n ≠ ref ∧ n ∈ Dn ++ ref :: M := fun n hn => ⟨fun e => hrefD (e ▸ hn), by simp [hn]⟩
  have hgar : ∀ n ∈ Dn, (tb.arena.setGarbage ref true).garbage n = tb.arena.garbage n := by
    intro n hn
    obtain ⟨hne, hn'⟩ := hD n hn
    have hwp := wardsOfClause_pos (tb.arena.ext n)
    have : (tb.arena.setGarbage ref true).word0 n = tb.arena.word0 n :=
      (hfix n hn' hne tb.arena (4 * n.toNat) (Nat.le_refl _) (by omega)).symm
    unfold Arena.garbage Arena.flag; rw [this]
  have hkeep : ∀ n ∈ Dn, tb.arena.garbage n = false →
      (s.arena.setGarbage ref true).lit n 0 = s.arena.lit n 0 ∧ (s.arena.setGarbage ref true).lit n 1 = s.arena.lit n 1 := by
    intro n hn hgn
    obtain ⟨hne, hn'⟩ := hD n hn
    have eS := hfix n hn' hne s.arena
    have hf := fits_ext' tb.arena n
    have hs2 := h2 n hn' hgn
    have hse := size_le_ext tb.arena n
    exact ⟨(eS (litPos n 0) (by unfold litPos base; omega) (by unfold litPos base; omega)).symm,
      (eS (litPos n 1) (by unfold litPos base; omega) (by unfold litPos base; omega)).symm⟩
  refine ⟨?_, fun n hn => ?_, fun n hn => ?_, fun n hn hg => ?_, fun n hn hg => ?_, fun l => ?_, hI.words, hI.wsz, ?_⟩
  · dsimp only
    rw [setGarbage_wsize, setGarbage_wsize, hI.wsize]
  · dsimp only
    rw [hext n (List.mem_append_right Dn hn)]
    exact eqOn_setGarbage (hI.todo n hn) hI.wsize ref
  · dsimp only
    obtain ⟨hne, hn'⟩ := hD n hn
    obtain ⟨o1, o2, o3, o4⟩ := hI.sizeD n hn
    have eS := hfix n hn' hne s.arena
    have eT := hfix n hn' hne tb.arena
    have hwp := wardsOfClause_pos (tb.arena.ext n)
    have hf := fits_ext' tb.arena n
    have w0s : (s.arena.setGarbage ref true).word0 n = s.arena.word0 n :=
      (eS (4 * n.toNat) (Nat.le_refl _) (by omega)).symm
    have w0t : (tb.arena.setGarbage ref true).word0 n = tb.arena.word0 n :=
      (eT (4 * n.toNat) (Nat.le_refl _) (by omega)).symm
    have szs : (s.arena.setGarbage ref true).size n = s.arena.size n :=
      (eS (4 * n.toNat + 2) (by omega) (by omega)).symm
    have szt : (tb.arena.setGarbage ref true).size n = tb.arena.size n :=
      (eT (4 * n.toNat + 2) (by omega) (by omega)).symm
    rw [← o3] at eS
    obtain ⟨x1, x2⟩ := ext_of_eqOn eS o4
    exact ⟨by rw [w0s, w0t, o1], by rw [szs, szt, o2], by rw [x1, o3, hext n hn'], x2⟩
  · dsimp only at hg ⊢
    obtain ⟨hne, hn'⟩ := hD n hn
    have hgt : tb.arena.garbage n = false := by rw [← hgar n hn]; exact hg
    obtain ⟨d1, d2, d3, d4, d5⟩ := hI.done n hn hgt
    obtain ⟨-, o2, -, -⟩ := hI.sizeD n hn
    have hmono := wardsOfClause_mono (size_le_ext tb.arena n)
    have eS' : EqOn s.arena (s.arena.setGarbage ref true) (4 * n.toNat)
        (4 * n.toNat + 4 * wardsOfClause (s.arena.size n).toNat) :=
      (hfix n hn' hne s.arena).mono (Nat.le_refl _) (by rw [o2]; omega)
    have eT' : EqOn tb.arena (tb.arena.setGarbage ref true) (4 * n.toNat)
        (4 * n.toNat + 4 * wardsOfClause (tb.arena.size n).toNat) :=
      (hfix n hn' hne tb.arena).mono (Nat.le_refl _) (by omega)
    obtain ⟨-, a1, -, a3⟩ := clause_eq_of_eqOn eS'
    obtain ⟨-, -, b2, b3⟩ := clause_eq_of_eqOn eT'
    refine ⟨by rw [← a1]; exact d1, by rw [← a3, ← b3]; exact d2, fun h => ?_, fun h3 h => ?_, fun h3 hl hlT => ?_⟩
    · rw [(hkeep n hn hgt).1]
      exact d3 (by rw [b3]; exact h)
    · rw [(hkeep n hn hgt).2]
      exact d4 (by rw [b2]; exact h3) (by rw [b3]; exact h)
    · rw [(hkeep n hn hgt).2, ← lit_eq_of_litsL_eq b3 (k := 0) (by rw [b2]; omega),
        ← lit_eq_of_litsL_eq b3 (k := 1) (by rw [b2]; omega)]
      exact d5 (by rw [b2]; exact h3) (by rw [b3]; exact hl) (by rw [b3]; exact hlT)
  · dsimp only at hg ⊢
    obtain ⟨hne, hn'⟩ := hD n hn
    have hgt : tb.arena.garbage n = true := by rw [← hgar n hn]; exact hg
    rw [hext n hn']
    exact eqOn_setGarbage (hI.skip n hn hgt) hI.wsize ref
  · obtain ⟨E, hE, hEm, hcnt⟩ := hI.ent l
    refine ⟨E, hE, fun e he => ?_, fun r => ?_⟩
    · obtain ⟨n, hn, hgn, hc⟩ := hEm e he
      obtain ⟨k2, k3⟩ := hkeep n hn hgn
      refine ⟨n, hn, by dsimp only; rw [hgar n hn]; exact hgn, ?_⟩
      dsimp only; rw [k2, k3]; exact hc
    · rw [hcnt r]
      dsimp only
      by_cases hr : r ∈ Dn
      · rw [hgar r hr]
        cases hg : tb.arena.garbage r
        · obtain ⟨k2, k3⟩ := hkeep r hr hg
          rw [k2, k3]
        · simp only [Bool.true_eq_false, and_false, ite_false]
      · simp only [hr, false_and, ite_false]
  · show ({ stripRW s with flags := F, stats := st } : Solver) = { stripRW tb with flags := F, stats := st }
    rw [hI.frame]

/-! ### The loop -/

theorem litsL_of_out {A x y : Arena} {N : List Ref} (hN : LayoutTo A 0 A.sizeWards N) {n ref : Ref} (hn : n ∈ N)
    (hr : ref ∈ N) (hne : n ≠ ref) (hsz : x.size n = A.size n)
    (hout : ∀ j, (j < 4 * ref.toNat ∨ 4 * ref.toNat + 4 * wardsOfClause (A.ext ref) ≤ j) →
      y.words.get! j = x.words.get! j) :
    y.litsL n = x.litsL n := by
  have hd := hN.disjoint n hn ref hr hne
  have hwm := wardsOfClause_mono (size_le_ext A n)
  have hw1 := wardsOfClause_pos (A.ext ref)
  have h : EqOn x y (4 * n.toNat) (4 * n.toNat + 4 * wardsOfClause (x.size n).toNat) := by
    intro j h1 h2
    rw [hsz] at h2
    exact (hout j (by omega)).symm
  exact (clause_eq_of_eqOn h).2.2.2.symm

/-- The solver without flags, statistics, arena and watches. -/
def stripE (x : Solver) : Solver := { x with flags := default, stats := default, arena := default, watches := #[] }

/-- The invariant of the resume loop from `t0` (`Dn` processed, `M` to do): the base arena `A` of the
  rewatching invariant has the collected clauses marked garbage, and the clauses whose literals are
  all false at the same level keep their literals. -/
structure ERI (t0 s : Solver) (Dn M : List Ref) : Prop where
  arena : ∃ A, GSet t0.arena A ∧ (∀ n ∈ t0.arena.chain 0 t0.arena.sizeWards,
      (A.garbage n = true ↔ (t0.arena.garbage n = true ∨ (n ∈ Dn ∧ t0.collectAfterElim n 0 = true)))) ∧
    WLI { s with arena := A, watches := t0.watches } s Dn M ∧
    (∀ n ∈ Dn, A.garbage n = false → ∀ k : UInt32, (∀ x ∈ t0.arena.litsL n,
      vNeg (t0.asg.values.get! x.toNat) = true ∧ t0.asg.aLevel.get! (IDX x).toNat = k) →
      s.arena.litsL n = t0.arena.litsL n)
  fr : stripE s = stripE t0
  act : actF s.flags = actF t0.flags
  fx : fxS s.flags = fxS t0.flags

theorem er_step {t0 s : Solver} {Dn M : List Ref} {ref : Ref}
    (hN : LayoutTo t0.arena 0 t0.arena.sizeWards (Dn ++ ref :: M)) (hlay : t0.arena.Layout)
    (hval : ∀ n ∈ Dn ++ ref :: M, t0.arena.garbage n = false → ∀ x ∈ t0.arena.litsL n,
      x.toNat < t0.watches.size ∧ x.toNat < 2 ^ 31)
    (h2 : ∀ n ∈ Dn ++ ref :: M, t0.arena.garbage n = false → 2 ≤ (t0.arena.size n).toNat)
    (hI : ERI t0 s Dn (ref :: M)) : ERI t0 (resStep s ref) (Dn ++ [ref]) M := by
  obtain ⟨⟨A, G, hiff, hW, hAF⟩, hfr, hact, hfx⟩ := hI
  have hchain : t0.arena.chain 0 t0.arena.sizeWards = Dn ++ ref :: M :=
    hN.chain_eq _ (by have := hN.length_le; omega)
  have hlA : A.Layout := G.layout hlay
  have hchA : A.chain 0 A.sizeWards = Dn ++ ref :: M := (G.chain hlay).trans hchain
  have hNA : LayoutTo A 0 A.sizeWards (Dn ++ ref :: M) := by rw [← hchA]; exact layoutFrom_iff.mp hlA.chain
  have hmemN : ∀ n, n ∈ Dn ++ ref :: M → n ∈ t0.arena.chain 0 t0.arena.sizeWards := fun n hn => by
    rw [hchain]; exact hn
  have hgA0 : ∀ n ∈ Dn ++ ref :: M, A.garbage n = false → t0.arena.garbage n = false := fun n hn hg => by
    cases e : t0.arena.garbage n
    · rfl
    · have := (G.flags (hmemN n hn)).2.2 e; rw [hg] at this; exact absurd this (by simp)
  have hsA : ∀ n ∈ Dn ++ ref :: M, A.size n = t0.arena.size n ∧ A.litsL n = t0.arena.litsL n := fun n hn =>
    ⟨(G.size hlay (hmemN n hn)).1, (G.size hlay (hmemN n hn)).2.2⟩
  have hasg : s.asg = t0.asg := by have := congrArg Solver.asg hfr; exact this
  have hvalB : ∀ n ∈ Dn ++ ref :: M, A.garbage n = false → ∀ x ∈ A.litsL n,
      x.toNat < t0.watches.size ∧ x.toNat < 2 ^ 31 := fun n hn hg x hx => by
    rw [(hsA n hn).2] at hx
    exact hval n hn (hgA0 n hn hg) x hx
  have h2B : ∀ n ∈ Dn ++ ref :: M, A.garbage n = false → 2 ≤ (A.size n).toNat := fun n hn hg => by
    rw [(hsA n hn).1]; exact h2 n hn (hgA0 n hn hg)
  have href : ref ∈ Dn ++ ref :: M := by simp
  have hnd := hN.nodup
  have hrefD : ref ∉ Dn := by
    intro h; rw [List.nodup_append] at hnd; exact hnd.2.2 ref h ref (by simp) rfl
  have hreg : EqOn s.arena A (4 * ref.toNat) (4 * ref.toNat + 4 * wardsOfClause (A.ext ref)) := hW.todo ref (by simp)
  have hwm := wardsOfClause_mono (size_le_ext A ref)
  obtain ⟨e0, -, e2, e3⟩ := clause_eq_of_eqOn (hreg.mono (Nat.le_refl _) (by omega)).symm
  have hgs : s.arena.garbage ref = A.garbage ref := by unfold Arena.garbage Arena.flag; rw [e0]
  have hmemD : ∀ n, n ≠ ref → (n ∈ Dn ++ [ref] ↔ n ∈ Dn) := fun n hne => by simp [hne]
  unfold resStep
  by_cases hg : s.arena.garbage ref = true
  · rw [ite_eq_left hg]
    have hgA : A.garbage ref = true := by rw [← hgs]; exact hg
    refine ⟨⟨A, G, fun n hn => ?_, wl_skip (t := { s with arena := A, watches := t0.watches }) (s := s) hNA hgA hW, fun n hn hgn k hk => ?_⟩, hfr, hact, hfx⟩
    · rw [hiff n hn]
      by_cases e : n = ref
      · subst e
        have h0 : t0.arena.garbage n = true := by
          rcases (hiff n hn).mp hgA with h | h
          · exact h
          · exact absurd h.1 hrefD
        simp [h0]
      · rw [hmemD n e]
    · rcases List.mem_append.mp hn with hn | hn
      · exact hAF n hn hgn k hk
      · simp at hn; subst hn; rw [hgA] at hgn; exact absurd hgn (by simp)
  rw [ite_eq_right hg]
  have hgf : s.arena.garbage ref = false := by simpa using hg
  have hgA : A.garbage ref = false := by rw [← hgs]; exact hgf
  have hcol : s.collectAfterElim ref 0 = t0.collectAfterElim ref 0 := by
    have hl0 : s.arena.litsL ref = t0.arena.litsL ref := e3.symm.trans (hsA ref href).2
    have hs0 : s.arena.size ref = t0.arena.size ref := e2.symm.trans (hsA ref href).1
    exact collect_congr hs0 (fun k hk => lit_eq_of_litsL_eq hl0 (by rw [hs0]; exact hk)) (by rw [hasg])
      (fun v => elimF_of_fxS hfx v) _ 0 rfl
  have hiffD : ∀ n ∈ t0.arena.chain 0 t0.arena.sizeWards, n ≠ ref → ∀ B : Arena, B.garbage n = A.garbage n →
      (B.garbage n = true ↔ (t0.arena.garbage n = true ∨ (n ∈ Dn ++ [ref] ∧ t0.collectAfterElim n 0 = true))) := by
    intro n hn hne B hB
    rw [hB, hiff n hn, hmemD n hne]
  by_cases hc : s.collectAfterElim ref 0 = true
  · rw [ite_eq_left hc]
    have hsh := markClauseAsGarbage_shape s ref
    have ha1 := (markClauseAsGarbage_lf s ref).2.2.2
    have hx1 := markClauseAsGarbage_fxS s ref
    generalize s.markClauseAsGarbage ref = M' at hsh ha1 hx1 ⊢
    generalize M'.flags = F' at hsh
    generalize M'.stats = st' at hsh
    subst hsh
    have hrA : ref ∈ A.chain 0 A.sizeWards := by rw [hchA]; exact href
    obtain ⟨GA, hgA', hoth⟩ := setGarbage_gset hlA hrA
    have hlA' := GA.layout hlA
    have hchA' : (A.setGarbage ref true).chain 0 (A.setGarbage ref true).sizeWards = Dn ++ ref :: M :=
      (GA.chain hlA).trans hchA
    have hNA' : LayoutTo (A.setGarbage ref true) 0 (A.setGarbage ref true).sizeWards (Dn ++ ref :: M) := by
      rw [← hchA']; exact layoutFrom_iff.mp hlA'.chain
    have hW' := wli_setGarbage (tb := { s with arena := A, watches := t0.watches }) (s := s) hNA hlA h2B hW F' st'
    have hW'' := wl_skip (t := { s with arena := A.setGarbage ref true, watches := t0.watches, flags := F', stats := st' })
      (s := { s with arena := s.arena.setGarbage ref true, flags := F', stats := st' }) hNA' hgA' hW'
    refine ⟨⟨A.setGarbage ref true, GSet.trans hlay G GA, fun n hn => ?_, hW'', fun n hn hgn k hk => ?_⟩, hfr,
      ha1.trans hact, hx1.trans hfx⟩
    · by_cases e : n = ref
      · subst e
        rw [← hcol]
        simp [hgA', hc]
      · exact hiffD n hn e _ (by unfold Arena.garbage Arena.flag; rw [hoth n (by rw [hchA, ← hchain]; exact hn) e])
    · rcases List.mem_append.mp hn with hn | hn
      · have hne : n ≠ ref := fun e => hrefD (e ▸ hn)
        have hn' : n ∈ Dn ++ ref :: M := by simp [hn]
        have hgn' : A.garbage n = false := by
          have : (A.setGarbage ref true).word0 n = A.word0 n := hoth n (by rw [hchA]; exact hn') hne
          unfold Arena.garbage Arena.flag at hgn ⊢; rw [← this]; exact hgn
        have hsz := (hW.sizeD n hn).2.1
        rw [show ({ s with flags := F', stats := st', arena := s.arena.setGarbage ref true } : Solver).arena =
          s.arena.setGarbage ref true from rfl]
        have := wardsOfClause_pos (A.ext ref)
        rw [litsL_of_out hNA hn' href hne hsz (fun j hj => setGarbage_get _ _ _ _ (by unfold base; omega))]
        exact hAF n hn hgn' k hk
      · simp at hn; subst hn; rw [hgA'] at hgn; exact absurd hgn (by simp)
  · rw [ite_eq_right hc]
    have hcf : t0.collectAfterElim ref 0 = false := by rw [← hcol]; simpa using hc
    have hstrip : stripRW (s.rewatchClause ref) = stripRW s := by
      rw [rewatchClause_eq, (watchBlocking_fields _ _ _ _).2.2, (watchBlocking_fields _ _ _ _).2.2,
        (rwS_fields s ref).2.2]
    have har : (s.rewatchClause ref).arena = s.rwArena ref := by
      rw [rewatchClause_eq, (watchBlocking_fields _ _ _ _).1, (watchBlocking_fields _ _ _ _).1, (rwS_fields s ref).1]
    have hW' := wl_step (t := { s with arena := A, watches := t0.watches }) (s := s) hNA hvalB h2B hlA hgA hW
    generalize s.rewatchClause ref = s' at hstrip har hW' ⊢
    have htb : ({ s' with arena := A, watches := t0.watches } : Solver) =
        { s with arena := A, watches := t0.watches } := by
      have := congrArg (fun x : Solver => ({ x with arena := A, watches := t0.watches } : Solver)) hstrip
      exact this
    have hfl : s'.flags = s.flags := by have := congrArg Solver.flags hstrip; exact this
    have h2s : 2 ≤ (s.arena.size ref).toNat := by rw [← e2]; exact h2B ref href hgA
    have hin : litPos ref 0 + (s.arena.size ref).toNat ≤ s.arena.words.size := by
      have := (hNA.mem_bounds ref href).2.1
      have := hlA.mult4
      have := fits_ext' A ref
      have := size_le_ext A ref
      have hws : s.arena.words.size = A.words.size := hW.wsize
      rw [hws, ← e2]; unfold litPos base; omega
    obtain ⟨-, r2, -⟩ := rwArena_spec s ref h2s hin
    refine ⟨⟨A, G, fun n hn => ?_, by rw [htb]; exact hW', fun n hn hgn k hk => ?_⟩,
      (congrArg (fun x : Solver => ({ x with flags := default, stats := default } : Solver)) hstrip).trans hfr,
      by rw [hfl]; exact hact, by rw [hfl]; exact hfx⟩
    · by_cases e : n = ref
      · subst e
        simp [hgA, hcf, hgA0 n href hgA]
      · exact hiffD n hn e A rfl
    · rw [har]
      rcases List.mem_append.mp hn with hn | hn
      · have hne : n ≠ ref := fun e => hrefD (e ▸ hn)
        have hn' : n ∈ Dn ++ ref :: M := by simp [hn]
        have hsz := (hW.sizeD n hn).2.1
        have := wardsOfClause_pos (A.ext ref)
        rw [litsL_of_out hNA hn' href hne hsz (fun j hj => r2 j (by omega) (by
          have := fits_ext' A ref
          have := size_le_ext A ref
          rw [← e2]; unfold litPos base; omega))]
        exact hAF n hn hgn k hk
      · simp at hn; subst hn
        have hl0 : s.arena.litsL n = t0.arena.litsL n := e3.symm.trans (hsA n href).2
        rw [rwArena_allFalse s n h2s k (by rw [hl0, hasg]; exact hk) hin, hl0]

theorem er_fold {t0 : Solver} {N : List Ref} (hN : LayoutTo t0.arena 0 t0.arena.sizeWards N) (hlay : t0.arena.Layout)
    (hval : ∀ n ∈ N, t0.arena.garbage n = false → ∀ x ∈ t0.arena.litsL n,
      x.toNat < t0.watches.size ∧ x.toNat < 2 ^ 31)
    (h2 : ∀ n ∈ N, t0.arena.garbage n = false → 2 ≤ (t0.arena.size n).toNat) :
    ∀ (M Dn : List Ref) (s : Solver), Dn ++ M = N → ERI t0 s Dn M → ERI t0 (M.foldl resStep s) N [] := by
  intro M
  induction M with
  | nil => intro Dn s e h; simp at e; subst e; exact h
  | cons ref M ih =>
    intro Dn s e h
    subst e
    simp only [List.foldl_cons]
    exact ih (Dn ++ [ref]) _ (by simp) (er_step hN hlay hval h2 h)

/-- `resume_watching_large_clauses_after_elimination`: the collected clauses are garbage, the other
  live clauses are sorted and watched. -/
theorem resumeLoop_spec {t0 : Solver} (hlay : t0.arena.Layout)
    (hval : ∀ n ∈ t0.arena.chain 0 t0.arena.sizeWards, t0.arena.garbage n = false → ∀ x ∈ t0.arena.litsL n,
      x.toNat < t0.watches.size ∧ x.toNat < 2 ^ 31)
    (h2 : ∀ n ∈ t0.arena.chain 0 t0.arena.sizeWards, t0.arena.garbage n = false → 2 ≤ (t0.arena.size n).toNat)
    (hW : ∀ l, WordsOK (t0.watchesOf l).data.toList) :
    ERI t0 t0.resumeWatchingAfterElim (t0.arena.chain 0 t0.arena.sizeWards) [] := by
  rw [resumeWatching_eq t0 hlay]
  have hN : LayoutTo t0.arena 0 t0.arena.sizeWards (t0.arena.chain 0 t0.arena.sizeWards) :=
    layoutFrom_iff.mp hlay.chain
  refine er_fold hN hlay hval h2 _ [] t0 rfl ⟨⟨t0.arena, GSet.refl _, fun n hn => by simp, ?_,
    fun n hn => by simp at hn⟩, rfl, rfl, rfl⟩
  exact ⟨rfl, fun _ _ _ _ _ => rfl, fun n hn => by simp at hn, fun n hn => by simp at hn, fun n hn => by simp at hn,
    fun l => ⟨[], by rw [List.append_nil], fun e he => by simp at he, fun r => by simp [countRef]⟩, hW, rfl, rfl⟩

end Resume

end Solver
end LeanKissat
