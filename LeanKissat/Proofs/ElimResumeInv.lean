import LeanKissat.Proofs.ElimResume
import LeanKissat.Proofs.SizesSearch

/-!
# Resuming sparse mode after elimination: the search invariant

`resume_rk`: after the resume loop (with the propagation position reset) the state agrees with the
dense state except on the arena (the collected clauses are garbage, the others sorted), the watches
(the large watches of the kept clauses added) and the flags and statistics.
-/

namespace LeanKissat
namespace Solver

section ResumeInv
variable {Φ : (Nat → Bool) → Prop}
open _root_.LeanKissat.Arena

/-- The live clause `r` is collected: it has a true literal or a literal of an eliminated variable. -/
def ColL (t : Solver) (r : Ref) : Prop := ∃ x ∈ t.clauseL r, t.IsTrue x ∨ elimF t.flags (IDX x).toNat = true

theorem collect_iff_aux (s : Solver) (c : Ref) : ∀ n i, (s.arena.size c).toNat - i = n →
    (s.collectAfterElim c i = true ↔ ∃ k, i ≤ k ∧ k < (s.arena.size c).toNat ∧
      (vPos (s.value (s.arena.lit c k)) = true ∨ elimF s.flags (IDX (s.arena.lit c k)).toNat = true)) := by
  intro n
  induction n with
  | zero =>
    intro i hi
    rw [collectAfterElim, ite_eq_right (by omega)]
    constructor
    · intro h; simp at h
    · rintro ⟨k, h1, h2, -⟩; omega
  | succ n ih =>
    intro i hi
    have hlt : i < (s.arena.size c).toNat := by omega
    rw [collectAfterElim, ite_eq_left hlt]
    dsimp only
    by_cases h1 : vPos (s.value (s.arena.lit c i)) = true
    · simp only [h1, ite_true, true_iff]; exact ⟨i, Nat.le_refl _, hlt, Or.inl h1⟩
    by_cases h2 : elimF s.flags (IDX (s.arena.lit c i)).toNat = true
    · have h2' : (s.varFlags (IDX (s.arena.lit c i)) &&& VarFlags.eliminated != 0) = true := h2
      simp only [h1, h2', ite_true, Bool.false_eq_true, ite_false, true_iff]
      exact ⟨i, Nat.le_refl _, hlt, Or.inr h2⟩
    have h2' : (s.varFlags (IDX (s.arena.lit c i)) &&& VarFlags.eliminated != 0) = false := by
      have : elimF s.flags (IDX (s.arena.lit c i)).toNat = false := by simpa using h2
      exact this
    simp only [h1, h2', Bool.false_eq_true, ite_false]
    rw [ih (i + 1) (by omega)]
    constructor
    · rintro ⟨k, k1, k2, k3⟩; exact ⟨k, by omega, k2, k3⟩
    · rintro ⟨k, k1, k2, k3⟩
      by_cases e : k = i
      · subst e; rcases k3 with k3 | k3
        · exact absurd k3 h1
        · exact absurd k3 h2
      · exact ⟨k, by omega, k2, k3⟩

theorem collect_iff {s : Solver} (hc : s.Core) (c : Ref) : s.collectAfterElim c 0 = true ↔ ColL s c := by
  rw [collect_iff_aux s c _ 0 rfl]
  constructor
  · rintro ⟨k, -, hk, h⟩
    refine ⟨s.arena.lit c k, lit_mem_litsL' s.arena c k hk, ?_⟩
    rcases h with h | h
    · exact Or.inl ((vPos_value hc _).mp h)
    · exact Or.inr h
  · rintro ⟨x, hx, h⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    refine ⟨k, Nat.zero_le _, List.mem_range.mp hk, ?_⟩
    rcases h with h | h
    · exact Or.inl ((vPos_value hc _).mpr h)
    · exact Or.inr h

theorem resumeWatchStep_sz (s : Solver) (ref : Ref) : SzMono (s.resumeWatchStep ref) s := by
  unfold resumeWatchStep
  split
  · exact SzMono.refl _
  · split
    · exact markClauseAsGarbage_sz _ _
    · dsimp only
      exact (watchBlocking_sz _ _ _ _).trans ((watchBlocking_sz _ _ _ _).trans (by sz_rfl))

/-- `resume_watching_large_clauses_after_elimination` keeps the array sizes. -/
theorem resumeWatchingAfterElim_sz (s : Solver) : SzMono s.resumeWatchingAfterElim s := by
  unfold resumeWatchingAfterElim
  generalize s.arena.clauseRefsFrom 0 = L
  rw [← Array.foldl_toList]
  generalize L.toList = l
  induction l generalizing s with
  | nil => exact SzMono.refl _
  | cons x xs ih => exact (ih _).trans (resumeWatchStep_sz _ _)

/-- The state after the resume loop, relative to the dense state `t`. -/
structure RK (t T : Solver) : Prop where
  shape : T = { t with
    watching := true, propagate := 0, flags := T.flags, stats := T.stats, arena := T.arena, watches := T.watches }
  act : actF T.flags = actF t.flags
  fx : fxS T.flags = fxS t.flags
  lay : T.arena.Layout
  refs : T.refsL = t.refsL
  kept : ∀ r, T.LiveRef r → t.LiveRef r ∧ ¬ ColL t r ∧ T.arena.size r = t.arena.size r ∧
    T.arena.redundant r = t.arena.redundant r ∧ T.arena.searched r = 2 ∧ (T.clauseL r).Perm (t.clauseL r) ∧
    ((∃ x ∈ t.clauseL r, ¬ t.IsFalse x) → ¬ t.IsFalse (T.arena.lit r 0)) ∧
    ((∀ x ∈ t.clauseL r, t.IsFalse x) → T.clauseL r = t.clauseL r) ∧
    ((∃ x ∈ t.clauseL r, ∃ y ∈ t.clauseL r, x ≠ y ∧ ¬ t.IsFalse x ∧ ¬ t.IsFalse y) →
      ¬ t.IsFalse (T.arena.lit r 1)) ∧
    (¬ t.IsFalse (T.arena.lit r 1) ∨ T.arena.lit r 1 = t.arena.lit r 0 ∨ T.arena.lit r 1 = t.arena.lit r 1)
  gone : ∀ r, t.LiveRef r → ¬ T.LiveRef r → ColL t r
  ent : ∀ l, ∃ E, T.entries l = t.entries l ++ E ∧
    (∀ e ∈ E, ∃ n, T.LiveRef n ∧ ((e = .large (T.arena.lit n 1) n ∧ l = T.arena.lit n 0) ∨
      (e = .large (T.arena.lit n 0) n ∧ l = T.arena.lit n 1))) ∧
    (∀ r, countRef r E = if r ∈ T.refsL ∧ T.arena.garbage r = false then
      (if l = T.arena.lit r 0 then 1 else 0) + (if l = T.arena.lit r 1 then 1 else 0) else 0)
  words : ∀ l, WordsOK (T.watchesOf l).data.toList
  wsz : T.watches.size = t.watches.size
  rsn : ∀ r, T.LiveRef r → T.arena.reason r = t.arena.reason r
  sz : SzMono T t

theorem resume_rk {S : Solver → Prop} {P : Nat} {t : Solver} (D : DI Φ S P false t) (hB : AllBinW t) :
    RK t { ({ t with watching := true } : Solver).resumeWatchingAfterElim with propagate := 0 } := by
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
  obtain ⟨⟨A, G, hiff, hI, hAF⟩, hfr, hact, hfx⟩ :=
    resumeLoop_spec (t0 := ({ t with watching := true } : Solver)) hlay hval h2 hW
  have hRsz := resumeWatchingAfterElim_sz ({ t with watching := true } : Solver)
  generalize ({ t with watching := true } : Solver).resumeWatchingAfterElim = R at hI hAF hfr hact hfx hRsz ⊢
  obtain ⟨F, st, AR, WR, rfl⟩ : ∃ F st AR WR,
      R = { t with watching := true, flags := F, stats := st, arena := AR, watches := WR } :=
    ⟨R.flags, R.stats, R.arena, R.watches, by
      have := congrArg (fun x : Solver =>
        ({ x with flags := R.flags, stats := R.stats, arena := R.arena, watches := R.watches } : Solver)) hfr
      exact this⟩
  have hchA : A.chain 0 A.sizeWards = t.arena.chain 0 t.arena.sizeWards := G.chain hlay
  have hlA : A.Layout := G.layout hlay
  have hI' : WLI { t with watching := true, flags := F, stats := st, arena := A, watches := t.watches }
      { t with watching := true, flags := F, stats := st, arena := AR, watches := WR } (A.chain 0 A.sizeWards) [] := by
    rw [hchA]; exact hI
  obtain ⟨A1, A2, A3⟩ := WLI.arena hI' hlA
  dsimp only at A1 A2 A3 hAF hact hfx
  have hchR : AR.chain 0 AR.sizeWards = t.arena.chain 0 t.arena.sizeWards := A2.trans hchA
  have hmA : ∀ r, r ∈ t.arena.chain 0 t.arena.sizeWards → r ∈ A.chain 0 A.sizeWards := fun r hr => by
    rw [hchA]; exact hr
  -- the live clauses of the result
  have hliveT : ∀ r, ({ t with
      watching := true, flags := F, stats := st, arena := AR, watches := WR, propagate := 0 } : Solver).LiveRef r ↔ r ∈ t.arena.chain 0 t.arena.sizeWards ∧ A.garbage r = false := by
    intro r
    unfold LiveRef refsL
    dsimp only
    rw [hchR]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← (A3 r (hmA r h1)).1]; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [(A3 r (hmA r h1)).1]; exact h2⟩
  have hgA : ∀ r ∈ t.arena.chain 0 t.arena.sizeWards, A.garbage r = false →
      t.arena.garbage r = false ∧ ({ t with watching := true } : Solver).collectAfterElim r 0 = false := by
    intro r hr hg
    have h := hiff r hr
    rw [hg] at h
    constructor
    · cases e : t.arena.garbage r
      · rfl
      · exact absurd (h.mpr (Or.inl e)) (by simp)
    · cases e : ({ t with watching := true } : Solver).collectAfterElim r 0
      · rfl
      · exact absurd (h.mpr (Or.inr ⟨hr, e⟩)) (by simp)
  have hc0 : ({ t with watching := true } : Solver).Core := core_congr (v := t) rfl rfl hc
  have hcol : ∀ r, ({ t with watching := true } : Solver).collectAfterElim r 0 = true ↔ ColL t r := fun r =>
    collect_iff hc0 r
  have hlv0 : ∀ x, t.IsFalse x → t.asg.aLevel.get! (IDX x).toNat = 0 := by
    intro x hx
    have hT : t.IsTrue (NOT x) := (hc.valCons (NOT x)).1.mpr (by rw [NOT_NOT]; exact hx)
    have h1 := hLv.trueLe _ hT
    have h0 : (dsh t).level = 0 := D.level
    rw [h0] at h1
    have h3 : t.lvl x = 0 := by rw [← hc.lvlVar x]; have : t.lvl (NOT x) ≤ 0 := h1; omega
    unfold lvl at h3
    exact UInt32.toNat_inj.mp (by rw [h3]; rfl)
  have hlvT0 : ∀ x, t.IsTrue x → t.asg.aLevel.get! (IDX x).toNat = 0 := by
    intro x hx
    have h1 := hLv.trueLe _ hx
    have h0 : (dsh t).level = 0 := D.level
    rw [h0] at h1
    have h3 : t.lvl x = 0 := by have : t.lvl x ≤ 0 := h1; omega
    unfold lvl at h3
    exact UInt32.toNat_inj.mp (by rw [h3]; rfl)
  refine ⟨rfl, hact, hfx, A1, hchR, fun r hr => ?_, fun r hr hn => ?_, fun l => ?_, hI.words, hI.wsz,
    fun r hr => (WLI.reason hI' r (hmA r ((hliveT r).mp hr).1)).trans (G.reason ((hliveT r).mp hr).1),
    sz_cast hRsz⟩
  · obtain ⟨hrN, hgr⟩ := (hliveT r).mp hr
    obtain ⟨g1, g2⟩ := hgA r hrN hgr
    obtain ⟨d1, d2, d3, d4, d5⟩ := hI.done r hrN hgr
    obtain ⟨gs, -, gl⟩ := G.size hlay hrN
    obtain ⟨-, gr, -⟩ := A3 r (hmA r hrN)
    have h3r : 3 ≤ (t.arena.size r).toNat := (D.live r ⟨hrN, g1⟩).1
    replace gs : A.size r = t.arena.size r := gs
    replace gl : A.litsL r = t.arena.litsL r := gl
    refine ⟨⟨hrN, g1⟩, fun hC => by rw [(hcol r).mpr hC] at g2; exact absurd g2 (by simp),
      (A3 r (hmA r hrN)).2.2.trans (G.size hlay hrN).1, gr.trans (G.flags hrN).1, d1, ?_, fun ⟨x, hx, hnf⟩ => ?_,
      fun hall => ?_, fun ⟨x, hx, y, hy, hxy, hnx, hny⟩ => ?_, ?_⟩
    · show (AR.litsL r).Perm (t.arena.litsL r)
      rw [← gl]; exact d2
    · apply not_false_of_vNeg (u := t)
      apply d3
      exact ⟨x, by rw [gl]; exact hx, vNeg_false_of_not_false hc hnf⟩
    · show AR.litsL r = t.arena.litsL r
      exact hAF r hrN hgr 0 (fun x hx => ⟨(vNeg_value hc x).mpr (hall x hx), hlv0 x (hall x hx)⟩)
    · apply not_false_of_vNeg (u := t)
      apply d4 (by show 2 < (A.size r).toNat; rw [gs]; omega)
      exact ⟨x, by rw [gl]; exact hx, y, by rw [gl]; exact hy, hxy, vNeg_false_of_not_false hc hnx,
        vNeg_false_of_not_false hc hny⟩
    · have e0 : A.lit r 0 = t.arena.lit r 0 := lit_eq_of_litsL_eq gl (by rw [gs]; omega)
      have e1 : A.lit r 1 = t.arena.lit r 1 := lit_eq_of_litsL_eq gl (by rw [gs]; omega)
      rcases d5 (by show 2 < (A.size r).toNat; rw [gs]; omega)
          (fun x _ hn => hlv0 x ((vNeg_value hc x).mp hn)) (fun x _ hp => hlvT0 x ((vPos_value hc x).mp hp))
          with h5 | h5 | h5
      · exact Or.inl (not_false_of_vNeg h5)
      · exact Or.inr (Or.inl (h5.trans e0))
      · exact Or.inr (Or.inr (h5.trans e1))
  · have hrN := hr.1
    have hgA' : A.garbage r = true := by
      cases e : A.garbage r
      · exact absurd ((hliveT r).mpr ⟨hrN, e⟩) hn
      · rfl
    rcases (hiff r hrN).mp hgA' with h | h
    · rw [hr.2] at h; exact absurd h (by simp)
    · exact (hcol r).mp h.2
  · obtain ⟨E, hE, hEm, hcnt⟩ := hI.ent l
    refine ⟨E, hE, fun e he => ?_, fun r => ?_⟩
    · obtain ⟨n, hn, hgn, hc'⟩ := hEm e he
      exact ⟨n, (hliveT n).mpr ⟨hn, hgn⟩, hc'⟩
    · rw [hcnt r]
      by_cases h : r ∈ t.arena.chain 0 t.arena.sizeWards ∧ A.garbage r = false
      · rw [ite_eq_left h]
        exact (ite_eq_left ((hliveT r).mpr h)).symm
      · rw [ite_eq_right h]
        exact (ite_eq_right (fun h' => h ((hliveT r).mp h'))).symm

/-! ### The search invariant of the rewatched state -/

/-- The search invariants of a state with live large clauses, from those of a state `Y` that agrees
  with it except on the watches, the arena, the flags (activity and fixed/eliminated flags kept), the
  statistics and the (clean) marks. -/
theorem searchInv_live {Y T : Solver} (hY : SearchInv Φ Y) (hl0 : Y.level = 0)
    (hS : T = { Y with watches := T.watches, arena := T.arena, flags := T.flags, stats := T.stats, marks := T.marks })
    (hf : actF T.flags = actF Y.flags) (hx : fxS T.flags = fxS Y.flags)
    (hmk : ∀ j, T.marks.get! j = 0) (hsz : SzMono T Y)
    (hlay : T.arena.Layout) (hll : LLOK T) (hWS : T.WatchStruct)
    (hdb : ∀ c, T.InDB c → Implied Φ c)
    (hnv : ∀ c, T.InDB c → ∀ x ∈ c, (IDX x).toNat < T.vars.toNat → nvF Y.flags Y.asg (IDX x).toNat = false)
    (hinv : ∀ c, T.InDB c → T.InvS c) (hX : XInv T) : SearchInv Φ T := by
  have hA : T.asg = Y.asg := by rw [hS]
  have hV : T.vars = Y.vars := by rw [hS]
  have hlv : T.level = 0 := by rw [hS]; exact hl0
  have hL : T.LevelOK := levelOK_congr hA (by rw [hS]) (by rw [hS]) (by rw [hS]) hY.inv.levelOK (by rw [hS]) (by rw [hS]) (by rw [hS])
  have hcore : T.Core := core_congr hA hV hY.inv.core
  have hvac : ∀ l, T.IsTrue l → ¬ 0 < T.lvl l := by
    intro l ht hp; have := hL.trueLe l ht; rw [hlv] at this; simp at this; omega
  have hact' : ActInv T := by
    have hAF : asgF T.asg = asgF Y.asg := by funext v; unfold asgF; rw [hA]
    have hN : nvF T.flags T.asg = nvF Y.flags Y.asg := by funext v; unfold nvF; rw [hf, hAF]
    have hk : unitsKey T = unitsKey Y := by rw [hS]; rfl
    refine ⟨?_, fun c hc x hx' hxv => ?_, ?_, hY.act.units.of_ukey hk hV hx (fun l hl => (rootTrue_congr hA l).mpr hl),
      hY.act.ext.of_nv hk hV (fun v _ => by rw [hN])⟩
    · rw [hA, hV]; exact hY.act.core.of_act hf (fxS_fxK hx) (fxS_size hx)
    · rw [hN]; exact hnv c hc x hx' hxv
    · rw [show T.queue = Y.queue by rw [hS], show T.scores = Y.scores by rw [hS],
        show T.stable = Y.stable by rw [hS], hV]
      exact hY.act.dec.mono (fun v _ => by rw [hN]) (fun v _ g1 g2 => ⟨by rw [← hf]; exact g1, by rw [← hAF]; exact g2⟩)
        (fun v _ => by rw [hf])
  refine ⟨⟨hcore, hL, hWS, hlay, fun l ht hp => absurd hp (hvac l ht), rootImplied_transfer hA hY.inv.roots,
    ?_, hdb, fun l ht hp => absurd hp (hvac l ht)⟩, hinv,
    by have := hY.clean; unfold abit abits at this ⊢; rw [hA]; exact this, by rw [hS]; exact hY.clauseEmpty,
    by rw [hS]; exact hY.incons, by rw [hS]; exact hY.watching,
    hY.imp.congr (by rw [hS]) (by rw [hS]) hV (by rw [hS]) (by rw [hS]) (by rw [hS]) (by rw [hS]) (by rw [hS]) (by rw [hS]),
    ⟨hmk, by rw [hV]; exact Nat.le_trans hY.marks.2 hsz.marks⟩, hll, hact', hX,
    by rw [show T.levels = Y.levels by rw [hS]]; exact hY.levelsEmpty, by rw [show T.shrinkable = Y.shrinkable by rw [hS]]; exact hY.shrinkEmpty, by rw [show T.analyzed = Y.analyzed by rw [hS]]; exact hY.anaEmpty,
    hY.cap.mono hsz hV⟩
  have := hY.inv.rsizes; unfold ReasonSizes at *; rw [hA, hV, show T.trailL = Y.trailL by unfold trailL; rw [hA]]
  exact this

/-- The rewatched state with the propagation position reset is a search state with fewer models
  than the binary view of the dense state. -/
theorem resume_inv {S : Solver → Prop} {P : Nat} {t T : Solver} (D : DI Φ S P false t) (hP : P = t.trailL.length)
    (hB : AllBinW t) (hmk : ∀ j, t.marks.get! j = 0) (K : RK t T) :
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
  have hIF : ∀ x, T.IsFalse x ↔ t.IsFalse x := fun x => by unfold IsFalse; rw [hTa]
  have hIT : ∀ x, T.IsTrue x ↔ t.IsTrue x := fun x => by unfold IsTrue; rw [hTa]
  have hTr : T.trailL = t.trailL := by unfold trailL; rw [hTa]
  have hS : T = { ({ dsh t with propagate := 0 } : Solver) with
      watches := T.watches, arena := T.arena, flags := T.flags, stats := T.stats, marks := T.marks } := by
    conv => lhs; rw [K.shape]
    rw [hm]; rfl
  have hdl : ∀ l b r, WEntry.large b r ∉ t.entries l := fun l b r => by rw [← hEeq]; exact dsh_noLarge t l b r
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
    obtain ⟨hl, -, hsz, -⟩ := K.kept r hr
    rw [hsz]; exact (D.live r hl).1
  have hlitmem : ∀ r, T.LiveRef r → ∀ k, k < (T.arena.size r).toNat → T.arena.lit r k ∈ t.clauseL r := by
    intro r hr k hk
    obtain ⟨-, -, -, -, -, hperm, -⟩ := K.kept r hr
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
    · obtain ⟨hl, -, hsz, -, hse, hperm, -⟩ := K.kept r hr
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
      obtain ⟨hln, -⟩ := K.kept n hn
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
  have hnoTrue : ∀ r, T.LiveRef r → ∀ x ∈ t.clauseL r, ¬ t.IsTrue x := fun r hr x hx ht =>
    (K.kept r hr).2.1 ⟨x, hx, Or.inl ht⟩
  -- the database facts: the kept clauses are live clauses of `t` up to the order of their literals
  have hX : XInv T := by
    have hk1 : T.lastIrredundant = t.lastIrredundant := by rw [K.shape]
    have hk2 : T.firstReducible = t.firstReducible := by rw [K.shape]
    have hLS : LiveSub t T := fun r hr => ⟨(K.kept r hr).1, (K.kept r hr).2.2.2.1⟩
    refine ⟨D.li.mono hk1 hLS, ⟨D.fr.mono hk2 hLS, ?_⟩, fun r hr => ?_,
      fun a b hab => D.shd.x.btaut a b ((hbin a b).mp hab), D.rclr.mono (fun r hr => ⟨(K.kept r hr).1, K.rsn r hr⟩)⟩
    · rw [hk2, K.refs]
      rcases D.shd.x.fr.bnd with g | g
      · exact Or.inl g
      · refine Or.inr ?_
        have e : (dsh t).refsL = t.refsL := (gAll_spec _ D.lay).2.2.1
        rw [e] at g; exact g
    · obtain ⟨hl, -, -, -, -, hperm, -⟩ := K.kept r hr
      exact fun x hx hn => D.taut r hl x (hperm.subset hx) (hperm.subset hn)
  refine ⟨searchInv_live hY D.level hS K.act K.fx (by rw [hm]; exact hmk)
    (K.sz.trans (SzMono.of_eq rfl rfl rfl rfl rfl (by simp [dsh]) (zm_size _).symm rfl rfl rfl rfl)) K.lay ?_ hWS ?_ ?_ ?_ hX, ?_⟩
  · refine LLOK.congr (s := ({ dsh t with propagate := 0 } : Solver)) (by rw [K.shape]; rfl) ?_ hY.ll
    rw [K.refs]
    show t.arena.chain 0 t.arena.sizeWards = (gAll t.arena).chain 0 (gAll t.arena).sizeWards
    rw [(gAll_spec _ D.lay).2.2.1]
  · intro c hc'
    rcases hInDB c hc' with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · obtain ⟨hl, -, -, -, -, hperm, -⟩ := K.kept r hr
      exact (D.db r hl).perm (fun x hx => hperm.symm.subset hx)
    · exact hY.inv.db _ (hYdb a b hab)
  · intro c hc' x hx hxv
    rcases hInDB c hc' with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · obtain ⟨hl, hnc, -, -, -, hperm, -⟩ := K.kept r hr
      rcases D.ract r hl x (hperm.subset hx) with h | h
      · exact h
      · exact absurd ⟨x, hperm.subset hx, Or.inr h⟩ hnc
    · exact hY.act.db _ (hYdb a b hab) x hx (by rw [hTv] at hxv; exact hxv)
  · intro c hc'
    show T.InvSAt T.propagate c
    rw [hTp]
    rcases hInDB c hc' with ⟨r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩
    · obtain ⟨hl, hnc, hsz, hred, -, hperm, hnf0, hid, hsec, hpos1⟩ := K.kept r hr
      have hs3 := h3 r hr
      have hFF : ∀ w k, T.PropFalseAt 0 w k → FF t w := by
        rintro w k ⟨hf, ⟨p, -, hp, -⟩ | ⟨hn, -, -⟩⟩
        · omega
        · exact ⟨(hIF w).mp hf, by rw [← hTr]; exact hn⟩
      -- an irredundant clause has two non-false literals (it is not satisfied)
      have hirr : t.arena.redundant r = false →
          ∃ x ∈ t.clauseL r, ∃ y ∈ t.clauseL r, x ≠ y ∧ ¬ t.IsFalse x ∧ ¬ t.IsFalse y := by
        intro hrd
        rcases D.good r hl hrd with ⟨x, hx, hxt⟩ | h2 | ⟨x, hx, p, hp, hpt⟩
        · exact absurd hxt (hnoTrue r hr x hx)
        · exact h2
        · have : t.trailL[p]? = none := List.getElem?_eq_none (by omega)
          rw [this] at hpt; cases hpt
      have hno0 : ¬ FF t (T.arena.lit r 0) := by
        intro ⟨hf, hn⟩
        by_cases hnf : ∃ x ∈ t.clauseL r, ¬ t.IsFalse x
        · exact hnf0 hnf hf
        have hall : ∀ x ∈ t.clauseL r, t.IsFalse x := fun x hx =>
          Classical.byContradiction fun h => hnf ⟨x, hx, h⟩
        have l0 : T.arena.lit r 0 = t.arena.lit r 0 := lit_eq_of_litsL_eq (hid hall) (by omega)
        cases hrd : t.arena.redundant r
        · obtain ⟨x, hx, -, -, -, hnx, -⟩ := hirr hrd
          exact hnx (hall x hx)
        · rcases D.red r hl hrd with ⟨x, hx, hxt⟩ | ⟨n0, -⟩
          · exact hnoTrue r hr x hx hxt
          · exact n0 (by rw [← l0]; exact ⟨hf, hn⟩)
      have hno1 : ¬ FF t (T.arena.lit r 1) := by
        intro ⟨hf, hn⟩
        cases hrd : t.arena.redundant r
        · exact hsec (hirr hrd) hf
        · rcases D.red r hl hrd with ⟨x, hx, hxt⟩ | ⟨n0, n1⟩
          · exact hnoTrue r hr x hx hxt
          · rcases hpos1 with h1 | h1 | h1
            · exact h1 hf
            · exact n0 (by rw [← h1]; exact ⟨hf, hn⟩)
            · exact n1 (by rw [← h1]; exact ⟨hf, hn⟩)
      refine ⟨fun w0 w1 rest he k0 k1 f0 _ => ?_, fun w0 w1 rest he k f1 _ => ?_,
        fun w0 w1 x rest he k f0 _ => ?_⟩
      · obtain ⟨e0, -⟩ := litsL_cons2 he
        exact absurd (by rw [e0]; exact hFF _ _ f0) hno0
      · obtain ⟨-, e1⟩ := litsL_cons2 he
        exact absurd (by rw [e1]; exact hFF _ _ f1) hno1
      · obtain ⟨e0, -⟩ := litsL_cons2 he
        exact absurd (by rw [e0]; exact hFF _ _ f0) hno0
    · rw [invSAt_congr (t := T) (s := ({ dsh t with propagate := 0 } : Solver)) (by rw [hTa]; rfl) (by rw [hTf]; rfl)]
      have := hY.invS _ (hYdb a b hab)
      exact this
  · -- coverage
    refine TRel.of_tau (fun τ hτ => ⟨hτ.neg, fun d hd => ?_, fun y hy => hτ.roots y ?_⟩)
      (by rw [K.shape]; rfl) (by rw [K.shape]; rfl) (by rw [K.shape]; rfl)
    · rcases hd with ⟨x, hx, hred, rfl⟩ | ⟨a, b, hab, rfl⟩
      · have hx' : t.LiveRef x := hx
        by_cases hT : T.LiveRef x
        · obtain ⟨-, -, -, hred', -, hperm, -⟩ := K.kept x hT
          obtain ⟨y, hy, hyt⟩ := hτ.irr (T.clauseL x) (Or.inl ⟨x, hT, by rw [hred']; exact hred, rfl⟩)
          exact ⟨y, hperm.subset hy, hyt⟩
        · obtain ⟨y, hy, hyc⟩ := K.gone x hx' hT
          rcases hyc with hyt | hye
          · refine ⟨y, hy, hτ.roots y ⟨(hIT y).mpr hyt, ?_⟩⟩
            have := hLv.trueLe y hyt
            have h0 : (dsh t).level = 0 := D.level
            rw [h0] at this
            show T.lvl y = 0
            unfold lvl; rw [hTa]; exact Nat.le_zero.mp this
          · exfalso
            have hnv := D.act x hx' hred y hy
            have hv := (D.live x hx').2.2 y hy
            have : elimF t.flags (IDX y).toNat = false := D.shd.act.core.elim_of_nv hv hnv
            rw [hye] at this; exact absurd this (by simp)
      · refine hτ.irr [a, b] (Or.inr ⟨a, b, (hbin a b).mpr ((dsh_bin t a b).mpr ((bv_bin t a b).mp hab)), rfl⟩)
    · exact (rootTrue_congr hTa y).mpr hy

/-! ### `kissat_resume_sparse_mode` -/

theorem flushLargeConnected_allBin (t : Solver) (hB : AllBinW t) (hv : t.vars.toNat < 2 ^ 30) :
    t.flushLargeConnected = t := by
  obtain ⟨W, e, hs, hlow, hhigh⟩ := flushLargeConnected_bin t
  rw [e]
  have hW : W = t.watches := by
    apply Array.ext hs
    intro k h1 h2
    have hk : W[k]! = t.watches[k]! := by
      rcases Nat.lt_or_ge k (2 * t.vars.toNat) with hl | hl
      · have := hlow k hl
        have hb : ∀ w ∈ (t.watches[k]!).data.toList, watchIsBinary w = true := by
          have := hB (UInt32.ofNat k)
          unfold watchesOf at this
          rwa [UInt32.toNat_ofNat_of_lt' (by show k < 4294967296; omega)] at this
        rw [List.filter_eq_self.mpr hb] at this
        cases hWk : W[k]! with
        | mk d1 =>
          cases htk : t.watches[k]! with
          | mk d2 =>
            rw [hWk, htk] at this
            have : d1 = d2 := Array.toList_inj.mp this
            rw [this]
      · exact hhigh k hl
    rw [getElem!_pos W k h1, getElem!_pos t.watches k h2] at hk
    exact hk
  rw [hW]

theorem probingPropagate_nf {s : Solver} (hs : SInv Φ s) (hinv : ∀ c, s.InDB c → s.InvS c) :
    (s.probingPropagateG none true).1.overflowed = s.overflowed ∧
    (s.probingPropagateG none true).1.outOfResources = s.outOfResources := by
  unfold probingPropagateG
  dsimp only
  rw [propagateTrailLoopG_none]
  have L := searchPropagateLoop_spec (Φ := Φ) s.vars.toNat { s with ticks := 0 } s.propagate
    (Same.sinv (t := { s with ticks := 0 }) (s := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hs) rfl
    (Nat.le_refl _) hs.levelOK.propLe hinv
  generalize searchPropagateLoopG s.vars.toNat { s with ticks := 0 } s.propagate = r at L ⊢
  obtain ⟨s2, conflict, i⟩ := r
  obtain ⟨-, hfr, -⟩ := L
  dsimp only
  have e : ∀ X : Solver, (X.updateConflictsAndTrail conflict true false).overflowed = X.overflowed ∧
      (X.updateConflictsAndTrail conflict true false).outOfResources = X.outOfResources := by
    intro X; unfold updateConflictsAndTrail; cases conflict <;> dsimp only <;> repeat' split
    all_goals exact ⟨rfl, rfl⟩
  rw [(e _).1, (e _).2]
  exact ⟨hfr.overflowed, hfr.outOfResources⟩

/-- The final propagation of `kissat_resume_sparse_mode`. -/
def propRoot (T : Solver) : Solver := if T.probing then (T.probingPropagateG none true).1 else T.searchPropagateG.1

theorem resumeSparseModeElim_eq (t : Solver) (hc : t.inconsistent = false) :
    t.resumeSparseModeElimG =
      propRoot { ({ t.flushLargeConnected with watching := true } : Solver).resumeWatchingAfterElim with propagate := 0 } := by
  unfold resumeSparseModeElimG
  rw [ite_eq_right (by rw [hc]; simp)]
  rfl

theorem propRoot_spec {T : Solver} (hS : SearchInv Φ T) (hl : T.level = 0) :
    ((propRoot T).inconsistent = true → ¬ ∃ β, Φ β) ∧
    ((propRoot T).inconsistent = false → SearchInv Φ (propRoot T) ∧
      (propRoot T).propagate = (propRoot T).trailL.length ∧ IMono T (propRoot T)) ∧
    (propRoot T).level = 0 ∧ (propRoot T).overflowed = T.overflowed ∧
    (propRoot T).outOfResources = T.outOfResources ∧ (propRoot T).notPorted = T.notPorted := by
  have hsp := searchPropagate_spec hS.inv hS.invS
  obtain ⟨n1, n2, n3, -⟩ := searchPropagate_nf hS.inv hS.invS
  unfold propRoot
  split
  · obtain ⟨m, hn, hc⟩ := probingProp_spec hS
    obtain ⟨e1, e2, -⟩ := probingPropagate_sf T
    obtain ⟨p1, p2⟩ := probingPropagate_nf hS.inv hS.invS
    have hlev : (T.probingPropagateG none true).1.level = 0 := by rw [e2.same.level, hsp.level, hl]
    refine ⟨?_, fun hi => ?_, hlev, p1, p2, probingPropagate_np T⟩
    · intro hi
      cases hr : (T.probingPropagateG none true).2 with
      | none => exact (hn hr).1.incons hi
      | some c => exact (hc c hr).2.1 hi
    · cases hr : (T.probingPropagateG none true).2 with
      | none => exact ⟨(hn hr).1, (hn hr).2, m⟩
      | some c =>
        exfalso
        have hs2 : T.searchPropagateG.2 = some c := by rw [← e1]; exact hr
        have := (hsp.some c hs2).2.2.2.2.1 (by rw [hsp.level, hl])
        rw [← Flg.inconsistent e2.flg] at this
        rw [hi] at this; exact absurd this (by simp)
  · obtain ⟨m, hn, hc⟩ := searchProp_spec hS
    refine ⟨?_, fun hi => ?_, by rw [hsp.level, hl], n1, n2, n3⟩
    · intro hi
      cases hr : T.searchPropagateG.2 with
      | none => exact (hn hr).1.incons hi
      | some c => exact (hc c hr).2.1 hi
    · cases hr : T.searchPropagateG.2 with
      | none => exact ⟨(hn hr).1, (hn hr).2, m⟩
      | some c =>
        exfalso
        have := (hsp.some c hr).2.2.2.2.1 (by rw [hsp.level, hl])
        rw [hi] at this; exact absurd this (by simp)

/-- `kissat_resume_sparse_mode` after the elimination rounds. -/
theorem resumeSparseModeElim_spec {S : Solver → Prop} {P : Nat} {t : Solver} (D : DI Φ S P false t)
    (hP : P = t.trailL.length) (hB : AllBinW t) (hmk : ∀ j, t.marks.get! j = 0) :
    (t.resumeSparseModeElimG.inconsistent = true → ¬ ∃ β, Φ β) ∧
    (t.resumeSparseModeElimG.inconsistent = false → SearchInv Φ t.resumeSparseModeElimG ∧
      t.resumeSparseModeElimG.propagate = t.resumeSparseModeElimG.trailL.length ∧
      CovRel (bv t) t.resumeSparseModeElimG) ∧
    t.resumeSparseModeElimG.level = 0 ∧ t.resumeSparseModeElimG.overflowed = t.overflowed ∧
    t.resumeSparseModeElimG.outOfResources = t.outOfResources ∧ t.resumeSparseModeElimG.notPorted = t.notPorted := by
  have hv : t.vars.toNat < 2 ^ 30 := D.shd.inv.ws.varsBound
  rw [resumeSparseModeElim_eq t D.incons, flushLargeConnected_allBin t hB hv]
  have K := resume_rk D hB
  obtain ⟨hS, hT⟩ := resume_inv D hP hB hmk K
  generalize { ({ t with watching := true } : Solver).resumeWatchingAfterElim with propagate := 0 } = T at K hS hT ⊢
  have hl : T.level = 0 := by rw [K.shape]; exact D.level
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := propRoot_spec hS hl
  have eo : T.overflowed = t.overflowed := by rw [K.shape]
  have er : T.outOfResources = t.outOfResources := by rw [K.shape]
  have en : T.notPorted = t.notPorted := by rw [K.shape]
  refine ⟨r1, fun hi => ?_, r3, r4.trans eo, r5.trans er, r6.trans en⟩
  obtain ⟨g1, g2, g3⟩ := r2 hi
  exact ⟨g1, g2, hT.covRel.trans (g3.cov g1.inv.core)⟩

end ResumeInv

end Solver
end LeanKissat
