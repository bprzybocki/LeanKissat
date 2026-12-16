import LeanKissat.Proofs.FastelFlush
import LeanKissat.Proofs.ElimSpec

/-!
# The invariant of fast elimination

`FA Φ E T0 t`: the view `fv t` has the invariant of dense mode with all irredundant large clauses
connected, propagated up to the trail `T0` (the trail at the head of the last attempt); unless out
of resources the binary view has fewer models than the start `E`; the marks are clear; and no
literal of `T0` is in a live irredundant large clause (`flush_occurrences` relies on this: every
connected clause with a true literal is garbage). At the heads of the loops `T0` is the trail
(`FH`).

`fastelStart_spec`: entering dense mode and connecting the clauses establishes `FH`.
`fastelEnd_spec`: flushing the binary clauses of the eliminated variables and resuming sparse mode
gives the certificate of the propagation and a refuted state or a search state with fewer models.
-/

namespace LeanKissat
namespace Solver

section Inv
variable {Φ : (Nat → Bool) → Prop}

/-- The invariant of fast elimination with the trail `T0` at the head of the last attempt. -/
structure FA (Φ : (Nat → Bool) → Prop) (E : Solver) (T0 : List Lit) (t : Solver) : Prop where
  di : DI Φ (fun _ => True) t.propagate true (fv t)
  cov : t.outOfResources = false → CovRel E (bv (fv t))
  marks : ∀ j, t.marks.get! j = 0
  prop : t.propagate = T0.length
  trail : ∃ L, t.trailL = T0 ++ L
  ns : ∀ r, t.LiveRef r → t.arena.redundant r = false → ∀ x ∈ t.clauseL r, t.IsTrue x → x ∈ t.trailL.drop T0.length

/-- The invariant at the heads of the rounds and of the candidate loop. -/
abbrev FH (Φ : (Nat → Bool) → Prop) (E t : Solver) : Prop := FA Φ E t.trailL t

theorem FA.incons {E t : Solver} {T0 : List Lit} (h : FA Φ E T0 t) : t.inconsistent = false := h.di.incons

theorem FA.propLen {E t : Solver} (h : FH Φ E t) : t.propagate = t.trailL.length := h.prop

/-- A literal of a live irredundant large clause is not true at a head. -/
theorem FH.noSat {E t : Solver} (h : FH Φ E t) {r : Ref} (hr : t.LiveRef r) (hred : t.arena.redundant r = false)
    {x : Lit} (hx : x ∈ t.clauseL r) : ¬ t.IsTrue x := by
  intro ht
  have := h.ns r hr hred x hx ht
  rw [List.drop_length] at this; simp at this

/-! ### The view of a dense state without dangling watches -/

theorem feToNat_ofNat {n : Nat} (h : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n :=
  UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)

theorem feLIT_toNat (k : Nat) (h : k < 2 ^ 31) : (LIT (UInt32.ofNat k)).toNat = 2 * k := by
  rw [LIT_toNat' _ (by rw [feToNat_ofNat (by omega)]; exact h), feToNat_ofNat (by omega)]

theorem feNOT_LIT_toNat (k : Nat) (h : k < 2 ^ 31) : (NOT (LIT (UInt32.ofNat k))).toNat = 2 * k + 1 := by
  have h1 : (IDX (LIT (UInt32.ofNat k))).toNat = (LIT (UInt32.ofNat k)).toNat / 2 := IDX_toNat _
  have h2 : (IDX (NOT (LIT (UInt32.ofNat k)))).toNat = (NOT (LIT (UInt32.ofNat k))).toNat / 2 := IDX_toNat _
  rw [IDX_NOT] at h2
  have hne : (NOT (LIT (UInt32.ofNat k))).toNat ≠ (LIT (UInt32.ofNat k)).toNat :=
    fun e => NOT_ne _ (UInt32.toNat_inj.mp e)
  have := feLIT_toNat k h
  omega

/-- The view of a state whose lists of literals have no binary watch of an eliminated variable is
  the state. -/
theorem fv_eq_self {t : Solver} (hv : t.vars.toNat < 2 ^ 30)
    (h : ∀ l : Lit, l.toNat < 2 * t.vars.toNat → ∀ w ∈ (t.watchesOf l).data.toList, keepW t.flags w = true) :
    fv t = t := by
  unfold fv setW
  have : fvW t = t.watches := by
    apply Array.ext
    · exact fvW_size t
    · intro i h1 h2
      have e := fvW_get t i
      rw [getElem!_pos _ i h1, getElem!_pos _ i h2] at e
      rw [e]
      split
      · rename_i hi
        have hl : (UInt32.ofNat i).toNat = i := feToNat_ofNat (by omega)
        have hw := h (UInt32.ofNat i) (by rw [hl]; exact hi)
        unfold watchesOf at hw; rw [hl, getElem!_pos _ i h2] at hw
        unfold fvL
        congr 1
        apply Array.filter_eq_self.mpr
        intro w hw'
        exact hw w (by simpa using hw')
      · rfl
  rw [this]

/-- The binary watches of a dense state are kept by the view. -/
theorem DI.keepAll {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (D : DI Φ S P conn t) :
    ∀ l : Lit, l.toNat < 2 * t.vars.toNat → ∀ w ∈ (t.watchesOf l).data.toList, keepW t.flags w = true := by
  intro l _ w hw
  unfold keepW
  by_cases hb : watchIsBinary w = true
  · cases he : elimF t.flags (IDX (watchLit w)).toNat
    · simp
    · exact absurd rfl (D.noElimBin he l (watchLit w) ⟨w, hw, hb, rfl⟩)
  · simp [hb]

theorem DI.fv_eq {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (D : DI Φ S P conn t) : fv t = t :=
  fv_eq_self D.shd.inv.ws.varsBound D.keepAll

/-! ### Entering fast elimination -/

/-- No live irredundant clause of `t` from the list `L` has a true literal. -/
def NSL (t : Solver) (L : List Ref) : Prop :=
  ∀ r ∈ L, t.LiveRef r → t.arena.redundant r = false → ∀ x ∈ t.clauseL r, ¬ t.IsTrue x

theorem hasTrueLit_of {s : Solver} (hc : s.Core) (c : Ref) :
    ∀ m i, (s.arena.size c).toNat - i = m → ∀ j, i ≤ j → j < (s.arena.size c).toNat → s.IsTrue (s.arena.lit c j) →
      s.hasTrueLit c i = true := by
  intro m
  induction m with
  | zero => intro i hm j h1 h2; omega
  | succ m ih =>
    intro i hm j h1 h2 ht
    have hi : i < (s.arena.size c).toNat := by omega
    rw [hasTrueLit, ite_eq_left hi]
    split
    · rfl
    · rename_i hv
      by_cases e : i = j
      · subst e; exact absurd ((vpos_val hc _).mpr ht) hv
      · exact ih (i + 1) (by omega) j (by omega) h2 ht

theorem hasTrueLit_false {s : Solver} (hc : s.Core) (c : Ref) (h : s.hasTrueLit c 0 = false) :
    ∀ y ∈ s.clauseL c, ¬ s.IsTrue y := by
  intro y hy ht
  obtain ⟨j, hj, rfl⟩ := mem_clauseL_iff.mp hy
  rw [hasTrueLit_of hc c _ 0 rfl j (Nat.zero_le _) hj ht] at h
  exact absurd h (by simp)

/-- `kissat_connect_irredundant_large_clauses` removes the satisfied irredundant clauses. -/
theorem connectIrrLoop_ns {S : Solver → Prop} {P : Nat} (last : Ref) :
    ∀ (cs done : List Ref) (t : Solver), done ++ cs = t.refsL → DI Φ S P false t → t.lastIrredundant = last →
      NSL t done → NSL (connectIrrLoop last cs t) (connectIrrLoop last cs t).refsL := by
  intro cs
  induction cs with
  | nil =>
    intro done t he D hl hC
    simp only [List.append_nil] at he
    rw [connectIrrLoop, ← he]; exact hC
  | cons c cs ih =>
    intro done t he D hl hC
    have hsort := Arena.LayoutTo.sorted (Arena.layoutFrom_iff.mp D.lay.chain)
    have hsort' : t.refsL.Pairwise (fun x y => x.toNat < y.toNat) := hsort
    rw [← he] at hsort'
    have hcs : ∀ x ∈ cs, c.toNat < x.toNat := by
      have := (List.pairwise_append.mp hsort').2.1
      exact (List.pairwise_cons.mp this).1
    have hcm : c ∈ t.refsL := by rw [← he]; simp
    have step : ∀ t1 : Solver, DI Φ S P false t1 → t1.refsL = t.refsL → t1.lastIrredundant = last →
        NSL t1 (done ++ [c]) → NSL (connectIrrLoop last cs t1) (connectIrrLoop last cs t1).refsL :=
      fun t1 D1 hr1 hl1 hC1 => ih (done ++ [c]) t1 (by rw [hr1, ← he]; simp) D1 hl1 hC1
    have hCn : ∀ t1 : Solver, (t1.LiveRef c → t1.arena.redundant c = false → ∀ x ∈ t1.clauseL c,
        ¬ t1.IsTrue x) → NSL t1 done → NSL t1 (done ++ [c]) := by
      intro t1 h1 h2 r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact h2 r hr
      · simp at hr; subst hr; exact h1
    unfold connectIrrLoop
    split
    · rename_i hstop
      intro r hr hlive hred
      rw [← he] at hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hC r hr hlive hred
      · exfalso
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hstop
        obtain ⟨hne, hgt⟩ := hstop
        have hle : r ≤ t.lastIrredundant := by
          rcases D.li r hlive hred with ⟨-, h⟩ | ⟨h, -⟩
          · exact h
          · exact absurd (by rw [← hl]; exact h) hne
        rw [hl] at hle
        have h1 : last.toNat < c.toNat := hgt
        have h2 : r.toNat ≤ last.toNat := hle
        rcases List.mem_cons.mp hr with rfl | hr
        · omega
        · have := hcs r hr; omega
    split
    · rename_i hred
      exact step t D rfl hl (hCn t (fun _ h => by rw [hred] at h; simp at h) hC)
    split
    · rename_i hred hg
      exact step t D rfl hl (hCn t (fun h _ => by rw [h.2] at hg; simp at hg) hC)
    split
    · rename_i hred hg ht
      have hr : t.LiveRef c := ⟨hcm, by simpa using hg⟩
      have D1 := D.garbageSat hr.1 (hasTrueLit_spec D.core c _ 0 rfl ht)
      have hlay := D.lay
      obtain ⟨-, m2, -, -⟩ := markClauseAsGarbage_lf t c
      obtain ⟨G, -, -⟩ := setGarbage_gset hlay hcm
      have hch : (t.markClauseAsGarbage c).refsL = t.refsL := by
        unfold refsL; rw [m2]; exact G.chain hlay
      have hli : (t.markClauseAsGarbage c).lastIrredundant = t.lastIrredundant := by
        rw [markClauseAsGarbage_shape]
      refine step _ D1 hch (hli.trans hl) (hCn _ (fun h _ => absurd rfl (mcg_live (t := t) hlay hcm h).1)
        (fun r hr hlive hred x hx => ?_))
      obtain ⟨-, l2, l3, l4⟩ := mcg_live (t := t) hlay hcm hlive
      rw [l3] at hx; rw [l4] at hred
      have := hC r hr l2 hred x hx
      unfold IsTrue; rw [mcg_asg]; exact this
    · rename_i hred hg ht
      have hr : t.LiveRef c := ⟨hcm, by simpa using hg⟩
      have hred' : t.arena.redundant c = false := by simpa using hred
      obtain ⟨D1, e1, -⟩ := D.connect hr hred'
      have ha : (t.connectClause c).arena = t.arena := by rw [e1]
      have hrefs : (t.connectClause c).refsL = t.refsL := by unfold refsL; rw [ha]
      have hli : (t.connectClause c).lastIrredundant = t.lastIrredundant := by rw [e1]
      have hlive : ∀ r, (t.connectClause c).LiveRef r → t.LiveRef r := fun r h => by
        unfold LiveRef refsL at h ⊢; rw [ha] at h; exact h
      have hcl : ∀ r, (t.connectClause c).clauseL r = t.clauseL r := fun r => by unfold clauseL; rw [ha]
      have hT : ∀ x, (t.connectClause c).IsTrue x ↔ t.IsTrue x := fun x => by unfold IsTrue; rw [e1]
      refine step _ D1 hrefs (hli.trans hl) (hCn _ (fun _ _ x hx => ?_) (fun r hr' hl' hred'' x hx => ?_))
      · rw [hcl] at hx; rw [hT]
        exact hasTrueLit_false D.core c (by simpa using ht) x hx
      · rw [hcl] at hx; rw [ha] at hred''; rw [hT]
        exact hC r hr' (hlive r hl') hred'' x hx

theorem connectIrredundant_ns {S : Solver → Prop} {P : Nat} {t : Solver} (D : DI Φ S P false t) :
    NSL t.connectIrredundantLargeClauses t.connectIrredundantLargeClauses.refsL := by
  unfold connectIrredundantLargeClauses
  have he : [] ++ (t.arena.clauseRefsFrom 0).toList = t.refsL := by
    rw [Arena.clauseRefsFrom_eq0 D.lay]; simp; rfl
  exact connectIrrLoop_ns t.lastIrredundant _ [] t he D rfl (fun r hr => by simp at hr)

theorem fastelStart_spec {E : Solver} (hS : SearchInv Φ E) (hl : E.level = 0) (hp : E.propagate = E.trailL.length)
    (hu : E.asg.unflushed = 0) (hc : E.inconsistent = false) : FH Φ E E.fastelStart := by
  obtain ⟨D0, -, -⟩ := di_entry hS hl hp hu hc hS.x
  obtain ⟨F0, -⟩ := flushLargeWatches_spec hS.inv hS.marks
  have ht := trail_empty_root hS.inv hu hl
  generalize hd : ({ E.flushLargeWatches with watching := false } : Solver) = d at D0
  have hdE : d = { E with
      watches := E.flushLargeWatches.watches, flags := E.flushLargeWatches.flags,
      stats := E.flushLargeWatches.stats, watching := false } := by
    rw [← hd]; conv => lhs; rw [F0]
  have hdp : d.propagate = 0 := by
    rw [hdE]; show E.propagate = 0; rw [hp, ht]; rfl
  obtain ⟨D1, h1, h2, -⟩ := connectIrredundant_spec D0 hdp.symm
  have hN := connectIrredundant_ns D0
  have hk := connectIrr_fkey d
  have hst : E.fastelStart = d.connectIrredundantLargeClauses := by unfold fastelStart; rw [hd]
  rw [hst]
  generalize d.connectIrredundantLargeClauses = t at D1 h1 h2 hk hN
  have htr : t.trailL = [] := by unfold trailL; rw [h2, hdE]; exact ht
  have hfv : fv t = t := D1.fv_eq
  have hp0 : t.propagate = 0 := by rw [h1, hdp]
  have hmk : t.marks = E.marks := by
    rw [(fkey_parts hk).2.1, hdE]
  refine ⟨?_, fun _ => ?_, fun j => ?_, ?_, ⟨[], by rw [htr]; rfl⟩, fun r hr hred x hx ht => ?_⟩
  · rw [hfv, hp0]; exact D1.recov (CovP.of trivial)
  · rw [hfv]; exact D1.cov.covRel
  · rw [hmk]; exact hS.marks.1 j
  · rw [hp0, htr]; rfl
  · exact absurd ht (hN r hr.1 hr hred x hx)

/-! ### Flushing the binary clauses of the eliminated variables -/

theorem flushElimBinLoop_toList (s : Solver) (ws : WVec) (p : Nat) (out : Array UInt32) :
    (s.flushElimBinLoop ws p out).toList = out.toList ++ (ws.data.toList.drop p).filter (keepW s.flags) := by
  rw [flushElimBinLoop]
  by_cases hp : p < ws.size
  · rw [dite_eq_left hp, wvec_drop_cons ws hp]
    dsimp only
    have hk : keepW s.flags ws[p] = !(watchIsBinary ws[p] && s.varFlags (IDX (watchLit ws[p])) &&& VarFlags.eliminated != 0) := by
      unfold keepW elimF varFlags; rfl
    split
    · rename_i hb
      rw [flushElimBinLoop_toList s ws (p + 1) out, List.filter_cons_of_neg (by rw [hk, hb]; simp)]
    · rename_i hb
      have hk' : keepW s.flags ws[p] = true := by
        rw [hk]; revert hb
        cases (watchIsBinary ws[p] && (s.varFlags (IDX (watchLit ws[p])) &&& VarFlags.eliminated != 0)) <;> simp
      rw [flushElimBinLoop_toList s ws (p + 1) (out.push ws[p]), List.filter_cons_of_pos hk']
      simp
  · rw [dite_eq_right hp, List.drop_eq_nil_of_le (by simp only [Array.length_toList]; show ws.size ≤ p; omega)]
    simp
termination_by ws.size - p

theorem flushEBCOL_eq (s : Solver) (lit : Lit) :
    s.flushEliminatedBinaryClausesOfLiteral lit = s.modifyWatches lit (fun _ => fvL s.flags (s.watchesOf lit)) := by
  unfold flushEliminatedBinaryClausesOfLiteral
  show s.modifyWatches lit (fun _ => ({ data := s.flushElimBinLoop (s.watchesOf lit) 0 #[] } : WVec)) = _
  have : ({ data := s.flushElimBinLoop (s.watchesOf lit) 0 #[] } : WVec) = fvL s.flags (s.watchesOf lit) := by
    unfold fvL
    apply congrArg WVec.mk
    apply Array.toList_inj.mp
    rw [flushElimBinLoop_toList, Array.toList_filter]
    simp
  rw [this]

/-- The watch lists with the lists of the first `k` variables in the view. -/
def fvK (s : Solver) (k : Nat) : Solver :=
  setW s (s.watches.mapIdx (fun i ws => if i < 2 * k then fvL s.flags ws else ws))

theorem fvK_get (s : Solver) (k i : Nat) :
    (fvK s k).watches[i]! = if i < 2 * k then fvL s.flags s.watches[i]! else s.watches[i]! := by
  show (s.watches.mapIdx _)[i]! = _
  by_cases h : i < s.watches.size
  · rw [getElem!_pos _ i (by simpa using h), getElem!_pos s.watches i h, Array.getElem_mapIdx]
  · rw [getElem!_neg _ i (by simpa using h), getElem!_neg s.watches i h]
    split <;> rfl

theorem fvK_step (s : Solver) (k : Nat) (hk : k < s.vars.toNat) (hv : s.vars.toNat < 2 ^ 30)
    (hsz : 2 * s.vars.toNat ≤ s.watches.size) :
    ((fvK s k).flushEliminatedBinaryClausesOfLiteral (LIT (UInt32.ofNat k))).flushEliminatedBinaryClausesOfLiteral
      (NOT (LIT (UInt32.ofNat k))) = fvK s (k + 1) := by
  have hL : (LIT (UInt32.ofNat k)).toNat = 2 * k := feLIT_toNat k (by omega)
  have hN : (NOT (LIT (UInt32.ofNat k))).toNat = 2 * k + 1 := feNOT_LIT_toNat k (by omega)
  rw [flushEBCOL_eq, flushEBCOL_eq]
  unfold fvK setW modifyWatches watchesOf
  dsimp only
  simp only [hL, hN]
  congr 1
  generalize hF : (fun i ws => if i < 2 * k then fvL s.flags ws else ws) = F
  have hF' : (fun i ws => if i < 2 * (k + 1) then fvL s.flags ws else ws) =
      fun i ws => if i = 2 * k ∨ i = 2 * k + 1 then fvL s.flags ws else F i ws := by
    rw [← hF]; funext i ws
    dsimp only
    by_cases e1 : i < 2 * k
    · rw [if_pos (by omega), if_neg (by omega), if_pos e1]
    · by_cases e2 : i = 2 * k ∨ i = 2 * k + 1
      · rw [if_pos (by omega), if_pos e2]
      · rw [if_neg (by omega), if_neg e2, if_neg e1]
  rw [hF']
  have hF2 : ∀ ws, F (2 * k) ws = ws := fun ws => by rw [← hF]; simp
  have hF3 : ∀ ws, F (2 * k + 1) ws = ws := fun ws => by rw [← hF]; simp; omega
  apply Array.ext
  · simp
  · intro i h1 h2
    have hi : i < s.watches.size := by simpa using h2
    have hk1 : 2 * k + 1 < s.watches.size := by omega
    have g1 : (s.watches.mapIdx F)[2 * k]! = s.watches[2 * k]! := by
      rw [getElem!_pos _ _ (by simp; omega), getElem!_pos s.watches _ (by omega), Array.getElem_mapIdx, hF2]
    have g2 : ((s.watches.mapIdx F).modify (2 * k) (fun _ => fvL s.flags s.watches[2 * k]!))[2 * k + 1]! =
        s.watches[2 * k + 1]! := by
      rw [getElem!_pos _ _ (by simp; omega), getElem!_pos s.watches (2 * k + 1) hk1, Array.getElem_modify, if_neg (by omega),
        Array.getElem_mapIdx, hF3]
    simp only [g1, g2, Array.getElem_modify, Array.getElem_mapIdx]
    by_cases e1 : 2 * k + 1 = i
    · subst e1
      rw [if_pos rfl, if_pos (Or.inr rfl), getElem!_pos s.watches _ hi]
    · rw [if_neg e1]
      by_cases e2 : 2 * k = i
      · subst e2
        rw [if_pos rfl, if_pos (Or.inl rfl), getElem!_pos s.watches _ hi]
      · rw [if_neg e2, if_neg (by omega)]

theorem fvK_zero (s : Solver) : fvK s 0 = s := by
  unfold fvK setW
  have : s.watches.mapIdx (fun i ws => if i < 2 * 0 then fvL s.flags ws else ws) = s.watches := by
    apply Array.ext
    · simp
    · intro i h1 h2; simp
  rw [this]

theorem fvK_vars (s : Solver) : fvK s s.vars.toNat = fv s := rfl

theorem flushEBC_fv (s : Solver) (hv : s.vars.toNat < 2 ^ 30) (hsz : 2 * s.vars.toNat ≤ s.watches.size) :
    s.flushEliminatedBinaryClauses = fv s := by
  unfold flushEliminatedBinaryClauses
  have key : ∀ k, k ≤ s.vars.toNat → (List.range k).foldl (fun s i =>
      let lit := LIT (UInt32.ofNat i)
      (s.flushEliminatedBinaryClausesOfLiteral lit).flushEliminatedBinaryClausesOfLiteral (NOT lit)) s = fvK s k := by
    intro k
    induction k with
    | zero => intro _; exact (fvK_zero s).symm
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      exact fvK_step s k (by omega) hv hsz
  exact key _ (Nat.le_refl _)

/-! ### Leaving fast elimination -/

theorem fastelEnd_eq (t : Solver) (hv : t.vars.toNat < 2 ^ 30) (hsz : 2 * t.vars.toNat ≤ t.watches.size) :
    ∃ F, t.fastelEnd = { fv t with flags := F } ∧ actF F = actF t.flags ∧ fxS F = fxS t.flags := by
  unfold fastelEnd
  dsimp only
  obtain ⟨F, e, h1, h2⟩ := foldl_fo (fun s i => s.setVarFlag (UInt32.ofNat i) VarFlags.eliminate true)
    (fun t i => setVarFlag_elim_fo t _ true) (List.range t.vars.toNat) t
  rw [e, flushEBC_fv { t with flags := F } hv hsz]
  refine ⟨F, ?_, h1, h2⟩
  unfold fv setW
  have : fvW { t with flags := F } = fvW t := by
    unfold fvW; dsimp only; rw [fvL_congr (elimF_of_fxS h2)]
  rw [this]

theorem propRoot_unflushed {T : Solver} (hS : SearchInv Φ T) (hl : T.level = 0)
    (hi : (propRoot T).inconsistent = false) : (propRoot T).asg.unflushed = 0 := by
  have hsp := searchPropagate_spec hS.inv hS.invS
  unfold propRoot at hi ⊢
  by_cases hpr : T.probing = true
  · rw [if_pos hpr] at hi ⊢
    obtain ⟨e1, e2, -⟩ := probingPropagate_sf T
    have hlev : (T.probingPropagateG none true).1.level = 0 := by rw [e2.same.level, hsp.level, hl]
    cases hr : (T.probingPropagateG none true).2 with
    | none => exact probingPropagate_unflushed T none hr hlev
    | some c =>
      exfalso
      have hs2 : T.searchPropagateG.2 = some c := by rw [← e1]; exact hr
      have := (hsp.some c hs2).2.2.2.2.1 (by rw [hsp.level, hl])
      rw [← Flg.inconsistent e2.flg] at this
      rw [hi] at this; exact absurd this (by simp)
  · rw [if_neg hpr] at hi ⊢
    cases hr : T.searchPropagateG.2 with
    | none => exact searchPropagate_unflushed T hr (by rw [hsp.level, hl])
    | some c =>
      exfalso
      have := (hsp.some c hr).2.2.2.2.1 (by rw [hsp.level, hl])
      rw [hi] at this; exact absurd this (by simp)

/-- Leaving fast elimination from a head. -/
theorem fastelEnd_spec {E t : Solver} (h : FH Φ E t) :
    ResumeElimPre t.fastelEnd ∧
    (t.fastelEnd.resumeSparseModeElimG.inconsistent = true → ¬ ∃ β, Φ β) ∧
    (t.fastelEnd.resumeSparseModeElimG.inconsistent = false → SearchInv Φ t.fastelEnd.resumeSparseModeElimG ∧
      t.fastelEnd.resumeSparseModeElimG.propagate = t.fastelEnd.resumeSparseModeElimG.trailL.length ∧
      t.fastelEnd.resumeSparseModeElimG.asg.unflushed = 0 ∧
      (t.outOfResources = false → CovRel E t.fastelEnd.resumeSparseModeElimG)) ∧
    t.fastelEnd.resumeSparseModeElimG.level = 0 ∧
    t.fastelEnd.resumeSparseModeElimG.outOfResources = t.outOfResources ∧
    t.fastelEnd.resumeSparseModeElimG.notPorted = t.notPorted := by
  have D := h.di
  have hv : t.vars.toNat < 2 ^ 30 := D.shd.inv.ws.varsBound
  have hsz : 2 * t.vars.toNat ≤ t.watches.size := by
    have := D.watchesSize; rwa [show (fv t).watches.size = t.watches.size from fvW_size t] at this
  obtain ⟨F, hE, h1, h2⟩ := fastelEnd_eq t hv hsz
  rw [hE]
  -- the coverage carried by the invariant of dense mode
  let S' : Solver → Prop := fun v => t.outOfResources = false → CovRel E v
  have D1 : DI Φ S' t.propagate true (fv t) := D.recov ⟨bv (fv t), h.cov, TRel.refl _⟩
  have DU := D1.flagsStats F (fv t).stats (by rw [fv_flags]; exact h1) (by rw [fv_flags]; exact h2)
  have hU : ({ fv t with flags := F, stats := (fv t).stats } : Solver) = { fv t with flags := F } := rfl
  rw [hU] at DU
  generalize hu : ({ fv t with flags := F } : Solver) = u at DU
  have hup : u.propagate = t.propagate := by rw [← hu]; rfl
  have huo : u.outOfResources = t.outOfResources := by rw [← hu]; rfl
  have hun : u.notPorted = t.notPorted := by rw [← hu]; rfl
  have hum : u.marks = t.marks := by rw [← hu]; rfl
  have hutr : u.trailL = t.trailL := by rw [← hu]; rfl
  have huv : u.vars.toNat < 2 ^ 30 := by rw [← hu]; exact hv
  obtain ⟨Dw, ew, hB⟩ := DU.flushLarge
  have hwp : u.flushLargeConnected.trailL.length = t.propagate := by
    rw [show u.flushLargeConnected.trailL = u.trailL by rw [ew]; rfl, hutr, h.prop]
  have hwm : ∀ j, u.flushLargeConnected.marks.get! j = 0 := fun j => by
    rw [show u.flushLargeConnected.marks = u.marks by rw [ew], hum]; exact h.marks j
  have hc : u.inconsistent = false := DU.incons
  have hwv : u.flushLargeConnected.vars.toNat < 2 ^ 30 := by rw [ew]; exact huv
  have hR : u.resumeSparseModeElimG = u.flushLargeConnected.resumeSparseModeElimG := by
    rw [resumeSparseModeElim_eq u hc, resumeSparseModeElim_eq _ Dw.incons, flushLargeConnected_allBin _ hB hwv]
  obtain ⟨hS, -⟩ := resume_inv Dw hwp.symm hB hwm (resume_rk Dw hB)
  have hpre : ResumeElimPre u := by
    intro _
    unfold resumeElimState
    exact propPre_of_sinv hS.inv hS.invS
  obtain ⟨r1, r2, r3, -, r5, r6⟩ := resumeSparseModeElim_spec Dw hwp.symm hB hwm
  rw [hR]
  have hwo : u.flushLargeConnected.outOfResources = t.outOfResources := by rw [ew]; exact huo
  have hwn : u.flushLargeConnected.notPorted = t.notPorted := by rw [ew]; exact hun
  refine ⟨hpre, r1, fun hi => ?_, r3, r5.trans hwo, r6.trans hwn⟩
  obtain ⟨g1, g2, g3⟩ := r2 hi
  refine ⟨g1, g2, ?_, fun ho => ?_⟩
  · have e := resumeSparseModeElim_eq _ Dw.incons
    rw [flushLargeConnected_allBin _ hB hwv] at e
    rw [e] at hi ⊢
    obtain ⟨K1, -⟩ := resume_inv Dw hwp.symm hB hwm (resume_rk Dw hB)
    have hl : ({ ({ u.flushLargeConnected with watching := true } : Solver).resumeWatchingAfterElim with
        propagate := 0 } : Solver).level = 0 := by
      rw [(resume_rk Dw hB).shape]; exact Dw.level
    exact propRoot_unflushed K1 hl hi
  · obtain ⟨w0, hw0, htr⟩ := Dw.cov
    exact ((hw0 ho).trans htr.covRel).trans g3

end Inv

end Solver
end LeanKissat
