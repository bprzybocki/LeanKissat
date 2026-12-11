import LeanKissat.Proofs.ElimExtC
import LeanKissat.Proofs.ElimG

/-!
# Removing the clauses of the eliminated variable (`weaken_clauses`)

The loops over the watches of the pivot and its negation remove every binary clause
(`kissat_eliminate_binary`) and every large clause (`kissat_eliminate_clause`) of the literal. The
invariant of dense mode (without coverage) is kept on the virtual state whose list of the literal
holds the watches still to visit (`weakLoop_spec`); the clauses are pushed on the extension stack
separately (`ElimExtC`).
-/

namespace LeanKissat
namespace Solver

section Weaken
variable {Φ : (Nat → Bool) → Prop}

/-! ### Commuting with a replaced watch list -/

theorem markRemovedLiteral_mw (s : Solver) (l : Lit) (x : Lit) (f : WVec → WVec) :
    (s.modifyWatches x f).markRemovedLiteral l = (s.markRemovedLiteral l).modifyWatches x f := by
  unfold markRemovedLiteral modifyWatches
  dsimp only [varFlags]
  by_cases h1 : (s.flags.get! (IDX l).toNat &&& VarFlags.fixed != 0) = true
  · simp only [h1, ite_true]
  · simp only [h1, Bool.false_eq_true, ite_false]
    by_cases h2 : (s.flags.get! (IDX l).toNat &&& VarFlags.eliminate == 0) = true
    · simp only [h2, ite_true]; rfl
    · simp only [h2, Bool.false_eq_true, ite_false]

theorem foldl_markRemoved_mw (x : Lit) (f : WVec → WVec) : ∀ (L : List Lit) (s : Solver),
    L.foldl markRemovedLiteral (s.modifyWatches x f) = (L.foldl markRemovedLiteral s).modifyWatches x f := by
  intro L
  induction L with
  | nil => intro s; rfl
  | cons y L ih => intro s; simp only [List.foldl_cons]; rw [markRemovedLiteral_mw, ih]

theorem markClauseAsGarbage_mw (s : Solver) (r : Ref) (x : Lit) (f : WVec → WVec) :
    (s.modifyWatches x f).markClauseAsGarbage r = (s.markClauseAsGarbage r).modifyWatches x f := by
  have e : ∀ t : Solver, t.markClauseAsGarbage r =
      let t1 := if !t.arena.redundant r then t.markRemovedLiterals (t.arena.lits r) else t
      let t2 := t1.decClause (t.arena.redundant r) false
      { t2 with arena := t2.arena.setGarbage r true } := fun t => rfl
  rw [e, e]
  show (let t1 := if !s.arena.redundant r then (s.modifyWatches x f).markRemovedLiterals (s.arena.lits r)
        else s.modifyWatches x f
      let t2 := t1.decClause (s.arena.redundant r) false
      ({ t2 with arena := t2.arena.setGarbage r true } : Solver)) = _
  dsimp only
  have hm : (s.modifyWatches x f).markRemovedLiterals (s.arena.lits r) =
      (s.markRemovedLiterals (s.arena.lits r)).modifyWatches x f := by
    unfold markRemovedLiterals; rw [← Array.foldl_toList, ← Array.foldl_toList, foldl_markRemoved_mw]
  split
  · rw [hm]; unfold decClause modifyWatches; split
    · rfl
    · split <;> rfl
  · unfold decClause modifyWatches; split
    · rfl
    · split <;> rfl

/-! ### The frame of a weakening loop -/

/-- `s` is `s0` after removing clauses of `lit`: other watch lists, arena with garbage clauses of
  `lit`, flags with the same `active`, `fixed` and `eliminated` bits. -/
structure WF (lit : Lit) (s0 s : Solver) : Prop where
  shape : s = { s0 with
    watches := s.watches, arena := s.arena, flags := s.flags, stats := s.stats, schedule := s.schedule }
  gset : GSet s0.arena s.arena
  act : actF s.flags = actF s0.flags
  fx : fxS s.flags = fxS s0.flags
  gx : ∀ r ∈ s0.refsL, s.arena.garbage r = true → s0.arena.garbage r = false → lit ∈ s0.clauseL r
  wsize : s.watches.size = s0.watches.size
  wl : s.watchesOf lit = s0.watchesOf lit
  wn : s.watchesOf (NOT lit) = s0.watchesOf (NOT lit)
  wk : ∀ l w, w ∈ (s0.watchesOf l).data.toList → (watchIsBinary w = false ∨ watchLit w ≠ lit) →
    w ∈ (s.watchesOf l).data.toList
  wb : ∀ l w, w ∈ (s.watchesOf l).data.toList → w ∈ (s0.watchesOf l).data.toList

theorem WF.refl (lit : Lit) (s : Solver) : WF lit s s :=
  ⟨rfl, GSet.refl' _, rfl, rfl, fun _ _ h1 h2 => by rw [h1] at h2; simp at h2, rfl, rfl, rfl, fun _ _ h _ => h,
    fun _ _ h => h⟩

theorem WF.trans {lit : Lit} {a b c : Solver} (hl : a.arena.Layout) (h1 : WF lit a b) (h2 : WF lit b c) : WF lit a c := by
  have hch : b.refsL = a.refsL := h1.gset.chain hl
  refine ⟨?_, h1.gset.trans' h2.gset hl, h2.act.trans h1.act, h2.fx.trans h1.fx, fun r hr hg hg0 => ?_,
    h2.wsize.trans h1.wsize, h2.wl.trans h1.wl, h2.wn.trans h1.wn,
    fun l w hw hc => h2.wk l w (h1.wk l w hw hc) hc, fun l w hw => h1.wb l w (h2.wb l w hw)⟩
  · rw [h2.shape, h1.shape]
  · have hrb : r ∈ b.refsL := by rw [hch]; exact hr
    cases e : b.arena.garbage r
    · have := h2.gx r hrb hg e
      have hcl : b.clauseL r = a.clauseL r := by
        rw [clauseL_eq_litsL, clauseL_eq_litsL]; exact (h1.gset.size hl hr).2.2
      rw [hcl] at this; exact this
    · exact h1.gx r hr e hg0

theorem DI.vsSize {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} {lit : Lit} {X : Array UInt32}
    (D : DI Φ S P conn (VS s lit X)) {l : Lit} (hl : s.ValidLit l) : l.toNat < s.watches.size := by
  have := D.watchesSize' (l := l) hl; unfold VS at this; rwa [modifyWatches_size] at this

/-! ### One step of the loop -/

/-- Removing the binary clause of the first virtual watch. -/
theorem weak_bin {P : Nat} {conn : Bool} {lit : Lit} {s : Solver} {X Y : Array UInt32} {B : List UInt32}
    {w : UInt32} (D : DI Φ (fun _ => True) P conn (VS s lit X)) (hX : X.toList = w :: B) (hY : Y.toList = B)
    (hb : watchIsBinary w = true) (hl : lit.toNat < s.watches.size) :
    DI Φ (fun _ => True) P conn (VS (s.eliminateBinary lit (watchLit w)) lit Y) ∧
    WF lit s (s.eliminateBinary lit (watchLit w)) := by
  have hT := VS_watchesOf X hl
  have hmem : w ∈ ((VS s lit X).watchesOf lit).data.toList := by
    rw [hT, ite_eq_left rfl]; show w ∈ X.toList; rw [hX]; simp
  have hD : DBin (VS s lit X) lit (watchLit w) := ⟨w, hmem, hb, rfl⟩
  have hnt := D.btaut _ _ hD
  obtain ⟨hDs, hvl, hvo, hne, -, -, -⟩ := D.dbin hD
  have hv30 : (VS s lit X).vars.toNat < 2 ^ 30 := D.shd.inv.ws.varsBound
  have hl31 : lit.toNat < 2 ^ 31 := by have := validLit_lt hvl; omega
  have hol : (watchLit w).toNat < s.watches.size := D.vsSize hvo
  obtain ⟨w', hw', hwb', hwe'⟩ := hDs
  have hw'e : w' = binaryWatch lit := by rw [← binaryWatch_watchLit w' hwb', hwe']
  have hne' : watchLit w ≠ lit := Ne.symm hne
  rw [hT, ite_eq_right hne', hw'e] at hw'
  obtain ⟨A', B', e1, e2⟩ := erase_decomp hw'
  obtain ⟨F, St, H, hsh, hact, hfx⟩ := eliminateBinary_shape s lit (watchLit w)
  let W' := (s.watches.modify (watchLit w).toNat (removeFromVector · (binaryWatch lit))).modify lit.toNat
    (fun _ => (⟨Y⟩ : WVec))
  have hW'l : ∀ l : Lit, (({ s with watches := W' } : Solver).watchesOf l) =
      if l = lit then ⟨Y⟩ else if l = watchLit w then removeFromVector (s.watchesOf (watchLit w)) (binaryWatch lit)
      else s.watchesOf l := by
    intro l
    have h1 := modifyWatches_watchesOf (s.modifyWatches (watchLit w) (removeFromVector · (binaryWatch lit))) lit
      (fun _ => (⟨Y⟩ : WVec)) (by rw [modifyWatches_size]; exact hl) l
    have h2 := modifyWatches_watchesOf s (watchLit w) (removeFromVector · (binaryWatch lit)) hol
    show ((s.modifyWatches (watchLit w) (removeFromVector · (binaryWatch lit))).modifyWatches lit
      (fun _ => (⟨Y⟩ : WVec))).watchesOf l = _
    rw [h1]
    split
    · rfl
    · rw [h2]
  have D1 : DI Φ (fun _ => True) P conn { (VS s lit X) with watches := W' } := by
    apply D.elimBin (a := lit) (b := watchLit w) W'
      (by show W'.size = (s.modifyWatches lit _).watches.size; rw [modifyWatches_size]; simp [W'])
      hvl hvo hne (A := []) (B := B) (A' := A') (B' := B')
    · rw [hT, ite_eq_left rfl]; show X.toList = _; rw [hX, binaryWatch_watchLit w hb]; rfl
    · rw [hT, ite_eq_right hne']; exact e1
    · show (({ s with watches := W' } : Solver).watchesOf lit).data.toList = _
      rw [hW'l, ite_eq_left rfl]; exact hY
    · show (({ s with watches := W' } : Solver).watchesOf (watchLit w)).data.toList = _
      rw [hW'l, ite_eq_right hne', ite_eq_left rfl, removeFromVector_spec]; exact e2
    · intro l h1 h2
      show ({ s with watches := W' } : Solver).watchesOf l = (VS s lit X).watchesOf l
      rw [hW'l, ite_eq_right h1, ite_eq_right h2, hT, ite_eq_right h1]
    · exact CovP.of trivial
  have D2 := (D1.flagsStats F St hact hfx).schedule H
  -- the watch lists of the new state
  have hWs : ∀ l, (s.eliminateBinary lit (watchLit w)).watchesOf l =
      if l = watchLit w then removeFromVector (s.watchesOf (watchLit w)) (binaryWatch lit) else s.watchesOf l := by
    intro l; rw [hsh]
    show (s.modifyWatches (watchLit w) (removeFromVector · (binaryWatch lit))).watchesOf l = _
    rw [modifyWatches_watchesOf s _ _ hol]
  have hnn : watchLit w ≠ NOT lit := hnt
  refine ⟨?_, ?_⟩
  · rw [hsh]; exact D2
  · refine ⟨by rw [hsh], by rw [hsh]; exact GSet.refl' _, by rw [hsh]; exact hact, by rw [hsh]; exact hfx,
      fun r _ h1 h2 => by rw [hsh] at h1; rw [h1] at h2; simp at h2, by rw [hsh]; simp,
      by rw [hWs, ite_eq_right (Ne.symm hne')], by rw [hWs, ite_eq_right (Ne.symm hnn)],
      fun l v hv hc => ?_, fun l v hv => ?_⟩
    · rw [hWs]
      split
      · rename_i e; subst e
        rw [removeFromVector_spec]
        apply (List.mem_erase_of_ne _).mpr hv
        intro ev; subst ev
        rcases hc with hc | hc
        · rw [binary_is_binary lit hl31] at hc; simp at hc
        · exact hc (watchLit_binary lit hl31)
      · exact hv
    · rw [hWs] at hv
      split at hv
      · rename_i e; subst e
        rw [removeFromVector_spec] at hv; exact List.mem_of_mem_erase hv
      · exact hv

/-- Removing the large clause of the first virtual watch. -/
theorem weak_large {P : Nat} {conn : Bool} {lit : Lit} {s : Solver} {X Y : Array UInt32} {B : List UInt32}
    {w : UInt32} (D : DI Φ (fun _ => True) P conn (VS s lit X)) (hX : X.toList = w :: B) (hY : Y.toList = B)
    (hb : watchIsBinary w = false) (hg : s.arena.garbage (watchRef w) = false) (hl : lit.toNat < s.watches.size) :
    DI Φ (fun _ => True) P conn (VS (s.eliminateClause (watchRef w) lit) lit Y) ∧
    WF lit s (s.eliminateClause (watchRef w) lit) ∧ (s.eliminateClause (watchRef w) lit).arena.garbage (watchRef w) = true := by
  have hT := VS_watchesOf X hl
  have hmem : w ∈ ((VS s lit X).watchesOf lit).data.toList := by
    rw [hT, ite_eq_left rfl]; show w ∈ X.toList; rw [hX]; simp
  have hv30 : (VS s lit X).vars.toNat < 2 ^ 30 := D.shd.inv.ws.varsBound
  have hlv : (VS s lit X).ValidLit lit := by
    unfold ValidLit; rw [IDX_toNat]
    have := D.watchesSize
    have h1 : (VS s lit X).watches.size = s.watches.size := by unfold VS; rw [modifyWatches_size]
    apply Classical.byContradiction
    intro hc
    have := D.hiw lit (by omega)
    rw [this] at hmem; simp at hmem
  obtain ⟨o1, o2, o3⟩ := D.occ lit (validLit_lt hlv) w hmem hb
  generalize hc : watchRef w = c at o1 o2 o3 hg
  have hcr : c ∈ s.refsL := o1
  have hlay : s.arena.Layout := D.lay
  -- marking the clause garbage on the virtual state
  have D1 : DI Φ (fun _ => True) P conn (VS (s.markClauseAsGarbage c) lit X) := by
    have := D.garbage (r := c) o1 (CovP.of trivial)
    unfold VS at this ⊢; rw [markClauseAsGarbage_mw] at this; exact this
  obtain ⟨hp, hS⟩ := updateAfterRemovingClause_sched (s.markClauseAsGarbage c) c lit
  have hE : s.eliminateClause c lit = { s.markClauseAsGarbage c with schedule := hp } := hS
  have hsh := markClauseAsGarbage_shape s c
  obtain ⟨-, m2, m3, m4⟩ := markClauseAsGarbage_lf s c
  have m5 := markClauseAsGarbage_fxS s c
  obtain ⟨G, hgc, hother⟩ := setGarbage_gset hlay hcr
  rw [hE]
  generalize s.markClauseAsGarbage c = M at D1 hsh m2 m3 m4 m5
  have D2 : DI Φ (fun _ => True) P conn (VS ({ M with schedule := hp } : Solver) lit X) := D1.schedule hp
  have hga : ({ M with schedule := hp } : Solver).arena.garbage c = true := by
    show M.arena.garbage c = true; rw [m2]; exact hgc
  have hl' : lit.toNat < ({ M with schedule := hp } : Solver).watches.size := by
    show lit.toNat < M.watches.size; rw [m3]; exact hl
  have D3 := occ_dropGarbage (A := []) D2 hX hY hb (by rw [hc]; exact hga) hl'
  refine ⟨D3, ?_, hga⟩
  have ew : ({ M with schedule := hp } : Solver).watches = s.watches := m3
  have ea : ({ M with schedule := hp } : Solver).arena = s.arena.setGarbage c true := m2
  refine ⟨?_, by rw [ea]; exact G, m4, m5, fun r hr h1 h2 => ?_, by rw [ew],
    by unfold watchesOf; rw [ew], by unfold watchesOf; rw [ew], fun l v hv _ => by unfold watchesOf; rw [ew]; exact hv,
    fun l v hv => by unfold watchesOf at hv; rw [ew] at hv; exact hv⟩
  · show ({ M with schedule := hp } : Solver) = _
    rw [hsh]
  · by_cases e : r = c
    · subst e; exact o3 hg
    · rw [ea, garbage_of_word0 (hother r hr e)] at h1; rw [h1] at h2; simp at h2


/-! ### The loop over the watches of a literal -/

theorem DI.vsLay {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} {lit : Lit} {X : Array UInt32}
    (D : DI Φ S P conn (VS s lit X)) : s.arena.Layout := D.lay

theorem weakLoop_spec {P : Nat} {conn : Bool} {lit : Lit} {ws : WVec} :
    ∀ m p s, ws.size - p = m → DI Φ (fun _ => True) P conn (VS s lit (ws.data.extract p ws.size)) →
      s.watchesOf lit = ws → lit.toNat < s.watches.size →
      DI Φ (fun _ => True) P conn (VS (weakenLoop lit false ws p s) lit #[]) ∧ WF lit s (weakenLoop lit false ws p s) ∧
      ∀ q (hq : q < ws.size), p ≤ q → watchIsBinary ws[q] = false →
        (weakenLoop lit false ws p s).arena.garbage (watchRef ws[q]) = true := by
  intro m
  induction m with
  | zero =>
    intro p s hm D hws hl
    rw [weakenLoop, dite_eq_right (by omega)]
    have e : ws.data.extract p ws.size = #[] := by
      have : ws.size = ws.data.size := rfl
      apply Array.ext'; rw [extract_wvec]; simp; omega
    rw [e] at D
    exact ⟨D, WF.refl lit s, fun q hq hpq => absurd hq (by omega)⟩
  | succ m ih =>
    intro p s hm D hws hl
    have hp : p < ws.size := by omega
    have hX : (ws.data.extract p ws.size).toList = ws[p] :: ws.data.toList.drop (p + 1) := by
      rw [extract_wvec, wvec_drop_cons ws hp]
    have hY : (ws.data.extract (p + 1) ws.size).toList = ws.data.toList.drop (p + 1) := extract_wvec _ _
    have hlay : s.arena.Layout := D.vsLay
    have hmem : ws[p] ∈ ((VS s lit (ws.data.extract p ws.size)).watchesOf lit).data.toList := by
      rw [VS_watchesOf _ hl, ite_eq_left rfl]; show ws[p] ∈ (ws.data.extract p ws.size).toList; rw [hX]; simp
    rw [weakenLoop, dite_eq_left hp]
    dsimp only
    split
    · rename_i hb
      simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      obtain ⟨D1, F1⟩ := weak_bin D hX hY hb hl
      obtain ⟨I1, I2, I3⟩ := ih (p + 1) _ (by omega) D1 (by rw [F1.wl]; exact hws) (by rw [F1.wsize]; exact hl)
      refine ⟨I1, F1.trans hlay I2, fun q hq hpq hqb => ?_⟩
      rcases Nat.eq_or_lt_of_le hpq with e | hlt
      · subst e; rw [hqb] at hb; simp at hb
      · exact I3 q hq hlt hqb
    · rename_i hb
      have hb' : watchIsBinary ws[p] = false := by simpa using hb
      have hlv : (VS s lit (ws.data.extract p ws.size)).ValidLit lit := by
        unfold ValidLit; rw [IDX_toNat]
        apply Classical.byContradiction
        intro hc
        have := D.hiw lit (by omega)
        rw [this] at hmem; simp at hmem
      have hr : watchRef ws[p] ∈ s.refsL := (D.occ lit (validLit_lt hlv) ws[p] hmem hb').1
      split
      · rename_i hg
        have D1 := occ_dropGarbage (A := []) D hX hY hb' hg hl
        obtain ⟨I1, I2, I3⟩ := ih (p + 1) s (by omega) D1 hws hl
        refine ⟨I1, I2, fun q hq hpq hqb => ?_⟩
        rcases Nat.eq_or_lt_of_le hpq with e | hlt
        · subst e; exact (I2.gset.flags hr).2.2 hg
        · exact I3 q hq hlt hqb
      · rename_i hg
        simp only [Bool.false_and, Bool.false_eq_true, ite_false]
        have hg' : s.arena.garbage (watchRef ws[p]) = false := by simpa using hg
        obtain ⟨D1, F1, G1⟩ := weak_large D hX hY hb' hg' hl
        obtain ⟨I1, I2, I3⟩ := ih (p + 1) _ (by omega) D1 (by rw [F1.wl]; exact hws) (by rw [F1.wsize]; exact hl)
        have hr' : watchRef ws[p] ∈ (s.eliminateClause (watchRef ws[p]) lit).refsL := by
          have := F1.gset.chain hlay; unfold refsL at hr ⊢; rw [this]; exact hr
        refine ⟨I1, F1.trans hlay I2, fun q hq hpq hqb => ?_⟩
        rcases Nat.eq_or_lt_of_le hpq with e | hlt
        · subst e; exact (I2.gset.flags hr').2.2 G1
        · exact I3 q hq hlt hqb


/-! ### The pushed clauses -/

/-- The external literal pushed for a clause literal (`push_clause_literal`: not if false). -/
def pcI (s : Solver) (o : Lit) : List Int := if vNeg (s.value o) then [] else [s.exportLiteral o]

/-- The external clause pushed for the watch `w` of `lit` (without the witness). -/
def ecl (s : Solver) (lit : Lit) (w : UInt32) : List Int :=
  if watchIsBinary w then pcI s (watchLit w)
  else ((s.arena.lits (watchRef w)).toList.filter (fun o => lit != o)).flatMap (pcI s)

/-- The extension entries of a clause `C` pushed with witness `wl`. -/
def eblock (wl : Int) (C : List Int) : List Extension := ⟨true, wl⟩ :: C.map (fun l => ⟨false, l⟩)

/-- The clauses pushed by the weakening loop over `ws` from `p` (computed on the states without
  the pushes). -/
def wcs (lit : Lit) (ws : WVec) (p : Nat) (s : Solver) : List (List Int) :=
  if h : p < ws.size then
    if watchIsBinary ws[p] then
      (if !vPos (s.value (watchLit ws[p])) then [ecl s lit ws[p]] else []) ++
        wcs lit ws (p + 1) (s.eliminateBinary lit (watchLit ws[p]))
    else
      if s.arena.garbage (watchRef ws[p]) then wcs lit ws (p + 1) s else
      (if !s.hasTrueLit (watchRef ws[p]) 0 then [ecl s lit ws[p]] else []) ++
        wcs lit ws (p + 1) (s.eliminateClause (watchRef ws[p]) lit)
  else []
termination_by ws.size - p

theorem pushW_setE (s : Solver) (E : Array Extension) (lit : Lit) :
    (setE s E).pushWitnessLiteral lit = setE s ⟨E.toList ++ [⟨true, s.exportLiteral lit⟩]⟩ := by
  show setE s (E.push ⟨true, s.exportLiteral lit⟩) = _
  congr 1; apply Array.ext'; simp

theorem pushC_setE (s : Solver) (E : Array Extension) (o : Lit) :
    (setE s E).pushClauseLiteral o = setE s ⟨E.toList ++ (pcI s o).map (fun l => ⟨false, l⟩)⟩ := by
  show (if vNeg (s.value o) then setE s E else setE s (E.push ⟨false, s.exportLiteral o⟩)) = _
  unfold pcI
  split
  · congr 1; apply Array.ext'; simp
  · congr 1; apply Array.ext'; simp

theorem weakenBinary_setE (s : Solver) (E : Array Extension) (lit o : Lit) :
    (setE s E).weakenBinary lit o = setE s ⟨E.toList ++ eblock (s.exportLiteral lit) (pcI s o)⟩ := by
  unfold weakenBinary
  rw [pushW_setE, pushC_setE]
  congr 1; apply Array.ext'; simp [eblock]

theorem weakenClause_foldl (s : Solver) (lit : Lit) : ∀ (L : List Lit) (E : Array Extension),
    L.foldl (fun t other => if lit != other then t.pushClauseLiteral other else t) (setE s E) =
      setE s ⟨E.toList ++ ((L.filter (fun o => lit != o)).flatMap (pcI s)).map (fun l => ⟨false, l⟩)⟩ := by
  intro L
  induction L with
  | nil => intro E; simp only [List.foldl_nil, List.filter_nil, List.flatMap_nil, List.map_nil, List.append_nil]
  | cons o L ih =>
    intro E
    simp only [List.foldl_cons]
    by_cases ho : (lit != o) = true
    · rw [ite_eq_left ho, pushC_setE, ih]
      congr 1; apply Array.ext'; simp [ho]
    · rw [ite_eq_right ho, ih]
      simp only [Bool.not_eq_true] at ho
      congr 1; apply Array.ext'; simp [ho]

theorem weakenClause_setE (s : Solver) (E : Array Extension) (lit : Lit) (c : Ref) :
    (setE s E).weakenClause lit c = setE s ⟨E.toList ++ eblock (s.exportLiteral lit)
      (((s.arena.lits c).toList.filter (fun o => lit != o)).flatMap (pcI s))⟩ := by
  unfold weakenClause
  rw [show (setE s E).arena = s.arena from rfl, pushW_setE, ← Array.foldl_toList, weakenClause_foldl]
  congr 1; apply Array.ext'; simp [eblock]


theorem eliminateBinary_exportMap (s : Solver) (a b : Lit) : (s.eliminateBinary a b).exportMap = s.exportMap := by
  obtain ⟨F, St, H, hsh, -, -⟩ := eliminateBinary_shape s a b; rw [hsh]

theorem eliminateClause_exportMap (s : Solver) (c : Ref) (l : Lit) :
    (s.eliminateClause c l).exportMap = s.exportMap := by
  obtain ⟨hp, hS⟩ := updateAfterRemovingClause_sched (s.markClauseAsGarbage c) c l
  have hE : s.eliminateClause c l = { s.markClauseAsGarbage c with schedule := hp } := hS
  rw [hE, show ({ s.markClauseAsGarbage c with schedule := hp } : Solver).exportMap = (s.markClauseAsGarbage c).exportMap from rfl,
    markClauseAsGarbage_shape s c]

theorem weakenLoop_push (lit : Lit) (ws : WVec) : ∀ m p s, ws.size - p = m → ∀ E : Array Extension,
    weakenLoop lit true ws p (setE s E) =
      setE (weakenLoop lit false ws p s) ⟨E.toList ++ ((wcs lit ws p s).map (eblock (s.exportLiteral lit))).flatten⟩ := by
  intro m
  induction m with
  | zero =>
    intro p s hm E
    rw [weakenLoop.eq_1 lit true ws p, dite_eq_right (by omega), weakenLoop.eq_1 lit false ws p,
      dite_eq_right (by omega), wcs.eq_1 lit ws p s, dite_eq_right (by omega)]
    congr 1; apply Array.ext'; simp
  | succ m ih =>
    intro p s hm E
    have hp : p < ws.size := by omega
    have hv : ∀ y, (setE s E).value y = s.value y := fun _ => rfl
    have ha : (setE s E).arena = s.arena := rfl
    rw [weakenLoop.eq_1 lit true ws p, dite_eq_left hp, weakenLoop.eq_1 lit false ws p, dite_eq_left hp,
      wcs.eq_1 lit ws p s, dite_eq_left hp]
    dsimp only
    rw [hv, ha]
    split
    · rename_i hb
      simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false]
      have hx : (s.eliminateBinary lit (watchLit ws[p])).exportLiteral lit = s.exportLiteral lit := by
        unfold exportLiteral; rw [eliminateBinary_exportMap]
      split
      · rename_i hvp
        rw [weakenBinary_setE, eliminateBinary_ext, ih (p + 1) _ (by omega), hx]
        congr 1; apply Array.ext'; simp [ecl, hb]
      · rw [List.nil_append, eliminateBinary_ext, ih (p + 1) _ (by omega), hx]
    · rename_i hb
      split
      · exact ih (p + 1) s (by omega) E
      · simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false]
        have hx : (s.eliminateClause (watchRef ws[p]) lit).exportLiteral lit = s.exportLiteral lit := by
          unfold exportLiteral; rw [eliminateClause_exportMap]
        rw [hasTrueLit_setE]
        split
        · rw [weakenClause_setE, eliminateClause_ext, ih (p + 1) _ (by omega), hx]
          congr 1; apply Array.ext'; simp [ecl, hb]
        · rw [List.nil_append, eliminateClause_ext, ih (p + 1) _ (by omega), hx]


theorem weakenLoop_false_setE (lit : Lit) (ws : WVec) : ∀ m p s, ws.size - p = m → ∀ E : Array Extension,
    weakenLoop lit false ws p (setE s E) = setE (weakenLoop lit false ws p s) E := by
  intro m
  induction m with
  | zero =>
    intro p s hm E
    rw [weakenLoop.eq_1 lit false ws p, dite_eq_right (by omega), weakenLoop.eq_1 lit false ws p, dite_eq_right (by omega)]
  | succ m ih =>
    intro p s hm E
    have hp : p < ws.size := by omega
    have ha : (setE s E).arena = s.arena := rfl
    rw [weakenLoop.eq_1 lit false ws p, dite_eq_left hp, weakenLoop.eq_1 lit false ws p, dite_eq_left hp]
    dsimp only
    rw [ha]
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    split
    · rw [eliminateBinary_ext, ih (p + 1) _ (by omega)]
    · split
      · exact ih (p + 1) s (by omega) E
      · rw [eliminateClause_ext, ih (p + 1) _ (by omega)]

theorem setE_self (s : Solver) : setE s s.extend = s := rfl

theorem modifyWatches_setE (s : Solver) (E : Array Extension) (l : Lit) (f : WVec → WVec) :
    (setE s E).modifyWatches l f = setE (s.modifyWatches l f) E := rfl

/-- The push-free part of `weaken_clauses` (before flushing the units). -/
def weakenPF (s : Solver) (L : Lit) : Solver :=
  let s2 := (weakenLoop L false (s.watchesOf L) 0 s).modifyWatches L (fun _ => WVec.empty)
  (weakenLoop (NOT L) false (s2.watchesOf (NOT L)) 0 s2).modifyWatches (NOT L) (fun _ => WVec.empty)

/-- The entries pushed by `weaken_clauses`. -/
def weakenPushes (s : Solver) (L : Lit) : List Extension :=
  let s2 := (weakenLoop L false (s.watchesOf L) 0 s).modifyWatches L (fun _ => WVec.empty)
  let opt := s.options.incremental == 0
  ((wcs L (s.watchesOf L) 0 s).map (eblock (s.exportLiteral L))).flatten ++
  (if !opt then ((wcs (NOT L) (s2.watchesOf (NOT L)) 0 s2).map (eblock (s2.exportLiteral (NOT L)))).flatten else []) ++
  (if opt && (s2.watchesOf (NOT L)).size != 0 then [⟨true, s2.exportLiteral (NOT L)⟩] else [])

/-- The fields not changed by removing a clause in dense mode. -/
def EBKey (s : Solver) := (s.options, s.exportMap, s.importLit, s.importBits, s.asg, s.vars, s.marks, s.propagate,
  s.inconsistent, s.outOfResources, s.notPorted, s.level, s.lastIrredundant, s.clause, s.extend)

theorem eliminateBinary_key (s : Solver) (a b : Lit) : EBKey (s.eliminateBinary a b) = EBKey s := by
  obtain ⟨F, St, H, hsh, -, -⟩ := eliminateBinary_shape s a b; rw [hsh]; rfl

theorem eliminateClause_key (s : Solver) (c : Ref) (l : Lit) : EBKey (s.eliminateClause c l) = EBKey s := by
  obtain ⟨hp, hS⟩ := updateAfterRemovingClause_sched (s.markClauseAsGarbage c) c l
  have hE : s.eliminateClause c l = { s.markClauseAsGarbage c with schedule := hp } := hS
  have hsh := markClauseAsGarbage_shape s c
  rw [hE]
  generalize s.markClauseAsGarbage c = M at hsh
  rw [hsh]; rfl

theorem weakLoop_key (lit : Lit) (ws : WVec) : ∀ m p s, ws.size - p = m →
    EBKey (weakenLoop lit false ws p s) = EBKey s := by
  intro m
  induction m with
  | zero => intro p s hm; rw [weakenLoop.eq_1 lit false ws p, dite_eq_right (by omega)]
  | succ m ih =>
    intro p s hm
    have hp : p < ws.size := by omega
    rw [weakenLoop.eq_1 lit false ws p, dite_eq_left hp]
    dsimp only
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    split
    · rw [ih (p + 1) _ (by omega), eliminateBinary_key]
    · split
      · exact ih (p + 1) s (by omega)
      · rw [ih (p + 1) _ (by omega), eliminateClause_key]

/-- `weaken_clauses` is the push-free part with the pushes, followed by the flush of the units. -/
theorem weakenClauses_eq (s : Solver) (L : Lit) :
    s.weakenClausesG L = setE (s.weakenPF L).flushUnitsWhileConnectedG ⟨s.extend.toList ++ s.weakenPushes L⟩ := by
  conv => lhs; rw [← setE_self s]
  unfold weakenClausesG weakenPF weakenPushes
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
    rw [weakenLoop_push (NOT L) _ _ 0 s2 rfl, modifyWatches_setE, flushUnitsWhileConnected_setE]
    congr 1; apply Array.ext'; simp
  · simp only [Bool.not_true, Bool.true_and, Bool.false_eq_true, ite_false]
    rw [weakenLoop_false_setE (NOT L) _ _ 0 s2 rfl]
    split
    · rw [show (setE (weakenLoop (NOT L) false (s2.watchesOf (NOT L)) 0 s2) _).weakenUnit (NOT L) =
          setE (weakenLoop (NOT L) false (s2.watchesOf (NOT L)) 0 s2) _ from pushW_setE _ _ _,
        modifyWatches_setE, flushUnitsWhileConnected_setE]
      have hx : (weakenLoop (NOT L) false (s2.watchesOf (NOT L)) 0 s2).exportLiteral (NOT L) = s2.exportLiteral (NOT L) := by
        have := weakLoop_key (NOT L) (s2.watchesOf (NOT L)) _ 0 s2 rfl
        unfold exportLiteral; rw [show (weakenLoop (NOT L) false (s2.watchesOf (NOT L)) 0 s2).exportMap = s2.exportMap from
          congrArg (·.2.1) this]
      rw [hx]
      congr 1; apply Array.ext'; simp
    · rw [modifyWatches_setE, flushUnitsWhileConnected_setE]
      congr 1; apply Array.ext'; simp


/-! ### The push-free part of `weaken_clauses` -/

theorem DI.recov {S S' : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t)
    (hc : CovP S' (bv t)) : DI Φ S' P conn t := { h with cov := hc }

theorem DI.vs_start {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) {l : Lit}
    (hl : l.toNat < t.watches.size) :
    DI Φ S P conn (VS t l ((t.watchesOf l).data.extract 0 (t.watchesOf l).size)) := by
  have e : (t.watchesOf l).data.extract 0 (t.watchesOf l).size = (t.watchesOf l).data :=
    Array.ext' (by rw [extract_wvec]; simp)
  rw [e]; unfold VS
  rw [show (⟨(t.watchesOf l).data⟩ : WVec) = t.watchesOf l from rfl, modifyWatches_self t l hl]
  exact h

theorem VS_key (s : Solver) (l : Lit) (A : Array UInt32) : EBKey (VS s l A) = EBKey s := rfl

theorem garbage_back {a b : Arena} (hG : GSet a b) {r : Ref} (hr : r ∈ a.chain 0 a.sizeWards)
    (hg : b.garbage r = false) : a.garbage r = false := by
  cases e : a.garbage r
  · rfl
  · rw [(hG.flags hr).2.2 e] at hg; exact hg

/-- The push-free part of `weaken_clauses` keeps the invariant of dense mode (without coverage):
  every clause of the pivot and its negation is removed, the others stay. -/
theorem weakenPF_spec {S : Solver → Prop} {P : Nat} {s : Solver} (h : DI Φ S P true s) {L : Lit}
    (hvL : s.ValidLit L) :
    DI Φ (fun _ => True) P true (s.weakenPF L) ∧ EBKey (s.weakenPF L) = EBKey s ∧
    GSet s.arena (s.weakenPF L).arena ∧ actF (s.weakenPF L).flags = actF s.flags ∧
    fxS (s.weakenPF L).flags = fxS s.flags ∧
    ((s.weakenPF L).watchesOf L).data.toList = [] ∧ ((s.weakenPF L).watchesOf (NOT L)).data.toList = [] ∧
    (∀ r ∈ s.refsL, (s.weakenPF L).arena.garbage r = true → s.arena.garbage r = false →
      L ∈ s.clauseL r ∨ NOT L ∈ s.clauseL r) ∧
    (∀ a b, DBin s a b → a ≠ L → a ≠ NOT L → b ≠ L → b ≠ NOT L → DBin (s.weakenPF L) a b) ∧
    ((weakenLoop L false (s.watchesOf L) 0 s).modifyWatches L (fun _ => WVec.empty)).watchesOf (NOT L) =
      s.watchesOf (NOT L) := by
  have hlay := h.lay
  have hl : L.toNat < s.watches.size := h.watchesSize' hvL
  have hvN : s.ValidLit (NOT L) := by unfold ValidLit at *; rw [IDX_NOT]; exact hvL
  have hlN : (NOT L).toNat < s.watches.size := h.watchesSize' hvN
  have hLN : NOT L ≠ L := NOT_ne' L
  have hv30 : s.vars.toNat < 2 ^ 30 := h.shd.inv.ws.varsBound
  -- the loop over the watches of `L`
  have D0 := (h.forget.recov (S' := fun _ => True) (CovP.of trivial)).vs_start hl
  obtain ⟨D1, F1, G1⟩ := weakLoop_spec _ 0 s rfl D0 rfl hl
  generalize hs1 : weakenLoop L false (s.watchesOf L) 0 s = s1 at D1 F1 G1
  have hl1 : L.toNat < s1.watches.size := by rw [F1.wsize]; exact hl
  have hlN1 : (NOT L).toNat < s1.watches.size := by rw [F1.wsize]; exact hlN
  have hN2 : (VS s1 L #[]).watchesOf (NOT L) = s.watchesOf (NOT L) := by
    rw [VS_watchesOf _ hl1, ite_eq_right hLN, F1.wn]
  have hlay1 : s1.arena.Layout := (F1.gset.layout hlay)
  -- the loop over the watches of `NOT L`
  have hlN2 : (NOT L).toNat < (VS s1 L #[]).watches.size := by unfold VS; rw [modifyWatches_size]; exact hlN1
  have D0' := D1.vs_start hlN2
  obtain ⟨D2, F2, G2⟩ := weakLoop_spec _ 0 (VS s1 L #[]) rfl D0' rfl hlN2
  rw [hN2] at D2 F2 G2
  generalize hs3 : weakenLoop (NOT L) false (s.watchesOf (NOT L)) 0 (VS s1 L #[]) = s3 at D2 F2 G2
  have eW : s.weakenPF L = VS s3 (NOT L) #[] := by
    unfold weakenPF; dsimp only; rw [hs1]
    show (weakenLoop (NOT L) false ((VS s1 L #[]).watchesOf (NOT L)) 0 (VS s1 L #[])).modifyWatches (NOT L) _ = _
    rw [hN2, hs3]; rfl
  rw [eW]
  have hG : GSet s.arena s3.arena := F1.gset.trans' F2.gset hlay
  have hch : s3.refsL = s.refsL := hG.chain hlay
  have hlN3 : (NOT L).toNat < s3.watches.size := by rw [F2.wsize]; exact hlN2
  have hWl : ∀ l, (VS s3 (NOT L) #[]).watchesOf l = if l = NOT L then ⟨#[]⟩ else s3.watchesOf l :=
    fun l => VS_watchesOf _ hlN3 l
  have hV2 : ∀ l, (VS s1 L #[]).watchesOf l = if l = L then ⟨#[]⟩ else s1.watchesOf l :=
    fun l => VS_watchesOf _ hl1 l
  -- large watches of the other literals stay
  have hkeep : ∀ y w, y ≠ L → y ≠ NOT L → w ∈ (s.watchesOf y).data.toList →
      (watchIsBinary w = false ∨ (watchLit w ≠ L ∧ watchLit w ≠ NOT L)) →
      w ∈ ((VS s3 (NOT L) #[]).watchesOf y).data.toList := by
    intro y w e1 e2 hw hc
    rw [hWl, ite_eq_right e2]
    apply F2.wk y w _ (hc.imp id (fun h => h.2))
    rw [hV2, ite_eq_right e1]
    exact F1.wk y w hw (hc.imp id (fun h => h.1))
  refine ⟨?_, by rw [VS_key]; rw [← hs3]; exact (weakLoop_key _ _ _ 0 _ rfl).trans (by rw [VS_key, ← hs1]; exact weakLoop_key _ _ _ 0 s rfl),
    hG, F2.act.trans F1.act, F2.fx.trans F1.fx, ?_, by rw [hWl, ite_eq_left rfl], ?_, ?_, hN2⟩
  · -- the connected clauses
    have hP : P = (VS s3 (NOT L) #[]).propagate := by
      have hk := (VS_key s3 (NOT L) #[]).trans ((show EBKey s3 = EBKey (VS s1 L #[]) by
        rw [← hs3]; exact weakLoop_key _ _ _ 0 _ rfl).trans ((VS_key s1 L #[]).trans
          (show EBKey s1 = EBKey s by rw [← hs1]; exact weakLoop_key _ _ _ 0 s rfl)))
      simp only [EBKey, Prod.mk.injEq] at hk
      rw [hk.2.2.2.2.2.2.2.1]; exact h.pconn rfl
    refine D2.withConn hP (fun r hr hred y hy => ?_)
    have hr' : r ∈ s.refsL := by rw [← hch]; exact hr.1
    have hgs : s.arena.garbage r = false := garbage_back hG hr' hr.2
    have hcl : (VS s3 (NOT L) #[]).clauseL r = s.clauseL r := by
      rw [clauseL_eq_litsL, clauseL_eq_litsL]; exact (hG.size hlay hr').2.2
    have hrd : s.arena.redundant r = false := by rw [← (hG.flags hr').1]; exact hred
    rw [hcl] at hy
    have hw := h.conn rfl r ⟨hr', hgs⟩ hrd y hy
    have hr31 : r.toNat < 2 ^ 31 := ref_lt_of_mem hlay hr'
    by_cases e1 : y = L
    · exfalso
      subst e1
      obtain ⟨k, hk, hkw⟩ := wvec_index hw
      have := G1 k hk (Nat.zero_le _) (by rw [hkw]; exact largeWatch_not_binary r)
      rw [hkw, watchRef_largeWatch r hr31] at this
      have hr1 : r ∈ s1.arena.chain 0 s1.arena.sizeWards := by rw [F1.gset.chain hlay]; exact hr'
      have := (F2.gset.flags hr1).2.2 this
      have h2 : s3.arena.garbage r = false := hr.2
      rw [this] at h2; simp at h2
    · by_cases e2 : y = NOT L
      · exfalso
        subst e2
        obtain ⟨k, hk, hkw⟩ := wvec_index hw
        have := G2 k hk (Nat.zero_le _) (by rw [hkw]; exact largeWatch_not_binary r)
        rw [hkw, watchRef_largeWatch r hr31] at this
        have h2 : s3.arena.garbage r = false := hr.2
        rw [this] at h2; simp at h2
      · exact hkeep y _ e1 e2 hw (Or.inl (largeWatch_not_binary r))
  · rw [show (VS s3 (NOT L) #[]).watchesOf L = s3.watchesOf L by rw [hWl, ite_eq_right (Ne.symm hLN)]]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    have := F2.wb L w hw
    rw [hV2, ite_eq_left rfl] at this
    simp at this
  · intro r hr hg hgs
    have hr1 : r ∈ s1.refsL := by have := F1.gset.chain hlay; unfold refsL at hr ⊢; rw [this]; exact hr
    cases e : s1.arena.garbage r
    · have := F2.gx r hr1 hg e
      have hcl : (VS s1 L #[]).clauseL r = s.clauseL r := by
        rw [clauseL_eq_litsL, clauseL_eq_litsL]; exact (F1.gset.size hlay hr).2.2
      rw [hcl] at this; exact Or.inr this
    · exact Or.inl (F1.gx r hr e hgs)
  · intro a b hab e1 e2 e3 e4
    obtain ⟨w, hw, hwb, hwl⟩ := hab
    refine ⟨w, hkeep a w e1 e2 hw (Or.inr ⟨by rw [hwl]; exact e3, by rw [hwl]; exact e4⟩), hwb, hwl⟩

end Weaken

end Solver
end LeanKissat
