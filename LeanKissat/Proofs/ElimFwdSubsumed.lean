import LeanKissat.Proofs.ElimFwdCase
import LeanKissat.Proofs.ElimG

/-!
# Forward subsumption of one candidate (`forward_subsumed_clause`)

The function is split into its branches (`fscK`, `fscS`, `fscM`, ...), equal to it by definition.
-/

namespace LeanKissat
namespace Solver

section Subsumed
variable {Φ : (Nat → Bool) → Prop}

/-- The strengthened clause of more than three literals. -/
def fscL (s : Solver) (c : Ref) (nb : Array Lit) (remove : Lit) : Bool × Bool × Array Lit × Solver :=
  let size := (s.arena.size c).toNat
  let (newSize, s) := fwdShrinkLoop c remove size 0 0 s
  let a := s.arena
  let a := if !a.shrunken c then (a.setShrunken c true).setLit c (size - 1) INVALID_LIT else a
  let a := ((a.setSize c (UInt32.ofNat newSize)).setSearched c 2).setSubsume c true
  (false, true, nb, { s with arena := a })

/-- The strengthened ternary clause. -/
def fscB (s : Solver) (c : Ref) (nb : Array Lit) (remove : Lit) : Bool × Bool × Array Lit × Solver :=
  let s := { s with arena := s.arena.setGarbage c true }
  let (first, second, s) := fwdPairLoop c remove (s.arena.size c).toNat 0 INVALID_LIT INVALID_LIT s
  let s := (s.watchOther first second).watchOther second first
  let s := DEC! s clauses_irredundant
  let s := INC! s clauses_binary
  (false, true, (nb.push first).push second, s)

/-- The strengthening by removing `remove` (with the flush `fl`). -/
def fscR (fl : Solver → Solver) (c : Ref) (nb : Array Lit) (nonFalse : Nat) (unit remove : Lit) (s : Solver) :
    Bool × Bool × Array Lit × Solver :=
  let s := INC! s strengthened
  if nonFalse == 2 then
    let unit := unit ^^^ remove
    let s := s.learnedUnit unit
    let s := s.markClauseAsGarbage c
    (false, true, nb, fl s)
  else
    let s := s.markRemovedLiteral remove
    if nonFalse > 3 then fscL s c nb remove
    else fscB s c nb remove

/-- After the forward checks. -/
def fscM (fl : Solver → Solver) (c : Ref) (nb : Array Lit) (nonFalse : Nat) (unit : Lit) (q : Bool × Lit × Solver) :
    Bool × Bool × Array Lit × Solver :=
  match q with
  | (subsume, remove, s) =>
    let s := s.unmarkClause c
    if subsume then
      let s := s.markClauseAsGarbage c
      let s := INC! s subsumed
      (true, false, nb, s)
    else if remove != INVALID_LIT then fscR fl c nb nonFalse unit remove s
    else (false, false, nb, s)

/-- After the scan, with a non-false literal. -/
def fscS (fl : Solver → Solver) (s : Solver) (c : Ref) (nb : Array Lit) (nonFalse : Nat) (unit : Lit) : Bool × Bool × Array Lit × Solver :=
  if nonFalse == 0 then
    let s := s.unmarkClause c
    (false, false, nb, { s with inconsistent := true })
  else if nonFalse == 1 then
    let s := s.unmarkClause c
    let s := s.learnedUnit unit
    let s := s.markClauseAsGarbage c
    (false, false, nb, fl s)
  else fscM fl c nb nonFalse unit (s.forwardMarkedClause c)

/-- After the scan. -/
def fscK (fl : Solver → Solver) (s : Solver) (c : Ref) (nb : Array Lit) (p : ByteArray × Option (Nat × Lit)) : Bool × Bool × Array Lit × Solver :=
  match p with
  | (marks, r) =>
    let s := ({ s with marks := marks } : Solver)
    match r with
    | none =>
      let s := s.unmarkClause c
      (false, false, nb, s.markClauseAsGarbage c)
    | some (nonFalse, unit) => fscS fl s c nb nonFalse unit

theorem fsc_eq (s : Solver) (c : Ref) (nb : Array Lit) :
    s.forwardSubsumedClauseG c nb =
      fscK flushUnitsWhileConnectedG s c nb (({ s with marks := ByteArray.empty } : Solver).fwdMarkScan c 0 s.marks 0 INVALID_LIT) := by
  rfl

/-! ### The outcome -/

/-- The outcome of `forward_subsumed_clause` on the candidate `c` from `s`. -/
structure FSOut (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat) (s : Solver) (c : Ref)
    (R : Bool × Bool × Array Lit × Solver) : Prop where
  unsat : R.2.2.2.inconsistent = true → ¬ ∃ β, Φ β
  di : R.2.2.2.inconsistent = false → DI Φ S P false R.2.2.2
  fr : R.2.2.2.inconsistent = false → CFr c s R.2.2.2

theorem fsout_of {S : Solver → Prop} {P : Nat} {s t : Solver} {c : Ref} (h : DI Φ S P false t) (hf : CFr c s t)
    (b1 b2 : Bool) (nb : Array Lit) : FSOut Φ S P s c (b1, b2, nb, t) :=
  ⟨fun e => by have := h.incons; simp only at e; rw [this] at e; simp at e, fun _ => h, fun _ => hf⟩

theorem mem_NF {s : Solver} (hc : s.Core) {c : Ref} {y : Lit} :
    y ∈ s.NFt c (s.arena.size c).toNat ↔ y ∈ s.clauseL c ∧ ¬ s.IsFalse y := by
  unfold NFt
  rw [List.take_of_length_le (by rw [clauseL_length]; exact Nat.le_refl _), List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun hf => by rw [(vNeg_value hc y).mpr hf] at h2; simp at h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    cases e : vNeg (s.value y)
    · rfl
    · exact absurd ((vNeg_value hc y).mp e) h2

/-- Flushing a state with the invariant. -/
theorem fsout_flush {S : Solver → Prop} {P : Nat} {s : Solver} {c : Ref} {nb : Array Lit} (b1 b2 : Bool) (t : Solver)
    (D2 : DI Φ S P false t) (F2 : CFr c s t) (hc2 : c ∈ t.refsL) :
    FSOut Φ S P s c (b1, b2, nb, t.flushUnitsWhileConnectedG) := by
  have F3 := F2.trans (cfr_flush D2 hc2)
  obtain ⟨FL, FU⟩ := flushUnits_spec D2
  refine ⟨fun e => FU e, fun e => ?_, fun _ => F3⟩
  obtain ⟨⟨P', DF, hP⟩, -, -⟩ := FL e
  rw [hP rfl] at DF; exact DF

/-- Learning the unit `u` of the candidate `c`, removing `c` and flushing (with `fl`). -/
theorem fsc_unit {S : Solver → Prop} {P : Nat} {s t : Solver} {c : Ref} {fl : Solver → Solver} {nb : Array Lit}
    {Out : Bool × Bool × Array Lit × Solver → Prop}
    (hF : ∀ (b1 b2 : Bool) (t' : Solver), DI Φ S P false t' → CFr c s t' → c ∈ t'.refsL → Out (b1, b2, nb, fl t'))
    (D : DI Φ S P false t) (hf : CFr c s t)
    (hc : t.LiveRef c) {u : Lit} (hu : u ∈ t.clauseL c) (hun : ¬ t.IsTrue u ∧ ¬ t.IsFalse u)
    (hnv : nvF t.flags t.asg (IDX u).toNat = false) (himp : Implied Φ [u]) (b1 b2 : Bool) :
    Out (b1, b2, nb, fl ((t.learnedUnit u).markClauseAsGarbage c)) := by
  have hvu : t.ValidLit u := (D.live c hc).2.2 u hu
  have D1 := D.unit hvu hun hnv himp
  obtain ⟨f1, -, -, -⟩ := learnedUnit_fields t u
  have hc1 : c ∈ (t.learnedUnit u).refsL := by unfold refsL; rw [f1]; exact hc.1
  have hsat : ∃ y ∈ (t.learnedUnit u).clauseL c, (t.learnedUnit u).IsTrue y :=
    ⟨u, by unfold clauseL; rw [f1]; exact hu, (learnedUnit_isTrue D.core hvu u).mpr (Or.inl rfl)⟩
  have D2 := D1.garbageSat hc1 hsat
  have F1 : CFr c s (t.learnedUnit u) := hf.trans (cfr_unit D.lay hc.1 u)
  have F2 : CFr c s ((t.learnedUnit u).markClauseAsGarbage c) := F1.trans (cfr_mcg D1.lay hc1 hc1 (Or.inl rfl))
  have hc2 : c ∈ ((t.learnedUnit u).markClauseAsGarbage c).refsL := by
    rw [(cfr_mcg (c := c) D1.lay hc1 hc1 (Or.inl rfl)).refs]; exact hc1
  exact hF b1 b2 _ D2 F2 hc2

/-! ### Strengthening a clause of more than three literals in place -/

theorem fscL_eq (t : Solver) (c : Ref) (nb : Array Lit) (remove : Lit) :
    fscL t c nb remove = (false, true, nb, { (fwdShrinkLoop c remove (t.arena.size c).toNat 0 0 t).2 with
      arena := fwdHdr (fwdShrinkLoop c remove (t.arena.size c).toNat 0 0 t).2.arena c (t.arena.size c).toNat
        (fwdShrinkLoop c remove (t.arena.size c).toNat 0 0 t).1 }) := rfl

theorem fscL_spec {S : Solver → Prop} {P : Nat} {s t : Solver} {c : Ref} (D : DI Φ S P false t) (hf : CFr c s t)
    (hc : t.LiveRef c) (hcr : t.arena.redundant c = false) (hcw : ¬ Watched t c) {remove : Lit}
    (h3 : 3 ≤ (t.KFw c remove (t.arena.size c).toNat).length)
    (hlt : (t.KFw c remove (t.arena.size c).toNat).length < (t.arena.size c).toNat)
    (himp : Implied Φ (t.KFw c remove (t.arena.size c).toNat)) (nb : Array Lit) :
    FSOut Φ S P s c (fscL t c nb remove) := by
  have hlay := D.lay
  have hb := hlay.mem_bounds hc.1
  have hm4 := hlay.mult4
  have hfe := Arena.fits_ext t.arena c
  have hfit : Arena.litPos c 0 + (t.arena.size c).toNat ≤ t.arena.words.size := by
    unfold Arena.litPos Arena.base; omega
  have SL := fwdShrinkLoop_spec t c remove (t.arena.size c).toNat rfl hfit 0 0 t (Nat.zero_le _)
    ⟨⟨t.arena, t.flags, t.stats, rfl, rfl, rfl⟩, rfl, rfl, fun _ _ => rfl, fun k hk => absurd hk (by omega)⟩
  rw [fscL_eq]
  generalize fwdShrinkLoop c remove (t.arena.size c).toNat 0 0 t = R at SL ⊢
  obtain ⟨newSize, s1⟩ := R
  obtain ⟨⟨A, F, st, hs1, hfa, hfx⟩, hlen, hws, hout, hkept⟩ := SL
  dsimp only at hlen hws hout hkept hs1 ⊢
  subst hlen hs1
  -- the literals of `K`
  have hKsub : ∀ y ∈ t.KFw c remove (t.arena.size c).toNat, y ∈ t.clauseL c := fun y hy => by
    unfold KFw at hy; exact List.mem_of_mem_take (List.mem_filter.mp hy).1
  have hKnf : ∀ y ∈ t.KFw c remove (t.arena.size c).toNat, ¬ t.IsFalse y := fun y hy hfy => by
    unfold KFw at hy
    have := (List.mem_filter.mp hy).2
    rw [(vNeg_value D.core y).mpr hfy] at this; simp at this
  have hKnd : (t.KFw c remove (t.arena.size c).toNat).Nodup := by
    unfold KFw
    exact ((D.live c hc).2.1.sublist (List.take_sublist _ _)).filter _
  have hvalid : ∀ k, k < (t.arena.size c).toNat → t.arena.lit c k ≠ INVALID_LIT := fun k hk =>
    validLit_ne_invalid D.shd.inv.ws.varsBound ((D.live c hc).2.2 _ (lit_mem_clauseL' hk))
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := fwdHdr_spec hlay hc.1 rfl hlt hws hout hkept hvalid
  generalize fwdHdr A c (t.arena.size c).toNat (t.KFw c remove (t.arena.size c).toNat).length = X at H1 H2 H3 H4 H5 H6 H7 ⊢
  have DR := (D.replaceC hc hcr hcw H1 H2 H3 (by rw [H4]; exact hc.2) (by rw [H5]; exact hcr) H7 H6 h3 hKnd hKsub himp
    hKnf).1
  have FR := cfr_replace (c := c) (s := t) H2 H3 H5
  have D' := DR.flagsStats F st (by rw [hfa]) (by rw [hfx])
  have hcF : c ∈ ({ t with arena := X } : Solver).refsL := by unfold refsL; rw [H2]; exact hc.1
  have F' := hf.trans (FR.trans (cfr_fs (s := { t with arena := X }) H1 hcF F st))
  exact fsout_of D' F' false true nb

/-! ### Strengthening a ternary clause to a binary clause -/

/-- The statistics updates at the end of `fscB`. -/
def fbS (w : Solver) : Solver :=
  INC! (DEC! w clauses_irredundant) clauses_binary

theorem fscB_eq (t : Solver) (c : Ref) (nb : Array Lit) (remove : Lit) :
    fscB t c nb remove =
      (fun r : Lit × Lit × Solver => (false, true, (nb.push r.1).push r.2.1, fbS (r.2.2.watchBinary r.1 r.2.1)))
        (fwdPairLoop c remove ((t.arena.setGarbage c true).size c).toNat 0 INVALID_LIT INVALID_LIT
          { t with arena := t.arena.setGarbage c true }) := by
  unfold fscB fbS
  dsimp only
  generalize fwdPairLoop c remove ((t.arena.setGarbage c true).size c).toNat 0 INVALID_LIT INVALID_LIT
    { t with arena := t.arena.setGarbage c true } = r
  obtain ⟨a, b, w⟩ := r
  rfl

theorem KFw_congr {s t : Solver} {c : Ref} (h : t.clauseL c = s.clauseL c) (ha : t.asg = s.asg) (remove : Lit)
    (i : Nat) : t.KFw c remove i = s.KFw c remove i := by
  unfold KFw; rw [h]
  congr 1; funext y; unfold value; rw [ha]

theorem fscB_spec {S : Solver → Prop} {P : Nat} {s t : Solver} {c : Ref} (D : DI Φ S P false t) (hf : CFr c s t)
    (hc : t.LiveRef c) (hcr : t.arena.redundant c = false) {remove a b : Lit} (hK : t.KFw c remove (t.arena.size c).toNat = [a, b])
    (himp : Implied Φ [a, b]) (nb : Array Lit) :
    FSOut Φ S P s c (fscB t c nb remove) := by
  have hlay := D.lay
  have hcore := D.core
  obtain ⟨G, -, hoth⟩ := setGarbage_gset hlay hc.1
  have hsz := G.size hlay hc.1
  -- the state with `c` garbage
  generalize ht1 : ({ t with arena := t.arena.setGarbage c true } : Solver) = t1
  have ht1a : t1.arena = t.arena.setGarbage c true := by rw [← ht1]
  have hcl1 : t1.clauseL c = t.clauseL c := by rw [clauseL_eq_litsL, clauseL_eq_litsL, ht1a]; exact hsz.2.2
  have hK1 : t1.KFw c remove (t1.arena.size c).toNat = [a, b] := by
    rw [KFw_congr hcl1 (by rw [← ht1]), ht1a, hsz.1]; exact hK
  rw [fscB_eq, ht1]
  -- the facts on `a` and `b`
  have hmem : ∀ y, y ∈ [a, b] → y ∈ t.clauseL c ∧ ¬ t.IsFalse y := by
    intro y hy
    rw [← hK] at hy; unfold KFw at hy
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hy
    refine ⟨List.mem_of_mem_take h1, fun hfy => ?_⟩
    rw [(vNeg_value hcore y).mpr hfy] at h2; simp at h2
  have hnd : [a, b].Nodup := by
    rw [← hK]; unfold KFw
    exact ((D.live c hc).2.1.sublist (List.take_sublist _ _)).filter _
  have hab : a ≠ b := by intro e; subst e; simp at hnd
  obtain ⟨ha1, ha2⟩ := hmem a (by simp)
  obtain ⟨hb1, hb2⟩ := hmem b (by simp)
  have hnt : b ≠ NOT a := fun e => D.taut c hc a ha1 (by rw [← e]; exact hb1)
  have hvalid : ∀ k, k < (t1.arena.size c).toNat → t1.arena.lit c k ≠ INVALID_LIT := by
    intro k hk
    have e : t1.arena.lit c k = t.arena.lit c k :=
      lit_of_clauseL (by rw [ht1a]; exact hsz.1) hcl1 (by rw [ht1a, hsz.1] at hk; exact hk)
    rw [e]
    exact validLit_ne_invalid D.shd.inv.ws.varsBound ((D.live c hc).2.2 _
      (lit_mem_clauseL' (by rw [ht1a, hsz.1] at hk; exact hk)))
  have PL := fwdPairLoop_spec t1 c remove (t1.arena.size c).toNat rfl hvalid 0 INVALID_LIT INVALID_LIT t1
    (Nat.zero_le _) ⟨⟨t1.flags, t1.stats, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
      fun x e => by unfold KFw at e; simp at e, fun x y e => by unfold KFw at e; simp at e⟩
  rw [ht1a] at PL
  rw [← ht1a] at PL ⊢
  generalize fwdPairLoop c remove (t1.arena.size c).toNat 0 INVALID_LIT INVALID_LIT t1 = R at PL ⊢
  obtain ⟨first, second, s5⟩ := R
  obtain ⟨⟨F, st, hs5, hfa, hfx⟩, -, -, p2⟩ := PL
  obtain ⟨e1, e2⟩ := p2 a b hK1
  dsimp only at e1 e2 hs5 ⊢
  rw [e1, e2]
  subst hs5
  -- the invariant without coverage
  have Dm := DI.garbage (D.recov (S' := fun _ => True) (CovP.of trivial)) hc.1 (CovP.of trivial)
  obtain ⟨-, m2, m3, m4⟩ := markClauseAsGarbage_lf t c
  have e1 : t1 = { t.markClauseAsGarbage c with flags := t.flags, stats := t.stats } := by
    rw [← ht1, markClauseAsGarbage_shape t c]
  have D1 : DI Φ (fun _ => True) P false t1 := by
    rw [e1]; exact Dm.flagsStats t.flags t.stats m4.symm (markClauseAsGarbage_fxS t c).symm
  have ht1f : t1.flags = t.flags := by rw [← ht1]
  have ht1w : t1.watches = t.watches := by rw [← ht1]
  have ht1s : t1.asg = t.asg := by rw [← ht1]
  have ht1v : t1.vars = t.vars := by rw [← ht1]
  have D2 := D1.flagsStats F st hfa hfx
  generalize hu : ({ t1 with flags := F, stats := st } : Solver) = u at D2 ⊢
  have huf : u.flags = F := by rw [← hu]
  have hus : u.asg = t.asg := by rw [← hu, ht1s]
  have huv : u.vars = t.vars := by rw [← hu, ht1v]
  have huw : u.watches = t.watches := by rw [← hu, ht1w]
  have hua : u.arena = t.arena.setGarbage c true := by rw [← hu, ht1a]
  have hva : u.ValidLit a := by unfold ValidLit; rw [huv]; exact (D.live c hc).2.2 a ha1
  have hvb : u.ValidLit b := by unfold ValidLit; rw [huv]; exact (D.live c hc).2.2 b hb1
  have hnva : nvF u.flags u.asg (IDX a).toNat = false := by
    unfold nvF; rw [huf, hus, hfa, ht1f]; exact D.act c hc hcr a ha1
  have hnvb : nvF u.flags u.asg (IDX b).toNat = false := by
    unfold nvF; rw [huf, hus, hfa, ht1f]; exact D.act c hc hcr b hb1
  have hfa' : ¬ u.IsFalse a := by unfold IsFalse; rw [hus]; exact ha2
  have hfb' : ¬ u.IsFalse b := by unfold IsFalse; rw [hus]; exact hb2
  obtain ⟨D3, hsh3, hbin3, -⟩ := D2.watchBin hva hvb hab hnt himp hfa' hfb' hnva hnvb
  generalize hw : u.watchBinary a b = w at D3 hsh3 hbin3 ⊢
  have D4 : DI Φ (fun _ => True) P false (fbS w) := by
    unfold fbS
    exact (D3.flagsStats w.flags _ rfl rfl).flagsStats _ _ rfl rfl
  have hfw : (fbS w).watches = w.watches := rfl
  have hfa2 : (fbS w).arena = t.arena.setGarbage c true := by
    show w.arena = _; rw [hsh3]; exact hua
  have hfs2 : (fbS w).asg = t.asg := by show w.asg = _; rw [hsh3]; exact hus
  -- the coverage
  have hTR : TRel (bv t) (bv (fbS w)) := by
    have hch : (t.arena.setGarbage c true).chain 0 (t.arena.setGarbage c true).sizeWards =
        t.arena.chain 0 t.arena.sizeWards := G.chain hlay
    refine TRel.of_tau (fun τ hτ => ⟨hτ.neg, fun d hd => ?_, fun y hy => hτ.roots y (by
        unfold RootTrue IsTrue lvl at hy ⊢; show _ ∧ _; rw [show (bv (fbS w)).asg = t.asg from hfs2]; exact hy)⟩)
      (by show (fbS w).importLit = t.importLit; rw [show (fbS w).importLit = w.importLit from rfl, hsh3, ← hu, ← ht1])
      (by show (fbS w).importBits = t.importBits; rw [show (fbS w).importBits = w.importBits from rfl, hsh3, ← hu, ← ht1])
      (by show (fbS w).extend = t.extend; rw [show (fbS w).extend = w.extend from rfl, hsh3, ← hu, ← ht1])
    have hDB : ∀ x y, DBin t x y → (bv (fbS w)).BinWatched x y := by
      intro x y hxy
      apply (bv_bin (fbS w) x y).mpr
      show DBin w x y
      rw [hbin3]; left
      unfold DBin watchesOf at hxy ⊢; rw [huw]; exact hxy
    rcases hd with ⟨x, hx, hred, rfl⟩ | ⟨x, y, hxy, rfl⟩
    · by_cases e : x = c
      · subst e
        have hab' : (bv (fbS w)).BinWatched a b := by
          apply (bv_bin (fbS w) a b).mpr
          show DBin w a b
          rw [hbin3]; right; left; exact ⟨rfl, rfl⟩
        obtain ⟨y, hy, hyt⟩ := hτ.irr [a, b] (Or.inr ⟨a, b, hab', rfl⟩)
        refine ⟨y, ?_, hyt⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact ha1
        · exact hb1
      · have hx' : (bv (fbS w)).LiveRef x := by
          refine ⟨by show x ∈ (fbS w).arena.chain 0 (fbS w).arena.sizeWards; rw [hfa2, hch]; exact hx.1, ?_⟩
          show (fbS w).arena.garbage x = false
          rw [hfa2, garbage_of_word0 (hoth x hx.1 e)]; exact hx.2
        have hcl : (bv (fbS w)).clauseL x = t.clauseL x := by
          show (fbS w).clauseL x = _; rw [clauseL_eq_litsL, clauseL_eq_litsL, hfa2]; exact (G.size hlay hx.1).2.2
        have := hτ.irr ((bv (fbS w)).clauseL x) (Or.inl ⟨x, hx', by
          show (fbS w).arena.redundant x = false; rw [hfa2, (G.flags hx.1).1]; exact hred, rfl⟩)
        rw [hcl] at this; exact this
    · exact hτ.irr [x, y] (Or.inr ⟨x, y, hDB x y ((bv_bin t x y).mp hxy), rfl⟩)
  -- the frame
  have hcu : c ∈ u.refsL := by unfold refsL; rw [hua, G.chain hlay]; exact hc.1
  have F1 : CFr c s t1 := by rw [← ht1]; exact hf.trans (cfr_setGarbage hlay hc.1)
  have F2 : CFr c s u := by
    rw [← hu]
    exact F1.trans (cfr_fs D1.lay (by unfold refsL; rw [ht1a, G.chain hlay]; exact hc.1) F st)
  have hws : u.watches.size = t.watches.size := by rw [huw]
  have hv30 : t.vars.toNat < 2 ^ 30 := D.shd.inv.ws.varsBound
  have hva31 : a.toNat < 2 ^ 31 := by
    have := validLit_lt hva; rw [huv] at this; omega
  have hvb31 : b.toNat < 2 ^ 31 := by
    have := validLit_lt hvb; rw [huv] at this; omega
  have hal : a.toNat < u.watches.size := by have := validLit_lt hva; have := D2.watchesSize; omega
  have hbl : b.toNat < u.watches.size := by have := validLit_lt hvb; have := D2.watchesSize; omega
  have F3 : CFr c s w := by rw [← hw]; exact F2.trans (cfr_watchBin hal hbl hab hva31 hvb31)
  have hcw : c ∈ w.refsL := by unfold refsL; rw [hsh3]; exact hcu
  have F4 : CFr c s (fbS w) := by
    have h1 := F3.trans (cfr_fs D3.lay hcw w.flags (w.stats.sub Counters.idx_clauses_irredundant 1))
    have h2 := h1.trans (cfr_fs (DI.lay (D3.flagsStats w.flags (w.stats.sub Counters.idx_clauses_irredundant 1) rfl rfl))
      hcw w.flags ((w.stats.sub Counters.idx_clauses_irredundant 1).add Counters.idx_clauses_binary 1))
    exact h2
  exact fsout_of (D4.recov (D.cov.trans hTR)) F4 false true _

/-! ### Strengthening -/

theorem xor_other (x z r : Lit) (hr : r = x ∨ r = z) : (x ^^^ z) ^^^ r = if r = x then z else x := by
  by_cases e : r = x
  · rw [ite_eq_left e, e]; bv_k
  · rw [ite_eq_right e]; rcases hr with h | h
    · exact absurd h e
    · rw [h]; bv_k

theorem NF_nodup {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} (D : DI Φ S P conn s) {c : Ref}
    (hc : s.LiveRef c) : (s.NFt c (s.arena.size c).toNat).Nodup := by
  unfold NFt; exact ((D.live c hc).2.1.sublist (List.take_sublist _ _)).filter _

theorem fscR_spec {S : Solver → Prop} {P : Nat} {s s3 : Solver} {c : Ref} {fl : Solver → Solver} {nb : Array Lit} {Out : Bool × Bool × Array Lit × Solver → Prop}
    (hO : ∀ R, FSOut Φ S P s c R → Out R)
    (hF : ∀ (b1 b2 : Bool) (t' : Solver), DI Φ S P false t' → CFr c s t' → c ∈ t'.refsL → Out (b1, b2, nb, fl t'))
    (D : DI Φ S P false s) (hc : s.LiveRef c)
    (D3 : DI Φ S P false s3) (F3 : CFr c s s3) (hc3 : s3.LiveRef c) (hcr3 : s3.arena.redundant c = false)
    (hcw3 : ¬ Watched s3 c) (hcl3 : s3.clauseL c = s.clauseL c) (hsz3 : s3.arena.size c = s.arena.size c)
    (hs3a : s3.asg = s.asg) (hnotrue : ∀ y ∈ s.clauseL c, ¬ s.IsTrue y)
    {rem : Lit} (hrem : rem ∈ s.NFt c (s.arena.size c).toNat) {Dw : List Lit} (hDw : FInW s3 c Dw)
    (hnr : NOT rem ∈ Dw) (hy : ∀ y ∈ Dw, y = NOT rem ∨ y ∈ s.NFt c (s.arena.size c).toNat ∨ s.IsFalse y)
    (h2 : 2 ≤ (s.NFt c (s.arena.size c).toNat).length) :
    Out (fscR fl c nb (s.NFt c (s.arena.size c).toNat).length (xorF (s.NFt c (s.arena.size c).toNat)) rem s3) := by
  have hcore := D.core
  have hnd := NF_nodup D hc
  have hmemNF : ∀ y, y ∈ s.NFt c (s.arena.size c).toNat ↔ y ∈ s.clauseL c ∧ ¬ s.IsFalse y := fun y => mem_NF hcore
  have hNFle : (s.NFt c (s.arena.size c).toNat).length ≤ (s.arena.size c).toNat := by
    unfold NFt; exact Nat.le_trans (List.length_filter_le _ _) (List.length_take_le _ _)
  generalize hNF : s.NFt c (s.arena.size c).toNat = NF at hrem hy h2 hnd hmemNF hNFle ⊢
  have hntD : NoTaut Dw := FInW.noTaut D3 hDw
  have himpD : Implied Φ Dw := D3.implied_finw hDw
  have hDr : ∀ y ∈ Dw, y = NOT rem ∨ (y ∈ NF ∧ y ≠ rem) ∨ s.IsFalse y := by
    intro y hyD
    rcases hy y hyD with h | h | h
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨h, fun e => ?_⟩)
      subst e; exact hntD y hyD hnr
    · exact Or.inr (Or.inr h)
  unfold fscR
  -- counting the statistics
  have D4 := D3.flagsStats s3.flags (s3.stats.add Counters.idx_strengthened 1) rfl rfl
  have F4 := F3.trans (cfr_fs D3.lay hc3.1 s3.flags (s3.stats.add Counters.idx_strengthened 1))
  generalize hs4 : ({ s3 with stats := s3.stats.add Counters.idx_strengthened 1 } : Solver) = s4 at D4 F4 ⊢
  have hc4 : s4.LiveRef c := by rw [← hs4]; exact hc3
  have hcr4 : s4.arena.redundant c = false := by rw [← hs4]; exact hcr3
  have hcw4 : ¬ Watched s4 c := by rw [← hs4]; exact hcw3
  have hcl4 : s4.clauseL c = s.clauseL c := by rw [← hs4]; exact hcl3
  have hsz4 : s4.arena.size c = s.arena.size c := by rw [← hs4]; exact hsz3
  have hs4a : s4.asg = s.asg := by rw [← hs4]; exact hs3a
  have hT4 : ∀ y, s4.IsTrue y ↔ s.IsTrue y := fun y => by unfold IsTrue; rw [hs4a]
  have hF4 : ∀ y, s4.IsFalse y ↔ s.IsFalse y := fun y => by unfold IsFalse; rw [hs4a]
  split
  · -- two non-false literals: the other one is a unit
    rename_i hl2
    have hl2' : NF.length = 2 := by simpa using hl2
    obtain ⟨x, z, rfl⟩ : ∃ x z, NF = [x, z] := by
      match NF, hl2' with
      | [x, z], _ => exact ⟨x, z, rfl⟩
    have hrxz : rem = x ∨ rem = z := by simpa using hrem
    have hxz : x ≠ z := by intro e; subst e; simp at hnd
    rw [show xorF [x, z] = x ^^^ z from rfl, xor_other x z rem hrxz]
    generalize hoth : (if rem = x then z else x) = other
    have hother : other ∈ [x, z] ∧ other ≠ rem := by
      rw [← hoth]; split
      · rename_i e; subst e; exact ⟨by simp, Ne.symm hxz⟩
      · rename_i e; refine ⟨by simp, fun e' => ?_⟩
        rcases hrxz with h | h
        · exact e h
        · exact hxz (e'.trans h)
    obtain ⟨ho1, ho2⟩ := (hmemNF other).mp hother.1
    have himp : Implied Φ [other] := by
      refine D.implied_res (D.db c hc) himpD (r := rem) (fun y hyc => ?_) (fun y hyD => ?_)
      · by_cases hfy : s.IsFalse y
        · exact Or.inr (Or.inr hfy)
        · have : y ∈ [x, z] := (hmemNF y).mpr ⟨hyc, hfy⟩
          by_cases e : y = rem
          · exact Or.inl e
          · refine Or.inr (Or.inl ?_)
            rw [← hoth]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
            split
            · rename_i e'; rcases this with h | h
              · exact absurd (h.trans e'.symm) e
              · exact h
            · rename_i e'; rcases this with h | h
              · exact h
              · rcases hrxz with h' | h'
                · exact absurd h' e'
                · exact absurd (h.trans h'.symm) e
      · rcases hDr y hyD with h | ⟨h1, h2⟩ | h
        · exact Or.inl h
        · refine Or.inr (Or.inl ?_)
          rw [← hoth]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 ⊢
          split
          · rename_i e'; rcases h1 with h | h
            · exact absurd (h.trans e'.symm) h2
            · exact h
          · rename_i e'; rcases h1 with h | h
            · exact h
            · rcases hrxz with h' | h'
              · exact absurd h' e'
              · exact absurd (h.trans h'.symm) h2
        · exact Or.inr (Or.inr h)
    exact fsc_unit hF D4 F4 hc4 (by rw [hcl4]; exact ho1)
      ⟨fun ht => hnotrue other ho1 ((hT4 other).mp ht), fun hf => ho2 ((hF4 other).mp hf)⟩
      (D4.act c hc4 hcr4 other (by rw [hcl4]; exact ho1)) himp false true
  · rename_i hl2
    obtain ⟨F, st, e5, ha5, hx5⟩ := markRemovedLiteral_fs s4 rem
    have D5 := D4.flagsStats F st ha5 hx5
    have F5 := F4.trans (cfr_fs D4.lay hc4.1 F st)
    dsimp only
    rw [e5]
    generalize hs5 : ({ s4 with flags := F, stats := st } : Solver) = s5 at D5 F5 ⊢
    have hc5 : s5.LiveRef c := by rw [← hs5]; exact hc4
    have hcr5 : s5.arena.redundant c = false := by rw [← hs5]; exact hcr4
    have hcw5 : ¬ Watched s5 c := by rw [← hs5]; exact hcw4
    have hcl5 : s5.clauseL c = s.clauseL c := by rw [← hs5]; exact hcl4
    have hsz5 : s5.arena.size c = s.arena.size c := by rw [← hs5]; exact hsz4
    have hs5a : s5.asg = s.asg := by rw [← hs5]; exact hs4a
    have hK : s5.KFw c rem (s5.arena.size c).toNat = NF.filter (fun y => y != rem) := by
      rw [KFw_congr hcl5 hs5a, hsz5, KFw_eq, hNF]
    have hKlen : (NF.filter (fun y => y != rem)).length = NF.length - 1 := by
      rw [← List.Nodup.erase_eq_filter hnd rem, List.length_erase_of_mem hrem]
    have hKmem : ∀ y, y ∈ NF.filter (fun y => y != rem) ↔ y ∈ NF ∧ y ≠ rem := fun y => by
      simp [List.mem_filter]
    have himpK : Implied Φ (NF.filter (fun y => y != rem)) := by
      refine D.implied_res (D.db c hc) himpD (r := rem) (fun y hyc => ?_) (fun y hyD => ?_)
      · by_cases hfy : s.IsFalse y
        · exact Or.inr (Or.inr hfy)
        · by_cases e : y = rem
          · exact Or.inl e
          · exact Or.inr (Or.inl ((hKmem y).mpr ⟨(hmemNF y).mpr ⟨hyc, hfy⟩, e⟩))
      · rcases hDr y hyD with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ((hKmem y).mpr h))
        · exact Or.inr (Or.inr h)
    split
    · rename_i hl3
      exact hO _ (fscL_spec D5 F5 hc5 hcr5 hcw5 (by rw [hK, hKlen]; omega) (by rw [hK, hKlen, hsz5]; omega)
        (by rw [hK]; exact himpK) nb)
    · rename_i hl3
      have hl : (NF.filter (fun y => y != rem)).length = 2 := by
        rw [hKlen]; simp at hl2 hl3; omega
      obtain ⟨a, b, hab⟩ : ∃ a b, NF.filter (fun y => y != rem) = [a, b] := by
        generalize NF.filter (fun y => y != rem) = L at hl
        match L, hl with
        | [a, b], _ => exact ⟨a, b, rfl⟩
      rw [hab] at himpK
      exact hO _ (fscB_spec D5 F5 hc5 hcr5 (by rw [hK, hab]) himpK nb)

/-! ### After the forward checks -/

theorem mk_NF {M m0 : ByteArray} {NF : List Lit} (hM : ∀ j, M.get! j = if j ∈ NF.map UInt32.toNat then 1 else m0.get! j)
    (hz : ∀ j, m0.get! j = 0) (y : Lit) : Mk M y ↔ y ∈ NF := by
  unfold Mk
  rw [hM]
  constructor
  · intro h
    split at h
    · rename_i hj
      obtain ⟨z, hz', e⟩ := List.mem_map.mp hj
      rw [← UInt32.toNat_inj.mp e]; exact hz'
    · exact absurd (hz _) h
  · intro h
    rw [ite_eq_left (List.mem_map_of_mem h)]; decide

theorem fscM_spec {S : Solver → Prop} {P : Nat} {s : Solver} {c : Ref} {fl : Solver → Solver} {nb : Array Lit} {Out : Bool × Bool × Array Lit × Solver → Prop}
    (hO : ∀ R, FSOut Φ S P s c R → Out R)
    (hF : ∀ (b1 b2 : Bool) (t' : Solver), DI Φ S P false t' → CFr c s t' → c ∈ t'.refsL → Out (b1, b2, nb, fl t'))
    (D : DI Φ S P false s) (hc : s.LiveRef c)
    (hcr : s.arena.redundant c = false) (hcw : ¬ Watched s c) (hm0 : ∀ j, s.marks.get! j = 0) {M : ByteArray} (hMsz : M.size = s.marks.size)
    (hM : ∀ j, M.get! j = if j ∈ (s.NFt c (s.arena.size c).toNat).map UInt32.toNat then 1 else s.marks.get! j)
    (hnotrue : ∀ y ∈ s.clauseL c, ¬ s.IsTrue y) (h2 : 2 ≤ (s.NFt c (s.arena.size c).toNat).length)
    {q : Bool × Lit × Solver} (hq : FMOut Φ S P { s with marks := M } c q) :
    Out (fscM fl c nb (s.NFt c (s.arena.size c).toNat).length (xorF (s.NFt c (s.arena.size c).toNat)) q) := by
  have hcore := D.core
  have mkNF := mk_NF hM hm0
  have hNFc : ∀ y ∈ s.NFt c (s.arena.size c).toNat, y ∈ s.clauseL c := fun y hy => ((mem_NF hcore).mp hy).1
  obtain ⟨sub, rem, s2⟩ := q
  obtain ⟨D2, F12, hsub, hstr⟩ := hq
  dsimp only at D2 F12 hsub hstr
  have hlay1 : ({ s with marks := M } : Solver).arena.Layout := D.lay
  obtain ⟨k0, k1, k2, k3⟩ := F12.keep hlay1 hc.1 hcw
  have hm2 : s2.marks = M := F12.marks
  have hU : s2.unmarkClause c = { s2 with marks := s.marks } := by
    refine unmark_eq hm0 (by rw [hm2, hMsz]) (fun j hj => ?_)
    rw [hm2, hM j] at hj
    split at hj
    · rename_i hjm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hjm
      exact List.mem_map_of_mem (by rw [k2]; exact hNFc y hy)
    · exact absurd rfl hj
  unfold fscM
  dsimp only
  rw [hU]
  have D3 := D2.marks s.marks (by rw [hm2, hMsz])
  have F3 := cfr_remark (cfr_fwd hlay1 hc.1 F12)
  generalize hs3 : ({ s2 with marks := s.marks } : Solver) = s3 at D3 F3 ⊢
  have hs3w : s3.watches = s2.watches := by rw [← hs3]
  have hc3 : s3.LiveRef c := by
    refine ⟨by rw [← hs3]; exact k3, ?_⟩
    rw [← hs3]; show s2.arena.garbage c = false; rw [garbage_of_word0 k0]; exact hc.2
  have hcr3 : s3.arena.redundant c = false := by
    rw [← hs3]; show s2.arena.redundant c = false; unfold Arena.redundant; rw [Arena.flag_eq_of_word0 k0]
    exact hcr
  have hcw3 : ¬ Watched s3 c := fun ⟨l, w, hw, hb, e⟩ =>
    hcw ((show Watched s2 c from ⟨l, w, by unfold watchesOf at hw ⊢; rw [← hs3w]; exact hw, hb, e⟩).of_sub F12.subw)
  have hcl3 : s3.clauseL c = s.clauseL c := by rw [← hs3]; exact k2
  have hsz3 : s3.arena.size c = s.arena.size c := by rw [← hs3]; exact k1
  have hs3a : s3.asg = s.asg := by rw [← hs3]; exact F12.asg
  have hF3 : ∀ y, s2.IsFalse y → s.IsFalse y := fun y h => by unfold IsFalse at h ⊢; rw [F12.asg] at h; exact h
  have hInW : ∀ Dw, FInW s2 c Dw → FInW s3 c Dw := fun Dw h => by rw [← hs3]; exact h
  split
  · rename_i hs
    obtain ⟨Dw, hDw, hy⟩ := hsub hs
    have hcov := D3.cov_sub hc3.1 (hInW Dw hDw) (fun y hy' => (hy y hy').elim
      (fun hm => Or.inl (by rw [hcl3]; exact hNFc y ((mkNF y).mp hm)))
      (fun hf => Or.inr (by unfold IsFalse; rw [hs3a]; exact hF3 y hf)))
    have Dg := D3.garbage hc3.1 hcov
    have Fg := F3.trans (cfr_mcg D3.lay hc3.1 hc3.1 (Or.inl rfl))
    have hcg : c ∈ (s3.markClauseAsGarbage c).refsL := by
      rw [(cfr_mcg (c := c) D3.lay hc3.1 hc3.1 (Or.inl rfl)).refs]; exact hc3.1
    exact hO _ (fsout_of (Dg.flagsStats _ _ rfl rfl) (Fg.trans (cfr_fs Dg.lay hcg _ _)) true false nb)
  · split
    · rename_i hs hr
      have hr' : rem ≠ INVALID_LIT := by simpa using hr
      rcases hstr with e | ⟨hMr, Dw, hDw, hnr, hy⟩
      · exact absurd e hr'
      · exact fscR_spec hO hF D hc D3 F3 hc3 hcr3 hcw3 hcl3 hsz3 hs3a hnotrue ((mkNF rem).mp hMr) (hInW Dw hDw) hnr
          (fun y hy' => (hy y hy').elim Or.inl (fun h => h.elim (fun hm => Or.inr (Or.inl ((mkNF y).mp hm)))
            (fun hf => Or.inr (Or.inr (hF3 y hf))))) h2
    · exact hO _ (fsout_of D3 F3 false false nb)

/-! ### After the scan -/

theorem fscS_spec {S : Solver → Prop} {P : Nat} {s : Solver} {c : Ref} {fl : Solver → Solver} {nb : Array Lit} {Out : Bool × Bool × Array Lit × Solver → Prop}
    (hO : ∀ R, FSOut Φ S P s c R → Out R)
    (hF : ∀ (b1 b2 : Bool) (t' : Solver), DI Φ S P false t' → CFr c s t' → c ∈ t'.refsL → Out (b1, b2, nb, fl t'))
    (D : DI Φ S P false s) (hc : s.LiveRef c)
    (hcr : s.arena.redundant c = false) (hcw : ¬ Watched s c) (hm0 : ∀ j, s.marks.get! j = 0) {M : ByteArray}
    {nf : Nat} {u : Lit} (hFM : FMS s c s.marks (M, some (nf, u))) :
    Out (fscS fl { s with marks := M } c nb nf u) := by
  have hcore := D.core
  obtain ⟨hnotrue, hnf, hu, hMsz, hM⟩ := hFM
  have mkNF := mk_NF hM hm0
  have hmemNF : ∀ y, y ∈ s.NFt c (s.arena.size c).toNat ↔ y ∈ s.clauseL c ∧ ¬ s.IsFalse y := fun y => mem_NF hcore
  have hdiff : ∀ j, M.get! j ≠ s.marks.get! j → j ∈ (s.clauseL c).map UInt32.toNat := by
    intro j hj
    rw [hM j] at hj
    split at hj
    · rename_i hjm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hjm
      exact List.mem_map_of_mem ((hmemNF y).mp hy).1
    · exact absurd rfl hj
  have hU : ({ s with marks := M } : Solver).unmarkClause c = s := by
    rw [unmark_eq (t := { s with marks := M }) hm0 hMsz hdiff]
  unfold fscS
  split
  · rename_i h0
    have hnil : s.NFt c (s.arena.size c).toNat = [] :=
      List.eq_nil_of_length_eq_zero (by rw [← hnf]; simpa using h0)
    have hall : ∀ y ∈ s.clauseL c, s.IsFalse y := fun y hy => Classical.byContradiction fun hf => by
      have := (hmemNF y).mpr ⟨hy, hf⟩; rw [hnil] at this; simp at this
    have himp : Implied Φ [] := D.implied_filter (D.db c hc) (fun y hy => Or.inr (hall y hy))
    refine hO _ ⟨fun _ ⟨β, hβ⟩ => ?_, fun e => by simp at e, fun e => by simp at e⟩
    obtain ⟨x, hx, -⟩ := himp β hβ
    simp at hx
  split
  · rename_i h0 h1
    have hl1 : (s.NFt c (s.arena.size c).toNat).length = 1 := by rw [← hnf]; simpa using h1
    obtain ⟨x, hx⟩ : ∃ x, s.NFt c (s.arena.size c).toNat = [x] := by
      generalize s.NFt c (s.arena.size c).toNat = L at hl1
      match L, hl1 with
      | [x], _ => exact ⟨x, rfl⟩
    have hux : u = x := by rw [hu, hx]; rfl
    dsimp only
    rw [hU, hux]
    obtain ⟨hx1, hx2⟩ := (hmemNF x).mp (by rw [hx]; simp)
    have himp : Implied Φ [x] := D.implied_filter (D.db c hc) (fun y hy => by
      by_cases hfy : s.IsFalse y
      · exact Or.inr hfy
      · exact Or.inl (by rw [← hx]; exact (hmemNF y).mpr ⟨hy, hfy⟩))
    exact fsc_unit hF D (CFr.refl c s) hc hx1 ⟨hnotrue x hx1, hx2⟩ (D.act c hc hcr x hx1) himp false false
  · rename_i h0 h1
    have h2 : 2 ≤ (s.NFt c (s.arena.size c).toNat).length := by
      rw [← hnf]; simp at h0 h1; omega
    have hFM := forwardMarkedClause_spec (s := { s with marks := M }) (D.marks M hMsz) hc.1 hcw
      (fun y hy hf => (mkNF y).mpr ((hmemNF y).mpr ⟨hy, hf⟩))
      (fun y hy => ⟨hnotrue y ((hmemNF y).mp ((mkNF y).mp hy)).1, ((hmemNF y).mp ((mkNF y).mp hy)).2⟩)
    rw [hnf, hu]
    exact fscM_spec hO hF D hc hcr hcw hm0 hMsz hM hnotrue h2 hFM

theorem fwdMarkScan_marks (s : Solver) (m : ByteArray) (c : Ref) : ∀ (i : Nat) (marks : ByteArray) (nf : Nat) (u : Lit),
    ({ s with marks := m } : Solver).fwdMarkScan c i marks nf u = s.fwdMarkScan c i marks nf u := by
  have hv : ∀ l, ({ s with marks := m } : Solver).value l = s.value l := fun _ => rfl
  intro i marks nf u
  fun_induction s.fwdMarkScan c i marks nf u <;>
    rw [fwdMarkScan.eq_1 ({ s with marks := m } : Solver) c] <;> simp_all +zetaDelta
  all_goals (intro h; exfalso; omega)

/-- The specification of `forward_subsumed_clause` on an unconnected live irredundant candidate,
  for a flush `fl` and an outcome `Out` of the outcomes of the flushes and the other branches. -/
theorem fsc_gen {S : Solver → Prop} {P : Nat} {s : Solver} {c : Ref} {fl : Solver → Solver} {nb : Array Lit} {Out : Bool × Bool × Array Lit × Solver → Prop}
    (hO : ∀ R, FSOut Φ S P s c R → Out R)
    (hF : ∀ (b1 b2 : Bool) (t' : Solver), DI Φ S P false t' → CFr c s t' → c ∈ t'.refsL → Out (b1, b2, nb, fl t'))
    (D : DI Φ S P false s)
    (hc : s.LiveRef c) (hcr : s.arena.redundant c = false) (hcw : ¬ Watched s c) (hm0 : ∀ j, s.marks.get! j = 0) :
    Out (fscK fl s c nb (s.fwdMarkScan c 0 s.marks 0 INVALID_LIT)) := by
  have hcore := D.core
  have hmsz : 2 * s.vars.toNat ≤ s.marks.size := by
    have := D.shd.marks.2; rw [show (dsh s).marks = zm s.marks from rfl, zm_size] at this; exact this
  have hsz : ∀ y ∈ s.clauseL c, y.toNat < s.marks.size := fun y hy => by
    have := validLit_lt ((D.live c hc).2.2 y hy); omega
  have FM := fwdMarkScan_spec s hcore c s.marks hsz 0 s.marks 0
    INVALID_LIT (Nat.zero_le _) rfl (fun j => by
      rw [ite_eq_right (by unfold NFt; simp)]) (by unfold NFt; simp) (by unfold NFt; simp; rfl)
      (fun y hy => by simp at hy)
  generalize s.fwdMarkScan c 0 s.marks 0 INVALID_LIT = p at FM ⊢
  obtain ⟨M, r⟩ := p
  cases r with
  | none =>
    obtain ⟨hsat, hMsz, hdiff⟩ := FM
    have hU : ({ s with marks := M } : Solver).unmarkClause c = s := by
      rw [unmark_eq hm0 hMsz hdiff]
    show Out (false, false, nb, (({ s with marks := M } : Solver).unmarkClause c).markClauseAsGarbage c)
    rw [hU]
    exact hO _ (fsout_of (D.garbageSat hc.1 hsat) (cfr_mcg D.lay hc.1 hc.1 (Or.inl rfl)) false false nb)
  | some q =>
    obtain ⟨nf, u⟩ := q
    exact fscS_spec hO hF D hc hcr hcw hm0 FM

/-- The specification of `forward_subsumed_clause` on an unconnected live irredundant candidate. -/
theorem forwardSubsumedClause_spec {S : Solver → Prop} {P : Nat} {s : Solver} (D : DI Φ S P false s) {c : Ref}
    (hc : s.LiveRef c) (hcr : s.arena.redundant c = false) (hcw : ¬ Watched s c) (hm0 : ∀ j, s.marks.get! j = 0)
    (nb : Array Lit) : FSOut Φ S P s c (s.forwardSubsumedClauseG c nb) := by
  rw [fsc_eq, fwdMarkScan_marks]
  exact fsc_gen (fun _ h => h) fsout_flush D hc hcr hcw hm0

end Subsumed

end Solver
end LeanKissat
