import LeanKissat.Proofs.CongInv
import LeanKissat.Proofs.CongResume
import LeanKissat.Proofs.CongPrimW

/-!
# Congruence closure: the end of gate extraction (`reset_extraction`)

The saved binary clauses (with the ones of the merges and the strengthened ternary clauses) are
watched again and sparse mode is resumed. The resumed state is the result of resuming from the
root state `u` with the new binary clauses added, so the links of the representatives and the
clauses of the ITE gates are in its database up to root literals.

The proof runs `resumeR_spec` from a virtual sparse state `virt u v c`: the root state `u` with the
scratch fields of `v` (marks, analyzed stack, `outOfResources`) and every saved pair of
`c.binaries` added as a watched binary clause (`kissat_new_binary_clause`). It differs from `v`
only in the fields that the dense phase changes (`DenseOut`).
-/

namespace LeanKissat
namespace Closure
open Solver

variable {Φ : (Nat → Bool) → Prop}

namespace CFin

theorem pairsOf_push2 (acc : U32Vec) (a b : Lit) (h : acc.size % 2 = 0) :
    pairsOf ((acc.push a).push b) = pairsOf acc ++ [(a, b)] := by
  unfold pairsOf
  rw [U32Vec.size_push, U32Vec.size_push]
  have e : (acc.size + 1 + 1) / 2 = acc.size / 2 + 1 := by omega
  rw [e, List.range'_concat, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi' : i < acc.size / 2 := by simp [List.mem_range'] at hi; omega
    rw [U32Vec.get!_push, U32Vec.get!_push, U32Vec.get!_push, U32Vec.get!_push]
    simp [show 2 * i < acc.size by omega, show 2 * i + 1 < acc.size by omega,
      show 2 * i < acc.size + 1 by omega, show 2 * i + 1 < acc.size + 1 by omega]
  · have e1 : 0 + 1 * (acc.size / 2) = acc.size / 2 := by omega
    rw [e1, List.map_cons, List.map_nil]
    have e2 : 2 * (acc.size / 2) = acc.size := by omega
    rw [U32Vec.get!_push, U32Vec.get!_push, U32Vec.get!_push, U32Vec.get!_push, e2]
    simp

theorem pairsOf_empty : pairsOf U32Vec.empty = [] := by
  unfold pairsOf; rfl

theorem pairsOf_fold : ∀ (L : List (Lit × Lit)) (acc : U32Vec), acc.size % 2 = 0 →
    pairsOf (L.foldl (fun acc p => (acc.push p.1).push p.2) acc) = pairsOf acc ++ L := by
  intro L
  induction L with
  | nil => intro acc _; simp
  | cons p L ih =>
    intro acc h
    rw [List.foldl_cons, ih _ (by simp only [U32Vec.size_push]; omega), pairsOf_push2 _ _ _ h]
    simp

theorem pairsOf_ofPairs (bs : Array (Lit × Lit)) : pairsOf (ofPairs bs) = bs.toList := by
  unfold ofPairs
  rw [← Array.foldl_toList, pairsOf_fold _ _ rfl, pairsOf_empty]
  simp

theorem stripX_nb (s : Solver) (a b : Lit) : stripX (s.newBinaryClauseAux false true a b) = stripX s := by
  unfold newBinaryClauseAux
  simp only [ite_true]
  have e1 : strip ((s.watchBinary a b).markAddedLiteral a) = strip (s.watchBinary a b) := rfl
  have e2 : strip (((s.watchBinary a b).markAddedLiteral a).markAddedLiteral b) =
      strip ((s.watchBinary a b).markAddedLiteral a) := rfl
  have e3 : strip ((((s.watchBinary a b).markAddedLiteral a).markAddedLiteral b).incClause false false true) =
      strip (((s.watchBinary a b).markAddedLiteral a).markAddedLiteral b) := rfl
  exact (stripX_of_strip (e3.trans (e2.trans e1))).trans rfl

theorem watches_nb (s : Solver) (a b : Lit) : (s.newBinaryClauseAux false true a b).watches =
    (s.watches.modify a.toNat (·.push (binaryWatch b))).modify b.toNat (·.push (binaryWatch a)) :=
  (newBinary_quiet s false a b).same.watches.trans rfl


theorem modify_ne (A : Array WVec) (i j : Nat) (f : WVec → WVec) (h : j ≠ i) :
    (A.modify i f)[j]! = A[j]! := by
  by_cases hj : j < A.size
  · rw [getElem!_pos (A.modify i f) j (by simpa using hj), Array.getElem_modify, ite_eq_right (Ne.symm h),
      getElem!_pos A j hj]
  · rw [getElem!_neg (A.modify i f) j (by simpa using hj), getElem!_neg A j hj]

/-! ### The virtual sparse state -/

/-- The root state with the scratch fields of the dense state `v`. -/
def virt0 (u v : Solver) : Solver :=
  { u with marks := v.marks, analyzed := v.analyzed, outOfResources := v.outOfResources }

/-- The pairs of `L` added as watched binary clauses. -/
def addB (s : Solver) (L : List (Lit × Lit)) : Solver :=
  L.foldl (fun s p => s.newBinaryClauseAux false true p.1 p.2) s

theorem addB_cons (s : Solver) (p : Lit × Lit) (L : List (Lit × Lit)) :
    addB s (p :: L) = addB (s.newBinaryClauseAux false true p.1 p.2) L := by
  unfold addB; rw [List.foldl_cons]

/-- The virtual sparse state: the saved binary clauses of `c` added to `virt0 u v`. -/
def virt (u v : Solver) (c : Closure) : Solver := addB (virt0 u v) c.binaries.toList

/-- Replacing the scratch fields by clean ones keeps the search invariant. -/
theorem sinv0 {u : Solver} (hs : SearchInv Φ u) (M : ByteArray) (A : U32Vec) (O : Bool)
    (hM : ∀ j, M.get! j = 0) (hMs : M.size = u.marks.size) (hA : A.size = 0) :
    SearchInv Φ ({ u with marks := M, analyzed := A, outOfResources := O } : Solver) := by
  have h : Same ({ u with marks := M, analyzed := A, outOfResources := O } : Solver) u :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by show A.size = u.analyzed.size; rw [hA, hs.anaEmpty]⟩
  have hflg : Flg ({ u with marks := M, analyzed := A, outOfResources := O } : Solver) = Flg u := rfl
  have hsz : SzMono ({ u with marks := M, analyzed := A, outOfResources := O } : Solver) u :=
    ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
      Nat.le_of_eq hMs.symm, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl⟩
  refine ⟨h.sinv hs.inv, fun c hc => ?_, fun i b hb => hs.clean i b hb, hs.clauseEmpty,
    fun e => hs.incons e, hs.watching, hs.imp.flg hflg,
    ⟨hM, by show 2 * u.vars.toNat ≤ M.size; rw [hMs]; exact hs.marks.2⟩,
    hs.ll.congr rfl (by unfold refsL; rfl), hs.act.of_dec rfl h.asg h.vars h.inDB (fun _ h => h) rfl rfl,
    XInv.congr (s := u) rfl rfl rfl hs.x, hs.levelsEmpty, hs.shrinkEmpty, hA, hs.cap.mono hsz rfl⟩
  unfold InvS; rw [h.invSAt, h.propagate]; exact hs.invS c ((h.inDB c).mp hc)

/-- The facts of adding the pairs `L` to `s`. -/
structure AddOut (Φ : (Nat → Bool) → Prop) (s t : Solver) (L : List (Lit × Lit)) : Prop where
  inv : SearchInv Φ t
  mono : IMono s t
  sx : stripX t = stripX s
  arena : t.arena = s.arena
  act : actF t.flags = actF s.flags
  fx : fxS t.flags = fxS s.flags
  wsize : t.watches.size = s.watches.size
  whigh : ∀ l, 2 * s.vars.toNat ≤ l → t.watches[l]! = s.watches[l]!
  bins : ∀ x y, t.BinWatched x y ↔ s.BinWatched x y ∨ ∃ p ∈ L, (x = p.1 ∧ y = p.2) ∨ (x = p.2 ∧ y = p.1)

theorem nb_vars (s : Solver) (a b : Lit) : (s.newBinaryClauseAux false true a b).vars = s.vars := by
  have := congrArg Solver.vars (stripX_nb s a b); exact this

/-- Adding saved pairs of the root state `u` one by one as watched binary clauses. -/
theorem addB_spec {u : Solver} : ∀ (L : List (Lit × Lit)) (s : Solver), SearchInv Φ s → s.vars = u.vars →
    s.asg = u.asg → actF s.flags = actF u.flags → (∀ p ∈ L, BinE Φ u p) → AddOut Φ s (addB s L) L := by
  intro L
  induction L with
  | nil =>
    intro s hS _ _ _ _
    unfold addB; rw [List.foldl_nil]
    exact ⟨hS, IMono.refl s, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun x y => by simp⟩
  | cons p L ih =>
    intro s hS hv ha hf hL
    have hp := hL p (List.mem_cons_self ..)
    have va : s.ValidLit p.1 := by unfold ValidLit; rw [hv]; exact hp.l1.valid
    have vb : s.ValidLit p.2 := by unfold ValidLit; rw [hv]; exact hp.l2.valid
    have hne : p.1 ≠ p.2 := fun e => by
      have := hp.lt; rw [e] at this; exact absurd this (by simp)
    have h0a : s.value p.1 = 0 := by unfold value; rw [ha]; exact hp.l1.unas
    have h0b : s.value p.2 = 0 := by unfold value; rw [ha]; exact hp.l2.unas
    have hfa : actF s.flags (IDX p.1).toNat = true := by rw [hf]; exact hp.l1.act
    have hfb : actF s.flags (IDX p.2).toNat = true := by rw [hf]; exact hp.l2.act
    obtain ⟨n1, n2, -, -, n5, -, -, -, n9, n10, -, -, -⟩ :=
      newBin_spec hS va vb hne hp.nt hp.imp h0a h0b hfa hfb
    have B := ih (s.newBinaryClauseAux false true p.1 p.2) n1 (n9.trans hv) (n5.trans ha) (n10.trans hf) (fun q hq => hL q (List.mem_cons_of_mem _ hq))
    have hW2 := (watchBinary_ws hS.inv.ws va vb hne).2.1
    have hbw : ∀ x y, (s.newBinaryClauseAux false true p.1 p.2).BinWatched x y ↔
        s.BinWatched x y ∨ (x = p.1 ∧ y = p.2) ∨ (x = p.2 ∧ y = p.1) := fun x y =>
      (binWatched_of_watches (newBinary_quiet s false p.1 p.2).same.watches x y).trans (hW2 x y)
    have la := validLit_lt va
    have lb := validLit_lt vb
    rw [addB_cons]
    refine ⟨B.inv, n2.trans B.mono, B.sx.trans (stripX_nb _ _ _),
      B.arena.trans (newBinaryClauseAux_aux s false true p.1 p.2).2.2, B.act.trans n10,
      B.fx.trans (fxS_newBinaryClauseAux s false true p.1 p.2),
      B.wsize.trans (by rw [watches_nb]; simp), fun l hl => ?_, fun x y => ?_⟩
    · rw [B.whigh l (by rw [n9]; exact hl), watches_nb, modify_ne _ _ _ _ (by omega),
        modify_ne _ _ _ _ (by omega)]
    · rw [B.bins x y, hbw x y]
      constructor
      · rintro ((h | h | h) | ⟨q, hq, hq'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨p, List.mem_cons_self .., Or.inl h⟩
        · exact Or.inr ⟨p, List.mem_cons_self .., Or.inr h⟩
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hq'⟩
      · rintro (h | ⟨q, hq, hq'⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact Or.inl (Or.inr hq')
          · exact Or.inr ⟨q, hq, hq'⟩

/-- The frame of the dense state `v` relative to `virt0 u v`. -/
theorem sx_virt0 {u v : Solver} (hst : stripE v = stripE u) (hw : v.watching = false) :
    stripX v = { stripX (virt0 u v) with watching := false, asg := { u.asg with phaseSaved := v.asg.phaseSaved } } := by
  have key : stripX v =
      { stripE v with
        outOfResources := v.outOfResources, marks := v.marks, analyzed := v.analyzed, watching := v.watching } := rfl
  rw [key, hst, hw, stripE_asg hst]
  rfl

/-- The virtual sparse state of the dense state `v` (with `EI`) and the frame `DenseOut` of `v`
  relative to it. -/
theorem virt_spec {u v : Solver} {c : Closure} (E : EI Φ u c v) :
    SearchInv Φ (virt u v c) ∧ IMono u (virt u v c) ∧ DenseOut (virt u v c) v (ofPairs c.binaries) ∧
      (virt u v c).inconsistent = false ∧ (virt u v c).level = 0 ∧
      (virt u v c).propagate = (virt u v c).trailL.length ∧ (virt u v c).vars = u.vars ∧
      (∀ l, (virt u v c).value l = u.value l) ∧ actF (virt u v c).flags = actF u.flags := by
  have hS := E.root.inv
  have hst := E.fr.st
  have S0 : SearchInv Φ (virt0 u v) := sinv0 hS v.marks v.analyzed v.outOfResources E.marks.1 E.msz E.ana
  have M0 : IMono u (virt0 u v) := IMono.of (IrrMono.of_eq rfl rfl rfl) rfl
  have AO : AddOut Φ (virt0 u v) (virt u v c) c.binaries.toList :=
    addB_spec (u := u) c.binaries.toList (virt0 u v) S0 rfl rfl rfl E.bins
  have ex : ∀ {α : Type} (g : Solver → α), (∀ x, g (stripX x) = g x) → g (virt u v c) = g (virt0 u v) := by
    intro α g hg; rw [← hg (virt u v c), AO.sx, hg (virt0 u v)]
  have hV : (virt u v c).vars = u.vars := ex (·.vars) (fun _ => rfl)
  have hA : (virt u v c).asg = u.asg := ex (·.asg) (fun _ => rfl)
  have hI : (virt u v c).inconsistent = u.inconsistent := ex (·.inconsistent) (fun _ => rfl)
  have hL : (virt u v c).level = u.level := ex (·.level) (fun _ => rfl)
  have hP : (virt u v c).propagate = u.propagate := ex (·.propagate) (fun _ => rfl)
  have hT : (virt u v c).trailL = u.trailL := ex (·.trailL) (fun _ => rfl)
  refine ⟨AO.inv, M0.trans AO.mono, ?_, by rw [hI]; exact E.root.inc, by rw [hL]; exact E.root.lvl,
    by rw [hP, hT]; exact E.root.prop, hV, fun l => by unfold value; rw [hA], AO.act⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [AO.sx, hA]; exact sx_virt0 hst E.watching
  · rw [AO.arena]; exact E.fr.gset
  · rw [AO.arena]
    intro x hx hg hgu
    obtain ⟨r, l, hl, ht⟩ := E.fr.gsat x hx hg hgu
    exact ⟨r, l, hl, by unfold IsTrue; rw [hA]; exact ht⟩
  · rw [AO.wsize]; exact E.wsz
  · intro l hl w hw
    have h0 := E.wlow l (by rw [← hV]; exact hl)
    have e : (v.watches[l]!).data.toList = [] :=
      List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact h0)
    rw [e] at hw; cases hw
  · intro l hl
    rw [AO.whigh l (by show 2 * u.vars.toNat ≤ l; rw [← hV]; exact hl)]
    exact E.whigh l (by rw [← hV]; exact hl)
  · rw [pairsOf_ofPairs]
    intro pr hpr
    have hb := E.bins pr hpr
    exact ⟨(AO.bins _ _).mpr (Or.inr ⟨pr, hpr, Or.inl ⟨rfl, rfl⟩⟩), by unfold value; rw [hA]; exact hb.l1.unas,
      by unfold value; rw [hA]; exact hb.l2.unas⟩
  · rw [pairsOf_ofPairs]
    intro a b hab ha hb hlt
    have ha' : u.value a = 0 := by unfold value at ha ⊢; rw [hA] at ha; exact ha
    have hb' : u.value b = 0 := by unfold value at hb ⊢; rw [hA] at hb; exact hb
    rcases (AO.bins a b).mp hab with h0 | ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact E.bcomp a b h0 ha' hb' hlt
    · exact hp
    · have := (E.bins p hp).lt
      rw [UInt32.lt_iff_toNat_lt] at this hlt; omega
  · rw [AO.act]; exact E.fr.act
  · rw [AO.fx]; exact E.fr.fx

/-- The propagation invariant of the resumed state `t`, from the facts of `resumeR_spec` on the
  virtual sparse state `u'`. -/
theorem wob_of {s0 u v u' t : Solver} {c : Closure} (E : EI Φ u c v) (hc : Cont Φ s0 Φ u) (M' : IMono u u')
    (V' : u'.vars = u.vars) (A' : actF u'.flags = actF u.flags) (R1 : SearchInv Φ t) (R2 : IMono u' t)
    (R3 : t.inconsistent = false) (R4 : t.level = 0) (R5 : t.propagate = t.trailL.length)
    (R7 : t.vars = u'.vars) (R9 : actF t.flags = actF u'.flags) (R10 : AllBF (2 * t.vars.toNat) t.watches)
    (R11 : t.terminationFlagged = v.terminationFlagged)
    (R16 : ∀ p ∈ pairsOf (ofPairs c.binaries), t.BinWatched p.1 p.2 ∧ t.BinWatched p.2 p.1) :
    WOB Φ s0 { c with binaries := #[] } t := by
  have tv : t.vars = u.vars := R7.trans V'
  have tact : actF t.flags = actF u.flags := R9.trans A'
  have AW : ∀ x, LitE u x → ActW t x := fun x hx =>
    ⟨by unfold ValidLit; rw [tv]; exact hx.valid, fun _ => by rw [tact]; exact hx.act⟩
  have BW : ∀ a b, sp a b ∈ c.binaries.toList → t.BinWatched a b := by
    intro a b hm
    have hm' : sp a b ∈ pairsOf (ofPairs c.binaries) := by rw [pairsOf_ofPairs]; exact hm
    obtain ⟨w1, w2⟩ := R16 _ hm'
    by_cases hab : a < b
    · have e : sp a b = (a, b) := ite_eq_left hab
      rw [e] at w1; exact w1
    · have e : sp a b = (b, a) := ite_eq_right hab
      rw [e] at w2; exact w2
  have W : WIE NOEX Φ s0 { c with binaries := #[] } t := by
    refine ⟨R1, R4, R5, R3, hc.trans ((M'.trans R2).cont R1.inv.core), ?_,
      fun id hid hg => ⟨AW _ (E.lits id hid hg).1, fun x hx => AW x ((E.lits id hid hg).2 x hx)⟩, E.shape,
      fun i hi hne => ?_, by rw [tv]; exact E.rneg, E.itec.imp (fun C hC => Sub.mono (M'.trans R2).mono hC),
      E.occ, E.xnd, R11.trans ((stripE_term E.fr.st).trans E.root.term), E.occb, by rw [tv]; exact E.sch,
      by show c.head ≤ c.schedule.size; rw [E.hd]; exact Nat.zero_le _, by rw [tv]; exact E.sched, E.schd⟩
    · rw [tv]; exact ⟨E.ci.rsize, E.ci.repr, E.ci.tab, E.ci.gates⟩
    · rw [tv] at hi
      obtain ⟨a1, a2, a3, a4⟩ := E.links i hi hne
      exact linkW_new (AW _ a1) (AW _ a2) (BW _ _ a3) (BW _ _ a4)
  exact ⟨⟨fun e => (by rw [R3] at e; cases e), fun _ => W⟩, fun _ _ => Or.inl (fun _ => R10)⟩

end CFin
open CFin

/-- `reset_extraction`: on a consistent state, resuming sparse mode is the resumption of the
  virtual sparse state `virt u v c` (`resumeR_spec`); an inconsistent state is returned unchanged. -/
theorem finish_spec {s0 u v : Solver} {c : Closure} (h : EO Φ u c v) (hc : Cont Φ s0 Φ u) :
    v.ResumePre (ofPairs c.binaries) ∧
      ∀ hr, WOB Φ s0 (finishExtraction c v hr).1 (finishExtraction c v hr).2 := by
  by_cases hinc : v.inconsistent = true
  · refine ⟨fun e => (by rw [hinc] at e; cases e), fun hr => ?_⟩
    have et : v.resumeSparseMode (ofPairs c.binaries) hr = v := by
      rw [resumeSparseMode, dite_eq_left hinc]
    show WOB Φ s0 { c with binaries := #[] } (v.resumeSparseMode (ofPairs c.binaries) hr)
    rw [et]
    exact ⟨⟨fun _ => h.1 hinc, fun e => (by rw [hinc] at e; cases e)⟩, fun e => (by rw [hinc] at e; cases e)⟩
  · have hinc' : v.inconsistent = false := by simpa using hinc
    have E := h.2 hinc'
    obtain ⟨S', M', D', I', L', P', V', -, A'⟩ := virt_spec E
    obtain ⟨hpre, H⟩ := resumeR_spec S' I' L' P' D'
    refine ⟨hpre, fun hr => ?_⟩
    obtain ⟨R1, R2, R3, R4, R5, -, R7, -, R9, R10, R11, -, -, -, -, R16⟩ := H hr
    exact wob_of E hc M' V' A' R1 R2 R3 R4 R5 R7 R9 R10 R11 R16

end Closure
end LeanKissat
