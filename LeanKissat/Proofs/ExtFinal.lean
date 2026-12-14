import LeanKissat.Proofs.Final

/-!
# The model after extension

`view s`: the partial assignment of the external variables read by `kissat_extend` and
`kissat_value`: an eliminated variable takes its value from the `eliminated` stack (unassigned if
`0`), an imported variable that is not eliminated the value of its internal literal, and the other
variables are false. `extendLoop_ext`: the extension loop of the port runs the abstract extension
`Ext.ExtL` on `view` (`ExtS`: the literals on the stack are imported and non-zero, the witnesses are
eliminated, the positions of the eliminated variables are distinct and in range). `sat_final`: a
satisfying end state whose coverage is `CovS F` yields a model of `F` after the extension.
-/

namespace LeanKissat
namespace Solver
open Std.Sat

/-- A stored value (`signed char`). -/
def decV (v : Value) : Option Bool :=
  if v == VAL_TRUE then some true else if v == VAL_FALSE then some false else none

/-- The partial assignment of the external variables read by `kissat_extend` and `kissat_value`. -/
def view (s : Solver) : Ext.PA := fun e =>
  if (s.importBits.get! e &&& ImportBits.imported) = 0 then some false
  else if (s.importBits.get! e &&& ImportBits.eliminated) ≠ 0 then
    decV (s.eliminated.get! (s.importLit.get! e).toNat)
  else some (s.value (s.importLit.get! e) == VAL_TRUE)

/-- The values of the eliminated variables are `signed char`s in `{-1, 0, 1}`, and the imported
  variables that are not eliminated are assigned. -/
structure ExtV (s : Solver) : Prop where
  dom : ∀ e, s.ElimImp e → s.eliminated.get! (s.importLit.get! e).toNat = 0 ∨
    s.eliminated.get! (s.importLit.get! e).toNat = VAL_TRUE ∨ s.eliminated.get! (s.importLit.get! e).toNat = VAL_FALSE
  live : ∀ x ∈ s.extend.toList, s.LiveImp x.lit.natAbs →
    s.value (s.importLit.get! x.lit.natAbs) = VAL_TRUE ∨ s.value (s.importLit.get! x.lit.natAbs) = VAL_FALSE

/-! ### One literal -/

theorem view_elim {s : Solver} {e : Nat} (h : s.ElimImp e) :
    s.view e = decV (s.eliminated.get! (s.importLit.get! e).toNat) := by
  have h1 : ¬ (s.importBits.get! e &&& ImportBits.imported) = 0 := h.1
  unfold view
  rw [ite_eq_right h1, ite_eq_left h.2]

theorem view_live {s : Solver} {e : Nat} (h : s.LiveImp e) :
    s.view e = some (s.value (s.importLit.get! e) == VAL_TRUE) := by
  have h1 : ¬ (s.importBits.get! e &&& ImportBits.imported) = 0 := h.1
  have h2 : ¬ (s.importBits.get! e &&& ImportBits.eliminated) ≠ 0 := by rw [h.2]; simp
  unfold view
  rw [ite_eq_right h1, ite_eq_right h2]

theorem dec_neg : ∀ v : Value, v = 0 ∨ v = VAL_TRUE ∨ v = VAL_FALSE → ∀ n : Bool,
    (vPos (if n then v.neg else v) = true ↔ (decV v).map (fun b => if n then !b else b) = some true) ∧
    ((if n then v.neg else v) == 0) = Decidable.decide ((decV v).map (fun b => if n then !b else b) = none) := by
  intro v hv n
  rcases hv with rfl | rfl | rfl <;> cases n <;> decide

theorem dec_negI (v : UInt8) (hv : v = 0 ∨ v = VAL_TRUE ∨ v = VAL_FALSE) (l : Int) :
    (vPos (if l < 0 then v.neg else v) = true ↔ (decV v).map (fun b => if l < 0 then !b else b) = some true) ∧
    ((if l < 0 then v.neg else v) == 0) = Decidable.decide ((decV v).map (fun b => if l < 0 then !b else b) = none) := by
  by_cases hl : l < 0 <;> simp only [hl, ite_true, ite_false] <;> rcases hv with rfl | rfl | rfl <;> decide

theorem dec_liveI (v : Value) (hv : v = VAL_TRUE ∨ v = VAL_FALSE) (l : Int) :
    vPos (if l < 0 then v.neg else v) = (if l < 0 then !(v == VAL_TRUE) else (v == VAL_TRUE)) := by
  by_cases hl : l < 0 <;> simp only [hl, ite_true, ite_false] <;> rcases hv with rfl | rfl <;> decide

theorem dec_live : ∀ v : Value, v = VAL_TRUE ∨ v = VAL_FALSE → ∀ n : Bool,
    vPos (if n then v.neg else v) = (if n then !(v == VAL_TRUE) else (v == VAL_TRUE)) := by
  intro v hv n
  rcases hv with rfl | rfl <;> cases n <;> decide

/-- The state of the current clause in `extendLoop`: `sat` iff a literal read so far is true;
  if not, `el` is an unassigned literal read so far (with position `pos`), or `0` if there is none. -/
def AccOK (s : Solver) (acc : List Int) (sat : Bool) (pos : UInt32) (el : Int) : Prop :=
  (sat = true → ∃ l ∈ acc, Ext.val s.view l = some true) ∧
  (sat = false → (∀ l ∈ acc, Ext.val s.view l ≠ some true) ∧
    (el = 0 → ∀ l ∈ acc, Ext.val s.view l ≠ none) ∧
    (el ≠ 0 → el ∈ acc ∧ Ext.val s.view el = none ∧ s.ElimImp el.natAbs ∧ pos = s.importLit.get! el.natAbs))

theorem accOK_nil (s : Solver) : AccOK s [] false UINT_MAX 0 :=
  ⟨fun h => absurd h (by simp), fun _ => ⟨by simp, fun _ => by simp, fun h => absurd rfl h⟩⟩

theorem examine_elim (s : Solver) (l : Int) (pos : UInt32) (el : Int)
    (he : (s.importBits.get! l.natAbs &&& ImportBits.eliminated) ≠ 0) :
    s.extendExamine l pos el =
      let v := if l < 0 then (s.eliminated.get! (s.importLit.get! l.natAbs).toNat).neg
        else s.eliminated.get! (s.importLit.get! l.natAbs).toNat
      if vPos v then (true, pos, el)
      else if v == 0 && (el == 0 || pos < s.importLit.get! l.natAbs) then (false, s.importLit.get! l.natAbs, l)
      else (false, pos, el) := by
  have : (s.importBits.get! l.natAbs &&& ImportBits.eliminated != 0) = true := by simpa using he
  unfold extendExamine; simp only [this, ite_true]

theorem examine_live (s : Solver) (l : Int) (pos : UInt32) (el : Int)
    (he : (s.importBits.get! l.natAbs &&& ImportBits.eliminated) = 0) :
    s.extendExamine l pos el =
      (vPos (if l < 0 then (s.value (s.importLit.get! l.natAbs)).neg else s.value (s.importLit.get! l.natAbs)),
        pos, el) := by
  have : (s.importBits.get! l.natAbs &&& ImportBits.eliminated != 0) = false := by simp [he]
  unfold extendExamine; simp only [this, Bool.false_eq_true, ite_false]

theorem val_elim {s : Solver} {l : Int} (h : s.ElimImp l.natAbs) :
    Ext.val s.view l = (decV (s.eliminated.get! (s.importLit.get! l.natAbs).toNat)).map
      (fun b => if l < 0 then !b else b) := by
  unfold Ext.val; rw [view_elim h]

theorem val_live {s : Solver} {l : Int} (h : s.LiveImp l.natAbs) :
    Ext.val s.view l = some (if l < 0 then !(s.value (s.importLit.get! l.natAbs) == VAL_TRUE)
      else (s.value (s.importLit.get! l.natAbs) == VAL_TRUE)) := by
  unfold Ext.val; rw [view_live h]; simp

/-- Reading one literal (not after a satisfied one). -/
theorem examine_spec {s : Solver} (hV : ExtV s) {acc : List Int} {pos : UInt32} {el : Int}
    (hA : AccOK s acc false pos el) {l : Int} (hl0 : l ≠ 0) (hl : s.ImpBit l.natAbs)
    (hmem : ∃ y ∈ s.extend.toList, y.lit = l) :
    AccOK s (l :: acc) (s.extendExamine l pos el).1 (s.extendExamine l pos el).2.1 (s.extendExamine l pos el).2.2 := by
  obtain ⟨-, hA⟩ := hA
  obtain ⟨n1, n2, n3⟩ := hA rfl
  have hacc : ∀ (P : Int → Prop), P l → (∀ x ∈ acc, P x) → ∀ x ∈ l :: acc, P x := fun P h1 h2 x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact h2 x hx
  by_cases he : (s.importBits.get! l.natAbs &&& ImportBits.eliminated) ≠ 0
  · have hE : s.ElimImp l.natAbs := ⟨hl, he⟩
    rw [examine_elim s l pos el he]
    generalize hw : s.eliminated.get! (s.importLit.get! l.natAbs).toNat = w
    have hv : Ext.val s.view l = (decV w).map (fun b => if l < 0 then !b else b) := by rw [← hw]; exact val_elim hE
    have hdom : w = 0 ∨ w = VAL_TRUE ∨ w = VAL_FALSE := by rw [← hw]; exact hV.dom _ hE
    obtain ⟨d1, d2⟩ := dec_negI w hdom l
    rw [← hv] at d1 d2
    dsimp only
    generalize hvv : (if l < 0 then w.neg else w) = v at d1 d2 ⊢
    by_cases hp : vPos v = true
    · rw [ite_eq_left hp]
      exact ⟨fun _ => ⟨l, by simp, d1.mp hp⟩, fun h => absurd h (by simp)⟩
    · rw [ite_eq_right hp]
      have hnt : Ext.val s.view l ≠ some true := fun h => hp (d1.mpr h)
      by_cases hz : (v == 0 && (el == 0 || Decidable.decide (pos < s.importLit.get! l.natAbs))) = true
      · rw [ite_eq_left hz]
        have hz1 : (v == 0) = true := by simp only [Bool.and_eq_true] at hz; exact hz.1
        have hz' : Ext.val s.view l = none := by rw [d2] at hz1; simpa using hz1
        exact ⟨fun h => absurd h (by simp), fun _ => ⟨hacc _ hnt n1, fun h => absurd h hl0,
          fun _ => ⟨by simp, hz', hE, rfl⟩⟩⟩
      · rw [ite_eq_right hz]
        refine ⟨fun h => absurd h (by simp), fun _ => ⟨hacc _ hnt n1, fun h0 => hacc _ ?_ (n2 h0), fun h0 => ?_⟩⟩
        · intro hn
          apply hz
          have : (v == 0) = true := by rw [d2]; simp [hn]
          have h0' : el = 0 := h0
          simp only [this, h0', beq_self_eq_true, Bool.true_or, Bool.and_self]
        · obtain ⟨m1, m2, m3, m4⟩ := n3 h0
          exact ⟨List.mem_cons_of_mem _ m1, m2, m3, m4⟩
  · have he' : (s.importBits.get! l.natAbs &&& ImportBits.eliminated) = 0 := by simpa using he
    have hL : s.LiveImp l.natAbs := ⟨hl, he'⟩
    rw [examine_live s l pos el he']
    generalize hw : s.value (s.importLit.get! l.natAbs) = w
    have hv : Ext.val s.view l = some (if l < 0 then !(w == VAL_TRUE) else (w == VAL_TRUE)) := by
      rw [← hw]; exact val_live hL
    have hdom : w = VAL_TRUE ∨ w = VAL_FALSE := by
      obtain ⟨y, hy, rfl⟩ := hmem
      rw [← hw]; exact hV.live y hy hL
    have d1 := dec_liveI w hdom l
    dsimp only
    rw [d1]
    refine ⟨fun hp => ⟨l, by simp, by rw [hv]; exact congrArg some hp⟩, fun hp => ⟨hacc _ ?_ n1,
      fun h0 => hacc _ (by rw [hv]; simp) (n2 h0), fun h0 => ?_⟩⟩
    · rw [hv]; intro hc; simp only [Option.some.injEq] at hc; rw [hc] at hp; simp at hp
    · obtain ⟨m1, m2, m3, m4⟩ := n3 h0
      exact ⟨List.mem_cons_of_mem _ m1, m2, m3, m4⟩

/-! ### Assigning an eliminated literal -/

theorem extendAssign_fields (s : Solver) (l : Int) : (s.extendAssign l).extend = s.extend ∧
    (s.extendAssign l).importLit = s.importLit ∧ (s.extendAssign l).importBits = s.importBits ∧
    (s.extendAssign l).asg = s.asg ∧ (s.extendAssign l).eliminated.size = s.eliminated.size := by
  unfold extendAssign; exact ⟨rfl, rfl, rfl, rfl, by simp⟩

theorem extendAssign_ev (s : Solver) (l : Int) :
    (s.extendAssign l).exportMap = s.exportMap ∧ (s.extendAssign l).vars = s.vars := ⟨rfl, rfl⟩

theorem view_extendAssign {s : Solver} (hS : ExtS s) {l : Int} (hl0 : l ≠ 0) (hE : s.ElimImp l.natAbs) :
    (s.extendAssign l).view = Ext.set s.view l := by
  funext e
  have hp := hS.pos _ hE
  unfold Ext.set
  by_cases ee : e = l.natAbs
  · subst ee
    rw [ite_eq_left rfl]
    have hE' : (s.extendAssign l).ElimImp l.natAbs := hE
    rw [view_elim hE']
    show decV ((s.eliminated.set! (s.importLit.get! l.natAbs).toNat (if l < 0 then VAL_FALSE else VAL_TRUE)).get!
      (s.importLit.get! l.natAbs).toNat) = _
    rw [ByteArray.get!_set!_self _ _ _ hp]
    by_cases hl : l < 0
    · have : ¬ 0 < l := by omega
      simp [hl, this, decV, VAL_FALSE, VAL_TRUE]
    · have : 0 < l ∨ l = 0 := by omega
      rcases this with h | h
      · simp [hl, h, decV, VAL_TRUE]
      · exact absurd h hl0
  · rw [ite_eq_right ee]
    unfold view
    show (if (s.importBits.get! e &&& ImportBits.imported) = 0 then some false
      else if (s.importBits.get! e &&& ImportBits.eliminated) ≠ 0 then
        decV ((s.eliminated.set! (s.importLit.get! l.natAbs).toNat (if l < 0 then VAL_FALSE else VAL_TRUE)).get!
          (s.importLit.get! e).toNat)
      else some (s.value (s.importLit.get! e) == VAL_TRUE)) = _
    split
    · rfl
    · split
      · rename_i h1 h2
        have hEe : s.ElimImp e := ⟨h1, h2⟩
        have hne : (s.importLit.get! e).toNat ≠ (s.importLit.get! l.natAbs).toNat := by
          intro hc; exact ee (hS.inj _ _ hEe hE (UInt32.toNat_inj.mp hc))
        rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm hne)]
      · rfl

theorem ExtS.assign {s : Solver} (hS : ExtS s) (l : Int) : ExtS (s.extendAssign l) := by
  obtain ⟨f1, f2, f3, _, f5⟩ := extendAssign_fields s l
  exact hS.congr f1 f2 f3 f5 (extendAssign_ev s l).1 (extendAssign_ev s l).2

theorem ExtV.assign {s : Solver} (hS : ExtS s) (hV : ExtV s) {l : Int} (hE : s.ElimImp l.natAbs) :
    ExtV (s.extendAssign l) := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := extendAssign_fields s l
  have eI : ∀ e, (s.extendAssign l).Imported e ↔ s.Imported e := fun e => by unfold Imported; rw [f3]
  have eE : ∀ e, (s.extendAssign l).ElimImp e ↔ s.ElimImp e := fun e => by unfold ElimImp; rw [f3]
  refine ⟨fun e he => ?_, fun e => ?_⟩
  · have he' := (eE e).mp he
    rw [f2]
    have hel : (s.extendAssign l).eliminated =
        s.eliminated.set! (s.importLit.get! l.natAbs).toNat (if l < 0 then VAL_FALSE else VAL_TRUE) := rfl
    rw [hel]
    by_cases hq : (s.importLit.get! e).toNat = (s.importLit.get! l.natAbs).toNat
    · rw [hq, ByteArray.get!_set!_self _ _ _ (hS.pos _ hE)]
      by_cases hl : l < 0
      · rw [ite_eq_left hl]; exact Or.inr (Or.inr rfl)
      · rw [ite_eq_right hl]; exact Or.inr (Or.inl rfl)
    · rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm hq)]; exact hV.dom e he'
  · intro hx hl
    rw [f1] at hx
    have hl' : s.LiveImp e.lit.natAbs := (eI _).mp hl
    rw [f2]; unfold value; rw [f4]; exact hV.live e hx hl'

theorem toList_take_succ_reverse (a : Array Extension) (p : Nat) (hp : p < a.size) :
    (a.toList.take (p + 1)).reverse = a[p]! :: (a.toList.take p).reverse := by
  rw [List.take_add_one, List.reverse_append]
  have : a.toList[p]? = some a[p]! := by
    rw [List.getElem?_eq_getElem (by simpa using hp)]
    simp [getElem!_pos a p hp]
  rw [this]; rfl

/-- The extension loop of the port runs the abstract extension. -/
theorem extendLoop_ext : ∀ (p : Nat) (s : Solver) (acc : List Int) (sat : Bool) (pos : UInt32) (el : Int),
    ExtS s → ExtV s → p ≤ s.extend.size → AccOK s acc sat pos el →
    Ext.ExtL (s.extend.toList.take p).reverse acc s.view (s.extendLoop p sat pos el).view := by
  intro p
  induction p with
  | zero => intro s acc sat pos el _ _ _ _; simpa [extendLoop] using Ext.ExtL.nil acc s.view
  | succ p ih =>
    intro s acc sat pos el hS hV hp hA
    have hmem : s.extend[p]! ∈ s.extend.toList := by
      rw [getElem!_pos s.extend p (by omega)]; exact Array.getElem_mem_toList _
    obtain ⟨hl0, hli⟩ := hS.lits _ hmem
    rw [toList_take_succ_reverse _ _ (by omega)]
    unfold extendLoop
    dsimp only
    generalize hR : (if sat = true then (true, pos, el) else s.extendExamine s.extend[p]!.lit pos el) = R
    obtain ⟨sat', pos', el'⟩ := R
    have hA' : AccOK s (s.extend[p]!.lit :: acc) sat' pos' el' := by
      by_cases hs : sat = true
      · rw [ite_eq_left hs] at hR
        simp only [Prod.mk.injEq] at hR; obtain ⟨rfl, rfl, rfl⟩ := hR
        obtain ⟨l, hl, hv⟩ := hA.1 hs
        exact ⟨fun _ => ⟨l, List.mem_cons_of_mem _ hl, hv⟩, fun h => absurd h (by simp)⟩
      · rw [ite_eq_right hs] at hR
        have hsf : sat = false := by simpa using hs
        rw [hsf] at hA
        have := examine_spec hV hA hl0 hli ⟨_, hmem, rfl⟩
        rw [hR] at this; exact this
    dsimp only
    generalize hx : s.extend[p]! = x at hA' hmem hl0 hli ⊢
    obtain ⟨b, l⟩ := x
    dsimp only at hA' hl0 hli ⊢
    cases b with
    | false =>
      exact Ext.ExtL.lit (ih s _ sat' pos' el' hS hV (by omega) hA')
    | true =>
      have hwE : s.ElimImp l.natAbs := hS.wit _ hmem rfl
      generalize hs' : (if sat' = true then s
        else if (el' != 0 && el' != l) = true then s.extendAssign el' else s.extendAssign l) = s'
      have hfr : s'.extend = s.extend ∧ ExtS s' ∧ ExtV s' ∧ Ext.Step (l :: acc) l s.view s'.view := by
        by_cases hs : sat' = true
        · rw [ite_eq_left hs] at hs'; subst hs'
          exact ⟨rfl, hS, hV, Or.inl ⟨hA'.1 hs, rfl⟩⟩
        · rw [ite_eq_right hs] at hs'
          have hsf : sat' = false := by simpa using hs
          obtain ⟨n1, n2, n3⟩ := hA'.2 hsf
          by_cases hc : (el' != 0 && el' != l) = true
          · rw [ite_eq_left hc] at hs'; subst hs'
            have hc' : el' ≠ 0 := by simp only [Bool.and_eq_true, bne_iff_ne] at hc; exact hc.1
            obtain ⟨m1, m2, m3, _⟩ := n3 hc'
            exact ⟨(extendAssign_fields s el').1, hS.assign el', hV.assign hS m3,
              Or.inr (Or.inl ⟨n1, el', m1, m2, view_extendAssign hS hc' m3⟩)⟩
          · rw [ite_eq_right hc] at hs'; subst hs'
            refine ⟨(extendAssign_fields s l).1, hS.assign l, hV.assign hS hwE, ?_⟩
            by_cases h0 : el' = 0
            · refine Or.inr (Or.inr ⟨fun y hy => ?_, view_extendAssign hS hl0 hwE⟩)
              have a1 := n1 y hy
              have a2 := n2 h0 y hy
              cases e : Ext.val s.view y with
              | none => exact absurd e a2
              | some c => cases c
                          · rfl
                          · exact absurd e a1
            · have hel : el' = l := by
                simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at hc
                exact hc h0
              obtain ⟨m1, m2, _, _⟩ := n3 h0
              rw [hel] at m1 m2
              exact Or.inr (Or.inl ⟨n1, l, m1, m2, view_extendAssign hS hl0 hwE⟩)
      obtain ⟨e1, hS', hV', hst⟩ := hfr
      refine Ext.ExtL.wit hst ?_
      have := ih s' [] false UINT_MAX 0 hS' hV' (by rw [e1]; omega) (accOK_nil s')
      rw [e1] at this; exact this

/-! ### The extension and the model -/

theorem undo_eliminated {s : Solver} (hC : s.etrail.size = 0) :
    s.undoEliminatedAssignment.eliminated = s.eliminated := by
  unfold undoEliminatedAssignment; simp [hC]

/-- The extension of the port runs the abstract extension of the whole stack. -/
theorem extendIfNeeded_ext {s : Solver} (hS : ExtS s) (hC : EClean s)
    (hL : ∀ x ∈ s.extend.toList, s.LiveImp x.lit.natAbs →
      s.value (s.importLit.get! x.lit.natAbs) = VAL_TRUE ∨ s.value (s.importLit.get! x.lit.natAbs) = VAL_FALSE) :
    Ext.ExtL s.extTop [] s.view s.extendIfNeeded.view := by
  unfold extendIfNeeded
  by_cases hx : (!s.extended && s.extend.size != 0) = true
  · rw [ite_eq_left hx]
    unfold extendSolution
    dsimp only
    generalize hs2 : ({ s with extended := true } : Solver).undoEliminatedAssignment = s2
    have e2 : s2.extend = s.extend ∧ s2.importLit = s.importLit ∧ s2.importBits = s.importBits ∧ s2.asg = s.asg ∧
        s2.eliminated = s.eliminated := by
      rw [← hs2]
      exact ⟨rfl, rfl, rfl, rfl, undo_eliminated (s := ({ s with extended := true } : Solver)) hC.2.1⟩
    obtain ⟨g1, g2, g3, g4, g5⟩ := e2
    have hv2 : s2.view = s.view := by funext e; unfold view value; rw [g2, g3, g4, g5]
    have hS2 : ExtS s2 := hS.congr g1 g2 g3 (by rw [g5]) (by rw [← hs2]; rfl) (by rw [← hs2]; rfl)
    have hV2 : ExtV s2 := by
      have eI : ∀ e, s2.Imported e ↔ s.Imported e := fun e => by unfold Imported; rw [g3]
      refine ⟨fun e _ => Or.inl (by rw [g5]; exact hC.2.2 _), fun x hx hl => ?_⟩
      rw [g1] at hx
      have hl' : s.LiveImp x.lit.natAbs := (eI _).mp hl
      unfold value; rw [g4, g2]; exact hL x hx hl'
    have := extendLoop_ext s2.extend.size s2 [] false UINT_MAX 0 hS2 hV2 (Nat.le_refl _) (accOK_nil s2)
    have ht : (s2.extend.toList.take s2.extend.size).reverse = s.extTop := by
      rw [g1]; unfold extTop; rw [← Array.length_toList, List.take_length]
    rw [hv2, ht] at this
    exact this
  · rw [ite_eq_right hx]
    have h0 : s.extend.size = 0 := by
      simp only [hC.1, Bool.not_false, Bool.true_and, bne_iff_ne, ne_eq, Decidable.not_not] at hx; exact hx
    have : s.extTop = [] := by unfold extTop; simp [Array.toList_eq_nil_iff.mpr (Array.size_eq_zero_iff.mp h0)]
    rw [this]; exact Ext.ExtL.nil [] s.view

theorem extendLoop_fields : ∀ (p : Nat) (s : Solver) (sat : Bool) (pos : UInt32) (el : Int),
    (s.extendLoop p sat pos el).importLit = s.importLit ∧ (s.extendLoop p sat pos el).importBits = s.importBits ∧
    (s.extendLoop p sat pos el).asg = s.asg ∧ (s.extendLoop p sat pos el).extend = s.extend ∧
    (s.extendLoop p sat pos el).eliminated.size = s.eliminated.size := by
  intro p
  induction p with
  | zero => intro s _ _ _; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ p ih =>
    intro s sat pos el
    unfold extendLoop
    dsimp only
    generalize (if sat = true then (true, pos, el) else s.extendExamine s.extend[p]!.lit pos el) = R
    obtain ⟨sat', pos', el'⟩ := R
    dsimp only
    split
    · generalize hs' : (if sat' = true then s
        else if (el' != 0 && el' != s.extend[p]!.lit) = true then s.extendAssign el' else s.extendAssign s.extend[p]!.lit) = s'
      have h' : s'.importLit = s.importLit ∧ s'.importBits = s.importBits ∧ s'.asg = s.asg ∧ s'.extend = s.extend ∧
          s'.eliminated.size = s.eliminated.size := by
        rw [← hs']
        split
        · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · split
          · obtain ⟨a, b, c, d, e⟩ := extendAssign_fields s el'; exact ⟨b, c, d, a, e⟩
          · obtain ⟨a, b, c, d, e⟩ := extendAssign_fields s s.extend[p]!.lit; exact ⟨b, c, d, a, e⟩
      obtain ⟨a1, a2, a3, a4, a5⟩ := ih s' false UINT_MAX 0
      exact ⟨a1.trans h'.1, a2.trans h'.2.1, a3.trans h'.2.2.1, a4.trans h'.2.2.2.1, a5.trans h'.2.2.2.2⟩
    · exact ih s sat' pos' el'

theorem extendLoop_ev : ∀ (p : Nat) (s : Solver) (sat : Bool) (pos : UInt32) (el : Int),
    (s.extendLoop p sat pos el).exportMap = s.exportMap ∧ (s.extendLoop p sat pos el).vars = s.vars := by
  intro p
  induction p with
  | zero => intro s _ _ _; exact ⟨rfl, rfl⟩
  | succ p ih =>
    intro s sat pos el
    unfold extendLoop
    dsimp only
    generalize (if sat = true then (true, pos, el) else s.extendExamine s.extend[p]!.lit pos el) = R
    obtain ⟨sat', pos', el'⟩ := R
    dsimp only
    split
    · generalize hs' : (if sat' = true then s
        else if (el' != 0 && el' != s.extend[p]!.lit) = true then s.extendAssign el' else s.extendAssign s.extend[p]!.lit) = s'
      have h' : s'.exportMap = s.exportMap ∧ s'.vars = s.vars := by
        rw [← hs']
        split
        · exact ⟨rfl, rfl⟩
        · split
          · exact extendAssign_ev s el'
          · exact extendAssign_ev s s.extend[p]!.lit
      obtain ⟨a1, a2⟩ := ih s' false UINT_MAX 0
      exact ⟨a1.trans h'.1, a2.trans h'.2⟩
    · exact ih s sat' pos' el'

theorem extendIfNeeded_ev (t : Solver) : t.extendIfNeeded.exportMap = t.exportMap ∧ t.extendIfNeeded.vars = t.vars := by
  unfold extendIfNeeded
  split
  · unfold extendSolution
    dsimp only
    exact extendLoop_ev _ _ false UINT_MAX 0
  · exact ⟨rfl, rfl⟩

theorem foldl_set_size (f : Nat → Nat) : ∀ (L : List Nat) (ev : ByteArray),
    (L.foldl (fun ev i => ev.set! (f i) 0) ev).size = ev.size := by
  intro L
  induction L with
  | nil => intro ev; rfl
  | cons i L ih => intro ev; rw [List.foldl_cons, ih]; simp

theorem extendIfNeeded_fields (t : Solver) : t.extendIfNeeded.importLit = t.importLit ∧
    t.extendIfNeeded.importBits = t.importBits ∧ t.extendIfNeeded.asg = t.asg ∧ t.extendIfNeeded.extend = t.extend ∧
    t.extendIfNeeded.eliminated.size = t.eliminated.size := by
  unfold extendIfNeeded
  split
  · unfold extendSolution
    dsimp only
    obtain ⟨a1, a2, a3, a4, a5⟩ := extendLoop_fields
      ({ t with extended := true } : Solver).undoEliminatedAssignment.extend.size
      ({ t with extended := true } : Solver).undoEliminatedAssignment false UINT_MAX 0
    refine ⟨a1, a2, a3, a4, ?_⟩
    rw [a5]
    unfold undoEliminatedAssignment
    exact foldl_set_size _ _ _
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The satisfying assignment of a satisfying end state. -/
theorem tauOf_ok {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : SATState Φ s0 t) : TauOK t (tauOf t) := by
  have ht := h.inv
  have hcore := ht.core
  refine ⟨tauOf_neg hcore.valCons, fun d hd => ?_, fun x hx => tauOf_true hx.1⟩
  obtain ⟨x, hx, hxt⟩ := db_satisfied hcore.valCons hcore.trueOnTrail hcore.lvlVar h.prop h.invS
    (dbAssigned_of_complete ht h.act h.unassigned) (dbLen_of_sinv ht) (InDB_of_InIrrDB hd)
  exact ⟨x, hx, tauOf_true hxt⟩

/-- The model read by `kissat_value` completes the partial assignment of the external variables
  (variable `0` is not read). -/
theorem model_completes {s : Solver} (hS : ExtS s)
    (hdom : ∀ x : Lit, s.value x = 0 ∨ s.value x = VAL_TRUE ∨ s.value x = VAL_FALSE) :
    Ext.Completes s.view (fun e => if e = 0 then (s.view 0).getD false else Decidable.decide (s.valueOf e > 0)) := by
  intro e b he
  by_cases e0 : e = 0
  · subst e0; simp [he]
  · show (if e = 0 then (s.view 0).getD false else Decidable.decide (s.valueOf ↑e > 0)) = b
    rw [ite_eq_right e0]
    unfold valueOf
    have hn : (e : Int).natAbs = e := by omega
    rw [hn]
    unfold view at he
    by_cases hi : (s.importBits.get! e &&& ImportBits.imported) = 0
    · rw [ite_eq_left hi] at he
      simp only [Option.some.injEq] at he; subst he
      by_cases hs : e ≥ s.importLit.size
      · simp [hs]
      · simp [hs, hi]
    · rw [ite_eq_right hi] at he
      have hsz : ¬ e ≥ s.importLit.size := by have := hS.size e hi; omega
      have hi' : (s.importBits.get! e &&& ImportBits.imported == 0) = false := by simpa using hi
      simp only [hsz, ite_false, hi', Bool.false_eq_true]
      have hpos : ¬ (e : Int) < 0 := by omega
      by_cases hel : (s.importBits.get! e &&& ImportBits.eliminated) ≠ 0
      · rw [ite_eq_left hel] at he
        have hel' : (s.importBits.get! e &&& ImportBits.eliminated != 0) = true := by simpa using hel
        simp only [hel', ite_true, hpos, ite_false]
        generalize s.eliminated.get! (s.importLit.get! e).toNat = w at he ⊢
        unfold decV at he
        by_cases w1 : w = VAL_TRUE
        · subst w1; simp at he; subst he; simp [VAL_TRUE, vFalse]; (try omega)
        · by_cases w2 : w = VAL_FALSE
          · subst w2; simp [VAL_FALSE, VAL_TRUE] at he; subst he; simp [VAL_FALSE, vFalse]; (try omega)
          · simp [w1, w2] at he
      · rw [ite_eq_right hel] at he
        have hel' : (s.importBits.get! e &&& ImportBits.eliminated != 0) = false := by simpa using hel
        simp only [hel', Bool.false_eq_true, ite_false, hpos]
        simp only [Option.some.injEq] at he
        subst he
        rcases hdom (s.importLit.get! e) with h0 | h1 | h2
        · simp [h0, VAL_TRUE]
        · simp [h1, VAL_TRUE, vFalse]; (try omega)
        · simp [h2, VAL_TRUE, VAL_FALSE, vFalse]; (try omega)

/-- A satisfying end state yields a model of every covered input after the extension. -/
theorem sat_final {Φ : (Nat → Bool) → Prop} {F : CNF Nat} {s0 t : Solver} (h : SATState Φ s0 t)
    (hcov : CovS F s0) : F.Sat (modelOf t.extendIfNeeded) := by
  have hcv : CovS F t := h.cov F hcov
  have hcore := h.inv.core
  have hS : ExtS t := h.imp.2.2.1
  have hC : EClean t := h.imp.2.2.2.1
  have hL' : ∀ x ∈ t.extend.toList, t.LiveImp x.lit.natAbs →
      t.value (t.importLit.get! x.lit.natAbs) = VAL_TRUE ∨ t.value (t.importLit.get! x.lit.natAbs) = VAL_FALSE := by
    intro x hx hl
    have hlt := (h.imp.1 _ hl).2.1
    have hv : t.ValidLit (t.importLit.get! x.lit.natAbs) := hlt
    rcases assigned_of_complete h.inv h.act h.unassigned hv (h.act.ext x hx hl hlt) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  have hE := extendIfNeeded_ext hS hC hL'
  -- the end state satisfies the irredundant clauses and the root-level units
  have hG : ∀ α, Ext.Completes t.view α → t.GS α := by
    intro α hα
    refine ⟨tauOf t, tauOf_ok h, fun e he => ?_⟩
    have := hα e _ (view_live he)
    rw [this]
    have hdom := hcore.domain (t.importLit.get! e).toNat
    have hpos : t.value (t.importLit.get! e) = 0 → NEGATED (t.importLit.get! e) = false := fun h0 =>
      importLit_pos hcore h.act.units he ⟨fun ht => by unfold IsTrue value at *; rw [h0] at ht; exact absurd ht (by decide),
        fun ht => by
          have hf : t.IsFalse (t.importLit.get! e) := by
            have := (hcore.valCons (NOT (t.importLit.get! e))).1.mp ht; rwa [NOT_NOT] at this
          unfold IsFalse value at *; rw [h0] at hf; exact absurd hf (by decide)⟩
    unfold tauOf
    generalize hx : t.importLit.get! e = x at hdom hpos ⊢
    rcases hdom with h0 | h1 | h2
    · have hneg := hpos (by unfold value; exact h0)
      simp [value, h0, hneg, VAL_TRUE]
    · simp [value, h1]
    · have hT : t.IsTrue (NOT x) := (hcore.valCons (NOT x)).1.mpr (by rw [NOT_NOT]; exact h2)
      unfold IsTrue at hT
      simp [value, h2, hT, VAL_FALSE, VAL_TRUE]
  -- the extended state
  generalize hs' : t.extendIfNeeded = s' at hE ⊢
  have e' : s'.importLit = t.importLit ∧ s'.importBits = t.importBits ∧ s'.asg = t.asg ∧ s'.extend = t.extend ∧
      s'.eliminated.size = t.eliminated.size := by
    rw [← hs']; exact extendIfNeeded_fields t
  have hS' : ExtS s' := hS.congr e'.2.2.2.1 e'.1 e'.2.1 e'.2.2.2.2
    (by rw [← hs']; exact (extendIfNeeded_ev t).1) (by rw [← hs']; exact (extendIfNeeded_ev t).2)
  have hdom : ∀ x : Lit, s'.value x = 0 ∨ s'.value x = VAL_TRUE ∨ s'.value x = VAL_FALSE := fun x => by
    unfold value; rw [e'.2.2.1]; exact hcore.domain x.toNat
  have hSat := hcv t.view s'.view hG hE _ (model_completes hS' hdom)
  rw [CNF.sat_iff_all_mem_sat]
  intro c hcF
  have hc : c ∈ F.clauses.toList := by simpa [CNF.Internal.mem_iff] using hcF
  rw [CNF.Clause.sat_iff_exists_mem_eq]
  obtain ⟨l, hl, hv⟩ := hSat c hc
  refine ⟨l, hl, ?_⟩
  simp only [Nat.add_one_ne_zero, ite_false] at hv
  unfold modelOf; exact hv

/-! ### The coverage after the import -/

theorem extL_noblock : ∀ (L : List Extension) (acc : List Int) (ρ ρ' : Ext.PA),
    (∀ x ∈ L, x.blocking = false) → Ext.ExtL L acc ρ ρ' → ρ' = ρ := by
  intro L
  induction L with
  | nil => intro acc ρ ρ' _ h; cases h; rfl
  | cons x L ih =>
    intro acc ρ ρ' hb h
    cases h with
    | lit h => exact ih _ ρ ρ' (fun y hy => hb y (List.mem_cons_of_mem _ hy)) h
    | wit _ _ => exact absurd (hb _ (List.mem_cons_self ..)) (by simp)

/-- Without eliminated variables, the coverage of the input is the coverage by the irredundant
  clauses and the root-level units. -/
theorem covS_of_covI {F : CNF Nat} {s : Solver} (hne : ∀ e, ¬ s.ElimImp e) (himp : ImportOK s)
    (h : CovI F s) : CovS F s := by
  intro ρ ρ' hG hE α hα
  have hb : ∀ x ∈ s.extTop, x.blocking = false := by
    intro x hx
    unfold extTop at hx; rw [List.mem_reverse, Array.mem_toList_iff] at hx
    cases e : x.blocking
    · rfl
    · exact absurd (himp.2.2.1.wit x (Array.mem_toList_iff.mpr hx) e) (hne _)
  rw [extL_noblock _ _ _ _ hb hE] at hα
  obtain ⟨τ, hτ, hag⟩ := hG α hα
  intro c hc
  rcases h c hc with ⟨v, hp, hn⟩ | h2
  · cases hav : α (v + 1)
    · exact ⟨(v, false), hn, hav⟩
    · exact ⟨(v, true), hp, hav⟩
  · obtain ⟨l, hl, hi, ht⟩ := h2 τ hτ
    refine ⟨l, hl, ?_⟩
    rw [hag _ hi]
    unfold cnfLit at ht
    cases hl2 : l.2
    · rw [hl2] at ht; simp only [Bool.false_eq_true, ite_false] at ht
      rw [hτ.neg] at ht; simpa using ht
    · rw [hl2] at ht; simpa using ht

end Solver
end LeanKissat
