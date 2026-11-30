import LeanKissat.Proofs.SubstElim

/-!
# The equivalences on the extension stack

`remove_representative_equivalences` pushes, for an eliminated literal `x` with representative `r`
(external literals `wl` and `rl`), the clauses `¬x ∨ r` and `x ∨ ¬r` (or `x` alone, or only one of
them when `r` is fixed). Running them sets `x` to the value of `r` (`rec_equivA` … `rec_equivD`).
-/

namespace LeanKissat
namespace Ext
open Std.Sat

section Equiv
variable {F : CNF Nat} {L : List Extension} {G : (Nat → Bool) → Prop} {wl rl : Int}

/-- `α` with the variable `e` set to `b`. -/
def upd (α : Nat → Bool) (e : Nat) (b : Bool) : Nat → Bool := fun i => if i = e then b else α i

theorem flip_eq (α : Nat → Bool) (w : Int) : flip α w = upd α w.natAbs (decide (0 < w)) := rfl

theorem tval_upd_ne (α : Nat → Bool) {e : Nat} (b : Bool) {l : Int} (h : l.natAbs ≠ e) :
    tval (upd α e b) l = tval α l := by
  unfold tval upd; rw [ite_eq_right h]

theorem tval_flip_self (α : Nat → Bool) {w : Int} (h : w ≠ 0) : tval (flip α w) w = true := by
  unfold tval flip; rw [ite_eq_left rfl]
  by_cases hp : 0 < w
  · have : ¬ w < 0 := by omega
    simp [hp, this]
  · have : w < 0 := by omega
    simp [hp, this]

theorem tval_neg (α : Nat → Bool) (l : Int) (h : l ≠ 0) : tval α (-l) = !tval α l := by
  unfold tval
  rw [Int.natAbs_neg]
  by_cases hp : l < 0
  · have : ¬ -l < 0 := by omega
    rw [ite_eq_right this, ite_eq_left hp]; simp
  · have : -l < 0 := by omega
    rw [ite_eq_left this, ite_eq_right hp]

theorem tval_flip_neg (α : Nat → Bool) {w : Int} (h : w ≠ 0) : tval (flip α (-w)) w = false := by
  have := tval_flip_self α (w := -w) (by omega)
  rw [tval_neg _ _ (by omega)] at this
  simpa using this

theorem tval_flip_ne (α : Nat → Bool) {w l : Int} (h : l.natAbs ≠ w.natAbs) : tval (flip α w) l = tval α l := by
  rw [flip_eq]; exact tval_upd_ne α _ h

theorem csat_pair {a b : Int} {α : Nat → Bool} : CSat [a, b] α ↔ tval α a = true ∨ tval α b = true := by
  unfold CSat; simp

theorem csat_single {a : Int} {α : Nat → Bool} : CSat [a] α ↔ tval α a = true := by
  unfold CSat; simp

/-- Fixed true representative: the stack gets the unit `x` (`⟨true, wl⟩`). -/
theorem rec_equivC (hR : Rec F L (fun α => G α ∧ tval α wl = tval α rl)) (hw0 : wl ≠ 0)
    (hne : rl.natAbs ≠ wl.natAbs) (hind : ∀ α b, G α → G (upd α wl.natAbs b))
    (hr : ∀ α, G α → tval α rl = true) :
    Rec F (([] : List Int).map (fun l => (⟨false, l⟩ : Extension)) ++ ⟨true, wl⟩ :: L) G := by
  refine rec_push hR (by simp [hw0]) (fun α hG hC => ⟨hG, ?_⟩) (fun α hG hC => ⟨?_, ?_⟩)
  · rw [hr α hG]; simpa [csat_single] using hC
  · rw [flip_eq]; exact hind α _ hG
  · rw [tval_flip_self α hw0, tval_flip_ne α hne, hr α hG]

/-- Fixed false representative: the stack gets the unit `¬x` (`⟨true, -wl⟩`). -/
theorem rec_equivD (hR : Rec F L (fun α => G α ∧ tval α wl = tval α rl)) (hw0 : wl ≠ 0)
    (hne : rl.natAbs ≠ wl.natAbs) (hind : ∀ α b, G α → G (upd α wl.natAbs b))
    (hr : ∀ α, G α → tval α rl = false) :
    Rec F (([] : List Int).map (fun l => (⟨false, l⟩ : Extension)) ++ ⟨true, -wl⟩ :: L) G := by
  have hne' : rl.natAbs ≠ (-wl).natAbs := by rw [Int.natAbs_neg]; exact hne
  refine rec_push hR (by simp; omega) (fun α hG hC => ⟨hG, ?_⟩) (fun α hG hC => ⟨?_, ?_⟩)
  · rw [hr α hG]
    have := csat_single.mp (by simpa using hC)
    rw [tval_neg α wl hw0] at this; simpa using this
  · rw [flip_eq, Int.natAbs_neg]; exact hind α _ hG
  · rw [tval_flip_neg α hw0, tval_flip_ne α hne', hr α hG]

/-- Unassigned representative, without incremental solving: the clause `¬x ∨ r`, then the unit
  `x`. -/
theorem rec_equivB (hR : Rec F L (fun α => G α ∧ tval α wl = tval α rl)) (hw0 : wl ≠ 0) (hr0 : rl ≠ 0)
    (hne : rl.natAbs ≠ wl.natAbs) (hind : ∀ α b, G α → G (upd α wl.natAbs b)) :
    Rec F (([] : List Int).map (fun l => (⟨false, l⟩ : Extension)) ++ ⟨true, wl⟩ ::
      ([rl].map (fun l => (⟨false, l⟩ : Extension)) ++ ⟨true, -wl⟩ :: L)) G := by
  have hne' : rl.natAbs ≠ (-wl).natAbs := by rw [Int.natAbs_neg]; exact hne
  have hmid : Rec F ([rl].map (fun l => (⟨false, l⟩ : Extension)) ++ ⟨true, -wl⟩ :: L)
      (fun α => G α ∧ tval α wl = true) := by
    refine rec_push hR (by simp; omega) (fun α hG hC => ⟨hG.1, ?_⟩) (fun α hG hC => ⟨?_, ?_⟩)
    · have := csat_pair.mp (by simpa using hC)
      rw [tval_neg α wl hw0, hG.2] at this
      rw [hG.2]; simpa using this
    · rw [flip_eq, Int.natAbs_neg]; exact hind α _ hG.1
    · have := hC; rw [show ((-wl) :: [rl].reverse) = [-wl, rl] by simp, csat_pair] at this
      rw [tval_neg α wl hw0, hG.2] at this
      have hrl : tval α rl = false := by simpa using this
      rw [tval_flip_neg α hw0, tval_flip_ne α hne', hrl]
  refine rec_push hmid (by simp [hw0]) (fun α hG hC => ⟨hG, ?_⟩) (fun α hG hC => ⟨?_, ?_⟩)
  · simpa [csat_single] using hC
  · rw [flip_eq]; exact hind α _ hG
  · exact tval_flip_self α hw0

/-- Unassigned representative, incremental solving: the clauses `¬x ∨ r` and `x ∨ ¬r`. -/
theorem rec_equivA (hR : Rec F L (fun α => G α ∧ tval α wl = tval α rl)) (hw0 : wl ≠ 0) (hr0 : rl ≠ 0)
    (hne : rl.natAbs ≠ wl.natAbs) (hind : ∀ α b, G α → G (upd α wl.natAbs b)) :
    Rec F ([-rl].map (fun l => (⟨false, l⟩ : Extension)) ++ ⟨true, wl⟩ ::
      ([rl].map (fun l => (⟨false, l⟩ : Extension)) ++ ⟨true, -wl⟩ :: L)) G := by
  have hne' : rl.natAbs ≠ (-wl).natAbs := by rw [Int.natAbs_neg]; exact hne
  have hmid : Rec F ([rl].map (fun l => (⟨false, l⟩ : Extension)) ++ ⟨true, -wl⟩ :: L)
      (fun α => G α ∧ (tval α rl = true → tval α wl = true)) := by
    refine rec_push hR (by simp; omega) (fun α hG hC => ⟨hG.1, ?_⟩) (fun α hG hC => ⟨?_, ?_⟩)
    · have := csat_pair.mp (by simpa using hC)
      rw [tval_neg α wl hw0] at this
      cases h1 : tval α wl <;> cases h2 : tval α rl <;> simp_all
    · rw [flip_eq, Int.natAbs_neg]; exact hind α _ hG.1
    · have := hC; rw [show ((-wl) :: [rl].reverse) = [-wl, rl] by simp, csat_pair] at this
      rw [tval_neg α wl hw0] at this
      have hrl : tval α rl = false := by simp at this; exact this.2
      rw [tval_flip_neg α hw0, tval_flip_ne α hne', hrl]
  have hne'' : (-rl).natAbs ≠ wl.natAbs := by rw [Int.natAbs_neg]; exact hne
  refine rec_push hmid (by simp; omega) (fun α hG hC => ⟨hG, ?_⟩) (fun α hG hC => ⟨?_, ?_⟩)
  · have := csat_pair.mp (by simpa using hC)
    rw [tval_neg α rl hr0] at this
    intro h; rw [h] at this; simpa using this
  · rw [flip_eq]; exact hind α _ hG
  · intro _; exact tval_flip_self α hw0

end Equiv

end Ext
end LeanKissat

namespace LeanKissat
namespace Solver

section Push
variable {Φ : (Nat → Bool) → Prop}

theorem sh_upd4 (M : Solver) (A0 : Arena) (hM : M.arena = A0) (L : U32Vec) (B E : ByteArray) (A : Asg) :
    sh { M with importLit := L, importBits := B, eliminated := E, asg := A } =
      { ({ M with arena := gAll A0 } : Solver) with importLit := L, importBits := B, eliminated := E, asg := A } := by
  unfold sh; dsimp only; rw [hM]

theorem sh_markElim (s : Solver) (x : UInt32) : sh (s.markEliminatedVariable x) = (sh s).markEliminatedVariable x := by
  rw [markElim_eq, markElim_eq]
  have h1 : (meF (sh s) x) = { meF s x with arena := gAll s.arena } := by
    unfold meF deactivateVariable sh; simp only [setVarFlag]; split <;> rfl
  rw [h1, sh_upd4 _ _ (meF_same s x).arena]
  rfl

theorem sh_pushWitness (s : Solver) (l : Lit) : sh (s.pushWitnessLiteral l) = (sh s).pushWitnessLiteral l := rfl

theorem sh_pushClause (s : Solver) (l : Lit) : sh (s.pushClauseLiteral l) = (sh s).pushClauseLiteral l := by
  unfold pushClauseLiteral
  by_cases h : vNeg (s.value l) = true
  · rw [ite_eq_left h, ite_eq_left (show vNeg ((sh s).value l) = true from h)]
  · rw [ite_eq_right h, ite_eq_right (show ¬ vNeg ((sh s).value l) = true from h)]; rfl

theorem sh_weakenBinary (s : Solver) (a b : Lit) : sh (s.weakenBinary a b) = (sh s).weakenBinary a b := by
  unfold weakenBinary; rw [sh_pushClause, sh_pushWitness]

/-- One eliminated variable of `remove_representative_equivalences`. -/
def reBody (repr : Array UInt32) (idx : Nat) (s : Solver) : Solver :=
  let lit := LIT (UInt32.ofNat idx)
  let other := repr[lit.toNat]!
  let s := INC! s substituted
  let s := s.markEliminatedVariable (UInt32.ofNat idx)
  let ov := s.value other
  if s.options.incremental != 0 || ov != 0 then
    let s := if !vPos ov then s.weakenBinary (NOT lit) other else s
    if !vNeg ov then s.weakenBinary lit (NOT other) else s
  else (s.weakenBinary (NOT lit) other).weakenUnit lit

theorem removeEquivalences_eq (repr : Array UInt32) (e : Array Bool) (idx : Nat) (s : Solver) :
    removeEquivalences repr e idx s = if idx < e.size then
      (if !e[idx]! then removeEquivalences repr e (idx + 1) s else removeEquivalences repr e (idx + 1) (reBody repr idx s))
    else s := by
  rw [removeEquivalences]; rfl

theorem sh_reBody (repr : Array UInt32) (idx : Nat) (s : Solver) : sh (reBody repr idx s) = reBody repr idx (sh s) := by
  unfold reBody
  dsimp only
  have h0 : sh (INC! s substituted) = INC! (sh s) substituted := rfl
  rw [← h0, ← sh_markElim]
  generalize (INC! s substituted).markEliminatedVariable (UInt32.ofNat idx) = M
  have hv : ∀ l, (sh M).value l = M.value l := fun _ => rfl
  have ho : (sh M).options = M.options := rfl
  rw [hv, ho]
  split
  · split <;> split <;> simp only [sh_weakenBinary]
  · show sh ((M.weakenBinary _ _).pushWitnessLiteral _) = _
    rw [sh_pushWitness, sh_weakenBinary]; rfl

/-- The clause literal of `push_clause_literal` (none if false). -/
def pcL (s : Solver) (l : Lit) : List Extension := if vNeg (s.value l) then [] else [⟨false, s.exportLiteral l⟩]

theorem weakenBinary_ext (s : Solver) (a b : Lit) :
    s.weakenBinary a b = { s with extend := (s.weakenBinary a b).extend } ∧
    (s.weakenBinary a b).extend.toList = s.extend.toList ++ ⟨true, s.exportLiteral a⟩ :: pcL s b := by
  unfold weakenBinary pushClauseLiteral pushWitnessLiteral pcL
  dsimp only
  split
  · rename_i h
    rw [ite_eq_left (show vNeg (s.value b) = true from h)]
    exact ⟨rfl, by simp⟩
  · rename_i h
    rw [ite_eq_right (show ¬ vNeg (s.value b) = true from h)]
    refine ⟨rfl, ?_⟩
    simp only [Array.toList_push, List.append_assoc, List.cons_append, List.nil_append]; rfl

theorem weakenUnit_ext (s : Solver) (a : Lit) :
    s.weakenUnit a = { s with extend := (s.weakenUnit a).extend } ∧
    (s.weakenUnit a).extend.toList = s.extend.toList ++ [⟨true, s.exportLiteral a⟩] := by
  unfold weakenUnit pushWitnessLiteral; exact ⟨rfl, by simp⟩

theorem weakenBinary_searchInv {s : Solver} (hs : SearchInv Φ s) {a b : Lit} (ha : s.ValidLit a)
    (hae : s.ElimImp (s.exportMap.get! (IDX a).toNat).toNat) (hb : s.ValidLit b)
    (hbn : s.Imported (s.exportMap.get! (IDX b).toNat).toNat → nvF s.flags s.asg (IDX b).toNat = false) :
    SearchInv Φ (s.weakenBinary a b) := by
  have h1 := searchInv_push hs (b := true) ha (fun _ => hae) (fun h => absurd h.2 hae.2)
  unfold weakenBinary pushClauseLiteral
  split
  · exact h1
  · exact searchInv_push (s := { s with extend := s.extend.push ⟨true, s.exportLiteral a⟩ }) h1 (b := false) hb
      (fun h => by simp at h) hbn

theorem weakenUnit_searchInv {s : Solver} (hs : SearchInv Φ s) {a : Lit} (ha : s.ValidLit a)
    (hae : s.ElimImp (s.exportMap.get! (IDX a).toNat).toNat) : SearchInv Φ (s.weakenUnit a) :=
  searchInv_push hs (b := true) ha (fun _ => hae) (fun h => absurd h.2 hae.2)

/-- The hypotheses on the representative of the eliminated variable. -/
structure RepPre (Y : Solver) (x : UInt32) (r : Lit) : Prop where
  valid : Y.ValidLit r
  ne : (IDX r).toNat ≠ x.toNat
  nv : nvF Y.flags Y.asg (IDX r).toNat = false

theorem reBody_searchInv {Y : Solver} (hY : SearchInv Φ Y) (repr : Array UInt32) (idx : Nat)
    (hP : ElimPre Y (UInt32.ofNat idx)) (hR : RepPre Y (UInt32.ofNat idx) (rpA repr (LIT (UInt32.ofNat idx)))) :
    SearchInv Φ (reBody repr idx Y) := by
  have hv30 : Y.vars.toNat < 2 ^ 30 := hY.inv.ws.varsBound
  have hx31 : (UInt32.ofNat idx).toNat < 2 ^ 31 := by have := hP.lt; omega
  generalize hx : UInt32.ofNat idx = x at hP hR hx31
  have hfr : SFr (INC! Y substituted) Y := by sf_rfl
  have hY1 : SearchInv Φ (INC! Y substituted) := hfr.searchInv hY
  have hP1 : ElimPre (INC! Y substituted) x := ⟨hP.lt, hP.act, hP.un, hP.db⟩
  have hM := markElim_searchInv hY1 hP1
  obtain ⟨M0, MI, -, -, -, -, MImp, MEl, -, -, -, -, -, -, Mexp, Mvars, -⟩ :=
    markElim_imp hY1.imp hY1.act.units hY1.act.core hP1.lt hx31 hP1.act
  unfold reBody
  dsimp only
  rw [hx]
  generalize hMd : (INC! Y substituted).markEliminatedVariable x = M at hM MImp MEl Mexp Mvars
  have hvl : ∀ l : Lit, (IDX l).toNat < Y.vars.toNat → M.ValidLit l := fun l hl => by unfold ValidLit; rw [Mvars]; exact hl
  have hxlt : (IDX (LIT x)).toNat < Y.vars.toNat := by rw [IDX_LIT' x hx31]; exact hP.lt
  have hel : ∀ l : Lit, IDX l = x → M.ElimImp (M.exportMap.get! (IDX l).toNat).toNat := by
    intro l hl; rw [hl, Mexp]; exact (MEl _).mpr (Or.inr rfl)
  have hrn : ∀ l : Lit, IDX l = IDX (rpA repr (LIT x)) →
      M.Imported (M.exportMap.get! (IDX l).toNat).toNat → nvF M.flags M.asg (IDX l).toNat = false := by
    intro l hl _
    rw [hl]
    have e := hMd ▸ markElim_eq (INC! Y substituted) x
    have hfl : M.flags = (meF (INC! Y substituted) x).flags := by rw [e]
    have has : M.asg = { Y.asg with unassigned := Y.asg.unassigned - 1 } := by rw [e]
    unfold nvF; rw [hfl, has, (meF_ne _ x _ hR.ne).1]
    have := hR.nv; unfold nvF at this; exact this
  have hrv : (IDX (rpA repr (LIT x))).toNat < Y.vars.toNat := hR.valid
  have W1 := weakenBinary_searchInv hM (hvl _ (by rw [IDX_NOT]; exact hxlt))
    (hel _ (by rw [IDX_NOT, IDX_LIT' x hx31])) (hvl _ hrv) (hrn _ rfl)
  obtain ⟨e1, -⟩ := weakenBinary_ext M (NOT (LIT x)) (rpA repr (LIT x))
  generalize (M.weakenBinary (NOT (LIT x)) (rpA repr (LIT x))).extend = E1 at e1
  rw [e1] at W1
  rw [e1]
  have W2 : ∀ (N : Solver), N = { M with extend := N.extend } → SearchInv Φ N →
      SearchInv Φ (N.weakenBinary (LIT x) (NOT (rpA repr (LIT x)))) := by
    intro N hN hS
    rw [hN] at hS ⊢
    exact weakenBinary_searchInv hS (hvl _ hxlt) (hel _ (IDX_LIT' x hx31))
      (hvl _ (by rw [IDX_NOT]; exact hrv)) (hrn _ (IDX_NOT _))
  split
  · split <;> split
    · exact W2 _ rfl W1
    · exact W2 M rfl hM
    · exact W1
    · exact hM
  · exact weakenUnit_searchInv W1 (hvl _ hxlt) (hel _ (IDX_LIT' x hx31))

theorem exportLiteral_NOT (s : Solver) (l : Lit) : s.exportLiteral (NOT l) = -(s.exportLiteral l) := by
  unfold exportLiteral
  rw [IDX_NOT, NEGATED_NOT']
  dsimp only
  split
  · simp
  · cases NEGATED l <;> simp

theorem wb_facts (M : Solver) (a b : Lit) :
    (M.weakenBinary a b).extend.toList = M.extend.toList ++ ⟨true, M.exportLiteral a⟩ ::
      (if vNeg (M.value b) then [] else [⟨false, M.exportLiteral b⟩]) ∧
    (∀ l, (M.weakenBinary a b).exportLiteral l = M.exportLiteral l) ∧
    (∀ l, (M.weakenBinary a b).value l = M.value l) ∧ (M.weakenBinary a b).options = M.options := by
  obtain ⟨b1, b2⟩ := weakenBinary_ext M a b
  refine ⟨b2, fun l => by rw [b1]; rfl, fun l => by rw [b1]; rfl, by rw [b1]⟩

theorem wu_facts (M : Solver) (a : Lit) :
    (M.weakenUnit a).extend.toList = M.extend.toList ++ [⟨true, M.exportLiteral a⟩] := (weakenUnit_ext M a).2

/-- The extension stack after one eliminated variable. -/
theorem reBody_extTop {s : Solver} (hc : s.Core) (repr : Array UInt32) (idx : Nat) :
    (s.IsTrue (rpA repr (LIT (UInt32.ofNat idx))) → (reBody repr idx s).extTop =
      ⟨true, s.exportLiteral (LIT (UInt32.ofNat idx))⟩ :: s.extTop) ∧
    (s.IsFalse (rpA repr (LIT (UInt32.ofNat idx))) → (reBody repr idx s).extTop =
      ⟨true, -s.exportLiteral (LIT (UInt32.ofNat idx))⟩ :: s.extTop) ∧
    (s.value (rpA repr (LIT (UInt32.ofNat idx))) = 0 → s.options.incremental ≠ 0 → (reBody repr idx s).extTop =
      ⟨false, -s.exportLiteral (rpA repr (LIT (UInt32.ofNat idx)))⟩ :: ⟨true, s.exportLiteral (LIT (UInt32.ofNat idx))⟩ ::
      ⟨false, s.exportLiteral (rpA repr (LIT (UInt32.ofNat idx)))⟩ :: ⟨true, -s.exportLiteral (LIT (UInt32.ofNat idx))⟩ ::
      s.extTop) ∧
    (s.value (rpA repr (LIT (UInt32.ofNat idx))) = 0 → s.options.incremental = 0 → (reBody repr idx s).extTop =
      ⟨true, s.exportLiteral (LIT (UInt32.ofNat idx))⟩ :: ⟨false, s.exportLiteral (rpA repr (LIT (UInt32.ofNat idx)))⟩ ::
      ⟨true, -s.exportLiteral (LIT (UInt32.ofNat idx))⟩ :: s.extTop) := by
  generalize hx : UInt32.ofNat idx = x
  generalize hr : rpA repr (LIT x) = r
  unfold reBody
  dsimp only
  rw [hx, show repr[(LIT x).toNat]! = r from hr]
  generalize hMd : (INC! s substituted).markEliminatedVariable x = M
  have e := hMd ▸ markElim_eq (INC! s substituted) x
  have hext : M.extend = s.extend := by rw [e]; exact (meF_fields _ x).2.2.2.2.2.2.2.2.2.2.2.1
  have hexp : M.exportMap = s.exportMap := by rw [e]; exact (meF_fields _ x).2.2.2.2.2.2.2.1
  have hel : ∀ l, M.exportLiteral l = s.exportLiteral l := fun l => by unfold exportLiteral; rw [hexp]
  have hval : ∀ l, M.value l = s.value l := fun l => by
    unfold value; rw [e]
  have hopt : M.options = s.options := by rw [e]; exact (meF_same _ x).options
  have hEx : ∀ (N : Solver) (L : List Extension), N.extend.toList = s.extend.toList ++ L →
      N.extTop = L.reverse ++ s.extTop := by
    intro N L h; unfold extTop; rw [h]; simp
  have hTF : ∀ l, s.IsTrue l → vPos (s.value l) = true ∧ vNeg (s.value l) = false ∧
      vNeg (s.value (NOT l)) = true := by
    intro l hl
    have hf : s.IsFalse (NOT l) := (hc.valCons l).1.mp hl
    unfold IsTrue at hl; unfold IsFalse at hf; unfold value
    rw [hl, hf]; exact ⟨rfl, rfl, rfl⟩
  have hFT : ∀ l, s.IsFalse l → vPos (s.value l) = false ∧ vNeg (s.value l) = true := by
    intro l hl; unfold IsFalse at hl; unfold value; rw [hl]; exact ⟨rfl, rfl⟩
  have hZ : ∀ l, s.value l = 0 → vPos (s.value l) = false ∧ vNeg (s.value l) = false ∧
      vNeg (s.value (NOT l)) = false := by
    intro l hl
    refine ⟨by rw [hl]; rfl, by rw [hl]; rfl, ?_⟩
    rcases hc.domain (NOT l).toNat with k | k | k
    · show vNeg (s.asg.values.get! _) = false; rw [k]; rfl
    · exfalso; have := (hc.valCons (NOT l)).1.mp k; rw [NOT_NOT] at this
      unfold IsFalse at this; unfold value at hl; rw [hl] at this; exact absurd this (by decide)
    · show vNeg (s.asg.values.get! _) = false; rw [k]
      exfalso; have : s.IsTrue l := (hc.valCons l).1.mpr k
      unfold IsTrue at this; unfold value at hl; rw [hl] at this; exact absurd this (by decide)
  refine ⟨fun ht => ?_, fun hf => ?_, fun h0 hi => ?_, fun h0 hi => ?_⟩
  · obtain ⟨t1, t2, t3⟩ := hTF r ht
    have hne0 : s.value r ≠ 0 := fun h => by rw [h] at t1; exact absurd t1 (by decide)
    rw [hval, hopt, ite_eq_left (by simp [hne0])]
    simp only [t1, t2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
    obtain ⟨w1, -, -, -⟩ := wb_facts M (LIT x) (NOT r)
    rw [hEx _ [⟨true, s.exportLiteral (LIT x)⟩] (by rw [w1, hext, hval, t3, hel]; rfl)]; rfl
  · obtain ⟨f1, f2⟩ := hFT r hf
    have hne0 : s.value r ≠ 0 := fun h => by rw [h] at f2; exact absurd f2 (by decide)
    rw [hval, hopt, ite_eq_left (by simp [hne0])]
    simp only [f1, f2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
    obtain ⟨w1, -, -, -⟩ := wb_facts M (NOT (LIT x)) r
    rw [hEx _ [⟨true, -s.exportLiteral (LIT x)⟩] (by rw [w1, hext, hval, f2, hel, exportLiteral_NOT]; rfl)]; rfl
  · obtain ⟨z1, z2, z3⟩ := hZ r h0
    rw [hval, hopt, ite_eq_left (by simp [hi])]
    simp only [z1, z2, Bool.not_false, ite_true]
    obtain ⟨w1, w2, w3, -⟩ := wb_facts M (NOT (LIT x)) r
    obtain ⟨v1, -, -, -⟩ := wb_facts (M.weakenBinary (NOT (LIT x)) r) (LIT x) (NOT r)
    rw [hEx _ [⟨true, -s.exportLiteral (LIT x)⟩, ⟨false, s.exportLiteral r⟩, ⟨true, s.exportLiteral (LIT x)⟩,
      ⟨false, -s.exportLiteral r⟩]
      (by rw [v1, w1, w2, w3, hext, hval, hval, z2, z3]; simp [hel, w2, exportLiteral_NOT])]
    simp
  · obtain ⟨z1, z2, z3⟩ := hZ r h0
    rw [hval, hopt, ite_eq_right (by simp [hi, h0])]
    obtain ⟨w1, w2, w3, -⟩ := wb_facts M (NOT (LIT x)) r
    have v1 := wu_facts (M.weakenBinary (NOT (LIT x)) r) (LIT x)
    rw [hEx _ [⟨true, -s.exportLiteral (LIT x)⟩, ⟨false, s.exportLiteral r⟩, ⟨true, s.exportLiteral (LIT x)⟩]
      (by rw [v1, w1, w2, hext, hval, z2]; simp [hel, exportLiteral_NOT])]
    simp

/-- The extension stack after one eliminated variable sets it to the value of its
  representative. -/
theorem reBody_cov {s : Solver} (hc : s.Core) (repr : Array UInt32) (idx : Nat) {F : Std.Sat.CNF Nat}
    {G : (Nat → Bool) → Prop} (hx31 : (UInt32.ofNat idx).toNat < 2 ^ 31)
    (h0x : 0 < eOf s (UInt32.ofNat idx))
    (h0r : 0 < (s.exportMap.get! (IDX (rpA repr (LIT (UInt32.ofNat idx)))).toNat).toNat)
    (hne : (s.exportMap.get! (IDX (rpA repr (LIT (UInt32.ofNat idx)))).toNat).toNat ≠ eOf s (UInt32.ofNat idx))
    (hind : ∀ α b, G α → G (Ext.upd α (eOf s (UInt32.ofNat idx)) b))
    (hT : s.IsTrue (rpA repr (LIT (UInt32.ofNat idx))) → ∀ α, G α →
      Ext.tval α (s.exportLiteral (rpA repr (LIT (UInt32.ofNat idx)))) = true)
    (hF : s.IsFalse (rpA repr (LIT (UInt32.ofNat idx))) → ∀ α, G α →
      Ext.tval α (s.exportLiteral (rpA repr (LIT (UInt32.ofNat idx)))) = false)
    (hR : Ext.Rec F s.extTop (fun α => G α ∧ Ext.tval α (s.exportLiteral (LIT (UInt32.ofNat idx))) =
      Ext.tval α (s.exportLiteral (rpA repr (LIT (UInt32.ofNat idx)))))) :
    Ext.Rec F (reBody repr idx s).extTop G := by
  obtain ⟨E1, E2, E3, E4⟩ := reBody_extTop hc repr idx
  generalize hx : UInt32.ofNat idx = x at hx31 h0x h0r hne hind hT hF hR E1 E2 E3 E4
  generalize hr : rpA repr (LIT x) = r at h0r hne hT hF hR E1 E2 E3 E4
  have hwl0 : s.exportLiteral (LIT x) ≠ 0 := by
    intro h; have := exportLiteral_LIT s x hx31 h0x; rw [h] at this; simp at this; omega
  have hrl0 : s.exportLiteral r ≠ 0 := exportLiteral_ne s r h0r
  have hneA : (s.exportLiteral r).natAbs ≠ (s.exportLiteral (LIT x)).natAbs := by
    rw [exportLiteral_natAbs s r h0r, exportLiteral_LIT s x hx31 h0x]; exact hne
  have hindA : ∀ α b, G α → G (Ext.upd α (s.exportLiteral (LIT x)).natAbs b) := by
    rw [exportLiteral_LIT s x hx31 h0x]; exact hind
  rcases hc.domain r.toNat with h0 | h1 | h2
  · have hv0 : s.value r = 0 := h0
    by_cases hi : s.options.incremental = 0
    · rw [E4 hv0 hi]
      have := Ext.rec_equivB (F := F) (L := s.extTop) hR hwl0 hrl0 hneA hindA
      simpa using this
    · rw [E3 hv0 hi]
      have := Ext.rec_equivA (F := F) (L := s.extTop) hR hwl0 hrl0 hneA hindA
      simpa using this
  · have ht : s.IsTrue r := h1
    rw [E1 ht]
    have := Ext.rec_equivC (F := F) (L := s.extTop) hR hwl0 hneA hindA (hT ht)
    simpa using this
  · have hf : s.IsFalse r := h2
    rw [E2 hf]
    have := Ext.rec_equivD (F := F) (L := s.extTop) hR hwl0 hneA hindA (hF hf)
    simpa using this

end Push

end Solver
end LeanKissat
