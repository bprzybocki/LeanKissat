import LeanKissat.Proofs.ProbeStale
import LeanKissat.Search.Probe

/-!
# The binary clause backbone (`backbone.c`)

The backbone computation assigns literals temporarily on top of a root state `S` (whose trail is
empty): probe decisions, their binary implications, and the forced units. `BBI Φ S x`: the state `x`
differs from `S` only in scratch fields, its values are those of `S` with the temporary trail
literals true, and every temporary literal is a decision, an implied unit, or implied by an earlier
temporary literal through a binary clause of `S`.
-/

namespace LeanKissat
namespace Solver
open Arena

/-- `x` without the fields written by the backbone computation. -/
def stripBB (x : Solver) : Solver :=
  let a : Asg := { x.asg with
    values := .empty
    trail := .empty
    aLevel := .empty
    aReason := .empty
    aBits := .empty }
  { x with
    asg := a
    level := 0
    propagate := 0
    ticks := 0
    conflictLit0 := 0
    conflictLit1 := 0
    stats := {}
    flags := .empty
    analyzed := .empty }

/-- The values of `S` with the literals of `T` true. -/
def ovl (S : Solver) (T : List Lit) (j : Nat) : UInt8 :=
  if T.any (·.toNat == j) then VAL_TRUE else if T.any (fun y => (NOT y).toNat == j) then VAL_FALSE
  else S.asg.values.get! j

/-- The reason of a temporary literal. -/
def BBReason (Φ : (Nat → Bool) → Prop) (S : Solver) (T : List Lit) (i : Nat) (y r : Lit) : Prop :=
  r = DECISION_REASON ∨ (r = UNIT_REASON ∧ Implied Φ [y]) ∨
  (r ≠ DECISION_REASON ∧ r ≠ UNIT_REASON ∧ S.BinWatched (NOT r) y ∧ ∃ k < i, T[k]? = some r)

/-- The invariant of the temporary assignments of the backbone computation on top of `S`. -/
structure BBI (Φ : (Nat → Bool) → Prop) (S x : Solver) : Prop where
  strip : stripBB x = stripBB S
  vals : ∀ j, x.asg.values.get! j = ovl S x.trailL j
  vsize : x.asg.values.size = S.asg.values.size
  lsize : x.asg.aLevel.size = S.asg.aLevel.size
  rsize : x.asg.aReason.size = S.asg.aReason.size
  bsize : x.asg.aBits.size = S.asg.aBits.size
  bbin : ∀ i, x.abit i ABits.binary = S.abit i ABits.binary
  bclean : ∀ i b, AnaBit b → x.abit i b = false
  act : actF x.flags = actF S.flags
  fx : fxS x.flags = fxS S.flags
  nodup : (x.trailL.map IDX).Nodup
  valid : ∀ y ∈ x.trailL, S.ValidLit y
  unas : ∀ y ∈ x.trailL, ¬ S.IsTrue y ∧ ¬ S.IsFalse y
  nv : ∀ y ∈ x.trailL, nvF S.flags S.asg (IDX y).toNat = false
  rsn : ∀ i y, x.trailL[i]? = some y → BBReason Φ S x.trailL i y (x.asg.aReason.get! (IDX y).toNat)
  prop : x.propagate ≤ x.trailL.length
  /-- the levels and reasons of the variables assigned in `S` are kept -/
  lkeep : ∀ v, asgF S.asg v = true → x.asg.aLevel.get! v = S.asg.aLevel.get! v
  rkeep : ∀ v, asgF S.asg v = true → x.asg.aReason.get! v = S.asg.aReason.get! v
  /-- the analyzed stack is empty outside `backbone_analyze` -/
  aempty : x.analyzed.size = 0

section
variable {Φ : (Nat → Bool) → Prop} {S x : Solver}

theorem BBI.watches (h : BBI Φ S x) : x.watches = S.watches := by
  have := congrArg Solver.watches h.strip; unfold stripBB at this; exact this
theorem BBI.arena (h : BBI Φ S x) : x.arena = S.arena := by
  have := congrArg Solver.arena h.strip; unfold stripBB at this; exact this
theorem BBI.vars (h : BBI Φ S x) : x.vars = S.vars := by
  have := congrArg Solver.vars h.strip; unfold stripBB at this; exact this
theorem BBI.notPorted (h : BBI Φ S x) : x.notPorted = S.notPorted := by
  have := congrArg Solver.notPorted h.strip; unfold stripBB at this; exact this
theorem BBI.inconsistent (h : BBI Φ S x) : x.inconsistent = S.inconsistent := by
  have := congrArg Solver.inconsistent h.strip; unfold stripBB at this; exact this

theorem BBI.entries_eq (h : BBI Φ S x) : x.entries = S.entries := by
  funext l; unfold Solver.entries watchesOf; rw [h.watches]

theorem any_toNat (T : List Lit) (l : Lit) : T.any (·.toNat == l.toNat) = true ↔ l ∈ T := by
  simp only [List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨y, hy, e⟩; rw [← UInt32.toNat_inj.mp e]; exact hy
  · intro h; exact ⟨l, h, rfl⟩

theorem any_NOT_toNat (T : List Lit) (l : Lit) : T.any (fun y => (NOT y).toNat == l.toNat) = true ↔ NOT l ∈ T := by
  simp only [List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨y, hy, e⟩; have := UInt32.toNat_inj.mp e; rw [← this, NOT_NOT]; exact hy
  · intro h; exact ⟨NOT l, h, by rw [NOT_NOT]⟩

theorem nodup_map_eq {L : List Lit} (h : (L.map IDX).Nodup) {a b : Lit} (ha : a ∈ L) (hb : b ∈ L)
    (e : IDX a = IDX b) : a = b := by
  induction L with
  | nil => exact absurd ha List.not_mem_nil
  | cons y L ih =>
    have h1 := List.nodup_cons.mp h
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd (List.mem_map.mpr ⟨b, hb', e.symm⟩) h1.1
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd (List.mem_map.mpr ⟨a, ha', e⟩) h1.1
      · exact ih h1.2 ha' hb'

theorem NOT_ne' (l : Lit) : NOT l ≠ l := by
  unfold NOT; intro h; have : l ^^^ 1 ≠ l := by bv_k
  exact this h

/-- The values of the temporary state. -/
theorem BBI.isTrue (h : BBI Φ S x) (hc : S.Core) (l : Lit) : x.IsTrue l ↔ l ∈ x.trailL ∨ S.IsTrue l := by
  unfold IsTrue
  rw [h.vals]
  unfold ovl
  by_cases h1 : x.trailL.any (·.toNat == l.toNat) = true
  · rw [ite_eq_left h1]; exact ⟨fun _ => Or.inl ((any_toNat _ _).mp h1), fun _ => rfl⟩
  · rw [ite_eq_right h1]
    have hl : l ∉ x.trailL := fun hm => h1 ((any_toNat _ _).mpr hm)
    by_cases h2 : x.trailL.any (fun y => (NOT y).toNat == l.toNat) = true
    · rw [ite_eq_left h2]
      have hn := (any_NOT_toNat _ _).mp h2
      have hu := h.unas _ hn
      refine ⟨fun e => by simp [VAL_TRUE, VAL_FALSE] at e, fun e => ?_⟩
      rcases e with e | e
      · exact absurd e hl
      · exact absurd ((hc.valCons l).1.mp e) hu.2
    · rw [ite_eq_right h2]
      exact ⟨fun e => Or.inr e, fun e => e.elim (fun e => absurd e hl) id⟩

theorem BBI.isFalse (h : BBI Φ S x) (_hc : S.Core) (l : Lit) : x.IsFalse l ↔ NOT l ∈ x.trailL ∨ S.IsFalse l := by
  unfold IsFalse
  rw [h.vals]
  unfold ovl
  by_cases h1 : x.trailL.any (·.toNat == l.toNat) = true
  · rw [ite_eq_left h1]
    have hl := (any_toNat _ _).mp h1
    have hu := h.unas _ hl
    refine ⟨fun e => by simp [VAL_TRUE, VAL_FALSE] at e, fun e => ?_⟩
    rcases e with e | e
    · -- both `l` and `NOT l` on the trail: their variables coincide
      exfalso
      exact NOT_ne' l (nodup_map_eq h.nodup e hl (by rw [IDX_NOT]))
    · exact absurd e hu.2
  · rw [ite_eq_right h1]
    have hl : l ∉ x.trailL := fun hm => h1 ((any_toNat _ _).mpr hm)
    by_cases h2 : x.trailL.any (fun y => (NOT y).toNat == l.toNat) = true
    · rw [ite_eq_left h2]; exact ⟨fun _ => Or.inl ((any_NOT_toNat _ _).mp h2), fun _ => rfl⟩
    · rw [ite_eq_right h2]
      have hn : NOT l ∉ x.trailL := fun hm => h2 ((any_NOT_toNat _ _).mpr hm)
      exact ⟨fun e => Or.inr e, fun e => e.elim (fun e => absurd e hn) id⟩

/-- The root state is the temporary state with an empty trail. -/
theorem BBI.init (hT : S.trailL = []) (hp : S.propagate = 0) (hcl : ∀ i b, AnaBit b → S.abit i b = false)
    (ha : S.analyzed.size = 0) : BBI Φ S S := by
  refine ⟨rfl, fun j => ?_, rfl, rfl, rfl, rfl, fun _ => rfl, hcl, rfl, rfl, by rw [hT]; exact List.nodup_nil,
    fun y hy => by rw [hT] at hy; simp at hy, fun y hy => by rw [hT] at hy; simp at hy,
    fun y hy => by rw [hT] at hy; simp at hy, fun i y hy => by rw [hT] at hy; simp at hy, by rw [hp]; exact Nat.zero_le _,
    fun _ _ => rfl, fun _ _ => rfl, ha⟩
  unfold ovl; rw [hT]; simp

theorem backboneAssign_trailL (x : Solver) (y : Lit) (r : UInt32) :
    (x.backboneAssign y r).trailL = x.trailL ++ [y] := by
  unfold backboneAssign trailL; dsimp only; rw [U32Vec.view_push]

theorem backboneAssign_strip (x : Solver) (y : Lit) (r : UInt32) : stripBB (x.backboneAssign y r) = stripBB x := rfl

/-- `backbone_assign` of an unassigned literal with a justified reason. -/
theorem BBI.assign (h : BBI Φ S x) (hc : S.Core) (hrs : S.ReasonSizes) {y : Lit} {r : UInt32} (hy : S.ValidLit y)
    (hxu : ¬ x.IsTrue y ∧ ¬ x.IsFalse y) (hnv : nvF S.flags S.asg (IDX y).toNat = false)
    (hr : BBReason Φ S (x.trailL ++ [y]) x.trailL.length y r) : BBI Φ S (x.backboneAssign y r) := by
  have hyT : y ∉ x.trailL := fun hm => hxu.1 ((h.isTrue hc y).mpr (Or.inl hm))
  have hnT : NOT y ∉ x.trailL := fun hm => hxu.2 ((h.isFalse hc y).mpr (Or.inl hm))
  have hSu : ¬ S.IsTrue y ∧ ¬ S.IsFalse y :=
    ⟨fun e => hxu.1 ((h.isTrue hc y).mpr (Or.inr e)), fun e => hxu.2 ((h.isFalse hc y).mpr (Or.inr e))⟩
  have hsz := hc.sizes
  have hyl := validLit_lt hy
  have hnl := validLit_lt (validLit_not hy)
  have hvs : y.toNat < x.asg.values.size := by rw [h.vsize]; unfold Sizes at hsz; omega
  have hnvs : (NOT y).toNat < x.asg.values.size := by rw [h.vsize]; unfold Sizes at hsz; omega
  have hne : (NOT y).toNat ≠ y.toNat := fun e => NOT_ne' y (UInt32.toNat_inj.mp e)
  have hIy : ∀ z ∈ x.trailL, IDX z ≠ IDX y := by
    intro z hz e
    rcases (IDX_eq_iff z y).mp e with rfl | rfl
    · exact hyT hz
    · exact hnT hz
  have eT := backboneAssign_trailL x y r
  refine ⟨(backboneAssign_strip x y r).trans h.strip, fun j => ?_, ?_, ?_, ?_, h.bsize, h.bbin, h.bclean, h.act,
    h.fx, ?_,
    fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun i z hz => ?_, ?_, fun v hv => ?_, fun v hv => ?_, h.aempty⟩
  · rw [eT]
    show ((x.asg.values.set! y.toNat VAL_TRUE).set! (NOT y).toNat VAL_FALSE).get! j = _
    unfold ovl
    by_cases hj1 : j = (NOT y).toNat
    · subst hj1
      rw [ByteArray.get!_set!_self _ _ _ (by simpa using hnvs)]
      have a1 : (x.trailL ++ [y]).any (·.toNat == (NOT y).toNat) = false := by
        cases e : (x.trailL ++ [y]).any (·.toNat == (NOT y).toNat)
        · rfl
        · exfalso; have := (any_toNat _ _).mp e
          rcases List.mem_append.mp this with h' | h'
          · exact hnT h'
          · exact hne (by rw [List.mem_singleton.mp h'])
      have a2 : (x.trailL ++ [y]).any (fun z => (NOT z).toNat == (NOT y).toNat) = true :=
        (any_NOT_toNat _ _).mpr (by rw [NOT_NOT]; simp)
      rw [a1, a2]; rfl
    · rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm hj1)]
      by_cases hj2 : j = y.toNat
      · subst hj2
        rw [ByteArray.get!_set!_self _ _ _ hvs]
        have a1 : (x.trailL ++ [y]).any (·.toNat == y.toNat) = true := (any_toNat _ _).mpr (by simp)
        rw [a1]; rfl
      · rw [ByteArray.get!_set!_ne _ _ _ _ (Ne.symm hj2), h.vals j]
        unfold ovl
        have e1 : (x.trailL ++ [y]).any (·.toNat == j) = x.trailL.any (·.toNat == j) := by
          simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
          have : (y.toNat == j) = false := by simp; omega
          rw [this, Bool.or_false]
        have e2 : (x.trailL ++ [y]).any (fun z => (NOT z).toNat == j) = x.trailL.any (fun z => (NOT z).toNat == j) := by
          simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
          have : ((NOT y).toNat == j) = false := by simp; omega
          rw [this, Bool.or_false]
        rw [e1, e2]
  · show ((x.asg.values.set! y.toNat VAL_TRUE).set! (NOT y).toNat VAL_FALSE).size = _
    simp only [ByteArray.size_set!']; exact h.vsize
  · show (x.asg.aLevel.set! (IDX y).toNat x.level).size = _; rw [U32Vec.size_set!]; exact h.lsize
  · show (x.asg.aReason.set! (IDX y).toNat r).size = _; rw [U32Vec.size_set!]; exact h.rsize
  · rw [eT, List.map_append, List.nodup_append]
    refine ⟨h.nodup, by simp, ?_⟩
    intro a ha b hb e
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
    rw [hb] at e; exact hIy z hz e
  · rw [eT] at hz
    rcases List.mem_append.mp hz with hz | hz
    · exact h.valid z hz
    · rw [List.mem_singleton.mp hz]; exact hy
  · rw [eT] at hz
    rcases List.mem_append.mp hz with hz | hz
    · exact h.unas z hz
    · rw [List.mem_singleton.mp hz]; exact hSu
  · rw [eT] at hz
    rcases List.mem_append.mp hz with hz | hz
    · exact h.nv z hz
    · rw [List.mem_singleton.mp hz]; exact hnv
  · rw [eT] at hz ⊢
    show BBReason Φ S _ i z ((x.asg.aReason.set! (IDX y).toNat r).get! (IDX z).toNat)
    by_cases hi : i < x.trailL.length
    · have hz' : x.trailL[i]? = some z := by rw [List.getElem?_append_left hi] at hz; exact hz
      have hzT : z ∈ x.trailL := List.mem_of_getElem? hz'
      rw [U32Vec.get!_set!_ne _ _ _ _ (fun e => hIy z hzT (UInt32.toNat_inj.mp e).symm)]
      rcases h.rsn i z hz' with e | e | ⟨e1, e2, e3, k, hk, hkr⟩
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr ⟨e1, e2, e3, k, hk, by rw [List.getElem?_append_left (by omega)]; exact hkr⟩)
    · have hi' : i = x.trailL.length := by
        have := (List.getElem?_eq_some_iff.mp hz).1; simp at this; omega
      subst hi'
      have hzy : z = y := by rw [List.getElem?_append_right (Nat.le_refl _)] at hz; exact (by simpa using hz : y = z).symm
      subst hzy
      rw [U32Vec.get!_set!_self _ _ _ (by rw [h.rsize]; unfold ValidLit at hy; have := hrs.1; omega)]
      exact hr
  · rw [eT]; simp; have := h.prop; show x.propagate ≤ _; omega
  · have hne' : (IDX y).toNat ≠ v := fun e => by rw [← e, asgF_of_unassigned hc hSu] at hv; simp at hv
    show (x.asg.aLevel.set! (IDX y).toNat x.level).get! v = _
    rw [U32Vec.get!_set!_ne _ _ _ _ hne']; exact h.lkeep v hv
  · have hne' : (IDX y).toNat ≠ v := fun e => by rw [← e, asgF_of_unassigned hc hSu] at hv; simp at hv
    show (x.asg.aReason.set! (IDX y).toNat r).get! v = _
    rw [U32Vec.get!_set!_ne _ _ _ _ hne']; exact h.rkeep v hv

theorem bb_words_bin {ws : List UInt32} {p : Nat} (hp : p < ws.length) (hb : watchIsBinary ws[p] = true)
    (hw : WordsOK (ws.drop p)) : WordsOK (ws.drop (p + 1)) := by
  rw [List.drop_eq_getElem_cons hp] at hw
  unfold WordsOK at hw
  rw [ite_eq_left hb] at hw
  exact hw

theorem bb_words_large {ws : List UInt32} {p : Nat} (hp : p < ws.length) (hb : watchIsBinary ws[p] = false)
    (hw : WordsOK (ws.drop p)) : p + 1 < ws.length ∧ WordsOK (ws.drop (p + 2)) := by
  rw [List.drop_eq_getElem_cons hp] at hw
  unfold WordsOK at hw
  rw [ite_eq_right (by simp [hb])] at hw
  cases hr : ws.drop (p + 1) with
  | nil =>
    rw [hr] at hw; exact absurd hw id
  | cons t rest =>
    rw [hr] at hw
    have hl : p + 1 < ws.length := by
      apply Classical.byContradiction; intro hn
      rw [List.drop_eq_nil_of_le (by omega)] at hr; simp at hr
    refine ⟨hl, ?_⟩
    have hd : ws.drop (p + 2) = rest := by
      rw [show p + 2 = (p + 1) + 1 by omega, ← List.drop_drop, hr]; rfl
    rw [hd]; exact hw.2

theorem BBI.domain (h : BBI Φ S x) (hc : S.Core) (j : Nat) :
    x.asg.values.get! j = 0 ∨ x.asg.values.get! j = VAL_TRUE ∨ x.asg.values.get! j = VAL_FALSE := by
  rw [h.vals]; unfold ovl
  split
  · exact Or.inr (Or.inl rfl)
  · split
    · exact Or.inr (Or.inr rfl)
    · exact hc.domain j

theorem wl_len (ws : WVec) : ws.data.toList.length = ws.size := by simp [WVec.size]
theorem wl_get (ws : WVec) (p : Nat) (h : p < ws.size) : ws.data.toList[p]'(by rw [wl_len]; exact h) = ws[p] := by
  simp only [Array.getElem_toList]; rfl

/-- The watch loop of `backbone_propagate_literal`. -/
theorem bbPropLoop_spec (hS : SearchInv Φ S) {lit : Lit} (stopEarly : Bool) :
    ∀ (p : Nat) (x : Solver), BBI Φ S x → lit ∈ x.trailL →
      (∃ pre, S.entries (NOT lit) = pre ++ parseWatches ((S.watchesOf (NOT lit)).data.toList.drop p)) →
      WordsOK ((S.watchesOf (NOT lit)).data.toList.drop p) →
      BBI Φ S (backbonePropLoop stopEarly (S.watchesOf (NOT lit)) lit p x).1 ∧
      (∃ U, (backbonePropLoop stopEarly (S.watchesOf (NOT lit)) lit p x).1.trailL = x.trailL ++ U) ∧
      (∀ a b, (backbonePropLoop stopEarly (S.watchesOf (NOT lit)) lit p x).2.1 = some (a, b) →
        a = NOT lit ∧ S.BinWatched (NOT lit) b ∧
        (backbonePropLoop stopEarly (S.watchesOf (NOT lit)) lit p x).1.IsFalse b) := by
  intro p x hx hl hpre hw
  have hc := hS.inv.core
  have hW := hS.inv.ws
  have hlv : ∀ y ∈ x.trailL, y ≠ DECISION_REASON ∧ y ≠ UNIT_REASON := by
    intro y hy
    have h1 := validLit_lt (hx.valid y hy)
    have h2 := hW.varsBound
    constructor
    · intro e; rw [e] at h1; simp [DECISION_REASON] at h1; omega
    · intro e; rw [e] at h1; simp [UNIT_REASON] at h1; omega
  clear hlv
  induction p, x using backbonePropLoop.induct stopEarly (S.watchesOf (NOT lit)) lit with
  | case1 p x hp w hb other v hv ih =>
    rw [backbonePropLoop, dite_eq_left hp]
    simp only [w, other, v] at hb hv ⊢
    rw [ite_eq_left hb, ite_eq_left hv]
    have hpl : p < ((S.watchesOf (NOT lit)).data.toList).length := by rw [wl_len]; exact hp
    have hbl : watchIsBinary ((S.watchesOf (NOT lit)).data.toList[p]) = true := by rw [wl_get _ _ hp]; exact hb
    have e1 := parse_drop_bin hpl hbl
    obtain ⟨pre, hpre⟩ := hpre
    exact ih hx hl ⟨pre ++ [.bin (watchLit ((S.watchesOf (NOT lit)).data.toList[p]))], by
      rw [hpre, e1]; simp only [List.append_assoc, List.singleton_append]⟩ (bb_words_bin hpl hbl hw)
  | case2 p x hp w hb other v hv hn =>
    have hpl : p < ((S.watchesOf (NOT lit)).data.toList).length := by rw [wl_len]; exact hp
    have hw0 : (S.watchesOf (NOT lit)).data.toList[p] = w := wl_get _ _ hp
    have hbl : watchIsBinary ((S.watchesOf (NOT lit)).data.toList[p]) = true := by rw [hw0]; exact hb
    have e1 := parse_drop_bin hpl hbl
    rw [hw0] at e1
    obtain ⟨pre, hpre⟩ := hpre
    have hbw : S.BinWatched (NOT lit) other := by
      show WEntry.bin _ ∈ S.entries (NOT lit)
      rw [hpre, e1]; exact List.mem_append_right _ (List.mem_cons_self ..)
    have hfo : x.IsFalse other := by
      rcases hx.domain hc other.toNat with e | e | e
      · have : v = 0 := e
        rw [this] at hn; simp [vNeg] at hn
      · have : v = VAL_TRUE := e
        rw [this] at hn; simp [vNeg, VAL_TRUE] at hn
      · exact e
    rw [backbonePropLoop, dite_eq_left hp]
    simp only [w, other, v] at hb hv hn hbw hfo ⊢
    rw [ite_eq_left hb, ite_eq_right (by simpa using hv), ite_eq_left hn]
    refine ⟨hx, ⟨[], by simp⟩, fun a b hab => ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    exact ⟨rfl, hbw, hfo⟩
  | case3 p x hp w hb other v hv hn ih =>
    have hpl : p < ((S.watchesOf (NOT lit)).data.toList).length := by rw [wl_len]; exact hp
    have hw0 : (S.watchesOf (NOT lit)).data.toList[p] = w := wl_get _ _ hp
    have hbl : watchIsBinary ((S.watchesOf (NOT lit)).data.toList[p]) = true := by rw [hw0]; exact hb
    have e1 := parse_drop_bin hpl hbl
    rw [hw0] at e1
    obtain ⟨pre, hpre⟩ := hpre
    have hbw : S.BinWatched (NOT lit) other := by
      show WEntry.bin _ ∈ S.entries (NOT lit)
      rw [hpre, e1]; exact List.mem_append_right _ (List.mem_cons_self ..)
    obtain ⟨_, _, hov, _⟩ := hW.bin _ _ hbw
    have h0 : x.value other = 0 := by
      rcases hx.domain hc other.toNat with e | e | e
      · exact e
      · have : v = VAL_TRUE := e
        rw [this] at hv; simp [vPos, VAL_TRUE] at hv
      · have : v = VAL_FALSE := e
        rw [this] at hn; simp [vNeg, VAL_FALSE] at hn
    have hxu : ¬ x.IsTrue other ∧ ¬ x.IsFalse other := by
      unfold IsTrue IsFalse; unfold value at h0; rw [h0]; simp [VAL_TRUE, VAL_FALSE]
    have hnv : nvF S.flags S.asg (IDX other).toNat = false :=
      hS.act.db [NOT lit, other] (Or.inr ⟨_, _, hbw, rfl⟩) other (by simp) hov
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hl
    have hkl : k < x.trailL.length := (List.getElem?_eq_some_iff.mp hk).1
    have hlit := validLit_lt (hx.valid lit hl)
    have hvb := hW.varsBound
    have hr : BBReason Φ S (x.trailL ++ [other]) x.trailL.length other lit := by
      refine Or.inr (Or.inr ⟨fun e => ?_, fun e => ?_, hbw, k, hkl, by rw [List.getElem?_append_left hkl]; exact hk⟩)
      · rw [e] at hlit; simp [DECISION_REASON] at hlit; omega
      · rw [e] at hlit; simp [UNIT_REASON] at hlit; omega
    have hx' := hx.assign hc hS.inv.rsizes hov hxu hnv hr
    obtain ⟨g1, ⟨U, hU⟩, g3⟩ := ih hx' (by rw [backboneAssign_trailL]; simp [hl])
      ⟨pre ++ [.bin other], by rw [hpre, e1]; simp only [List.append_assoc, List.singleton_append]; rfl⟩
      (bb_words_bin hpl hbl hw)
    have heq : backbonePropLoop stopEarly (S.watchesOf (NOT lit)) lit p x =
        backbonePropLoop stopEarly (S.watchesOf (NOT lit)) lit (p + 1) (x.backboneAssign other lit) := by
      rw [backbonePropLoop, dite_eq_left hp]
      simp only [w, other, v] at hb hv hn ⊢
      rw [ite_eq_left hb, ite_eq_right (by simpa using hv), ite_eq_right (by simpa using hn)]
    rw [heq]
    exact ⟨g1, ⟨other :: U, by rw [hU, backboneAssign_trailL]; simp⟩, g3⟩
  | case4 p x hp w hb hs =>
    rw [backbonePropLoop, dite_eq_left hp]
    simp only [w] at hb ⊢
    rw [ite_eq_right (by simpa using hb), ite_eq_left hs]
    exact ⟨hx, ⟨[], by simp⟩, fun a b hab => by simp at hab⟩
  | case5 p x hp w hb hs ih =>
    rw [backbonePropLoop, dite_eq_left hp]
    simp only [w] at hb ⊢
    rw [ite_eq_right (by simpa using hb), ite_eq_right (by simpa using hs)]
    have hpl : p < ((S.watchesOf (NOT lit)).data.toList).length := by rw [wl_len]; exact hp
    have hbl : watchIsBinary ((S.watchesOf (NOT lit)).data.toList[p]) = false := by
      rw [wl_get _ _ hp]; simpa using hb
    obtain ⟨hp1, hw2⟩ := bb_words_large hpl hbl hw
    have e1 := parse_drop_large hp1 hbl
    obtain ⟨pre, hpre⟩ := hpre
    exact ih hx hl ⟨pre ++ [_], by rw [hpre, e1]; simp only [List.append_assoc, List.singleton_append]; rfl⟩ hw2
  | case6 p x hp =>
    rw [backbonePropLoop, dite_eq_right hp]
    exact ⟨hx, ⟨[], by simp⟩, fun a b hab => by simp at hab⟩

/-- Changing only scratch fields keeps the invariant. -/
theorem BBI.of_strip (h : BBI Φ S x) {x' : Solver} (hs : stripBB x' = stripBB x) (ha : x'.asg = x.asg)
    (hf : x'.flags = x.flags) (hp : x'.propagate = x.propagate)
    (han : x'.analyzed.size = x.analyzed.size := by first | rfl | assumption) : BBI Φ S x' := by
  have eT : x'.trailL = x.trailL := by unfold trailL; rw [ha]
  refine ⟨hs.trans h.strip, fun j => by rw [ha, eT]; exact h.vals j, by rw [ha]; exact h.vsize,
    by rw [ha]; exact h.lsize, by rw [ha]; exact h.rsize, by rw [ha]; exact h.bsize, fun i => by unfold abit abits; rw [ha]; exact h.bbin i,
    fun i b hb => by unfold abit abits; rw [ha]; exact h.bclean i b hb, by rw [hf]; exact h.act,
    by rw [hf]; exact h.fx, by rw [eT]; exact h.nodup, by rw [eT]; exact h.valid, by rw [eT]; exact h.unas,
    by rw [eT]; exact h.nv, fun i y hy => ?_, by rw [hp, eT]; exact h.prop, by rw [ha]; exact h.lkeep,
    by rw [ha]; exact h.rkeep, by rw [han]; exact h.aempty⟩
  rw [eT] at hy ⊢; rw [ha]; exact h.rsn i y hy

/-- The conflict found by the backbone propagation: the binary clause `[c0, c1]` of `S` with both
  literals false, the first one the negation of a temporary literal. -/
def BBConf (S x : Solver) : Prop :=
  NOT x.conflictLit0 ∈ x.trailL ∧ S.BinWatched x.conflictLit0 x.conflictLit1 ∧ x.IsFalse x.conflictLit1

/-- `backbone_propagate_literal`. -/
theorem bbPropLit_spec (hS : SearchInv Φ S) {x : Solver} (hx : BBI Φ S x) (stopEarly : Bool) {lit : Lit}
    (hl : lit ∈ x.trailL) :
    BBI Φ S (x.backbonePropagateLiteral stopEarly lit).1 ∧
    (∃ U, (x.backbonePropagateLiteral stopEarly lit).1.trailL = x.trailL ++ U) ∧
    ((x.backbonePropagateLiteral stopEarly lit).2 = true → BBConf S (x.backbonePropagateLiteral stopEarly lit).1) := by
  unfold backbonePropagateLiteral
  rw [show x.watchesOf (NOT lit) = S.watchesOf (NOT lit) by unfold watchesOf; rw [hx.watches]]
  obtain ⟨g1, ⟨U, hU⟩, g3⟩ := bbPropLoop_spec hS stopEarly 0 x hx hl ⟨[], by simp [entries]⟩ (by
    simpa using hS.inv.ws.words (NOT lit))
  generalize backbonePropLoop stopEarly (S.watchesOf (NOT lit)) lit 0 x = R at g1 hU g3 ⊢
  obtain ⟨y, c, touched⟩ := R
  dsimp only at g1 hU g3 ⊢
  cases c with
  | none =>
    exact ⟨g1.of_strip rfl rfl rfl rfl, ⟨U, hU⟩, fun e => by simp at e⟩
  | some ab =>
    obtain ⟨a, b⟩ := ab
    obtain ⟨e1, e2, e3⟩ := g3 a b rfl
    refine ⟨g1.of_strip rfl rfl rfl rfl, ⟨U, hU⟩, fun _ => ?_⟩
    show NOT a ∈ y.trailL ∧ S.BinWatched a b ∧ y.IsFalse b
    rw [e1, NOT_NOT, hU]
    exact ⟨List.mem_append_left _ hl, e2, e3⟩

/-- The loop of `backbone_propagate`. -/
theorem bbPropagateLoop_spec (hS : SearchInv Φ S) (stopEarly : Bool) (bound : Nat) (i : Nat) (x : Solver)
    (hx : BBI Φ S x) (hi : i ≤ x.trailL.length) :
    BBI Φ S (backbonePropagateLoop stopEarly bound i x).1 ∧
    (∃ U, (backbonePropagateLoop stopEarly bound i x).1.trailL = x.trailL ++ U) ∧
    (backbonePropagateLoop stopEarly bound i x).2.2 ≤ (backbonePropagateLoop stopEarly bound i x).1.trailL.length ∧
    ((backbonePropagateLoop stopEarly bound i x).2.1 = true → BBConf S (backbonePropagateLoop stopEarly bound i x).1) := by
  rw [backbonePropagateLoop]
  by_cases hlt : i < x.asg.trail.size ∧ i < bound
  · rw [dif_pos hlt]
    have hli : x.asg.trail.get! i ∈ x.trailL := by
      unfold trailL; exact U32Vec.get!_mem_view _ _ hlt.1
    obtain ⟨g1, ⟨U, hU⟩, g3⟩ := bbPropLit_spec hS hx stopEarly hli
    generalize x.backbonePropagateLiteral stopEarly (x.asg.trail.get! i) = R at g1 hU g3 ⊢
    obtain ⟨y, c⟩ := R
    dsimp only at g1 hU g3 ⊢
    have hil : i < x.trailL.length := by unfold trailL; rw [U32Vec.length_view]; exact hlt.1
    cases c with
    | true =>
      simp only [ite_true]
      refine ⟨g1, ⟨U, hU⟩, by rw [hU]; simp; omega, fun _ => g3 rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      obtain ⟨k1, ⟨V, hV⟩, k3, k4⟩ := bbPropagateLoop_spec hS stopEarly bound (i + 1) y g1 (by rw [hU]; simp; omega)
      exact ⟨k1, ⟨U ++ V, by rw [hV, hU, List.append_assoc]⟩, k3, k4⟩
  · rw [dif_neg hlt]
    exact ⟨hx, ⟨[], by simp⟩, hi, fun e => by simp at e⟩
termination_by bound - i
decreasing_by omega

/-- Without a conflict the loop stops at the end of the trail or at the bound. -/
theorem backbonePropagateLoop_exit (stopEarly : Bool) (bound : Nat) (i : Nat) (x : Solver) :
    (backbonePropagateLoop stopEarly bound i x).2.1 = false →
    (backbonePropagateLoop stopEarly bound i x).1.asg.trail.size ≤ (backbonePropagateLoop stopEarly bound i x).2.2 ∨
    bound ≤ (backbonePropagateLoop stopEarly bound i x).2.2 := by
  rw [backbonePropagateLoop]
  by_cases hlt : i < x.asg.trail.size ∧ i < bound
  · rw [dif_pos hlt]
    generalize x.backbonePropagateLiteral stopEarly (x.asg.trail.get! i) = R
    obtain ⟨y, c⟩ := R
    cases c with
    | true => simp
    | false => simp only [Bool.false_eq_true, ite_false]; exact backbonePropagateLoop_exit stopEarly bound (i + 1) y
  · rw [dif_neg hlt]
    intro _
    dsimp only
    omega
termination_by bound - i
decreasing_by omega

/-- The temporary trail has distinct valid variables. -/
theorem BBI.trail_le (h : BBI Φ S x) : x.trailL.length ≤ S.vars.toNat := by
  have := nodup_length_le S.vars.toNat ((x.trailL.map IDX).map UInt32.toNat)
    (List.Pairwise.map UInt32.toNat (fun a b hab e => hab (UInt32.toNat_inj.mp e)) h.nodup)
    (by
      intro v hv
      simp only [List.map_map, List.mem_map, Function.comp] at hv
      obtain ⟨l, hl, rfl⟩ := hv
      exact h.valid l hl)
  simpa using this

/-- `backbone_propagate`. -/
theorem bbPropagate_spec (hS : SearchInv Φ S) {x : Solver} (hx : BBI Φ S x) :
    BBI Φ S x.backbonePropagate.1 ∧ (∃ U, x.backbonePropagate.1.trailL = x.trailL ++ U) ∧
    (x.backbonePropagate.2 = true → BBConf S x.backbonePropagate.1) := by
  unfold backbonePropagate
  dsimp only
  have hx0 : BBI Φ S { x with ticks := 0 } := hx.of_strip rfl rfl rfl rfl
  obtain ⟨g1, ⟨U, hU⟩, g3, g4⟩ := bbPropagateLoop_spec hS x.largeClausesWatchedAfterBinaryClauses x.vars.toNat
    x.propagate { x with ticks := 0 } hx0 hx.prop
  generalize backbonePropagateLoop x.largeClausesWatchedAfterBinaryClauses x.vars.toNat x.propagate
    { x with ticks := 0 } = R at g1 hU g3 g4 ⊢
  obtain ⟨y, c, i⟩ := R
  dsimp only at g1 hU g3 g4 ⊢
  have hy : BBI Φ S { y with propagate := i } :=
    ⟨g1.strip, g1.vals, g1.vsize, g1.lsize, g1.rsize, g1.bsize, g1.bbin, g1.bclean, g1.act, g1.fx, g1.nodup, g1.valid,
      g1.unas, g1.nv, g1.rsn, g3, g1.lkeep, g1.rkeep, g1.aempty⟩
  exact ⟨hy.of_strip rfl rfl rfl rfl, ⟨U, hU⟩, fun e => g4 e⟩

/-- Without a conflict `backbone_propagate` propagates the whole temporary trail: the bound of
  `backbonePropagateLoop` never stops it early. -/
theorem bbPropagate_exhaust (hS : SearchInv Φ S) {x : Solver} (hx : BBI Φ S x) :
    x.backbonePropagate.2 = false → x.backbonePropagate.1.propagate = x.backbonePropagate.1.trailL.length := by
  unfold backbonePropagate
  dsimp only
  have hx0 : BBI Φ S { x with ticks := 0 } := hx.of_strip rfl rfl rfl rfl
  obtain ⟨g1, -, g3, -⟩ := bbPropagateLoop_spec hS x.largeClausesWatchedAfterBinaryClauses x.vars.toNat
    x.propagate { x with ticks := 0 } hx0 hx.prop
  have hE := backbonePropagateLoop_exit x.largeClausesWatchedAfterBinaryClauses x.vars.toNat x.propagate
    { x with ticks := 0 }
  generalize backbonePropagateLoop x.largeClausesWatchedAfterBinaryClauses x.vars.toNat x.propagate
    { x with ticks := 0 } = R at g1 g3 hE ⊢
  obtain ⟨y, c, i⟩ := R
  dsimp only at g1 g3 hE ⊢
  intro hc
  show i = y.trailL.length
  have hl := g1.trail_le
  have hlen : y.trailL.length = y.asg.trail.size := by unfold trailL; rw [U32Vec.length_view]
  rw [hx.vars] at hE
  rcases hE hc with h | h <;> omega

/-! ### The analysis of a backbone conflict -/

/-- Implication of a set of literals (a clause given by a predicate). -/
def ImpP (Φ : (Nat → Bool) → Prop) (P : Lit → Prop) : Prop := ∀ β, Φ β → ∃ z, P z ∧ litVal β z = true

theorem stripBB_pushAnalyzed (x : Solver) (i : UInt32) : stripBB (x.pushAnalyzed i) = stripBB x := rfl

theorem clearBitsUp_frame (v : U32Vec) (b : UInt8) (n : Nat) : ∀ (x : Solver) (k : Nat),
    stripBB (x.clearBitsUp v b k n) = stripBB x ∧
    (x.clearBitsUp v b k n).asg = { x.asg with aBits := (x.clearBitsUp v b k n).asg.aBits } ∧
    (x.clearBitsUp v b k n).flags = x.flags ∧ (x.clearBitsUp v b k n).propagate = x.propagate := by
  intro x k
  induction x, k using clearBitsUp.induct v b n with
  | case1 x k hk ih =>
    rw [clearBitsUp, dite_eq_left hk]
    obtain ⟨a1, a2, a3, a4⟩ := ih
    refine ⟨a1.trans rfl, ?_, a3, a4⟩
    rw [a2]; rfl
  | case2 x k hk => rw [clearBitsUp, dite_eq_right hk]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- The analysis state: `x0` with analysis bits set on some variables. -/
structure AnaI (Φ : (Nat → Bool) → Prop) (S x0 x : Solver) (t : Nat) : Prop where
  strip : stripBB x = stripBB x0
  asg : x.asg = { x0.asg with aBits := x.asg.aBits }
  flags : x.flags = x0.flags
  propagate : x.propagate = x0.propagate
  bsize : x.asg.aBits.size = x0.asg.aBits.size
  bbin : ∀ i, x.abit i ABits.binary = x0.abit i ABits.binary
  others : ∀ i c, AnaBit c → c ≠ ABits.analyzed → x.abit i c = false
  listed : Listed x
  tle : t ≤ x0.trailL.length
  two : ∃ u w : Lit, ∀ y ∈ x0.trailL.take t, x.isAnalyzed (IDX y) = true → y = u ∨ y = w
  front : ImpP Φ (fun z => ∃ y ∈ x0.trailL.take t, x.isAnalyzed (IDX y) = true ∧ z = NOT y)

theorem nodup_of_map_IDX {T : List Lit} (h : (T.map IDX).Nodup) : T.Nodup := by
  induction T with
  | nil => exact List.nodup_nil
  | cons y T ih =>
    have h1 := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hm => h1.1 (List.mem_map.mpr ⟨y, hm, rfl⟩), ih h1.2⟩

theorem mem_take_succ {T : List Lit} {t : Nat} (ht : t < T.length) {y : Lit} :
    y ∈ T.take (t + 1) ↔ y ∈ T.take t ∨ y = T[t] := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht]
  simp only [Option.toList_some, List.mem_append, List.mem_singleton]

theorem not_mem_take_self {T : List Lit} (hnd : T.Nodup) {t : Nat} (ht : t < T.length) : T[t] ∉ T.take t := by
  intro hm
  have h1 : T = T.take t ++ T[t] :: T.drop (t + 1) := by
    rw [← List.drop_eq_getElem_cons ht, List.take_append_drop]
  have := hnd; rw [h1] at this
  exact (List.nodup_append.mp this).2.2 _ hm _ (List.mem_cons_self ..) rfl

/-- The trail walk of `backbone_analyze`. -/
theorem bbAnalyzeLoop_spec (hS : SearchInv Φ S) {x0 : Solver} (hx0 : BBI Φ S x0) : ∀ (t : Nat) (x : Solver),
    AnaI Φ S x0 x t →
    (backboneAnalyzeLoop x t).1.notPorted = true ∨
    (BBI Φ S (backboneAnalyzeLoop x t).1 ∧ (backboneAnalyzeLoop x t).1.asg.trail = x0.asg.trail ∧
      (backboneAnalyzeLoop x t).1.propagate = x0.propagate ∧
      Implied Φ [NOT (backboneAnalyzeLoop x t).2] ∧ (backboneAnalyzeLoop x t).2 ∈ x0.trailL) := by
  intro t
  induction t with
  | zero => intro x _; left; rfl
  | succ t ih =>
    intro x hI
    have hT : x.asg.trail = x0.asg.trail := by rw [hI.asg]
    have hTL : x.trailL = x0.trailL := by unfold trailL; rw [hT]
    have htl : t < x0.trailL.length := by have := hI.tle; omega
    have hnd : x0.trailL.Nodup := nodup_of_map_IDX hx0.nodup
    have hlit : x.asg.trail.get! t = x0.trailL[t] := by
      rw [hT, U32Vec.get!_eq_view, List.getD_eq_getElem?_getD]; unfold trailL at htl ⊢; rw [List.getElem?_eq_getElem htl]; rfl
    unfold backboneAnalyzeLoop
    dsimp only
    rw [hlit]
    have hlitT : x0.trailL[t]? = some x0.trailL[t] := List.getElem?_eq_getElem htl
    by_cases ha : x.isAnalyzed (IDX x0.trailL[t]) = true
    · rw [ite_eq_right (by simp [ha])]
      have hrs : x.asg.aReason = x0.asg.aReason := by rw [hI.asg]
      rw [hrs]
      generalize hr : x0.asg.aReason.get! (IDX x0.trailL[t]).toNat = r
      have hR := hx0.rsn t _ hlitT
      rw [hr] at hR
      by_cases hu : (r == UNIT_REASON || r == DECISION_REASON) = true
      · rw [ite_eq_left hu]; left; rfl
      rw [ite_eq_right hu]
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hu
      rcases hR with e | ⟨e, _⟩ | ⟨_, _, hbw, k, hk, hkr⟩
      · exact absurd e hu.2
      · exact absurd e hu.1
      have hkl : k < x0.trailL.length := by have := (List.getElem?_eq_some_iff.mp hkr).1; exact this
      have hrT : r ∈ x0.trailL.take t := List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hk]; exact hkr)
      have hrT' : r ∈ x0.trailL := List.mem_of_mem_take hrT
      have hlne : ∀ y ∈ x0.trailL.take t, y ≠ x0.trailL[t] := fun y hy e => not_mem_take_self hnd htl (e ▸ hy)
      -- the resolution with the binary reason clause `[NOT r, lit]`
      have hcl : Implied Φ [NOT r, x0.trailL[t]] := hS.inv.db _ (Or.inr ⟨_, _, hbw, rfl⟩)
      -- the analyzed literals below `t` are all the same one
      obtain ⟨u, w, huw⟩ := hI.two
      have hlitA : x0.trailL[t] ∈ x0.trailL.take (t + 1) := (mem_take_succ htl).mpr (Or.inr rfl)
      have hone : ∃ o, ∀ y ∈ x0.trailL.take t, x.isAnalyzed (IDX y) = true → y = o := by
        rcases huw _ hlitA ha with e | e
        · refine ⟨w, fun y hy hya => ?_⟩
          rcases huw y ((mem_take_succ htl).mpr (Or.inl hy)) hya with e' | e'
          · exact absurd (e'.trans e.symm) (hlne y hy)
          · exact e'
        · refine ⟨u, fun y hy hya => ?_⟩
          rcases huw y ((mem_take_succ htl).mpr (Or.inl hy)) hya with e' | e'
          · exact e'
          · exact absurd (e'.trans e.symm) (hlne y hy)
      obtain ⟨o, ho⟩ := hone
      -- a model of `Φ` makes some frontier literal below `t` or `NOT r` true
      have hres : ∀ β, Φ β → (∃ y ∈ x0.trailL.take t, x.isAnalyzed (IDX y) = true ∧ litVal β (NOT y) = true) ∨
          litVal β (NOT r) = true := by
        intro β hβ
        obtain ⟨z, ⟨y, hy, hya, rfl⟩, hz⟩ := hI.front β hβ
        rcases (mem_take_succ htl).mp hy with hy' | rfl
        · exact Or.inl ⟨y, hy', hya, hz⟩
        · obtain ⟨q, hq, hqv⟩ := hcl β hβ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact Or.inr hqv
          · rw [litVal_NOT, hqv] at hz; simp at hz
      have hvs : (IDX r).toNat < x.asg.aBits.size := by
        rw [hI.bsize, hx0.bsize]; have := hS.inv.rsizes.2.1; have := hx0.valid r hrT'; unfold ValidLit at this; omega
      by_cases hra : x.isAnalyzed (IDX r) = true
      · rw [ite_eq_right (by simp [hra])]
        right
        have hro : r = o := ho r hrT hra
        obtain ⟨a1, a2, a3, _⟩ := resetOnlyAnalyzed_spec x hI.listed
        obtain ⟨f1, f2, f3, f4⟩ := clearBitsUp_frame x.analyzed ABits.analyzed x.analyzed.size x 0
        have eS : stripBB x.resetOnlyAnalyzedLiterals = stripBB x := f1
        have eA : x.resetOnlyAnalyzedLiterals.asg = { x0.asg with aBits := x.resetOnlyAnalyzedLiterals.asg.aBits } := by
          show (x.clearBitsUp x.analyzed ABits.analyzed 0 x.analyzed.size).asg = _
          rw [f2]
          conv => lhs; rw [hI.asg]
          rfl
        refine ⟨⟨eS.trans (hI.strip.trans hx0.strip), fun j => ?_, ?_, ?_, ?_, ?_, fun i => ?_, fun i c hc => ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, fun i y hy => ?_, ?_, ?_, ?_, resetOnlyAnalyzed_size x⟩, by rw [eA], by rw [a1.propagate, hI.propagate], ?_, hrT'⟩
        all_goals first
          | (have eT : x.resetOnlyAnalyzedLiterals.trailL = x0.trailL := by unfold trailL; rw [eA]
             first
              | (rw [eA, eT]; exact hx0.vals j)
              | (rw [eA]; exact hx0.vsize)
              | (rw [eA]; exact hx0.lsize)
              | (rw [eA]; exact hx0.rsize)
              | (rw [a1.bitsSize, hI.bsize]; exact hx0.bsize)
              | (rw [eT]; exact hx0.nodup)
              | (rw [eT]; exact hx0.valid)
              | (rw [eT]; exact hx0.unas)
              | (rw [eT]; exact hx0.nv)
              | (rw [a1.propagate, hI.propagate, eT]; exact hx0.prop)
              | (rw [eA]; exact hx0.lkeep)
              | (rw [eA]; exact hx0.rkeep)
              | skip)
        · -- binary bits
          have := a1.binBit i.toNat
          have e2 : x.resetOnlyAnalyzedLiterals.abit i ABits.binary = x.abit i ABits.binary := by
            unfold abit abits; rw [this]
          rw [e2, hI.bbin i]; exact hx0.bbin i
        · by_cases hca : c = ABits.analyzed
          · subst hca; exact a2 i
          · rw [a3 i c hca hc]; exact hI.others i c hc hca
        · have eF : x.resetOnlyAnalyzedLiterals.flags = x.flags := f3
          rw [eF, hI.flags]; exact hx0.act
        · have eF : x.resetOnlyAnalyzedLiterals.flags = x.flags := f3
          rw [eF, hI.flags]; exact hx0.fx
        · have eT : x.resetOnlyAnalyzedLiterals.trailL = x0.trailL := by unfold trailL; rw [eA]
          rw [eT] at hy ⊢; rw [eA]; exact hx0.rsn i y hy
        · intro β hβ
          rcases hres β hβ with ⟨y, hy, hya, hv⟩ | hv
          · rw [ho y hy hya, ← hro] at hv; exact ⟨_, List.mem_singleton_self _, hv⟩
          · exact ⟨_, List.mem_singleton_self _, hv⟩
      · rw [ite_eq_left (by simpa using hra)]
        have hpa : ∀ i : UInt32, (x.pushAnalyzed (IDX r)).isAnalyzed i = (IDX r = i ∨ x.isAnalyzed i = true) := by
          intro i
          have := pushAnalyzed_abit x (IDX r) i hvs ABits.analyzed (Or.inl rfl)
          unfold isAnalyzed; rw [this]
          by_cases e : IDX r = i
          · simp [e]
          · simp [e]
        refine ih (x.pushAnalyzed (IDX r)) ⟨(stripBB_pushAnalyzed x _).trans hI.strip, ?_, hI.flags, hI.propagate,
          ?_, fun i => ?_, fun i c hc hca => ?_, pushAnalyzed_listed x _ hvs hI.listed, by omega, ⟨o, r, fun y hy hya => ?_⟩,
          fun β hβ => ?_⟩
        · have e0 : (x.pushAnalyzed (IDX r)).asg = { x.asg with aBits := (x.pushAnalyzed (IDX r)).asg.aBits } := rfl
          rw [e0]
          conv => lhs; rw [hI.asg]
        · show (x.asg.aBits.set! _ _).size = _; rw [ByteArray.size_set!']; exact hI.bsize
        · rw [← hI.bbin i]
          show (x.setABit (IDX r) ABits.analyzed true).abit i ABits.binary = _
          rw [abit_setABit x (IDX r) i _ _ true hvs (Or.inr ⟨by decide, by decide⟩)]
          rw [ite_eq_right (fun h => absurd h.2 (by decide))]
        · rw [pushAnalyzed_abit x (IDX r) i hvs c hc]
          simp only [hca, and_false, ite_false]
          exact hI.others i c hc hca
        · rw [hpa] at hya
          rcases hya with e | e
          · right
            exact nodup_map_eq hx0.nodup (List.mem_of_mem_take hy) hrT' e.symm
          · left; exact ho y hy e
        · rcases hres β hβ with ⟨y, hy, hya, hv⟩ | hv
          · exact ⟨_, ⟨y, hy, by rw [hpa]; exact Or.inr hya, rfl⟩, hv⟩
          · exact ⟨_, ⟨r, hrT, by rw [hpa]; exact Or.inl rfl, rfl⟩, hv⟩
    · rw [ite_eq_left (by simpa using ha)]
      refine ih x ⟨hI.strip, hI.asg, hI.flags, hI.propagate, hI.bsize, hI.bbin, hI.others, hI.listed, by omega, ?_, ?_⟩
      · obtain ⟨u, w, huw⟩ := hI.two
        exact ⟨u, w, fun y hy hya => huw y ((mem_take_succ htl).mpr (Or.inl hy)) hya⟩
      · intro β hβ
        obtain ⟨z, ⟨y, hy, hya, rfl⟩, hz⟩ := hI.front β hβ
        rcases (mem_take_succ htl).mp hy with hy | rfl
        · exact ⟨_, ⟨y, hy, hya, rfl⟩, hz⟩
        · exact absurd hya ha

/-- `backbone_analyze`: the UIP of a backbone conflict has an implied negation. -/
theorem bbAnalyze_spec (hS : SearchInv Φ S) (hl0 : S.level = 0) {x : Solver} (hx : BBI Φ S x) (hcf : BBConf S x) :
    x.backboneAnalyze.1.notPorted = true ∨
    (BBI Φ S x.backboneAnalyze.1 ∧ x.backboneAnalyze.1.asg.trail = x.asg.trail ∧
      x.backboneAnalyze.1.propagate = x.propagate ∧
      Implied Φ [NOT x.backboneAnalyze.2] ∧ x.backboneAnalyze.2 ∈ x.trailL) := by
  have hc := hS.inv.core
  have heq : x.backboneAnalyze = ((x.pushAnalyzed (IDX x.conflictLit0)).pushAnalyzed (IDX x.conflictLit1)).backboneAnalyzeLoop
      ((x.pushAnalyzed (IDX x.conflictLit0)).pushAnalyzed (IDX x.conflictLit1)).asg.trail.size := rfl
  rw [heq]
  obtain ⟨h0, hbw, hf1⟩ := hcf
  generalize hc0 : x.conflictLit0 = c0 at h0 hbw ⊢
  generalize hc1 : x.conflictLit1 = c1 at hbw hf1 ⊢
  obtain ⟨_, hv0, hv1, _⟩ := hS.inv.ws.bin _ _ hbw
  have hbs : ∀ l : Lit, S.ValidLit l → (IDX l).toNat < x.asg.aBits.size := fun l hl => by
    rw [hx.bsize]; have := hS.inv.rsizes.2.1; unfold ValidLit at hl; omega
  generalize hx1 : x.pushAnalyzed (IDX c0) = x1
  generalize hx2 : x1.pushAnalyzed (IDX c1) = x2
  have hb1 : (IDX c1).toNat < x1.asg.aBits.size := by
    rw [← hx1]; show (IDX c1).toNat < (x.asg.aBits.set! _ _).size; rw [ByteArray.size_set!']; exact hbs c1 hv1
  have hA2 : ∀ i : UInt32, x2.isAnalyzed i = (IDX c1 = i ∨ IDX c0 = i) := by
    intro i
    have e2 := pushAnalyzed_abit x1 (IDX c1) i hb1 ABits.analyzed (Or.inl rfl)
    have e1 := pushAnalyzed_abit x (IDX c0) i (hbs c0 hv0) ABits.analyzed (Or.inl rfl)
    unfold isAnalyzed; rw [← hx2, e2, ← hx1, e1]
    have : x.abit i ABits.analyzed = false := hx.bclean i _ anaBit_analyzed
    rw [this]
    by_cases a : IDX c1 = i <;> by_cases b : IDX c0 = i <;> simp [a, b]
  have hI : AnaI Φ S x x2 x2.asg.trail.size := by
    have eT2 : x2.asg.trail = x.asg.trail := by rw [← hx2, ← hx1]; rfl
    refine ⟨by rw [← hx2, ← hx1]; rfl, by rw [← hx2, ← hx1]; rfl, by rw [← hx2, ← hx1]; rfl, by rw [← hx2, ← hx1]; rfl,
      ?_, fun i => ?_, fun i cc hcc hca => ?_, ?_, by rw [eT2]; unfold trailL; simp, ⟨NOT c0, NOT c1, ?_⟩, ?_⟩
    · rw [← hx2]; show (x1.asg.aBits.set! _ _).size = _; rw [ByteArray.size_set!', ← hx1]
      show (x.asg.aBits.set! _ _).size = _; rw [ByteArray.size_set!']
    · rw [← hx2]
      show (x1.setABit (IDX c1) ABits.analyzed true).abit i ABits.binary = _
      rw [abit_setABit x1 (IDX c1) i _ _ true hb1 (Or.inr ⟨by decide, by decide⟩),
        ite_eq_right (fun h => absurd h.2 (by decide)), ← hx1]
      show (x.setABit (IDX c0) ABits.analyzed true).abit i ABits.binary = _
      rw [abit_setABit x (IDX c0) i _ _ true (hbs c0 hv0) (Or.inr ⟨by decide, by decide⟩),
        ite_eq_right (fun h => absurd h.2 (by decide))]
    · rw [← hx2, pushAnalyzed_abit x1 (IDX c1) i hb1 cc hcc]
      simp only [hca, and_false, ite_false]
      rw [← hx1, pushAnalyzed_abit x (IDX c0) i (hbs c0 hv0) cc hcc]
      simp only [hca, and_false, ite_false]
      exact hx.bclean i cc hcc
    · rw [← hx2]
      refine pushAnalyzed_listed x1 _ hb1 ?_
      rw [← hx1]
      refine pushAnalyzed_listed x _ (hbs c0 hv0) ?_
      intro cc hcc i hi; rw [hx.bclean i cc hcc] at hi; simp at hi
    · intro y hy hya
      rw [eT2] at hy
      have hyT : y ∈ x.trailL := by unfold trailL; exact List.mem_of_mem_take hy
      rw [hA2] at hya
      rcases hya with e | e
      · right
        rcases (IDX_eq_iff y c1).mp e.symm with rfl | rfl
        · exfalso
          have ht := (hx.isTrue hc y).mpr (Or.inl hyT)
          unfold IsTrue at ht; unfold IsFalse at hf1; rw [ht] at hf1; simp [VAL_TRUE, VAL_FALSE] at hf1
        · rfl
      · left
        rcases (IDX_eq_iff y c0).mp e.symm with rfl | rfl
        · exfalso; exact NOT_ne' y (nodup_map_eq hx.nodup h0 hyT (by rw [IDX_NOT]))
        · rfl
    · intro β hβ
      rw [eT2]
      have hTk : x.trailL.take x.asg.trail.size = x.trailL := List.take_of_length_le (by unfold trailL; simp)
      rw [hTk]
      obtain ⟨q, hq, hqv⟩ := hS.inv.db [c0, c1] (Or.inr ⟨_, _, hbw, rfl⟩) β hβ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨q, ⟨NOT q, h0, by rw [hA2, IDX_NOT]; exact Or.inr rfl, by rw [NOT_NOT]⟩, hqv⟩
      · by_cases hn : NOT q ∈ x.trailL
        · exact ⟨q, ⟨NOT q, hn, by rw [hA2, IDX_NOT]; exact Or.inl rfl, by rw [NOT_NOT]⟩, hqv⟩
        · exfalso
          rcases (hx.isFalse hc q).mp hf1 with h | h
          · exact hn h
          · have ht : S.IsTrue (NOT q) := (hc.valCons (NOT q)).1.mpr (by rw [NOT_NOT]; exact h)
            have hl : S.lvl (NOT q) = 0 := by have := hS.inv.levelOK.trueLe _ ht; rw [hl0] at this; simpa using this
            obtain ⟨z, hz, hzv⟩ := hS.inv.roots _ ht hl β hβ
            simp only [List.mem_singleton] at hz
            rw [hz, litVal_NOT, hqv] at hzv; simp at hzv
  rw [show x2.asg.trail.size = x2.asg.trail.size from rfl]
  rcases bbAnalyzeLoop_spec hS hx _ x2 hI with h | ⟨g1, g2, g3, g4, g5⟩
  · exact Or.inl h
  · exact Or.inr ⟨g1, g2, g3, g4, g5⟩

/-! ### Backtracking the temporary assignments -/

theorem unassignFrom_spec (trail : U32Vec) : ∀ (v : ByteArray) (i : Nat),
    (unassignFrom v trail i).size = v.size ∧
    ∀ j, (unassignFrom v trail i).get! j =
      if (∃ y ∈ trail.view.drop i, y.toNat = j ∨ (NOT y).toNat = j) then 0 else v.get! j := by
  intro v i
  induction v, i using unassignFrom.induct trail with
  | case1 v i hi lit ih =>
    rw [unassignFrom, ite_eq_left hi]
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by rw [h1]; simp, fun j => ?_⟩
    rw [h2 j]
    have hd : trail.view.drop i = lit :: trail.view.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [U32Vec.length_view]; exact hi)]
      congr 1; show trail.view[i]'(by rw [U32Vec.length_view]; exact hi) = trail.get! i
      rw [U32Vec.get!_eq_view, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [U32Vec.length_view]; exact hi)]; rfl
    rw [hd]
    by_cases hj : ∃ y ∈ trail.view.drop (i + 1), y.toNat = j ∨ (NOT y).toNat = j
    · rw [ite_eq_left hj, ite_eq_left ⟨_, List.mem_cons_of_mem _ hj.choose_spec.1, hj.choose_spec.2⟩]
    · rw [ite_eq_right hj]
      by_cases hl : lit.toNat = j ∨ (NOT lit).toNat = j
      · rw [ite_eq_left ⟨lit, List.mem_cons_self .., hl⟩]
        rcases hl with rfl | rfl
        · by_cases e : (NOT lit).toNat = lit.toNat
          · rw [e]; rw [ByteArray.get!_set!]; split <;> first | rfl | (rw [ByteArray.get!_oob]; simp_all)
          · rw [ByteArray.get!_set!_ne _ _ _ _ e, ByteArray.get!_set!]; split
            · rfl
            · rw [ByteArray.get!_oob]; simp_all
        · rw [ByteArray.get!_set!]; split
          · rfl
          · rw [ByteArray.get!_oob]; simp_all
      · rw [ite_eq_right (by
          rintro ⟨y, hy, hy'⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hl hy'
          · exact hj ⟨y, hy, hy'⟩)]
        simp only [not_or] at hl
        rw [ByteArray.get!_set!_ne _ _ _ _ hl.2, ByteArray.get!_set!_ne _ _ _ _ hl.1]
  | case2 v i hi =>
    rw [unassignFrom, ite_eq_right hi]
    refine ⟨rfl, fun j => ?_⟩
    rw [List.drop_eq_nil_of_le (by rw [U32Vec.length_view]; omega)]; simp

theorem backboneBacktrack_trailL (x : Solver) (saved : Nat) (lv : UInt32) :
    (x.backboneBacktrack saved lv).trailL = x.trailL.take saved := by
  unfold backboneBacktrack trailL; dsimp only; rw [U32Vec.view_shrink]

/-- `backbone_backtrack` to trail position `saved`. -/
theorem BBI.backtrack (hS : SearchInv Φ S) (h : BBI Φ S x) {saved : Nat} (hs : saved ≤ x.trailL.length) (lv : UInt32) :
    BBI Φ S (x.backboneBacktrack saved lv) := by
  have hc := hS.inv.core
  have eT := backboneBacktrack_trailL x saved lv
  have hnd := nodup_of_map_IDX h.nodup
  have hsplit : x.trailL = x.trailL.take saved ++ x.trailL.drop saved := (List.take_append_drop _ _).symm
  -- a temporary literal has unassigned values in `S`
  have hz : ∀ y ∈ x.trailL, S.asg.values.get! y.toNat = 0 ∧ S.asg.values.get! (NOT y).toNat = 0 := fun y hy =>
    values_zero_of_unassigned hc (h.unas y hy)
  obtain ⟨u1, u2⟩ := unassignFrom_spec x.asg.trail x.asg.values saved
  refine ⟨rfl |>.trans h.strip, fun j => ?_, ?_, h.lsize, h.rsize, h.bsize, h.bbin, h.bclean, h.act, h.fx, ?_,
    fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun i y hy => ?_,
    by rw [eT]; show saved ≤ _; simp; omega, h.lkeep, h.rkeep, h.aempty⟩
  · rw [eT]
    show (unassignFrom x.asg.values x.asg.trail saved).get! j = _
    rw [u2 j]
    have hdr : x.asg.trail.view.drop saved = x.trailL.drop saved := rfl
    rw [hdr]
    split
    · rename_i hj
      obtain ⟨y, hy, hyj⟩ := hj
      have hyT : y ∈ x.trailL := List.mem_of_mem_drop hy
      -- no literal of the kept part has the variable of `y`
      have hk : ∀ y' ∈ x.trailL.take saved, IDX y' ≠ IDX y := by
        intro y' hy' e
        have := nodup_map_eq h.nodup (List.mem_of_mem_take hy') hyT e
        subst this
        rw [hsplit] at hnd
        exact (List.nodup_append.mp hnd).2.2 _ hy' _ hy rfl
      unfold ovl
      have a1 : (x.trailL.take saved).any (·.toNat == j) = false := by
        cases e : (x.trailL.take saved).any (·.toNat == j)
        · rfl
        · exfalso
          obtain ⟨y', hy', e'⟩ := List.any_eq_true.mp e
          have e' : y'.toNat = j := by simpa using e'
          apply hk y' hy'
          rcases hyj with e2 | e2
          · rw [UInt32.toNat_inj.mp (e'.trans e2.symm)]
          · rw [UInt32.toNat_inj.mp (e'.trans e2.symm), IDX_NOT]
      have a2 : (x.trailL.take saved).any (fun z => (NOT z).toNat == j) = false := by
        cases e : (x.trailL.take saved).any (fun z => (NOT z).toNat == j)
        · rfl
        · exfalso
          obtain ⟨y', hy', e'⟩ := List.any_eq_true.mp e
          have e' : (NOT y').toNat = j := by simpa using e'
          apply hk y' hy'
          rcases hyj with e2 | e2
          · have := UInt32.toNat_inj.mp (e'.trans e2.symm); rw [← IDX_NOT y', this]
          · have := UInt32.toNat_inj.mp (e'.trans e2.symm)
            rw [← IDX_NOT y', this, IDX_NOT]
      rw [a1, a2]
      simp only [Bool.false_eq_true, ite_false]
      rcases hyj with rfl | rfl
      · exact (hz y hyT).1.symm
      · exact (hz y hyT).2.symm
    · rename_i hj
      rw [h.vals j]
      unfold ovl
      have e1 : x.trailL.any (·.toNat == j) = (x.trailL.take saved).any (·.toNat == j) := by
        conv => lhs; rw [hsplit]
        rw [List.any_append]
        have : (x.trailL.drop saved).any (·.toNat == j) = false := by
          cases e : (x.trailL.drop saved).any (·.toNat == j)
          · rfl
          · exfalso; obtain ⟨y, hy, e'⟩ := List.any_eq_true.mp e
            exact hj ⟨y, hy, Or.inl (by simpa using e')⟩
        rw [this, Bool.or_false]
      have e2 : x.trailL.any (fun z => (NOT z).toNat == j) = (x.trailL.take saved).any (fun z => (NOT z).toNat == j) := by
        conv => lhs; rw [hsplit]
        rw [List.any_append]
        have : (x.trailL.drop saved).any (fun z => (NOT z).toNat == j) = false := by
          cases e : (x.trailL.drop saved).any (fun z => (NOT z).toNat == j)
          · rfl
          · exfalso; obtain ⟨y, hy, e'⟩ := List.any_eq_true.mp e
            exact hj ⟨y, hy, Or.inr (by simpa using e')⟩
        rw [this, Bool.or_false]
      rw [e1, e2]
  · show (unassignFrom x.asg.values x.asg.trail saved).size = _; rw [u1]; exact h.vsize
  · rw [eT]; exact (List.take_sublist _ _).map _ |>.nodup h.nodup
  · rw [eT] at hy; exact h.valid y (List.mem_of_mem_take hy)
  · rw [eT] at hy; exact h.unas y (List.mem_of_mem_take hy)
  · rw [eT] at hy; exact h.nv y (List.mem_of_mem_take hy)
  · rw [eT] at hy ⊢
    have hi : i < saved := by have := (List.getElem?_eq_some_iff.mp hy).1; simp at this; omega
    have hy' : x.trailL[i]? = some y := by rw [List.getElem?_take_of_lt hi] at hy; exact hy
    show BBReason Φ S _ i y (x.asg.aReason.get! (IDX y).toNat)
    rcases h.rsn i y hy' with e | e | ⟨e1, e2, e3, k, hk, hkr⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨e1, e2, e3, k, hk, by rw [List.getElem?_take_of_lt (by omega)]; exact hkr⟩)

end

end Solver
end LeanKissat
