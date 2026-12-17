import LeanKissat.Proofs.CongPrimW

/-!
# Congruence closure: `find_units` and `find_equivalences`

`find_units` learns `lit` if `lit ∨ x` and `lit ∨ NOT x` are binary clauses. `find_equivalences`
merges `lit` and `other` if `NOT lit ∨ other` and `lit ∨ NOT other` are binary clauses. Both
restart on the same variable after a unit or merge (`goto RESTART`): a learned unit makes the
variable inactive, and a merge decreases the number of representatives.
-/

namespace LeanKissat
namespace Closure
open Solver

variable {Φ : (Nat → Bool) → Prop}

namespace CFind

/-! ### Scratch marks -/

/-- The search invariant with other clean marks and an empty analyzed stack. -/
theorem searchInv_scratch {t : Solver} (hs : SearchInv Φ t) (M : ByteArray) (A : U32Vec)
    (h0 : ∀ j, M.get! j = 0) (hsz : M.size = t.marks.size) (ha : A.size = 0) :
    SearchInv Φ { t with marks := M, analyzed := A } := by
  have hsame : Same { t with marks := M, analyzed := A } t :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [ha, hs.anaEmpty]⟩
  exact ⟨hsame.sinv hs.inv, fun c hc => hs.invS c hc, fun i b hb => hs.clean i b hb, hs.clauseEmpty,
    hs.incons, hs.watching, hs.imp.congr rfl rfl rfl rfl, ⟨h0, by rw [hsz]; exact hs.marks.2⟩, hs.ll,
    hs.act.of_dec rfl rfl rfl (fun _ => Iff.rfl) (DecStep.of_eq rfl rfl rfl) rfl rfl,
    hs.x.congr (s := t) rfl rfl rfl, hs.levelsEmpty, hs.shrinkEmpty, ha,
    hs.cap.mono (SzMono.of_eq rfl rfl rfl rfl rfl rfl hsz rfl rfl rfl rfl) rfl⟩

/-- `WIE` with other clean marks and an empty analyzed stack. -/
theorem wie_scratch {ex : Nat} {s0 : Solver} {c : Closure} {t : Solver} (h : WIE ex Φ s0 c t)
    (M : ByteArray) (A : U32Vec) (h0 : ∀ j, M.get! j = 0) (hsz : M.size = t.marks.size) (ha : A.size = 0) :
    WIE ex Φ s0 c { t with marks := M, analyzed := A } :=
  { h with
    inv := searchInv_scratch h.inv M A h0 hsz ha
    cont := ⟨h.cont.unsat, h.cont.cov.trans
      (CovRel.of_tau (fun _ hτ => ⟨hτ.neg, hτ.irr, hτ.roots⟩) rfl rfl rfl)⟩ }

/-- `WOE` with other clean marks and an empty analyzed stack. -/
theorem woe_scratch {ex : Nat} {s0 : Solver} {c : Closure} {u : Solver} {m1 : ByteArray} {a1 : U32Vec}
    (h : WOE ex Φ s0 c { u with marks := m1, analyzed := a1 })
    (M : ByteArray) (A : U32Vec) (h0 : ∀ j, M.get! j = 0) (hsz : M.size = m1.size) (ha : A.size = 0) :
    WOE ex Φ s0 c { u with marks := M, analyzed := A } :=
  ⟨h.1, fun hi => wie_scratch (h.2 hi) M A h0 hsz ha⟩

/-- `WIE` for the closure with another `units` field. -/
theorem wie_units {ex : Nat} {s0 : Solver} {c : Closure} {t : Solver} (h : WIE ex Φ s0 c t) (k : Nat) :
    WIE ex Φ s0 { c with units := k } t :=
  { h with ci := ⟨h.ci.rsize, h.ci.repr, h.ci.tab, h.ci.gates⟩ }

/-! ### Watch lists -/

/-- A binary word whose preceding words are all binary is a binary entry. -/
theorem bin_mem_list : ∀ (L : List UInt32) (q : Nat) (hq : q < L.length),
    (∀ i (hi : i < L.length), i ≤ q → watchIsBinary L[i] = true) →
    WEntry.bin (watchLit L[q]) ∈ parseWatches L
  | [], _, hq, _ => absurd hq (by simp)
  | w :: L, q, hq, hb => by
    have hw : watchIsBinary w = true := hb 0 (by simp) (Nat.zero_le _)
    have e : parseWatches (w :: L) = .bin (watchLit w) :: parseWatches L := by
      rw [parseWatches.eq_def]; simp only [hw, ite_true]
    rw [e]
    cases q with
    | zero => exact List.mem_cons_self ..
    | succ q =>
      refine List.mem_cons_of_mem _ ?_
      have hq' : q < L.length := by simp at hq; omega
      exact bin_mem_list L q hq' (fun i hi hle => hb (i + 1) (by simp; omega) (by omega))

/-- A binary word of a watch list whose preceding words are all binary is a binary entry. -/
theorem bin_mem {ws : WVec} {q : Nat} (hq : q < ws.size)
    (hb : ∀ i, i ≤ q → watchIsBinary (ws.get! i) = true) :
    WEntry.bin (watchLit (ws.get! q)) ∈ parseWatches ws.data.toList := by
  have hl : q < ws.data.toList.length := by simpa [WVec.size] using hq
  rw [wget_lt ws q hl]
  exact bin_mem_list _ q hl (fun i hi hle => by rw [← wget_lt ws i hi]; exact hb i hle)

/-- The marks of the scans: every mark is the literal of a binary entry of `ws` and on the
  marked stack, and the size of the marks is kept. -/
structure MarkI (ws : WVec) (m0 : ByteArray) (marks : ByteArray) (marked : U32Vec) : Prop where
  ent : ∀ j, marks.get! j ≠ 0 → ∃ o : Lit, WEntry.bin o ∈ parseWatches ws.data.toList ∧ o.toNat = j
  stk : ∀ j, marks.get! j ≠ 0 → ∃ i, i < marked.size ∧ (marked.get! i).toNat = j
  size : marks.size = m0.size

/-- Clean marks with an empty marked stack. -/
theorem MarkI.init (ws : WVec) {m0 : ByteArray} (h0 : ∀ j, m0.get! j = 0) (A : U32Vec) : MarkI ws m0 m0 A :=
  ⟨fun j hj => absurd (h0 j) hj, fun j hj => absurd (h0 j) hj, rfl⟩

/-- Marking the literal of the binary word at `p`. -/
theorem MarkI.mark {ws : WVec} {m0 marks : ByteArray} {marked : U32Vec} (h : MarkI ws m0 marks marked)
    {p : Nat} (hp : p < ws.size) (hb : ∀ i, i ≤ p → watchIsBinary (ws.get! i) = true) :
    MarkI ws m0 (marks.set! (watchLit (ws.get! p)).toNat 1) (marked.push (watchLit (ws.get! p))) := by
  have hm := bin_mem hp hb
  refine ⟨fun j hj => ?_, fun j hj => ?_, by rw [ByteArray.size_set!]; exact h.size⟩
  · rw [ByteArray.get!_set!] at hj
    by_cases e : (watchLit (ws.get! p)).toNat = j ∧ (watchLit (ws.get! p)).toNat < marks.size
    · exact ⟨_, hm, e.1⟩
    · rw [ite_eq_right e] at hj; exact h.ent j hj
  · rw [ByteArray.get!_set!] at hj
    by_cases e : (watchLit (ws.get! p)).toNat = j ∧ (watchLit (ws.get! p)).toNat < marks.size
    · refine ⟨marked.size, by rw [U32Vec.size_push]; omega, ?_⟩
      rw [U32Vec.get!_push, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]; exact e.1
    · rw [ite_eq_right e] at hj
      obtain ⟨i, hi, hie⟩ := h.stk j hj
      refine ⟨i, by rw [U32Vec.size_push]; omega, ?_⟩
      rw [U32Vec.get!_push, ite_eq_left hi]; exact hie

theorem ne_of_bne {a b : UInt8} (h : (a != b) = true) : a ≠ b := by simpa using h

/-- The scan of `find_units`: a found unit has a binary entry `o` and a binary entry `NOT o`. -/
theorem fuScan_spec (ws : WVec) (m0 : ByteArray) (p : Nat) (marks : ByteArray) (marked : U32Vec)
    (hb : ∀ i, i < p → watchIsBinary (ws.get! i) = true) (hp : p ≤ ws.size) (h : MarkI ws m0 marks marked) :
    ((fuScan ws p marks marked).1 = true → ∃ o : Lit, WEntry.bin o ∈ parseWatches ws.data.toList ∧
      WEntry.bin (NOT o) ∈ parseWatches ws.data.toList) ∧
    MarkI ws m0 (fuScan ws p marks marked).2.1 (fuScan ws p marks marked).2.2 := by
  rw [fuScan]
  by_cases hlt : p < ws.size
  · rw [ite_eq_left hlt]
    dsimp only
    by_cases hw : (!watchIsBinary (ws.get! p)) = true
    · rw [ite_eq_left hw]; exact ⟨fun e => absurd e (by simp), h⟩
    · rw [ite_eq_right hw]
      have hwb : watchIsBinary (ws.get! p) = true := by simpa using hw
      have hb' : ∀ i, i ≤ p → watchIsBinary (ws.get! i) = true := fun i hi => by
        rcases Nat.lt_or_eq_of_le hi with hi | rfl
        · exact hb i hi
        · exact hwb
      have hb1 : ∀ i, i < p + 1 → watchIsBinary (ws.get! i) = true := fun i hi => hb' i (by omega)
      by_cases hn : (marks.get! (NOT (watchLit (ws.get! p))).toNat != 0) = true
      · rw [ite_eq_left hn]
        refine ⟨fun _ => ?_, h⟩
        obtain ⟨o, ho, hoe⟩ := h.ent _ (ne_of_bne hn)
        have : o = NOT (watchLit (ws.get! p)) := UInt32.toNat_inj.mp hoe
        exact ⟨_, bin_mem hlt hb', by rw [← this]; exact ho⟩
      · rw [ite_eq_right hn]
        by_cases hm : (marks.get! (watchLit (ws.get! p)).toNat != 0) = true
        · rw [ite_eq_left hm]; exact fuScan_spec ws m0 (p + 1) marks marked hb1 hlt h
        · rw [ite_eq_right hm]
          exact fuScan_spec ws m0 (p + 1) _ _ hb1 hlt (h.mark hlt hb')
  · rw [ite_eq_right hlt]; exact ⟨fun e => absurd e (by simp), h⟩
termination_by ws.size - p

/-- The marking loop of `find_equivalences`. -/
theorem feMark_spec (lit : Lit) (ws : WVec) (m0 : ByteArray) (p : Nat) (marks : ByteArray) (marked : U32Vec)
    (hb : ∀ i, i < p → watchIsBinary (ws.get! i) = true) (hp : p ≤ ws.size) (h : MarkI ws m0 marks marked) :
    MarkI ws m0 (feMark lit ws p marks marked).1 (feMark lit ws p marks marked).2 := by
  rw [feMark]
  by_cases hlt : p < ws.size
  · rw [ite_eq_left hlt]
    dsimp only
    by_cases hw : (!watchIsBinary (ws.get! p)) = true
    · rw [ite_eq_left hw]; exact h
    · rw [ite_eq_right hw]
      have hwb : watchIsBinary (ws.get! p) = true := by simpa using hw
      have hb' : ∀ i, i ≤ p → watchIsBinary (ws.get! i) = true := fun i hi => by
        rcases Nat.lt_or_eq_of_le hi with hi | rfl
        · exact hb i hi
        · exact hwb
      have hb1 : ∀ i, i < p + 1 → watchIsBinary (ws.get! i) = true := fun i hi => hb' i (by omega)
      by_cases hl : lit > watchLit (ws.get! p)
      · rw [ite_eq_left hl]; exact feMark_spec lit ws m0 (p + 1) marks marked hb1 hlt h
      · rw [ite_eq_right hl]
        by_cases hm : (marks.get! (watchLit (ws.get! p)).toNat != 0) = true
        · rw [ite_eq_left hm]; exact feMark_spec lit ws m0 (p + 1) marks marked hb1 hlt h
        · rw [ite_eq_right hm]
          exact feMark_spec lit ws m0 (p + 1) _ _ hb1 hlt (h.mark hlt hb')
  · rw [ite_eq_right hlt]; exact h
termination_by ws.size - p

/-- The search loop of `find_equivalences`: the found `other` is a binary entry with `NOT other`
  marked and another representative. -/
theorem feSearch_spec (c : Closure) (lit : Lit) (ws : WVec) (marks : ByteArray) (p : Nat)
    (hb : ∀ i, i < p → watchIsBinary (ws.get! i) = true) (o : Lit) (he : feSearch c lit ws p marks = some o) :
    WEntry.bin o ∈ parseWatches ws.data.toList ∧ marks.get! (NOT o).toNat ≠ 0 ∧
      c.findRepr lit ≠ c.findRepr o := by
  rw [feSearch] at he
  by_cases hlt : p < ws.size
  · rw [ite_eq_left hlt] at he
    dsimp only at he
    by_cases hw : (!watchIsBinary (ws.get! p)) = true
    · rw [ite_eq_left hw] at he; exact absurd he (by simp)
    · rw [ite_eq_right hw] at he
      have hwb : watchIsBinary (ws.get! p) = true := by simpa using hw
      have hb' : ∀ i, i ≤ p → watchIsBinary (ws.get! i) = true := fun i hi => by
        rcases Nat.lt_or_eq_of_le hi with hi | rfl
        · exact hb i hi
        · exact hwb
      have hb1 : ∀ i, i < p + 1 → watchIsBinary (ws.get! i) = true := fun i hi => hb' i (by omega)
      by_cases h1 : NOT lit > watchLit (ws.get! p)
      · rw [ite_eq_left h1] at he; exact feSearch_spec c lit ws marks (p + 1) hb1 o he
      · rw [ite_eq_right h1] at he
        by_cases h2 : (lit == watchLit (ws.get! p)) = true
        · rw [ite_eq_left h2] at he; exact feSearch_spec c lit ws marks (p + 1) hb1 o he
        · rw [ite_eq_right h2] at he
          by_cases h3 : (marks.get! (NOT (watchLit (ws.get! p))).toNat != 0 &&
              c.findRepr lit != c.findRepr (watchLit (ws.get! p))) = true
          · rw [ite_eq_left h3] at he
            have ho : watchLit (ws.get! p) = o := Option.some.inj he
            subst ho
            simp only [Bool.and_eq_true] at h3
            exact ⟨bin_mem hlt hb', ne_of_bne h3.1, by simpa using h3.2⟩
          · rw [ite_eq_right h3] at he; exact feSearch_spec c lit ws marks (p + 1) hb1 o he
  · rw [ite_eq_right hlt] at he; exact absurd he (by simp)
termination_by ws.size - p

/-! ### Unmarking -/

/-- Unmarking a list of positions. -/
theorem foldl_clear (f : Nat → Nat) : ∀ (L : List Nat) (m : ByteArray),
    (L.foldl (fun m i => m.set! (f i) 0) m).size = m.size ∧
    ((∀ j, m.get! j ≠ 0 → ∃ i ∈ L, f i = j) → ∀ j, (L.foldl (fun m i => m.set! (f i) 0) m).get! j = 0)
  | [], m => ⟨rfl, fun h j => Classical.byContradiction fun e => by
      obtain ⟨i, hi, -⟩ := h j e; simp at hi⟩
  | i :: L, m => by
    obtain ⟨ih1, ih2⟩ := foldl_clear f L (m.set! (f i) 0)
    refine ⟨by simp only [List.foldl_cons]; rw [ih1, ByteArray.size_set!], fun h => ?_⟩
    simp only [List.foldl_cons]
    refine ih2 (fun j hj => ?_)
    rw [ByteArray.get!_set!] at hj
    by_cases e : f i = j ∧ f i < m.size
    · rw [ite_eq_left e] at hj; exact absurd rfl hj
    · rw [ite_eq_right e] at hj
      obtain ⟨i', hi', hie⟩ := h j hj
      rcases List.mem_cons.mp hi' with rfl | hi'
      · exfalso
        have hge : ¬ j < m.size := fun hlt => e ⟨hie, by rw [hie]; exact hlt⟩
        exact hj (ByteArray.get!_oob m j hge)
      · exact ⟨i', hi', hie⟩

/-- `unmark_all` restores clean marks of the same size. -/
theorem unmarkAll_spec {marked : U32Vec} {marks : ByteArray}
    (h : ∀ j, marks.get! j ≠ 0 → ∃ i, i < marked.size ∧ (marked.get! i).toNat = j) :
    (unmarkAll marked marks).size = marks.size ∧ ∀ j, (unmarkAll marked marks).get! j = 0 := by
  obtain ⟨h1, h2⟩ := foldl_clear (fun i => (marked.get! i).toNat) (List.range marked.size) marks
  refine ⟨h1, h2 (fun j hj => ?_)⟩
  obtain ⟨i, hi, hie⟩ := h j hj
  exact ⟨i, List.mem_range.mpr hi, hie⟩

theorem clear_size (a : U32Vec) : a.clear.size = 0 := by
  show (a.shrink 0).size = 0
  rw [U32Vec.size_shrink]; omega

/-- Marks without a marked literal are clean. -/
theorem clean_of_empty {ws : WVec} {m0 marks : ByteArray} {marked : U32Vec} (h : MarkI ws m0 marks marked)
    (h0 : marked.size = 0) : ∀ j, marks.get! j = 0 := fun j => Classical.byContradiction fun e => by
  obtain ⟨i, hi, -⟩ := h.stk j e; omega

/-- The state after `unmark_all` and `CLEAR_STACK` on the marked stack. -/
def unm (u : Solver) : Solver := { u with marks := unmarkAll u.analyzed u.marks, analyzed := u.analyzed.clear }

/-- `WIE` after unmarking the scratch marks of a scan. -/
theorem wie_unm {ex : Nat} {s0 : Solver} {c : Closure} {t : Solver} (h : WIE ex Φ s0 c t) {ws : WVec}
    {M : ByteArray} {A : U32Vec} (hM : MarkI ws t.marks M A) :
    WIE ex Φ s0 c (unm { t with marks := M, analyzed := A }) :=
  wie_scratch h _ _ (unmarkAll_spec hM.stk).2 (by rw [(unmarkAll_spec hM.stk).1, hM.size]) (clear_size _)

/-- `WOE` after unmarking the scratch marks of a scan. -/
theorem woe_unm {ex : Nat} {s0 : Solver} {c : Closure} {u : Solver} {m1 : ByteArray} {a1 : U32Vec}
    (h : WOE ex Φ s0 c { u with marks := m1, analyzed := a1 }) {ws : WVec} (hM : MarkI ws m1 u.marks u.analyzed) :
    WOE ex Φ s0 c (unm u) :=
  woe_scratch h _ _ (unmarkAll_spec hM.stk).2 (by rw [(unmarkAll_spec hM.stk).1, hM.size]) (clear_size _)

/-! ### Literals and activity -/

theorem ofNat_toNat30 {i : Nat} (h : i < 2 ^ 30) : (UInt32.ofNat i).toNat = i :=
  UInt32.toNat_ofNat_of_lt' (by show i < 4294967296; omega)

theorem lit_succ {k : Nat} (h : k < 2 ^ 31) : LIT (UInt32.ofNat k) + 1 = NOT (LIT (UInt32.ofNat k)) := by
  apply UInt32.toNat_inj.mp
  rw [NOT_LIT_ofNat_toNat k h, UInt32.toNat_add, LIT_ofNat_toNat k h]
  show (2 * k + 1) % 2 ^ 32 = _
  omega

/-- A literal of an active variable. -/
theorem actW_of_active {ex : Nat} {s0 : Solver} {c : Closure} {t : Solver} (h : WIE ex Φ s0 c t) {i : Nat}
    (hi : i < t.vars.toNat) (ha : t.isActive (UInt32.ofNat i) = true) {x : Lit} (hx : (IDX x).toNat = i) :
    ActW t x := by
  have hb := h.inv.inv.ws.varsBound
  refine ⟨by unfold ValidLit; omega, fun _ => ?_⟩
  rw [isActive_actF, ofNat_toNat30 (by omega)] at ha
  rw [hx]; exact ha

/-- At the root, an active variable is unassigned. -/
theorem value_of_act {ex : Nat} {s0 : Solver} {c : Closure} {t : Solver} (h : WIE ex Φ s0 c t) {x : Lit}
    (hx : t.ValidLit x) (ha : actF t.flags (IDX x).toNat = true) : t.value x = 0 := by
  have h1 := act_unassigned h.inv.inv.core h.inv.inv.levelOK h.lvl h.inv.act.core (validLit_lt hx) ha
  rcases h.inv.inv.core.domain x.toNat with d | d | d
  · exact d
  · rw [asgF_of_assigned h.inv.inv.core (Or.inl d)] at h1; exact absurd h1 (by decide)
  · rw [asgF_of_assigned h.inv.inv.core (Or.inr d)] at h1; exact absurd h1 (by decide)

/-- At the root, an assigned variable is inactive. -/
theorem act_false_of_value {ex : Nat} {s0 : Solver} {c : Closure} {t : Solver} (h : WIE ex Φ s0 c t) {x : Lit}
    (hx : t.ValidLit x) (hv : t.value x ≠ 0) : actF t.flags (IDX x).toNat = false := by
  cases e : actF t.flags (IDX x).toNat
  · rfl
  · exact absurd (value_of_act h hx e) hv

/-- The other literal of a binary clause is valid, and active if unassigned. -/
theorem actW_bin {ex : Nat} {s0 : Solver} {c : Closure} {t : Solver} (h : WIE ex Φ s0 c t) {a b : Lit}
    (hab : t.BinWatched a b) : ActW t b := by
  obtain ⟨-, -, hvb, -⟩ := h.inv.inv.ws.bin a b hab
  refine ⟨hvb, fun hv => ?_⟩
  have hn := h.inv.act.db [a, b] (Or.inr ⟨a, b, hab, rfl⟩) b (by simp) hvb
  have hu : asgF t.asg (IDX b).toNat = false := by
    refine asgF_of_unassigned h.inv.inv.core ⟨fun ht => ?_, fun hf => ?_⟩
    · unfold IsTrue at ht; unfold value at hv; rw [hv] at ht; exact absurd ht (by decide)
    · unfold IsFalse at hf; unfold value at hv; rw [hv] at hf; exact absurd hf (by decide)
  unfold nvF at hn; rw [hu] at hn; simpa using hn

/-- A binary clause of the database is implied. -/
theorem implied_bin {ex : Nat} {s0 : Solver} {c : Closure} {t : Solver} (h : WIE ex Φ s0 c t) {a b : Lit}
    (hab : t.BinWatched a b) : Implied Φ [a, b] :=
  h.inv.inv.db [a, b] (Or.inr ⟨a, b, hab, rfl⟩)

/-- Resolution of `x ∨ o` and `x ∨ NOT o`. -/
theorem implied_unit {x o : Lit} (h1 : Implied Φ [x, o]) (h2 : Implied Φ [x, NOT o]) : Implied Φ [x] := by
  intro β hβ
  obtain ⟨y, hy, hv⟩ := h1 β hβ
  obtain ⟨z, hz, hz'⟩ := h2 β hβ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy hz
  rcases hy with rfl | rfl
  · exact ⟨y, by simp, hv⟩
  · rcases hz with rfl | rfl
    · exact ⟨z, by simp, hz'⟩
    · rw [litVal_NOT, hv] at hz'; simp at hz'

/-! ### `find_units` -/

/-- `fuSign` without a unit. -/
theorem fuSign_none {t : Solver} {x : Lit} (h1 : FuSignPre t x) {R : Bool × ByteArray × U32Vec}
    (hR : fuScan (t.watchesOf x) 0 t.marks t.analyzed = R) (hf : ¬ R.1 = true) :
    fuSign t x h1 = (none, unm { t with marks := R.2.1, analyzed := R.2.2 }) := by
  subst hR; unfold fuSign; exact dite_eq_right hf

/-- `fuSign` with a unit. -/
theorem fuSign_some {t : Solver} {x : Lit} (h1 : FuSignPre t x) {R : Bool × ByteArray × U32Vec}
    (hR : fuScan (t.watchesOf x) 0 t.marks t.analyzed = R) (hf : R.1 = true) :
    ∃ hp, fuSign t x h1 =
      (some (({ t with marks := R.2.1, analyzed := R.2.2 } : Solver).learnCongruenceUnit x hp).1,
        unm (({ t with marks := R.2.1, analyzed := R.2.2 } : Solver).learnCongruenceUnit x hp).2) := by
  subst hR; exact ⟨h1 hf, by unfold fuSign; exact dite_eq_left hf⟩

/-- One sign of `find_units`: no unit, a conflict, or a learned unit. -/
theorem fuSign_spec {s0 : Solver} {c : Closure} {t : Solver} (h : WI Φ s0 c t) (hb : LB c t) {x : Lit}
    (hx : ActW t x) :
    FuSignPre t x ∧ ∀ h1,
      ((fuSign t x h1).1 = none → WI Φ s0 c (fuSign t x h1).2 ∧ LB c (fuSign t x h1).2 ∧
        (fuSign t x h1).2.vars = t.vars ∧ (fuSign t x h1).2.flags = t.flags) ∧
      ((fuSign t x h1).1 = some false → WOB Φ s0 c (fuSign t x h1).2) ∧
      ((fuSign t x h1).1 = some true → WI Φ s0 c (fuSign t x h1).2 ∧ LB c (fuSign t x h1).2 ∧
        (fuSign t x h1).2.vars = t.vars ∧ (fuSign t x h1).2.value x ≠ 0) := by
  obtain ⟨hF, hM⟩ := fuScan_spec (t.watchesOf x) t.marks 0 t.marks t.analyzed
    (fun i hi => absurd hi (Nat.not_lt_zero _)) (Nat.zero_le _) (MarkI.init _ h.inv.marks.1 _)
  generalize hR : fuScan (t.watchesOf x) 0 t.marks t.analyzed = R at hF hM
  have himp : R.1 = true → Implied Φ [x] := fun hf => by
    obtain ⟨o, h1, h2⟩ := hF hf
    exact implied_unit (implied_bin h h1) (implied_bin h h2)
  refine ⟨fun hf => ?_, fun h1 => ?_⟩
  · rw [hR] at hf ⊢
    exact (learnUnitW_spec h R.2.1 R.2.2 hx (himp hf)).1
  by_cases hf : R.1 = true
  · obtain ⟨hp, e⟩ := fuSign_some h1 hR hf
    rw [e]
    obtain ⟨hm, ha, hwoe, hst, hr1, hval, hlcw⟩ := (learnUnitW_spec h R.2.1 R.2.2 hx (himp hf)).2 hp
    generalize ({ t with marks := R.2.1, analyzed := R.2.2 } : Solver).learnCongruenceUnit x hp = l
      at hm ha hwoe hst hr1 hval hlcw
    have hM' : MarkI (t.watchesOf x) t.marks l.2.marks l.2.analyzed := by rw [hm, ha]; exact hM
    have hW := woe_unm hwoe hM'
    refine ⟨fun e => absurd e (by simp), fun e => ?_, fun e => ?_⟩
    · have e' : l.1 = false := Option.some.inj e
      have hinc : l.2.inconsistent = true := by rw [hr1] at e'; simpa using e'
      exact ⟨hW, fun hc => absurd hinc (by rw [show (unm l.2).inconsistent = l.2.inconsistent from rfl] at hc; rw [hc]; simp)⟩
    · have e' : l.1 = true := Option.some.inj e
      have hinc : l.2.inconsistent = false := by rw [hr1] at e'; simpa using e'
      refine ⟨hW.2 hinc, fun hh => ?_, hst.vars, ?_⟩
      · rcases hb hh with hl | hl
        · exact Or.inl (hlcw hinc hl)
        · exact Or.inr hl
      · have hv := hval hinc
        show l.2.value x ≠ 0
        intro e0; rw [e0] at hv; exact absurd hv (by decide)
  · rw [fuSign_none h1 hR hf]
    exact ⟨fun _ => ⟨wie_unm h hM, hb, rfl, rfl⟩, fun e => absurd e (by simp), fun e => absurd e (by simp)⟩

/-- The variable loop of `find_units`. -/
theorem fuLoop_spec {s0 : Solver} {c : Closure} (V : Nat) : ∀ (n idx : Nat), V - idx = n → ∀ (t : Solver),
    WI Φ s0 c t → LB c t → t.vars.toNat = V →
    FuPre V idx t ∧ ∀ h, WOB Φ s0 c (findUnitsLoop V idx t h) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro idx hn t hw hb hv
  by_cases hi : idx < V
  · have nxt : ∀ u, WI Φ s0 c u → LB c u → u.vars.toNat = V →
        FuPre V (idx + 1) u ∧ ∀ h, WOB Φ s0 c (findUnitsLoop V (idx + 1) u h) :=
      fun u hu hbu hvu => ih (V - (idx + 1)) (by omega) (idx + 1) rfl u hu hbu hvu
    have inact : ∀ u, WI Φ s0 c u → LB c u → u.vars.toNat = V → u.isActive (UInt32.ofNat idx) = false →
        FuPre V idx u ∧ ∀ h, WOB Φ s0 c (findUnitsLoop V idx u h) := by
      intro u hu hbu hvu hna
      have hn' : ¬ u.isActive (UInt32.ofNat idx) = true := by rw [hna]; simp
      obtain ⟨p, q⟩ := nxt u hu hbu hvu
      refine ⟨(FuPre.eq_1 _ _ _).mpr (fun _ => ⟨fun _ => p, fun ha => absurd ha hn'⟩), fun h => ?_⟩
      rw [findUnitsLoop.eq_1, dite_eq_left hi, dite_eq_left (by simp [hna])]
      exact q _
    by_cases ha : t.isActive (UInt32.ofNat idx) = true
    · have hb30 := hw.inv.inv.ws.varsBound
      have hiv : idx < t.vars.toNat := by omega
      have hidx : (IDX (LIT (UInt32.ofNat idx))).toNat = idx := IDX_LIT_ofNat idx (by omega)
      have hidx' : (IDX (LIT (UInt32.ofNat idx) + 1)).toNat = idx := by
        rw [lit_succ (by omega), IDX_NOT, hidx]
      have hvl : t.ValidLit (LIT (UInt32.ofNat idx)) := by unfold ValidLit; omega
      have hna : ¬ (!t.isActive (UInt32.ofNat idx)) = true := by simp [ha]
      obtain ⟨p1, q1⟩ := fuSign_spec hw hb (actW_of_active hw hiv ha hidx)
      -- a learned unit makes the variable inactive
      have unit : ∀ (u : Solver) (x : Lit), (IDX x).toNat = idx → WI Φ s0 c u → u.vars = t.vars →
          u.value x ≠ 0 → u.isActive (UInt32.ofNat idx) = false := by
        intro u x hx hu hvu hval
        have hvx : u.ValidLit x := by unfold ValidLit; rw [hvu]; omega
        have := act_false_of_value hu hvx hval
        rw [isActive_actF, ofNat_toNat30 (by omega)]; rw [hx] at this; exact this
      -- the second sign after no unit for the first
      have second : ∀ h1, (fuSign t (LIT (UInt32.ofNat idx)) h1).1 = none →
          FuSignPre (fuSign t (LIT (UInt32.ofNat idx)) h1).2 (LIT (UInt32.ofNat idx) + 1) ∧ ∀ h2,
            ((fuSign (fuSign t (LIT (UInt32.ofNat idx)) h1).2 (LIT (UInt32.ofNat idx) + 1) h2).1 = none →
              WI Φ s0 c (fuSign (fuSign t (LIT (UInt32.ofNat idx)) h1).2 (LIT (UInt32.ofNat idx) + 1) h2).2 ∧
              LB c (fuSign (fuSign t (LIT (UInt32.ofNat idx)) h1).2 (LIT (UInt32.ofNat idx) + 1) h2).2 ∧
              (fuSign (fuSign t (LIT (UInt32.ofNat idx)) h1).2 (LIT (UInt32.ofNat idx) + 1) h2).2.vars = t.vars) ∧
            ((fuSign (fuSign t (LIT (UInt32.ofNat idx)) h1).2 (LIT (UInt32.ofNat idx) + 1) h2).1 = some false →
              WOB Φ s0 c (fuSign (fuSign t (LIT (UInt32.ofNat idx)) h1).2 (LIT (UInt32.ofNat idx) + 1) h2).2) ∧
            ((fuSign (fuSign t (LIT (UInt32.ofNat idx)) h1).2 (LIT (UInt32.ofNat idx) + 1) h2).1 = some true →
              WI Φ s0 c (fuSign (fuSign t (LIT (UInt32.ofNat idx)) h1).2 (LIT (UInt32.ofNat idx) + 1) h2).2 ∧
              LB c (fuSign (fuSign t (LIT (UInt32.ofNat idx)) h1).2 (LIT (UInt32.ofNat idx) + 1) h2).2 ∧
              (fuSign (fuSign t (LIT (UInt32.ofNat idx)) h1).2 (LIT (UInt32.ofNat idx) + 1) h2).2.vars = t.vars ∧
              (fuSign (fuSign t (LIT (UInt32.ofNat idx)) h1).2 (LIT (UInt32.ofNat idx) + 1) h2).2.isActive
                (UInt32.ofNat idx) = false) := by
        intro h1 e
        obtain ⟨w1, b1, v1, f1⟩ := (q1 h1).1 e
        have ha1 : (fuSign t (LIT (UInt32.ofNat idx)) h1).2.isActive (UInt32.ofNat idx) = true := by
          rw [isActive_actF, f1]; rw [isActive_actF] at ha; exact ha
        obtain ⟨p2, q2⟩ := fuSign_spec w1 b1 (actW_of_active w1 (by rw [v1]; exact hiv) ha1 hidx')
        refine ⟨p2, fun h2 => ⟨fun e2 => ?_, fun e2 => (q2 h2).2.1 e2, fun e2 => ?_⟩⟩
        · obtain ⟨w2, b2, v2, -⟩ := (q2 h2).1 e2
          exact ⟨w2, b2, v2.trans v1⟩
        · obtain ⟨w2, b2, v2, l2⟩ := (q2 h2).2.2 e2
          exact ⟨w2, b2, v2.trans v1, unit _ _ hidx' w2 (v2.trans v1) l2⟩
      refine ⟨(FuPre.eq_1 _ _ _).mpr (fun _ => ⟨fun hn => absurd ha hn, fun _ => ⟨p1, fun h1 => ⟨fun e => ?_,
        fun e => ⟨(second h1 e).1, fun h2 => ⟨fun e2 => ?_, fun e2 => ?_⟩⟩⟩⟩⟩), fun h => ?_⟩
      · obtain ⟨w1, b1, v1, l1⟩ := (q1 h1).2.2 e
        have hu := unit _ _ hidx w1 v1 l1
        exact ⟨hu, fun _ => (inact _ w1 b1 (by rw [v1]; exact hv) hu).1⟩
      · obtain ⟨w2, b2, v2, l2⟩ := (second h1 e).2 h2 |>.2.2 e2
        exact ⟨l2, fun _ => (inact _ w2 b2 (by rw [v2]; exact hv) l2).1⟩
      · obtain ⟨w2, b2, v2⟩ := (second h1 e).2 h2 |>.1 e2
        exact (nxt _ w2 b2 (by rw [v2]; exact hv)).1
      · rw [findUnitsLoop.eq_1, dite_eq_left hi, dite_eq_right hna]
        dsimp only
        by_cases e1 : (fuSign t (LIT (UInt32.ofNat idx)) p1).1 = some false
        · rw [dite_eq_left e1]; exact (q1 p1).2.1 e1
        rw [dite_eq_right e1]
        by_cases e2 : (fuSign t (LIT (UInt32.ofNat idx)) p1).1 = some true
        · rw [dite_eq_left e2]
          obtain ⟨w1, b1, v1, l1⟩ := (q1 p1).2.2 e2
          exact (inact _ w1 b1 (by rw [v1]; exact hv) (unit _ _ hidx w1 v1 l1)).2 _
        rw [dite_eq_right e2]
        have e3 : (fuSign t (LIT (UInt32.ofNat idx)) p1).1 = none := by
          revert e1 e2; cases (fuSign t (LIT (UInt32.ofNat idx)) p1).1 with
          | none => intros; rfl
          | some b => cases b <;> simp
        obtain ⟨p2, q2⟩ := second p1 e3
        by_cases e4 : (fuSign (fuSign t (LIT (UInt32.ofNat idx)) p1).2 (LIT (UInt32.ofNat idx) + 1) p2).1 = some false
        · rw [dite_eq_left e4]; exact (q2 p2).2.1 e4
        rw [dite_eq_right e4]
        by_cases e5 : (fuSign (fuSign t (LIT (UInt32.ofNat idx)) p1).2 (LIT (UInt32.ofNat idx) + 1) p2).1 = some true
        · rw [dite_eq_left e5]
          obtain ⟨w2, b2, v2, l2⟩ := (q2 p2).2.2 e5
          exact (inact _ w2 b2 (by rw [v2]; exact hv) l2).2 _
        rw [dite_eq_right e5]
        have e6 : (fuSign (fuSign t (LIT (UInt32.ofNat idx)) p1).2 (LIT (UInt32.ofNat idx) + 1) p2).1 = none := by
          revert e4 e5
          cases (fuSign (fuSign t (LIT (UInt32.ofNat idx)) p1).2 (LIT (UInt32.ofNat idx) + 1) p2).1 with
          | none => intros; rfl
          | some b => cases b <;> simp
        obtain ⟨w2, b2, v2⟩ := (q2 p2).1 e6
        exact (nxt _ w2 b2 (by rw [v2]; exact hv)).2 _
    · exact inact t hw hb hv (by simpa using ha)
  · refine ⟨(FuPre.eq_1 _ _ _).mpr (fun h => absurd h hi), fun h => ?_⟩
    rw [findUnitsLoop.eq_1, dite_eq_right hi]
    exact ⟨⟨fun e => absurd e (by rw [hw.inc]; simp), fun _ => hw⟩, fun _ => hb⟩

/-! ### `find_equivalences` -/

/-- At the root, an assigned literal of variable `idx` makes it inactive. -/
theorem inactive_of_value {ex : Nat} {s0 : Solver} {c : Closure} {u : Solver} (h : WIE ex Φ s0 c u) {idx : Nat}
    (hi : idx < u.vars.toNat) {x : Lit} (hx : (IDX x).toNat = idx) (hval : u.value x ≠ 0) :
    u.isActive (UInt32.ofNat idx) = false := by
  have hb := h.inv.inv.ws.varsBound
  have hvx : u.ValidLit x := by unfold ValidLit; omega
  have := act_false_of_value h hvx hval
  rw [isActive_actF, ofNat_toNat30 (by omega)]; rw [hx] at this; exact this

/-- A merge of `find_equivalences`: the closure and the solver after unmarking satisfy the
  invariant, and the merge decreases the number of roots or assigns `L`. -/
theorem feMerge {s0 : Solver} {c : Closure} {t : Solver} (hw : WI Φ s0 c t) (hb : LB c t) {L : Lit}
    (hL : ActW t L) (hL0 : t.value L = 0) {m : ByteArray × U32Vec} (MI : MarkI (t.watchesOf L) t.marks m.1 m.2)
    {o : Lit} (he : feSearch c L (t.watchesOf (NOT L)) 0 m.1 = some o) :
    MergePre c { t with marks := m.1, analyzed := m.2 } L o ∧ ∀ hp r,
      c.mergeLiterals { t with marks := m.1, analyzed := m.2 } L o hp = r →
      WO Φ s0 r.2.1 (unm r.2.2) ∧
      ((unm r.2.2).inconsistent = false → WI Φ s0 r.2.1 (unm r.2.2) ∧ LB r.2.1 (unm r.2.2) ∧
        (unm r.2.2).vars = t.vars ∧ (r.2.1.roots < c.roots ∨ (r.2.1.roots ≤ c.roots ∧ (unm r.2.2).value L ≠ 0))) := by
  obtain ⟨hbin, hmark, hrep⟩ := feSearch_spec c L (t.watchesOf (NOT L)) m.1 0
    (fun i hi => absurd hi (Nat.not_lt_zero _)) o he
  have hb1 : t.BinWatched (NOT L) o := hbin
  obtain ⟨o', ho', hoe⟩ := MI.ent _ hmark
  have e : o' = NOT o := UInt32.toNat_inj.mp hoe
  have hb2 : t.BinWatched L (NOT o) := by rw [← e]; exact ho'
  have hsv : SameVal Φ L o := SameVal.of_implied (implied_bin hw hb1) (implied_bin hw hb2)
  obtain ⟨hpre, hpost⟩ := mergeW_spec hw m.1 m.2 hL (actW_bin hw hb1) hsv
  refine ⟨hpre, fun hp r hr => ?_⟩
  obtain ⟨hmk, han, hwoe, hst, hms, hlb, hroots, hassign⟩ := hpost hp
  subst hr
  have MI' : MarkI (t.watchesOf L) t.marks (c.mergeLiterals { t with marks := m.1, analyzed := m.2 } L o hp).2.2.marks
      (c.mergeLiterals { t with marks := m.1, analyzed := m.2 } L o hp).2.2.analyzed := by
    rw [hmk, han]; exact MI
  have hW := woe_unm hwoe MI'
  refine ⟨hW, fun hinc => ⟨hW.2 hinc, fun hh => hlb hinc hb hh, hst.vars, ?_⟩⟩
  by_cases hv0 : t.value o = 0
  · exact Or.inl (hroots hL0 hv0 hrep hinc)
  · exact Or.inr ⟨hms.roots, hassign hL0 hv0 hinc⟩

/-- The measure of `goto RESTART` in `find_equivalences`. -/
theorem fe_meas {r k : Nat} {u : Solver} {idx : Nat}
    (h : r < k ∨ (r ≤ k ∧ u.isActive (UInt32.ofNat idx) = false)) :
    r + (if u.isActive (UInt32.ofNat idx) then 1 else 0) < k + 1 := by
  rcases h with h | ⟨h, h'⟩
  · split <;> omega
  · rw [h']; simp only [Bool.false_eq_true, ite_false]; omega

/-- One step of `findEquivLoop` on an inactive variable. -/
theorem feLoop_inact {V idx : Nat} {c : Closure} {t : Solver} (h : FePre V idx c t) (hi : idx < V)
    (ha : t.isActive (UInt32.ofNat idx) = false) (h' : FePre V (idx + 1) c t) :
    findEquivLoop V idx c t h = findEquivLoop V (idx + 1) c t h' := by
  rw [findEquivLoop.eq_1, dite_eq_left hi, dite_eq_left (by simp [ha])]

/-- `findEquivLoop` after the last variable. -/
theorem feLoop_ge {V idx : Nat} {c : Closure} {t : Solver} (h : FePre V idx c t) (hi : ¬ idx < V) :
    findEquivLoop V idx c t h = (c, t) := by
  rw [findEquivLoop.eq_1, dite_eq_right hi]

/-- One step of `findEquivLoop` without binary watches to mark. -/
theorem feLoop_empty {V idx : Nat} {c : Closure} {t : Solver} (h : FePre V idx c t) (hi : idx < V)
    (ha : t.isActive (UInt32.ofNat idx) = true) {m : ByteArray × U32Vec}
    (hmE : feMark (LIT (UInt32.ofNat idx)) (t.watchesOf (LIT (UInt32.ofNat idx))) 0 t.marks t.analyzed = m)
    (hm : (m.2.size == 0) = true) (h' : FePre V (idx + 1) c { t with marks := m.1, analyzed := m.2 }) :
    findEquivLoop V idx c t h = findEquivLoop V (idx + 1) c { t with marks := m.1, analyzed := m.2 } h' := by
  subst hmE
  rw [findEquivLoop.eq_1, dite_eq_left hi, dite_eq_right (by simp [ha])]
  dsimp only
  split
  · rfl
  · rename_i hm'; exact absurd hm hm'

/-- One step of `findEquivLoop` without an equivalence. -/
theorem feLoop_none {V idx : Nat} {c : Closure} {t : Solver} (h : FePre V idx c t) (hi : idx < V)
    (ha : t.isActive (UInt32.ofNat idx) = true) {m : ByteArray × U32Vec}
    (hmE : feMark (LIT (UInt32.ofNat idx)) (t.watchesOf (LIT (UInt32.ofNat idx))) 0 t.marks t.analyzed = m)
    (hm : ¬ (m.2.size == 0) = true)
    (he : feSearch c (LIT (UInt32.ofNat idx)) (t.watchesOf (NOT (LIT (UInt32.ofNat idx)))) 0 m.1 = none)
    (h' : FePre V (idx + 1) c (unm { t with marks := m.1, analyzed := m.2 })) :
    findEquivLoop V idx c t h = findEquivLoop V (idx + 1) c (unm { t with marks := m.1, analyzed := m.2 }) h' := by
  subst hmE
  rw [findEquivLoop.eq_1, dite_eq_left hi, dite_eq_right (by simp [ha])]
  dsimp only
  split
  · rename_i hm'; exact absurd hm' hm
  · split
    · rename_i o he'; exact absurd (he'.symm.trans he) (by simp)
    · rfl

/-- One step of `findEquivLoop` with a merge giving a conflict. -/
theorem feLoop_inc {V idx : Nat} {c : Closure} {t : Solver} (h : FePre V idx c t) (hi : idx < V)
    (ha : t.isActive (UInt32.ofNat idx) = true) {m : ByteArray × U32Vec}
    (hmE : feMark (LIT (UInt32.ofNat idx)) (t.watchesOf (LIT (UInt32.ofNat idx))) 0 t.marks t.analyzed = m)
    (hm : ¬ (m.2.size == 0) = true) {o : Lit}
    (he : feSearch c (LIT (UInt32.ofNat idx)) (t.watchesOf (NOT (LIT (UInt32.ofNat idx)))) 0 m.1 = some o)
    (hp : MergePre c { t with marks := m.1, analyzed := m.2 } (LIT (UInt32.ofNat idx)) o)
    (hc : (c.mergeLiterals { t with marks := m.1, analyzed := m.2 } (LIT (UInt32.ofNat idx)) o hp).2.2.inconsistent = true) :
    findEquivLoop V idx c t h =
      ((c.mergeLiterals { t with marks := m.1, analyzed := m.2 } (LIT (UInt32.ofNat idx)) o hp).2.1,
       unm (c.mergeLiterals { t with marks := m.1, analyzed := m.2 } (LIT (UInt32.ofNat idx)) o hp).2.2) := by
  subst hmE
  rw [findEquivLoop.eq_1, dite_eq_left hi, dite_eq_right (by simp [ha])]
  dsimp only
  split
  · rename_i hm'; exact absurd hm' hm
  · split
    · rename_i o' he'
      have e : o' = o := Option.some.inj (he'.symm.trans he)
      subst e
      split
      · rfl
      · rename_i hc'; exact absurd hc hc'
    · rename_i he'; exact absurd (he'.symm.trans he) (by simp)

/-- One step of `findEquivLoop` with a consistent merge (`goto RESTART`). -/
theorem feLoop_cons {V idx : Nat} {c : Closure} {t : Solver} (h : FePre V idx c t) (hi : idx < V)
    (ha : t.isActive (UInt32.ofNat idx) = true) {m : ByteArray × U32Vec}
    (hmE : feMark (LIT (UInt32.ofNat idx)) (t.watchesOf (LIT (UInt32.ofNat idx))) 0 t.marks t.analyzed = m)
    (hm : ¬ (m.2.size == 0) = true) {o : Lit}
    (he : feSearch c (LIT (UInt32.ofNat idx)) (t.watchesOf (NOT (LIT (UInt32.ofNat idx)))) 0 m.1 = some o)
    (hp : MergePre c { t with marks := m.1, analyzed := m.2 } (LIT (UInt32.ofNat idx)) o)
    (hc : ¬ (c.mergeLiterals { t with marks := m.1, analyzed := m.2 } (LIT (UInt32.ofNat idx)) o hp).2.2.inconsistent = true)
    (h' : FePre V idx (c.mergeLiterals { t with marks := m.1, analyzed := m.2 } (LIT (UInt32.ofNat idx)) o hp).2.1
      (unm (c.mergeLiterals { t with marks := m.1, analyzed := m.2 } (LIT (UInt32.ofNat idx)) o hp).2.2)) :
    findEquivLoop V idx c t h =
      findEquivLoop V idx (c.mergeLiterals { t with marks := m.1, analyzed := m.2 } (LIT (UInt32.ofNat idx)) o hp).2.1
        (unm (c.mergeLiterals { t with marks := m.1, analyzed := m.2 } (LIT (UInt32.ofNat idx)) o hp).2.2) h' := by
  subst hmE
  rw [findEquivLoop.eq_1, dite_eq_left hi, dite_eq_right (by simp [ha])]
  dsimp only
  split
  · rename_i hm'; exact absurd hm' hm
  · split
    · rename_i o' he'
      have e : o' = o := Option.some.inj (he'.symm.trans he)
      subst e
      split
      · rename_i hc'; exact absurd hc' hc
      · rfl
    · rename_i he'; exact absurd (he'.symm.trans he) (by simp)

/-- The variable loop of `find_equivalences`. -/
theorem feLoop_spec {s0 : Solver} (V : Nat) : ∀ (n idx : Nat), V - idx = n → ∀ (k : Nat) (c : Closure) (t : Solver),
    c.roots = k → WI Φ s0 c t → LB c t → t.vars.toNat = V →
    FePre V idx c t ∧ ∀ h, WOB Φ s0 (findEquivLoop V idx c t h).1 (findEquivLoop V idx c t h).2 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro idx hn k
  induction k using Nat.strongRecOn with
  | _ k ihk =>
  intro c t hk hw hb hv
  by_cases hi : idx < V
  · have nxt : ∀ (c : Closure) (u : Solver), WI Φ s0 c u → LB c u → u.vars.toNat = V →
        FePre V (idx + 1) c u ∧ ∀ h, WOB Φ s0 (findEquivLoop V (idx + 1) c u h).1 (findEquivLoop V (idx + 1) c u h).2 :=
      fun c u hu hbu hvu => ihn (V - (idx + 1)) (by omega) (idx + 1) rfl c.roots c u rfl hu hbu hvu
    have inact : ∀ (c : Closure) (u : Solver), WI Φ s0 c u → LB c u → u.vars.toNat = V →
        u.isActive (UInt32.ofNat idx) = false →
        FePre V idx c u ∧ ∀ h, WOB Φ s0 (findEquivLoop V idx c u h).1 (findEquivLoop V idx c u h).2 := by
      intro c u hu hbu hvu hna
      have hn' : ¬ u.isActive (UInt32.ofNat idx) = true := by rw [hna]; simp
      obtain ⟨p, q⟩ := nxt c u hu hbu hvu
      refine ⟨(FePre.eq_1 _ _ _ _).mpr (fun _ => ⟨fun _ => p, fun ha => absurd ha hn', fun ha => absurd ha hn'⟩),
        fun h => ?_⟩
      rw [feLoop_inact h hi hna p]
      exact q p
    by_cases ha : t.isActive (UInt32.ofNat idx) = true
    · have hb30 := hw.inv.inv.ws.varsBound
      have hiv : idx < t.vars.toNat := by omega
      have hidx : (IDX (LIT (UInt32.ofNat idx))).toNat = idx := IDX_LIT_ofNat idx (by omega)
      have hL := actW_of_active hw hiv ha hidx
      have hL0 : t.value (LIT (UInt32.ofNat idx)) = 0 := value_of_act hw hL.1 (by
        rw [isActive_actF, ofNat_toNat30 (by omega)] at ha; rw [hidx]; exact ha)
      have MI := feMark_spec (LIT (UInt32.ofNat idx)) (t.watchesOf (LIT (UInt32.ofNat idx))) t.marks 0 t.marks
        t.analyzed (fun i hi => absurd hi (Nat.not_lt_zero _)) (Nat.zero_le _) (MarkI.init _ hw.inv.marks.1 _)
      generalize hmE : feMark (LIT (UInt32.ofNat idx)) (t.watchesOf (LIT (UInt32.ofNat idx))) 0 t.marks
        t.analyzed = m at MI
      -- the empty case
      have cE : (m.2.size == 0) = true → FePre V (idx + 1) c { t with marks := m.1, analyzed := m.2 } ∧
          ∀ h, WOB Φ s0 (findEquivLoop V (idx + 1) c { t with marks := m.1, analyzed := m.2 } h).1
            (findEquivLoop V (idx + 1) c { t with marks := m.1, analyzed := m.2 } h).2 := fun hm => by
        have h0 : m.2.size = 0 := by simpa using hm
        exact nxt c _ (wie_scratch hw m.1 m.2 (clean_of_empty MI h0) MI.size h0) hb hv
      -- no equivalence
      have cN := nxt c _ (wie_unm hw MI) hb hv
      -- a merge
      have cM : ∀ o, feSearch c (LIT (UInt32.ofNat idx)) (t.watchesOf (NOT (LIT (UInt32.ofNat idx)))) 0 m.1 = some o →
          MergePre c { t with marks := m.1, analyzed := m.2 } (LIT (UInt32.ofNat idx)) o ∧ ∀ hp,
          WO Φ s0 (c.mergeLiterals { t with marks := m.1, analyzed := m.2 } (LIT (UInt32.ofNat idx)) o hp).2.1
            (unm (c.mergeLiterals { t with marks := m.1, analyzed := m.2 } (LIT (UInt32.ofNat idx)) o hp).2.2) ∧
          ((unm (c.mergeLiterals { t with marks := m.1, analyzed := m.2 } (LIT (UInt32.ofNat idx)) o hp).2.2).inconsistent
            = false →
            (c.mergeLiterals { t with marks := m.1, analyzed := m.2 } (LIT (UInt32.ofNat idx)) o hp).2.1.roots +
              (if (unm (c.mergeLiterals { t with marks := m.1, analyzed := m.2 } (LIT (UInt32.ofNat idx)) o hp).2.2).isActive
                (UInt32.ofNat idx) then 1 else 0) < c.roots + 1 ∧
            FePre V idx (c.mergeLiterals { t with marks := m.1, analyzed := m.2 } (LIT (UInt32.ofNat idx)) o hp).2.1
              (unm (c.mergeLiterals { t with marks := m.1, analyzed := m.2 } (LIT (UInt32.ofNat idx)) o hp).2.2) ∧
            ∀ h, WOB Φ s0
              (findEquivLoop V idx (c.mergeLiterals { t with marks := m.1, analyzed := m.2 } (LIT (UInt32.ofNat idx)) o hp).2.1
                (unm (c.mergeLiterals { t with marks := m.1, analyzed := m.2 } (LIT (UInt32.ofNat idx)) o hp).2.2) h).1
              (findEquivLoop V idx (c.mergeLiterals { t with marks := m.1, analyzed := m.2 } (LIT (UInt32.ofNat idx)) o hp).2.1
                (unm (c.mergeLiterals { t with marks := m.1, analyzed := m.2 } (LIT (UInt32.ofNat idx)) o hp).2.2) h).2) := by
        intro o he
        obtain ⟨hpre, hpost⟩ := feMerge hw hb hL hL0 MI he
        refine ⟨hpre, fun hp => ?_⟩
        obtain ⟨hW, hcons⟩ := hpost hp _ rfl
        refine ⟨hW, fun hinc => ?_⟩
        obtain ⟨w2, b2, v2, hdec⟩ := hcons hinc
        have hv2 : (unm (c.mergeLiterals { t with marks := m.1, analyzed := m.2 } (LIT (UInt32.ofNat idx)) o hp).2.2).vars.toNat
            = V := by rw [v2]; exact hv
        rcases hdec with hr | ⟨hr, hval⟩
        · obtain ⟨p, q⟩ := ihk _ (hk ▸ hr) _ _ rfl w2 b2 hv2
          exact ⟨fe_meas (Or.inl hr), p, q⟩
        · have hna := inactive_of_value w2 (by rw [v2]; exact hiv) hidx hval
          obtain ⟨p, q⟩ := inact _ _ w2 b2 hv2 hna
          exact ⟨fe_meas (Or.inr ⟨hr, hna⟩), p, q⟩
      refine ⟨(FePre.eq_1 _ _ _ _).mpr (fun _ => ⟨fun hn => absurd ha hn, fun _ hm => ?_, fun _ hm => ⟨fun he => ?_,
        fun o he => ?_⟩⟩), fun h => ?_⟩
      · rw [hmE] at hm ⊢; exact (cE hm).1
      · rw [hmE] at he ⊢; exact cN.1
      · rw [hmE] at he ⊢
        obtain ⟨hpre, hpost⟩ := cM o he
        refine ⟨hpre, fun hp hc => ?_⟩
        obtain ⟨-, hc'⟩ := hpost hp
        obtain ⟨h1, h2, -⟩ := hc' (Bool.eq_false_iff.mpr hc)
        exact ⟨h1, fun _ => h2⟩
      · by_cases hm : (m.2.size == 0) = true
        · rw [feLoop_empty h hi ha hmE hm (cE hm).1]; exact (cE hm).2 _
        cases hs : feSearch c (LIT (UInt32.ofNat idx)) (t.watchesOf (NOT (LIT (UInt32.ofNat idx)))) 0 m.1 with
        | none => rw [feLoop_none h hi ha hmE hm hs cN.1]; exact cN.2 _
        | some o =>
          obtain ⟨hpre, hpost⟩ := cM o hs
          by_cases hc : (c.mergeLiterals { t with marks := m.1, analyzed := m.2 } (LIT (UInt32.ofNat idx)) o
              hpre).2.2.inconsistent = true
          · rw [feLoop_inc h hi ha hmE hm hs hpre hc]
            exact ⟨(hpost hpre).1, fun hc' => absurd (hc.symm.trans hc') (by simp)⟩
          · have hc0 := Bool.eq_false_iff.mpr hc
            obtain ⟨-, p, q⟩ := (hpost hpre).2 hc0
            rw [feLoop_cons h hi ha hmE hm hs hpre hc p]
            exact q _
    · exact inact c t hw hb hv (by simpa using ha)
  · refine ⟨(FePre.eq_1 _ _ _ _).mpr (fun h => absurd h hi), fun h => ?_⟩
    rw [feLoop_ge h hi]
    exact ⟨⟨fun e => absurd e (by rw [hw.inc]; simp), fun _ => hw⟩, fun _ => hb⟩

end CFind

/-- `find_units`. -/
theorem findUnits_spec {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) (hb : LB c s) :
    FindUnitsPre s ∧ ∀ hp, WOB Φ s0 (c.findUnits s hp).1 (c.findUnits s hp).2 :=
  CFind.fuLoop_spec (c := { c with units := s.propagate }) s.vars.toNat _ 0 rfl s
    (CFind.wie_units h s.propagate) hb rfl

/-- `find_equivalences`. -/
theorem findEquiv_spec {s0 : Solver} {c : Closure} {s : Solver} (h : WI Φ s0 c s) (hb : LB c s) :
    c.FindEquivPre s ∧ ∀ hp, WOB Φ s0 (c.findEquivalences s hp).1 (c.findEquivalences s hp).2 :=
  CFind.feLoop_spec s.vars.toNat _ 0 rfl _ c s rfl h hb rfl

end Closure
end LeanKissat
