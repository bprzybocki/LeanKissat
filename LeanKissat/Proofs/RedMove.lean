import LeanKissat.Proofs.RedSweep

/-!
# Moving the redundant clauses to the end

`move_redundant_clauses_to_the_end` (collect.c) runs after the sweep when an irredundant clause
follows a redundant one in the swept part of the arena (on-the-fly subsumption turns redundant
reason clauses irredundant). It marks the reason clauses, moves the irredundant clauses of the
part starting at the first redundant clause down, copies the redundant ones after them and
updates the reasons of the moved clauses. The sweep output `SwOut` is preserved, with the clauses
of the moved part permuted.
-/

namespace LeanKissat
namespace Solver

/-- `moveIrrLoop` with a fuel bound (proof-only specification; the solver runs `moveIrrLoop`). -/
def moveIrrLoopF (old : U32Vec) (endRef : Nat) (s : Solver) (lastIrr : Option Ref) (reds : Array Nat)
    (p q : Nat) : Nat → Solver × Option Ref × Array Nat × Nat
  | 0 => (s, lastIrr, reds, q)
  | fuel + 1 =>
    if p ≥ endRef then (s, lastIrr, reds, q) else
    let wards := wardsOfClause (old.get! (4 * p + 2)).toNat
    if (old.get! (4 * p) &&& ClauseHeader.redundantBit) != 0 then
      moveIrrLoopF old endRef s lastIrr (reds.push p) (p + wards) q fuel
    else
      moveIrrLoopF old endRef (moveClause old s p q wards) (some (UInt32.ofNat q)) reds (p + wards) (q + wards) fuel

/-- Every clause occupies at least one ward, so `endRef - p` steps suffice. -/
theorem moveIrrLoop_eq (old : U32Vec) (endRef : Nat) : ∀ (s : Solver) (lastIrr : Option Ref) (reds : Array Nat)
    (p q fuel : Nat), endRef - p ≤ fuel →
    moveIrrLoop old endRef s lastIrr reds p q = moveIrrLoopF old endRef s lastIrr reds p q fuel := by
  intro s lastIrr reds p q fuel
  induction fuel generalizing s lastIrr reds p q with
  | zero =>
    intro h
    rw [moveIrrLoop, dite_eq_right_iff.mpr (fun h' => absurd h' (by omega))]
    rfl
  | succ fuel ih =>
    intro h
    rw [moveIrrLoop, moveIrrLoopF]
    have hw : 1 ≤ wardsOfClause (old.get! (4 * p + 2)).toNat := by unfold wardsOfClause; omega
    by_cases hp : p < endRef
    · rw [dite_eq_left_iff.mpr (fun h' => absurd hp h'), ite_eq_right (show ¬ p ≥ endRef by omega)]
      dsimp only
      by_cases hr : ((old.get! (4 * p) &&& ClauseHeader.redundantBit) != 0) = true
      · rw [ite_eq_left hr, ite_eq_left hr]
        exact ih _ _ _ _ _ (by omega)
      · rw [ite_eq_right hr, ite_eq_right hr]
        exact ih _ _ _ _ _ (by omega)
    · rw [dite_eq_right_iff.mpr (fun h' => absurd h' hp), ite_eq_left (by omega)]
open Arena

/-! ### Words, segments and the forced literal -/

theorem copyWordsLoop_spec (src : U32Vec) (sb q n : Nat) : ∀ (w : U32Vec) (i : Nat),
    (copyWordsLoop src sb q n w i).size = w.size ∧
    ∀ j, (copyWordsLoop src sb q n w i).get! j =
      if q + i ≤ j ∧ j < q + n ∧ j < w.size then src.get! (sb + (j - q)) else w.get! j := by
  intro w i
  induction w, i using copyWordsLoop.induct src sb q n with
  | case1 w i hi ih =>
    rw [copyWordsLoop, ite_eq_left hi]
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨by rw [ih1, U32Vec.size_set!], fun j => ?_⟩
    rw [ih2 j, U32Vec.size_set!, U32Vec.get!_set!]
    by_cases h1 : q + (i + 1) ≤ j ∧ j < q + n ∧ j < w.size
    · rw [ite_eq_left h1, ite_eq_left ⟨by omega, h1.2.1, h1.2.2⟩]
    · rw [ite_eq_right h1]
      by_cases h2 : q + i = j ∧ j < w.size
      · rw [ite_eq_left h2, ite_eq_left ⟨by omega, by omega, h2.2⟩]
        congr 1; omega
      · rw [ite_eq_right h2]
        by_cases h3 : q + i ≤ j ∧ j < q + n ∧ j < w.size
        · exfalso; omega
        · rw [ite_eq_right h3]
  | case2 w i hi =>
    rw [copyWordsLoop, ite_eq_right hi]
    refine ⟨rfl, fun j => ?_⟩
    by_cases h3 : q + i ≤ j ∧ j < q + n ∧ j < w.size
    · exfalso; omega
    · rw [ite_eq_right h3]

theorem copyClauseWords_spec (a : Arena) (src : U32Vec) (sb q n : Nat) :
    (copyClauseWords a src sb q n).words.size = a.words.size ∧
    ∀ j, (copyClauseWords a src sb q n).words.get! j =
      if q ≤ j ∧ j < q + n ∧ j < a.words.size then src.get! (sb + (j - q)) else a.words.get! j := by
  obtain ⟨h1, h2⟩ := copyWordsLoop_spec src sb q n a.words 0
  exact ⟨h1, fun j => by rw [show (copyClauseWords a src sb q n).words = copyWordsLoop src sb q n a.words 0 from rfl,
    h2 j, Nat.add_zero]⟩

theorem _root_.LeanKissat.Arena.LayoutTo.split_mem {a : Arena} : ∀ {r : Ref} {e : Nat} {L : List Ref},
    LayoutTo a r e L → ∀ x ∈ L, ∃ L1 L2, L = L1 ++ x :: L2 ∧ LayoutTo a r x.toNat L1 ∧ LayoutTo a x e (x :: L2) := by
  intro r e L
  induction L generalizing r with
  | nil => intro _ x hx; simp at hx
  | cons y ys ih =>
    intro h x hx
    by_cases e : x = y
    · subst e
      have e1 : x = r := h.1
      subst e1
      exact ⟨[], ys, rfl, rfl, h⟩
    · have hx' : x ∈ ys := by simpa [e] using hx
      obtain ⟨rfl, hlt, hsh, hnext, hrest⟩ := h
      obtain ⟨L1, L2, e1, e2, e3⟩ := ih hrest x hx'
      refine ⟨y :: L1, L2, by rw [e1]; rfl, ⟨rfl, ?_, hsh, hnext, e2⟩, e3⟩
      have := e2.le
      have := wardsOfClause_pos (a.ext y)
      omega

/-- Sum of the ward counts of a list of clauses. -/
def wsum (a : Arena) (L : List Ref) : Nat := (L.map fun x => wardsOfClause (a.ext x)).sum

theorem wsum_cons (a : Arena) (x : Ref) (L : List Ref) : wsum a (x :: L) = wardsOfClause (a.ext x) + wsum a L := by
  simp [wsum]

theorem wsum_append (a : Arena) (L M : List Ref) : wsum a (L ++ M) = wsum a L + wsum a M := by
  simp [wsum]

theorem wsum_nil (a : Arena) : wsum a [] = 0 := rfl

theorem wsum_pos_of_mem (a : Arena) {L : List Ref} {x : Ref} (h : x ∈ L) : 0 < wsum a L := by
  cases L with
  | nil => simp at h
  | cons y L => rw [wsum_cons]; have := wardsOfClause_pos (a.ext y); omega

theorem wsum_perm {a : Arena} {L M : List Ref} (h : L.Perm M) : wsum a L = wsum a M := by
  unfold wsum; exact List.Perm.sum_nat (h.map _)

theorem wsum_congr {a b : Arena} {L : List Ref} (h : ∀ x ∈ L, a.ext x = b.ext x) : wsum a L = wsum b L := by
  unfold wsum; congr 1; exact List.map_congr_left (fun x hx => by rw [h x hx])

theorem wsum_filter_le (a : Arena) (f : Ref → Bool) : ∀ L : List Ref, wsum a (L.filter f) ≤ wsum a L := by
  intro L
  induction L with
  | nil => exact Nat.le_refl _
  | cons x L ih =>
    rw [List.filter_cons, wsum_cons]
    split
    · rw [wsum_cons]; omega
    · omega

theorem _root_.LeanKissat.Arena.LayoutTo.end_eq {a : Arena} : ∀ {r : Ref} {e : Nat} {L : List Ref},
    LayoutTo a r e L → e = r.toNat + wsum a L := by
  intro r e L
  induction L generalizing r with
  | nil => intro h; simp [LayoutTo] at h; simp [wsum]; omega
  | cons y ys ih =>
    intro h
    obtain ⟨rfl, _, _, hnext, hrest⟩ := h
    rw [ih hrest, hnext, wsum_cons]; omega

theorem getForcedLoop_eq (s : Solver) (dst : Ref) (n : Nat) (f : Lit) (k0 : Nat) (hk0 : k0 < n)
    (hf : s.arena.lit dst k0 = f) (hfT : vTrue (s.value f) = true)
    (huniq : ∀ k < n, vTrue (s.value (s.arena.lit dst k)) = true → s.arena.lit dst k = f) :
    ∀ i, i ≤ k0 → s.getForcedLoop dst n i = f := by
  suffices H : ∀ d i, k0 - i = d → i ≤ k0 → s.getForcedLoop dst n i = f from fun i hi => H _ i rfl hi
  intro d
  induction d with
  | zero =>
    intro i hd hi
    have e : i = k0 := by omega
    subst e
    rw [getForcedLoop, ite_eq_left hk0]
    simp only
    rw [hf, ite_eq_left hfT]
  | succ d ih =>
    intro i hd hi
    rw [getForcedLoop, ite_eq_left (show i < n by omega)]
    simp only
    by_cases hv : vTrue (s.value (s.arena.lit dst i)) = true
    · rw [ite_eq_left hv]; exact huniq i (by omega) hv
    · rw [ite_eq_right hv]; exact ih (i + 1) (by omega) (by omega)

/-! ### Marking the reason clauses -/

theorem reasonBit_set (w : UInt32) (m : Bool) :
    ((if m then w ||| ClauseHeader.reasonBit else w &&& ~~~ClauseHeader.reasonBit) &&& ClauseHeader.reasonBit != 0)
      = m := by
  unfold ClauseHeader.reasonBit
  cases m
  · have : (w &&& ~~~((1 : UInt32) <<< 21)) &&& ((1 : UInt32) <<< 21) = 0 := by bv_k
    simp only [Bool.false_eq_true, ite_false, this]; decide
  · have : (w ||| ((1 : UInt32) <<< 21)) &&& ((1 : UInt32) <<< 21) = (1 : UInt32) <<< 21 := by bv_k
    simp only [ite_true, this]; decide

theorem setReason_reason (a : Arena) (h : a.Layout) {r x : Ref} (hr : r ∈ a.chain 0 a.sizeWards)
    (hx : x ∈ a.chain 0 a.sizeWards) (m : Bool) :
    (a.setReason r m).reason x = if x = r then m else a.reason x := by
  have hb := h.mem_bounds hr
  have hm := h.mult4
  have hw := wardsOfClause_pos (a.ext r)
  unfold reason flag setReason setFlag setWord0
  by_cases e : x = r
  · subst e
    rw [ite_eq_left rfl]
    show ((a.words.set! (base x) _).get! (base x) &&& _ != 0) = m
    rw [U32Vec.get!_set!_self _ _ _ (by unfold base; omega)]
    exact reasonBit_set _ m
  · rw [ite_eq_right e]
    show ((a.words.set! (base r) _).get! (base x) &&& _ != 0) = (a.word0 x &&& _ != 0)
    rw [U32Vec.get!_set!_ne _ _ _ _ ((header_ne h hr hx).2.2.2 (Ne.symm e))]
    rfl

/-- The reasons that `mark_reason_clauses` marks. -/
def MarkedR (s0 : Solver) (start : Ref) (l : Lit) : Prop :=
  0 < s0.lvl l ∧ s0.binOf l = false ∧ s0.reasonOf l ≠ DECISION_REASON ∧ start ≤ s0.reasonOf l

/-- The solver without the fields changed by marking. -/
def stripAN (s : Solver) : Solver := { s with arena := default }

theorem markLoop_move (ref : Ref) (n : Nat) (t : Solver) (hlay : t.arena.Layout) (hn : n ≤ t.asg.trail.size)
    (hch : ∀ l ∈ t.trailL, MarkedR t ref l → t.reasonOf l ∈ t.arena.chain 0 t.arena.sizeWards)
    (hpos : ∀ l ∈ t.trailL, 0 < t.lvl l) :
    ∀ s i, i ≤ n → stripAN s = stripAN t → Arena.Same t.arena s.arena → EqOn s.arena t.arena 0 (4 * ref.toNat) →
      (∀ x ∈ t.arena.chain 0 t.arena.sizeWards, s.arena.reason x = true ↔
        t.arena.reason x = true ∨ ∃ j l, j < i ∧ t.trailL[j]? = some l ∧ MarkedR t ref l ∧ t.reasonOf l = x) →
      stripAN (markReasonLoop ref true n s i) = stripAN t ∧ Arena.Same t.arena (markReasonLoop ref true n s i).arena ∧
      EqOn (markReasonLoop ref true n s i).arena t.arena 0 (4 * ref.toNat) ∧
      (∀ x ∈ t.arena.chain 0 t.arena.sizeWards, (markReasonLoop ref true n s i).arena.reason x = true ↔
        t.arena.reason x = true ∨ ∃ j l, j < n ∧ t.trailL[j]? = some l ∧ MarkedR t ref l ∧ t.reasonOf l = x) := by
  intro s i
  induction s, i using markReasonLoop.induct ref true n with
  | case1 s i hi idx r s' ih =>
    intro _ hS hA hE hR
    rw [markReasonLoop, ite_eq_left hi]
    dsimp only
    have ha : s.asg = t.asg := by have := congrArg Solver.asg hS; exact this
    have hlit : t.trailL[i]? = some (s.asg.trail.get! i) := by
      rw [ha]; exact trailL_getElem? t i (by omega)
    have hrf : s.reasonIdx idx = t.reasonOf (s.asg.trail.get! i) := by
      show s.asg.aReason.get! (IDX (s.asg.trail.get! i)).toNat = t.asg.aReason.get! (IDX (s.asg.trail.get! i)).toNat
      rw [ha]
    have hrf' : r = t.reasonOf (s.asg.trail.get! i) := hrf
    have hbf : s.isBinaryReason idx = t.binOf (s.asg.trail.get! i) := by
      show (s.asg.aBits.get! (IDX (s.asg.trail.get! i)).toNat &&& _ != 0) =
        (t.asg.aBits.get! (IDX (s.asg.trail.get! i)).toNat &&& _ != 0)
      rw [ha]
    have key : stripAN s' = stripAN t ∧ Arena.Same t.arena s'.arena ∧ EqOn s'.arena t.arena 0 (4 * ref.toNat) ∧
        (∀ x ∈ t.arena.chain 0 t.arena.sizeWards, s'.arena.reason x = true ↔
          t.arena.reason x = true ∨ ∃ j l, j < i + 1 ∧ t.trailL[j]? = some l ∧ MarkedR t ref l ∧ t.reasonOf l = x) := by
      simp only [s']
      split
      · rename_i hc
        refine ⟨hS, hA, hE, fun x hx => (hR x hx).trans (or_congr_right ⟨fun ⟨j, l, hj, h⟩ =>
          ⟨j, l, by omega, h⟩, fun ⟨j, l, hj, hjl, hm, h⟩ => ⟨j, l, ?_, hjl, hm, h⟩⟩)⟩
        by_cases e : j = i
        · subst e; rw [hlit] at hjl; cases hjl
          exfalso
          obtain ⟨_, hb, hd, hst⟩ := hm
          rw [hbf, hrf'] at hc
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          rcases hc with (hc | hc) | hc
          · rw [hb] at hc; simp at hc
          · exact hd hc
          · exact absurd hst (by rw [UInt32.le_iff_toNat_le]; rw [UInt32.lt_iff_toNat_lt] at hc; omega)
        · omega
      · rename_i hc
        have hmem : s.asg.trail.get! i ∈ t.trailL := List.mem_of_getElem? hlit
        have hmi : MarkedR t ref (s.asg.trail.get! i) := by
          rw [hbf, hrf'] at hc
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hc
          exact ⟨hpos _ hmem, by simpa using hc.1.1, hc.1.2,
            by rw [UInt32.le_iff_toNat_le]; rw [UInt32.lt_iff_toNat_lt] at hc; omega⟩
        have hch' := hch _ hmem hmi
        have hlayS : s.arena.Layout := hA.layout hlay
        have hchS : s.reasonIdx idx ∈ s.arena.chain 0 s.arena.sizeWards := by rw [hA.chain, hrf]; exact hch'
        have hge : 4 * ref.toNat ≤ base (s.reasonIdx idx) := by
          have := hmi.2.2.2; rw [← hrf] at this; rw [UInt32.le_iff_toNat_le] at this; unfold base; omega
        refine ⟨by rw [← hS]; rfl, hA.trans (setReason_same hlayS hchS true), ?_, fun x hx => ?_⟩
        · intro j h1 h2
          show (s.arena.setReason (s.reasonIdx idx) true).words.get! j = _
          unfold setReason setFlag setWord0
          dsimp only
          rw [U32Vec.get!_set!_ne _ _ _ _ (by omega)]
          exact hE j h1 h2
        · have hxS : x ∈ s.arena.chain 0 s.arena.sizeWards := by rw [hA.chain]; exact hx
          show (s.arena.setReason (s.reasonIdx idx) true).reason x = true ↔ _
          rw [setReason_reason _ hlayS hchS hxS]
          split
          · rename_i hxr
            simp only [true_iff]; right; exact ⟨i, _, by omega, hlit, hmi, by rw [← hrf, hxr]⟩
          · rename_i hxr
            rw [hR x hx]
            apply or_congr_right
            constructor
            · rintro ⟨j, l, hj, h⟩; exact ⟨j, l, by omega, h⟩
            · rintro ⟨j, l, hj, hjl, hm, h⟩
              by_cases e : j = i
              · subst e; rw [hlit] at hjl; cases hjl; exact absurd (by rw [hrf]; exact h.symm) hxr
              · exact ⟨j, l, by omega, hjl, hm, h⟩
    exact ih (by omega) key.1 key.2.1 key.2.2.1 key.2.2.2
  | case2 s i hi =>
    intro hin hS hA hE hR
    rw [markReasonLoop, ite_eq_right hi]
    have e : i = n := by omega
    subst e
    exact ⟨hS, hA, hE, hR⟩

/-! ### Facts about the sweep output -/

theorem rootF_iff {u : Solver} (x : Lit) : u.rootF x = true ↔ u.IsFalse x ∧ u.lvl x = 0 := by
  unfold rootF lvl level'
  rw [isFalse_iff_vFalse]
  simp only [Bool.and_eq_true, beq_iff_eq, value]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; rfl⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, UInt32.toNat_inj.mp (by simpa using h2)⟩

/-- A large reason at or after `start` after the sweep is a swept clause with the literals of the
  old reason. -/
theorem rs_large {w : Solver} {start : Ref} {t : Solver} {N : List Ref} {l : Lit}
    (h : RS w start t [] N l) (hb : t.binOf l = false) (hd : t.reasonOf l ≠ DECISION_REASON)
    (hs : start ≤ t.reasonOf l) :
    t.reasonOf l ∈ N ∧ t.arena.litsL (t.reasonOf l) = filt w (w.reasonOf l) ∧ w.binOf l = false ∧
      w.reasonOf l ≠ DECISION_REASON := by
  unfold RS at h
  split at h
  · rename_i hc
    rcases h with ⟨h1, _⟩ | ⟨_, n, hn, h2, h3⟩ | ⟨h1, _⟩
    · simp at h1
    · rw [h2]; exact ⟨hn, h3, hc.1, hc.2.1⟩
    · rw [hb] at h1; simp at h1
  · rename_i hc
    exfalso; apply hc
    rw [← h.1, ← h.2]; exact ⟨hb, hd, hs⟩

/-- The only true literal of the reason clause of `l` is `l`. -/
theorem reason_true_unique {w : Solver} (hc : w.Core) (hr : w.ReasonOK) {l : Lit}
    (ht : w.IsTrue l) (hl : 0 < w.lvl l) (hb : w.binOf l = false) (hd : w.reasonOf l ≠ DECISION_REASON)
    {x : Lit} (hx : x ∈ w.clauseL (w.reasonOf l)) (hxt : w.IsTrue x) : x = l := by
  rcases hr l ht hl with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨_, _, _, h4, _⟩
  · exact absurd h hd
  · rw [hb] at h1; simp at h1
  · apply Classical.byContradiction; intro hne
    exact (hc.valCons x).2 ⟨hxt, (h4 x hx hne).1⟩

theorem reason_mem_filt {w : Solver} (hc : w.Core) (hr : w.ReasonOK) {l : Lit}
    (ht : w.IsTrue l) (hl : 0 < w.lvl l) (hb : w.binOf l = false) (hd : w.reasonOf l ≠ DECISION_REASON) :
    l ∈ filt w (w.reasonOf l) := by
  rcases hr l ht hl with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨_, _, h3, _⟩
  · exact absurd h hd
  · rw [hb] at h1; simp at h1
  · unfold filt
    refine List.mem_filter.mpr ⟨List.mem_of_mem_take h3, ?_⟩
    cases e : w.rootF l
    · rfl
    · exact absurd ⟨ht, ((rootF_iff l).mp e).1⟩ (hc.valCons l).2

theorem filt_true_unique {w : Solver} (hc : w.Core) (hr : w.ReasonOK) {l : Lit}
    (ht : w.IsTrue l) (hl : 0 < w.lvl l) (hb : w.binOf l = false) (hd : w.reasonOf l ≠ DECISION_REASON)
    {x : Lit} (hx : x ∈ filt w (w.reasonOf l)) (hxt : w.IsTrue x) : x = l :=
  reason_true_unique hc hr ht hl hb hd (filt_sub hx) hxt

/-- The view of a clause copied word by word. -/
theorem copied_view {a b : Arena} {x y : Ref} {W : Nat} (hW : 3 + (b.size y).toNat ≤ 4 * W)
    (h : ∀ k < 4 * W, a.words.get! (4 * x.toNat + k) = b.words.get! (4 * y.toNat + k)) :
    a.word0 x = b.word0 y ∧ a.searched x = b.searched y ∧ a.size x = b.size y ∧ a.litsL x = b.litsL y := by
  have e0 : a.word0 x = b.word0 y := by
    have := h 0 (by omega); unfold word0 base; simpa using this
  have e1 : a.searched x = b.searched y := by
    have := h 1 (by omega); unfold searched base; exact this
  have e2 : a.size x = b.size y := by
    have := h 2 (by omega); unfold Arena.size base; exact this
  refine ⟨e0, e1, e2, ?_⟩
  unfold litsL
  rw [e2]
  apply List.map_congr_left
  intro k hk
  simp at hk
  unfold lit litPos base
  have := h (3 + k) (by omega)
  rw [show 4 * x.toNat + 3 + k = 4 * x.toNat + (3 + k) by omega,
    show 4 * y.toNat + 3 + k = 4 * y.toNat + (3 + k) by omega]
  exact this

theorem updateLargeReason_fields (s : Solver) (f : Lit) (d : Ref) (hf : (IDX f).toNat < s.asg.aReason.size) :
    (s.updateLargeReason f d).arena = s.arena.setReason d false ∧
    (s.updateLargeReason f d).asg = { s.asg with aReason := (s.updateLargeReason f d).asg.aReason } ∧
    (s.updateLargeReason f d).asg.aReason.size = s.asg.aReason.size ∧
    (s.updateLargeReason f d).reasonOf f = d ∧
    (∀ l, IDX l ≠ IDX f → (s.updateLargeReason f d).reasonOf l = s.reasonOf l) ∧
    stripS (s.updateLargeReason f d) = stripS s ∧ (s.updateLargeReason f d).watches = s.watches := by
  unfold updateLargeReason
  dsimp only
  split
  · refine ⟨rfl, rfl, by simp, ?_, fun l hl => ?_, rfl, rfl⟩
    · show (s.asg.aReason.set! (IDX f).toNat d).get! (IDX f).toNat = d
      exact U32Vec.get!_set!_self _ _ _ hf
    · show (s.asg.aReason.set! (IDX f).toNat d).get! (IDX l).toNat = s.asg.aReason.get! (IDX l).toNat
      exact U32Vec.get!_set!_ne _ _ _ _ (fun e => hl (UInt32.toNat_inj.mp e.symm))
  · rename_i hne
    refine ⟨rfl, rfl, rfl, ?_, fun l _ => rfl, rfl, rfl⟩
    show s.reasonIdx (IDX f) = d
    simpa using hne

/-! ### The move invariant -/

/-- The context of the move: the sweep output `t`, the arena `A` with the reasons marked and the
  moved part `N2` of the swept clauses `N`. -/
structure MvCtx (w : Solver) (start : Ref) (Q : List Ref) (t : Solver) (N : List Ref) (ref : Ref) (A : Arena)
    (N2 : List Ref) : Prop where
  pre : SwPre w start Q
  out : SwOut w start Q t N
  same : Arena.Same t.arena A
  lo : EqOn A t.arena 0 (4 * ref.toNat)
  n2 : LayoutTo t.arena ref t.arena.sizeWards N2
  sub : ∀ x ∈ N2, x ∈ N
  sref : start ≤ ref
  mark : ∀ x ∈ N2, A.reason x = true ↔ ∃ l, w.IsTrue l ∧ 0 < w.lvl l ∧ t.binOf l = false ∧ t.reasonOf l = x

/-- The state after moving the clauses `pairs.map Prod.snd` to `pairs.map Prod.fst`. -/
structure MvI (w t : Solver) (ref : Ref) (N2 : List Ref) (s : Solver) (q : Nat) (pairs : List (Ref × Ref)) :
    Prop where
  frame : stripS s = stripS t
  wat : s.watches = t.watches
  asg : s.asg = { t.asg with aReason := s.asg.aReason }
  rsz : s.asg.aReason.size = t.asg.aReason.size
  wsize : s.arena.words.size = t.arena.words.size
  lo : EqOn s.arena t.arena 0 (4 * ref.toNat)
  lay : LayoutTo s.arena ref q (pairs.map Prod.fst)
  cl : ∀ pr ∈ pairs, pr.2 ∈ N2 ∧ (s.arena.word0 pr.1 &&& keyMask) = (t.arena.word0 pr.2 &&& keyMask) ∧
    s.arena.size pr.1 = t.arena.size pr.2 ∧ s.arena.searched pr.1 = t.arena.searched pr.2 ∧
    s.arena.litsL pr.1 = t.arena.litsL pr.2 ∧ s.arena.reason pr.1 = false
  rs : ∀ l, w.IsTrue l → 0 < w.lvl l →
    s.reasonOf l = t.reasonOf l ∨ (t.binOf l = false ∧ (s.reasonOf l, t.reasonOf l) ∈ pairs)
  rc : ∀ l, w.IsTrue l → 0 < w.lvl l → t.binOf l = false → t.reasonOf l ∈ pairs.map Prod.snd →
    (s.reasonOf l, t.reasonOf l) ∈ pairs

theorem key_clear_reason (x : UInt32) : ((x &&& ~~~ClauseHeader.reasonBit) &&& keyMask) = (x &&& keyMask) := by
  simp only [keyMask, ClauseHeader.reasonBit, ClauseHeader.garbageBit, ClauseHeader.redundantBit,
    ClauseHeader.shrunkenBit]
  bv_k

/-- The arena after copying the clause `o` to `q` (and possibly clearing its reason bit). -/
theorem mv_arena {t s : Solver} {ref : Ref} {N2 : List Ref} {q W : Nat} {pairs : List (Ref × Ref)} {o : Ref}
    {B : Arena} (hlo : EqOn s.arena t.arena 0 (4 * ref.toNat)) (hlay : LayoutTo s.arena ref q (pairs.map Prod.fst))
    (hcl : ∀ pr ∈ pairs, pr.2 ∈ N2 ∧ (s.arena.word0 pr.1 &&& keyMask) = (t.arena.word0 pr.2 &&& keyMask) ∧
      s.arena.size pr.1 = t.arena.size pr.2 ∧ s.arena.searched pr.1 = t.arena.searched pr.2 ∧
      s.arena.litsL pr.1 = t.arena.litsL pr.2 ∧ s.arena.reason pr.1 = false)
    (ho : o ∈ N2) (hrq : ref.toNat ≤ q) (hqlt : q + W < 2 ^ 32) (hW : wardsOfClause (t.arena.size o).toNat = W)
    (hsh : t.arena.shrunken o = false)
    (F2 : ∀ j, (j < 4 * q ∨ 4 * q + 4 * W ≤ j) → B.words.get! j = s.arena.words.get! j)
    (Fk : (B.word0 (UInt32.ofNat q) &&& keyMask) = (t.arena.word0 o &&& keyMask))
    (Fs : B.size (UInt32.ofNat q) = t.arena.size o) (Fe : B.searched (UInt32.ofNat q) = t.arena.searched o)
    (Fl : B.litsL (UInt32.ofNat q) = t.arena.litsL o) (hrb : B.reason (UInt32.ofNat q) = false) :
    EqOn B t.arena 0 (4 * ref.toNat) ∧ LayoutTo B ref (q + W) ((pairs ++ [(UInt32.ofNat q, o)]).map Prod.fst) ∧
    ∀ pr ∈ pairs ++ [(UInt32.ofNat q, o)], pr.2 ∈ N2 ∧ (B.word0 pr.1 &&& keyMask) = (t.arena.word0 pr.2 &&& keyMask) ∧
      B.size pr.1 = t.arena.size pr.2 ∧ B.searched pr.1 = t.arena.searched pr.2 ∧
      B.litsL pr.1 = t.arena.litsL pr.2 ∧ B.reason pr.1 = false := by
  have hqr : (UInt32.ofNat q).toNat = q := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  have hle := hlay.le
  have hWp : 1 ≤ W := by rw [← hW]; exact wardsOfClause_pos _
  have hsB : B.shrunken (UInt32.ofNat q) = false := by
    unfold shrunken flag; rw [key_bit _ _ Fk (Or.inr (Or.inr rfl))]; exact hsh
  have hsB' := hsB
  have hEq : EqOn s.arena B (4 * ref.toNat) (4 * q) := fun j h1 h2 => (F2 j (Or.inl h2)).symm
  refine ⟨fun j h1 h2 => by rw [F2 j (Or.inl (by omega))]; exact hlo j h1 h2, ?_, ?_⟩
  · have h1 : LayoutTo B ref (UInt32.ofNat q).toNat (pairs.map Prod.fst) := by rw [hqr]; exact hlay.congr hEq
    have hnx : (B.nextClause (UInt32.ofNat q)).toNat = q + W := by
      unfold nextClause
      rw [actualWards_of_not_shrunken _ _ hsB, Fs, hW, UInt32.toNat_add, hqr,
        UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have h2 : LayoutTo B (UInt32.ofNat q) (q + W) [UInt32.ofNat q] :=
      ⟨rfl, by rw [hqr]; omega, termOK_of_not_shrunken _ _ hsB,
        by rw [hnx, ext_of_not_shrunken _ _ hsB', Fs, hW, hqr], hnx⟩
    simpa using h1.append h2
  · intro pr hpr
    rcases List.mem_append.mp hpr with hpr | hpr
    · obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hcl pr hpr
      obtain ⟨_, hb2, _⟩ := hlay.mem_bounds _ (List.mem_map_of_mem hpr)
      have := wardsOfClause_mono (size_le_ext s.arena pr.1)
      obtain ⟨e0, e1, e2, e3⟩ := clause_eq_of_eqOn (a := s.arena) (b := B) (x := pr.1)
        (hEq.mono (by have := (hlay.mem_bounds _ (List.mem_map_of_mem hpr)).1; omega) (by omega))
      refine ⟨c0, by rw [← e0]; exact c1, by rw [← e2]; exact c2, by rw [← e1]; exact c3, by rw [← e3]; exact c4, ?_⟩
      unfold reason flag; rw [← e0]; exact c5
    · simp at hpr; subst hpr
      exact ⟨ho, Fk, Fs, Fe, Fl, hrb⟩

theorem setReason_false_view (a : Arena) (d : Ref) (h : 4 * d.toNat < a.words.size) :
    ((a.setReason d false).word0 d &&& keyMask) = (a.word0 d &&& keyMask) ∧
    (a.setReason d false).size d = a.size d ∧ (a.setReason d false).searched d = a.searched d ∧
    (a.setReason d false).litsL d = a.litsL d ∧ (a.setReason d false).reason d = false ∧
    (a.setReason d false).words.size = a.words.size ∧
    ∀ j, j ≠ 4 * d.toNat → (a.setReason d false).words.get! j = a.words.get! j := by
  obtain ⟨r1, r2, r3⟩ := setReason_reads a d h
  have hl : ∀ k, (a.setReason d false).lit d k = a.lit d k := fun k => by
    unfold Arena.lit Arena.litPos Arena.base; exact r2 _ (by omega)
  have hs : (a.setReason d false).size d = a.size d := by unfold Arena.size Arena.base; exact r2 _ (by omega)
  refine ⟨by rw [r3]; exact key_clear_reason _, hs, by unfold Arena.searched Arena.base; exact r2 _ (by omega),
    by unfold litsL; rw [hs]; exact List.map_congr_left (fun k _ => hl k), setReason_false_reason a d h, r1, r2⟩

/-- A marked clause copied to `x`: `get_forced` finds the literal whose reason it is (its only true
  literal), a valid literal with a large reason. -/
theorem mv_forced {w : Solver} {start : Ref} {Q : List Ref} {t : Solver} {N : List Ref} {ref : Ref} {A : Arena}
    {N2 : List Ref} (hC : MvCtx w start Q t N ref A N2) {s : Solver} {q : Nat} {pairs : List (Ref × Ref)}
    (hI : MvI w t ref N2 s q pairs) {o : Ref} (ho : o ∈ N2) (hrA : A.reason o = true)
    {s1 : Solver} {x : Ref} (hasg : s1.asg = s.asg) (hlits : s1.arena.litsL x = A.litsL o) :
    ∃ f, s1.getForced x = f ∧ w.IsTrue f ∧ 0 < w.lvl f ∧ t.binOf f = false ∧ t.reasonOf f = o ∧
      (IDX f).toNat < s.asg.aReason.size ∧
      (∀ l, w.IsTrue l → 0 < w.lvl l → t.binOf l = false → t.reasonOf l = o → l = f) ∧ w.ValidLit f := by
  have hp := hC.pre
  have hO := hC.out
  have hbd := hO.lay.bound
  obtain ⟨hro, hoe, _⟩ := hC.n2.mem_bounds o ho
  have hoN := hC.sub o ho
  obtain ⟨f, hft, hfl, hfb, hfr⟩ := (hC.mark o ho).mp hrA
  have hdo : o ≠ DECISION_REASON := by
    intro e; rw [e] at hoe; simp [DECISION_REASON] at hoe; omega
  have hso : start ≤ o := by
    have := hC.sref; rw [UInt32.le_iff_toNat_le] at this ⊢; omega
  obtain ⟨_, hlo, hwb, hwd⟩ := rs_large (hO.reasons f hft hfl) hfb (by rw [hfr]; exact hdo) (by rw [hfr]; exact hso)
  rw [hfr] at hlo
  have huniq : ∀ l, w.IsTrue l → 0 < w.lvl l → t.binOf l = false → t.reasonOf l = o → l = f := by
    intro l hlt hll hlb hlr
    obtain ⟨_, hlo', hwb', hwd'⟩ := rs_large (hO.reasons l hlt hll) hlb (by rw [hlr]; exact hdo) (by rw [hlr]; exact hso)
    rw [hlr, hlo] at hlo'
    have hm : l ∈ filt w (w.reasonOf f) := by rw [hlo']; exact reason_mem_filt hp.core hp.reasons hlt hll hwb' hwd'
    exact filt_true_unique hp.core hp.reasons hft hfl hwb hwd hm hlt
  have hoC : o ∈ t.arena.chain 0 t.arena.sizeWards := by
    obtain ⟨P, _, _, hRt, _⟩ := hO.chain
    show o ∈ t.refsL; rw [hRt]; exact List.mem_append_right _ hoN
  have hAl : A.litsL o = t.arena.litsL o := hC.same.lits o hoC
  have hvals : s1.asg.values = w.asg.values := by
    have e1 : s.asg.values = t.asg.values := by rw [hI.asg]
    have e2 : t.asg.values = w.asg.values := by rw [hO.asg]
    rw [hasg, e1, e2]
  have hlits' : s1.arena.litsL x = filt w (w.reasonOf f) := by rw [hlits, hAl, hlo]
  have hval : ∀ y, s1.value y = w.asg.values.get! y.toNat := by intro y; unfold value; rw [hvals]
  have hfm0 : f ∈ filt w (w.reasonOf f) := reason_mem_filt hp.core hp.reasons hft hfl hwb hwd
  have hgf : s1.getForced x = f := by
    have hfm : f ∈ s1.arena.litsL x := by rw [hlits']; exact hfm0
    unfold litsL at hfm
    obtain ⟨k0, hk0, hk0f⟩ := List.mem_map.mp hfm
    rw [List.mem_range] at hk0
    unfold getForced
    refine getForcedLoop_eq s1 x _ f k0 hk0 hk0f
      (by rw [hval]; exact (isTrue_iff_vTrue w f).mp hft) (fun k hk hv => ?_) 0 (Nat.zero_le _)
    have hkm : s1.arena.lit x k ∈ filt w (w.reasonOf f) := by
      rw [← hlits']; unfold litsL; exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
    rw [hval] at hv
    exact filt_true_unique hp.core hp.reasons hft hfl hwb hwd hkm ((isTrue_iff_vTrue w _).mpr hv)
  obtain ⟨o', ho'Q, hg', hl', _⟩ := hO.newCl o hoN
  have hfv : w.ValidLit f := filt_valid hp ho'Q hg' (by rw [← hl', hlo]; exact hfm0)
  have hsz : (IDX f).toNat < s.asg.aReason.size := by
    rw [hI.rsz, hO.rsz.1]; have := hp.rsize.1; unfold ValidLit at hfv; omega
  exact ⟨f, hgf, hft, hfl, hfb, hfr, hsz, huniq, hfv⟩

/-- Moving one clause keeps the move invariant. -/
theorem move_step {w : Solver} {start : Ref} {Q : List Ref} {t : Solver} {N : List Ref} {ref : Ref} {A : Arena}
    {N2 : List Ref} (hC : MvCtx w start Q t N ref A N2) {s : Solver} {q : Nat} {pairs : List (Ref × Ref)}
    (hI : MvI w t ref N2 s q pairs) {o : Ref} (ho : o ∈ N2)
    (hq : q + wardsOfClause (t.arena.size o).toNat ≤ t.arena.sizeWards) (hrq : ref.toNat ≤ q) :
    (moveClause A.words s o.toNat q (wardsOfClause (t.arena.size o).toNat)).outOfResources = true ∨
    MvI w t ref N2 (moveClause A.words s o.toNat q (wardsOfClause (t.arena.size o).toNat))
      (q + wardsOfClause (t.arena.size o).toNat) (pairs ++ [(UInt32.ofNat q, o)]) := by
  have hp := hC.pre
  have hO := hC.out
  have hm4 := hO.lay.mult4
  have hbd := hO.lay.bound
  obtain ⟨hro, hoe, _⟩ := hC.n2.mem_bounds o ho
  have hoN := hC.sub o ho
  have hsh : t.arena.shrunken o = false := hO.shr o hoN
  have hext : t.arena.ext o = (t.arena.size o).toNat := ext_of_not_shrunken _ _ hsh
  rw [hext] at hoe
  generalize hW : wardsOfClause (t.arena.size o).toNat = W at hq hoe ⊢
  have hWp : 1 ≤ W := by rw [← hW]; exact wardsOfClause_pos _
  have hfit : 3 + (t.arena.size o).toNat ≤ 4 * W := by rw [← hW]; exact wardsOfClause_fits _
  have hoC : o ∈ t.arena.chain 0 t.arena.sizeWards := by
    obtain ⟨P, _, _, hRt, _⟩ := hO.chain
    show o ∈ t.refsL; rw [hRt]; exact List.mem_append_right _ hoN
  have hAsz : A.size o = t.arena.size o := hC.same.size o hoC
  have hAl : A.litsL o = t.arena.litsL o := hC.same.lits o hoC
  have hAs : A.searched o = t.arena.searched o := hC.same.searched o hoC
  have hAk : (A.word0 o &&& keyMask) = (t.arena.word0 o &&& keyMask) := hC.same.key o hoC
  have hqlt : q + W < 2 ^ 32 := by omega
  have hqr : (UInt32.ofNat q).toNat = q := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  have hwsz : s.arena.words.size = 4 * t.arena.sizeWards := by rw [hI.wsize, hm4]
  have hvars : t.vars = w.vars := by have := congrArg Solver.vars hO.frame; exact this
  have hvals : s.asg.values = w.asg.values := by
    have e1 : s.asg.values = t.asg.values := by rw [hI.asg]
    have e2 : t.asg.values = w.asg.values := by rw [hO.asg]
    rw [e1, e2]
  -- the copy
  unfold moveClause
  dsimp only
  obtain ⟨c1, c2⟩ := copyClauseWords_spec s.arena A.words (4 * o.toNat) (4 * q) (4 * W)
  generalize copyClauseWords s.arena A.words (4 * o.toNat) (4 * q) (4 * W) = B at c1 c2 ⊢
  have hcopy : ∀ k < 4 * W, B.words.get! (4 * (UInt32.ofNat q).toNat + k) = A.words.get! (4 * o.toNat + k) := by
    intro k hk; rw [c2, hqr, ite_eq_left ⟨by omega, by omega, by omega⟩]; congr 1; omega
  have hout : ∀ j, (j < 4 * q ∨ 4 * q + 4 * W ≤ j) → B.words.get! j = s.arena.words.get! j := by
    intro j hj; rw [c2, ite_eq_right (by omega)]
  obtain ⟨v0, v1, v2, v3⟩ := copied_view (a := B) (b := A) (x := UInt32.ofNat q) (y := o) (W := W)
    (by rw [hAsz]; exact hfit) hcopy
  have hr1 : B.reason (UInt32.ofNat q) = A.reason o := by unfold reason flag; rw [v0]
  have h4q : 4 * (UInt32.ofNat q).toNat < B.words.size := by rw [c1, hwsz, hqr]; omega
  have hsub : ∀ pr ∈ pairs, pr ∈ pairs ++ [(UInt32.ofNat q, o)] := fun pr h => List.mem_append_left _ h
  have hno : o ∈ (pairs ++ [(UInt32.ofNat q, o)]).map Prod.snd := by simp
  by_cases hrA : A.reason o = true
  · -- a reason clause: the forced literal is updated
    rw [ite_eq_left (show B.reason (UInt32.ofNat q) = true by rw [hr1]; exact hrA)]
    generalize hs1 : ({ s with arena := B } : Solver) = s1
    have s1a : s1.arena = B := by rw [← hs1]
    have s1asg : s1.asg = s.asg := by rw [← hs1]
    have s1w : s1.watches = s.watches := by rw [← hs1]
    have s1f : stripS s1 = stripS s := by rw [← hs1]; rfl
    rw [← s1a] at v0 v1 v2 v3 h4q hcopy hout hr1 c1
    obtain ⟨f, hgf, hft, hfl, hfb, hfr, hfv0, huniq, _⟩ := mv_forced hC hI ho hrA s1asg v3
    rw [hgf]
    right
    have hfv : (IDX f).toNat < s1.asg.aReason.size := by rw [s1asg]; exact hfv0
    obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := updateLargeReason_fields s1 f (UInt32.ofNat q) hfv
    generalize s1.updateLargeReason f (UInt32.ofNat q) = s' at u1 u2 u3 u4 u5 u6 u7 ⊢
    obtain ⟨x0, x1, x2, x3, x4, x5, x6⟩ := setReason_false_view s1.arena (UInt32.ofNat q) h4q
    obtain ⟨a1, a2, a3⟩ := mv_arena (B := s'.arena) (o := o) hI.lo hI.lay hI.cl ho hrq hqlt hW hsh
      (fun j hj => by rw [u1, x6 j (by rw [hqr]; omega)]; exact hout j hj)
      (by rw [u1, x0, v0]; exact hAk) (by rw [u1, x1, v2, hAsz]) (by rw [u1, x2, v1, hAs])
      (by rw [u1, x3, v3, hAl]) (by rw [u1]; exact x4)
    refine ⟨by rw [u6, s1f]; exact hI.frame, by rw [u7, s1w]; exact hI.wat, ?_, by rw [u3, s1asg]; exact hI.rsz,
      by rw [u1, x5, c1]; exact hI.wsize, a1, a2, a3, fun l hlt hll => ?_, fun l hlt hll hlb hlm => ?_⟩
    · rw [u2, s1asg]; conv => lhs; rw [hI.asg]
    · by_cases hlf : l = f
      · subst hlf; right; rw [u4, hfr]; exact ⟨hfb, by simp⟩
      · rw [u5 l (idx_ne_of_true hp.core hlt hft hlf), show s1.reasonOf l = s.reasonOf l from by
          unfold reasonOf reasonIdx; rw [s1asg]]
        rcases hI.rs l hlt hll with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, hsub _ h2⟩
    · by_cases hlf : l = f
      · subst hlf; rw [u4, hfr]; simp
      · rw [u5 l (idx_ne_of_true hp.core hlt hft hlf), show s1.reasonOf l = s.reasonOf l from by
          unfold reasonOf reasonIdx; rw [s1asg]]
        rw [List.map_append, List.mem_append] at hlm
        rcases hlm with hlm | hlm
        · exact hsub _ (hI.rc l hlt hll hlb hlm)
        · simp at hlm; exact absurd (huniq l hlt hll hlb hlm) hlf
  · -- not a reason clause
    rw [ite_eq_right (show ¬ B.reason (UInt32.ofNat q) = true by rw [hr1]; exact hrA)]
    right
    generalize hs1 : ({ s with arena := B } : Solver) = s1
    have s1a : s1.arena = B := by rw [← hs1]
    have s1asg : s1.asg = s.asg := by rw [← hs1]
    have s1w : s1.watches = s.watches := by rw [← hs1]
    have s1f : stripS s1 = stripS s := by rw [← hs1]; rfl
    rw [← s1a] at v0 v1 v2 v3 h4q hcopy hout hr1 c1
    have hrA' : A.reason o = false := by simpa using hrA
    obtain ⟨a1, a2, a3⟩ := mv_arena (B := s1.arena) (o := o) hI.lo hI.lay hI.cl ho hrq hqlt hW hsh hout
      (by rw [v0]; exact hAk) (by rw [v2, hAsz]) (by rw [v1, hAs]) (by rw [v3, hAl]) (by rw [hr1]; exact hrA')
    refine ⟨by rw [s1f]; exact hI.frame, by rw [s1w]; exact hI.wat, by rw [s1asg]; exact hI.asg,
      by rw [s1asg]; exact hI.rsz, by rw [c1]; exact hI.wsize, a1, a2, a3, fun l hlt hll => ?_,
      fun l hlt hll hlb hlm => ?_⟩
    · have e : s1.reasonOf l = s.reasonOf l := by unfold reasonOf reasonIdx; rw [s1asg]
      rw [e]
      rcases hI.rs l hlt hll with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, hsub _ h2⟩
    · have e : s1.reasonOf l = s.reasonOf l := by unfold reasonOf reasonIdx; rw [s1asg]
      rw [e]
      rw [List.map_append, List.mem_append] at hlm
      rcases hlm with hlm | hlm
      · exact hsub _ (hI.rc l hlt hll hlb hlm)
      · simp at hlm
        exact absurd ((hC.mark o ho).mpr ⟨l, hlt, hll, hlb, hlm⟩) hrA

/-! ### The two loops -/

theorem moveClause_oor (old : U32Vec) (s : Solver) (p q w : Nat) (h : s.outOfResources = true) :
    (moveClause old s p q w).outOfResources = true := by
  unfold moveClause updateLargeReason
  dsimp only
  repeat' split
  all_goals exact h

theorem moveRedLoop_oor (old : U32Vec) : ∀ (L : List Nat) (s : Solver) (first : Option Ref) (q : Nat),
    s.outOfResources = true → (moveRedLoop old s first q L).1.outOfResources = true := by
  intro L
  induction L with
  | nil => intro s _ _ h; exact h
  | cons x L ih => intro s first q h; rw [moveRedLoop]; exact ih _ _ _ (moveClause_oor _ _ _ _ _ h)

theorem moveIrrLoop_oor (old : U32Vec) (e : Nat) : ∀ (fuel : Nat) (s : Solver) (li : Option Ref) (reds : Array Nat)
    (p q : Nat), s.outOfResources = true → (moveIrrLoopF old e s li reds p q fuel).1.outOfResources = true := by
  intro fuel
  induction fuel with
  | zero => intro s _ _ _ _ h; exact h
  | succ n ih =>
    intro s li reds p q h
    rw [moveIrrLoopF]
    split
    · exact h
    · dsimp only; split
      · exact ih _ _ _ _ _ h
      · exact ih _ _ _ _ _ (moveClause_oor _ _ _ _ _ h)

theorem MvCtx.size_eq {w : Solver} {start : Ref} {Q : List Ref} {t : Solver} {N : List Ref} {ref : Ref} {A : Arena}
    {N2 : List Ref} (hC : MvCtx w start Q t N ref A N2) {x : Ref} (hx : x ∈ N2) :
    A.words.get! (4 * x.toNat + 2) = t.arena.size x ∧
    ((A.words.get! (4 * x.toNat) &&& ClauseHeader.redundantBit) != 0) = t.arena.redundant x ∧
    t.arena.ext x = (t.arena.size x).toNat := by
  have hxC : x ∈ t.arena.chain 0 t.arena.sizeWards := by
    obtain ⟨P, _, _, hRt, _⟩ := hC.out.chain
    show x ∈ t.refsL; rw [hRt]; exact List.mem_append_right _ (hC.sub x hx)
  refine ⟨hC.same.size x hxC, (hC.same.flags hxC).2.1, ext_of_not_shrunken _ _ (hC.out.shr x (hC.sub x hx))⟩

theorem moveRed_spec {w : Solver} {start : Ref} {Q : List Ref} {t : Solver} {N : List Ref} {ref : Ref} {A : Arena}
    {N2 : List Ref} (hC : MvCtx w start Q t N ref A N2) :
    ∀ (R : List Ref) (s : Solver) (first : Option Ref) (q : Nat) (pairs : List (Ref × Ref)),
    (∀ x ∈ R, x ∈ N2) → MvI w t ref N2 s q pairs → q + wsum t.arena R = t.arena.sizeWards → ref.toNat ≤ q →
    (moveRedLoop A.words s first q (R.map UInt32.toNat)).1.outOfResources = true ∨
    ∃ pairs', MvI w t ref N2 (moveRedLoop A.words s first q (R.map UInt32.toNat)).1 t.arena.sizeWards pairs' ∧
      pairs'.map Prod.snd = pairs.map Prod.snd ++ R ∧
      (moveRedLoop A.words s first q (R.map UInt32.toNat)).2.2 = t.arena.sizeWards ∧
      ∃ ext, pairs' = pairs ++ ext ∧ (∀ x ∈ ext.map Prod.fst, q ≤ x.toNat) ∧
        (R = [] ∨ UInt32.ofNat q ∈ ext.map Prod.fst) := by
  intro R
  induction R with
  | nil =>
    intro s first q pairs _ hI hq _
    simp only [wsum_nil, Nat.add_zero] at hq
    subst hq
    right; exact ⟨pairs, hI, by simp, rfl, [], by simp, by simp, Or.inl rfl⟩
  | cons x R ih =>
    intro s first q pairs hR hI hq hrq
    have hx := hR x (by simp)
    obtain ⟨e1, _, e3⟩ := hC.size_eq hx
    rw [wsum_cons, e3] at hq
    simp only [List.map_cons]
    rw [moveRedLoop]
    rw [e1]
    rcases move_step hC hI hx (by omega) hrq with h | h
    · left; exact moveRedLoop_oor _ _ _ _ _ h
    · rcases ih _ _ _ _ (fun y hy => hR y (by simp [hy])) h (by omega) (by omega) with h' | ⟨pairs', h1, h2, h3, ext, h4, h5, -⟩
      · exact Or.inl h'
      · have hbd := hC.out.lay.bound
        refine Or.inr ⟨pairs', h1, by rw [h2]; simp, h3, (UInt32.ofNat q, x) :: ext, by rw [h4]; simp, ?_,
          Or.inr (by simp)⟩
        intro y hy
        simp only [List.map_cons, List.mem_cons] at hy
        rcases hy with rfl | hy
        · rw [UInt32.toNat_ofNat_of_lt' (by show q < 4294967296; omega)]; exact Nat.le_refl _
        · have := h5 y hy; omega

theorem moveRedLoop_first (old : U32Vec) : ∀ (L : List Nat) (s : Solver) (first : Option Ref) (q : Nat),
    (moveRedLoop old s first q L).2.1 = match first with
      | some f => some f
      | none => if L = [] then none else some (UInt32.ofNat q) := by
  intro L
  induction L with
  | nil => intro s first q; cases first <;> rfl
  | cons r rs ih =>
    intro s first q
    rw [moveRedLoop, ih]
    cases first <;> simp

/-- `last_irredundant` in the first loop of the move: unchanged if no clause was moved, otherwise at the
  last moved clause. -/
def LiP (li0 : Option Ref) (ref : Ref) (li : Option Ref) (q : Nat) (pairs : List (Ref × Ref)) : Prop :=
  (li = li0 ∧ pairs = []) ∨ (∃ y, li = some y ∧ ref.toNat ≤ y.toNat ∧ y.toNat < q ∧ ∀ x ∈ pairs.map Prod.fst, x ≤ y)

theorem moveIrr_spec {w : Solver} {start : Ref} {Q : List Ref} {t : Solver} {N : List Ref} {ref : Ref} {A : Arena}
    {N2 : List Ref} (hC : MvCtx w start Q t N ref A N2) (li0 : Option Ref) :
    ∀ (fuel : Nat) (s : Solver) (li : Option Ref) (reds : Array Nat) (r : Ref) (q : Nat) (D rest : List Ref)
      (pairs : List (Ref × Ref)),
    N2 = D ++ rest → LayoutTo t.arena r t.arena.sizeWards rest → rest.length ≤ fuel →
    MvI w t ref N2 s q pairs → pairs.map Prod.snd = D.filter (fun x => !t.arena.redundant x) →
    reds.toList = (D.filter (fun x => t.arena.redundant x)).map UInt32.toNat →
    q + wsum t.arena (D.filter (fun x => t.arena.redundant x)) = r.toNat → ref.toNat ≤ q → LiP li0 ref li q pairs →
    (moveIrrLoopF A.words A.sizeWards s li reds r.toNat q fuel).1.outOfResources = true ∨
    ∃ pairs', MvI w t ref N2 (moveIrrLoopF A.words A.sizeWards s li reds r.toNat q fuel).1
        (moveIrrLoopF A.words A.sizeWards s li reds r.toNat q fuel).2.2.2 pairs' ∧
      pairs'.map Prod.snd = N2.filter (fun x => !t.arena.redundant x) ∧
      (moveIrrLoopF A.words A.sizeWards s li reds r.toNat q fuel).2.2.1.toList =
        (N2.filter (fun x => t.arena.redundant x)).map UInt32.toNat ∧
      (moveIrrLoopF A.words A.sizeWards s li reds r.toNat q fuel).2.2.2 +
        wsum t.arena (N2.filter (fun x => t.arena.redundant x)) = t.arena.sizeWards ∧
      ref.toNat ≤ (moveIrrLoopF A.words A.sizeWards s li reds r.toNat q fuel).2.2.2 ∧
      LiP li0 ref (moveIrrLoopF A.words A.sizeWards s li reds r.toNat q fuel).2.1
        (moveIrrLoopF A.words A.sizeWards s li reds r.toNat q fuel).2.2.2 pairs' := by
  have hAsw : A.sizeWards = t.arena.sizeWards := by unfold sizeWards; rw [hC.same.wsize]
  have hbd := hC.out.lay.bound
  intro fuel
  induction fuel with
  | zero =>
    intro s li reds r q D rest pairs hN hL hf hI hpr hreds hq hrq hL0
    rw [moveIrrLoopF]
    have : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp only [List.append_nil] at hN
    subst hN
    have hr : r.toNat = t.arena.sizeWards := hL
    right; exact ⟨pairs, hI, hpr, hreds, by rw [hq, hr], hrq, hL0⟩
  | succ n ih =>
    intro s li reds r q D rest pairs hN hL hf hI hpr hreds hq hrq hL0
    rw [moveIrrLoopF]
    cases rest with
    | nil =>
      have hr : r.toNat = t.arena.sizeWards := hL
      rw [ite_eq_left (by rw [hAsw]; omega)]
      simp only [List.append_nil] at hN
      subst hN
      right; exact ⟨pairs, hI, hpr, hreds, by rw [hq, hr], hrq, hL0⟩
    | cons o rest' =>
      obtain ⟨rfl, hlt, _, hnext, hrest⟩ := hL
      rw [ite_eq_right (by rw [hAsw]; omega)]
      dsimp only
      have ho : o ∈ N2 := by rw [hN]; simp
      obtain ⟨e1, e2, e3⟩ := hC.size_eq ho
      rw [e1, e2]
      rw [e3] at hnext
      have hN' : N2 = (D ++ [o]) ++ rest' := by rw [hN]; simp
      have hle := hrest.le
      split
      · -- a redundant clause is collected
        rename_i hred
        have hq' : q + wsum t.arena ((D ++ [o]).filter (fun x => t.arena.redundant x)) =
            (t.arena.nextClause o).toNat := by
          rw [List.filter_append, wsum_append, List.filter_cons, ite_eq_left hred, List.filter_nil, wsum_cons,
            wsum_nil, e3, hnext]; omega
        rw [show o.toNat + wardsOfClause (t.arena.size o).toNat = (t.arena.nextClause o).toNat by rw [hnext]]
        exact ih _ _ _ _ _ _ _ _ hN' hrest (by simp at hf; omega) hI
          (by rw [hpr, List.filter_append, List.filter_cons, ite_eq_right (by simp [hred]), List.filter_nil,
            List.append_nil])
          (by rw [Array.toList_push, hreds, List.filter_append, List.filter_cons, ite_eq_left hred, List.filter_nil]; simp)
          hq' hrq hL0
      · -- an irredundant clause is moved down
        rename_i hred
        have hred' : t.arena.redundant o = false := by simpa using hred
        have hfq : wsum t.arena (D.filter (fun x => t.arena.redundant x)) ≤ wsum t.arena D := by
          exact wsum_filter_le _ _ _
        rcases move_step hC hI ho (by omega) hrq with h | h
        · left; exact moveIrrLoop_oor _ _ _ _ _ _ _ _ h
        · rw [show o.toNat + wardsOfClause (t.arena.size o).toNat = (t.arena.nextClause o).toNat by rw [hnext]]
          refine ih _ _ _ _ _ _ _ _ hN' hrest (by simp at hf; omega) h
            (by rw [List.map_append, hpr, List.filter_append, List.filter_cons, ite_eq_left (by simp [hred']),
              List.filter_nil]; rfl)
            (by rw [hreds, List.filter_append, List.filter_cons, ite_eq_right (by simp [hred']), List.filter_nil,
              List.append_nil])
            (by rw [List.filter_append, List.filter_cons, ite_eq_right (by simp [hred']), List.filter_nil,
              List.append_nil, hnext]; omega) (by omega) ?_
          have hq32 : q < 4294967296 := by omega
          refine Or.inr ⟨UInt32.ofNat q, rfl, by rw [UInt32.toNat_ofNat_of_lt' hq32]; exact hrq,
            by rw [UInt32.toNat_ofNat_of_lt' hq32]; have := wardsOfClause_pos (t.arena.size o).toNat; omega, ?_⟩
          intro x hx
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at hx
          rcases hx with hx | rfl
          · rcases hL0 with ⟨_, rfl⟩ | ⟨y, _, _, hyq, hxy⟩
            · simp at hx
            · exact UInt32.le_trans (hxy x hx) (UInt32.le_iff_toNat_le.mpr (by
                rw [UInt32.toNat_ofNat_of_lt' hq32]; omega))
          · exact UInt32.le_refl _

/-! ### The sweep output after the move -/

theorem mvI_swOut {w : Solver} {start : Ref} {Q : List Ref} {t : Solver} {N : List Ref} {ref : Ref} {A : Arena}
    {N1 N2 : List Ref} (hC : MvCtx w start Q t N ref A N2) (hN : N = N1 ++ N2)
    (h1 : LayoutTo t.arena start ref.toNat N1) {g f : Solver} {pairs : List (Ref × Ref)}
    (hI : MvI w t ref N2 g t.arena.sizeWards pairs) (hperm : (pairs.map Prod.snd).Perm N2)
    (ha : f.arena = g.arena) (hs : f.asg = g.asg) (hw : f.watches = g.watches) (hT : stripT f = stripT g) :
    SwOut w start Q f (N1 ++ pairs.map Prod.fst) := by
  have hO := hC.out
  have hp := hC.pre
  have hm4 := hO.lay.mult4
  have hbd := hO.lay.bound
  have hsr := hC.sref
  rw [UInt32.le_iff_toNat_le] at hsr
  have fsz : f.arena.words.size = t.arena.words.size := by rw [ha, hI.wsize]
  have fsw : f.arena.sizeWards = t.arena.sizeWards := by unfold sizeWards; rw [fsz]
  have flo : EqOn f.arena t.arena 0 (4 * ref.toNat) := by rw [ha]; exact hI.lo
  have fasg : f.asg = { t.asg with aReason := f.asg.aReason } := by rw [hs]; exact hI.asg
  have fw : f.watches = t.watches := by rw [hw]; exact hI.wat
  have eE : ∀ l, f.entries l = t.entries l := by intro l; simp [entries, watchesOf, fw]
  have eB : ∀ a b, f.BinWatched a b ↔ t.BinWatched a b := by intro a b; simp [BinWatched, eE]
  have eR : ∀ l, f.binOf l = t.binOf l := by
    intro l; simp only [binOf, isBinaryReason, abit, abits]; rw [fasg]
  have eRr : ∀ l, f.reasonOf l = g.reasonOf l := by intro l; simp only [reasonOf, reasonIdx]; rw [hs]
  -- N1 and N2 are disjoint
  have hnd : (N1 ++ N2).Nodup := by rw [← hN]; exact hO.lnew.nodup
  have hdisj : ∀ x ∈ N1, x ∉ N2 := fun x hx hx2 => (List.nodup_append.mp hnd).2.2 x hx x hx2 rfl
  -- the clauses of N1 are unchanged
  have hv1 : ∀ x ∈ N1, f.arena.word0 x = t.arena.word0 x ∧ f.arena.searched x = t.arena.searched x ∧
      f.arena.size x = t.arena.size x ∧ f.arena.litsL x = t.arena.litsL x := by
    intro x hx
    obtain ⟨b1, b2, _⟩ := h1.mem_bounds x hx
    have := wardsOfClause_mono (size_le_ext t.arena x)
    obtain ⟨e0, e1, e2, e3⟩ := clause_eq_of_eqOn (a := t.arena) (b := f.arena) (x := x)
      (flo.symm.mono (Nat.zero_le _) (by omega))
    exact ⟨e0.symm, e1.symm, e2.symm, e3.symm⟩
  -- the layout
  obtain ⟨P, hPw, hRw, hRt, hPt⟩ := hO.chain
  have hPf : LayoutTo f.arena 0 start.toNat P := hPt.congr (flo.symm.mono (Nat.le_refl _) (by omega))
  have hN1f : LayoutTo f.arena start ref.toNat N1 := h1.congr (flo.symm.mono (Nat.zero_le _) (Nat.le_refl _))
  have hMf : LayoutTo f.arena ref f.arena.sizeWards (pairs.map Prod.fst) := by rw [fsw, ha]; exact hI.lay
  have hNf : LayoutTo f.arena start f.arena.sizeWards (N1 ++ pairs.map Prod.fst) := hN1f.append hMf
  have hall : LayoutTo f.arena 0 f.arena.sizeWards (P ++ (N1 ++ pairs.map Prod.fst)) := hPf.append hNf
  have hch : f.arena.chain 0 f.arena.sizeWards = P ++ (N1 ++ pairs.map Prod.fst) := hall.chain_eq _ (by
    have := hall.length_le; simp at this ⊢; omega)
  -- membership in the moved part
  have hmovM : ∀ n ∈ pairs.map Prod.fst, ∃ o ∈ N2, (f.arena.word0 n &&& keyMask) = (t.arena.word0 o &&& keyMask) ∧
      f.arena.size n = t.arena.size o ∧ f.arena.searched n = t.arena.searched o ∧
      f.arena.litsL n = t.arena.litsL o ∧ f.arena.reason n = false := by
    intro n hn
    obtain ⟨pr, hpr, e⟩ := List.mem_map.mp hn
    subst e
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hI.cl pr hpr
    rw [ha]; exact ⟨pr.2, c0, c1, c2, c3, c4, c5⟩
  have hmovN : ∀ o ∈ N2, ∃ n ∈ pairs.map Prod.fst, f.arena.litsL n = t.arena.litsL o ∧
      f.arena.redundant n = t.arena.redundant o := by
    intro o ho
    obtain ⟨pr, hpr, e⟩ := List.mem_map.mp (hperm.symm.subset ho)
    subst e
    obtain ⟨_, c1, _, _, c4, _⟩ := hI.cl pr hpr
    refine ⟨pr.1, List.mem_map_of_mem hpr, by rw [ha]; exact c4, ?_⟩
    unfold redundant flag; rw [ha]; exact key_bit _ _ c1 (Or.inr (Or.inl rfl))
  refine ⟨⟨by rw [hch]; exact layoutFrom_iff.mpr hall, by rw [fsz, fsw, hm4], by rw [fsw]; exact hbd⟩,
    ⟨P, hPw, hRw, hch, hPf⟩, fun j h1' h2' => by rw [flo j h1' (by omega)]; exact hO.pre j h1' h2',
    hNf, ?_, ?_, fun l => by unfold watchesOf; rw [fw]; exact hO.words l, fun l => by rw [eE]; exact hO.ent l,
    fun a b hab => ?_, by rw [fw]; exact hO.wsz, ?_, ?_, fun i b hb => ?_, fun l ht hl => ?_, ?_, ?_, ?_,
    fun a b => by rw [eE, eE]; exact hO.bsym a b⟩
  · -- newCl
    intro n hn
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨o, ho, g1, g2, g3, g4, g5, g6⟩ := hO.newCl n (by rw [hN]; exact List.mem_append_left _ hn)
      obtain ⟨e0, e1, e2, e3⟩ := hv1 n hn
      refine ⟨o, ho, g1, by rw [e3, g2], ?_, ?_, by rw [e1, g5], by rw [e2]; exact g6⟩
      · unfold redundant; rw [flag_eq_of_word0 e0]; exact g3
      · unfold garbage; rw [flag_eq_of_word0 e0]; exact g4
    · obtain ⟨o, ho, c0, c1, c2, c3, _⟩ := hmovM n hn
      obtain ⟨o', ho', g1, g2, g3, g4, g5, g6⟩ := hO.newCl o (by rw [hN]; exact List.mem_append_right _ ho)
      refine ⟨o', ho', g1, by rw [c3, g2], ?_, ?_, by rw [c2, g5], by rw [c1]; exact g6⟩
      · rw [← g3]; unfold redundant flag; exact key_bit _ _ c0 (Or.inr (Or.inl rfl))
      · rw [← g4]; unfold garbage flag; exact key_bit _ _ c0 (Or.inl rfl)
  · -- oldCl
    intro o ho hgo
    rcases hO.oldCl o ho hgo with h | ⟨a, b, h1', h2', h3'⟩ | ⟨n, hn, h1', h2'⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨a, b, h1', (eB a b).mpr h2', (eB b a).mpr h3'⟩)
    · rw [hN] at hn
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨e0, _, _, e3⟩ := hv1 n hn
        refine Or.inr (Or.inr ⟨n, List.mem_append_left _ hn, by rw [e3, h1'], ?_⟩)
        unfold redundant; rw [flag_eq_of_word0 e0]; exact h2'
      · obtain ⟨n', hn', k1, k2⟩ := hmovN n hn
        exact Or.inr (Or.inr ⟨n', List.mem_append_right _ hn', by rw [k1, h1'], by rw [k2, h2']⟩)
  · -- binNew
    rcases hO.binNew a b ((eB a b).mp hab) with h | ⟨hba, o, ho, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨(eB b a).mpr hba, o, ho, h⟩
  · -- asg
    rw [fasg]; conv => lhs; rw [hO.asg]
  · -- rsz
    refine ⟨by rw [hs, hI.rsz]; exact hO.rsz.1, ?_⟩
    have : f.asg.aBits = t.asg.aBits := by rw [fasg]
    rw [this]; exact hO.rsz.2
  · -- bits
    have : f.asg.aBits = t.asg.aBits := by rw [fasg]
    rw [← hO.bits i b hb]; unfold abit abits; rw [this]
  · -- reasons
    have hR := hO.reasons l ht hl
    have hrs := hI.rs l ht hl
    unfold RS at hR ⊢
    split
    · rename_i hc
      rw [ite_eq_left hc] at hR
      rcases hR with ⟨h1', _⟩ | ⟨hb1, n, hn, hr, hlits⟩ | ⟨hb1, hb2, hb3, hb4⟩
      · simp at h1'
      · right; left
        refine ⟨by rw [eR]; exact hb1, ?_⟩
        rw [hN] at hn
        rcases List.mem_append.mp hn with hn | hn
        · rcases hrs with e | ⟨_, e⟩
          · refine ⟨n, List.mem_append_left _ hn, by rw [eRr, e, hr], ?_⟩
            rw [(hv1 n hn).2.2.2, hlits]
          · exfalso; rw [hr] at e
            exact hdisj n hn (hI.cl _ e).1
        · have hm : t.reasonOf l ∈ pairs.map Prod.snd := by rw [hr]; exact hperm.symm.subset hn
          have e := hI.rc l ht hl hb1 hm
          refine ⟨g.reasonOf l, List.mem_append_right _ (List.mem_map_of_mem e), eRr l, ?_⟩
          obtain ⟨_, _, _, _, c4, _⟩ := hI.cl _ e
          rw [ha]; dsimp only at c4; rw [c4, hr, hlits]
      · right; right
        rcases hrs with e | ⟨hb0, _⟩
        · refine ⟨by rw [eR]; exact hb1, ?_, ?_, ?_⟩
          · rw [eRr, e]; exact (eB _ _).mpr hb2
          · rw [eRr, e]; exact hb3
          · rw [eRr, e]; exact hb4
        · rw [hb0] at hb1; simp at hb1
    · rename_i hc
      rw [ite_eq_right hc] at hR
      refine ⟨?_, by rw [eR]; exact hR.2⟩
      rcases hrs with e | ⟨hb0, e⟩
      · rw [eRr, e]; exact hR.1
      · exfalso; apply hc
        obtain ⟨ho2, _⟩ := hI.cl _ e
        dsimp only at ho2
        obtain ⟨b1, b2, _⟩ := hC.n2.mem_bounds _ ho2
        have := wardsOfClause_pos (t.arena.ext (t.reasonOf l))
        have hlt : (t.reasonOf l).toNat < 2 ^ 31 := by omega
        refine ⟨by rw [← hR.2]; exact hb0, ?_, ?_⟩
        · rw [← hR.1]; intro e'; rw [e'] at hlt; simp [DECISION_REASON] at hlt
        · rw [← hR.1, UInt32.le_iff_toNat_le]; omega
  · -- frame
    rw [hT, stripT_of_stripS hI.frame]; exact hO.frame
  · -- shr
    intro n hn
    rcases List.mem_append.mp hn with hn | hn
    · unfold shrunken; rw [flag_eq_of_word0 (hv1 n hn).1]; exact hO.shr n (by rw [hN]; exact List.mem_append_left _ hn)
    · obtain ⟨o, ho, c0, _⟩ := hmovM n hn
      have := hO.shr o (by rw [hN]; exact List.mem_append_right _ ho)
      rw [← this]; unfold shrunken flag; exact key_bit _ _ c0 (Or.inr (Or.inr rfl))
  · -- rb
    intro n hn
    rcases List.mem_append.mp hn with hn | hn
    · unfold reason; rw [flag_eq_of_word0 (hv1 n hn).1]; exact hO.rb n (by rw [hN]; exact List.mem_append_left _ hn)
    · obtain ⟨_, _, _, _, _, _, c5⟩ := hmovM n hn; exact c5

/-- The state after marking the reasons, as the start of the move loops. -/
theorem move_setup {w : Solver} {start : Ref} {Q : List Ref} {t : Solver} {N : List Ref} {ref : Ref}
    (hp : SwPre w start Q) (hO : SwOut w start Q t N) (href : ref ∈ N) :
    ∃ N1 L2, N = N1 ++ ref :: L2 ∧ LayoutTo t.arena start ref.toNat N1 ∧
      LayoutTo t.arena ref t.arena.sizeWards (ref :: L2) ∧
      MvCtx w start Q t N ref (markReasonLoop ref true t.asg.trail.size t 0).arena (ref :: L2) ∧
      MvI w t ref (ref :: L2) (markReasonLoop ref true t.asg.trail.size t 0) ref.toNat [] ∧
      ∀ l ∈ t.trailL, MarkedR t ref l → t.reasonOf l ∈ t.arena.chain 0 t.arena.sizeWards := by
  have hbd := hO.lay.bound
  obtain ⟨N1, L2, hN, h1, h2⟩ := hO.lnew.split_mem ref href
  have hsr : start ≤ ref := by rw [UInt32.le_iff_toNat_le]; exact h1.le
  have hsub : ∀ x ∈ ref :: L2, x ∈ N := fun x hx => by rw [hN]; exact List.mem_append_right _ hx
  have hv : t.asg.values = w.asg.values ∧ t.asg.aLevel = w.asg.aLevel ∧ t.asg.trail = w.asg.trail := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [hO.asg]
  have eL : ∀ l, t.lvl l = w.lvl l := by intro l; simp [lvl, hv.2.1]
  have eTr : t.trailL = w.trailL := by simp [trailL, hv.2.2]
  have hchain : ∀ x ∈ N, x ∈ t.arena.chain 0 t.arena.sizeWards := by
    obtain ⟨P, _, _, hRt, _⟩ := hO.chain
    intro x hx; show x ∈ t.refsL; rw [hRt]; exact List.mem_append_right _ hx
  -- marking the reasons
  have hch : ∀ l ∈ t.trailL, MarkedR t ref l → t.reasonOf l ∈ t.arena.chain 0 t.arena.sizeWards := by
    intro l hl hm
    have ht : w.IsTrue l := hp.core.trailTrue l (by rw [← eTr]; exact hl)
    have hlv : 0 < w.lvl l := by rw [← eL]; exact hm.1
    exact hchain _ (rs_large (hO.reasons l ht hlv) hm.2.1 hm.2.2.1 (by
      have := hm.2.2.2; rw [UInt32.le_iff_toNat_le] at this hsr ⊢; omega)).1
  obtain ⟨m1, m2, m3, m4⟩ := markLoop_move ref t.asg.trail.size t hO.lay (Nat.le_refl _) hch
    (fun l hl => by rw [eL]; exact hp.upos l (by rw [← eTr]; exact hl)) t 0 (Nat.zero_le _)
    rfl (Arena.Same.refl _) (fun _ _ _ => rfl) (fun x _ => by simp)
  refine ⟨N1, L2, hN, h1, h2, ?_, ?_, hch⟩ <;>
  generalize markReasonLoop ref true t.asg.trail.size t 0 = m at m1 m2 m3 m4 ⊢
  · have hmark : ∀ x ∈ ref :: L2, m.arena.reason x = true ↔
        ∃ l, w.IsTrue l ∧ 0 < w.lvl l ∧ t.binOf l = false ∧ t.reasonOf l = x := by
      intro x hx
      have hxc := hchain x (hsub x hx)
      rw [m4 x hxc]
      constructor
      · rintro (h | ⟨j, l, _, hjl, hm, hr⟩)
        · rw [hO.rb x (hsub x hx)] at h; simp at h
        · have hl : l ∈ t.trailL := List.mem_of_getElem? hjl
          exact ⟨l, hp.core.trailTrue l (by rw [← eTr]; exact hl), by rw [← eL]; exact hm.1, hm.2.1, hr⟩
      · rintro ⟨l, ht, hl, hb, hr⟩
        right
        rcases hp.core.trueOnTrail l ht with hlt | hlt
        · rw [← eTr] at hlt
          obtain ⟨j, hj⟩ := List.getElem?_of_mem hlt
          have hjb : j < t.trailL.length := (List.getElem?_eq_some_iff.mp hj).1
          obtain ⟨b1, b2, _⟩ := h2.mem_bounds x hx
          have := wardsOfClause_pos (t.arena.ext x)
          refine ⟨j, l, by simpa [trailL] using hjb, hj, ⟨by rw [eL]; exact hl, hb, ?_, ?_⟩, hr⟩
          · rw [hr]; intro e; rw [e] at b2; simp [DECISION_REASON] at b2; omega
          · rw [hr, UInt32.le_iff_toNat_le]; exact b1
        · omega
    exact ⟨hp, hO, m2, m3, h2, hsub, hsr, hmark⟩
  · have hasg : m.asg = t.asg := by have := congrArg Solver.asg m1; exact this
    exact ⟨by have := congrArg stripS m1; exact this, by have := congrArg Solver.watches m1; exact this,
      by rw [hasg], by rw [hasg], m2.wsize, m3, rfl, fun _ h => by simp at h,
      fun l _ _ => Or.inl (by simp [reasonOf, reasonIdx, hasg]), fun _ _ _ _ h => by simp at h⟩

/-- `move_redundant_clauses_to_the_end` keeps the sweep output, with the clauses from `ref` on
  permuted. -/
theorem move_spec {w : Solver} {start : Ref} {Q : List Ref} {t : Solver} {N : List Ref} {ref : Ref}
    (hp : SwPre w start Q) (hO : SwOut w start Q t N) (href : ref ∈ N) (hK : SwOK w start t N)
    (hres : ref = t.firstReducible) :
    (t.moveRedundantClausesToTheEnd ref).outOfResources = true ∨
    ∃ N', SwOut w start Q (t.moveRedundantClausesToTheEnd ref) N' ∧
      SwOK w start (t.moveRedundantClausesToTheEnd ref) N' := by
  obtain ⟨N1, L2, hN, h1, h2, hC, hI0, _⟩ := move_setup hp hO href
  unfold moveRedundantClausesToTheEnd
  dsimp only
  rw [show t.markReasonClauses ref true = markReasonLoop ref true t.asg.trail.size t 0 from rfl]
  generalize markReasonLoop ref true t.asg.trail.size t 0 = m at hC hI0 ⊢
  have m2 := hC.same
  have hsw : m.arena.sizeWards = t.arena.sizeWards := by unfold sizeWards; rw [m2.wsize]
  have hmli : m.lastIrredundant = t.lastIrredundant := by
    have := congrArg Solver.lastIrredundant hI0.frame; exact this
  have hlen := h2.length_le
  have L1 := moveIrr_spec hC (if m.lastIrredundant == INVALID_REF then none else some m.lastIrredundant)
    m.arena.sizeWards m
    (if m.lastIrredundant == INVALID_REF then none else some m.lastIrredundant) #[] ref ref.toNat [] (ref :: L2) []
    (by simp) h2 (by rw [hsw]; omega) hI0 (by simp) (by simp) (by simp [wsum]) (Nat.le_refl _) (Or.inl ⟨rfl, rfl⟩)
  rw [moveIrrLoop_eq m.arena.words m.arena.sizeWards m
    (if m.lastIrredundant == INVALID_REF then none else some m.lastIrredundant) #[] ref.toNat ref.toNat
    m.arena.sizeWards (by omega)]
  generalize moveIrrLoopF m.arena.words m.arena.sizeWards m
    (if m.lastIrredundant == INVALID_REF then none else some m.lastIrredundant) #[] ref.toNat ref.toNat
    m.arena.sizeWards = R1 at L1 ⊢
  obtain ⟨s1, li1, reds1, q1⟩ := R1
  dsimp only at L1 ⊢
  rcases L1 with hoor | ⟨pairs1, hI1, hp1, hr1, hq1, hrq1, hLi⟩
  · left
    obtain ⟨_, _, _, f4, _⟩ := sweepFinal_fields
      (moveRedLoop m.arena.words s1 none q1 reds1.toList).1
      (UInt32.ofNat (moveRedLoop m.arena.words s1 none q1 reds1.toList).2.2)
      (moveRedLoop m.arena.words s1 none q1 reds1.toList).2.1 li1
    rw [f4]; exact moveRedLoop_oor _ _ _ _ _ hoor
  rw [hr1]
  have L2' := moveRed_spec hC ((ref :: L2).filter (fun x => t.arena.redundant x)) s1 none q1 pairs1
    (fun x hx => (List.mem_filter.mp hx).1) hI1 hq1 hrq1
  have hfirst := moveRedLoop_first m.arena.words
    (((ref :: L2).filter (fun x => t.arena.redundant x)).map UInt32.toNat) s1 none q1
  generalize moveRedLoop m.arena.words s1 none q1
    (((ref :: L2).filter (fun x => t.arena.redundant x)).map UInt32.toNat) = R2 at L2' hfirst ⊢
  obtain ⟨s2, fr2, q2⟩ := R2
  dsimp only at L2' hfirst ⊢
  obtain ⟨f1, f2, f3, f4, f5⟩ := sweepFinal_fields s2 (UInt32.ofNat q2) fr2 li1
  obtain ⟨k1, k2⟩ := sweepFinal_lk s2 (UInt32.ofNat q2) fr2 li1
  rcases L2' with hoor | ⟨pairs2, hI2, hp2, hq2, ext, hext, hextq, hexth⟩
  · left; rw [f4]; exact hoor
  right
  have hOf := mvI_swOut hC hN h1 hI2 (by rw [hp2, hp1]; exact List.perm_append_comm.trans (List.filter_append_perm _ _))
    f1 f2 f3 f5
  refine ⟨N1 ++ pairs2.map Prod.fst, hOf, ?_⟩
  generalize ((s2.updateFirstReducibleEnd (UInt32.ofNat q2) fr2).updateLastIrredundantEnd (UInt32.ofNat q2)
    li1).resetLastLearned = f at f1 f2 f3 f4 f5 k1 k2 hOf ⊢
  -- basic facts
  have hbd := hO.lay.bound
  have hq2' : q2 = t.arena.sizeWards := hq2
  have hq2n : (UInt32.ofNat q2).toNat = q2 := UInt32.toNat_ofNat_of_lt' (by show q2 < 4294967296; omega)
  have hfsw : f.arena.sizeWards = t.arena.sizeWards := by unfold sizeWards; rw [f1, hI2.wsize]
  have hsr := hC.sref
  rw [UInt32.le_iff_toNat_le] at hsr
  have hne : ∀ y : Ref, y.toNat < q2 → y ≠ INVALID_REF := fun y hy e => by
    have : y.toNat = 4294967295 := by rw [e]; rfl
    omega
  have hpairs1 : pairs1.map Prod.snd = (ref :: L2).filter (fun x => !t.arena.redundant x) := hp1
  have hextS : ext.map Prod.snd = (ref :: L2).filter (fun x => t.arena.redundant x) := by
    rw [hext, List.map_append] at hp2; exact List.append_cancel_left hp2
  -- redundancy in `f`
  have hredN1 : ∀ n ∈ N1, f.arena.redundant n = t.arena.redundant n := by
    rw [f1]; exact red_lo h1 hI2.lo
  have hredP : ∀ pr ∈ pairs2, f.arena.redundant pr.1 = t.arena.redundant pr.2 := fun pr hpr => by
    rw [f1]; unfold redundant flag; exact key_bit _ _ (hI2.cl pr hpr).2.1 (Or.inr (Or.inl rfl))
  -- the clauses before `ref` are irredundant
  have hN1irr : ∀ n ∈ N1, t.arena.redundant n = false := fun n hn => by
    cases e : t.arena.redundant n
    · rfl
    · exfalso
      have hnN : n ∈ N := by rw [hN]; exact List.mem_append_left _ hn
      have := (hK.frv n hnN e).2
      rw [← hres] at this
      have hb := (h1.mem_bounds n hn).2.1
      have := wardsOfClause_pos (t.arena.ext n)
      rw [UInt32.le_iff_toNat_le] at *; omega
  -- the moved pairs
  have hP1irr : ∀ pr ∈ pairs1, t.arena.redundant pr.2 = false := fun pr hpr => by
    have : pr.2 ∈ pairs1.map Prod.snd := List.mem_map_of_mem hpr
    rw [hpairs1] at this; simpa using (List.mem_filter.mp this).2
  have hEred : ∀ pr ∈ ext, t.arena.redundant pr.2 = true := fun pr hpr => by
    have : pr.2 ∈ ext.map Prod.snd := List.mem_map_of_mem hpr
    rw [hextS] at this; exact (List.mem_filter.mp this).2
  have hRne : ext ≠ [] → ((ref :: L2).filter (fun x => t.arena.redundant x)).map UInt32.toNat ≠ [] := by
    intro h e
    have : ext.map Prod.snd = [] := by rw [hextS]; simpa using e
    exact h (List.map_eq_nil_iff.mp this)
  have hq1lt : ext ≠ [] → q1 < q2 := by
    intro h
    obtain ⟨pr, hpr⟩ := List.exists_mem_of_ne_nil ext h
    have hx : pr.2 ∈ (ref :: L2).filter (fun x => t.arena.redundant x) := by
      rw [← hextS]; exact List.mem_map_of_mem hpr
    have := wsum_pos_of_mem t.arena hx
    omega
  -- `last_irredundant`
  have hli0 : (if m.lastIrredundant == INVALID_REF then none else some m.lastIrredundant) =
      (if t.lastIrredundant == INVALID_REF then none else some t.lastIrredundant) := by rw [hmli]
  rw [hli0] at hLi
  have hqle : q1 ≤ q2 := by omega
  refine ⟨fun n hn hnr => ?_, fun hv x hx hxr hxs => ?_, fun n hn hnr => ?_, ?_, fun hv => ?_⟩
  · -- the irredundant clauses are at or before `last_irredundant`
    rcases List.mem_append.mp hn with hn | hn
    · have hnr' : t.arena.redundant n = false := by rw [← hredN1 n hn]; exact hnr
      obtain ⟨g1, g2⟩ := hK.liv n (by rw [hN]; exact List.mem_append_left _ hn) hnr'
      rcases hLi with ⟨e, -⟩ | ⟨y, hy, hy1, hy2, -⟩
      · rw [ite_eq_right (by simpa using g1)] at e
        have hlt := hK.lilt g1
        rw [k1, e]; simp only [liEnd]
        rw [ite_eq_right (by rw [UInt32.le_iff_toNat_le, hq2n]; omega)]; exact ⟨g1, g2⟩
      · rw [k1, hy]; simp only [liEnd]
        rw [ite_eq_right (by rw [UInt32.le_iff_toNat_le, hq2n]; omega)]
        have hb := (h1.mem_bounds n hn).2.1
        have := wardsOfClause_pos (t.arena.ext n)
        exact ⟨hne y (by omega), UInt32.le_iff_toNat_le.mpr (by omega)⟩
    · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hn
      have hpr1 : pr ∈ pairs1 := by
        rw [hext] at hpr
        rcases List.mem_append.mp hpr with h | h
        · exact h
        · rw [hredP pr (by rw [hext]; exact List.mem_append_right _ h), hEred pr h] at hnr; simp at hnr
      rcases hLi with ⟨-, e⟩ | ⟨y, hy, hy1, hy2, hy3⟩
      · rw [e] at hpr1; simp at hpr1
      · rw [k1, hy]; simp only [liEnd]
        rw [ite_eq_right (by rw [UInt32.le_iff_toNat_le, hq2n]; omega)]
        exact ⟨hne y (by omega), hy3 pr.1 (List.mem_map_of_mem hpr1)⟩
  · -- the live irredundant clauses before `start`
    rw [k1] at hv ⊢
    cases hz : li1 with
    | none => simp only [hz, liEnd] at hv; exact absurd rfl hv
    | some z =>
      simp only [hz, liEnd] at hv ⊢
      split
      · rename_i h; rw [ite_eq_left h] at hv; exact absurd rfl hv
      · rcases hLi with ⟨e, -⟩ | ⟨y, hy, hy1, -, -⟩
        · rw [hz] at e
          by_cases hti : t.lastIrredundant = INVALID_REF
          · rw [ite_eq_left (by simp [hti])] at e; simp at e
          · rw [ite_eq_right (by simpa using hti)] at e
            simp only [Option.some.injEq] at e
            have := hK.lip hti x hx hxr hxs
            rw [e]; exact this
        · rw [hz] at hy; simp only [Option.some.injEq] at hy
          rw [hy]
          exact UInt32.le_of_lt (UInt32.lt_iff_toNat_lt.mpr (by have := UInt32.lt_iff_toNat_lt.mp hxs; omega))
  · -- the redundant clauses are at or after `first_reducible`
    rcases List.mem_append.mp hn with hn | hn
    · rw [hredN1 n hn, hN1irr n hn] at hnr; simp at hnr
    · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hn
      have hprE : pr ∈ ext := by
        rw [hext] at hpr
        rcases List.mem_append.mp hpr with h | h
        · rw [hredP pr (by rw [hext]; exact List.mem_append_left _ h), hP1irr pr h] at hnr; simp at hnr
        · exact h
      have hE : ext ≠ [] := List.ne_nil_of_mem hprE
      rw [hfirst, ite_eq_right (hRne hE)] at k2
      have hq1n : (UInt32.ofNat q1).toNat = q1 := UInt32.toNat_ofNat_of_lt' (by show q1 < 4294967296; omega)
      have hlt := hq1lt hE
      rw [k2]; simp only [frEnd]
      rw [ite_eq_right (by rw [ge_iff_le, UInt32.le_iff_toNat_le, hq1n, hq2n]; omega)]
      exact ⟨hne _ (by rw [hq1n]; omega),
        UInt32.le_iff_toNat_le.mpr (by rw [hq1n]; exact hextq pr.1 (List.mem_map_of_mem hprE))⟩
  · -- `first_reducible` is a moved clause
    rw [k2, hfirst]
    by_cases hE : ext = []
    · have hR : ((ref :: L2).filter (fun x => t.arena.redundant x)).map UInt32.toNat = [] := by
        rw [← hextS, hE]; rfl
      rw [ite_eq_left hR]; exact Or.inl rfl
    · rw [ite_eq_right (hRne hE)]
      have hq1n : (UInt32.ofNat q1).toNat = q1 := UInt32.toNat_ofNat_of_lt' (by show q1 < 4294967296; omega)
      have hlt := hq1lt hE
      simp only [frEnd]
      rw [ite_eq_right (by rw [ge_iff_le, UInt32.le_iff_toNat_le, hq1n, hq2n]; omega)]
      right
      rcases hexth with h | h
      · exact absurd (hRne hE) (by rw [h]; simp)
      · rw [hext, List.map_append]; exact List.mem_append_right _ (List.mem_append_right _ h)
  · -- `last_irredundant` is before the end
    rw [k1] at hv ⊢; rw [hfsw]
    cases hz : li1 with
    | none => simp only [hz, liEnd] at hv; exact absurd rfl hv
    | some z =>
      simp only [hz, liEnd] at hv ⊢
      split
      · rename_i h; rw [ite_eq_left h] at hv; exact absurd rfl hv
      · rename_i h; rw [UInt32.le_iff_toNat_le, hq2n] at h; omega

end Solver
end LeanKissat
