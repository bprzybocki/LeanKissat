import LeanKissat.Proofs.PropIgnore
import LeanKissat.Proofs.ProbeInv

/-!
# The invariant of vivification

During a vivification round the solver keeps a trail of assumptions (the negations of the literals
of the candidates) above the root level. `VB` is the search invariant with the full watch
invariant kept for the root-level literals only (as for propagation beyond conflicts,
`PropBeyond`): the trail is level-sorted (`Ordered`), every decision is recorded in its frame
(`fd`, `dr`), and binary reasons follow from the binary clauses (`bok`). Above the root, a live
clause other than the candidate keeps the one-watch form of the watch invariant through a
propagation (`PR.ow`); its level form along a round is in `VivifyWatch`.

`VB.backtrack`, `VB.assume` and `VB.propagate` are the steps on the trail.
-/

namespace LeanKissat
namespace Solver
open Arena

/-! ### Level-sorted trails -/

/-- Every trail literal has the level of its trail position. -/
def Ordered (t : Solver) : Prop := ∀ p l, t.trailL[p]? = some l → t.lvl l = t.pushLevel p

theorem getD_take {α : Type} (l : List α) (n j : Nat) (d : α) (hj : j < n) : (l.take n).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, hj]

theorem pushLevel_ge {t : Solver} (hL : t.LevelOK) {L : Nat} (hLl : L < t.framesL.length) {q : Nat}
    (hp : t.framesL[L] ≤ q) : L + 1 ≤ t.pushLevel q := by
  unfold pushLevel
  have h1 := (List.take_sublist (L + 1) t.framesL).countP_le (p := fun x => Decidable.decide (x ≤ q))
  have h2 : (t.framesL.take (L + 1)).countP (fun x => Decidable.decide (x ≤ q)) = L + 1 := by
    rw [List.countP_eq_length.mpr]
    · simp; omega
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hx
      simp only [decide_eq_true_eq]
      have hjL : j ≤ L := by omega
      rcases Nat.lt_or_eq_of_le hjL with hlt | heq
      · exact Nat.le_trans (Nat.le_of_lt (List.pairwise_iff_getElem.mp hL.strict j L _ hLl hlt)) hp
      · subst heq; exact hp
  omega

/-! ### The invariant -/

/-- The state of a vivification round relative to the state `s0` before vivification. -/
structure VB (Φ : (Nat → Bool) → Prop) (s0 t : Solver) : Prop where
  inv : SInv Φ t
  r0 : ∀ c, t.InDB c → t.InvSAt 0 c
  unfl : t.asg.unflushed = 0
  ord : Ordered t
  fd : ∀ j, 1 ≤ j → j ≤ t.level.toNat → t.IsTrue (t.frameDecision.get! j) ∧ t.lvl (t.frameDecision.get! j) = j
  dr : ∀ l, t.IsTrue l → 0 < t.lvl l → t.binOf l = false → t.reasonOf l = DECISION_REASON →
    t.frameDecision.get! (t.lvl l) = l
  bok : BinRsnOK t t.BinWatched
  watching : t.watching = true
  incons : t.inconsistent = false
  imp : ImportOK t
  ll : LLOK t
  act : ActInv t
  cont : Cont Φ s0 Φ t
  x : XInv t
  levelsEmpty : t.levels.size = 0
  shrinkEmpty : t.shrinkable.size = 0
  cap : CapS t

/-- The fields of the state that backtracking keeps. -/
structure BR (t u : Solver) (L : UInt32) : Prop where
  level : u.level = L
  prop : u.propagate = u.trailL.length
  arena : u.arena = t.arena
  watches : u.watches = t.watches
  marks : u.marks = t.marks
  ana : anaSide u = anaSide t
  bits : u.asg.aBits = t.asg.aBits
  aLevel : u.asg.aLevel = t.asg.aLevel
  aReason : u.asg.aReason = t.asg.aReason
  trueTo : ∀ l, u.IsTrue l → t.IsTrue l
  keep : ∀ l, t.IsTrue l → t.lvl l ≤ L.toNat → u.IsTrue l
  fd : ∀ j ≤ L.toNat, u.frameDecision.get! j = t.frameDecision.get! j
  trail : u.trailL = t.trailL.take u.trailL.length

theorem backtrack_vars (t : Solver) (L : UInt32) : (t.backtrackWithoutUpdatingPhases L).vars = t.vars :=
  Flg.vars (flg_of_anaSide (backtrack_anaSide t L))

theorem invSAt0_transport {t u : Solver} {c : List Lit} (h : t.InvSAt 0 c)
    (hF : ∀ w, u.IsFalse w → NOT w ∉ u.trailL → u.lvl w = 0 → t.IsFalse w ∧ NOT w ∉ t.trailL ∧ t.lvl w = 0)
    (hT : ∀ x, t.IsTrue x → t.lvl x = 0 → u.IsTrue x ∧ u.lvl x = 0) : u.InvSAt 0 c := by
  apply InvSAt.transport (fun k => k = 0) (fun a b ha hb => by omega) ?_ ?_ h
  · intro w k hf
    obtain ⟨hfw, ⟨p, _, hp0, _⟩ | ⟨hn, hl, hk⟩⟩ := hf
    · omega
    · obtain ⟨a1, a2, a3⟩ := hF w hfw hn hl
      exact ⟨⟨a1, Or.inr ⟨a2, a3, hk⟩⟩, hk, by rw [hl, a3]⟩
  · intro x k hk hx hxl
    subst hk
    obtain ⟨a1, a2⟩ := hT x hx (by omega)
    exact ⟨a1, by rw [a2]; omega⟩

theorem not_mem_trail_of_lvl0 {Φ : (Nat → Bool) → Prop} {t : Solver} (hs : SInv Φ t) (hu : t.asg.unflushed = 0)
    {w : Lit} (hl : t.lvl w = 0) : NOT w ∉ t.trailL := by
  intro hm
  have := trail_lvl_pos hs hu hm
  rw [hs.core.lvlVar] at this; exact this hl

theorem VB.backtrack {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : VB Φ s0 t) {L : UInt32}
    (hL : L.toNat ≤ t.level.toNat) (hp : t.level = L → t.propagate = t.trailL.length) :
    VB Φ s0 (t.backtrackWithoutUpdatingPhases L) ∧ BR t (t.backtrackWithoutUpdatingPhases L) L := by
  by_cases he : t.level = L
  · have e : t.backtrackWithoutUpdatingPhases L = t := by unfold backtrackWithoutUpdatingPhases; simp [he]
    rw [e]
    exact ⟨h, ⟨he, hp he, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h _ => h, fun _ _ => rfl,
      by rw [List.take_length]⟩⟩
  have hlt : L < t.level := by
    rw [UInt32.lt_iff_toNat_lt]
    have : L.toNat ≠ t.level.toNat := fun e => he (UInt32.toNat_inj.mp e).symm
    omega
  have hLs := h.inv.levelOK
  have hfl : L.toNat < t.framesL.length := by rw [hLs.len]; exact UInt32.lt_iff_toNat_lt.mp hlt
  obtain ⟨b1, b2, b3, _, b5⟩ := backtrack_specQ (Q := fun _ => False) h.inv.toA (StaleOK.of_sinv h.inv) hlt
    (P := t.framesL[L.toNat]'hfl) (fun _ _ h => h.elim) (Nat.le_refl _)
  have ba := backtrack_anaSide t L
  have bx := backtrack_auxSide t L
  have bxs := backtrack_xSide t L
  have bz := backtrackWUP_sz t L
  generalize hu : t.backtrackWithoutUpdatingPhases L = u at b1 b2 b3 b5 ba bx bxs bz ⊢
  generalize hN : t.framesL[L.toNat]'hfl = N at b3
  have hNt : N ≤ t.trailL.length := by
    rw [← hN]; exact Nat.le_trans (hLs.framesLe _ (List.getElem_mem _)) hLs.propLe
  -- the kept literals above `N` are none (the trail is level-sorted)
  obtain ⟨K, hK, hKm⟩ := b5.trailK
  rw [b3] at hK hKm
  have hK0 : K = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨hxd, hxl⟩ := hKm x hx
    obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hxd
    have hp' : t.trailL[N + j]? = some x := by
      rw [← List.getElem?_drop, List.getElem?_eq_getElem hj, hjx]
    have e1 := h.ord _ _ hp'
    have e2 := pushLevel_ge hLs hfl (q := N + j) (by rw [hN]; omega)
    omega
  rw [hK0, List.append_nil] at hK
  have hlenU : u.trailL.length = N := by rw [hK, List.length_take]; omega
  have eLv : u.lvl = t.lvl := by funext l; simp [lvl, b5.aLevel]
  have eFr : u.framesL = t.framesL.take L.toNat := by
    unfold framesL; rw [b5.frameT, U32Vec.view_shrink, List.drop_take, List.map_take]; simp
  have hpushLow : ∀ p, p < N → u.pushLevel p = t.pushLevel p := by
    intro p hp
    unfold pushLevel; rw [eFr]
    exact (countP_le_of_sorted t.framesL L.toNat p hLs.sorted hfl (by rw [hN]; exact hp)).symm
  have eB : u.binOf = t.binOf := by funext l; simp [binOf, isBinaryReason, abit, abits, b5.aBits]
  have eR : u.reasonOf = t.reasonOf := by funext l; simp [reasonOf, reasonIdx, b5.aReason]
  have hflg : Flg u = Flg t := flg_of_anaSide ba
  have hfdk : ∀ j ≤ L.toNat, u.frameDecision.get! j = t.frameDecision.get! j := by
    intro j hj
    rw [b5.frameD, U32Vec.get!_eq_view, U32Vec.get!_eq_view, U32Vec.view_shrink, getD_take _ _ _ _ (by omega)]
  have hBW : u.BinWatched = t.BinWatched := by
    funext a b; simp [BinWatched, entries, watchesOf, b5.watches]
  have hcl : u.clause = t.clause := anaSide_clause ba
  refine ⟨⟨b1, fun c hc => ?_, b5.unflushed.trans h.unfl, fun p l hpl => ?_, fun j hj1 hj2 => ?_,
    fun l hl hl0 hb hr => ?_, ?_, by rw [Flg.watching hflg]; exact h.watching,
    by rw [Flg.inconsistent hflg]; exact h.incons, h.imp.flg hflg,
    h.ll.congr (auxSide_ll bx) (by unfold refsL; rw [auxSide_arena bx]), b5.actInv (ukey_of_sides ba bx) h.act,
    h.cont.trans (IMono.cont (IMono.of b5.irrMono hflg) b1.core),
    h.x.congr (auxSide_arena bx) (xSide_watches bxs) (xSide_li bxs), by rw [anaSide_levels ba]; exact h.levelsEmpty, by rw [anaSide_shrinkable ba]; exact h.shrinkEmpty,
    h.cap.mono bz (Flg.vars hflg)⟩,
    ⟨b2, by rw [b3, hlenU], b5.arena, b5.watches, auxSide_marks bx, ba, b5.aBits, b5.aLevel, b5.aReason,
      b5.trueTo, b5.keep, hfdk, by rw [hlenU]; exact hK⟩⟩
  · -- root watch invariant
    have hc' : t.InDB c := (inDB_congr b5.watches b5.arena c).mp hc
    refine invSAt0_transport (h.r0 c hc') (fun w hfw _ hl0 => ?_) (fun x hx hx0 => ?_)
    · rw [eLv] at hl0
      exact ⟨b5.falseTo w hfw, not_mem_trail_of_lvl0 h.inv h.unfl hl0, hl0⟩
    · exact ⟨b5.keep x hx (by omega), by rw [eLv]; exact hx0⟩
  · -- level-sorted
    have hpN : p < N := by have := (List.getElem?_eq_some_iff.mp hpl).1; omega
    rw [hK, List.getElem?_take, ite_eq_left hpN] at hpl
    rw [eLv, hpushLow p hpN]; exact h.ord p l hpl
  · -- frame decisions
    rw [b2] at hj2
    rw [hfdk j hj2, eLv]
    obtain ⟨a1, a2⟩ := h.fd j hj1 (by have := UInt32.lt_iff_toNat_lt.mp hlt; omega)
    exact ⟨b5.keep _ a1 (by omega), a2⟩
  · -- decision reasons
    have ht := b5.trueTo l hl
    rw [eLv] at hl0 ⊢; rw [eB] at hb; rw [eR] at hr
    have hle : t.lvl l ≤ L.toNat := by
      have := b1.levelOK.trueLe l hl; rw [eLv, b2] at this; exact this
    rw [hfdk _ hle]; exact h.dr l ht hl0 hb hr
  · -- binary reasons
    intro l hl hl0 hb
    rw [hBW, eR]; rw [eLv] at hl0; rw [eB] at hb
    exact h.bok l (b5.trueTo l hl) hl0 hb

/-! ### Assuming a literal -/

/-- The fields of the state after assuming `lit` (relative to the state before). -/
structure AR (t u : Solver) (lit : Lit) : Prop where
  level : u.level = t.level + 1
  propagate : u.propagate = t.trailL.length
  trail : u.trailL = t.trailL ++ [lit]
  arena : u.arena = t.arena
  watches : u.watches = t.watches
  marks : u.marks = t.marks
  clause : u.clause = t.clause
  analyzed : u.analyzed = t.analyzed
  bits : BitsShrink u.asg t.asg
  isTrue : ∀ l, u.IsTrue l ↔ l = lit ∨ t.IsTrue l
  lvlOld : ∀ l, t.IsTrue l → u.lvl l = t.lvl l
  lvlLit : u.lvl lit = t.level.toNat + 1
  fdOld : ∀ j ≤ t.level.toNat, u.frameDecision.get! j = t.frameDecision.get! j
  fdNew : u.frameDecision.get! (t.level.toNat + 1) = lit
  outOfResources : u.outOfResources = t.outOfResources
  flg : Flg u = Flg t

theorem getD_append_left' {α : Type} (l m : List α) (j : Nat) (d : α) (hj : j < l.length) :
    (l ++ m).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

theorem getD_append_right' {α : Type} (l m : List α) (j : Nat) (d : α) (hj : l.length ≤ j) :
    (l ++ m).getD j d = m.getD (j - l.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hj]

theorem internalAssume_eq (t : Solver) (lit : Lit) (hk : t.level + 1 ≠ 0) :
    t.internalAssume lit = (({ t with level := t.level + 1 } : Solver).pushFrame lit).withAssign
      t.probing (t.level + 1) false lit DECISION_REASON := by
  show (({ t with level := t.level + 1 } : Solver).pushFrame lit).assign _ _ _ _ _ = _
  rw [assign_eq, ite_eq_right (by show ¬ ((t.level + 1 == 0) = true); simpa using hk)]; rfl

theorem VB.assume {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : VB Φ s0 t) (hp : t.propagate = t.trailL.length)
    {lit : Lit} (hx : t.ValidLit lit) (hun : ¬ t.IsTrue lit ∧ ¬ t.IsFalse lit)
    (hN : nvF t.flags t.asg (IDX lit).toNat = false) :
    VB Φ s0 (t.internalAssume lit) ∧ AR t (t.internalAssume lit) lit := by
  have hsmall := h.inv.level_small
  have hk0 : t.level + 1 ≠ 0 := by
    intro e; have := congrArg UInt32.toNat e; rw [UInt32.toNat_add] at this; simp at this; omega
  have hkN : (t.level + 1).toNat = t.level.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
  have hLs := h.inv.levelOK
  -- the generic decision step
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, _⟩ := pushAssign_spec (W := { t with level := t.level + 1 }) h.inv
    (Nat.zero_le _) h.r0 hp rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hx hun
    (({ t with level := t.level + 1 } : Solver).pushFrame lit).probing
  have hact : ActInv ((({ t with level := t.level + 1 } : Solver).pushFrame lit).assign
      (({ t with level := t.level + 1 } : Solver).pushFrame lit).probing ({ t with level := t.level + 1 } : Solver).level
      false lit DECISION_REASON) := by
    have hs1 : ActInv ({ t with level := t.level + 1 } : Solver) :=
      ActInv.of_key (s := t) (actKey_eq rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) rfl rfl) h.act
    have hP : ActInv (({ t with level := t.level + 1 } : Solver).pushFrame lit) :=
      ActInv.of_key (s := { t with level := t.level + 1 }) (actKey_eq rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl) rfl rfl) hs1
    exact hP.assign (core_congr (v := t) rfl rfl h.inv.core) hx hun hN _ _ _ _
  have e1 : t.internalAssume lit = (({ t with level := t.level + 1 } : Solver).pushFrame lit).assign
      (({ t with level := t.level + 1 } : Solver).pushFrame lit).probing ({ t with level := t.level + 1 } : Solver).level
      false lit DECISION_REASON := rfl
  have hz : SzMono (t.internalAssume lit) t := by
    rw [e1]
    exact (assign_sz _ _ _ _ _ _).trans (SzMono.trans (b := ({ t with level := t.level + 1 } : Solver))
      (by sz_rfl) (by sz_rfl))
  have hunfl : (t.internalAssume lit).asg.unflushed = t.asg.unflushed := by
    rw [e1]; exact solver_assign_unflushed _ _ _ _ _ _ hk0
  rw [← e1] at p1 p2 p3 p4 p5 p6 p7 p8 p9 hact
  have e2 := internalAssume_eq t lit hk0
  -- the facts of the assignment
  have hsz : (({ t with level := t.level + 1 } : Solver).pushFrame lit).Sizes := h.inv.core.sizes
  have hvx : (({ t with level := t.level + 1 } : Solver).pushFrame lit).ValidLit lit := hx
  have hrs : (({ t with level := t.level + 1 } : Solver).pushFrame lit).ReasonSizes := h.inv.rsizes
  have eT : ∀ l, (t.internalAssume lit).IsTrue l ↔ l = lit ∨ t.IsTrue l := by
    intro l; rw [e2, assign_isTrue hsz hvx]
    constructor
    · rintro (e | ⟨_, h'⟩); exact Or.inl e; exact Or.inr h'
    · rintro (e | h')
      · exact Or.inl e
      · refine Or.inr ⟨fun e => ?_, h'⟩
        subst e; have := (h.inv.core.valCons (NOT lit)).1.mp h'; rw [NOT_NOT] at this; exact hun.2 this
  have hidx : ∀ l, t.IsTrue l → IDX l ≠ IDX lit := by
    intro l hl e
    rcases (IDX_eq_iff l lit).mp e with e | e
    · subst e; exact hun.1 hl
    · subst e; have := (h.inv.core.valCons (NOT lit)).1.mp hl; rw [NOT_NOT] at this; exact hun.2 this
  have eL : ∀ l, t.IsTrue l → (t.internalAssume lit).lvl l = t.lvl l := by
    intro l hl; rw [e2, assign_lvl hsz hvx]; simp [hidx l hl]; rfl
  have eLit : (t.internalAssume lit).lvl lit = t.level.toNat + 1 := by
    rw [e2, assign_lvl hsz hvx]; simp [hkN]
  have eBo : ∀ l, t.IsTrue l → (t.internalAssume lit).binOf l = t.binOf l := by
    intro l hl; rw [e2, assign_binOf_ne l (hidx l hl)]; rfl
  have eRo : ∀ l, t.IsTrue l → (t.internalAssume lit).reasonOf l = t.reasonOf l := by
    intro l hl; rw [e2, assign_reasonOf_ne l (hidx l hl)]; rfl
  have eBl : (t.internalAssume lit).binOf lit = false := by rw [e2, assign_binOf_self hrs hvx hk0]
  have eRl : (t.internalAssume lit).reasonOf lit = DECISION_REASON := by rw [e2, assign_reasonOf_self hrs hvx hk0]
  have eTr : (t.internalAssume lit).trailL = t.trailL ++ [lit] := by rw [e2, assign_trailL]; rfl
  have hfsz : t.frameDecision.size = t.level.toNat + 1 := by
    rw [hLs.fsz]
    have := hLs.len; unfold framesL at this; simp at this; have := hLs.frames0; omega
  have eFD : (t.internalAssume lit).frameDecision = t.frameDecision.push lit := by rw [e2]; rfl
  have eFDo : ∀ j ≤ t.level.toNat, (t.internalAssume lit).frameDecision.get! j = t.frameDecision.get! j := by
    intro j hj
    rw [eFD, U32Vec.get!_eq_view, U32Vec.get!_eq_view, U32Vec.view_push, getD_append_left' _ _ _ _ (by simp; omega)]
  have eFDn : (t.internalAssume lit).frameDecision.get! (t.level.toNat + 1) = lit := by
    rw [eFD, U32Vec.get!_eq_view, U32Vec.view_push]
    rw [getD_append_right' _ _ _ _ (by simp; omega)]; simp [hfsz]
  have hT32 : t.asg.trail.size < 2 ^ 32 := by
    have := h.inv.trail_le; have := h.inv.ws.varsBound; rw [length_trailL] at *; omega
  have eFr : (t.internalAssume lit).framesL = t.framesL ++ [t.asg.trail.size] := by
    rw [e2]; exact framesL_pushFrame ({ t with level := t.level + 1 } : Solver) lit hLs.frames0 hT32
  have hBW : (t.internalAssume lit).BinWatched = t.BinWatched := by
    funext a b; rw [e2]; rfl
  refine ⟨⟨p1, p2, by rw [hunfl]; exact h.unfl, fun q l hq => ?_, fun j hj1 hj2 => ?_, fun l hl hl0 hb hr => ?_,
    fun l hl hl0 hb => ?_, by rw [Flg.watching p7]; exact h.watching, by rw [Flg.inconsistent p7]; exact h.incons,
    h.imp.flg p7, h.ll.congr (by rw [e2]; rfl) (by unfold refsL; rw [e2]; rfl), hact,
    h.cont.trans (IMono.cont (IMono.of p3 p7) p1.core),
    h.x.congr (s := t) (by rw [e2]; rfl) (by rw [e2]; rfl) (by rw [e2]; rfl),
    by rw [e2]; exact h.levelsEmpty, by rw [e2]; exact h.shrinkEmpty, h.cap.mono hz (Flg.vars p7)⟩,
    ⟨by rw [p5], by rw [p9, hp], eTr, by rw [e2]; rfl, by rw [e2]; rfl, by rw [e2]; rfl, by rw [p6], by rw [e2]; rfl,
      p4, eT, eL, eLit, eFDo, eFDn, by rw [e2]; rfl, p7⟩⟩
  · -- level-sorted
    rw [eTr] at hq
    unfold pushLevel; rw [eFr, List.countP_append]
    by_cases hqo : q < t.trailL.length
    · rw [List.getElem?_append_left hqo] at hq
      have hlt : t.IsTrue l := h.inv.core.trailTrue l (List.mem_of_getElem? hq)
      rw [eL l hlt, h.ord q l hq]
      have : q < t.asg.trail.size := by rw [← length_trailL]; exact hqo
      simp [pushLevel]; omega
    · rw [List.getElem?_append_right (by omega)] at hq
      have hq' : q = t.trailL.length := by
        have := (List.getElem?_eq_some_iff.mp hq).1; simp at this; omega
      subst hq'
      simp at hq; subst hq
      rw [eLit, List.countP_eq_length.mpr (fun f hf => by
        have := hLs.framesLt f hf; simp only [decide_eq_true_eq]; omega)]
      rw [hLs.len, length_trailL]; simp
  · -- frame decisions
    rw [p5, hkN] at hj2
    by_cases hj : j ≤ t.level.toNat
    · rw [eFDo j hj]
      obtain ⟨a1, a2⟩ := h.fd j hj1 hj
      exact ⟨(eT _).mpr (Or.inr a1), by rw [eL _ a1, a2]⟩
    · have hj' : j = t.level.toNat + 1 := by omega
      subst hj'
      rw [eFDn]; exact ⟨(eT _).mpr (Or.inl rfl), eLit⟩
  · -- decision reasons
    rcases (eT l).mp hl with rfl | hlt
    · rw [eLit, eFDn]
    · rw [eL l hlt] at hl0 ⊢; rw [eBo l hlt] at hb; rw [eRo l hlt] at hr
      have hle := hLs.trueLe l hlt
      rw [eFDo _ hle]; exact h.dr l hlt hl0 hb hr
  · -- binary reasons
    rcases (eT l).mp hl with rfl | hlt
    · rw [eBl] at hb; exact absurd hb (by simp)
    · rw [eL l hlt] at hl0; rw [eBo l hlt] at hb; rw [hBW, eRo l hlt]
      exact h.bok l hlt hl0 hb

/-! ### Propagating with the candidate ignored -/

/-- The fields of the state after probing propagation (relative to the state before). -/
structure PR (t u : Solver) (cand : Ref) (c : Option CRef) : Prop where
  level : u.level = t.level
  frameTrail : u.frameTrail = t.frameTrail
  frameDecision : u.frameDecision = t.frameDecision
  analyzed : u.analyzed = t.analyzed
  clause : u.clause = t.clause
  marks : u.marks = t.marks
  outOfResources : u.outOfResources = t.outOfResources
  flg : Flg u = Flg t
  bits : BitsShrink u.asg t.asg
  db : DBRel t u
  propGe : t.propagate ≤ u.propagate
  done : c = none → u.propagate = u.trailL.length
  conf : ∀ x, c = some x → ConflictOK u u x ∧ x ≠ .large cand
  trail : ∃ ext, u.trailL = t.trailL ++ ext
  top : ∀ l ∈ u.trailL.drop t.propagate, u.lvl l = t.level.toNat
  newL : ∀ l, u.IsTrue l → ¬ t.IsTrue l → t.level.toNat ≤ u.lvl l
  newNR : ∀ l, u.IsTrue l → ¬ t.IsTrue l → u.binOf l = false → u.reasonOf l ≠ cand
  oldR : ∀ l, t.IsTrue l → u.binOf l = t.binOf l ∧ u.reasonOf l = t.reasonOf l
  /-- the one-watch property of a live clause other than the candidate: at the end without
    conflict, at a position not before the propagation pointer otherwise -/
  ow : ∀ r, t.LiveRef r → r ≠ cand → t.OWC t.propagate (t.clauseL r) →
    ∃ q, t.propagate ≤ q ∧ (c = none → q = u.trailL.length) ∧ u.OWC q (u.clauseL r)

theorem VB.top {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : VB Φ s0 t) :
    ∀ l ∈ t.trailL.drop t.propagate, t.lvl l = t.level.toNat := by
  intro l hl
  obtain ⟨j, hj, hjl⟩ := List.mem_iff_getElem.mp hl
  have hp : t.trailL[t.propagate + j]? = some l := by
    rw [← List.getElem?_drop, List.getElem?_eq_getElem hj, hjl]
  rw [h.ord _ _ hp]
  exact h.inv.levelOK.pushLevel_cur (by omega)

theorem VB.propagate {Φ : (Nat → Bool) → Prop} {s0 t : Solver} (h : VB Φ s0 t) (cand : Ref) (hl : t.level ≠ 0) :
    VB Φ s0 (t.probingPropagateG (some cand) true).1 ∧
    PR t (t.probingPropagateG (some cand) true).1 cand (t.probingPropagateG (some cand) true).2 := by
  have P := probingPropI_spec (Φ := Φ) cand h.inv h.r0 h.unfl h.bok hl h.top
  generalize hR : t.probingPropagateG (some cand) true = R at P ⊢
  obtain ⟨u, c⟩ := R
  simp only at P ⊢
  have hLs := h.inv.levelOK
  have eFr : u.framesL = t.framesL := by unfold framesL; rw [P.frameTrail]
  have ePush : ∀ q, u.pushLevel q = t.pushLevel q := by intro q; unfold pushLevel; rw [eFr]
  obtain ⟨ext, hext⟩ := P.trail
  refine ⟨⟨P.inv, P.r0, P.unfl, fun q l hq => ?_, fun j hj1 hj2 => ?_, fun l hl1 hl0 hb hr => ?_, P.bok,
    by rw [Flg.watching P.flg]; exact h.watching, by rw [Flg.inconsistent P.flg]; exact h.incons, h.imp.flg P.flg,
    h.ll.congr P.ll (by have := P.db.refs; unfold refsL at this; exact this),
    h.act.of_step P.act (by rw [Flg.vars P.flg]) P.db (Flg.extend P.flg) (Flg.importLit P.flg) (Flg.importBits P.flg),
    h.cont.trans (IMono.cont (IMono.of P.db.irrMono P.flg) P.inv.core),
    h.x.of_dbrel P.db (by have := probingPropagate_lkey t (some cand) true; rw [hR] at this; exact this),
    by rw [P.levels]; exact h.levelsEmpty, by rw [P.shrinkable]; exact h.shrinkEmpty, h.cap.mono P.sz (Flg.vars P.flg)⟩,
    ⟨P.level, P.frameTrail, P.frameDecision, P.analyzed, P.clause, P.marks, P.outOfResources, P.flg, P.bits, P.db,
      P.propGe, P.done, P.conf, ⟨ext, hext⟩, P.top, P.newL, P.newNR, P.oldR, P.ow⟩⟩
  · -- level-sorted
    rw [ePush]
    by_cases hqo : q < t.trailL.length
    · rw [hext, List.getElem?_append_left hqo] at hq
      have hlt : t.IsTrue l := h.inv.core.trailTrue l (List.mem_of_getElem? hq)
      rw [(P.db.persist l hlt).2]; exact h.ord q l hq
    · have hq' : u.trailL[q]? = some l := hq
      have hmem : l ∈ u.trailL.drop t.propagate := by
        obtain ⟨hq1, hq2⟩ := List.getElem?_eq_some_iff.mp hq'
        rw [List.mem_iff_getElem]
        have := hLs.propLe
        refine ⟨q - t.propagate, by simp; omega, ?_⟩
        rw [List.getElem_drop]; rw [← hq2]; congr 1; have := hLs.propLe; omega
      rw [P.top l hmem]
      have h1 : t.propagate ≤ t.trailL.length := hLs.propLe
      have h2 : t.propagate ≤ q := by omega
      exact (hLs.pushLevel_cur h2).symm
  · -- frame decisions
    rw [P.level] at hj2
    rw [P.frameDecision]
    obtain ⟨a1, a2⟩ := h.fd j hj1 hj2
    exact ⟨(P.db.persist _ a1).1, by rw [(P.db.persist _ a1).2, a2]⟩
  · -- decision reasons
    by_cases hlt : t.IsTrue l
    · obtain ⟨o1, o2⟩ := P.oldR l hlt
      rw [(P.db.persist l hlt).2] at hl0 ⊢; rw [o1] at hb; rw [o2] at hr
      rw [P.frameDecision]; exact h.dr l hlt hl0 hb hr
    · exfalso
      rcases P.newR l hl1 hlt with e | ⟨_, e⟩
      · rw [e] at hb; exact absurd hb (by simp)
      · exact ref_ne_decision h.inv e hr

end Solver
end LeanKissat
