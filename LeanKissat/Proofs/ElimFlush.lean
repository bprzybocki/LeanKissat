import LeanKissat.Proofs.ElimProp
import LeanKissat.Proofs.ElimG

/-!
# Flushing the units in dense mode

`kissat_flush_units_while_connected` (eliminate.c) propagates the units and removes the
occurrences of the satisfied clauses from the watch lists of the units (`flushUnits_spec`).
-/

namespace LeanKissat
namespace Solver

/-! ### Changing the occurrences -/

section Watches
variable {Φ : (Nat → Bool) → Prop}

theorem dsh_watches (t : Solver) (W : Array WVec) (hb : W.map binOnly = t.watches.map binOnly) :
    dsh { t with watches := W } = dsh t := by
  show ({ t with arena := gAll t.arena, watches := W.map binOnly, watching := true, marks := zm t.marks } : Solver) = _
  rw [hb]; rfl

theorem bv_watches (t : Solver) (W : Array WVec) (hb : W.map binOnly = t.watches.map binOnly) :
    bv { t with watches := W } = bv t := by
  show ({ t with watches := W.map binOnly } : Solver) = _
  rw [hb]; rfl

/-- New watch lists with the same binary watches keep the invariant of dense mode, given the facts
  on their occurrences. -/
theorem DI.setWatches {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} {sb : Bool} (h : DI Φ S P conn t sb)
    (W : Array WVec)
    (hb : W.map binOnly = t.watches.map binOnly)
    (hocc : ∀ (l : Lit), l.toNat < 2 * t.vars.toNat →
      ∀ w ∈ (({ t with watches := W } : Solver).watchesOf l).data.toList, watchIsBinary w = false →
        watchRef w ∈ t.refsL ∧ t.arena.redundant (watchRef w) = false ∧
        (t.arena.garbage (watchRef w) = false → l ∈ t.clauseL (watchRef w)))
    (hiw : ∀ (l : Lit), 2 * t.vars.toNat ≤ l.toNat → (({ t with watches := W } : Solver).watchesOf l).data.toList = [])
    (hconn : conn = true → ∀ r, t.LiveRef r → t.arena.redundant r = false → ∀ x ∈ t.clauseL r,
      largeWatch r ∈ (({ t with watches := W } : Solver).watchesOf x).data.toList) :
    DI Φ S P conn { t with watches := W } :=
  ⟨by rw [dsh_watches t W hb]; exact h.shd, h.lay, h.level, h.incons, h.dense, h.p0, h.pconn, hocc, hiw, h.live,
    h.db, h.act, h.ract, hconn, h.good, h.red, by rw [bv_watches t W hb]; exact h.cov, h.li, h.fr, h.taut,
    fun a b hab => h.btaut a b ((dsh_bin t a b).mp (by
      rw [← dsh_watches t W hb]; exact (dsh_bin _ a b).mpr hab)), h.rclr⟩

theorem mcg_garbage_mono {t : Solver} (hlay : t.arena.Layout) {r : Ref} (hr : r ∈ t.refsL) {x : Ref}
    (hx : x ∈ t.refsL) (hg : t.arena.garbage x = true ∨ x = r) :
    (t.markClauseAsGarbage r).arena.garbage x = true := by
  obtain ⟨-, m2, -, -⟩ := markClauseAsGarbage_lf t r
  obtain ⟨G, hgr, hother⟩ := setGarbage_gset hlay hr
  rw [m2]
  by_cases e : x = r
  · rw [e]; exact hgr
  · rw [garbage_of_word0 (hother x hx e)]; exact hg.resolve_right e

theorem SchedOnly.fields {t' t : Solver} (h : SchedOnly t' t) :
    t'.arena = t.arena ∧ t'.watches = t.watches ∧ t'.asg = t.asg ∧ t'.vars = t.vars ∧ t'.propagate = t.propagate := by
  obtain ⟨hp, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A list index of a member of a watch list. -/
theorem wvec_index {ws : WVec} {w : UInt32} (hw : w ∈ ws.data.toList) : ∃ k, ∃ hk : k < ws.size, ws[k] = w := by
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem hw
  have hk' : k < ws.data.size := by simpa using hk
  refine ⟨k, hk', ?_⟩
  rw [← e]
  show ws.data[k] = _
  simp

theorem wvec_mem {ws : WVec} {k : Nat} (hk : k < ws.size) : ws[k] ∈ ws.data.toList := by
  rw [Array.mem_toList_iff]; exact Array.getElem_mem (xs := ws.data) hk

end Watches

/-! ### The watches of a unit -/

section Unit
variable {Φ : (Nat → Bool) → Prop}

/-- The outcome of the watch loop of a unit. -/
structure UFOut (Φ : (Nat → Bool) → Prop) (S : Solver → Prop) (P : Nat) (conn : Bool) (ws : WVec) (s : Solver)
    (r : Array UInt32 × Solver) : Prop where
  di : DI Φ S P conn r.2
  watches : r.2.watches = s.watches
  asg : r.2.asg = s.asg
  vars : r.2.vars = s.vars
  prop : r.2.propagate = s.propagate
  out : r.1.toList = ws.data.toList.filter watchIsBinary
  garb : ∀ k (hk : k < ws.size), watchIsBinary ws[k] = false → r.2.arena.garbage (watchRef ws[k]) = true

theorem filter_take_succ (L : List UInt32) {p : Nat} (hp : p < L.length) :
    (L.take (p + 1)).filter watchIsBinary = (L.take p).filter watchIsBinary ++ [L[p]].filter watchIsBinary := by
  rw [List.take_add_one, List.getElem?_eq_getElem hp, Option.toList_some, List.filter_append]

theorem flushUnitWatches_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {unit : Lit} {ws : WVec} :
    ∀ m p (out : Array UInt32) (s : Solver), ws.size - p = m → DI Φ S P conn s → s.watchesOf unit = ws →
      s.IsTrue unit → out.toList = (ws.data.toList.take p).filter watchIsBinary →
      (∀ k (hk : k < ws.size), k < p → watchIsBinary ws[k] = false → s.arena.garbage (watchRef ws[k]) = true) →
      UFOut Φ S P conn ws s (flushUnitWatches unit ws p out s) := by
  intro m
  induction m with
  | zero =>
    intro p out s hm D hws ht hout hg
    rw [flushUnitWatches, dite_eq_right (by omega)]
    refine ⟨D, rfl, rfl, rfl, rfl, ?_, fun k hk hb => hg k hk (by omega) hb⟩
    rw [hout, List.take_of_length_le (by rw [Array.length_toList]; show ws.size ≤ p; omega)]
  | succ m ih =>
    intro p out s hm D hws ht hout hg
    have hp : p < ws.size := by omega
    have hpl : p < ws.data.toList.length := by rw [Array.length_toList]; exact hp
    have hget : ws.data.toList[p] = ws[p] := by simp; rfl
    have hmem : ws[p] ∈ (s.watchesOf unit).data.toList := by rw [hws]; exact wvec_mem hp
    rw [flushUnitWatches, dite_eq_left hp]
    dsimp only
    have next : ∀ out' s1, DI Φ S P conn s1 → s1.watches = s.watches → s1.asg = s.asg → s1.vars = s.vars →
        s1.propagate = s.propagate → out'.toList = (ws.data.toList.take (p + 1)).filter watchIsBinary →
        (∀ k (hk : k < ws.size), k < p + 1 → watchIsBinary ws[k] = false → s1.arena.garbage (watchRef ws[k]) = true) →
        UFOut Φ S P conn ws s (flushUnitWatches unit ws (p + 1) out' s1) := by
      intro out' s1 D1 h1 h2 h3 h4 h5 h6
      have R := ih (p + 1) out' s1 (by omega) D1 (by unfold watchesOf; rw [h1]; exact hws)
        (by unfold IsTrue; rw [h2]; exact ht) h5 h6
      exact ⟨R.di, R.watches.trans h1, R.asg.trans h2, R.vars.trans h3, R.prop.trans h4, R.out, R.garb⟩
    split
    · rename_i hb
      have hS : SchedOnly (if s.value (watchLit ws[p]) == 0 then s.updateAfterRemovingVariable (IDX (watchLit ws[p]))
          else s) s := by
        split
        · exact updateAfterRemovingVariable_sched s _
        · exact SchedOnly.refl s
      obtain ⟨a1, a2, a3, a4, a5⟩ := hS.fields
      apply next _ _ (D.sched hS) a2 a3 a4 a5
      · rw [Array.toList_push, hout, filter_take_succ _ hpl, hget]
        congr 1
        exact (List.filter_eq_self.mpr (fun x hx => by simp at hx; rw [hx]; exact hb)).symm
      · intro k hk hkp hb'
        rw [a1]
        by_cases e : k = p
        · subst e; rw [hb] at hb'; simp at hb'
        · exact hg k hk (by omega) hb'
    · rename_i hb
      have hb' : watchIsBinary ws[p] = false := Bool.eq_false_iff.mpr hb
      have hout' : out.toList = (ws.data.toList.take (p + 1)).filter watchIsBinary := by
        rw [hout, filter_take_succ _ hpl, hget]
        have : [ws[p]].filter watchIsBinary = [] :=
          List.filter_eq_nil_iff.mpr (fun x hx => by simp at hx; rw [hx, hb']; simp)
        rw [this, List.append_nil]
      have hnb : unit.toNat < 2 * s.vars.toNat := by
        rcases Nat.lt_or_ge unit.toNat (2 * s.vars.toNat) with hcon | hcon
        · exact hcon
        exfalso
        have h0 := D.hiw unit hcon
        rw [h0] at hmem; simp at hmem
      obtain ⟨o1, o2, o3⟩ := D.occ unit hnb ws[p] hmem hb'
      split
      · rename_i hgf
        have hg' : s.arena.garbage (watchRef ws[p]) = false := by
          revert hgf; cases s.arena.garbage (watchRef ws[p]) <;> simp
        have hr : s.LiveRef (watchRef ws[p]) := ⟨o1, hg'⟩
        have D1 := D.garbageSat hr.1 ⟨unit, o3 hg', ht⟩
        have hS := updateAfterRemovingClause_sched (s.markClauseAsGarbage (watchRef ws[p])) (watchRef ws[p]) unit
        obtain ⟨a1, a2, a3, a4, a5⟩ := hS.fields
        obtain ⟨-, -, m3, -⟩ := markClauseAsGarbage_lf s (watchRef ws[p])
        apply next _ _ (D1.sched hS) (a2.trans m3) (a3.trans (mcg_asg s _)) (a4.trans (mcg_vars s _))
          (a5.trans (mcg_prop' s _)) hout'
        intro k hk hkp hbk
        show (s.markClauseAsGarbage (watchRef ws[p]) |>.updateAfterRemovingClause (watchRef ws[p]) unit).arena.garbage _ = _
        rw [a1]
        have hk' : watchRef ws[k] ∈ s.refsL :=
          (D.occ unit hnb ws[k] (by rw [hws]; exact wvec_mem hk) hbk).1
        apply mcg_garbage_mono D.lay o1 hk'
        by_cases e : k = p
        · subst e; exact Or.inr rfl
        · exact Or.inl (hg k hk (by omega) hbk)
      · rename_i hgf
        have hg' : s.arena.garbage (watchRef ws[p]) = true := by
          revert hgf; cases s.arena.garbage (watchRef ws[p]) <;> simp
        apply next _ _ D rfl rfl rfl rfl hout'
        intro k hk hkp hbk
        by_cases e : k = p
        · subst e; exact hg'
        · exact hg k hk (by omega) hbk

end Unit

/-! ### The units -/

section Loop
variable {Φ : (Nat → Bool) → Prop}

theorem binOnly_eq_of (ws : WVec) (out : Array UInt32) (h : out.toList = ws.data.toList.filter watchIsBinary) :
    binOnly ⟨out⟩ = binOnly ws := by
  unfold binOnly
  congr 1
  apply Array.ext'
  simp only [Array.toList_filter, h, List.filter_filter, Bool.and_self]

theorem map_binOnly_modify (W : Array WVec) (j : Nat) (f : WVec → WVec) (hf : ∀ v, j < W.size → v = W[j]! →
    binOnly (f v) = binOnly v) : (W.modify j f).map binOnly = W.map binOnly := by
  apply Array.ext (by simp)
  intro k h1 h2
  rw [Array.getElem_map, Array.getElem_map, Array.getElem_modify]
  split
  · rename_i e
    subst e
    have hk : j < W.size := by simpa using h2
    exact hf _ hk (by rw [getElem!_pos W j hk])
  · rfl

/-- Removing the occurrences of a unit whose clauses are all garbage. -/
theorem DI.dropUnit {S : Solver → Prop} {P : Nat} {conn : Bool} {t : Solver} (h : DI Φ S P conn t) {unit : Lit}
    (hu : unit.toNat < 2 * t.vars.toNat) (out : Array UInt32)
    (hout : out.toList = (t.watchesOf unit).data.toList.filter watchIsBinary)
    (hg : ∀ w ∈ (t.watchesOf unit).data.toList, watchIsBinary w = false → t.arena.garbage (watchRef w) = true) :
    DI Φ S P conn (t.modifyWatches unit (fun _ => ⟨out⟩)) := by
  have hW : 2 * t.vars.toNat ≤ t.watches.size := by
    have := h.shd.inv.ws.watchesSize
    simpa [dsh] using this
  have hlt : unit.toNat < t.watches.size := by omega
  have hmod := modifyWatches_watchesOf t unit (fun _ => ⟨out⟩) hlt
  have hbin : ∀ w ∈ (⟨out⟩ : WVec).data.toList, watchIsBinary w = true := by
    intro w hw
    have : w ∈ out.toList := hw
    rw [hout] at this
    exact (List.mem_filter.mp this).2
  apply h.setWatches
  · apply map_binOnly_modify
    intro v _ hv
    have : v = t.watchesOf unit := hv
    rw [this]; exact binOnly_eq_of _ out hout
  · intro l hl w hw hb
    have hw' : w ∈ ((t.modifyWatches unit (fun _ => ⟨out⟩)).watchesOf l).data.toList := hw
    rw [hmod l] at hw'
    split at hw'
    · rw [hbin w hw'] at hb; simp at hb
    · exact h.occ l hl w hw' hb
  · intro l hl
    have e : l ≠ unit := by intro e; rw [e] at hl; omega
    show ((t.modifyWatches unit (fun _ => ⟨out⟩)).watchesOf l).data.toList = []
    rw [hmod l, ite_eq_right e]; exact h.hiw l hl
  · intro hc r hr hred x hx
    show largeWatch r ∈ ((t.modifyWatches unit (fun _ => ⟨out⟩)).watchesOf x).data.toList
    rw [hmod x]
    split
    · rename_i e
      exfalso
      have hm := h.conn hc r hr hred x hx
      rw [e] at hm
      have := hg _ hm (largeWatch_not_binary r)
      rw [watchRef_largeWatch r (ref_lt_of_mem h.lay hr.1), hr.2] at this
      simp at this
    · exact h.conn hc r hr hred x hx

theorem flushUnitsLoop_spec {S : Solver → Prop} {P : Nat} {conn : Bool} (e : Nat) :
    ∀ m i (s : Solver), e - i = m → DI Φ S P conn s → e ≤ s.asg.trail.size →
      DI Φ S P conn (flushUnitsLoop e i s) ∧ (flushUnitsLoop e i s).asg = s.asg ∧
      (flushUnitsLoop e i s).vars = s.vars ∧ (flushUnitsLoop e i s).propagate = s.propagate := by
  intro m
  induction m with
  | zero =>
    intro i s hm D he
    rw [flushUnitsLoop, ite_eq_right (by omega)]
    exact ⟨D, rfl, rfl, rfl⟩
  | succ m ih =>
    intro i s hm D he
    have hi : i < e := by omega
    rw [flushUnitsLoop, ite_eq_left hi]
    dsimp only
    have hn := trail_get!_some s (show i < s.asg.trail.size by omega)
    have ht : s.IsTrue (s.asg.trail.get! i) := D.core.trailTrue _ (List.mem_of_getElem? hn)
    split
    · exact ih (i + 1) s (by omega) D he
    rename_i hz
    have R := flushUnitWatches_spec (Φ := Φ) (S := S) (P := P) (conn := conn) (unit := s.asg.trail.get! i)
      (ws := s.watchesOf (s.asg.trail.get! i)) _ 0 #[] s rfl D rfl ht (by simp)
      (fun _ _ hk => absurd hk (by omega))
    generalize flushUnitWatches (s.asg.trail.get! i) (s.watchesOf (s.asg.trail.get! i)) 0 #[] s = r at R ⊢
    obtain ⟨out, s1⟩ := r
    have hws1 : s1.watchesOf (s.asg.trail.get! i) = s.watchesOf (s.asg.trail.get! i) := by
      unfold watchesOf; rw [R.watches]
    have next : ∀ s2, DI Φ S P conn s2 → s2.asg = s.asg → s2.vars = s.vars → s2.propagate = s.propagate →
        DI Φ S P conn (flushUnitsLoop e (i + 1) s2) ∧ (flushUnitsLoop e (i + 1) s2).asg = s.asg ∧
        (flushUnitsLoop e (i + 1) s2).vars = s.vars ∧ (flushUnitsLoop e (i + 1) s2).propagate = s.propagate := by
      intro s2 D2 h1 h2 h3
      obtain ⟨a, b, c, d⟩ := ih (i + 1) s2 (by omega) D2 (by rw [h1]; exact he)
      exact ⟨a, b.trans h1, c.trans h2, d.trans h3⟩
    split
    · exact next s1 R.di R.asg R.vars R.prop
    · have hu : (s.asg.trail.get! i).toNat < 2 * s1.vars.toNat := by
        rcases Nat.lt_or_ge (s.asg.trail.get! i).toNat (2 * s.vars.toNat) with hcon | hcon
        · rw [R.vars]; exact hcon
        exfalso
        have h0 := D.hiw _ hcon
        apply hz
        have : (s.watchesOf (s.asg.trail.get! i)).data.size = 0 := by
          rw [← Array.length_toList, h0]; rfl
        simp only [beq_iff_eq]; exact this
      have D2 := R.di.dropUnit hu out (by rw [hws1]; exact R.out) (fun w hw hb => by
        rw [hws1] at hw
        obtain ⟨k, hk, rfl⟩ := wvec_index hw
        exact R.garb k hk hb)
      exact next _ D2 R.asg R.vars R.prop

end Loop

/-! ### `kissat_flush_units_while_connected` -/

section Flush
variable {Φ : (Nat → Bool) → Prop}

theorem flushUnits_spec {S : Solver → Prop} {P : Nat} {conn : Bool} {s : Solver} (D : DI Φ S P conn s) :
    (s.flushUnitsWhileConnectedG.inconsistent = false →
      (∃ P', DI Φ S P' conn s.flushUnitsWhileConnectedG ∧ (conn = false → P' = P)) ∧
      s.flushUnitsWhileConnectedG.propagate = s.flushUnitsWhileConnectedG.trailL.length ∧
      ∃ L, s.flushUnitsWhileConnectedG.trailL = s.trailL ++ L) ∧
    (s.flushUnitsWhileConnectedG.inconsistent = true → ¬ ∃ β, Φ β) := by
  unfold flushUnitsWhileConnectedG
  dsimp only
  split
  · rename_i hz
    have hpl : s.propagate ≤ s.trailL.length := D.shd.inv.levelOK.propLe
    have hz' : s.asg.trail.size - s.propagate = 0 := by simpa using hz
    rw [trailL_length] at hpl
    refine ⟨fun _ => ⟨⟨P, D, fun _ => rfl⟩, by rw [trailL_length]; omega, ⟨[], by simp⟩⟩, fun h => ?_⟩
    rw [D.incons] at h; simp at h
  · have DP := densePropagate_spec D
    generalize s.densePropagateG = r at DP ⊢
    obtain ⟨res, s1⟩ := r
    cases res <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    · obtain ⟨hb, hi⟩ := DP.2 rfl
      refine ⟨fun h => ?_, fun _ => hb⟩
      rw [show (false, s1).2 = s1 from rfl] at hi
      rw [hi] at h; simp at h
    · obtain ⟨⟨P', D1, hP'⟩, hprop, ⟨L, hL⟩⟩ := DP.1 rfl
      obtain ⟨R1, R2, -, R4⟩ := flushUnitsLoop_spec (Φ := Φ) s1.asg.trail.size _ s.propagate s1 rfl D1 (Nat.le_refl _)
      have hT : (flushUnitsLoop s1.asg.trail.size s.propagate s1).trailL = s1.trailL := by unfold trailL; rw [R2]
      refine ⟨fun _ => ⟨⟨P', R1, hP'⟩, ?_, ⟨L, by rw [hT]; exact hL⟩⟩, fun h => ?_⟩
      · rw [R4, hT]; exact hprop
      · rw [R1.incons] at h; simp at h

end Flush

end Solver
end LeanKissat
