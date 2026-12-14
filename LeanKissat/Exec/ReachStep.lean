import LeanKissat.Exec.ReachImp

/-!
# Importing a literal from any reachable state

`GStr s`: the structural facts on the base state of the literal phase. Unlike `ImpStruct N`, the
array capacity is relative to the solver's own `size`, so external variables beyond any reserved
bound can be imported: `kissat_enlarge_variables` then grows the arrays (`growS`).
-/

namespace LeanKissat
namespace Solver
open Std.Sat

/-- The per-variable arrays cover `size` variables, and the heap capacity is at most `size`. -/
structure CapG (s : Solver) : Prop where
  values : 2 * s.size.toNat ≤ s.asg.values.size
  aLevel : s.size.toNat ≤ s.asg.aLevel.size
  aReason : s.size.toNat ≤ s.asg.aReason.size
  aBits : s.size.toNat ≤ s.asg.aBits.size
  watches : 2 * s.size.toNat ≤ s.watches.size
  marks : 2 * s.size.toNat ≤ s.marks.size
  flags : s.size.toNat ≤ s.flags.size
  qprev : s.size.toNat ≤ s.queue.prev.size
  qnext : s.size.toNat ≤ s.queue.next.size
  hpos : s.size.toNat ≤ s.scores.pos.size
  heap : HK s ≤ s.size.toNat

theorem CapG.mono {s t : Solver} (h : CapG s) (m : SzMono t s) (hk : HK t = HK s) : CapG t := by
  have e := m.size
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [e]
  · exact Nat.le_trans h.values m.values
  · exact Nat.le_trans h.aLevel m.aLevel
  · exact Nat.le_trans h.aReason m.aReason
  · exact Nat.le_trans h.aBits m.aBits
  · exact Nat.le_trans h.watches m.watches
  · exact Nat.le_trans h.marks m.marks
  · exact Nat.le_trans h.flags m.flags
  · exact Nat.le_trans h.qprev m.qprev
  · exact Nat.le_trans h.qnext m.qnext
  · exact Nat.le_trans h.hpos m.hpos
  · rw [hk]; exact h.heap

/-- The structural facts on the base state of the literal phase. -/
structure GStr (s : Solver) : Prop where
  cap : CapG s
  vle : s.vars.toNat ≤ s.size.toNat
  imp : ImportOKS s
  bsize : s.importBits.size = s.importLit.size
  range : ∀ e, s.Imported e → 1 ≤ e ∧ e ≤ 2 ^ 30 - 1
  bits : ∀ e, ¬ s.Imported e → s.importBits.get! e = 0
  count : s.vars.toNat = s.nImp (2 ^ 30 - 1)

theorem GStr.vars_le {s : Solver} (h : GStr s) : s.vars.toNat ≤ 2 ^ 30 - 1 := by
  have := countP_disj_le s.impB (fun w => w == 0) (fun w ⟨h1, h2⟩ => by
    simp at h2; subst h2; have := (h.range 0 ((impB_iff s 0).mp h1)).1; omega) (2 ^ 30 - 1 + 1)
  have := countP_zero_pos (2 ^ 30 - 1)
  rw [h.count]; unfold nImp; omega

theorem GStr.room {s : Solver} (h : GStr s) {e : Nat} (he1 : 1 ≤ e) (he2 : e ≤ 2 ^ 30 - 1)
    (hni : ¬ s.Imported e) : s.vars.toNat + 1 ≤ 2 ^ 30 - 1 := by
  have := countP_disj_lt s.impB (fun w => w == 0) (fun w ⟨h1, h2⟩ => by
    simp at h2; subst h2; have := (h.range 0 ((impB_iff s 0).mp h1)).1; omega) e
    (by cases e' : s.impB e
        · rfl
        · exact absurd ((impB_iff s e).mp e') hni) (by simp; omega) (2 ^ 30 - 1 + 1) (by omega)
  have := countP_zero_pos (2 ^ 30 - 1)
  rw [h.count]; unfold nImp; omega

theorem GStr.noElim {s : Solver} (hs : GStr s) (e : Nat) : ¬ s.ElimImp e := by
  intro h
  have := hs.bits e (fun hi => h.2 hi.2)
  have h1 := h.1
  rw [this] at h1; exact h1 rfl

theorem GStr.as {s : Solver} (h : GStr s) : AS s :=
  ⟨Nat.le_trans h.vle h.cap.flags, h.noElim, by have := h.vars_le; omega⟩

theorem GStr.marksSize {s : Solver} (h : GStr s) : 2 * s.vars.toNat ≤ s.marks.size := by
  have := h.vle; have := h.cap.marks; omega

/-- Facts that only depend on the import maps, `vars` and `options` move along `Flg`. -/
theorem GStr.of_flg {s t : Solver} (hs : GStr s) (hf : Flg t = Flg s) (m : SzMono t s) (hk : HK t = HK s) : GStr t := by
  have e1 := Flg.importLit hf
  have e2 := Flg.importBits hf
  have e3 := Flg.vars hf
  have hI : ∀ e, t.Imported e ↔ s.Imported e := by intro e; unfold Imported; rw [e2]
  have hB : t.impB = s.impB := by funext e; unfold impB; rw [e2]
  exact ⟨hs.cap.mono m hk, by rw [e3, m.size]; exact hs.vle, hs.imp.congr e1 e2 e3, by rw [e1, e2]; exact hs.bsize,
    fun e he => hs.range e ((hI e).mp he), fun e he => by rw [e2]; exact hs.bits e (fun h => he ((hI e).mpr h)),
    by unfold nImp; rw [e3, hB]; exact hs.count⟩

theorem newVar_noElimG {base : Solver} (hNE : ∀ j, ¬ base.ElimImp j) (e : Nat) (ST : Counters) (EM : U32Vec)
    (j : Nat) : ¬ (newVar base (newIL base e) (newIB base e) ST EM).ElimImp j := by
  intro h
  unfold ElimImp at h
  have hb : (newVar base (newIL base e) (newIB base e) ST EM).importBits.get! j = (newIB base e).get! j := rfl
  rw [hb, newIB_get] at h
  by_cases hj : j = e
  · rw [ite_eq_left hj] at h; exact h.2 (by decide)
  · rw [ite_eq_right hj] at h
    split at h
    · exact hNE j h
    · exact h.1 (by decide)

theorem newVar_extSG {base : Solver} (hNE : ∀ j, ¬ base.ElimImp j) (hIMP : ImportOKS base)
    (hBS : base.importBits.size = base.importLit.size) (hx : ExtS base) (e : Nat) (ST : Counters)
    (EM : U32Vec) (hni : ¬ base.Imported e) (hsm : base.vars.toNat + 1 < 2 ^ 31)
    (hEI : ∀ v < (newVar base (newIL base e) (newIB base e) ST EM).vars.toNat,
      ∀ w < (newVar base (newIL base e) (newIB base e) ST EM).vars.toNat, EM.get! v = EM.get! w → v = w) :
    ExtS (newVar base (newIL base e) (newIB base e) ST EM) := by
  have hne := newVar_noElimG hNE e ST EM
  have hok := importOKS_newVar e ST EM hIMP hBS hni hsm
  have himpb : ∀ j, base.ImpBit j → j ≠ e ∧ (newVar base (newIL base e) (newIB base e) ST EM).ImpBit j := by
    intro j hj
    have hI : base.Imported j := ⟨hj, Classical.byContradiction fun hc => hNE j ⟨hj, hc⟩⟩
    have hje : j ≠ e := fun h => hni (h ▸ hI)
    refine ⟨hje, ?_⟩
    unfold ImpBit at *
    have hb : (newVar base (newIL base e) (newIB base e) ST EM).importBits.get! j = (newIB base e).get! j := rfl
    rw [hb, newIB_get, ite_eq_right hje]
    split
    · exact hj
    · rename_i hsz; rw [ByteArray.get!_oob _ _ (by omega)] at hj; exact absurd rfl hj
  refine ⟨fun j hj => ?_, fun x hx' => ?_, fun x hx' hb => absurd (hx.wit x hx' hb) (hNE _), fun j hj => absurd hj (hne j),
    fun j _ hj _ _ => absurd hj (hne j), fun i hi => ?_, fun j hj => absurd hj (hne j), hEI,
    by show (newIB base e).size = (newIL base e).size; unfold newIB newIL; simp [growU32_size, growBytes_size, hBS]⟩
  rotate_right
  · obtain ⟨j, hj, -⟩ := hx.surj i hi; exact absurd hj (hNE j)
  · have hI : (newVar base (newIL base e) (newIB base e) ST EM).Imported j :=
      ⟨hj, Classical.byContradiction fun hc => hne j ⟨hj, hc⟩⟩
    exact (hok.1 j hI).1
  · obtain ⟨a, b⟩ := hx.lits x hx'
    exact ⟨a, (himpb _ b).2⟩

theorem newVar_extActG {base : Solver} (hNE : ∀ j, ¬ base.ElimImp j) (hIMP : ImportOKS base) (hx : ExtS base)
    (ha : ExtAct base)
    (e : Nat) (ST : Counters) (EM : U32Vec) (hni : ¬ base.Imported e) :
    ExtAct (newVar base (newIL base e) (newIB base e) ST EM) := by
  intro x hx' hi hlt
  have hb := (hx.lits x hx').2
  have hI : base.Imported x.lit.natAbs := ⟨hb, Classical.byContradiction fun hc => hNE _ ⟨hb, hc⟩⟩
  have hne : x.lit.natAbs ≠ e := fun h => hni (h ▸ hI)
  have hsz : x.lit.natAbs < base.importLit.size := (hIMP.1 _ hI).1
  have hIL : (newIL base e).get! x.lit.natAbs = base.importLit.get! x.lit.natAbs := newIL_get base e _ hne hsz
  have hlt' : (IDX (base.importLit.get! x.lit.natAbs)).toNat < base.vars.toNat := (hIMP.1 _ hI).2.1
  show nvF base.flags base.asg (IDX ((newIL base e).get! x.lit.natAbs)).toNat = false
  rw [hIL]
  exact ha x hx' hI hlt'


section NewVar
variable {g : Solver} {e : Nat} (ST : Counters)

/-- Importing the new external variable `e` into a state with room for one more variable. -/
theorem newVar_baseG {Φ : (Nat → Bool) → Prop} (hs : GStr g) (hr : Room g)
    (hm : 2 * (g.vars.toNat + 1) ≤ g.marks.size) (he1 : 1 ≤ e) (he2 : e ≤ 2 ^ 30 - 1)
    (hni : ¬ g.Imported e) (hv : g.vars.toNat + 1 ≤ g.size.toNat) (hb : ImpBase Φ g) :
    ImpBase Φ (newVar g (newIL g e) (newIB g e) ST (newEM g e)) := by
  have hsm : g.vars.toNat + 1 < 2 ^ 31 := by have := hr.small; omega
  exact ⟨⟨sinv_newVar _ _ _ _ hb.search.inv hr, hb.search.invS, hb.search.clean, hb.search.clauseEmpty,
    hb.search.incons, hb.search.watching,
    (importOKS_newVar e ST _ hs.imp hs.bsize hni hsm).weak
      (exportOK_newVar e ST hs.imp hb.search.imp.2.1 hni (by omega) (by omega) hsm hs.noElim)
      (newVar_extSG hs.noElim hs.imp hs.bsize hb.search.imp.2.2.1 e ST _ hni hsm
        (einj_of_live (exportOK_newVar e ST hs.imp hb.search.imp.2.1 hni (by omega) (by omega) hsm hs.noElim)
          (fun _ _ => newVar_noElimG hs.noElim e ST _ _) (by rw [newVar_vars _ _ _ _ _ (by omega)]; omega)))
      hb.search.imp.2.2.2.1
      hb.search.imp.2.2.2.2,
    ⟨hb.search.marks.1, by rw [newVar_vars _ _ _ _ _ (by omega)]; show _ ≤ g.marks.size; omega⟩,
    hb.search.ll, actInv_newVar _ _ _ _ hb.search.inv hr hb.search.act
      (unitsOK_newVar e ST hs.imp hb.search.act.units hni (by omega) (by omega) hsm
        (hb.search.act.core.hi _ (Nat.le_refl _)).1 (hb.search.act.core.hi _ (Nat.le_refl _)).2 hs.noElim)
      (newVar_extActG hs.noElim hs.imp hb.search.imp.2.2.1 hb.search.act.ext e ST _ hni),
    hb.search.x.congr (s := g) rfl rfl rfl, hb.search.levelsEmpty, hb.search.shrinkEmpty, hb.search.anaEmpty,
    hb.search.cap.newVar _ _ _ _ hv (by omega)⟩,
    hb.level, hb.prop, hb.marks, hb.cs, hb.ct, hb.csh, hb.incons, hb.flags, hb.llInv, hb.fr⟩

theorem newVar_gs (EM : U32Vec) (hs : GStr g) (hv : g.vars.toNat + 1 ≤ g.size.toNat) (he1 : 1 ≤ e)
    (he2 : e ≤ 2 ^ 30 - 1) (hni : ¬ g.Imported e) :
    GStr (newVar g (newIL g e) (newIB g e) ST EM) := by
  have hv1 := hs.room he1 he2 hni
  have hsm : g.vars.toNat + 1 < 2 ^ 31 := by omega
  have hI := newVar_imported g e ST EM
  have hB : ∀ w, w ≠ e → (newVar g (newIL g e) (newIB g e) ST EM).impB w = g.impB w := by
    intro w hw
    apply Bool.eq_iff_iff.mpr
    rw [impB_iff, impB_iff, hI]
    exact ⟨fun h => h.resolve_left hw, Or.inr⟩
  refine ⟨hs.cap.mono (by sz_rfl) rfl, ?_, importOKS_newVar e ST EM hs.imp hs.bsize hni hsm, ?_, fun j hj => ?_,
    fun j hj => ?_, ?_⟩
  · rw [newVar_vars _ _ _ _ _ (by omega)]; exact hv
  · show (newIB g e).size = (newIL g e).size
    unfold newIB newIL; simp [growU32_size, growBytes_size, hs.bsize]
  · rcases (hI j).mp hj with rfl | hj
    · exact ⟨he1, he2⟩
    · exact hs.range j hj
  · have hne : j ≠ e := fun h => hj ((hI j).mpr (Or.inl h))
    have hj' : ¬ g.Imported j := fun h => hj ((hI j).mpr (Or.inr h))
    show (newIB g e).get! j = 0
    rw [newIB_get, ite_eq_right hne]; split
    · exact hs.bits j hj'
    · rfl
  · rw [newVar_vars _ _ _ _ _ (by omega), hs.count]
    unfold nImp
    rw [countP_range_update (fun w => g.impB w) (fun w => (newVar g (newIL g e) (newIB g e) ST EM).impB w) e
      ((impB_iff _ _).mpr ((hI e).mpr (Or.inl rfl)))
      (by cases e' : g.impB e
          · rfl
          · exact absurd ((impB_iff g e).mp e') hni) hB (2 ^ 30 - 1 + 1) (by omega)]

end NewVar

/-! ### Growing the arrays (`kissat_enlarge_variables`) -/

theorem doubleUntil_bounds (nv : Nat) : ∀ (n : Nat) (hn : 0 < n),
    nv ≤ doubleUntil nv n hn ∧ doubleUntil nv n hn < max (n + 1) (2 * nv) := by
  intro n hn
  fun_induction doubleUntil nv n hn with
  | case1 n hn h ih => omega
  | case2 n hn h => omega

/-- The new size of `kissat_enlarge_variables`. -/
def newSizeOf (oldSize newVars : Nat) : Nat :=
  if oldSize == 0 then newVars
  else
    let start := if oldSize &&& (oldSize - 1) == 0 then 2 * oldSize else 2
    doubleUntil newVars (max start 1) (by omega)

theorem newSizeOf_bounds (o nv : Nat) (h : o < nv) : nv ≤ newSizeOf o nv ∧ newSizeOf o nv ≤ 2 * nv := by
  unfold newSizeOf
  split
  · omega
  · rename_i h0
    have h0' : o ≠ 0 := by simpa using h0
    dsimp only
    split
    · have := doubleUntil_bounds nv (max (2 * o) 1) (by omega); omega
    · have := doubleUntil_bounds nv (max 2 1) (by omega); omega

/-- The size after `kissat_enlarge_variables (solver, vars + 1)`. -/
def nsOf (s : Solver) : UInt32 := UInt32.ofNat (newSizeOf s.size.toNat (s.vars.toNat + 1))

theorem nsOf_bounds (s : Solver) (h : s.size.toNat < s.vars.toNat + 1) (hv : s.vars.toNat + 1 ≤ 2 ^ 30) :
    s.vars.toNat + 1 ≤ (nsOf s).toNat ∧ (nsOf s).toNat ≤ 2 * (s.vars.toNat + 1) := by
  obtain ⟨b1, b2⟩ := newSizeOf_bounds _ _ h
  unfold nsOf; rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]; exact ⟨b1, b2⟩

theorem enlargeVariables_grow (s : Solver) (h1 : s.vars.toNat + 1 < 2 ^ 32) (h2 : s.size.toNat < s.vars.toNat + 1) :
    s.enlargeVariables (s.vars + 1) = { s.increaseSize (nsOf s) with vars := s.vars + 1 } := by
  have hv : (s.vars + 1).toNat = s.vars.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
  unfold enlargeVariables
  rw [ite_eq_right (by simp only [ge_iff_le, UInt32.le_iff_toNat_le]; omega)]
  dsimp only
  rw [ite_eq_left (by omega)]
  unfold nsOf newSizeOf
  rw [hv]

theorem Heap.resize_grow (h : Heap) (m : Nat) (hs : h.size < m) (hp : h.size ≤ h.pos.size) :
    (h.resize m).size = m ∧ m ≤ (h.resize m).pos.size := by
  obtain ⟨tainted, vars, size, stack, score, pos⟩ := h
  simp only at hs hp
  unfold Heap.resize
  dsimp only
  rw [ite_eq_right (by omega)]
  refine ⟨rfl, ?_⟩
  show m ≤ (Heap.pushN pos (m - size) DISCONTAIN).size
  rw [Heap.pushN_size]; omega

theorem CapG.grown {s : Solver} (h : CapG s) (ns : UInt32) (hlt : s.size.toNat < ns.toNat) : CapG (grownS s ns) := by
  obtain ⟨r1, r2⟩ := Heap.resize_grow s.scores ns.toNat (by have := h.heap; unfold HK at this; omega)
    (by have := h.heap; have := h.hpos; unfold HK at *; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, r2, by show (s.scores.resize ns.toNat).size ≤ ns.toNat; rw [r1]; exact Nat.le_refl _⟩
  · show 2 * ns.toNat ≤ (growBytes s.asg.values (2 * ns.toNat)).size; rw [growBytes_size]; omega
  · show ns.toNat ≤ (growU32 s.asg.aLevel ns.toNat).size; rw [growU32_size]; omega
  · show ns.toNat ≤ (growU32 s.asg.aReason ns.toNat).size; rw [growU32_size]; omega
  · show ns.toNat ≤ (growBytes s.asg.aBits ns.toNat).size; rw [growBytes_size]; omega
  · show 2 * ns.toNat ≤ (s.watches ++ Array.replicate (2 * ns.toNat - s.watches.size) WVec.empty).size
    simp; omega
  · show 2 * ns.toNat ≤ (growBytes s.marks (2 * ns.toNat)).size; rw [growBytes_size]; omega
  · show ns.toNat ≤ (growU32 s.flags ns.toNat).size; rw [growU32_size]; omega
  · show ns.toNat ≤ (s.queue.resizeLinks ns.toNat).prev.size
    rw [(Queue.resizeLinks_fields _ _).1, Queue.resizeVec_size]; exact Nat.le_refl _
  · show ns.toNat ≤ (s.queue.resizeLinks ns.toNat).next.size
    rw [(Queue.resizeLinks_fields _ _).2.1, Queue.resizeVec_size]; exact Nat.le_refl _

theorem GStr.grown {s : Solver} (h : GStr s) (ns : UInt32) (hlt : s.size.toNat < ns.toNat) :
    GStr (grownS s ns) :=
  ⟨h.cap.grown ns hlt, by show s.vars.toNat ≤ ns.toNat; have := h.vle; omega, h.imp, h.bsize, h.range, h.bits,
    h.count⟩

theorem CapG.room {s : Solver} (h : CapG s) (hv : s.vars.toNat + 1 ≤ s.size.toNat) (hsm : s.vars.toNat + 1 < 2 ^ 30) :
    Room s :=
  ⟨hsm, by have := h.values; omega, by have := h.aLevel; omega, by have := h.aReason; omega,
    by have := h.aBits; omega, by have := h.watches; omega, by have := h.qprev; omega, by have := h.qnext; omega,
    by have := h.hpos; omega, by have := h.flags; omega⟩

theorem grownS_importLit (t : Solver) (ns : UInt32) : (grownS t ns).importLit = t.importLit := rfl
theorem grownS_importBits (t : Solver) (ns : UInt32) : (grownS t ns).importBits = t.importBits := rfl

/-- Importing a new external variable when `kissat_enlarge_variables` has to grow the arrays. -/
theorem importLiteralAux_grow (s : Solver) (elit : Int) (hsz : s.importBits.size = s.importLit.size)
    (hz : s.importBits.get! elit.natAbs = 0) (hsm : s.vars.toNat + 1 < 2 ^ 32)
    (hg : s.size.toNat < s.vars.toNat + 1) (hns : s.size.toNat < (nsOf s).toNat) :
    ∃ ST, s.importLiteralAux elit false =
      (if elit < 0 then NOT (2 * s.vars) else 2 * s.vars,
       { grownS s (nsOf s) with
         vars := s.vars + 1,
         importLit := (growU32 s.importLit (elit.natAbs + 1)).set! elit.natAbs (2 * s.vars),
         importBits := (growBytes s.importBits (elit.natAbs + 1)).set! elit.natAbs ImportBits.imported,
         stats := ST,
         exportMap := (growU32 s.exportMap (s.vars.toNat + 1)).set! s.vars.toNat (UInt32.ofNat elit.natAbs) }) := by
  generalize he : elit.natAbs = e at hz
  unfold importLiteralAux
  simp only [he]
  have hA : s.adjustImports e = { s with importLit := growU32 s.importLit (e + 1), importBits := growBytes s.importBits (e + 1) } := by
    unfold adjustImports
    split
    · rename_i h
      rw [growU32_of_le _ _ _ (by omega), growBytes_of_le _ _ (by omega)]
    · rfl
  rw [hA]
  have hb0 : (growBytes s.importBits (e + 1)).get! e = 0 := by
    rw [growBytes_get]; split
    · exact hz
    · rfl
  generalize hs1 : ({ s with importLit := growU32 s.importLit (e + 1), importBits := growBytes s.importBits (e + 1) } : Solver) = s1
  have e1 : s1.importBitsAt e = 0 := by rw [← hs1]; exact hb0
  have s1v : s1.vars = s.vars := by rw [← hs1]
  have s1s : s1.size = s.size := by rw [← hs1]
  simp only [e1, UInt8.zero_and, bne_self_eq_false, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
  unfold adjustExports
  dsimp only
  rw [enlargeVariables_grow s1 (by rw [s1v]; exact hsm) (by rw [s1v, s1s]; exact hg)]
  have hn1 : nsOf s1 = nsOf s := by unfold nsOf; rw [s1v, s1s]
  rw [hn1, increaseSize_grown s1 (nsOf s) (by rw [s1s]; exact hns)]
  have hil : ((growU32 s.importLit (e + 1)).set! e (2 * s.vars)).get! e = 2 * s.vars := by
    rw [U32Vec.get!_set!]; simp [growU32_size]; omega
  subst hs1
  simp only [Bool.false_eq_true, ite_false, grownS_importLit, hil]
  have hbits : ((0 : UInt8) ||| ImportBits.imported) = ImportBits.imported := by
    simp [ImportBits.imported]
  simp only [hbits]
  exact ⟨_, rfl⟩

theorem newIL_size (s : Solver) (e : Nat) : (newIL s e).size = max s.importLit.size (e + 1) := by
  unfold newIL; rw [U32Vec.size_set!, growU32_size]

/-- Importing a new external variable into the literal-phase state `cfrU base M C a b c`. -/
theorem import_new {Φ : (Nat → Bool) → Prop} {base : Solver} (M : ByteArray) (C : U32Vec) (a b c : Bool) (elit : Int)
    (hb : ImpBase Φ base) (hs : GStr base) (hni : ¬ base.Imported elit.natAbs) (he1 : 1 ≤ elit.natAbs)
    (he2 : elit.natAbs ≤ 2 ^ 30 - 1) :
    ∃ base1 M', (cfrU base M C a b c).importLiteralAux elit false =
        (if elit < 0 then NOT (base1.importLit.get! elit.natAbs) else base1.importLit.get! elit.natAbs,
          cfrU base1 M' C a b c) ∧
      ImpBase Φ base1 ∧ GStr base1 ∧ MapExt base base1 ∧ base1.Imported elit.natAbs ∧
      (∀ j, base1.asg.values.get! j = base.asg.values.get! j) ∧
      (∀ j, base1.asg.aLevel.get! j = base.asg.aLevel.get! j) ∧
      (∀ j, M'.get! j = M.get! j) ∧ (M.size = base.marks.size → M'.size = base1.marks.size) ∧
      base1.options = base.options ∧ base1.importLit.size = max base.importLit.size (elit.natAbs + 1) := by
  have hz : base.importBits.get! elit.natAbs = 0 := hs.bits _ hni
  have hv1 := hs.room he1 he2 hni
  have hsm : base.vars.toNat + 1 < 2 ^ 32 := by omega
  by_cases hroom : base.vars.toNat + 1 ≤ base.size.toNat
  · obtain ⟨ST, eq⟩ := importLiteralAux_new (cfrU base M C a b c) elit hs.bsize hz hroom hsm
    rw [eq]
    have hm : 2 * (base.vars.toNat + 1) ≤ base.marks.size := by have := hs.cap.marks; omega
    refine ⟨newVar base (newIL base elit.natAbs) (newIB base elit.natAbs) ST (newEM base elit.natAbs), M, ?_,
      newVar_baseG ST hs (hs.cap.room hroom (by omega)) hm he1 he2 hni hroom hb,
      newVar_gs ST _ hs hroom he1 he2 hni,
      fun j hj => ⟨(newVar_imported base _ ST _ j).mpr (Or.inr hj),
        newIL_get base _ j (fun h => hni (h ▸ hj)) (hs.imp.1 j hj).1⟩,
      (newVar_imported _ _ _ _ _).mpr (Or.inl rfl), fun j => rfl, fun j => rfl, fun j => rfl, fun h => h, rfl,
      newIL_size _ _⟩
    show (_, _) = (_, _)
    rw [show (newVar base (newIL base elit.natAbs) (newIB base elit.natAbs) ST (newEM base elit.natAbs)).importLit.get!
      elit.natAbs = 2 * base.vars from newIL_get_self _ _]
    rfl
  · have hg : base.size.toNat < base.vars.toNat + 1 := by omega
    obtain ⟨n1, n2⟩ := nsOf_bounds base hg (by omega)
    obtain ⟨ST, eq⟩ := importLiteralAux_grow (cfrU base M C a b c) elit hs.bsize hz hsm hg (by show base.size.toNat < (nsOf base).toNat; omega)
    rw [eq]
    have hgb : ImpBase Φ (grownS base (nsOf base)) := hb.grown base (nsOf base) (by omega) (by omega)
    have hgs : GStr (grownS base (nsOf base)) := hs.grown (nsOf base) (by omega)
    have hgr : (grownS base (nsOf base)).vars.toNat + 1 ≤ (grownS base (nsOf base)).size.toNat := n1
    have hm : 2 * ((grownS base (nsOf base)).vars.toNat + 1) ≤ (grownS base (nsOf base)).marks.size := by
      have := hgs.cap.marks; omega
    refine ⟨newVar (grownS base (nsOf base)) (newIL (grownS base (nsOf base)) elit.natAbs)
      (newIB (grownS base (nsOf base)) elit.natAbs) ST (newEM (grownS base (nsOf base)) elit.natAbs),
      growBytes M (2 * (nsOf base).toNat), ?_,
      newVar_baseG ST hgs (hgs.cap.room hgr (by show base.vars.toNat + 1 < 2 ^ 30; omega)) hm he1 he2 hni hgr hgb,
      newVar_gs ST _ hgs hgr he1 he2 hni,
      fun j hj => ⟨(newVar_imported (grownS base (nsOf base)) _ ST _ j).mpr (Or.inr hj),
        newIL_get (grownS base (nsOf base)) _ j (fun h => hni (h ▸ hj)) (hs.imp.1 j hj).1⟩,
      (newVar_imported _ _ _ _ _).mpr (Or.inl rfl), fun j => g_values base _ j, fun j => g_aLevel base _ j,
      fun j => growBytes_get_eq _ _ _, fun h => ?_, rfl, newIL_size _ _⟩
    · show (_, _) = (_, _)
      rw [show (newVar (grownS base (nsOf base)) (newIL (grownS base (nsOf base)) elit.natAbs)
        (newIB (grownS base (nsOf base)) elit.natAbs) ST (newEM (grownS base (nsOf base)) elit.natAbs)).importLit.get!
        elit.natAbs = 2 * base.vars from newIL_get_self _ _]
      rfl
    · show (growBytes M (2 * (nsOf base).toNat)).size = (growBytes base.marks (2 * (nsOf base).toNat)).size
      rw [growBytes_size, growBytes_size, h]

/-- Moving the base of the literal phase along an import that may grow the arrays. -/
theorem LitPhase.rebaseG {base base1 : Solver} {M M' : ByteArray} {C : U32Vec} {a b c : Bool}
    {P : List (Literal Nat)} (h : LitPhase base (cfrU base M C a b c) P) (hm : MapExt base base1)
    (hv : ∀ j, base1.asg.values.get! j = base.asg.values.get! j)
    (hl : ∀ j, base1.asg.aLevel.get! j = base.asg.aLevel.get! j)
    (hM : ∀ j, M'.get! j = M.get! j) (hMs : M'.size = base1.marks.size) :
    LitPhase base1 (cfrU base1 M' C a b c) P := by
  have eT : base1.IsTrue = base.IsTrue := by funext x; unfold IsTrue; rw [hv]
  have eF : base1.IsFalse = base.IsFalse := by funext x; unfold IsFalse; rw [hv]
  have eRT : base1.RootTrue = base.RootTrue := by funext x; unfold RootTrue IsTrue lvl; rw [hv, hl]
  have eRF : base1.RootFalse = base.RootFalse := by funext x; unfold RootFalse IsFalse lvl; rw [hv, hl]
  have ec : ∀ l ∈ P, base1.cnfLit l = base.cnfLit l := fun l hl => cnfLit_ext hm (h.imp l hl)
  refine ⟨rfl, fun l hl => (hm _ (h.imp l hl)).1, fun x hx => ?_, h.nodup, fun x hx => ?_, fun x hx => ?_,
    fun j hj => ?_, hMs, fun e => ?_, h.triv, fun l hl => ?_⟩
  · obtain ⟨l, hl, e⟩ := h.buf x hx; exact ⟨l, hl, by rw [ec l hl]; exact e⟩
  · rw [eT, eF]; exact h.unas x hx
  · show M'.get! x.toNat = 1 ∧ M'.get! (NOT x).toNat = 0xFF
    rw [hM, hM]; exact h.m1 x hx
  · have hj' : M.get! j ≠ 0 := by rw [← hM]; exact hj
    exact h.m2 j hj'
  · obtain ⟨l, hl, r⟩ := h.sat e; exact ⟨l, hl, by rw [eRT, ec l hl]; exact r⟩
  · rw [ec l hl, eRF]; exact h.cover l hl

/-! ### The first import with `tumble = 0` (`adjust_imports_for_external_literal (solver, 0)`) -/

/-- The import maps grown to one entry. -/
def adj0 (s : Solver) : Solver :=
  { s with importLit := growU32 s.importLit 1, importBits := growBytes s.importBits 1 }

theorem adjustImports_zero (s : Solver) (h : s.importLit.size = 0) : s.adjustImports 0 = adj0 s := by
  unfold adjustImports; rw [ite_eq_right (by omega)]; rfl

section Adj0
variable (s : Solver)

theorem adj0_bits (e : Nat) : (adj0 s).importBits.get! e = s.importBits.get! e := growBytes_get_eq _ _ _
theorem adj0_IL : U32Vec.get! (adj0 s).importLit = U32Vec.get! s.importLit := funext fun _ => growU32_get_eq _ _ _
theorem adj0_imp : (adj0 s).Imported = s.Imported := by funext e; unfold Imported; rw [adj0_bits]
theorem adj0_impBit : (adj0 s).ImpBit = s.ImpBit := by funext e; unfold ImpBit; rw [adj0_bits]
theorem adj0_elim : (adj0 s).ElimImp = s.ElimImp := by funext e; unfold ElimImp; rw [adj0_bits]
theorem adj0_intLit : (adj0 s).intLit = s.intLit := by funext e; unfold intLit; rw [adj0_IL]
theorem adj0_size : s.importLit.size ≤ (adj0 s).importLit.size := by
  show _ ≤ (growU32 s.importLit 1).size; rw [growU32_size]; omega
theorem adj0_impB : (adj0 s).impB = s.impB := by funext e; unfold impB; rw [adj0_bits]

theorem adj0_exportOK (h : ExportOK s) : ExportOK (adj0 s) := by
  unfold ExportOK at *; rw [adj0_imp, adj0_elim, adj0_IL]; exact h

theorem adj0_importOK (h : ImportOK s) : ImportOK (adj0 s) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun e he => ?_, adj0_exportOK s h2, ?_, h4, h5⟩
  · rw [adj0_imp] at he
    obtain ⟨a, b, c⟩ := h1 e he
    refine ⟨Nat.lt_of_lt_of_le a (adj0_size s), by rw [adj0_IL]; exact b, by rw [adj0_bits]; exact c⟩
  · refine ⟨fun e he => ?_, ?_⟩
    · rw [adj0_impBit] at he; exact Nat.lt_of_lt_of_le (h3.1 e he) (adj0_size s)
    · rw [adj0_impBit, adj0_elim, adj0_IL]
      refine ⟨h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1, h3.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.1, ?_⟩
      show (growBytes s.importBits 1).size = (growU32 s.importLit 1).size
      simp [growU32_size, growBytes_size, h3.bsize]

theorem adj0_unitsOK (h : UnitsOK s) : UnitsOK (adj0 s) := by
  obtain ⟨u0, u1, u2, u3, u4, u5⟩ := h
  refine ⟨adj0_exportOK s u0, ?_, ?_, ?_, u4, ?_⟩
  · rw [adj0_imp, adj0_intLit]; exact u1
  · rw [adj0_imp]; exact u2
  · rw [adj0_imp]; exact u3
  · unfold ElimLink at *; rw [adj0_elim]; exact u5

theorem adj0_extAct (h : ExtAct s) : ExtAct (adj0 s) := by
  unfold ExtAct at *; rw [adj0_imp, adj0_IL]; exact h

theorem adj0_impBase {Φ : (Nat → Bool) → Prop} (hb : ImpBase Φ s) : ImpBase Φ (adj0 s) := by
  have hS : Same (adj0 s) s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hsi := hb.search
  exact ⟨⟨hS.sinv hsi.inv, fun c hc => (hS.invSAt _ c).mpr (hsi.invS c ((hS.inDB c).mp hc)), hsi.clean,
    hsi.clauseEmpty, hsi.incons, hsi.watching, adj0_importOK s hsi.imp, hsi.marks, hsi.ll,
    ⟨hsi.act.core, hsi.act.db, hsi.act.dec, adj0_unitsOK s hsi.act.units, adj0_extAct s hsi.act.ext⟩,
    XInv.congr (s := s) rfl rfl rfl hsi.x, hsi.levelsEmpty, hsi.shrinkEmpty, hsi.anaEmpty, hsi.cap⟩, hb.level, hb.prop, hb.marks, hb.cs, hb.ct, hb.csh, hb.incons, hb.flags, hb.llInv, hb.fr⟩

theorem adj0_gstr (hs : GStr s) : GStr (adj0 s) := by
  refine ⟨hs.cap.mono (by sz_rfl) rfl, hs.vle, ⟨fun e he => ?_, ?_⟩, ?_, ?_, fun e he => ?_, ?_⟩
  · rw [adj0_imp] at he
    obtain ⟨a, b, c, d⟩ := hs.imp.1 e he
    exact ⟨Nat.lt_of_lt_of_le a (adj0_size s), by rw [adj0_IL]; exact b, by rw [adj0_IL]; exact c,
      by rw [adj0_bits]; exact d⟩
  · rw [adj0_imp, adj0_IL]; exact hs.imp.2
  · show (growBytes s.importBits 1).size = (growU32 s.importLit 1).size
    rw [growBytes_size, growU32_size, hs.bsize]
  · rw [adj0_imp]; exact hs.range
  · rw [adj0_imp] at he; rw [adj0_bits]; exact hs.bits e he
  · unfold nImp; rw [adj0_impB]; exact hs.count

theorem mapExt_adj0 : MapExt s (adj0 s) := fun e he =>
  ⟨by rw [adj0_imp]; exact he, by show U32Vec.get! (adj0 s).importLit e = _; rw [adj0_IL]⟩

end Adj0

/-! ### Importing one literal -/

/-- The literal-phase state over a good base. -/
def Stage (Φ : (Nat → Bool) → Prop) (base s : Solver) (P : List (Literal Nat)) : Prop :=
  ImpBase Φ base ∧ GStr base ∧ LitPhase base s P

theorem importUpTo_stage {Φ : (Nat → Bool) → Prop} (eidx : Nat) (he2 : eidx ≤ 2 ^ 30 - 1) :
    ∀ (k o : Nat) (base : Solver) (M : ByteArray) (C : U32Vec) (a b c : Bool) (ilit : Lit) (P : List (Literal Nat)),
    eidx + 1 - o = k → 1 ≤ o → o ≤ eidx + 1 → base.importLit.size = o →
    Stage Φ base (cfrU base M C a b c) P →
    (o = eidx + 1 → base.Imported eidx ∧ base.importLit.get! eidx = ilit) →
    ∃ base1, (importUpTo (cfrU base M C a b c) o eidx ilit).1 = base1.importLit.get! eidx ∧
      Stage Φ base1 (importUpTo (cfrU base M C a b c) o eidx ilit).2 P ∧ base1.Imported eidx ∧
      MapExt base base1 := by
  intro k
  induction k with
  | zero =>
    intro o base M C a b c ilit P hk h1 h2 hsz hst hfin
    have ho : o = eidx + 1 := by omega
    obtain ⟨f1, f2⟩ := hfin ho
    rw [importUpTo, dite_eq_right (by omega)]
    exact ⟨base, f2.symm, hst, f1, MapExt.refl _⟩
  | succ k ih =>
    intro o base M C a b c ilit P hk h1 h2 hsz hst hfin
    obtain ⟨hb, hs, hP⟩ := hst
    rw [importUpTo, dite_eq_left (by omega)]
    have hn : ((o : Nat) : Int).natAbs = o := by omega
    have hni : ¬ base.Imported ((o : Nat) : Int).natAbs := by
      rw [hn]; intro hi; have := (hs.imp.1 o hi).1; omega
    obtain ⟨base1, M', eq, b1, g1, m1, i1, v1, l1, mm1, ms1, -, sz1⟩ :=
      import_new M C a b c ((o : Nat) : Int) hb hs hni (by omega) (by omega)
    rw [eq]
    simp only [hn] at i1 sz1 ⊢
    have hP1 := hP.rebaseG m1 v1 l1 mm1 (ms1 hP.msize)
    obtain ⟨base2, r1, r2, r3, r4⟩ := ih (o + 1) base1 M' C a b c _ P (by omega) (by omega) (by omega)
      (by rw [sz1]; omega) ⟨b1, g1, hP1⟩
      (fun h => ⟨by rw [show eidx = o by omega]; exact i1,
        by rw [show eidx = o by omega]⟩)
    exact ⟨base2, r1, r2, r3, m1.trans r4⟩

theorem importLiteral_stage {Φ : (Nat → Bool) → Prop} {base s : Solver} {P : List (Literal Nat)}
    (hst : Stage Φ base s P) (elit : Int) (he1 : 1 ≤ elit.natAbs) (he2 : elit.natAbs ≤ 2 ^ 30 - 1) :
    ∃ base1, (s.importLiteral elit).1 =
        (if elit < 0 then NOT (base1.importLit.get! elit.natAbs) else base1.importLit.get! elit.natAbs) ∧
      Stage Φ base1 (s.importLiteral elit).2 P ∧ base1.Imported elit.natAbs ∧ MapExt base base1 := by
  obtain ⟨hb, hs, hP⟩ := hst
  obtain ⟨M, C, a, b, c, rfl⟩ : ∃ M C a b c, s = cfrU base M C a b c := ⟨_, _, _, _, _, hP.cfr⟩
  by_cases hi : base.Imported elit.natAbs
  · have hok : ImportOKS (cfrU base M C a b c) := hs.imp.congr rfl rfl rfl
    rw [importLiteral_old _ _ hok hi]
    exact ⟨base, rfl, ⟨hb, hs, hP⟩, hi, MapExt.refl _⟩
  -- a new external variable
  have hnew : ∀ (base' : Solver) (M' : ByteArray), Stage Φ base' (cfrU base' M' C a b c) P →
      ¬ base'.Imported elit.natAbs → MapExt base base' →
      ∃ base1, ((cfrU base' M' C a b c).importLiteralAux elit false).1 =
          (if elit < 0 then NOT (base1.importLit.get! elit.natAbs) else base1.importLit.get! elit.natAbs) ∧
        Stage Φ base1 ((cfrU base' M' C a b c).importLiteralAux elit false).2 P ∧ base1.Imported elit.natAbs ∧
        MapExt base base1 := by
    intro base' M' ⟨hb', hs', hP'⟩ hi' hm'
    obtain ⟨base1, M1, eq, b1, g1, m1, i1, v1, l1, mm1, ms1, -, -⟩ := import_new M' C a b c elit hb' hs' hi' he1 he2
    rw [eq]
    exact ⟨base1, rfl, ⟨b1, g1, hP'.rebaseG m1 v1 l1 mm1 (ms1 hP'.msize)⟩, i1, hm'.trans m1⟩
  unfold importLiteral
  by_cases ht : (cfrU base M C a b c).options.tumble != 0
  · rw [ite_eq_left ht]; exact hnew base M ⟨hb, hs, hP⟩ hi (MapExt.refl _)
  rw [ite_eq_right ht]
  dsimp only
  by_cases hlt : elit.natAbs < (cfrU base M C a b c).importLit.size
  · rw [ite_eq_left hlt]; exact hnew base M ⟨hb, hs, hP⟩ hi (MapExt.refl _)
  rw [ite_eq_right hlt]
  -- `importUpTo` from the current size
  have hup : ∀ (base' : Solver) (M' : ByteArray), Stage Φ base' (cfrU base' M' C a b c) P →
      1 ≤ base'.importLit.size → base'.importLit.size ≤ elit.natAbs → MapExt base base' →
      ∃ base1, (if elit < 0 then NOT (importUpTo (cfrU base' M' C a b c) base'.importLit.size elit.natAbs 0).1
          else (importUpTo (cfrU base' M' C a b c) base'.importLit.size elit.natAbs 0).1) =
          (if elit < 0 then NOT (base1.importLit.get! elit.natAbs) else base1.importLit.get! elit.natAbs) ∧
        Stage Φ base1 (importUpTo (cfrU base' M' C a b c) base'.importLit.size elit.natAbs 0).2 P ∧
        base1.Imported elit.natAbs ∧ MapExt base base1 := by
    intro base' M' hst' h1 h2 hm'
    obtain ⟨base1, r1, r2, r3, r4⟩ := importUpTo_stage elit.natAbs he2 _ base'.importLit.size base' M' C a b c 0 P
      rfl h1 (by omega) rfl hst' (fun h => by omega)
    exact ⟨base1, by rw [r1], r2, r3, hm'.trans r4⟩
  by_cases h0 : (cfrU base M C a b c).importLit.size = 0
  · rw [ite_eq_left (show (base.importLit.size == 0) = true by simpa using h0)]
    dsimp only
    have h0' : base.importLit.size = 0 := h0
    have e0 : (cfrU base M C a b c).adjustImports 0 = cfrU (adj0 base) M C a b c := by
      rw [adjustImports_zero _ h0]; rfl
    rw [e0]
    have hs1 : (adj0 base).importLit.size = 1 := by
      show (growU32 base.importLit 1).size = 1; rw [growU32_size, h0']; rfl
    have := hup (adj0 base) M ⟨adj0_impBase base hb, adj0_gstr base hs, hP.rebase (mapExt_adj0 base) rfl rfl rfl rfl⟩ (by omega)
      (by omega) (mapExt_adj0 base)
    rw [hs1] at this
    exact this
  · rw [ite_eq_right (show ¬ (base.importLit.size == 0) = true by simpa using h0)]
    dsimp only
    exact hup base M ⟨hb, hs, hP⟩ (by have : base.importLit.size ≠ 0 := h0; omega) (by simpa using hlt)
      (MapExt.refl _)

end Solver
end LeanKissat
