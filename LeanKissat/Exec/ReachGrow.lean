import LeanKissat.Exec.Reach
import LeanKissat.Proofs.CompactDec

/-!
# `kissat_increase_size` on a general state

`grownS s ns` is the state after `kissat_increase_size (solver, ns)` when it enlarges the
per-variable arrays (`increaseSize_grown`). Every array is extended with zeros (the watch lists with
empty lists, the queue links with `DISCONNECT`), so every value read through `get!` is unchanged.
`ImpBase.grown`: the add-phase invariant survives the growth.
-/

namespace LeanKissat
namespace Solver
open Std.Sat

/-- The per-variable assignment arrays after `kissat_increase_size`. -/
def grownAsg (a : Asg) (n : Nat) : Asg :=
  { a with
    aLevel := growU32 a.aLevel n
    aTrail := growU32 a.aTrail n
    aReason := growU32 a.aReason n
    aBits := growBytes a.aBits n
    values := growBytes a.values (2 * n)
    phaseSaved := growBytes a.phaseSaved n }

/-- The state after `kissat_increase_size` when it enlarges the arrays. -/
def grownS (s : Solver) (ns : UInt32) : Solver :=
  { s with
    asg := grownAsg s.asg ns.toNat
    flags := growU32 s.flags ns.toNat
    queue := s.queue.resizeLinks ns.toNat
    marks := growBytes s.marks (2 * ns.toNat)
    watches := s.watches ++ Array.replicate (2 * ns.toNat - s.watches.size) WVec.empty
    scores := s.scores.resize ns.toNat
    phaseBest := growBytes s.phaseBest ns.toNat
    phaseTarget := growBytes s.phaseTarget ns.toNat
    size := ns }

theorem increaseSize_grown (s : Solver) (ns : UInt32) (h : s.size.toNat < ns.toNat) :
    s.increaseSize ns = grownS s ns := by
  unfold increaseSize
  rw [ite_eq_right (by simp only [ge_iff_le, UInt32.le_iff_toNat_le]; omega)]
  rfl

theorem growBytes_get_eq (b : ByteArray) (n j : Nat) : (growBytes b n).get! j = b.get! j := by
  rw [growBytes_get]; split
  · rfl
  · exact (ByteArray.get!_oob _ _ ‹_›).symm

theorem growU32_get_eq (a : U32Vec) (n j : Nat) : (growU32 a n).get! j = a.get! j := by
  rw [growU32_get]; split
  · rfl
  · rename_i h; rw [U32Vec.get!_eq, dite_eq_right h]; split <;> rfl

theorem watches_grown_get (ws : Array WVec) (k j : Nat) :
    (ws ++ Array.replicate k WVec.empty)[j]! = ws[j]! := by
  by_cases h : j < ws.size
  · rw [getElem!_pos (ws ++ Array.replicate k WVec.empty) j (by simp; omega), getElem!_pos ws j h,
      Array.getElem_append_left h]
  · by_cases h' : j < ws.size + k
    · rw [getElem!_pos (ws ++ Array.replicate k WVec.empty) j (by simp; omega), getElem!_neg ws j h,
        Array.getElem_append_right (by omega)]
      simp; rfl
    · rw [getElem!_neg (ws ++ Array.replicate k WVec.empty) j (by simp; omega), getElem!_neg ws j h]

/-! ### The views of the grown state -/

section G
variable (s : Solver) (ns : UInt32)

theorem g_values (j : Nat) : (grownS s ns).asg.values.get! j = s.asg.values.get! j := growBytes_get_eq _ _ _
theorem g_aLevel (j : Nat) : (grownS s ns).asg.aLevel.get! j = s.asg.aLevel.get! j := growU32_get_eq _ _ _
theorem g_aReason (j : Nat) : (grownS s ns).asg.aReason.get! j = s.asg.aReason.get! j := growU32_get_eq _ _ _
theorem g_aBits (j : Nat) : (grownS s ns).asg.aBits.get! j = s.asg.aBits.get! j := growBytes_get_eq _ _ _
theorem g_flags (j : Nat) : (grownS s ns).flags.get! j = s.flags.get! j := growU32_get_eq _ _ _
theorem g_marks (j : Nat) : (grownS s ns).marks.get! j = s.marks.get! j := growBytes_get_eq _ _ _

theorem g_watchesOf : (grownS s ns).watchesOf = s.watchesOf := funext fun _ => watches_grown_get _ _ _
theorem g_isTrue : (grownS s ns).IsTrue = s.IsTrue := by funext l; unfold IsTrue; rw [g_values]
theorem g_isFalse : (grownS s ns).IsFalse = s.IsFalse := by funext l; unfold IsFalse; rw [g_values]
theorem g_lvl : (grownS s ns).lvl = s.lvl := by funext l; unfold lvl; rw [g_aLevel]
theorem g_trailL : (grownS s ns).trailL = s.trailL := rfl
theorem g_entries : (grownS s ns).entries = s.entries := by funext l; unfold entries; rw [g_watchesOf]
theorem g_reasonOf : (grownS s ns).reasonOf = s.reasonOf := by
  funext l; unfold reasonOf reasonIdx; rw [g_aReason]
theorem g_binOf : (grownS s ns).binOf = s.binOf := by
  funext l; unfold binOf isBinaryReason abit abits; rw [g_aBits]
theorem g_binWatched : (grownS s ns).BinWatched = s.BinWatched := by
  funext a b; unfold BinWatched; rw [g_entries]
theorem g_inDB : (grownS s ns).InDB = s.InDB := by
  funext c; unfold InDB; rw [g_binWatched]; rfl
theorem g_actF : actF (grownS s ns).flags = actF s.flags := by funext v; unfold actF; rw [g_flags]
theorem g_fixF : fixF (grownS s ns).flags = fixF s.flags := by funext v; unfold fixF; rw [g_flags]
theorem g_elimF : elimF (grownS s ns).flags = elimF s.flags := by funext v; unfold elimF; rw [g_flags]
theorem g_asgF : asgF (grownS s ns).asg = asgF s.asg := by funext v; unfold asgF; rw [g_values]
theorem g_nvF : nvF (grownS s ns).flags (grownS s ns).asg = nvF s.flags s.asg := by
  funext v; unfold nvF; rw [g_actF, g_asgF]
theorem g_ante : (grownS s ns).Ante = s.Ante := by
  funext l x; unfold Ante Before; rw [g_isFalse, g_lvl, g_trailL]
theorem g_invSAt (P : Nat) (c : List Lit) : (grownS s ns).InvSAt P c ↔ s.InvSAt P c := by
  unfold InvSAt PropFalseAt; rw [g_isTrue, g_isFalse, g_lvl, g_trailL]; exact Iff.rfl

theorem g_sinv {Φ : (Nat → Bool) → Prop} (h : SInv Φ s) : SInv Φ (grownS s ns) := by
  have eT := g_isTrue s ns
  have eF := g_isFalse s ns
  have eL := g_lvl s ns
  have eTr := g_trailL s ns
  have eE := g_entries s ns
  have hc := h.core
  have hW := h.ws
  have hcore : (grownS s ns).Core := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold ValCons; rw [eT, eF]; exact hc.valCons
    · unfold TrueOnTrail; rw [eT, eTr, eL]; exact hc.trueOnTrail
    · unfold TrailTrue; rw [eTr, eT]; exact hc.trailTrue
    · unfold LvlVar; rw [eL]; exact hc.lvlVar
    · have := hc.sizes; unfold Sizes at *
      show 2 * s.vars.toNat ≤ (growBytes s.asg.values (2 * ns.toNat)).size ∧
        s.vars.toNat ≤ (growU32 s.asg.aLevel ns.toNat).size
      rw [growBytes_size, growU32_size]; omega
    · intro j; rw [g_values]; exact hc.domain j
  have hl := h.levelOK
  refine ⟨hcore, ⟨?_, ?_, hl.sorted, hl.len, hl.framesLe, hl.propLe, hl.strict, hl.framesLt, hl.frames0, hl.fsz,
      DecOK.of_eq eT (fun l => congrFun (g_binOf s ns) l) (fun l => congrFun (g_reasonOf s ns) l) eL eTr rfl rfl rfl
        hl.dec, hl.usz, hl.uin,
      TPos.of_eq (by
          show (growU32 s.asg.aLevel ns.toNat).size ≤ (growU32 s.asg.aTrail ns.toNat).size
          rw [growU32_size, growU32_size]; have := hl.tpos.size; omega)
        eTr (fun l _ => by rw [eL]) (fun l _ => by unfold trailIdx; exact growU32_get_eq _ _ _) hl.tpos⟩,
    ⟨?_, ?_, ?_, ?_, hW.delayed, ?_, hW.varsBound, by rw [eE]; exact hW.binCnt,
      fun l hl' => by rw [eE]; exact hW.high l hl'⟩, h.layout, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eT, eL]; exact hl.trueLe
  · rw [eTr, eL]; exact hl.pushLe
  · intro l; rw [g_watchesOf]; exact hW.words l
  · rw [eE]; exact hW.refOK
  · intro r hr; rw [eE]; exact hW.live r hr
  · rw [g_binWatched]; exact hW.bin
  · show 2 * s.vars.toNat ≤ (s.watches ++ Array.replicate (2 * ns.toNat - s.watches.size) WVec.empty).size
    have := hW.watchesSize; simp; omega
  · unfold ReasonOK ReasonAt Tight; rw [eT, eL, g_binOf, g_reasonOf, g_ante]; exact h.reasons
  · unfold RootImplied; rw [eT, eL]; exact h.roots
  · have hr := h.rsizes
    unfold ReasonSizes at *
    refine ⟨?_, ?_, fun j hj => by rw [g_values]; exact hr.2.2.1 j hj, hr.2.2.2.1, ?_⟩
    · show s.vars.toNat ≤ (growU32 s.asg.aReason ns.toNat).size
      rw [growU32_size]; have := hr.1; omega
    · show s.vars.toNat ≤ (growBytes s.asg.aBits ns.toNat).size
      rw [growBytes_size]; have := hr.2.1; omega
    · rw [ufCount_iff, eTr, eL]; exact (ufCount_iff s).mp hr.2.2.2.2
  · unfold DBImplied; rw [g_inDB]; exact h.db
  · exact BinImplied.of_eq eT eL (g_binOf s ns) (g_reasonOf s ns) h.binImp

theorem g_decF (hn : s.vars.toNat ≤ ns.toNat)
    (h : DecF s.flags s.asg s.vars.toNat s.queue s.scores s.stable) :
    DecF (grownS s ns).flags (grownS s ns).asg s.vars.toNat (grownS s ns).queue (grownS s ns).scores
      (grownS s ns).stable := by
  have eN := g_nvF s ns
  have hG : ∀ x, goodV (grownS s ns).flags (grownS s ns).asg s.vars.toNat x ↔ goodV s.flags s.asg s.vars.toNat x := by
    intro x; unfold goodV; rw [eN]
  obtain ⟨f1, f2, f3, f4, f5⟩ := Queue.resizeLinks_fields s.queue ns.toNat
  obtain ⟨r1, r2, r3, r4⟩ := Heap.resize_spec s.scores h.wf ns.toNat
  have hq := h.queue
  have hP : ∀ v : UInt32, goodV s.flags s.asg s.vars.toNat v →
      (s.queue.resizeLinks ns.toNat).prev.get! v.toNat = s.queue.prev.get! v.toNat := by
    intro v hv
    rw [f1, Queue.resizeVec_get, ite_eq_left (by have := hv.1; omega),
      ite_eq_left (by have := hv.1; have := h.qsize.1; omega)]
  have hN : ∀ v : UInt32, goodV s.flags s.asg s.vars.toNat v →
      (s.queue.resizeLinks ns.toNat).next.get! v.toNat = s.queue.next.get! v.toNat := by
    intro v hv
    rw [f2, Queue.resizeVec_get, ite_eq_left (by have := hv.1; omega),
      ite_eq_left (by have := hv.1; have := h.qsize.2; omega)]
  refine ⟨Queue.QOK.congr hG (Queue.QOK.mk' ?_ ?_ ?_ ?_), ⟨?_, ?_⟩, r1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Queue.GoodD _ (s.queue.resizeLinks ns.toNat).searchIdx; rw [f5]; exact hq.search
  · show Queue.GoodD _ (s.queue.resizeLinks ns.toNat).last; rw [f4]; exact hq.last
  · intro v hv; show Queue.GoodD _ ((s.queue.resizeLinks ns.toNat).prev.get! v.toNat); rw [hP v hv]
    exact hq.prev v hv
  · intro v hv; show Queue.GoodD _ ((s.queue.resizeLinks ns.toNat).next.get! v.toNat); rw [hN v hv]
    exact hq.next v hv
  · show s.vars.toNat ≤ (s.queue.resizeLinks ns.toNat).prev.size; rw [f1, Queue.resizeVec_size]; exact hn
  · show s.vars.toNat ≤ (s.queue.resizeLinks ns.toNat).next.size; rw [f2, Queue.resizeVec_size]; exact hn
  · show s.vars.toNat ≤ (s.scores.resize ns.toNat).pos.size; have := h.hsize; omega
  · show (s.scores.resize ns.toNat).vars ≤ _; rw [r2]; exact h.hvars
  · intro v hv
    have hv' : s.scores.cont v = true := by rw [← r3]; exact hv
    rw [eN]; exact h.sound v hv'
  · intro hst v hv h1 h2
    show (s.scores.resize ns.toNat).cont v = true
    rw [r3]; rw [g_actF] at h1; rw [g_asgF] at h2; exact h.complete hst v hv h1 h2
  · have e : asgF (grownS s ns).asg = asgF s.asg := g_asgF s ns
    rw [e]; exact (h.vq.resizeLinks hn).congr_A (fun i _ => by rw [g_actF])
  · show (s.queue.resizeLinks ns.toNat).stamps.size = (s.queue.resizeLinks ns.toNat).prev.size
    rw [Solver.resizeLinks_stamps, f1, Queue.resizeVec_size, Queue.resizeVec_size]

theorem g_actInv (hn : s.vars.toNat ≤ ns.toNat) (h : ActInv s) : ActInv (grownS s ns) := by
  have hc := h.core
  have eA := g_asgF s ns
  have eAc := g_actF s ns
  have eFx := g_fixF s ns
  have eEl := g_elimF s ns
  have eN := g_nvF s ns
  have eCA : ∀ n, cntAF (grownS s ns).asg n = cntAF s.asg n := fun n => by unfold cntAF; rw [eA]
  have eCN : ∀ n, cntNF (grownS s ns).flags (grownS s ns).asg n = cntNF s.flags s.asg n := fun n => by
    unfold cntNF; rw [eN]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, g_decF s ns hn h.dec, ?_, ?_⟩
  · rw [eCA, eCN]; exact hc.count
  · intro v hv h1 h2; rw [eAc]; rw [eA] at h1; rw [g_aLevel] at h2; exact hc.shape v hv h1 h2
  · intro v h1; rw [eAc] at h1; exact hc.bound v h1
  · intro v hv; rw [eFx, eA, g_aLevel]; exact hc.fixd v hv
  · intro v hv he; rw [eEl] at he; rw [eAc, eFx, eA]; exact hc.elim v hv he
  · show s.vars.toNat ≤ (growU32 s.flags ns.toNat).size; rw [growU32_size]; have := hc.fsize; omega
  · intro v hv; rw [eFx, eEl]; exact hc.hi v hv
  · intro v h1; rw [eFx] at h1; rw [eAc]; exact hc.fna v h1
  · unfold DBAct; rw [g_inDB, eN]; exact h.db
  · exact h.units.mono rfl rfl rfl rfl rfl (fun x => by unfold fxK; rw [eFx, eEl])
      (fun l hl => by unfold RootTrue; rw [g_isTrue, g_lvl]; exact hl)
  · exact h.ext.of_nv' rfl rfl rfl rfl (fun v _ => by rw [eN])

/-- `kissat_increase_size` gives room for `ns` variables: the heap had capacity at most `size`, so
  `kissat_resize_heap` extends its position array to `ns`. -/
theorem g_cap (hlt : s.size.toNat < ns.toNat) (h : CapS s) : CapS (grownS s ns) := by
  have hh := h.heap_le
  unfold CapS at h ⊢
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, -⟩ := h
  have hr : (s.scores.resize ns.toNat).size = ns.toNat ∧ ns.toNat ≤ (s.scores.resize ns.toNat).pos.size := by
    generalize s.scores = H at c10 hh
    obtain ⟨tainted, vars, size, stack, score, pos⟩ := H
    simp only at c10 hh
    unfold Heap.resize
    dsimp only
    rw [ite_eq_right (by omega)]
    refine ⟨rfl, ?_⟩
    show ns.toNat ≤ (Heap.pushN pos (ns.toNat - size) DISCONTAIN).size
    rw [Heap.pushN_size]; omega
  refine ⟨show s.vars.toNat ≤ ns.toNat by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr.2,
    show (s.scores.resize ns.toNat).size ≤ ns.toNat by rw [hr.1]; exact Nat.le_refl _⟩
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

theorem g_searchInv {Φ : (Nat → Bool) → Prop} (hn : s.vars.toNat ≤ ns.toNat) (hlt : s.size.toNat < ns.toNat)
    (h : SearchInv Φ s) : SearchInv Φ (grownS s ns) := by
  refine ⟨g_sinv s ns h.inv, fun c hc => ?_, fun i b hb => ?_, h.clauseEmpty, h.incons, h.watching,
    ImportOK.congr rfl rfl rfl rfl h.imp, ⟨fun j => by rw [g_marks]; exact h.marks.1 j, ?_⟩,
    LLOK.congr rfl rfl h.ll, g_actInv s ns hn h.act,
    ⟨h.x.li.congr rfl rfl, FROK.congr (s := s) rfl rfl h.x.fr, h.x.taut, fun a b hab => h.x.btaut a b (by rw [← g_binWatched s ns]; exact hab),
      h.x.rclr.congr rfl⟩,
    h.levelsEmpty, h.shrinkEmpty, h.anaEmpty, g_cap s ns hlt h.cap⟩
  · rw [g_inDB] at hc; exact (g_invSAt s ns _ c).mpr (h.invS c hc)
  · unfold abit abits; rw [g_aBits]; exact h.clean i b hb
  · show 2 * s.vars.toNat ≤ (growBytes s.marks (2 * ns.toNat)).size
    rw [growBytes_size]; have := h.marks.2; omega

theorem ImpBase.grown {Φ : (Nat → Bool) → Prop} (hn : s.vars.toNat ≤ ns.toNat) (hlt : s.size.toNat < ns.toNat)
    (h : ImpBase Φ s) : ImpBase Φ (grownS s ns) :=
  ⟨g_searchInv s ns hn hlt h.search, h.level, h.prop, fun j => by rw [g_marks]; exact h.marks j, h.cs, h.ct, h.csh,
    h.incons, h.flags, h.llInv, h.fr⟩

end G

end Solver

/-! ### The capacity field of the score heap -/

namespace Heap

theorem bubbleUp_sizeF (h : Heap) (idx : UInt32) : (h.bubbleUp idx).size = h.size := by
  obtain ⟨tainted, vars, size, stack, score, pos⟩ := h
  unfold bubbleUp; dsimp only

theorem bubbleDown_sizeF (h : Heap) (idx : UInt32) : (h.bubbleDown idx).size = h.size := by
  obtain ⟨tainted, vars, size, stack, score, pos⟩ := h
  unfold bubbleDown; dsimp only

theorem heapImport_sizeF (h : Heap) (idx : UInt32) : (h.heapImport idx).size = h.size := by
  unfold heapImport; split
  · cases h; rfl
  · rfl

theorem push_sizeF (h : Heap) (idx : UInt32) : (h.push idx).size = h.size := by
  unfold push; dsimp only
  rw [bubbleUp_sizeF, ← heapImport_sizeF h idx]

theorem pop_sizeF (h : Heap) (idx : UInt32) : (h.pop idx).size = h.size := by
  cases h; unfold pop; dsimp only; split
  · rfl
  · rw [bubbleDown_sizeF, bubbleUp_sizeF]

theorem update_sizeF (h : Heap) (idx : UInt32) (sc : Float) : (h.update idx sc).size = h.size := by
  unfold update; dsimp only; split
  · rfl
  · rw [← heapImport_sizeF h idx]
    generalize h.heapImport idx = g; cases g; dsimp only; split
    · rfl
    · split
      · exact bubbleUp_sizeF _ _
      · exact bubbleDown_sizeF _ _

end Heap

namespace Solver

/-- The capacity field of the score heap (`heap->size`). -/
def HK (s : Solver) : Nat := s.scores.size

theorem deactivateVariable_hk (s : Solver) (idx : UInt32) : HK (s.deactivateVariable idx) = HK s := by
  unfold deactivateVariable HK; dsimp only; split
  · exact Heap.pop_sizeF _ _
  · rfl

theorem markFixedLiteral_hk (s : Solver) (lit : Lit) : HK (s.markFixedLiteral lit) = HK s :=
  deactivateVariable_hk (s.setVarFlag (IDX lit) VarFlags.fixed true) (IDX lit)

theorem propLoop_hk (ignore : Option Ref) (beyond probing jump : Bool) (level : UInt32) (notLit : Lit) :
    ∀ (ws : WVec) (p q : Nat) (a : Asg) (arena : Arena) (delayed : U32Vec) (s : Solver) (ticks : UInt64)
      (res : Option CRef),
    HK (propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res).s = HK s := by
  intro ws p q a arena delayed s ticks res
  fun_induction propLoop ignore beyond probing jump level notLit ws p q a arena delayed s ticks res
  all_goals first
    | rfl
    | (rename_i ih; rw [ih]; done)
    | (rename_i ih; rw [ih]; rfl)
    | (rename_i ih; rw [ih]; dsimp (config := {zetaDelta := true}) only; split <;> simp only [markFixedLiteral_hk])

theorem propagateLiteral_hk (s : Solver) (ig : Option Ref) (b : Bool) (lit : Lit) :
    HK (s.propagateLiteral ig b lit).1 = HK s := by
  unfold propagateLiteral
  dsimp only
  exact propLoop_hk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem searchPropagateLoop_hk (bound : Nat) : ∀ (s : Solver) (i : Nat),
    HK (searchPropagateLoopG bound s i).1 = HK s := by
  intro s i
  fun_induction searchPropagateLoopG bound s i with
  | case1 s i h lit s' res hp hr => rw [← propagateLiteral_hk s none false lit, hp]
  | case2 s i h lit s' res hp hr ih => rw [ih, ← propagateLiteral_hk s none false lit, hp]
  | case3 s i h => rfl

theorem updateConflictsAndTrail_hk (s : Solver) (c : Option CRef) (f cc : Bool) :
    HK (s.updateConflictsAndTrail c f cc) = HK s := by
  unfold updateConflictsAndTrail
  split
  · dsimp only; split <;> (try split) <;> (try split) <;> rfl
  · split <;> rfl

theorem searchPropagate_hk (s : Solver) : HK s.searchPropagateG.1 = HK s := by
  rw [searchPropagate_eq]
  have h := searchPropagateLoop_hk s.vars.toNat { s with ticks := 0 } s.propagate
  generalize searchPropagateLoopG s.vars.toNat { s with ticks := 0 } s.propagate = R at h
  obtain ⟨u, c, i⟩ := R
  rw [searchPropFinish_eq]
  unfold spTail
  dsimp only
  have e := updateConflictsAndTrail_hk ({ u with propagate := i }.updateSearchPropagationStatistics s.propagate) c
    true true
  split
  · exact e.trans h
  · exact e.trans h

theorem activateCore_hk (s : Solver) (idx : UInt32) : HK (s.activateCoreP idx) = HK s := by
  obtain ⟨sc, eH⟩ : ∃ sc, (s.activateCoreP idx).scores =
      (if (s.stable && s.asg.values.get! (LIT idx).toNat == 0) = true then (s.scores.update idx sc).push idx
        else s.scores.update idx sc) := ⟨_, rfl⟩
  unfold HK; rw [eH]
  split
  · rw [Heap.push_sizeF, Heap.update_sizeF]
  · rw [Heap.update_sizeF]

theorem markRemovedLiteral_hk (s : Solver) (lit : Lit) : HK (s.markRemovedLiteral lit) = HK s := by
  unfold markRemovedLiteral; dsimp only; split
  · rfl
  · split <;> rfl

theorem activateLiteral_hk (s : Solver) (lit : Lit) : HK (s.activateLiteralP lit) = HK s := by
  unfold activateLiteralP; dsimp only; split
  · rfl
  · show HK (((s.activateCoreP (IDX lit)).markRemovedLiteral (STRIP lit)).markAddedLiteral (STRIP lit)) = HK s
    rw [← activateCore_hk s (IDX lit), ← markRemovedLiteral_hk (s.activateCoreP (IDX lit)) (STRIP lit)]; rfl

theorem activateLiteralsL_hk (L : List Lit) : ∀ s : Solver, HK (L.foldl activateLiteralP s) = HK s := by
  induction L with
  | nil => intro s; rfl
  | cons x L ih => intro s; rw [List.foldl_cons, ih]; exact activateLiteral_hk s x

theorem activateLiterals_hk (lits : Array Lit) (s : Solver) : HK (s.activateLiteralsP lits) = HK s := by
  unfold activateLiteralsP
  rw [← Array.foldl_toList]
  exact activateLiteralsL_hk _ _

theorem assign_hk (s : Solver) (probing : Bool) (k : UInt32) (b : Bool) (lit : Lit) (r : UInt32) :
    HK (s.assign probing k b lit r) = HK s := by
  unfold assign; dsimp only
  have : HK (if k == 0 then s.markFixedLiteral lit else s) = HK s := by
    split
    · exact markFixedLiteral_hk s lit
    · rfl
  generalize (if k == 0 then s.markFixedLiteral lit else s) = t at this
  exact this

theorem connectClause_hk (s : Solver) (ref : Ref) : HK (s.connectClause ref) = HK s := by
  unfold connectClause
  dsimp only [Id.run]
  apply forIn_range_all (fun _ t => HK t = HK s) _ _ ?_ _ rfl
  intro j t _ ht
  exact ⟨_, rfl, ht⟩

theorem markAddedLiterals_hk (lits : Array Lit) (s : Solver) : HK (s.markAddedLiterals lits) = HK s := by
  unfold markAddedLiterals
  rw [← Array.foldl_toList]
  generalize lits.toList = L
  induction L generalizing s with
  | nil => rfl
  | cons x L ih => rw [List.foldl_cons, ih]; rfl

theorem newLargeClause_hk (s : Solver) (o r : Bool) (g : UInt32) (lits : U32Vec) :
    HK (s.newLargeClause o r g lits).2 = HK s := by
  unfold newLargeClause
  dsimp only
  generalize s.arena.allocate r g lits = A
  obtain ⟨res, b⟩ := A
  cases res with
  | none => rfl
  | some res =>
    dsimp only
    have h1 : HK (if ({ s with arena := b } : Solver).watching then
        ({ s with arena := b } : Solver).watchReference (lits.get! 0) (lits.get! 1) res
        else ({ s with arena := b } : Solver).connectClause res) = HK s := by
      split
      · rfl
      · exact connectClause_hk _ _
    generalize (if ({ s with arena := b } : Solver).watching then
        ({ s with arena := b } : Solver).watchReference (lits.get! 0) (lits.get! 1) res
        else ({ s with arena := b } : Solver).connectClause res) = t at h1
    show HK ((if r then (if t.firstReducible == INVALID_REF then { t with firstReducible := res } else t)
      else { t.markAddedLiterals lits.toArray with lastIrredundant := res }).incClause o r false) = HK s
    split
    · split
      · exact h1
      · exact h1
    · exact (markAddedLiterals_hk _ _).trans h1

theorem newBinaryClauseAux_hk (s : Solver) (o w : Bool) (a b : Lit) :
    HK (s.newBinaryClauseAux o w a b) = HK s := by
  unfold newBinaryClauseAux
  dsimp only
  have h : HK (if w then s.watchBinary a b else s) = HK s := by split <;> rfl
  generalize (if w then s.watchBinary a b else s) = t at h
  exact h

theorem newClause_hk (s : Solver) (o r : Bool) (g : UInt32) (lits : U32Vec) :
    HK (s.newClause o r g lits).2 = HK s := by
  unfold newClause
  split
  · exact newBinaryClauseAux_hk _ _ _ _ _
  · exact newLargeClause_hk _ _ _ _ _

theorem backtrackLoop_hk (newLevel : UInt32) : ∀ (a : Asg) (s : Solver) (p q stop : Nat),
    HK (backtrackLoop a s newLevel p q stop).2.1 = HK s := by
  intro a s p q stop
  fun_induction backtrackLoop a s newLevel p q stop
  all_goals first
    | rfl
    | (rename_i ih; rw [ih]; done)
    | (rename_i ih; rw [ih]; dsimp (config := {zetaDelta := true}) only; split <;> (try split) <;>
        first | rfl | exact Heap.push_sizeF _ _)

theorem backtrackWithoutUpdatingPhases_hk (s : Solver) (l : UInt32) :
    HK (s.backtrackWithoutUpdatingPhases l) = HK s := by
  unfold backtrackWithoutUpdatingPhases
  split
  · rfl
  · dsimp only
    have h := backtrackLoop_hk l (s.shrinkFrames ((l.toNat + 1))).asg
      { s.shrinkFrames (l.toNat + 1) with asg := {} } ((s.frameTrailAt (UInt32.ofNat (l.toNat + 1))).toNat)
      ((s.frameTrailAt (UInt32.ofNat (l.toNat + 1))).toNat) (s.shrinkFrames (l.toNat + 1)).asg.trail.size
    generalize backtrackLoop _ _ _ _ _ _ = R at h ⊢
    obtain ⟨a, t, q⟩ := R
    exact h

theorem addTail_hk (s : Solver) (n : Nat) (r : Ref) : HK (s.addTail n r) = HK s := by
  have hA : ∀ (t : Solver) (a b : Lit), HK (t.addAssign n a b r) = HK t := by
    intro t a b; unfold addAssign; split
    · unfold assignBinary; dsimp only; split <;> exact assign_hk _ _ _ _ _ _
    · unfold assignReference; exact assign_hk _ _ _ _ _ _
  unfold addTail
  dsimp only
  repeat' split
  all_goals first | rfl | exact hA _ _ _ | exact backtrackWithoutUpdatingPhases_hk _ _

theorem clearClauseMarks_hk (s : Solver) (i : Nat) : HK (s.clearClauseMarks i) = HK s := by
  fun_induction clearClauseMarks s i with
  | case1 s i hi lit ih => exact ih
  | case2 => rfl

theorem addClauseBody_hk (s : Solver) : HK s.addClauseBodyP = HK s := by
  unfold addClauseBodyP
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  dsimp only
  have h1 := activateLiterals_hk s.clause.toArray s
  generalize s.activateLiteralsP s.clause.toArray = t at h1 ⊢
  split
  · exact h1
  split
  · have h2 : HK (t.originalUnit t.clause.back!) = HK t := assign_hk _ _ _ _ _ _
    generalize t.originalUnit t.clause.back! = u at h2 ⊢
    split
    · exact (searchPropagate_hk u).trans (h2.trans h1)
    · exact h2.trans h1
  · unfold newOriginalClause
    dsimp only
    generalize sortLiterals t.asg.values (fun idx => t.asg.aLevel.get! idx.toNat) (fun idx => t.asg.aTrail.get! idx.toNat) t.clause 0 t.clause.size = L
    have h3 := newClause_hk { t with clause := L } true false 0 L
    generalize Solver.newClause _ _ _ _ _ = R at h3 ⊢
    obtain ⟨res, u⟩ := R
    exact (addTail_hk _ _ _).trans (h3.trans h1)

theorem addClauseEnd_hk (s : Solver) : HK s.addClauseEndP = HK s := by
  unfold addClauseEndP
  dsimp only
  exact (clearClauseMarks_hk _ _).trans (addClauseBody_hk s)

end Solver
end LeanKissat
