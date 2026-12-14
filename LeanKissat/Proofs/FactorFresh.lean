import LeanKissat.Proofs.FactorInv
import LeanKissat.Proofs.CompactDec
import LeanKissat.Proofs.ImportAct
import LeanKissat.Proofs.ImportCap
import LeanKissat.Proofs.LearnRef

/-!
# The fresh variable of factorization (`kissat_fresh_literal`)

`kissat_fresh_literal` imports the external variable `SIZE_STACK (import)` as an extension
variable and activates it. On a state of the dense mode of factorization (`FI`) the import is
always new: it adds the internal variable `vars` (growing the per-variable arrays when
`kissat_enlarge_variables` exceeds `size`), maps it to the positive literal `2 * vars`, and the
activation makes it active and unassigned. Nothing else changes that the invariant reads: the
clauses, the watch lists, the values, the levels and the trail stay, and the new watch lists are
empty.

The states after the growth (`frGrown`) and after the new variable (`fvS`) are described
explicitly; the shadow `dsh` of dense mode commutes with every step, so the search invariant of the
shadow is carried along (`frg_searchInv`, `searchInv_fvS`, `searchInv_of_afr`). The new variable is
exported to the new external variable, which is positive when the import stack is not empty: a dense
state with a variable has imports (`FI.imports_pos`).
-/

namespace LeanKissat
namespace Solver
open Std.Sat

/-! ### `kissat_increase_size` on a general state -/

/-- The per-variable assignment arrays after `kissat_increase_size`. -/
def frGrownAsg (a : Asg) (n : Nat) : Asg :=
  { a with
    aLevel := growU32 a.aLevel n
    aTrail := growU32 a.aTrail n
    aReason := growU32 a.aReason n
    aBits := growBytes a.aBits n
    values := growBytes a.values (2 * n)
    phaseSaved := growBytes a.phaseSaved n }

/-- The state after `kissat_increase_size` when it enlarges the arrays. -/
def frGrown (s : Solver) (ns : UInt32) : Solver :=
  { s with
    asg := frGrownAsg s.asg ns.toNat
    flags := growU32 s.flags ns.toNat
    queue := s.queue.resizeLinks ns.toNat
    marks := growBytes s.marks (2 * ns.toNat)
    watches := s.watches ++ Array.replicate (2 * ns.toNat - s.watches.size) WVec.empty
    scores := s.scores.resize ns.toNat
    phaseBest := growBytes s.phaseBest ns.toNat
    phaseTarget := growBytes s.phaseTarget ns.toNat
    size := ns }

theorem increaseSize_frGrown (s : Solver) (ns : UInt32) (h : s.size.toNat < ns.toNat) :
    s.increaseSize ns = frGrown s ns := by
  unfold increaseSize
  rw [ite_eq_right (by simp only [ge_iff_le, UInt32.le_iff_toNat_le]; omega)]
  rfl

theorem fr_growBytes_get_eq (b : ByteArray) (n j : Nat) : (growBytes b n).get! j = b.get! j := by
  rw [growBytes_get]; split
  · rfl
  · exact (ByteArray.get!_oob _ _ ‹_›).symm

theorem fr_growU32_get_eq (a : U32Vec) (n j : Nat) : (growU32 a n).get! j = a.get! j := by
  rw [growU32_get]; split
  · rfl
  · rename_i h; rw [U32Vec.get!_eq, dite_eq_right h]; split <;> rfl

theorem fr_watches_get (ws : Array WVec) (k j : Nat) :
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

theorem frg_values (j : Nat) : (frGrown s ns).asg.values.get! j = s.asg.values.get! j := fr_growBytes_get_eq _ _ _
theorem frg_aLevel (j : Nat) : (frGrown s ns).asg.aLevel.get! j = s.asg.aLevel.get! j := fr_growU32_get_eq _ _ _
theorem frg_aReason (j : Nat) : (frGrown s ns).asg.aReason.get! j = s.asg.aReason.get! j := fr_growU32_get_eq _ _ _
theorem frg_aBits (j : Nat) : (frGrown s ns).asg.aBits.get! j = s.asg.aBits.get! j := fr_growBytes_get_eq _ _ _
theorem frg_flags (j : Nat) : (frGrown s ns).flags.get! j = s.flags.get! j := fr_growU32_get_eq _ _ _
theorem frg_marks (j : Nat) : (frGrown s ns).marks.get! j = s.marks.get! j := fr_growBytes_get_eq _ _ _

theorem frg_watchesOf : (frGrown s ns).watchesOf = s.watchesOf := funext fun _ => fr_watches_get _ _ _
theorem frg_isTrue : (frGrown s ns).IsTrue = s.IsTrue := by funext l; unfold IsTrue; rw [frg_values]
theorem frg_isFalse : (frGrown s ns).IsFalse = s.IsFalse := by funext l; unfold IsFalse; rw [frg_values]
theorem frg_lvl : (frGrown s ns).lvl = s.lvl := by funext l; unfold lvl; rw [frg_aLevel]
theorem frg_trailL : (frGrown s ns).trailL = s.trailL := rfl
theorem frg_entries : (frGrown s ns).entries = s.entries := by funext l; unfold entries; rw [frg_watchesOf]
theorem frg_reasonOf : (frGrown s ns).reasonOf = s.reasonOf := by
  funext l; unfold reasonOf reasonIdx; rw [frg_aReason]
theorem frg_binOf : (frGrown s ns).binOf = s.binOf := by
  funext l; unfold binOf isBinaryReason abit abits; rw [frg_aBits]
theorem frg_binWatched : (frGrown s ns).BinWatched = s.BinWatched := by
  funext a b; unfold BinWatched; rw [frg_entries]
theorem frg_inDB : (frGrown s ns).InDB = s.InDB := by
  funext c; unfold InDB; rw [frg_binWatched]; rfl
theorem frg_actF : actF (frGrown s ns).flags = actF s.flags := by funext v; unfold actF; rw [frg_flags]
theorem frg_fixF : fixF (frGrown s ns).flags = fixF s.flags := by funext v; unfold fixF; rw [frg_flags]
theorem frg_elimF : elimF (frGrown s ns).flags = elimF s.flags := by funext v; unfold elimF; rw [frg_flags]
theorem frg_asgF : asgF (frGrown s ns).asg = asgF s.asg := by funext v; unfold asgF; rw [frg_values]
theorem frg_nvF : nvF (frGrown s ns).flags (frGrown s ns).asg = nvF s.flags s.asg := by
  funext v; unfold nvF; rw [frg_actF, frg_asgF]
theorem frg_ante : (frGrown s ns).Ante = s.Ante := by
  funext l x; unfold Ante Before; rw [frg_isFalse, frg_lvl, frg_trailL]
theorem frg_invSAt (P : Nat) (c : List Lit) : (frGrown s ns).InvSAt P c ↔ s.InvSAt P c := by
  unfold InvSAt PropFalseAt; rw [frg_isTrue, frg_isFalse, frg_lvl, frg_trailL]; exact Iff.rfl

theorem frg_sinv {Φ : (Nat → Bool) → Prop} (h : SInv Φ s) : SInv Φ (frGrown s ns) := by
  have eT := frg_isTrue s ns
  have eF := frg_isFalse s ns
  have eL := frg_lvl s ns
  have eTr := frg_trailL s ns
  have eE := frg_entries s ns
  have hc := h.core
  have hW := h.ws
  have hcore : (frGrown s ns).Core := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold ValCons; rw [eT, eF]; exact hc.valCons
    · unfold TrueOnTrail; rw [eT, eTr, eL]; exact hc.trueOnTrail
    · unfold TrailTrue; rw [eTr, eT]; exact hc.trailTrue
    · unfold LvlVar; rw [eL]; exact hc.lvlVar
    · have := hc.sizes; unfold Sizes at *
      show 2 * s.vars.toNat ≤ (growBytes s.asg.values (2 * ns.toNat)).size ∧
        s.vars.toNat ≤ (growU32 s.asg.aLevel ns.toNat).size
      rw [growBytes_size, growU32_size]; omega
    · intro j; rw [frg_values]; exact hc.domain j
  have hl := h.levelOK
  refine ⟨hcore, ⟨?_, ?_, hl.sorted, hl.len, hl.framesLe, hl.propLe, hl.strict, hl.framesLt, hl.frames0, hl.fsz,
      DecOK.of_eq eT (fun l => congrFun (frg_binOf s ns) l) (fun l => congrFun (frg_reasonOf s ns) l) eL eTr rfl rfl rfl
        hl.dec, hl.usz, hl.uin,
      TPos.of_eq (by
          show (growU32 s.asg.aLevel ns.toNat).size ≤ (growU32 s.asg.aTrail ns.toNat).size
          rw [growU32_size, growU32_size]; have := hl.tpos.size; omega)
        eTr (fun l _ => by rw [eL]) (fun l _ => by unfold trailIdx; exact fr_growU32_get_eq _ _ _) hl.tpos⟩,
    ⟨?_, ?_, ?_, ?_, hW.delayed, ?_, hW.varsBound, by rw [eE]; exact hW.binCnt,
      fun l hl' => by rw [eE]; exact hW.high l hl'⟩, h.layout, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eT, eL]; exact hl.trueLe
  · rw [eTr, eL]; exact hl.pushLe
  · intro l; rw [frg_watchesOf]; exact hW.words l
  · rw [eE]; exact hW.refOK
  · intro r hr; rw [eE]; exact hW.live r hr
  · rw [frg_binWatched]; exact hW.bin
  · show 2 * s.vars.toNat ≤ (s.watches ++ Array.replicate (2 * ns.toNat - s.watches.size) WVec.empty).size
    have := hW.watchesSize; simp; omega
  · unfold ReasonOK ReasonAt Tight; rw [eT, eL, frg_binOf, frg_reasonOf, frg_ante]; exact h.reasons
  · unfold RootImplied; rw [eT, eL]; exact h.roots
  · have hr := h.rsizes
    unfold ReasonSizes at *
    refine ⟨?_, ?_, fun j hj => by rw [frg_values]; exact hr.2.2.1 j hj, hr.2.2.2.1, ?_⟩
    · show s.vars.toNat ≤ (growU32 s.asg.aReason ns.toNat).size
      rw [growU32_size]; have := hr.1; omega
    · show s.vars.toNat ≤ (growBytes s.asg.aBits ns.toNat).size
      rw [growBytes_size]; have := hr.2.1; omega
    · rw [ufCount_iff, eTr, eL]; exact (ufCount_iff s).mp hr.2.2.2.2
  · unfold DBImplied; rw [frg_inDB]; exact h.db
  · exact BinImplied.of_eq eT eL (frg_binOf s ns) (frg_reasonOf s ns) h.binImp

theorem frg_decF (hn : s.vars.toNat ≤ ns.toNat)
    (h : DecF s.flags s.asg s.vars.toNat s.queue s.scores s.stable) :
    DecF (frGrown s ns).flags (frGrown s ns).asg s.vars.toNat (frGrown s ns).queue (frGrown s ns).scores
      (frGrown s ns).stable := by
  have eN := frg_nvF s ns
  have hG : ∀ x, goodV (frGrown s ns).flags (frGrown s ns).asg s.vars.toNat x ↔
      goodV s.flags s.asg s.vars.toNat x := by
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
    rw [r3]; rw [frg_actF] at h1; rw [frg_asgF] at h2; exact h.complete hst v hv h1 h2
  · have e : asgF (frGrown s ns).asg = asgF s.asg := frg_asgF s ns
    rw [e]; exact (h.vq.resizeLinks hn).congr_A (fun i _ => by rw [frg_actF])
  · show (s.queue.resizeLinks ns.toNat).stamps.size = (s.queue.resizeLinks ns.toNat).prev.size
    rw [Solver.resizeLinks_stamps, f1, Queue.resizeVec_size, Queue.resizeVec_size]

theorem frg_actInv (hn : s.vars.toNat ≤ ns.toNat) (h : ActInv s) : ActInv (frGrown s ns) := by
  have hc := h.core
  have eA := frg_asgF s ns
  have eAc := frg_actF s ns
  have eFx := frg_fixF s ns
  have eEl := frg_elimF s ns
  have eN := frg_nvF s ns
  have eCA : ∀ n, cntAF (frGrown s ns).asg n = cntAF s.asg n := fun n => by unfold cntAF; rw [eA]
  have eCN : ∀ n, cntNF (frGrown s ns).flags (frGrown s ns).asg n = cntNF s.flags s.asg n := fun n => by
    unfold cntNF; rw [eN]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, frg_decF s ns hn h.dec, ?_, ?_⟩
  · rw [eCA, eCN]; exact hc.count
  · intro v hv h1 h2; rw [eAc]; rw [eA] at h1; rw [frg_aLevel] at h2; exact hc.shape v hv h1 h2
  · intro v h1; rw [eAc] at h1; exact hc.bound v h1
  · intro v hv; rw [eFx, eA, frg_aLevel]; exact hc.fixd v hv
  · intro v hv he; rw [eEl] at he; rw [eAc, eFx, eA]; exact hc.elim v hv he
  · show s.vars.toNat ≤ (growU32 s.flags ns.toNat).size; rw [growU32_size]; have := hc.fsize; omega
  · intro v hv; rw [eFx, eEl]; exact hc.hi v hv
  · intro v h1; rw [eFx] at h1; rw [eAc]; exact hc.fna v h1
  · unfold DBAct; rw [frg_inDB, eN]; exact h.db
  · exact h.units.mono rfl rfl rfl rfl rfl (fun x => by unfold fxK; rw [eFx, eEl])
      (fun l hl => by unfold RootTrue; rw [frg_isTrue, frg_lvl]; exact hl)
  · exact h.ext.of_nv' rfl rfl rfl rfl (fun v _ => by rw [eN])

/-- `kissat_increase_size` gives room for `ns` variables: the heap had capacity at most `size`, so
  `kissat_resize_heap` extends its position array to `ns`. -/
theorem frg_cap (hlt : s.size.toNat < ns.toNat) (h : CapS s) : CapS (frGrown s ns) := by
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

theorem frg_searchInv {Φ : (Nat → Bool) → Prop} (hn : s.vars.toNat ≤ ns.toNat) (hlt : s.size.toNat < ns.toNat)
    (h : SearchInv Φ s) : SearchInv Φ (frGrown s ns) := by
  refine ⟨frg_sinv s ns h.inv, fun c hc => ?_, fun i b hb => ?_, h.clauseEmpty, h.incons, h.watching,
    ImportOK.congr rfl rfl rfl rfl h.imp, ⟨fun j => by rw [frg_marks]; exact h.marks.1 j, ?_⟩,
    LLOK.congr rfl rfl h.ll, frg_actInv s ns hn h.act,
    ⟨h.x.li.congr rfl rfl, FROK.congr (s := s) rfl rfl h.x.fr, h.x.taut,
      fun a b hab => h.x.btaut a b (by rw [← frg_binWatched s ns]; exact hab),
      h.x.rclr.congr rfl⟩,
    h.levelsEmpty, h.shrinkEmpty, h.anaEmpty, frg_cap s ns hlt h.cap⟩
  · rw [frg_inDB] at hc; exact (frg_invSAt s ns _ c).mpr (h.invS c hc)
  · unfold abit abits; rw [frg_aBits]; exact h.clean i b hb
  · show 2 * s.vars.toNat ≤ (growBytes s.marks (2 * ns.toNat)).size
    rw [growBytes_size]; have := h.marks.2; omega

end G

/-! ### The shadow of dense mode along the steps -/

theorem zm_push (m : ByteArray) : (zm m).push 0 = zm (m.push 0) := by
  unfold zm
  rw [ByteArray.size_push, Array.replicate_succ]
  rfl

theorem zm_growBytes (m : ByteArray) (n : Nat) : zm (growBytes m n) = growBytes (zm m) n := by
  fun_induction growBytes m n with
  | case1 b h ih =>
    rw [ih]
    conv => rhs; unfold growBytes
    rw [ite_eq_left (by rw [zm_size]; exact h), zm_push]
  | case2 b h =>
    conv => rhs; unfold growBytes
    rw [ite_eq_right (by rw [zm_size]; exact h)]

theorem dsh_frGrown (s : Solver) (ns : UInt32) : dsh (frGrown s ns) = frGrown (dsh s) ns := by
  have h1 : zm (growBytes s.marks (2 * ns.toNat)) = growBytes (zm s.marks) (2 * ns.toNat) := zm_growBytes _ _
  have h2 : (s.watches ++ Array.replicate (2 * ns.toNat - s.watches.size) WVec.empty).map binOnly =
      s.watches.map binOnly ++ Array.replicate (2 * ns.toNat - (s.watches.map binOnly).size) WVec.empty := by
    rw [Array.map_append, Array.map_replicate, Array.size_map]; rfl
  unfold dsh frGrown
  dsimp only
  rw [h1, h2]

theorem dsh_newVar (s : Solver) (IL : U32Vec) (IB : ByteArray) (ST : Counters) (EM : U32Vec) :
    dsh (newVar s IL IB ST EM) = newVar (dsh s) IL IB ST EM := rfl

theorem dsh_activateCoreP (s : Solver) (idx : UInt32) : dsh (s.activateCoreP idx) = (dsh s).activateCoreP idx := rfl

theorem dsh_markAddedLiteral (s : Solver) (lit : Lit) :
    dsh (s.markAddedLiteral lit) = (dsh s).markAddedLiteral lit := rfl

theorem dsh_markRemovedLiteral (s : Solver) (lit : Lit) :
    dsh (s.markRemovedLiteral lit) = (dsh s).markRemovedLiteral lit := by
  unfold markRemovedLiteral
  have e : (dsh s).varFlags (IDX lit) = s.varFlags (IDX lit) := rfl
  simp only [e]
  by_cases h1 : (s.varFlags (IDX lit) &&& VarFlags.fixed != 0) = true
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : (s.varFlags (IDX lit) &&& VarFlags.eliminate == 0) = true
    · rw [ite_eq_left h2, ite_eq_left h2]; rfl
    · rw [ite_eq_right h2, ite_eq_right h2]

theorem dsh_activateLiteralP (s : Solver) (x : Lit) : dsh (s.activateLiteralP x) = (dsh s).activateLiteralP x := by
  unfold activateLiteralP
  have e : (dsh s).isActive (IDX x) = s.isActive (IDX x) := rfl
  simp only [e]
  by_cases h : s.isActive (IDX x) = true
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, dsh_markAddedLiteral, dsh_markRemovedLiteral, dsh_activateCoreP]

/-! ### The number of variables -/

/-- An injective map from `[0, n)` to `[0, m)`: `n ≤ m`. -/
theorem le_of_inj : ∀ (n m : Nat) (f : Nat → Nat), (∀ i < n, f i < m) →
    (∀ i < n, ∀ j < n, f i = f j → i = j) → n ≤ m
  | 0, _, _, _, _ => Nat.zero_le _
  | n + 1, m, f, hb, hi => by
    have hfn := hb n (by omega)
    have key := le_of_inj n (m - 1) (fun i => if f i = m - 1 then f n else f i)
      (fun i hi' => by
        split
        · rename_i h
          have : f n ≠ m - 1 := fun h' => by have := hi i (by omega) n (by omega) (h.trans h'.symm); omega
          omega
        · rename_i h; have := hb i (by omega); omega)
      (fun i hi' j hj hq => by
        split at hq <;> split at hq
        · rename_i h1 h2; exact hi i (by omega) j (by omega) (h1.trans h2.symm)
        · have := hi n (by omega) j (by omega) hq; omega
        · have := hi i (by omega) n (by omega) hq; omega
        · exact hi i (by omega) j (by omega) hq)
    omega

/-- The export of an internal variable is a positive imported external variable. -/
theorem export_lt {s : Solver} (hi : ImportOK s) {v : Nat} (hv : v < s.vars.toNat) :
    0 < (s.exportMap.get! v).toNat ∧ (s.exportMap.get! v).toNat < s.importLit.size := by
  refine ⟨(hi.2.1 v hv).1, ?_⟩
  rcases (hi.2.1 v hv).2 with h | h
  · exact hi.2.2.1.size _ h.1
  · exact (hi.1 _ h.1).1

/-- The export map is injective into the positive imported external variables: there are fewer
  internal variables than imports. -/
theorem vars_lt_imports {s : Solver} (hi : ImportOK s) :
    s.vars.toNat + 1 ≤ s.importLit.size ∨ s.vars.toNat = 0 := by
  have := le_of_inj s.vars.toNat (s.importLit.size - 1) (fun v => (s.exportMap.get! v).toNat - 1)
    (fun i hi' => by have := export_lt hi hi'; omega)
    (fun i hi' j hj hq => by
      have a := export_lt hi hi'; have b := export_lt hi hj
      exact hi.2.2.1.einj i hi' j hj (UInt32.toNat_inj.mp (by omega)))
  by_cases h0 : s.vars.toNat = 0
  · exact Or.inr h0
  · have := export_lt hi (v := 0) (by omega); omega

/-! ### `kissat_enlarge_variables (solver, vars + 1)` -/

theorem fr_doubleUntil_bounds (nv : Nat) : ∀ (n : Nat) (hn : 0 < n),
    nv ≤ doubleUntil nv n hn ∧ doubleUntil nv n hn < max (n + 1) (2 * nv) := by
  intro n hn
  fun_induction doubleUntil nv n hn with
  | case1 n hn h ih => omega
  | case2 n hn h => omega

/-- The new size of `kissat_enlarge_variables`. -/
def frNewSize (oldSize newVars : Nat) : Nat :=
  if oldSize == 0 then newVars
  else
    let start := if oldSize &&& (oldSize - 1) == 0 then 2 * oldSize else 2
    doubleUntil newVars (max start 1) (by omega)

theorem frNewSize_bounds (o nv : Nat) (h : o < nv) : nv ≤ frNewSize o nv ∧ frNewSize o nv ≤ 2 * nv := by
  unfold frNewSize
  split
  · omega
  · rename_i h0
    have h0' : o ≠ 0 := by simpa using h0
    dsimp only
    split
    · have := fr_doubleUntil_bounds nv (max (2 * o) 1) (by omega); omega
    · have := fr_doubleUntil_bounds nv (max 2 1) (by omega); omega

/-- `kissat_enlarge_variables (solver, vars + 1)` either has room or grows the arrays. -/
theorem fr_enlarge (s : Solver) (hsm : s.vars.toNat + 1 < 2 ^ 30) :
    (s.vars.toNat + 1 ≤ s.size.toNat ∧ s.enlargeVariables (s.vars + 1) = { s with vars := s.vars + 1 }) ∨
    (s.size.toNat < s.vars.toNat + 1 ∧ s.enlargeVariables (s.vars + 1) =
      { frGrown s (UInt32.ofNat (frNewSize s.size.toNat (s.vars.toNat + 1))) with vars := s.vars + 1 }) := by
  have hv : (s.vars + 1).toNat = s.vars.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
  by_cases hg : s.size.toNat < s.vars.toNat + 1
  · right
    refine ⟨hg, ?_⟩
    obtain ⟨b1, b2⟩ := frNewSize_bounds _ _ hg
    have hn : (UInt32.ofNat (frNewSize s.size.toNat (s.vars.toNat + 1))).toNat =
        frNewSize s.size.toNat (s.vars.toNat + 1) := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
    rw [← increaseSize_frGrown s _ (by rw [hn]; omega)]
    unfold enlargeVariables
    rw [ite_eq_right (by simp only [ge_iff_le, UInt32.le_iff_toNat_le]; omega)]
    dsimp only
    rw [ite_eq_left (by omega)]
    unfold frNewSize
    rw [hv]
  · left
    refine ⟨by omega, ?_⟩
    unfold enlargeVariables
    rw [ite_eq_right (by simp only [ge_iff_le, UInt32.le_iff_toNat_le]; omega)]
    dsimp only
    rw [ite_eq_right (by omega)]

/-! ### The import maps of the fresh variable -/

/-- The import bits after importing the new external variable `e` as an extension variable. -/
def fIB (s : Solver) (e : Nat) : ByteArray :=
  (growBytes s.importBits (e + 1)).set! e (ImportBits.extension ||| ImportBits.imported)

theorem fIB_get (s : Solver) (e j : Nat) (hb : s.importBits.size = e) :
    (fIB s e).get! j = if j = e then ImportBits.extension ||| ImportBits.imported else s.importBits.get! j := by
  unfold fIB
  rw [ByteArray.get!_set!]
  by_cases h : j = e
  · subst h; rw [ite_eq_left ⟨rfl, by rw [growBytes_size]; omega⟩, ite_eq_left rfl]
  · rw [ite_eq_right (fun h' => h h'.1.symm), ite_eq_right h, growBytes_get]
    split
    · rfl
    · rw [ByteArray.get!_oob _ _ (by omega)]

theorem fIB_size (s : Solver) (e : Nat) (hb : s.importBits.size = e) : (fIB s e).size = e + 1 := by
  unfold fIB; simp [growBytes_size]; omega

theorem newIL_size' (s : Solver) (e : Nat) (hl : s.importLit.size = e) : (newIL s e).size = e + 1 := by
  unfold newIL; simp [growU32_size]; omega

theorem newIL_get' (s : Solver) (e j : Nat) (hl : s.importLit.size = e) :
    (newIL s e).get! j = if j = e then 2 * s.vars else s.importLit.get! j := by
  by_cases h : j = e
  · subst h; rw [ite_eq_left rfl, newIL_get_self]
  · rw [ite_eq_right h]
    by_cases hj : j < s.importLit.size
    · exact newIL_get s e j h hj
    · unfold newIL
      rw [U32Vec.get!_set!_ne _ _ _ _ (Ne.symm h), growU32_get, ite_eq_right hj, ite_eq_right (by omega),
        U32Vec.get!_eq, dite_eq_right hj]

theorem newEM_get (s : Solver) (e v : Nat) (hs : s.exportMap.size = s.vars.toNat) :
    (newEM s e).get! v = if v = s.vars.toNat then UInt32.ofNat e else s.exportMap.get! v := by
  unfold newEM
  by_cases h : v = s.vars.toNat
  · subst h; rw [ite_eq_left rfl, U32Vec.get!_set!_self _ _ _ (by rw [growU32_size]; omega)]
  · rw [ite_eq_right h, U32Vec.get!_set!_ne _ _ _ _ (Ne.symm h), growU32_get]
    split
    · rfl
    · rw [ite_eq_right (by omega), U32Vec.get!_eq, dite_eq_right (by omega)]

theorem newEM_size (s : Solver) (e : Nat) (hs : s.exportMap.size = s.vars.toNat) :
    (newEM s e).size = s.vars.toNat + 1 := by
  unfold newEM; simp [growU32_size]; omega

/-! ### The import of the fresh variable -/

/-- `G` is `s` or `s` with the per-variable arrays grown by `kissat_increase_size`. -/
def GrowOf (s G : Solver) : Prop :=
  G = s ∨ ∃ ns : UInt32, s.size.toNat < ns.toNat ∧ s.vars.toNat ≤ ns.toNat ∧ G = frGrown s ns

/-- `import_literal (solver, SIZE_STACK (import), true)` on a state whose import bits cover the import
  literals: a new internal variable `vars` with the positive literal `2 * vars`. -/
theorem importLiteralAux_fresh (s : Solver) (hsz : s.importBits.size = s.importLit.size)
    (hsm : s.vars.toNat + 1 < 2 ^ 30) :
    ∃ G ST, GrowOf s G ∧ s.vars.toNat + 1 ≤ G.size.toNat ∧
      s.importLiteralAux (Int.ofNat s.importLit.size) true =
        (2 * s.vars, newVar G (newIL s s.importLit.size) (fIB s s.importLit.size) ST (newEM s s.importLit.size)) := by
  generalize he : s.importLit.size = e at hsz
  unfold importLiteralAux
  have hna : (Int.ofNat e).natAbs = e := rfl
  simp only [hna]
  have hA : s.adjustImports e =
      { s with importLit := growU32 s.importLit (e + 1), importBits := growBytes s.importBits (e + 1) } := by
    unfold adjustImports; rw [ite_eq_right (by omega)]
  rw [hA]
  have hb0 : (growBytes s.importBits (e + 1)).get! e = 0 := by
    rw [growBytes_get, ite_eq_right (by omega)]
  have hneg : ¬ (Int.ofNat e < 0) := Int.not_lt.mpr (Int.natCast_nonneg e)
  generalize hs1 :
    ({ s with importLit := growU32 s.importLit (e + 1), importBits := growBytes s.importBits (e + 1) } : Solver) = s1
  have e1 : s1.importBitsAt e = 0 := by rw [← hs1]; exact hb0
  have s1v : s1.vars = s.vars := by rw [← hs1]
  simp only [e1, UInt8.zero_and, bne_self_eq_false, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, hneg]
  unfold adjustExports
  dsimp only
  rcases fr_enlarge s1 (by rw [s1v]; exact hsm) with ⟨hle, hE⟩ | ⟨hlt, hE⟩
  · rw [hE]
    subst hs1
    refine ⟨s, _, Or.inl rfl, hle, Prod.ext ?_ rfl⟩
    exact newIL_get_self s e
  · rw [hE]
    subst hs1
    have hg : s.size.toNat < s.vars.toNat + 1 := hlt
    obtain ⟨b1, b2⟩ := frNewSize_bounds _ _ hg
    have hn : (UInt32.ofNat (frNewSize s.size.toNat (s.vars.toNat + 1))).toNat =
        frNewSize s.size.toNat (s.vars.toNat + 1) := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
    refine ⟨_, _, Or.inr ⟨UInt32.ofNat (frNewSize s.size.toNat (s.vars.toNat + 1)), by rw [hn]; omega,
      by rw [hn]; omega, rfl⟩, by show _ ≤ (UInt32.ofNat _).toNat; rw [hn]; omega, Prod.ext ?_ rfl⟩
    exact newIL_get_self s e

/-! ### The import bits of the fresh variable -/

theorem fIB_bits_imp : ((ImportBits.extension ||| ImportBits.imported) &&& ImportBits.imported) ≠ 0 := by decide

theorem fIB_bits_elim : ((ImportBits.extension ||| ImportBits.imported) &&& ImportBits.eliminated) = 0 := by decide

section FreshBits
variable {g t : Solver} {e : Nat} (ht : t.importBits = fIB g e) (hbs : g.importBits.size = e)
include ht hbs

theorem fresh_bits (j : Nat) :
    t.importBits.get! j = if j = e then ImportBits.extension ||| ImportBits.imported else g.importBits.get! j := by
  rw [ht, fIB_get g e j hbs]

theorem fresh_imported (j : Nat) : t.Imported j ↔ j = e ∨ g.Imported j := by
  unfold Imported; rw [fresh_bits ht hbs]
  by_cases h : j = e
  · rw [ite_eq_left h]
    exact ⟨fun _ => Or.inl h, fun _ => ⟨fIB_bits_imp, fIB_bits_elim⟩⟩
  · rw [ite_eq_right h]; exact ⟨Or.inr, fun h' => h'.resolve_left h⟩

theorem fresh_elim (j : Nat) : t.ElimImp j ↔ g.ElimImp j := by
  unfold ElimImp; rw [fresh_bits ht hbs]
  by_cases h : j = e
  · rw [ite_eq_left h, h, ByteArray.get!_oob _ _ (by omega)]
    exact ⟨fun h' => absurd fIB_bits_elim h'.2, fun h' => absurd (by decide) h'.1⟩
  · rw [ite_eq_right h]

theorem fresh_impBit (j : Nat) : t.ImpBit j ↔ j = e ∨ g.ImpBit j := by
  unfold ImpBit; rw [fresh_bits ht hbs]
  by_cases h : j = e
  · rw [ite_eq_left h]; exact ⟨fun _ => Or.inl h, fun _ => fIB_bits_imp⟩
  · rw [ite_eq_right h]; exact ⟨Or.inr, fun h' => h'.resolve_left h⟩

end FreshBits

/-! ### The search invariant of the new variable -/

/-- The state after importing the new external variable `e` as the internal variable `vars`. -/
abbrev fvS (g : Solver) (e : Nat) (ST : Counters) : Solver := newVar g (newIL g e) (fIB g e) ST (newEM g e)

/-- Room for the new variable. -/
theorem CapS.freshRoom {s : Solver} (h : CapS s) (hv : s.vars.toNat + 1 ≤ s.size.toNat)
    (hsm : s.vars.toNat + 1 < 2 ^ 30) : Room s := by
  unfold CapS at h
  exact ⟨hsm, by have := h.values; omega, by have := h.aLevel; omega, by have := h.aReason; omega,
    by have := h.aBits; omega, by have := h.watches; omega, by have := h.qprev; omega, by have := h.qnext; omega,
    by have := h.hpos; omega, by have := h.flags; omega⟩

theorem importOK_fvS {g : Solver} {e : Nat} (ST : Counters) (hok : ImportOK g) (hil : g.importLit.size = e)
    (hes : g.exportMap.size = g.vars.toNat) (hsm : g.vars.toNat + 1 < 2 ^ 30) (he0 : 0 < e) (he1 : e < 2 ^ 30) :
    ImportOK (fvS g e ST) := by
  have hbs : g.importBits.size = e := hok.2.2.1.bsize.trans hil
  have hv := newVar_vars g (newIL g e) (fIB g e) ST (newEM g e) (by omega)
  have hI := fresh_imported (g := g) (t := fvS g e ST) rfl hbs
  have hE := fresh_elim (g := g) (t := fvS g e ST) rfl hbs
  have hB := fresh_impBit (g := g) (t := fvS g e ST) rfl hbs
  have hIL : ∀ j, (fvS g e ST).importLit.get! j = if j = e then 2 * g.vars else g.importLit.get! j :=
    fun j => newIL_get' g e j hil
  have hEM : ∀ v, (fvS g e ST).exportMap.get! v = if v = g.vars.toNat then UInt32.ofNat e else g.exportMap.get! v :=
    fun v => newEM_get g e v hes
  have hILs : (fvS g e ST).importLit.size = e + 1 := newIL_size' g e hil
  have hiv : (IDX (2 * g.vars)).toNat = g.vars.toNat := by rw [two_mul_LIT]; exact IDX_LIT_toNat _ (by omega)
  have hx := hok.2.2.1
  have ltI : ∀ j, g.Imported j → j < e := fun j h => hil ▸ (hok.1 j h).1
  have ltB : ∀ j, g.ImpBit j → j < e := fun j h => hil ▸ hx.size j h
  have ltE : ∀ j, g.ElimImp j → j < e := fun j h => ltB j h.1
  have hEe : (UInt32.ofNat e).toNat = e := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  have hexp : ExportOK (fvS g e ST) := by
    intro v hvl
    rw [hv] at hvl
    rw [hEM v]
    by_cases h : v = g.vars.toNat
    · rw [ite_eq_left h, hEe]
      refine ⟨he0, Or.inr ⟨(hI e).mpr (Or.inl rfl), ?_⟩⟩
      rw [hIL e, ite_eq_left rfl, two_mul_LIT, h, UInt32.ofNat_toNat]
    · rw [ite_eq_right h]
      have hvs : v < g.vars.toNat := by omega
      obtain ⟨g1, g2⟩ := hok.2.1 v hvs
      refine ⟨g1, ?_⟩
      rcases g2 with g2 | ⟨g2, g3⟩
      · exact Or.inl ((hE _).mpr g2)
      · refine Or.inr ⟨(hI _).mpr (Or.inr g2), ?_⟩
        rw [hIL, ite_eq_right (by have := ltI _ g2; omega)]; exact g3
  have hext : ExtS (fvS g e ST) := by
    refine ⟨fun j hj => ?_, fun x hx' => ?_, fun x hx' hb => ?_, fun j hj => ?_, fun j j' hj hj' hq => ?_,
      fun i hi => ?_, fun j hj => hx.bnd j ((hE j).mp hj), fun v hv' w hw hq => ?_, ?_⟩
    · rw [hILs]; rcases (hB j).mp hj with h | h
      · omega
      · have := ltB j h; omega
    · obtain ⟨a, b⟩ := hx.lits x hx'; exact ⟨a, (hB _).mpr (Or.inr b)⟩
    · exact (hE _).mpr (hx.wit x hx' hb)
    · have hj' := (hE j).mp hj
      rw [hIL, ite_eq_right (by have := ltE j hj'; omega)]; exact hx.pos j hj'
    · have h1 := (hE j).mp hj
      have h2 := (hE j').mp hj'
      rw [hIL, hIL, ite_eq_right (by have := ltE j h1; omega), ite_eq_right (by have := ltE j' h2; omega)] at hq
      exact hx.inj j j' h1 h2 hq
    · obtain ⟨j, hj, hq⟩ := hx.surj i hi
      refine ⟨j, (hE j).mpr hj, ?_⟩
      rw [hIL, ite_eq_right (by have := ltE j hj; omega)]; exact hq
    · rw [hv] at hv' hw
      rw [hEM, hEM] at hq
      have lt : ∀ w, w < g.vars.toNat → (g.exportMap.get! w).toNat < e := fun w hw' => hil ▸ (export_lt hok hw').2
      by_cases h1 : v = g.vars.toNat <;> by_cases h2 : w = g.vars.toNat
      · omega
      · rw [ite_eq_left h1, ite_eq_right h2] at hq
        have := lt w (by omega); rw [← hq, hEe] at this; omega
      · rw [ite_eq_right h1, ite_eq_left h2] at hq
        have := lt v (by omega); rw [hq, hEe] at this; omega
      · rw [ite_eq_right h1, ite_eq_right h2] at hq
        exact hx.einj v (by omega) w (by omega) hq
    · show (fIB g e).size = (newIL g e).size
      rw [fIB_size g e hbs, newIL_size' g e hil]
  refine ⟨fun j hj => ?_, hexp, hext, hok.2.2.2.1, hok.2.2.2.2⟩
  rcases (hI j).mp hj with h | h
  · refine ⟨by rw [hILs]; omega, by rw [hIL, ite_eq_left h, hiv, hv]; omega, ?_⟩
    rw [fresh_bits (g := g) (t := fvS g e ST) rfl hbs, ite_eq_left h]; exact fIB_bits_elim
  · obtain ⟨a, b, c⟩ := hok.1 j h
    have hje : j ≠ e := by have := ltI j h; omega
    refine ⟨by rw [hILs]; omega, by rw [hIL, ite_eq_right hje, hv]; omega, ?_⟩
    rw [fresh_bits (g := g) (t := fvS g e ST) rfl hbs, ite_eq_right hje]; exact c

theorem unitsOK_fvS {g : Solver} {e : Nat} (ST : Counters) (hok : ImportOK g) (hu : UnitsOK g)
    (hil : g.importLit.size = e) (hsm : g.vars.toNat + 1 < 2 ^ 30) (he1 : e < 2 ^ 30)
    (hfx : fixF g.flags g.vars.toNat = false) (hel : elimF g.flags g.vars.toNat = false)
    (hexp : ExportOK (fvS g e ST)) : UnitsOK (fvS g e ST) := by
  obtain ⟨u0, u1, u2, u3, u4, u5⟩ := hu
  have hbs : g.importBits.size = e := hok.2.2.1.bsize.trans hil
  have hv := newVar_vars g (newIL g e) (fIB g e) ST (newEM g e) (by omega)
  have hI := fresh_imported (g := g) (t := fvS g e ST) rfl hbs
  have hE := fresh_elim (g := g) (t := fvS g e ST) rfl hbs
  have hIL : ∀ j, (fvS g e ST).importLit.get! j = if j = e then 2 * g.vars else g.importLit.get! j :=
    fun j => newIL_get' g e j hil
  have hEM : ∀ v, (fvS g e ST).exportMap.get! v = if v = g.vars.toNat then UInt32.ofNat e else g.exportMap.get! v :=
    fun v => newEM_get g e v u4
  have ltI : ∀ j, g.Imported j → j < e := fun j h => hil ▸ (hok.1 j h).1
  have hEe : (UInt32.ofNat e).toNat = e := UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)
  refine ⟨hexp, fun i hi => ?_, fun j hj => ?_, fun j hj => ?_, ?_, ?_⟩
  · obtain ⟨a1, a2⟩ := u1 i hi
    have hne : (u32ToInt (g.units.get! i)).natAbs ≠ e := by have := ltI _ a1; omega
    refine ⟨(hI _).mpr (Or.inr a1), ?_⟩
    have : (fvS g e ST).intLit (u32ToInt (g.units.get! i)) = g.intLit (u32ToInt (g.units.get! i)) := by
      unfold intLit; dsimp only; rw [hIL, ite_eq_right hne]
    show (fvS g e ST).RootTrue ((fvS g e ST).intLit (u32ToInt (g.units.get! i)))
    rw [this]; exact a2
  · rcases (hI j).mp hj with h | hj'
    · left
      refine ⟨g.vars.toNat, by rw [hv]; omega, ?_, hfx⟩
      rw [hEM, ite_eq_left rfl, hEe, h]
    · rcases u2 j hj' with ⟨x, hx, ex, fx⟩ | ⟨i, hi, ei⟩
      · left
        refine ⟨x, by rw [hv]; omega, ?_, fx⟩
        rw [hEM, ite_eq_right (by omega)]; exact ex
      · right; exact ⟨i, hi, ei⟩
  · rcases (hI j).mp hj with h | hj'
    · omega
    · exact u3 j hj'
  · show (newEM g e).size = (fvS g e ST).vars.toNat
    rw [hv, newEM_size g e u4]
  · intro v hv'
    rw [hv] at hv'
    rw [hEM]
    by_cases h : v = g.vars.toNat
    · rw [ite_eq_left h, hEe, hE, h]
      refine ⟨fun h' => ?_, fun h' => ?_⟩
      · have h'' : elimF g.flags g.vars.toNat = true := h'
        rw [hel] at h''; exact absurd h'' (by decide)
      · exact absurd h'.1 (by rw [ByteArray.get!_oob _ _ (by omega)]; decide)
    · rw [ite_eq_right h, hE]; exact u5 v (by omega)

theorem extAct_fvS {g : Solver} {e : Nat} (ST : Counters) (hok : ImportOK g) (ha : ExtAct g)
    (hil : g.importLit.size = e) : ExtAct (fvS g e ST) := by
  have hbs : g.importBits.size = e := hok.2.2.1.bsize.trans hil
  have hI := fresh_imported (g := g) (t := fvS g e ST) rfl hbs
  have hIL : ∀ j, (fvS g e ST).importLit.get! j = if j = e then 2 * g.vars else g.importLit.get! j :=
    fun j => newIL_get' g e j hil
  intro x hx' hi hlt
  have hb := (hok.2.2.1.lits x hx').2
  have hne : x.lit.natAbs ≠ e := by have := hil ▸ hok.2.2.1.size _ hb; omega
  have hi' : g.Imported x.lit.natAbs := ((hI _).mp hi).resolve_left hne
  rw [hIL, ite_eq_right hne]
  exact ha x hx' hi' (hok.1 _ hi').2.1

/-- The search invariant after importing the new external variable `e = SIZE_STACK (import)` into a
  state with room for one more variable. -/
theorem searchInv_fvS {Φ : (Nat → Bool) → Prop} {g : Solver} {e : Nat} (ST : Counters) (hS : SearchInv Φ g)
    (hil : g.importLit.size = e) (hv : g.vars.toNat + 1 ≤ g.size.toNat) (hsm : g.vars.toNat + 1 < 2 ^ 30)
    (he0 : 0 < e) (he1 : e < 2 ^ 30) : SearchInv Φ (fvS g e ST) := by
  have hr : Room g := hS.cap.freshRoom hv hsm
  have hes : g.exportMap.size = g.vars.toNat := hS.act.units.2.2.2.2.1
  have hI := importOK_fvS ST hS.imp hil hes hsm he0 he1
  have hm : 2 * (g.vars.toNat + 1) ≤ g.marks.size := by
    have hc := hS.cap; unfold CapS at hc; have := hc.marks; omega
  have hhi := hS.act.core.hi _ (Nat.le_refl _)
  refine ⟨sinv_newVar _ _ _ _ hS.inv hr, hS.invS, hS.clean, hS.clauseEmpty, hS.incons, hS.watching, hI,
    ⟨hS.marks.1, by rw [newVar_vars _ _ _ _ _ (by omega)]; exact hm⟩, hS.ll,
    actInv_newVar _ _ _ _ hS.inv hr hS.act
      (unitsOK_fvS ST hS.imp hS.act.units hil hsm he1 hhi.1 hhi.2 hI.2.1)
      (extAct_fvS ST hS.imp hS.act.ext hil),
    hS.x.congr (s := g) rfl rfl rfl, hS.levelsEmpty, hS.shrinkEmpty, hS.anaEmpty, hS.cap.newVar _ _ _ _ hv (by omega)⟩

/-- The decision queue and the heap cover one more never-activated variable. -/
theorem decF_succ {Φ : (Nat → Bool) → Prop} {s : Solver} (hs : SInv Φ s) (hr : Room s) (ha : ActInv s) :
    DecF s.flags s.asg (s.vars.toNat + 1) s.queue s.scores s.stable := by
  have hA0 : asgF s.asg s.vars.toNat = false := by
    unfold asgF; rw [hs.rsizes.2.2.1 _ (Nat.le_refl _)]; rfl
  have hF0 : actF s.flags s.vars.toNat = false := by
    cases e : actF s.flags s.vars.toNat
    · rfl
    · have := ha.core.bound _ e; omega
  have hN0 : nvF s.flags s.asg s.vars.toNat = true := by unfold nvF; rw [hA0, hF0]; rfl
  have hgood : ∀ x : UInt32, goodV s.flags s.asg (s.vars.toNat + 1) x ↔ goodV s.flags s.asg s.vars.toNat x := by
    intro x; unfold goodV
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_cases e : x.toNat = s.vars.toNat
      · rw [e, hN0] at h2; exact absurd h2 (by decide)
      · omega
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  have hd := ha.dec
  refine ⟨hd.queue.congr hgood, ⟨hr.qprev, hr.qnext⟩, hd.wf, hr.hpos, by have := hd.hvars; omega,
    fun v hv' => ?_, fun hst v hv' h1 h2 => ?_, hd.vq.succ hF0 ⟨hr.qprev, hr.qnext⟩, hd.ssize⟩
  · obtain ⟨a, b⟩ := hd.sound v hv'; exact ⟨by omega, b⟩
  · exact hd.complete hst v (by have := ha.core.bound v h1; omega) h1 h2

/-- Activation changes only flags, counters, queue, scores and the `unassigned` counter. -/
theorem searchInv_of_afr {Φ : (Nat → Bool) → Prop} {s t : Solver} (hb : SearchInv Φ s) (hA : AFr t s)
    (hasg : t.asg = { s.asg with unassigned := t.asg.unassigned }) (hact : ActInv t) (hsz : SzMono t s) :
    SearchInv Φ t := by
  have hS : Same t { s with asg := { s.asg with unassigned := t.asg.unassigned } } :=
    ⟨hasg, hA.arena, hA.watches, hA.delayed, hA.vars, hA.level, hA.frameTrail, hA.propagate, hA.options,
      hA.frameDecision, hA.frameUsed, hA.levels, hA.shrinkable, congrArg U32Vec.size (hA.analyzed)⟩
  have hsi : SInv Φ t := hS.sinv (sinv_unas s _ hb.inv)
  refine ⟨hsi, fun c hc => ?_, fun i b hb' => ?_, by rw [hA.clause]; exact hb.clauseEmpty,
    fun e => hb.incons (by rw [← hA.inconsistent]; exact e), by rw [hA.watching]; exact hb.watching,
    hb.imp.congr hA.importLit hA.importBits hA.vars hA.exportMap hA.extend hA.extended hA.eliminated hA.etrail
      hA.options,
    hb.marks.congr hA.marks hA.vars,
    hb.ll.congr hA.ll (by unfold refsL; rw [hA.arena]), hact, hb.x.congr hA.arena hA.watches hA.li,
    by rw [hA.levels]; exact hb.levelsEmpty, by rw [hA.shrinkable]; exact hb.shrinkEmpty,
    by rw [hA.analyzed]; exact hb.anaEmpty, hb.cap.mono hsz hA.vars⟩
  · unfold InvS; rw [hS.invSAt, hS.propagate]
    exact hb.invS c ((hS.inDB c).mp hc)
  · unfold abit abits; rw [hA.aBits]; exact hb.clean i b hb'

/-! ### The grown state -/

/-- The fields of `u` that the growth of the per-variable arrays keeps. -/
structure GF (u G : Solver) : Prop where
  vars : G.vars = u.vars
  arena : G.arena = u.arena
  wof : G.watchesOf = u.watchesOf
  values : ∀ j, G.asg.values.get! j = u.asg.values.get! j
  aLevel : ∀ j, G.asg.aLevel.get! j = u.asg.aLevel.get! j
  trail : G.asg.trail = u.asg.trail
  flags : ∀ j, G.flags.get! j = u.flags.get! j
  marks : ∀ j, G.marks.get! j = u.marks.get! j
  level : G.level = u.level
  incons : G.inconsistent = u.inconsistent
  watching : G.watching = u.watching
  propagate : G.propagate = u.propagate
  li : G.lastIrredundant = u.lastIrredundant
  fr : G.firstReducible = u.firstReducible
  oor : G.outOfResources = u.outOfResources
  extend : G.extend = u.extend
  importLit : G.importLit = u.importLit
  importBits : G.importBits = u.importBits
  exportMap : G.exportMap = u.exportMap

theorem GrowOf.gf {u G : Solver} (h : GrowOf u G) : GF u G := by
  rcases h with rfl | ⟨ns, -, -, rfl⟩
  · exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, frg_watchesOf _ _, frg_values _ _, frg_aLevel _ _, rfl, frg_flags _ _, frg_marks _ _, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem GrowOf.shd {Φ : (Nat → Bool) → Prop} {u G : Solver} (h : GrowOf u G) (hS : SearchInv Φ (dsh u)) :
    SearchInv Φ (dsh G) := by
  rcases h with rfl | ⟨ns, h1, h2, rfl⟩
  · exact hS
  · rw [dsh_frGrown]; exact frg_searchInv (dsh u) ns h2 h1 hS

/-! ### The dense state after the fresh variable -/

theorem liveRef_frame {u u1 : Solver} (ha : u1.arena = u.arena) : u1.LiveRef = u.LiveRef := by
  funext r; unfold LiveRef refsL; rw [ha]

theorem refsL_frame {u u1 : Solver} (ha : u1.arena = u.arena) : u1.refsL = u.refsL := by
  unfold refsL; rw [ha]

theorem clauseL_frame {u u1 : Solver} (ha : u1.arena = u.arena) : u1.clauseL = u.clauseL := by
  funext r; unfold clauseL; rw [ha]

theorem nvF_frame {u u1 : Solver} (hval : ∀ j, u1.asg.values.get! j = u.asg.values.get! j)
    (hf : ∀ j < u.vars.toNat, u1.flags.get! j = u.flags.get! j) {v : Nat} (hv : v < u.vars.toNat) :
    nvF u1.flags u1.asg v = nvF u.flags u.asg v := by
  unfold nvF actF asgF; rw [hf v hv, hval]

theorem inIrrDB_frame {s t : Solver} (hw : t.watchesOf = s.watchesOf) (ha : t.arena = s.arena) (c : List Lit) :
    t.InIrrDB c ↔ s.InIrrDB c := by
  unfold InIrrDB LiveRef refsL clauseL BinWatched entries; rw [hw, ha]

/-- The dense invariant carries over to a state with the same clauses, watch lists, values and trail,
  the same flags on the old variables and one more variable. -/
theorem DI.frame {Φ : (Nat → Bool) → Prop} {u u1 : Solver} (h : DI Φ (fun _ => True) 0 false u)
    (hsh : SearchInv Φ (dsh u1)) (ha : u1.arena = u.arena) (hw : u1.watchesOf = u.watchesOf)
    (hval : ∀ j, u1.asg.values.get! j = u.asg.values.get! j) (htr : u1.trailL = u.trailL)
    (hf : ∀ j < u.vars.toNat, u1.flags.get! j = u.flags.get! j) (hv : u1.vars.toNat = u.vars.toNat + 1)
    (hl : u1.level = u.level) (hinc : u1.inconsistent = u.inconsistent) (hwat : u1.watching = u.watching)
    (hli : u1.lastIrredundant = u.lastIrredundant) (hfr : u1.firstReducible = u.firstReducible) :
    DI Φ (fun _ => True) 0 false u1 := by
  have hLR := liveRef_frame ha
  have hRL := refsL_frame ha
  have hCL := clauseL_frame ha
  have hIT : u1.IsTrue = u.IsTrue := by funext l; unfold IsTrue; rw [hval]
  have hIF : u1.IsFalse = u.IsFalse := by funext l; unfold IsFalse; rw [hval]
  have hE : ∀ v < u.vars.toNat, elimF u1.flags v = elimF u.flags v := by
    intro v hv'; unfold elimF; rw [hf v hv']
  refine ⟨hsh, by rw [ha]; exact h.lay, by rw [hl]; exact h.level, by rw [hinc]; exact h.incons,
    by rw [hwat]; exact h.dense, Nat.zero_le _, fun h' => absurd h' (by decide), ?_, ?_, ?_, ?_, ?_, ?_,
    fun h' => absurd h' (by decide), ?_, ?_, CovP.of (S := fun _ => True) trivial, h.li.congr ha hli,
    h.fr.congr ha hfr, ?_, ?_, ?_⟩
  · intro l hl' w hw' hb
    rw [hw] at hw'
    rw [hRL, ha, hCL]
    by_cases hlt : l.toNat < 2 * u.vars.toNat
    · exact h.occ l hlt w hw' hb
    · rw [h.hiw l (by omega)] at hw'; exact absurd hw' List.not_mem_nil
  · intro l hl'; rw [hw]; exact h.hiw l (by omega)
  · intro r hr
    rw [hLR] at hr
    obtain ⟨a, b, c⟩ := h.live r hr
    refine ⟨by rw [ha]; exact a, by rw [hCL]; exact b, fun x hx => ?_⟩
    rw [hCL] at hx
    have := c x hx
    unfold ValidLit at *; omega
  · intro r hr; rw [hLR] at hr; rw [hCL]; exact h.db r hr
  · intro r hr hred x hx
    rw [hLR] at hr; rw [ha] at hred; rw [hCL] at hx
    rw [nvF_frame hval hf ((h.live r hr).2.2 x hx)]; exact h.act r hr hred x hx
  · intro r hr x hx
    rw [hLR] at hr; rw [hCL] at hx
    rcases h.ract r hr x hx with g | g
    · left; rw [nvF_frame hval hf ((h.live r hr).2.2 x hx)]; exact g
    · right; rw [hE _ ((h.live r hr).2.2 x hx)]; exact g
  · intro r hr hred
    rw [hLR] at hr; rw [ha] at hred
    unfold DGood; rw [hCL, hIT, hIF, htr]; exact h.good r hr hred
  · intro r hr hred
    rw [hLR] at hr; rw [ha] at hred
    unfold RGood FF; rw [hCL, hIT, hIF, htr, ha]; exact h.red r hr hred
  · intro r hr; rw [hLR] at hr; rw [hCL]; exact h.taut r hr
  · intro a b hab; unfold DBin at hab; rw [hw] at hab; exact h.btaut a b hab
  · intro r hr; rw [hLR] at hr; rw [ha]; exact h.rclr r hr

theorem FWL.frame {u u1 : Solver} (h : FWL u) (ha : u1.arena = u.arena) (hw : u1.watchesOf = u.watchesOf) :
    FWL u1 := by
  have hLR := liveRef_frame ha
  have hCL := clauseL_frame ha
  refine ⟨fun l => by rw [hw]; exact h.nodup l, fun l w hm hb => ?_⟩
  rw [hw] at hm
  obtain ⟨a, b, c, d⟩ := h.occ l w hm hb
  refine ⟨by rw [hLR]; exact a, by rw [ha]; exact b, by rw [hCL]; exact c, fun y hy => ?_⟩
  rw [hCL] at hy; rw [hw]; exact d y hy

theorem NV.frame {u u1 : Solver} (h : NV u) (hlive : ∀ r, u.LiveRef r → ∀ x ∈ u.clauseL r, u.ValidLit x)
    (ha : u1.arena = u.arena) (hval : ∀ j, u1.asg.values.get! j = u.asg.values.get! j)
    (hf : ∀ j < u.vars.toNat, u1.flags.get! j = u.flags.get! j) : NV u1 := by
  intro r hr x hx
  rw [liveRef_frame ha] at hr; rw [clauseL_frame ha] at hx
  rw [nvF_frame hval hf (hlive r hr x hx)]; exact h r hr x hx

/-- The binary view keeps the coverage when the clauses, the watch lists, the root values and the
  extension stack stay and the live imports keep their literals. -/
theorem covRel_frame {u u1 : Solver} (ha : u1.arena = u.arena) (hw : u1.watchesOf = u.watchesOf)
    (hval : ∀ j, u1.asg.values.get! j = u.asg.values.get! j)
    (hlv : ∀ j, u1.asg.aLevel.get! j = u.asg.aLevel.get! j)
    (hI : ∀ e, u.Imported e → u1.Imported e ∧ u1.importLit.get! e = u.importLit.get! e)
    (hx : u1.extend = u.extend) : CovRel (bv u) (bv u1) := by
  have hw' : (bv u1).watchesOf = (bv u).watchesOf := by funext l; rw [bv_watchesOf, bv_watchesOf, hw]
  have hDB : ∀ d, (bv u).InIrrDB d → (bv u1).InIrrDB d := fun d hd => (inIrrDB_frame hw' ha d).mpr hd
  have hRT : ∀ x, u.RootTrue x → u1.RootTrue x := by
    intro x hx'; unfold RootTrue IsTrue lvl at *; rw [hval, hlv]; exact hx'
  intro F hF
  unfold CovS extTop at *
  rw [show (bv u1).extend = (bv u).extend from hx]
  refine hF.mono (fun α hα => ?_)
  obtain ⟨τ, hτ, hag⟩ := hα
  refine ⟨τ, ⟨hτ.neg, fun d hd => hτ.irr d (hDB d hd), fun x hx' => hτ.roots x (hRT x hx')⟩,
    fun e he' => ?_⟩
  obtain ⟨a, b⟩ := hI e he'
  rw [hag e a]
  show τ (u1.importLit.get! e) = τ (u.importLit.get! e)
  rw [b]

/-! ### `kissat_fresh_literal` -/

theorem two_mul_ne_invalid (v : UInt32) : 2 * v ≠ INVALID_LIT := by
  intro h
  have h1 := congrArg UInt32.toNat h
  rw [UInt32.toNat_mul] at h1
  have h2 : INVALID_LIT.toNat = 4294967295 := rfl
  have h3 : (2 : UInt32).toNat = 2 := rfl
  rw [h2, h3] at h1
  omega

theorem external_max_var : EXTERNAL_MAX_VAR = 2 ^ 30 - 1 := by decide

/-- `kissat_fresh_literal` when the import stack is not full: the import of a new variable, then its
  activation. -/
theorem freshLiteral_eq (s : Solver) (h : FreshPre s) (hi : s.importLit.size < EXTERNAL_MAX_VAR)
    (hsz : s.importBits.size = s.importLit.size) (hsm : s.vars.toNat + 1 < 2 ^ 30) :
    ∃ G ST, GrowOf s G ∧ s.vars.toNat + 1 ≤ G.size.toNat ∧
      s.freshLiteral h = (2 * s.vars, (newVar G (newIL s s.importLit.size) (fIB s s.importLit.size) ST
        (newEM s s.importLit.size)).activateLiteralP (2 * s.vars)) := by
  obtain ⟨G, ST, hG, hs, hr⟩ := importLiteralAux_fresh s hsz hsm
  refine ⟨G, ST, hG, hs, ?_⟩
  unfold freshLiteral
  rw [dite_eq_right (by omega)]
  dsimp only
  rw [activateLiteral_eqP, hr]

/-- The number of variables of a dense state of factorization leaves room for a new variable. -/
theorem FI.vars_lt {Φ0 : (Nat → Bool) → Prop} {E : Solver} {Φ : (Nat → Bool) → Prop} {u : Solver}
    (hI : FI Φ0 E Φ u) (hi : u.importLit.size < EXTERNAL_MAX_VAR) : u.vars.toNat + 1 < 2 ^ 30 := by
  have hok : ImportOK u := hI.di.shd.imp
  rw [external_max_var] at hi
  rcases vars_lt_imports hok with h | h <;> omega

/-- A dense state of factorization with a variable has imported external variables. -/
theorem FI.imports_pos {Φ0 : (Nat → Bool) → Prop} {E : Solver} {Φ : (Nat → Bool) → Prop} {u : Solver}
    (hI : FI Φ0 E Φ u) (hv : 0 < u.vars.toNat) : 0 < u.importLit.size := by
  have := export_lt (s := u) hI.di.shd.imp hv; omega

/-- A dense state of factorization with an active variable has imported external variables. -/
theorem FI.imports_pos_of_active {Φ0 : (Nat → Bool) → Prop} {E : Solver} {Φ : (Nat → Bool) → Prop}
    {u : Solver} (hI : FI Φ0 E Φ u) {x : Lit} (hx : u.isActive (IDX x) = true) : 0 < u.importLit.size := by
  have h1 : (IDX x).toNat < u.vars.toNat := hI.di.shd.act.core.bound (IDX x).toNat hx
  exact hI.imports_pos (by omega)

/-- The facts of the fresh variable on the state after the import and the activation. -/
theorem frOut_fresh {Φ0 : (Nat → Bool) → Prop} {E : Solver} {Φ : (Nat → Bool) → Prop} {u G : Solver}
    (hI : FI Φ0 E Φ u) (ST : Counters) (hG : GrowOf u G) (hroom : u.vars.toNat + 1 ≤ G.size.toNat)
    (hp : 0 < u.importLit.size) (he : u.importLit.size < EXTERNAL_MAX_VAR) :
    FrOut Φ0 E Φ u ((newVar G (newIL u u.importLit.size) (fIB u u.importLit.size) ST
      (newEM u u.importLit.size)).activateLiteralP (2 * u.vars)) (2 * u.vars) := by
  have hsm := hI.vars_lt he
  rw [external_max_var] at he
  have hS := hI.di.shd
  have hok : ImportOK u := hS.imp
  have hbs : u.importBits.size = u.importLit.size := hok.2.2.1.bsize
  generalize hE : u.importLit.size = e at hp he hbs
  have hgf := hG.gf
  have hSG : SearchInv Φ (dsh G) := hG.shd hS
  have hGv : (dsh G).vars = u.vars := hgf.vars
  have hGs : (dsh G).importLit.size = e := by show G.importLit.size = e; rw [hgf.importLit, hE]
  have eIL : newIL u e = newIL (dsh G) e := by show _ = newIL G e; unfold newIL; rw [hgf.importLit, hgf.vars]
  have eIB : fIB u e = fIB (dsh G) e := by show _ = fIB G e; unfold fIB; rw [hgf.importBits]
  have eEM : newEM u e = newEM (dsh G) e := by show _ = newEM G e; unfold newEM; rw [hgf.exportMap, hgf.vars]
  have hr' : Room (dsh G) := hSG.cap.freshRoom (by rw [hGv]; exact hroom) (by rw [hGv]; exact hsm)
  generalize hr2 : newVar G (newIL u e) (fIB u e) ST (newEM u e) = r2
  have hdr : dsh r2 = fvS (dsh G) e ST := by rw [← hr2, dsh_newVar, eIL, eIB, eEM]
  have hN : SearchInv Φ (dsh r2) := by
    rw [hdr]
    exact searchInv_fvS ST hSG hGs (by rw [hGv]; exact hroom) (by rw [hGv]; exact hsm) hp (by omega)
  have r2v : r2.vars.toNat = u.vars.toNat + 1 := by
    rw [← hr2, newVar_vars _ _ _ _ _ (by rw [hgf.vars]; omega), hgf.vars]
  have r2f : ∀ j, r2.flags.get! j = u.flags.get! j := fun j => by rw [← hr2]; exact hgf.flags j
  have hfs : u.vars.toNat < r2.flags.size := by
    have h1 : (dsh G).vars.toNat + 1 ≤ (dsh G).flags.size := hr'.flags
    rw [hGv] at h1
    have h2 : u.vars.toNat + 1 ≤ r2.flags.size := by rw [← hr2]; exact h1
    omega
  have hA0 : actF u.flags u.vars.toNat = false := by
    cases h : actF u.flags u.vars.toNat
    · rfl
    · exact absurd (hS.act.core.bound _ h) (Nat.lt_irrefl _)
  have hV0 : u.asg.values.get! (2 * u.vars.toNat) = 0 := hS.inv.rsizes.2.2.1 _ (Nat.le_refl _)
  have hhi := hS.act.core.hi _ (Nat.le_refl _)
  rw [two_mul_LIT]
  have hIdx : IDX (LIT u.vars) = u.vars := IDX_LIT' _ (by omega)
  -- the search invariant of the shadow after the activation
  have hU1 : SearchInv Φ (dsh (r2.activateLiteralP (LIT u.vars))) := by
    rw [dsh_activateLiteralP]
    obtain ⟨hact, -, -, hA⟩ := activateLiteral_actInv (s := dsh r2) (x := LIT u.vars) hN.act
      (by rw [hIdx]; show u.vars.toNat < r2.vars.toNat; omega) (by rw [hIdx]; exact hfs)
      (by
        rw [hIdx]; unfold asgF
        show (r2.asg.values.get! (2 * u.vars.toNat) != 0) = false
        rw [← hr2]; show (G.asg.values.get! _ != 0) = false; rw [hgf.values, hV0]; rfl)
      (by show r2.vars.toNat < 2 ^ 30; omega)
      (by
        rw [hIdx]; unfold elimF
        show ((r2.flags.get! u.vars.toNat &&& VarFlags.eliminated) != 0) = false
        rw [r2f]; exact hhi.2)
    exact searchInv_of_afr hN hA (activateLiteral_asg _ _) hact (activateLiteral_sz _ _)
  have hna : r2.isActive u.vars = false := by
    show ((r2.flags.get! u.vars.toNat &&& VarFlags.active) != 0) = false
    rw [r2f]; exact hA0
  obtain ⟨a1, -, a3, a4⟩ := activateLiteral_spec r2 u.vars (by omega) hfs hna
  generalize hu1 : r2.activateLiteralP (LIT u.vars) = u1 at hU1 a1 a3 a4
  have f_arena : u1.arena = u.arena := a1.arena.trans (by rw [← hr2]; exact hgf.arena)
  have f_wof : u1.watchesOf = u.watchesOf := by
    have : u1.watchesOf = r2.watchesOf := by funext l; unfold watchesOf; rw [a1.watches]
    rw [this, ← hr2]; exact hgf.wof
  have f_val : ∀ j, u1.asg.values.get! j = u.asg.values.get! j := fun j => by
    rw [a1.values, ← hr2]; exact hgf.values j
  have f_lvl : ∀ j, u1.asg.aLevel.get! j = u.asg.aLevel.get! j := fun j => by
    rw [a1.aLevel, ← hr2]; exact hgf.aLevel j
  have f_tr : u1.trailL = u.trailL := by
    show u1.asg.trail.view = u.asg.trail.view
    rw [a1.trail, ← hr2]; show G.asg.trail.view = _; rw [hgf.trail]
  have f_flags : ∀ j, j ≠ u.vars.toNat → u1.flags.get! j = u.flags.get! j := fun j hj => by
    rw [a4 j hj, r2f]
  have f_marks : ∀ j, u1.marks.get! j = u.marks.get! j := fun j => by rw [a1.marks, ← hr2]; exact hgf.marks j
  have f_vars : u1.vars.toNat = u.vars.toNat + 1 := by rw [a1.vars]; exact r2v
  have f_level : u1.level = u.level := a1.level.trans (by rw [← hr2]; exact hgf.level)
  have f_incons : u1.inconsistent = u.inconsistent := a1.inconsistent.trans (by rw [← hr2]; exact hgf.incons)
  have f_watching : u1.watching = u.watching := a1.watching.trans (by rw [← hr2]; exact hgf.watching)
  have f_li : u1.lastIrredundant = u.lastIrredundant := (LKey.li a1.li).trans (by rw [← hr2]; exact hgf.li)
  have f_fr : u1.firstReducible = u.firstReducible :=
    (congrArg Prod.snd a1.li).trans (by rw [← hr2]; exact hgf.fr)
  have f_oor : u1.outOfResources = u.outOfResources := a1.outOfResources.trans (by rw [← hr2]; exact hgf.oor)
  have f_ext : u1.extend = u.extend := a1.extend.trans (by rw [← hr2]; exact hgf.extend)
  have f_IL : u1.importLit = newIL u e := a1.importLit.trans (by rw [← hr2]; rfl)
  have f_IB : u1.importBits = fIB u e := a1.importBits.trans (by rw [← hr2]; rfl)
  have f_act : actF u1.flags u.vars.toNat = true := by simpa [isActive, varFlags, actF] using a3
  have f_old : ∀ j < u.vars.toNat, u1.flags.get! j = u.flags.get! j := fun j hj => f_flags j (by omega)
  have hImp : ∀ e', u.Imported e' → u1.Imported e' ∧ u1.importLit.get! e' = u.importLit.get! e' := by
    intro e' he'
    have hlt : e' < e := hE ▸ (hok.1 e' he').1
    refine ⟨(fresh_imported f_IB hbs e').mpr (Or.inr he'), ?_⟩
    rw [f_IL, newIL_get' u e e' hE, ite_eq_right (by omega)]
  refine ⟨⟨DI.frame hI.di hU1 f_arena f_wof f_val f_tr f_old f_vars f_level f_incons f_watching f_li f_fr,
      hI.wl.frame f_arena f_wof, hI.nv.frame (fun r hr => (hI.di.live r hr).2.2) f_arena f_val f_old,
      by rw [f_tr]; exact hI.trail,
      hI.unsat, fun h => (hI.cov (by rw [← f_oor]; exact h)).trans
        (covRel_frame f_arena f_wof f_val f_lvl hImp f_ext)⟩,
    rfl, f_vars, f_arena, fun l _ => congrFun f_wof l,
    fun l hl => by rw [congrFun f_wof l]; exact hI.di.hiw l hl,
    fun v hv => by unfold actF; rw [f_flags v (by omega)], f_act, fun l _ => f_val _,
    by unfold asgF; rw [f_val, hV0]; rfl, f_marks, f_oor⟩

/-! ### The three facts of `kissat_fresh_literal` used by `apply_factoring` -/

/-- The precondition of `kissat_fresh_literal` holds in the dense state of factorization. -/
theorem fresh_pre {Φ0 : (Nat → Bool) → Prop} {E : Solver} {Φ : (Nat → Bool) → Prop} {u : Solver}
    (hI : FI Φ0 E Φ u) : FreshPre u := by
  intro hlt
  have hsm := hI.vars_lt hlt
  have hS := hI.di.shd
  have hok : ImportOK u := hS.imp
  obtain ⟨G, ST, hG, hroom, hr⟩ := importLiteralAux_fresh u hok.2.2.1.bsize hsm
  rw [hr]
  have hgf := hG.gf
  have hSG := hG.shd hS
  have hGv : (dsh G).vars = u.vars := hgf.vars
  have hr' : Room (dsh G) := hSG.cap.freshRoom (by rw [hGv]; exact hroom) (by rw [hGv]; exact hsm)
  have hD := decF_succ hSG.inv hr' hSG.act
  rw [hGv] at hD
  have hfl : u.vars.toNat + 1 ≤ G.flags.size := by have := hr'.flags; rw [hGv] at this; exact this
  have hv : (newVar G (newIL u u.importLit.size) (fIB u u.importLit.size) ST (newEM u u.importLit.size)).vars.toNat =
      u.vars.toNat + 1 := by
    rw [newVar_vars _ _ _ _ _ (by rw [hgf.vars]; omega), hgf.vars]
  refine ⟨⟨⟨?_, fun v hv' => ?_⟩, by rw [hv]; omega, by rw [hv]; exact hfl⟩, ?_⟩
  · rw [hv]; exact hD.ql
  · have := hSG.act.core.bound v hv'; rw [hGv] at this; rw [hv]; omega
  · rw [two_mul_LIT, IDX_LIT_toNat _ (by omega), hv]; omega

/-- `kissat_fresh_literal` returns `INVALID_LIT` only when it refuses, without changing the state. -/
theorem fresh_invalid {Φ0 : (Nat → Bool) → Prop} {E : Solver} {Φ : (Nat → Bool) → Prop} {u : Solver}
    (hI : FI Φ0 E Φ u) (h : FreshPre u) (hf : (u.freshLiteral h).1 = INVALID_LIT) : (u.freshLiteral h).2 = u := by
  by_cases hi : u.importLit.size ≥ EXTERNAL_MAX_VAR
  · unfold freshLiteral; rw [dite_eq_left hi]
  · exfalso
    have hlt : u.importLit.size < EXTERNAL_MAX_VAR := by omega
    obtain ⟨G, ST, -, -, hr⟩ := freshLiteral_eq u h hlt (hI.di.shd.imp : ImportOK u).2.2.1.bsize (hI.vars_lt hlt)
    rw [hr] at hf
    exact two_mul_ne_invalid _ hf

/-- `kissat_fresh_literal` returning a literal: the new variable `vars`, active and unassigned, with
  empty watch lists, and the dense state of factorization. The import stack is not empty: otherwise
  the new variable would export the external index `0` (a dense state with an active variable has
  imports, `FI.imports_pos_of_active`). -/
theorem fresh_spec {Φ0 : (Nat → Bool) → Prop} {E : Solver} {Φ : (Nat → Bool) → Prop} {u : Solver}
    (hI : FI Φ0 E Φ u) (h : FreshPre u) (hf : (u.freshLiteral h).1 ≠ INVALID_LIT) (hp : 0 < u.importLit.size) :
    FrOut Φ0 E Φ u (u.freshLiteral h).2 (u.freshLiteral h).1 := by
  by_cases hi : u.importLit.size ≥ EXTERNAL_MAX_VAR
  · exfalso; apply hf; unfold freshLiteral; rw [dite_eq_left hi]
  · have hlt : u.importLit.size < EXTERNAL_MAX_VAR := by omega
    obtain ⟨G, ST, hG, hroom, hr⟩ := freshLiteral_eq u h hlt (hI.di.shd.imp : ImportOK u).2.2.1.bsize
      (hI.vars_lt hlt)
    rw [hr]
    exact frOut_fresh hI ST hG hroom hp hlt

end Solver
end LeanKissat
