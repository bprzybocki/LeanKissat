import LeanKissat.Proofs.ProbeSpec
import LeanKissat.Proofs.CallGEq
import LeanKissat.Proofs.PropCert
import LeanKissat.Proofs.PropCertI

/-!
# The certificates of vivification

The code hooks `VivHooks` of `Search/Vivify.lean` for the invariants of the proofs on the models:
between the rounds the probing invariant (`PGood`), in the candidate loop the round invariant
(`VC`) with a schedule of distinct live candidates, at a candidate `VC` with the candidate live.
Every propagation runs on a state with the vivification invariant `VB` (assumptions and
instantiation, `propPreI_of_sinv`) or with the root invariant `SearchInvX` (learned units,
`propPre_of_sinv`), which bound the trail by the number of variables.
-/

namespace LeanKissat
namespace Solver
open _root_.LeanKissat.Arena

variable {Φ : (Nat → Bool) → Prop}

/-- The certificate of a propagation ignoring the candidate from a vivification state. -/
theorem VB.propPre {s0 t : Solver} (h : VB Φ s0 t) (cand : Ref) : PropPre (some cand) t :=
  propPreI_of_sinv (some cand) h.inv h.r0 h.unfl h.bok h.top

/-! ### The outcome: learning a unit and instantiation -/

/-- The certificate of learning a unit (the first part of `vivifyLearnUnit_spec`). -/
theorem learnUnitPre_of {s0 : Solver} {cand : Ref} {sorted : Array Lit} {implied : Lit}
    {conflict : Option CRef} {red : Bool} {u : Solver}
    (hI : OIn Φ s0 cand sorted implied conflict none red u) (hsz : u.clause.size = 1) : LearnUnitPre u cand := by
  have hV := hI.vb
  have hs := hV.inv
  have hla : conflict.isSome = true → u.level ≠ 0 := fun h => (hI.confL h).1
  have hview : u.clause.view = [u.clause.get! 0] := by
    apply List.ext_getElem (by simp [hsz])
    intro i h1 h2
    simp at h2; subst h2
    rw [U32Vec.getElem_view]; simp [U32Vec.get!_eq]; rw [dite_eq_left (by omega)]
  have hus : u.clause.get! 0 ∈ sorted.toList := hI.csub rfl _ (by rw [hview]; simp)
  obtain ⟨hucl, huv, hunv⟩ := hI.lit_db hus
  have huimp : Implied Φ [u.clause.get! 0] := by rw [← hview]; exact hI.cimp rfl
  obtain ⟨hVb, hB⟩ := hV.backtrack (L := 0) (Nat.zero_le _) (fun e => hI.prop (by
    cases hc : conflict with
    | none => rfl
    | some c => exact absurd e.symm (by rw [e] at hla; exact fun h => hla (by simp [hc]) (by rw [h]))))
  have hba := backtrack_anaSide u 0
  simp only [anaSide, Prod.mk.injEq] at hba
  unfold LearnUnitPre learnUnitState
  dsimp only
  generalize hb : u.backtrackWithoutUpdatingPhases 0 = b at hVb hB hba
  have hcb : b.clause.get! 0 = u.clause.get! 0 := by rw [hba.1]
  rw [hcb]
  generalize hx : u.clause.get! 0 = x at hus hucl huv hunv huimp hcb
  have hun : ¬ b.IsTrue x ∧ ¬ b.IsFalse x := by
    have hnr := hI.nroot x hus
    have hlv : ∀ l, b.lvl l = u.lvl l := fun l => by unfold lvl; rw [hB.aLevel]
    have h0 : ∀ l, b.IsTrue l → b.lvl l = 0 := fun l ht => by
      have := hVb.inv.levelOK.trueLe l ht; rw [hB.level] at this; simpa using this
    refine ⟨fun ht => hnr.2 ⟨hB.trueTo x ht, by rw [← hlv]; exact h0 x ht⟩, fun hf => hnr.1 ⟨?_, ?_⟩⟩
    · exact false_of_not_true hs.core (hB.trueTo _ (not_true_of_false hVb.inv.core hf))
    · rw [← hlv, ← hVb.inv.core.lvlVar]; exact h0 _ (not_true_of_false hVb.inv.core hf)
  have hX := hVb.toX hB.level hB.prop (hI.marks.congr hB.marks hba.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hvars : b.vars = u.vars := hba.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hxv : b.ValidLit x := by unfold ValidLit at *; rw [hvars]; exact huv
  have hliveb : b.LiveRef cand := by unfold LiveRef refsL; rw [hB.arena]; exact hI.live
  have hxcb : x ∈ b.clauseL cand := by unfold clauseL; rw [hB.arena]; exact hucl
  have hnvb := hVb.act.nv (Or.inl ⟨cand, hliveb, rfl⟩) hxcb hxv
  obtain ⟨hXL, -, -, -, hlvL, -, -, -⟩ := learnedUnitX hX hxv hun hnvb huimp
  generalize hL : b.learnedUnit x = L at hXL hlvL
  have hSM : SFr ({ L with iterating := true } : Solver) L := by sf_rfl
  have hXM := hXL.of_sfr hSM
  generalize hM : ({ L with iterating := true } : Solver) = M at hSM hXM
  have hlvM : M.level = 0 := by rw [← hM]; exact hlvL.trans hB.level
  have eM : M.arena = L.arena := by rw [← hM]
  have hliveM : M.LiveRef cand := by
    unfold LiveRef refsL at *; rw [eM]
    have : L.arena = b.arena := by rw [← hL]; unfold learnedUnit; exact assign_arena _ _ _ _ _ _
    rw [this]; exact hliveb
  obtain ⟨hXG, -⟩ := hXM.garbage hlvM hliveM
  exact propPre_of_sinv hXG.inv hXG.invS

/-- The certificate of instantiation (`inst_level`, and the first part of `inst_pre`). -/
theorem instPre_of {s0 : Solver} {cand : Ref} {sorted : Array Lit} {conflict : Option CRef} {red : Bool}
    {u : Solver} (hI : OIn Φ s0 cand sorted INVALID_LIT conflict none red u)
    (hshr : u.vivifyShrinkable sorted conflict.isSome = false) : InstPre u cand sorted := by
  have hsz := inst_level hI hshr
  refine ⟨hsz, ?_⟩
  have hV := hI.vb
  have hs := hV.inv
  have hlv : 2 < u.level.toNat := by have := hI.ssz; omega
  have hlit : sorted.back! ∈ sorted.toList := by
    have : sorted.back! = sorted[sorted.size - 1] := by
      simp only [Array.back!]; exact getElem!_pos sorted (sorted.size - 1) (by omega)
    rw [this]; exact Array.mem_toList_iff.mpr (Array.getElem_mem _)
  obtain ⟨hfl, hll⟩ := inst_last hI hsz
  generalize sorted.back! = lit at hlit hfl hll
  have hlt : (u.level - 1).toNat < u.level.toNat := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]; simp; omega
  obtain ⟨hVb, hB⟩ := hV.backtrack_lt hlt
  have hcb := hVb.inv.core
  have hun : ¬ (u.backtrackWithoutUpdatingPhases (u.level - 1)).IsTrue lit ∧
      ¬ (u.backtrackWithoutUpdatingPhases (u.level - 1)).IsFalse lit := by
    refine ⟨fun ht => true_not_false hs.core (hB.trueTo _ ht) hfl, fun hf => ?_⟩
    have hle := hVb.inv.levelOK.trueLe _ (not_true_of_false hcb hf)
    have eL : (u.backtrackWithoutUpdatingPhases (u.level - 1)).lvl = u.lvl := by funext z; simp [lvl, hB.aLevel]
    rw [hcb.lvlVar, eL, hll, hB.level] at hle
    omega
  have hba := backtrack_anaSide u (u.level - 1)
  simp only [anaSide, Prod.mk.injEq] at hba
  generalize hb : u.backtrackWithoutUpdatingPhases (u.level - 1) = b at hVb hB hba hun hcb
  obtain ⟨hlc, hlv', _⟩ := hI.lit_db hlit
  have hvars : b.vars = u.vars := hba.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlb : b.ValidLit lit := by unfold ValidLit at *; rw [hvars]; exact hlv'
  have hliveb : b.LiveRef cand := by unfold LiveRef refsL; rw [hB.arena]; exact hI.live
  have hlcb : lit ∈ b.clauseL cand := by unfold clauseL; rw [hB.arena]; exact hlc
  have hnvb := hVb.act.nv (Or.inl ⟨cand, hliveb, rfl⟩) hlcb hlb
  obtain ⟨hVa, -⟩ := hVb.assume hB.prop hlb hun hnvb
  exact hVa.propPre cand

/-- The certificates of the outcome analysis from its input. -/
theorem outPre_of_oin {s0 : Solver} {cand : Ref} {sorted : Array Lit} {implied : Lit}
    {conflict : Option CRef} {sub : Option CRef} {red : Bool} {u : Solver}
    (hI : OIn Φ s0 cand sorted implied conflict sub red u) : OutPre u cand sorted implied conflict sub := by
  intro hs
  subst hs
  refine ⟨fun _ hsz => learnUnitPre_of hI hsz, fun hshr hi => ?_⟩
  subst hi
  exact instPre_of hI hshr

/-! ### A candidate -/

/-- The start of a candidate (the first part of `vivifyClause_spec`): the facts about the marked
  state from which the assumptions start. -/
theorem cand_prefix {s0 t : Solver} (hC : VC Φ s0 t) (hoor : t.outOfResources = false) {cand : Ref}
    (hlive : t.LiveRef cand) (hW : t.OW cand) (counts : Array UInt32) {sorted0 : Array Lit}
    (hrl : t.vivifyRootLits (t.arena.lits cand) = some sorted0) (h2 : sorted0.size ≠ 2) :
    let sorted := Sorting.sortArrayG (moreOccurrences counts) (moreOccurrences_irrefl counts) sorted0
    let t2 := (INC! t vivify_checks).vivifyReasonBacktrack cand (t.arena.lits cand)
    let t3 := t2.vivifyMarkSorted sorted
    t3.Core ∧ MarksClean t2 ∧ t3.LiveRef cand ∧ (∀ l ∈ sorted.toList, l ∈ t3.clauseL cand) ∧
      (∀ l ∈ t3.clauseL cand, l ∈ sorted.toList ∨ (t3.IsFalse l ∧ t3.lvl l = 0)) ∧ sorted.toList.Nodup ∧
      (∀ l ∈ sorted.toList, ¬ (t3.IsFalse l ∧ t3.lvl l = 0) ∧ ¬ (t3.IsTrue l ∧ t3.lvl l = 0)) ∧
      3 ≤ sorted.size ∧ sorted.size < 2 ^ 32 ∧ (∀ x, vPos (t3.mark x) = true → x ∈ sorted.toList) ∧
      t3.clause.size = 0 ∧ t3.analyzed.size = 0 ∧ AI Φ s0 t3 sorted.toList 0 t3 ∧ NRc cand t3 ∧
      t3.outOfResources = false ∧ ∃ l ∈ sorted.toList, ¬ t3.IsFalse l := by
  have hs := hC.vb.inv
  have hc := hs.core
  have hlits : (t.arena.lits cand).toList = t.clauseL cand := by rw [lits_toList, ← clauseL_eq_litsL]
  dsimp only
  obtain ⟨hf, hnrt⟩ := rootLits_some hc hrl
  have h1 : ¬ sorted0.size ≤ 1 := by
    obtain ⟨h3, hnd, -⟩ := hs.ws.live cand hlive
    have h3' : 3 ≤ (t.clauseL cand).length := by unfold clauseL; simp; omega
    obtain ⟨w0, w1, x, rest, hcl⟩ : ∃ w0 w1 x rest, t.clauseL cand = w0 :: w1 :: x :: rest := by
      generalize t.clauseL cand = L at h3'
      match L, h3' with
      | [], h => simp at h
      | [_], h => simp at h
      | [_, _], h => simp at h
      | w0 :: w1 :: x :: rest, _ => exact ⟨w0, w1, x, rest, rfl⟩
    have hrow := hC.vb.r0 _ (Or.inl ⟨cand, hlive, rfl⟩)
    have hin : ∀ w, (w = w0 ∨ w = w1) → w ∈ sorted0.toList := by
      intro w hw
      have hm : w ∈ (t.arena.lits cand).toList := by
        rw [hlits, hcl]; rcases hw with rfl | rfl <;> simp
      rw [hf, List.mem_filter]
      refine ⟨hm, ?_⟩
      cases hn : vNeg (t.fixedValue w)
      · rfl
      · exfalso
        obtain ⟨a1, a2⟩ := (fixedNeg hc w).mp hn
        have hpf : t.PropFalseAt 0 w 0 :=
          ⟨a1, Or.inr ⟨not_mem_trail_of_lvl0 hs hC.vb.unfl a2, a2, rfl⟩⟩
        obtain ⟨y, hy, hyt, hyl⟩ := hrow.rootWatch hcl hw hpf a2
        exact hnrt y (by rw [hlits]; exact hy) ⟨hyt, by omega⟩
    have h01 : w0 ≠ w1 := by
      rw [hcl] at hnd; intro e; rw [e] at hnd; simp at hnd
    have := two_le_length_of_ne (hin w0 (Or.inl rfl)) (hin w1 (Or.inr rfl)) h01
    rw [Array.length_toList] at this; omega
  have P := pre_spec hC hoor hlive (fun l hl => hnrt l (by rw [hlits]; exact hl))
  generalize (INC! t vivify_checks).vivifyReasonBacktrack cand (t.arena.lits cand) = t2 at P ⊢
  have hperm := Sorting.sortArrayG_perm (moreOccurrences counts) (moreOccurrences_irrefl counts) sorted0
  generalize hsrt : Sorting.sortArrayG (moreOccurrences counts) (moreOccurrences_irrefl counts) sorted0 = sorted
  rw [hsrt] at hperm
  have hmem : ∀ l, l ∈ sorted.toList ↔ l ∈ (t.arena.lits cand).toList ∧ vNeg (t.fixedValue l) = false := by
    intro l; rw [hperm.mem_iff, hf, List.mem_filter]; simp
  have hnd0 : (t.arena.lits cand).toList.Nodup := by rw [hlits]; exact (hs.ws.live cand hlive).2.1
  have hsnd : sorted.toList.Nodup := hperm.nodup_iff.mpr (by rw [hf]; exact hnd0.filter _)
  have hssz : 3 ≤ sorted.size := by
    have := hperm.length_eq; simp at this; omega
  have hsz : sorted.size < 2 ^ 32 := by
    have e1 := hperm.length_eq; simp at e1
    have e2 : sorted0.toList.length ≤ (t.arena.lits cand).toList.length := by rw [hf]; exact List.length_filter_le _ _
    rw [lits_toList] at e2; simp [litsL] at e2
    have := (t.arena.size cand).toNat_lt; simp at e2 this; omega
  have hC2 := P.vc
  have hcl2 : t2.clauseL cand = t.clauseL cand := P.cl
  generalize ht3 : t2.vivifyMarkSorted sorted = t3
  have e3 : t3.asg = t2.asg ∧ t3.arena = t2.arena ∧ t3.level = t2.level ∧ t3.outOfResources = t2.outOfResources := by
    rw [← ht3]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hV3 : VB Φ s0 t3 := by
    rw [← ht3]; exact hC2.vb.of_marks _ (Nat.le_of_eq (vivifyMarkSorted_marks_size t2 sorted).symm)
  have hc3 := hV3.inv.core
  have hlive3 : t3.LiveRef cand := by unfold LiveRef refsL; rw [e3.2.1]; exact P.live
  have hcl3 : t3.clauseL cand = t.clauseL cand := by unfold clauseL; rw [e3.2.1]; exact hcl2
  have hsub3 : ∀ l ∈ sorted.toList, l ∈ t3.clauseL cand := by
    intro l hl; rw [hcl3, ← hlits]; exact ((hmem l).mp hl).1
  have eT3 : ∀ l, t3.IsTrue l ↔ t2.IsTrue l := fun l => by unfold IsTrue; rw [e3.1]
  have eF3 : ∀ l, t3.IsFalse l ↔ t2.IsFalse l := fun l => by unfold IsFalse; rw [e3.1]
  have eL3 : ∀ l, t3.lvl l = t2.lvl l := fun l => by unfold lvl; rw [e3.1]
  have hcov3 : ∀ l ∈ t3.clauseL cand, l ∈ sorted.toList ∨ (t3.IsFalse l ∧ t3.lvl l = 0) := by
    intro l hl
    rw [hcl3, ← hlits] at hl
    by_cases hn : vNeg (t.fixedValue l) = true
    · obtain ⟨a1, a2⟩ := (fixedNeg hc l).mp hn
      obtain ⟨b1, b2⟩ := P.rootF l a1 a2
      exact Or.inr ⟨(eF3 l).mpr b1, by rw [eL3]; exact b2⟩
    · exact Or.inl ((hmem l).mpr ⟨hl, by simpa using hn⟩)
  have hnroot3 : ∀ l ∈ sorted.toList, ¬ (t3.IsFalse l ∧ t3.lvl l = 0) ∧ ¬ (t3.IsTrue l ∧ t3.lvl l = 0) := by
    intro l hl
    obtain ⟨hl1, hl2⟩ := (hmem l).mp hl
    refine ⟨fun ⟨a1, a2⟩ => ?_, fun ⟨a1, a2⟩ => hnrt l hl1 (P.rootT l ⟨(eT3 l).mp a1, by rw [← eL3]; exact a2⟩)⟩
    have hrt := P.rootT (NOT l) ⟨not_true_of_false hC2.vb.inv.core ((eF3 l).mp a1),
      by rw [hC2.vb.inv.core.lvlVar, ← eL3]; exact a2⟩
    have := (fixedNeg hc l).mpr ⟨false_of_not_true hc hrt.1, by rw [← hc.lvlVar]; exact hrt.2⟩
    rw [this] at hl2; simp at hl2
  have hMK : ∀ x, vPos (t3.mark x) = true → x ∈ sorted.toList := by
    rw [← ht3]; exact markSorted_mk t2 sorted hC2.marks
  have hclean3 : ∀ v b, AnaBit b → t3.abit v b = false := by
    intro v b hb; unfold abit abits; rw [e3.1]; exact hC2.clean v b hb
  have hAI : AI Φ s0 t3 sorted.toList 0 t3 :=
    ⟨hV3, by rw [← ht3]; exact hC2.prop, VR.refl t3 hclean3, fun j hj1 hj2 => by omega, fun l hl => by simp at hl,
      fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
  have hnr3 : NRc cand t3 := by
    intro l hl h0 hb; have := P.nr l
    unfold IsTrue lvl binOf isBinaryReason abit abits reasonOf reasonIdx at *; rw [e3.1] at *; exact this hl h0 hb
  -- the candidate is not falsified: one of the sorted literals is not false
  have hNF : ∃ l ∈ sorted.toList, ¬ t3.IsFalse l := by
    have h2l : 2 ≤ (t3.clauseL cand).length := by
      obtain ⟨h3, -, -⟩ := hs.ws.live cand hlive
      rw [hcl3]; unfold clauseL; simp; omega
    have hW3 : t3.OW cand := (P.ow cand hW).congr e3.1 (by unfold clauseL; rw [e3.2.1])
    obtain ⟨x, hx, hxf⟩ := hW3.nonFalse hc3 h2l
    rcases hcov3 x hx with h | ⟨h, _⟩
    · exact ⟨x, h, hxf⟩
    · exact absurd h hxf
  exact ⟨hc3, hC2.marks, hlive3, hsub3, hcov3, hsnd, hnroot3, hssz, hsz, hMK,
    by rw [← ht3]; exact hC2.clauseEmpty, by rw [← ht3]; exact hC2.anaEmpty, hAI, hnr3, by rw [e3.2.2.2]; exact P.oor,
    hNF⟩

/-- The certificate of the deduction of a candidate (as in `vivifyClause_spec`). -/
theorem deduce_preV {s0 t : Solver} (hC : VC Φ s0 t) (hoor : t.outOfResources = false) {cand : Ref}
    (hlive : t.LiveRef cand) (hW : t.OW cand) (counts : Array UInt32) {sorted0 : Array Lit}
    (hrl : t.vivifyRootLits (t.arena.lits cand) = some sorted0) (h2 : sorted0.size ≠ 2) :
    let sorted' := Sorting.sortArrayG (moreOccurrences counts) (moreOccurrences_irrefl counts) sorted0
    let A := vivifyAssumeLoopG cand sorted' 0 0
      (((INC! t vivify_checks).vivifyReasonBacktrack cand (t.arena.lits cand)).vivifyMarkSorted sorted')
    let implied := if A.implied != INVALID_LIT then A.s.vivifyBetterImplied sorted' else INVALID_LIT
    VDPre A.s cand A.conflict implied := by
  have K := cand_prefix hC hoor hlive hW counts hrl h2
  dsimp only at K ⊢
  generalize (INC! t vivify_checks).vivifyReasonBacktrack cand (t.arena.lits cand) = t2 at K ⊢
  generalize Sorting.sortArrayG (moreOccurrences counts) (moreOccurrences_irrefl counts) sorted0 = sorted at K ⊢
  generalize ht3 : t2.vivifyMarkSorted sorted = t3 at K ⊢
  obtain ⟨-, -, hlive3, hsub3, hcov3, -, hnroot3, -, hsz, hMK, hcl0, han0, hAI, hnr3, -, hNF⟩ := K
  have hAout := (assumeLoop_spec hlive3 hsub3 hMK hsz 0 0 t3 rfl (Nat.zero_le _) hAI hnr3 (Or.inr hNF)
    (fun _ _ _ h => h)).1
  generalize vivifyAssumeLoopG cand sorted 0 0 t3 = A at hAout ⊢
  exact ded_vdpre hAout hlive3 hcov3 hnroot3 hsub3 hcl0 han0

/-- The certificate of the outcome analysis of a candidate (as in `vivifyClause_spec`), for all
  certificates of the assumption loop and of the deduction. -/
theorem mid_pre {s0 t : Solver} (hC : VC Φ s0 t) (hoor : t.outOfResources = false) {cand : Ref}
    (hlive : t.LiveRef cand) (hW : t.OW cand) (counts : Array UInt32) {sorted0 : Array Lit}
    (hrl : t.vivifyRootLits (t.arena.lits cand) = some sorted0) (h2 : sorted0.size ≠ 2) {sorted' : Array Lit}
    (hsrt : sorted' = Sorting.sortArrayG (moreOccurrences counts) (moreOccurrences_irrefl counts) sorted0)
    (hS : AssumePre cand sorted' 0 0
      (((INC! t vivify_checks).vivifyReasonBacktrack cand (t.arena.lits cand)).vivifyMarkSorted sorted')) :
    let A := vivifyAssumeLoop cand sorted' 0 0
      (((INC! t vivify_checks).vivifyReasonBacktrack cand (t.arena.lits cand)).vivifyMarkSorted sorted') hS
    let implied := if A.implied != INVALID_LIT then A.s.vivifyBetterImplied sorted' else INVALID_LIT
    ∀ hD : VDPre A.s cand A.conflict implied,
    OutPre ((A.s.vivifyDeduce cand A.conflict implied hD).1.vivifyUnmarkSorted sorted') cand sorted' implied A.conflict
      (A.s.vivifyDeduce cand A.conflict implied hD).2.1 := by
  subst hsrt
  have K := cand_prefix hC hoor hlive hW counts hrl h2
  dsimp only at K ⊢
  rw [vivifyAssumeLoop_eqG]
  generalize (INC! t vivify_checks).vivifyReasonBacktrack cand (t.arena.lits cand) = t2 at K ⊢
  generalize Sorting.sortArrayG (moreOccurrences counts) (moreOccurrences_irrefl counts) sorted0 = sorted at K ⊢
  generalize ht3 : t2.vivifyMarkSorted sorted = t3 at K ⊢
  obtain ⟨hc3, hm2, hlive3, hsub3, hcov3, hsnd, hnroot3, hssz, hsz, hMK, hcl0, han0, hAI, hnr3, hoor3, hNF⟩ := K
  obtain ⟨hAout, hAX⟩ := assumeLoop_spec hlive3 hsub3 hMK hsz 0 0 t3 rfl (Nat.zero_le _) hAI hnr3 (Or.inr hNF)
    (fun _ _ _ h => h)
  generalize vivifyAssumeLoopG cand sorted 0 0 t3 = A at hAout hAX ⊢
  have hOI := ded_oin hAout hc3 (by rw [← ht3]) (by rw [← ht3]; rfl) hm2 hlive3 hsub3 hcov3 hsnd hnroot3 hssz hMK
    hcl0 han0 hoor3 (fun hi => by simpa using hAX.1 hi)
  dsimp only at hOI ⊢
  intro hD
  exact outPre_of_oin (hOI hD).1

/-! ### The assumption loop -/

section Assume
variable {s0 s : Solver} {cand : Ref} {sorted : Array Lit}

/-- The backtrack of the assumption loop keeps its invariant (`AI.prep`). -/
theorem AI.prepBt {t : Solver} {i : Nat} (h : AI Φ s0 s sorted.toList i t) (lv : UInt32) (hlv : lv.toNat = i)
    (hnr : NRc cand t) :
    AI Φ s0 s sorted.toList i (assumeBt t lv) ∧ (assumeBt t lv).level.toNat ≤ i ∧ NRc cand (assumeBt t lv) := by
  have h1 := h.prep lv hlv
  have h2 := hnr.prep h lv hlv
  simp only [dite_eq_ite] at h1 h2
  exact ⟨h1.1, h1.2, h2⟩

/-- The certificate of an assumption from the invariant of the assumption loop. -/
theorem AI.assumePre {t : Solver} {i : Nat} (h : AI Φ s0 s sorted.toList i t) (hlive : s.LiveRef cand)
    (hsub : ∀ l ∈ sorted.toList, l ∈ s.clauseL cand) (hi : i < sorted.size)
    (hun : ¬ t.IsTrue sorted[i] ∧ ¬ t.IsFalse sorted[i]) : PropPre (some cand) (t.internalAssume (NOT sorted[i])) := by
  have hc := h.vb.inv.core
  obtain ⟨hv, hn⟩ := h.rel.cand_lit h.vb hlive (hsub _ (Array.getElem_mem_toList hi))
  have hun' : ¬ t.IsTrue (NOT sorted[i]) ∧ ¬ t.IsFalse (NOT sorted[i]) :=
    ⟨fun e => hun.2 (false_of_not_true hc e), fun e => hun.1 (by
      have := not_true_of_false hc e; rwa [NOT_NOT] at this)⟩
  obtain ⟨hV3, -⟩ := h.vb.assume h.prop (validLit_not hv) hun' (by rw [IDX_NOT]; exact hn)
  exact hV3.propPre cand

/-- The invariant of the assumption loop along its reachable states. -/
theorem assumeReach_ai (hlive : s.LiveRef cand) (hsub : ∀ l ∈ sorted.toList, l ∈ s.clauseL cand)
    (hsz : sorted.size < 2 ^ 32) {i : Nat} {lv : UInt32} {t : Solver} {j : Nat} {l : UInt32} {u : Solver}
    (r : AssumeReach cand sorted i lv t j l u) :
    lv.toNat = i → i ≤ sorted.size → AI Φ s0 s sorted.toList i t → NRc cand t →
    l.toNat = j ∧ AI Φ s0 s sorted.toList j u ∧ NRc cand u := by
  induction r with
  | here => intro hlv _ hI hnr; exact ⟨hlv, hI, hnr⟩
  | @reuse i lv t j l u hi hr r ih =>
    intro hlv _ hI hnr
    have hlv' : (lv + 1).toNat = i + 1 := by rw [UInt32.toNat_add]; simp; omega
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
    obtain ⟨hlt, hfd⟩ := hr
    have hlt' : i < t.level.toNat := by rw [← hlv]; exact UInt32.lt_iff_toNat_lt.mp hlt
    have hfd' : t.frameDecision.get! (i + 1) = NOT sorted[i] := by rw [← hlv']; exact hfd
    exact ih hlv' (by omega) (((hI.reuse (by simpa using hi) hlt' hfd').stats _).stats _) hnr
  | @neg i lv t j l u hi hr hv r ih =>
    intro hlv _ hI hnr
    have hlv' : (lv + 1).toNat = i + 1 := by rw [UInt32.toNat_add]; simp; omega
    obtain ⟨hI1, hle, hnr1⟩ := hI.prepBt lv hlv hnr
    have hf : (assumeBt t lv).IsFalse sorted[i] := (vNeg_value hI1.vb.inv.core _).mp hv
    exact ih hlv' (by omega) (hI1.skip hle (by simpa using hi) hf) hnr1
  | @prop i lv t j l u hi hr hn hp h hc hm r ih =>
    intro hlv _ hI hnr
    have hlv' : (lv + 1).toNat = i + 1 := by rw [UInt32.toNat_add]; simp; omega
    obtain ⟨hI1, hle, hnr1⟩ := hI.prepBt lv hlv hnr
    have hv0 : (assumeBt t lv).value sorted[i] = 0 := vZero' _ hp hn
    have hun := (value_zero hI1.vb.inv.core _).mp hv0
    have hI2 : AI Φ s0 s sorted.toList i (INC! (assumeBt t lv) vivify_probes) := hI1.stats _
    obtain ⟨a1, a2, a3, -, a5, a6, a8, a7⟩ := hI2.assumeProp hle hlive hsub (by simpa using hi) hun
      (hnr1.stats _)
    have e := probingPropagate_eqG (assumeState t lv sorted[i]) (some cand) true h
    rw [e] at hc
    apply ih hlv' (by omega)
    · rw [e]; exact ⟨a1, a3.done hc, a2, fun j hj1 _ hj3 => a5 j hj1 hj3, a6, a8⟩
    · rw [e]; exact a7

/-- The certificate of the assumption loop from its start. -/
theorem assumePre_of (hlive : s.LiveRef cand) (hsub : ∀ l ∈ sorted.toList, l ∈ s.clauseL cand)
    (hsz : sorted.size < 2 ^ 32) (hI : AI Φ s0 s sorted.toList 0 s) (hnr : NRc cand s) :
    AssumePre cand sorted 0 0 s := by
  intro j l u r hj _ hneg hpos
  obtain ⟨hl, hIu, hnru⟩ := assumeReach_ai hlive hsub hsz r rfl (Nat.zero_le _) hI hnr
  obtain ⟨hI1, -, -⟩ := hIu.prepBt l hl hnru
  have hv0 : (assumeBt u l).value sorted[j] = 0 := vZero' _ hpos hneg
  have hun := (value_zero hI1.vb.inv.core _).mp hv0
  have hI2 : AI Φ s0 s sorted.toList j (INC! (assumeBt u l) vivify_probes) := hI1.stats _
  exact hI2.assumePre hlive hsub hj hun

/-- The certificate of the assumption loop of a candidate. -/
theorem start_preV {t : Solver} (hC : VC Φ s0 t) (hoor : t.outOfResources = false) (hlive : t.LiveRef cand)
    (hW : t.OW cand) (counts : Array UInt32) {sorted0 : Array Lit} (hrl : t.vivifyRootLits (t.arena.lits cand) = some sorted0)
    (h2 : sorted0.size ≠ 2) :
    AssumePre cand (Sorting.sortArrayG (moreOccurrences counts) (moreOccurrences_irrefl counts) sorted0) 0 0
      (((INC! t vivify_checks).vivifyReasonBacktrack cand (t.arena.lits cand)).vivifyMarkSorted
        (Sorting.sortArrayG (moreOccurrences counts) (moreOccurrences_irrefl counts) sorted0)) := by
  have K := cand_prefix hC hoor hlive hW counts hrl h2
  dsimp only at K
  obtain ⟨-, -, hlive3, hsub3, -, -, -, -, hsz, -, -, -, hAI, hnr3, -, -⟩ := K
  exact assumePre_of hlive3 hsub3 hsz hAI hnr3

end Assume

/-! ### The predicates and the hooks -/

/-- At a candidate: the round invariant with the candidate live with the one-watch property. -/
def KcC (cand : Ref) (s : Solver) : Prop :=
  ∃ Φ s0, VC Φ s0 s ∧ s.outOfResources = false ∧ s.LiveRef cand ∧ s.OW cand

/-- In the candidate loop: the round invariant with a schedule of distinct live candidates with the
  one-watch property. -/
def KlC (sch : Array Ref) (s : Solver) : Prop :=
  ∃ Φ s0, VC Φ s0 s ∧ s.outOfResources = false ∧ sch.toList.Nodup ∧ (∀ c ∈ sch.toList, s.LiveRef c) ∧
    ∀ c ∈ sch.toList, s.OW c

/-- Between the rounds: the probing invariant. -/
def KvC (s : Solver) : Prop := ∃ Φ s0, PGood Φ s0 s ∧ s.outOfResources = false

/-- The literals of a candidate are below `2^31` (they are valid literals). -/
theorem kcC_lits {s : Solver} {cand : Ref} {sorted : Array Lit} (hk : KcC cand s)
    (hr : s.vivifyRootLits (s.arena.lits cand) = some sorted) : ∀ x ∈ sorted, x.toNat < 2 ^ 31 := by
  obtain ⟨Φ', s0, hC, -, hl, -⟩ := hk
  have hs := hC.vb.inv
  obtain ⟨hf, -⟩ := rootLits_some hs.core hr
  intro x hx
  have hx' : x ∈ (s.arena.lits cand).toList := by
    have := Array.mem_toList_iff.mpr hx
    rw [hf, List.mem_filter] at this; exact this.1
  rw [lits_toList, ← clauseL_eq_litsL] at hx'
  exact (validLit_lt31 hs.ws ((hs.ws.live cand hl).2.2.2.2.2.2 x hx')).1

/-- The certificates of a candidate, given those of its assumption loop. -/
theorem clauseHooksC_of (hstart : ∀ (s : Solver) (counts : Array UInt32) (cand : Ref) (sorted : Array Lit),
    KcC cand s → s.vivifyRootLits (s.arena.lits cand) = some sorted → sorted.size ≠ 2 →
    AssumePre cand (Sorting.sortArrayG (moreOccurrences counts) (moreOccurrences_irrefl counts) sorted) 0 0
      (((INC! s vivify_checks).vivifyReasonBacktrack cand (s.arena.lits cand)).vivifyMarkSorted
        (Sorting.sortArrayG (moreOccurrences counts) (moreOccurrences_irrefl counts) sorted))) : ClauseHooks KcC where
  lits := fun _ _ _ hc hr => kcC_lits hc hr
  start := by
    intro s counts hcnt cand sorted hl hc hr h2
    rw [vivifySortStackByCounts_eqG]
    exact hstart s counts cand sorted hc hr h2
  deduce := by
    intro s counts hcnt cand sorted hlt hc hr h2
    dsimp only
    rw [vivifyAssumeLoop_eqG, vivifySortStackByCounts_eqG]
    obtain ⟨Φ, s0, hC, hoor, hl, hw⟩ := hc
    exact deduce_preV hC hoor hl hw counts hr h2
  mid := by
    intro s counts hcnt cand sorted hlt hc hr h2
    obtain ⟨Φ, s0, hC, hoor, hl, hw⟩ := hc
    exact mid_pre hC hoor hl hw counts hr h2 (vivifySortStackByCounts_eqG ..) _ _

/-- The certificates of the candidate loop. -/
theorem loopHooksC (hc : ClauseHooks KcC) : RoundLoopHooks KlC hc where
  clause := fun _ _ ⟨Φ, s0, hC, hoor, _, hsch, how⟩ hs =>
    ⟨Φ, s0, hC, hoor, hsch _ (back!_mem hs), how _ (back!_mem hs)⟩
  next := by
    intro counts hcnt sch s h hs h1
    rw [vivifyClause_eqG] at h1 ⊢
    obtain ⟨Φ, s0, hC, hoor, hnd, hsch, how⟩ := h
    have hlive : s.LiveRef sch.back! := hsch _ (back!_mem hs)
    rcases vivifyClause_spec hC hoor hlive (how _ (back!_mem hs)) counts with ⟨h1', -⟩ | ⟨k1, k2, k3, k4, k5⟩
    · rw [h1] at h1'; exact absurd h1' (by simp)
    · have hm : sch.back! ∈ (s.vivifyClauseG counts sch.back!).1.refsL := by rw [k3]; exact hlive.1
      obtain ⟨k1', -⟩ := k1.setVivify hm false
      have hA := setVivify_af _ sch.back! false k1.vb.inv.layout hm
      obtain ⟨hnd', hne⟩ := pop_nodup_ne hs hnd
      refine ⟨Φ, s0, k1', k2, hnd', fun c hc => (hA.liveRef c).mpr (k4 c (hsch c (mem_of_mem_pop hc)) (hne c hc)),
        fun c hc => ?_⟩
      have hcs := hsch c (mem_of_mem_pop hc)
      have hw : (s.vivifyClauseG counts sch.back!).1.OW c := k5 c hcs (hne c hc) (how c (mem_of_mem_pop hc) _)
      have hcl := hA.clauseL c (k4 c hcs (hne c hc)).1
      have ea : ({ (s.vivifyClauseG counts sch.back!).1 with
          arena := (s.vivifyClauseG counts sch.back!).1.arena.setVivify sch.back! false } : Solver).asg =
          (s.vivifyClauseG counts sch.back!).1.asg := rfl
      exact hw.congr ea hcl

/-- The certificates of vivification, given those of the assumption loops. -/
theorem vivHooksC_of (hstart : ∀ (s : Solver) (counts : Array UInt32) (cand : Ref) (sorted : Array Lit),
    KcC cand s → s.vivifyRootLits (s.arena.lits cand) = some sorted → sorted.size ≠ 2 →
    AssumePre cand (Sorting.sortArrayG (moreOccurrences counts) (moreOccurrences_irrefl counts) sorted) 0 0
      (((INC! s vivify_checks).vivifyReasonBacktrack cand (s.arena.lits cand)).vivifyMarkSorted
        (Sorting.sortArrayG (moreOccurrences counts) (moreOccurrences_irrefl counts) sorted))) : VivHooks KvC KlC KcC where
  clause := clauseHooksC_of hstart
  loop := loopHooksC _
  setup := by
    intro s v hv ⟨Φ, s0, hP, hoor⟩ hc _
    refine ⟨setupPre_of hP hc hoor v hv, fun hS => ?_⟩
    rw [roundSetup_eqG]
    obtain ⟨hC, hn, hnd, hsch, how⟩ := roundSetup_spec hP hc hoor v
    exact ⟨roundSetupG_counts s v hv, Φ, s0, hC, hn, hnd, hsch, how⟩
  keep := by
    intro s v limit h hK hc
    rw [vivifyRound_eqG]
    obtain ⟨Φ, s0, hP, hoor⟩ := hK
    exact ⟨Φ, s0, vivifyRound_spec hP hc hoor v limit⟩
  delays := fun _ _ ⟨Φ, s0, hP, hoor⟩ => ⟨Φ, s0, hP.sfr (by sf_rfl), hoor⟩
  stats := fun _ ⟨Φ, s0, hP, hoor⟩ => ⟨Φ, s0, hP.sfr (by sf_rfl), hoor⟩

/-- The certificates of vivification. -/
theorem vivHooksC : VivHooks KvC KlC KcC :=
  vivHooksC_of (fun _ counts _ _ ⟨_, _, hC, hoor, hl, hw⟩ hr h2 => start_preV hC hoor hl hw counts hr h2)

/-- The invariant of vivification at its start in a probing round. -/
theorem vivPreC : ∀ t, JI t → t.outOfResources = false → KvC t :=
  fun _ ⟨Φ, s0, h⟩ hn => ⟨Φ, s0, h.good hn, hn⟩

end Solver
end LeanKissat

